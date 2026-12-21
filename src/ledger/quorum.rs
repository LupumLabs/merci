//! Multi-receipt composite release quorums over verified RFC 9162 ledgers.
//!
//! A [`QuorumPolicy`] (`schema = "merci.ledger.quorum_policy.v1"`) defines a
//! set of named verification obligations (for example, Linux CI, macOS CI, and
//! formal Lean 4 proof replay) that must all be satisfied for the same Git
//! `candidate_tree` under one committed RFC 9162 ledger head, optionally
//! requiring pairwise distinct `run_id` witnesses, uniform `base_head`, uniform
//! `manifest_sha256`, and verified append-only consistency.
//!
//! When gating a live ledger directory with `require_distinct_runs = true`,
//! witness selection groups entries by subject equivalence class and solves an
//! exact bipartite matching (Kuhn augmenting paths) over the top `K` newest
//! qualifying entries per obligation (`K = obligations.len() <= 32`). By the
//! Pigeonhole Principle, keeping the `K` newest qualifying entries per
//! obligation is mathematically complete while bounding matching work to
//! `O(K^3)`.
//!
//! The offline verification decision procedure in [`evaluate_quorum_bundle_policy`]
//! mirrors `lean/Merci/Ledger/Quorum.lean`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::Path,
};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::policy::{
    AuditPolicy, HostSpec, PolicyViolation, RequiredStep, evaluate_parsed_receipt, evaluate_record,
};
#[cfg(unix)]
use super::policy::{BundleWriteFault, publish_bytes_into_locked_parent};
use super::{
    CONSISTENCY_PROOF_SCHEMA, ConsistencyBundle, INCLUSION_PROOF_SCHEMA, InclusionBundle,
    LedgerError, LedgerHead, LedgerSnapshot, ReceiptDisposition, VerifyReceiptV1,
    admit_committed_receipt, canonicalize_json_bytes_with_limits, parse_and_verify_consistency,
    parse_root_object, quote_untrusted, read_regular_input, require_object_field,
    validate_git_oid_hex, validate_nonempty_token, verify_inclusion_bundle_with_disposition,
};
#[cfg(unix)]
use super::{
    LedgerDir, LoadMode, LockMode, LockedParentDir, acquire_lock, build_snapshot_from_verified,
    is_same_or_descendant_fd, load_and_verify, open_ledger_unlocked, open_parent_dir,
    split_regular_file_path, verify_private_unix_stat,
};

/// Schema identifier for declarative multi-receipt quorum policy files.
pub const QUORUM_POLICY_SCHEMA: &str = "merci.ledger.quorum_policy.v1";
/// Schema identifier for self-contained multi-receipt quorum bundles.
pub const QUORUM_BUNDLE_SCHEMA: &str = "merci.ledger.quorum_bundle.v1";
/// Maximum number of obligations in a single [`QuorumPolicy`] or witnesses in a [`QuorumBundle`].
pub const MAX_QUORUM_OBLIGATIONS: usize = 32;
/// Maximum byte size of a TOML quorum policy file (128 KiB).
pub const MAX_QUORUM_POLICY_BYTES: u64 = 128 * 1024;
/// Maximum byte size of a self-contained quorum bundle JSON file (4 MiB).
pub const MAX_QUORUM_BUNDLE_BYTES: u64 = 4 * 1024 * 1024;
/// Bounded JSON node budget for canonicalizing a [`QuorumBundle`].
const JCS_QUORUM_BUNDLE_MAX_NODES: usize = 256 * 1024 + 4096;

const fn default_true() -> bool {
    true
}

/// One named receipt obligation inside a [`QuorumPolicy`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuorumObligation {
    /// Stable obligation identifier (unique within the quorum policy).
    pub id: String,
    /// Require `result == "passed"` (and therefore no skips or failures). Defaults to `true`.
    #[serde(default = "default_true")]
    pub require_passed: bool,
    /// Reject receipts whose trace contains duplicate `(suite, check)` pairs. Defaults to `false`.
    #[serde(default)]
    pub forbid_duplicate_steps: bool,
    /// Optional exact 64-hex `verify.toml` SHA-256 digest pin for this obligation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub manifest_sha256: Option<String>,
    /// Optional exact 64-hex `capture.toml` SHA-256 digest pin or `"unused"`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capture_manifest_sha256: Option<String>,
    /// Optional allowlist of 64-hex `producer_sha256` digests (empty means unrestricted).
    #[serde(default)]
    pub allowed_producers: Vec<String>,
    /// Optional allowlist of `(os, arch)` host platforms (empty means unrestricted).
    #[serde(default)]
    pub allowed_hosts: Vec<HostSpec>,
    /// Ordered list of `(suite, check)` steps that must appear and execute cleanly.
    #[serde(default)]
    pub required_steps: Vec<RequiredStep>,
}

impl QuorumObligation {
    /// Converts this obligation into an equivalent single-receipt [`AuditPolicy`]
    /// combined with optional quorum-level subject and consistency requirements.
    #[must_use]
    pub fn to_audit_policy(
        &self,
        candidate_tree: Option<&str>,
        base_head: Option<&str>,
        require_consistency: bool,
    ) -> AuditPolicy {
        AuditPolicy {
            schema: super::POLICY_SCHEMA.to_owned(),
            require_passed: self.require_passed,
            require_consistency,
            forbid_duplicate_steps: self.forbid_duplicate_steps,
            candidate_tree: candidate_tree.map(str::to_owned),
            base_head: base_head.map(str::to_owned),
            manifest_sha256: self.manifest_sha256.clone(),
            capture_manifest_sha256: self.capture_manifest_sha256.clone(),
            allowed_producers: self.allowed_producers.clone(),
            allowed_hosts: self.allowed_hosts.clone(),
            required_steps: self.required_steps.clone(),
        }
    }
}

/// Declarative multi-receipt release quorum policy.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuorumPolicy {
    /// Must equal [`QUORUM_POLICY_SCHEMA`].
    pub schema: String,
    /// Require a cryptographically verified append-only consistency link. Defaults to `false`.
    #[serde(default)]
    pub require_consistency: bool,
    /// Require every matched obligation witness to carry a distinct `run_id`. Defaults to `true`.
    #[serde(default = "default_true")]
    pub require_distinct_runs: bool,
    /// Require all matched obligation witnesses to agree on `base_head`. Defaults to `false`.
    #[serde(default)]
    pub require_same_base_head: bool,
    /// Require all matched obligation witnesses to agree on `manifest_sha256`. Defaults to `false`.
    #[serde(default)]
    pub require_same_manifest: bool,
    /// Optional exact 40- or 64-hex Git candidate tree OID pin.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub candidate_tree: Option<String>,
    /// Optional exact 40- or 64-hex Git base commit OID pin.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_head: Option<String>,
    /// Non-empty list of obligations (1..=[`MAX_QUORUM_OBLIGATIONS`]) that must all pass.
    pub obligations: Vec<QuorumObligation>,
}

impl QuorumPolicy {
    /// Validates schema, hex/token syntax, obligation bounds, uniqueness, and
    /// each obligation's per-receipt policy invariants.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::InvalidInput`] if any field violates quorum policy rules.
    pub fn validate(&self) -> Result<(), LedgerError> {
        if self.schema != QUORUM_POLICY_SCHEMA {
            return Err(LedgerError::InvalidInput(format!(
                "unsupported quorum policy schema {}, expected `{QUORUM_POLICY_SCHEMA}`",
                quote_untrusted(&self.schema)
            )));
        }
        if let Some(tree) = &self.candidate_tree {
            validate_git_oid_hex(tree, "quorum_policy.candidate_tree")?;
        }
        if let Some(base) = &self.base_head {
            validate_git_oid_hex(base, "quorum_policy.base_head")?;
        }
        if self.obligations.is_empty() {
            return Err(LedgerError::InvalidInput(
                "quorum_policy.obligations must contain at least one obligation".to_owned(),
            ));
        }
        if self.obligations.len() > MAX_QUORUM_OBLIGATIONS {
            return Err(LedgerError::InvalidInput(format!(
                "quorum_policy.obligations exceeds maximum of {MAX_QUORUM_OBLIGATIONS} entries"
            )));
        }
        let mut seen_ids = BTreeSet::new();
        for (idx, ob) in self.obligations.iter().enumerate() {
            validate_nonempty_token(&ob.id, &format!("quorum_policy.obligations[{idx}].id"))?;
            if !seen_ids.insert(ob.id.as_str()) {
                return Err(LedgerError::InvalidInput(format!(
                    "quorum_policy.obligations contains duplicate id {}",
                    quote_untrusted(&ob.id)
                )));
            }
            ob.to_audit_policy(None, None, false)
                .validate()
                .map_err(|err| match err {
                    LedgerError::InvalidInput(msg) => LedgerError::InvalidInput(format!(
                        "quorum_policy.obligations[{}] ({}): {msg}",
                        idx,
                        quote_untrusted(&ob.id)
                    )),
                    other => other,
                })?;
        }
        Ok(())
    }

    /// Returns a copy of this quorum policy tightened with optional CLI Git OID pins.
    ///
    /// Tightening is strictly monotone: if the policy already pins `candidate_tree`
    /// or `base_head` to a different value, this refuses rather than weakening or
    /// overwriting the policy file's constraint.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::InvalidInput`] if a supplied OID is malformed or
    /// conflicts with an existing pin in `self`.
    pub fn with_pin_overrides(
        &self,
        candidate_tree: Option<&str>,
        base_head: Option<&str>,
    ) -> Result<Self, LedgerError> {
        self.validate()?;
        let mut tightened = self.clone();
        if let Some(tree) = candidate_tree {
            validate_git_oid_hex(tree, "candidate_tree")?;
            match &tightened.candidate_tree {
                Some(existing) if existing != tree => {
                    return Err(LedgerError::InvalidInput(format!(
                        "candidate_tree override {} conflicts with quorum policy pin {}",
                        quote_untrusted(tree),
                        quote_untrusted(existing)
                    )));
                }
                _ => tightened.candidate_tree = Some(tree.to_owned()),
            }
        }
        if let Some(base) = base_head {
            validate_git_oid_hex(base, "base_head")?;
            match &tightened.base_head {
                Some(existing) if existing != base => {
                    return Err(LedgerError::InvalidInput(format!(
                        "base_head override {} conflicts with quorum policy pin {}",
                        quote_untrusted(base),
                        quote_untrusted(existing)
                    )));
                }
                _ => tightened.base_head = Some(base.to_owned()),
            }
        }
        Ok(tightened)
    }
}

/// One receipt and its RFC 9162 inclusion proof bound to a named obligation
/// inside a [`QuorumBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuorumWitnessEntry {
    /// Obligation identifier claimed to be satisfied by `receipt`.
    pub obligation_id: String,
    /// Canonical `merci.verify.receipt.v1` JSON object.
    pub receipt: Value,
    /// Standalone RFC 9162 inclusion proof bundle against the enclosing [`QuorumBundle::head`].
    pub inclusion: InclusionBundle,
}

/// Self-contained offline multi-receipt quorum audit bundle combining a shared
/// committed tree head, an optional shared RFC 9162 consistency proof, and one
/// verified receipt + inclusion proof per quorum obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuorumBundle {
    /// Schema identifier ([`QUORUM_BUNDLE_SCHEMA`]).
    pub schema: String,
    /// Shared Git candidate tree OID attested by every witness receipt.
    pub candidate_tree: String,
    /// Shared committed Merkle tree head against which every witness inclusion proof holds.
    pub head: LedgerHead,
    /// Optional shared RFC 9162 consistency proof linking an earlier nonempty
    /// checkpoint to `head` (`consistency.to == head`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub consistency: Option<ConsistencyBundle>,
    /// Non-empty witness entries (unique `obligation_id`s, 1..=[`MAX_QUORUM_OBLIGATIONS`]).
    pub witnesses: Vec<QuorumWitnessEntry>,
}

/// Verified metadata for one witness entry inside a [`VerifiedQuorumBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedQuorumWitness {
    /// Obligation identifier claimed by this witness.
    pub obligation_id: String,
    /// Verified zero-based leaf index in the ledger.
    pub index: u64,
    /// Verified receipt `run_id`.
    pub run_id: String,
    /// Verified receipt disposition (`passed`, `failed`, or `incomplete`).
    pub result: ReceiptDisposition,
    /// Verified RFC 9162 leaf hash (`SHA-256(0x00 || canonical_receipt)`).
    pub leaf_hash: String,
    /// Verified Git candidate tree OID (always equals enclosing bundle's `candidate_tree`).
    pub candidate_tree: String,
    /// Verified Git base commit OID.
    pub base_head: String,
    /// Verified `verify.toml` SHA-256 digest.
    pub manifest_sha256: String,
}

/// Cryptographically verified summary of a [`QuorumBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedQuorumBundle {
    /// Shared verified Git candidate tree OID across all witnesses.
    pub candidate_tree: String,
    /// Shared verified committed Merkle tree head.
    pub head: LedgerHead,
    /// Verified earlier checkpoint head when consistency was checked.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earlier_head: Option<LedgerHead>,
    /// Whether append-only consistency from an earlier checkpoint (or exact
    /// same-size equality / empty genesis) was verified.
    pub consistency_verified: bool,
    /// Verified witness entries in bundle order.
    pub witnesses: Vec<VerifiedQuorumWitness>,
}

/// One concrete quorum policy predicate violated by a verified [`QuorumBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum QuorumViolation {
    /// Policy requires a verified append-only consistency proof, but none was verified.
    ConsistencyNotVerified,
    /// Bundle `candidate_tree` disagreed with `policy.candidate_tree`.
    CandidateTreeMismatch {
        /// Pinned candidate tree OID.
        expected: String,
        /// Observed bundle candidate tree OID.
        actual: String,
    },
    /// A matched obligation witness disagreed with `policy.base_head`.
    BaseHeadMismatch {
        /// Obligation whose witness disagreed.
        obligation_id: String,
        /// Pinned base commit OID.
        expected: String,
        /// Observed witness base commit OID.
        actual: String,
    },
    /// Policy requires uniform `base_head` across matched witnesses, but two disagreed.
    BaseHeadDivergence {
        /// First matched obligation identifier.
        first_obligation_id: String,
        /// First matched witness `base_head`.
        first_base_head: String,
        /// Conflicting obligation identifier.
        other_obligation_id: String,
        /// Conflicting witness `base_head`.
        other_base_head: String,
    },
    /// Policy requires uniform `manifest_sha256` across matched witnesses, but two disagreed.
    ManifestDivergence {
        /// First matched obligation identifier.
        first_obligation_id: String,
        /// First matched witness `manifest_sha256`.
        first_manifest_sha256: String,
        /// Conflicting obligation identifier.
        other_obligation_id: String,
        /// Conflicting witness `manifest_sha256`.
        other_manifest_sha256: String,
    },
    /// Policy requires distinct runs across obligations, but two obligations reused one `run_id`.
    DuplicateWitnessRun {
        /// Reused receipt `run_id`.
        run_id: String,
        /// First obligation using `run_id`.
        first_obligation_id: String,
        /// Second obligation reusing `run_id`.
        second_obligation_id: String,
    },
    /// Required obligation had no witness entry in `bundle.witnesses`.
    MissingObligation {
        /// Missing obligation identifier.
        obligation_id: String,
    },
    /// A matched obligation witness violated one or more per-obligation receipt predicates.
    ObligationFailed {
        /// Failing obligation identifier.
        obligation_id: String,
        /// Verified leaf index of the failing witness.
        index: u64,
        /// Verified `run_id` of the failing witness.
        run_id: String,
        /// Non-empty list of per-receipt violations for this obligation.
        violations: Vec<PolicyViolation>,
    },
}

impl fmt::Display for QuorumViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConsistencyNotVerified => {
                write!(f, "append-only consistency was not verified")
            }
            Self::CandidateTreeMismatch { expected, actual } => write!(
                f,
                "candidate_tree {} does not match pinned {}",
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::BaseHeadMismatch {
                obligation_id,
                expected,
                actual,
            } => write!(
                f,
                "obligation {} base_head {} does not match pinned {}",
                quote_untrusted(obligation_id),
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::BaseHeadDivergence {
                first_obligation_id,
                first_base_head,
                other_obligation_id,
                other_base_head,
            } => write!(
                f,
                "obligation {} base_head {} diverges from obligation {} base_head {}",
                quote_untrusted(other_obligation_id),
                quote_untrusted(other_base_head),
                quote_untrusted(first_obligation_id),
                quote_untrusted(first_base_head)
            ),
            Self::ManifestDivergence {
                first_obligation_id,
                first_manifest_sha256,
                other_obligation_id,
                other_manifest_sha256,
            } => write!(
                f,
                "obligation {} manifest_sha256 {} diverges from obligation {} manifest_sha256 {}",
                quote_untrusted(other_obligation_id),
                quote_untrusted(other_manifest_sha256),
                quote_untrusted(first_obligation_id),
                quote_untrusted(first_manifest_sha256)
            ),
            Self::DuplicateWitnessRun {
                run_id,
                first_obligation_id,
                second_obligation_id,
            } => write!(
                f,
                "obligations {} and {} reuse run_id {} while require_distinct_runs is enabled",
                quote_untrusted(first_obligation_id),
                quote_untrusted(second_obligation_id),
                quote_untrusted(run_id)
            ),
            Self::MissingObligation { obligation_id } => write!(
                f,
                "missing witness for required obligation {}",
                quote_untrusted(obligation_id)
            ),
            Self::ObligationFailed {
                obligation_id,
                index,
                run_id,
                violations,
            } => {
                let summary: Vec<String> =
                    violations.iter().take(3).map(ToString::to_string).collect();
                let extra = violations.len().saturating_sub(3);
                if extra > 0 {
                    write!(
                        f,
                        "obligation {} (entry #{index}, run_id={}) failed: {} (+{extra} more)",
                        quote_untrusted(obligation_id),
                        quote_untrusted(run_id),
                        summary.join("; ")
                    )
                } else {
                    write!(
                        f,
                        "obligation {} (entry #{index}, run_id={}) failed: {}",
                        quote_untrusted(obligation_id),
                        quote_untrusted(run_id),
                        summary.join("; ")
                    )
                }
            }
        }
    }
}

/// Complete deterministic outcome of evaluating a [`QuorumPolicy`] against a
/// cryptographically verified [`QuorumBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QuorumEvaluation {
    /// `true` if and only if `violations.is_empty()`.
    pub admitted: bool,
    /// Cryptographically verified bundle summary.
    pub verified: VerifiedQuorumBundle,
    /// Ordered list of all violated quorum predicates (empty when `admitted` is `true`).
    pub violations: Vec<QuorumViolation>,
}

/// Result of gating a live ledger directory against a [`QuorumPolicy`].
///
/// Always carries a cryptographically self-verified [`QuorumBundle`] for the
/// newest subject group admitting a complete witness assignment; if no subject
/// group satisfies the quorum policy, [`evaluate_ledger_quorum`] returns
/// [`LedgerError::Policy`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerQuorumOutcome {
    /// Verified committed head of the ledger.
    pub head: LedgerHead,
    /// Whether append-only consistency from `earlier_head` was verified.
    pub consistency_verified: bool,
    /// Earlier pinned checkpoint head, when supplied.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earlier_head: Option<LedgerHead>,
    /// Selected Git candidate tree OID attested by the quorum.
    pub candidate_tree: String,
    /// Self-contained multi-receipt RFC 9162 quorum bundle.
    pub bundle: QuorumBundle,
    /// Quorum policy evaluation attestation for `bundle` (always `admitted == true`).
    pub evaluation: QuorumEvaluation,
}

/// Parses and validates a [`QuorumPolicy`] from TOML text.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if the input exceeds
/// [`MAX_QUORUM_POLICY_BYTES`], fails TOML decoding (including unknown fields),
/// or fails [`QuorumPolicy::validate`].
pub fn parse_quorum_policy(toml_text: &str) -> Result<QuorumPolicy, LedgerError> {
    if toml_text.len() as u64 > MAX_QUORUM_POLICY_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "quorum policy exceeds maximum size of {MAX_QUORUM_POLICY_BYTES} bytes"
        )));
    }
    let policy: QuorumPolicy = toml::from_str(toml_text).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid quorum policy TOML: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    policy.validate()?;
    Ok(policy)
}

/// Reads, parses, and validates a [`QuorumPolicy`] from a regular non-symlink file.
///
/// # Errors
///
/// Returns [`LedgerError::Path`], [`LedgerError::Io`], or [`LedgerError::InvalidInput`]
/// if the file is a symlink, exceeds [`MAX_QUORUM_POLICY_BYTES`], is not valid
/// UTF-8, or fails [`parse_quorum_policy`].
pub fn read_quorum_policy_file(path: &Path) -> Result<QuorumPolicy, LedgerError> {
    let bytes = read_regular_input(path, MAX_QUORUM_POLICY_BYTES)?;
    let text = std::str::from_utf8(&bytes).map_err(|_| {
        LedgerError::InvalidInput(format!(
            "quorum policy file {} is not valid UTF-8",
            path.display()
        ))
    })?;
    parse_quorum_policy(text)
}

/// Parses and validates a [`QuorumBundle`] from raw JSON bytes, rejecting
/// duplicate keys anywhere in the bundle or embedded receipts, floats,
/// positional arrays, oversized inputs, duplicate obligation IDs, and unknown
/// fields.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any parse or schema violation.
pub fn parse_quorum_bundle(bytes: &[u8]) -> Result<QuorumBundle, LedgerError> {
    if bytes.len() as u64 > MAX_QUORUM_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "quorum bundle exceeds maximum size of {MAX_QUORUM_BUNDLE_BYTES} bytes"
        )));
    }
    let canonical = canonicalize_json_bytes_with_limits(
        bytes,
        MAX_QUORUM_BUNDLE_BYTES as usize,
        JCS_QUORUM_BUNDLE_MAX_NODES,
    )?;
    let root = parse_root_object(&canonical, "quorum bundle")?;
    require_object_field(&root, "head", "quorum bundle")?;
    if let Some(con) = root.get("consistency") {
        if !con.is_object() {
            return Err(LedgerError::InvalidInput(
                "quorum bundle field `consistency` must be a JSON object when present".into(),
            ));
        }
        require_object_field(con, "from", "quorum bundle consistency")?;
        require_object_field(con, "to", "quorum bundle consistency")?;
    }
    let Some(witnesses_val) = root.get("witnesses") else {
        return Err(LedgerError::InvalidInput(
            "quorum bundle is missing field `witnesses`".into(),
        ));
    };
    let Some(witnesses_arr) = witnesses_val.as_array() else {
        return Err(LedgerError::InvalidInput(
            "quorum bundle.witnesses must be a JSON array".into(),
        ));
    };
    if witnesses_arr.is_empty() {
        return Err(LedgerError::InvalidInput(
            "quorum bundle.witnesses must contain at least one witness".into(),
        ));
    }
    if witnesses_arr.len() > MAX_QUORUM_OBLIGATIONS {
        return Err(LedgerError::InvalidInput(format!(
            "quorum bundle.witnesses exceeds maximum of {MAX_QUORUM_OBLIGATIONS} entries"
        )));
    }
    for (idx, w) in witnesses_arr.iter().enumerate() {
        if !w.is_object() {
            return Err(LedgerError::InvalidInput(format!(
                "quorum bundle.witnesses[{idx}] must be a JSON object"
            )));
        }
        let label = format!("quorum bundle.witnesses[{idx}]");
        require_object_field(w, "receipt", &label)?;
        require_object_field(w, "inclusion", &label)?;
        if let Some(inc) = w.get("inclusion") {
            require_object_field(inc, "head", &format!("{label}.inclusion"))?;
        }
    }

    let bundle: QuorumBundle = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid quorum bundle: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if bundle.schema != QUORUM_BUNDLE_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported quorum bundle schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    validate_git_oid_hex(&bundle.candidate_tree, "quorum_bundle.candidate_tree")?;
    let _ = bundle.head.to_tree_head()?;
    if let Some(con) = &bundle.consistency
        && con.schema != CONSISTENCY_PROOF_SCHEMA
    {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported consistency proof schema {}",
            quote_untrusted(&con.schema)
        )));
    }
    let mut seen_ids = BTreeSet::new();
    for (idx, w) in bundle.witnesses.iter().enumerate() {
        validate_nonempty_token(
            &w.obligation_id,
            &format!("quorum_bundle.witnesses[{idx}].obligation_id"),
        )?;
        if !seen_ids.insert(w.obligation_id.as_str()) {
            return Err(LedgerError::InvalidInput(format!(
                "quorum_bundle.witnesses contains duplicate obligation_id {}",
                quote_untrusted(&w.obligation_id)
            )));
        }
        if w.inclusion.schema != INCLUSION_PROOF_SCHEMA {
            return Err(LedgerError::InvalidInput(format!(
                "unsupported inclusion proof schema {} in witness {}",
                quote_untrusted(&w.inclusion.schema),
                quote_untrusted(&w.obligation_id)
            )));
        }
        let receipt_bytes = serde_json::to_vec(&w.receipt).map_err(|e| {
            LedgerError::InvalidInput(format!(
                "cannot serialize embedded receipt for witness {}: {}",
                quote_untrusted(&w.obligation_id),
                quote_untrusted(&e.to_string())
            ))
        })?;
        let _ = admit_committed_receipt(&receipt_bytes)?;
    }
    Ok(bundle)
}

/// Reads, parses, and structurally validates a [`QuorumBundle`] from a regular
/// non-symlink file.
///
/// # Errors
///
/// Returns [`LedgerError::Path`], [`LedgerError::Io`], or [`LedgerError::InvalidInput`]
/// if the file is a symlink, exceeds [`MAX_QUORUM_BUNDLE_BYTES`], or fails
/// [`parse_quorum_bundle`].
pub fn read_quorum_bundle_file(path: &Path) -> Result<QuorumBundle, LedgerError> {
    let bytes = read_regular_input(path, MAX_QUORUM_BUNDLE_BYTES)?;
    parse_quorum_bundle(&bytes)
}

fn verify_quorum_bundle_parsed(
    bundle: &QuorumBundle,
    expected_head: Option<&LedgerHead>,
    expected_earlier: Option<&LedgerHead>,
) -> Result<(VerifiedQuorumBundle, Vec<VerifyReceiptV1>), LedgerError> {
    if bundle.schema != QUORUM_BUNDLE_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported quorum bundle schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    validate_git_oid_hex(&bundle.candidate_tree, "quorum_bundle.candidate_tree")?;
    let cur_head = bundle.head.to_tree_head()?;
    if let Some(exp) = expected_head {
        let exp_head = exp.to_tree_head()?;
        if cur_head != exp_head {
            return Err(LedgerError::Proof(format!(
                "quorum bundle head (size={}, root={:x}) does not match expected checkpoint (size={}, root={:x})",
                cur_head.size().get(),
                cur_head.root(),
                exp_head.size().get(),
                exp_head.root()
            )));
        }
    }
    if bundle.witnesses.is_empty() {
        return Err(LedgerError::InvalidInput(
            "quorum bundle must contain at least one witness".into(),
        ));
    }
    if bundle.witnesses.len() > MAX_QUORUM_OBLIGATIONS {
        return Err(LedgerError::InvalidInput(format!(
            "quorum bundle exceeds maximum of {MAX_QUORUM_OBLIGATIONS} witnesses"
        )));
    }

    let (earlier_head, consistency_verified) = match (&bundle.consistency, expected_earlier) {
        (Some(con), pinned_earlier) => {
            let (con_from, _, _) =
                parse_and_verify_consistency(con, pinned_earlier, Some(&bundle.head))?;
            (Some(LedgerHead::from_tree_head(con_from)), true)
        }
        (None, Some(pinned_earlier)) => {
            let pinned = pinned_earlier.to_tree_head()?;
            let pinned_size = pinned.size().get();
            let cur_size = cur_head.size().get();
            if pinned == cur_head || pinned_size == 0 {
                (Some(LedgerHead::from_tree_head(pinned)), true)
            } else if pinned_size > cur_size {
                return Err(LedgerError::Proof(format!(
                    "quorum bundle head (size={cur_size}) rolls back pinned earlier checkpoint (size={pinned_size})"
                )));
            } else if pinned_size == cur_size {
                return Err(LedgerError::Proof(format!(
                    "quorum bundle head equivocates at size {cur_size}: expected root {:x}, bundle has {:x}",
                    pinned.root(),
                    cur_head.root()
                )));
            } else {
                return Err(LedgerError::Proof(format!(
                    "quorum bundle omits consistency proof required to link pinned earlier checkpoint (size={pinned_size}) to bundle head (size={cur_size})"
                )));
            }
        }
        (None, None) => (None, false),
    };

    let mut seen_ids = BTreeSet::new();
    let mut verified_witnesses = Vec::with_capacity(bundle.witnesses.len());
    let mut parsed_receipts = Vec::with_capacity(bundle.witnesses.len());

    for (idx, w) in bundle.witnesses.iter().enumerate() {
        validate_nonempty_token(
            &w.obligation_id,
            &format!("quorum_bundle.witnesses[{idx}].obligation_id"),
        )?;
        if !seen_ids.insert(w.obligation_id.as_str()) {
            return Err(LedgerError::InvalidInput(format!(
                "quorum bundle contains duplicate witness for obligation {}",
                quote_untrusted(&w.obligation_id)
            )));
        }
        if !w.receipt.is_object() {
            return Err(LedgerError::InvalidInput(format!(
                "quorum bundle witness {} field `receipt` must be a JSON object",
                quote_untrusted(&w.obligation_id)
            )));
        }
        let receipt_bytes = serde_json::to_vec(&w.receipt).map_err(|e| {
            LedgerError::InvalidInput(format!(
                "cannot serialize embedded receipt for witness {}: {}",
                quote_untrusted(&w.obligation_id),
                quote_untrusted(&e.to_string())
            ))
        })?;
        let (verified_inc, result) = verify_inclusion_bundle_with_disposition(
            &receipt_bytes,
            &w.inclusion,
            Some(&bundle.head),
        )?;
        let (_, receipt, _) = admit_committed_receipt(&receipt_bytes)?;
        if receipt.candidate_tree != bundle.candidate_tree {
            return Err(LedgerError::InvalidInput(format!(
                "quorum bundle witness {} candidate_tree {} does not match bundle candidate_tree {}",
                quote_untrusted(&w.obligation_id),
                quote_untrusted(&receipt.candidate_tree),
                quote_untrusted(&bundle.candidate_tree)
            )));
        }
        verified_witnesses.push(VerifiedQuorumWitness {
            obligation_id: w.obligation_id.clone(),
            index: verified_inc.index,
            run_id: verified_inc.run_id,
            result,
            leaf_hash: verified_inc.leaf_hash,
            candidate_tree: receipt.candidate_tree.clone(),
            base_head: receipt.base_head.clone(),
            manifest_sha256: receipt.manifest_sha256.clone(),
        });
        parsed_receipts.push(receipt);
    }

    Ok((
        VerifiedQuorumBundle {
            candidate_tree: bundle.candidate_tree.clone(),
            head: LedgerHead::from_tree_head(cur_head),
            earlier_head,
            consistency_verified,
            witnesses: verified_witnesses,
        },
        parsed_receipts,
    ))
}

/// Cryptographically verifies a [`QuorumBundle`] offline against optional
/// independently pinned `expected_head` and `expected_earlier` checkpoints.
///
/// Enforces that every witness carries a unique `obligation_id`, has a valid
/// `merci.verify.receipt.v1` document committed under the single shared
/// `bundle.head`, attests the same `bundle.candidate_tree`, and satisfies the
/// shared append-only consistency proof whenever present or required by
/// `expected_earlier`.
///
/// # Errors
///
/// Returns [`LedgerError`] if the bundle structure, any embedded receipt, any
/// inclusion proof, consistency proof, uniform `candidate_tree`, or pinned
/// checkpoint check fails.
pub fn verify_quorum_bundle(
    bundle: &QuorumBundle,
    expected_head: Option<&LedgerHead>,
    expected_earlier: Option<&LedgerHead>,
) -> Result<VerifiedQuorumBundle, LedgerError> {
    let (verified, _) = verify_quorum_bundle_parsed(bundle, expected_head, expected_earlier)?;
    Ok(verified)
}

/// Cryptographically verifies `bundle` against optional pinned checkpoints and
/// evaluates every predicate in `policy`.
///
/// Cryptographic verification always runs first via [`verify_quorum_bundle`]; a
/// forged proof, non-uniform witness `candidate_tree`, or invalid receipt fails
/// with [`LedgerError`] rather than returning a [`QuorumEvaluation`]. When the
/// cryptographic proofs hold, every violated quorum rule is collected in
/// [`QuorumEvaluation::violations`] without short-circuiting.
///
/// # Errors
///
/// Returns [`LedgerError`] if `policy` is invalid or `bundle` fails
/// cryptographic verification.
pub fn evaluate_quorum_bundle_policy(
    bundle: &QuorumBundle,
    expected_head: Option<&LedgerHead>,
    expected_earlier: Option<&LedgerHead>,
    policy: &QuorumPolicy,
) -> Result<QuorumEvaluation, LedgerError> {
    policy.validate()?;
    let (verified, parsed_receipts) =
        verify_quorum_bundle_parsed(bundle, expected_head, expected_earlier)?;

    let mut violations = Vec::new();
    if policy.require_consistency && !verified.consistency_verified {
        violations.push(QuorumViolation::ConsistencyNotVerified);
    }
    if let Some(expected_tree) = &policy.candidate_tree
        && verified.candidate_tree != *expected_tree
    {
        violations.push(QuorumViolation::CandidateTreeMismatch {
            expected: expected_tree.clone(),
            actual: verified.candidate_tree.clone(),
        });
    }

    let witness_by_id: BTreeMap<&str, usize> = verified
        .witnesses
        .iter()
        .enumerate()
        .map(|(idx, w)| (w.obligation_id.as_str(), idx))
        .collect();

    let mut matched: Vec<(&QuorumObligation, usize)> = Vec::with_capacity(policy.obligations.len());
    for ob in &policy.obligations {
        match witness_by_id.get(ob.id.as_str()) {
            None => violations.push(QuorumViolation::MissingObligation {
                obligation_id: ob.id.clone(),
            }),
            Some(&w_idx) => matched.push((ob, w_idx)),
        }
    }

    // Evaluate cross-witness invariants strictly over matched obligations so
    // relaxing a policy (dropping obligations or flags) is strictly monotone.
    if let Some(expected_base) = &policy.base_head {
        for (ob, w_idx) in &matched {
            let w = &verified.witnesses[*w_idx];
            if w.base_head != *expected_base {
                violations.push(QuorumViolation::BaseHeadMismatch {
                    obligation_id: ob.id.clone(),
                    expected: expected_base.clone(),
                    actual: w.base_head.clone(),
                });
            }
        }
    }

    if policy.require_same_base_head
        && let Some((first_ob, first_idx)) = matched.first()
    {
        let first_base = &verified.witnesses[*first_idx].base_head;
        for (ob, w_idx) in matched.iter().skip(1) {
            let other_base = &verified.witnesses[*w_idx].base_head;
            if other_base != first_base {
                violations.push(QuorumViolation::BaseHeadDivergence {
                    first_obligation_id: first_ob.id.clone(),
                    first_base_head: first_base.clone(),
                    other_obligation_id: ob.id.clone(),
                    other_base_head: other_base.clone(),
                });
            }
        }
    }

    if policy.require_same_manifest
        && let Some((first_ob, first_idx)) = matched.first()
    {
        let first_manifest = &verified.witnesses[*first_idx].manifest_sha256;
        for (ob, w_idx) in matched.iter().skip(1) {
            let other_manifest = &verified.witnesses[*w_idx].manifest_sha256;
            if other_manifest != first_manifest {
                violations.push(QuorumViolation::ManifestDivergence {
                    first_obligation_id: first_ob.id.clone(),
                    first_manifest_sha256: first_manifest.clone(),
                    other_obligation_id: ob.id.clone(),
                    other_manifest_sha256: other_manifest.clone(),
                });
            }
        }
    }

    if policy.require_distinct_runs {
        let mut seen_runs: BTreeMap<&str, &str> = BTreeMap::new();
        for (ob, w_idx) in &matched {
            let run_id = verified.witnesses[*w_idx].run_id.as_str();
            if let Some(&first_ob_id) = seen_runs.get(run_id) {
                violations.push(QuorumViolation::DuplicateWitnessRun {
                    run_id: run_id.to_owned(),
                    first_obligation_id: first_ob_id.to_owned(),
                    second_obligation_id: ob.id.clone(),
                });
            } else {
                seen_runs.insert(run_id, ob.id.as_str());
            }
        }
    }

    for (ob, w_idx) in &matched {
        let ob_policy = ob.to_audit_policy(None, None, false);
        let receipt = &parsed_receipts[*w_idx];
        let ob_violations = evaluate_parsed_receipt(receipt, false, &ob_policy);
        if !ob_violations.is_empty() {
            let w = &verified.witnesses[*w_idx];
            violations.push(QuorumViolation::ObligationFailed {
                obligation_id: ob.id.clone(),
                index: w.index,
                run_id: w.run_id.clone(),
                violations: ob_violations,
            });
        }
    }

    Ok(QuorumEvaluation {
        admitted: violations.is_empty(),
        verified,
        violations,
    })
}

/// Exact Kuhn augmenting-path matching for `K = candidates.len()` obligations
/// against distinct ledger entry indices.
///
/// Each `candidates[u]` is ordered newest-first, so augmenting paths prefer
/// newer ledger entries deterministically. Returns `Ok(assigned)` with
/// `assigned.len() == candidates.len()` and pairwise distinct entry indices, or
/// `Err(max_matched)` with the maximum achievable distinct cardinality when no
/// complete matching exists.
pub(crate) fn match_distinct_witnesses(candidates: &[Vec<usize>]) -> Result<Vec<usize>, usize> {
    let k = candidates.len();
    if k == 0 {
        return Ok(Vec::new());
    }

    let mut rhs_index_map: BTreeMap<usize, usize> = BTreeMap::new();
    let mut rhs_entries: Vec<usize> = Vec::new();
    for list in candidates {
        for &entry_idx in list {
            if let std::collections::btree_map::Entry::Vacant(slot) = rhs_index_map.entry(entry_idx)
            {
                let id = rhs_entries.len();
                slot.insert(id);
                rhs_entries.push(entry_idx);
            }
        }
    }
    let r = rhs_entries.len();
    let adj: Vec<Vec<usize>> = candidates
        .iter()
        .map(|list| list.iter().map(|idx| rhs_index_map[idx]).collect())
        .collect();

    let mut match_right: Vec<Option<usize>> = vec![None; r];
    let mut match_left: Vec<Option<usize>> = vec![None; k];
    let mut visited: Vec<bool> = vec![false; r];
    let mut matched_count = 0usize;

    for u in 0..k {
        visited.fill(false);
        if try_augment(u, &adj, &mut visited, &mut match_right, &mut match_left) {
            matched_count += 1;
        }
    }

    if matched_count == k {
        let assigned = match_left
            .into_iter()
            .map(|v| rhs_entries[v.expect("complete matching assigns every obligation")])
            .collect();
        Ok(assigned)
    } else {
        Err(matched_count)
    }
}

fn try_augment(
    u: usize,
    adj: &[Vec<usize>],
    visited: &mut [bool],
    match_right: &mut [Option<usize>],
    match_left: &mut [Option<usize>],
) -> bool {
    for &v in &adj[u] {
        if visited[v] {
            continue;
        }
        visited[v] = true;
        let can_assign = match match_right[v] {
            None => true,
            Some(prev_u) => try_augment(prev_u, adj, visited, match_right, match_left),
        };
        if can_assign {
            match_right[v] = Some(u);
            match_left[u] = Some(v);
            return true;
        }
    }
    false
}

/// Verifies a ledger directory (and optional earlier checkpoint) and selects a
/// complete quorum witness assignment for the newest subject group satisfying
/// `policy`, returning its cryptographically self-verified [`QuorumBundle`] and
/// [`QuorumEvaluation`].
///
/// # Errors
///
/// Returns [`LedgerError::Policy`] if the ledger verifies cryptographically but
/// no subject group satisfies `policy`. Returns other [`LedgerError`] variants
/// on policy syntax errors, path/permission violations, integrity failures, or
/// checkpoint rollbacks/equivocation.
pub fn evaluate_ledger_quorum(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &QuorumPolicy,
) -> Result<LedgerQuorumOutcome, LedgerError> {
    evaluate_and_export_ledger_quorum(dir, expected_earlier, policy, None)
}

/// Verifies a ledger directory (and optional earlier checkpoint), selects a
/// complete quorum witness assignment for the newest subject group satisfying
/// `policy`, and optionally writes its self-verified [`QuorumBundle`]
/// atomically to `export_bundle_path` while holding the verified ledger
/// directory descriptor pinned.
///
/// When `export_bundle_path` is `Some`, its parent directory must be private
/// (`0700`, owned by the current user) and disjoint from the pinned ledger
/// directory descriptor (even if `dir` is renamed or replaced concurrently).
///
/// # Errors
///
/// Returns [`LedgerError::Policy`] if the ledger verifies cryptographically but
/// no subject group satisfies `policy`. Returns other [`LedgerError`] variants
/// on policy syntax errors, path/permission violations, integrity failures,
/// checkpoint rollbacks/equivocation, or export errors.
pub fn evaluate_and_export_ledger_quorum(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &QuorumPolicy,
    export_bundle_path: Option<&Path>,
) -> Result<LedgerQuorumOutcome, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, expected_earlier, policy, export_bundle_path);
        Err(super::unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        evaluate_and_export_ledger_quorum_inner(
            dir,
            expected_earlier,
            policy,
            export_bundle_path,
            BundleWriteFault::None,
        )
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SubjectGroupKey<'a> {
    candidate_tree: &'a str,
    base_head: Option<&'a str>,
    manifest_sha256: Option<&'a str>,
}

struct SubjectGroup<'a> {
    candidate_tree: &'a str,
    newest_entry_index: u64,
    candidates: Vec<Vec<usize>>,
}

/// Evaluates a [`QuorumPolicy`] over an already-verified [`LedgerSnapshot`],
/// grouping eligible receipts by subject equivalence class, solving exact
/// distinct-run bipartite matching when `require_distinct_runs` is enabled,
/// and cryptographically self-verifying the assembled [`QuorumBundle`].
///
/// # Errors
///
/// Returns [`LedgerError::Policy`] if no subject group in `snap` satisfies
/// `policy`, [`LedgerError::InvalidInput`] if `policy` fails validation, or
/// [`LedgerError::Integrity`]/[`LedgerError::Proof`] if snapshot proofs fail
/// bundle self-verification.
pub fn evaluate_snapshot_quorum(
    snap: &LedgerSnapshot,
    policy: &QuorumPolicy,
) -> Result<LedgerQuorumOutcome, LedgerError> {
    policy.validate()?;
    if policy.require_consistency && !snap.consistency_verified {
        return Err(LedgerError::Policy(
            "quorum policy requires verified append-only consistency, but no earlier checkpoint was verified"
                .to_owned(),
        ));
    }

    let k = policy.obligations.len();
    let per_obligation_cap = if policy.require_distinct_runs { k } else { 1 };
    let ob_policies: Vec<AuditPolicy> = policy
        .obligations
        .iter()
        .map(|ob| ob.to_audit_policy(None, None, false))
        .collect();

    // Group eligible entries by subject equivalence class in newest-first order.
    let mut group_map: BTreeMap<SubjectGroupKey<'_>, usize> = BTreeMap::new();
    let mut groups: Vec<SubjectGroup<'_>> = Vec::new();

    for (entry_pos, entry) in snap.entries.iter().enumerate().rev() {
        if let Some(pinned_tree) = &policy.candidate_tree
            && entry.candidate_tree != *pinned_tree
        {
            continue;
        }
        if let Some(pinned_base) = &policy.base_head
            && entry.base_head != *pinned_base
        {
            continue;
        }
        let key = SubjectGroupKey {
            candidate_tree: entry.candidate_tree.as_str(),
            base_head: policy
                .require_same_base_head
                .then_some(entry.base_head.as_str()),
            manifest_sha256: policy
                .require_same_manifest
                .then_some(entry.manifest_sha256.as_str()),
        };
        let group_idx = match group_map.get(&key) {
            Some(&idx) => idx,
            None => {
                let idx = groups.len();
                group_map.insert(key, idx);
                groups.push(SubjectGroup {
                    candidate_tree: entry.candidate_tree.as_str(),
                    newest_entry_index: entry.index,
                    candidates: vec![Vec::new(); k],
                });
                idx
            }
        };
        let group = &mut groups[group_idx];
        for (ob_idx, ob_policy) in ob_policies.iter().enumerate() {
            if group.candidates[ob_idx].len() >= per_obligation_cap {
                continue;
            }
            if evaluate_record(entry, false, ob_policy).is_empty() {
                group.candidates[ob_idx].push(entry_pos);
            }
        }
    }

    let mut selected: Option<(&str, Vec<usize>)> = None;
    let mut best_failure: Option<(usize, &SubjectGroup<'_>, Option<usize>)> = None;

    for group in &groups {
        let missing_count = group.candidates.iter().filter(|c| c.is_empty()).count();
        if missing_count == 0 {
            if policy.require_distinct_runs {
                match match_distinct_witnesses(&group.candidates) {
                    Ok(assigned) => {
                        selected = Some((group.candidate_tree, assigned));
                        break;
                    }
                    Err(max_distinct) => {
                        let score = k;
                        if best_failure
                            .as_ref()
                            .is_none_or(|(prev, _, _)| score > *prev)
                        {
                            best_failure = Some((score, group, Some(max_distinct)));
                        }
                    }
                }
            } else {
                let assigned: Vec<usize> = group.candidates.iter().map(|c| c[0]).collect();
                selected = Some((group.candidate_tree, assigned));
                break;
            }
        } else {
            let covered = k - missing_count;
            if best_failure
                .as_ref()
                .is_none_or(|(prev, _, _)| covered > *prev)
            {
                best_failure = Some((covered, group, None));
            }
        }
    }

    let Some((candidate_tree, assigned)) = selected else {
        let detail = if snap.entries.is_empty() {
            format!(
                "no subject group satisfies quorum policy (ledger is empty, size={})",
                snap.head.size
            )
        } else if groups.is_empty() {
            format!(
                "no ledger entries match pinned candidate_tree/base_head (checked {} entries)",
                snap.entries.len()
            )
        } else if let Some((_, group, Some(max_distinct))) = best_failure {
            format!(
                "no subject group satisfies quorum policy (checked {} entries across {} subject groups; candidate_tree={} latest entry #{} matched all {k} obligations individually but only {max_distinct}/{k} could be assigned distinct runs)",
                snap.entries.len(),
                groups.len(),
                group.candidate_tree,
                group.newest_entry_index
            )
        } else if let Some((covered, group, None)) = best_failure {
            let missing: Vec<String> = policy
                .obligations
                .iter()
                .enumerate()
                .filter(|(idx, _)| group.candidates[*idx].is_empty())
                .take(5)
                .map(|(_, ob)| quote_untrusted(&ob.id))
                .collect();
            let total_missing = k - covered;
            let extra = total_missing.saturating_sub(5);
            let suffix = if extra > 0 {
                format!(" (+{extra} more)")
            } else {
                String::new()
            };
            format!(
                "no subject group satisfies quorum policy (checked {} entries across {} subject groups; closest candidate_tree={} latest entry #{} satisfied {covered}/{k} obligations, missing: {}{})",
                snap.entries.len(),
                groups.len(),
                group.candidate_tree,
                group.newest_entry_index,
                missing.join(", "),
                suffix
            )
        } else {
            format!(
                "no subject group satisfies quorum policy (checked {} entries)",
                snap.entries.len()
            )
        };
        return Err(LedgerError::Policy(detail));
    };

    let witnesses: Vec<QuorumWitnessEntry> = policy
        .obligations
        .iter()
        .zip(assigned.iter())
        .map(|(ob, &entry_pos)| {
            let entry = &snap.entries[entry_pos];
            QuorumWitnessEntry {
                obligation_id: ob.id.clone(),
                receipt: entry.to_receipt_value(),
                inclusion: InclusionBundle {
                    schema: INCLUSION_PROOF_SCHEMA.to_owned(),
                    index: entry.index,
                    leaf_hash: entry.leaf_hash.clone(),
                    head: snap.head.clone(),
                    proof: entry.inclusion_proof.clone(),
                },
            }
        })
        .collect();

    let bundle = QuorumBundle {
        schema: QUORUM_BUNDLE_SCHEMA.to_owned(),
        candidate_tree: candidate_tree.to_owned(),
        head: snap.head.clone(),
        consistency: snap.consistency.clone(),
        witnesses,
    };

    let evaluation = evaluate_quorum_bundle_policy(
        &bundle,
        Some(&snap.head),
        snap.earlier_head.as_ref(),
        policy,
    )?;
    if !evaluation.admitted {
        return Err(LedgerError::Integrity(
            "selected quorum witnesses failed bundle policy self-verification".to_owned(),
        ));
    }

    Ok(LedgerQuorumOutcome {
        head: snap.head.clone(),
        consistency_verified: evaluation.verified.consistency_verified,
        earlier_head: evaluation.verified.earlier_head.clone(),
        candidate_tree: bundle.candidate_tree.clone(),
        bundle,
        evaluation,
    })
}

#[cfg(unix)]
pub(crate) fn evaluate_and_export_ledger_quorum_inner(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &QuorumPolicy,
    export_bundle_path: Option<&Path>,
    fault: BundleWriteFault,
) -> Result<LedgerQuorumOutcome, LedgerError> {
    use nix::sys::stat::fstat;
    use nix::unistd::geteuid;

    policy.validate()?;
    let ledger_handle = open_ledger_unlocked(dir)?;
    let ledger_dev = ledger_handle.dev;
    let ledger_ino = ledger_handle.ino;
    let ledger_path = ledger_handle.path.clone();

    // Validate and lock any export parent directory BEFORE locking the ledger
    // (same global lock order as `write_checkpoint_inner` and
    // `evaluate_and_export_ledger_policy_inner`: parent exclusive -> ledger shared).
    let export_target = if let Some(out_path) = export_bundle_path {
        let (out_norm, out_parent, out_leaf) = split_regular_file_path(out_path)?;
        let euid = geteuid().as_raw();
        let parent_file = open_parent_dir(&out_parent)?;
        let parent_stat = fstat(&parent_file).map_err(|errno| LedgerError::Io {
            context: out_parent.display().to_string(),
            source: std::io::Error::from(errno),
        })?;
        verify_private_unix_stat(
            parent_stat.st_uid,
            super::unix_stat_mode(&parent_stat),
            euid,
            &out_parent.display().to_string(),
        )?;
        if is_same_or_descendant_fd(
            &parent_file,
            ledger_dev,
            ledger_ino,
            &out_parent.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "refusing to write quorum bundle {} inside ledger directory {}",
                out_norm.display(),
                ledger_path.display()
            )));
        }
        acquire_lock(&parent_file, &out_parent, LockMode::Exclusive)?;
        let locked_parent = LockedParentDir {
            file: parent_file,
            path: out_parent,
        };
        Some((out_norm, out_leaf, locked_parent))
    } else {
        None
    };

    acquire_lock(&ledger_handle.file, &ledger_handle.path, LockMode::Shared)?;
    let ledger = LedgerDir {
        dir_file: ledger_handle.file,
        euid: ledger_handle.euid,
        path: ledger_handle.path,
    };
    let state = load_and_verify(&ledger, LoadMode::WithFullRecords)?;
    let snap = build_snapshot_from_verified(state, expected_earlier)?;
    let outcome = evaluate_snapshot_quorum(&snap, policy)?;

    if let Some((out_norm, out_leaf, locked_parent)) = export_target {
        let encoded = encode_quorum_bundle_bytes(&outcome.bundle)?;
        // Recheck containment against the pinned ledger inode right before
        // staging and pass the pinned identity into publication so pre-link and
        // post-link containment checks also hold across staging and `linkat`.
        if is_same_or_descendant_fd(
            &locked_parent.file,
            ledger_dev,
            ledger_ino,
            &locked_parent.path.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "refusing to write quorum bundle {} inside ledger directory {}",
                out_norm.display(),
                ledger_path.display()
            )));
        }
        publish_bytes_into_locked_parent(
            &locked_parent.file,
            &locked_parent.path,
            &out_norm,
            out_leaf.as_os_str(),
            &encoded,
            "quorum bundle",
            Some((ledger_dev, ledger_ino, &ledger_path)),
            fault,
        )?;
    }

    Ok(outcome)
}

/// Encodes `policy` as JSON fitting within [`MAX_QUORUM_POLICY_BYTES`], using
/// pretty formatting when it fits and falling back to compact JSON otherwise.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `policy` fails validation or even
/// its compact JSON encoding exceeds [`MAX_QUORUM_POLICY_BYTES`].
pub fn encode_quorum_policy_json(policy: &QuorumPolicy) -> Result<String, LedgerError> {
    policy.validate()?;
    let mut encoded = serde_json::to_string_pretty(policy)
        .map_err(|e| LedgerError::InvalidInput(format!("cannot encode quorum policy: {e}")))?;
    encoded.push('\n');
    if encoded.len() as u64 > MAX_QUORUM_POLICY_BYTES {
        encoded = serde_json::to_string(policy)
            .map_err(|e| LedgerError::InvalidInput(format!("cannot encode quorum policy: {e}")))?;
        encoded.push('\n');
    }
    if encoded.len() as u64 > MAX_QUORUM_POLICY_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "encoded quorum policy JSON exceeds maximum size of {MAX_QUORUM_POLICY_BYTES} bytes"
        )));
    }
    Ok(encoded)
}

/// Encodes `bundle` as JSON fitting within [`MAX_QUORUM_BUNDLE_BYTES`] and the
/// canonical JSON node/depth budgets enforced by [`parse_quorum_bundle`],
/// using pretty formatting when it fits and falling back to compact JSON
/// otherwise.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if encoding exceeds
/// [`MAX_QUORUM_BUNDLE_BYTES`], exceeds the canonical JSON node/depth budget,
/// or fails [`parse_quorum_bundle`] round-trip validation.
pub fn encode_quorum_bundle_json(bundle: &QuorumBundle) -> Result<String, LedgerError> {
    let mut encoded = serde_json::to_string_pretty(bundle)
        .map_err(|e| LedgerError::InvalidInput(format!("cannot encode quorum bundle: {e}")))?;
    encoded.push('\n');
    if encoded.len() as u64 > MAX_QUORUM_BUNDLE_BYTES {
        encoded = serde_json::to_string(bundle)
            .map_err(|e| LedgerError::InvalidInput(format!("cannot encode quorum bundle: {e}")))?;
        encoded.push('\n');
    }
    if encoded.len() as u64 > MAX_QUORUM_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "encoded quorum bundle exceeds maximum size of {MAX_QUORUM_BUNDLE_BYTES} bytes"
        )));
    }
    // Confirm the encoded bytes fit within the parser's canonical JSON node,
    // depth, and per-receipt budgets so exported quorum bundles always
    // round-trip cleanly across Rust and browser verifiers.
    let _ = parse_quorum_bundle(encoded.as_bytes())?;
    Ok(encoded)
}

#[cfg(unix)]
fn encode_quorum_bundle_bytes(bundle: &QuorumBundle) -> Result<Vec<u8>, LedgerError> {
    encode_quorum_bundle_json(bundle).map(String::into_bytes)
}

/// Cryptographically verifies `bundle` (via [`verify_quorum_bundle`]) and
/// atomically writes it to a new `0600` regular file inside a private (`0700`)
/// parent directory at `out_path`, without following symlinks or overwriting an
/// existing file.
///
/// When `forbidden_dir` is supplied, opens it with `O_NOFOLLOW` and refuses any
/// destination whose parent lies inside or equals `forbidden_dir`. When
/// exporting directly from a ledger quorum gate, prefer
/// [`evaluate_and_export_ledger_quorum`] so the verified ledger descriptor
/// stays pinned across verification and export.
///
/// # Errors
///
/// Returns [`LedgerError`] if `bundle` fails cryptographic verification, if
/// `out_path` already exists, is a symlink, lives in a non-private directory,
/// lies inside `forbidden_dir`, exceeds [`MAX_QUORUM_BUNDLE_BYTES`], or fails I/O.
pub fn write_quorum_bundle_file(
    out_path: &Path,
    bundle: &QuorumBundle,
    forbidden_dir: Option<&Path>,
) -> Result<(), LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (out_path, bundle, forbidden_dir);
        Err(super::unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        write_quorum_bundle_file_inner(out_path, bundle, forbidden_dir, BundleWriteFault::None)
    }
}

#[cfg(unix)]
pub(crate) fn write_quorum_bundle_file_inner(
    out_path: &Path,
    bundle: &QuorumBundle,
    forbidden_dir: Option<&Path>,
    fault: BundleWriteFault,
) -> Result<(), LedgerError> {
    use nix::sys::stat::fstat;
    use nix::unistd::geteuid;

    verify_quorum_bundle(bundle, None, None)?;
    let encoded = encode_quorum_bundle_bytes(bundle)?;

    let (norm, parent, leaf) = split_regular_file_path(out_path)?;
    let euid = geteuid().as_raw();
    let parent_file = open_parent_dir(&parent)?;
    let parent_stat = fstat(&parent_file).map_err(|errno| LedgerError::Io {
        context: parent.display().to_string(),
        source: std::io::Error::from(errno),
    })?;
    verify_private_unix_stat(
        parent_stat.st_uid,
        super::unix_stat_mode(&parent_stat),
        euid,
        &parent.display().to_string(),
    )?;

    let forbidden_pinned = forbidden_dir.map(open_ledger_unlocked).transpose()?;
    if let Some(ref forbidden_handle) = forbidden_pinned
        && is_same_or_descendant_fd(
            &parent_file,
            forbidden_handle.dev,
            forbidden_handle.ino,
            &parent.display().to_string(),
        )?
    {
        return Err(LedgerError::Path(format!(
            "refusing to write quorum bundle {} inside ledger directory {}",
            norm.display(),
            forbidden_handle.path.display()
        )));
    }

    acquire_lock(&parent_file, &parent, LockMode::Exclusive)?;
    let locked_parent = LockedParentDir {
        file: parent_file,
        path: parent,
    };
    if let Some(ref forbidden_handle) = forbidden_pinned
        && is_same_or_descendant_fd(
            &locked_parent.file,
            forbidden_handle.dev,
            forbidden_handle.ino,
            &locked_parent.path.display().to_string(),
        )?
    {
        return Err(LedgerError::Path(format!(
            "refusing to write quorum bundle {} inside ledger directory {}",
            norm.display(),
            forbidden_handle.path.display()
        )));
    }
    let forbidden_ref = forbidden_pinned
        .as_ref()
        .map(|h| (h.dev, h.ino, h.path.as_path()));
    publish_bytes_into_locked_parent(
        &locked_parent.file,
        &locked_parent.path,
        &norm,
        leaf.as_os_str(),
        &encoded,
        "quorum bundle",
        forbidden_ref,
        fault,
    )
}
