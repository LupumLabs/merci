//! Declarative release-gate policies over verified RFC 9162 audit bundles and ledgers.
//!
//! An [`AuditPolicy`] (`schema = "merci.ledger.policy.v1"`) defines deterministic,
//! monotone assurance requirements over a verified `merci.verify.receipt.v1`
//! entry: disposition (`require_passed`), append-only consistency verification
//! (`require_consistency`), Git tree/commit pins (`candidate_tree`, `base_head`),
//! manifest digest pins (`manifest_sha256`, `capture_manifest_sha256`), allowed
//! producer binary digests, allowed host platforms, duplicate-step prohibition,
//! and required executed `(suite, check)` pairs.
//!
//! Policy evaluation always verifies the cryptographic RFC 9162 inclusion (and
//! consistency) proof first before inspecting receipt claims. The executable
//! decision procedure mirrors `lean/Merci/Ledger/Policy.lean`.

use std::{collections::BTreeSet, fmt, path::Path};

use serde::{Deserialize, Serialize};

use super::{
    AuditBundle, LedgerError, LedgerHead, ReceiptDisposition, VerifiedAuditBundle,
    VerifiedReceiptRecord, VerifiedStepRecord, VerifyReceiptV1, admit_committed_receipt,
    quote_untrusted, read_regular_input, validate_git_oid_hex, validate_nonempty_token,
    validate_sha256_hex, verify_audit_bundle,
};
#[cfg(unix)]
use super::{
    LedgerDir, LoadMode, LockMode, LockedParentDir, MAX_AUDIT_BUNDLE_BYTES, acquire_lock,
    build_snapshot_from_verified, is_same_or_descendant_fd, load_and_verify, open_ledger_unlocked,
    open_parent_dir, split_regular_file_path, sync_dir_fd, unique_temp_name,
    verify_private_unix_stat,
};
use crate::verify::StepOutcome;

/// Schema identifier for declarative ledger release-gate policy files.
pub const POLICY_SCHEMA: &str = "merci.ledger.policy.v1";
/// Maximum byte size of a TOML audit policy file (64 KiB).
pub const MAX_POLICY_BYTES: u64 = 64 * 1024;
/// Maximum number of items in any allowlist or required-step list inside an [`AuditPolicy`].
pub const MAX_POLICY_LIST_LEN: usize = 256;

const fn default_true() -> bool {
    true
}

/// Allowed `(os, arch)` host platform pair inside an [`AuditPolicy`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostSpec {
    /// Host operating system token (matches `receipt.host_os`).
    pub os: String,
    /// Host architecture token (matches `receipt.host_arch`).
    pub arch: String,
}

/// Required `(suite, check)` step that must execute cleanly in the receipt trace.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RequiredStep {
    /// Suite name (matches `step.suite`).
    pub suite: String,
    /// Check identifier (matches `step.check`).
    pub check: String,
}

/// Declarative release-gate policy evaluated against verified ledger receipts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditPolicy {
    /// Must equal [`POLICY_SCHEMA`].
    pub schema: String,
    /// Require `result == "passed"` (and therefore no skips or failures). Defaults to `true`.
    #[serde(default = "default_true")]
    pub require_passed: bool,
    /// Require a cryptographically verified append-only consistency link. Defaults to `false`.
    #[serde(default)]
    pub require_consistency: bool,
    /// Reject receipts whose trace contains duplicate `(suite, check)` pairs. Defaults to `false`.
    #[serde(default)]
    pub forbid_duplicate_steps: bool,
    /// Optional exact 40- or 64-hex Git candidate tree OID pin.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub candidate_tree: Option<String>,
    /// Optional exact 40- or 64-hex Git base commit OID pin.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_head: Option<String>,
    /// Optional exact 64-hex `verify.toml` SHA-256 digest pin.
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

impl AuditPolicy {
    /// Validates schema, hex/token syntax, list bounds, and uniqueness invariants.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::InvalidInput`] if any field violates policy constraints.
    pub fn validate(&self) -> Result<(), LedgerError> {
        if self.schema != POLICY_SCHEMA {
            return Err(LedgerError::InvalidInput(format!(
                "unsupported policy schema {}, expected `{POLICY_SCHEMA}`",
                quote_untrusted(&self.schema)
            )));
        }
        if let Some(tree) = &self.candidate_tree {
            validate_git_oid_hex(tree, "policy.candidate_tree")?;
        }
        if let Some(base) = &self.base_head {
            validate_git_oid_hex(base, "policy.base_head")?;
        }
        if let Some(manifest) = &self.manifest_sha256 {
            validate_sha256_hex(manifest, "policy.manifest_sha256")?;
        }
        if let Some(capture) = &self.capture_manifest_sha256
            && capture != "unused"
        {
            validate_sha256_hex(capture, "policy.capture_manifest_sha256")?;
        }

        if self.allowed_producers.len() > MAX_POLICY_LIST_LEN {
            return Err(LedgerError::InvalidInput(format!(
                "policy.allowed_producers exceeds maximum of {MAX_POLICY_LIST_LEN} entries"
            )));
        }
        let mut seen_producers = BTreeSet::new();
        for (idx, producer) in self.allowed_producers.iter().enumerate() {
            validate_sha256_hex(producer, &format!("policy.allowed_producers[{idx}]"))?;
            if !seen_producers.insert(producer.as_str()) {
                return Err(LedgerError::InvalidInput(format!(
                    "policy.allowed_producers contains duplicate digest {}",
                    quote_untrusted(producer)
                )));
            }
        }

        if self.allowed_hosts.len() > MAX_POLICY_LIST_LEN {
            return Err(LedgerError::InvalidInput(format!(
                "policy.allowed_hosts exceeds maximum of {MAX_POLICY_LIST_LEN} entries"
            )));
        }
        let mut seen_hosts = BTreeSet::new();
        for (idx, host) in self.allowed_hosts.iter().enumerate() {
            validate_nonempty_token(&host.os, &format!("policy.allowed_hosts[{idx}].os"))?;
            validate_nonempty_token(&host.arch, &format!("policy.allowed_hosts[{idx}].arch"))?;
            if !seen_hosts.insert((host.os.as_str(), host.arch.as_str())) {
                return Err(LedgerError::InvalidInput(format!(
                    "policy.allowed_hosts contains duplicate host {}/{}",
                    quote_untrusted(&host.os),
                    quote_untrusted(&host.arch)
                )));
            }
        }

        if self.required_steps.len() > MAX_POLICY_LIST_LEN {
            return Err(LedgerError::InvalidInput(format!(
                "policy.required_steps exceeds maximum of {MAX_POLICY_LIST_LEN} entries"
            )));
        }
        let mut seen_steps = BTreeSet::new();
        for (idx, step) in self.required_steps.iter().enumerate() {
            validate_nonempty_token(&step.suite, &format!("policy.required_steps[{idx}].suite"))?;
            validate_nonempty_token(&step.check, &format!("policy.required_steps[{idx}].check"))?;
            if !seen_steps.insert((step.suite.as_str(), step.check.as_str())) {
                return Err(LedgerError::InvalidInput(format!(
                    "policy.required_steps contains duplicate step {}:{}",
                    quote_untrusted(&step.suite),
                    quote_untrusted(&step.check)
                )));
            }
        }
        Ok(())
    }

    /// Returns a copy of this policy tightened with optional CLI Git OID pins.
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
                        "candidate_tree override {} conflicts with policy pin {}",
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
                        "base_head override {} conflicts with policy pin {}",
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

/// One concrete policy predicate violated by a verified receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PolicyViolation {
    /// Policy requires `result == "passed"` (and no skips), but the receipt had another disposition.
    NotPassed {
        /// Actual receipt disposition.
        actual: ReceiptDisposition,
    },
    /// Policy requires a verified append-only consistency proof, but none was verified.
    ConsistencyNotVerified,
    /// Receipt `candidate_tree` disagreed with `policy.candidate_tree`.
    CandidateTreeMismatch {
        /// Pinned candidate tree OID.
        expected: String,
        /// Observed receipt candidate tree OID.
        actual: String,
    },
    /// Receipt `base_head` disagreed with `policy.base_head`.
    BaseHeadMismatch {
        /// Pinned base commit OID.
        expected: String,
        /// Observed receipt base commit OID.
        actual: String,
    },
    /// Receipt `manifest_sha256` disagreed with `policy.manifest_sha256`.
    ManifestSha256Mismatch {
        /// Pinned manifest SHA-256.
        expected: String,
        /// Observed receipt manifest SHA-256.
        actual: String,
    },
    /// Receipt `capture_manifest_sha256` disagreed with `policy.capture_manifest_sha256`.
    CaptureManifestSha256Mismatch {
        /// Pinned capture manifest digest or `"unused"`.
        expected: String,
        /// Observed receipt capture manifest digest or `"unused"`.
        actual: String,
    },
    /// Receipt `producer_sha256` was not present in `policy.allowed_producers`.
    ProducerNotAllowed {
        /// Observed producer digest.
        actual: String,
    },
    /// Receipt `(host_os, host_arch)` was not present in `policy.allowed_hosts`.
    HostNotAllowed {
        /// Observed host OS.
        host_os: String,
        /// Observed host architecture.
        host_arch: String,
    },
    /// Policy forbids duplicate `(suite, check)` rows, and this pair appeared more than once.
    DuplicateStep {
        /// Duplicated suite name.
        suite: String,
        /// Duplicated check identifier.
        check: String,
    },
    /// Required `(suite, check)` was absent from the receipt step trace.
    MissingRequiredStep {
        /// Missing suite name.
        suite: String,
        /// Missing check identifier.
        check: String,
    },
    /// Required `(suite, check)` appeared in the receipt trace with a non-executed outcome.
    RequiredStepNotExecuted {
        /// Required suite name.
        suite: String,
        /// Required check identifier.
        check: String,
        /// First non-executed outcome observed for this `(suite, check)`.
        outcome: StepOutcome,
    },
}

impl fmt::Display for PolicyViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotPassed { actual } => {
                write!(f, "receipt disposition is `{actual}`, expected `passed`")
            }
            Self::ConsistencyNotVerified => {
                write!(f, "append-only consistency was not verified")
            }
            Self::CandidateTreeMismatch { expected, actual } => write!(
                f,
                "candidate_tree {} does not match pinned {}",
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::BaseHeadMismatch { expected, actual } => write!(
                f,
                "base_head {} does not match pinned {}",
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::ManifestSha256Mismatch { expected, actual } => write!(
                f,
                "manifest_sha256 {} does not match pinned {}",
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::CaptureManifestSha256Mismatch { expected, actual } => write!(
                f,
                "capture_manifest_sha256 {} does not match pinned {}",
                quote_untrusted(actual),
                quote_untrusted(expected)
            ),
            Self::ProducerNotAllowed { actual } => write!(
                f,
                "producer_sha256 {} is not in allowed_producers",
                quote_untrusted(actual)
            ),
            Self::HostNotAllowed { host_os, host_arch } => write!(
                f,
                "host {}/{} is not in allowed_hosts",
                quote_untrusted(host_os),
                quote_untrusted(host_arch)
            ),
            Self::DuplicateStep { suite, check } => write!(
                f,
                "duplicate step {}:{} is forbidden by policy",
                quote_untrusted(suite),
                quote_untrusted(check)
            ),
            Self::MissingRequiredStep { suite, check } => write!(
                f,
                "missing required step {}:{}",
                quote_untrusted(suite),
                quote_untrusted(check)
            ),
            Self::RequiredStepNotExecuted {
                suite,
                check,
                outcome,
            } => write!(
                f,
                "required step {}:{} had outcome `{}` instead of `executed`",
                quote_untrusted(suite),
                quote_untrusted(check),
                step_outcome_str(*outcome)
            ),
        }
    }
}

const fn step_outcome_str(outcome: StepOutcome) -> &'static str {
    match outcome {
        StepOutcome::Executed => "executed",
        StepOutcome::Failed => "failed",
        StepOutcome::Skipped => "skipped",
        StepOutcome::Blocked => "blocked",
    }
}

/// Complete deterministic outcome of evaluating an [`AuditPolicy`] against a
/// cryptographically verified [`AuditBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PolicyEvaluation {
    /// `true` if and only if `violations.is_empty()`.
    pub admitted: bool,
    /// Cryptographically verified bundle summary.
    pub verified: VerifiedAuditBundle,
    /// Ordered list of all violated policy predicates (empty when `admitted` is `true`).
    pub violations: Vec<PolicyViolation>,
}

/// Result of gating a live ledger directory against an [`AuditPolicy`].
///
/// Always carries a cryptographically self-verified [`AuditBundle`] for the
/// latest ledger entry satisfying the policy; if no entry satisfies the policy,
/// [`evaluate_ledger_policy`] returns [`LedgerError::Policy`] instead.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerGateOutcome {
    /// Verified committed head of the ledger.
    pub head: LedgerHead,
    /// Whether append-only consistency from `earlier_head` was verified.
    pub consistency_verified: bool,
    /// Earlier pinned checkpoint head, when supplied.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earlier_head: Option<LedgerHead>,
    /// Total number of entries in the ledger that satisfied the policy.
    pub matched_entries: usize,
    /// Self-contained RFC 9162 audit bundle for the selected latest matching entry.
    pub bundle: AuditBundle,
    /// Policy evaluation attestation for `bundle` (always `admitted == true`).
    pub evaluation: PolicyEvaluation,
}

/// Parses and validates an [`AuditPolicy`] from TOML text.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if the input exceeds [`MAX_POLICY_BYTES`],
/// fails TOML decoding (including unknown fields), or fails [`AuditPolicy::validate`].
pub fn parse_audit_policy(toml_text: &str) -> Result<AuditPolicy, LedgerError> {
    if toml_text.len() as u64 > MAX_POLICY_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "policy exceeds maximum size of {MAX_POLICY_BYTES} bytes"
        )));
    }
    let policy: AuditPolicy = toml::from_str(toml_text).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid policy TOML: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    policy.validate()?;
    Ok(policy)
}

/// Reads, parses, and validates an [`AuditPolicy`] from a regular non-symlink file.
///
/// # Errors
///
/// Returns [`LedgerError::Path`], [`LedgerError::Io`], or [`LedgerError::InvalidInput`]
/// if the file is a symlink, exceeds [`MAX_POLICY_BYTES`], is not valid UTF-8, or
/// fails [`parse_audit_policy`].
pub fn read_audit_policy_file(path: &Path) -> Result<AuditPolicy, LedgerError> {
    let bytes = read_regular_input(path, MAX_POLICY_BYTES)?;
    let text = std::str::from_utf8(&bytes).map_err(|_| {
        LedgerError::InvalidInput(format!("policy file {} is not valid UTF-8", path.display()))
    })?;
    parse_audit_policy(text)
}

struct ReceiptView<'a> {
    result: ReceiptDisposition,
    skip_lean: bool,
    skip_cache_get: bool,
    candidate_tree: &'a str,
    base_head: &'a str,
    manifest_sha256: &'a str,
    capture_manifest_sha256: &'a str,
    producer_sha256: &'a str,
    host_os: &'a str,
    host_arch: &'a str,
}

fn evaluate_receipt_fields<'a, I>(
    view: &ReceiptView<'a>,
    steps: I,
    consistency_verified: bool,
    policy: &AuditPolicy,
) -> Vec<PolicyViolation>
where
    I: IntoIterator<Item = (&'a str, &'a str, StepOutcome)> + Clone,
{
    let mut violations = Vec::new();
    if policy.require_passed
        && (view.result != ReceiptDisposition::Passed || view.skip_lean || view.skip_cache_get)
    {
        violations.push(PolicyViolation::NotPassed {
            actual: view.result,
        });
    }
    if policy.require_consistency && !consistency_verified {
        violations.push(PolicyViolation::ConsistencyNotVerified);
    }
    if let Some(expected) = &policy.candidate_tree
        && view.candidate_tree != expected
    {
        violations.push(PolicyViolation::CandidateTreeMismatch {
            expected: expected.clone(),
            actual: view.candidate_tree.to_owned(),
        });
    }
    if let Some(expected) = &policy.base_head
        && view.base_head != expected
    {
        violations.push(PolicyViolation::BaseHeadMismatch {
            expected: expected.clone(),
            actual: view.base_head.to_owned(),
        });
    }
    if let Some(expected) = &policy.manifest_sha256
        && view.manifest_sha256 != expected
    {
        violations.push(PolicyViolation::ManifestSha256Mismatch {
            expected: expected.clone(),
            actual: view.manifest_sha256.to_owned(),
        });
    }
    if let Some(expected) = &policy.capture_manifest_sha256
        && view.capture_manifest_sha256 != expected
    {
        violations.push(PolicyViolation::CaptureManifestSha256Mismatch {
            expected: expected.clone(),
            actual: view.capture_manifest_sha256.to_owned(),
        });
    }
    if !policy.allowed_producers.is_empty()
        && !policy
            .allowed_producers
            .iter()
            .any(|p| p == view.producer_sha256)
    {
        violations.push(PolicyViolation::ProducerNotAllowed {
            actual: view.producer_sha256.to_owned(),
        });
    }
    if !policy.allowed_hosts.is_empty()
        && !policy
            .allowed_hosts
            .iter()
            .any(|h| h.os == view.host_os && h.arch == view.host_arch)
    {
        violations.push(PolicyViolation::HostNotAllowed {
            host_os: view.host_os.to_owned(),
            host_arch: view.host_arch.to_owned(),
        });
    }
    if policy.forbid_duplicate_steps {
        let mut seen = BTreeSet::new();
        let mut reported = BTreeSet::new();
        for (suite, check, _) in steps.clone() {
            if !seen.insert((suite, check)) && reported.insert((suite, check)) {
                violations.push(PolicyViolation::DuplicateStep {
                    suite: suite.to_owned(),
                    check: check.to_owned(),
                });
            }
        }
    }
    for req in &policy.required_steps {
        let mut found = false;
        let mut first_bad: Option<StepOutcome> = None;
        for (suite, check, outcome) in steps.clone() {
            if suite == req.suite && check == req.check {
                found = true;
                if outcome != StepOutcome::Executed && first_bad.is_none() {
                    first_bad = Some(outcome);
                }
            }
        }
        if !found {
            violations.push(PolicyViolation::MissingRequiredStep {
                suite: req.suite.clone(),
                check: req.check.clone(),
            });
        } else if let Some(outcome) = first_bad {
            violations.push(PolicyViolation::RequiredStepNotExecuted {
                suite: req.suite.clone(),
                check: req.check.clone(),
                outcome,
            });
        }
    }
    violations
}

pub(super) fn evaluate_parsed_receipt(
    receipt: &VerifyReceiptV1,
    consistency_verified: bool,
    policy: &AuditPolicy,
) -> Vec<PolicyViolation> {
    let view = ReceiptView {
        result: receipt.result,
        skip_lean: receipt.skip_lean,
        skip_cache_get: receipt.skip_cache_get,
        candidate_tree: &receipt.candidate_tree,
        base_head: &receipt.base_head,
        manifest_sha256: &receipt.manifest_sha256,
        capture_manifest_sha256: &receipt.capture_manifest_sha256,
        producer_sha256: &receipt.producer_sha256,
        host_os: &receipt.host_os,
        host_arch: &receipt.host_arch,
    };
    let steps = receipt.steps.iter().map(|s| {
        (
            s.suite.as_str(),
            s.check.as_str(),
            StepOutcome::from(s.outcome),
        )
    });
    evaluate_receipt_fields(&view, steps, consistency_verified, policy)
}

pub(super) fn evaluate_record(
    record: &VerifiedReceiptRecord,
    consistency_verified: bool,
    policy: &AuditPolicy,
) -> Vec<PolicyViolation> {
    let view = ReceiptView {
        result: record.result,
        skip_lean: record.skip_lean,
        skip_cache_get: record.skip_cache_get,
        candidate_tree: &record.candidate_tree,
        base_head: &record.base_head,
        manifest_sha256: &record.manifest_sha256,
        capture_manifest_sha256: &record.capture_manifest_sha256,
        producer_sha256: &record.producer_sha256,
        host_os: &record.host_os,
        host_arch: &record.host_arch,
    };
    let steps = record
        .steps
        .iter()
        .map(|s: &VerifiedStepRecord| (s.suite.as_str(), s.check.as_str(), s.outcome));
    evaluate_receipt_fields(&view, steps, consistency_verified, policy)
}

/// Evaluates every predicate in `policy` against an already-verified
/// [`VerifiedReceiptRecord`] from a [`super::LedgerSnapshot`], returning all
/// violated rules without short-circuiting.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `policy` fails [`AuditPolicy::validate`].
pub fn evaluate_record_policy(
    record: &VerifiedReceiptRecord,
    consistency_verified: bool,
    policy: &AuditPolicy,
) -> Result<Vec<PolicyViolation>, LedgerError> {
    policy.validate()?;
    Ok(evaluate_record(record, consistency_verified, policy))
}

/// Cryptographically verifies `bundle` against optional pinned checkpoints and
/// evaluates every predicate in `policy`.
///
/// Cryptographic verification always runs first via [`verify_audit_bundle`]; a
/// forged proof or invalid receipt fails with [`LedgerError`] rather than a
/// [`PolicyEvaluation`]. When the proof is valid, every violated policy rule is
/// collected in [`PolicyEvaluation::violations`] without short-circuiting.
///
/// # Errors
///
/// Returns [`LedgerError`] if `policy` is invalid or `bundle` fails cryptographic
/// verification.
pub fn evaluate_audit_bundle_policy(
    bundle: &AuditBundle,
    expected_head: Option<&LedgerHead>,
    expected_earlier: Option<&LedgerHead>,
    policy: &AuditPolicy,
) -> Result<PolicyEvaluation, LedgerError> {
    policy.validate()?;
    let verified = verify_audit_bundle(bundle, expected_head, expected_earlier)?;
    let receipt_bytes = serde_json::to_vec(&bundle.receipt).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "cannot serialize embedded receipt: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    let (_, receipt, _) = admit_committed_receipt(&receipt_bytes)?;
    let violations = evaluate_parsed_receipt(&receipt, verified.consistency_verified, policy);
    Ok(PolicyEvaluation {
        admitted: violations.is_empty(),
        verified,
        violations,
    })
}

/// Verifies a ledger directory (and optional earlier checkpoint) and selects the
/// latest committed receipt satisfying `policy`, returning its self-verified
/// [`AuditBundle`] and [`PolicyEvaluation`].
///
/// # Errors
///
/// Returns [`LedgerError::Policy`] if the ledger verifies cryptographically but
/// contains zero entries satisfying `policy`. Returns other [`LedgerError`]
/// variants on policy syntax errors, path/permission violations, integrity
/// failures, or checkpoint rollbacks/equivocation.
pub fn evaluate_ledger_policy(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &AuditPolicy,
) -> Result<LedgerGateOutcome, LedgerError> {
    evaluate_and_export_ledger_policy(dir, expected_earlier, policy, None)
}

/// Verifies a ledger directory (and optional earlier checkpoint), selects the
/// latest committed receipt satisfying `policy`, and optionally writes its
/// self-verified [`AuditBundle`] atomically to `export_bundle_path` while
/// holding the verified ledger directory descriptor pinned.
///
/// When `export_bundle_path` is `Some`, its parent directory must be private
/// (`0700`, owned by the current user) and disjoint from the pinned ledger
/// directory descriptor (even if `dir` is renamed or replaced concurrently).
///
/// # Errors
///
/// Returns [`LedgerError::Policy`] if the ledger verifies cryptographically but
/// contains zero entries satisfying `policy`. Returns other [`LedgerError`]
/// variants on policy syntax errors, path/permission violations, integrity
/// failures, checkpoint rollbacks/equivocation, or export errors.
pub fn evaluate_and_export_ledger_policy(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &AuditPolicy,
    export_bundle_path: Option<&Path>,
) -> Result<LedgerGateOutcome, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, expected_earlier, policy, export_bundle_path);
        Err(super::unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        evaluate_and_export_ledger_policy_inner(
            dir,
            expected_earlier,
            policy,
            export_bundle_path,
            BundleWriteFault::None,
        )
    }
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BundleWriteFault {
    None,
    #[cfg(test)]
    SubstituteTempFile,
    #[cfg(test)]
    ReplaceLedgerPathBeforeExport,
    #[cfg(test)]
    RelocateParentInsideLedgerBeforeLink,
    #[cfg(test)]
    RelocateParentInsideLedgerAfterLink,
    #[cfg(test)]
    FailContainmentCheckBeforeLink,
    #[cfg(test)]
    FailContainmentCheckAfterLink,
    #[cfg(test)]
    FailDirSyncAfterLink,
}

#[cfg(unix)]
pub(crate) fn evaluate_and_export_ledger_policy_inner(
    dir: &Path,
    expected_earlier: Option<&LedgerHead>,
    policy: &AuditPolicy,
    export_bundle_path: Option<&Path>,
    fault: BundleWriteFault,
) -> Result<LedgerGateOutcome, LedgerError> {
    use nix::sys::stat::fstat;
    use nix::unistd::geteuid;

    policy.validate()?;
    let ledger_handle = open_ledger_unlocked(dir)?;
    let ledger_dev = ledger_handle.dev;
    let ledger_ino = ledger_handle.ino;
    let ledger_path = ledger_handle.path.clone();

    // Validate and lock any export parent directory BEFORE locking the ledger
    // (same global lock order as `write_checkpoint_inner`: parent exclusive ->
    // ledger shared) and verify disjointness against the pinned ledger inode.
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
                "refusing to write audit bundle {} inside ledger directory {}",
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

    let mut matched_entries = 0usize;
    let mut selected: Option<&VerifiedReceiptRecord> = None;
    let mut closest_candidate: Option<(&VerifiedReceiptRecord, Vec<PolicyViolation>)> = None;

    for entry in snap.entries.iter().rev() {
        let violations = evaluate_record(entry, snap.consistency_verified, policy);
        if violations.is_empty() {
            matched_entries += 1;
            if selected.is_none() {
                selected = Some(entry);
            }
        } else if selected.is_none() {
            let tree_matches = policy
                .candidate_tree
                .as_deref()
                .is_some_and(|tree| entry.candidate_tree == tree);
            match &closest_candidate {
                None => closest_candidate = Some((entry, violations)),
                Some((prev, _)) => {
                    let prev_tree_matches = policy
                        .candidate_tree
                        .as_deref()
                        .is_some_and(|tree| prev.candidate_tree == tree);
                    if tree_matches && !prev_tree_matches {
                        closest_candidate = Some((entry, violations));
                    }
                }
            }
        }
    }

    let Some(entry) = selected else {
        let detail = match closest_candidate {
            None => format!(
                "no ledger entry satisfies policy (ledger is empty, size={})",
                snap.head.size
            ),
            Some((cand, violations)) => {
                let summary: Vec<String> =
                    violations.iter().take(5).map(ToString::to_string).collect();
                let extra = violations.len().saturating_sub(5);
                let suffix = if extra > 0 {
                    format!(" (+{extra} more)")
                } else {
                    String::new()
                };
                format!(
                    "no ledger entry satisfies policy (checked {} entries; latest candidate #{} run_id={} failed: {}{})",
                    snap.entries.len(),
                    cand.index,
                    cand.run_id,
                    summary.join("; "),
                    suffix
                )
            }
        };
        return Err(LedgerError::Policy(detail));
    };

    let bundle = entry.to_audit_bundle(&snap.head, snap.consistency.as_ref());
    let evaluation =
        evaluate_audit_bundle_policy(&bundle, Some(&snap.head), expected_earlier, policy)?;
    if !evaluation.admitted {
        return Err(LedgerError::Integrity(
            "selected ledger entry failed bundle policy self-verification".to_owned(),
        ));
    }

    #[cfg(test)]
    if fault == BundleWriteFault::ReplaceLedgerPathBeforeExport {
        // Test hook: move the original ledger directory aside, place an empty
        // decoy at `dir`, and relocate the export parent inside the original
        // verified ledger so any pathname reopen of `dir` would miss the true inode.
        if let Some(parent) = dir.parent() {
            let moved = parent.join(".moved-verified-ledger");
            let _ = std::fs::rename(dir, &moved);
            let _ = std::fs::create_dir(dir);
            if let Some((_, _, ref locked_parent)) = export_target {
                let nested = moved.join(".relocated-export-parent");
                let _ = std::fs::rename(&locked_parent.path, &nested);
            }
        }
    }

    if let Some((out_norm, out_leaf, locked_parent)) = export_target {
        // Recheck containment against the pinned ledger inode right before
        // publishing in case the parent directory was relocated mid-flight.
        if is_same_or_descendant_fd(
            &locked_parent.file,
            ledger_dev,
            ledger_ino,
            &locked_parent.path.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "refusing to write audit bundle {} inside ledger directory {}",
                out_norm.display(),
                ledger_path.display()
            )));
        }
        publish_bundle_into_locked_parent(
            &locked_parent.file,
            &locked_parent.path,
            &out_norm,
            out_leaf.as_os_str(),
            &bundle,
            Some((ledger_dev, ledger_ino, &ledger_path)),
            fault,
        )?;
    }

    Ok(LedgerGateOutcome {
        head: snap.head,
        consistency_verified: snap.consistency_verified,
        earlier_head: evaluation.verified.earlier_head.clone(),
        matched_entries,
        bundle,
        evaluation,
    })
}

#[cfg(unix)]
fn encode_audit_bundle_bytes(bundle: &AuditBundle) -> Result<Vec<u8>, LedgerError> {
    let mut encoded = serde_json::to_vec_pretty(bundle)
        .map_err(|e| LedgerError::InvalidInput(format!("cannot encode audit bundle: {e}")))?;
    encoded.push(b'\n');
    if encoded.len() as u64 > MAX_AUDIT_BUNDLE_BYTES {
        encoded = serde_json::to_vec(bundle)
            .map_err(|e| LedgerError::InvalidInput(format!("cannot encode audit bundle: {e}")))?;
        encoded.push(b'\n');
    }
    if encoded.len() as u64 > MAX_AUDIT_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "encoded audit bundle exceeds maximum size of {MAX_AUDIT_BUNDLE_BYTES} bytes"
        )));
    }
    Ok(encoded)
}

#[cfg(unix)]
#[allow(clippy::unnecessary_cast)]
fn stat_id(st: &nix::sys::stat::FileStat) -> (u64, u64) {
    (st.st_dev as u64, st.st_ino as u64)
}

#[cfg(unix)]
enum CleanupOutcome {
    Removed,
    AlreadyGoneOrReplaced,
    Failed(std::io::Error),
}

#[cfg(unix)]
fn cleanup_exact_inode(
    parent_file: &std::fs::File,
    name: &std::ffi::OsStr,
    expected_id: (u64, u64),
) -> CleanupOutcome {
    use nix::errno::Errno;
    use nix::fcntl::AtFlags;
    use nix::sys::stat::fstatat;
    use nix::unistd::{UnlinkatFlags, unlinkat};

    match fstatat(parent_file, name, AtFlags::AT_SYMLINK_NOFOLLOW) {
        Ok(st) if stat_id(&st) == expected_id => {
            match unlinkat(parent_file, name, UnlinkatFlags::NoRemoveDir) {
                Ok(()) | Err(Errno::ENOENT) => CleanupOutcome::Removed,
                Err(errno) => CleanupOutcome::Failed(std::io::Error::from(errno)),
            }
        }
        Ok(_) | Err(Errno::ENOENT) => CleanupOutcome::AlreadyGoneOrReplaced,
        Err(errno) => CleanupOutcome::Failed(std::io::Error::from(errno)),
    }
}

#[cfg(unix)]
fn cleanup_note(outcome: CleanupOutcome, path_display: std::path::Display<'_>) -> String {
    match outcome {
        CleanupOutcome::Removed => format!(" (cleaned up {path_display})"),
        CleanupOutcome::AlreadyGoneOrReplaced => String::new(),
        CleanupOutcome::Failed(err) => {
            format!(" (cleanup of {path_display} also failed: {err}; file may remain)")
        }
    }
}

#[cfg(unix)]
fn publish_bundle_into_locked_parent(
    parent_file: &std::fs::File,
    parent_path: &Path,
    out_norm: &Path,
    leaf: &std::ffi::OsStr,
    bundle: &AuditBundle,
    forbidden: Option<(u64, u64, &Path)>,
    fault: BundleWriteFault,
) -> Result<(), LedgerError> {
    let encoded = encode_audit_bundle_bytes(bundle)?;
    publish_bytes_into_locked_parent(
        parent_file,
        parent_path,
        out_norm,
        leaf,
        &encoded,
        "audit bundle",
        forbidden,
        fault,
    )
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
pub(super) fn publish_bytes_into_locked_parent(
    parent_file: &std::fs::File,
    parent_path: &Path,
    out_norm: &Path,
    leaf: &std::ffi::OsStr,
    encoded: &[u8],
    artifact_label: &str,
    forbidden: Option<(u64, u64, &Path)>,
    fault: BundleWriteFault,
) -> Result<(), LedgerError> {
    use std::io::Write as _;

    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat};
    use nix::sys::stat::{Mode, fstat, fstatat};
    use nix::unistd::{UnlinkatFlags, linkat, unlinkat};

    let tmp_name = unique_temp_name("bundle");
    let tmp_fd = openat(
        parent_file,
        tmp_name.as_str(),
        OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::from_bits_truncate(0o600),
    )
    .map_err(|errno| LedgerError::Io {
        context: parent_path.join(&tmp_name).display().to_string(),
        source: std::io::Error::from(errno),
    })?;
    let mut tmp_file = std::fs::File::from(tmp_fd);
    let tmp_st = fstat(&tmp_file).map_err(|errno| LedgerError::Io {
        context: parent_path.join(&tmp_name).display().to_string(),
        source: std::io::Error::from(errno),
    })?;
    let tmp_id = stat_id(&tmp_st);

    let write_res = (|| -> Result<(), LedgerError> {
        tmp_file
            .write_all(encoded)
            .map_err(|source| LedgerError::Io {
                context: out_norm.display().to_string(),
                source,
            })?;
        tmp_file.sync_all().map_err(|source| LedgerError::Io {
            context: out_norm.display().to_string(),
            source,
        })?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = unlinkat(parent_file, tmp_name.as_str(), UnlinkatFlags::NoRemoveDir);
        return Err(err);
    }

    #[cfg(test)]
    if fault == BundleWriteFault::SubstituteTempFile {
        // Test hook: simulate a concurrent same-UID substitution of `tmp_name`
        // before `linkat` publishes it.
        let _ = unlinkat(parent_file, tmp_name.as_str(), UnlinkatFlags::NoRemoveDir);
        let decoy_fd = openat(
            parent_file,
            tmp_name.as_str(),
            OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::from_bits_truncate(0o600),
        )
        .map_err(|errno| LedgerError::Io {
            context: parent_path.join(&tmp_name).display().to_string(),
            source: std::io::Error::from(errno),
        })?;
        let mut decoy = std::fs::File::from(decoy_fd);
        let _ = decoy.write_all(b"{\"forged\":true}\n");
    }

    #[cfg(test)]
    if fault == BundleWriteFault::RelocateParentInsideLedgerBeforeLink
        && let Some((_, _, forb_path)) = forbidden
    {
        // Test hook: relocate the locked export parent inside `forb_path`
        // after staging/fsyncing `tmp_name` and immediately before `linkat`.
        let nested = forb_path.join(".relocated-before-link");
        let _ = std::fs::rename(parent_path, &nested);
    }

    // Recheck containment against the pinned forbidden ledger inode right
    // after staging and immediately before `linkat`. Handle traversal errors
    // alongside detected relocation so the staged temp file is cleaned up and
    // any cleanup failure is reported explicitly.
    if let Some((forb_dev, forb_ino, forb_path)) = forbidden {
        let check_res = {
            #[cfg(test)]
            {
                if fault == BundleWriteFault::FailContainmentCheckBeforeLink {
                    Err(LedgerError::Io {
                        context: parent_path.display().to_string(),
                        source: std::io::Error::new(
                            std::io::ErrorKind::PermissionDenied,
                            "injected pre-link ancestor walk failure",
                        ),
                    })
                } else {
                    is_same_or_descendant_fd(
                        parent_file,
                        forb_dev,
                        forb_ino,
                        &parent_path.display().to_string(),
                    )
                }
            }
            #[cfg(not(test))]
            {
                is_same_or_descendant_fd(
                    parent_file,
                    forb_dev,
                    forb_ino,
                    &parent_path.display().to_string(),
                )
            }
        };
        match check_res {
            Ok(false) => {}
            Ok(true) => {
                let tmp_path = parent_path.join(&tmp_name);
                let note = cleanup_note(
                    cleanup_exact_inode(
                        parent_file,
                        std::ffi::OsStr::new(tmp_name.as_str()),
                        tmp_id,
                    ),
                    tmp_path.display(),
                );
                return Err(LedgerError::Path(format!(
                    "refusing to write {artifact_label} {} inside ledger directory {}{note}",
                    out_norm.display(),
                    forb_path.display()
                )));
            }
            Err(err) => {
                let tmp_path = parent_path.join(&tmp_name);
                let note = cleanup_note(
                    cleanup_exact_inode(
                        parent_file,
                        std::ffi::OsStr::new(tmp_name.as_str()),
                        tmp_id,
                    ),
                    tmp_path.display(),
                );
                return Err(match err {
                    LedgerError::Io { source, .. } => LedgerError::Io {
                        context: format!(
                            "cannot verify {artifact_label} {} containment against ledger {} before link{note}",
                            out_norm.display(),
                            forb_path.display()
                        ),
                        source,
                    },
                    LedgerError::Path(msg) => LedgerError::Path(format!(
                        "cannot verify {artifact_label} {} containment against ledger {} before link: {msg}{note}",
                        out_norm.display(),
                        forb_path.display()
                    )),
                    other => other,
                });
            }
        }
    }

    // Verify `tmp_name` still refers to our exact open regular inode before linking.
    let pre_link_st = fstatat(parent_file, tmp_name.as_str(), AtFlags::AT_SYMLINK_NOFOLLOW)
        .map_err(|errno| {
            LedgerError::Path(format!(
                "staged {artifact_label} {} disappeared before publication: {}",
                parent_path.join(&tmp_name).display(),
                std::io::Error::from(errno)
            ))
        })?;
    if !super::is_exact_regular_file(pre_link_st.st_mode) || stat_id(&pre_link_st) != tmp_id {
        return Err(LedgerError::Path(format!(
            "staged {artifact_label} {} was replaced before publication",
            parent_path.join(&tmp_name).display()
        )));
    }

    let link_res = linkat(
        parent_file,
        tmp_name.as_str(),
        parent_file,
        leaf,
        AtFlags::empty(),
    );
    // Unlink `tmp_name` only if it still refers to our staged inode.
    if let Ok(post_tmp_st) = fstatat(parent_file, tmp_name.as_str(), AtFlags::AT_SYMLINK_NOFOLLOW)
        && stat_id(&post_tmp_st) == tmp_id
    {
        let _ = unlinkat(parent_file, tmp_name.as_str(), UnlinkatFlags::NoRemoveDir);
    }
    drop(tmp_file);

    link_res.map_err(|errno| match errno {
        Errno::EEXIST => LedgerError::Path(format!(
            "refusing to overwrite existing {artifact_label} {}",
            out_norm.display()
        )),
        other => LedgerError::Io {
            context: out_norm.display().to_string(),
            source: std::io::Error::from(other),
        },
    })?;

    // Confirm the published destination inode matches our exact staged file.
    let pub_st = fstatat(parent_file, leaf, AtFlags::AT_SYMLINK_NOFOLLOW).map_err(|errno| {
        LedgerError::Io {
            context: out_norm.display().to_string(),
            source: std::io::Error::from(errno),
        }
    })?;
    if !super::is_exact_regular_file(pub_st.st_mode) || stat_id(&pub_st) != tmp_id {
        return Err(LedgerError::Path(format!(
            "published {artifact_label} {} does not match staged inode",
            out_norm.display()
        )));
    }

    #[cfg(test)]
    if fault == BundleWriteFault::RelocateParentInsideLedgerAfterLink
        && let Some((_, _, forb_path)) = forbidden
    {
        // Test hook: relocate the locked export parent inside `forb_path`
        // concurrently across `linkat`, before reporting publication success.
        let nested = forb_path.join(".relocated-after-link");
        let _ = std::fs::rename(parent_path, &nested);
    }

    // Detect concurrent relocation of the export parent inside the forbidden
    // ledger across `linkat` (or containment traversal failure) before
    // reporting success. Attempt identity-checked cleanup of our published
    // inode in both cases and surface both publication and cleanup status.
    if let Some((forb_dev, forb_ino, forb_path)) = forbidden {
        let check_res = {
            #[cfg(test)]
            {
                if fault == BundleWriteFault::FailContainmentCheckAfterLink {
                    Err(LedgerError::Io {
                        context: parent_path.display().to_string(),
                        source: std::io::Error::new(
                            std::io::ErrorKind::PermissionDenied,
                            "injected post-link ancestor walk failure",
                        ),
                    })
                } else {
                    is_same_or_descendant_fd(
                        parent_file,
                        forb_dev,
                        forb_ino,
                        &parent_path.display().to_string(),
                    )
                }
            }
            #[cfg(not(test))]
            {
                is_same_or_descendant_fd(
                    parent_file,
                    forb_dev,
                    forb_ino,
                    &parent_path.display().to_string(),
                )
            }
        };
        match check_res {
            Ok(false) => {}
            Ok(true) => {
                let note = cleanup_note(
                    cleanup_exact_inode(parent_file, leaf, tmp_id),
                    out_norm.display(),
                );
                return Err(LedgerError::Path(format!(
                    "{artifact_label} parent directory {} was relocated inside ledger directory {} during publication{note}",
                    parent_path.display(),
                    forb_path.display()
                )));
            }
            Err(err) => {
                let pub_state = match cleanup_exact_inode(parent_file, leaf, tmp_id) {
                    CleanupOutcome::Removed => format!(
                        "{artifact_label} was linked at {} and removed after post-link containment verification failed",
                        out_norm.display()
                    ),
                    CleanupOutcome::AlreadyGoneOrReplaced => format!(
                        "{artifact_label} was linked at {} (entry already replaced or removed) before post-link containment verification failed",
                        out_norm.display()
                    ),
                    CleanupOutcome::Failed(cleanup_err) => format!(
                        "{artifact_label} was published at {} and cleanup failed ({cleanup_err}); file may remain after post-link containment verification failed",
                        out_norm.display()
                    ),
                };
                return Err(match err {
                    LedgerError::Io { source, .. } => LedgerError::Io {
                        context: format!("{pub_state} against ledger {}", forb_path.display()),
                        source,
                    },
                    LedgerError::Path(msg) => LedgerError::Path(format!(
                        "{pub_state} against ledger {}: {msg}",
                        forb_path.display()
                    )),
                    other => other,
                });
            }
        }
    }

    #[cfg(test)]
    if fault == BundleWriteFault::FailDirSyncAfterLink {
        return Err(LedgerError::Io {
            context: format!(
                "{artifact_label} published at {}, but parent directory {} fsync failed",
                out_norm.display(),
                parent_path.display()
            ),
            source: std::io::Error::other("injected post-publication dir sync failure"),
        });
    }
    let _ = fault;

    sync_dir_fd(parent_file, parent_path).map_err(|err| match err {
        LedgerError::Io { source, .. } => LedgerError::Io {
            context: format!(
                "{artifact_label} published at {}, but parent directory {} fsync failed",
                out_norm.display(),
                parent_path.display()
            ),
            source,
        },
        other => other,
    })?;
    Ok(())
}

/// Cryptographically verifies `bundle` (via [`verify_audit_bundle`]) and
/// atomically writes it to a new `0600` regular file inside a private (`0700`)
/// parent directory at `out_path`, without following symlinks or overwriting an
/// existing file.
///
/// When `forbidden_dir` is supplied, opens it with `O_NOFOLLOW` and refuses any
/// destination whose parent lies inside or equals `forbidden_dir`. When
/// exporting directly from a ledger gate, prefer
/// [`evaluate_and_export_ledger_policy`] so the verified ledger descriptor
/// stays pinned across verification and export.
///
/// # Errors
///
/// Returns [`LedgerError`] if `bundle` fails cryptographic verification, if
/// `out_path` already exists, is a symlink, lives in a non-private directory,
/// lies inside `forbidden_dir`, exceeds [`MAX_AUDIT_BUNDLE_BYTES`], or fails I/O.
pub fn write_audit_bundle_file(
    out_path: &Path,
    bundle: &AuditBundle,
    forbidden_dir: Option<&Path>,
) -> Result<(), LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (out_path, bundle, forbidden_dir);
        Err(super::unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        write_audit_bundle_file_inner(out_path, bundle, forbidden_dir, BundleWriteFault::None)
    }
}

#[cfg(unix)]
pub(crate) fn write_audit_bundle_file_inner(
    out_path: &Path,
    bundle: &AuditBundle,
    forbidden_dir: Option<&Path>,
    fault: BundleWriteFault,
) -> Result<(), LedgerError> {
    use nix::sys::stat::fstat;
    use nix::unistd::geteuid;

    // Verify internal cryptographic validity before writing any file on disk.
    verify_audit_bundle(bundle, None, None)?;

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
            "refusing to write audit bundle {} inside ledger directory {}",
            norm.display(),
            forbidden_handle.path.display()
        )));
    }

    acquire_lock(&parent_file, &parent, LockMode::Exclusive)?;
    let locked_parent = LockedParentDir {
        file: parent_file,
        path: parent,
    };
    let forbidden_ref = forbidden_pinned
        .as_ref()
        .map(|h| (h.dev, h.ino, h.path.as_path()));
    publish_bundle_into_locked_parent(
        &locked_parent.file,
        &locked_parent.path,
        &norm,
        leaf.as_os_str(),
        bundle,
        forbidden_ref,
        fault,
    )
}
