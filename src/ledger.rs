//! Append-only, tamper-evident verification receipt ledger built on [`titania`].
//!
//! Each ledger directory stores:
//! - `entries.<size>.jsonl`: the immutable generation snapshot for committed
//!   tree size `<size>`, containing one RFC 8785 canonical JSON (`titania::jcs`)
//!   `merci.verify.receipt.v1` record per line, strictly `\n`-terminated.
//! - `head.json`: the single atomic commit point holding the RFC 9162
//!   [`titania::tree::TreeHead`] (`schema = "merci.ledger.head.v1"`).
//!
//! Writers take an exclusive advisory lock on the pinned ledger directory
//! descriptor, verify the active generation snapshot against `head.json`, clean
//! up any orphaned `.tmp.*` or non-active `entries.<n>.jsonl` files left by an
//! interrupted prior write, reject duplicate `run_id` values or inconsistent
//! receipt dispositions, verify the RFC 9162 consistency proof from the
//! previous head to the new head in memory, durably publish
//! `entries.<size + 1>.jsonl`, atomically swing `head.json` via a single
//! `renameat` + `fsync`, and finally unlink the superseded generation file.
//!
//! Offline proof verification ([`verify_inclusion_bundle`] and
//! [`verify_consistency_bundle`]) requires only the receipt bytes, proof bundle,
//! and independently pinned [`LedgerHead`] checkpoints.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    fs::{self, File},
    io::{self, Read},
    num::{NonZeroU64, NonZeroUsize},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};
#[cfg(unix)]
use std::{ffi::OsString, io::Write};

use mercies::lean::quote::quote;
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor},
};
use serde_json::Value;
use sha2::{Digest as _, Sha256 as Sha256Hasher};
use thiserror::Error;
use titania::{
    jcs::{CanonicalJson, Canonicalizer, JcsInteger, JcsLimits},
    tree::{
        ConsistencyProof, InclusionProof, LeafHash, LeafIndex, Sha256Digest, TreeHead, TreeSize,
        VerifiedExtension, consistency_proof, inclusion_proof, leaf_hash, tree_head, try_splice,
        verify_consistency, verify_inclusion,
    },
};
use wills::Sha256;

use crate::verify::{MAX_RECEIPT_BYTES, StepOutcome};

/// Schema identifier for a verification receipt admitted to the ledger.
pub const RECEIPT_SCHEMA: &str = "merci.verify.receipt.v1";
/// Schema identifier for `head.json`.
pub const HEAD_SCHEMA: &str = "merci.ledger.head.v1";
/// Schema identifier for standalone pinned checkpoint files.
pub const CHECKPOINT_SCHEMA: &str = "merci.ledger.checkpoint.v1";
/// Schema identifier for standalone inclusion proof bundles.
pub const INCLUSION_PROOF_SCHEMA: &str = "merci.ledger.inclusion_proof.v1";
/// Schema identifier for standalone consistency proof bundles.
pub const CONSISTENCY_PROOF_SCHEMA: &str = "merci.ledger.consistency_proof.v1";
/// Schema identifier for self-contained offline audit bundles.
pub const AUDIT_BUNDLE_SCHEMA: &str = "merci.ledger.audit_bundle.v1";

/// Maximum total byte size of an active entries generation file (64 MiB).
pub const MAX_LEDGER_BYTES: u64 = 64 * 1024 * 1024;
/// Maximum number of entries admitted into one ledger.
pub const MAX_LEDGER_ENTRIES: usize = 65_536;
/// Maximum byte size of `head.json` and standalone checkpoint files (4 KiB).
pub const MAX_CHECKPOINT_BYTES: u64 = 4096;
/// Maximum byte size of an external proof bundle JSON file (64 KiB).
pub const MAX_PROOF_BUNDLE_BYTES: u64 = 64 * 1024;
/// Maximum byte size of a self-contained offline audit bundle JSON file
/// (1 MiB receipt plus proof and formatting headroom).
pub const MAX_AUDIT_BUNDLE_BYTES: u64 = (MAX_RECEIPT_BYTES as u64) + 2 * MAX_PROOF_BUNDLE_BYTES;
/// Maximum number of consistency proof bundles accepted in one multi-hop chain.
pub const MAX_CONSISTENCY_CHAIN_HOPS: usize = 64;
/// Exact minimum encoded byte length of any admissible RFC 8785 canonical
/// `merci.verify.receipt.v1` line plus its trailing `\n`:
/// `{` + 40-hex `base_head` + 40-hex `candidate_tree` + `"unused"` capture digest
/// + 1-byte `host_arch`/`host_os` + 64-hex `manifest`/`producer`/`run_id`
/// + `"failed"` result + `"merci.verify.receipt.v1"` schema + `true`/`true` flags
/// + one minimal step `{"check":"a","outcome":"failed","suite":"a"}` + `}\n`.
#[cfg(unix)]
const MIN_RECEIPT_LINE_BYTES: u64 = 575;

const JCS_MAX_DEPTH: usize = 16;
/// Upper bound on steps permitted by `verify::trace::check_budget`:
/// `(MAX_RECEIPT_BYTES - 2048) / 96` steps, each costing 4 JSON nodes
/// (object + `suite` + `check` + `outcome`), plus envelope headroom.
const MAX_PRODUCER_TRACE_NODES: usize = ((MAX_RECEIPT_BYTES - 2048) / 96) * 4 + 1024;
/// JSON node budget for canonicalization, guaranteed to admit every receipt
/// within the producer's `MAX_RECEIPT_BYTES` trace budget.
const JCS_MAX_NODES: usize = 65_536;
/// Bounded JSON node budget for self-contained audit bundles: receipt node
/// budget plus bounded headroom for the bundle envelope and both RFC 9162 proofs.
const JCS_AUDIT_BUNDLE_MAX_NODES: usize = JCS_MAX_NODES + 512;

const _: () = assert!(JCS_MAX_NODES >= MAX_PRODUCER_TRACE_NODES);

#[cfg(unix)]
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);
#[cfg(not(unix))]
#[allow(dead_code)]
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Typed domain errors for ledger storage, validation, locking, and proofs.
#[derive(Debug, Error)]
pub enum LedgerError {
    /// Another process holds an incompatible lock on the ledger directory.
    #[error("ledger locked: {0}")]
    Locked(String),
    /// The ledger directory or file violates security, ownership, or layout rules.
    #[error("invalid ledger path: {0}")]
    Path(String),
    /// An input receipt, checkpoint, or proof bundle failed schema or domain validation.
    #[error("invalid ledger input: {0}")]
    InvalidInput(String),
    /// A receipt with the same `run_id` is already committed in the ledger.
    #[error("duplicate receipt run_id: {0}")]
    DuplicateRunId(String),
    /// Stored ledger bytes disagree with `head.json`, canonical JSON rules, or RFC 9162 proofs.
    #[error("ledger integrity violation: {0}")]
    Integrity(String),
    /// An RFC 9162 inclusion or consistency proof check failed.
    #[error("proof verification failed: {0}")]
    Proof(String),
    /// A cryptographically valid ledger or audit bundle failed an [`AuditPolicy`] gate.
    #[error("ledger policy violation: {0}")]
    Policy(String),
    /// Underlying filesystem error.
    #[error("ledger I/O ({context}): {source}")]
    Io {
        /// Path or operation label.
        context: String,
        /// Underlying OS error.
        #[source]
        source: io::Error,
    },
}

/// Serializable Merkle tree head checkpoint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LedgerHead {
    /// Committed leaf count.
    pub size: u64,
    /// Lowercase 64-hex RFC 9162 Merkle tree root.
    pub root: String,
}

fn digest_hex(digest: &Sha256Digest) -> String {
    format!("{digest:x}")
}

fn quote_untrusted(text: &str) -> String {
    quote(text, 256)
}

impl LedgerHead {
    /// Returns the empty-tree checkpoint (`size = 0`, SHA-256 of empty bytes).
    #[must_use]
    pub fn empty() -> Self {
        Self::from_tree_head(TreeHead::empty())
    }

    /// Converts a validated [`TreeHead`] into its serializable representation.
    #[must_use]
    pub fn from_tree_head(head: TreeHead) -> Self {
        Self {
            size: head.size().get(),
            root: digest_hex(&head.root()),
        }
    }

    /// Parses and validates the checkpoint into a [`TreeHead`], enforcing the
    /// canonical empty-tree root when `size == 0`.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::InvalidInput`] if `root` is not 64 lowercase hex
    /// digits or `size == 0` with a non-empty root.
    pub fn to_tree_head(&self) -> Result<TreeHead, LedgerError> {
        let root = Sha256Digest::from_lower_hex(&self.root)
            .map_err(|e| LedgerError::InvalidInput(format!("invalid tree root: {e}")))?;
        TreeHead::try_from_parts(TreeSize::new(self.size), root)
            .map_err(|e| LedgerError::InvalidInput(format!("invalid tree head: {e}")))
    }
}

/// Result of appending one validated receipt to a ledger.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AppendOutcome {
    /// Zero-based leaf index assigned to the appended receipt.
    pub index: u64,
    /// Receipt `run_id` (64 lowercase hex digits).
    pub run_id: String,
    /// RFC 9162 leaf hash (`SHA-256(0x00 || canonical_json)`).
    pub leaf_hash: String,
    /// Tree head immediately prior to this append.
    pub previous_head: LedgerHead,
    /// New committed tree head after this append.
    pub head: LedgerHead,
    /// Minimal RFC 9162 consistency proof from `previous_head` to `head`
    /// (present whenever `previous_head.size > 0`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub consistency_proof: Option<Vec<String>>,
}

/// Summary returned by [`verify_ledger`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerVerifyReport {
    /// Verified committed head.
    pub head: LedgerHead,
    /// Number of verified receipts in the active generation file.
    pub entries: usize,
    /// Whether an earlier or equal-sized checkpoint was verified against the current head.
    pub consistency_verified: bool,
}

/// Standalone, offline-verifiable RFC 9162 inclusion proof bundle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InclusionBundle {
    /// Schema identifier ([`INCLUSION_PROOF_SCHEMA`]).
    pub schema: String,
    /// Zero-based leaf index in `head`.
    pub index: u64,
    /// RFC 9162 leaf hash (`SHA-256(0x00 || canonical_json)`).
    pub leaf_hash: String,
    /// Committed tree head against which `proof` verifies.
    pub head: LedgerHead,
    /// Minimal RFC 9162 audit path digests (64 lowercase hex each).
    pub proof: Vec<String>,
}

/// Summary returned after offline verification of an [`InclusionBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedInclusion {
    /// Verified leaf index.
    pub index: u64,
    /// Receipt `run_id`.
    pub run_id: String,
    /// Verified RFC 9162 leaf hash.
    pub leaf_hash: String,
    /// Verified tree head.
    pub head: LedgerHead,
}

/// Standalone, offline-verifiable RFC 9162 consistency proof bundle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConsistencyBundle {
    /// Schema identifier ([`CONSISTENCY_PROOF_SCHEMA`]).
    pub schema: String,
    /// Earlier nonempty tree head.
    pub from: LedgerHead,
    /// Later tree head (`to.size > from.size`).
    pub to: LedgerHead,
    /// Minimal RFC 9162 consistency proof digests (64 lowercase hex each).
    pub proof: Vec<String>,
}

/// Summary returned after offline verification of a contiguous multi-hop
/// consistency proof chain (`H_0 -> H_1 -> ... -> H_k`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedConsistencyChain {
    /// Initial tree head (`bundles[0].from`).
    pub from: LedgerHead,
    /// Final tree head (`bundles[last].to`).
    pub to: LedgerHead,
    /// Number of verified consistency hops (`1..=MAX_CONSISTENCY_CHAIN_HOPS`).
    pub hops: usize,
    /// Intermediate checkpoint sizes traversed between `from` and `to`.
    pub intermediate_sizes: Vec<u64>,
    /// Collapsed single-hop consistency bundle when every intermediate size is
    /// an exact power of two (or when `hops == 1`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub spliced: Option<ConsistencyBundle>,
}

/// Optional earlier checkpoint reference for [`export_audit_bundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditCheckpointRef {
    /// Include a consistency proof from the historical tree of `size` leaves
    /// (`1 <= size < current_size`) up to the current committed head.
    FromSize(u64),
    /// Verify the ledger against an independently pinned earlier checkpoint
    /// (`head.size <= current_size`) and include a consistency proof when
    /// `0 < head.size < current_size` (or verify exact head equality when equal).
    FromCheckpoint(LedgerHead),
}

/// Self-contained offline audit artifact combining one canonical verification
/// receipt (`merci.verify.receipt.v1`), its RFC 9162 inclusion proof against
/// the committed tree head, and an optional RFC 9162 consistency proof from
/// an earlier checkpoint to that head.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditBundle {
    /// Schema identifier ([`AUDIT_BUNDLE_SCHEMA`]).
    pub schema: String,
    /// Canonical `merci.verify.receipt.v1` JSON object.
    pub receipt: Value,
    /// Standalone RFC 9162 inclusion proof bundle for `receipt`.
    pub inclusion: InclusionBundle,
    /// Optional RFC 9162 consistency proof bundle proving `inclusion.head`
    /// extends an earlier nonempty checkpoint (`consistency.to == inclusion.head`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub consistency: Option<ConsistencyBundle>,
}

/// Summary returned after offline verification of an [`AuditBundle`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedAuditBundle {
    /// Verified zero-based leaf index.
    pub index: u64,
    /// Verified receipt `run_id`.
    pub run_id: String,
    /// Verified receipt disposition (`passed`, `failed`, or `incomplete`).
    pub result: ReceiptDisposition,
    /// Verified RFC 9162 leaf hash (`SHA-256(0x00 || canonical_receipt)`).
    pub leaf_hash: String,
    /// Verified committed tree head against which inclusion holds.
    pub head: LedgerHead,
    /// Verified earlier checkpoint head when consistency was checked.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earlier_head: Option<LedgerHead>,
    /// Whether append-only consistency from an earlier checkpoint (or exact
    /// same-size equality / empty genesis) was verified.
    pub consistency_verified: bool,
}

/// Verification disposition recorded in a `merci.verify.receipt.v1` document.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReceiptDisposition {
    /// Every configured check ran and passed without skips.
    Passed,
    /// A configured check or verification setup failed.
    Failed,
    /// Verification succeeded without errors, but one or more checks were skipped.
    Incomplete,
}

impl ReceiptDisposition {
    /// Returns the canonical snake-case wire label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Passed => "passed",
            Self::Failed => "failed",
            Self::Incomplete => "incomplete",
        }
    }
}

impl fmt::Display for ReceiptDisposition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::str::FromStr for ReceiptDisposition {
    type Err = LedgerError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "passed" => Ok(Self::Passed),
            "failed" => Ok(Self::Failed),
            "incomplete" => Ok(Self::Incomplete),
            other => Err(LedgerError::InvalidInput(format!(
                "invalid receipt disposition {} (expected passed, failed, or incomplete)",
                quote_untrusted(other)
            ))),
        }
    }
}

/// Verified metadata summary for one committed receipt entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerEntrySummary {
    /// Zero-based leaf index in the ledger.
    pub index: u64,
    /// Receipt `run_id` (64 lowercase hex digits).
    pub run_id: String,
    /// RFC 9162 leaf hash (`SHA-256(0x00 || canonical_json)`).
    pub leaf_hash: String,
    /// Overall receipt disposition.
    pub result: ReceiptDisposition,
    /// Git base commit OID.
    pub base_head: String,
    /// Git candidate tree OID.
    pub candidate_tree: String,
    /// Number of verification steps recorded in the receipt.
    pub step_count: usize,
    /// Whether `--skip-lean` was active.
    pub skip_lean: bool,
    /// Whether `--skip-cache-get` was active.
    pub skip_cache_get: bool,
}

/// Verified listing returned by [`list_entries`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerLogReport {
    /// Verified committed head.
    pub head: LedgerHead,
    /// Total number of receipts committed in the ledger.
    pub total_entries: usize,
    /// Selected entry summaries in ascending leaf index order.
    pub entries: Vec<LedgerEntrySummary>,
}

/// Selector for retrieving a single verified entry via [`get_entry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntrySelector {
    /// Zero-based leaf index.
    Index(u64),
    /// Exact 64-hex receipt `run_id`.
    RunId(String),
}

/// One verified step row inside a committed receipt in a [`LedgerSnapshot`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedStepRecord {
    /// Suite name.
    pub suite: String,
    /// Stable check identifier within the suite.
    pub check: String,
    /// Disposition of the step.
    pub outcome: StepOutcome,
}

/// Complete verified record for one committed receipt in a [`LedgerSnapshot`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedReceiptRecord {
    /// Zero-based leaf index in the ledger.
    pub index: u64,
    /// Receipt `run_id` (64 lowercase hex digits).
    pub run_id: String,
    /// RFC 9162 leaf hash (`SHA-256(0x00 || canonical_json)`).
    pub leaf_hash: String,
    /// Overall receipt disposition.
    pub result: ReceiptDisposition,
    /// Git base commit OID.
    pub base_head: String,
    /// Git candidate tree OID.
    pub candidate_tree: String,
    /// Producer binary SHA-256 digest.
    pub producer_sha256: String,
    /// Host operating system token.
    pub host_os: String,
    /// Host architecture token.
    pub host_arch: String,
    /// Verification manifest SHA-256 digest.
    pub manifest_sha256: String,
    /// Capture manifest SHA-256 digest or `"unused"`.
    pub capture_manifest_sha256: String,
    /// Whether `--skip-lean` was active.
    pub skip_lean: bool,
    /// Whether `--skip-cache-get` was active.
    pub skip_cache_get: bool,
    /// Ordered verification step trace.
    pub steps: Vec<VerifiedStepRecord>,
    /// Minimal RFC 9162 inclusion proof digests (64 lowercase hex each)
    /// proving membership of this receipt in [`LedgerSnapshot::head`].
    pub inclusion_proof: Vec<String>,
    /// Preserved raw committed receipt JSON for historical ledger entries that
    /// used legacy externally-tagged unit-variant encodings (such as
    /// `{"passed":null}`) instead of canonical strings. Omitted for standard
    /// string-encoded entries.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub committed_receipt: Option<Value>,
}

impl VerifiedReceiptRecord {
    /// Encodes this verified receipt record as a `merci.verify.receipt.v1`
    /// JSON object matching its canonical ledger entry.
    #[must_use]
    pub fn to_receipt_value(&self) -> Value {
        if let Some(raw) = &self.committed_receipt {
            return raw.clone();
        }
        serde_json::json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": self.run_id,
            "base_head": self.base_head,
            "candidate_tree": self.candidate_tree,
            "producer_sha256": self.producer_sha256,
            "host_os": self.host_os,
            "host_arch": self.host_arch,
            "manifest_sha256": self.manifest_sha256,
            "capture_manifest_sha256": self.capture_manifest_sha256,
            "skip_lean": self.skip_lean,
            "skip_cache_get": self.skip_cache_get,
            "result": self.result,
            "steps": self.steps,
        })
    }

    /// Builds a self-contained [`AuditBundle`] (`merci.ledger.audit_bundle.v1`)
    /// for this entry against `head` and an optional `consistency` proof.
    #[must_use]
    pub fn to_audit_bundle(
        &self,
        head: &LedgerHead,
        consistency: Option<&ConsistencyBundle>,
    ) -> AuditBundle {
        AuditBundle {
            schema: AUDIT_BUNDLE_SCHEMA.to_owned(),
            receipt: self.to_receipt_value(),
            inclusion: InclusionBundle {
                schema: INCLUSION_PROOF_SCHEMA.to_owned(),
                index: self.index,
                leaf_hash: self.leaf_hash.clone(),
                head: head.clone(),
                proof: self.inclusion_proof.clone(),
            },
            consistency: consistency.cloned(),
        }
    }
}

/// Complete verified point-in-time snapshot of a ledger returned by [`load_snapshot`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerSnapshot {
    /// Verified committed head.
    pub head: LedgerHead,
    /// Whether an earlier or equal-sized checkpoint was verified against `head`.
    pub consistency_verified: bool,
    /// Verified earlier or equal-sized pinned checkpoint head, when one was supplied.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earlier_head: Option<LedgerHead>,
    /// RFC 9162 consistency proof bundle when `load_snapshot` verified a
    /// strictly smaller nonempty pinned checkpoint (`0 < prev.size < head.size`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub consistency: Option<ConsistencyBundle>,
    /// All committed receipts in ascending leaf index order.
    pub entries: Vec<VerifiedReceiptRecord>,
}

/// Verified entry record returned by [`get_entry`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerEntry {
    /// Verified summary metadata for the entry.
    #[serde(flatten)]
    pub summary: LedgerEntrySummary,
    /// Verified ledger head at read time.
    pub head: LedgerHead,
    /// Exact RFC 8785 canonical JSON receipt document.
    pub canonical_json: String,
}

/// Result returned by [`write_checkpoint`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckpointReport {
    /// Committed ledger head written to the checkpoint file.
    pub head: LedgerHead,
    /// Previous checkpoint head when ratcheting an existing file.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub previous: Option<LedgerHead>,
    /// Whether an existing checkpoint file was advanced to a strictly newer head.
    pub ratcheted: bool,
}

/// Result returned by [`sync_ledger`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SyncReport {
    /// Number of new receipt entries replicated from source to destination.
    pub entries_copied: u64,
    /// Destination tree head immediately prior to sync.
    pub previous_head: LedgerHead,
    /// Committed destination tree head after sync.
    pub head: LedgerHead,
    /// Minimal RFC 9162 consistency proof from `previous_head` to `head`
    /// (present whenever `previous_head.size > 0` and `entries_copied > 0`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub consistency_proof: Option<Vec<String>>,
}

/// Append-only relationship between a `base` and `target` ledger reported by [`diff_ledgers`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LedgerRelation {
    /// Both ledgers have identical committed size and Merkle root.
    Equal,
    /// `target` is a verified RFC 9162 append-only extension of `base`.
    TargetExtendsBase,
    /// `base` is a verified RFC 9162 append-only extension of `target`.
    BaseExtendsTarget,
    /// The two ledgers disagree on at least one committed leaf index.
    Diverged,
}

/// Verified comparison returned by [`diff_ledgers`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LedgerDiffReport {
    /// Append-only relationship between `base` and `target`.
    pub relation: LedgerRelation,
    /// Verified committed head of `base`.
    pub base_head: LedgerHead,
    /// Verified committed head of `target`.
    pub target_head: LedgerHead,
    /// Number of leading leaves identical between `base` and `target`.
    pub common_prefix_entries: usize,
    /// Zero-based first leaf index where `base` and `target` diverge (present iff `Diverged`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_divergent_index: Option<u64>,
    /// Entries present in `target` beyond `common_prefix_entries`.
    pub ahead_entries: Vec<LedgerEntrySummary>,
    /// Entries present in `base` beyond `common_prefix_entries`.
    pub behind_entries: Vec<LedgerEntrySummary>,
    /// Minimal RFC 9162 consistency proof from the shorter head to the longer
    /// head when one strictly extends the other from a non-empty prefix.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub consistency_proof: Option<Vec<String>>,
}

/// Verified ledger identity, live pinned directory descriptor, containment
/// constraints, and head snapshot captured by [`preflight_append`] before
/// running verification checks, bound to a subsequent
/// [`append_receipt_bytes_checked`] commit.
#[derive(Debug)]
pub struct PreflightLedger {
    dir: PathBuf,
    head: LedgerHead,
    #[cfg(unix)]
    pinned_dir: File,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    outside_dirs: Vec<(File, PathBuf)>,
    #[cfg(unix)]
    not_containing_dirs: Vec<(File, PathBuf)>,
}

impl PreflightLedger {
    /// Returns the committed ledger head observed during preflight.
    #[must_use]
    pub fn head(&self) -> &LedgerHead {
        &self.head
    }

    /// Confirms using pinned directory descriptors and ancestor inode walks that
    /// `candidate_dir` is neither equal to nor a descendant of this preflighted
    /// ledger directory, and registers `candidate_dir` to be rechecked under the
    /// final exclusive lock before [`append_receipt_bytes_checked`] commits.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::Path`] if `candidate_dir` is inside the ledger or
    /// [`LedgerError::Io`] if containment cannot be established.
    pub fn ensure_not_containing(&mut self, candidate_dir: &Path) -> Result<(), LedgerError> {
        #[cfg(not(unix))]
        {
            let _ = candidate_dir;
            Err(unsupported_storage_platform())
        }
        #[cfg(unix)]
        {
            let other_file = open_parent_dir(candidate_dir)?;
            if is_same_or_descendant_fd(
                &other_file,
                self.dev,
                self.ino,
                &candidate_dir.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "{} must live outside ledger directory {}",
                    candidate_dir.display(),
                    self.dir.display()
                )));
            }
            self.not_containing_dirs
                .push((other_file, candidate_dir.to_path_buf()));
            Ok(())
        }
    }

    /// Confirms using pinned directory descriptors and ancestor inode walks that
    /// this preflighted ledger directory is neither equal to nor a descendant of
    /// `forbidden_ancestor`, and registers `forbidden_ancestor` to be rechecked
    /// under the final exclusive lock before [`append_receipt_bytes_checked`] commits.
    ///
    /// # Errors
    ///
    /// Returns [`LedgerError::Path`] if this ledger is inside `forbidden_ancestor`
    /// or [`LedgerError::Io`] if containment cannot be established.
    pub fn ensure_outside(&mut self, forbidden_ancestor: &Path) -> Result<(), LedgerError> {
        #[cfg(not(unix))]
        {
            let _ = forbidden_ancestor;
            Err(unsupported_storage_platform())
        }
        #[cfg(unix)]
        {
            use nix::sys::stat::fstat;

            let other_file = open_parent_dir(forbidden_ancestor)?;
            let other_stat = fstat(&other_file).map_err(|errno| LedgerError::Io {
                context: forbidden_ancestor.display().to_string(),
                source: io::Error::from(errno),
            })?;
            if is_same_or_descendant_fd(
                &self.pinned_dir,
                other_stat.st_dev as u64,
                other_stat.st_ino as u64,
                &self.dir.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "ledger directory {} must live outside {}",
                    self.dir.display(),
                    forbidden_ancestor.display()
                )));
            }
            self.outside_dirs
                .push((other_file, forbidden_ancestor.to_path_buf()));
            Ok(())
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct HeadFile {
    schema: String,
    size: u64,
    root: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct ReceiptStep {
    suite: String,
    check: String,
    outcome: ReceiptStepOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ReceiptStepOutcome {
    Executed,
    Failed,
    Skipped,
    Blocked,
}

impl From<ReceiptStepOutcome> for StepOutcome {
    fn from(value: ReceiptStepOutcome) -> Self {
        match value {
            ReceiptStepOutcome::Executed => Self::Executed,
            ReceiptStepOutcome::Failed => Self::Failed,
            ReceiptStepOutcome::Skipped => Self::Skipped,
            ReceiptStepOutcome::Blocked => Self::Blocked,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct VerifyReceiptV1 {
    schema: String,
    run_id: String,
    base_head: String,
    candidate_tree: String,
    producer_sha256: String,
    host_os: String,
    host_arch: String,
    manifest_sha256: String,
    capture_manifest_sha256: String,
    skip_lean: bool,
    skip_cache_get: bool,
    result: ReceiptDisposition,
    steps: Vec<ReceiptStep>,
}

fn jcs_limits_with_budget(max_bytes: usize, max_nodes: usize) -> JcsLimits {
    JcsLimits::new(
        JCS_MAX_DEPTH,
        NonZeroUsize::new(max_nodes).expect("nonzero"),
        NonZeroUsize::new(max_bytes).expect("nonzero"),
    )
}

fn canonicalize_json_bytes_with_limits(
    bytes: &[u8],
    max_bytes: usize,
    max_nodes: usize,
) -> Result<CanonicalJson, LedgerError> {
    if bytes.len() > max_bytes {
        return Err(LedgerError::InvalidInput(format!(
            "JSON input exceeds maximum size of {max_bytes} bytes"
        )));
    }
    let canonicalizer = Canonicalizer::new(jcs_limits_with_budget(max_bytes, max_nodes));
    let mut remaining_nodes = max_nodes;
    let mut de = serde_json::Deserializer::from_slice(bytes);
    let seed = JcsSeed {
        canonicalizer,
        depth: 0,
        remaining_nodes: &mut remaining_nodes,
    };
    let canonical = seed.deserialize(&mut de).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "canonical JSON admission failed: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    de.end().map_err(|e| {
        LedgerError::InvalidInput(format!(
            "trailing bytes after JSON value: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    Ok(canonical)
}

/// Parses raw JSON bytes directly into a [`CanonicalJson`] value using
/// [`titania::jcs::Canonicalizer`], rejecting duplicate object keys, floats,
/// integers outside `JcsInteger`, trailing bytes, and depth/node/size overruns.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any syntax, duplicate-key, float,
/// or resource-limit violation.
pub fn canonicalize_json_bytes(bytes: &[u8]) -> Result<CanonicalJson, LedgerError> {
    canonicalize_json_bytes_with_limits(bytes, MAX_RECEIPT_BYTES, JCS_MAX_NODES)
}

struct JcsSeed<'a> {
    canonicalizer: Canonicalizer,
    depth: usize,
    remaining_nodes: &'a mut usize,
}

impl<'de> DeserializeSeed<'de> for JcsSeed<'_> {
    type Value = CanonicalJson;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        if *self.remaining_nodes == 0 {
            return Err(de::Error::custom("JSON node budget exceeded"));
        }
        *self.remaining_nodes -= 1;
        deserializer.deserialize_any(JcsVisitor {
            canonicalizer: self.canonicalizer,
            depth: self.depth,
            remaining_nodes: self.remaining_nodes,
        })
    }
}

struct JcsVisitor<'a> {
    canonicalizer: Canonicalizer,
    depth: usize,
    remaining_nodes: &'a mut usize,
}

impl<'de> Visitor<'de> for JcsVisitor<'_> {
    type Value = CanonicalJson;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("an RFC 8785 integer-only JSON value")
    }

    fn visit_bool<E: de::Error>(self, value: bool) -> Result<Self::Value, E> {
        self.canonicalizer.boolean(value).map_err(E::custom)
    }

    fn visit_i64<E: de::Error>(self, value: i64) -> Result<Self::Value, E> {
        let int = JcsInteger::try_from(value).map_err(E::custom)?;
        self.canonicalizer.integer(int).map_err(E::custom)
    }

    fn visit_u64<E: de::Error>(self, value: u64) -> Result<Self::Value, E> {
        let int = JcsInteger::try_from(value).map_err(E::custom)?;
        self.canonicalizer.integer(int).map_err(E::custom)
    }

    fn visit_f64<E: de::Error>(self, _value: f64) -> Result<Self::Value, E> {
        Err(E::custom(
            "floating-point numbers are forbidden in canonical JSON",
        ))
    }

    fn visit_str<E: de::Error>(self, value: &str) -> Result<Self::Value, E> {
        self.canonicalizer.string(value).map_err(E::custom)
    }

    fn visit_unit<E: de::Error>(self) -> Result<Self::Value, E> {
        self.canonicalizer.null().map_err(E::custom)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let next_depth = self.depth + 1;
        if next_depth > self.canonicalizer.limits().max_depth() {
            return Err(de::Error::custom("JSON nesting depth exceeded"));
        }
        let mut values = Vec::new();
        while let Some(elem) = seq.next_element_seed(JcsSeed {
            canonicalizer: self.canonicalizer,
            depth: next_depth,
            remaining_nodes: self.remaining_nodes,
        })? {
            values.push(elem);
        }
        self.canonicalizer.array(values).map_err(de::Error::custom)
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let next_depth = self.depth + 1;
        if next_depth > self.canonicalizer.limits().max_depth() {
            return Err(de::Error::custom("JSON nesting depth exceeded"));
        }
        let mut members = Vec::new();
        while let Some(key) = map.next_key::<String>()? {
            let value = map.next_value_seed(JcsSeed {
                canonicalizer: self.canonicalizer,
                depth: next_depth,
                remaining_nodes: self.remaining_nodes,
            })?;
            members.push((key, value));
        }
        self.canonicalizer
            .object(members)
            .map_err(de::Error::custom)
    }
}

/// Parses canonical JSON bytes into a [`Value`] and confirms the root is a JSON
/// object, preventing serde's derived struct visitors from accepting positional
/// JSON arrays.
fn parse_root_object(canonical: &CanonicalJson, label: &str) -> Result<Value, LedgerError> {
    let value: Value = serde_json::from_slice(canonical.as_bytes()).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid {label}: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if !value.is_object() {
        return Err(LedgerError::InvalidInput(format!(
            "{label} must be a JSON object"
        )));
    }
    Ok(value)
}

fn require_object_field(root: &Value, field: &str, label: &str) -> Result<(), LedgerError> {
    let Some(child) = root.get(field) else {
        return Err(LedgerError::InvalidInput(format!(
            "{label} is missing field `{field}`"
        )));
    };
    if !child.is_object() {
        return Err(LedgerError::InvalidInput(format!(
            "{label}.{field} must be a JSON object"
        )));
    }
    Ok(())
}

fn validate_sha256_hex(value: &str, field: &str) -> Result<(), LedgerError> {
    value
        .parse::<Sha256>()
        .map(|_| ())
        .map_err(|_| LedgerError::InvalidInput(format!("{field} must be 64 lowercase hex digits")))
}

fn validate_git_oid_hex(value: &str, field: &str) -> Result<(), LedgerError> {
    let valid_len = matches!(value.len(), 40 | 64);
    let valid_hex = value
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    if !valid_len || !valid_hex {
        return Err(LedgerError::InvalidInput(format!(
            "{field} must be 40 or 64 lowercase hex digits"
        )));
    }
    Ok(())
}

fn validate_nonempty_token(value: &str, field: &str) -> Result<(), LedgerError> {
    if value.is_empty() || value.chars().any(char::is_control) {
        return Err(LedgerError::InvalidInput(format!(
            "{field} must be non-empty and free of control characters"
        )));
    }
    Ok(())
}

/// Validates raw JSON bytes as a new `merci.verify.receipt.v1` document and
/// returns its RFC 8785 canonical representation alongside the parsed receipt.
///
/// New admissions require JSON string encodings for `result` and every step
/// `outcome` (refusing serde's legacy externally-tagged unit-variant form such
/// as `{"passed":null}`).
fn admit_receipt(bytes: &[u8]) -> Result<(CanonicalJson, VerifyReceiptV1), LedgerError> {
    let (canonical, receipt, _) = admit_receipt_inner(bytes, true)?;
    Ok((canonical, receipt))
}

/// Validates a previously committed or offline-verified `merci.verify.receipt.v1`
/// document, preserving compatibility with historical ledgers whose entries used
/// serde's externally-tagged unit-variant encoding (`{"passed":null}`).
///
/// Returns `Some(raw_root)` in the third tuple element only when the entry used
/// a non-string legacy enum encoding so callers can emit lossless audit bundles.
fn admit_committed_receipt(
    bytes: &[u8],
) -> Result<(CanonicalJson, VerifyReceiptV1, Option<Value>), LedgerError> {
    admit_receipt_inner(bytes, false)
}

fn admit_receipt_inner(
    bytes: &[u8],
    require_string_enums: bool,
) -> Result<(CanonicalJson, VerifyReceiptV1, Option<Value>), LedgerError> {
    let canonical = canonicalize_json_bytes(bytes)?;
    let root = parse_root_object(&canonical, "receipt")?;
    let mut uses_legacy_enum = false;
    if !root.get("result").is_some_and(Value::is_string) {
        if require_string_enums {
            return Err(LedgerError::InvalidInput(
                "receipt.result must be a JSON string".to_owned(),
            ));
        }
        uses_legacy_enum = true;
    }
    let Some(steps_val) = root.get("steps").and_then(Value::as_array) else {
        return Err(LedgerError::InvalidInput(
            "receipt.steps must be a JSON array of step objects".to_owned(),
        ));
    };
    for (idx, step) in steps_val.iter().enumerate() {
        if !step.is_object() {
            return Err(LedgerError::InvalidInput(format!(
                "receipt.steps[{idx}] must be a JSON object"
            )));
        }
        if !step.get("outcome").is_some_and(Value::is_string) {
            if require_string_enums {
                return Err(LedgerError::InvalidInput(format!(
                    "receipt.steps[{idx}].outcome must be a JSON string"
                )));
            }
            uses_legacy_enum = true;
        }
    }
    let legacy_raw = uses_legacy_enum.then(|| root.clone());
    let receipt: VerifyReceiptV1 = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid receipt structure: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;

    if receipt.schema != RECEIPT_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported receipt schema {}, expected `{RECEIPT_SCHEMA}`",
            quote_untrusted(&receipt.schema)
        )));
    }
    validate_sha256_hex(&receipt.run_id, "run_id")?;
    validate_git_oid_hex(&receipt.base_head, "base_head")?;
    validate_git_oid_hex(&receipt.candidate_tree, "candidate_tree")?;
    validate_sha256_hex(&receipt.producer_sha256, "producer_sha256")?;
    validate_nonempty_token(&receipt.host_os, "host_os")?;
    validate_nonempty_token(&receipt.host_arch, "host_arch")?;
    validate_sha256_hex(&receipt.manifest_sha256, "manifest_sha256")?;
    if receipt.capture_manifest_sha256 != "unused" {
        validate_sha256_hex(&receipt.capture_manifest_sha256, "capture_manifest_sha256")?;
    }
    if receipt.steps.is_empty() {
        return Err(LedgerError::InvalidInput(
            "receipt must contain at least one verification step".to_owned(),
        ));
    }
    let mut has_failed = false;
    let mut has_blocked = false;
    let mut has_skipped = false;
    for (idx, step) in receipt.steps.iter().enumerate() {
        validate_nonempty_token(&step.suite, &format!("steps[{idx}].suite"))?;
        validate_nonempty_token(&step.check, &format!("steps[{idx}].check"))?;
        match StepOutcome::from(step.outcome) {
            StepOutcome::Executed => {}
            StepOutcome::Failed => has_failed = true,
            StepOutcome::Blocked => has_blocked = true,
            StepOutcome::Skipped => has_skipped = true,
        }
    }
    if has_skipped && !receipt.skip_lean {
        return Err(LedgerError::InvalidInput(
            "skipped step requires skip_lean = true".to_owned(),
        ));
    }

    match receipt.result {
        ReceiptDisposition::Passed => {
            if receipt.skip_lean || receipt.skip_cache_get {
                return Err(LedgerError::InvalidInput(
                    "passed receipt cannot set skip_lean or skip_cache_get".to_owned(),
                ));
            }
            if has_failed || has_blocked || has_skipped {
                return Err(LedgerError::InvalidInput(
                    "passed receipt cannot contain non-executed steps".to_owned(),
                ));
            }
        }
        ReceiptDisposition::Incomplete => {
            if has_failed || has_blocked {
                return Err(LedgerError::InvalidInput(
                    "incomplete receipt cannot contain failed or blocked steps".to_owned(),
                ));
            }
            if !receipt.skip_lean && !receipt.skip_cache_get && !has_skipped {
                return Err(LedgerError::InvalidInput(
                    "incomplete receipt must set skip_lean or skip_cache_get".to_owned(),
                ));
            }
        }
        ReceiptDisposition::Failed => {
            if !has_failed && !has_blocked && !has_skipped {
                return Err(LedgerError::InvalidInput(
                    "failed receipt cannot have exclusively executed steps".to_owned(),
                ));
            }
        }
    }

    Ok((canonical, receipt, legacy_raw))
}

/// Normalizes `FileStat::st_mode` to `u32` across Unix platforms (`u16` on macOS, `u32` on Linux).
#[cfg(unix)]
#[allow(clippy::useless_conversion)]
pub(crate) fn unix_stat_mode(st: &nix::sys::stat::FileStat) -> u32 {
    u32::from(st.st_mode)
}

/// Normalizes `FileStat::st_dev` to `u64` across Unix platforms (`i32` on macOS, `u64` on Linux).
#[cfg(unix)]
#[allow(clippy::unnecessary_cast)]
fn unix_stat_dev(st: &nix::sys::stat::FileStat) -> u64 {
    st.st_dev as u64
}

/// Pure Unix trust boundary check for private ledger directories and files:
/// must be owned by `expected_uid` with zero group/other permission bits
/// (`0700` for directories, `0600` for files).
#[cfg_attr(not(unix), allow(dead_code))]
pub(crate) fn verify_private_unix_stat(
    uid: u32,
    mode: u32,
    expected_uid: u32,
    label: &str,
) -> Result<(), LedgerError> {
    if uid != expected_uid {
        return Err(LedgerError::Path(format!(
            "{label} is owned by uid {uid}, expected {expected_uid}"
        )));
    }
    if mode & 0o077 != 0 {
        return Err(LedgerError::Path(format!(
            "{label} must be private (no group or other permissions)"
        )));
    }
    Ok(())
}

#[cfg(unix)]
#[derive(Clone, Copy)]
enum LockMode {
    Shared,
    Exclusive,
}

#[cfg(unix)]
fn entries_filename(size: u64) -> String {
    format!("entries.{size}.jsonl")
}

#[cfg(unix)]
fn parse_entries_generation(name: &[u8]) -> Option<u64> {
    let rest = name.strip_prefix(b"entries.")?;
    let digits = rest.strip_suffix(b".jsonl")?;
    let text = std::str::from_utf8(digits).ok()?;
    text.parse::<TreeSize>().ok().map(TreeSize::get)
}

/// Matches only the exact temporary filenames generated by [`unique_temp_name`]:
/// `.tmp.entries.<pid>.<seq>` or `.tmp.head.<pid>.<seq>` with canonical
/// decimal numbers and a nonzero PID.
#[cfg(unix)]
fn is_ledger_temp_file(name: &[u8]) -> bool {
    let rest = match name
        .strip_prefix(b".tmp.entries.")
        .or_else(|| name.strip_prefix(b".tmp.head."))
    {
        Some(rest) => rest,
        None => return false,
    };
    let Ok(text) = std::str::from_utf8(rest) else {
        return false;
    };
    let Some((pid, seq)) = text.split_once('.') else {
        return false;
    };
    let pid_ok = !pid.is_empty()
        && !pid.starts_with('0')
        && pid.bytes().all(|b| b.is_ascii_digit())
        && pid.parse::<u32>().is_ok_and(|p| p > 0);
    let seq_ok = seq.parse::<TreeSize>().is_ok();
    pid_ok && seq_ok
}

/// Exact POSIX `S_ISREG` check using `S_IFMT` mask (avoids matching `S_IFSOCK`
/// or `S_IFLNK`, which share bits with `S_IFREG`).
#[cfg(unix)]
fn is_exact_regular_file(mode: nix::sys::stat::mode_t) -> bool {
    use nix::sys::stat::SFlag;
    (SFlag::from_bits_truncate(mode) & SFlag::S_IFMT) == SFlag::S_IFREG
}

/// Exact POSIX `S_ISLNK` check using `S_IFMT` mask.
#[cfg(unix)]
fn is_exact_symlink(mode: nix::sys::stat::mode_t) -> bool {
    use nix::sys::stat::SFlag;
    (SFlag::from_bits_truncate(mode) & SFlag::S_IFMT) == SFlag::S_IFLNK
}

/// Exact POSIX `S_ISDIR` check using `S_IFMT` mask.
#[cfg(unix)]
fn is_exact_directory(mode: nix::sys::stat::mode_t) -> bool {
    use nix::sys::stat::SFlag;
    (SFlag::from_bits_truncate(mode) & SFlag::S_IFMT) == SFlag::S_IFDIR
}

/// Normalizes a ledger directory path without following symlinks and splits it
/// into `(normalized_abs, parent_dir, leaf_name)`. Strips trailing directory
/// separators and `.` components so a symlink supplied as `link/` is still
/// inspected with `O_NOFOLLOW` at `leaf_name`.
#[cfg(unix)]
fn split_ledger_dir_path(dir: &Path) -> Result<(PathBuf, PathBuf, OsString), LedgerError> {
    if dir.as_os_str().is_empty() {
        return Err(LedgerError::Path(
            "ledger directory path is empty".to_owned(),
        ));
    }
    let abs = std::path::absolute(dir).map_err(|source| LedgerError::Io {
        context: dir.display().to_string(),
        source,
    })?;
    // `Path::components()` normalizes trailing `/` and `.` segments without I/O.
    let normalized: PathBuf = abs.components().collect();
    let Some(leaf_name) = normalized.file_name() else {
        return Err(LedgerError::Path(format!(
            "refusing invalid ledger directory path {}",
            normalized.display()
        )));
    };
    let Some(parent) = normalized.parent() else {
        return Err(LedgerError::Path(format!(
            "refusing filesystem root as ledger directory {}",
            normalized.display()
        )));
    };
    Ok((
        normalized.clone(),
        parent.to_path_buf(),
        leaf_name.to_os_string(),
    ))
}

#[cfg(unix)]
fn split_regular_file_path(path: &Path) -> Result<(PathBuf, PathBuf, OsString), LedgerError> {
    if path.as_os_str().is_empty() {
        return Err(LedgerError::Path("file path is empty".to_owned()));
    }
    if path.as_os_str().as_encoded_bytes().ends_with(b"/") {
        return Err(LedgerError::Path(format!(
            "file path {} must not end with a directory separator",
            path.display()
        )));
    }
    let Some(raw_last) = path.components().next_back() else {
        return Err(LedgerError::Path("file path is empty".to_owned()));
    };
    if !matches!(raw_last, std::path::Component::Normal(_)) {
        return Err(LedgerError::Path(format!(
            "file path {} must end with a regular filename",
            path.display()
        )));
    }
    let abs = std::path::absolute(path).map_err(|source| LedgerError::Io {
        context: path.display().to_string(),
        source,
    })?;
    let normalized: PathBuf = abs.components().collect();
    let Some(leaf_name) = normalized.file_name() else {
        return Err(LedgerError::Path(format!(
            "invalid file path {}",
            normalized.display()
        )));
    };
    let Some(parent) = normalized.parent() else {
        return Err(LedgerError::Path(format!(
            "file path {} has no parent directory",
            normalized.display()
        )));
    };
    Ok((
        normalized.clone(),
        parent.to_path_buf(),
        leaf_name.to_os_string(),
    ))
}

#[cfg(unix)]
fn open_parent_dir(parent: &Path) -> Result<File, LedgerError> {
    use nix::fcntl::{OFlag, open};
    use nix::sys::stat::Mode;

    let fd = open(
        parent,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| LedgerError::Io {
        context: parent.display().to_string(),
        source: io::Error::from(errno),
    })?;
    Ok(File::from(fd))
}

/// Walks parent directory descriptors from a pinned `candidate` fd via
/// `openat("..")` to determine whether `candidate` is identical to or a
/// descendant of `(target_dev, target_ino)`, immune to pathname/symlink races.
#[cfg(unix)]
fn is_same_or_descendant_fd(
    candidate: &File,
    target_dev: u64,
    target_ino: u64,
    label: &str,
) -> Result<bool, LedgerError> {
    use nix::fcntl::{OFlag, openat};
    use nix::sys::stat::{Mode, fstat};

    const MAX_ANCESTOR_HOPS: usize = 4096;

    let cur_stat = fstat(candidate).map_err(|errno| LedgerError::Io {
        context: label.to_owned(),
        source: io::Error::from(errno),
    })?;
    let mut cur_dev = cur_stat.st_dev as u64;
    let mut cur_ino = cur_stat.st_ino as u64;
    if cur_dev == target_dev && cur_ino == target_ino {
        return Ok(true);
    }

    let mut owned_cur: Option<File> = None;
    for _ in 0..MAX_ANCESTOR_HOPS {
        let cur_ref = owned_cur.as_ref().unwrap_or(candidate);
        let parent_fd = openat(
            cur_ref,
            "..",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| LedgerError::Io {
            context: label.to_owned(),
            source: io::Error::from(errno),
        })?;
        let parent_stat = fstat(&parent_fd).map_err(|errno| LedgerError::Io {
            context: label.to_owned(),
            source: io::Error::from(errno),
        })?;
        let parent_dev = parent_stat.st_dev as u64;
        let parent_ino = parent_stat.st_ino as u64;
        if parent_dev == target_dev && parent_ino == target_ino {
            return Ok(true);
        }
        if parent_dev == cur_dev && parent_ino == cur_ino {
            return Ok(false);
        }
        cur_dev = parent_dev;
        cur_ino = parent_ino;
        owned_cur = Some(File::from(parent_fd));
    }
    Err(LedgerError::Path(format!(
        "directory ancestor walk exceeded {MAX_ANCESTOR_HOPS} hops for {label}"
    )))
}

/// Pinned, locked handle to a private Unix ledger directory.
#[cfg(unix)]
struct LedgerDir {
    dir_file: File,
    euid: u32,
    path: PathBuf,
}

#[cfg(unix)]
impl LedgerDir {
    fn open(dir: &Path, mode: LockMode) -> Result<Self, LedgerError> {
        let (normalized, parent, leaf_name) = split_ledger_dir_path(dir)?;
        let parent_file = open_parent_dir(&parent)?;
        Self::open_in_parent(&parent_file, &leaf_name, &normalized, mode)
    }

    fn open_in_parent(
        parent_file: &File,
        leaf_name: &OsString,
        display_path: &Path,
        mode: LockMode,
    ) -> Result<Self, LedgerError> {
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag, openat};
        use nix::sys::stat::{Mode, fstat, fstatat};
        use nix::unistd::geteuid;

        let euid = geteuid().as_raw();
        let fd = openat(
            parent_file,
            leaf_name.as_os_str(),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| match errno {
            Errno::ELOOP => LedgerError::Path(format!(
                "refusing symlinked ledger directory {}",
                display_path.display()
            )),
            Errno::ENOTDIR => {
                let is_symlink = fstatat(
                    parent_file,
                    leaf_name.as_os_str(),
                    AtFlags::AT_SYMLINK_NOFOLLOW,
                )
                .map(|st| is_exact_symlink(st.st_mode))
                .unwrap_or(false);
                if is_symlink {
                    LedgerError::Path(format!(
                        "refusing symlinked ledger directory {}",
                        display_path.display()
                    ))
                } else {
                    LedgerError::Path(format!(
                        "ledger path {} is not a directory",
                        display_path.display()
                    ))
                }
            }
            other => LedgerError::Io {
                context: display_path.display().to_string(),
                source: io::Error::from(other),
            },
        })?;
        let stat = fstat(&fd).map_err(|errno| LedgerError::Io {
            context: display_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        verify_private_unix_stat(
            stat.st_uid,
            unix_stat_mode(&stat),
            euid,
            &display_path.display().to_string(),
        )?;
        let dir_file = File::from(fd);
        acquire_lock(&dir_file, display_path, mode)?;
        Ok(Self {
            dir_file,
            euid,
            path: display_path.to_path_buf(),
        })
    }

    fn read_file_bounded(&self, name: &str, max_bytes: u64) -> Result<Vec<u8>, LedgerError> {
        use nix::errno::Errno;
        use nix::fcntl::{OFlag, openat};
        use nix::sys::stat::{Mode, fstat};

        let fd = openat(
            &self.dir_file,
            name,
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| match errno {
            Errno::ELOOP => LedgerError::Path(format!(
                "refusing symlinked ledger file {name} in {}",
                self.path.display()
            )),
            other => LedgerError::Io {
                context: self.path.join(name).display().to_string(),
                source: io::Error::from(other),
            },
        })?;
        let stat = fstat(&fd).map_err(|errno| LedgerError::Io {
            context: self.path.join(name).display().to_string(),
            source: io::Error::from(errno),
        })?;
        if !is_exact_regular_file(stat.st_mode) {
            return Err(LedgerError::Path(format!(
                "ledger file {name} is not a regular file"
            )));
        }
        verify_private_unix_stat(stat.st_uid, unix_stat_mode(&stat), self.euid, name)?;
        read_bounded(File::from(fd), max_bytes, name)
    }

    fn write_staged_file(&self, tag: &str, bytes: &[u8]) -> Result<StagedFile<'_>, LedgerError> {
        use nix::fcntl::{OFlag, openat};
        use nix::sys::stat::Mode;

        let tmp_name = unique_temp_name(tag);
        let fd = openat(
            &self.dir_file,
            tmp_name.as_str(),
            OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::from_bits_truncate(0o600),
        )
        .map_err(|errno| LedgerError::Io {
            context: self.path.join(&tmp_name).display().to_string(),
            source: io::Error::from(errno),
        })?;
        let staged = StagedFile {
            dir: self,
            tmp_name: Some(tmp_name),
        };
        let mut file = File::from(fd);
        file.write_all(bytes).map_err(|source| LedgerError::Io {
            context: self.path.display().to_string(),
            source,
        })?;
        file.sync_all().map_err(|source| LedgerError::Io {
            context: self.path.display().to_string(),
            source,
        })?;
        Ok(staged)
    }

    /// Confirms the directory is empty, or contains only recognizable
    /// interrupted-initialization artifacts (a zero-byte private regular
    /// `entries.0.jsonl` and/or private regular ledger-generated temp files,
    /// with no `head.json`), reclaiming only those interrupted-init artifacts.
    fn prepare_for_init(&self) -> Result<(), LedgerError> {
        use nix::dir::Dir;
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag};
        use nix::sys::stat::{Mode, fstatat};

        let mut dir = Dir::openat(
            &self.dir_file,
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| LedgerError::Io {
            context: self.path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let mut recoverable = Vec::new();
        for entry in dir.iter() {
            let entry = entry.map_err(|errno| LedgerError::Io {
                context: self.path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            let bytes = entry.file_name().to_bytes();
            if bytes == b"." || bytes == b".." {
                continue;
            }
            let is_temp = is_ledger_temp_file(bytes);
            let is_empty_gen0 = bytes == b"entries.0.jsonl";
            if is_temp || is_empty_gen0 {
                let st = fstatat(
                    &self.dir_file,
                    entry.file_name(),
                    AtFlags::AT_SYMLINK_NOFOLLOW,
                )
                .map_err(|errno| LedgerError::Io {
                    context: self.path.display().to_string(),
                    source: io::Error::from(errno),
                })?;
                let is_reg = is_exact_regular_file(st.st_mode);
                let is_private = st.st_uid == self.euid && (unix_stat_mode(&st) & 0o077 == 0);
                let size_ok = !is_empty_gen0 || st.st_size == 0;
                if is_reg && is_private && size_ok {
                    recoverable.push(entry.file_name().to_owned());
                    continue;
                }
            }
            return Err(LedgerError::Path(format!(
                "ledger directory {} must be empty to initialize",
                self.path.display()
            )));
        }
        drop(dir);
        for name in recoverable {
            if let Err(errno) = nix::unistd::unlinkat(
                &self.dir_file,
                name.as_c_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            ) && errno != Errno::ENOENT
            {
                return Err(LedgerError::Io {
                    context: self.path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        }
        Ok(())
    }

    /// Removes orphaned private regular ledger-generated
    /// `.tmp.{entries,head}.<pid>.<seq>` files and non-active
    /// `entries.<n>.jsonl` generation files left behind by an interrupted prior
    /// append. Unrelated files, directories, symlinks, and special files are
    /// never removed.
    fn cleanup_orphans(&self, active_size: u64) -> Result<(), LedgerError> {
        use nix::dir::Dir;
        use nix::fcntl::{AtFlags, OFlag};
        use nix::sys::stat::{Mode, fstatat};

        let mut dir = Dir::openat(
            &self.dir_file,
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| LedgerError::Io {
            context: self.path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let mut stale = Vec::new();
        for entry in dir.iter() {
            let entry = entry.map_err(|errno| LedgerError::Io {
                context: self.path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            let bytes = entry.file_name().to_bytes();
            let is_tmp = is_ledger_temp_file(bytes);
            let is_stale_gen =
                parse_entries_generation(bytes).is_some_and(|gen_size| gen_size != active_size);
            if is_tmp || is_stale_gen {
                let Ok(st) = fstatat(
                    &self.dir_file,
                    entry.file_name(),
                    AtFlags::AT_SYMLINK_NOFOLLOW,
                ) else {
                    continue;
                };
                let is_reg = is_exact_regular_file(st.st_mode);
                let is_private = st.st_uid == self.euid && (unix_stat_mode(&st) & 0o077 == 0);
                if is_reg && is_private {
                    stale.push(entry.file_name().to_owned());
                }
            }
        }
        drop(dir);
        for name in stale {
            let _ = nix::unistd::unlinkat(
                &self.dir_file,
                name.as_c_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
        }
        Ok(())
    }

    fn unlink_file(&self, name: &str) {
        let _ = nix::unistd::unlinkat(
            &self.dir_file,
            name,
            nix::unistd::UnlinkatFlags::NoRemoveDir,
        );
    }

    fn sync_dir(&self) -> Result<(), LedgerError> {
        // Ignore EINVAL on filesystems that do not support fsync on dir fds.
        if let Err(err) = self.dir_file.sync_all()
            && !matches!(err.raw_os_error(), Some(nix::libc::EINVAL))
        {
            return Err(LedgerError::Io {
                context: self.path.display().to_string(),
                source: err,
            });
        }
        Ok(())
    }
}

#[cfg(unix)]
impl Drop for LedgerDir {
    fn drop(&mut self) {
        // Explicitly unlock before close so a concurrently forked child that
        // has not yet reached exec(2) cannot keep the flock held past drop.
        let _ = self.dir_file.unlock();
    }
}

#[cfg(unix)]
struct StagedFile<'a> {
    dir: &'a LedgerDir,
    tmp_name: Option<String>,
}

#[cfg(unix)]
impl StagedFile<'_> {
    /// Atomically links the staged file to a new `target_name`, refusing to
    /// overwrite an existing file.
    fn commit_new(mut self, target_name: &str) -> Result<(), LedgerError> {
        let tmp_name = self.tmp_name.take().expect("staged file uncommitted");
        let res = nix::unistd::linkat(
            &self.dir.dir_file,
            tmp_name.as_str(),
            &self.dir.dir_file,
            target_name,
            nix::fcntl::AtFlags::empty(),
        );
        let _ = nix::unistd::unlinkat(
            &self.dir.dir_file,
            tmp_name.as_str(),
            nix::unistd::UnlinkatFlags::NoRemoveDir,
        );
        res.map_err(|errno| match errno {
            nix::errno::Errno::EEXIST => LedgerError::Path(format!(
                "ledger file {target_name} already exists in {}",
                self.dir.path.display()
            )),
            other => LedgerError::Io {
                context: self.dir.path.join(target_name).display().to_string(),
                source: io::Error::from(other),
            },
        })
    }

    fn commit(mut self, target_name: &str) -> Result<(), LedgerError> {
        let tmp_name = self.tmp_name.take().expect("staged file uncommitted");
        nix::fcntl::renameat(
            &self.dir.dir_file,
            tmp_name.as_str(),
            &self.dir.dir_file,
            target_name,
        )
        .map_err(|errno| {
            let _ = nix::unistd::unlinkat(
                &self.dir.dir_file,
                tmp_name.as_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
            LedgerError::Io {
                context: self.dir.path.join(target_name).display().to_string(),
                source: io::Error::from(errno),
            }
        })
    }
}

#[cfg(unix)]
impl Drop for StagedFile<'_> {
    fn drop(&mut self) {
        if let Some(tmp_name) = self.tmp_name.take() {
            let _ = nix::unistd::unlinkat(
                &self.dir.dir_file,
                tmp_name.as_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
        }
    }
}

#[cfg(unix)]
fn acquire_lock(file: &File, path: &Path, mode: LockMode) -> Result<(), LedgerError> {
    let result = match mode {
        LockMode::Shared => file.try_lock_shared(),
        LockMode::Exclusive => file.try_lock(),
    };
    match result {
        Ok(()) => Ok(()),
        Err(fs::TryLockError::WouldBlock) => Err(LedgerError::Locked(format!(
            "another merci process holds a lock on {}",
            path.display()
        ))),
        Err(fs::TryLockError::Error(source)) => Err(LedgerError::Io {
            context: path.display().to_string(),
            source,
        }),
    }
}

fn read_bounded(
    mut reader: impl Read,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, LedgerError> {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 32 * 1024];
    loop {
        let read = reader.read(&mut chunk).map_err(|source| LedgerError::Io {
            context: label.to_owned(),
            source,
        })?;
        if read == 0 {
            break;
        }
        if (buf.len() as u64).saturating_add(read as u64) > max_bytes {
            return Err(LedgerError::InvalidInput(format!(
                "{label} exceeds maximum size of {max_bytes} bytes"
            )));
        }
        buf.extend_from_slice(&chunk[..read]);
    }
    Ok(buf)
}

/// Reads an external input file (receipt or proof bundle) without following
/// symlinks, refusing non-regular files and inputs exceeding `max_bytes`.
///
/// # Errors
///
/// Returns [`LedgerError::Path`], [`LedgerError::InvalidInput`], or
/// [`LedgerError::Io`].
pub fn read_regular_input(path: &Path, max_bytes: u64) -> Result<Vec<u8>, LedgerError> {
    #[cfg(unix)]
    let file = {
        use nix::errno::Errno;
        use nix::fcntl::{OFlag, open};
        use nix::sys::stat::{Mode, fstat};

        let fd = open(
            path,
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| match errno {
            Errno::ELOOP => LedgerError::Path(format!("refusing symbolic link {}", path.display())),
            other => LedgerError::Io {
                context: path.display().to_string(),
                source: io::Error::from(other),
            },
        })?;
        let stat = fstat(&fd).map_err(|errno| LedgerError::Io {
            context: path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if !is_exact_regular_file(stat.st_mode) {
            return Err(LedgerError::Path(format!(
                "{} is not a regular file",
                path.display()
            )));
        }
        File::from(fd)
    };
    #[cfg(not(unix))]
    let file = {
        let meta = fs::symlink_metadata(path).map_err(|source| LedgerError::Io {
            context: path.display().to_string(),
            source,
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(LedgerError::Path(format!(
                "{} must be a regular non-symlink file",
                path.display()
            )));
        }
        File::open(path).map_err(|source| LedgerError::Io {
            context: path.display().to_string(),
            source,
        })?
    };
    read_bounded(file, max_bytes, &path.display().to_string())
}

#[cfg(unix)]
fn unique_temp_name(tag: &str) -> String {
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    format!(".tmp.{tag}.{}.{seq}", std::process::id())
}

fn encode_head_schema(head: TreeHead, schema: &str) -> Result<Vec<u8>, LedgerError> {
    let payload = HeadFile {
        schema: schema.to_owned(),
        size: head.size().get(),
        root: digest_hex(&head.root()),
    };
    let raw = serde_json::to_vec(&payload)
        .map_err(|e| LedgerError::InvalidInput(format!("cannot encode {schema}: {e}")))?;
    let mut canonical = canonicalize_json_bytes(&raw)?.into_bytes();
    canonical.push(b'\n');
    Ok(canonical)
}

/// Encodes a validated [`LedgerHead`] as canonical RFC 8785 JSON
/// (`merci.ledger.checkpoint.v1`, `\n`-terminated), matching
/// [`write_checkpoint`] and round-tripping through [`parse_checkpoint_bytes`].
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `head` fails
/// [`LedgerHead::to_tree_head`] validation or exceeds [`MAX_CHECKPOINT_BYTES`].
pub fn encode_checkpoint_json(head: &LedgerHead) -> Result<String, LedgerError> {
    let tree_head = head.to_tree_head()?;
    let bytes = encode_head_schema(tree_head, CHECKPOINT_SCHEMA)?;
    let _ = parse_checkpoint_bytes(&bytes)?;
    String::from_utf8(bytes)
        .map_err(|e| LedgerError::InvalidInput(format!("encoded checkpoint is not UTF-8: {e}")))
}

/// Validates and encodes a [`ConsistencyBundle`] as UTF-8 JSON (`\n`-terminated)
/// within [`MAX_PROOF_BUNDLE_BYTES`], preferring pretty formatting and falling
/// back to compact JSON when needed.
///
/// Cryptographically verifies the bundle via RFC 9162 consistency rules and
/// round-trips the encoded bytes through [`parse_consistency_bundle`] so
/// exported proofs always satisfy both Rust and browser parser budgets.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if serialization fails or the bundle
/// violates schema or byte/node limits, or [`LedgerError::Proof`] if the RFC
/// 9162 consistency proof does not verify.
pub fn encode_consistency_bundle_json(bundle: &ConsistencyBundle) -> Result<String, LedgerError> {
    let mut encoded = serde_json::to_string_pretty(bundle).map_err(|e| {
        LedgerError::InvalidInput(format!("cannot encode consistency proof bundle: {e}"))
    })?;
    encoded.push('\n');
    if encoded.len() as u64 > MAX_PROOF_BUNDLE_BYTES {
        encoded = serde_json::to_string(bundle).map_err(|e| {
            LedgerError::InvalidInput(format!("cannot encode consistency proof bundle: {e}"))
        })?;
        encoded.push('\n');
    }
    if encoded.len() as u64 > MAX_PROOF_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "encoded consistency proof bundle exceeds maximum size of {MAX_PROOF_BUNDLE_BYTES} bytes"
        )));
    }
    let parsed = parse_consistency_bundle(encoded.as_bytes())?;
    let _ = parse_and_verify_consistency(&parsed, None, None)?;
    Ok(encoded)
}

#[cfg(unix)]
fn encode_head_json(head: TreeHead) -> Result<Vec<u8>, LedgerError> {
    encode_head_schema(head, HEAD_SCHEMA)
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum LoadMode {
    Core,
    WithSummaries,
    WithFullRecords,
}

#[cfg(unix)]
struct VerifiedLedger {
    raw_entries: Vec<u8>,
    leaves: Vec<LeafHash>,
    run_ids: BTreeSet<String>,
    summaries: Vec<LedgerEntrySummary>,
    records: Vec<VerifiedReceiptRecord>,
    head: TreeHead,
}

#[cfg(unix)]
fn load_and_verify(ledger: &LedgerDir, mode: LoadMode) -> Result<VerifiedLedger, LedgerError> {
    let head_bytes = ledger.read_file_bounded("head.json", MAX_CHECKPOINT_BYTES)?;
    let Some(head_trimmed) = head_bytes.strip_suffix(b"\n") else {
        return Err(LedgerError::Integrity(
            "head.json must end with a newline".to_owned(),
        ));
    };
    let head_canonical = canonicalize_json_bytes(head_trimmed).map_err(|e| {
        LedgerError::Integrity(format!("head.json is not valid canonical JSON: {e}"))
    })?;
    if head_canonical.as_bytes() != head_trimmed {
        return Err(LedgerError::Integrity(
            "head.json is not in exact RFC 8785 canonical form".to_owned(),
        ));
    }
    let head_root = parse_root_object(&head_canonical, "head.json")
        .map_err(|e| LedgerError::Integrity(e.to_string()))?;
    let head_file: HeadFile = serde_json::from_value(head_root).map_err(|e| {
        LedgerError::Integrity(format!(
            "malformed head.json: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if head_file.schema != HEAD_SCHEMA {
        return Err(LedgerError::Integrity(format!(
            "unsupported head.json schema {}",
            quote_untrusted(&head_file.schema)
        )));
    }
    let stored_head = LedgerHead {
        size: head_file.size,
        root: head_file.root,
    }
    .to_tree_head()
    .map_err(|e| LedgerError::Integrity(format!("invalid head.json: {e}")))?;

    let active_entries = entries_filename(stored_head.size().get());
    let raw_entries = ledger.read_file_bounded(&active_entries, MAX_LEDGER_BYTES)?;
    if !raw_entries.is_empty() && !raw_entries.ends_with(b"\n") {
        return Err(LedgerError::Integrity(format!(
            "{active_entries} must end with a newline"
        )));
    }

    let mut leaves = Vec::new();
    let mut run_ids = BTreeSet::new();
    let mut summaries = Vec::new();
    let mut records = Vec::new();
    if !raw_entries.is_empty() {
        for (idx, line) in raw_entries[..raw_entries.len() - 1]
            .split(|&b| b == b'\n')
            .enumerate()
        {
            if leaves.len() >= MAX_LEDGER_ENTRIES {
                return Err(LedgerError::Integrity(format!(
                    "{active_entries} exceeds maximum of {MAX_LEDGER_ENTRIES} entries"
                )));
            }
            if line.is_empty() {
                return Err(LedgerError::Integrity(format!(
                    "{active_entries} contains blank line at index {idx}"
                )));
            }
            let (canonical, receipt, legacy_raw) = admit_committed_receipt(line).map_err(|e| {
                LedgerError::Integrity(format!("{active_entries} line {idx} invalid: {e}"))
            })?;
            if canonical.as_bytes() != line {
                return Err(LedgerError::Integrity(format!(
                    "{active_entries} line {idx} is not in exact RFC 8785 canonical form"
                )));
            }
            if !run_ids.insert(receipt.run_id.clone()) {
                return Err(LedgerError::Integrity(format!(
                    "{active_entries} contains duplicate run_id {} at index {idx}",
                    receipt.run_id
                )));
            }
            let leaf = leaf_hash(canonical.as_bytes());
            match mode {
                LoadMode::Core => {}
                LoadMode::WithSummaries => {
                    summaries.push(LedgerEntrySummary {
                        index: idx as u64,
                        run_id: receipt.run_id,
                        leaf_hash: digest_hex(&leaf.digest()),
                        result: receipt.result,
                        base_head: receipt.base_head,
                        candidate_tree: receipt.candidate_tree,
                        step_count: receipt.steps.len(),
                        skip_lean: receipt.skip_lean,
                        skip_cache_get: receipt.skip_cache_get,
                    });
                }
                LoadMode::WithFullRecords => {
                    records.push(VerifiedReceiptRecord {
                        index: idx as u64,
                        run_id: receipt.run_id,
                        leaf_hash: digest_hex(&leaf.digest()),
                        result: receipt.result,
                        base_head: receipt.base_head,
                        candidate_tree: receipt.candidate_tree,
                        producer_sha256: receipt.producer_sha256,
                        host_os: receipt.host_os,
                        host_arch: receipt.host_arch,
                        manifest_sha256: receipt.manifest_sha256,
                        capture_manifest_sha256: receipt.capture_manifest_sha256,
                        skip_lean: receipt.skip_lean,
                        skip_cache_get: receipt.skip_cache_get,
                        steps: receipt
                            .steps
                            .into_iter()
                            .map(|s| VerifiedStepRecord {
                                suite: s.suite,
                                check: s.check,
                                outcome: StepOutcome::from(s.outcome),
                            })
                            .collect(),
                        inclusion_proof: Vec::new(),
                        committed_receipt: legacy_raw,
                    });
                }
            }
            leaves.push(leaf);
        }
    }

    let computed = tree_head(&leaves);
    if computed != stored_head {
        return Err(LedgerError::Integrity(format!(
            "head.json mismatch: stored (size={}, root={:x}) vs computed (size={}, root={:x})",
            stored_head.size().get(),
            stored_head.root(),
            computed.size().get(),
            computed.root(),
        )));
    }

    Ok(VerifiedLedger {
        raw_entries,
        leaves,
        run_ids,
        summaries,
        records,
        head: computed,
    })
}

#[cfg(unix)]
fn verify_extension(
    leaves: &[LeafHash],
    current: TreeHead,
    previous: &LedgerHead,
) -> Result<(), LedgerError> {
    let prev_head = previous.to_tree_head()?;
    let prev_size = prev_head.size().get();
    let cur_size = current.size().get();
    if prev_size > cur_size {
        return Err(LedgerError::Proof(format!(
            "ledger rollback detected: current size {cur_size} < previous size {prev_size}"
        )));
    }
    if prev_size == cur_size {
        if prev_head.root() != current.root() {
            return Err(LedgerError::Proof(format!(
                "ledger equivocation at size {cur_size}: expected root {:x}, found {:x}",
                prev_head.root(),
                current.root()
            )));
        }
    } else if let Some(prefix) = NonZeroU64::new(prev_size) {
        let proof = consistency_proof(leaves, prefix)
            .map_err(|e| LedgerError::Proof(format!("consistency proof failed: {e}")))?;
        verify_consistency(prev_head, current, &proof).map_err(|e| {
            LedgerError::Proof(format!(
                "ledger is not an append-only extension of previous head: {e}"
            ))
        })?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn unsupported_storage_platform() -> LedgerError {
    LedgerError::Path(
        "ledger storage operations require Unix for atomic directory locking and private file permissions"
            .to_owned(),
    )
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum InitFault {
    None,
    #[cfg(test)]
    StopAfterEmptyEntries,
}

#[cfg(unix)]
fn init_ledger_inner(dir: &Path, fault: InitFault) -> Result<LedgerHead, LedgerError> {
    use nix::errno::Errno;
    use nix::sys::stat::{Mode, mkdirat};
    use std::os::unix::fs::DirBuilderExt as _;

    let (normalized, parent, leaf_name) = split_ledger_dir_path(dir)?;
    if !parent.exists() {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&parent)
            .map_err(|source| LedgerError::Io {
                context: parent.display().to_string(),
                source,
            })?;
    }
    let parent_file = open_parent_dir(&parent)?;
    match mkdirat(
        &parent_file,
        leaf_name.as_os_str(),
        Mode::from_bits_truncate(0o700),
    ) {
        Ok(()) | Err(Errno::EEXIST) => {}
        Err(errno) => {
            return Err(LedgerError::Io {
                context: normalized.display().to_string(),
                source: io::Error::from(errno),
            });
        }
    }

    let ledger =
        LedgerDir::open_in_parent(&parent_file, &leaf_name, &normalized, LockMode::Exclusive)?;
    ledger.prepare_for_init()?;

    let empty = TreeHead::empty();
    let entries_name = entries_filename(0);
    let entries_stage = ledger.write_staged_file("entries", b"")?;
    let head_bytes = encode_head_json(empty)?;
    let head_stage = ledger.write_staged_file("head", &head_bytes)?;
    entries_stage.commit_new(&entries_name)?;

    #[cfg(test)]
    if fault == InitFault::StopAfterEmptyEntries {
        return Err(LedgerError::Io {
            context: "injected crash after publishing entries.0.jsonl".to_owned(),
            source: io::Error::other("injected init fault"),
        });
    }
    let _ = fault;

    if let Err(err) = ledger.sync_dir() {
        ledger.unlink_file(&entries_name);
        return Err(err);
    }
    if let Err(err) = head_stage.commit_new("head.json") {
        ledger.unlink_file(&entries_name);
        return Err(err);
    }
    ledger.sync_dir()?;
    Ok(LedgerHead::from_tree_head(empty))
}

/// Initializes a new private RFC 9162 verification receipt ledger at `dir`.
///
/// Refuses symlinks (including trailing slashes), non-empty directories, and
/// non-private permissions. Safely recovers an interrupted prior initialization
/// containing only empty `entries.0.jsonl` or ledger-generated temp files.
/// Storage operations require Unix.
///
/// # Errors
///
/// Returns [`LedgerError`] if `dir` already contains files, is a symlink, fails
/// Unix privacy checks, is locked, or cannot be written.
pub fn init_ledger(dir: &Path) -> Result<LedgerHead, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        init_ledger_inner(dir, InitFault::None)
    }
}

/// Validates, canonicalizes, and atomically appends a `merci.verify.receipt.v1`
/// receipt from `receipt_path` to the ledger at `dir`.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails integrity verification, the
/// receipt is invalid or duplicates an existing `run_id`, size limits are
/// exceeded, or locking/I/O fails.
pub fn append_receipt_file(dir: &Path, receipt_path: &Path) -> Result<AppendOutcome, LedgerError> {
    let bytes = read_regular_input(receipt_path, MAX_RECEIPT_BYTES as u64)?;
    append_receipt_bytes(dir, &bytes)
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum AppendFault {
    None,
    #[cfg(test)]
    StopBeforeHeadCommit,
    #[cfg(test)]
    StopBeforeOldEntriesGc,
}

#[cfg(unix)]
fn append_receipt_bytes_inner(
    dir: &Path,
    receipt_bytes: &[u8],
    preflight: Option<&PreflightLedger>,
    fault: AppendFault,
) -> Result<AppendOutcome, LedgerError> {
    let (canonical, receipt) = admit_receipt(receipt_bytes)?;
    let run_id = receipt.run_id;
    let ledger = LedgerDir::open(dir, LockMode::Exclusive)?;
    if let Some(expected) = preflight {
        let stat = nix::sys::stat::fstat(&ledger.dir_file).map_err(|errno| LedgerError::Io {
            context: ledger.path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let pinned_stat =
            nix::sys::stat::fstat(&expected.pinned_dir).map_err(|errno| LedgerError::Io {
                context: expected.dir.display().to_string(),
                source: io::Error::from(errno),
            })?;
        let cur_dev = stat.st_dev as u64;
        let cur_ino = stat.st_ino as u64;
        if pinned_stat.st_nlink == 0
            || cur_dev != expected.dev
            || cur_ino != expected.ino
            || cur_dev != pinned_stat.st_dev as u64
            || cur_ino != pinned_stat.st_ino as u64
        {
            return Err(LedgerError::Path(format!(
                "ledger directory {} was replaced during execution",
                ledger.path.display()
            )));
        }
        // Recheck every registered containment constraint against the final
        // locked descriptor so relocating the original inode beneath a
        // forbidden ancestor (e.g. an ignored checkout directory) is rejected.
        for (forbidden_fd, forbidden_path) in &expected.outside_dirs {
            let forbidden_stat =
                nix::sys::stat::fstat(forbidden_fd).map_err(|errno| LedgerError::Io {
                    context: forbidden_path.display().to_string(),
                    source: io::Error::from(errno),
                })?;
            if is_same_or_descendant_fd(
                &ledger.dir_file,
                forbidden_stat.st_dev as u64,
                forbidden_stat.st_ino as u64,
                &ledger.path.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "ledger directory {} moved inside forbidden directory {}",
                    ledger.path.display(),
                    forbidden_path.display()
                )));
            }
        }
        for (other_fd, other_path) in &expected.not_containing_dirs {
            if is_same_or_descendant_fd(
                other_fd,
                cur_dev,
                cur_ino,
                &other_path.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "{} moved inside ledger directory {}",
                    other_path.display(),
                    ledger.path.display()
                )));
            }
        }
    }
    let mut state = load_and_verify(&ledger, LoadMode::Core)?;
    if let Some(expected) = preflight {
        verify_extension(&state.leaves, state.head, &expected.head)?;
    }

    if state.run_ids.contains(&run_id) {
        return Err(LedgerError::DuplicateRunId(run_id));
    }
    if state.leaves.len() >= MAX_LEDGER_ENTRIES {
        return Err(LedgerError::InvalidInput(format!(
            "ledger has reached maximum capacity of {MAX_LEDGER_ENTRIES} entries"
        )));
    }
    let new_size_bytes = (state.raw_entries.len() as u64)
        .saturating_add(canonical.as_bytes().len() as u64)
        .saturating_add(1);
    if new_size_bytes > MAX_LEDGER_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "appending receipt would exceed maximum ledger size of {MAX_LEDGER_BYTES} bytes"
        )));
    }

    let previous_head = state.head;
    let prev_size = previous_head.size().get();
    let index = state.leaves.len() as u64;
    let new_leaf = leaf_hash(canonical.as_bytes());
    state.leaves.push(new_leaf);
    let new_head = tree_head(&state.leaves);
    let next_size = new_head.size().get();

    let consistency = if let Some(prefix) = NonZeroU64::new(prev_size) {
        let proof = consistency_proof(&state.leaves, prefix)
            .map_err(|e| LedgerError::Proof(format!("cannot construct consistency proof: {e}")))?;
        verify_consistency(previous_head, new_head, &proof)
            .map_err(|e| LedgerError::Proof(format!("self-check consistency failed: {e}")))?;
        Some(proof.nodes().iter().map(digest_hex).collect())
    } else {
        None
    };

    // Deterministically recover from any previously interrupted append before
    // publishing the next immutable generation snapshot.
    ledger.cleanup_orphans(prev_size)?;

    let mut updated_entries =
        Vec::with_capacity(state.raw_entries.len() + canonical.as_bytes().len() + 1);
    updated_entries.extend_from_slice(&state.raw_entries);
    updated_entries.extend_from_slice(canonical.as_bytes());
    updated_entries.push(b'\n');

    let prev_entries_name = entries_filename(prev_size);
    let next_entries_name = entries_filename(next_size);
    let updated_head_bytes = encode_head_json(new_head)?;

    let entries_stage = ledger.write_staged_file("entries", &updated_entries)?;
    let head_stage = ledger.write_staged_file("head", &updated_head_bytes)?;

    // Step 1: durably publish the immutable next-generation snapshot without
    // modifying `prev_entries_name`.
    entries_stage.commit_new(&next_entries_name)?;
    ledger.sync_dir()?;

    #[cfg(test)]
    if fault == AppendFault::StopBeforeHeadCommit {
        return Err(LedgerError::Io {
            context: "injected crash before head.json commit".to_owned(),
            source: io::Error::other("injected fault"),
        });
    }

    // Step 2: single atomic commit point swinging `head.json` to `next_size`.
    head_stage.commit("head.json")?;
    ledger.sync_dir()?;

    #[cfg(test)]
    if fault == AppendFault::StopBeforeOldEntriesGc {
        return Ok(AppendOutcome {
            index,
            run_id,
            leaf_hash: digest_hex(&new_leaf.digest()),
            previous_head: LedgerHead::from_tree_head(previous_head),
            head: LedgerHead::from_tree_head(new_head),
            consistency_proof: consistency,
        });
    }
    let _ = fault;

    // Step 3: best-effort reclamation of the superseded generation snapshot.
    ledger.unlink_file(&prev_entries_name);
    let _ = ledger.sync_dir();

    Ok(AppendOutcome {
        index,
        run_id,
        leaf_hash: digest_hex(&new_leaf.digest()),
        previous_head: LedgerHead::from_tree_head(previous_head),
        head: LedgerHead::from_tree_head(new_head),
        consistency_proof: consistency,
    })
}

/// Validates, canonicalizes, and atomically appends raw `merci.verify.receipt.v1`
/// JSON bytes to the ledger at `dir`.
///
/// # Errors
///
/// Same as [`append_receipt_file`].
pub fn append_receipt_bytes(
    dir: &Path,
    receipt_bytes: &[u8],
) -> Result<AppendOutcome, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, receipt_bytes);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        append_receipt_bytes_inner(dir, receipt_bytes, None, AppendFault::None)
    }
}

/// Validates, canonicalizes, and atomically appends raw `merci.verify.receipt.v1`
/// JSON bytes to the ledger verified earlier by [`preflight_append`].
///
/// Under the exclusive directory lock, confirms the ledger directory inode has
/// not been replaced and that the current head is an append-only extension of
/// the preflighted head before committing.
///
/// # Errors
///
/// Same as [`append_receipt_file`], plus [`LedgerError::Path`] if the ledger
/// directory was replaced or [`LedgerError::Proof`] if it forked or rolled back.
pub fn append_receipt_bytes_checked(
    preflight: &PreflightLedger,
    receipt_bytes: &[u8],
) -> Result<AppendOutcome, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (preflight, receipt_bytes);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        append_receipt_bytes_inner(
            &preflight.dir,
            receipt_bytes,
            Some(preflight),
            AppendFault::None,
        )
    }
}

/// Verifies every entry, canonical JSON encoding, `run_id` uniqueness, and
/// Merkle commitment in `dir`. When `previous` is provided, also proves that
/// the current head matches or is a valid append-only extension of `previous`.
///
/// # Errors
///
/// Returns [`LedgerError::Integrity`] or [`LedgerError::Proof`] on any
/// tampering, truncation, rewrite, or equivocation.
pub fn verify_ledger(
    dir: &Path,
    previous: Option<&LedgerHead>,
) -> Result<LedgerVerifyReport, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, previous);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::Core)?;

        let consistency_verified = if let Some(prev) = previous {
            verify_extension(&state.leaves, state.head, prev)?;
            true
        } else {
            false
        };

        Ok(LedgerVerifyReport {
            head: LedgerHead::from_tree_head(state.head),
            entries: state.leaves.len(),
            consistency_verified,
        })
    }
}

#[cfg(unix)]
fn preflight_append_with_limit(
    dir: &Path,
    run_id: &str,
    max_ledger_bytes: u64,
) -> Result<PreflightLedger, LedgerError> {
    use nix::sys::stat::fstat;

    validate_sha256_hex(run_id, "run_id")?;
    let ledger = LedgerDir::open(dir, LockMode::Shared)?;
    let stat = fstat(&ledger.dir_file).map_err(|errno| LedgerError::Io {
        context: ledger.path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    let state = load_and_verify(&ledger, LoadMode::Core)?;
    if state.run_ids.contains(run_id) {
        return Err(LedgerError::DuplicateRunId(run_id.to_owned()));
    }
    if state.leaves.len() >= MAX_LEDGER_ENTRIES {
        return Err(LedgerError::InvalidInput(format!(
            "ledger has reached maximum capacity of {MAX_LEDGER_ENTRIES} entries"
        )));
    }
    if (state.raw_entries.len() as u64).saturating_add(MIN_RECEIPT_LINE_BYTES) > max_ledger_bytes {
        return Err(LedgerError::InvalidInput(format!(
            "ledger has reached maximum capacity of {max_ledger_bytes} bytes"
        )));
    }
    let head = LedgerHead::from_tree_head(state.head);
    // Keep an unlocked descriptor to the exact preflighted directory alive so
    // the filesystem cannot recycle its inode before `append_receipt_bytes_checked`.
    let pinned_dir = ledger
        .dir_file
        .try_clone()
        .map_err(|source| LedgerError::Io {
            context: ledger.path.display().to_string(),
            source,
        })?;
    let path = ledger.path.clone();
    // Explicitly drop `LedgerDir` (which unlocks the shared flock on the open
    // file description) before returning the unlocked `pinned_dir` descriptor.
    drop(ledger);
    Ok(PreflightLedger {
        dir: path,
        head,
        pinned_dir,
        dev: stat.st_dev as u64,
        ino: stat.st_ino as u64,
        outside_dirs: Vec::new(),
        not_containing_dirs: Vec::new(),
    })
}

/// Pre-flights a ledger directory for an upcoming append of `run_id` without
/// mutating the ledger. Verifies ledger integrity, refuses already-committed
/// `run_id` values and entry- or byte-exhausted ledgers, and captures the
/// directory identity and committed head in a [`PreflightLedger`] handle.
///
/// # Errors
///
/// Returns [`LedgerError`] if `run_id` is invalid or already present, the
/// ledger is invalid/locked/full, or storage is unsupported on this platform.
pub fn preflight_append(dir: &Path, run_id: &str) -> Result<PreflightLedger, LedgerError> {
    validate_sha256_hex(run_id, "run_id")?;
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        preflight_append_with_limit(dir, run_id, MAX_LEDGER_BYTES)
    }
}

/// Verifies the ledger at `dir` and returns entry summaries in ascending leaf
/// index order, optionally filtered by `disposition` and capped to the latest
/// `limit` matching entries.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails verification or locking.
pub fn list_entries(
    dir: &Path,
    disposition: Option<ReceiptDisposition>,
    limit: Option<usize>,
) -> Result<LedgerLogReport, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, disposition, limit);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::WithSummaries)?;
        let total_entries = state.summaries.len();
        let mut entries: Vec<LedgerEntrySummary> = state
            .summaries
            .into_iter()
            .filter(|e| disposition.is_none_or(|d| e.result == d))
            .collect();
        if let Some(max) = limit
            && entries.len() > max
        {
            let drop_prefix = entries.len() - max;
            entries.drain(..drop_prefix);
        }
        Ok(LedgerLogReport {
            head: LedgerHead::from_tree_head(state.head),
            total_entries,
            entries,
        })
    }
}

/// Verifies the ledger at `dir` and retrieves a single committed receipt entry
/// (including its exact RFC 8785 canonical JSON) by leaf index or `run_id`.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails verification, `selector` is
/// malformed, or no matching entry exists.
pub fn get_entry(dir: &Path, selector: &EntrySelector) -> Result<LedgerEntry, LedgerError> {
    if let EntrySelector::RunId(run_id) = selector {
        validate_sha256_hex(run_id, "run_id")?;
    }
    #[cfg(not(unix))]
    {
        let _ = (dir, selector);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::WithSummaries)?;
        let idx = match selector {
            EntrySelector::Index(i) => usize::try_from(*i)
                .ok()
                .filter(|&u| u < state.summaries.len())
                .ok_or_else(|| {
                    LedgerError::InvalidInput(format!("ledger leaf index {i} out of range"))
                })?,
            EntrySelector::RunId(id) => state
                .summaries
                .iter()
                .position(|s| s.run_id == *id)
                .ok_or_else(|| {
                    LedgerError::InvalidInput(format!("no ledger entry with run_id {id}"))
                })?,
        };
        let line = state.raw_entries[..state.raw_entries.len().saturating_sub(1)]
            .split(|&b| b == b'\n')
            .nth(idx)
            .ok_or_else(|| {
                LedgerError::Integrity(format!("missing canonical line for leaf index {idx}"))
            })?;
        let canonical_json = std::str::from_utf8(line)
            .map_err(|_| LedgerError::Integrity(format!("non-UTF-8 entry at leaf index {idx}")))?
            .to_owned();
        let summary = state.summaries[idx].clone();
        Ok(LedgerEntry {
            summary,
            head: LedgerHead::from_tree_head(state.head),
            canonical_json,
        })
    }
}

fn rfc9162_split_point(n: usize) -> usize {
    debug_assert!(n >= 2);
    let k = n - 1;
    1usize << (usize::BITS - 1 - k.leading_zeros())
}

struct BatchMerkleNode {
    hash: [u8; 32],
    left_len: usize,
    left: usize,
    right: usize,
}

fn build_batch_merkle_tree(
    leaves: &[LeafHash],
    lo: usize,
    hi: usize,
    nodes: &mut Vec<BatchMerkleNode>,
) -> usize {
    let len = hi - lo;
    if len == 1 {
        let idx = nodes.len();
        nodes.push(BatchMerkleNode {
            hash: *leaves[lo].digest().as_bytes(),
            left_len: 0,
            left: 0,
            right: 0,
        });
        return idx;
    }
    let k = rfc9162_split_point(len);
    let left = build_batch_merkle_tree(leaves, lo, lo + k, nodes);
    let right = build_batch_merkle_tree(leaves, lo + k, hi, nodes);
    let mut hasher = Sha256Hasher::new();
    hasher.update([0x01u8]);
    hasher.update(nodes[left].hash);
    hasher.update(nodes[right].hash);
    let hash: [u8; 32] = hasher.finalize().into();
    let idx = nodes.len();
    nodes.push(BatchMerkleNode {
        hash,
        left_len: k,
        left,
        right,
    });
    idx
}

/// Computes every leaf's minimal RFC 9162 inclusion proof in `O(N)` SHA-256
/// operations (`N - 1` interior hashes total, `O(log N)` lookups per leaf) and
/// cross-checks the computed root against `expected_head`.
fn batch_inclusion_proofs(
    leaves: &[LeafHash],
    expected_head: TreeHead,
) -> Result<Vec<Vec<String>>, LedgerError> {
    if leaves.is_empty() {
        return Ok(Vec::new());
    }
    let n = leaves.len();
    let mut nodes = Vec::with_capacity(2 * n - 1);
    let root_idx = build_batch_merkle_tree(leaves, 0, n, &mut nodes);
    if nodes[root_idx].hash != *expected_head.root().as_bytes() {
        return Err(LedgerError::Integrity(
            "batch Merkle tree root disagreed with verified tree head".to_owned(),
        ));
    }
    let mut hex_cache: Vec<String> = Vec::with_capacity(nodes.len());
    for node in &nodes {
        let digest = Sha256Digest::from_bytes(node.hash);
        hex_cache.push(digest_hex(&digest));
    }
    let mut proofs = Vec::with_capacity(n);
    for leaf_pos in 0..n {
        let mut path = Vec::new();
        let mut cur = root_idx;
        let mut rel = leaf_pos;
        while nodes[cur].left_len > 0 {
            let split = nodes[cur].left_len;
            if rel < split {
                path.push(hex_cache[nodes[cur].right].clone());
                cur = nodes[cur].left;
            } else {
                path.push(hex_cache[nodes[cur].left].clone());
                rel -= split;
                cur = nodes[cur].right;
            }
        }
        path.reverse();
        proofs.push(path);
    }
    Ok(proofs)
}

#[cfg(unix)]
fn build_snapshot_from_verified(
    mut state: VerifiedLedger,
    previous: Option<&LedgerHead>,
) -> Result<LedgerSnapshot, LedgerError> {
    let (consistency_verified, earlier_head, consistency) = if let Some(prev) = previous {
        verify_extension(&state.leaves, state.head, prev)?;
        let prev_head = prev.to_tree_head()?;
        let prev_size = prev_head.size().get();
        let cur_size = state.head.size().get();
        let bundle = if prev_size > 0 && prev_size < cur_size {
            let prefix = NonZeroU64::new(prev_size).expect("checked nonzero");
            let proof = consistency_proof(&state.leaves, prefix)
                .map_err(|e| LedgerError::Proof(format!("consistency proof failed: {e}")))?;
            Some(consistency_bundle_from_proof(prev_head, state.head, &proof))
        } else {
            None
        };
        (true, Some(LedgerHead::from_tree_head(prev_head)), bundle)
    } else {
        (false, None, None)
    };
    let proofs = batch_inclusion_proofs(&state.leaves, state.head)?;
    for (record, proof) in state.records.iter_mut().zip(proofs) {
        record.inclusion_proof = proof;
    }
    Ok(LedgerSnapshot {
        head: LedgerHead::from_tree_head(state.head),
        consistency_verified,
        earlier_head,
        consistency,
        entries: state.records,
    })
}

/// Verifies the ledger at `dir` under a shared lock (and optionally checks
/// append-only consistency against `previous`), returning a complete verified
/// [`LedgerSnapshot`] including every receipt's step trace, RFC 9162 inclusion
/// proof, and optional consistency proof.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails integrity verification,
/// consistency verification against `previous`, or locking.
pub fn load_snapshot(
    dir: &Path,
    previous: Option<&LedgerHead>,
) -> Result<LedgerSnapshot, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, previous);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::WithFullRecords)?;
        build_snapshot_from_verified(state, previous)
    }
}

/// Result of verifying a ledger and publishing its rendered static explorer
/// into a pinned output directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedLedgerSite {
    /// Verified ledger snapshot rendered into the output directory.
    pub snapshot: LedgerSnapshot,
    /// Stale relative paths removed from the output directory when replacing
    /// the previous generation.
    pub removed: Vec<String>,
}

#[cfg(unix)]
const SITE_MARKER_NAME: &str = ".merci-site";
#[cfg(unix)]
const SITE_MARKER_BODY: &[u8] =
    b"written by merci-ui ledger; the directory is replaced on each publish\n";
#[cfg(unix)]
const MAX_SITE_TREE_DEPTH: usize = 64;

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum PublishSiteFault {
    None,
    #[cfg(test)]
    FailAfterFirstFile,
    #[cfg(test)]
    StopAfterRetire,
    #[cfg(test)]
    MoveCheckpointIntoStaging,
    #[cfg(test)]
    SubstituteLedgerBeforeStagingOpen,
    #[cfg(test)]
    SubstituteStaging,
    #[cfg(test)]
    SubstituteStagingBeforeInstall,
    #[cfg(test)]
    SubstituteStagingAfterRevalidate,
    #[cfg(test)]
    SubstituteDestination,
}

#[cfg(unix)]
struct PinnedProtectedFile {
    parent_file: File,
    leaf_name: OsString,
    // Keep the opened input file descriptor alive so the filesystem cannot
    // recycle `(dev, ino)` while rendering or publishing.
    _file: File,
    dev: u64,
    ino: u64,
    path: PathBuf,
    label: &'static str,
}

#[cfg(unix)]
impl PinnedProtectedFile {
    fn revalidate_entry(&self) -> Result<(), LedgerError> {
        use nix::fcntl::AtFlags;
        use nix::sys::stat::fstatat;

        let st = fstatat(
            &self.parent_file,
            self.leaf_name.as_os_str(),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )
        .map_err(|errno| {
            if errno == nix::errno::Errno::ENOENT {
                LedgerError::Path(format!(
                    "{} {} was moved or removed during rendering",
                    self.label,
                    self.path.display()
                ))
            } else {
                LedgerError::Io {
                    context: self.path.display().to_string(),
                    source: io::Error::from(errno),
                }
            }
        })?;
        if !is_exact_regular_file(st.st_mode)
            || st.st_dev as u64 != self.dev
            || st.st_ino as u64 != self.ino
        {
            return Err(LedgerError::Path(format!(
                "{} {} was moved or replaced during rendering",
                self.label,
                self.path.display()
            )));
        }
        Ok(())
    }
}

#[cfg(unix)]
struct PinnedCheckpoint {
    file: PinnedProtectedFile,
    head: LedgerHead,
}

#[cfg(unix)]
struct PinnedPolicy {
    file: PinnedProtectedFile,
    policy: AuditPolicy,
}

#[cfg(unix)]
struct PinnedQuorumPolicy {
    file: PinnedProtectedFile,
    policy: QuorumPolicy,
}

#[cfg(unix)]
fn open_pinned_protected_file(
    path: &Path,
    max_bytes: u64,
    label: &'static str,
) -> Result<(PinnedProtectedFile, Vec<u8>), LedgerError> {
    use nix::errno::Errno;
    use nix::fcntl::{OFlag, openat};
    use nix::sys::stat::{Mode, fstat};

    let (norm, parent, leaf) = split_regular_file_path(path)?;
    let parent_file = open_parent_dir(&parent)?;
    let fd = openat(
        &parent_file,
        leaf.as_os_str(),
        OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => LedgerError::Path(format!("refusing symbolic link {}", norm.display())),
        other => LedgerError::Io {
            context: norm.display().to_string(),
            source: io::Error::from(other),
        },
    })?;
    let stat = fstat(&fd).map_err(|errno| LedgerError::Io {
        context: norm.display().to_string(),
        source: io::Error::from(errno),
    })?;
    if !is_exact_regular_file(stat.st_mode) {
        return Err(LedgerError::Path(format!(
            "{} is not a regular file",
            norm.display()
        )));
    }
    let mut file = File::from(fd);
    let bytes = read_bounded(&mut file, max_bytes, &norm.display().to_string())?;
    Ok((
        PinnedProtectedFile {
            parent_file,
            leaf_name: leaf,
            _file: file,
            dev: stat.st_dev as u64,
            ino: stat.st_ino as u64,
            path: norm,
            label,
        },
        bytes,
    ))
}

#[cfg(unix)]
fn open_pinned_checkpoint(cp_path: &Path) -> Result<PinnedCheckpoint, LedgerError> {
    let (file, bytes) = open_pinned_protected_file(cp_path, MAX_CHECKPOINT_BYTES, "checkpoint")?;
    let head = parse_checkpoint_bytes(&bytes)?;
    Ok(PinnedCheckpoint { file, head })
}

#[cfg(unix)]
fn open_pinned_policy(
    policy_path: &Path,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
) -> Result<PinnedPolicy, LedgerError> {
    let (file, bytes) = open_pinned_protected_file(policy_path, MAX_POLICY_BYTES, "policy")?;
    let text = std::str::from_utf8(&bytes).map_err(|_| {
        LedgerError::InvalidInput(format!(
            "policy file {} is not valid UTF-8",
            file.path.display()
        ))
    })?;
    let loaded = parse_audit_policy(text)?;
    let policy = loaded.with_pin_overrides(candidate_tree, base_head)?;
    Ok(PinnedPolicy { file, policy })
}

#[cfg(unix)]
fn open_pinned_quorum_policy(
    quorum_policy_path: &Path,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
) -> Result<PinnedQuorumPolicy, LedgerError> {
    let (file, bytes) =
        open_pinned_protected_file(quorum_policy_path, MAX_QUORUM_POLICY_BYTES, "quorum policy")?;
    let text = std::str::from_utf8(&bytes).map_err(|_| {
        LedgerError::InvalidInput(format!(
            "quorum policy file {} is not valid UTF-8",
            file.path.display()
        ))
    })?;
    let loaded = parse_quorum_policy(text)?;
    let policy = loaded.with_pin_overrides(candidate_tree, base_head)?;
    Ok(PinnedQuorumPolicy { file, policy })
}

#[cfg(unix)]
enum ResolvedOutParent {
    Existing {
        parent_file: File,
        parent_path: PathBuf,
        leaf_name: OsString,
        target_path: PathBuf,
    },
    Missing {
        ancestor_file: File,
        ancestor_path: PathBuf,
        missing_parents: Vec<OsString>,
        leaf_name: OsString,
        target_path: PathBuf,
    },
}

#[cfg(unix)]
fn open_dir_step(
    parent_fd: &File,
    segment: &std::ffi::OsStr,
    display_path: &Path,
    no_follow: bool,
) -> Result<Result<File, ()>, LedgerError> {
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat};
    use nix::sys::stat::{Mode, fstatat};

    let mut flags = OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC;
    if no_follow {
        flags |= OFlag::O_NOFOLLOW;
    }
    match openat(parent_fd, segment, flags, Mode::empty()) {
        Ok(fd) => Ok(Ok(File::from(fd))),
        Err(Errno::ENOENT) => match fstatat(parent_fd, segment, AtFlags::AT_SYMLINK_NOFOLLOW) {
            Ok(st) if is_exact_symlink(st.st_mode) => Err(LedgerError::Path(format!(
                "refusing dangling symlink in output path {}",
                display_path.display()
            ))),
            Ok(_) => Err(LedgerError::Io {
                context: display_path.display().to_string(),
                source: io::Error::from(Errno::ENOENT),
            }),
            Err(Errno::ENOENT) => Ok(Err(())),
            Err(other) => Err(LedgerError::Io {
                context: display_path.display().to_string(),
                source: io::Error::from(other),
            }),
        },
        Err(Errno::ELOOP) => Err(LedgerError::Path(format!(
            "refusing symlinked output path {}",
            display_path.display()
        ))),
        Err(Errno::ENOTDIR) => {
            let is_symlink = fstatat(parent_fd, segment, AtFlags::AT_SYMLINK_NOFOLLOW)
                .map(|st| is_exact_symlink(st.st_mode))
                .unwrap_or(false);
            if is_symlink {
                Err(LedgerError::Path(format!(
                    "refusing symlinked output path {}",
                    display_path.display()
                )))
            } else {
                Err(LedgerError::Path(format!(
                    "output path {} is not a directory",
                    display_path.display()
                )))
            }
        }
        Err(other) => Err(LedgerError::Io {
            context: display_path.display().to_string(),
            source: io::Error::from(other),
        }),
    }
}

/// Walks `out_dir`'s parent components from `/` into a pinned directory
/// descriptor plus the validated leaf directory name. Rejects `..` after any
/// missing component, dangling intermediate symlinks, filesystem root, and
/// paths ending in `..`.
#[cfg(unix)]
fn resolve_output_target(out_dir: &Path) -> Result<ResolvedOutParent, LedgerError> {
    use nix::fcntl::{OFlag, open, openat};
    use nix::sys::stat::Mode;
    use std::path::Component;

    if out_dir.as_os_str().is_empty() {
        return Err(LedgerError::Path(
            "output directory path is empty".to_owned(),
        ));
    }
    let out_abs = std::path::absolute(out_dir).map_err(|source| LedgerError::Io {
        context: out_dir.display().to_string(),
        source,
    })?;
    let comps: Vec<Component<'_>> = out_abs
        .components()
        .filter(|c| !matches!(c, Component::RootDir | Component::CurDir))
        .collect();
    let Some((last_comp, parent_comps)) = comps.split_last() else {
        return Err(LedgerError::Path(format!(
            "refusing filesystem root as output directory {}",
            out_abs.display()
        )));
    };
    let leaf_name = match last_comp {
        Component::Normal(seg) => seg.to_os_string(),
        Component::ParentDir => {
            return Err(LedgerError::Path(format!(
                "output directory {} must end with a directory name, not `..`",
                out_abs.display()
            )));
        }
        _ => {
            return Err(LedgerError::Path(format!(
                "invalid output directory path {}",
                out_abs.display()
            )));
        }
    };

    let root_fd = open(
        "/",
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| LedgerError::Io {
        context: "/".to_owned(),
        source: io::Error::from(errno),
    })?;
    let mut cur_fd = File::from(root_fd);
    let mut cur_path = PathBuf::from("/");
    let mut missing_parents: Vec<OsString> = Vec::new();

    for comp in parent_comps {
        if !missing_parents.is_empty() {
            match comp {
                Component::ParentDir => {
                    return Err(LedgerError::Path(format!(
                        "output directory {} must not contain `..` after a missing component",
                        out_abs.display()
                    )));
                }
                Component::Normal(seg) => missing_parents.push(seg.to_os_string()),
                Component::RootDir | Component::CurDir | Component::Prefix(_) => {}
            }
            continue;
        }

        match comp {
            Component::ParentDir => {
                let next_fd = openat(
                    &cur_fd,
                    "..",
                    OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
                    Mode::empty(),
                )
                .map_err(|errno| LedgerError::Io {
                    context: cur_path.join("..").display().to_string(),
                    source: io::Error::from(errno),
                })?;
                cur_fd = File::from(next_fd);
                cur_path.push("..");
            }
            Component::Normal(seg) => {
                let next_path = cur_path.join(seg);
                match open_dir_step(&cur_fd, seg, &next_path, false)? {
                    Ok(next_fd) => {
                        cur_fd = next_fd;
                        cur_path = next_path;
                    }
                    Err(()) => {
                        missing_parents.push(seg.to_os_string());
                    }
                }
            }
            Component::RootDir | Component::CurDir | Component::Prefix(_) => {}
        }
    }

    if missing_parents.is_empty() {
        Ok(ResolvedOutParent::Existing {
            parent_file: cur_fd,
            parent_path: cur_path,
            leaf_name,
            target_path: out_abs,
        })
    } else {
        Ok(ResolvedOutParent::Missing {
            ancestor_file: cur_fd,
            ancestor_path: cur_path,
            missing_parents,
            leaf_name,
            target_path: out_abs,
        })
    }
}

#[cfg(unix)]
fn verify_output_disjoint(
    out_file: &File,
    out_path: &Path,
    ledger_file: &File,
    ledger_dev: u64,
    ledger_ino: u64,
    ledger_path: &Path,
    protected_files: &[&PinnedProtectedFile],
) -> Result<(), LedgerError> {
    use nix::sys::stat::fstat;

    if is_same_or_descendant_fd(
        out_file,
        ledger_dev,
        ledger_ino,
        &out_path.display().to_string(),
    )? {
        return Err(LedgerError::Path(format!(
            "output directory {} must not overlap ledger directory {}",
            out_path.display(),
            ledger_path.display()
        )));
    }
    let out_stat = fstat(out_file).map_err(|errno| LedgerError::Io {
        context: out_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    let out_dev = out_stat.st_dev as u64;
    let out_ino = out_stat.st_ino as u64;
    if is_same_or_descendant_fd(
        ledger_file,
        out_dev,
        out_ino,
        &ledger_path.display().to_string(),
    )? {
        return Err(LedgerError::Path(format!(
            "output directory {} must not contain ledger directory {}",
            out_path.display(),
            ledger_path.display()
        )));
    }
    for pf in protected_files {
        if is_same_or_descendant_fd(
            &pf.parent_file,
            out_dev,
            out_ino,
            &pf.path.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "output directory {} must not contain {} {}",
                out_path.display(),
                pf.label,
                pf.path.display()
            )));
        }
    }
    Ok(())
}

#[cfg(unix)]
#[derive(Clone, Copy)]
struct ProtectedIds<'a> {
    ledger_dev: u64,
    ledger_ino: u64,
    files: &'a [&'a PinnedProtectedFile],
}

#[cfg(unix)]
impl ProtectedIds<'_> {
    fn check_entry(&self, dev: u64, ino: u64, context: &Path) -> Result<(), LedgerError> {
        if dev == self.ledger_dev && ino == self.ledger_ino {
            return Err(LedgerError::Path(format!(
                "output directory {} must not contain ledger directory",
                context.display()
            )));
        }
        for pf in self.files {
            if dev == pf.dev && ino == pf.ino {
                return Err(LedgerError::Path(format!(
                    "output directory {} contains pinned {} {}",
                    context.display(),
                    pf.label,
                    pf.path.display()
                )));
            }
        }
        Ok(())
    }
}

#[cfg(unix)]
struct SiteTreeInspection {
    is_empty: bool,
    existing_paths: Vec<String>,
    existing_file_modes: BTreeMap<String, u32>,
}

/// Inspects an existing site directory tree through its pinned descriptor
/// without following symlinks. Verifies that the directory is either empty or
/// carries a regular non-symlink `.merci-site` marker, contains no entry
/// matching the ledger or pinned checkpoint identity at any depth, and
/// propagates inspection errors other than concurrent disappearance (`ENOENT`).
#[cfg(unix)]
fn inspect_existing_site_tree(
    root_fd: &File,
    root_path: &Path,
    protected: ProtectedIds<'_>,
) -> Result<SiteTreeInspection, LedgerError> {
    use nix::dir::Dir;
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat};
    use nix::sys::stat::{Mode, fstat, fstatat};

    let root_st = fstat(root_fd).map_err(|errno| LedgerError::Io {
        context: root_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    protected.check_entry(root_st.st_dev as u64, root_st.st_ino, root_path)?;

    struct WalkAcc {
        has_valid_marker: bool,
        has_other_entries: bool,
        paths: Vec<String>,
        file_modes: BTreeMap<String, u32>,
    }

    fn walk(
        dir_fd: &File,
        dir_path: &Path,
        rel_prefix: &str,
        depth: usize,
        protected: ProtectedIds<'_>,
        acc: &mut WalkAcc,
    ) -> Result<(), LedgerError> {
        if depth > MAX_SITE_TREE_DEPTH {
            return Err(LedgerError::Path(format!(
                "output directory {} exceeds maximum inspection depth of {MAX_SITE_TREE_DEPTH}",
                dir_path.display()
            )));
        }
        let mut dir = Dir::openat(
            dir_fd,
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| LedgerError::Io {
            context: dir_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        for entry in dir.iter() {
            let entry = entry.map_err(|errno| LedgerError::Io {
                context: dir_path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            let name = entry.file_name();
            let bytes = name.to_bytes();
            if bytes == b"." || bytes == b".." {
                continue;
            }
            let name_str = name.to_string_lossy();
            let entry_path = dir_path.join(name_str.as_ref());
            let st = match fstatat(dir_fd, name, AtFlags::AT_SYMLINK_NOFOLLOW) {
                Ok(st) => st,
                Err(Errno::ENOENT) => continue,
                Err(errno) => {
                    return Err(LedgerError::Io {
                        context: entry_path.display().to_string(),
                        source: io::Error::from(errno),
                    });
                }
            };
            protected.check_entry(st.st_dev as u64, st.st_ino, dir_path)?;
            if depth == 0 && bytes == SITE_MARKER_NAME.as_bytes() {
                if !is_exact_regular_file(st.st_mode) {
                    return Err(LedgerError::Path(format!(
                        "output marker {} must be a regular non-symlink file",
                        dir_path.join(SITE_MARKER_NAME).display()
                    )));
                }
                acc.has_valid_marker = true;
                acc.file_modes
                    .insert(SITE_MARKER_NAME.to_owned(), unix_stat_mode(&st) & 0o777);
                continue;
            }
            if depth == 0 {
                acc.has_other_entries = true;
            }
            let rel = if rel_prefix.is_empty() {
                name_str.into_owned()
            } else {
                format!("{rel_prefix}/{name_str}")
            };
            if is_exact_directory(st.st_mode) {
                let sub_fd = match openat(
                    dir_fd,
                    name,
                    OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                    Mode::empty(),
                ) {
                    Ok(fd) => File::from(fd),
                    Err(Errno::ENOENT) => continue,
                    Err(errno) => {
                        return Err(LedgerError::Io {
                            context: entry_path.display().to_string(),
                            source: io::Error::from(errno),
                        });
                    }
                };
                let sub_st = fstat(&sub_fd).map_err(|errno| LedgerError::Io {
                    context: entry_path.display().to_string(),
                    source: io::Error::from(errno),
                })?;
                protected.check_entry(sub_st.st_dev as u64, sub_st.st_ino, &entry_path)?;
                walk(&sub_fd, &entry_path, &rel, depth + 1, protected, acc)?;
            } else {
                if depth == 0 && is_exact_regular_file(st.st_mode) {
                    acc.file_modes
                        .insert(rel.clone(), unix_stat_mode(&st) & 0o777);
                }
                acc.paths.push(rel);
            }
        }
        Ok(())
    }

    let mut acc = WalkAcc {
        has_valid_marker: false,
        has_other_entries: false,
        paths: Vec::new(),
        file_modes: BTreeMap::new(),
    };
    walk(root_fd, root_path, "", 0, protected, &mut acc)?;
    if acc.has_other_entries && !acc.has_valid_marker {
        return Err(LedgerError::Path(format!(
            "output directory {} is not empty and lacks `{SITE_MARKER_NAME}`",
            root_path.display()
        )));
    }
    Ok(SiteTreeInspection {
        is_empty: !acc.has_other_entries && !acc.has_valid_marker,
        existing_paths: acc.paths,
        existing_file_modes: acc.file_modes,
    })
}

#[cfg(unix)]
struct SitePublishLock {
    file: File,
}

#[cfg(unix)]
impl Drop for SitePublishLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

#[cfg(unix)]
fn sibling_name(leaf_name: &std::ffi::OsStr, suffix: &str) -> OsString {
    let mut name = OsString::from(".");
    name.push(leaf_name);
    name.push(suffix);
    name
}

#[cfg(unix)]
fn is_site_generation_tag(tag: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(tag) else {
        return false;
    };
    let Some((pid, seq)) = text.split_once('-') else {
        return false;
    };
    let pid_ok = !pid.is_empty()
        && !pid.starts_with('0')
        && pid.bytes().all(|b| b.is_ascii_digit())
        && pid.parse::<u32>().is_ok_and(|p| p > 0);
    let seq_ok = seq.parse::<TreeSize>().is_ok();
    pid_ok && seq_ok
}

#[cfg(unix)]
fn sync_dir_fd(dir_file: &File, path: &Path) -> Result<(), LedgerError> {
    if let Err(err) = dir_file.sync_all()
        && !matches!(err.raw_os_error(), Some(nix::libc::EINVAL))
    {
        return Err(LedgerError::Io {
            context: path.display().to_string(),
            source: err,
        });
    }
    Ok(())
}

/// Recursively removes a verified, `.merci-site`-marked directory strictly
/// through `parent_fd` without following symlinks and without touching any
/// entry matching the ledger or checkpoint identity. When `expected_id` is
/// supplied, verifies that the opened directory matches `(dev, ino)` before
/// deleting any file.
#[cfg(unix)]
fn remove_marked_dir_at(
    parent_fd: &File,
    dir_name: &std::ffi::OsStr,
    display_path: &Path,
    protected: ProtectedIds<'_>,
    expected_id: Option<(u64, u64)>,
) -> Result<(), LedgerError> {
    use nix::dir::Dir;
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat};
    use nix::sys::stat::{Mode, fstat, fstatat};
    use nix::unistd::{UnlinkatFlags, unlinkat};

    fn clear_dir(
        dir_fd: &File,
        dir_path: &Path,
        depth: usize,
        protected: ProtectedIds<'_>,
    ) -> Result<(), LedgerError> {
        if depth > MAX_SITE_TREE_DEPTH {
            return Err(LedgerError::Path(format!(
                "refusing cleanup deeper than {MAX_SITE_TREE_DEPTH} in {}",
                dir_path.display()
            )));
        }
        let dir_st = fstat(dir_fd).map_err(|errno| LedgerError::Io {
            context: dir_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        protected.check_entry(dir_st.st_dev as u64, dir_st.st_ino, dir_path)?;

        let mut dir = Dir::openat(
            dir_fd,
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| LedgerError::Io {
            context: dir_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let mut children = Vec::new();
        for entry in dir.iter() {
            let entry = entry.map_err(|errno| LedgerError::Io {
                context: dir_path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            let bytes = entry.file_name().to_bytes();
            if bytes == b"." || bytes == b".." {
                continue;
            }
            children.push(entry.file_name().to_owned());
        }
        drop(dir);

        for child in children {
            let child_path = dir_path.join(child.to_string_lossy().as_ref());
            let st = match fstatat(dir_fd, child.as_c_str(), AtFlags::AT_SYMLINK_NOFOLLOW) {
                Ok(st) => st,
                Err(Errno::ENOENT) => continue,
                Err(errno) => {
                    return Err(LedgerError::Io {
                        context: child_path.display().to_string(),
                        source: io::Error::from(errno),
                    });
                }
            };
            protected.check_entry(st.st_dev as u64, st.st_ino, dir_path)?;
            if is_exact_directory(st.st_mode) {
                let sub_fd = match openat(
                    dir_fd,
                    child.as_c_str(),
                    OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                    Mode::empty(),
                ) {
                    Ok(fd) => File::from(fd),
                    Err(Errno::ENOENT) => continue,
                    Err(errno) => {
                        return Err(LedgerError::Io {
                            context: child_path.display().to_string(),
                            source: io::Error::from(errno),
                        });
                    }
                };
                clear_dir(&sub_fd, &child_path, depth + 1, protected)?;
                drop(sub_fd);
                if let Err(errno) = unlinkat(dir_fd, child.as_c_str(), UnlinkatFlags::RemoveDir)
                    && errno != Errno::ENOENT
                {
                    return Err(LedgerError::Io {
                        context: child_path.display().to_string(),
                        source: io::Error::from(errno),
                    });
                }
            } else if let Err(errno) =
                unlinkat(dir_fd, child.as_c_str(), UnlinkatFlags::NoRemoveDir)
                && errno != Errno::ENOENT
            {
                return Err(LedgerError::Io {
                    context: child_path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        }
        Ok(())
    }

    let dir_fd = match openat(
        parent_fd,
        dir_name,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => File::from(fd),
        Err(Errno::ENOENT) => return Ok(()),
        Err(errno) => {
            return Err(LedgerError::Io {
                context: display_path.display().to_string(),
                source: io::Error::from(errno),
            });
        }
    };
    let dir_st = fstat(&dir_fd).map_err(|errno| LedgerError::Io {
        context: display_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    protected.check_entry(dir_st.st_dev as u64, dir_st.st_ino, display_path)?;
    if let Some((exp_dev, exp_ino)) = expected_id
        && (dir_st.st_dev as u64 != exp_dev || dir_st.st_ino != exp_ino)
    {
        return Err(LedgerError::Path(format!(
            "refusing cleanup of substituted directory {}",
            display_path.display()
        )));
    }
    let marker_st =
        fstatat(&dir_fd, SITE_MARKER_NAME, AtFlags::AT_SYMLINK_NOFOLLOW).map_err(|errno| {
            LedgerError::Path(format!(
                "refusing cleanup of unmarked directory {} ({errno})",
                display_path.display()
            ))
        })?;
    if !is_exact_regular_file(marker_st.st_mode) {
        return Err(LedgerError::Path(format!(
            "refusing cleanup of directory {} with non-regular `{SITE_MARKER_NAME}`",
            display_path.display()
        )));
    }
    clear_dir(&dir_fd, display_path, 0, protected)?;
    drop(dir_fd);
    if let Err(errno) = unlinkat(parent_fd, dir_name, UnlinkatFlags::RemoveDir)
        && errno != Errno::ENOENT
    {
        return Err(LedgerError::Io {
            context: display_path.display().to_string(),
            source: io::Error::from(errno),
        });
    }
    Ok(())
}

#[cfg(unix)]
struct StagedSiteDir<'a> {
    parent_fd: &'a File,
    parent_path: &'a Path,
    name: Option<OsString>,
    protected: ProtectedIds<'a>,
    expected_id: Option<(u64, u64)>,
}

#[cfg(unix)]
impl Drop for StagedSiteDir<'_> {
    fn drop(&mut self) {
        if let Some(name) = self.name.take() {
            let path = self.parent_path.join(&name);
            let _ = remove_marked_dir_at(
                self.parent_fd,
                name.as_os_str(),
                &path,
                self.protected,
                self.expected_id,
            );
        }
    }
}

#[cfg(unix)]
fn validate_rendered_files(files: &[(wills::RelPath, String)]) -> Result<(), LedgerError> {
    let mut seen_lower = BTreeSet::new();
    for (rel, _) in files {
        let name = rel.as_str();
        if name.is_empty()
            || name == "."
            || name == ".."
            || name.contains('/')
            || name.contains('\0')
            || name.eq_ignore_ascii_case(SITE_MARKER_NAME)
        {
            return Err(LedgerError::InvalidInput(format!(
                "invalid rendered site filename {}",
                quote_untrusted(name)
            )));
        }
        if !seen_lower.insert(name.to_ascii_lowercase()) {
            return Err(LedgerError::InvalidInput(format!(
                "duplicate rendered site filename {}",
                quote_untrusted(name)
            )));
        }
    }
    Ok(())
}

/// Creates a new regular file inside `dir_fd` with `max_file_mode` as an
/// upper bound so the kernel naturally applies the process umask without
/// widening access.
#[cfg(unix)]
fn write_new_file_at(
    dir_fd: &File,
    dir_path: &Path,
    name: &str,
    bytes: &[u8],
    max_file_mode: u32,
) -> Result<(), LedgerError> {
    use nix::fcntl::{OFlag, openat};
    use nix::sys::stat::{Mode, mode_t};

    let fd = openat(
        dir_fd,
        name,
        OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::from_bits_truncate(max_file_mode as mode_t),
    )
    .map_err(|errno| LedgerError::Io {
        context: dir_path.join(name).display().to_string(),
        source: io::Error::from(errno),
    })?;
    let mut file = File::from(fd);
    file.write_all(bytes).map_err(|source| LedgerError::Io {
        context: dir_path.join(name).display().to_string(),
        source,
    })?;
    file.sync_all().map_err(|source| LedgerError::Io {
        context: dir_path.join(name).display().to_string(),
        source,
    })?;
    Ok(())
}

/// Verifies that an opened directory contains no entries other than `.` and `..`.
#[cfg(unix)]
fn verify_dir_empty(dir_fd: &File, dir_path: &Path) -> Result<(), LedgerError> {
    use nix::dir::Dir;
    use nix::fcntl::OFlag;
    use nix::sys::stat::Mode;

    let mut dir = Dir::openat(
        dir_fd,
        ".",
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| LedgerError::Io {
        context: dir_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    for entry in dir.iter() {
        let entry = entry.map_err(|errno| LedgerError::Io {
            context: dir_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let bytes = entry.file_name().to_bytes();
        if bytes != b"." && bytes != b".." {
            return Err(LedgerError::Path(format!(
                "staging directory {} is unexpectedly non-empty",
                dir_path.display()
            )));
        }
    }
    Ok(())
}

/// Computes `max_dir_mode & !process_umask` thread-safely by creating and
/// immediately removing a transient probe directory inside the private (0700)
/// staging directory.
#[cfg(unix)]
fn effective_umask_dir_mode(
    staging_fd: &File,
    staging_path: &Path,
    max_dir_mode: u32,
) -> Result<u32, LedgerError> {
    use nix::fcntl::AtFlags;
    use nix::sys::stat::{Mode, fstatat, mkdirat, mode_t};
    use nix::unistd::{UnlinkatFlags, unlinkat};

    if max_dir_mode & 0o077 == 0 {
        return Ok(max_dir_mode);
    }
    let probe = ".tmp.mode-probe";
    mkdirat(
        staging_fd,
        probe,
        Mode::from_bits_truncate(max_dir_mode as mode_t),
    )
    .map_err(|errno| LedgerError::Io {
        context: staging_path.join(probe).display().to_string(),
        source: io::Error::from(errno),
    })?;
    let st_res = fstatat(staging_fd, probe, AtFlags::AT_SYMLINK_NOFOLLOW);
    let _ = unlinkat(staging_fd, probe, UnlinkatFlags::RemoveDir);
    let st = st_res.map_err(|errno| LedgerError::Io {
        context: staging_path.join(probe).display().to_string(),
        source: io::Error::from(errno),
    })?;
    Ok(unix_stat_mode(&st) & max_dir_mode)
}

#[cfg(unix)]
fn create_missing_dirs(
    ancestor_file: File,
    mut cur_path: PathBuf,
    pending: &[OsString],
    ledger_dev: u64,
    ledger_ino: u64,
    ledger_path: &Path,
) -> Result<(File, PathBuf), LedgerError> {
    use nix::errno::Errno;
    use nix::sys::stat::{Mode, mkdirat};

    let mut cur_fd = ancestor_file;
    for seg in pending {
        if is_same_or_descendant_fd(
            &cur_fd,
            ledger_dev,
            ledger_ino,
            &cur_path.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "output directory {} must not overlap ledger directory {}",
                cur_path.display(),
                ledger_path.display()
            )));
        }
        let next_path = cur_path.join(seg);
        if let Err(errno) = mkdirat(&cur_fd, seg.as_os_str(), Mode::from_bits_truncate(0o755))
            && errno != Errno::EEXIST
        {
            return Err(LedgerError::Io {
                context: next_path.display().to_string(),
                source: io::Error::from(errno),
            });
        }
        let next_fd = match open_dir_step(&cur_fd, seg.as_os_str(), &next_path, true)? {
            Ok(fd) => fd,
            Err(()) => {
                return Err(LedgerError::Io {
                    context: next_path.display().to_string(),
                    source: io::Error::from(Errno::ENOENT),
                });
            }
        };
        if is_same_or_descendant_fd(
            &next_fd,
            ledger_dev,
            ledger_ino,
            &next_path.display().to_string(),
        )? {
            return Err(LedgerError::Path(format!(
                "output directory {} must not overlap ledger directory {}",
                next_path.display(),
                ledger_path.display()
            )));
        }
        cur_fd = next_fd;
        cur_path = next_path;
    }
    Ok((cur_fd, cur_path))
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn recover_and_clean_leftovers(
    parent_fd: &File,
    parent_path: &Path,
    leaf_name: &OsString,
    target_path: &Path,
    euid: u32,
    restore_retired_if_missing: bool,
    pinned_ledger_file: &File,
    protected: ProtectedIds<'_>,
) -> Result<(), LedgerError> {
    use nix::dir::Dir;
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat, renameat};
    use nix::sys::stat::{Mode, fstat, fstatat};
    use std::os::unix::ffi::OsStrExt as _;

    let staging_prefix = sibling_name(leaf_name.as_os_str(), ".staging-");
    let retired_prefix = sibling_name(leaf_name.as_os_str(), ".retired-");
    let staging_prefix_bytes = staging_prefix.as_bytes();
    let retired_prefix_bytes = retired_prefix.as_bytes();

    let mut dir = Dir::openat(
        parent_fd,
        ".",
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| LedgerError::Io {
        context: parent_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    let mut retired: Vec<(i64, OsString, u64, u64)> = Vec::new();
    let mut staging: Vec<(OsString, u64, u64)> = Vec::new();
    for entry in dir.iter() {
        let entry = entry.map_err(|errno| LedgerError::Io {
            context: parent_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        let bytes = entry.file_name().to_bytes();
        let is_retired = bytes
            .strip_prefix(retired_prefix_bytes)
            .is_some_and(is_site_generation_tag);
        let is_staging = !is_retired
            && bytes
                .strip_prefix(staging_prefix_bytes)
                .is_some_and(is_site_generation_tag);
        if !is_retired && !is_staging {
            continue;
        }
        let name_os = std::ffi::OsStr::from_bytes(bytes).to_os_string();
        let leftover_path = parent_path.join(&name_os);
        let sub_fd = match openat(
            parent_fd,
            name_os.as_os_str(),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        ) {
            Ok(fd) => File::from(fd),
            Err(Errno::ENOENT | Errno::ENOTDIR | Errno::ELOOP) => continue,
            Err(errno) => {
                return Err(LedgerError::Io {
                    context: leftover_path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        };
        let st = fstat(&sub_fd).map_err(|errno| LedgerError::Io {
            context: leftover_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if st.st_uid != euid {
            continue;
        }
        let sub_dev = st.st_dev as u64;
        let sub_ino = st.st_ino;
        // Never treat the live ledger, any directory overlapping the ledger,
        // or any directory containing the pinned checkpoint as a leftover.
        if (sub_dev == protected.ledger_dev && sub_ino == protected.ledger_ino)
            || is_same_or_descendant_fd(
                &sub_fd,
                protected.ledger_dev,
                protected.ledger_ino,
                &leftover_path.display().to_string(),
            )?
            || is_same_or_descendant_fd(
                pinned_ledger_file,
                sub_dev,
                sub_ino,
                &leftover_path.display().to_string(),
            )?
            || protected.files.iter().any(|pf| {
                is_same_or_descendant_fd(
                    &pf.parent_file,
                    sub_dev,
                    sub_ino,
                    &pf.path.display().to_string(),
                )
                .unwrap_or(true)
            })
        {
            continue;
        }
        let has_marker = fstatat(&sub_fd, SITE_MARKER_NAME, AtFlags::AT_SYMLINK_NOFOLLOW)
            .map(|mst| is_exact_regular_file(mst.st_mode))
            .unwrap_or(false);
        if !has_marker {
            continue;
        }
        inspect_existing_site_tree(&sub_fd, &leftover_path, protected)?;
        if is_retired {
            retired.push((st.st_mtime, name_os, sub_dev, sub_ino));
        } else {
            staging.push((name_os, sub_dev, sub_ino));
        }
    }
    drop(dir);

    if restore_retired_if_missing && !retired.is_empty() {
        retired.sort();
        if let Some((_, latest, _, _)) = retired.pop() {
            renameat(
                parent_fd,
                latest.as_os_str(),
                parent_fd,
                leaf_name.as_os_str(),
            )
            .map_err(|errno| LedgerError::Io {
                context: target_path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            sync_dir_fd(parent_fd, parent_path)?;
        }
    }
    for (_, name, dev, ino) in retired {
        let path = parent_path.join(&name);
        remove_marked_dir_at(
            parent_fd,
            name.as_os_str(),
            &path,
            protected,
            Some((dev, ino)),
        )?;
    }
    for (name, dev, ino) in staging {
        let path = parent_path.join(&name);
        remove_marked_dir_at(
            parent_fd,
            name.as_os_str(),
            &path,
            protected,
            Some((dev, ino)),
        )?;
    }
    sync_dir_fd(parent_fd, parent_path)?;
    Ok(())
}

/// Moves an unexpected entry (directory, regular file, symlink, or special
/// file) off `leaf_name` into a fresh, private (`0700`) sibling quarantine
/// directory via a single atomic `renameat(&parent_fd, leaf_name, &q_fd, "entry")`,
/// avoiding any collision with existing entries and any separate `unlinkat`.
#[cfg(unix)]
fn quarantine_unexpected_entry(
    parent_fd: &File,
    parent_path: &Path,
    leaf_name: &OsString,
    euid: u32,
    tag: &str,
) -> Result<OsString, LedgerError> {
    use nix::errno::Errno;
    use nix::fcntl::{OFlag, openat, renameat};
    use nix::sys::stat::{Mode, fstat, mkdirat};
    use nix::unistd::{UnlinkatFlags, unlinkat};

    for attempt in 0..64u64 {
        let candidate = sibling_name(
            leaf_name.as_os_str(),
            &format!(".unexpected-{tag}-{attempt}"),
        );
        let q_path = parent_path.join(&candidate);
        match mkdirat(
            parent_fd,
            candidate.as_os_str(),
            Mode::from_bits_truncate(0o700),
        ) {
            Ok(()) => {}
            Err(Errno::EEXIST) => continue,
            Err(errno) => {
                return Err(LedgerError::Io {
                    context: q_path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        }
        let q_fd = match openat(
            parent_fd,
            candidate.as_os_str(),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        ) {
            Ok(fd) => File::from(fd),
            Err(errno) => {
                return Err(LedgerError::Io {
                    context: q_path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        };
        let q_st = fstat(&q_fd).map_err(|errno| LedgerError::Io {
            context: q_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        verify_private_unix_stat(
            q_st.st_uid,
            unix_stat_mode(&q_st),
            euid,
            &q_path.display().to_string(),
        )?;
        verify_dir_empty(&q_fd, &q_path)?;
        match renameat(parent_fd, leaf_name.as_os_str(), &q_fd, "entry") {
            Ok(()) => {
                sync_dir_fd(&q_fd, &q_path)?;
                return Ok(candidate);
            }
            Err(errno) => {
                let _ = unlinkat(parent_fd, candidate.as_os_str(), UnlinkatFlags::RemoveDir);
                return Err(LedgerError::Io {
                    context: q_path.display().to_string(),
                    source: io::Error::from(errno),
                });
            }
        }
    }
    Err(LedgerError::Path(format!(
        "exhausted quarantine names while isolating unexpected entry at {}",
        parent_path.join(leaf_name).display()
    )))
}

#[cfg(unix)]
fn publish_ledger_site_inner<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    render: F,
    fault: PublishSiteFault,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(&LedgerSnapshot) -> Vec<(wills::RelPath, String)>,
{
    publish_ledger_site_with_policy_inner(
        ledger_dir,
        out_dir,
        checkpoint,
        None,
        None,
        None,
        |snapshot, _| Ok(render(snapshot)),
        fault,
    )
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn publish_ledger_site_with_policy_inner<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    policy_path: Option<&Path>,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
    render: F,
    fault: PublishSiteFault,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(
        &LedgerSnapshot,
        Option<&AuditPolicy>,
    ) -> Result<Vec<(wills::RelPath, String)>, LedgerError>,
{
    publish_ledger_site_with_policies_inner(
        ledger_dir,
        out_dir,
        checkpoint,
        policy_path,
        None,
        candidate_tree,
        base_head,
        |snapshot, policy, _| render(snapshot, policy),
        fault,
    )
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn publish_ledger_site_with_policies_inner<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    policy_path: Option<&Path>,
    quorum_policy_path: Option<&Path>,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
    render: F,
    fault: PublishSiteFault,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(
        &LedgerSnapshot,
        Option<&AuditPolicy>,
        Option<&QuorumPolicy>,
    ) -> Result<Vec<(wills::RelPath, String)>, LedgerError>,
{
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat, renameat};
    use nix::sys::stat::{Mode, fstat, fstatat, mkdirat};
    use nix::unistd::geteuid;

    let euid = geteuid().as_raw();
    let ledger_handle = open_ledger_unlocked(ledger_dir)?;
    let ledger_dev = ledger_handle.dev;
    let ledger_ino = ledger_handle.ino;
    let ledger_path = ledger_handle.path.clone();

    if policy_path.is_none()
        && quorum_policy_path.is_none()
        && (candidate_tree.is_some() || base_head.is_some())
    {
        return Err(LedgerError::InvalidInput(
            "candidate_tree and base_head overrides require a policy or quorum policy file"
                .to_owned(),
        ));
    }
    let pinned_checkpoint = checkpoint.map(open_pinned_checkpoint).transpose()?;
    let pinned_policy = policy_path
        .map(|path| open_pinned_policy(path, candidate_tree, base_head))
        .transpose()?;
    let pinned_quorum_policy = quorum_policy_path
        .map(|path| open_pinned_quorum_policy(path, candidate_tree, base_head))
        .transpose()?;
    let mut protected_files: Vec<&PinnedProtectedFile> = Vec::with_capacity(3);
    if let Some(cp) = pinned_checkpoint.as_ref() {
        protected_files.push(&cp.file);
    }
    if let Some(pol) = pinned_policy.as_ref() {
        protected_files.push(&pol.file);
    }
    if let Some(qpol) = pinned_quorum_policy.as_ref() {
        protected_files.push(&qpol.file);
    }
    let resolved_parent = resolve_output_target(out_dir)?;

    // Fail fast before verifying the ledger or creating any parent/lock files.
    let mut orig_out: Option<(File, u64, u64)> = None;
    match &resolved_parent {
        ResolvedOutParent::Existing {
            parent_file,
            parent_path,
            leaf_name,
            target_path,
        } => {
            if is_same_or_descendant_fd(
                parent_file,
                ledger_dev,
                ledger_ino,
                &parent_path.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "output directory {} must not overlap ledger directory {}",
                    target_path.display(),
                    ledger_path.display()
                )));
            }
            if let Ok(existing_out) = open_dir_step(parent_file, leaf_name, target_path, true)? {
                verify_output_disjoint(
                    &existing_out,
                    target_path,
                    &ledger_handle.file,
                    ledger_dev,
                    ledger_ino,
                    &ledger_path,
                    &protected_files,
                )?;
                let _ = inspect_existing_site_tree(
                    &existing_out,
                    target_path,
                    ProtectedIds {
                        ledger_dev,
                        ledger_ino,
                        files: &protected_files,
                    },
                )?;
                let st = fstat(&existing_out).map_err(|errno| LedgerError::Io {
                    context: target_path.display().to_string(),
                    source: io::Error::from(errno),
                })?;
                orig_out = Some((existing_out, st.st_dev as u64, st.st_ino as u64));
            }
        }
        ResolvedOutParent::Missing {
            ancestor_file,
            ancestor_path,
            target_path,
            ..
        } => {
            if is_same_or_descendant_fd(
                ancestor_file,
                ledger_dev,
                ledger_ino,
                &ancestor_path.display().to_string(),
            )? {
                return Err(LedgerError::Path(format!(
                    "output directory {} must not overlap ledger directory {}",
                    target_path.display(),
                    ledger_path.display()
                )));
            }
        }
    }

    // Verify ledger and optional checkpoint under a shared ledger lock, keep an
    // unlocked descriptor clone so `(ledger_dev, ledger_ino)` cannot be
    // recycled, then drop the shared lock before rendering and publishing.
    acquire_lock(&ledger_handle.file, &ledger_handle.path, LockMode::Shared)?;
    let ledger = LedgerDir {
        dir_file: ledger_handle.file,
        euid: ledger_handle.euid,
        path: ledger_handle.path,
    };
    let state = load_and_verify(&ledger, LoadMode::WithFullRecords)?;
    let snapshot =
        build_snapshot_from_verified(state, pinned_checkpoint.as_ref().map(|cp| &cp.head))?;
    let pinned_ledger_file = ledger
        .dir_file
        .try_clone()
        .map_err(|source| LedgerError::Io {
            context: ledger.path.display().to_string(),
            source,
        })?;
    drop(ledger);
    let files = render(
        &snapshot,
        pinned_policy.as_ref().map(|p| &p.policy),
        pinned_quorum_policy.as_ref().map(|p| &p.policy),
    )?;
    validate_rendered_files(&files)?;

    // Materialize any missing parent directories strictly from the pinned
    // ancestor descriptor (never re-resolving `out_dir` by pathname).
    let (parent_file, parent_path, leaf_name, target_path) = match resolved_parent {
        ResolvedOutParent::Existing {
            parent_file,
            parent_path,
            leaf_name,
            target_path,
        } => (parent_file, parent_path, leaf_name, target_path),
        ResolvedOutParent::Missing {
            ancestor_file,
            ancestor_path,
            missing_parents,
            leaf_name,
            target_path,
        } => {
            let (parent_file, parent_path) = create_missing_dirs(
                ancestor_file,
                ancestor_path,
                &missing_parents,
                ledger_dev,
                ledger_ino,
                &ledger_path,
            )?;
            (parent_file, parent_path, leaf_name, target_path)
        }
    };

    if is_same_or_descendant_fd(
        &parent_file,
        ledger_dev,
        ledger_ino,
        &parent_path.display().to_string(),
    )? {
        return Err(LedgerError::Path(format!(
            "output directory {} must not overlap ledger directory {}",
            target_path.display(),
            ledger_path.display()
        )));
    }
    for pf in &protected_files {
        pf.revalidate_entry()?;
    }
    if let Some((orig_file, _, _)) = orig_out.as_ref() {
        verify_output_disjoint(
            orig_file,
            &target_path,
            &pinned_ledger_file,
            ledger_dev,
            ledger_ino,
            &ledger_path,
            &protected_files,
        )?;
    }

    // Acquire the exclusive per-output publication lock inside `parent_file`.
    let lock_name = sibling_name(leaf_name.as_os_str(), ".merci-lock");
    let lock_path = parent_path.join(&lock_name);
    let check_lock_stat = |st: &nix::sys::stat::FileStat| -> Result<(), LedgerError> {
        if !is_exact_regular_file(st.st_mode) {
            return Err(LedgerError::Path(format!(
                "site lock {} is not a regular file",
                lock_path.display()
            )));
        }
        for pf in &protected_files {
            if unix_stat_dev(st) == pf.dev && st.st_ino == pf.ino {
                return Err(LedgerError::Path(format!(
                    "site lock {} collides with {} {}",
                    lock_path.display(),
                    pf.label,
                    pf.path.display()
                )));
            }
        }
        Ok(())
    };
    match fstatat(
        &parent_file,
        lock_name.as_os_str(),
        AtFlags::AT_SYMLINK_NOFOLLOW,
    ) {
        Ok(st) => check_lock_stat(&st)?,
        Err(Errno::ENOENT) => {}
        Err(errno) => {
            return Err(LedgerError::Io {
                context: lock_path.display().to_string(),
                source: io::Error::from(errno),
            });
        }
    }
    let lock_fd = openat(
        &parent_file,
        lock_name.as_os_str(),
        OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::from_bits_truncate(0o600),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => LedgerError::Path(format!(
            "refusing symlinked site lock {}",
            lock_path.display()
        )),
        other => LedgerError::Io {
            context: lock_path.display().to_string(),
            source: io::Error::from(other),
        },
    })?;
    let lock_stat = fstat(&lock_fd).map_err(|errno| LedgerError::Io {
        context: lock_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    check_lock_stat(&lock_stat)?;
    let lock_file = File::from(lock_fd);
    acquire_lock(&lock_file, &lock_path, LockMode::Exclusive)?;
    let _publish_lock = SitePublishLock { file: lock_file };

    // Under the exclusive publication lock, re-validate pinned input identities,
    // recover any interrupted prior swap, and freshly inspect `leaf_name`.
    for pf in &protected_files {
        pf.revalidate_entry()?;
    }
    let mut cur_out = open_dir_step(&parent_file, leaf_name.as_os_str(), &target_path, true)?.ok();
    if let Some((_, orig_dev, orig_ino)) = orig_out.as_ref() {
        let Some(cur_fd) = cur_out.as_ref() else {
            return Err(LedgerError::Path(format!(
                "output directory {} was removed during rendering",
                target_path.display()
            )));
        };
        let cur_st = fstat(cur_fd).map_err(|errno| LedgerError::Io {
            context: target_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if cur_st.st_dev as u64 != *orig_dev || cur_st.st_ino as u64 != *orig_ino {
            return Err(LedgerError::Path(format!(
                "output directory {} was replaced during rendering",
                target_path.display()
            )));
        }
    }

    let protected = ProtectedIds {
        ledger_dev,
        ledger_ino,
        files: &protected_files,
    };
    let restore_if_missing = cur_out.is_none() && orig_out.is_none();
    recover_and_clean_leftovers(
        &parent_file,
        &parent_path,
        &leaf_name,
        &target_path,
        euid,
        restore_if_missing,
        &pinned_ledger_file,
        protected,
    )?;
    if restore_if_missing {
        cur_out = open_dir_step(&parent_file, leaf_name.as_os_str(), &target_path, true)?.ok();
    }

    let (cur_out_meta, cur_out_is_non_empty, existing_paths, existing_file_modes) =
        if let Some(cur_fd) = cur_out.as_ref() {
            verify_output_disjoint(
                cur_fd,
                &target_path,
                &pinned_ledger_file,
                ledger_dev,
                ledger_ino,
                &ledger_path,
                &protected_files,
            )?;
            let st = fstat(cur_fd).map_err(|errno| LedgerError::Io {
                context: target_path.display().to_string(),
                source: io::Error::from(errno),
            })?;
            let inspected = inspect_existing_site_tree(cur_fd, &target_path, protected)?;
            (
                Some((unix_stat_dev(&st), st.st_ino, unix_stat_mode(&st) & 0o777)),
                !inspected.is_empty,
                inspected.existing_paths,
                inspected.existing_file_modes,
            )
        } else {
            (None, false, Vec::new(), BTreeMap::new())
        };

    // Treat an existing directory's mode (and each existing file's mode) as an
    // upper bound while letting the kernel apply the process umask, and default
    // brand-new ledger explorers to private 0700/0600 permissions.
    let max_dir_mode = cur_out_meta.map_or(0o700, |(_, _, mode)| mode);
    let max_mode_for_file = |name: &str| -> u32 {
        let base = (0o644 & max_dir_mode) | 0o600;
        match existing_file_modes.get(name) {
            Some(&prev) => (base & prev) | 0o600,
            None => base,
        }
    };

    // Stage the complete new generation into a private (0700) sibling
    // `.<name>.staging-<pid>-<seq>` inside `parent_file` without mutating `leaf_name`.
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tag = format!("{}-{seq}", std::process::id());
    let staging_name = sibling_name(leaf_name.as_os_str(), &format!(".staging-{tag}"));
    let staging_path = parent_path.join(&staging_name);
    mkdirat(
        &parent_file,
        staging_name.as_os_str(),
        Mode::from_bits_truncate(0o700),
    )
    .map_err(|errno| LedgerError::Io {
        context: staging_path.display().to_string(),
        source: io::Error::from(errno),
    })?;

    #[cfg(test)]
    if fault == PublishSiteFault::SubstituteLedgerBeforeStagingOpen {
        // Simulate an uncoordinated actor replacing the freshly created
        // staging name with the live ledger directory before `open_dir_step`.
        nix::unistd::unlinkat(
            &parent_file,
            staging_name.as_os_str(),
            nix::unistd::UnlinkatFlags::RemoveDir,
        )
        .expect("remove fresh staging dir");
        fs::rename(&ledger_path, &staging_path).expect("move ledger into staging name");
    }

    let staging_fd =
        match open_dir_step(&parent_file, staging_name.as_os_str(), &staging_path, true)? {
            Ok(fd) => fd,
            Err(()) => {
                return Err(LedgerError::Io {
                    context: staging_path.display().to_string(),
                    source: io::Error::from(Errno::ENOENT),
                });
            }
        };
    // Verify the opened staging descriptor is privately owned, disjoint from
    // the ledger and checkpoint, and completely empty BEFORE arming cleanup or
    // writing any file.
    let staging_st = fstat(&staging_fd).map_err(|errno| LedgerError::Io {
        context: staging_path.display().to_string(),
        source: io::Error::from(errno),
    })?;
    verify_private_unix_stat(
        staging_st.st_uid,
        unix_stat_mode(&staging_st),
        euid,
        &staging_path.display().to_string(),
    )?;
    verify_output_disjoint(
        &staging_fd,
        &staging_path,
        &pinned_ledger_file,
        ledger_dev,
        ledger_ino,
        &ledger_path,
        &protected_files,
    )?;
    verify_dir_empty(&staging_fd, &staging_path)?;
    let staging_dev = staging_st.st_dev as u64;
    let staging_ino = staging_st.st_ino;
    let mut staged_guard = StagedSiteDir {
        parent_fd: &parent_file,
        parent_path: &parent_path,
        name: Some(staging_name.clone()),
        protected,
        expected_id: Some((staging_dev, staging_ino)),
    };

    write_new_file_at(
        &staging_fd,
        &staging_path,
        SITE_MARKER_NAME,
        SITE_MARKER_BODY,
        max_mode_for_file(SITE_MARKER_NAME),
    )?;
    for (idx, (rel, content)) in files.iter().enumerate() {
        #[cfg(test)]
        if fault == PublishSiteFault::FailAfterFirstFile && idx == 1 {
            return Err(LedgerError::Io {
                context: staging_path.join(rel.as_str()).display().to_string(),
                source: io::Error::other("injected staging failure between files"),
            });
        }
        let _ = idx;
        write_new_file_at(
            &staging_fd,
            &staging_path,
            rel.as_str(),
            content.as_bytes(),
            max_mode_for_file(rel.as_str()),
        )?;
    }

    #[cfg(test)]
    match fault {
        PublishSiteFault::MoveCheckpointIntoStaging => {
            if let Some(cp) = pinned_checkpoint.as_ref() {
                renameat(
                    &cp.file.parent_file,
                    cp.file.leaf_name.as_os_str(),
                    &staging_fd,
                    "moved-anchor.json",
                )
                .expect("inject checkpoint move into staging");
            }
        }
        PublishSiteFault::SubstituteStaging => {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-staging");
            renameat(
                &parent_file,
                staging_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move staging aside");
            mkdirat(
                &parent_file,
                staging_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute staging dir");
        }
        PublishSiteFault::SubstituteDestination => {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-dest");
            renameat(
                &parent_file,
                leaf_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move destination aside");
            mkdirat(
                &parent_file,
                leaf_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute destination dir");
        }
        PublishSiteFault::None
        | PublishSiteFault::FailAfterFirstFile
        | PublishSiteFault::StopAfterRetire
        | PublishSiteFault::SubstituteLedgerBeforeStagingOpen
        | PublishSiteFault::SubstituteStagingBeforeInstall
        | PublishSiteFault::SubstituteStagingAfterRevalidate => {}
    }

    let check_staging_entry = || -> Result<(), LedgerError> {
        let staged_entry = fstatat(
            &parent_file,
            staging_name.as_os_str(),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )
        .map_err(|errno| {
            LedgerError::Path(format!(
                "staging directory {} disappeared before swap ({errno})",
                staging_path.display()
            ))
        })?;
        if !is_exact_directory(staged_entry.st_mode)
            || staged_entry.st_dev as u64 != staging_dev
            || staged_entry.st_ino != staging_ino
        {
            return Err(LedgerError::Path(format!(
                "staging directory {} was substituted before swap",
                staging_path.display()
            )));
        }
        Ok(())
    };

    // Final re-check immediately before committing the directory swap, keeping
    // both `staging_fd` and `cur_out` alive and verifying both named entries in
    // `parent_file` still match their pinned filesystem identities.
    for pf in &protected_files {
        pf.revalidate_entry()?;
    }
    if is_same_or_descendant_fd(
        &parent_file,
        ledger_dev,
        ledger_ino,
        &parent_path.display().to_string(),
    )? {
        return Err(LedgerError::Path(format!(
            "output directory {} must not overlap ledger directory {}",
            target_path.display(),
            ledger_path.display()
        )));
    }
    if let Err(err) = check_staging_entry() {
        // Disarm cleanup so we never touch the substituted entry at `staging_name`.
        staged_guard.name = None;
        return Err(err);
    }
    match (cur_out.as_ref(), cur_out_meta) {
        (Some(cur_fd), Some((cur_dev, cur_ino, _))) => {
            verify_output_disjoint(
                cur_fd,
                &target_path,
                &pinned_ledger_file,
                ledger_dev,
                ledger_ino,
                &ledger_path,
                &protected_files,
            )?;
            let dest_entry = fstatat(
                &parent_file,
                leaf_name.as_os_str(),
                AtFlags::AT_SYMLINK_NOFOLLOW,
            )
            .map_err(|errno| {
                LedgerError::Path(format!(
                    "output directory {} disappeared during staging ({errno})",
                    target_path.display()
                ))
            })?;
            if !is_exact_directory(dest_entry.st_mode)
                || dest_entry.st_dev as u64 != cur_dev
                || dest_entry.st_ino != cur_ino
            {
                return Err(LedgerError::Path(format!(
                    "output directory {} was substituted during staging",
                    target_path.display()
                )));
            }
        }
        (None, None) => {
            match fstatat(
                &parent_file,
                leaf_name.as_os_str(),
                AtFlags::AT_SYMLINK_NOFOLLOW,
            ) {
                Err(Errno::ENOENT) => {}
                Ok(_) => {
                    return Err(LedgerError::Path(format!(
                        "output directory {} appeared concurrently during staging",
                        target_path.display()
                    )));
                }
                Err(errno) => {
                    return Err(LedgerError::Io {
                        context: target_path.display().to_string(),
                        source: io::Error::from(errno),
                    });
                }
            }
        }
        _ => unreachable!("cur_out and cur_out_meta are paired"),
    }

    let effective_dir_mode = effective_umask_dir_mode(&staging_fd, &staging_path, max_dir_mode)?;
    if effective_dir_mode != 0o700 {
        use std::os::unix::fs::PermissionsExt as _;
        staging_fd
            .set_permissions(fs::Permissions::from_mode(effective_dir_mode))
            .map_err(|source| LedgerError::Io {
                context: staging_path.display().to_string(),
                source,
            })?;
    }
    sync_dir_fd(&staging_fd, &staging_path)?;

    // Whole-site publication swap inside `parent_file`.
    // Revalidate `staging_name` immediately before installation; if an
    // uncoordinated substitution still lands at `leaf_name`, quarantine the
    // unexpected entry off the live path and restore any verified retired site.
    if !cur_out_is_non_empty {
        #[cfg(test)]
        if fault == PublishSiteFault::SubstituteStagingBeforeInstall {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-preinstall");
            renameat(
                &parent_file,
                staging_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move staging aside before install");
            mkdirat(
                &parent_file,
                staging_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute staging dir before install");
        }
        if let Err(err) = check_staging_entry() {
            staged_guard.name = None;
            return Err(err);
        }
        #[cfg(test)]
        if fault == PublishSiteFault::SubstituteStagingAfterRevalidate {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-postcheck");
            renameat(
                &parent_file,
                staging_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move staging aside after revalidate");
            mkdirat(
                &parent_file,
                staging_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute staging dir after revalidate");
        }
        renameat(
            &parent_file,
            staging_name.as_os_str(),
            &parent_file,
            leaf_name.as_os_str(),
        )
        .map_err(|errno| LedgerError::Io {
            context: target_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        staged_guard.name = None;
        sync_dir_fd(&parent_file, &parent_path)?;
        let installed = fstatat(
            &parent_file,
            leaf_name.as_os_str(),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )
        .map_err(|errno| LedgerError::Io {
            context: target_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if !is_exact_directory(installed.st_mode)
            || installed.st_dev as u64 != staging_dev
            || installed.st_ino != staging_ino
        {
            quarantine_unexpected_entry(
                &parent_file,
                &parent_path,
                &leaf_name,
                euid,
                &tag,
            )
            .map_err(|qerr| {
                LedgerError::Path(format!(
                    "installed output directory {} does not match staged identity and quarantine failed: {qerr}",
                    target_path.display()
                ))
            })?;
            sync_dir_fd(&parent_file, &parent_path)?;
            return Err(LedgerError::Path(format!(
                "installed output directory {} does not match staged identity",
                target_path.display()
            )));
        }
    } else {
        let (cur_dev, cur_ino, _) = cur_out_meta.expect("non-empty destination has metadata");
        let retired_name = sibling_name(leaf_name.as_os_str(), &format!(".retired-{tag}"));
        let retired_path = parent_path.join(&retired_name);
        renameat(
            &parent_file,
            leaf_name.as_os_str(),
            &parent_file,
            retired_name.as_os_str(),
        )
        .map_err(|errno| LedgerError::Io {
            context: target_path.display().to_string(),
            source: io::Error::from(errno),
        })?;

        let retired_st = fstatat(
            &parent_file,
            retired_name.as_os_str(),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )
        .map_err(|errno| LedgerError::Io {
            context: retired_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if !is_exact_directory(retired_st.st_mode)
            || retired_st.st_dev as u64 != cur_dev
            || retired_st.st_ino != cur_ino
        {
            let _ = renameat(
                &parent_file,
                retired_name.as_os_str(),
                &parent_file,
                leaf_name.as_os_str(),
            );
            let _ = sync_dir_fd(&parent_file, &parent_path);
            return Err(LedgerError::Path(format!(
                "retired directory {} did not match inspected destination identity",
                retired_path.display()
            )));
        }

        #[cfg(test)]
        if fault == PublishSiteFault::StopAfterRetire {
            // Simulate a crash immediately after retiring the prior generation
            // and before installing the staged generation.
            staged_guard.name = None;
            return Err(LedgerError::Io {
                context: target_path.display().to_string(),
                source: io::Error::other("injected stop after retiring previous generation"),
            });
        }
        #[cfg(test)]
        if fault == PublishSiteFault::SubstituteStagingBeforeInstall {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-preinstall");
            renameat(
                &parent_file,
                staging_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move staging aside before install");
            mkdirat(
                &parent_file,
                staging_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute staging dir before install");
        }

        // Revalidate `staging_name` immediately before installing it into `leaf_name`.
        if let Err(err) = check_staging_entry() {
            staged_guard.name = None;
            let _ = renameat(
                &parent_file,
                retired_name.as_os_str(),
                &parent_file,
                leaf_name.as_os_str(),
            );
            let _ = sync_dir_fd(&parent_file, &parent_path);
            return Err(err);
        }

        #[cfg(test)]
        if fault == PublishSiteFault::SubstituteStagingAfterRevalidate {
            let aside = sibling_name(leaf_name.as_os_str(), ".aside-postcheck");
            renameat(
                &parent_file,
                staging_name.as_os_str(),
                &parent_file,
                aside.as_os_str(),
            )
            .expect("move staging aside after revalidate");
            mkdirat(
                &parent_file,
                staging_name.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("substitute staging dir after revalidate");
            // Make the substituted directory non-empty AND pre-occupy the first
            // quarantine slot with a non-empty directory to verify collision-safe
            // quarantine and rollback.
            fs::write(staging_path.join("rogue.html"), "ROGUE").expect("write rogue file");
            let occupied = sibling_name(leaf_name.as_os_str(), &format!(".unexpected-{tag}-0"));
            let occupied_path = parent_path.join(&occupied);
            mkdirat(
                &parent_file,
                occupied.as_os_str(),
                Mode::from_bits_truncate(0o700),
            )
            .expect("occupy first quarantine slot");
            fs::write(occupied_path.join("precious-existing.txt"), "KEEP")
                .expect("populate occupied quarantine slot");
        }
        let _ = fault;

        if let Err(errno) = renameat(
            &parent_file,
            staging_name.as_os_str(),
            &parent_file,
            leaf_name.as_os_str(),
        ) {
            renameat(
                &parent_file,
                retired_name.as_os_str(),
                &parent_file,
                leaf_name.as_os_str(),
            )
            .map_err(|rerrno| LedgerError::Io {
                context: format!(
                    "{} (install failed with {errno}; rollback failed)",
                    target_path.display()
                ),
                source: io::Error::from(rerrno),
            })?;
            sync_dir_fd(&parent_file, &parent_path)?;
            return Err(LedgerError::Io {
                context: target_path.display().to_string(),
                source: io::Error::from(errno),
            });
        }
        staged_guard.name = None;
        sync_dir_fd(&parent_file, &parent_path)?;
        let installed = fstatat(
            &parent_file,
            leaf_name.as_os_str(),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )
        .map_err(|errno| LedgerError::Io {
            context: target_path.display().to_string(),
            source: io::Error::from(errno),
        })?;
        if !is_exact_directory(installed.st_mode)
            || installed.st_dev as u64 != staging_dev
            || installed.st_ino != staging_ino
        {
            // Quarantine the substituted entry into a collision-free slot off
            // `leaf_name`, then restore the verified retired generation.
            quarantine_unexpected_entry(
                &parent_file,
                &parent_path,
                &leaf_name,
                euid,
                &tag,
            )
            .map_err(|qerr| {
                LedgerError::Path(format!(
                    "installed output directory {} does not match staged identity and quarantine failed: {qerr}",
                    target_path.display()
                ))
            })?;
            renameat(
                &parent_file,
                retired_name.as_os_str(),
                &parent_file,
                leaf_name.as_os_str(),
            )
            .map_err(|rerrno| LedgerError::Io {
                context: format!(
                    "{} (installed identity mismatch; restoring retired generation failed)",
                    target_path.display()
                ),
                source: io::Error::from(rerrno),
            })?;
            sync_dir_fd(&parent_file, &parent_path)?;
            return Err(LedgerError::Path(format!(
                "installed output directory {} does not match staged identity",
                target_path.display()
            )));
        }
        remove_marked_dir_at(
            &parent_file,
            retired_name.as_os_str(),
            &retired_path,
            protected,
            Some((cur_dev, cur_ino)),
        )?;
        sync_dir_fd(&parent_file, &parent_path)?;
    }
    drop(staging_fd);
    drop(cur_out);

    let new_names: BTreeSet<&str> = files.iter().map(|(rel, _)| rel.as_str()).collect();
    let mut removed: Vec<String> = existing_paths
        .into_iter()
        .filter(|p| !new_names.contains(p.as_str()))
        .collect();
    removed.sort();
    Ok(PublishedLedgerSite { snapshot, removed })
}

/// Verifies the ledger at `ledger_dir` (and optional pinned `checkpoint`),
/// renders static explorer files via `render`, and publishes the complete
/// generation via a pinned-parent directory swap under an exclusive sibling
/// publication lock.
///
/// Containment and identity checks across `out_dir`, `ledger_dir`, and
/// `checkpoint` are enforced on pinned descriptors before verification, under
/// the exclusive publication lock after rendering, and immediately before
/// swapping, so concurrent renames, moved checkpoints, newly added files in an
/// unmarked directory, or intermediate symlink swaps cannot corrupt the ledger,
/// destroy the checkpoint, or expose a mixed generation. Non-empty existing
/// output directories must carry a regular `.merci-site` marker file.
///
/// # Errors
///
/// Returns [`LedgerError`] if any path is invalid, symlinked, overlaps the
/// ledger or checkpoint, lacks `.merci-site` when non-empty, fails ledger or
/// checkpoint verification, or fails locking/I/O.
pub fn publish_ledger_site<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    render: F,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(&LedgerSnapshot) -> Vec<(wills::RelPath, String)>,
{
    #[cfg(not(unix))]
    {
        let _ = (ledger_dir, out_dir, checkpoint, render);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        publish_ledger_site_inner(
            ledger_dir,
            out_dir,
            checkpoint,
            render,
            PublishSiteFault::None,
        )
    }
}

/// Like [`publish_ledger_site`], while also pinning and protecting an optional
/// `merci.ledger.policy.v1` TOML file (with optional monotone Git OID pin
/// overrides) across the entire verification, rendering, atomic swap, and
/// cleanup lifecycle so publication can never destroy or overlap the source
/// policy file.
///
/// # Errors
///
/// Returns [`LedgerError`] if any path is invalid, symlinked, overlaps the
/// ledger, checkpoint, or policy file, if the policy or pin overrides are
/// invalid, if the ledger or checkpoint fails verification, or on locking/I/O
/// errors.
pub fn publish_ledger_site_with_policy<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    policy_path: Option<&Path>,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
    render: F,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(
        &LedgerSnapshot,
        Option<&AuditPolicy>,
    ) -> Result<Vec<(wills::RelPath, String)>, LedgerError>,
{
    #[cfg(not(unix))]
    {
        let _ = (
            ledger_dir,
            out_dir,
            checkpoint,
            policy_path,
            candidate_tree,
            base_head,
            render,
        );
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        publish_ledger_site_with_policy_inner(
            ledger_dir,
            out_dir,
            checkpoint,
            policy_path,
            candidate_tree,
            base_head,
            render,
            PublishSiteFault::None,
        )
    }
}

/// Like [`publish_ledger_site_with_policy`], while also pinning and protecting
/// an optional `merci.ledger.quorum_policy.v1` TOML file alongside an optional
/// `merci.ledger.policy.v1` TOML file and optional checkpoint across the entire
/// verification, rendering, atomic swap, and cleanup lifecycle.
///
/// # Errors
///
/// Returns [`LedgerError`] if any path is invalid, symlinked, overlaps the
/// ledger, checkpoint, or policy files, if any policy or pin override is
/// invalid, if the ledger or checkpoint fails verification, or on locking/I/O
/// errors.
#[allow(clippy::too_many_arguments)]
pub fn publish_ledger_site_with_policies<F>(
    ledger_dir: &Path,
    out_dir: &Path,
    checkpoint: Option<&Path>,
    policy_path: Option<&Path>,
    quorum_policy_path: Option<&Path>,
    candidate_tree: Option<&str>,
    base_head: Option<&str>,
    render: F,
) -> Result<PublishedLedgerSite, LedgerError>
where
    F: FnOnce(
        &LedgerSnapshot,
        Option<&AuditPolicy>,
        Option<&QuorumPolicy>,
    ) -> Result<Vec<(wills::RelPath, String)>, LedgerError>,
{
    #[cfg(not(unix))]
    {
        let _ = (
            ledger_dir,
            out_dir,
            checkpoint,
            policy_path,
            quorum_policy_path,
            candidate_tree,
            base_head,
            render,
        );
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        publish_ledger_site_with_policies_inner(
            ledger_dir,
            out_dir,
            checkpoint,
            policy_path,
            quorum_policy_path,
            candidate_tree,
            base_head,
            render,
            PublishSiteFault::None,
        )
    }
}

/// Parses and validates a standalone `merci.ledger.checkpoint.v1` JSON document,
/// rejecting duplicate keys, floats, positional arrays, oversized inputs, and
/// unknown fields.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any parse or schema violation.
pub fn parse_checkpoint_bytes(bytes: &[u8]) -> Result<LedgerHead, LedgerError> {
    if bytes.len() as u64 > MAX_CHECKPOINT_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "checkpoint exceeds maximum size of {MAX_CHECKPOINT_BYTES} bytes"
        )));
    }
    let trimmed = bytes.strip_suffix(b"\n").unwrap_or(bytes);
    let canonical = canonicalize_json_bytes(trimmed)?;
    let root = parse_root_object(&canonical, "checkpoint")?;
    let file: HeadFile = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid checkpoint: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if file.schema != CHECKPOINT_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported checkpoint schema {}, expected `{CHECKPOINT_SCHEMA}`",
            quote_untrusted(&file.schema)
        )));
    }
    let head = LedgerHead {
        size: file.size,
        root: file.root,
    };
    head.to_tree_head()?;
    Ok(head)
}

/// Reads and validates a standalone `merci.ledger.checkpoint.v1` file without
/// following symlinks.
///
/// # Errors
///
/// Returns [`LedgerError`] if the file is a symlink, non-regular, oversized,
/// or fails schema validation.
pub fn read_checkpoint_file(path: &Path) -> Result<LedgerHead, LedgerError> {
    let bytes = read_regular_input(path, MAX_CHECKPOINT_BYTES)?;
    parse_checkpoint_bytes(&bytes)
}

#[cfg(unix)]
struct LockedParentDir {
    file: File,
    path: PathBuf,
}

#[cfg(unix)]
impl Drop for LockedParentDir {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

#[cfg(unix)]
struct ParentStagedFile<'a> {
    parent: &'a File,
    parent_path: &'a Path,
    tmp_name: Option<String>,
}

#[cfg(unix)]
impl ParentStagedFile<'_> {
    /// Atomically links the staged checkpoint to a new `target_name`, refusing
    /// to overwrite a file created concurrently by an uncoordinated writer.
    fn commit_new(mut self, target_name: &OsString) -> Result<(), LedgerError> {
        let tmp_name = self.tmp_name.take().expect("staged checkpoint uncommitted");
        let res = nix::unistd::linkat(
            self.parent,
            tmp_name.as_str(),
            self.parent,
            target_name.as_os_str(),
            nix::fcntl::AtFlags::empty(),
        );
        let _ = nix::unistd::unlinkat(
            self.parent,
            tmp_name.as_str(),
            nix::unistd::UnlinkatFlags::NoRemoveDir,
        );
        res.map_err(|errno| match errno {
            nix::errno::Errno::EEXIST => LedgerError::Path(format!(
                "checkpoint destination {} already exists (concurrent creation)",
                self.parent_path.join(target_name).display()
            )),
            other => LedgerError::Io {
                context: self.parent_path.join(target_name).display().to_string(),
                source: io::Error::from(other),
            },
        })
    }

    fn commit(mut self, target_name: &OsString) -> Result<(), LedgerError> {
        let tmp_name = self.tmp_name.take().expect("staged checkpoint uncommitted");
        nix::fcntl::renameat(
            self.parent,
            tmp_name.as_str(),
            self.parent,
            target_name.as_os_str(),
        )
        .map_err(|errno| {
            let _ = nix::unistd::unlinkat(
                self.parent,
                tmp_name.as_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
            LedgerError::Io {
                context: self.parent_path.join(target_name).display().to_string(),
                source: io::Error::from(errno),
            }
        })
    }
}

#[cfg(unix)]
impl Drop for ParentStagedFile<'_> {
    fn drop(&mut self) {
        if let Some(tmp_name) = self.tmp_name.take() {
            let _ = nix::unistd::unlinkat(
                self.parent,
                tmp_name.as_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
        }
    }
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckpointFault {
    None,
    #[cfg(test)]
    CreateTargetBeforeCommit,
}

#[cfg(unix)]
fn write_checkpoint_inner(
    dir: &Path,
    out_path: &Path,
    fault: CheckpointFault,
) -> Result<CheckpointReport, LedgerError> {
    use nix::errno::Errno;
    use nix::fcntl::{OFlag, openat};
    use nix::sys::stat::{Mode, fstat};
    use nix::unistd::geteuid;

    let (out_norm, out_parent, out_leaf) = split_regular_file_path(out_path)?;
    let euid = geteuid().as_raw();
    let parent_file = open_parent_dir(&out_parent)?;
    let parent_stat = fstat(&parent_file).map_err(|errno| LedgerError::Io {
        context: out_parent.display().to_string(),
        source: io::Error::from(errno),
    })?;
    verify_private_unix_stat(
        parent_stat.st_uid,
        unix_stat_mode(&parent_stat),
        euid,
        &out_parent.display().to_string(),
    )?;

    // Open the ledger directory handle with O_NOFOLLOW before acquiring locks,
    // walk pinned parent descriptors to prove `out_parent` is neither the
    // ledger directory nor any descendant of it, then lock in strict order
    // (parent exclusive -> ledger shared) on those exact pinned descriptors.
    let (ledger_norm, ledger_parent, ledger_leaf) = split_ledger_dir_path(dir)?;
    let ledger_parent_file = open_parent_dir(&ledger_parent)?;
    let ledger_fd = openat(
        &ledger_parent_file,
        ledger_leaf.as_os_str(),
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => LedgerError::Path(format!(
            "refusing symlinked ledger directory {}",
            ledger_norm.display()
        )),
        Errno::ENOTDIR => {
            let is_symlink = nix::sys::stat::fstatat(
                &ledger_parent_file,
                ledger_leaf.as_os_str(),
                nix::fcntl::AtFlags::AT_SYMLINK_NOFOLLOW,
            )
            .map(|st| is_exact_symlink(st.st_mode))
            .unwrap_or(false);
            if is_symlink {
                LedgerError::Path(format!(
                    "refusing symlinked ledger directory {}",
                    ledger_norm.display()
                ))
            } else {
                LedgerError::Path(format!(
                    "ledger path {} is not a directory",
                    ledger_norm.display()
                ))
            }
        }
        other => LedgerError::Io {
            context: ledger_norm.display().to_string(),
            source: io::Error::from(other),
        },
    })?;
    let ledger_stat = fstat(&ledger_fd).map_err(|errno| LedgerError::Io {
        context: ledger_norm.display().to_string(),
        source: io::Error::from(errno),
    })?;
    verify_private_unix_stat(
        ledger_stat.st_uid,
        unix_stat_mode(&ledger_stat),
        euid,
        &ledger_norm.display().to_string(),
    )?;
    if is_same_or_descendant_fd(
        &parent_file,
        ledger_stat.st_dev as u64,
        ledger_stat.st_ino as u64,
        &out_parent.display().to_string(),
    )? {
        return Err(LedgerError::Path(format!(
            "checkpoint {} must live outside ledger directory {}",
            out_norm.display(),
            ledger_norm.display()
        )));
    }

    // Lock checkpoint parent exclusively first, then pinned ledger fd shared.
    acquire_lock(&parent_file, &out_parent, LockMode::Exclusive)?;
    let locked_parent = LockedParentDir {
        file: parent_file,
        path: out_parent.clone(),
    };

    let ledger_dir_file = File::from(ledger_fd);
    acquire_lock(&ledger_dir_file, &ledger_norm, LockMode::Shared)?;
    let ledger = LedgerDir {
        dir_file: ledger_dir_file,
        euid,
        path: ledger_norm,
    };
    let state = load_and_verify(&ledger, LoadMode::Core)?;

    // Inspect existing checkpoint file inside the locked parent without following symlinks.
    let previous = match openat(
        &locked_parent.file,
        out_leaf.as_os_str(),
        OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => {
            let st = fstat(&fd).map_err(|errno| LedgerError::Io {
                context: out_norm.display().to_string(),
                source: io::Error::from(errno),
            })?;
            if !is_exact_regular_file(st.st_mode) {
                return Err(LedgerError::Path(format!(
                    "checkpoint {} is not a regular file",
                    out_norm.display()
                )));
            }
            verify_private_unix_stat(
                st.st_uid,
                unix_stat_mode(&st),
                euid,
                &out_norm.display().to_string(),
            )?;
            let existing_bytes = read_bounded(
                File::from(fd),
                MAX_CHECKPOINT_BYTES,
                &out_norm.display().to_string(),
            )?;
            let prev_head = parse_checkpoint_bytes(&existing_bytes)?;
            verify_extension(&state.leaves, state.head, &prev_head)?;
            Some(prev_head)
        }
        Err(Errno::ENOENT) => None,
        Err(Errno::ELOOP) => {
            return Err(LedgerError::Path(format!(
                "refusing symlinked checkpoint {}",
                out_norm.display()
            )));
        }
        Err(errno) => {
            return Err(LedgerError::Io {
                context: out_norm.display().to_string(),
                source: io::Error::from(errno),
            });
        }
    };

    let current = LedgerHead::from_tree_head(state.head);
    let ratcheted = previous.as_ref().is_some_and(|prev| prev != &current);
    if previous.as_ref() != Some(&current) {
        let encoded = encode_head_schema(state.head, CHECKPOINT_SCHEMA)?;
        let tmp_name = unique_temp_name("checkpoint");
        let fd = openat(
            &locked_parent.file,
            tmp_name.as_str(),
            OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::from_bits_truncate(0o600),
        )
        .map_err(|errno| LedgerError::Io {
            context: out_parent.join(&tmp_name).display().to_string(),
            source: io::Error::from(errno),
        })?;
        let staged = ParentStagedFile {
            parent: &locked_parent.file,
            parent_path: &locked_parent.path,
            tmp_name: Some(tmp_name),
        };
        let mut file = File::from(fd);
        file.write_all(&encoded).map_err(|source| LedgerError::Io {
            context: out_norm.display().to_string(),
            source,
        })?;
        file.sync_all().map_err(|source| LedgerError::Io {
            context: out_norm.display().to_string(),
            source,
        })?;

        #[cfg(test)]
        if fault == CheckpointFault::CreateTargetBeforeCommit {
            let rival_fd = openat(
                &locked_parent.file,
                out_leaf.as_os_str(),
                OFlag::O_WRONLY
                    | OFlag::O_CREAT
                    | OFlag::O_EXCL
                    | OFlag::O_NOFOLLOW
                    | OFlag::O_CLOEXEC,
                Mode::from_bits_truncate(0o600),
            )
            .expect("inject rival destination");
            let mut rival = File::from(rival_fd);
            rival.write_all(b"precious-receipt").unwrap();
        }
        let _ = fault;

        // Initial creation uses no-replace `linkat` so a concurrently created
        // unvalidated file at `out_path` is never silently overwritten.
        if previous.is_none() {
            staged.commit_new(&out_leaf)?;
        } else {
            staged.commit(&out_leaf)?;
        }
        if let Err(err) = locked_parent.file.sync_all()
            && !matches!(err.raw_os_error(), Some(nix::libc::EINVAL))
        {
            return Err(LedgerError::Io {
                context: out_parent.display().to_string(),
                source: err,
            });
        }
    }

    Ok(CheckpointReport {
        head: current,
        previous,
        ratcheted,
    })
}

/// Verifies the ledger at `dir` and atomically writes or ratchets a private
/// `merci.ledger.checkpoint.v1` file at `out_path`.
///
/// If `out_path` already exists, its previous checkpoint is verified as an
/// append-only prefix of the current ledger head before ratcheting forward;
/// any rollback or equivocation is refused without modifying `out_path`.
/// Initial creation uses no-replace linking so concurrently created files are
/// never silently overwritten. `out_path` must live in a private (`0700`)
/// directory outside `dir`.
///
/// # Errors
///
/// Returns [`LedgerError`] if `out_path` is inside `dir`, is a symlink, lives
/// in a non-private directory, fails consistency ratcheting, or fails locking/I/O.
pub fn write_checkpoint(dir: &Path, out_path: &Path) -> Result<CheckpointReport, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, out_path);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        write_checkpoint_inner(dir, out_path, CheckpointFault::None)
    }
}

#[cfg(unix)]
struct UnlockedLedgerHandle {
    file: File,
    path: PathBuf,
    euid: u32,
    dev: u64,
    ino: u64,
}

#[cfg(unix)]
fn open_ledger_unlocked(dir: &Path) -> Result<UnlockedLedgerHandle, LedgerError> {
    use nix::errno::Errno;
    use nix::fcntl::{AtFlags, OFlag, openat};
    use nix::sys::stat::{Mode, fstat, fstatat};
    use nix::unistd::geteuid;

    let (norm, parent, leaf) = split_ledger_dir_path(dir)?;
    let euid = geteuid().as_raw();
    let parent_file = open_parent_dir(&parent)?;
    let fd = openat(
        &parent_file,
        leaf.as_os_str(),
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => LedgerError::Path(format!(
            "refusing symlinked ledger directory {}",
            norm.display()
        )),
        Errno::ENOTDIR => {
            let is_symlink = fstatat(&parent_file, leaf.as_os_str(), AtFlags::AT_SYMLINK_NOFOLLOW)
                .map(|st| is_exact_symlink(st.st_mode))
                .unwrap_or(false);
            if is_symlink {
                LedgerError::Path(format!(
                    "refusing symlinked ledger directory {}",
                    norm.display()
                ))
            } else {
                LedgerError::Path(format!("ledger path {} is not a directory", norm.display()))
            }
        }
        other => LedgerError::Io {
            context: norm.display().to_string(),
            source: io::Error::from(other),
        },
    })?;
    let st = fstat(&fd).map_err(|errno| LedgerError::Io {
        context: norm.display().to_string(),
        source: io::Error::from(errno),
    })?;
    verify_private_unix_stat(
        st.st_uid,
        unix_stat_mode(&st),
        euid,
        &norm.display().to_string(),
    )?;
    Ok(UnlockedLedgerHandle {
        file: File::from(fd),
        path: norm,
        euid,
        dev: st.st_dev as u64,
        ino: st.st_ino as u64,
    })
}

#[cfg(unix)]
fn lock_two_ledgers(
    first: UnlockedLedgerHandle,
    first_mode: LockMode,
    second: UnlockedLedgerHandle,
    second_mode: LockMode,
) -> Result<(LedgerDir, LedgerDir), LedgerError> {
    let lock_one = |h: UnlockedLedgerHandle, mode: LockMode| -> Result<LedgerDir, LedgerError> {
        acquire_lock(&h.file, &h.path, mode)?;
        Ok(LedgerDir {
            dir_file: h.file,
            euid: h.euid,
            path: h.path,
        })
    };
    if (first.dev, first.ino) <= (second.dev, second.ino) {
        let a = lock_one(first, first_mode)?;
        let b = lock_one(second, second_mode)?;
        Ok((a, b))
    } else {
        let b = lock_one(second, second_mode)?;
        let a = lock_one(first, first_mode)?;
        Ok((a, b))
    }
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum SyncFault {
    None,
    #[cfg(test)]
    StopBeforeHeadCommit,
    #[cfg(test)]
    StopAfterHeadRename,
    #[cfg(test)]
    FailEqualHeadSync,
}

#[cfg(unix)]
fn sync_ledger_inner(src: &Path, dst: &Path, fault: SyncFault) -> Result<SyncReport, LedgerError> {
    let src_handle = open_ledger_unlocked(src)?;
    let dst_handle = open_ledger_unlocked(dst)?;

    if (src_handle.dev, src_handle.ino) == (dst_handle.dev, dst_handle.ino)
        || is_same_or_descendant_fd(
            &src_handle.file,
            dst_handle.dev,
            dst_handle.ino,
            &src_handle.path.display().to_string(),
        )?
        || is_same_or_descendant_fd(
            &dst_handle.file,
            src_handle.dev,
            src_handle.ino,
            &dst_handle.path.display().to_string(),
        )?
    {
        return Err(LedgerError::Path(format!(
            "source ledger {} and destination ledger {} must be disjoint directories",
            src_handle.path.display(),
            dst_handle.path.display()
        )));
    }

    let (src_dir, dst_dir) = lock_two_ledgers(
        src_handle,
        LockMode::Shared,
        dst_handle,
        LockMode::Exclusive,
    )?;
    let src_state = load_and_verify(&src_dir, LoadMode::Core)?;
    let dst_state = load_and_verify(&dst_dir, LoadMode::Core)?;

    let src_size = src_state.head.size().get();
    let dst_size = dst_state.head.size().get();
    if src_size < dst_size {
        return Err(LedgerError::Proof(format!(
            "cannot sync: source size {src_size} < destination size {dst_size} (rollback)"
        )));
    }
    if src_size == dst_size {
        if src_state.head.root() != dst_state.head.root() {
            return Err(LedgerError::Proof(format!(
                "cannot sync: source and destination diverge at size {src_size}"
            )));
        }
        // Establish the directory fsync durability barrier FIRST so `head.json`
        // is durable before reclaiming any superseded generation left behind by
        // an interrupted prior sync.
        #[cfg(test)]
        if fault == SyncFault::FailEqualHeadSync {
            return Err(LedgerError::Io {
                context: "injected equal-head sync_dir failure".to_owned(),
                source: io::Error::other("injected sync_dir fault"),
            });
        }
        dst_dir.sync_dir()?;
        dst_dir.cleanup_orphans(dst_size)?;
        let _ = dst_dir.sync_dir();
        let head = LedgerHead::from_tree_head(dst_state.head);
        return Ok(SyncReport {
            entries_copied: 0,
            previous_head: head.clone(),
            head,
            consistency_proof: None,
        });
    }

    let consistency = if let Some(prefix) = NonZeroU64::new(dst_size) {
        let proof = consistency_proof(&src_state.leaves, prefix)
            .map_err(|e| LedgerError::Proof(format!("cannot construct consistency proof: {e}")))?;
        verify_consistency(dst_state.head, src_state.head, &proof).map_err(|e| {
            LedgerError::Proof(format!(
                "source ledger is not an append-only extension of destination: {e}"
            ))
        })?;
        if !src_state.raw_entries.starts_with(&dst_state.raw_entries) {
            return Err(LedgerError::Proof(
                "source entries do not share an exact canonical byte prefix with destination"
                    .to_owned(),
            ));
        }
        Some(proof.nodes().iter().map(digest_hex).collect())
    } else {
        None
    };

    if src_state.leaves.len() > MAX_LEDGER_ENTRIES {
        return Err(LedgerError::InvalidInput(format!(
            "source ledger exceeds maximum capacity of {MAX_LEDGER_ENTRIES} entries"
        )));
    }
    if src_state.raw_entries.len() as u64 > MAX_LEDGER_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "source ledger exceeds maximum size of {MAX_LEDGER_BYTES} bytes"
        )));
    }

    dst_dir.cleanup_orphans(dst_size)?;

    let prev_entries_name = entries_filename(dst_size);
    let next_entries_name = entries_filename(src_size);
    let updated_head_bytes = encode_head_json(src_state.head)?;

    let entries_stage = dst_dir.write_staged_file("entries", &src_state.raw_entries)?;
    let head_stage = dst_dir.write_staged_file("head", &updated_head_bytes)?;

    entries_stage.commit_new(&next_entries_name)?;
    dst_dir.sync_dir()?;

    #[cfg(test)]
    if fault == SyncFault::StopBeforeHeadCommit {
        return Err(LedgerError::Io {
            context: "injected crash before sync head.json commit".to_owned(),
            source: io::Error::other("injected sync fault"),
        });
    }
    let _ = fault;

    head_stage.commit("head.json")?;

    #[cfg(test)]
    if fault == SyncFault::StopAfterHeadRename {
        return Err(LedgerError::Io {
            context: "injected crash after head.json rename before sync_dir".to_owned(),
            source: io::Error::other("injected post-rename fault"),
        });
    }

    dst_dir.sync_dir()?;

    dst_dir.unlink_file(&prev_entries_name);
    let _ = dst_dir.sync_dir();

    Ok(SyncReport {
        entries_copied: src_size - dst_size,
        previous_head: LedgerHead::from_tree_head(dst_state.head),
        head: LedgerHead::from_tree_head(src_state.head),
        consistency_proof: consistency,
    })
}

/// Replicates missing suffix entries from `src` into `dst` atomically after
/// verifying both ledgers and proving RFC 9162 append-only consistency from
/// `dst`'s current head to `src`'s head.
///
/// Refuses rollbacks, forks, self-sync, nested directories, and tampering
/// without mutating `dst`. Storage operations require Unix.
///
/// # Errors
///
/// Returns [`LedgerError`] if either ledger fails verification, `src` does not
/// extend `dst`, paths overlap, or locking/I/O fails.
pub fn sync_ledger(src: &Path, dst: &Path) -> Result<SyncReport, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (src, dst);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        sync_ledger_inner(src, dst, SyncFault::None)
    }
}

/// Verifies both `base` and `target` ledgers under shared locks and reports
/// their exact append-only relationship, common prefix length, differing entry
/// summaries, and RFC 9162 consistency proof when one strictly extends the other.
///
/// # Errors
///
/// Returns [`LedgerError`] if either ledger fails integrity verification or locking.
pub fn diff_ledgers(base: &Path, target: &Path) -> Result<LedgerDiffReport, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (base, target);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let base_handle = open_ledger_unlocked(base)?;
        let target_handle = open_ledger_unlocked(target)?;

        if (base_handle.dev, base_handle.ino) == (target_handle.dev, target_handle.ino) {
            drop(target_handle);
            acquire_lock(&base_handle.file, &base_handle.path, LockMode::Shared)?;
            let dir = LedgerDir {
                dir_file: base_handle.file,
                euid: base_handle.euid,
                path: base_handle.path,
            };
            let state = load_and_verify(&dir, LoadMode::Core)?;
            let head = LedgerHead::from_tree_head(state.head);
            return Ok(LedgerDiffReport {
                relation: LedgerRelation::Equal,
                base_head: head.clone(),
                target_head: head,
                common_prefix_entries: state.leaves.len(),
                first_divergent_index: None,
                ahead_entries: Vec::new(),
                behind_entries: Vec::new(),
                consistency_proof: None,
            });
        }

        let (base_dir, target_dir) = lock_two_ledgers(
            base_handle,
            LockMode::Shared,
            target_handle,
            LockMode::Shared,
        )?;
        let base_state = load_and_verify(&base_dir, LoadMode::WithSummaries)?;
        let target_state = load_and_verify(&target_dir, LoadMode::WithSummaries)?;

        let common_prefix = base_state
            .leaves
            .iter()
            .zip(target_state.leaves.iter())
            .take_while(|(a, b)| a == b)
            .count();

        let base_len = base_state.leaves.len();
        let target_len = target_state.leaves.len();
        let base_head = LedgerHead::from_tree_head(base_state.head);
        let target_head = LedgerHead::from_tree_head(target_state.head);

        if base_state.head == target_state.head {
            return Ok(LedgerDiffReport {
                relation: LedgerRelation::Equal,
                base_head,
                target_head,
                common_prefix_entries: base_len,
                first_divergent_index: None,
                ahead_entries: Vec::new(),
                behind_entries: Vec::new(),
                consistency_proof: None,
            });
        }

        if common_prefix == base_len && target_len > base_len {
            let proof = if let Some(prefix) = NonZeroU64::new(base_len as u64) {
                let p = consistency_proof(&target_state.leaves, prefix).map_err(|e| {
                    LedgerError::Proof(format!("cannot construct consistency proof: {e}"))
                })?;
                verify_consistency(base_state.head, target_state.head, &p).map_err(|e| {
                    LedgerError::Proof(format!("self-check consistency failed: {e}"))
                })?;
                Some(p.nodes().iter().map(digest_hex).collect())
            } else {
                None
            };
            return Ok(LedgerDiffReport {
                relation: LedgerRelation::TargetExtendsBase,
                base_head,
                target_head,
                common_prefix_entries: common_prefix,
                first_divergent_index: None,
                ahead_entries: target_state.summaries[common_prefix..].to_vec(),
                behind_entries: Vec::new(),
                consistency_proof: proof,
            });
        }

        if common_prefix == target_len && base_len > target_len {
            let proof = if let Some(prefix) = NonZeroU64::new(target_len as u64) {
                let p = consistency_proof(&base_state.leaves, prefix).map_err(|e| {
                    LedgerError::Proof(format!("cannot construct consistency proof: {e}"))
                })?;
                verify_consistency(target_state.head, base_state.head, &p).map_err(|e| {
                    LedgerError::Proof(format!("self-check consistency failed: {e}"))
                })?;
                Some(p.nodes().iter().map(digest_hex).collect())
            } else {
                None
            };
            return Ok(LedgerDiffReport {
                relation: LedgerRelation::BaseExtendsTarget,
                base_head,
                target_head,
                common_prefix_entries: common_prefix,
                first_divergent_index: None,
                ahead_entries: Vec::new(),
                behind_entries: base_state.summaries[common_prefix..].to_vec(),
                consistency_proof: proof,
            });
        }

        Ok(LedgerDiffReport {
            relation: LedgerRelation::Diverged,
            base_head,
            target_head,
            common_prefix_entries: common_prefix,
            first_divergent_index: Some(common_prefix as u64),
            ahead_entries: target_state.summaries[common_prefix..].to_vec(),
            behind_entries: base_state.summaries[common_prefix..].to_vec(),
            consistency_proof: None,
        })
    }
}

/// Generates a standalone RFC 9162 inclusion proof bundle for leaf `index`.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails verification or `index` is out
/// of range.
pub fn prove_inclusion(dir: &Path, index: u64) -> Result<InclusionBundle, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, index);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::Core)?;
        let leaf_index = LeafIndex::new(index);
        let proof = inclusion_proof(&state.leaves, leaf_index)
            .map_err(|e| LedgerError::Proof(format!("cannot build inclusion proof: {e}")))?;
        let idx = usize::try_from(index)
            .map_err(|_| LedgerError::Proof(format!("leaf index {index} out of range")))?;
        let leaf = *state
            .leaves
            .get(idx)
            .ok_or_else(|| LedgerError::Proof(format!("leaf index {index} out of range")))?;
        verify_inclusion(leaf, leaf_index, state.head, &proof)
            .map_err(|e| LedgerError::Proof(format!("self-check inclusion failed: {e}")))?;
        Ok(InclusionBundle {
            schema: INCLUSION_PROOF_SCHEMA.to_owned(),
            index,
            leaf_hash: digest_hex(&leaf.digest()),
            head: LedgerHead::from_tree_head(state.head),
            proof: proof.nodes().iter().map(digest_hex).collect(),
        })
    }
}

/// Generates a standalone RFC 9162 consistency proof bundle from `from_size`
/// (`1 <= from_size < current_size`) to the current ledger head.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails verification or `from_size` is
/// zero or not strictly less than the current ledger size.
pub fn prove_consistency(dir: &Path, from_size: u64) -> Result<ConsistencyBundle, LedgerError> {
    #[cfg(not(unix))]
    {
        let _ = (dir, from_size);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let prefix = NonZeroU64::new(from_size).ok_or_else(|| {
            LedgerError::InvalidInput(
                "from_size must be at least 1 for a consistency proof".to_owned(),
            )
        })?;
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::Core)?;
        let proof = consistency_proof(&state.leaves, prefix)
            .map_err(|e| LedgerError::Proof(format!("cannot build consistency proof: {e}")))?;
        let prefix_len = usize::try_from(from_size)
            .map_err(|_| LedgerError::Proof(format!("from_size {from_size} out of range")))?;
        let prefix_leaves = state
            .leaves
            .get(..prefix_len)
            .ok_or_else(|| LedgerError::Proof(format!("from_size {from_size} out of range")))?;
        let from_head = tree_head(prefix_leaves);
        verify_consistency(from_head, state.head, &proof)
            .map_err(|e| LedgerError::Proof(format!("self-check consistency failed: {e}")))?;
        Ok(ConsistencyBundle {
            schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
            from: LedgerHead::from_tree_head(from_head),
            to: LedgerHead::from_tree_head(state.head),
            proof: proof.nodes().iter().map(digest_hex).collect(),
        })
    }
}

/// Parses and validates an [`InclusionBundle`] from raw JSON bytes, rejecting
/// duplicate keys, floats, positional arrays, oversized inputs, and unknown fields.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any parse or schema violation.
pub fn parse_inclusion_bundle(bytes: &[u8]) -> Result<InclusionBundle, LedgerError> {
    if bytes.len() as u64 > MAX_PROOF_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "inclusion proof bundle exceeds maximum size of {MAX_PROOF_BUNDLE_BYTES} bytes"
        )));
    }
    let canonical = canonicalize_json_bytes(bytes)?;
    let root = parse_root_object(&canonical, "inclusion proof bundle")?;
    require_object_field(&root, "head", "inclusion proof bundle")?;
    let bundle: InclusionBundle = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid inclusion proof bundle: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if bundle.schema != INCLUSION_PROOF_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported inclusion proof schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    Ok(bundle)
}

/// Parses and validates a [`ConsistencyBundle`] from raw JSON bytes, rejecting
/// duplicate keys, floats, positional arrays, oversized inputs, and unknown fields.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any parse or schema violation.
pub fn parse_consistency_bundle(bytes: &[u8]) -> Result<ConsistencyBundle, LedgerError> {
    if bytes.len() as u64 > MAX_PROOF_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "consistency proof bundle exceeds maximum size of {MAX_PROOF_BUNDLE_BYTES} bytes"
        )));
    }
    let canonical = canonicalize_json_bytes(bytes)?;
    let root = parse_root_object(&canonical, "consistency proof bundle")?;
    require_object_field(&root, "from", "consistency proof bundle")?;
    require_object_field(&root, "to", "consistency proof bundle")?;
    let bundle: ConsistencyBundle = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid consistency proof bundle: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if bundle.schema != CONSISTENCY_PROOF_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported consistency proof schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    Ok(bundle)
}

fn verify_inclusion_bundle_with_disposition(
    entry_bytes: &[u8],
    bundle: &InclusionBundle,
    expected_head: Option<&LedgerHead>,
) -> Result<(VerifiedInclusion, ReceiptDisposition), LedgerError> {
    if bundle.schema != INCLUSION_PROOF_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported inclusion proof schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    let (canonical, receipt, _) = admit_committed_receipt(entry_bytes)?;
    let run_id = receipt.run_id;
    let result = receipt.result;
    let computed_leaf = leaf_hash(canonical.as_bytes());
    let declared_digest = Sha256Digest::from_lower_hex(&bundle.leaf_hash)
        .map_err(|e| LedgerError::InvalidInput(format!("invalid leaf_hash: {e}")))?;
    let declared_leaf = LeafHash::from_digest(declared_digest);
    if computed_leaf != declared_leaf {
        return Err(LedgerError::Proof(format!(
            "receipt leaf hash mismatch: computed {:x}, bundle declared {:x}",
            computed_leaf.digest(),
            declared_leaf.digest()
        )));
    }
    let head = bundle.head.to_tree_head()?;
    if let Some(expected) = expected_head {
        let pinned = expected.to_tree_head()?;
        if head != pinned {
            return Err(LedgerError::Proof(format!(
                "bundle head (size={}, root={:x}) does not match expected head (size={}, root={:x})",
                head.size().get(),
                head.root(),
                pinned.size().get(),
                pinned.root()
            )));
        }
    }
    let nodes: Vec<Sha256Digest> = bundle
        .proof
        .iter()
        .enumerate()
        .map(|(i, hex)| {
            Sha256Digest::from_lower_hex(hex)
                .map_err(|e| LedgerError::InvalidInput(format!("invalid proof[{i}]: {e}")))
        })
        .collect::<Result<_, _>>()?;
    let proof = InclusionProof::try_from(nodes)
        .map_err(|e| LedgerError::Proof(format!("malformed inclusion proof: {e}")))?;
    verify_inclusion(computed_leaf, LeafIndex::new(bundle.index), head, &proof)
        .map_err(|e| LedgerError::Proof(format!("RFC 9162 inclusion verification failed: {e}")))?;
    Ok((
        VerifiedInclusion {
            index: bundle.index,
            run_id,
            leaf_hash: digest_hex(&computed_leaf.digest()),
            head: LedgerHead::from_tree_head(head),
        },
        result,
    ))
}

/// Verifies an [`InclusionBundle`] offline against raw receipt bytes and an
/// optional independently pinned `expected_head`.
///
/// When `expected_head` is `None`, verification proves internal consistency
/// against the bundle-supplied head only.
///
/// # Errors
///
/// Returns [`LedgerError`] if the receipt is invalid, the leaf hash disagrees,
/// the head mismatches `expected_head`, or RFC 9162 inclusion verification fails.
pub fn verify_inclusion_bundle(
    entry_bytes: &[u8],
    bundle: &InclusionBundle,
    expected_head: Option<&LedgerHead>,
) -> Result<VerifiedInclusion, LedgerError> {
    verify_inclusion_bundle_with_disposition(entry_bytes, bundle, expected_head)
        .map(|(verified, _)| verified)
}

fn parse_and_verify_consistency(
    bundle: &ConsistencyBundle,
    expected_from: Option<&LedgerHead>,
    expected_to: Option<&LedgerHead>,
) -> Result<(TreeHead, TreeHead, ConsistencyProof), LedgerError> {
    if bundle.schema != CONSISTENCY_PROOF_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported consistency proof schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    let from = bundle.from.to_tree_head()?;
    let to = bundle.to.to_tree_head()?;
    if let Some(expected) = expected_from {
        let pinned = expected.to_tree_head()?;
        if from != pinned {
            return Err(LedgerError::Proof(format!(
                "bundle from-head (size={}, root={:x}) does not match expected (size={}, root={:x})",
                from.size().get(),
                from.root(),
                pinned.size().get(),
                pinned.root()
            )));
        }
    }
    if let Some(expected) = expected_to {
        let pinned = expected.to_tree_head()?;
        if to != pinned {
            return Err(LedgerError::Proof(format!(
                "bundle to-head (size={}, root={:x}) does not match expected (size={}, root={:x})",
                to.size().get(),
                to.root(),
                pinned.size().get(),
                pinned.root()
            )));
        }
    }
    let nodes: Vec<Sha256Digest> = bundle
        .proof
        .iter()
        .enumerate()
        .map(|(i, hex)| {
            Sha256Digest::from_lower_hex(hex)
                .map_err(|e| LedgerError::InvalidInput(format!("invalid proof[{i}]: {e}")))
        })
        .collect::<Result<_, _>>()?;
    let proof = ConsistencyProof::try_from(nodes)
        .map_err(|e| LedgerError::Proof(format!("malformed consistency proof: {e}")))?;
    verify_consistency(from, to, &proof).map_err(|e| {
        LedgerError::Proof(format!("RFC 9162 consistency verification failed: {e}"))
    })?;
    Ok((from, to, proof))
}

fn consistency_bundle_from_proof(
    from: TreeHead,
    to: TreeHead,
    proof: &ConsistencyProof,
) -> ConsistencyBundle {
    ConsistencyBundle {
        schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
        from: LedgerHead::from_tree_head(from),
        to: LedgerHead::from_tree_head(to),
        proof: proof.nodes().iter().map(digest_hex).collect(),
    }
}

/// Verifies a [`ConsistencyBundle`] offline against optional independently
/// pinned `expected_from` and `expected_to` checkpoints.
///
/// When checkpoints are omitted, verification proves internal consistency
/// between the bundle-supplied `from` and `to` heads only.
///
/// # Errors
///
/// Returns [`LedgerError`] if the bundle schema or heads are invalid, fail to
/// match pinned checkpoints, or fail RFC 9162 consistency verification.
pub fn verify_consistency_bundle(
    bundle: &ConsistencyBundle,
    expected_from: Option<&LedgerHead>,
    expected_to: Option<&LedgerHead>,
) -> Result<(), LedgerError> {
    parse_and_verify_consistency(bundle, expected_from, expected_to).map(|_| ())
}

/// Verifies two contiguous [`ConsistencyBundle`]s (`first.to == second.from`)
/// offline and splices them into a single minimal RFC 9162 consistency proof
/// bundle from `first.from` to `second.to`.
///
/// Splicing succeeds when `first.to.size` is an exact power of two (`2^k`),
/// matching `Merci.Ledger.Merkle.consistency_splice_pow2` and
/// `titania::tree::try_splice`. Both input bundles are verified before
/// splicing, and the resulting spliced proof is re-verified before returning.
///
/// # Errors
///
/// Returns [`LedgerError`] if either bundle is malformed or fails RFC 9162
/// verification, if `first.to != second.from`, if an endpoint mismatches its
/// pinned checkpoint, or if `first.to.size` is not a power of two.
pub fn splice_consistency_bundles(
    first: &ConsistencyBundle,
    second: &ConsistencyBundle,
    expected_from: Option<&LedgerHead>,
    expected_to: Option<&LedgerHead>,
) -> Result<ConsistencyBundle, LedgerError> {
    let (from1, to1, proof1) = parse_and_verify_consistency(first, expected_from, None)?;
    let (from2, to2, proof2) = parse_and_verify_consistency(second, None, expected_to)?;
    if to1 != from2 {
        return Err(LedgerError::Proof(format!(
            "consistency splice midpoint mismatch: first.to (size={}, root={:x}) != second.from (size={}, root={:x})",
            to1.size().get(),
            to1.root(),
            from2.size().get(),
            from2.root()
        )));
    }
    let ext1 = VerifiedExtension::try_new(from1, to1, &proof1).map_err(|e| {
        LedgerError::Proof(format!("first consistency proof failed verification: {e}"))
    })?;
    let ext2 = VerifiedExtension::try_new(from2, to2, &proof2).map_err(|e| {
        LedgerError::Proof(format!("second consistency proof failed verification: {e}"))
    })?;
    let spliced = try_splice(ext1, ext2).map_err(|e| {
        LedgerError::Proof(format!(
            "cannot splice consistency proofs at intermediate size {}: {e}",
            to1.size().get()
        ))
    })?;
    verify_consistency(from1, to2, &spliced).map_err(|e| {
        LedgerError::Proof(format!(
            "spliced RFC 9162 consistency proof failed verification: {e}"
        ))
    })?;
    Ok(consistency_bundle_from_proof(from1, to2, &spliced))
}

fn tag_hop_error(hop: usize, err: LedgerError) -> LedgerError {
    match err {
        LedgerError::InvalidInput(msg) => LedgerError::InvalidInput(format!("hop {hop}: {msg}")),
        LedgerError::Proof(msg) => LedgerError::Proof(format!("hop {hop}: {msg}")),
        other => other,
    }
}

/// Verifies a contiguous multi-hop chain of [`ConsistencyBundle`]s offline
/// (`H_0 -> H_1 -> ... -> H_k`), proving by transitivity that `H_k` extends
/// `H_0` even when intermediate sizes are not powers of two.
///
/// When every intermediate checkpoint size is a power of two (or when
/// `bundles.len() == 1`), [`VerifiedConsistencyChain::spliced`] contains the
/// collapsed minimal RFC 9162 consistency bundle from `H_0` to `H_k`.
///
/// # Errors
///
/// Returns [`LedgerError`] if `bundles` is empty or exceeds
/// [`MAX_CONSISTENCY_CHAIN_HOPS`], if any hop fails validation or RFC 9162
/// verification, if adjacent hops disagree (`hop[i].to != hop[i + 1].from`),
/// or if `expected_from` / `expected_to` disagree with the chain endpoints.
pub fn verify_consistency_chain(
    bundles: &[ConsistencyBundle],
    expected_from: Option<&LedgerHead>,
    expected_to: Option<&LedgerHead>,
) -> Result<VerifiedConsistencyChain, LedgerError> {
    if bundles.is_empty() {
        return Err(LedgerError::InvalidInput(
            "consistency chain must contain at least one proof bundle".into(),
        ));
    }
    if bundles.len() > MAX_CONSISTENCY_CHAIN_HOPS {
        return Err(LedgerError::InvalidInput(format!(
            "consistency chain of {} hops exceeds maximum of {MAX_CONSISTENCY_CHAIN_HOPS}",
            bundles.len()
        )));
    }
    let last_idx = bundles.len() - 1;
    let mut first_from: Option<TreeHead> = None;
    let mut prev_to: Option<TreeHead> = None;
    let mut intermediate_sizes = Vec::with_capacity(last_idx);
    let mut collapsed: Option<ConsistencyProof> = None;

    for (idx, bundle) in bundles.iter().enumerate() {
        let hop_from = if idx == 0 { expected_from } else { None };
        let hop_to = if idx == last_idx { expected_to } else { None };
        let (from, to, proof) = parse_and_verify_consistency(bundle, hop_from, hop_to)
            .map_err(|e| tag_hop_error(idx, e))?;
        match (first_from, prev_to) {
            (None, None) => {
                first_from = Some(from);
                prev_to = Some(to);
                collapsed = Some(proof);
            }
            (Some(origin), Some(expected_mid)) => {
                if expected_mid != from {
                    return Err(LedgerError::Proof(format!(
                        "consistency chain discontinuity between hop {} and hop {idx}: hop {} to-head (size={}, root={:x}) != hop {idx} from-head (size={}, root={:x})",
                        idx - 1,
                        idx - 1,
                        expected_mid.size().get(),
                        expected_mid.root(),
                        from.size().get(),
                        from.root()
                    )));
                }
                intermediate_sizes.push(from.size().get());
                prev_to = Some(to);
                if let Some(acc_proof) = collapsed.take()
                    && let Ok(acc_ext) =
                        VerifiedExtension::try_new(origin, expected_mid, &acc_proof)
                    && let Ok(cur_ext) = VerifiedExtension::try_new(from, to, &proof)
                    && let Ok(spliced_proof) = try_splice(acc_ext, cur_ext)
                {
                    verify_consistency(origin, to, &spliced_proof).map_err(|e| {
                        LedgerError::Proof(format!(
                            "spliced chain proof failed verification at hop {idx}: {e}"
                        ))
                    })?;
                    collapsed = Some(spliced_proof);
                }
            }
            _ => unreachable!("first_from and prev_to are initialized together on hop 0"),
        }
    }

    let origin = first_from.expect("non-empty chain sets first_from");
    let target = prev_to.expect("non-empty chain sets prev_to");
    let spliced = collapsed.map(|proof| consistency_bundle_from_proof(origin, target, &proof));
    Ok(VerifiedConsistencyChain {
        from: LedgerHead::from_tree_head(origin),
        to: LedgerHead::from_tree_head(target),
        hops: bundles.len(),
        intermediate_sizes,
        spliced,
    })
}

/// Exports a self-contained [`AuditBundle`] for a single committed receipt
/// under one shared ledger snapshot lock: canonical receipt JSON, its RFC 9162
/// inclusion proof against the committed head, and an optional RFC 9162
/// consistency proof from `from_ref` up to that head.
///
/// The exported bundle is self-verified via [`verify_audit_bundle`] before
/// returning.
///
/// # Errors
///
/// Returns [`LedgerError`] if the ledger fails verification, `selector` is
/// malformed or not found, `from_ref` fails extension/range validation, or
/// proof construction fails.
pub fn export_audit_bundle(
    dir: &Path,
    selector: &EntrySelector,
    from_ref: Option<&AuditCheckpointRef>,
) -> Result<AuditBundle, LedgerError> {
    if let EntrySelector::RunId(run_id) = selector {
        validate_sha256_hex(run_id, "run_id")?;
    }
    #[cfg(not(unix))]
    {
        let _ = (dir, selector, from_ref);
        Err(unsupported_storage_platform())
    }
    #[cfg(unix)]
    {
        let ledger = LedgerDir::open(dir, LockMode::Shared)?;
        let state = load_and_verify(&ledger, LoadMode::WithSummaries)?;
        let idx = match selector {
            EntrySelector::Index(i) => usize::try_from(*i)
                .ok()
                .filter(|&u| u < state.summaries.len())
                .ok_or_else(|| {
                    LedgerError::InvalidInput(format!("ledger leaf index {i} out of range"))
                })?,
            EntrySelector::RunId(id) => state
                .summaries
                .iter()
                .position(|s| s.run_id == *id)
                .ok_or_else(|| {
                    LedgerError::InvalidInput(format!("no ledger entry with run_id {id}"))
                })?,
        };
        let line = state.raw_entries[..state.raw_entries.len().saturating_sub(1)]
            .split(|&b| b == b'\n')
            .nth(idx)
            .ok_or_else(|| {
                LedgerError::Integrity(format!("missing canonical line for leaf index {idx}"))
            })?;
        let receipt_value: Value = serde_json::from_slice(line).map_err(|e| {
            LedgerError::Integrity(format!(
                "stored canonical receipt at index {idx} invalid: {e}"
            ))
        })?;
        let index_u64 = idx as u64;
        let leaf_index = LeafIndex::new(index_u64);
        let leaf = state.leaves[idx];
        let inc_proof = inclusion_proof(&state.leaves, leaf_index)
            .map_err(|e| LedgerError::Proof(format!("cannot build inclusion proof: {e}")))?;
        let inclusion = InclusionBundle {
            schema: INCLUSION_PROOF_SCHEMA.to_owned(),
            index: index_u64,
            leaf_hash: digest_hex(&leaf.digest()),
            head: LedgerHead::from_tree_head(state.head),
            proof: inc_proof.nodes().iter().map(digest_hex).collect(),
        };

        let cur_size = state.head.size().get();
        let (consistency, expected_earlier) = match from_ref {
            None => (None, None),
            Some(AuditCheckpointRef::FromSize(from_size)) => {
                let prefix = NonZeroU64::new(*from_size).ok_or_else(|| {
                    LedgerError::InvalidInput(
                        "from_size must be at least 1 for a consistency proof".to_owned(),
                    )
                })?;
                let proof = consistency_proof(&state.leaves, prefix).map_err(|e| {
                    LedgerError::Proof(format!("cannot build consistency proof: {e}"))
                })?;
                let prefix_len = usize::try_from(*from_size).map_err(|_| {
                    LedgerError::Proof(format!("from_size {from_size} out of range"))
                })?;
                let from_head = tree_head(&state.leaves[..prefix_len]);
                let con_bundle = consistency_bundle_from_proof(from_head, state.head, &proof);
                let earlier = LedgerHead::from_tree_head(from_head);
                (Some(con_bundle), Some(earlier))
            }
            Some(AuditCheckpointRef::FromCheckpoint(prev)) => {
                verify_extension(&state.leaves, state.head, prev)?;
                let prev_head = prev.to_tree_head()?;
                let prev_size = prev_head.size().get();
                if prev_size == 0 || prev_size == cur_size {
                    (None, Some(LedgerHead::from_tree_head(prev_head)))
                } else {
                    let prefix = NonZeroU64::new(prev_size).expect("checked nonzero");
                    let proof = consistency_proof(&state.leaves, prefix).map_err(|e| {
                        LedgerError::Proof(format!("cannot build consistency proof: {e}"))
                    })?;
                    let con_bundle = consistency_bundle_from_proof(prev_head, state.head, &proof);
                    (
                        Some(con_bundle),
                        Some(LedgerHead::from_tree_head(prev_head)),
                    )
                }
            }
        };

        let bundle = AuditBundle {
            schema: AUDIT_BUNDLE_SCHEMA.to_owned(),
            receipt: receipt_value,
            inclusion,
            consistency,
        };
        let expected_head = LedgerHead::from_tree_head(state.head);
        verify_audit_bundle(&bundle, Some(&expected_head), expected_earlier.as_ref())?;
        Ok(bundle)
    }
}

/// Parses and validates an [`AuditBundle`] from raw JSON bytes, rejecting
/// duplicate keys anywhere in the bundle or nested receipt, floats, positional
/// arrays, oversized inputs, null consistency fields, and unknown fields.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] on any parse or schema violation.
pub fn parse_audit_bundle(bytes: &[u8]) -> Result<AuditBundle, LedgerError> {
    if bytes.len() as u64 > MAX_AUDIT_BUNDLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "audit bundle exceeds maximum size of {MAX_AUDIT_BUNDLE_BYTES} bytes"
        )));
    }
    let canonical = canonicalize_json_bytes_with_limits(
        bytes,
        MAX_AUDIT_BUNDLE_BYTES as usize,
        JCS_AUDIT_BUNDLE_MAX_NODES,
    )?;
    let root = parse_root_object(&canonical, "audit bundle")?;
    require_object_field(&root, "receipt", "audit bundle")?;
    require_object_field(&root, "inclusion", "audit bundle")?;
    if let Some(inc) = root.get("inclusion") {
        require_object_field(inc, "head", "audit bundle inclusion")?;
    }
    if let Some(con) = root.get("consistency") {
        if !con.is_object() {
            return Err(LedgerError::InvalidInput(
                "audit bundle field `consistency` must be a JSON object when present".into(),
            ));
        }
        require_object_field(con, "from", "audit bundle consistency")?;
        require_object_field(con, "to", "audit bundle consistency")?;
    }
    let bundle: AuditBundle = serde_json::from_value(root).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "invalid audit bundle: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    if bundle.schema != AUDIT_BUNDLE_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported audit bundle schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    if bundle.inclusion.schema != INCLUSION_PROOF_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported inclusion proof schema {}",
            quote_untrusted(&bundle.inclusion.schema)
        )));
    }
    if let Some(con) = &bundle.consistency
        && con.schema != CONSISTENCY_PROOF_SCHEMA
    {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported consistency proof schema {}",
            quote_untrusted(&con.schema)
        )));
    }
    let receipt_bytes = serde_json::to_vec(&bundle.receipt).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "cannot serialize embedded receipt: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    let _ = admit_committed_receipt(&receipt_bytes)?;
    Ok(bundle)
}

/// Verifies a self-contained [`AuditBundle`] offline against optional
/// independently pinned `expected_head` and `expected_earlier` checkpoints.
///
/// Verification admits the embedded `merci.verify.receipt.v1` document, checks
/// its RFC 9162 inclusion proof against `inclusion.head` (and `expected_head`
/// when pinned), and verifies append-only consistency whenever
/// `bundle.consistency` or `expected_earlier` is supplied.
///
/// # Errors
///
/// Returns [`LedgerError`] if the bundle schema, embedded receipt, inclusion
/// proof, or consistency proof fails validation, if `consistency.to` disagrees
/// with `inclusion.head`, if an expected checkpoint disagrees or rolls back, or
/// if `expected_earlier` requires a consistency proof that the bundle omits.
pub fn verify_audit_bundle(
    bundle: &AuditBundle,
    expected_head: Option<&LedgerHead>,
    expected_earlier: Option<&LedgerHead>,
) -> Result<VerifiedAuditBundle, LedgerError> {
    if bundle.schema != AUDIT_BUNDLE_SCHEMA {
        return Err(LedgerError::InvalidInput(format!(
            "unsupported audit bundle schema {}",
            quote_untrusted(&bundle.schema)
        )));
    }
    if !bundle.receipt.is_object() {
        return Err(LedgerError::InvalidInput(
            "audit bundle field `receipt` must be a JSON object".into(),
        ));
    }
    let receipt_bytes = serde_json::to_vec(&bundle.receipt).map_err(|e| {
        LedgerError::InvalidInput(format!(
            "cannot serialize embedded receipt: {}",
            quote_untrusted(&e.to_string())
        ))
    })?;
    let (verified_inc, result) =
        verify_inclusion_bundle_with_disposition(&receipt_bytes, &bundle.inclusion, expected_head)?;

    let (earlier_head, consistency_verified) = match (&bundle.consistency, expected_earlier) {
        (Some(con), pinned_earlier) => {
            let (con_from, _, _) =
                parse_and_verify_consistency(con, pinned_earlier, Some(&verified_inc.head))?;
            (Some(LedgerHead::from_tree_head(con_from)), true)
        }
        (None, Some(pinned_earlier)) => {
            let pinned = pinned_earlier.to_tree_head()?;
            let cur = verified_inc.head.to_tree_head()?;
            let pinned_size = pinned.size().get();
            let cur_size = cur.size().get();
            if pinned == cur || pinned_size == 0 {
                (Some(LedgerHead::from_tree_head(pinned)), true)
            } else if pinned_size > cur_size {
                return Err(LedgerError::Proof(format!(
                    "audit bundle head (size={cur_size}) rolls back pinned earlier checkpoint (size={pinned_size})"
                )));
            } else if pinned_size == cur_size {
                return Err(LedgerError::Proof(format!(
                    "audit bundle head equivocates at size {cur_size}: expected root {:x}, bundle has {:x}",
                    pinned.root(),
                    cur.root()
                )));
            } else {
                return Err(LedgerError::Proof(format!(
                    "audit bundle omits consistency proof required to link pinned earlier checkpoint (size={pinned_size}) to bundle head (size={cur_size})"
                )));
            }
        }
        (None, None) => (None, false),
    };

    Ok(VerifiedAuditBundle {
        index: verified_inc.index,
        run_id: verified_inc.run_id,
        result,
        leaf_hash: verified_inc.leaf_hash,
        head: verified_inc.head,
        earlier_head,
        consistency_verified,
    })
}

mod gossip;
pub use gossip::{
    ConflictSourceKind, ConflictWitness, EquivocationConflict, GossipGap, GossipObservation,
    GossipReport, GossipVerdict, MAX_GOSSIP_CHECKPOINTS, MAX_GOSSIP_PROOFS, audit_gossip,
};

mod policy;
pub use policy::{
    AuditPolicy, HostSpec, LedgerGateOutcome, MAX_POLICY_BYTES, MAX_POLICY_LIST_LEN, POLICY_SCHEMA,
    PolicyEvaluation, PolicyViolation, RequiredStep, evaluate_and_export_ledger_policy,
    evaluate_audit_bundle_policy, evaluate_ledger_policy, evaluate_record_policy,
    parse_audit_policy, read_audit_policy_file, write_audit_bundle_file,
};

mod quorum;
pub use quorum::{
    LedgerQuorumOutcome, MAX_QUORUM_BUNDLE_BYTES, MAX_QUORUM_OBLIGATIONS, MAX_QUORUM_POLICY_BYTES,
    QUORUM_BUNDLE_SCHEMA, QUORUM_POLICY_SCHEMA, QuorumBundle, QuorumEvaluation, QuorumObligation,
    QuorumPolicy, QuorumViolation, QuorumWitnessEntry, VerifiedQuorumBundle, VerifiedQuorumWitness,
    encode_quorum_bundle_json, encode_quorum_policy_json, evaluate_and_export_ledger_quorum,
    evaluate_ledger_quorum, evaluate_quorum_bundle_policy, evaluate_snapshot_quorum,
    parse_quorum_bundle, parse_quorum_policy, read_quorum_bundle_file, read_quorum_policy_file,
    verify_quorum_bundle, write_quorum_bundle_file,
};

#[cfg(test)]
mod tests;
