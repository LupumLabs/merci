//! Offline multi-checkpoint gossip auditing and split-view equivocation detection.
//!
//! Transparency log observers exchange independently pinned [`LedgerHead`]
//! checkpoints (`GossipObservation`) and offline RFC 9162 [`ConsistencyBundle`]
//! proofs. [`audit_gossip`] cryptographically verifies every supplied proof,
//! checks all observed checkpoints and proof endpoints for same-size root
//! conflicts, orders all distinct verified sizes into one canonical timeline,
//! and reports any unlinked intervals lacking a verified RFC 9162 consistency
//! proof.
//!
//! **Provenance distinction**: supplied [`ConsistencyBundle`] proofs are
//! verified for internal RFC 9162 mathematical validity without signing keys.
//! Therefore, [`audit_gossip`] distinguishes direct split-view equivocation
//! between independently supplied checkpoint observations
//! ([`GossipVerdict::Equivocation`]) from a same-size conflict involving an
//! unauthenticated proof endpoint ([`GossipVerdict::ProofConflict`]), failing
//! closed on both while preserving exact `(kind, label, root)` attribution in
//! [`EquivocationConflict::witnesses`].
//!
//! The decision procedure and linearity invariants are formally verified in
//! `lean/Merci/Ledger/Gossip.lean`.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::{
    ConsistencyBundle, LedgerError, LedgerHead, parse_and_verify_consistency,
    validate_nonempty_token,
};

/// Maximum number of checkpoint observations accepted in one gossip audit.
pub const MAX_GOSSIP_CHECKPOINTS: usize = 64;
/// Maximum number of RFC 9162 consistency proof bundles accepted in one gossip audit.
pub const MAX_GOSSIP_PROOFS: usize = 128;

/// One labeled checkpoint observation supplied to [`audit_gossip`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GossipObservation {
    /// Human-readable source label (for example, a filename or observer name).
    pub label: String,
    /// Observed committed tree head checkpoint.
    pub head: LedgerHead,
}

/// Provenance of a checkpoint root reported inside an [`EquivocationConflict`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ConflictSourceKind {
    /// Independently supplied checkpoint observation (`GossipObservation`).
    Observation,
    /// Endpoint extracted from an unpinned consistency proof bundle.
    ProofEndpoint,
}

/// One `(kind, label, root)` witness preserving exact source-to-root attribution.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct ConflictWitness {
    /// Whether this root came from an independent observation or a proof endpoint.
    pub kind: ConflictSourceKind,
    /// Source label (observation label or `proof[i].from`/`proof[i].to`).
    pub label: String,
    /// 64-hex Merkle root reported by this source.
    pub root: String,
}

/// Same-size Merkle root disagreement detected during [`audit_gossip`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EquivocationConflict {
    /// Tree size at which conflicting Merkle roots were observed.
    pub size: u64,
    /// `true` when at least two distinct roots were reported by independently
    /// supplied [`GossipObservation`] inputs; `false` when the conflict involves
    /// only unpinned proof endpoints disagreeing with a checkpoint or another proof.
    pub between_observations: bool,
    /// Sorted distinct 64-hex Merkle roots observed at `size` (always length >= 2).
    pub roots: Vec<String>,
    /// Sorted `(kind, label, root)` witnesses preserving exact root attribution.
    pub witnesses: Vec<ConflictWitness>,
}

/// Adjacent timeline interval `(from, to)` lacking a verified RFC 9162 consistency proof.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GossipGap {
    /// Earlier checkpoint head in the sorted timeline.
    pub from: LedgerHead,
    /// Next checkpoint head in the sorted timeline.
    pub to: LedgerHead,
}

/// High-level classification returned by [`audit_gossip`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GossipVerdict {
    /// Zero conflicts and every adjacent timeline interval is linked by a
    /// verified RFC 9162 consistency proof (or trivial empty-genesis prefix).
    Consistent,
    /// Zero conflicts and all supplied proofs verified cleanly, but one or
    /// more adjacent timeline intervals lack a consistency proof.
    Incomplete,
    /// Two or more distinct Merkle roots were observed at the same tree size
    /// across independently supplied [`GossipObservation`] inputs.
    Equivocation,
    /// No two independent checkpoint observations conflicted directly, but an
    /// unpinned consistency proof endpoint disagreed with an observed checkpoint
    /// or another proof at the same tree size (for example, a valid proof from
    /// an unrelated ledger).
    ProofConflict,
}

/// Deterministic structured result of [`audit_gossip`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GossipReport {
    /// Overall gossip audit verdict.
    pub verdict: GossipVerdict,
    /// Total number of checkpoint observations inspected.
    pub checkpoints_checked: usize,
    /// Total number of RFC 9162 consistency proof bundles cryptographically verified.
    pub proofs_verified: usize,
    /// Canonical strictly-ascending timeline of unique `(size, root)` heads
    /// across all observations and verified proof endpoints (empty on conflict).
    pub timeline: Vec<LedgerHead>,
    /// Same-size root conflicts detected (non-empty iff `verdict` is
    /// [`GossipVerdict::Equivocation`] or [`GossipVerdict::ProofConflict`]).
    pub conflicts: Vec<EquivocationConflict>,
    /// Adjacent timeline intervals lacking a verified consistency proof
    /// (non-empty iff `verdict == GossipVerdict::Incomplete`).
    pub gaps: Vec<GossipGap>,
}

/// Audits a set of independently observed checkpoints and offline RFC 9162
/// consistency proof bundles for split-view equivocation, proof-endpoint
/// conflicts, and append-only linearizability.
///
/// Every supplied consistency bundle is cryptographically verified first via
/// [`super::verify_consistency_bundle`]; a malformed or forged proof fails with
/// [`LedgerError::Proof`] or [`LedgerError::InvalidInput`] rather than being
/// ignored.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `observations` is empty, exceeds
/// [`MAX_GOSSIP_CHECKPOINTS`], `proofs` exceeds [`MAX_GOSSIP_PROOFS`], or any
/// observation label/head or proof schema is invalid. Returns
/// [`LedgerError::Proof`] if any supplied consistency proof fails RFC 9162
/// verification.
pub fn audit_gossip(
    observations: &[GossipObservation],
    proofs: &[ConsistencyBundle],
) -> Result<GossipReport, LedgerError> {
    if observations.is_empty() {
        return Err(LedgerError::InvalidInput(
            "gossip audit requires at least one checkpoint observation".to_owned(),
        ));
    }
    if observations.len() > MAX_GOSSIP_CHECKPOINTS {
        return Err(LedgerError::InvalidInput(format!(
            "gossip audit accepts at most {MAX_GOSSIP_CHECKPOINTS} checkpoints, got {}",
            observations.len()
        )));
    }
    if proofs.len() > MAX_GOSSIP_PROOFS {
        return Err(LedgerError::InvalidInput(format!(
            "gossip audit accepts at most {MAX_GOSSIP_PROOFS} consistency proofs, got {}",
            proofs.len()
        )));
    }

    // size -> (all distinct roots, observation-only distinct roots, witnesses)
    #[derive(Default)]
    struct SizeBucket {
        all_roots: BTreeSet<String>,
        obs_roots: BTreeSet<String>,
        witnesses: BTreeSet<ConflictWitness>,
    }

    let mut by_size: BTreeMap<u64, SizeBucket> = BTreeMap::new();
    for (idx, obs) in observations.iter().enumerate() {
        validate_nonempty_token(&obs.label, &format!("observations[{idx}].label"))?;
        let head = obs.head.to_tree_head()?;
        let canonical_head = LedgerHead::from_tree_head(head);
        let bucket = by_size.entry(canonical_head.size).or_default();
        bucket.all_roots.insert(canonical_head.root.clone());
        bucket.obs_roots.insert(canonical_head.root.clone());
        bucket.witnesses.insert(ConflictWitness {
            kind: ConflictSourceKind::Observation,
            label: obs.label.clone(),
            root: canonical_head.root,
        });
    }

    // Verify every supplied RFC 9162 consistency proof and record both its
    // endpoints (tagged as `ProofEndpoint` so provenance stays explicit) and
    // directed edges.
    let mut direct_edges: BTreeSet<(u64, u64)> = BTreeSet::new();
    for (idx, proof) in proofs.iter().enumerate() {
        let (from_head, to_head, _) =
            parse_and_verify_consistency(proof, None, None).map_err(|e| match e {
                LedgerError::Proof(msg) => {
                    LedgerError::Proof(format!("consistency proof #{idx} invalid: {msg}"))
                }
                LedgerError::InvalidInput(msg) => {
                    LedgerError::InvalidInput(format!("consistency proof #{idx} invalid: {msg}"))
                }
                other => other,
            })?;
        let from = LedgerHead::from_tree_head(from_head);
        let to = LedgerHead::from_tree_head(to_head);
        let from_bucket = by_size.entry(from.size).or_default();
        from_bucket.all_roots.insert(from.root.clone());
        from_bucket.witnesses.insert(ConflictWitness {
            kind: ConflictSourceKind::ProofEndpoint,
            label: format!("proof[{idx}].from"),
            root: from.root,
        });

        let to_bucket = by_size.entry(to.size).or_default();
        to_bucket.all_roots.insert(to.root.clone());
        to_bucket.witnesses.insert(ConflictWitness {
            kind: ConflictSourceKind::ProofEndpoint,
            label: format!("proof[{idx}].to"),
            root: to.root,
        });

        direct_edges.insert((from.size, to.size));
    }

    let mut conflicts = Vec::new();
    let mut has_direct_equivocation = false;
    for (size, bucket) in &by_size {
        if bucket.all_roots.len() > 1 {
            let between_observations = bucket.obs_roots.len() > 1;
            if between_observations {
                has_direct_equivocation = true;
            }
            conflicts.push(EquivocationConflict {
                size: *size,
                between_observations,
                roots: bucket.all_roots.iter().cloned().collect(),
                witnesses: bucket.witnesses.iter().cloned().collect(),
            });
        }
    }
    if !conflicts.is_empty() {
        let verdict = if has_direct_equivocation {
            GossipVerdict::Equivocation
        } else {
            GossipVerdict::ProofConflict
        };
        return Ok(GossipReport {
            verdict,
            checkpoints_checked: observations.len(),
            proofs_verified: proofs.len(),
            timeline: Vec::new(),
            conflicts,
            gaps: Vec::new(),
        });
    }

    // Every observed size has a unique Merkle root. Build the strictly
    // ascending timeline and verify that every adjacent pair is linked by a
    // direct verified RFC 9162 proof (or trivial empty-genesis prefix `size == 0`).
    let timeline: Vec<LedgerHead> = by_size
        .into_iter()
        .map(|(size, bucket)| LedgerHead {
            size,
            root: bucket
                .all_roots
                .into_iter()
                .next()
                .expect("checked non-empty"),
        })
        .collect();

    let mut gaps = Vec::new();
    for pair in timeline.windows(2) {
        let from = &pair[0];
        let to = &pair[1];
        if from.size == 0 || direct_edges.contains(&(from.size, to.size)) {
            continue;
        }
        gaps.push(GossipGap {
            from: from.clone(),
            to: to.clone(),
        });
    }

    let verdict = if gaps.is_empty() {
        GossipVerdict::Consistent
    } else {
        GossipVerdict::Incomplete
    };

    Ok(GossipReport {
        verdict,
        checkpoints_checked: observations.len(),
        proofs_verified: proofs.len(),
        timeline,
        conflicts,
        gaps,
    })
}
