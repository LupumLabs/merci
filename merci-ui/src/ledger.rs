//! Pure static HTML + JSON + audit-bundle renderer for a verified
//! [`merci::ledger::LedgerSnapshot`].
//!
//! Every untrusted string from the ledger snapshot or page title passes through
//! [`crate::escape`]. The output uses the same collapsible `<details>` layout,
//! tallies, and `merci.js` search/filter hooks as project assurance pages, plus
//! per-entry `merci.ledger.audit_bundle.v1` JSON artifacts
//! (`receipt-N.bundle.json`) and data hooks for client-side WebCrypto SHA-256
//! RFC 9162 verification.

use merci::ledger::{
    AuditPolicy, ConsistencyBundle, LedgerError, LedgerHead, LedgerSnapshot, PolicyViolation,
    QuorumPolicy, ReceiptDisposition, VerifiedQuorumWitness, VerifiedReceiptRecord,
    VerifiedStepRecord, encode_checkpoint_json, encode_consistency_bundle_json,
    encode_quorum_bundle_json, encode_quorum_policy_json, evaluate_record_policy,
    evaluate_snapshot_quorum,
};
use merci::verify::StepOutcome;
use serde::Serialize;
use wills::{RelPath, Sha256};

use crate::{
    Mark, SCRIPT, STYLE, Tally, code, escape, facts, frame_with_main_attrs, group, head, open_row,
    path, plain_row, plural, tallies,
};

/// Schema version of the rendered `ledger.json` status document.
pub const LEDGER_VIEW_SCHEMA: u32 = 1;
/// Maximum encoded byte size of a rendered `ledger.json` status document (256 MiB),
/// matching `MERCI_MAX_LEDGER_JSON_BYTES` in `merci.js` and guaranteeing headroom
/// for any admissible 64 MiB / 65,536-entry ledger plus RFC 9162 inclusion proofs.
pub const MAX_LEDGER_VIEW_BYTES: usize = 256 * 1024 * 1024;
/// Maximum byte length of a rendered ledger page title (4 KiB).
pub const MAX_LEDGER_TITLE_BYTES: usize = 4096;

#[derive(Serialize)]
struct LedgerViewCounts {
    total: usize,
    passed: usize,
    incomplete: usize,
    failed: usize,
}

#[derive(Serialize)]
struct LedgerPolicySummary {
    matched: usize,
    rejected: usize,
    admitted_indices: Vec<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    latest_admitted_index: Option<u64>,
}

#[derive(Clone, Serialize)]
struct LedgerQuorumSummary {
    admitted: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    candidate_tree: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    witnesses: Option<Vec<VerifiedQuorumWitness>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bundle_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
}

#[derive(Serialize)]
struct LedgerViewDocument<'a> {
    schema: u32,
    title: &'a str,
    head: &'a LedgerHead,
    consistency_verified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    earlier_head: Option<&'a LedgerHead>,
    #[serde(skip_serializing_if = "Option::is_none")]
    consistency: Option<&'a ConsistencyBundle>,
    #[serde(skip_serializing_if = "Option::is_none")]
    policy: Option<&'a AuditPolicy>,
    #[serde(skip_serializing_if = "Option::is_none")]
    policy_summary: Option<LedgerPolicySummary>,
    #[serde(skip_serializing_if = "Option::is_none")]
    quorum_policy: Option<&'a QuorumPolicy>,
    #[serde(skip_serializing_if = "Option::is_none")]
    quorum_summary: Option<LedgerQuorumSummary>,
    counts: LedgerViewCounts,
    entries: &'a [VerifiedReceiptRecord],
}

const fn disposition_mark(result: ReceiptDisposition) -> Mark {
    match result {
        ReceiptDisposition::Passed => Mark::Holds,
        ReceiptDisposition::Incomplete => Mark::Partial,
        ReceiptDisposition::Failed => Mark::Fails,
    }
}

const fn step_mark(outcome: StepOutcome) -> Mark {
    match outcome {
        StepOutcome::Executed => Mark::Holds,
        StepOutcome::Skipped => Mark::Partial,
        StepOutcome::Blocked => Mark::Gap,
        StepOutcome::Failed => Mark::Fails,
    }
}

const fn step_label(outcome: StepOutcome) -> &'static str {
    match outcome {
        StepOutcome::Executed => "executed",
        StepOutcome::Failed => "failed",
        StepOutcome::Skipped => "skipped",
        StepOutcome::Blocked => "blocked",
    }
}

fn short_hex(value: &str) -> &str {
    let end = value
        .char_indices()
        .nth(12)
        .map_or(value.len(), |(idx, _)| idx);
    &value[..end]
}

fn hex_chip(label: &str, value: &str) -> String {
    let escaped = escape(value);
    let short = escape(short_hex(value));
    format!(
        "<code class=\"hash\" data-full=\"{escaped}\" title=\"{label} {escaped}\">{short}</code>",
        label = escape(label),
    )
}

fn render_step_line(step: &VerifiedStepRecord) -> String {
    format!(
        "<span class=\"line\">{mark}<code>{suite}</code> <code>{check}</code> <span class=\"state\">{outcome}</span></span>",
        mark = step_mark(step.outcome).html(),
        suite = escape(&step.suite),
        check = escape(&step.check),
        outcome = step_label(step.outcome),
    )
}

fn render_entry_row(
    entry: &VerifiedReceiptRecord,
    policy_violations: Option<&[PolicyViolation]>,
) -> String {
    let mut tokens = vec![entry.result.as_str()];
    if entry.skip_lean {
        tokens.push("skip-lean");
    }
    if entry.skip_cache_get {
        tokens.push("skip-cache-get");
    }
    if let Some(violations) = policy_violations {
        tokens.push(if violations.is_empty() {
            "policy-admitted"
        } else {
            "policy-rejected"
        });
    }
    let flags_summary = match (entry.skip_lean, entry.skip_cache_get) {
        (false, false) => String::new(),
        (true, false) => " (skip_lean)".to_owned(),
        (false, true) => " (skip_cache_get)".to_owned(),
        (true, true) => " (skip_lean, skip_cache_get)".to_owned(),
    };
    let flags_fact = match (entry.skip_lean, entry.skip_cache_get) {
        (false, false) => "<span class=\"none\">none</span>".to_owned(),
        (true, false) => code("skip_lean"),
        (false, true) => code("skip_cache_get"),
        (true, true) => format!("{} {}", code("skip_lean"), code("skip_cache_get")),
    };
    let summary_cells = format!(
        "{mark}<span class=\"id\">#{index} {run}</span>{tree}<span>{steps} on {os}/{arch}{flags}</span><span class=\"state\">{result} <span class=\"verify-badge\" data-verify-entry=\"{index}\"></span></span>",
        mark = disposition_mark(entry.result).html(),
        index = entry.index,
        run = hex_chip("run_id", &entry.run_id),
        tree = hex_chip("candidate_tree", &entry.candidate_tree),
        steps = plural(entry.steps.len(), "step", "steps"),
        os = escape(&entry.host_os),
        arch = escape(&entry.host_arch),
        flags = escape(&flags_summary),
        result = entry.result.as_str(),
    );
    let steps_html: String = entry.steps.iter().map(render_step_line).collect();
    let capture_cell = if entry.capture_manifest_sha256 == "unused" {
        "<span class=\"none\">unused</span>".to_owned()
    } else {
        code(&entry.capture_manifest_sha256)
    };
    let bundle_rel = format!("receipt-{}.bundle.json", entry.index);
    let proof_cell = format!(
        "{} (<a href=\"{bundle}\">{bundle}</a>)",
        plural(
            entry.inclusion_proof.len(),
            "sibling hash",
            "sibling hashes"
        ),
        bundle = escape(&bundle_rel),
    );
    let mut fact_rows = vec![
        ("run id", code(&entry.run_id)),
        ("leaf hash", code(&entry.leaf_hash)),
        ("inclusion proof", proof_cell),
        ("base head", code(&entry.base_head)),
        ("candidate tree", code(&entry.candidate_tree)),
        ("producer sha256", code(&entry.producer_sha256)),
        ("manifest sha256", code(&entry.manifest_sha256)),
        ("capture manifest", capture_cell),
        (
            "host",
            format!("{}/{}", code(&entry.host_os), code(&entry.host_arch)),
        ),
        ("skip flags", flags_fact),
    ];
    if let Some(violations) = policy_violations {
        let policy_cell = if violations.is_empty() {
            format!("<span class=\"chip\">{}admitted</span>", Mark::Holds.html())
        } else {
            let mut items: Vec<String> = violations
                .iter()
                .take(5)
                .map(|v| format!("<span class=\"line\">{}</span>", escape(&v.to_string())))
                .collect();
            let extra = violations.len().saturating_sub(5);
            if extra > 0 {
                items.push(format!("<span class=\"line\">+{extra} more</span>"));
            }
            format!(
                "<span class=\"chip\">{}rejected ({})</span><span class=\"list\">{}</span>",
                Mark::Fails.html(),
                violations.len(),
                items.join("")
            )
        };
        fact_rows.push(("release policy", policy_cell));
    }
    fact_rows.push(("steps", format!("<span class=\"list\">{steps_html}</span>")));
    let body = facts(&fact_rows);
    open_row(
        &format!("receipt-{}", entry.index),
        &tokens.join(" "),
        "c-evidence",
        &summary_cells,
        &body,
    )
}

fn render_policy_group(policy: &AuditPolicy, summary: &LedgerPolicySummary) -> String {
    let verdict_cell = if let Some(latest) = summary.latest_admitted_index {
        format!(
            "<span class=\"chip\">{}admitted ({} matching, latest #{})</span> <a class=\"json\" href=\"policy.json\">policy.json</a>",
            Mark::Holds.html(),
            summary.matched,
            latest
        )
    } else {
        format!(
            "<span class=\"chip\">{}blocked (0 matching)</span> <a class=\"json\" href=\"policy.json\">policy.json</a>",
            Mark::Fails.html()
        )
    };
    let bool_cell = |v: bool| code(if v { "true" } else { "false" });
    let opt_cell = |v: Option<&str>| match v {
        Some(val) => code(val),
        None => "<span class=\"none\">any</span>".to_owned(),
    };
    let producers_cell = if policy.allowed_producers.is_empty() {
        "<span class=\"none\">any</span>".to_owned()
    } else {
        policy
            .allowed_producers
            .iter()
            .map(|p| hex_chip("producer_sha256", p))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let hosts_cell = if policy.allowed_hosts.is_empty() {
        "<span class=\"none\">any</span>".to_owned()
    } else {
        policy
            .allowed_hosts
            .iter()
            .map(|h| code(&format!("{}/{}", h.os, h.arch)))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let steps_cell = if policy.required_steps.is_empty() {
        "<span class=\"none\">none</span>".to_owned()
    } else {
        policy
            .required_steps
            .iter()
            .map(|s| format!("{} {}", code(&s.suite), code(&s.check)))
            .collect::<Vec<_>>()
            .join("<br>")
    };

    let rows_spec = [
        ("gate verdict", verdict_cell),
        ("require passed", bool_cell(policy.require_passed)),
        ("require consistency", bool_cell(policy.require_consistency)),
        (
            "forbid duplicate steps",
            bool_cell(policy.forbid_duplicate_steps),
        ),
        ("candidate tree", opt_cell(policy.candidate_tree.as_deref())),
        ("base head", opt_cell(policy.base_head.as_deref())),
        (
            "manifest sha256",
            opt_cell(policy.manifest_sha256.as_deref()),
        ),
        (
            "capture manifest",
            opt_cell(policy.capture_manifest_sha256.as_deref()),
        ),
        ("allowed producers", producers_cell),
        ("allowed hosts", hosts_cell),
        ("required steps", steps_cell),
    ];
    let mut rows = String::new();
    for (label, value) in &rows_spec {
        let cells = format!("<span class=\"id\">{label}</span><span>{value}</span>");
        rows.push_str(&plain_row(None, "", "c-conf", &cells));
    }
    group(
        "policy",
        "Release Policy",
        true,
        rows_spec.len(),
        &head("c-conf", &["rule", "requirement"]),
        &rows,
    )
}

fn render_quorum_group(policy: &QuorumPolicy, summary: &LedgerQuorumSummary) -> String {
    let verdict_cell = if summary.admitted {
        let tree_chip = summary
            .candidate_tree
            .as_deref()
            .map(|t| format!(" tree {}", hex_chip("candidate_tree", t)))
            .unwrap_or_default();
        let count = summary.witnesses.as_ref().map_or(0, Vec::len);
        format!(
            "<span class=\"chip\">{}admitted ({}{}){tree_chip}</span> \
             <a class=\"json\" href=\"quorum-policy.json\">quorum-policy.json</a> \
             <a class=\"json\" href=\"quorum.bundle.json\">quorum.bundle.json</a>",
            Mark::Holds.html(),
            plural(count, "witness", "witnesses"),
            if policy.require_distinct_runs {
                ", distinct runs"
            } else {
                ""
            },
        )
    } else {
        let reason = summary
            .reason
            .as_deref()
            .map(|r| format!("<span class=\"line\">{}</span>", escape(r)))
            .unwrap_or_default();
        format!(
            "<span class=\"chip\">{}blocked</span> \
             <a class=\"json\" href=\"quorum-policy.json\">quorum-policy.json</a>\
             <span class=\"list\">{reason}</span>",
            Mark::Fails.html(),
        )
    };
    let bool_cell = |v: bool| code(if v { "true" } else { "false" });
    let opt_cell = |v: Option<&str>| match v {
        Some(val) => code(val),
        None => "<span class=\"none\">any</span>".to_owned(),
    };
    let obligations_cell = policy
        .obligations
        .iter()
        .map(|ob| {
            let mut details = Vec::new();
            if !ob.allowed_hosts.is_empty() {
                let hosts = ob
                    .allowed_hosts
                    .iter()
                    .map(|h| format!("{}/{}", h.os, h.arch))
                    .collect::<Vec<_>>()
                    .join(", ");
                details.push(format!("hosts={hosts}"));
            }
            if !ob.required_steps.is_empty() {
                let steps = ob
                    .required_steps
                    .iter()
                    .map(|s| format!("{}:{}", s.suite, s.check))
                    .collect::<Vec<_>>()
                    .join(", ");
                details.push(format!("steps={steps}"));
            }
            if details.is_empty() {
                format!("<span class=\"line\">{}</span>", code(&ob.id))
            } else {
                format!(
                    "<span class=\"line\">{} ({})</span>",
                    code(&ob.id),
                    escape(&details.join("; "))
                )
            }
        })
        .collect::<Vec<_>>()
        .join("");

    let mut rows_spec = vec![
        ("quorum verdict", verdict_cell),
        ("require consistency", bool_cell(policy.require_consistency)),
        (
            "require distinct runs",
            bool_cell(policy.require_distinct_runs),
        ),
        (
            "require same base head",
            bool_cell(policy.require_same_base_head),
        ),
        (
            "require same manifest",
            bool_cell(policy.require_same_manifest),
        ),
        ("candidate tree", opt_cell(policy.candidate_tree.as_deref())),
        ("base head", opt_cell(policy.base_head.as_deref())),
        (
            "obligations",
            format!("<span class=\"list\">{obligations_cell}</span>"),
        ),
    ];
    if let Some(witnesses) = &summary.witnesses {
        let witness_lines: String = witnesses
            .iter()
            .map(|w| {
                format!(
                    "<span class=\"line\">{} -> <a href=\"#receipt-{idx}\">#{idx}</a> {} ({})</span>",
                    code(&w.obligation_id),
                    hex_chip("run_id", &w.run_id),
                    w.result.as_str(),
                    idx = w.index,
                )
            })
            .collect();
        rows_spec.push((
            "matched witnesses",
            format!("<span class=\"list\">{witness_lines}</span>"),
        ));
    }
    if let Some(bundle_sha) = &summary.bundle_sha256 {
        rows_spec.push(("quorum.bundle.json sha256", code(bundle_sha)));
    }

    let mut rows = String::new();
    for (label, value) in &rows_spec {
        let cells = format!("<span class=\"id\">{label}</span><span>{value}</span>");
        rows.push_str(&plain_row(None, "", "c-conf", &cells));
    }
    rows.push_str(
        "<div class=\"runbar ledger-verify\" data-quorum-verify hidden>\
         <button type=\"button\" data-quorum-run>Verify quorum bundle (SHA-256)</button>\
         <label class=\"button\">Quorum bundle JSON<input type=\"file\" data-quorum-bundle-file accept=\".json,application/json\"></label>\
         <label class=\"button\">Quorum policy JSON<input type=\"file\" data-quorum-policy-file accept=\".json,application/json\"></label>\
         <button type=\"button\" class=\"quiet\" data-quorum-clear hidden>Clear quorum uploads</button>\
         <span class=\"note\" data-quorum-status aria-live=\"polite\"></span></div>\n",
    );

    group(
        "quorum",
        "Release Quorum",
        true,
        rows_spec.len(),
        &head("c-conf", &["rule", "requirement"]),
        &rows,
    )
}

fn render_gossip_group(
    head_cp: &LedgerHead,
    checkpoint_sha: &str,
    earlier_head: Option<&LedgerHead>,
    consistency_proof: Option<(&ConsistencyBundle, &str)>,
) -> String {
    let mut rows_spec = vec![
        (
            "published checkpoint",
            format!(
                "size {} {} <a class=\"json\" href=\"checkpoint.json\">checkpoint.json</a>",
                code(&head_cp.size.to_string()),
                hex_chip("merkle root", &head_cp.root),
            ),
        ),
        ("checkpoint.json sha256", code(checkpoint_sha)),
    ];
    if let Some(earlier) = earlier_head {
        rows_spec.push((
            "earlier checkpoint",
            format!(
                "size {} {}",
                code(&earlier.size.to_string()),
                hex_chip("earlier merkle root", &earlier.root),
            ),
        ));
    }
    if let Some((con, con_sha)) = consistency_proof {
        rows_spec.push((
            "consistency proof",
            format!(
                "{} -&gt; {} ({}) <a class=\"json\" href=\"consistency.proof.json\">consistency.proof.json</a>",
                code(&con.from.size.to_string()),
                code(&con.to.size.to_string()),
                plural(con.proof.len(), "hash", "hashes"),
            ),
        ));
        rows_spec.push(("consistency.proof.json sha256", code(con_sha)));
    }

    let mut rows = String::new();
    for (label, value) in &rows_spec {
        let cells = format!("<span class=\"id\">{label}</span><span>{value}</span>");
        rows.push_str(&plain_row(None, "", "c-conf", &cells));
    }
    rows.push_str(
        "<div class=\"runbar ledger-verify\" data-gossip-verify hidden>\
         <button type=\"button\" data-gossip-run>Audit gossip (SHA-256)</button>\
         <label class=\"button\">Checkpoints JSON<input type=\"file\" data-gossip-checkpoints-file accept=\".json,application/json\" multiple></label>\
         <label class=\"button\">Consistency proofs JSON<input type=\"file\" data-gossip-proofs-file accept=\".json,application/json\" multiple></label>\
         <button type=\"button\" class=\"quiet\" data-gossip-clear hidden>Clear gossip uploads</button>\
         <span class=\"note\" data-gossip-status aria-live=\"polite\"></span>\
         <div class=\"gossip-details\" data-gossip-details aria-live=\"polite\"></div></div>\n",
    );

    group(
        "gossip",
        "Gossip &amp; Split-View Audit",
        false,
        rows_spec.len(),
        &head("c-conf", &["seed", "value"]),
        &rows,
    )
}

/// Renders a verified [`LedgerSnapshot`] into a deterministic proof-carrying
/// static explorer: `style.css`, `merci.js`, `index.html`, `ledger.json`,
/// `checkpoint.json` (plus `consistency.proof.json` when present), and one
/// self-contained `merci.ledger.audit_bundle.v1` file per entry named
/// `receipt-<index>.bundle.json`.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `title` exceeds
/// [`MAX_LEDGER_TITLE_BYTES`], the snapshot head or consistency metadata is
/// invalid, or the rendered `ledger.json` exceeds [`MAX_LEDGER_VIEW_BYTES`].
pub fn render_ledger(
    snapshot: &LedgerSnapshot,
    title: &str,
) -> Result<Vec<(RelPath, String)>, LedgerError> {
    render_ledger_with_policies(snapshot, title, None, None)
}

/// Renders a verified [`LedgerSnapshot`] with an optional declarative
/// [`AuditPolicy`].
///
/// When `policy` is `Some`, validates it via [`AuditPolicy::validate`],
/// evaluates every entry in `snapshot`, embeds the policy and summary in
/// `ledger.json`, renders a Release Policy section in `index.html`, and emits
/// a standalone `policy.json` artifact alongside `receipt-N.bundle.json`.
///
/// # Errors
///
/// Returns [`LedgerError::InvalidInput`] if `policy` fails validation.
pub fn render_ledger_with_policy(
    snapshot: &LedgerSnapshot,
    title: &str,
    policy: Option<&AuditPolicy>,
) -> Result<Vec<(RelPath, String)>, LedgerError> {
    render_ledger_with_policies(snapshot, title, policy, None)
}

/// Renders a verified [`LedgerSnapshot`] with an optional single-receipt
/// [`AuditPolicy`] and an optional multi-receipt [`QuorumPolicy`].
///
/// When `quorum_policy` is `Some`, validates it via [`QuorumPolicy::validate`],
/// evaluates the snapshot via [`evaluate_snapshot_quorum`], embeds the quorum
/// policy and summary in `ledger.json`, renders a Release Quorum section with
/// interactive WebCrypto verification controls in `index.html`, emits
/// `quorum-policy.json`, and emits a self-contained `quorum.bundle.json`
/// artifact whenever the quorum gate admits.
///
/// # Errors
///
/// Returns [`LedgerError`] if either policy fails validation or if encoded
/// quorum artifacts exceed their byte or canonical JSON node budgets.
pub fn render_ledger_with_policies(
    snapshot: &LedgerSnapshot,
    title: &str,
    policy: Option<&AuditPolicy>,
    quorum_policy: Option<&QuorumPolicy>,
) -> Result<Vec<(RelPath, String)>, LedgerError> {
    if title.len() > MAX_LEDGER_TITLE_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "ledger title exceeds maximum size of {MAX_LEDGER_TITLE_BYTES} bytes"
        )));
    }
    let checkpoint_json = encode_checkpoint_json(&snapshot.head)?;
    let checkpoint_sha = Sha256::of(checkpoint_json.as_bytes()).to_string();
    if let Some(earlier) = &snapshot.earlier_head {
        earlier.to_tree_head()?;
        if snapshot.consistency.is_none() && earlier.size > 0 && *earlier != snapshot.head {
            return Err(LedgerError::InvalidInput(
                "snapshot has non-trivial earlier_head without a consistency proof".to_owned(),
            ));
        }
    }
    let consistency_artifact = if let Some(con) = &snapshot.consistency {
        if con.to != snapshot.head {
            return Err(LedgerError::InvalidInput(
                "snapshot consistency proof target head disagrees with snapshot head".to_owned(),
            ));
        }
        if let Some(earlier) = &snapshot.earlier_head
            && con.from != *earlier
        {
            return Err(LedgerError::InvalidInput(
                "snapshot consistency proof origin head disagrees with earlier_head".to_owned(),
            ));
        }
        let con_json = encode_consistency_bundle_json(con)?;
        let con_sha = Sha256::of(con_json.as_bytes()).to_string();
        Some((con_json, con_sha))
    } else {
        None
    };
    if let Some(pol) = policy {
        pol.validate()?;
    }
    if let Some(qpol) = quorum_policy {
        qpol.validate()?;
    }

    let (quorum_summary, quorum_policy_artifact, quorum_bundle_artifact) =
        if let Some(qpol) = quorum_policy {
            let qp_json = encode_quorum_policy_json(qpol)?;
            let qp_sha = Sha256::of(qp_json.as_bytes()).to_string();

            match evaluate_snapshot_quorum(snapshot, qpol) {
                Ok(outcome) => {
                    let qb_json = encode_quorum_bundle_json(&outcome.bundle)?;
                    let qb_sha = Sha256::of(qb_json.as_bytes()).to_string();
                    let summary = LedgerQuorumSummary {
                        admitted: true,
                        candidate_tree: Some(outcome.candidate_tree),
                        witnesses: Some(outcome.evaluation.verified.witnesses),
                        bundle_sha256: Some(qb_sha.clone()),
                        reason: None,
                    };
                    (
                        Some(summary),
                        Some((qp_json, qp_sha)),
                        Some((qb_json, qb_sha)),
                    )
                }
                Err(LedgerError::Policy(reason)) => {
                    let summary = LedgerQuorumSummary {
                        admitted: false,
                        candidate_tree: None,
                        witnesses: None,
                        bundle_sha256: None,
                        reason: Some(reason),
                    };
                    (Some(summary), Some((qp_json, qp_sha)), None)
                }
                Err(other) => return Err(other),
            }
        } else {
            (None, None, None)
        };

    // Stream receipt rendering and policy evaluation in one pass so owned
    // violation vectors are dropped immediately after rendering each row.
    let mut receipt_rows = String::new();
    let mut admitted_indices = Vec::new();
    for entry in &snapshot.entries {
        if let Some(pol) = policy {
            let violations = evaluate_record_policy(entry, snapshot.consistency_verified, pol)?;
            if violations.is_empty() {
                admitted_indices.push(entry.index);
            }
            receipt_rows.push_str(&render_entry_row(entry, Some(&violations)));
        } else {
            receipt_rows.push_str(&render_entry_row(entry, None));
        }
    }
    let policy_summary = policy.map(|_| {
        let matched = admitted_indices.len();
        let rejected = snapshot.entries.len().saturating_sub(matched);
        let latest_admitted_index = admitted_indices.last().copied();
        LedgerPolicySummary {
            matched,
            rejected,
            admitted_indices,
            latest_admitted_index,
        }
    });

    let passed = snapshot
        .entries
        .iter()
        .filter(|e| e.result == ReceiptDisposition::Passed)
        .count();
    let incomplete = snapshot
        .entries
        .iter()
        .filter(|e| e.result == ReceiptDisposition::Incomplete)
        .count();
    let failed = snapshot
        .entries
        .iter()
        .filter(|e| e.result == ReceiptDisposition::Failed)
        .count();

    let json_doc = LedgerViewDocument {
        schema: LEDGER_VIEW_SCHEMA,
        title,
        head: &snapshot.head,
        consistency_verified: snapshot.consistency_verified,
        earlier_head: snapshot.earlier_head.as_ref(),
        consistency: snapshot.consistency.as_ref(),
        policy,
        policy_summary: policy_summary.as_ref().map(|s| LedgerPolicySummary {
            matched: s.matched,
            rejected: s.rejected,
            admitted_indices: s.admitted_indices.clone(),
            latest_admitted_index: s.latest_admitted_index,
        }),
        quorum_policy,
        quorum_summary: quorum_summary.clone(),
        counts: LedgerViewCounts {
            total: snapshot.entries.len(),
            passed,
            incomplete,
            failed,
        },
        entries: &snapshot.entries,
    };
    let mut ledger_json = serde_json::to_string_pretty(&json_doc)
        .expect("LedgerSnapshot serialization is infallible");
    ledger_json.push('\n');
    if ledger_json.len() > MAX_LEDGER_VIEW_BYTES {
        ledger_json =
            serde_json::to_string(&json_doc).expect("LedgerSnapshot serialization is infallible");
        ledger_json.push('\n');
    }
    if ledger_json.len() > MAX_LEDGER_VIEW_BYTES {
        return Err(LedgerError::InvalidInput(format!(
            "encoded ledger.json exceeds maximum size of {MAX_LEDGER_VIEW_BYTES} bytes"
        )));
    }
    let ledger_json_bytes = ledger_json.len();
    let json_digest = Sha256::of(ledger_json.as_bytes());

    let consistency_link = if consistency_artifact.is_some() {
        " <a class=\"json\" href=\"consistency.proof.json\">consistency.proof.json</a>"
    } else {
        ""
    };
    let policy_link = if policy.is_some() {
        " <a class=\"json\" href=\"policy.json\">policy.json</a>"
    } else {
        ""
    };
    let quorum_links = match (&quorum_policy_artifact, &quorum_bundle_artifact) {
        (Some(_), Some(_)) => {
            " <a class=\"json\" href=\"quorum-policy.json\">quorum-policy.json</a> \
             <a class=\"json\" href=\"quorum.bundle.json\">quorum.bundle.json</a>"
        }
        (Some(_), None) => " <a class=\"json\" href=\"quorum-policy.json\">quorum-policy.json</a>",
        (None, _) => "",
    };
    let crumbs = format!(
        " <span class=\"sep\">/</span> <span class=\"project\">{title}</span> \
         {root} <a class=\"json\" href=\"ledger.json\">ledger.json</a> \
         <a class=\"json\" href=\"checkpoint.json\">checkpoint.json</a>{consistency_link}{policy_link}{quorum_links}",
        title = escape(title),
        root = hex_chip("merkle root", &snapshot.head.root),
    );
    let mut tally_items = vec![
        Tally {
            group: "receipts",
            token: Some("failed"),
            count: failed,
            one: "receipt",
            many: "receipts",
            state: "failed".into(),
            mark: Mark::Fails,
        },
        Tally {
            group: "receipts",
            token: Some("incomplete"),
            count: incomplete,
            one: "receipt",
            many: "receipts",
            state: "incomplete".into(),
            mark: Mark::Partial,
        },
        Tally {
            group: "receipts",
            token: Some("passed"),
            count: passed,
            one: "receipt",
            many: "receipts",
            state: "passed".into(),
            mark: Mark::Holds,
        },
    ];
    if let Some(summary) = &policy_summary {
        tally_items.push(Tally {
            group: "receipts",
            token: Some("policy-admitted"),
            count: summary.matched,
            one: "receipt",
            many: "receipts",
            state: "policy-admitted".into(),
            mark: if summary.matched > 0 {
                Mark::Holds
            } else {
                Mark::Fails
            },
        });
    }
    let status = tallies(&tally_items);

    let checkpoint_cell = if snapshot.consistency_verified {
        format!(
            "<span class=\"chip\">{}verified append-only prefix</span>",
            Mark::Holds.html()
        )
    } else {
        format!(
            "<span class=\"chip\">{}standalone (no checkpoint pinned)</span>",
            Mark::Pending.html()
        )
    };
    let mut commitment_rows = String::new();
    for (label, value) in [
        ("tree size", code(&snapshot.head.size.to_string())),
        ("merkle root", code(&snapshot.head.root)),
        ("checkpoint", checkpoint_cell),
        ("ledger.json sha256", code(&json_digest.to_string())),
    ] {
        let cells = format!("<span class=\"id\">{label}</span><span>{value}</span>");
        commitment_rows.push_str(&plain_row(None, "", "c-conf", &cells));
    }
    commitment_rows.push_str(
        "<div class=\"runbar ledger-verify\" data-ledger-verify hidden>\
         <button type=\"button\" data-ledger-run>Verify proofs (SHA-256)</button>\
         <label class=\"inline\">Pin root <input type=\"text\" data-ledger-pin \
         placeholder=\"optional 64-hex checkpoint root\" spellcheck=\"false\" autocomplete=\"off\"></label>\
         <label class=\"inline\">Pin tree <input type=\"text\" data-ledger-pin-tree \
         placeholder=\"optional 40/64-hex candidate tree\" spellcheck=\"false\" autocomplete=\"off\"></label>\
         <label class=\"button\">Policy JSON<input type=\"file\" data-ledger-policy-file accept=\".json,application/json\"></label>\
         <button type=\"button\" class=\"quiet\" data-ledger-policy-clear hidden>Clear policy</button>\
         <span class=\"note\" data-ledger-status aria-live=\"polite\"></span></div>\n",
    );

    let mut body = group(
        "commitment",
        "Commitment",
        true,
        4,
        &head("c-conf", &["field", "value"]),
        &commitment_rows,
    );
    drop(commitment_rows);

    if let (Some(pol), Some(summary)) = (policy, &policy_summary) {
        body.push_str(&render_policy_group(pol, summary));
    }
    if let (Some(qpol), Some(qsum)) = (quorum_policy, &quorum_summary) {
        body.push_str(&render_quorum_group(qpol, qsum));
    }
    body.push_str(&render_gossip_group(
        &snapshot.head,
        &checkpoint_sha,
        snapshot.earlier_head.as_ref(),
        snapshot
            .consistency
            .as_ref()
            .zip(consistency_artifact.as_ref().map(|(_, sha)| sha.as_str())),
    ));

    body.push_str(&group(
        "receipts",
        "Receipts",
        true,
        snapshot.entries.len(),
        &head("c-evidence", &["", "entry", "tree", "summary", "result"]),
        &receipt_rows,
    ));
    drop(receipt_rows);

    let mut main_attrs = format!(
        " data-ledger=\"1\" data-ledger-size=\"{}\" data-ledger-root=\"{}\" data-ledger-json-sha256=\"{json_digest}\" data-ledger-json-bytes=\"{ledger_json_bytes}\" data-checkpoint-sha256=\"{checkpoint_sha}\"",
        snapshot.head.size,
        escape(&snapshot.head.root),
    );
    if let Some(earlier) = &snapshot.earlier_head {
        main_attrs.push_str(&format!(
            " data-ledger-earlier-size=\"{}\" data-ledger-earlier-root=\"{}\"",
            earlier.size,
            escape(&earlier.root),
        ));
    }
    if let Some((_, ref con_sha)) = consistency_artifact {
        main_attrs.push_str(&format!(" data-consistency-proof-sha256=\"{con_sha}\""));
    }
    if let Some((_, ref qp_sha)) = quorum_policy_artifact {
        main_attrs.push_str(&format!(" data-quorum-policy-sha256=\"{qp_sha}\""));
    }
    if let Some((_, ref qb_sha)) = quorum_bundle_artifact {
        main_attrs.push_str(&format!(" data-quorum-bundle-sha256=\"{qb_sha}\""));
    }
    let index_html = frame_with_main_attrs(
        &format!("{title} - Merci Ledger"),
        0,
        &main_attrs,
        &crumbs,
        &status,
        &body,
    );
    drop(body);

    let extra_artifacts = usize::from(consistency_artifact.is_some())
        + usize::from(policy.is_some())
        + usize::from(quorum_policy_artifact.is_some())
        + usize::from(quorum_bundle_artifact.is_some());
    let mut out = Vec::with_capacity(5 + extra_artifacts + snapshot.entries.len());
    out.push((path("style.css"), STYLE.to_owned()));
    out.push((path("merci.js"), SCRIPT.to_owned()));
    out.push((path("index.html"), index_html));
    out.push((path("ledger.json"), ledger_json));
    out.push((path("checkpoint.json"), checkpoint_json));
    if let Some((con_json, _)) = consistency_artifact {
        out.push((path("consistency.proof.json"), con_json));
    }
    if let Some(pol) = policy {
        let mut policy_json =
            serde_json::to_string_pretty(pol).expect("AuditPolicy serialization is infallible");
        policy_json.push('\n');
        out.push((path("policy.json"), policy_json));
    }
    if let Some((qp_json, _)) = quorum_policy_artifact {
        out.push((path("quorum-policy.json"), qp_json));
    }
    if let Some((qb_json, _)) = quorum_bundle_artifact {
        out.push((path("quorum.bundle.json"), qb_json));
    }
    for entry in &snapshot.entries {
        let bundle = entry.to_audit_bundle(&snapshot.head, snapshot.consistency.as_ref());
        let mut encoded =
            serde_json::to_string(&bundle).expect("AuditBundle serialization is infallible");
        encoded.push('\n');
        out.push((
            path(&format!("receipt-{}.bundle.json", entry.index)),
            encoded,
        ));
    }
    Ok(out)
}
