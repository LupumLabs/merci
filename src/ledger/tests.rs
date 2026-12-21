use std::fs;
#[cfg(unix)]
use std::path::PathBuf;

use proptest::prelude::*;
use serde_json::json;

use super::*;
use crate::capture::toolchain::ScratchDir;

fn hex64(seed: u8) -> String {
    format!("{seed:02x}").repeat(32)
}

fn hex40(seed: u8) -> String {
    format!("{seed:02x}").repeat(20)
}

fn sample_receipt_bytes(seed: u8, result: &str, outcome: &str, pretty: bool) -> Vec<u8> {
    let doc = json!({
        "steps": [
            {
                "outcome": outcome,
                "check": "hygiene",
                "suite": "default"
            }
        ],
        "result": result,
        "skip_cache_get": false,
        "skip_lean": result == "incomplete",
        "capture_manifest_sha256": "unused",
        "manifest_sha256": hex64(seed.wrapping_add(1)),
        "host_arch": "aarch64",
        "host_os": "macos",
        "producer_sha256": hex64(seed.wrapping_add(2)),
        "candidate_tree": hex40(seed.wrapping_add(3)),
        "base_head": hex40(seed.wrapping_add(4)),
        "run_id": hex64(seed),
        "schema": RECEIPT_SCHEMA
    });
    if pretty {
        serde_json::to_vec_pretty(&doc).unwrap()
    } else {
        serde_json::to_vec(&doc).unwrap()
    }
}

#[test]
fn canonicalize_rejects_duplicate_keys_floats_trailing_bytes_and_deep_nesting() {
    // Reordered keys and whitespace canonicalize identically.
    let a = canonicalize_json_bytes(br#"{ "b" : 2 , "a" : 1 }"#).unwrap();
    let b = canonicalize_json_bytes(br#"{"a":1,"b":2}"#).unwrap();
    assert_eq!(a.as_str(), r#"{"a":1,"b":2}"#);
    assert_eq!(a, b);

    // Duplicate object keys are rejected rather than last-write-wins.
    assert!(matches!(
        canonicalize_json_bytes(br#"{"a":1,"a":2}"#),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        canonicalize_json_bytes(br#"{"nested":{"x":true,"x":false}}"#),
        Err(LedgerError::InvalidInput(_))
    ));

    // Floating-point numbers are rejected.
    for raw in [&b"1.5"[..], b"1.0", b"1e2", b"{\"x\":0.5}"] {
        assert!(matches!(
            canonicalize_json_bytes(raw),
            Err(LedgerError::InvalidInput(_))
        ));
    }

    // Trailing garbage is rejected.
    assert!(matches!(
        canonicalize_json_bytes(br#"{"a":1}{"b":2}"#),
        Err(LedgerError::InvalidInput(_))
    ));

    // Excessive nesting is rejected.
    let deep = format!("{}{}", "[".repeat(32), "]".repeat(32));
    assert!(matches!(
        canonicalize_json_bytes(deep.as_bytes()),
        Err(LedgerError::InvalidInput(_))
    ));
}

#[test]
fn receipt_admission_enforces_schema_hex_and_disposition_invariants() {
    assert!(admit_receipt(&sample_receipt_bytes(1, "passed", "executed", true)).is_ok());
    assert!(admit_receipt(&sample_receipt_bytes(2, "incomplete", "skipped", false)).is_ok());
    assert!(admit_receipt(&sample_receipt_bytes(3, "failed", "failed", false)).is_ok());

    // Passed receipt with skipped step or skip_lean = true is refused.
    assert!(admit_receipt(&sample_receipt_bytes(4, "passed", "skipped", false)).is_err());

    let passed_skip = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(5),
        "base_head": hex40(6),
        "candidate_tree": hex40(7),
        "producer_sha256": hex64(8),
        "host_os": "macos",
        "host_arch": "aarch64",
        "manifest_sha256": hex64(9),
        "capture_manifest_sha256": "unused",
        "skip_lean": true,
        "skip_cache_get": false,
        "result": "passed",
        "steps": [{ "suite": "s", "check": "hygiene", "outcome": "executed" }]
    });
    assert!(admit_receipt(&serde_json::to_vec(&passed_skip).unwrap()).is_err());

    // Legacy or unknown capture_manifest_sha256 sentinel ("absent") is refused;
    // valid 64-hex capture manifest digest is accepted.
    let mut bad_capture = passed_skip.clone();
    bad_capture["skip_lean"] = json!(false);
    bad_capture["capture_manifest_sha256"] = json!("absent");
    assert!(admit_receipt(&serde_json::to_vec(&bad_capture).unwrap()).is_err());
    bad_capture["capture_manifest_sha256"] = json!(hex64(42));
    assert!(admit_receipt(&serde_json::to_vec(&bad_capture).unwrap()).is_ok());

    // Empty steps are refused for every result variant.
    for res in ["passed", "failed", "incomplete"] {
        let mut empty_steps = passed_skip.clone();
        empty_steps["skip_lean"] = json!(res == "incomplete");
        empty_steps["result"] = json!(res);
        empty_steps["steps"] = json!([]);
        assert!(admit_receipt(&serde_json::to_vec(&empty_steps).unwrap()).is_err());
    }

    // Incomplete receipt with a failed step, blocked step, or all executed + no skips is refused.
    let mut incomplete_fail = passed_skip.clone();
    incomplete_fail["result"] = json!("incomplete");
    incomplete_fail["steps"] = json!([{ "suite": "s", "check": "hygiene", "outcome": "failed" }]);
    assert!(admit_receipt(&serde_json::to_vec(&incomplete_fail).unwrap()).is_err());

    let mut incomplete_blocked = passed_skip.clone();
    incomplete_blocked["skip_lean"] = json!(false);
    incomplete_blocked["result"] = json!("incomplete");
    incomplete_blocked["steps"] =
        json!([{ "suite": "s", "check": "hygiene", "outcome": "blocked" }]);
    assert!(admit_receipt(&serde_json::to_vec(&incomplete_blocked).unwrap()).is_err());

    let mut incomplete_no_reason = passed_skip.clone();
    incomplete_no_reason["skip_lean"] = json!(false);
    incomplete_no_reason["result"] = json!("incomplete");
    assert!(admit_receipt(&serde_json::to_vec(&incomplete_no_reason).unwrap()).is_err());

    // Incomplete receipt with skip_cache_get = true and all executed steps is valid.
    let mut incomplete_cache_skip = passed_skip.clone();
    incomplete_cache_skip["skip_lean"] = json!(false);
    incomplete_cache_skip["skip_cache_get"] = json!(true);
    incomplete_cache_skip["result"] = json!("incomplete");
    assert!(admit_receipt(&serde_json::to_vec(&incomplete_cache_skip).unwrap()).is_ok());

    // Skipped step without skip_lean = true is refused.
    let mut skip_without_flag = passed_skip.clone();
    skip_without_flag["skip_lean"] = json!(false);
    skip_without_flag["result"] = json!("incomplete");
    skip_without_flag["steps"] = json!([{ "suite": "s", "check": "lean", "outcome": "skipped" }]);
    assert!(admit_receipt(&serde_json::to_vec(&skip_without_flag).unwrap()).is_err());

    // Failed receipt with exclusively executed steps is refused, while setup
    // failures (blocked steps) and Lean-only skip failures are accepted.
    let mut failed_all_exec = passed_skip.clone();
    failed_all_exec["skip_lean"] = json!(false);
    failed_all_exec["result"] = json!("failed");
    assert!(admit_receipt(&serde_json::to_vec(&failed_all_exec).unwrap()).is_err());

    let mut failed_setup_blocked = failed_all_exec.clone();
    failed_setup_blocked["steps"] =
        json!([{ "suite": "s", "check": "hygiene", "outcome": "blocked" }]);
    assert!(admit_receipt(&serde_json::to_vec(&failed_setup_blocked).unwrap()).is_ok());

    let mut failed_lean_only_skip = failed_all_exec;
    failed_lean_only_skip["skip_lean"] = json!(true);
    failed_lean_only_skip["steps"] =
        json!([{ "suite": "s", "check": "lean", "outcome": "skipped" }]);
    assert!(admit_receipt(&serde_json::to_vec(&failed_lean_only_skip).unwrap()).is_ok());

    // Unknown field is refused.
    let mut extra = passed_skip;
    extra["skip_lean"] = json!(false);
    extra["rogue"] = json!(true);
    assert!(admit_receipt(&serde_json::to_vec(&extra).unwrap()).is_err());
}

#[test]
fn admit_receipt_matches_lean_admit_disposition_across_full_truth_table() {
    // Direct mirror of `Merci.Ledger.Receipt.admitDisposition` in
    // `lean/Merci/Ledger/Receipt.lean`.
    fn lean_admit_disposition(
        result: &str,
        skip_lean: bool,
        skip_cache_get: bool,
        steps: &[&str],
    ) -> bool {
        if steps.is_empty() {
            return false;
        }
        let has_failed = steps.contains(&"failed");
        let has_blocked = steps.contains(&"blocked");
        let has_skipped = steps.contains(&"skipped");
        if has_skipped && !skip_lean {
            return false;
        }
        match result {
            "passed" => {
                !skip_lean && !skip_cache_get && !has_failed && !has_blocked && !has_skipped
            }
            "incomplete" => {
                !has_failed && !has_blocked && (skip_lean || skip_cache_get || has_skipped)
            }
            "failed" => has_failed || has_blocked || has_skipped,
            _ => false,
        }
    }

    let outcomes = ["executed", "failed", "skipped", "blocked"];
    let mut checked = 0usize;
    for result in ["passed", "failed", "incomplete"] {
        for skip_lean in [false, true] {
            for skip_cache_get in [false, true] {
                for mask in 0usize..16 {
                    let chosen: Vec<&str> = outcomes
                        .iter()
                        .enumerate()
                        .filter_map(|(bit, &name)| ((mask & (1 << bit)) != 0).then_some(name))
                        .collect();
                    let steps_json: Vec<Value> = chosen
                        .iter()
                        .enumerate()
                        .map(|(i, &outcome)| {
                            json!({
                                "suite": "s",
                                "check": format!("c{i}"),
                                "outcome": outcome
                            })
                        })
                        .collect();
                    let doc = json!({
                        "schema": RECEIPT_SCHEMA,
                        "run_id": hex64(1),
                        "base_head": hex40(2),
                        "candidate_tree": hex40(3),
                        "producer_sha256": hex64(4),
                        "host_os": "macos",
                        "host_arch": "aarch64",
                        "manifest_sha256": hex64(5),
                        "capture_manifest_sha256": "unused",
                        "skip_lean": skip_lean,
                        "skip_cache_get": skip_cache_get,
                        "result": result,
                        "steps": steps_json
                    });
                    let rust_ok = admit_receipt(&serde_json::to_vec(&doc).unwrap()).is_ok();
                    let lean_ok =
                        lean_admit_disposition(result, skip_lean, skip_cache_get, &chosen);
                    assert_eq!(
                        rust_ok, lean_ok,
                        "Rust/Lean mismatch for result={result} skip_lean={skip_lean} skip_cache_get={skip_cache_get} steps={chosen:?}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 192);
}

#[test]
fn positional_arrays_are_rejected_at_every_schema_boundary() {
    // Positional root receipt array.
    let receipt_arr = json!([
        RECEIPT_SCHEMA,
        hex64(1),
        hex40(2),
        hex40(3),
        hex64(4),
        "macos",
        "aarch64",
        hex64(5),
        "unused",
        false,
        false,
        "passed",
        [{ "suite": "default", "check": "hygiene", "outcome": "executed" }]
    ]);
    assert!(admit_receipt(&serde_json::to_vec(&receipt_arr).unwrap()).is_err());

    // Nested positional step array inside an object receipt.
    let step_arr = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(1),
        "base_head": hex40(2),
        "candidate_tree": hex40(3),
        "producer_sha256": hex64(4),
        "host_os": "macos",
        "host_arch": "aarch64",
        "manifest_sha256": hex64(5),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "passed",
        "steps": [["default", "hygiene", "executed"]]
    });
    assert!(admit_receipt(&serde_json::to_vec(&step_arr).unwrap()).is_err());

    // Positional inclusion bundle and positional nested head.
    let inc_root_arr = json!([
        INCLUSION_PROOF_SCHEMA,
        0,
        hex64(1),
        { "size": 1, "root": hex64(2) },
        []
    ]);
    assert!(parse_inclusion_bundle(&serde_json::to_vec(&inc_root_arr).unwrap()).is_err());

    let inc_head_arr = json!({
        "schema": INCLUSION_PROOF_SCHEMA,
        "index": 0,
        "leaf_hash": hex64(1),
        "head": [1, hex64(2)],
        "proof": []
    });
    assert!(parse_inclusion_bundle(&serde_json::to_vec(&inc_head_arr).unwrap()).is_err());

    // Positional consistency bundle and positional nested from/to heads.
    let cons_root_arr = json!([
        CONSISTENCY_PROOF_SCHEMA,
        { "size": 1, "root": hex64(1) },
        { "size": 2, "root": hex64(2) },
        []
    ]);
    assert!(parse_consistency_bundle(&serde_json::to_vec(&cons_root_arr).unwrap()).is_err());

    let cons_from_arr = json!({
        "schema": CONSISTENCY_PROOF_SCHEMA,
        "from": [1, hex64(1)],
        "to": { "size": 2, "root": hex64(2) },
        "proof": []
    });
    assert!(parse_consistency_bundle(&serde_json::to_vec(&cons_from_arr).unwrap()).is_err());

    let cons_to_arr = json!({
        "schema": CONSISTENCY_PROOF_SCHEMA,
        "from": { "size": 1, "root": hex64(1) },
        "to": [2, hex64(2)],
        "proof": []
    });
    assert!(parse_consistency_bundle(&serde_json::to_vec(&cons_to_arr).unwrap()).is_err());
}

#[test]
fn untrusted_schema_diagnostics_are_escaped_and_bounded() {
    let evil_schema = format!("bad\n\x1b[31m{}", "x".repeat(4096));
    let mut doc: Value =
        serde_json::from_slice(&sample_receipt_bytes(1, "passed", "executed", false)).unwrap();
    doc["schema"] = json!(evil_schema);
    let err = admit_receipt(&serde_json::to_vec(&doc).unwrap())
        .unwrap_err()
        .to_string();
    assert!(!err.contains('\n'), "diagnostic leaked newline: {err:?}");
    assert!(
        !err.contains('\x1b'),
        "diagnostic leaked escape sequence: {err:?}"
    );
    assert!(
        err.len() < 1024,
        "diagnostic was not bounded: len={}",
        err.len()
    );

    let bad_inc = json!({
        "schema": evil_schema,
        "index": 0,
        "leaf_hash": hex64(1),
        "head": { "size": 1, "root": hex64(2) },
        "proof": []
    });
    let inc_err = parse_inclusion_bundle(&serde_json::to_vec(&bad_inc).unwrap())
        .unwrap_err()
        .to_string();
    assert!(!inc_err.contains('\n') && !inc_err.contains('\x1b') && inc_err.len() < 1024);
}

#[cfg(unix)]
#[test]
fn large_failed_trace_within_producer_budget_round_trips_through_ledger() {
    // 8,200 steps (one failed + 8,199 blocked) produces >32,800 JSON nodes while
    // staying well within the producer's MAX_RECEIPT_BYTES budget.
    let mut steps = Vec::with_capacity(8200);
    steps.push(json!({
        "suite": "s",
        "check": "rustc_test:0",
        "outcome": "failed"
    }));
    for i in 1..8200 {
        steps.push(json!({
            "suite": "s",
            "check": format!("rustc_test:{i}"),
            "outcome": "blocked"
        }));
    }
    let doc = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(77),
        "base_head": hex40(1),
        "candidate_tree": hex40(2),
        "producer_sha256": hex64(3),
        "host_os": "macos",
        "host_arch": "aarch64",
        "manifest_sha256": hex64(4),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "failed",
        "steps": steps
    });
    let bytes = serde_json::to_vec(&doc).unwrap();
    assert!(bytes.len() < MAX_RECEIPT_BYTES);

    let scratch = ScratchDir::create("merci-ledger-large", false).unwrap();
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();
    let out = append_receipt_bytes(&dir, &bytes).unwrap();
    assert_eq!(out.head.size, 1);
    let inc = prove_inclusion(&dir, 0).unwrap();
    let verified = verify_inclusion_bundle(&bytes, &inc, Some(&out.head)).unwrap();
    assert_eq!(verified.run_id, hex64(77));
}

#[cfg(unix)]
#[test]
fn ledger_init_append_verify_and_offline_proofs_work_and_detect_tampering() {
    let scratch = ScratchDir::create("merci-ledger", false).unwrap();
    let dir = scratch.path().join("ledger");

    let h0 = init_ledger(&dir).unwrap();
    assert_eq!(h0, LedgerHead::empty());
    let v0 = verify_ledger(&dir, Some(&h0)).unwrap();
    assert_eq!(v0.entries, 0);
    assert!(v0.consistency_verified);

    // Re-initializing a non-empty directory fails.
    assert!(matches!(init_ledger(&dir), Err(LedgerError::Path(_))));

    let r0 = sample_receipt_bytes(10, "passed", "executed", true);
    let r1 = sample_receipt_bytes(20, "failed", "failed", false);
    let r2 = sample_receipt_bytes(30, "incomplete", "skipped", true);

    let a0 = append_receipt_bytes(&dir, &r0).unwrap();
    assert_eq!(a0.index, 0);
    assert_eq!(a0.head.size, 1);
    assert!(a0.consistency_proof.is_none());

    // Duplicate run_id is refused without mutating the ledger.
    assert!(matches!(
        append_receipt_bytes(&dir, &r0),
        Err(LedgerError::DuplicateRunId(_))
    ));
    assert_eq!(verify_ledger(&dir, Some(&a0.head)).unwrap().entries, 1);

    let a1 = append_receipt_bytes(&dir, &r1).unwrap();
    assert_eq!(a1.index, 1);
    assert_eq!(a1.head.size, 2);
    assert!(a1.consistency_proof.is_some());

    let a2 = append_receipt_bytes(&dir, &r2).unwrap();
    assert_eq!(a2.index, 2);
    assert_eq!(a2.head.size, 3);

    // Verify append-only consistency against every prior head.
    for prev in [&h0, &a0.head, &a1.head, &a2.head] {
        let report = verify_ledger(&dir, Some(prev)).unwrap();
        assert_eq!(report.head, a2.head);
        assert_eq!(report.entries, 3);
        assert!(report.consistency_verified);
    }

    // Offline inclusion proof verifies against original pretty-printed receipt.
    let inc = prove_inclusion(&dir, 0).unwrap();
    let verified = verify_inclusion_bundle(&r0, &inc, Some(&a2.head)).unwrap();
    assert_eq!(verified.index, 0);
    assert_eq!(verified.run_id, hex64(10));

    // Wrong receipt, wrong index, wrong head, or flipped proof node fails.
    assert!(verify_inclusion_bundle(&r1, &inc, Some(&a2.head)).is_err());
    let mut bad_idx = inc.clone();
    bad_idx.index = 1;
    assert!(verify_inclusion_bundle(&r0, &bad_idx, Some(&a2.head)).is_err());
    assert!(verify_inclusion_bundle(&r0, &inc, Some(&a1.head)).is_err());
    let mut bad_node = inc;
    bad_node.proof[0] = hex64(0xff);
    assert!(verify_inclusion_bundle(&r0, &bad_node, Some(&a2.head)).is_err());

    // Offline consistency proof verifies against pinned heads and rejects tampering.
    let cons = prove_consistency(&dir, 1).unwrap();
    assert_eq!(cons.from, a0.head);
    assert_eq!(cons.to, a2.head);
    verify_consistency_bundle(&cons, Some(&a0.head), Some(&a2.head)).unwrap();
    assert!(verify_consistency_bundle(&cons, Some(&a1.head), Some(&a2.head)).is_err());
    let mut bad_cons = cons;
    bad_cons.proof[0] = hex64(0xaa);
    assert!(verify_consistency_bundle(&bad_cons, Some(&a0.head), Some(&a2.head)).is_err());

    // Rewriting history at index 0 is caught as equivocation against pinned a0.head.
    let forged_dir = scratch.path().join("forged");
    init_ledger(&forged_dir).unwrap();
    let r0_forged = sample_receipt_bytes(99, "passed", "executed", false);
    append_receipt_bytes(&forged_dir, &r0_forged).unwrap();
    append_receipt_bytes(&forged_dir, &r1).unwrap();
    append_receipt_bytes(&forged_dir, &r2).unwrap();
    assert!(matches!(
        verify_ledger(&forged_dir, Some(&a0.head)),
        Err(LedgerError::Proof(_))
    ));

    // Rollback (previous size > current size) is rejected.
    let shorter = scratch.path().join("shorter");
    init_ledger(&shorter).unwrap();
    append_receipt_bytes(&shorter, &r0).unwrap();
    assert!(matches!(
        verify_ledger(&shorter, Some(&a2.head)),
        Err(LedgerError::Proof(_))
    ));

    // Mutating head.json into non-canonical whitespace or a positional array is rejected.
    let head_path = dir.join("head.json");
    let orig_head = fs::read(&head_path).unwrap();
    let pretty_head = format!(
        "{}\n",
        serde_json::to_string_pretty(&serde_json::from_slice::<Value>(&orig_head).unwrap())
            .unwrap()
    );
    fs::write(&head_path, pretty_head).unwrap();
    assert!(matches!(
        verify_ledger(&dir, None),
        Err(LedgerError::Integrity(_))
    ));
    let array_head = format!(
        "{}\n",
        serde_json::to_string(&json!([HEAD_SCHEMA, 3, a2.head.root])).unwrap()
    );
    fs::write(&head_path, array_head).unwrap();
    assert!(matches!(
        verify_ledger(&dir, None),
        Err(LedgerError::Integrity(_))
    ));
    fs::write(&head_path, &orig_head).unwrap();
    assert!(verify_ledger(&dir, None).is_ok());

    // Mutating the active entries generation file breaks integrity immediately.
    let entries_path = dir.join("entries.3.jsonl");
    let mut raw = fs::read_to_string(&entries_path).unwrap();
    raw = raw.replacen("\"macos\"", "\"macos \"", 1);
    fs::write(&entries_path, raw).unwrap();
    assert!(matches!(
        verify_ledger(&dir, None),
        Err(LedgerError::Integrity(_))
    ));
}

#[cfg(unix)]
#[test]
fn interrupted_publication_recovers_deterministically_without_bricking_ledger() {
    let scratch = ScratchDir::create("merci-ledger-crash", false).unwrap();
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();

    let r0 = sample_receipt_bytes(1, "passed", "executed", false);
    let r1 = sample_receipt_bytes(2, "passed", "executed", false);
    let r2 = sample_receipt_bytes(3, "passed", "executed", false);

    let a0 = append_receipt_bytes(&dir, &r0).unwrap();

    // Fault A: interruption AFTER writing entries.2.jsonl and BEFORE swinging head.json.
    assert!(
        append_receipt_bytes_inner(&dir, &r1, None, AppendFault::StopBeforeHeadCommit).is_err()
    );
    assert!(dir.join("entries.1.jsonl").is_file());
    assert!(dir.join("entries.2.jsonl").is_file());

    // Ledger remains completely valid at size 1!
    let after_fault_a = verify_ledger(&dir, Some(&a0.head)).unwrap();
    assert_eq!(after_fault_a.entries, 1);
    assert_eq!(after_fault_a.head, a0.head);

    // Subsequent append recovers cleanly, removes orphan entries.2.jsonl, and commits r1.
    let a1 = append_receipt_bytes(&dir, &r1).unwrap();
    assert_eq!(a1.head.size, 2);
    assert!(dir.join("entries.2.jsonl").is_file());
    assert!(!dir.join("entries.1.jsonl").exists());

    // Fault B: interruption AFTER swinging head.json to size 3 and BEFORE unlinking entries.2.jsonl.
    let a2 =
        append_receipt_bytes_inner(&dir, &r2, None, AppendFault::StopBeforeOldEntriesGc).unwrap();
    assert_eq!(a2.head.size, 3);
    assert!(dir.join("entries.2.jsonl").is_file());
    assert!(dir.join("entries.3.jsonl").is_file());

    // Ledger verifies cleanly at size 3 despite leftover superseded entries.2.jsonl.
    let after_fault_b = verify_ledger(&dir, Some(&a1.head)).unwrap();
    assert_eq!(after_fault_b.entries, 3);
    assert_eq!(after_fault_b.head, a2.head);

    // Next append succeeds at size 4 and garbage-collects all superseded generations.
    let r3 = sample_receipt_bytes(4, "passed", "executed", false);
    let a3 = append_receipt_bytes(&dir, &r3).unwrap();
    assert_eq!(a3.head.size, 4);
    assert!(!dir.join("entries.2.jsonl").exists());
    assert!(!dir.join("entries.3.jsonl").exists());
    assert!(dir.join("entries.4.jsonl").is_file());
    assert_eq!(verify_ledger(&dir, Some(&a0.head)).unwrap().entries, 4);
}

#[cfg(unix)]
#[test]
fn orphan_cleanup_preserves_unrelated_dot_tmp_files_and_init_recovers_interrupted_setup() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    use std::os::unix::net::UnixListener;

    let scratch = ScratchDir::create("merci-ledger-orphans", false).unwrap();

    // 1. Exact ledger temp grammar matches only canonical decimal `.tmp.{entries,head}.<pid>.<seq>` with pid > 0.
    assert!(is_ledger_temp_file(b".tmp.entries.1234.0"));
    assert!(is_ledger_temp_file(b".tmp.head.99.42"));
    assert!(!is_ledger_temp_file(b".tmp.head.0012.0007"));
    assert!(!is_ledger_temp_file(b".tmp.entries.0.0"));
    assert!(!is_ledger_temp_file(b".tmp.head.12.01"));
    assert!(!is_ledger_temp_file(b".tmp.receipt.json"));
    assert!(!is_ledger_temp_file(b".tmp.entries.1234.0.bak"));
    assert!(!is_ledger_temp_file(b".tmp.entries.abc.0"));
    assert!(!is_ledger_temp_file(b".tmp.head..0"));

    // Exact S_ISREG helper rejects Unix sockets and symlinks.
    assert!(is_exact_regular_file(nix::libc::S_IFREG | 0o600));
    assert!(!is_exact_regular_file(nix::libc::S_IFSOCK | 0o600));
    assert!(!is_exact_regular_file(nix::libc::S_IFLNK | 0o777));

    // 2. Unrelated `.tmp.*` files (including leading-zero lookalikes) survive both
    // normal and interrupted-then-recovered appends, while real private ledger temp
    // orphans are reclaimed.
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();
    let unrelated = dir.join(".tmp.receipt.json");
    let leading_zero = dir.join(".tmp.head.0012.0007");
    let receipt_bytes = sample_receipt_bytes(50, "passed", "executed", false);
    fs::write(&unrelated, &receipt_bytes).unwrap();
    fs::set_permissions(&unrelated, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&leading_zero, b"keep-me").unwrap();
    fs::set_permissions(&leading_zero, fs::Permissions::from_mode(0o600)).unwrap();
    let orphan_tmp = dir.join(".tmp.head.99999.7");
    fs::write(&orphan_tmp, b"stale").unwrap();
    fs::set_permissions(&orphan_tmp, fs::Permissions::from_mode(0o600)).unwrap();

    // Append using the unrelated `.tmp.receipt.json` itself as input!
    append_receipt_file(&dir, &unrelated).unwrap();
    assert!(unrelated.is_file(), "unrelated .tmp.* file was deleted");
    assert!(
        leading_zero.is_file(),
        "leading-zero .tmp.* file was deleted"
    );
    assert!(!orphan_tmp.exists(), "ledger temp orphan was not reclaimed");

    // Also survives an interrupted append + recovery.
    let r1 = sample_receipt_bytes(51, "passed", "executed", false);
    assert!(
        append_receipt_bytes_inner(&dir, &r1, None, AppendFault::StopBeforeHeadCommit).is_err()
    );
    append_receipt_bytes(&dir, &r1).unwrap();
    assert!(
        unrelated.is_file(),
        "unrelated .tmp.* file was deleted on recovery"
    );
    assert!(
        leading_zero.is_file(),
        "leading-zero .tmp.* file was deleted on recovery"
    );
    assert_eq!(verify_ledger(&dir, None).unwrap().entries, 2);

    // 3. Interrupted init after publishing entries.0.jsonl recovers cleanly on retry.
    let init_dir = scratch.path().join("interrupted-init");
    assert!(init_ledger_inner(&init_dir, InitFault::StopAfterEmptyEntries).is_err());
    assert!(init_dir.join("entries.0.jsonl").is_file());
    assert!(!init_dir.join("head.json").exists());
    let head = init_ledger(&init_dir).unwrap();
    assert_eq!(head, LedgerHead::empty());
    assert_eq!(verify_ledger(&init_dir, Some(&head)).unwrap().entries, 0);

    // 4. Non-empty entries.0.jsonl, leading-zero temp lookalikes, matching
    // subdirectories, matching symlinks, and matching Unix sockets all block init_ledger
    // without being deleted.
    let bad_init = scratch.path().join("bad-init");
    fs::create_dir(&bad_init).unwrap();
    fs::set_permissions(&bad_init, fs::Permissions::from_mode(0o700)).unwrap();
    let nonempty_entries = bad_init.join("entries.0.jsonl");
    fs::write(&nonempty_entries, b"nonempty\n").unwrap();
    fs::set_permissions(&nonempty_entries, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(matches!(init_ledger(&bad_init), Err(LedgerError::Path(_))));
    fs::remove_file(&nonempty_entries).unwrap();

    // Leading-zero temp lookalike blocks init and survives.
    let lz_path = bad_init.join(".tmp.head.0012.0007");
    fs::write(&lz_path, b"keep").unwrap();
    fs::set_permissions(&lz_path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(matches!(init_ledger(&bad_init), Err(LedgerError::Path(_))));
    assert!(lz_path.is_file());
    fs::remove_file(&lz_path).unwrap();

    // Matching subdirectory `.tmp.head.123.0` blocks init and survives.
    let match_subdir = bad_init.join(".tmp.head.123.0");
    fs::create_dir(&match_subdir).unwrap();
    fs::set_permissions(&match_subdir, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(init_ledger(&bad_init), Err(LedgerError::Path(_))));
    assert!(match_subdir.is_dir());
    fs::remove_dir(&match_subdir).unwrap();

    // Matching symlink `.tmp.head.123.0` blocks init and is NOT unlinked.
    let target_file = scratch.path().join("sym-target");
    fs::write(&target_file, b"keep").unwrap();
    let match_sym = bad_init.join(".tmp.head.123.0");
    symlink(&target_file, &match_sym).unwrap();
    assert!(matches!(init_ledger(&bad_init), Err(LedgerError::Path(_))));
    assert!(
        fs::symlink_metadata(&match_sym)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    fs::remove_file(&match_sym).unwrap();

    // Matching Unix domain socket `.tmp.head.123.0` blocks init and is refused as non-regular.
    let short_scratch = ScratchDir::create("ml", false).unwrap();
    let sock_dir = short_scratch.path().join("s");
    fs::create_dir(&sock_dir).unwrap();
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let match_sock = sock_dir.join(".tmp.head.123.0");
    let _listener = UnixListener::bind(&match_sock).unwrap();
    assert!(matches!(init_ledger(&sock_dir), Err(LedgerError::Path(_))));
    assert!(fs::symlink_metadata(&match_sock).is_ok());
}

#[cfg(unix)]
#[test]
fn concurrent_appenders_serialize_or_fail_locked_without_losing_commits() {
    use std::sync::{Arc, Barrier};
    use std::thread;

    let scratch = ScratchDir::create("merci-ledger-conc", false).unwrap();
    let dir = Arc::new(scratch.path().join("ledger"));
    init_ledger(&dir).unwrap();

    let workers = 6usize;
    let barrier = Arc::new(Barrier::new(workers));
    let mut handles = Vec::with_capacity(workers);

    for i in 0..workers {
        let dir = Arc::clone(&dir);
        let barrier = Arc::clone(&barrier);
        handles.push(thread::spawn(move || {
            let receipt = sample_receipt_bytes((i + 10) as u8, "passed", "executed", false);
            barrier.wait();
            match append_receipt_bytes(&dir, &receipt) {
                Ok(out) => Ok(Some(out.run_id)),
                Err(LedgerError::Locked(_)) => Ok(None),
                Err(other) => Err(other.to_string()),
            }
        }));
    }

    let mut committed = BTreeSet::new();
    for handle in handles {
        let res = handle.join().unwrap().unwrap();
        if let Some(run_id) = res {
            assert!(committed.insert(run_id));
        }
    }
    assert!(!committed.is_empty());
    let report = verify_ledger(&dir, None).unwrap();
    assert_eq!(report.entries, committed.len());
}

#[cfg(unix)]
#[test]
fn unix_ledger_enforces_privacy_no_symlinks_including_trailing_slash_and_locking() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::create("merci-ledger-sec", false).unwrap();

    // Pure Unix stat check rejects foreign uid and group/other bits.
    assert!(verify_private_unix_stat(1000, 0o700, 1000, "dir").is_ok());
    assert!(verify_private_unix_stat(1000, 0o600, 1000, "file").is_ok());
    assert!(verify_private_unix_stat(2000, 0o700, 1000, "foreign").is_err());
    assert!(verify_private_unix_stat(1000, 0o750, 1000, "group-rx").is_err());
    assert!(verify_private_unix_stat(1000, 0o705, 1000, "other-rx").is_err());

    // Symlinked ledger dir is refused with AND without trailing slashes or `/.`.
    let real = scratch.path().join("real");
    fs::create_dir(&real).unwrap();
    fs::set_permissions(&real, fs::Permissions::from_mode(0o700)).unwrap();
    let link = scratch.path().join("link");
    symlink(&real, &link).unwrap();
    let link_slash = PathBuf::from(format!("{}/", link.display()));
    let link_dot = PathBuf::from(format!("{}/.", link.display()));
    assert!(matches!(init_ledger(&link), Err(LedgerError::Path(_))));
    assert!(matches!(
        init_ledger(&link_slash),
        Err(LedgerError::Path(_))
    ));
    assert!(matches!(init_ledger(&link_dot), Err(LedgerError::Path(_))));

    // Initialize real directory, then verify append and verify ALSO refuse link/.
    init_ledger(&real).unwrap();
    let real_rec = scratch.path().join("real.json");
    fs::write(
        &real_rec,
        sample_receipt_bytes(1, "passed", "executed", false),
    )
    .unwrap();
    assert!(matches!(
        append_receipt_file(&link_slash, &real_rec),
        Err(LedgerError::Path(_))
    ));
    assert!(matches!(
        verify_ledger(&link_slash, None),
        Err(LedgerError::Path(_))
    ));

    // Group-readable dir is refused.
    let wide = scratch.path().join("wide");
    fs::create_dir(&wide).unwrap();
    fs::set_permissions(&wide, fs::Permissions::from_mode(0o750)).unwrap();
    assert!(matches!(init_ledger(&wide), Err(LedgerError::Path(_))));

    // Symlinked receipt input file is refused.
    let dir = scratch.path().join("ok-ledger");
    init_ledger(&dir).unwrap();
    let link_rec = scratch.path().join("link.json");
    symlink(&real_rec, &link_rec).unwrap();
    assert!(matches!(
        append_receipt_file(&dir, &link_rec),
        Err(LedgerError::Path(_))
    ));

    // Exclusive lock held on dir blocks concurrent append and verify cleanly.
    let lock_handle = File::open(&dir).unwrap();
    lock_handle.try_lock().unwrap();
    assert!(matches!(
        append_receipt_file(&dir, &real_rec),
        Err(LedgerError::Locked(_))
    ));
    assert!(matches!(
        verify_ledger(&dir, None),
        Err(LedgerError::Locked(_))
    ));
    let _ = lock_handle.unlock();
    drop(lock_handle);

    // After lock release, append and verify succeed.
    append_receipt_file(&dir, &real_rec).unwrap();
    assert_eq!(verify_ledger(&dir, None).unwrap().entries, 1);

    // Replacing the active entries file with a symlink is refused.
    let decoy = scratch.path().join("decoy.jsonl");
    fs::write(&decoy, b"").unwrap();
    fs::set_permissions(&decoy, fs::Permissions::from_mode(0o600)).unwrap();
    fs::remove_file(dir.join("entries.1.jsonl")).unwrap();
    symlink(&decoy, dir.join("entries.1.jsonl")).unwrap();
    assert!(matches!(
        verify_ledger(&dir, None),
        Err(LedgerError::Path(_))
    ));
}

#[cfg(unix)]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn appended_receipts_satisfy_rfc9162_inclusion_and_consistency(
        count in 1usize..=8,
        pretty_flags in prop::collection::vec(any::<bool>(), 8),
    ) {
        let scratch = ScratchDir::create("merci-ledger-prop", false).unwrap();
        let dir = scratch.path().join("ledger");
        let mut heads = vec![init_ledger(&dir).unwrap()];
        let mut receipts: Vec<Vec<u8>> = Vec::with_capacity(count);

        for i in 0..count {
            let bytes = sample_receipt_bytes((i + 1) as u8, "passed", "executed", pretty_flags[i]);
            let out = append_receipt_bytes(&dir, &bytes).unwrap();
            prop_assert_eq!(out.index, i as u64);
            prop_assert_eq!(out.head.size, (i + 1) as u64);
            if i == 0 {
                prop_assert!(out.consistency_proof.is_none());
            } else {
                let proof = out.consistency_proof.expect("non-empty consistency proof");
                let bundle = ConsistencyBundle {
                    schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
                    from: heads[i].clone(),
                    to: out.head.clone(),
                    proof,
                };
                verify_consistency_bundle(&bundle, Some(&heads[i]), Some(&out.head)).unwrap();
            }
            heads.push(out.head);
            receipts.push(bytes);
        }

        let latest = heads.last().unwrap();
        for prev in &heads {
            let report = verify_ledger(&dir, Some(prev)).unwrap();
            prop_assert_eq!(&report.head, latest);
            prop_assert_eq!(report.entries, count);
            prop_assert!(report.consistency_verified);
        }

        for (idx, raw) in receipts.iter().enumerate() {
            let inc = prove_inclusion(&dir, idx as u64).unwrap();
            let verified = verify_inclusion_bundle(raw, &inc, Some(latest)).unwrap();
            prop_assert_eq!(verified.index, idx as u64);
        }

        for (from_size, prev_head) in heads.iter().enumerate().take(count).skip(1) {
            let cons = prove_consistency(&dir, from_size as u64).unwrap();
            verify_consistency_bundle(&cons, Some(prev_head), Some(latest)).unwrap();
        }
    }
}

#[test]
fn parse_proof_bundles_rejects_duplicate_keys_and_wrong_schema() {
    let dup = br#"{"schema":"merci.ledger.inclusion_proof.v1","schema":"merci.ledger.inclusion_proof.v1"}"#;
    assert!(parse_inclusion_bundle(dup).is_err());
    assert!(parse_consistency_bundle(dup).is_err());

    let wrong_schema = serde_json::to_vec(&json!({
        "schema": "wrong.v1",
        "index": 0,
        "leaf_hash": hex64(1),
        "head": { "size": 1, "root": hex64(2) },
        "proof": []
    }))
    .unwrap();
    assert!(parse_inclusion_bundle(&wrong_schema).is_err());
}

#[test]
fn parse_checkpoint_enforces_schema_object_shape_and_bounds() {
    let empty = LedgerHead::empty();
    let valid = serde_json::to_vec(&json!({
        "schema": CHECKPOINT_SCHEMA,
        "size": 0,
        "root": empty.root,
    }))
    .unwrap();
    assert_eq!(parse_checkpoint_bytes(&valid).unwrap(), empty);

    // Positional array, duplicate keys, wrong schema (with control chars), and
    // non-canonical empty root are all rejected.
    let arr = serde_json::to_vec(&json!([CHECKPOINT_SCHEMA, 0, empty.root])).unwrap();
    assert!(parse_checkpoint_bytes(&arr).is_err());

    let dup = br#"{"schema":"merci.ledger.checkpoint.v1","schema":"merci.ledger.checkpoint.v1","size":0,"root":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}"#;
    assert!(parse_checkpoint_bytes(dup).is_err());

    let evil_schema = format!("evil\n\x1b[31m{}", "a".repeat(2048));
    let bad_schema = serde_json::to_vec(&json!({
        "schema": evil_schema,
        "size": 0,
        "root": empty.root,
    }))
    .unwrap();
    let err = parse_checkpoint_bytes(&bad_schema).unwrap_err().to_string();
    assert!(!err.contains('\n') && !err.contains('\x1b') && err.len() < 512);

    let bad_empty_root = serde_json::to_vec(&json!({
        "schema": CHECKPOINT_SCHEMA,
        "size": 0,
        "root": hex64(1),
    }))
    .unwrap();
    assert!(parse_checkpoint_bytes(&bad_empty_root).is_err());
}

#[cfg(unix)]
#[test]
fn checkpoint_ratchet_preflight_and_queries_enforce_invariants() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::create("merci-ledger-cp", false).unwrap();
    let dir = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp_file = cp_dir.join("ci.checkpoint.json");

    let h0 = init_ledger(&dir).unwrap();

    // Initial checkpoint at size 0.
    let c0 = write_checkpoint(&dir, &cp_file).unwrap();
    assert_eq!(c0.head, h0);
    assert!(c0.previous.is_none());
    assert!(!c0.ratcheted);
    assert_eq!(
        fs::metadata(&cp_file).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(read_checkpoint_file(&cp_file).unwrap(), h0);

    // Repeating at the same head succeeds without advancing.
    let c0_again = write_checkpoint(&dir, &cp_file).unwrap();
    assert_eq!(c0_again.head, h0);
    assert_eq!(c0_again.previous.as_ref(), Some(&h0));
    assert!(!c0_again.ratcheted);

    // Preflight accepts fresh run_id and rejects invalid hex.
    assert_eq!(preflight_append(&dir, &hex64(10)).unwrap().head(), &h0);
    assert!(matches!(
        preflight_append(&dir, "not-hex"),
        Err(LedgerError::InvalidInput(_))
    ));

    // Append passed, failed, and incomplete receipts.
    let r0 = sample_receipt_bytes(10, "passed", "executed", true);
    let r1 = sample_receipt_bytes(20, "failed", "failed", false);
    let r2 = sample_receipt_bytes(30, "incomplete", "skipped", true);
    let a0 = append_receipt_bytes(&dir, &r0).unwrap();
    let a1 = append_receipt_bytes(&dir, &r1).unwrap();
    let a2 = append_receipt_bytes(&dir, &r2).unwrap();

    // Preflight catches already-committed run_id and byte-exhausted generations early,
    // verified against an independently constructed minimal admissible receipt.
    assert!(matches!(
        preflight_append(&dir, &hex64(10)),
        Err(LedgerError::DuplicateRunId(_))
    ));
    let minimal_receipt = serde_json::to_vec(&json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(99),
        "base_head": hex40(1),
        "candidate_tree": hex40(2),
        "producer_sha256": hex64(3),
        "host_os": "a",
        "host_arch": "a",
        "manifest_sha256": hex64(4),
        "capture_manifest_sha256": "unused",
        "skip_lean": true,
        "skip_cache_get": true,
        "result": "failed",
        "steps": [{ "suite": "a", "check": "a", "outcome": "failed" }]
    }))
    .unwrap();
    let (minimal_canon, _) = admit_receipt(&minimal_receipt).unwrap();
    let minimal_line_len = (minimal_canon.as_bytes().len() + 1) as u64;
    assert_eq!(minimal_line_len, MIN_RECEIPT_LINE_BYTES);
    let entries_len = fs::metadata(dir.join("entries.3.jsonl")).unwrap().len();
    assert!(matches!(
        preflight_append_with_limit(&dir, &hex64(99), entries_len + minimal_line_len - 1),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(preflight_append_with_limit(&dir, &hex64(99), entries_len + minimal_line_len).is_ok());
    let pf_ok = preflight_append(&dir, &hex64(99)).unwrap();
    assert_eq!(pf_ok.head(), &a2.head);

    // Ratchet checkpoint from size 0 -> 3.
    let c3 = write_checkpoint(&dir, &cp_file).unwrap();
    assert_eq!(c3.head, a2.head);
    assert_eq!(c3.previous.as_ref(), Some(&h0));
    assert!(c3.ratcheted);
    assert_eq!(read_checkpoint_file(&cp_file).unwrap(), a2.head);

    // Equivocated or rolled-back ledger is refused by write_checkpoint without modifying cp_file.
    let forged = scratch.path().join("forged");
    init_ledger(&forged).unwrap();
    append_receipt_bytes(
        &forged,
        &sample_receipt_bytes(77, "passed", "executed", false),
    )
    .unwrap();
    append_receipt_bytes(&forged, &r1).unwrap();
    append_receipt_bytes(&forged, &r2).unwrap();
    assert!(matches!(
        write_checkpoint(&forged, &cp_file),
        Err(LedgerError::Proof(_))
    ));
    assert_eq!(read_checkpoint_file(&cp_file).unwrap(), a2.head);

    let shorter = scratch.path().join("shorter");
    init_ledger(&shorter).unwrap();
    append_receipt_bytes(&shorter, &r0).unwrap();
    assert!(matches!(
        write_checkpoint(&shorter, &cp_file),
        Err(LedgerError::Proof(_))
    ));
    assert_eq!(read_checkpoint_file(&cp_file).unwrap(), a2.head);

    // Checkpoint path inside ledger directory, symlinked checkpoint, trailing slash,
    // or non-private parent directory are all refused.
    assert!(matches!(
        write_checkpoint(&dir, &dir.join("cp.json")),
        Err(LedgerError::Path(_))
    ));
    let sym_cp = cp_dir.join("sym.json");
    symlink(&cp_file, &sym_cp).unwrap();
    assert!(matches!(
        write_checkpoint(&dir, &sym_cp),
        Err(LedgerError::Path(_))
    ));
    assert!(matches!(
        write_checkpoint(&dir, &PathBuf::from(format!("{}/", cp_file.display()))),
        Err(LedgerError::Path(_))
    ));
    let wide_dir = scratch.path().join("wide-cp");
    fs::create_dir(&wide_dir).unwrap();
    fs::set_permissions(&wide_dir, fs::Permissions::from_mode(0o750)).unwrap();
    assert!(matches!(
        write_checkpoint(&dir, &wide_dir.join("cp.json")),
        Err(LedgerError::Path(_))
    ));

    // list_entries supports disposition filtering and latest-N limit in ascending order.
    let all = list_entries(&dir, None, None).unwrap();
    assert_eq!(all.total_entries, 3);
    assert_eq!(all.entries.len(), 3);
    assert_eq!(all.entries[0].result, ReceiptDisposition::Passed);
    assert_eq!(all.entries[1].result, ReceiptDisposition::Failed);
    assert_eq!(all.entries[2].result, ReceiptDisposition::Incomplete);

    let only_failed = list_entries(&dir, Some(ReceiptDisposition::Failed), None).unwrap();
    assert_eq!(only_failed.total_entries, 3);
    assert_eq!(only_failed.entries.len(), 1);
    assert_eq!(only_failed.entries[0].index, 1);

    let latest_two = list_entries(&dir, None, Some(2)).unwrap();
    assert_eq!(
        latest_two
            .entries
            .iter()
            .map(|e| e.index)
            .collect::<Vec<_>>(),
        vec![1, 2]
    );

    // get_entry retrieves by index and run_id with exact canonical JSON matching inclusion proof.
    let by_idx = get_entry(&dir, &EntrySelector::Index(0)).unwrap();
    let by_id = get_entry(&dir, &EntrySelector::RunId(hex64(10))).unwrap();
    assert_eq!(by_idx, by_id);
    assert_eq!(by_idx.summary.leaf_hash, a0.leaf_hash);
    assert_eq!(by_idx.head, a2.head);
    let inc0 = prove_inclusion(&dir, 0).unwrap();
    verify_inclusion_bundle(by_idx.canonical_json.as_bytes(), &inc0, Some(&a2.head)).unwrap();

    // Missing index, missing run_id, and malformed run_id are rejected.
    assert!(matches!(
        get_entry(&dir, &EntrySelector::Index(3)),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        get_entry(&dir, &EntrySelector::RunId(hex64(88))),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        get_entry(&dir, &EntrySelector::RunId("bad".to_owned())),
        Err(LedgerError::InvalidInput(_))
    ));
    let _ = a1;
}

#[cfg(unix)]
#[test]
fn preflight_replacement_ancestor_containment_and_initial_checkpoint_no_clobber() {
    use nix::sys::stat::fstat;
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::create("merci-ledger-hard", false).unwrap();

    // 1. Replacing OR deleting-and-recreating a preflighted ledger directory
    // is rejected by `append_receipt_bytes_checked` because `PreflightLedger`
    // holds a live descriptor to the original directory inode.
    let live = scratch.path().join("live");
    let backup = scratch.path().join("backup");
    let decoy = scratch.path().join("decoy");
    init_ledger(&live).unwrap();
    init_ledger(&decoy).unwrap();
    let r0 = sample_receipt_bytes(1, "passed", "executed", false);
    let r1 = sample_receipt_bytes(2, "passed", "executed", false);
    append_receipt_bytes(&live, &r0).unwrap();

    let preflight = preflight_append(&live, &hex64(2)).unwrap();
    fs::rename(&live, &backup).unwrap();
    fs::rename(&decoy, &live).unwrap();
    assert!(matches!(
        append_receipt_bytes_checked(&preflight, &r1),
        Err(LedgerError::Path(_))
    ));
    // Decoy ledger was NOT modified.
    assert_eq!(verify_ledger(&live, None).unwrap().entries, 0);

    // Deleting and recreating an initially empty ledger at the same path while
    // `PreflightLedger` holds its live fd is also rejected (no inode reuse).
    let recreated = scratch.path().join("recreated");
    init_ledger(&recreated).unwrap();
    let pf_recreated = preflight_append(&recreated, &hex64(1)).unwrap();
    fs::remove_dir_all(&recreated).unwrap();
    init_ledger(&recreated).unwrap();
    assert!(matches!(
        append_receipt_bytes_checked(&pf_recreated, &r0),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(verify_ledger(&recreated, None).unwrap().entries, 0);

    // Relocating the original ledger (preserving its exact inode and head!)
    // beneath an ignored checkout directory and redirecting an ancestor symlink
    // of its original pathname is caught under the final exclusive lock.
    let checkout = scratch.path().join("checkout");
    let ignored_dir = checkout.join("ignored");
    let holder = scratch.path().join("holder");
    fs::create_dir_all(&ignored_dir).unwrap();
    fs::create_dir_all(&holder).unwrap();
    let moved_ledger = holder.join("led");
    init_ledger(&moved_ledger).unwrap();
    append_receipt_bytes(&moved_ledger, &r0).unwrap();
    let mut pf_moved = preflight_append(&moved_ledger, &hex64(2)).unwrap();
    pf_moved.ensure_outside(&checkout).unwrap();
    fs::rename(&moved_ledger, ignored_dir.join("led")).unwrap();
    fs::remove_dir(&holder).unwrap();
    symlink(&ignored_dir, &holder).unwrap();
    assert!(matches!(
        append_receipt_bytes_checked(&pf_moved, &r1),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(
        verify_ledger(&ignored_dir.join("led"), None)
            .unwrap()
            .entries,
        1
    );

    // Restoring original ledger and rewriting its history in-place (same dir
    // inode, forked head) is rejected as a proof violation.
    fs::rename(&live, &decoy).unwrap();
    fs::rename(&backup, &live).unwrap();
    let r_alt = sample_receipt_bytes(99, "passed", "executed", false);
    let forged_tmp = scratch.path().join("forged-tmp");
    init_ledger(&forged_tmp).unwrap();
    append_receipt_bytes(&forged_tmp, &r_alt).unwrap();
    fs::copy(
        forged_tmp.join("entries.1.jsonl"),
        live.join("entries.1.jsonl"),
    )
    .unwrap();
    fs::copy(forged_tmp.join("head.json"), live.join("head.json")).unwrap();
    assert!(matches!(
        append_receipt_bytes_checked(&preflight, &r1),
        Err(LedgerError::Proof(_))
    ));

    // 2. Pinned fd ancestor walk catches nested subdirectories inside the ledger
    // AND remains immune even when an ancestor symlink is redirected after open.
    let nested = decoy.join("sub");
    fs::create_dir(&nested).unwrap();
    fs::set_permissions(&nested, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(
        write_checkpoint(&decoy, &nested.join("cp.json")),
        Err(LedgerError::Path(_))
    ));

    let outside = scratch.path().join("outside");
    fs::create_dir(&outside).unwrap();
    fs::set_permissions(&outside, fs::Permissions::from_mode(0o700)).unwrap();
    let alias = scratch.path().join("alias");
    symlink(&nested, &alias).unwrap();
    let pinned_alias_fd = open_parent_dir(&alias).unwrap();
    // Redirect `alias` to `outside` AFTER opening `pinned_alias_fd`.
    fs::remove_file(&alias).unwrap();
    symlink(&outside, &alias).unwrap();
    let decoy_fd = open_parent_dir(&decoy).unwrap();
    let decoy_stat = fstat(&decoy_fd).unwrap();
    assert!(
        is_same_or_descendant_fd(
            &pinned_alias_fd,
            decoy_stat.st_dev as u64,
            decoy_stat.st_ino as u64,
            "alias",
        )
        .unwrap(),
        "pinned fd ancestor walk must still detect containment inside decoy after symlink redirection"
    );

    // 3. Initial checkpoint creation uses no-replace `linkat`: if an uncoordinated
    // writer creates the target file before commit, `write_checkpoint` fails and
    // leaves the concurrently created file completely intact.
    let target = outside.join("race.checkpoint.json");
    assert!(matches!(
        write_checkpoint_inner(&decoy, &target, CheckpointFault::CreateTargetBeforeCommit),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(fs::read(&target).unwrap(), b"precious-receipt");
}

#[cfg(unix)]
#[test]
fn sync_and_diff_replicate_suffixes_detect_forks_and_recover_from_crash() {
    let scratch = ScratchDir::create("merci-ledger-sync", false).unwrap();
    let src = scratch.path().join("src");
    let dst = scratch.path().join("dst");
    let forked = scratch.path().join("forked");
    init_ledger(&src).unwrap();
    init_ledger(&dst).unwrap();
    init_ledger(&forked).unwrap();

    let receipts: Vec<Vec<u8>> = (1u8..=5)
        .map(|i| sample_receipt_bytes(i, "passed", "executed", i % 2 == 0))
        .collect();
    for r in &receipts[..3] {
        append_receipt_bytes(&src, r).unwrap();
    }

    // Initial diff: target extends empty base by 3 entries.
    let d0 = diff_ledgers(&dst, &src).unwrap();
    assert_eq!(d0.relation, LedgerRelation::TargetExtendsBase);
    assert_eq!(d0.common_prefix_entries, 0);
    assert_eq!(d0.ahead_entries.len(), 3);
    assert!(d0.behind_entries.is_empty());
    assert!(d0.first_divergent_index.is_none());

    // Initial sync into empty dst copies 3 entries.
    let s0 = sync_ledger(&src, &dst).unwrap();
    assert_eq!(s0.entries_copied, 3);
    assert_eq!(s0.previous_head, LedgerHead::empty());
    assert!(s0.consistency_proof.is_none());
    assert_eq!(verify_ledger(&dst, Some(&s0.head)).unwrap().entries, 3);

    // Identical ledgers diff as Equal and sync as no-op.
    assert_eq!(
        diff_ledgers(&dst, &src).unwrap().relation,
        LedgerRelation::Equal
    );
    assert_eq!(
        diff_ledgers(&src, &src).unwrap().relation,
        LedgerRelation::Equal
    );
    let noop = sync_ledger(&src, &dst).unwrap();
    assert_eq!(noop.entries_copied, 0);
    assert!(noop.consistency_proof.is_none());

    // Append 2 more entries to src, check bidirectional diff, then inject crash
    // before sync head commit and verify deterministic recovery.
    for r in &receipts[3..] {
        append_receipt_bytes(&src, r).unwrap();
    }
    let d_ahead = diff_ledgers(&dst, &src).unwrap();
    assert_eq!(d_ahead.relation, LedgerRelation::TargetExtendsBase);
    assert_eq!(d_ahead.common_prefix_entries, 3);
    assert_eq!(d_ahead.ahead_entries.len(), 2);
    assert!(d_ahead.consistency_proof.is_some());

    let d_behind = diff_ledgers(&src, &dst).unwrap();
    assert_eq!(d_behind.relation, LedgerRelation::BaseExtendsTarget);
    assert_eq!(d_behind.common_prefix_entries, 3);
    assert_eq!(d_behind.behind_entries.len(), 2);
    assert!(d_behind.consistency_proof.is_some());

    // Crash before head commit leaves dst intact at size 3.
    assert!(sync_ledger_inner(&src, &dst, SyncFault::StopBeforeHeadCommit).is_err());
    assert_eq!(verify_ledger(&dst, Some(&s0.head)).unwrap().entries, 3);

    // Crash immediately AFTER head.json rename and BEFORE sync_dir / unlink leaves
    // head at size 5 with orphaned entries.3.jsonl; equal-head retry executes the
    // durability barrier (propagating any sync_dir failure) and reclaims orphans.
    assert!(sync_ledger_inner(&src, &dst, SyncFault::StopAfterHeadRename).is_err());
    assert!(dst.join("entries.3.jsonl").is_file());
    assert!(dst.join("entries.5.jsonl").is_file());
    assert!(matches!(
        sync_ledger_inner(&src, &dst, SyncFault::FailEqualHeadSync),
        Err(LedgerError::Io { .. })
    ));
    assert!(
        dst.join("entries.3.jsonl").is_file(),
        "superseded generation must not be unlinked before sync_dir succeeds"
    );
    let retry_eq = sync_ledger(&src, &dst).unwrap();
    assert_eq!(retry_eq.entries_copied, 0);
    assert_eq!(retry_eq.head.size, 5);
    assert!(!dst.join("entries.3.jsonl").exists());
    assert!(dst.join("entries.5.jsonl").is_file());

    // Also test clean multi-entry sync from size 3 -> 5 on a fresh mirror and
    // verify the returned RFC 9162 consistency proof.
    let mirror = scratch.path().join("mirror");
    init_ledger(&mirror).unwrap();
    for r in &receipts[..3] {
        append_receipt_bytes(&mirror, r).unwrap();
    }
    let s1 = sync_ledger(&src, &mirror).unwrap();
    assert_eq!(s1.entries_copied, 2);
    assert_eq!(s1.previous_head, s0.head);
    assert_eq!(s1.head.size, 5);
    assert!(!mirror.join("entries.3.jsonl").exists());
    assert!(mirror.join("entries.5.jsonl").is_file());
    let proof_bundle = ConsistencyBundle {
        schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
        from: s1.previous_head.clone(),
        to: s1.head.clone(),
        proof: s1.consistency_proof.expect("non-empty consistency proof"),
    };
    verify_consistency_bundle(&proof_bundle, Some(&s0.head), Some(&s1.head)).unwrap();

    // Rollback (shorter src -> longer dst) is refused.
    let shorter = scratch.path().join("shorter");
    init_ledger(&shorter).unwrap();
    append_receipt_bytes(&shorter, &receipts[0]).unwrap();
    assert!(matches!(
        sync_ledger(&shorter, &dst),
        Err(LedgerError::Proof(_))
    ));

    // Fork at index 1 is detected by diff and refused in both directions by sync.
    append_receipt_bytes(&forked, &receipts[0]).unwrap();
    append_receipt_bytes(
        &forked,
        &sample_receipt_bytes(99, "passed", "executed", false),
    )
    .unwrap();
    let d_fork = diff_ledgers(&dst, &forked).unwrap();
    assert_eq!(d_fork.relation, LedgerRelation::Diverged);
    assert_eq!(d_fork.common_prefix_entries, 1);
    assert_eq!(d_fork.first_divergent_index, Some(1));
    assert_eq!(d_fork.behind_entries.len(), 4);
    assert_eq!(d_fork.ahead_entries.len(), 1);
    assert!(d_fork.consistency_proof.is_none());
    assert!(matches!(
        sync_ledger(&forked, &dst),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        sync_ledger(&dst, &forked),
        Err(LedgerError::Proof(_))
    ));

    // Self-sync and nested-directory sync are refused.
    assert!(matches!(sync_ledger(&src, &src), Err(LedgerError::Path(_))));
    let nested = src.join("nested-ledger");
    init_ledger(&nested).unwrap();
    assert!(matches!(
        sync_ledger(&src, &nested),
        Err(LedgerError::Path(_))
    ));
    assert!(matches!(
        sync_ledger(&nested, &src),
        Err(LedgerError::Path(_))
    ));
}

#[cfg(unix)]
#[test]
fn load_snapshot_and_publish_ledger_site_enforce_invariants() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::create("merci-ledger-snap", false).unwrap();
    let dir = scratch.path().join("ledger");
    let h0 = init_ledger(&dir).unwrap();

    let r0 = sample_receipt_bytes(1, "passed", "executed", false);
    let r1 = sample_receipt_bytes(2, "failed", "failed", true);
    let a0 = append_receipt_bytes(&dir, &r0).unwrap();
    let a1 = append_receipt_bytes(&dir, &r1).unwrap();

    // Snapshot without checkpoint verifies integrity and returns full step records.
    let snap = load_snapshot(&dir, None).unwrap();
    assert_eq!(snap.head, a1.head);
    assert!(!snap.consistency_verified);
    assert_eq!(snap.entries.len(), 2);
    assert_eq!(snap.entries[0].run_id, hex64(1));
    assert_eq!(snap.entries[0].result, ReceiptDisposition::Passed);
    assert_eq!(snap.entries[0].steps.len(), 1);
    assert_eq!(snap.entries[0].steps[0].outcome, StepOutcome::Executed);
    assert_eq!(snap.entries[1].result, ReceiptDisposition::Failed);
    assert_eq!(snap.entries[1].steps[0].outcome, StepOutcome::Failed);

    // Snapshot with valid earlier checkpoint verifies append-only consistency.
    let snap_checked = load_snapshot(&dir, Some(&a0.head)).unwrap();
    assert!(snap_checked.consistency_verified);
    assert_eq!(snap_checked.entries, snap.entries);
    assert!(load_snapshot(&dir, Some(&h0)).unwrap().consistency_verified);

    // Snapshot with forged earlier head fails with Proof error.
    let forged_head = LedgerHead {
        size: 1,
        root: hex64(0xee),
    };
    assert!(matches!(
        load_snapshot(&dir, Some(&forged_head)),
        Err(LedgerError::Proof(_))
    ));

    let dummy_render = |_s: &LedgerSnapshot| {
        vec![
            (
                wills::RelPath::new("index.html").unwrap(),
                "<h1>ok</h1>\n".to_owned(),
            ),
            (
                wills::RelPath::new("ledger.json").unwrap(),
                "{}\n".to_owned(),
            ),
        ]
    };

    // Publishing to a new sibling directory creates `.merci-site` and rendered files.
    let sibling_new = scratch.path().join("site-out");
    let first = publish_ledger_site(&dir, &sibling_new, None, dummy_render).unwrap();
    assert_eq!(first.snapshot.head, a1.head);
    assert!(first.removed.is_empty());
    assert!(sibling_new.join(".merci-site").is_file());
    assert_eq!(
        fs::read_to_string(sibling_new.join("index.html")).unwrap(),
        "<h1>ok</h1>\n"
    );

    // Refreshing removes stale regular files and keeps `.merci-site`.
    fs::write(sibling_new.join("stale.html"), "old").unwrap();
    let refreshed = publish_ledger_site(&dir, &sibling_new, None, dummy_render).unwrap();
    assert_eq!(refreshed.removed, vec!["stale.html".to_owned()]);
    assert!(!sibling_new.join("stale.html").exists());

    // Refuses a populated non-site directory without deleting its files.
    let user_dir = scratch.path().join("user-files");
    fs::create_dir(&user_dir).unwrap();
    fs::write(user_dir.join("notes.txt"), "keep").unwrap();
    assert!(matches!(
        publish_ledger_site(&dir, &user_dir, None, dummy_render),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(
        fs::read_to_string(user_dir.join("notes.txt")).unwrap(),
        "keep"
    );

    // Refuses same dir, nested dir inside ledger, ancestor containing ledger,
    // `..` after a missing component targeting ledger or marked ancestor, and symlinks.
    fs::write(scratch.path().join(".merci-site"), "marked ancestor\n").unwrap();
    for bad_out in [
        dir.clone(),
        dir.join("sub/site"),
        scratch.path().to_path_buf(),
        scratch.path().join("missing/../ledger/site"),
        scratch.path().join("missing/../ledger"),
        scratch.path().join("missing/.."),
    ] {
        assert!(
            matches!(
                publish_ledger_site(&dir, &bad_out, None, dummy_render),
                Err(LedgerError::Path(_))
            ),
            "expected refusal for {}",
            bad_out.display()
        );
    }
    assert!(!scratch.path().join("missing").exists());

    let sym_out = scratch.path().join("sym-out");
    symlink(&sibling_new, &sym_out).unwrap();
    assert!(matches!(
        publish_ledger_site(&dir, &sym_out, None, dummy_render),
        Err(LedgerError::Path(_))
    ));
    assert!(matches!(
        publish_ledger_site(&dir, &sym_out.join("."), None, dummy_render),
        Err(LedgerError::Path(_))
    ));
    let dangling = scratch.path().join("dangling");
    symlink(scratch.path().join("does-not-exist"), &dangling).unwrap();
    assert!(matches!(
        publish_ledger_site(&dir, &dangling.join("site"), None, dummy_render),
        Err(LedgerError::Path(_))
    ));

    // Refuses a valid checkpoint inside an existing `.merci-site` output
    // directory (both directly and in a subdirectory), preserving both the
    // checkpoint and prior site files.
    let cp_dir = scratch.path().join("cp-private");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp_src = cp_dir.join("checkpoint.json");
    write_checkpoint(&dir, &cp_src).unwrap();
    let cp_bytes = fs::read(&cp_src).unwrap();

    let cp_in_site = sibling_new.join("checkpoint.json");
    fs::write(&cp_in_site, &cp_bytes).unwrap();
    fs::write(sibling_new.join("index.html"), "PRIOR-SITE").unwrap();
    assert!(matches!(
        publish_ledger_site(&dir, &sibling_new, Some(&cp_in_site), dummy_render),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(fs::read(&cp_in_site).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(sibling_new.join("index.html")).unwrap(),
        "PRIOR-SITE"
    );
    fs::remove_file(&cp_in_site).unwrap();

    let nested_cp_dir = sibling_new.join("anchors");
    fs::create_dir(&nested_cp_dir).unwrap();
    let nested_cp = nested_cp_dir.join("checkpoint.json");
    fs::write(&nested_cp, &cp_bytes).unwrap();
    assert!(matches!(
        publish_ledger_site(&dir, &sibling_new, Some(&nested_cp), dummy_render),
        Err(LedgerError::Path(_))
    ));
    assert_eq!(fs::read(&nested_cp).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(sibling_new.join("index.html")).unwrap(),
        "PRIOR-SITE"
    );

    // Intermediate symlink swap DURING render cannot redirect publication into
    // the ledger (both for an existing output dir and a not-yet-created one).
    let safe_parent = scratch.path().join("safe-parent");
    fs::create_dir(&safe_parent).unwrap();
    let safe_existing = safe_parent.join("existing");
    fs::create_dir(&safe_existing).unwrap();
    let via = scratch.path().join("via");
    symlink(&safe_parent, &via).unwrap();

    // Case 1: existing output directory via intermediate symlink swapped to ledger during render.
    let via_existing = via.join("existing");
    publish_ledger_site(&dir, &via_existing, None, |_| {
        fs::remove_file(&via).unwrap();
        symlink(&dir, &via).unwrap();
        vec![(
            wills::RelPath::new("index.html").unwrap(),
            "PINNED-EXISTING".to_owned(),
        )]
    })
    .unwrap();
    assert_eq!(
        fs::read_to_string(safe_existing.join("index.html")).unwrap(),
        "PINNED-EXISTING"
    );
    assert!(!dir.join("existing").exists());
    assert!(!dir.join("index.html").exists());

    // Case 2: missing output directory via intermediate symlink swapped to ledger during render.
    fs::remove_file(&via).unwrap();
    symlink(&safe_parent, &via).unwrap();
    let via_missing = via.join("created-after-render");
    publish_ledger_site(&dir, &via_missing, None, |_| {
        fs::remove_file(&via).unwrap();
        symlink(&dir, &via).unwrap();
        vec![(
            wills::RelPath::new("index.html").unwrap(),
            "PINNED-MISSING".to_owned(),
        )]
    })
    .unwrap();
    assert_eq!(
        fs::read_to_string(safe_parent.join("created-after-render/index.html")).unwrap(),
        "PINNED-MISSING"
    );
    assert!(!dir.join("created-after-render").exists());

    // Case 3: moving the pinned output directory itself into the ledger during
    // render is caught by the pre-commit pinned-descriptor recheck.
    let movable_site = scratch.path().join("movable-site");
    fs::create_dir(&movable_site).unwrap();
    let moved_into_ledger = dir.join("moved-site");
    let move_res = publish_ledger_site(&dir, &movable_site, None, |_| {
        fs::rename(&movable_site, &moved_into_ledger).unwrap();
        vec![(
            wills::RelPath::new("index.html").unwrap(),
            "SHOULD-NOT-WRITE".to_owned(),
        )]
    });
    assert!(matches!(move_res, Err(LedgerError::Path(_))));
    assert!(!moved_into_ledger.join("index.html").exists());
    assert!(!moved_into_ledger.join(".merci-site").exists());
    fs::remove_dir(&moved_into_ledger).unwrap();

    // Ledger remains completely intact after all adversarial attempts.
    assert_eq!(verify_ledger(&dir, Some(&a1.head)).unwrap().entries, 2);
}

#[cfg(unix)]
#[test]
fn publish_ledger_site_atomic_swap_faults_ownership_races_checkpoint_moves_and_tree_cleanup() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::create("merci-ledger-site-hardening", false).unwrap();
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();
    let a0 =
        append_receipt_bytes(&dir, &sample_receipt_bytes(1, "passed", "executed", false)).unwrap();

    let cp_dir = scratch.path().join("cp");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp = cp_dir.join("anchor.checkpoint.json");
    write_checkpoint(&dir, &cp).unwrap();
    let cp_bytes = fs::read(&cp).unwrap();

    let gen1 = |_s: &LedgerSnapshot| {
        vec![
            (
                wills::RelPath::new("index.html").unwrap(),
                "GEN1-HTML".to_owned(),
            ),
            (
                wills::RelPath::new("ledger.json").unwrap(),
                "GEN1-JSON".to_owned(),
            ),
        ]
    };
    let gen2 = |_s: &LedgerSnapshot| {
        vec![
            (
                wills::RelPath::new("index.html").unwrap(),
                "GEN2-HTML".to_owned(),
            ),
            (
                wills::RelPath::new("ledger.json").unwrap(),
                "GEN2-JSON".to_owned(),
            ),
        ]
    };

    // 1. Whole-site atomicity: failure between file installations leaves prior
    //    generation completely intact (no mixed GEN2-HTML + GEN1-JSON) and
    //    leaves no `.staging-*` directories behind.
    let site = scratch.path().join("site");
    publish_ledger_site(&dir, &site, Some(&cp), gen1).unwrap();
    let mid_fail = publish_ledger_site_inner(
        &dir,
        &site,
        Some(&cp),
        gen2,
        PublishSiteFault::FailAfterFirstFile,
    );
    assert!(matches!(mid_fail, Err(LedgerError::Io { .. })));
    assert_eq!(
        fs::read_to_string(site.join("index.html")).unwrap(),
        "GEN1-HTML"
    );
    assert_eq!(
        fs::read_to_string(site.join("ledger.json")).unwrap(),
        "GEN1-JSON"
    );
    let staging_leftovers: Vec<_> = fs::read_dir(scratch.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with(".site.staging-")
        })
        .collect();
    assert!(staging_leftovers.is_empty());

    // 2. Crash recovery after retiring the prior generation: no mixed
    //    generation exists, and the next publish recovers retired/staging
    //    leftovers and atomically installs GEN2.
    let after_retire = publish_ledger_site_inner(
        &dir,
        &site,
        Some(&cp),
        gen2,
        PublishSiteFault::StopAfterRetire,
    );
    assert!(matches!(after_retire, Err(LedgerError::Io { .. })));
    assert!(
        !site.exists(),
        "retired site must not be partially populated"
    );
    let recovered = publish_ledger_site(&dir, &site, Some(&cp), gen2).unwrap();
    assert_eq!(recovered.snapshot.head, a0.head);
    assert_eq!(
        fs::read_to_string(site.join("index.html")).unwrap(),
        "GEN2-HTML"
    );
    assert_eq!(
        fs::read_to_string(site.join("ledger.json")).unwrap(),
        "GEN2-JSON"
    );
    let any_leftovers: Vec<_> = fs::read_dir(scratch.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            let n = e.file_name();
            let s = n.to_string_lossy();
            s.starts_with(".site.staging-") || s.starts_with(".site.retired-")
        })
        .collect();
    assert!(any_leftovers.is_empty());

    // 3. Ownership race A: an initially empty unmarked output directory gains
    //    an unrelated file during `render()` -> publication is refused and the
    //    file is preserved without creating `.merci-site`.
    let empty_out = scratch.path().join("initially-empty");
    fs::create_dir(&empty_out).unwrap();
    let gained_file = empty_out.join("user-note.txt");
    let race_a = publish_ledger_site(&dir, &empty_out, None, |_| {
        fs::write(&gained_file, "do-not-delete").unwrap();
        vec![(wills::RelPath::new("index.html").unwrap(), "NEW".to_owned())]
    });
    assert!(matches!(race_a, Err(LedgerError::Path(_))));
    assert_eq!(fs::read_to_string(&gained_file).unwrap(), "do-not-delete");
    assert!(!empty_out.join(".merci-site").exists());

    // 4. Ownership race B: `.merci-site` is removed from a previously marked
    //    output directory during `render()` -> publication is refused and
    //    existing files remain untouched.
    let unmarked_race = scratch.path().join("marker-removed");
    publish_ledger_site(&dir, &unmarked_race, None, gen1).unwrap();
    let race_b = publish_ledger_site(&dir, &unmarked_race, None, |_| {
        fs::remove_file(unmarked_race.join(".merci-site")).unwrap();
        vec![(wills::RelPath::new("index.html").unwrap(), "NEW".to_owned())]
    });
    assert!(matches!(race_b, Err(LedgerError::Path(_))));
    assert_eq!(
        fs::read_to_string(unmarked_race.join("index.html")).unwrap(),
        "GEN1-HTML"
    );

    // 5. Moving the pinned checkpoint file into an existing marked output
    //    directory during `render()` is refused and preserves the checkpoint.
    let cp_move_site = scratch.path().join("cp-move-site");
    publish_ledger_site(&dir, &cp_move_site, None, gen1).unwrap();
    let movable_cp = cp_dir.join("movable.checkpoint.json");
    fs::write(&movable_cp, &cp_bytes).unwrap();
    let moved_into_site = cp_move_site.join("moved-anchor.json");
    let move_res = publish_ledger_site(&dir, &cp_move_site, Some(&movable_cp), |_| {
        fs::rename(&movable_cp, &moved_into_site).unwrap();
        vec![(wills::RelPath::new("index.html").unwrap(), "NEW".to_owned())]
    });
    assert!(matches!(move_res, Err(LedgerError::Path(_))));
    assert_eq!(fs::read(&moved_into_site).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(cp_move_site.join("index.html")).unwrap(),
        "GEN1-HTML"
    );

    // 6. Hard-linking the pinned checkpoint file into an existing marked output
    //    directory during `render()` is refused and preserves both links.
    let cp_link_site = scratch.path().join("cp-link-site");
    publish_ledger_site(&dir, &cp_link_site, None, gen1).unwrap();
    let linked_into_site = cp_link_site.join("linked-anchor.json");
    let link_res = publish_ledger_site(&dir, &cp_link_site, Some(&cp), |_| {
        fs::hard_link(&cp, &linked_into_site).unwrap();
        vec![(wills::RelPath::new("index.html").unwrap(), "NEW".to_owned())]
    });
    assert!(matches!(link_res, Err(LedgerError::Path(_))));
    assert_eq!(fs::read(&cp).unwrap(), cp_bytes);
    assert_eq!(fs::read(&linked_into_site).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(cp_link_site.join("index.html")).unwrap(),
        "GEN1-HTML"
    );

    // 7. Complete tree cleanup: replacing a marked site that contains nested
    //    subdirectories (`projects/demo/...`) and symlinks removes all stale
    //    nested files and symlinks without following symlinks to external files.
    let nested_site = scratch.path().join("nested-site");
    publish_ledger_site(&dir, &nested_site, None, gen1).unwrap();
    fs::create_dir_all(nested_site.join("projects/demo")).unwrap();
    fs::write(nested_site.join("projects/demo/index.html"), "old project").unwrap();
    fs::write(nested_site.join("projects/demo/status.json"), "{}").unwrap();
    let outside_secret = scratch.path().join("outside-secret.txt");
    fs::write(&outside_secret, "precious").unwrap();
    symlink(&outside_secret, nested_site.join("live-link")).unwrap();
    symlink(
        scratch.path().join("nowhere"),
        nested_site.join("dangling-link"),
    )
    .unwrap();

    let cleaned = publish_ledger_site(&dir, &nested_site, Some(&cp), gen2).unwrap();
    assert!(
        cleaned
            .removed
            .contains(&"projects/demo/index.html".to_owned())
    );
    assert!(
        cleaned
            .removed
            .contains(&"projects/demo/status.json".to_owned())
    );
    assert!(cleaned.removed.contains(&"live-link".to_owned()));
    assert!(cleaned.removed.contains(&"dangling-link".to_owned()));

    let mut remaining: Vec<String> = fs::read_dir(&nested_site)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    remaining.sort();
    assert_eq!(remaining, vec![".merci-site", "index.html", "ledger.json"]);
    assert_eq!(fs::read_to_string(&outside_secret).unwrap(), "precious");

    // 8. A valid ledger whose own directory name matches the sibling staging
    //    convention (`.site.staging-123-0`) and contains a `.merci-site` file
    //    must NEVER be treated as a leftover or deleted when publishing `site`.
    let named_like_staging = scratch.path().join(".named-out.staging-123-0");
    init_ledger(&named_like_staging).unwrap();
    let named_a0 = append_receipt_bytes(
        &named_like_staging,
        &sample_receipt_bytes(7, "passed", "executed", false),
    )
    .unwrap();
    let fake_marker = named_like_staging.join(".merci-site");
    fs::write(&fake_marker, "coincidental marker\n").unwrap();
    fs::set_permissions(&fake_marker, fs::Permissions::from_mode(0o600)).unwrap();
    let named_out = scratch.path().join("named-out");
    publish_ledger_site(&named_like_staging, &named_out, None, gen1).unwrap();
    assert_eq!(
        verify_ledger(&named_like_staging, Some(&named_a0.head))
            .unwrap()
            .entries,
        1
    );
    assert!(fake_marker.is_file());

    // 9. Moving the pinned checkpoint into the staging directory before final
    //    revalidation fails cleanly, and `StagedSiteDir::drop` preserves the
    //    checkpoint instead of deleting it during unwind.
    let cp_stage_site = scratch.path().join("cp-stage-site");
    publish_ledger_site(&dir, &cp_stage_site, None, gen1).unwrap();
    let cp_stage_file = cp_dir.join("stage-anchor.checkpoint.json");
    fs::write(&cp_stage_file, &cp_bytes).unwrap();
    let stage_cp_res = publish_ledger_site_inner(
        &dir,
        &cp_stage_site,
        Some(&cp_stage_file),
        gen2,
        PublishSiteFault::MoveCheckpointIntoStaging,
    );
    assert!(matches!(stage_cp_res, Err(LedgerError::Path(_))));
    let preserved_in_staging: Vec<_> = fs::read_dir(scratch.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with(".cp-stage-site.staging-")
        })
        .map(|e| e.path().join("moved-anchor.json"))
        .filter(|p| p.is_file())
        .collect();
    assert_eq!(
        preserved_in_staging.len(),
        1,
        "checkpoint moved into staging must survive StagedSiteDir unwind"
    );
    assert_eq!(fs::read(&preserved_in_staging[0]).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(cp_stage_site.join("index.html")).unwrap(),
        "GEN1-HTML"
    );

    // 10. Substituting `staging_name` or `leaf_name` during staging is caught
    //     by pre-swap identity revalidation without deleting the substituted dir.
    let sub_stage_site = scratch.path().join("sub-stage");
    publish_ledger_site(&dir, &sub_stage_site, None, gen1).unwrap();
    let sub_stage_res = publish_ledger_site_inner(
        &dir,
        &sub_stage_site,
        None,
        gen2,
        PublishSiteFault::SubstituteStaging,
    );
    assert!(matches!(sub_stage_res, Err(LedgerError::Path(_))));
    assert_eq!(
        fs::read_to_string(sub_stage_site.join("index.html")).unwrap(),
        "GEN1-HTML"
    );
    let substituted_stage_dirs: Vec<_> = fs::read_dir(scratch.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with(".sub-stage.staging-")
        })
        .collect();
    assert_eq!(
        substituted_stage_dirs.len(),
        1,
        "substituted directory at staging_name must not be deleted on unwind"
    );

    let sub_dest_site = scratch.path().join("sub-dest");
    publish_ledger_site(&dir, &sub_dest_site, None, gen1).unwrap();
    let sub_dest_res = publish_ledger_site_inner(
        &dir,
        &sub_dest_site,
        None,
        gen2,
        PublishSiteFault::SubstituteDestination,
    );
    assert!(matches!(sub_dest_res, Err(LedgerError::Path(_))));
    // The substituted empty directory at `sub-dest` was NOT overwritten or retired.
    assert!(sub_dest_site.is_dir());
    assert!(!sub_dest_site.join("index.html").exists());
    assert!(
        scratch
            .path()
            .join(".sub-dest.aside-dest/index.html")
            .is_file()
    );

    // 11. Refreshing a private 0700 output directory preserves 0700 directory
    //     and 0600 file permissions even under a normal 022 umask; refreshing a
    //     0755 output directory preserves 0755/0644 permissions.
    let private_site = scratch.path().join("private-site");
    fs::create_dir(&private_site).unwrap();
    fs::set_permissions(&private_site, fs::Permissions::from_mode(0o700)).unwrap();
    publish_ledger_site(&dir, &private_site, None, gen1).unwrap();
    publish_ledger_site(&dir, &private_site, None, gen2).unwrap();
    assert_eq!(
        fs::metadata(&private_site).unwrap().permissions().mode() & 0o777,
        0o700
    );
    for fname in [".merci-site", "index.html", "ledger.json"] {
        assert_eq!(
            fs::metadata(private_site.join(fname))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600,
            "expected 0600 for private site file {fname}"
        );
    }

    // Probe the invoking process's effective umask on a fresh 0755 dir and
    // 0644 file so this test passes under both umask 022 and umask 077.
    let probe_dir = scratch.path().join("umask-probe-dir");
    fs::create_dir(&probe_dir).unwrap();
    let expected_pub_dir = fs::metadata(&probe_dir).unwrap().permissions().mode() & 0o755;
    let probe_file = scratch.path().join("umask-probe-file");
    fs::write(&probe_file, b"").unwrap();
    let expected_pub_file = fs::metadata(&probe_file).unwrap().permissions().mode() & 0o644;

    let public_site = scratch.path().join("public-site");
    fs::create_dir(&public_site).unwrap();
    fs::set_permissions(&public_site, fs::Permissions::from_mode(0o755)).unwrap();
    publish_ledger_site(&dir, &public_site, None, gen1).unwrap();
    assert_eq!(
        fs::metadata(&public_site).unwrap().permissions().mode() & 0o777,
        expected_pub_dir
    );
    assert_eq!(
        fs::metadata(public_site.join("index.html"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        expected_pub_file
    );
    // A previously private 0600 `ledger.json` inside a 0755 site must NOT be
    // widened back to 0644 on refresh.
    fs::set_permissions(&public_site, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(
        public_site.join("ledger.json"),
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();
    publish_ledger_site(&dir, &public_site, None, gen2).unwrap();
    assert_eq!(
        fs::metadata(public_site.join("ledger.json"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o600
    );
    assert_eq!(
        fs::metadata(public_site.join("index.html"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        expected_pub_file
    );

    // 12. Substituting the live ledger into `staging_name` between `mkdirat`
    //     and `open_dir_step` is rejected before writing any explorer file or
    //     arming cleanup, leaving the ledger intact.
    let sub_ledger_dir = scratch.path().join("ledger-sub-open");
    init_ledger(&sub_ledger_dir).unwrap();
    let sub_a0 = append_receipt_bytes(
        &sub_ledger_dir,
        &sample_receipt_bytes(9, "passed", "executed", false),
    )
    .unwrap();
    let sub_open_site = scratch.path().join("sub-open-site");
    let sub_open_res = publish_ledger_site_inner(
        &sub_ledger_dir,
        &sub_open_site,
        None,
        gen1,
        PublishSiteFault::SubstituteLedgerBeforeStagingOpen,
    );
    assert!(matches!(sub_open_res, Err(LedgerError::Path(_))));
    let moved_ledger: Vec<_> = fs::read_dir(scratch.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with(".sub-open-site.staging-")
        })
        .map(|e| e.path())
        .collect();
    assert_eq!(moved_ledger.len(), 1);
    assert!(!moved_ledger[0].join(".merci-site").exists());
    assert!(!moved_ledger[0].join("index.html").exists());
    assert_eq!(
        verify_ledger(&moved_ledger[0], Some(&sub_a0.head))
            .unwrap()
            .entries,
        1
    );

    // 13. Substituting `staging_name` after retiring the prior generation
    //     (both before and after the pre-install revalidation) refuses
    //     installation, prevents the substituted dir from staying live, and
    //     restores the verified GEN1 site.
    for (name, fault) in [
        (
            "pre-install-sub",
            PublishSiteFault::SubstituteStagingBeforeInstall,
        ),
        (
            "post-revalidate-sub",
            PublishSiteFault::SubstituteStagingAfterRevalidate,
        ),
    ] {
        let target = scratch.path().join(name);
        publish_ledger_site(&dir, &target, None, gen1).unwrap();
        let res = publish_ledger_site_inner(&dir, &target, None, gen2, fault);
        assert!(
            matches!(res, Err(LedgerError::Path(_))),
            "expected refusal for {name}"
        );
        assert_eq!(
            fs::read_to_string(target.join("index.html")).unwrap(),
            "GEN1-HTML",
            "GEN1 must be restored at {name}"
        );
        assert_eq!(
            fs::read_to_string(target.join("ledger.json")).unwrap(),
            "GEN1-JSON",
            "GEN1 JSON must be restored at {name}"
        );
        if name == "post-revalidate-sub" {
            // Occupied `.unexpected-*-0` kept its existing file untouched, while
            // the non-empty rogue substitute was quarantined into `-1`.
            let occupied_files: Vec<_> = fs::read_dir(scratch.path())
                .unwrap()
                .filter_map(Result::ok)
                .filter(|e| {
                    let n = e.file_name();
                    let s = n.to_string_lossy();
                    s.starts_with(".post-revalidate-sub.unexpected-") && s.ends_with("-0")
                })
                .map(|e| e.path().join("precious-existing.txt"))
                .collect();
            assert_eq!(occupied_files.len(), 1);
            assert_eq!(fs::read_to_string(&occupied_files[0]).unwrap(), "KEEP");
            let rogue_files: Vec<_> = fs::read_dir(scratch.path())
                .unwrap()
                .filter_map(Result::ok)
                .filter(|e| {
                    let n = e.file_name();
                    let s = n.to_string_lossy();
                    s.starts_with(".post-revalidate-sub.unexpected-") && s.ends_with("-1")
                })
                .map(|e| e.path().join("entry/rogue.html"))
                .collect();
            assert_eq!(rogue_files.len(), 1);
            assert_eq!(fs::read_to_string(&rogue_files[0]).unwrap(), "ROGUE");
        }
    }

    // 14. Non-directory quarantine moves a regular file or symlink atomically
    //     into a fresh private quarantine directory (`<slot>/entry`) via a
    //     single `renameat`, skipping occupied slots and never deleting a
    //     replaced source file.
    let q_parent = scratch.path().join("q-parent");
    fs::create_dir(&q_parent).unwrap();
    let q_parent_fd = open_parent_dir(&q_parent).unwrap();
    let euid = nix::unistd::geteuid().as_raw();
    let leaf = OsString::from("site");
    // Occupy slot 0 with a regular file so quarantine must pick slot 1 without
    // overwriting slot 0.
    fs::write(q_parent.join(".site.unexpected-t1-0"), "DO-NOT-OVERWRITE").unwrap();
    fs::write(q_parent.join("site"), "ORIGINAL-NON-DIR").unwrap();
    // Simulate a replacement arriving at `site` right before quarantine runs:
    // the single atomic `renameat` preserves the replacement intact inside
    // `.site.unexpected-t1-1/entry` instead of unlinking it.
    fs::write(q_parent.join("site"), "CONCURRENT-REPLACEMENT").unwrap();
    let q_slot = quarantine_unexpected_entry(&q_parent_fd, &q_parent, &leaf, euid, "t1").unwrap();
    assert_eq!(q_slot, OsString::from(".site.unexpected-t1-1"));
    assert!(!q_parent.join("site").exists());
    assert_eq!(
        fs::read_to_string(q_parent.join(".site.unexpected-t1-0")).unwrap(),
        "DO-NOT-OVERWRITE"
    );
    assert_eq!(
        fs::read_to_string(q_parent.join(".site.unexpected-t1-1/entry")).unwrap(),
        "CONCURRENT-REPLACEMENT"
    );
    assert_eq!(
        fs::metadata(q_parent.join(".site.unexpected-t1-1"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o700
    );
}

#[test]
fn splice_and_verify_consistency_chain_enforce_pow2_continuity_and_bounds() {
    use std::num::NonZeroU64;

    let leaves: Vec<LeafHash> = (0u8..12)
        .map(|i| leaf_hash(&sample_receipt_bytes(i + 1, "passed", "executed", false)))
        .collect();
    let make_bundle = |m: usize, n: usize| -> ConsistencyBundle {
        let from = tree_head(&leaves[..m]);
        let to = tree_head(&leaves[..n]);
        let proof = consistency_proof(&leaves[..n], NonZeroU64::new(m as u64).unwrap()).unwrap();
        consistency_bundle_from_proof(from, to, &proof)
    };

    // 1. Power-of-two splice matches direct consistency proof and passes pinned verification.
    let b1_2 = make_bundle(1, 2);
    let b2_4 = make_bundle(2, 4);
    let b4_8 = make_bundle(4, 8);
    let b8_11 = make_bundle(8, 11);
    let direct_1_4 = make_bundle(1, 4);
    let spliced_1_4 =
        splice_consistency_bundles(&b1_2, &b2_4, Some(&b1_2.from), Some(&b2_4.to)).unwrap();
    assert_eq!(spliced_1_4, direct_1_4);
    verify_consistency_bundle(&spliced_1_4, Some(&b1_2.from), Some(&b2_4.to)).unwrap();

    // 2. Non-power-of-two midpoint is refused by splice_consistency_bundles.
    let b1_3 = make_bundle(1, 3);
    let b3_5 = make_bundle(3, 5);
    let err = splice_consistency_bundles(&b1_3, &b3_5, None, None).unwrap_err();
    assert!(
        matches!(err, LedgerError::Proof(ref m) if m.contains("intermediate size 3")),
        "expected unspliceable midpoint error, got {err:?}"
    );

    // 3. Midpoint mismatch (size or root), tampered proof, and pinned endpoint mismatches fail.
    let err_gap = splice_consistency_bundles(&b1_2, &b4_8, None, None).unwrap_err();
    assert!(matches!(err_gap, LedgerError::Proof(ref m) if m.contains("midpoint mismatch")));

    let mut bad_second = b2_4.clone();
    bad_second.proof[0] = hex64(0xff);
    assert!(matches!(
        splice_consistency_bundles(&b1_2, &bad_second, None, None),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        splice_consistency_bundles(&b1_2, &b2_4, Some(&b2_4.from), None),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        splice_consistency_bundles(&b1_2, &b2_4, None, Some(&b1_2.from)),
        Err(LedgerError::Proof(_))
    ));

    // 4. Multi-hop chain with all power-of-two intermediates collapses to exact direct proof.
    let direct_1_11 = make_bundle(1, 11);
    let chain_pow2 = verify_consistency_chain(
        &[b1_2.clone(), b2_4.clone(), b4_8.clone(), b8_11.clone()],
        Some(&b1_2.from),
        Some(&b8_11.to),
    )
    .unwrap();
    assert_eq!(chain_pow2.from, b1_2.from);
    assert_eq!(chain_pow2.to, b8_11.to);
    assert_eq!(chain_pow2.hops, 4);
    assert_eq!(chain_pow2.intermediate_sizes, vec![2, 4, 8]);
    assert_eq!(chain_pow2.spliced.as_ref(), Some(&direct_1_11));

    // 5. Multi-hop chain with non-power-of-two intermediates still verifies cleanly with spliced = None.
    let b5_11 = make_bundle(5, 11);
    let chain_non_pow2 = verify_consistency_chain(
        &[b1_3.clone(), b3_5.clone(), b5_11.clone()],
        Some(&b1_3.from),
        Some(&b5_11.to),
    )
    .unwrap();
    assert_eq!(chain_non_pow2.hops, 3);
    assert_eq!(chain_non_pow2.intermediate_sizes, vec![3, 5]);
    assert_eq!(chain_non_pow2.spliced, None);

    // 6. Single-hop chain returns its normalized bundle in `spliced`.
    let single = verify_consistency_chain(
        std::slice::from_ref(&b1_3),
        Some(&b1_3.from),
        Some(&b1_3.to),
    )
    .unwrap();
    assert_eq!(single.hops, 1);
    assert!(single.intermediate_sizes.is_empty());
    assert_eq!(single.spliced.as_ref(), Some(&b1_3));

    // 7. Same-size divergent-root midpoint (two individually valid proofs from forked
    //    logs sharing midpoint size 2 with different roots) is rejected by both splice
    //    and chain verification.
    let alt_leaves: Vec<LeafHash> = (0u8..6)
        .map(|i| leaf_hash(&sample_receipt_bytes(i + 101, "passed", "executed", false)))
        .collect();
    let alt_from2 = tree_head(&alt_leaves[..2]);
    let alt_to4 = tree_head(&alt_leaves[..4]);
    let alt_proof2_4 = consistency_proof(&alt_leaves[..4], NonZeroU64::new(2).unwrap()).unwrap();
    let b2_4_alt = consistency_bundle_from_proof(alt_from2, alt_to4, &alt_proof2_4);
    assert_eq!(b1_2.to.size, b2_4_alt.from.size);
    assert_ne!(b1_2.to.root, b2_4_alt.from.root);
    verify_consistency_bundle(&b1_2, None, None).unwrap();
    verify_consistency_bundle(&b2_4_alt, None, None).unwrap();
    assert!(matches!(
        splice_consistency_bundles(&b1_2, &b2_4_alt, None, None),
        Err(LedgerError::Proof(ref m)) if m.contains("midpoint mismatch")
    ));
    assert!(matches!(
        verify_consistency_chain(&[b1_2.clone(), b2_4_alt], None, None),
        Err(LedgerError::Proof(ref m)) if m.contains("discontinuity")
    ));

    // 8. Independent wrong-from and wrong-to endpoint pins are rejected on a valid multi-hop chain.
    let valid_multi = [b1_2.clone(), b2_4.clone(), b4_8.clone(), b8_11.clone()];
    let mut wrong_from_root = b1_2.from.clone();
    wrong_from_root.root = hex64(0xee);
    assert!(matches!(
        verify_consistency_chain(&valid_multi, Some(&wrong_from_root), Some(&b8_11.to)),
        Err(LedgerError::Proof(ref m)) if m.contains("hop 0")
    ));
    assert!(matches!(
        verify_consistency_chain(&valid_multi, Some(&b2_4.from), Some(&b8_11.to)),
        Err(LedgerError::Proof(ref m)) if m.contains("hop 0")
    ));
    let mut wrong_to_root = b8_11.to.clone();
    wrong_to_root.root = hex64(0xdd);
    assert!(matches!(
        verify_consistency_chain(&valid_multi, Some(&b1_2.from), Some(&wrong_to_root)),
        Err(LedgerError::Proof(ref m)) if m.contains("hop 3")
    ));
    assert!(matches!(
        verify_consistency_chain(&valid_multi, Some(&b1_2.from), Some(&b4_8.to)),
        Err(LedgerError::Proof(ref m)) if m.contains("hop 3")
    ));

    // 9. Exact 64-hop valid chain succeeds, while 65-hop valid chain is rejected at the limit.
    let bound_leaves: Vec<LeafHash> = (0..(MAX_CONSISTENCY_CHAIN_HOPS + 2))
        .map(|i| leaf_hash(format!("bound-leaf-{i}").as_bytes()))
        .collect();
    let hop_bundles: Vec<ConsistencyBundle> = (1..=(MAX_CONSISTENCY_CHAIN_HOPS + 1))
        .map(|m| {
            let from = tree_head(&bound_leaves[..m]);
            let to = tree_head(&bound_leaves[..m + 1]);
            let proof =
                consistency_proof(&bound_leaves[..m + 1], NonZeroU64::new(m as u64).unwrap())
                    .unwrap();
            consistency_bundle_from_proof(from, to, &proof)
        })
        .collect();
    let ok64 = verify_consistency_chain(
        &hop_bundles[..MAX_CONSISTENCY_CHAIN_HOPS],
        Some(&hop_bundles[0].from),
        Some(&hop_bundles[MAX_CONSISTENCY_CHAIN_HOPS - 1].to),
    )
    .unwrap();
    assert_eq!(ok64.hops, MAX_CONSISTENCY_CHAIN_HOPS);
    assert!(matches!(
        verify_consistency_chain(&hop_bundles, None, None),
        Err(LedgerError::InvalidInput(_))
    ));

    // 10. Empty, size-discontinuous, and schema-invalid chains fail with typed errors.
    assert!(matches!(
        verify_consistency_chain(&[], None, None),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        verify_consistency_chain(&[b1_2.clone(), b4_8.clone()], None, None),
        Err(LedgerError::Proof(ref m)) if m.contains("discontinuity")
    ));
    let mut bad_schema = b3_5.clone();
    bad_schema.schema = "merci.ledger.other.v9".into();
    assert!(matches!(
        verify_consistency_chain(&[b1_3.clone(), bad_schema], None, None),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("hop 1")
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn consistency_chain_verifies_and_collapses_iff_all_intermediates_are_pow2(
        mask in 1u32..(1u32 << 16)
    ) {
        use std::num::NonZeroU64;

        let sizes: Vec<usize> = (1usize..=16)
            .filter(|&s| (mask & (1u32 << (s - 1))) != 0)
            .collect();
        prop_assume!(sizes.len() >= 2);

        let max_n = *sizes.last().unwrap();
        let leaves: Vec<LeafHash> = (0..max_n)
            .map(|i| leaf_hash(format!("prop-leaf-{i}").as_bytes()))
            .collect();
        let bundles: Vec<ConsistencyBundle> = sizes
            .windows(2)
            .map(|w| {
                let (m, n) = (w[0], w[1]);
                let from = tree_head(&leaves[..m]);
                let to = tree_head(&leaves[..n]);
                let proof = consistency_proof(&leaves[..n], NonZeroU64::new(m as u64).unwrap()).unwrap();
                consistency_bundle_from_proof(from, to, &proof)
            })
            .collect();

        let verified = verify_consistency_chain(
            &bundles,
            Some(&bundles[0].from),
            Some(&bundles[bundles.len() - 1].to),
        )
        .unwrap();
        prop_assert_eq!(verified.hops, bundles.len());
        let expected_mids: Vec<u64> = sizes[1..sizes.len() - 1].iter().map(|&s| s as u64).collect();
        prop_assert_eq!(&verified.intermediate_sizes, &expected_mids);

        let all_mids_pow2 = expected_mids.iter().all(|&s| s.is_power_of_two());
        if all_mids_pow2 {
            let direct = consistency_proof(
                &leaves[..max_n],
                NonZeroU64::new(sizes[0] as u64).unwrap(),
            )
            .unwrap();
            let expected_bundle = consistency_bundle_from_proof(
                tree_head(&leaves[..sizes[0]]),
                tree_head(&leaves[..max_n]),
                &direct,
            );
            prop_assert_eq!(verified.spliced, Some(expected_bundle));
        } else {
            prop_assert_eq!(verified.spliced, None);
        }
    }
}

#[cfg(unix)]
#[test]
fn audit_bundle_export_parse_and_verify_enforce_all_invariants() {
    let scratch = ScratchDir::create("merci-audit-bundle-test", false).unwrap();
    let dir = scratch.path().join("ledger");
    let empty_head = init_ledger(&dir).unwrap();

    let mut heads = vec![empty_head.clone()];
    let mut run_ids = Vec::new();
    for i in 1u8..=4 {
        let receipt = sample_receipt_bytes(i, "passed", "executed", false);
        let outcome = append_receipt_bytes(&dir, &receipt).unwrap();
        heads.push(outcome.head);
        run_ids.push(outcome.run_id);
    }

    // 1. Export without consistency proof (by Index and by RunId).
    let b_no_con = export_audit_bundle(&dir, &EntrySelector::Index(1), None).unwrap();
    let b_by_run =
        export_audit_bundle(&dir, &EntrySelector::RunId(run_ids[1].clone()), None).unwrap();
    assert_eq!(b_no_con, b_by_run);
    assert!(b_no_con.consistency.is_none());

    let encoded = serde_json::to_vec_pretty(&b_no_con).unwrap();
    let parsed = parse_audit_bundle(&encoded).unwrap();
    assert_eq!(parsed, b_no_con);
    let ver_unpinned = verify_audit_bundle(&parsed, None, None).unwrap();
    assert_eq!(ver_unpinned.index, 1);
    assert_eq!(ver_unpinned.run_id, run_ids[1]);
    assert_eq!(ver_unpinned.result, ReceiptDisposition::Passed);
    assert!(!ver_unpinned.consistency_verified);
    assert!(ver_unpinned.earlier_head.is_none());

    // 2. Empty genesis checkpoint and same-size checkpoint both verify without consistency proof.
    let ver_empty = verify_audit_bundle(&parsed, Some(&heads[4]), Some(&empty_head)).unwrap();
    assert!(ver_empty.consistency_verified);
    assert_eq!(ver_empty.earlier_head.as_ref(), Some(&empty_head));

    let b_same = export_audit_bundle(
        &dir,
        &EntrySelector::Index(1),
        Some(&AuditCheckpointRef::FromCheckpoint(heads[4].clone())),
    )
    .unwrap();
    assert!(b_same.consistency.is_none());
    let ver_same = verify_audit_bundle(&b_same, Some(&heads[4]), Some(&heads[4])).unwrap();
    assert!(ver_same.consistency_verified);
    assert_eq!(ver_same.earlier_head.as_ref(), Some(&heads[4]));

    let b_from_empty = export_audit_bundle(
        &dir,
        &EntrySelector::Index(1),
        Some(&AuditCheckpointRef::FromCheckpoint(empty_head.clone())),
    )
    .unwrap();
    assert!(b_from_empty.consistency.is_none());

    // 3. Export with FromSize(2) and FromCheckpoint(heads[2]) produce identical bundle with consistency.
    let b_from_sz = export_audit_bundle(
        &dir,
        &EntrySelector::Index(2),
        Some(&AuditCheckpointRef::FromSize(2)),
    )
    .unwrap();
    let b_from_cp = export_audit_bundle(
        &dir,
        &EntrySelector::Index(2),
        Some(&AuditCheckpointRef::FromCheckpoint(heads[2].clone())),
    )
    .unwrap();
    assert_eq!(b_from_sz, b_from_cp);
    assert!(b_from_sz.consistency.is_some());

    let encoded_con = serde_json::to_vec_pretty(&b_from_cp).unwrap();
    let parsed_con = parse_audit_bundle(&encoded_con).unwrap();
    let ver_con = verify_audit_bundle(&parsed_con, Some(&heads[4]), Some(&heads[2])).unwrap();
    assert_eq!(ver_con.index, 2);
    assert!(ver_con.consistency_verified);
    assert_eq!(ver_con.earlier_head.as_ref(), Some(&heads[2]));
    assert_eq!(ver_con.head, heads[4]);

    // 4. Negative verification cases.
    // Omitted consistency proof when pinning earlier nonempty checkpoint fails.
    assert!(matches!(
        verify_audit_bundle(&b_no_con, Some(&heads[4]), Some(&heads[2])),
        Err(LedgerError::Proof(ref m)) if m.contains("omits consistency proof")
    ));
    // Equivocation at same size fails.
    let mut forged_same = heads[4].clone();
    forged_same.root = hex64(0xaa);
    assert!(matches!(
        verify_audit_bundle(&b_no_con, None, Some(&forged_same)),
        Err(LedgerError::Proof(ref m)) if m.contains("equivocates")
    ));
    // Rollback (pinned earlier size > bundle head size) fails.
    let future_head = LedgerHead {
        size: 10,
        root: hex64(0xbb),
    };
    assert!(matches!(
        verify_audit_bundle(&b_no_con, None, Some(&future_head)),
        Err(LedgerError::Proof(ref m)) if m.contains("rolls back")
    ));
    // Wrong expected_head or wrong expected_earlier fails.
    assert!(matches!(
        verify_audit_bundle(&b_from_cp, Some(&heads[3]), Some(&heads[2])),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        verify_audit_bundle(&b_from_cp, Some(&heads[4]), Some(&heads[1])),
        Err(LedgerError::Proof(_))
    ));
    // Mix-and-match consistency proof pointing to an earlier head (size 3 instead of 4) fails.
    let mut mixed = b_from_cp.clone();
    // Build a valid 1->3 proof from the same leaves so `consistency` is valid on its own
    // but disagrees with `inclusion.head` (size 4).
    let leaves_3: Vec<LeafHash> = (1u8..=3)
        .map(|i| {
            leaf_hash(
                canonicalize_json_bytes(&sample_receipt_bytes(i, "passed", "executed", false))
                    .unwrap()
                    .as_bytes(),
            )
        })
        .collect();
    let p1_3 = consistency_proof(&leaves_3, NonZeroU64::new(1).unwrap()).unwrap();
    mixed.consistency = Some(consistency_bundle_from_proof(
        tree_head(&leaves_3[..1]),
        tree_head(&leaves_3),
        &p1_3,
    ));
    assert!(matches!(
        verify_audit_bundle(&mixed, None, None),
        Err(LedgerError::Proof(_))
    ));
    // Tampered embedded receipt fails leaf hash check.
    let mut bad_receipt = b_from_cp.clone();
    bad_receipt.receipt["host_os"] = Value::String("tampered".into());
    assert!(matches!(
        verify_audit_bundle(&bad_receipt, Some(&heads[4]), Some(&heads[2])),
        Err(LedgerError::Proof(_))
    ));
    // Tampered inclusion or consistency proof node fails.
    let mut bad_inc = b_from_cp.clone();
    bad_inc.inclusion.proof[0] = hex64(0xcc);
    assert!(matches!(
        verify_audit_bundle(&bad_inc, Some(&heads[4]), Some(&heads[2])),
        Err(LedgerError::Proof(_))
    ));
    let mut bad_con = b_from_cp.clone();
    bad_con.consistency.as_mut().unwrap().proof[0] = hex64(0xdd);
    assert!(matches!(
        verify_audit_bundle(&bad_con, Some(&heads[4]), Some(&heads[2])),
        Err(LedgerError::Proof(_))
    ));

    // 5. Negative export cases: FromSize(0), FromSize(cur_size), forged checkpoint, future checkpoint.
    assert!(matches!(
        export_audit_bundle(
            &dir,
            &EntrySelector::Index(0),
            Some(&AuditCheckpointRef::FromSize(0))
        ),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        export_audit_bundle(
            &dir,
            &EntrySelector::Index(0),
            Some(&AuditCheckpointRef::FromSize(4))
        ),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        export_audit_bundle(
            &dir,
            &EntrySelector::Index(0),
            Some(&AuditCheckpointRef::FromCheckpoint(forged_same)),
        ),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        export_audit_bundle(
            &dir,
            &EntrySelector::Index(0),
            Some(&AuditCheckpointRef::FromCheckpoint(future_head)),
        ),
        Err(LedgerError::Proof(_))
    ));

    // 6. Negative parse cases: null consistency, duplicate key on an otherwise valid bundle,
    //    unknown field, wrong schema, malformed nested receipts, and oversized input.
    let mut with_null = serde_json::to_value(&b_no_con).unwrap();
    with_null["consistency"] = Value::Null;
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&with_null).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let valid_compact = serde_json::to_string(&b_no_con).unwrap();
    let dup_valid = valid_compact.replacen("{", "{\"schema\":\"merci.ledger.audit_bundle.v1\",", 1);
    assert!(matches!(
        parse_audit_bundle(dup_valid.as_bytes()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut bad_schema = serde_json::to_value(&b_no_con).unwrap();
    bad_schema["schema"] = Value::String("merci.ledger.audit_bundle.v9".into());
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&bad_schema).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut extra_field = serde_json::to_value(&b_no_con).unwrap();
    extra_field["extra"] = Value::Bool(true);
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&extra_field).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    // Malformed nested receipts must be rejected at parse_audit_bundle time.
    let mut empty_receipt = serde_json::to_value(&b_no_con).unwrap();
    empty_receipt["receipt"] = json!({});
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&empty_receipt).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut bad_receipt_schema = serde_json::to_value(&b_no_con).unwrap();
    bad_receipt_schema["receipt"]["schema"] = Value::String("merci.verify.receipt.v9".into());
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&bad_receipt_schema).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut extra_receipt_field = serde_json::to_value(&b_no_con).unwrap();
    extra_receipt_field["receipt"]["extra"] = Value::Bool(true);
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&extra_receipt_field).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut positional_step = serde_json::to_value(&b_no_con).unwrap();
    positional_step["receipt"]["steps"] = json!([["s", "c", "executed"]]);
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&positional_step).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let mut bad_disposition = serde_json::to_value(&b_no_con).unwrap();
    bad_disposition["receipt"]["skip_lean"] = Value::Bool(true);
    assert!(matches!(
        parse_audit_bundle(&serde_json::to_vec(&bad_disposition).unwrap()),
        Err(LedgerError::InvalidInput(_))
    ));
    let oversized = vec![b' '; MAX_AUDIT_BUNDLE_BYTES as usize + 1];
    assert!(matches!(
        parse_audit_bundle(&oversized),
        Err(LedgerError::InvalidInput(_))
    ));

    // 7. Receipt right at the JCS node ceiling (16,380 minimal executed steps = 65,534 nodes)
    //    exports compactly and round-trips through parse_audit_bundle + verify_audit_bundle.
    let dense_dir = scratch.path().join("dense-ledger");
    init_ledger(&dense_dir).unwrap();
    let dense_steps: Vec<Value> = (0..16_380)
        .map(|_| json!({ "suite": "s", "check": "c", "outcome": "executed" }))
        .collect();
    let dense_receipt = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(88),
        "base_head": hex40(1),
        "candidate_tree": hex40(2),
        "producer_sha256": hex64(3),
        "host_os": "a",
        "host_arch": "b",
        "manifest_sha256": hex64(4),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "passed",
        "steps": dense_steps,
    });
    let dense_bytes = serde_json::to_vec(&dense_receipt).unwrap();
    assert!(dense_bytes.len() <= MAX_RECEIPT_BYTES);
    let dense_out = append_receipt_bytes(&dense_dir, &dense_bytes).unwrap();
    let dense_bundle = export_audit_bundle(&dense_dir, &EntrySelector::Index(0), None).unwrap();
    let dense_compact = serde_json::to_vec(&dense_bundle).unwrap();
    assert!(dense_compact.len() as u64 <= MAX_AUDIT_BUNDLE_BYTES);
    let dense_parsed = parse_audit_bundle(&dense_compact).unwrap();
    let dense_ver =
        verify_audit_bundle(&dense_parsed, Some(&dense_out.head), Some(&empty_head)).unwrap();
    assert_eq!(dense_ver.run_id, hex64(88));
    assert!(dense_ver.consistency_verified);
}

#[test]
fn batch_inclusion_proofs_match_titania_across_all_sizes_1_to_65() {
    let leaves: Vec<LeafHash> = (0usize..65)
        .map(|i| leaf_hash(format!("batch-merkle-leaf-{i}").as_bytes()))
        .collect();
    assert!(
        batch_inclusion_proofs(&[], tree_head(&[]))
            .unwrap()
            .is_empty()
    );

    for n in 1usize..=65 {
        let slice = &leaves[..n];
        let head = tree_head(slice);
        let batch = batch_inclusion_proofs(slice, head).unwrap();
        assert_eq!(batch.len(), n);
        for (idx, proof_hex) in batch.iter().enumerate() {
            let expected = inclusion_proof(slice, LeafIndex::new(idx as u64)).unwrap();
            let expected_hex: Vec<String> = expected.nodes().iter().map(digest_hex).collect();
            assert_eq!(
                proof_hex, &expected_hex,
                "batch inclusion proof mismatch at size={n}, idx={idx}"
            );
        }
    }
}

#[cfg(unix)]
#[test]
fn load_snapshot_populates_inclusion_proofs_and_consistency_for_audit_bundles() {
    let scratch = ScratchDir::create("merci-snapshot-proofs", false).unwrap();
    let dir = scratch.path().join("ledger");
    let empty_head = init_ledger(&dir).unwrap();
    let o1 =
        append_receipt_bytes(&dir, &sample_receipt_bytes(1, "passed", "executed", false)).unwrap();
    let _o2 =
        append_receipt_bytes(&dir, &sample_receipt_bytes(2, "passed", "executed", false)).unwrap();
    let o3 =
        append_receipt_bytes(&dir, &sample_receipt_bytes(3, "failed", "failed", false)).unwrap();

    // Snapshot against earlier nonempty checkpoint includes consistency proof.
    let snap = load_snapshot(&dir, Some(&o1.head)).unwrap();
    assert!(snap.consistency_verified);
    assert!(snap.consistency.is_some());
    assert_eq!(snap.entries.len(), 3);
    for entry in &snap.entries {
        let bundle = entry.to_audit_bundle(&snap.head, snap.consistency.as_ref());
        let encoded = serde_json::to_vec(&bundle).unwrap();
        let parsed = parse_audit_bundle(&encoded).unwrap();
        let ver = verify_audit_bundle(&parsed, Some(&o3.head), Some(&o1.head)).unwrap();
        assert_eq!(ver.index, entry.index);
        assert_eq!(ver.run_id, entry.run_id);
        assert!(ver.consistency_verified);
    }

    // Snapshot against empty genesis or same head omits consistency proof while remaining verified.
    let snap_empty = load_snapshot(&dir, Some(&empty_head)).unwrap();
    assert!(snap_empty.consistency_verified);
    assert!(snap_empty.consistency.is_none());
    let snap_same = load_snapshot(&dir, Some(&o3.head)).unwrap();
    assert!(snap_same.consistency_verified);
    assert!(snap_same.consistency.is_none());

    // Externally-tagged unit-variant enum objects (`{"passed":null}`, `{"executed":null}`)
    // are refused by strict `admit_receipt` for new appends, while previously committed
    // historical ledgers containing them remain verifiable, appendable, and publishable
    // with lossless audit bundles.
    let mut tagged_result: Value =
        serde_json::from_slice(&sample_receipt_bytes(44, "passed", "executed", false)).unwrap();
    tagged_result["result"] = json!({ "passed": null });
    let tagged_result_bytes = serde_json::to_vec(&tagged_result).unwrap();
    assert!(matches!(
        admit_receipt(&tagged_result_bytes),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("receipt.result")
    ));
    let mut tagged_outcome: Value =
        serde_json::from_slice(&sample_receipt_bytes(45, "passed", "executed", false)).unwrap();
    tagged_outcome["steps"][0]["outcome"] = json!({ "executed": null });
    let tagged_outcome_bytes = serde_json::to_vec(&tagged_outcome).unwrap();
    assert!(matches!(
        admit_receipt(&tagged_outcome_bytes),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("outcome")
    ));
}

#[cfg(unix)]
#[test]
fn historical_ledger_with_externally_tagged_enums_remains_verifiable_appendable_and_lossless() {
    use std::os::unix::fs::PermissionsExt;

    let scratch = ScratchDir::create("merci-legacy-ledger", false).unwrap();
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();

    // Synthesize a previously committed historical ledger entry using serde's
    // externally-tagged unit-variant encoding for both `result` and `outcome`.
    let mut legacy_val: Value =
        serde_json::from_slice(&sample_receipt_bytes(60, "passed", "executed", false)).unwrap();
    legacy_val["result"] = json!({ "passed": null });
    legacy_val["steps"][0]["outcome"] = json!({ "executed": null });
    let (legacy_canon, _, legacy_raw) =
        admit_committed_receipt(&serde_json::to_vec(&legacy_val).unwrap()).unwrap();
    assert!(legacy_raw.is_some());

    let legacy_leaf = leaf_hash(legacy_canon.as_bytes());
    let legacy_tree_head = tree_head(&[legacy_leaf]);
    let legacy_head = LedgerHead::from_tree_head(legacy_tree_head);

    let mut entries_bytes = legacy_canon.as_bytes().to_vec();
    entries_bytes.push(b'\n');
    let entries_1 = dir.join("entries.1.jsonl");
    fs::write(&entries_1, &entries_bytes).unwrap();
    fs::set_permissions(&entries_1, fs::Permissions::from_mode(0o600)).unwrap();
    let head_path = dir.join("head.json");
    fs::write(&head_path, encode_head_json(legacy_tree_head).unwrap()).unwrap();
    fs::set_permissions(&head_path, fs::Permissions::from_mode(0o600)).unwrap();
    let _ = fs::remove_file(dir.join("entries.0.jsonl"));

    // 1. Existing historical ledger verifies cleanly.
    let v1 = verify_ledger(&dir, Some(&legacy_head)).unwrap();
    assert_eq!(v1.entries, 1);
    assert!(v1.consistency_verified);

    // 2. New appends with legacy externally-tagged enums are still refused.
    let mut new_legacy: Value =
        serde_json::from_slice(&sample_receipt_bytes(61, "passed", "executed", false)).unwrap();
    new_legacy["result"] = json!({ "passed": null });
    assert!(matches!(
        append_receipt_bytes(&dir, &serde_json::to_vec(&new_legacy).unwrap()),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("receipt.result")
    ));

    // 3. New appends with standard string enums succeed and extend the historical ledger.
    let o2 =
        append_receipt_bytes(&dir, &sample_receipt_bytes(62, "failed", "failed", false)).unwrap();
    assert_eq!(o2.index, 1);
    assert_eq!(o2.head.size, 2);
    assert!(o2.consistency_proof.is_some());

    // 4. Snapshot preserves the raw committed receipt only for the legacy entry,
    //    and both snapshot-derived and exported audit bundles verify losslessly.
    let snap = load_snapshot(&dir, Some(&legacy_head)).unwrap();
    assert!(snap.consistency_verified);
    assert!(snap.consistency.is_some());
    assert_eq!(snap.entries.len(), 2);
    assert!(snap.entries[0].committed_receipt.is_some());
    assert!(snap.entries[1].committed_receipt.is_none());

    for entry in &snap.entries {
        let bundle = entry.to_audit_bundle(&snap.head, snap.consistency.as_ref());
        let encoded = serde_json::to_vec(&bundle).unwrap();
        let parsed = parse_audit_bundle(&encoded).unwrap();
        let ver = verify_audit_bundle(&parsed, Some(&o2.head), Some(&legacy_head)).unwrap();
        assert_eq!(ver.index, entry.index);
        assert_eq!(ver.run_id, entry.run_id);
        assert!(ver.consistency_verified);
    }

    let exported = export_audit_bundle(
        &dir,
        &EntrySelector::Index(0),
        Some(&AuditCheckpointRef::FromCheckpoint(legacy_head.clone())),
    )
    .unwrap();
    let exported_ver = verify_audit_bundle(&exported, Some(&o2.head), Some(&legacy_head)).unwrap();
    assert_eq!(exported_ver.index, 0);
    assert!(exported_ver.consistency_verified);
}

#[test]
fn audit_policy_parsing_validation_and_pin_overrides_enforce_all_invariants() {
    let minimal = format!("schema = \"{POLICY_SCHEMA}\"\n");
    let pol = parse_audit_policy(&minimal).unwrap();
    assert!(pol.require_passed);
    assert!(!pol.require_consistency);
    assert!(!pol.forbid_duplicate_steps);
    assert!(pol.allowed_producers.is_empty());
    assert!(pol.allowed_hosts.is_empty());
    assert!(pol.required_steps.is_empty());

    let full_toml = format!(
        r#"
schema = "{POLICY_SCHEMA}"
require_passed = true
require_consistency = true
forbid_duplicate_steps = true
candidate_tree = "{tree}"
base_head = "{base}"
manifest_sha256 = "{man}"
capture_manifest_sha256 = "unused"
allowed_producers = ["{p1}", "{p2}"]

[[allowed_hosts]]
os = "macos"
arch = "aarch64"

[[required_steps]]
suite = "default"
check = "cargo_test"

[[required_steps]]
suite = "ledger-proofs"
check = "lean_modules"
"#,
        tree = hex40(1),
        base = hex64(2),
        man = hex64(3),
        p1 = hex64(4),
        p2 = hex64(5),
    );
    let full = parse_audit_policy(&full_toml).unwrap();
    assert_eq!(full.candidate_tree.as_deref(), Some(hex40(1).as_str()));
    assert_eq!(full.base_head.as_deref(), Some(hex64(2).as_str()));
    assert_eq!(full.allowed_producers.len(), 2);
    assert_eq!(full.allowed_hosts.len(), 1);
    assert_eq!(full.required_steps.len(), 2);

    // Monotone pin overrides: None -> Some succeeds, equal Some -> Some succeeds,
    // conflicting Some -> Some fails.
    let tightened = pol
        .with_pin_overrides(Some(&hex40(9)), Some(&hex64(8)))
        .unwrap();
    assert_eq!(tightened.candidate_tree.as_deref(), Some(hex40(9).as_str()));
    assert_eq!(tightened.base_head.as_deref(), Some(hex64(8).as_str()));
    assert_eq!(
        full.with_pin_overrides(Some(&hex40(1)), Some(&hex64(2)))
            .unwrap(),
        full
    );
    assert!(matches!(
        full.with_pin_overrides(Some(&hex40(99)), None),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("conflicts")
    ));
    assert!(matches!(
        full.with_pin_overrides(None, Some(&hex64(99))),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("conflicts")
    ));

    // Unknown fields, bad schema, bad OID/hex, control chars, duplicates, and bounds fail.
    assert!(parse_audit_policy(&format!("schema = \"{POLICY_SCHEMA}\"\nextra = 1\n")).is_err());
    assert!(parse_audit_policy("schema = \"wrong.v1\"\n").is_err());
    assert!(
        parse_audit_policy(&format!(
            "schema = \"{POLICY_SCHEMA}\"\ncandidate_tree = \"xyz\"\n"
        ))
        .is_err()
    );
    assert!(
        parse_audit_policy(&format!(
            "schema = \"{POLICY_SCHEMA}\"\nallowed_producers = [\"{p}\", \"{p}\"]\n",
            p = hex64(1)
        ))
        .is_err()
    );
    assert!(
        parse_audit_policy(&format!(
            "schema = \"{POLICY_SCHEMA}\"\n[[allowed_hosts]]\nos = \"linux\\n\"\narch = \"x86_64\"\n"
        ))
        .is_err()
    );
    assert!(
        parse_audit_policy(&format!(
            "schema = \"{POLICY_SCHEMA}\"\n[[allowed_hosts]]\nos = \"linux\"\narch = \"x86_64\"\n[[allowed_hosts]]\nos = \"linux\"\narch = \"x86_64\"\n"
        ))
        .is_err()
    );
    assert!(
        parse_audit_policy(&format!(
            "schema = \"{POLICY_SCHEMA}\"\n[[required_steps]]\nsuite = \"s\"\ncheck = \"c\"\n[[required_steps]]\nsuite = \"s\"\ncheck = \"c\"\n"
        ))
        .is_err()
    );
    let oversized = " ".repeat(MAX_POLICY_BYTES as usize + 1);
    assert!(parse_audit_policy(&oversized).is_err());
    let mut too_many = pol.clone();
    too_many.required_steps = (0..=MAX_POLICY_LIST_LEN)
        .map(|i| RequiredStep {
            suite: "s".to_owned(),
            check: format!("c{i}"),
        })
        .collect();
    assert!(too_many.validate().is_err());

    #[cfg(unix)]
    {
        let scratch = ScratchDir::create("merci-policy-sym", false).unwrap();
        let real = scratch.path().join("policy.toml");
        fs::write(&real, &minimal).unwrap();
        let sym = scratch.path().join("sym.toml");
        std::os::unix::fs::symlink(&real, &sym).unwrap();
        assert!(read_audit_policy_file(&real).is_ok());
        assert!(matches!(
            read_audit_policy_file(&sym),
            Err(LedgerError::Path(_))
        ));
    }
}

#[cfg(unix)]
#[test]
fn audit_policy_bundle_and_ledger_gate_cover_all_predicates_and_safe_export() {
    let scratch = ScratchDir::create("merci-policy-gate", false).unwrap();
    let dir = scratch.path().join("ledger");
    let empty_head = init_ledger(&dir).unwrap();

    let mk_receipt = |run_seed: u8,
                      tree: &str,
                      base: &str,
                      producer: &str,
                      os: &str,
                      arch: &str,
                      result: &str,
                      skip_lean: bool,
                      steps: Value| {
        serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(run_seed),
            "base_head": base,
            "candidate_tree": tree,
            "producer_sha256": producer,
            "host_os": os,
            "host_arch": arch,
            "manifest_sha256": hex64(50),
            "capture_manifest_sha256": "unused",
            "skip_lean": skip_lean,
            "skip_cache_get": false,
            "result": result,
            "steps": steps,
        }))
        .unwrap()
    };

    let tree_a = hex40(10);
    let tree_b = hex40(11);
    let base_a = hex40(20);
    let prod_ok = hex64(30);
    let prod_bad = hex64(31);

    // Entry 0: failed receipt with duplicate (default, cargo_test) smuggling one failed + one executed.
    let r0 = mk_receipt(
        1,
        &tree_a,
        &base_a,
        &prod_bad,
        "linux",
        "x86_64",
        "failed",
        false,
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "failed" },
            { "suite": "default", "check": "cargo_test", "outcome": "executed" }
        ]),
    );
    let o0 = append_receipt_bytes(&dir, &r0).unwrap();

    // Entry 1: passed receipt for tree_a with all required checks.
    let r1 = mk_receipt(
        2,
        &tree_a,
        &base_a,
        &prod_ok,
        "macos",
        "aarch64",
        "passed",
        false,
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "executed" },
            { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
        ]),
    );
    let _o1 = append_receipt_bytes(&dir, &r1).unwrap();

    // Entry 2: passed receipt for tree_b (different tree).
    let r2 = mk_receipt(
        3,
        &tree_b,
        &base_a,
        &prod_ok,
        "macos",
        "aarch64",
        "passed",
        false,
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "executed" },
            { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
        ]),
    );
    let _o2 = append_receipt_bytes(&dir, &r2).unwrap();

    // Entry 3: newer passed receipt for tree_a with all required checks (should be selected!).
    let r3 = mk_receipt(
        4,
        &tree_a,
        &base_a,
        &prod_ok,
        "macos",
        "aarch64",
        "passed",
        false,
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "executed" },
            { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
        ]),
    );
    let o3 = append_receipt_bytes(&dir, &r3).unwrap();

    let strict_policy = AuditPolicy {
        schema: POLICY_SCHEMA.to_owned(),
        require_passed: true,
        require_consistency: true,
        forbid_duplicate_steps: true,
        candidate_tree: Some(tree_a.clone()),
        base_head: Some(base_a.clone()),
        manifest_sha256: Some(hex64(50)),
        capture_manifest_sha256: Some("unused".to_owned()),
        allowed_producers: vec![prod_ok.clone()],
        allowed_hosts: vec![HostSpec {
            os: "macos".to_owned(),
            arch: "aarch64".to_owned(),
        }],
        required_steps: vec![
            RequiredStep {
                suite: "default".to_owned(),
                check: "cargo_test".to_owned(),
            },
            RequiredStep {
                suite: "ledger-proofs".to_owned(),
                check: "lean_modules".to_owned(),
            },
        ],
    };

    // 1. Ledger gate with earlier checkpoint succeeds, selects latest matching entry (#3),
    //    reports matched_entries = 2, and exports a verified bundle.
    let gate = evaluate_ledger_policy(&dir, Some(&o0.head), &strict_policy).unwrap();
    assert_eq!(gate.matched_entries, 2);
    assert_eq!(gate.evaluation.verified.index, 3);
    assert!(gate.evaluation.admitted);
    assert!(gate.consistency_verified);
    assert_eq!(gate.earlier_head.as_ref(), Some(&o0.head));

    // 2. Without earlier checkpoint, `require_consistency = true` rejects the ledger gate.
    let no_con_err = evaluate_ledger_policy(&dir, None, &strict_policy).unwrap_err();
    assert!(matches!(no_con_err, LedgerError::Policy(ref m) if m.contains("consistency")));

    // 3. Evaluating bundle 0 (no consistency proof, wrong producer/host/disposition,
    //    duplicate step, missing lean_modules, smuggled failed cargo_test) collects ALL
    //    violations without short-circuiting.
    let b0 = export_audit_bundle(&dir, &EntrySelector::Index(0), None).unwrap();
    let mut all_fail_policy = strict_policy.clone();
    all_fail_policy.candidate_tree = Some(tree_b.clone());
    all_fail_policy.base_head = Some(hex40(99));
    all_fail_policy.manifest_sha256 = Some(hex64(99));
    all_fail_policy.capture_manifest_sha256 = Some(hex64(98));
    let eval0 = evaluate_audit_bundle_policy(&b0, Some(&o3.head), None, &all_fail_policy).unwrap();
    assert!(!eval0.admitted);
    assert_eq!(eval0.violations.len(), 11, "got: {:?}", eval0.violations);

    // Even when `require_passed = false` and `forbid_duplicate_steps = false`,
    // duplicate-step smuggling (`failed` + `executed`) is still rejected.
    let smuggle_policy = AuditPolicy {
        schema: POLICY_SCHEMA.to_owned(),
        require_passed: false,
        require_consistency: false,
        forbid_duplicate_steps: false,
        candidate_tree: None,
        base_head: None,
        manifest_sha256: None,
        capture_manifest_sha256: None,
        allowed_producers: Vec::new(),
        allowed_hosts: Vec::new(),
        required_steps: vec![RequiredStep {
            suite: "default".to_owned(),
            check: "cargo_test".to_owned(),
        }],
    };
    let smuggle_eval =
        evaluate_audit_bundle_policy(&b0, Some(&o3.head), Some(&empty_head), &smuggle_policy)
            .unwrap();
    assert!(!smuggle_eval.admitted);
    assert_eq!(
        smuggle_eval.violations,
        vec![PolicyViolation::RequiredStepNotExecuted {
            suite: "default".to_owned(),
            check: "cargo_test".to_owned(),
            outcome: StepOutcome::Failed,
        }]
    );

    // 4. Safe atomic bundle export: requires 0700 private parent, writes 0600 file,
    //    verifies bundle cryptographically, refuses overwrite/symlink/trailing slash/inside ledger,
    //    and defends against temp-file substitution, ledger-path swap, and dir fsync failures.
    use std::os::unix::fs::PermissionsExt as _;

    let public_dir = scratch.path().join("public-out");
    fs::create_dir(&public_dir).unwrap();
    fs::set_permissions(&public_dir, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(matches!(
        write_audit_bundle_file(
            &public_dir.join("out.bundle.json"),
            &gate.bundle,
            Some(&dir)
        ),
        Err(LedgerError::Path(_))
    ));

    let private_out = scratch.path().join("private-out");
    fs::create_dir(&private_out).unwrap();
    fs::set_permissions(&private_out, fs::Permissions::from_mode(0o700)).unwrap();

    // Forged bundle is refused by `write_audit_bundle_file` before touching disk.
    let mut forged_bundle = gate.bundle.clone();
    forged_bundle.receipt["host_os"] = Value::String("forged".to_owned());
    let forged_out = private_out.join("forged.bundle.json");
    assert!(matches!(
        write_audit_bundle_file(&forged_out, &forged_bundle, Some(&dir)),
        Err(LedgerError::Proof(_))
    ));
    assert!(!forged_out.exists());

    let out_file = private_out.join("release.bundle.json");
    write_audit_bundle_file(&out_file, &gate.bundle, Some(&dir)).unwrap();
    assert_eq!(
        fs::metadata(&out_file).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let parsed_written = parse_audit_bundle(&fs::read(&out_file).unwrap()).unwrap();
    let re_eval = evaluate_audit_bundle_policy(
        &parsed_written,
        Some(&o3.head),
        Some(&o0.head),
        &strict_policy,
    )
    .unwrap();
    assert!(re_eval.admitted);

    assert!(matches!(
        write_audit_bundle_file(&out_file, &gate.bundle, Some(&dir)),
        Err(LedgerError::Path(ref m)) if m.contains("overwrite")
    ));
    let inside_ledger = dir.join("escape.bundle.json");
    assert!(matches!(
        write_audit_bundle_file(&inside_ledger, &gate.bundle, Some(&dir)),
        Err(LedgerError::Path(ref m)) if m.contains("inside ledger")
    ));
    let trailing = PathBuf::from(format!("{}/", private_out.join("dirlike").display()));
    assert!(matches!(
        write_audit_bundle_file(&trailing, &gate.bundle, Some(&dir)),
        Err(LedgerError::Path(_))
    ));
    let dangling = private_out.join("dangling.bundle.json");
    std::os::unix::fs::symlink(scratch.path().join("nonexistent"), &dangling).unwrap();
    assert!(matches!(
        write_audit_bundle_file(&dangling, &gate.bundle, Some(&dir)),
        Err(LedgerError::Path(_))
    ));

    // Deterministic substitution-race fault: replacing the staged temp file before
    // `linkat` is detected via inode identity and refuses to publish forged bytes.
    let sub_out = private_out.join("substituted.bundle.json");
    assert!(matches!(
        policy::write_audit_bundle_file_inner(
            &sub_out,
            &gate.bundle,
            Some(&dir),
            policy::BundleWriteFault::SubstituteTempFile,
        ),
        Err(LedgerError::Path(ref m)) if m.contains("replaced before publication")
    ));
    assert!(!sub_out.exists());

    // Deterministic post-publication dir-fsync fault reports explicit post-publication context.
    let fsync_out = private_out.join("fsync-fail.bundle.json");
    assert!(matches!(
        policy::write_audit_bundle_file_inner(
            &fsync_out,
            &gate.bundle,
            Some(&dir),
            policy::BundleWriteFault::FailDirSyncAfterLink,
        ),
        Err(LedgerError::Io { ref context, .. }) if context.contains("audit bundle published")
    ));
    assert!(fsync_out.is_file());

    // Deterministic source-ledger pathname swap + parent relocation race: even when
    // `dir` is renamed away and replaced with a decoy between verification and export,
    // the pinned verified ledger inode still catches relocation into the original ledger.
    let race_scratch = ScratchDir::create("merci-policy-swap-race", false).unwrap();
    let race_ledger = race_scratch.path().join("ledger");
    init_ledger(&race_ledger).unwrap();
    let race_o0 = append_receipt_bytes(&race_ledger, &r0).unwrap();
    let _race_o1 = append_receipt_bytes(&race_ledger, &r1).unwrap();
    let race_export_dir = race_scratch.path().join("export-dir");
    fs::create_dir(&race_export_dir).unwrap();
    fs::set_permissions(&race_export_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let race_bundle_path = race_export_dir.join("escaped.bundle.json");
    let race_err = policy::evaluate_and_export_ledger_policy_inner(
        &race_ledger,
        Some(&race_o0.head),
        &strict_policy,
        Some(&race_bundle_path),
        policy::BundleWriteFault::ReplaceLedgerPathBeforeExport,
    )
    .unwrap_err();
    assert!(
        matches!(race_err, LedgerError::Path(ref m) if m.contains("inside ledger")),
        "expected pinned-inode containment refusal, got: {race_err}"
    );
    assert!(
        !race_scratch
            .path()
            .join(".moved-verified-ledger/.relocated-export-parent/escaped.bundle.json")
            .exists()
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn proptest_audit_policy_monotonicity_and_soundness(
        passed in any::<bool>(),
        consistency_verified in any::<bool>(),
        duplicate_step in any::<bool>(),
        tree_idx in 0usize..2,
        prod_idx in 0usize..2,
        host_idx in 0usize..2,
        include_lean_step in any::<bool>(),
        loose_req_passed in any::<bool>(),
        loose_req_con in any::<bool>(),
        loose_forbid_dup in any::<bool>(),
        loose_pin_tree in any::<bool>(),
        loose_req_step in any::<bool>(),
        tighten_passed in any::<bool>(),
        tighten_con in any::<bool>(),
        tighten_dup in any::<bool>(),
        tighten_tree in any::<bool>(),
        tighten_step in any::<bool>(),
    ) {
        let trees = [hex40(1), hex40(2)];
        let prods = [hex64(1), hex64(2)];
        let hosts = [("macos", "aarch64"), ("linux", "x86_64")];

        let mut steps = vec![json!({
            "suite": "default",
            "check": "cargo_test",
            "outcome": if passed { "executed" } else { "failed" }
        })];
        if duplicate_step {
            steps.push(json!({
                "suite": "default",
                "check": "cargo_test",
                "outcome": "executed"
            }));
        }
        if include_lean_step {
            steps.push(json!({
                "suite": "formal",
                "check": "lean_modules",
                "outcome": "executed"
            }));
        }

        let receipt = json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(7),
            "base_head": hex40(3),
            "candidate_tree": trees[tree_idx],
            "producer_sha256": prods[prod_idx],
            "host_os": hosts[host_idx].0,
            "host_arch": hosts[host_idx].1,
            "manifest_sha256": hex64(4),
            "capture_manifest_sha256": "unused",
            "skip_lean": false,
            "skip_cache_get": false,
            "result": if passed { "passed" } else { "failed" },
            "steps": steps,
        });
        let canon = canonicalize_json_bytes(&serde_json::to_vec(&receipt).unwrap()).unwrap();
        let leaf = leaf_hash(canon.as_bytes());
        let head = LedgerHead::from_tree_head(tree_head(&[leaf]));
        let bundle = AuditBundle {
            schema: AUDIT_BUNDLE_SCHEMA.to_owned(),
            receipt,
            inclusion: InclusionBundle {
                schema: INCLUSION_PROOF_SCHEMA.to_owned(),
                index: 0,
                leaf_hash: digest_hex(&leaf.digest()),
                head: head.clone(),
                proof: Vec::new(),
            },
            consistency: None,
        };
        let earlier = if consistency_verified {
            Some(LedgerHead::empty())
        } else {
            None
        };

        let loose = AuditPolicy {
            schema: POLICY_SCHEMA.to_owned(),
            require_passed: loose_req_passed,
            require_consistency: loose_req_con,
            forbid_duplicate_steps: loose_forbid_dup,
            candidate_tree: loose_pin_tree.then(|| trees[0].clone()),
            base_head: None,
            manifest_sha256: None,
            capture_manifest_sha256: None,
            allowed_producers: Vec::new(),
            allowed_hosts: Vec::new(),
            required_steps: if loose_req_step {
                vec![RequiredStep { suite: "default".to_owned(), check: "cargo_test".to_owned() }]
            } else {
                Vec::new()
            },
        };
        let mut tight = loose.clone();
        if tighten_passed { tight.require_passed = true; }
        if tighten_con { tight.require_consistency = true; }
        if tighten_dup { tight.forbid_duplicate_steps = true; }
        if tighten_tree && tight.candidate_tree.is_none() {
            tight.candidate_tree = Some(trees[0].clone());
        }
        if tighten_step {
            let extra = RequiredStep { suite: "formal".to_owned(), check: "lean_modules".to_owned() };
            if !tight.required_steps.contains(&extra) {
                tight.required_steps.push(extra);
            }
        }
        // Keep `loose` mutable borrow clean.
        loose.validate().unwrap();
        tight.validate().unwrap();

        let eval_loose = evaluate_audit_bundle_policy(&bundle, Some(&head), earlier.as_ref(), &loose).unwrap();
        let eval_tight = evaluate_audit_bundle_policy(&bundle, Some(&head), earlier.as_ref(), &tight).unwrap();

        // Monotonicity: tightening never admits a previously rejected bundle.
        if eval_tight.admitted {
            prop_assert!(eval_loose.admitted);
        }
        // Soundness invariants on admitted verdicts.
        if eval_tight.admitted {
            prop_assert!(eval_tight.violations.is_empty());
            if tight.require_passed {
                prop_assert!(passed);
            }
            if tight.require_consistency {
                prop_assert!(consistency_verified);
            }
            if tight.forbid_duplicate_steps {
                prop_assert!(!duplicate_step);
            }
            if let Some(ref pinned) = tight.candidate_tree {
                prop_assert_eq!(pinned, &trees[tree_idx]);
            }
            if tight.required_steps.iter().any(|s| s.check == "cargo_test") {
                prop_assert!(passed);
            }
            if tight.required_steps.iter().any(|s| s.check == "lean_modules") {
                prop_assert!(include_lean_step);
            }
        } else {
            prop_assert!(!eval_tight.violations.is_empty());
        }
    }
}

#[test]
fn audit_gossip_detects_linearity_gaps_equivocation_and_forged_proofs() {
    let leaves: Vec<LeafHash> = (0usize..8)
        .map(|i| leaf_hash(format!("gossip-main-leaf-{i}").as_bytes()))
        .collect();
    let fork_leaves: Vec<LeafHash> = (0usize..5)
        .map(|i| leaf_hash(format!("gossip-fork-leaf-{i}").as_bytes()))
        .collect();

    let mk_head = |xs: &[LeafHash], n: usize| LedgerHead::from_tree_head(tree_head(&xs[..n]));
    let mk_proof = |xs: &[LeafHash], from: usize, to: usize| {
        let p = consistency_proof(&xs[..to], NonZeroU64::new(from as u64).unwrap()).unwrap();
        ConsistencyBundle {
            schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
            from: mk_head(xs, from),
            to: mk_head(xs, to),
            proof: p.nodes().iter().map(digest_hex).collect(),
        }
    };
    let obs = |label: &str, head: LedgerHead| GossipObservation {
        label: label.to_owned(),
        head,
    };

    // 1. Single checkpoint and duplicate identical observations are consistent.
    let single = audit_gossip(
        &[obs("a", mk_head(&leaves, 3)), obs("b", mk_head(&leaves, 3))],
        &[],
    )
    .unwrap();
    assert_eq!(single.verdict, GossipVerdict::Consistent);
    assert_eq!(single.timeline, vec![mk_head(&leaves, 3)]);
    assert!(single.conflicts.is_empty() && single.gaps.is_empty());

    // 2. Scrambled checkpoints [0, 1, 3, 5, 7] with adjacent proofs 1->3, 3->5, 5->7 are consistent.
    let p1_3 = mk_proof(&leaves, 1, 3);
    let p3_5 = mk_proof(&leaves, 3, 5);
    let p5_7 = mk_proof(&leaves, 5, 7);
    let linear = audit_gossip(
        &[
            obs("ci-7", mk_head(&leaves, 7)),
            obs("ci-1", mk_head(&leaves, 1)),
            obs("genesis", mk_head(&leaves, 0)),
            obs("ci-5", mk_head(&leaves, 5)),
            obs("ci-3", mk_head(&leaves, 3)),
        ],
        &[p5_7.clone(), p1_3.clone(), p3_5.clone()],
    )
    .unwrap();
    assert_eq!(linear.verdict, GossipVerdict::Consistent);
    assert_eq!(
        linear.timeline.iter().map(|h| h.size).collect::<Vec<_>>(),
        vec![0, 1, 3, 5, 7]
    );
    assert_eq!(linear.proofs_verified, 3);

    // 3. Proof 1->5 plus proof 1->3 WITHOUT 3->5 does NOT prove 3 extends to 5 -> gap 3->5.
    let p1_5 = mk_proof(&leaves, 1, 5);
    let gapped = audit_gossip(
        &[
            obs("a", mk_head(&leaves, 1)),
            obs("b", mk_head(&leaves, 3)),
            obs("c", mk_head(&leaves, 5)),
        ],
        &[p1_3.clone(), p1_5],
    )
    .unwrap();
    assert_eq!(gapped.verdict, GossipVerdict::Incomplete);
    assert_eq!(gapped.gaps.len(), 1);
    assert_eq!(gapped.gaps[0].from.size, 3);
    assert_eq!(gapped.gaps[0].to.size, 5);

    // 4. Direct checkpoint-vs-checkpoint split-view at size 3 -> Equivocation with
    //    `between_observations == true` and exact root-to-source witnesses.
    let direct_fork = audit_gossip(
        &[
            obs("mirror-a", mk_head(&leaves, 3)),
            obs("mirror-b", mk_head(&fork_leaves, 3)),
        ],
        &[],
    )
    .unwrap();
    assert_eq!(direct_fork.verdict, GossipVerdict::Equivocation);
    assert_eq!(direct_fork.conflicts.len(), 1);
    assert_eq!(direct_fork.conflicts[0].size, 3);
    assert!(direct_fork.conflicts[0].between_observations);
    assert_eq!(direct_fork.conflicts[0].roots.len(), 2);
    assert!(
        direct_fork.conflicts[0]
            .witnesses
            .contains(&ConflictWitness {
                kind: ConflictSourceKind::Observation,
                label: "mirror-a".to_owned(),
                root: mk_head(&leaves, 3).root,
            })
    );
    assert!(
        direct_fork.conflicts[0]
            .witnesses
            .contains(&ConflictWitness {
                kind: ConflictSourceKind::Observation,
                label: "mirror-b".to_owned(),
                root: mk_head(&fork_leaves, 3).root,
            })
    );

    // 5. Indirect checkpoint-vs-proof-endpoint conflict (unrelated valid proof from
    //    another ledger against a single trusted checkpoint) -> ProofConflict (fail-closed,
    //    `between_observations == false`, provenance explicitly tagged).
    let fork_p2_4 = mk_proof(&fork_leaves, 2, 4);
    let indirect_fork = audit_gossip(&[obs("main-2", mk_head(&leaves, 2))], &[fork_p2_4]).unwrap();
    assert_eq!(indirect_fork.verdict, GossipVerdict::ProofConflict);
    assert_eq!(indirect_fork.conflicts.len(), 1);
    assert_eq!(indirect_fork.conflicts[0].size, 2);
    assert!(!indirect_fork.conflicts[0].between_observations);
    assert!(
        indirect_fork.conflicts[0]
            .witnesses
            .contains(&ConflictWitness {
                kind: ConflictSourceKind::Observation,
                label: "main-2".to_owned(),
                root: mk_head(&leaves, 2).root,
            })
    );
    assert!(
        indirect_fork.conflicts[0]
            .witnesses
            .contains(&ConflictWitness {
                kind: ConflictSourceKind::ProofEndpoint,
                label: "proof[0].from".to_owned(),
                root: mk_head(&fork_leaves, 2).root,
            })
    );

    // 6. Forged proof is rejected with LedgerError::Proof; invalid bounds/labels fail with InvalidInput.
    let mut forged = p1_3.clone();
    forged.proof[0] = "0".repeat(64);
    assert!(matches!(
        audit_gossip(&[obs("a", mk_head(&leaves, 1))], &[forged]),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        audit_gossip(&[], &[]),
        Err(LedgerError::InvalidInput(_))
    ));
    assert!(matches!(
        audit_gossip(&[obs("bad\nlabel", mk_head(&leaves, 1))], &[]),
        Err(LedgerError::InvalidInput(_))
    ));
    let too_many_obs: Vec<GossipObservation> = (0..=MAX_GOSSIP_CHECKPOINTS)
        .map(|i| obs(&format!("o{i}"), mk_head(&leaves, 1)))
        .collect();
    assert!(matches!(
        audit_gossip(&too_many_obs, &[]),
        Err(LedgerError::InvalidInput(_))
    ));
    let too_many_proofs: Vec<ConsistencyBundle> =
        (0..=MAX_GOSSIP_PROOFS).map(|_| p1_3.clone()).collect();
    assert!(matches!(
        audit_gossip(&[obs("a", mk_head(&leaves, 1))], &too_many_proofs),
        Err(LedgerError::InvalidInput(_))
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn proptest_audit_gossip_linearity_completeness_and_fork_rejection(
        size_mask in 1u16..=u16::MAX,
        include_genesis in any::<bool>(),
        omit_edge_mask in any::<u16>(),
        inject_fork in any::<bool>(),
    ) {
        let main_leaves: Vec<LeafHash> = (0usize..17)
            .map(|i| leaf_hash(format!("prop-gossip-main-{i}").as_bytes()))
            .collect();
        let alt_leaves: Vec<LeafHash> = (0usize..17)
            .map(|i| leaf_hash(format!("prop-gossip-alt-{i}").as_bytes()))
            .collect();

        let mut sizes: Vec<usize> = Vec::new();
        if include_genesis {
            sizes.push(0);
        }
        for bit in 0..16usize {
            if (size_mask >> bit) & 1 == 1 {
                sizes.push(bit + 1);
            }
        }
        let mut observations: Vec<GossipObservation> = sizes
            .iter()
            .rev()
            .map(|&s| GossipObservation {
                label: format!("obs-{s}"),
                head: LedgerHead::from_tree_head(tree_head(&main_leaves[..s])),
            })
            .collect();

        let mut proofs = Vec::new();
        let mut expected_gaps = 0usize;
        for (idx, w) in sizes.windows(2).enumerate() {
            let from = w[0];
            let to = w[1];
            if from == 0 {
                continue;
            }
            if ((omit_edge_mask >> (idx % 16)) & 1) == 0 {
                let p = consistency_proof(&main_leaves[..to], NonZeroU64::new(from as u64).unwrap()).unwrap();
                proofs.push(ConsistencyBundle {
                    schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
                    from: LedgerHead::from_tree_head(tree_head(&main_leaves[..from])),
                    to: LedgerHead::from_tree_head(tree_head(&main_leaves[..to])),
                    proof: p.nodes().iter().map(digest_hex).collect(),
                });
            } else {
                expected_gaps += 1;
            }
        }

        let fork_target = sizes.iter().copied().find(|&s| s >= 1);
        if inject_fork && let Some(fsz) = fork_target {
            observations.push(GossipObservation {
                label: format!("fork-{fsz}"),
                head: LedgerHead::from_tree_head(tree_head(&alt_leaves[..fsz])),
            });
        }

        let report = audit_gossip(&observations, &proofs).unwrap();
        if inject_fork && let Some(fsz) = fork_target {
            prop_assert_eq!(report.verdict, GossipVerdict::Equivocation);
            prop_assert!(report.conflicts.iter().any(|c| c.size == fsz as u64));
        } else if expected_gaps == 0 {
            prop_assert_eq!(report.verdict, GossipVerdict::Consistent);
            prop_assert_eq!(
                report.timeline.iter().map(|h| h.size as usize).collect::<Vec<_>>(),
                sizes
            );
            prop_assert!(report.gaps.is_empty());
        } else {
            prop_assert_eq!(report.verdict, GossipVerdict::Incomplete);
            prop_assert_eq!(report.gaps.len(), expected_gaps);
        }
    }
}

#[test]
fn quorum_policy_parsing_validation_and_pin_overrides() {
    let valid_toml = format!(
        r#"
schema = "{QUORUM_POLICY_SCHEMA}"
require_consistency = true
require_distinct_runs = true
require_same_base_head = true
require_same_manifest = false
candidate_tree = "{tree}"

[[obligations]]
id = "linux-ci"
require_passed = true
allowed_hosts = [{{ os = "linux", arch = "x86_64" }}]
required_steps = [{{ suite = "default", check = "cargo_test" }}]

[[obligations]]
id = "macos-ci"
allowed_hosts = [{{ os = "macos", arch = "aarch64" }}]
required_steps = [{{ suite = "default", check = "cargo_test" }}]
"#,
        tree = hex40(10),
    );
    let parsed = parse_quorum_policy(&valid_toml).unwrap();
    assert_eq!(parsed.obligations.len(), 2);
    assert!(parsed.require_distinct_runs);
    assert!(parsed.require_same_base_head);
    assert!(!parsed.require_same_manifest);

    // Same candidate_tree override and new base_head pin succeed monotonically.
    let tightened = parsed
        .with_pin_overrides(Some(&hex40(10)), Some(&hex40(20)))
        .unwrap();
    assert_eq!(
        tightened.candidate_tree.as_deref(),
        Some(hex40(10).as_str())
    );
    assert_eq!(tightened.base_head.as_deref(), Some(hex40(20).as_str()));

    // Conflicting pin override is refused.
    assert!(matches!(
        parsed.with_pin_overrides(Some(&hex40(11)), None),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("conflicts")
    ));

    // Unknown fields, empty obligations, duplicate IDs, and >MAX_QUORUM_OBLIGATIONS fail.
    let unknown_field = format!("{valid_toml}\nunknown_extra = true\n");
    assert!(matches!(
        parse_quorum_policy(&unknown_field),
        Err(LedgerError::InvalidInput(_))
    ));

    let empty_obs = format!("schema = \"{QUORUM_POLICY_SCHEMA}\"\nobligations = []\n");
    assert!(matches!(
        parse_quorum_policy(&empty_obs),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("at least one obligation")
    ));

    let dup_obs = format!(
        "schema = \"{QUORUM_POLICY_SCHEMA}\"\n[[obligations]]\nid = \"ci\"\n[[obligations]]\nid = \"ci\"\n"
    );
    assert!(matches!(
        parse_quorum_policy(&dup_obs),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("duplicate id")
    ));

    let mut too_many = format!("schema = \"{QUORUM_POLICY_SCHEMA}\"\n");
    for i in 0..=MAX_QUORUM_OBLIGATIONS {
        too_many.push_str(&format!("[[obligations]]\nid = \"ob-{i}\"\n"));
    }
    assert!(matches!(
        parse_quorum_policy(&too_many),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("exceeds maximum")
    ));
}

#[test]
fn quorum_bipartite_matching_solves_non_greedy_assignment_and_detects_impossible_quorums() {
    // Non-greedy case: obligation 0 prefers newest entry #2 (also matches #1),
    // obligation 1 matches ONLY #2. A greedy matcher fails, while Kuhn finds (0->#1, 1->#2).
    let assigned = quorum::match_distinct_witnesses(&[vec![2, 1], vec![2]]).unwrap();
    assert_eq!(assigned, vec![1, 2]);

    // 3-step augmenting chain: ob0->{3,2}, ob1->{3,1}, ob2->{3} -> all 3 distinct!
    let chain = quorum::match_distinct_witnesses(&[vec![3, 2], vec![3, 1], vec![3]]).unwrap();
    assert_eq!(chain.len(), 3);
    assert_eq!(chain.iter().copied().collect::<BTreeSet<_>>().len(), 3);
    assert_eq!(chain[2], 3);

    // Impossible Pigeonhole case: 3 obligations sharing only 2 entries -> Err(2).
    assert_eq!(
        quorum::match_distinct_witnesses(&[vec![10, 9], vec![10, 9], vec![10, 9]]),
        Err(2)
    );
}

#[cfg(unix)]
#[test]
fn quorum_ledger_gate_bundle_verify_and_safe_export_cover_all_invariants() {
    use std::os::unix::fs::PermissionsExt;

    let scratch = ScratchDir::create("merci-quorum-gate", false).unwrap();
    let dir = scratch.path().join("ledger");
    init_ledger(&dir).unwrap();

    let mk_receipt = |run_seed: u8,
                      tree: &str,
                      base: &str,
                      manifest: &str,
                      os: &str,
                      arch: &str,
                      steps: Value| {
        serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(run_seed),
            "base_head": base,
            "candidate_tree": tree,
            "producer_sha256": hex64(30),
            "host_os": os,
            "host_arch": arch,
            "manifest_sha256": manifest,
            "capture_manifest_sha256": "unused",
            "skip_lean": false,
            "skip_cache_get": false,
            "result": "passed",
            "steps": steps,
        }))
        .unwrap()
    };

    let tree_old = hex40(10);
    let tree_new = hex40(11);
    let base_a = hex40(20);
    let base_b = hex40(21);
    let man_a = hex64(50);
    let man_b = hex64(51);

    // Entry 0: tree_old, linux CI (cargo_test only)
    let r0 = mk_receipt(
        1,
        &tree_old,
        &base_a,
        &man_a,
        "linux",
        "x86_64",
        json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
    );
    let o0 = append_receipt_bytes(&dir, &r0).unwrap();

    // Entry 1: tree_old, macOS CI + lean_modules (satisfies BOTH general-ci and lean-proofs!)
    let r1 = mk_receipt(
        2,
        &tree_old,
        &base_a,
        &man_a,
        "macos",
        "aarch64",
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "executed" },
            { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
        ]),
    );
    let _o1 = append_receipt_bytes(&dir, &r1).unwrap();

    // Entry 2: tree_new, linux CI only (incomplete quorum: missing lean-proofs)
    let r2 = mk_receipt(
        3,
        &tree_new,
        &base_a,
        &man_a,
        "linux",
        "x86_64",
        json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
    );
    let o2 = append_receipt_bytes(&dir, &r2).unwrap();

    // Policy has 2 obligations:
    // - "ci": needs default:cargo_test (matches BOTH #1 and #0 on tree_old, newest-first is [#1, #0])
    // - "lean": needs ledger-proofs:lean_modules (matches ONLY #1 on tree_old!)
    // Exact Kuhn matching must skip incomplete tree_new, backtrack on tree_old, and pick ci->#0, lean->#1.
    let policy = QuorumPolicy {
        schema: QUORUM_POLICY_SCHEMA.to_owned(),
        require_consistency: true,
        require_distinct_runs: true,
        require_same_base_head: true,
        require_same_manifest: true,
        candidate_tree: None,
        base_head: Some(base_a.clone()),
        obligations: vec![
            QuorumObligation {
                id: "ci".to_owned(),
                require_passed: true,
                forbid_duplicate_steps: true,
                manifest_sha256: None,
                capture_manifest_sha256: None,
                allowed_producers: vec![hex64(30)],
                allowed_hosts: vec![],
                required_steps: vec![RequiredStep {
                    suite: "default".to_owned(),
                    check: "cargo_test".to_owned(),
                }],
            },
            QuorumObligation {
                id: "lean".to_owned(),
                require_passed: true,
                forbid_duplicate_steps: true,
                manifest_sha256: None,
                capture_manifest_sha256: None,
                allowed_producers: vec![hex64(30)],
                allowed_hosts: vec![HostSpec {
                    os: "macos".to_owned(),
                    arch: "aarch64".to_owned(),
                }],
                required_steps: vec![RequiredStep {
                    suite: "ledger-proofs".to_owned(),
                    check: "lean_modules".to_owned(),
                }],
            },
        ],
    };

    let private_out = scratch.path().join("quorum-out");
    fs::create_dir(&private_out).unwrap();
    fs::set_permissions(&private_out, fs::Permissions::from_mode(0o700)).unwrap();
    let exported = private_out.join("quorum.bundle.json");

    let outcome =
        evaluate_and_export_ledger_quorum(&dir, Some(&o0.head), &policy, Some(&exported)).unwrap();
    assert_eq!(outcome.candidate_tree, tree_old);
    assert!(outcome.consistency_verified);
    assert_eq!(outcome.earlier_head.as_ref(), Some(&o0.head));
    assert_eq!(outcome.evaluation.verified.witnesses.len(), 2);
    // Kuhn assigned ci -> #0 and lean -> #1!
    assert_eq!(outcome.evaluation.verified.witnesses[0].obligation_id, "ci");
    assert_eq!(outcome.evaluation.verified.witnesses[0].index, 0);
    assert_eq!(
        outcome.evaluation.verified.witnesses[1].obligation_id,
        "lean"
    );
    assert_eq!(outcome.evaluation.verified.witnesses[1].index, 1);

    // Round-trip exported file via read_quorum_bundle_file + evaluate_quorum_bundle_policy.
    let reloaded = read_quorum_bundle_file(&exported).unwrap();
    let eval =
        evaluate_quorum_bundle_policy(&reloaded, Some(&o2.head), Some(&o0.head), &policy).unwrap();
    assert!(eval.admitted);
    assert!(eval.violations.is_empty());

    // Pinning candidate_tree = tree_new fails because tree_new is missing "lean".
    let pinned_new = policy.with_pin_overrides(Some(&tree_new), None).unwrap();
    let err = evaluate_ledger_quorum(&dir, Some(&o0.head), &pinned_new).unwrap_err();
    assert!(
        matches!(err, LedgerError::Policy(ref m) if m.contains("missing:") && m.contains("lean")),
        "expected missing obligation diagnostic, got: {err}"
    );

    // Omitting earlier checkpoint fails require_consistency = true.
    let err_no_con = evaluate_ledger_quorum(&dir, None, &policy).unwrap_err();
    assert!(matches!(err_no_con, LedgerError::Policy(ref m) if m.contains("consistency")));

    // Duplicate-run replay bundle: reuse witness #1 for BOTH "ci" and "lean".
    let mut replay_bundle = reloaded.clone();
    replay_bundle.witnesses[0].receipt = replay_bundle.witnesses[1].receipt.clone();
    replay_bundle.witnesses[0].inclusion = replay_bundle.witnesses[1].inclusion.clone();
    let replay_eval =
        evaluate_quorum_bundle_policy(&replay_bundle, Some(&o2.head), Some(&o0.head), &policy)
            .unwrap();
    assert!(!replay_eval.admitted);
    assert!(replay_eval.violations.iter().any(|v| matches!(
        v,
        QuorumViolation::DuplicateWitnessRun {
            first_obligation_id,
            second_obligation_id,
            ..
        } if first_obligation_id == "ci" && second_obligation_id == "lean"
    )));

    // Relaxing require_distinct_runs = false admits the same replay bundle (monotonicity!).
    let mut relaxed = policy.clone();
    relaxed.require_distinct_runs = false;
    let relaxed_eval =
        evaluate_quorum_bundle_policy(&replay_bundle, Some(&o2.head), Some(&o0.head), &relaxed)
            .unwrap();
    assert!(relaxed_eval.admitted);

    // Divergent base_head & manifest_sha256 detection.
    let r3 = mk_receipt(
        4,
        &tree_new,
        &base_b,
        &man_b,
        "macos",
        "aarch64",
        json!([
            { "suite": "default", "check": "cargo_test", "outcome": "executed" },
            { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
        ]),
    );
    let o3 = append_receipt_bytes(&dir, &r3).unwrap();
    let mut loose_base = policy.clone();
    loose_base.base_head = None;
    loose_base.candidate_tree = Some(tree_new.clone());
    // With require_same_base_head = true and require_same_manifest = true, r2 (base_a, man_a)
    // and r3 (base_b, man_b) cannot form a quorum on tree_new.
    assert!(matches!(
        evaluate_ledger_quorum(&dir, Some(&o0.head), &loose_base),
        Err(LedgerError::Policy(_))
    ));
    // Relaxing both flags allows r2 + r3 to form a quorum on tree_new!
    loose_base.require_same_base_head = false;
    loose_base.require_same_manifest = false;
    let mixed = evaluate_ledger_quorum(&dir, Some(&o0.head), &loose_base).unwrap();
    assert_eq!(mixed.candidate_tree, tree_new);
    // Evaluating that mixed bundle against the strict policy reports BOTH divergences.
    let mut strict_mixed_check = loose_base.clone();
    strict_mixed_check.require_same_base_head = true;
    strict_mixed_check.require_same_manifest = true;
    let div_eval = evaluate_quorum_bundle_policy(
        &mixed.bundle,
        Some(&o3.head),
        Some(&o0.head),
        &strict_mixed_check,
    )
    .unwrap();
    assert!(!div_eval.admitted);
    assert!(
        div_eval
            .violations
            .iter()
            .any(|v| matches!(v, QuorumViolation::BaseHeadDivergence { .. }))
    );
    assert!(
        div_eval
            .violations
            .iter()
            .any(|v| matches!(v, QuorumViolation::ManifestDivergence { .. }))
    );

    // Cryptographic & structural refusals:
    // 1. Mismatched witness candidate_tree rejected by verify_quorum_bundle.
    let mut mismatched_tree_bundle = reloaded.clone();
    mismatched_tree_bundle.candidate_tree = tree_new.clone();
    assert!(matches!(
        verify_quorum_bundle(&mismatched_tree_bundle, Some(&o2.head), Some(&o0.head)),
        Err(LedgerError::InvalidInput(ref m)) if m.contains("candidate_tree")
    ));
    // 2. Duplicate JSON key injected into an otherwise valid quorum bundle is
    //    rejected specifically by duplicate-key canonicalization.
    let valid_json = fs::read_to_string(&exported).unwrap();
    let dup_key_json = valid_json.replacen(
        &format!("\"schema\": \"{QUORUM_BUNDLE_SCHEMA}\","),
        &format!("\"schema\": \"{QUORUM_BUNDLE_SCHEMA}\", \"schema\": \"{QUORUM_BUNDLE_SCHEMA}\","),
        1,
    );
    assert_ne!(dup_key_json, valid_json);
    assert!(matches!(
        parse_quorum_bundle(dup_key_json.as_bytes()),
        Err(LedgerError::InvalidInput(_))
    ));
    // 3. write_quorum_bundle_file safety checks: forged bundle, overwrite, inside-ledger,
    //    non-private parent, substitution fault, and post-publication dir-sync fault.
    let mut forged = reloaded.clone();
    forged.witnesses[0].inclusion.proof.push(hex64(99));
    assert!(matches!(
        write_quorum_bundle_file(&private_out.join("forged.json"), &forged, Some(&dir)),
        Err(LedgerError::Proof(_))
    ));
    assert!(matches!(
        write_quorum_bundle_file(&exported, &reloaded, Some(&dir)),
        Err(LedgerError::Path(ref m)) if m.contains("overwrite")
    ));
    assert!(matches!(
        write_quorum_bundle_file(&dir.join("inside.json"), &reloaded, Some(&dir)),
        Err(LedgerError::Path(ref m)) if m.contains("inside ledger")
    ));
    let public_out = scratch.path().join("public-quorum-out");
    fs::create_dir(&public_out).unwrap();
    fs::set_permissions(&public_out, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(matches!(
        write_quorum_bundle_file(&public_out.join("q.json"), &reloaded, Some(&dir)),
        Err(LedgerError::Path(ref m)) if m.contains("private")
    ));
    assert!(matches!(
        quorum::write_quorum_bundle_file_inner(
            &private_out.join("sub.json"),
            &reloaded,
            Some(&dir),
            policy::BundleWriteFault::SubstituteTempFile,
        ),
        Err(LedgerError::Path(ref m)) if m.contains("replaced before publication")
    ));
    assert!(!private_out.join("sub.json").exists());
    assert!(matches!(
        quorum::write_quorum_bundle_file_inner(
            &private_out.join("fsync.json"),
            &reloaded,
            Some(&dir),
            policy::BundleWriteFault::FailDirSyncAfterLink,
        ),
        Err(LedgerError::Io { ref context, .. }) if context.contains("quorum bundle published")
    ));

    // Deterministic relocation faults across staging->linkat and across linkat->return:
    // moving the locked export parent inside the verified ledger during either window
    // is detected via the pinned ledger inode, returns LedgerError::Path, and leaves
    // no published file inside the relocated directory.
    let pre_reloc_dir = scratch.path().join("pre-reloc-out");
    fs::create_dir(&pre_reloc_dir).unwrap();
    fs::set_permissions(&pre_reloc_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let pre_reloc_err = quorum::evaluate_and_export_ledger_quorum_inner(
        &dir,
        Some(&o0.head),
        &policy,
        Some(&pre_reloc_dir.join("pre.quorum.json")),
        policy::BundleWriteFault::RelocateParentInsideLedgerBeforeLink,
    )
    .unwrap_err();
    assert!(
        matches!(pre_reloc_err, LedgerError::Path(ref m) if m.contains("inside ledger")),
        "expected pre-link relocation refusal, got: {pre_reloc_err}"
    );
    assert!(!dir.join(".relocated-before-link/pre.quorum.json").exists());
    let _ = fs::remove_dir_all(dir.join(".relocated-before-link"));

    let post_reloc_dir = scratch.path().join("post-reloc-out");
    fs::create_dir(&post_reloc_dir).unwrap();
    fs::set_permissions(&post_reloc_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let post_reloc_err = quorum::evaluate_and_export_ledger_quorum_inner(
        &dir,
        Some(&o0.head),
        &policy,
        Some(&post_reloc_dir.join("post.quorum.json")),
        policy::BundleWriteFault::RelocateParentInsideLedgerAfterLink,
    )
    .unwrap_err();
    assert!(
        matches!(post_reloc_err, LedgerError::Path(ref m) if m.contains("relocated inside ledger")),
        "expected post-link relocation detection, got: {post_reloc_err}"
    );
    assert!(!dir.join(".relocated-after-link/post.quorum.json").exists());
    let _ = fs::remove_dir_all(dir.join(".relocated-after-link"));

    // Deterministic ancestor-walk failures before and after `linkat`: both clean up
    // our staged/linked inode and report explicit containment + publication context.
    let pre_walk_dir = scratch.path().join("pre-walk-err-out");
    fs::create_dir(&pre_walk_dir).unwrap();
    fs::set_permissions(&pre_walk_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let pre_walk_err = quorum::evaluate_and_export_ledger_quorum_inner(
        &dir,
        Some(&o0.head),
        &policy,
        Some(&pre_walk_dir.join("pre-walk.quorum.json")),
        policy::BundleWriteFault::FailContainmentCheckBeforeLink,
    )
    .unwrap_err();
    assert!(
        matches!(
            pre_walk_err,
            LedgerError::Io { ref context, .. }
                if context.contains("before link") && context.contains("cleaned up")
        ),
        "expected pre-link containment walk error with cleanup note, got: {pre_walk_err}"
    );
    assert_eq!(fs::read_dir(&pre_walk_dir).unwrap().count(), 0);

    let post_walk_dir = scratch.path().join("post-walk-err-out");
    fs::create_dir(&post_walk_dir).unwrap();
    fs::set_permissions(&post_walk_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let post_walk_err = quorum::evaluate_and_export_ledger_quorum_inner(
        &dir,
        Some(&o0.head),
        &policy,
        Some(&post_walk_dir.join("post-walk.quorum.json")),
        policy::BundleWriteFault::FailContainmentCheckAfterLink,
    )
    .unwrap_err();
    assert!(
        matches!(
            post_walk_err,
            LedgerError::Io { ref context, .. }
                if context.contains("linked at")
                    && context.contains("removed after post-link containment verification failed")
        ),
        "expected post-link containment walk error with publication + removal context, got: {post_walk_err}"
    );
    assert_eq!(fs::read_dir(&post_walk_dir).unwrap().count(), 0);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn proptest_quorum_matching_completeness_and_pigeonhole_truncation(
        k in 1usize..=5,
        n in 1usize..=8,
        edge_bits in prop::collection::vec(any::<u8>(), 5),
    ) {
        // Build random bipartite adjacency (newest-first descending entry indices).
        let mut full_adj: Vec<Vec<usize>> = Vec::with_capacity(k);
        let mut trunc_adj: Vec<Vec<usize>> = Vec::with_capacity(k);
        for &bits in edge_bits.iter().take(k) {
            let mut row = Vec::new();
            for v in (0..n).rev() {
                if (bits >> v) & 1 == 1 {
                    row.push(v);
                }
            }
            let truncated = row.iter().copied().take(k).collect();
            full_adj.push(row);
            trunc_adj.push(truncated);
        }

        // Brute-force oracle for existence of a distinct matching of size k.
        fn brute_exists(u: usize, adj: &[Vec<usize>], used: u16) -> bool {
            if u == adj.len() {
                return true;
            }
            for &v in &adj[u] {
                if (used & (1u16 << v)) == 0 && brute_exists(u + 1, adj, used | (1u16 << v)) {
                    return true;
                }
            }
            false
        }
        let exists = brute_exists(0, &full_adj, 0);

        // Both the full graph and the Pigeonhole top-K truncated graph must agree with the oracle!
        let res_full = quorum::match_distinct_witnesses(&full_adj);
        let res_trunc = quorum::match_distinct_witnesses(&trunc_adj);
        prop_assert_eq!(res_full.is_ok(), exists);
        prop_assert_eq!(res_trunc.is_ok(), exists);
        if let Ok(assigned) = res_trunc {
            prop_assert_eq!(assigned.len(), k);
            let mut seen = BTreeSet::new();
            for (u, &v) in assigned.iter().enumerate() {
                prop_assert!(full_adj[u].contains(&v));
                prop_assert!(seen.insert(v));
            }
        }
    }
}

#[test]
fn encode_checkpoint_and_consistency_json_enforce_invariants() {
    // Empty head and non-empty head round-trip cleanly.
    let empty = LedgerHead::empty();
    let empty_json = encode_checkpoint_json(&empty).unwrap();
    assert!(empty_json.ends_with('\n'));
    assert_eq!(
        parse_checkpoint_bytes(empty_json.as_bytes()).unwrap(),
        empty
    );

    let non_empty = LedgerHead {
        size: 7,
        root: "ab".repeat(32),
    };
    let non_empty_json = encode_checkpoint_json(&non_empty).unwrap();
    assert_eq!(
        parse_checkpoint_bytes(non_empty_json.as_bytes()).unwrap(),
        non_empty
    );

    // Invalid empty-tree root and malformed hex are rejected.
    let bad_empty = LedgerHead {
        size: 0,
        root: "ab".repeat(32),
    };
    assert!(matches!(
        encode_checkpoint_json(&bad_empty),
        Err(LedgerError::InvalidInput(_))
    ));
    let bad_hex = LedgerHead {
        size: 1,
        root: "not-hex".to_owned(),
    };
    assert!(matches!(
        encode_checkpoint_json(&bad_hex),
        Err(LedgerError::InvalidInput(_))
    ));

    // Real RFC 9162 consistency proof encodes and round-trips; forged proof fails closed.
    let l0 = titania::tree::leaf_hash(b"{\"k\":0}");
    let l1 = titania::tree::leaf_hash(b"{\"k\":1}");
    let h1 = LedgerHead::from_tree_head(titania::tree::tree_head(&[l0]));
    let h2 = LedgerHead::from_tree_head(titania::tree::tree_head(&[l0, l1]));
    let proof = titania::tree::consistency_proof(&[l0, l1], NonZeroU64::new(1).unwrap()).unwrap();
    let bundle = ConsistencyBundle {
        schema: CONSISTENCY_PROOF_SCHEMA.to_owned(),
        from: h1,
        to: h2,
        proof: proof.nodes().iter().map(|d| format!("{d:x}")).collect(),
    };
    let encoded = encode_consistency_bundle_json(&bundle).unwrap();
    assert!(encoded.ends_with('\n'));
    assert_eq!(
        parse_consistency_bundle(encoded.as_bytes()).unwrap(),
        bundle
    );

    let mut forged = bundle.clone();
    forged.proof[0] = "00".repeat(32);
    assert!(matches!(
        encode_consistency_bundle_json(&forged),
        Err(LedgerError::Proof(_))
    ));
}

#[cfg(unix)]
#[test]
fn encode_checkpoint_json_matches_write_checkpoint_bytes() {
    use std::os::unix::fs::PermissionsExt as _;

    let scratch = crate::capture::toolchain::ScratchDir::create("cp-encode-parity", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("cp");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp_file = cp_dir.join("head.checkpoint.json");

    init_ledger(&ledger).unwrap();
    let appended = append_receipt_bytes(
        &ledger,
        &sample_receipt_bytes(1, "passed", "executed", false),
    )
    .unwrap();
    write_checkpoint(&ledger, &cp_file).unwrap();

    let disk_bytes = fs::read(&cp_file).unwrap();
    let encoded = encode_checkpoint_json(&appended.head).unwrap();
    assert_eq!(encoded.as_bytes(), disk_bytes.as_slice());
}
