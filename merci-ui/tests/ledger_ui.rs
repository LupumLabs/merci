//! Determinism, HTML escaping, and end-to-end CLI tests for `merci-ui ledger`.

use std::fs;
use std::process::Command;

use merci::capture::toolchain::ScratchDir;
use merci::ledger::{
    AuditPolicy, GossipObservation, HostSpec, LedgerHead, LedgerSnapshot, MAX_QUORUM_POLICY_BYTES,
    POLICY_SCHEMA, QUORUM_POLICY_SCHEMA, QuorumObligation, QuorumPolicy, RECEIPT_SCHEMA,
    ReceiptDisposition, RequiredStep, VerifiedReceiptRecord, VerifiedStepRecord,
    append_receipt_bytes, audit_gossip, encode_checkpoint_json, encode_quorum_bundle_json,
    evaluate_audit_bundle_policy, evaluate_quorum_bundle_policy, init_ledger, parse_audit_bundle,
    parse_checkpoint_bytes, parse_consistency_bundle, parse_quorum_bundle, prove_consistency,
    read_checkpoint_file, read_quorum_policy_file, verify_audit_bundle, verify_ledger,
    write_checkpoint,
};
use merci::verify::StepOutcome;
use serde_json::{Value, json};
use wills::Sha256;

const UI_BIN: &str = env!("CARGO_BIN_EXE_merci-ui");

fn hex64(seed: u8) -> String {
    format!("{seed:02x}").repeat(32)
}

fn hex40(seed: u8) -> String {
    format!("{seed:02x}").repeat(20)
}

#[test]
fn render_ledger_is_deterministic_escapes_untrusted_html_and_matches_json() {
    let xss = "<script>alert(\"xss\")</script>'&";
    let snapshot = LedgerSnapshot {
        head: LedgerHead {
            size: 2,
            root: hex64(0xab),
        },
        consistency_verified: true,
        earlier_head: None,
        consistency: None,
        entries: vec![
            VerifiedReceiptRecord {
                index: 0,
                run_id: hex64(1),
                leaf_hash: hex64(2),
                result: ReceiptDisposition::Passed,
                base_head: hex40(3),
                candidate_tree: hex40(4),
                producer_sha256: hex64(5),
                host_os: xss.to_owned(),
                host_arch: "aarch64".to_owned(),
                manifest_sha256: hex64(6),
                capture_manifest_sha256: "unused".to_owned(),
                skip_lean: false,
                skip_cache_get: false,
                steps: vec![VerifiedStepRecord {
                    suite: xss.to_owned(),
                    check: format!("check:{xss}"),
                    outcome: StepOutcome::Executed,
                }],
                inclusion_proof: vec![hex64(11)],
                committed_receipt: None,
            },
            VerifiedReceiptRecord {
                index: 1,
                run_id: hex64(10),
                leaf_hash: hex64(11),
                result: ReceiptDisposition::Failed,
                base_head: hex40(12),
                candidate_tree: hex40(13),
                producer_sha256: hex64(14),
                host_os: "linux".to_owned(),
                host_arch: "x86_64".to_owned(),
                manifest_sha256: hex64(15),
                capture_manifest_sha256: hex64(16),
                skip_lean: true,
                skip_cache_get: false,
                steps: vec![
                    VerifiedStepRecord {
                        suite: "formal".to_owned(),
                        check: "lean_modules".to_owned(),
                        outcome: StepOutcome::Skipped,
                    },
                    VerifiedStepRecord {
                        suite: "formal".to_owned(),
                        check: "cargo_test".to_owned(),
                        outcome: StepOutcome::Failed,
                    },
                ],
                inclusion_proof: vec![hex64(2)],
                committed_receipt: None,
            },
        ],
    };

    let first = merci_ui::render_ledger(&snapshot, xss).unwrap();
    let second = merci_ui::render_ledger(&snapshot, xss).unwrap();
    assert_eq!(first, second, "render_ledger must be deterministic");

    let names: Vec<&str> = first.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(
        names,
        [
            "style.css",
            "merci.js",
            "index.html",
            "ledger.json",
            "checkpoint.json",
            "receipt-0.bundle.json",
            "receipt-1.bundle.json",
        ]
    );

    let html = &first[2].1;
    let json_text = &first[3].1;
    let cp_text = &first[4].1;
    assert_eq!(
        parse_checkpoint_bytes(cp_text.as_bytes()).unwrap(),
        snapshot.head
    );
    assert!(html.contains(&Sha256::of(cp_text.as_bytes()).to_string()));
    assert!(html.contains("id=\"gossip\""));

    // Invalid empty-tree root in a synthetic snapshot is rejected by render_ledger.
    let mut bad_empty = snapshot.clone();
    bad_empty.head = LedgerHead {
        size: 0,
        root: hex64(0xab),
    };
    bad_empty.entries.clear();
    assert!(merci_ui::render_ledger(&bad_empty, "bad").is_err());

    // Non-trivial earlier_head without a consistency proof is rejected by render_ledger.
    let mut missing_con = snapshot.clone();
    missing_con.earlier_head = Some(LedgerHead {
        size: 1,
        root: hex64(0xcd),
    });
    missing_con.consistency = None;
    assert!(merci_ui::render_ledger(&missing_con, "missing-con").is_err());
    assert!(
        !html.contains("<script>alert"),
        "unescaped script tag leaked into HTML"
    );
    assert!(
        html.contains("&lt;script&gt;alert(&quot;xss&quot;)&lt;/script&gt;&#39;&amp;"),
        "expected HTML-escaped payload"
    );
    assert!(html.contains(&snapshot.head.root));
    assert!(html.contains("verified append-only prefix"));
    assert!(html.contains(&Sha256::of(json_text.as_bytes()).to_string()));

    let doc: Value = serde_json::from_str(json_text).unwrap();
    assert_eq!(doc["schema"], merci_ui::LEDGER_VIEW_SCHEMA);
    assert_eq!(doc["head"]["size"], 2);
    assert_eq!(doc["head"]["root"], snapshot.head.root);
    assert_eq!(doc["consistency_verified"], true);
    assert_eq!(doc["counts"]["total"], 2);
    assert_eq!(doc["counts"]["passed"], 1);
    assert_eq!(doc["counts"]["incomplete"], 0);
    assert_eq!(doc["counts"]["failed"], 1);
}

#[cfg(unix)]
#[test]
fn merci_ui_ledger_cli_renders_verified_ledger_and_refuses_overlapping_out_or_bad_checkpoint() {
    use std::os::unix::fs::PermissionsExt as _;

    let scratch = ScratchDir::create("merci-ui-ledger", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp = cp_dir.join("ci.checkpoint.json");
    let out = scratch.path().join("site");

    let make_receipt = |seed: u8, result: &str, outcome: &str| {
        serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(seed),
            "base_head": hex40(seed.wrapping_add(1)),
            "candidate_tree": hex40(seed.wrapping_add(2)),
            "producer_sha256": hex64(seed.wrapping_add(3)),
            "host_os": "macos",
            "host_arch": "aarch64",
            "manifest_sha256": hex64(seed.wrapping_add(4)),
            "capture_manifest_sha256": "unused",
            "skip_lean": result == "incomplete",
            "skip_cache_get": false,
            "result": result,
            "steps": [{ "suite": "default", "check": "hygiene", "outcome": outcome }]
        }))
        .unwrap()
    };

    init_ledger(&ledger).unwrap();
    append_receipt_bytes(&ledger, &make_receipt(1, "passed", "executed")).unwrap();
    write_checkpoint(&ledger, &cp).unwrap();
    append_receipt_bytes(&ledger, &make_receipt(2, "incomplete", "skipped")).unwrap();
    let last = append_receipt_bytes(&ledger, &make_receipt(3, "failed", "failed")).unwrap();

    // Render verified ledger with pinned earlier checkpoint.
    let render = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--checkpoint",
            cp.to_str().unwrap(),
            "--title",
            "Formal CI",
        ])
        .output()
        .unwrap();
    assert!(
        render.status.success(),
        "merci-ui ledger failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&render.stdout),
        String::from_utf8_lossy(&render.stderr)
    );

    assert!(out.join("index.html").is_file());
    assert!(out.join("style.css").is_file());
    assert!(out.join("merci.js").is_file());
    let json_doc: Value =
        serde_json::from_slice(&fs::read(out.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(json_doc["head"]["size"], 3);
    assert_eq!(json_doc["head"]["root"], last.head.root);
    assert_eq!(json_doc["consistency_verified"], true);
    assert_eq!(json_doc["counts"]["passed"], 1);
    assert_eq!(json_doc["counts"]["incomplete"], 1);
    assert_eq!(json_doc["counts"]["failed"], 1);

    let html = fs::read_to_string(out.join("index.html")).unwrap();
    assert!(html.contains("Formal CI"));
    assert!(html.contains(&last.head.root));
    assert!(html.contains("id=\"receipt-0\""));
    assert!(html.contains("id=\"receipt-2\""));
    assert!(html.contains("data-ledger=\"1\""));
    assert!(html.contains("receipt-0.bundle.json"));

    // Every emitted per-entry audit bundle verifies offline via Rust against both
    // the current head and the pinned earlier checkpoint.
    let cp_head = read_checkpoint_file(&cp).unwrap();
    for idx in 0..3 {
        let bundle_bytes = fs::read(out.join(format!("receipt-{idx}.bundle.json"))).unwrap();
        let parsed = parse_audit_bundle(&bundle_bytes).unwrap();
        let verified = verify_audit_bundle(&parsed, Some(&last.head), Some(&cp_head)).unwrap();
        assert_eq!(verified.index, idx);
        assert!(verified.consistency_verified);
    }

    // Overlapping --out (same dir, marked ancestor containing ledger, and
    // missing-prefix `..` aliases targeting either) is refused without
    // modifying or deleting any file inside the ledger or creating `missing`.
    fs::write(scratch.path().join(".merci-site"), "marked ancestor\n").unwrap();
    for bad_out in [
        ledger.clone(),
        scratch.path().to_path_buf(),
        scratch.path().join("missing/../ledger/site"),
        scratch.path().join("missing/.."),
    ] {
        let refused = Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                bad_out.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            !refused.status.success(),
            "expected CLI refusal for {}",
            bad_out.display()
        );
    }
    assert!(!scratch.path().join("missing").exists());
    assert_eq!(verify_ledger(&ledger, Some(&last.head)).unwrap().entries, 3);

    // A valid checkpoint placed inside an already marked `.merci-site` output
    // directory is refused, leaving both the checkpoint and prior site intact.
    let cp_bytes = fs::read(&cp).unwrap();
    let cp_inside_out = out.join("pinned.checkpoint.json");
    fs::write(&cp_inside_out, &cp_bytes).unwrap();
    let prior_html = fs::read_to_string(out.join("index.html")).unwrap();
    let refused_cp = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--checkpoint",
            cp_inside_out.to_str().unwrap(),
            "--title",
            "Should Not Overwrite",
        ])
        .output()
        .unwrap();
    assert!(!refused_cp.status.success());
    assert_eq!(fs::read(&cp_inside_out).unwrap(), cp_bytes);
    assert_eq!(
        fs::read_to_string(out.join("index.html")).unwrap(),
        prior_html
    );

    // Forged ledger fails consistency check against pinned checkpoint and does not publish.
    let forged = scratch.path().join("forged");
    init_ledger(&forged).unwrap();
    append_receipt_bytes(&forged, &make_receipt(99, "passed", "executed")).unwrap();
    let bad_site = scratch.path().join("bad-site");
    let equiv = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            forged.to_str().unwrap(),
            "--out",
            bad_site.to_str().unwrap(),
            "--checkpoint",
            cp.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!equiv.status.success());
    assert!(!bad_site.exists());
}

#[cfg(unix)]
#[test]
fn merci_ui_ledger_sigterm_cancels_during_processing_without_replacing_site() {
    use std::fs::File;
    use std::io::Write as _;
    use std::os::unix::fs::PermissionsExt as _;
    use std::os::unix::process::ExitStatusExt as _;
    use std::process::Stdio;
    use std::thread::sleep;
    use std::time::{Duration, Instant};

    use merci::ledger::canonicalize_json_bytes;
    use merci::titania::tree::{leaf_hash, tree_head};

    let scratch = ScratchDir::create("merci-ui-ledger-cancel", false).unwrap();
    let ledger = scratch.path().join("ledger");
    fs::create_dir(&ledger).unwrap();
    fs::set_permissions(&ledger, fs::Permissions::from_mode(0o700)).unwrap();

    // Build a valid 6,000-entry private ledger directly so verification runs
    // long enough to observe the live shared ledger lock and deliver SIGTERM.
    const COUNT: usize = 6_000;
    let entries_path = ledger.join(format!("entries.{COUNT}.jsonl"));
    let mut entries_file = File::create(&entries_path).unwrap();
    fs::set_permissions(&entries_path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut leaves = Vec::with_capacity(COUNT);
    let base_head = hex40(1);
    let cand_tree = hex40(2);
    let prod = hex64(3);
    let manifest = hex64(4);
    for i in 0..COUNT {
        let raw = format!(
            "{{\"base_head\":\"{base_head}\",\"candidate_tree\":\"{cand_tree}\",\
             \"capture_manifest_sha256\":\"unused\",\"host_arch\":\"aarch64\",\
             \"host_os\":\"macos\",\"manifest_sha256\":\"{manifest}\",\
             \"producer_sha256\":\"{prod}\",\"result\":\"passed\",\
             \"run_id\":\"{i:064x}\",\"schema\":\"{RECEIPT_SCHEMA}\",\
             \"skip_cache_get\":false,\"skip_lean\":false,\
             \"steps\":[{{\"check\":\"hygiene\",\"outcome\":\"executed\",\"suite\":\"default\"}}]}}"
        );
        // Spot-check canonicality on the first entry; all entries share identical key order.
        if i == 0 {
            assert_eq!(
                canonicalize_json_bytes(raw.as_bytes()).unwrap().as_str(),
                raw
            );
        }
        leaves.push(leaf_hash(raw.as_bytes()));
        entries_file.write_all(raw.as_bytes()).unwrap();
        entries_file.write_all(b"\n").unwrap();
    }
    drop(entries_file);

    let head = tree_head(&leaves);
    let head_json = format!(
        "{{\"root\":\"{:x}\",\"schema\":\"merci.ledger.head.v1\",\"size\":{COUNT}}}\n",
        head.root()
    );
    let head_path = ledger.join("head.json");
    fs::write(&head_path, head_json).unwrap();
    fs::set_permissions(&head_path, fs::Permissions::from_mode(0o600)).unwrap();

    // Pre-populate an existing `.merci-site` output directory with a sentinel page.
    let out = scratch.path().join("site");
    fs::create_dir(&out).unwrap();
    fs::write(out.join(".merci-site"), "written by merci-ui ledger\n").unwrap();
    let sentinel = "SENTINEL-BEFORE-CANCEL\n";
    fs::write(out.join("index.html"), sentinel).unwrap();

    let probe_ledger = File::open(&ledger).unwrap();
    // Poll infrequently (5 ms) and retry if a probe briefly contends with the
    // child's nonblocking `try_lock_shared` before verification starts.
    let mut cancelled_status = None;
    for attempt in 0..5 {
        let mut child = Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                out.to_str().unwrap(),
                "--title",
                "Should Cancel",
            ])
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();

        let started = Instant::now();
        let mut observed_processing = false;
        let mut contended = false;
        while started.elapsed() < Duration::from_secs(30) {
            if let Some(early) = child.try_wait().unwrap() {
                let stderr = std::io::read_to_string(child.stderr.take().unwrap()).unwrap();
                if !early.success() && stderr.contains("holds a lock") {
                    contended = true;
                    break;
                }
                panic!(
                    "child exited before SIGTERM on attempt {attempt}: status={early:?}, stderr={stderr}"
                );
            }
            sleep(Duration::from_millis(5));
            match probe_ledger.try_lock() {
                Ok(()) => {
                    probe_ledger.unlock().unwrap();
                }
                Err(fs::TryLockError::WouldBlock) => {
                    observed_processing = true;
                    break;
                }
                Err(fs::TryLockError::Error(err)) => panic!("unexpected lock probe error: {err}"),
            }
        }
        if contended {
            continue;
        }
        assert!(
            observed_processing,
            "did not observe child holding shared ledger lock during processing"
        );

        let kill_status = Command::new("kill")
            .args(["-TERM", &child.id().to_string()])
            .status()
            .unwrap();
        assert!(kill_status.success());

        let signalled = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if signalled.elapsed() > Duration::from_secs(15) {
                let _ = child.kill();
                panic!("merci-ui ledger kept running after SIGTERM");
            }
            sleep(Duration::from_millis(10));
        };
        cancelled_status = Some(status);
        break;
    }

    let status = cancelled_status.expect("failed to observe child processing after retries");
    assert!(!status.success(), "process must not succeed after SIGTERM");
    assert_eq!(
        status.signal(),
        Some(15),
        "expected termination by SIGTERM (15), got {status:?}"
    );
    assert_eq!(
        fs::read_to_string(out.join("index.html")).unwrap(),
        sentinel,
        "existing site must not be replaced after SIGTERM"
    );
    assert!(!out.join("ledger.json").exists());
}

#[cfg(unix)]
#[test]
fn merci_ui_ledger_respects_restrictive_umask_when_refreshing_0755_site() {
    use std::os::unix::fs::PermissionsExt as _;

    let scratch = ScratchDir::create("merci-ui-ledger-umask", false).unwrap();
    let ledger = scratch.path().join("ledger");
    init_ledger(&ledger).unwrap();
    let receipt = serde_json::to_vec(&json!({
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
        "steps": [{ "suite": "default", "check": "hygiene", "outcome": "executed" }]
    }))
    .unwrap();
    append_receipt_bytes(&ledger, &receipt).unwrap();

    // Start with an existing 0755 marked site and first verify refresh under
    // explicit `umask 022` preserves 0755/0644.
    let out = scratch.path().join("site");
    fs::create_dir(&out).unwrap();
    fs::set_permissions(&out, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(out.join(".merci-site"), "written by merci-ui ledger\n").unwrap();
    fs::set_permissions(out.join(".merci-site"), fs::Permissions::from_mode(0o644)).unwrap();

    let status_022 = Command::new("sh")
        .args([
            "-c",
            "umask 022 && exec \"$1\" ledger --ledger \"$2\" --out \"$3\"",
            "sh",
            UI_BIN,
            ledger.to_str().unwrap(),
            out.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(
        status_022.success(),
        "merci-ui ledger under umask 022 failed"
    );
    assert_eq!(
        fs::metadata(&out).unwrap().permissions().mode() & 0o777,
        0o755
    );
    assert_eq!(
        fs::metadata(out.join("index.html"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o644
    );

    // Refresh under a restrictive `umask 077` in a child shell: neither the
    // refreshed directory nor any published file may grant group/other access.
    let status = Command::new("sh")
        .args([
            "-c",
            "umask 077 && exec \"$1\" ledger --ledger \"$2\" --out \"$3\"",
            "sh",
            UI_BIN,
            ledger.to_str().unwrap(),
            out.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(status.success(), "merci-ui ledger under umask 077 failed");

    let dir_mode = fs::metadata(&out).unwrap().permissions().mode() & 0o777;
    assert_eq!(
        dir_mode, 0o700,
        "expected 0700 dir under umask 077, got {dir_mode:o}"
    );
    for fname in [
        ".merci-site",
        "style.css",
        "merci.js",
        "index.html",
        "ledger.json",
        "checkpoint.json",
        "receipt-0.bundle.json",
    ] {
        let fmode = fs::metadata(out.join(fname)).unwrap().permissions().mode() & 0o777;
        assert_eq!(
            fmode & 0o077,
            0,
            "expected no group/other permissions for {fname} under umask 077, got {fmode:o}"
        );
    }
}

#[cfg(unix)]
fn node_supports_webcrypto() -> bool {
    let check = Command::new("node")
        .args([
            "-e",
            "process.exit(globalThis.crypto && globalThis.crypto.subtle ? 0 : 1)",
        ])
        .status();
    matches!(check, Ok(s) if s.success())
}

#[cfg(unix)]
#[test]
fn merci_js_webcrypto_verifier_matches_rust_and_titania_under_node() {
    use std::num::NonZeroU64;
    use std::os::unix::fs::PermissionsExt as _;

    // Skip cleanly only when Node 20+ (with WebCrypto `crypto.subtle`) is unavailable.
    if !node_supports_webcrypto() {
        return;
    }

    let scratch = ScratchDir::create("merci-ui-webcrypto", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp = cp_dir.join("cp3.json");
    let out = scratch.path().join("site");

    init_ledger(&ledger).unwrap();
    let mut last_head = None;
    for i in 1u8..=10 {
        let (result, outcome, skip_lean) = match i % 3 {
            0 => ("failed", "failed", false),
            1 => ("passed", "executed", false),
            _ => ("incomplete", "skipped", true),
        };
        let git_oid = |seed: u8| {
            if i % 2 == 0 { hex64(seed) } else { hex40(seed) }
        };
        let receipt = serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(i),
            "base_head": git_oid(i.wrapping_add(1)),
            "candidate_tree": git_oid(i.wrapping_add(2)),
            "producer_sha256": hex64(i.wrapping_add(3)),
            "host_os": "macos",
            "host_arch": "aarch64",
            "manifest_sha256": hex64(i.wrapping_add(4)),
            "capture_manifest_sha256": "unused",
            "skip_lean": skip_lean,
            "skip_cache_get": false,
            "result": result,
            "steps": [{ "suite": "default", "check": format!("c-{i}"), "outcome": outcome }]
        }))
        .unwrap();
        let outcome = append_receipt_bytes(&ledger, &receipt).unwrap();
        if i == 3 {
            write_checkpoint(&ledger, &cp).unwrap();
        }
        last_head = Some(outcome.head);
    }
    let head = last_head.unwrap();
    let cp_head = read_checkpoint_file(&cp).unwrap();

    let render = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--checkpoint",
            cp.to_str().unwrap(),
            "--title",
            "WebCrypto Differential",
        ])
        .output()
        .unwrap();
    assert!(
        render.status.success(),
        "merci-ui ledger failed: {}",
        String::from_utf8_lossy(&render.stderr)
    );

    // Build cross-check RFC 9162 inclusion and consistency vectors across sizes 1..=17
    // from `titania::tree` so Node verifies exact bit-level parity with Rust.
    let leaves: Vec<merci::titania::tree::LeafHash> = (0usize..17)
        .map(|i| merci::titania::tree::leaf_hash(format!("webcrypto-leaf-{i}").as_bytes()))
        .collect();
    let mut inc_vectors = Vec::new();
    let mut con_vectors = Vec::new();
    for n in 1usize..=17 {
        let th = merci::titania::tree::tree_head(&leaves[..n]);
        let root_hex = format!("{:x}", th.root());
        for idx in 0..n {
            let p = merci::titania::tree::inclusion_proof(
                &leaves[..n],
                merci::titania::tree::LeafIndex::new(idx as u64),
            )
            .unwrap();
            let nodes: Vec<String> = p.nodes().iter().map(|d| format!("{d:x}")).collect();
            inc_vectors.push(json!({
                "leaf": format!("{:x}", leaves[idx].digest()),
                "index": idx,
                "size": n,
                "root": root_hex,
                "proof": nodes,
            }));
        }
        for m in 1..n {
            let earlier = merci::titania::tree::tree_head(&leaves[..m]);
            let p = merci::titania::tree::consistency_proof(
                &leaves[..n],
                NonZeroU64::new(m as u64).unwrap(),
            )
            .unwrap();
            let nodes: Vec<String> = p.nodes().iter().map(|d| format!("{d:x}")).collect();
            con_vectors.push(json!({
                "fromSize": m,
                "toSize": n,
                "fromRoot": format!("{:x}", earlier.root()),
                "toRoot": root_hex,
                "proof": nodes,
            }));
        }
    }

    let vectors_path = scratch.path().join("vectors.json");
    fs::write(
        &vectors_path,
        serde_json::to_vec(&json!({
            "head": head,
            "cpHead": cp_head,
            "inc": inc_vectors,
            "con": con_vectors,
        }))
        .unwrap(),
    )
    .unwrap();

    let driver_path = scratch.path().join("verify_driver.mjs");
    fs::write(
        &driver_path,
        r#"
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";

const [siteDir, vectorsPath] = process.argv.slice(2);
const script = fs.readFileSync(path.join(siteDir, "merci.js"), "utf8");
vm.runInThisContext(script, { filename: "merci.js" });

const vectors = JSON.parse(fs.readFileSync(vectorsPath, "utf8"));
const assert = (cond, msg) => {
  if (!cond) throw new Error(`assertion failed: ${msg}`);
};

// 1. Verify every published receipt-N.bundle.json against both head and cpHead.
for (let i = 0; i < 10; i++) {
  const raw = fs.readFileSync(path.join(siteDir, `receipt-${i}.bundle.json`), "utf8");
  const bundle = JSON.parse(raw);
  const ok = await merciVerifyAuditBundle(bundle, vectors.head, vectors.cpHead);
  assert(ok.ok && ok.index === i && ok.consistency_verified === true, `bundle ${i}: ${JSON.stringify(ok)}`);

  // Negative checks on bundle 0.
  if (i === 0) {
    const forgedReceipt = structuredClone(bundle);
    forgedReceipt.receipt.host_os = "forged";
    assert(!(await merciVerifyAuditBundle(forgedReceipt, vectors.head, vectors.cpHead)).ok, "forged receipt");

    const extraField = structuredClone(bundle);
    extraField.receipt.extra = true;
    assert(!(await merciVerifyAuditBundle(extraField, vectors.head, vectors.cpHead)).ok, "extra field");

    const badDisp = structuredClone(bundle);
    badDisp.receipt.skip_lean = true;
    assert(!(await merciVerifyAuditBundle(badDisp, vectors.head, vectors.cpHead)).ok, "bad disposition");

    const badInc = structuredClone(bundle);
    badInc.inclusion.proof[0] = "0".repeat(64);
    assert(!(await merciVerifyAuditBundle(badInc, vectors.head, vectors.cpHead)).ok, "bad inc proof");

    const badCon = structuredClone(bundle);
    badCon.consistency.proof[0] = "0".repeat(64);
    assert(!(await merciVerifyAuditBundle(badCon, vectors.head, vectors.cpHead)).ok, "bad con proof");

    const wrongHead = { size: vectors.head.size, root: "f".repeat(64) };
    assert(!(await merciVerifyAuditBundle(bundle, wrongHead, vectors.cpHead)).ok, "wrong head pin");

    const wrongEarlier = { size: vectors.cpHead.size, root: "f".repeat(64) };
    assert(!(await merciVerifyAuditBundle(bundle, vectors.head, wrongEarlier)).ok, "wrong earlier pin");

    const omittedCon = structuredClone(bundle);
    delete omittedCon.consistency;
    assert(!(await merciVerifyAuditBundle(omittedCon, vectors.head, vectors.cpHead)).ok, "omitted con");
    assert((await merciVerifyAuditBundle(omittedCon, vectors.head, vectors.head)).ok, "same-size pin without con");
  }
}

// 2. Internally consistent malformed receipts/bundles must be rejected by JS admission
//    independently of leaf-hash mismatches.
async function mkSingleLeafBundle(receipt, incExtra = {}, headExtra = {}, topExtra = {}) {
  const leaf = await merciLeafHashHex(new TextEncoder().encode(merciJcs(receipt)));
  return {
    schema: "merci.ledger.audit_bundle.v1",
    receipt,
    inclusion: {
      schema: "merci.ledger.inclusion_proof.v1",
      index: 0,
      leaf_hash: leaf,
      head: { size: 1, root: leaf, ...headExtra },
      proof: [],
      ...incExtra,
    },
    ...topExtra,
  };
}
const baseReceipt = JSON.parse(fs.readFileSync(path.join(siteDir, "receipt-0.bundle.json"), "utf8")).receipt;
assert((await merciVerifyAuditBundle(await mkSingleLeafBundle(baseReceipt))).ok, "valid single-leaf baseline");

const arrayRunId = { ...baseReceipt, run_id: [baseReceipt.run_id] };
assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(arrayRunId))).ok, "array run_id must be rejected");

const ctrlHost = { ...baseReceipt, host_os: "macos\n" };
assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(ctrlHost))).ok, "control char in host_os must be rejected");

const ctrlStep = { ...baseReceipt, steps: [{ suite: "s\u0000", check: "c", outcome: "executed" }] };
assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(ctrlStep))).ok, "control char in step.suite must be rejected");

assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(baseReceipt, { extra: 1 }))).ok, "extra inclusion field must be rejected");
assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(baseReceipt, {}, { extra: 1 }))).ok, "extra head field must be rejected");
assert(!(await merciVerifyAuditBundle(await mkSingleLeafBundle(baseReceipt, {}, {}, { consistency: null }))).ok, "null consistency must be rejected");

// 3. Verify ledger.json SHA-256 matches data-ledger-json-sha256 in index.html.
const html = fs.readFileSync(path.join(siteDir, "index.html"), "utf8");
const ledgerJsonBytes = fs.readFileSync(path.join(siteDir, "ledger.json"));
const actualSha = merciBytesToHex(await merciSha256(new Uint8Array(ledgerJsonBytes)));
assert(html.includes(`data-ledger-json-sha256="${actualSha}"`), "ledger.json digest attribute mismatch");

// 4. DOM-level regression tests exercising the full IIFE: click handler, BOM mutation,
//    missing digest refusal, stale badge clearing, and out-of-order concurrent requests.
function makeDomEnv(fetchImpl, datasetOverrides = {}) {
  const listeners = new Map();
  const makeEl = (tag) => {
    const elListeners = new Map();
    return {
      tag,
      hidden: true,
      disabled: false,
      value: "",
      textContent: "",
      className: "",
      addEventListener(type, fn) {
        if (!elListeners.has(type)) elListeners.set(type, []);
        elListeners.get(type).push(fn);
      },
      dispatch(type, event = {}) {
        const fns = elListeners.get(type) ?? [];
        return Promise.all(fns.map((fn) => fn({ preventDefault() {}, ...event })));
      },
    };
  };
  const button = makeEl("button");
  const pinInput = makeEl("input");
  const statusEl = makeEl("span");
  const bar = makeEl("div");
  bar.querySelector = (sel) => {
    if (sel === "[data-ledger-run]") return button;
    if (sel === "[data-ledger-pin]") return pinInput;
    if (sel === "[data-ledger-status]") return statusEl;
    return null;
  };
  const badges = Array.from({ length: 10 }, () => {
    const b = makeEl("span");
    b.className = "verify-badge";
    return b;
  });
  const main = {
    dataset: {
      ledger: "1",
      ledgerSize: String(vectors.head.size),
      ledgerRoot: vectors.head.root,
      ledgerJsonSha256: actualSha,
      ...datasetOverrides,
    },
    querySelector(sel) {
      if (sel === "[data-ledger-verify]") return bar;
      const m = /^\[data-verify-entry="(\d+)"\]$/.exec(sel);
      if (m) return badges[Number(m[1])] ?? null;
      return null;
    },
    querySelectorAll(sel) {
      if (sel === "[data-verify-entry]") return badges;
      return [];
    },
  };
  const qInput = makeEl("input");
  const foundEl = makeEl("span");
  const topEl = { offsetHeight: 40 };
  const doc = {
    documentElement: { style: { setProperty() {} } },
    getElementById(id) {
      if (id === "q") return qInput;
      if (id === "found") return foundEl;
      if (id === "top") return topEl;
      return null;
    },
    querySelector(sel) {
      if (sel === "main[data-ledger]") return main;
      return null;
    },
    querySelectorAll() { return []; },
    addEventListener(type, fn) { listeners.set(type, fn); },
  };
  const ctx = vm.createContext({
    document: doc,
    window: { addEventListener() {}, removeEventListener() {} },
    location: { hash: "" },
    fetch: fetchImpl,
    crypto: globalThis.crypto,
    TextEncoder,
    TextDecoder,
    Uint8Array,
    BigInt,
    Number,
    String,
    Boolean,
    Array,
    Object,
    Set,
    Map,
    RegExp,
    Error,
    JSON,
    Promise,
    parseInt,
    setTimeout,
  });
  ctx.globalThis = ctx;
  vm.runInContext(script, ctx, { filename: "merci.js" });
  return { bar, button, pinInput, statusEl, badges, main };
}

// 4a. Normal click verifies all 10 entries and sets every badge.
const normalEnv = makeDomEnv(async () => ({
  ok: true,
  status: 200,
  arrayBuffer: async () => ledgerJsonBytes.buffer.slice(ledgerJsonBytes.byteOffset, ledgerJsonBytes.byteOffset + ledgerJsonBytes.byteLength),
}));
assert(normalEnv.bar.hidden === false, "ledger verification bar should be revealed");
await normalEnv.button.dispatch("click");
assert(normalEnv.statusEl.textContent.includes("Verified 10/10 receipts"), `unexpected status: ${normalEnv.statusEl.textContent}`);
assert(normalEnv.badges.every((b) => b.textContent === "verified" && b.className === "verify-badge ok"), "all 10 badges must be verified");

// 4b. Prepending a UTF-8 BOM to ledger.json must fail byte-digest check and clear old badges.
const bomBytes = Buffer.concat([Buffer.from([0xef, 0xbb, 0xbf]), ledgerJsonBytes]);
let serveBom = false;
const bomEnv = makeDomEnv(async () => {
  const buf = serveBom ? bomBytes : ledgerJsonBytes;
  return {
    ok: true,
    status: 200,
    arrayBuffer: async () => buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength),
  };
});
await bomEnv.button.dispatch("click");
assert(bomEnv.badges.every((b) => b.textContent === "verified"), "initial click verified");
serveBom = true;
await bomEnv.button.dispatch("click");
assert(bomEnv.statusEl.textContent.includes("Verification failed"), `BOM mutation must fail: ${bomEnv.statusEl.textContent}`);
assert(bomEnv.badges.every((b) => b.textContent === ""), "failed retry must clear stale badges");

// 4c. Missing or invalid data-ledger-json-sha256 must fail closed.
const badMetaEnv = makeDomEnv(async () => { throw new Error("fetch must not run"); }, { ledgerJsonSha256: "" });
await badMetaEnv.button.dispatch("click");
assert(badMetaEnv.statusEl.textContent.includes("missing or invalid ledger.json SHA-256"), `missing digest must fail: ${badMetaEnv.statusEl.textContent}`);

// 4d. Out-of-order concurrent verification: slow first click must NOT overwrite newer pin mismatch.
let resolveSlowFetch;
let callNum = 0;
const raceEnv = makeDomEnv(async () => {
  callNum += 1;
  if (callNum === 1) {
    await new Promise((r) => { resolveSlowFetch = r; });
  }
  return {
    ok: true,
    status: 200,
    arrayBuffer: async () => ledgerJsonBytes.buffer.slice(ledgerJsonBytes.byteOffset, ledgerJsonBytes.byteOffset + ledgerJsonBytes.byteLength),
  };
});
const slowPromise = raceEnv.button.dispatch("click");
raceEnv.pinInput.value = "f".repeat(64);
await raceEnv.pinInput.dispatch("input");
raceEnv.pinInput.dispatch("keydown", { key: "Enter" });
for (let t = 0; t < 100 && raceEnv.button.disabled; t++) {
  await new Promise((r) => setTimeout(r, 5));
}
assert(raceEnv.statusEl.textContent.includes("does not match pinned Merkle root"), `newer pin must fail: ${raceEnv.statusEl.textContent}`);
resolveSlowFetch();
await slowPromise;
for (let t = 0; t < 10; t++) {
  await new Promise((r) => setTimeout(r, 5));
}
assert(raceEnv.statusEl.textContent.includes("does not match pinned Merkle root"), `stale fetch overwrote newer failure: ${raceEnv.statusEl.textContent}`);
assert(raceEnv.badges.every((b) => b.textContent === ""), "stale fetch must not paint verified badges");

// 5. Exhaustive titania::tree differential check over sizes 1..=17 (153 inclusion + 136 consistency).
for (const v of vectors.inc) {
  assert(await merciVerifyInclusion(v.leaf, v.index, v.size, v.root, v.proof), `inc (${v.size},${v.index})`);
  assert(!(await merciVerifyInclusion("0".repeat(64), v.index, v.size, v.root, v.proof)), `bad leaf (${v.size},${v.index})`);
}
for (const v of vectors.con) {
  assert(await merciVerifyConsistency(v.fromSize, v.toSize, v.fromRoot, v.toRoot, v.proof), `con (${v.fromSize},${v.toSize})`);
  assert(!(await merciVerifyConsistency(v.fromSize, v.toSize, "0".repeat(64), v.toRoot, v.proof)), `bad con (${v.fromSize},${v.toSize})`);
}
console.log(`ok: 10 bundles, ${vectors.inc.length} inc, ${vectors.con.length} con`);
"#,
    )
    .unwrap();

    let node_out = Command::new("node")
        .args([
            driver_path.to_str().unwrap(),
            out.to_str().unwrap(),
            vectors_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Node WebCrypto differential check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&node_out.stdout).contains("ok: 10 bundles, 153 inc, 136 con"),
        "unexpected node output: {}",
        String::from_utf8_lossy(&node_out.stdout)
    );
}

#[cfg(unix)]
#[test]
fn legacy_externally_tagged_ledger_publishes_and_verifies_in_rust_and_node() {
    use std::os::unix::fs::PermissionsExt;

    let scratch = ScratchDir::create("merci-ui-legacy-ledger", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_path = scratch.path().join("legacy.checkpoint.json");
    let out = scratch.path().join("site");
    init_ledger(&ledger).unwrap();

    // Synthesize a committed historical size-1 ledger entry with serde's
    // externally-tagged unit-variant encoding in exact RFC 8785 key order.
    let legacy_canon = format!(
        concat!(
            "{{\"base_head\":\"{}\",\"candidate_tree\":\"{}\",",
            "\"capture_manifest_sha256\":\"unused\",\"host_arch\":\"aarch64\",",
            "\"host_os\":\"macos\",\"manifest_sha256\":\"{}\",",
            "\"producer_sha256\":\"{}\",\"result\":{{\"passed\":null}},",
            "\"run_id\":\"{}\",\"schema\":\"{}\",\"skip_cache_get\":false,",
            "\"skip_lean\":false,\"steps\":[{{\"check\":\"lean_modules\",",
            "\"outcome\":{{\"executed\":null}},\"suite\":\"formal\"}}]}}"
        ),
        hex40(1),
        hex40(2),
        hex64(3),
        hex64(4),
        hex64(5),
        RECEIPT_SCHEMA
    );
    let legacy_leaf = merci::titania::tree::leaf_hash(legacy_canon.as_bytes());
    let legacy_tree_head = merci::titania::tree::tree_head(&[legacy_leaf]);
    let legacy_head = LedgerHead {
        size: legacy_tree_head.size().get(),
        root: format!("{:x}", legacy_tree_head.root()),
    };

    let entries_1 = ledger.join("entries.1.jsonl");
    fs::write(&entries_1, format!("{legacy_canon}\n")).unwrap();
    fs::set_permissions(&entries_1, fs::Permissions::from_mode(0o600)).unwrap();
    let head_json = format!(
        "{{\"root\":\"{}\",\"schema\":\"merci.ledger.head.v1\",\"size\":1}}\n",
        legacy_head.root
    );
    let head_path = ledger.join("head.json");
    fs::write(&head_path, head_json).unwrap();
    fs::set_permissions(&head_path, fs::Permissions::from_mode(0o600)).unwrap();
    let _ = fs::remove_file(ledger.join("entries.0.jsonl"));

    write_checkpoint(&ledger, &cp_path).unwrap();

    // Append a modern string-encoded entry on top of the historical ledger.
    let modern = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(6),
        "base_head": hex64(7),
        "candidate_tree": hex64(8),
        "producer_sha256": hex64(9),
        "host_os": "linux",
        "host_arch": "x86_64",
        "manifest_sha256": hex64(10),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "failed",
        "steps": [{ "suite": "formal", "check": "cargo_test", "outcome": "failed" }]
    });
    let appended = append_receipt_bytes(&ledger, &serde_json::to_vec(&modern).unwrap()).unwrap();
    assert_eq!(appended.head.size, 2);

    let status = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--checkpoint",
            cp_path.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--title",
            "Legacy Compat",
        ])
        .status()
        .unwrap();
    assert!(status.success(), "merci-ui ledger failed on legacy ledger");

    // Both published bundles verify in Rust against both heads.
    for idx in 0..2 {
        let bytes = fs::read(out.join(format!("receipt-{idx}.bundle.json"))).unwrap();
        let parsed = parse_audit_bundle(&bytes).unwrap();
        let ver = verify_audit_bundle(&parsed, Some(&appended.head), Some(&legacy_head)).unwrap();
        assert_eq!(ver.index, idx as u64);
        assert!(ver.consistency_verified);
    }

    // Both bundles and the browser DOM verifier pass in Node 20+, while malformed
    // object encodings and displayed-vs-committed field mismatches are rejected.
    if !node_supports_webcrypto() {
        return;
    }
    let driver = scratch.path().join("legacy_driver.mjs");
    fs::write(
        &driver,
        r#"
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";

const [siteDir, headJson, prevJson] = process.argv.slice(2);
const head = JSON.parse(headJson);
const prev = JSON.parse(prevJson);
const script = fs.readFileSync(path.join(siteDir, "merci.js"), "utf8");
vm.runInThisContext(script, { filename: "merci.js" });
const assert = (c, m) => { if (!c) throw new Error(m); };

for (let i = 0; i < 2; i++) {
  const b = JSON.parse(fs.readFileSync(path.join(siteDir, `receipt-${i}.bundle.json`), "utf8"));
  const res = await merciVerifyAuditBundle(b, head, prev);
  assert(res.ok && res.index === i && res.consistency_verified === true, `bundle ${i}: ${JSON.stringify(res)}`);
}

// Malformed externally-tagged objects must still be rejected even with matching leaf hash.
const b0 = JSON.parse(fs.readFileSync(path.join(siteDir, "receipt-0.bundle.json"), "utf8"));
async function mkSingle(receipt) {
  const leaf = await merciLeafHashHex(new TextEncoder().encode(merciJcs(receipt)));
  return {
    schema: "merci.ledger.audit_bundle.v1",
    receipt,
    inclusion: {
      schema: "merci.ledger.inclusion_proof.v1",
      index: 0,
      leaf_hash: leaf,
      head: { size: 1, root: leaf },
      proof: [],
    },
  };
}
assert((await merciVerifyAuditBundle(await mkSingle(b0.receipt))).ok, "legacy single-leaf baseline");
assert(!(await merciVerifyAuditBundle(await mkSingle({ ...b0.receipt, result: { passed: true } }))).ok, "non-null variant");
assert(!(await merciVerifyAuditBundle(await mkSingle({ ...b0.receipt, result: { passed: null, extra: 1 } }))).ok, "extra variant key");
assert(!(await merciVerifyAuditBundle(await mkSingle({ ...b0.receipt, result: { unknown: null } }))).ok, "unknown variant");

async function runDomVerify(rawBytes) {
  const ledgerSha = merciBytesToHex(await merciSha256(new Uint8Array(rawBytes)));
  const makeEl = () => {
    const ls = new Map();
    return {
      hidden: true, disabled: false, value: "", textContent: "", className: "",
      addEventListener(t, fn) { if (!ls.has(t)) ls.set(t, []); ls.get(t).push(fn); },
      dispatch(t, e = {}) { return Promise.all((ls.get(t) ?? []).map((fn) => fn({ preventDefault() {}, ...e }))); },
    };
  };
  const button = makeEl(), pin = makeEl(), statusEl = makeEl(), bar = makeEl();
  bar.querySelector = (s) => s === "[data-ledger-run]" ? button : s === "[data-ledger-pin]" ? pin : s === "[data-ledger-status]" ? statusEl : null;
  const badges = [makeEl(), makeEl()];
  const main = {
    dataset: { ledger: "1", ledgerSize: String(head.size), ledgerRoot: head.root, ledgerJsonSha256: ledgerSha },
    querySelector(s) {
      if (s === "[data-ledger-verify]") return bar;
      const m = /^\[data-verify-entry="(\d+)"\]$/.exec(s);
      return m ? badges[Number(m[1])] : null;
    },
    querySelectorAll(s) { return s === "[data-verify-entry]" ? badges : []; },
  };
  const doc = {
    documentElement: { style: { setProperty() {} } },
    getElementById(id) { return id === "q" ? makeEl() : id === "found" ? makeEl() : id === "top" ? { offsetHeight: 40 } : null; },
    querySelector(s) { return s === "main[data-ledger]" ? main : null; },
    querySelectorAll() { return []; },
    addEventListener() {},
  };
  const ctx = vm.createContext({
    document: doc, window: { addEventListener() {}, removeEventListener() {} }, location: { hash: "" },
    fetch: async () => ({ ok: true, status: 200, arrayBuffer: async () => rawBytes.buffer.slice(rawBytes.byteOffset, rawBytes.byteOffset + rawBytes.byteLength) }),
    crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
  });
  ctx.globalThis = ctx;
  vm.runInContext(script, ctx, { filename: "merci.js" });
  pin.value = head.root;
  await button.dispatch("click");
  return { statusEl, badges };
}

// Browser ledgerVerify click handler verifies both legacy and modern entries via ledger.json.
const ledgerBytes = fs.readFileSync(path.join(siteDir, "ledger.json"));
const okRun = await runDomVerify(ledgerBytes);
assert(okRun.statusEl.textContent.includes("Verified 2/2 receipts"), `unexpected status: ${okRun.statusEl.textContent}`);
assert(okRun.badges.every((b) => b.textContent === "verified"), "both legacy and modern badges must be verified");

// Mutating any displayed field on entry 0 while keeping committed_receipt intact and
// updating data-ledger-json-sha256 must fail against the unchanged pinned root.
const baseDoc = JSON.parse(ledgerBytes.toString("utf8"));
const mutations = [
  ["candidate_tree", (e) => { e.candidate_tree = "f".repeat(40); }],
  ["manifest_sha256", (e) => { e.manifest_sha256 = "f".repeat(64); }],
  ["skip_lean", (e) => { e.skip_lean = true; }],
  ["steps", (e) => { e.steps[0].check = "tampered_check"; }],
];
for (const [label, mutate] of mutations) {
  const tampered = structuredClone(baseDoc);
  mutate(tampered.entries[0]);
  const res = await runDomVerify(Buffer.from(JSON.stringify(tampered), "utf8"));
  assert(res.statusEl.textContent.includes("disagree with committed receipt"), `${label} mismatch must fail: ${res.statusEl.textContent}`);
  assert(res.badges[0].textContent === "FAILED", `${label} badge must be FAILED`);
}
console.log("ok: legacy compat verified");
"#,
    )
    .unwrap();

    let node_out = Command::new("node")
        .args([
            driver.to_str().unwrap(),
            out.to_str().unwrap(),
            &serde_json::to_string(&appended.head).unwrap(),
            &serde_json::to_string(&legacy_head).unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Node legacy compat check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(String::from_utf8_lossy(&node_out.stdout).contains("ok: legacy compat verified"));
}

#[cfg(unix)]
#[test]
fn ledger_ui_policy_rendering_cli_and_webcrypto_gate_match_rust() {
    use std::os::unix::fs::PermissionsExt as _;

    let scratch = ScratchDir::create("merci-ui-policy-gate", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let cp1 = cp_dir.join("cp1.json");
    let site = scratch.path().join("site");
    let site_genesis = scratch.path().join("site-genesis");
    let site_equal = scratch.path().join("site-equal");
    let cp0 = cp_dir.join("cp0.json");
    let cp4 = cp_dir.join("cp4.json");
    init_ledger(&ledger).unwrap();
    write_checkpoint(&ledger, &cp0).unwrap();

    let tree_a = hex40(0xaa);
    let tree_b = hex40(0xbb);
    let base_a = hex64(0x11);
    let prod_ok = hex64(0x22);
    let prod_bad = hex64(0x33);
    let man_ok = hex64(0x44);

    let mk_receipt =
        |seed: u8, tree: &str, prod: &str, os: &str, arch: &str, result: &str, steps: Value| {
            serde_json::to_vec(&json!({
                "schema": RECEIPT_SCHEMA,
                "run_id": hex64(seed),
                "base_head": base_a,
                "candidate_tree": tree,
                "producer_sha256": prod,
                "host_os": os,
                "host_arch": arch,
                "manifest_sha256": man_ok,
                "capture_manifest_sha256": "unused",
                "skip_lean": false,
                "skip_cache_get": false,
                "result": result,
                "steps": steps,
            }))
            .unwrap()
        };

    // Entry 0: failed receipt with duplicate-step smuggling.
    let o0 = append_receipt_bytes(
        &ledger,
        &mk_receipt(
            1,
            &tree_a,
            &prod_bad,
            "linux",
            "x86_64",
            "failed",
            json!([
                { "suite": "default", "check": "cargo_test", "outcome": "failed" },
                { "suite": "default", "check": "cargo_test", "outcome": "executed" }
            ]),
        ),
    )
    .unwrap();
    write_checkpoint(&ledger, &cp1).unwrap();

    // Entry 1: passed receipt for tree_a missing required `formal:lean_modules`.
    let _o1 = append_receipt_bytes(
        &ledger,
        &mk_receipt(
            2,
            &tree_a,
            &prod_ok,
            "macos",
            "aarch64",
            "passed",
            json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
        ),
    )
    .unwrap();

    // Entry 2: passed receipt for tree_b with all required steps.
    let _o2 = append_receipt_bytes(
        &ledger,
        &mk_receipt(
            3,
            &tree_b,
            &prod_ok,
            "macos",
            "aarch64",
            "passed",
            json!([
                { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
            ]),
        ),
    )
    .unwrap();

    // Entry 3: passed receipt for tree_a with all required steps (only admitted entry).
    let o3 = append_receipt_bytes(
        &ledger,
        &mk_receipt(
            4,
            &tree_a,
            &prod_ok,
            "macos",
            "aarch64",
            "passed",
            json!([
                { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
            ]),
        ),
    )
    .unwrap();
    write_checkpoint(&ledger, &cp4).unwrap();

    // 1. Determinism and HTML escaping check on `render_ledger_with_policy`.
    let snap = merci::ledger::load_snapshot(&ledger, Some(&o0.head)).unwrap();
    let xss_policy = AuditPolicy {
        schema: POLICY_SCHEMA.to_owned(),
        require_passed: true,
        require_consistency: true,
        forbid_duplicate_steps: true,
        candidate_tree: Some(tree_a.clone()),
        base_head: Some(base_a.clone()),
        manifest_sha256: Some(man_ok.clone()),
        capture_manifest_sha256: Some("unused".to_owned()),
        allowed_producers: vec![prod_ok.clone()],
        allowed_hosts: vec![HostSpec {
            os: "<script>os</script>".to_owned(),
            arch: "aarch64".to_owned(),
        }],
        required_steps: vec![RequiredStep {
            suite: "<b>s</b>".to_owned(),
            check: "c".to_owned(),
        }],
    };
    let r_a = merci_ui::render_ledger_with_policy(&snap, "Policy XSS", Some(&xss_policy)).unwrap();
    let r_b = merci_ui::render_ledger_with_policy(&snap, "Policy XSS", Some(&xss_policy)).unwrap();
    assert_eq!(r_a, r_b);
    let html_xss = &r_a[2].1;
    assert!(!html_xss.contains("<script>os</script>"));
    assert!(html_xss.contains("&lt;script&gt;os&lt;/script&gt;"));
    let mut bad_policy = xss_policy.clone();
    bad_policy.schema = "bad".to_owned();
    assert!(merci_ui::render_ledger_with_policy(&snap, "Bad", Some(&bad_policy)).is_err());

    // 2. CLI `merci-ui ledger --policy --checkpoint --candidate-tree` publishes policy.json
    //    and embedded policy_summary, and refuses symlinked policy or conflicting pin.
    let policy_toml_path = scratch.path().join("release-policy.toml");
    fs::write(
        &policy_toml_path,
        format!(
            r#"
schema = "{POLICY_SCHEMA}"
require_passed = true
require_consistency = true
forbid_duplicate_steps = true
base_head = "{base_a}"
manifest_sha256 = "{man_ok}"
capture_manifest_sha256 = "unused"
allowed_producers = ["{prod_ok}"]

[[allowed_hosts]]
os = "macos"
arch = "aarch64"

[[required_steps]]
suite = "default"
check = "cargo_test"

[[required_steps]]
suite = "formal"
check = "lean_modules"
"#
        ),
    )
    .unwrap();

    // Symlinked policy file is refused.
    let sym_policy = scratch.path().join("sym-policy.toml");
    std::os::unix::fs::symlink(&policy_toml_path, &sym_policy).unwrap();
    assert!(
        !Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                site.to_str().unwrap(),
                "--policy",
                sym_policy.to_str().unwrap(),
            ])
            .status()
            .unwrap()
            .success()
    );

    // Conflicting --base-head override is refused.
    assert!(
        !Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                site.to_str().unwrap(),
                "--policy",
                policy_toml_path.to_str().unwrap(),
                "--base-head",
                &hex64(0x99),
            ])
            .status()
            .unwrap()
            .success()
    );

    let status = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--checkpoint",
            cp1.to_str().unwrap(),
            "--policy",
            policy_toml_path.to_str().unwrap(),
            "--candidate-tree",
            &tree_a,
            "--out",
            site.to_str().unwrap(),
            "--title",
            "Release Gate",
        ])
        .status()
        .unwrap();
    assert!(status.success(), "merci-ui ledger --policy failed");

    // Overlapping `--policy site/release.toml` inside an existing marked `--out site`
    // must be refused while preserving both the policy file and the previous site.
    let inside_site_policy = site.join("release.toml");
    fs::copy(&policy_toml_path, &inside_site_policy).unwrap();
    let prev_index = fs::read(site.join("index.html")).unwrap();
    let overlap_status = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--checkpoint",
            cp1.to_str().unwrap(),
            "--policy",
            inside_site_policy.to_str().unwrap(),
            "--candidate-tree",
            &tree_a,
            "--out",
            site.to_str().unwrap(),
            "--title",
            "Should Not Replace",
        ])
        .status()
        .unwrap();
    assert!(
        !overlap_status.success(),
        "overlapping policy inside --out site must be refused"
    );
    assert!(
        inside_site_policy.is_file(),
        "source policy inside --out must be preserved on refusal"
    );
    assert_eq!(
        fs::read(site.join("index.html")).unwrap(),
        prev_index,
        "previous site must remain intact on policy overlap refusal"
    );
    fs::remove_file(&inside_site_policy).unwrap();

    // Also publish sites pinned to empty-genesis (cp0) and equal-head (cp4) checkpoints
    // with `require_consistency = true` so both boundary cases are tested end-to-end.
    for (cp_file, target_site) in [(&cp0, &site_genesis), (&cp4, &site_equal)] {
        let st = Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--checkpoint",
                cp_file.to_str().unwrap(),
                "--policy",
                policy_toml_path.to_str().unwrap(),
                "--candidate-tree",
                &tree_a,
                "--out",
                target_site.to_str().unwrap(),
                "--title",
                "Boundary Checkpoints",
            ])
            .status()
            .unwrap();
        assert!(st.success(), "boundary checkpoint publish failed");
    }

    let published_policy: AuditPolicy =
        serde_json::from_slice(&fs::read(site.join("policy.json")).unwrap()).unwrap();
    assert_eq!(
        published_policy.candidate_tree.as_deref(),
        Some(tree_a.as_str())
    );
    let ledger_doc: Value =
        serde_json::from_slice(&fs::read(site.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(ledger_doc["policy_summary"]["matched"], 1);
    assert_eq!(ledger_doc["policy_summary"]["rejected"], 3);
    assert_eq!(ledger_doc["policy_summary"]["admitted_indices"], json!([3]));
    assert_eq!(ledger_doc["policy_summary"]["latest_admitted_index"], 3);

    // Compute ground-truth Rust policy verdicts for every published bundle.
    let mut rust_verdicts = Vec::new();
    for idx in 0..4 {
        let bytes = fs::read(site.join(format!("receipt-{idx}.bundle.json"))).unwrap();
        let parsed = parse_audit_bundle(&bytes).unwrap();
        let eval = evaluate_audit_bundle_policy(
            &parsed,
            Some(&o3.head),
            Some(&o0.head),
            &published_policy,
        )
        .unwrap();
        let kinds: Vec<String> = eval
            .violations
            .iter()
            .map(|v| {
                serde_json::to_value(v).unwrap()["kind"]
                    .as_str()
                    .unwrap()
                    .to_owned()
            })
            .collect();
        rust_verdicts.push(json!({
            "index": idx,
            "admitted": eval.admitted,
            "kinds": kinds,
        }));
    }
    assert_eq!(rust_verdicts[0]["admitted"], false);
    assert_eq!(rust_verdicts[1]["admitted"], false);
    assert_eq!(rust_verdicts[2]["admitted"], false);
    assert_eq!(rust_verdicts[3]["admitted"], true);

    if !node_supports_webcrypto() {
        return;
    }

    // 3. Node 20 WebCrypto + DOM differential check against Rust verdicts and negative attacks.
    let expected_path = scratch.path().join("policy_expected.json");
    fs::write(
        &expected_path,
        serde_json::to_vec(&json!({
            "head": o3.head,
            "prev": o0.head,
            "treeA": tree_a,
            "treeB": tree_b,
            "verdicts": rust_verdicts,
        }))
        .unwrap(),
    )
    .unwrap();

    let driver = scratch.path().join("policy_driver.mjs");
    fs::write(
        &driver,
        r#"
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";

const [siteDir, siteGenesisDir, siteEqualDir, expectedPath] = process.argv.slice(2);
const expected = JSON.parse(fs.readFileSync(expectedPath, "utf8"));
const script = fs.readFileSync(path.join(siteDir, "merci.js"), "utf8");
vm.runInThisContext(script, { filename: "merci.js" });
const assert = (c, m) => { if (!c) throw new Error(m); };

const policy = JSON.parse(fs.readFileSync(path.join(siteDir, "policy.json"), "utf8"));

// 3a. Exact bundle-level differential match with Rust `evaluate_audit_bundle_policy`.
for (const v of expected.verdicts) {
  const bundle = JSON.parse(fs.readFileSync(path.join(siteDir, `receipt-${v.index}.bundle.json`), "utf8"));
  const res = await merciVerifyAndGateAuditBundle(bundle, policy, expected.head, expected.prev);
  assert(res.ok === true, `bundle ${v.index} crypto failed: ${JSON.stringify(res)}`);
  assert(res.admitted === v.admitted, `bundle ${v.index} admitted mismatch: js=${res.admitted}, rust=${v.admitted}`);
  const jsKinds = res.violations.map((x) => x.kind);
  assert(
    JSON.stringify(jsKinds) === JSON.stringify(v.kinds),
    `bundle ${v.index} violation kinds mismatch: js=${JSON.stringify(jsKinds)}, rust=${JSON.stringify(v.kinds)}`
  );
}

// 3a-mut. Mutating caller-owned bundle.receipt while async WebCrypto verification is
// pending must NOT change the verdict from rejected to admitted.
const b2Mut = JSON.parse(fs.readFileSync(path.join(siteDir, "receipt-2.bundle.json"), "utf8"));
const b3Ref = JSON.parse(fs.readFileSync(path.join(siteDir, "receipt-3.bundle.json"), "utf8"));
const pendingGate = merciVerifyAndGateAuditBundle(b2Mut, policy, expected.head, expected.prev);
b2Mut.receipt = structuredClone(b3Ref.receipt);
const mutRes = await pendingGate;
assert(mutRes.ok === true && mutRes.admitted === false, `in-flight receipt mutation corrupted verdict: ${JSON.stringify(mutRes)}`);

// 3b. Duplicate-step smuggling on bundle 0 stays rejected even with require_passed=false & forbid_duplicate_steps=false.
const b0 = JSON.parse(fs.readFileSync(path.join(siteDir, "receipt-0.bundle.json"), "utf8"));
const smugPol = {
  schema: "merci.ledger.policy.v1",
  require_passed: false,
  forbid_duplicate_steps: false,
  required_steps: [{ suite: "default", check: "cargo_test" }],
};
const smugRes = await merciVerifyAndGateAuditBundle(b0, smugPol, expected.head, expected.prev);
assert(smugRes.ok && !smugRes.admitted && smugRes.violations.length === 1 && smugRes.violations[0].kind === "required_step_not_executed", `smuggle check failed: ${JSON.stringify(smugRes)}`);

// 3c. Invalid policy shapes and duplicate-key JSON documents are rejected.
assert(merciValidatePolicy({ schema: "wrong" }) === null, "wrong schema");
assert(merciValidatePolicy({ schema: "merci.ledger.policy.v1", extra: 1 }) === null, "unknown key");
assert(merciValidatePolicy({ schema: "merci.ledger.policy.v1", candidate_tree: null }) === null, "null tree");
assert(merciValidatePolicy({ schema: "merci.ledger.policy.v1", allowed_producers: ["a".repeat(64), "a".repeat(64)] }) === null, "dup producer");
assert(merciValidatePolicy({ schema: "merci.ledger.policy.v1", allowed_hosts: [{ os: "linux\n", arch: "x86_64" }] }) === null, "control char host");
assert(merciValidatePolicy({ schema: "merci.ledger.policy.v1", required_steps: [{ suite: "s", check: "c" }, { suite: "s", check: "c" }] }) === null, "dup required_steps");
for (const dupJson of [
  '{"schema":"merci.ledger.policy.v1","require_consistency":true,"require_consistency":false}',
  '{"schema":"merci.ledger.policy.v1","allowed_hosts":[{"os":"macos","os":"linux","arch":"aarch64"}]}',
  '{"schema":"merci.ledger.policy.v1","required_steps":[{"suite":"s","check":"c","check":"d"}]}',
]) {
  let threw = false;
  try { merciParseJsonNoDupKeys(dupJson); } catch { threw = true; }
  assert(threw, `duplicate JSON key must throw: ${dupJson}`);
}

// 3d. DOM interactive policy gate tests.
async function setupDom(rawBytes) {
  const sha = merciBytesToHex(await merciSha256(new Uint8Array(rawBytes)));
  const makeEl = () => {
    const ls = new Map();
    return {
      hidden: true, disabled: false, value: "", textContent: "", className: "", files: [],
      addEventListener(t, fn) { if (!ls.has(t)) ls.set(t, []); ls.get(t).push(fn); },
      dispatch(t, e = {}) { return Promise.all((ls.get(t) ?? []).map((fn) => fn({ preventDefault() {}, ...e }))); },
    };
  };
  const button = makeEl(), pin = makeEl(), pinTree = makeEl(), policyFile = makeEl(), policyClear = makeEl(), statusEl = makeEl(), bar = makeEl();
  bar.querySelector = (s) => ({
    "[data-ledger-run]": button,
    "[data-ledger-pin]": pin,
    "[data-ledger-pin-tree]": pinTree,
    "[data-ledger-policy-file]": policyFile,
    "[data-ledger-policy-clear]": policyClear,
    "[data-ledger-status]": statusEl,
  }[s] ?? null);
  const badges = Array.from({ length: 4 }, () => makeEl());
  const main = {
    dataset: { ledger: "1", ledgerSize: String(expected.head.size), ledgerRoot: expected.head.root, ledgerJsonSha256: sha },
    querySelector(s) {
      if (s === "[data-ledger-verify]") return bar;
      const m = /^\[data-verify-entry="(\d+)"\]$/.exec(s);
      return m ? badges[Number(m[1])] : null;
    },
    querySelectorAll(s) { return s === "[data-verify-entry]" ? badges : []; },
  };
  const doc = {
    documentElement: { style: { setProperty() {} } },
    getElementById(id) { return id === "q" ? makeEl() : id === "found" ? makeEl() : id === "top" ? { offsetHeight: 40 } : null; },
    querySelector(s) { return s === "main[data-ledger]" ? main : null; },
    querySelectorAll() { return []; },
    addEventListener() {},
  };
  const ctx = vm.createContext({
    document: doc, window: { addEventListener() {}, removeEventListener() {} }, location: { hash: "" },
    fetch: async () => ({ ok: true, status: 200, arrayBuffer: async () => rawBytes.buffer.slice(rawBytes.byteOffset, rawBytes.byteOffset + rawBytes.byteLength) }),
    crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
  });
  ctx.globalThis = ctx;
  vm.runInContext(script, ctx, { filename: "merci.js" });
  return { button, pin, pinTree, policyFile, policyClear, statusEl, badges };
}

const ledgerBytes = fs.readFileSync(path.join(siteDir, "ledger.json"));
const env = await setupDom(ledgerBytes);
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("published policy admitted 1/4 (latest #3)"), `status: ${env.statusEl.textContent}`);
assert(env.statusEl.className === "note", "admitted policy should not be error class");
assert(
  JSON.stringify(env.badges.map((b) => b.textContent)) === JSON.stringify(["verified / blocked", "verified / blocked", "verified / blocked", "verified / admitted"]),
  `badges: ${JSON.stringify(env.badges.map((b) => b.textContent))}`
);

// Conflicting Pin tree against published policy candidate_tree must fail closed.
env.pinTree.value = expected.treeB;
await env.pinTree.dispatch("input");
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("conflicts with active policy candidate_tree"), `conflict failed: ${env.statusEl.textContent}`);
assert(env.badges.every((b) => b.textContent === ""), "conflict must leave no badges");
env.pinTree.value = "";
await env.pinTree.dispatch("input");

// Delayed strict policy upload: clicking Verify while pending must refuse and must NOT
// admit under the published policy or discard the pending upload.
let resolveSlowPolicy;
const blockingPol = Buffer.from(JSON.stringify({ ...policy, required_steps: [{ suite: "missing", check: "x" }] }), "utf8");
env.policyFile.files = [{
  name: "slow-strict.json",
  size: blockingPol.length,
  arrayBuffer: () => new Promise((r) => {
    resolveSlowPolicy = () => r(blockingPol.buffer.slice(blockingPol.byteOffset, blockingPol.byteOffset + blockingPol.byteLength));
  }),
}];
const slowLoad = env.policyFile.dispatch("change");
assert(env.button.disabled === true, "verify button must disable while policy loads");
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("still loading"), `expected still-loading refusal, got: ${env.statusEl.textContent}`);
assert(env.badges.every((b) => b.textContent === ""), "no badges during pending policy load");
resolveSlowPolicy();
await slowLoad;
assert(env.button.disabled === false, "verify button must re-enable after policy loads");
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("local policy slow-strict.json BLOCKED (0/4 admitted)"), `delayed strict status: ${env.statusEl.textContent}`);
assert(env.statusEl.className === "note worse", "blocked policy must use error class");

// Upload a local policy selecting treeB -> admits only entry #2.
const localTreeB = Buffer.from(JSON.stringify({ ...policy, candidate_tree: expected.treeB }), "utf8");
env.policyFile.files = [{ name: "local-b.json", size: localTreeB.length, arrayBuffer: async () => localTreeB.buffer.slice(localTreeB.byteOffset, localTreeB.byteOffset + localTreeB.byteLength) }];
await env.policyFile.dispatch("change");
assert(env.policyClear.hidden === false, "clear button must show after local policy load");
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("local policy local-b.json admitted 1/4 (latest #2)"), `local status: ${env.statusEl.textContent}`);
assert(env.badges[2].textContent === "verified / admitted" && env.badges[3].textContent === "verified / blocked", "local policy badges mismatch");

// Oversized replacement (> 131,072 bytes) must immediately invalidate the previous local
// policy and block Verify until explicitly cleared.
env.policyFile.files = [{ name: "huge.json", size: 140000, arrayBuffer: async () => new ArrayBuffer(140000) }];
await env.policyFile.dispatch("change");
assert(env.statusEl.textContent.includes("exceeds 131072 byte limit"), `oversized policy: ${env.statusEl.textContent}`);
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("failed to load"), `verify after oversized replacement must fail closed: ${env.statusEl.textContent}`);
assert(env.badges.every((b) => b.textContent === ""), "oversized replacement must not run with old policy");

// Duplicate-key local policy JSON is also rejected and blocks Verify until cleared.
const dupPolBytes = Buffer.from('{"schema":"merci.ledger.policy.v1","require_consistency":true,"require_consistency":false}', "utf8");
env.policyFile.files = [{ name: "dup.json", size: dupPolBytes.length, arrayBuffer: async () => dupPolBytes.buffer.slice(dupPolBytes.byteOffset, dupPolBytes.byteOffset + dupPolBytes.byteLength) }];
await env.policyFile.dispatch("change");
assert(env.statusEl.textContent.includes("duplicate JSON key"), `dup key policy: ${env.statusEl.textContent}`);

// Clearing local policy restores published policy.
await env.policyClear.dispatch("click");
assert(env.policyClear.hidden === true, "clear button must hide after clear");
await env.button.dispatch("click");
assert(env.statusEl.textContent.includes("published policy admitted 1/4 (latest #3)"), `restored status: ${env.statusEl.textContent}`);

// Empty-genesis (cp0) and equal-head (cp4) sites with require_consistency=true both
// verify cleanly in the browser without false failures.
for (const [label, dirPath, expectedNote] of [
  ["genesis", siteGenesisDir, "verified against empty genesis"],
  ["equal-head", siteEqualDir, "verified against equal checkpoint head"],
]) {
  const bytes = fs.readFileSync(path.join(dirPath, "ledger.json"));
  const bEnv = await setupDom(bytes);
  await bEnv.button.dispatch("click");
  assert(bEnv.statusEl.textContent.includes(expectedNote), `${label} missing note: ${bEnv.statusEl.textContent}`);
  assert(bEnv.statusEl.textContent.includes("published policy admitted 1/4 (latest #3)"), `${label} status: ${bEnv.statusEl.textContent}`);
  assert(bEnv.badges[3].textContent === "verified / admitted", `${label} badge #3 mismatch`);
}

// Tampered policy_summary in ledger.json is caught and fails closed.
const tamperedSumDoc = JSON.parse(ledgerBytes.toString("utf8"));
tamperedSumDoc.policy_summary = { matched: 4, rejected: 0, admitted_indices: [0, 1, 2, 3], latest_admitted_index: 3 };
const tamperedEnv = await setupDom(Buffer.from(JSON.stringify(tamperedSumDoc), "utf8"));
await tamperedEnv.button.dispatch("click");
assert(tamperedEnv.statusEl.textContent.includes("policy_summary disagrees"), `tampered summary: ${tamperedEnv.statusEl.textContent}`);
assert(tamperedEnv.badges.every((b) => b.textContent === ""), "tampered summary must clear badges");

// Omitting consistency proof when earlier_head is non-trivial (size 1 < 4) fails closed.
const strippedConDoc = JSON.parse(ledgerBytes.toString("utf8"));
delete strippedConDoc.consistency;
const strippedEnv = await setupDom(Buffer.from(JSON.stringify(strippedConDoc), "utf8"));
await strippedEnv.button.dispatch("click");
assert(strippedEnv.statusEl.textContent.includes("omits required RFC 9162 consistency proof"), `stripped consistency: ${strippedEnv.statusEl.textContent}`);
assert(strippedEnv.badges.every((b) => b.textContent === ""), "stripped consistency must clear badges");

// Omitting BOTH consistency and earlier_head when policy requires consistency also fails closed.
delete strippedConDoc.earlier_head;
const strippedBothEnv = await setupDom(Buffer.from(JSON.stringify(strippedConDoc), "utf8"));
await strippedBothEnv.button.dispatch("click");
assert(strippedBothEnv.statusEl.textContent.includes("requires an RFC 9162 consistency proof"), `stripped both: ${strippedBothEnv.statusEl.textContent}`);
assert(strippedBothEnv.badges.every((b) => b.textContent === ""), "stripped both must clear badges");

console.log("ok: policy gate verified across Rust and WebCrypto");
"#,
    )
    .unwrap();

    let node_out = Command::new("node")
        .args([
            driver.to_str().unwrap(),
            site.to_str().unwrap(),
            site_genesis.to_str().unwrap(),
            site_equal.to_str().unwrap(),
            expected_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Node policy gate check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&node_out.stdout)
            .contains("ok: policy gate verified across Rust and WebCrypto")
    );
}

#[test]
fn render_ledger_with_policies_rejects_invalid_quorum_policy() {
    let empty_snap = LedgerSnapshot {
        head: LedgerHead::empty(),
        consistency_verified: false,
        earlier_head: None,
        consistency: None,
        entries: Vec::new(),
    };
    let bad_quorum = QuorumPolicy {
        schema: QUORUM_POLICY_SCHEMA.to_owned(),
        require_consistency: false,
        require_distinct_runs: true,
        require_same_base_head: false,
        require_same_manifest: false,
        candidate_tree: None,
        base_head: None,
        obligations: Vec::new(),
    };
    assert!(
        merci_ui::render_ledger(&empty_snap, &"\0".repeat(5000)).is_err(),
        "oversized title must return Err instead of panicking"
    );
    assert!(
        merci_ui::render_ledger_with_policies(&empty_snap, "Empty", None, Some(&bad_quorum))
            .is_err()
    );

    let valid_quorum = QuorumPolicy {
        obligations: vec![QuorumObligation {
            id: "ci".to_owned(),
            require_passed: true,
            forbid_duplicate_steps: false,
            manifest_sha256: None,
            capture_manifest_sha256: None,
            allowed_producers: Vec::new(),
            allowed_hosts: Vec::new(),
            required_steps: Vec::new(),
        }],
        ..bad_quorum
    };
    let files =
        merci_ui::render_ledger_with_policies(&empty_snap, "Empty", None, Some(&valid_quorum))
            .unwrap();
    let names: Vec<&str> = files.iter().map(|(p, _)| p.as_str()).collect();
    assert!(names.contains(&"quorum-policy.json"));
    assert!(!names.contains(&"quorum.bundle.json"));
    let ledger_json = &files
        .iter()
        .find(|(p, _)| p.as_str() == "ledger.json")
        .unwrap()
        .1;
    let doc: Value = serde_json::from_str(ledger_json).unwrap();
    assert_eq!(doc["quorum_summary"]["admitted"], false);

    // Pretty-printed quorum-policy.json exceeding 128 KiB falls back to compact JSON
    // fitting within MAX_QUORUM_POLICY_BYTES so standalone browser verification works.
    let hosts_256: Vec<HostSpec> = (0..256)
        .map(|i| HostSpec {
            os: "linux".to_owned(),
            arch: format!("arch-{i:03}"),
        })
        .collect();
    let big_qpol = QuorumPolicy {
        schema: QUORUM_POLICY_SCHEMA.to_owned(),
        require_consistency: false,
        require_distinct_runs: true,
        require_same_base_head: false,
        require_same_manifest: false,
        candidate_tree: None,
        base_head: None,
        obligations: (0..8)
            .map(|i| QuorumObligation {
                id: format!("ob-{i}"),
                require_passed: true,
                forbid_duplicate_steps: false,
                manifest_sha256: None,
                capture_manifest_sha256: None,
                allowed_producers: Vec::new(),
                allowed_hosts: hosts_256.clone(),
                required_steps: Vec::new(),
            })
            .collect(),
    };
    assert!(
        serde_json::to_string_pretty(&big_qpol).unwrap().len() as u64 > MAX_QUORUM_POLICY_BYTES,
        "fixture pretty JSON must exceed 128 KiB"
    );
    let big_files =
        merci_ui::render_ledger_with_policies(&empty_snap, "BigPolicy", None, Some(&big_qpol))
            .unwrap();
    let emitted_qp = &big_files
        .iter()
        .find(|(p, _)| p.as_str() == "quorum-policy.json")
        .unwrap()
        .1;
    assert!(
        emitted_qp.len() as u64 <= MAX_QUORUM_POLICY_BYTES,
        "emitted quorum-policy.json ({} bytes) must fit within {MAX_QUORUM_POLICY_BYTES}",
        emitted_qp.len()
    );
    assert_eq!(
        serde_json::from_str::<QuorumPolicy>(emitted_qp).unwrap(),
        big_qpol
    );

    // Aggregate node-budget regression: a single valid 14,000-step receipt (~56k nodes)
    // reused across 5 obligations fits under 4 MiB compact JSON but exceeds the 266,240-node
    // canonical JSON budget. Both encode_quorum_bundle_json and render_ledger_with_policies
    // must refuse rather than publishing a bundle rejected by parse_quorum_bundle/browser.
    let steps_14k: Vec<VerifiedStepRecord> = (0..14_000)
        .map(|i| VerifiedStepRecord {
            suite: "s".to_owned(),
            check: format!("c{i}"),
            outcome: StepOutcome::Executed,
        })
        .collect();
    let big_receipt_val = json!({
        "schema": RECEIPT_SCHEMA,
        "run_id": hex64(1),
        "base_head": hex40(2),
        "candidate_tree": hex40(3),
        "producer_sha256": hex64(4),
        "host_os": "linux",
        "host_arch": "x86_64",
        "manifest_sha256": hex64(5),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "passed",
        "steps": steps_14k,
    });
    let canon_big =
        merci::ledger::canonicalize_json_bytes(&serde_json::to_vec(&big_receipt_val).unwrap())
            .unwrap();
    let big_leaf = merci::titania::tree::leaf_hash(canon_big.as_bytes());
    let big_head = LedgerHead::from_tree_head(merci::titania::tree::tree_head(&[big_leaf]));
    let big_snap = LedgerSnapshot {
        head: big_head,
        consistency_verified: false,
        earlier_head: None,
        consistency: None,
        entries: vec![VerifiedReceiptRecord {
            index: 0,
            run_id: hex64(1),
            leaf_hash: format!("{:x}", big_leaf.digest()),
            result: ReceiptDisposition::Passed,
            base_head: hex40(2),
            candidate_tree: hex40(3),
            producer_sha256: hex64(4),
            host_os: "linux".to_owned(),
            host_arch: "x86_64".to_owned(),
            manifest_sha256: hex64(5),
            capture_manifest_sha256: "unused".to_owned(),
            skip_lean: false,
            skip_cache_get: false,
            steps: steps_14k,
            inclusion_proof: Vec::new(),
            committed_receipt: None,
        }],
    };
    let five_ob_reuse = QuorumPolicy {
        schema: QUORUM_POLICY_SCHEMA.to_owned(),
        require_consistency: false,
        require_distinct_runs: false,
        require_same_base_head: false,
        require_same_manifest: false,
        candidate_tree: None,
        base_head: None,
        obligations: (0..5)
            .map(|i| QuorumObligation {
                id: format!("ob-{i}"),
                require_passed: true,
                forbid_duplicate_steps: false,
                manifest_sha256: None,
                capture_manifest_sha256: None,
                allowed_producers: Vec::new(),
                allowed_hosts: Vec::new(),
                required_steps: Vec::new(),
            })
            .collect(),
    };
    let outcome = merci::ledger::evaluate_snapshot_quorum(&big_snap, &five_ob_reuse).unwrap();
    assert!(
        serde_json::to_string(&outcome.bundle).unwrap().len() < 4 * 1024 * 1024,
        "fixture compact bundle must be under 4 MiB"
    );
    assert!(encode_quorum_bundle_json(&outcome.bundle).is_err());
    assert!(
        merci_ui::render_ledger_with_policies(
            &big_snap,
            "TooManyNodes",
            None,
            Some(&five_ob_reuse)
        )
        .is_err()
    );
}

#[cfg(unix)]
#[test]
fn merci_ui_ledger_quorum_policy_renders_bundle_and_verifies_in_webcrypto() {
    use std::os::unix::fs::PermissionsExt as _;

    let scratch = ScratchDir::create("merci-ui-ledger-quorum", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let cp_dir = scratch.path().join("checkpoints");
    let policy_dir = scratch.path().join("policies");
    fs::create_dir(&cp_dir).unwrap();
    fs::create_dir(&policy_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&policy_dir, fs::Permissions::from_mode(0o700)).unwrap();

    init_ledger(&ledger).unwrap();
    let cp0 = cp_dir.join("cp0.json");
    write_checkpoint(&ledger, &cp0).unwrap();

    let tree_a = hex40(0x11);
    let tree_b = hex40(0x22);
    let base_a = hex40(0x33);
    let prod_a = hex64(0x44);
    let man_a = hex64(0x55);

    let mk = |seed: u8, tree: &str, os: &str, arch: &str, steps: Value| {
        serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(seed),
            "base_head": base_a,
            "candidate_tree": tree,
            "producer_sha256": prod_a,
            "host_os": os,
            "host_arch": arch,
            "manifest_sha256": man_a,
            "capture_manifest_sha256": "unused",
            "skip_lean": false,
            "skip_cache_get": false,
            "result": "passed",
            "steps": steps,
        }))
        .unwrap()
    };

    // Entry 0: tree_a Linux CI
    append_receipt_bytes(
        &ledger,
        &mk(
            1,
            &tree_a,
            "linux",
            "x86_64",
            json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
        ),
    )
    .unwrap();
    let cp1 = cp_dir.join("cp1.json");
    write_checkpoint(&ledger, &cp1).unwrap();

    // Entry 1: tree_a macOS CI + Lean proofs (non-greedy matching must assign ci->#0, lean->#1)
    append_receipt_bytes(
        &ledger,
        &mk(
            2,
            &tree_a,
            "macos",
            "aarch64",
            json!([
                { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                { "suite": "ledger-proofs", "check": "lean_modules", "outcome": "executed" }
            ]),
        ),
    )
    .unwrap();

    // Entry 2: tree_b Linux CI only (incomplete quorum on tree_b)
    append_receipt_bytes(
        &ledger,
        &mk(
            3,
            &tree_b,
            "linux",
            "x86_64",
            json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
        ),
    )
    .unwrap();
    let cp3 = cp_dir.join("cp3.json");
    write_checkpoint(&ledger, &cp3).unwrap();

    let quorum_toml_path = policy_dir.join("quorum.toml");
    let quorum_toml = format!(
        r#"
schema = "{QUORUM_POLICY_SCHEMA}"
require_consistency = true
require_distinct_runs = true
require_same_base_head = true
require_same_manifest = true
base_head = "{base_a}"

[[obligations]]
id = "ci"
require_passed = true
forbid_duplicate_steps = true
allowed_producers = ["{prod_a}"]
required_steps = [{{ suite = "default", check = "cargo_test" }}]

[[obligations]]
id = "lean"
require_passed = true
forbid_duplicate_steps = true
allowed_producers = ["{prod_a}"]
allowed_hosts = [{{ os = "macos", arch = "aarch64" }}]
required_steps = [{{ suite = "ledger-proofs", check = "lean_modules" }}]
"#
    );
    fs::write(&quorum_toml_path, &quorum_toml).unwrap();

    // 1. Render admitted quorum site with cp1 + --candidate-tree tree_a.
    let site = scratch.path().join("site-admitted");
    let out = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            site.to_str().unwrap(),
            "--checkpoint",
            cp1.to_str().unwrap(),
            "--quorum-policy",
            quorum_toml_path.to_str().unwrap(),
            "--candidate-tree",
            &tree_a,
            "--title",
            "Quorum Ledger",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "merci-ui ledger --quorum-policy failed:\nstderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // Rust cross-check on emitted quorum.bundle.json + ledger.json + index.html.
    let qb_bytes = fs::read(site.join("quorum.bundle.json")).unwrap();
    let qb = parse_quorum_bundle(&qb_bytes).unwrap();
    let head3 = read_checkpoint_file(&cp3).unwrap();
    let head1 = read_checkpoint_file(&cp1).unwrap();
    let loaded_qpol = read_quorum_policy_file(&quorum_toml_path)
        .unwrap()
        .with_pin_overrides(Some(&tree_a), None)
        .unwrap();
    let rust_eval =
        evaluate_quorum_bundle_policy(&qb, Some(&head3), Some(&head1), &loaded_qpol).unwrap();
    assert!(rust_eval.admitted);
    assert_eq!(rust_eval.verified.witnesses[0].obligation_id, "ci");
    assert_eq!(rust_eval.verified.witnesses[0].index, 0);
    assert_eq!(rust_eval.verified.witnesses[1].obligation_id, "lean");
    assert_eq!(rust_eval.verified.witnesses[1].index, 1);

    let ledger_doc: Value =
        serde_json::from_slice(&fs::read(site.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(ledger_doc["quorum_summary"]["admitted"], true);
    assert_eq!(ledger_doc["quorum_summary"]["candidate_tree"], tree_a);
    assert_eq!(
        ledger_doc["quorum_summary"]["bundle_sha256"],
        Sha256::of(&qb_bytes).to_string()
    );
    let html = fs::read_to_string(site.join("index.html")).unwrap();
    assert!(html.contains("Release Quorum"));
    assert!(html.contains("data-quorum-verify"));
    assert!(html.contains(&format!(
        "data-quorum-bundle-sha256=\"{}\"",
        Sha256::of(&qb_bytes)
    )));
    assert!(html.contains("data-ledger-earlier-size=\"1\""));

    // 2. Render blocked quorum site pinning tree_b (missing lean obligation -> no quorum.bundle.json).
    let site_blocked = scratch.path().join("site-blocked");
    let blocked_out = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            site_blocked.to_str().unwrap(),
            "--checkpoint",
            cp1.to_str().unwrap(),
            "--quorum-policy",
            quorum_toml_path.to_str().unwrap(),
            "--candidate-tree",
            &tree_b,
        ])
        .output()
        .unwrap();
    assert!(blocked_out.status.success());
    assert!(site_blocked.join("quorum-policy.json").is_file());
    assert!(!site_blocked.join("quorum.bundle.json").exists());
    let blocked_doc: Value =
        serde_json::from_slice(&fs::read(site_blocked.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(blocked_doc["quorum_summary"]["admitted"], false);

    // 2b. Render unpinned-tree quorum site (quorum.toml without --candidate-tree, so tree_a
    //     satisfies quorum while tree_b has only a passing single receipt).
    let site_unpinned = scratch.path().join("site-unpinned");
    let unpinned_out = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            site_unpinned.to_str().unwrap(),
            "--checkpoint",
            cp1.to_str().unwrap(),
            "--quorum-policy",
            quorum_toml_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(unpinned_out.status.success());

    // 3. Render empty-genesis (cp0) and equal-head (cp3) quorum sites.
    let site_genesis = scratch.path().join("site-genesis");
    let site_equal = scratch.path().join("site-equal");
    for (cp_path, out_path) in [(&cp0, &site_genesis), (&cp3, &site_equal)] {
        let st = Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                out_path.to_str().unwrap(),
                "--checkpoint",
                cp_path.to_str().unwrap(),
                "--quorum-policy",
                quorum_toml_path.to_str().unwrap(),
                "--candidate-tree",
                &tree_a,
            ])
            .status()
            .unwrap();
        assert!(st.success());
    }

    // 4. Security checks:
    //    - Placing `--quorum-policy` inside `--out` is refused and the file is preserved!
    let inside_qpol = site.join("inside-quorum.toml");
    fs::write(&inside_qpol, &quorum_toml).unwrap();
    let inside_out = Command::new(UI_BIN)
        .args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            site.to_str().unwrap(),
            "--quorum-policy",
            inside_qpol.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!inside_out.status.success());
    assert!(
        inside_qpol.is_file(),
        "protected quorum policy inside --out must not be deleted"
    );
    fs::remove_file(&inside_qpol).unwrap();

    //    - Symlinked `--quorum-policy` and conflicting `--base-head` pin are refused.
    let sym_qpol = policy_dir.join("sym-quorum.toml");
    std::os::unix::fs::symlink(&quorum_toml_path, &sym_qpol).unwrap();
    assert!(
        !Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                scratch.path().join("site-sym").to_str().unwrap(),
                "--quorum-policy",
                sym_qpol.to_str().unwrap(),
            ])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        !Command::new(UI_BIN)
            .args([
                "ledger",
                "--ledger",
                ledger.to_str().unwrap(),
                "--out",
                scratch.path().join("site-conflict").to_str().unwrap(),
                "--quorum-policy",
                quorum_toml_path.to_str().unwrap(),
                "--base-head",
                &hex40(0x99),
            ])
            .status()
            .unwrap()
            .success()
    );

    // 5. Node 20 WebCrypto end-to-end verification (pure functions + full simulated DOM).
    if !node_supports_webcrypto() {
        return;
    }
    let expected_path = scratch.path().join("quorum-expected.json");
    fs::write(
        &expected_path,
        serde_json::to_vec(&json!({
            "treeA": tree_a,
            "treeB": tree_b,
            "head3": head3,
            "head1": head1,
        }))
        .unwrap(),
    )
    .unwrap();
    let driver = scratch.path().join("verify_quorum.mjs");
    fs::write(
        &driver,
        r#"
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";

function assert(cond, msg) {
  if (!cond) throw new Error(`assertion failed: ${msg}`);
}

const [siteDir, unpinnedDir, blockedDir, genesisDir, equalDir, expectedPath] = process.argv.slice(2);
const expected = JSON.parse(fs.readFileSync(expectedPath, "utf8"));
const script = fs.readFileSync(path.join(siteDir, "merci.js"), "utf8");
const qb = JSON.parse(fs.readFileSync(path.join(siteDir, "quorum.bundle.json"), "utf8"));
const qpol = JSON.parse(fs.readFileSync(path.join(siteDir, "quorum-policy.json"), "utf8"));

// Part A: Pure WebCrypto quorum verifier functions.
const pureCtx = vm.createContext({
  crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
});
pureCtx.globalThis = pureCtx;
vm.runInContext(script, pureCtx, { filename: "merci.js" });

const okGate = await pureCtx.merciVerifyAndGateQuorumBundle(qb, qpol, expected.head3, expected.head1);
assert(okGate.ok === true && okGate.admitted === true && okGate.violations.length === 0, `valid quorum failed: ${JSON.stringify(okGate)}`);
assert(okGate.witnesses.length === 2 && okGate.witnesses[0].index === 0 && okGate.witnesses[1].index === 1, "witness indices mismatch");

// Duplicate-run replay rejected under require_distinct_runs=true, admitted when false.
const replay = structuredClone(qb);
replay.witnesses[0].receipt = structuredClone(replay.witnesses[1].receipt);
replay.witnesses[0].inclusion = structuredClone(replay.witnesses[1].inclusion);
const repReject = await pureCtx.merciVerifyAndGateQuorumBundle(replay, qpol, expected.head3, expected.head1);
assert(repReject.ok === true && repReject.admitted === false && repReject.violations.some((v) => v.kind === "duplicate_witness_run"), `replay should reject: ${JSON.stringify(repReject)}`);
const repAllow = await pureCtx.merciVerifyAndGateQuorumBundle(replay, { ...qpol, require_distinct_runs: false }, expected.head3, expected.head1);
assert(repAllow.ok === true && repAllow.admitted === true, `relaxed replay should admit: ${JSON.stringify(repAllow)}`);

// Missing consistency when required, wrong tree pin, missing obligation, forged proof, duplicate JSON keys.
const noCon = structuredClone(qb);
delete noCon.consistency;
const noConRes = await pureCtx.merciVerifyAndGateQuorumBundle(noCon, qpol, expected.head3, null);
assert(noConRes.ok === true && noConRes.admitted === false && noConRes.violations.some((v) => v.kind === "consistency_not_verified"), "missing consistency must reject");
const wrongTree = await pureCtx.merciVerifyAndGateQuorumBundle(qb, { ...qpol, candidate_tree: expected.treeB }, expected.head3, expected.head1);
assert(wrongTree.ok === true && wrongTree.admitted === false && wrongTree.violations.some((v) => v.kind === "candidate_tree_mismatch"), "wrong tree must reject");
const missOb = structuredClone(qb);
missOb.witnesses.pop();
const missRes = await pureCtx.merciVerifyAndGateQuorumBundle(missOb, qpol, expected.head3, expected.head1);
assert(missRes.ok === true && missRes.admitted === false && missRes.violations.some((v) => v.kind === "missing_obligation"), "missing obligation must reject");
const forged = structuredClone(qb);
forged.witnesses[0].inclusion.proof.push("0".repeat(64));
const forgedRes = await pureCtx.merciVerifyQuorumBundle(forged, expected.head3, expected.head1);
assert(forgedRes.ok === false, "forged inclusion proof must fail crypto verification");
const kMatch = pureCtx.merciMatchDistinctWitnesses([[2, 1], [2]]);
assert(kMatch.ok === true && JSON.stringify(kMatch.assigned) === JSON.stringify([1, 2]), `non-greedy Kuhn mismatch: ${JSON.stringify(kMatch)}`);

// Raw JSON fractional/exponent/out-of-range numbers must be rejected (matching Rust titania::jcs).
const rawQbText = fs.readFileSync(path.join(siteDir, "quorum.bundle.json"), "utf8");
for (const badNum of ["3.00000000000000001", "3.0", "3e0", "3E0", "-0", "9007199254740993"]) {
  const mutated = rawQbText.replace(/"size":\s*3/, `"size": ${badNum}`);
  assert(mutated !== rawQbText, `failed to mutate size for ${badNum}`);
  let threw = false;
  try {
    pureCtx.merciParseJsonNoDupKeys(mutated);
  } catch {
    threw = true;
  }
  assert(threw, `merciParseJsonNoDupKeys must reject non-canonical number ${badNum}`);
}

// Per-receipt limits (> 1 MiB bytes and > 65,536 nodes) must be rejected by both
// merciVerifyAuditBundle and merciVerifyQuorumBundle even inside a 4 MiB quorum bundle.
{
  const makeSingleBundle = async (receipt) => {
    const canon = pureCtx.merciJcs(receipt);
    const leaf = await pureCtx.merciLeafHashHex(new TextEncoder().encode(canon));
    const head = { size: 1, root: leaf };
    return {
      schema: "merci.ledger.quorum_bundle.v1",
      candidate_tree: receipt.candidate_tree,
      head,
      witnesses: [{
        obligation_id: "ci",
        receipt,
        inclusion: {
          schema: "merci.ledger.inclusion_proof.v1",
          index: 0,
          leaf_hash: leaf,
          head,
          proof: [],
        },
      }],
    };
  };
  const baseRec = structuredClone(qb.witnesses[0].receipt);
  // > 1 MiB single receipt (few nodes, huge step check string).
  const hugeBytesRec = structuredClone(baseRec);
  hugeBytesRec.steps = [{ suite: "s", check: "a".repeat(1024 * 1024), outcome: "executed" }];
  const hugeBytesQb = await makeSingleBundle(hugeBytesRec);
  const hugeBytesRes = await pureCtx.merciVerifyQuorumBundle(hugeBytesQb, hugeBytesQb.head, null);
  assert(hugeBytesRes.ok === false && hugeBytesRes.error.includes("exceeds maximum size"), `>1MiB receipt must fail: ${JSON.stringify(hugeBytesRes)}`);

  // > 65,536 nodes single receipt (< 1 MiB bytes: 16,500 steps = 66,014 nodes).
  const hugeNodesRec = structuredClone(baseRec);
  hugeNodesRec.steps = Array.from({ length: 16500 }, (_, i) => ({ suite: "s", check: `c${i}`, outcome: "executed" }));
  const hugeNodesQb = await makeSingleBundle(hugeNodesRec);
  const hugeNodesRes = await pureCtx.merciVerifyQuorumBundle(hugeNodesQb, hugeNodesQb.head, null);
  assert(hugeNodesRes.ok === false && hugeNodesRes.error.includes("node budget exceeded"), `>65536 node receipt must fail: ${JSON.stringify(hugeNodesRes)}`);
}

// Part B: Full simulated DOM for both Commitment bar (`ledgerVerify`) and Quorum bar (`quorumVerify`).
function makeEl(extra = {}) {
  const listeners = new Map();
  return {
    hidden: false, disabled: false, value: "", textContent: "", className: "", files: [],
    dataset: {},
    addEventListener(type, fn) {
      if (!listeners.has(type)) listeners.set(type, []);
      listeners.get(type).push(fn);
    },
    async dispatch(type, ev = {}) {
      for (const fn of listeners.get(type) || []) await fn({ preventDefault() {}, ...ev });
    },
    ...extra,
  };
}

async function setupDom(dirPath, overrides = {}) {
  const files = {
    "ledger.json": overrides.ledgerBytes ?? fs.readFileSync(path.join(dirPath, "ledger.json")),
    "quorum-policy.json": overrides.qpolBytes ?? fs.readFileSync(path.join(dirPath, "quorum-policy.json")),
  };
  const qbPath = path.join(dirPath, "quorum.bundle.json");
  if (overrides.qbBytes) files["quorum.bundle.json"] = overrides.qbBytes;
  else if (fs.existsSync(qbPath)) files["quorum.bundle.json"] = fs.readFileSync(qbPath);

  const sha = async (buf) => {
    const dig = new Uint8Array(await globalThis.crypto.subtle.digest("SHA-256", buf));
    return [...dig].map((b) => b.toString(16).padStart(2, "0")).join("");
  };
  const html = fs.readFileSync(path.join(dirPath, "index.html"), "utf8");
  const attr = (name) => {
    const m = html.match(new RegExp(`${name}="([^"]*)"`));
    return m ? m[1] : undefined;
  };
  const parsedDoc = JSON.parse(files["ledger.json"].toString("utf8"));
  const badges = parsedDoc.entries.map((_, i) => makeEl({ dataset: { verifyEntry: String(i) } }));
  const ledgerBtn = makeEl();
  const pin = makeEl();
  const pinTree = makeEl();
  const policyFile = makeEl();
  const policyClear = makeEl({ hidden: true });
  const ledgerStatus = makeEl();
  const ledgerBar = makeEl({
    hidden: true,
    querySelector(sel) {
      return {
        "[data-ledger-run]": ledgerBtn,
        "[data-ledger-pin]": pin,
        "[data-ledger-pin-tree]": pinTree,
        "[data-ledger-policy-file]": policyFile,
        "[data-ledger-policy-clear]": policyClear,
        "[data-ledger-status]": ledgerStatus,
      }[sel] || null;
    },
  });
  const qBtn = makeEl();
  const qBundleFile = makeEl();
  const qPolicyFile = makeEl();
  const qClear = makeEl({ hidden: true });
  const qStatus = makeEl();
  const qBar = makeEl({
    hidden: true,
    querySelector(sel) {
      return {
        "[data-quorum-run]": qBtn,
        "[data-quorum-bundle-file]": qBundleFile,
        "[data-quorum-policy-file]": qPolicyFile,
        "[data-quorum-clear]": qClear,
        "[data-quorum-status]": qStatus,
      }[sel] || null;
    },
  });
  const dataset = {
    ledger: "1",
    ledgerSize: String(parsedDoc.head.size),
    ledgerRoot: parsedDoc.head.root,
    ledgerJsonSha256: overrides.ledgerBytes ? await sha(files["ledger.json"]) : attr("data-ledger-json-sha256"),
    ledgerJsonBytes: overrides.ledgerBytes ? String(files["ledger.json"].length) : attr("data-ledger-json-bytes"),
    quorumPolicySha256: overrides.qpolBytes ? await sha(files["quorum-policy.json"]) : attr("data-quorum-policy-sha256"),
  };
  if (!overrides.ledgerBytes) {
    assert(dataset.ledgerJsonBytes === String(files["ledger.json"].length), "rendered data-ledger-json-bytes must match ledger.json");
  }
  assert(dataset.quorumPolicySha256 && dataset.quorumPolicySha256.length === 64, "rendered index.html must commit data-quorum-policy-sha256");
  if (!overrides.qpolBytes) {
    assert(dataset.quorumPolicySha256 === await sha(files["quorum-policy.json"]), "rendered data-quorum-policy-sha256 must match quorum-policy.json");
  }
  if (attr("data-ledger-earlier-size") !== undefined) {
    dataset.ledgerEarlierSize = attr("data-ledger-earlier-size");
    dataset.ledgerEarlierRoot = attr("data-ledger-earlier-root");
  }
  if (attr("data-quorum-bundle-sha256") !== undefined) {
    dataset.quorumBundleSha256 = attr("data-quorum-bundle-sha256");
    if (!overrides.qbBytes && files["quorum.bundle.json"]) {
      assert(dataset.quorumBundleSha256 === await sha(files["quorum.bundle.json"]), "rendered data-quorum-bundle-sha256 must match quorum.bundle.json");
    }
  }
  const main = {
    dataset,
    querySelector(sel) {
      if (sel === "[data-ledger-verify]") return ledgerBar;
      if (sel === "[data-quorum-verify]") return qBar;
      if (sel === "[data-ledger-pin]") return pin;
      if (sel === "[data-ledger-pin-tree]") return pinTree;
      const m = /^\[data-verify-entry="(\d+)"\]$/.exec(sel);
      return m ? badges[Number(m[1])] : null;
    },
    querySelectorAll(sel) {
      return sel === "[data-verify-entry]" ? badges : [];
    },
  };
  const doc = {
    documentElement: { style: { setProperty() {} } },
    getElementById(id) {
      if (id === "q") return makeEl();
      if (id === "found") return makeEl();
      if (id === "top") return { offsetHeight: 40 };
      return null;
    },
    querySelector(sel) { return sel === "main[data-ledger]" ? main : null; },
    querySelectorAll() { return []; },
    addEventListener() {},
  };
  const ctx = vm.createContext({
    document: doc,
    window: { addEventListener() {}, removeEventListener() {} },
    location: { hash: "" },
    AbortController,
    fetch: overrides.fetch ?? (async (url, init) => {
      if (init && init.signal && init.signal.aborted) throw new Error("aborted");
      const buf = files[url];
      if (!buf) return { ok: false, status: 404, arrayBuffer: async () => new ArrayBuffer(0) };
      return { ok: true, status: 200, arrayBuffer: async () => buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength) };
    }),
    crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
  });
  ctx.globalThis = ctx;
  vm.runInContext(script, ctx, { filename: "merci.js" });
  return { ledgerBtn, ledgerStatus, qBtn, qBundleFile, qPolicyFile, qClear, qStatus, pin, pinTree, badges };
}

// 1. Admitted site: both Commitment verify and Quorum verify pass!
const env = await setupDom(siteDir);
await env.ledgerBtn.dispatch("click");
assert(env.ledgerStatus.textContent.includes("published quorum admitted (2 witnesses"), `ledger status: ${env.ledgerStatus.textContent}`);
assert(env.ledgerStatus.className === "note", "admitted ledger+quorum must not be error");
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("published quorum.bundle.json") && env.qStatus.textContent.includes("ADMITTED"), `quorum status: ${env.qStatus.textContent}`);
assert(env.qStatus.className === "note", "admitted quorum must not be error");

// 1b. P1 mixed-tree regression: on an unpinned-tree quorum site where treeA satisfies quorum
//     and treeB has only a single passing receipt, pinning treeB must report BLOCKED/REJECTED
//     consistently on BOTH Commitment verify and Quorum verify!
const unpinnedEnv = await setupDom(unpinnedDir);
unpinnedEnv.pinTree.value = expected.treeB;
await unpinnedEnv.pinTree.dispatch("input");
await unpinnedEnv.ledgerBtn.dispatch("click");
assert(
  unpinnedEnv.ledgerStatus.textContent.includes("quorum for pinned tree BLOCKED"),
  `pinned treeB must block quorum in Commitment verifier: ${unpinnedEnv.ledgerStatus.textContent}`
);
assert(unpinnedEnv.ledgerStatus.className === "note worse", "blocked pinned-tree quorum must have error class");
await unpinnedEnv.qBtn.dispatch("click");
assert(
  unpinnedEnv.qStatus.textContent.includes("REJECTED") &&
    unpinnedEnv.qStatus.textContent.includes("candidate_tree_mismatch"),
  `pinned treeB must reject quorum bundle: ${unpinnedEnv.qStatus.textContent}`
);
assert(unpinnedEnv.qStatus.className === "note worse", "rejected pinned-tree quorum must have error class");

// Conflicting Pin tree against treeA-pinned quorum policy fails closed on BOTH buttons.
env.pinTree.value = expected.treeB;
await env.pinTree.dispatch("input");
await env.ledgerBtn.dispatch("click");
assert(env.ledgerStatus.textContent.includes("conflicts with active quorum policy candidate_tree"), `ledger conflict: ${env.ledgerStatus.textContent}`);
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("conflicts with active quorum policy candidate_tree"), `quorum conflict: ${env.qStatus.textContent}`);
env.pinTree.value = "";
await env.pinTree.dispatch("input");

// 2. Empty-genesis (cp0) and equal-head (cp3) sites both pass standalone Quorum verify!
for (const [label, dir] of [["genesis", genesisDir], ["equal", equalDir]]) {
  const e = await setupDom(dir);
  await e.ledgerBtn.dispatch("click");
  assert(e.ledgerStatus.textContent.includes("published quorum admitted"), `${label} ledger: ${e.ledgerStatus.textContent}`);
  await e.qBtn.dispatch("click");
  assert(e.qStatus.textContent.includes("ADMITTED"), `${label} quorum: ${e.qStatus.textContent}`);
}

// 3. Blocked site: Commitment verify confirms published quorum BLOCKED; Quorum verify notes no published bundle.
const blockedEnv = await setupDom(blockedDir);
await blockedEnv.ledgerBtn.dispatch("click");
assert(blockedEnv.ledgerStatus.textContent.includes("published quorum BLOCKED"), `blocked ledger: ${blockedEnv.ledgerStatus.textContent}`);
await blockedEnv.qBtn.dispatch("click");
assert(blockedEnv.qStatus.textContent.includes("No published quorum.bundle.json"), `blocked quorum: ${blockedEnv.qStatus.textContent}`);

// 4. Upload local duplicate-run replay bundle -> REJECTED; upload local relaxed policy -> ADMITTED; clear restores.
const replayBytes = Buffer.from(JSON.stringify(replay), "utf8");
env.qBundleFile.files = [{ name: "replay.quorum.json", size: replayBytes.length, arrayBuffer: async () => replayBytes.buffer.slice(replayBytes.byteOffset, replayBytes.byteOffset + replayBytes.byteLength) }];
await env.qBundleFile.dispatch("change");
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("REJECTED") && env.qStatus.textContent.includes("duplicate_witness_run"), `replay DOM: ${env.qStatus.textContent}`);
assert(env.qStatus.className === "note worse", "rejected replay must have error class");

const relaxedPolBytes = Buffer.from(JSON.stringify({ ...qpol, require_distinct_runs: false }), "utf8");
env.qPolicyFile.files = [{ name: "relaxed.quorum.json", size: relaxedPolBytes.length, arrayBuffer: async () => relaxedPolBytes.buffer.slice(relaxedPolBytes.byteOffset, relaxedPolBytes.byteOffset + relaxedPolBytes.byteLength) }];
await env.qPolicyFile.dispatch("change");
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("ADMITTED"), `relaxed replay DOM: ${env.qStatus.textContent}`);

// Oversized quorum bundle replacement (>4 MiB) invalidates previous upload and blocks verify.
env.qBundleFile.files = [{ name: "huge.quorum.json", size: 5 * 1024 * 1024, arrayBuffer: async () => new ArrayBuffer(0) }];
await env.qBundleFile.dispatch("change");
assert(env.qStatus.textContent.includes("exceeds 4194304 byte limit"), `oversized quorum: ${env.qStatus.textContent}`);
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("failed to load"), `verify after oversized must fail closed: ${env.qStatus.textContent}`);

await env.qClear.dispatch("click");
await env.qBtn.dispatch("click");
assert(env.qStatus.textContent.includes("published quorum.bundle.json") && env.qStatus.textContent.includes("ADMITTED"), `restored quorum: ${env.qStatus.textContent}`);

// 5. Tampered quorum_summary in ledger.json and tampered quorum.bundle.json SHA-256 both fail closed.
const badSumDoc = JSON.parse(fs.readFileSync(path.join(siteDir, "ledger.json"), "utf8"));
badSumDoc.quorum_summary = { admitted: false, reason: "forged block" };
const badSumEnv = await setupDom(siteDir, { ledgerBytes: Buffer.from(JSON.stringify(badSumDoc), "utf8") });
await badSumEnv.ledgerBtn.dispatch("click");
assert(badSumEnv.ledgerStatus.textContent.includes("quorum_summary disagrees"), `tampered quorum summary: ${badSumEnv.ledgerStatus.textContent}`);

const tamperedQbBytes = Buffer.from(JSON.stringify(replay), "utf8");
const badShaEnv = await setupDom(siteDir, { qbBytes: tamperedQbBytes, keepOrigBundleSha: true });
await badShaEnv.qBtn.dispatch("click");
assert(badShaEnv.qStatus.textContent.includes("SHA-256 digest does not match"), `tampered qb sha: ${badShaEnv.qStatus.textContent}`);

// 6. Bounded streaming fetch (no Content-Length header) cancels reader on overflow,
//    valid rendered ledger.json above 80 MiB streams and verifies cleanly up to 256 MiB,
//    and changing Pin tree aborts obsolete in-flight downloads via AbortController.
{
  const baseLedgerBytes = fs.readFileSync(path.join(siteDir, "ledger.json"));
  const padLen = 82 * 1024 * 1024;
  const bigLedgerBytes = Buffer.alloc(baseLedgerBytes.length + padLen, 0x20);
  baseLedgerBytes.copy(bigLedgerBytes, 0);
  const qbBytesOrig = fs.readFileSync(path.join(siteDir, "quorum.bundle.json"));
  const bigEnv = await setupDom(siteDir, {
    ledgerBytes: bigLedgerBytes,
    fetch: async (url) => {
      if (url === "ledger.json") {
        let offset = 0;
        const step = 4 * 1024 * 1024;
        return {
          ok: true,
          status: 200,
          headers: { get() { return null; } },
          body: {
            getReader() {
              return {
                async read() {
                  if (offset >= bigLedgerBytes.length) return { done: true, value: undefined };
                  const end = Math.min(offset + step, bigLedgerBytes.length);
                  const slice = bigLedgerBytes.subarray(offset, end);
                  offset = end;
                  return { done: false, value: slice };
                },
                async cancel() {},
                releaseLock() {},
              };
            },
          },
        };
      }
      if (url === "quorum.bundle.json") {
        return {
          ok: true,
          status: 200,
          arrayBuffer: async () => qbBytesOrig.buffer.slice(qbBytesOrig.byteOffset, qbBytesOrig.byteOffset + qbBytesOrig.byteLength),
        };
      }
      throw new Error(`unexpected fetch ${url}`);
    },
  });
  await bigEnv.ledgerBtn.dispatch("click");
  assert(
    bigEnv.ledgerStatus.textContent.includes("Verified 3/3 receipts") &&
      bigEnv.ledgerStatus.textContent.includes("published quorum admitted"),
    `>80MiB valid ledger.json must verify cleanly: ${bigEnv.ledgerStatus.textContent}`
  );
  assert(bigEnv.ledgerStatus.className === "note", ">80MiB valid ledger must not error");
}

// Compressed HTTP response whose encoded Content-Length exceeds decoded byte length
// must still pass because Fetch delivers decoded bytes.
{
  const ledgerBytesOrig = fs.readFileSync(path.join(siteDir, "ledger.json"));
  const qbBytesOrig = fs.readFileSync(path.join(siteDir, "quorum.bundle.json"));
  const gzipEnv = await setupDom(siteDir, {
    fetch: async (url) => {
      const buf = url === "ledger.json" ? ledgerBytesOrig : qbBytesOrig;
      return {
        ok: true,
        status: 200,
        headers: {
          get(name) {
            const lower = name.toLowerCase();
            if (lower === "content-encoding") return "gzip";
            if (lower === "content-length") return String(buf.length + 23);
            return null;
          },
        },
        body: {
          getReader() {
            let done = false;
            return {
              async read() {
                if (done) return { done: true, value: undefined };
                done = true;
                return { done: false, value: new Uint8Array(buf) };
              },
              async cancel() {},
              releaseLock() {},
            };
          },
        },
      };
    },
  });
  await gzipEnv.ledgerBtn.dispatch("click");
  assert(
    gzipEnv.ledgerStatus.textContent.includes("Verified 3/3 receipts") &&
      gzipEnv.ledgerStatus.textContent.includes("published quorum admitted"),
    `gzip response with larger encoded Content-Length must succeed: ${gzipEnv.ledgerStatus.textContent}`
  );
  assert(gzipEnv.ledgerStatus.className === "note", "gzip verification must not error");
}

let readerCancelled = false;
let chunksServed = 0;
const streamOverflowEnv = await setupDom(siteDir, {
  fetch: async (url) => {
    if (url === "quorum.bundle.json") {
      return {
        ok: true,
        status: 200,
        headers: { get() { return null; } },
        body: {
          getReader() {
            return {
              async read() {
                chunksServed += 1;
                return { done: false, value: new Uint8Array(1024 * 1024) };
              },
              async cancel() { readerCancelled = true; },
              releaseLock() {},
            };
          },
        },
      };
    }
    throw new Error(`unexpected fetch ${url}`);
  },
});
await streamOverflowEnv.qBtn.dispatch("click");
assert(readerCancelled === true, "oversized streamed response must cancel reader");
assert(chunksServed === 5, `expected stop immediately on 5th 1MiB chunk (>4MiB), got ${chunksServed}`);
assert(streamOverflowEnv.qStatus.textContent.includes("exceeds 4194304 byte limit"), `stream overflow status: ${streamOverflowEnv.qStatus.textContent}`);

let observedSignal = null;
const abortEnv = await setupDom(siteDir, {
  fetch: async (_url, init) => {
    observedSignal = init.signal;
    return await new Promise((_resolve, reject) => {
      init.signal.addEventListener("abort", () => reject(new Error("aborted")));
    });
  },
});
const inflight = abortEnv.qBtn.dispatch("click");
assert(observedSignal && observedSignal.aborted === false, "in-flight fetch must receive active AbortSignal");
abortEnv.pinTree.value = expected.treeA;
await abortEnv.pinTree.dispatch("input");
assert(observedSignal.aborted === true, "editing Pin tree must abort obsolete in-flight quorum fetch");
await inflight;

console.log("ok: quorum gate verified across Rust and WebCrypto");
"#,
    )
    .unwrap();

    let node_out = Command::new("node")
        .args([
            driver.to_str().unwrap(),
            site.to_str().unwrap(),
            site_unpinned.to_str().unwrap(),
            site_blocked.to_str().unwrap(),
            site_genesis.to_str().unwrap(),
            site_equal.to_str().unwrap(),
            expected_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Node quorum WebCrypto test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&node_out.stdout)
            .contains("ok: quorum gate verified across Rust and WebCrypto")
    );
}

#[cfg(unix)]
#[test]
fn browser_gossip_auditor_matches_rust_and_detects_split_view_equivocation() {
    use std::os::unix::fs::PermissionsExt as _;

    if !node_supports_webcrypto() {
        return;
    }

    let scratch = ScratchDir::create("merci-ui-gossip-webcrypto", false).unwrap();
    let ledger = scratch.path().join("ledger");
    let fork_ledger = scratch.path().join("fork-ledger");
    let cp_dir = scratch.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();

    let make_receipt = |seed: u8| {
        serde_json::to_vec(&json!({
            "schema": RECEIPT_SCHEMA,
            "run_id": hex64(seed),
            "base_head": hex40(seed.wrapping_add(1)),
            "candidate_tree": hex40(seed.wrapping_add(2)),
            "producer_sha256": hex64(seed.wrapping_add(3)),
            "host_os": "linux",
            "host_arch": "x86_64",
            "manifest_sha256": hex64(seed.wrapping_add(4)),
            "capture_manifest_sha256": "unused",
            "skip_lean": false,
            "skip_cache_get": false,
            "result": "passed",
            "steps": [{ "suite": "default", "check": "hygiene", "outcome": "executed" }]
        }))
        .unwrap()
    };

    init_ledger(&ledger).unwrap();
    let cp0_path = cp_dir.join("cp0.json");
    write_checkpoint(&ledger, &cp0_path).unwrap();
    let cp0 = read_checkpoint_file(&cp0_path).unwrap();

    let a1 = append_receipt_bytes(&ledger, &make_receipt(1)).unwrap();
    let cp1_path = cp_dir.join("cp1.json");
    write_checkpoint(&ledger, &cp1_path).unwrap();
    let cp1 = a1.head.clone();

    let a2 = append_receipt_bytes(&ledger, &make_receipt(2)).unwrap();
    let cp2_path = cp_dir.join("cp2.json");
    write_checkpoint(&ledger, &cp2_path).unwrap();
    let cp2 = a2.head.clone();
    let p1_2 = prove_consistency(&ledger, 1).unwrap();

    let a3 = append_receipt_bytes(&ledger, &make_receipt(3)).unwrap();
    let cp3_path = cp_dir.join("cp3.json");
    write_checkpoint(&ledger, &cp3_path).unwrap();
    let cp3 = a3.head.clone();
    let p1_3 = prove_consistency(&ledger, 1).unwrap();
    let p2_3 = prove_consistency(&ledger, 2).unwrap();

    // Render 4 static sites at size=3 (standalone, consistent from cp1, genesis from cp0, equal from cp3).
    let site_standalone = scratch.path().join("site-standalone");
    let site_consistent = scratch.path().join("site-consistent");
    let site_genesis = scratch.path().join("site-genesis");
    let site_equal = scratch.path().join("site-equal");
    let render_site = |out_dir: &std::path::Path, cp: Option<&std::path::Path>| {
        let mut cmd = Command::new(UI_BIN);
        cmd.args([
            "ledger",
            "--ledger",
            ledger.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--title",
            "Gossip Ledger",
        ]);
        if let Some(cp_path) = cp {
            cmd.args(["--checkpoint", cp_path.to_str().unwrap()]);
        }
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "merci-ui ledger failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    };
    render_site(&site_standalone, None);
    render_site(&site_consistent, Some(&cp1_path));
    render_site(&site_genesis, Some(&cp0_path));
    render_site(&site_equal, Some(&cp3_path));

    // Confirm standalone omits consistency.proof.json while consistent emits both
    // checkpoint.json and consistency.proof.json, round-tripping through Rust parsers.
    assert!(site_standalone.join("checkpoint.json").is_file());
    assert!(!site_standalone.join("consistency.proof.json").is_file());
    assert!(site_consistent.join("checkpoint.json").is_file());
    assert!(site_consistent.join("consistency.proof.json").is_file());
    assert!(!site_genesis.join("consistency.proof.json").is_file());
    assert!(!site_equal.join("consistency.proof.json").is_file());
    assert_eq!(
        parse_checkpoint_bytes(&fs::read(site_consistent.join("checkpoint.json")).unwrap())
            .unwrap(),
        cp3
    );
    assert_eq!(
        parse_consistency_bundle(
            &fs::read(site_consistent.join("consistency.proof.json")).unwrap()
        )
        .unwrap(),
        p1_3
    );

    // Advance main ledger to size 4 for multi-hop uploads beyond the published site.
    let a4 = append_receipt_bytes(&ledger, &make_receipt(4)).unwrap();
    let cp4 = a4.head.clone();
    let p3_4 = prove_consistency(&ledger, 3).unwrap();
    let p1_4 = prove_consistency(&ledger, 1).unwrap();

    // Build an equivocating forked ledger sharing entry 0 but diverging at entry 1 (size 2 & 3).
    init_ledger(&fork_ledger).unwrap();
    append_receipt_bytes(&fork_ledger, &make_receipt(1)).unwrap();
    let f2 = append_receipt_bytes(&fork_ledger, &make_receipt(99)).unwrap();
    let fork2 = f2.head.clone();
    let f3 = append_receipt_bytes(&fork_ledger, &make_receipt(100)).unwrap();
    let fork3 = f3.head.clone();
    let p_fork_2_3 = prove_consistency(&fork_ledger, 2).unwrap();

    // Build a completely unrelated third ledger diverging at entry 0 so we have
    // valid proofs with distinct size-1 and size-2 roots for proof-vs-proof and
    // 2-observed + 1-proof-only conflict attribution tests.
    let alt_ledger = scratch.path().join("alt-ledger");
    init_ledger(&alt_ledger).unwrap();
    append_receipt_bytes(&alt_ledger, &make_receipt(201)).unwrap();
    append_receipt_bytes(&alt_ledger, &make_receipt(202)).unwrap();
    let alt_p1_2 = prove_consistency(&alt_ledger, 1).unwrap();
    append_receipt_bytes(&alt_ledger, &make_receipt(203)).unwrap();
    let alt_p2_3 = prove_consistency(&alt_ledger, 2).unwrap();

    let obs = |label: &str, head: &LedgerHead| GossipObservation {
        label: label.to_owned(),
        head: head.clone(),
    };

    // 12 Rust-vs-JS differential scenarios covering all 4 verdicts, Unicode ordering,
    // direct-edge linearity, proof-endpoint expansion, and mixed conflicts.
    let scenarios = vec![
        ("single", vec![obs("a", &cp3)], vec![]),
        (
            "empty_genesis",
            vec![obs("genesis", &cp0), obs("head", &cp3)],
            vec![],
        ),
        (
            "full_chain_4",
            vec![
                obs("c0", &cp0),
                obs("c1", &cp1),
                obs("c2", &cp2),
                obs("c3", &cp3),
                obs("c4", &cp4),
            ],
            vec![p1_2.clone(), p2_3.clone(), p3_4.clone()],
        ),
        (
            "missing_middle_gap",
            vec![obs("c1", &cp1), obs("c2", &cp2), obs("c3", &cp3)],
            vec![p1_2.clone()],
        ),
        (
            "bridge_only_incomplete",
            vec![obs("c1", &cp1), obs("c2", &cp2), obs("c3", &cp3)],
            vec![p1_3.clone()],
        ),
        (
            "direct_equivocation",
            vec![obs("mirror-b", &fork2), obs("mirror-a", &cp2)],
            vec![],
        ),
        (
            "proof_conflict_only",
            vec![obs("mirror-a", &cp2)],
            vec![p_fork_2_3.clone()],
        ),
        (
            "mixed_equivocation_and_proof_conflict",
            vec![
                obs("mirror-a", &cp2),
                obs("mirror-b", &fork2),
                obs("mirror-c", &cp3),
            ],
            vec![p_fork_2_3.clone()],
        ),
        (
            "duplicate_identical_obs",
            vec![obs("same", &cp2), obs("same", &cp2)],
            vec![],
        ),
        (
            "unicode_astral_vs_bmp_witness_order",
            vec![
                obs("\u{ff00}-bmp", &cp2),
                obs("\u{1f50d}-astral", &fork2),
                obs("ascii", &cp2),
            ],
            vec![],
        ),
        (
            "unordered_chain",
            vec![
                obs("c4", &cp4),
                obs("c1", &cp1),
                obs("c3", &cp3),
                obs("c2", &cp2),
            ],
            vec![p3_4.clone(), p1_2.clone(), p2_3.clone()],
        ),
        (
            "proof_endpoints_expand_timeline",
            vec![obs("c1", &cp1)],
            vec![p1_2.clone(), p2_3.clone()],
        ),
    ];

    let differential: Vec<Value> = scenarios
        .into_iter()
        .map(|(name, observations, proofs)| {
            let expected = audit_gossip(&observations, &proofs).unwrap();
            json!({
                "name": name,
                "observations": observations,
                "proofs": proofs,
                "expected": expected,
            })
        })
        .collect();

    let fixture_path = scratch.path().join("gossip-fixtures.json");
    fs::write(
        &fixture_path,
        serde_json::to_string(&json!({
            "differential": differential,
            "cp0_json": encode_checkpoint_json(&cp0).unwrap(),
            "cp1_json": encode_checkpoint_json(&cp1).unwrap(),
            "cp2_json": encode_checkpoint_json(&cp2).unwrap(),
            "cp3_json": encode_checkpoint_json(&cp3).unwrap(),
            "cp4_json": encode_checkpoint_json(&cp4).unwrap(),
            "fork2_json": encode_checkpoint_json(&fork2).unwrap(),
            "fork3_json": encode_checkpoint_json(&fork3).unwrap(),
            "p1_2": p1_2,
            "p2_3": p2_3,
            "p3_4": p3_4,
            "p1_3": p1_3,
            "p1_4": p1_4,
            "p_fork_2_3": p_fork_2_3,
            "alt_p1_2": alt_p1_2,
            "alt_p2_3": alt_p2_3,
            "cp1": cp1,
            "cp3": cp3,
            "fork3": fork3,
        }))
        .unwrap(),
    )
    .unwrap();

    let driver = scratch.path().join("verify-gossip.mjs");
    fs::write(
        &driver,
        r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";

const [siteStandalone, siteConsistent, siteGenesis, siteEqual, fixturePath] = process.argv.slice(2);
const fixtures = JSON.parse(fs.readFileSync(fixturePath, "utf8"));
const script = fs.readFileSync(path.join(siteConsistent, "merci.js"), "utf8");

// Part A: Pure WebCrypto differential oracle vs Rust `audit_gossip`.
const pureCtx = vm.createContext({
  crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
});
pureCtx.globalThis = pureCtx;
vm.runInContext(script, pureCtx, { filename: "merci.js" });

for (const tc of fixtures.differential) {
  const got = await pureCtx.merciAuditGossip(tc.observations, tc.proofs);
  assert.equal(got.ok, true, `scenario ${tc.name} unexpectedly failed: ${JSON.stringify(got)}`);
  const { ok: _ok, ...report } = got;
  assert.deepStrictEqual(
    JSON.parse(JSON.stringify(report)),
    tc.expected,
    `Rust-vs-JS mismatch on scenario ${tc.name}`
  );
}

// Fail-closed checks on malformed/forged proofs, invalid heads, limits, and non-canonical JSON.
{
  const forged = structuredClone(fixtures.p1_2);
  forged.proof[0] = "0".repeat(64);
  const res = await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], [forged]);
  assert.equal(res.ok, false, "forged consistency proof must fail closed");

  const backwards = structuredClone(fixtures.p1_3);
  [backwards.from, backwards.to] = [backwards.to, backwards.from];
  const backRes = await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], [backwards]);
  assert.equal(backRes.ok, false, "backwards consistency proof must fail closed");

  const zeroFrom = structuredClone(fixtures.p1_2);
  zeroFrom.from = { size: 0, root: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" };
  const zeroRes = await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], [zeroFrom]);
  assert.equal(zeroRes.ok, false, "from.size === 0 consistency proof must fail closed");

  const badEmpty = await pureCtx.merciAuditGossip([{ label: "bad0", head: { size: 0, root: "a".repeat(64) } }], []);
  assert.equal(badEmpty.ok, false, "size === 0 with non-empty root must fail closed");

  const emptyObs = await pureCtx.merciAuditGossip([], []);
  assert.equal(emptyObs.ok, false, "empty observations must fail closed");

  const tooManyObs = Array.from({ length: 65 }, (_, i) => ({ label: `o${i}`, head: fixtures.cp3 }));
  assert.equal((await pureCtx.merciAuditGossip(tooManyObs, [])).ok, false, ">64 observations must fail");

  const tooManyProofs = Array.from({ length: 129 }, () => fixtures.p1_2);
  assert.equal((await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], tooManyProofs)).ok, false, ">128 proofs must fail");

  // Snapshot isolation: mutating caller objects while WebCrypto hashes run cannot corrupt output.
  const obsMut = [{ label: "c1", head: structuredClone(fixtures.p1_2.from) }, { label: "c2", head: structuredClone(fixtures.p1_2.to) }];
  const proofMut = [structuredClone(fixtures.p1_2)];
  const p = pureCtx.merciAuditGossip(obsMut, proofMut);
  obsMut[0].head.root = "f".repeat(64);
  proofMut[0].proof[0] = "f".repeat(64);
  const isolated = await p;
  assert.equal(isolated.ok, true, "caller mutation during async gossip must not corrupt snapshot");
  assert.equal(isolated.verdict, "consistent");

  // P2 regression: malformed nested-proof batches (16 x ~65 KiB with 21,000 empty objects each)
  // are rejected immediately by both the proof-specific JSON node budget and merciAuditGossip
  // without deep-cloning the batch.
  const hugeMalformedProofText = `{"schema":"merci.ledger.consistency_proof.v1","from":${JSON.stringify(fixtures.p1_2.from)},"to":${JSON.stringify(fixtures.p1_2.to)},"proof":[${Array.from({ length: 21000 }, () => "{}").join(",")}]}`;
  assert(hugeMalformedProofText.length < 65536, `expected <64KiB malformed proof fixture, got ${hugeMalformedProofText.length}`);
  assert.throws(() => pureCtx.merciParseJsonNoDupKeys(hugeMalformedProofText, 256), /node budget exceeded/);
  const parsedHugeObj = JSON.parse(hugeMalformedProofText);
  const hugeBatch = Array.from({ length: 16 }, () => parsedHugeObj);
  const hugeRes = await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], hugeBatch);
  assert.equal(hugeRes.ok, false, "malformed nested-proof batch must fail immediately");

  // Cooperative cancellation: an already-aborted AbortSignal stops merciAuditGossip before hashing proofs.
  const abortCtrl = new AbortController();
  abortCtrl.abort();
  const abortedAudit = await pureCtx.merciAuditGossip([{ label: "c1", head: fixtures.p1_2.from }], [fixtures.p1_2], abortCtrl.signal);
  assert.equal(abortedAudit.ok, false);
  assert(abortedAudit.error.includes("aborted"), `aborted gossip error: ${abortedAudit.error}`);
}

// Part B: Full simulated DOM for `gossipVerify`.
function makeEl(extra = {}) {
  const listeners = new Map();
  const node = {
    hidden: false, disabled: false, value: "", textContent: "", className: "", files: [],
    dataset: {}, children: [],
    setAttribute(k, v) { this[k] = v; },
    append(...items) {
      for (const item of items) {
        if (typeof item === "string") {
          this.children.push(item);
          this.textContent += item;
        } else if (item && typeof item === "object") {
          this.children.push(item);
          this.textContent += item.textContent || "";
        }
      }
    },
    replaceChildren(...items) {
      this.children = [];
      this.textContent = "";
      this.append(...items);
    },
    addEventListener(type, fn) {
      if (!listeners.has(type)) listeners.set(type, []);
      listeners.get(type).push(fn);
    },
    async dispatch(type, ev = {}) {
      for (const fn of listeners.get(type) || []) await fn({ preventDefault() {}, ...ev });
    },
    ...extra,
  };
  return node;
}

function makeFile(name, text, sizeOverride = null) {
  const buf = Buffer.from(text, "utf8");
  return {
    name,
    size: sizeOverride ?? buf.length,
    arrayBuffer: async () => buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength),
  };
}

async function setupGossipDom(dirPath, overrides = {}) {
  const files = {
    "checkpoint.json": overrides.cpBytes ?? fs.readFileSync(path.join(dirPath, "checkpoint.json")),
  };
  const conPath = path.join(dirPath, "consistency.proof.json");
  if (overrides.conBytes) files["consistency.proof.json"] = overrides.conBytes;
  else if (fs.existsSync(conPath)) files["consistency.proof.json"] = fs.readFileSync(conPath);

  const html = fs.readFileSync(path.join(dirPath, "index.html"), "utf8");
  const attr = (name) => {
    const m = html.match(new RegExp(`${name}="([^"]*)"`));
    return m ? m[1] : undefined;
  };
  const sha = async (buf) => {
    const dig = new Uint8Array(await globalThis.crypto.subtle.digest("SHA-256", buf));
    return [...dig].map((b) => b.toString(16).padStart(2, "0")).join("");
  };

  const pin = makeEl();
  const gBtn = makeEl();
  const gCpFiles = makeEl();
  const gProofFiles = makeEl();
  const gClear = makeEl({ hidden: true });
  const gStatus = makeEl();
  const gDetails = makeEl();
  const gBar = makeEl({
    hidden: true,
    querySelector(sel) {
      return {
        "[data-gossip-run]": gBtn,
        "[data-gossip-checkpoints-file]": gCpFiles,
        "[data-gossip-proofs-file]": gProofFiles,
        "[data-gossip-clear]": gClear,
        "[data-gossip-status]": gStatus,
        "[data-gossip-details]": gDetails,
      }[sel] || null;
    },
  });

  const dataset = {
    ledger: "1",
    ledgerSize: attr("data-ledger-size"),
    ledgerRoot: attr("data-ledger-root"),
    checkpointSha256: overrides.keepOrigCpSha
      ? attr("data-checkpoint-sha256")
      : (overrides.cpBytes ? await sha(files["checkpoint.json"]) : attr("data-checkpoint-sha256")),
  };
  assert(dataset.checkpointSha256 && dataset.checkpointSha256.length === 64, "rendered index.html must commit data-checkpoint-sha256");
  if (!overrides.cpBytes) {
    assert.equal(dataset.checkpointSha256, await sha(files["checkpoint.json"]), "data-checkpoint-sha256 must match checkpoint.json");
  }
  if (attr("data-ledger-earlier-size") !== undefined) {
    dataset.ledgerEarlierSize = attr("data-ledger-earlier-size");
    dataset.ledgerEarlierRoot = attr("data-ledger-earlier-root");
  }
  if (attr("data-consistency-proof-sha256") !== undefined) {
    dataset.consistencyProofSha256 = overrides.keepOrigConSha
      ? attr("data-consistency-proof-sha256")
      : (overrides.conBytes ? await sha(files["consistency.proof.json"]) : attr("data-consistency-proof-sha256"));
    if (!overrides.conBytes) {
      assert.equal(dataset.consistencyProofSha256, await sha(files["consistency.proof.json"]), "data-consistency-proof-sha256 must match consistency.proof.json");
    }
  }

  const main = {
    dataset,
    querySelector(sel) {
      if (sel === "[data-gossip-verify]") return gBar;
      if (sel === "[data-ledger-pin]") return pin;
      return null;
    },
    querySelectorAll() { return []; },
  };
  const doc = {
    documentElement: { style: { setProperty() {} } },
    createElement(_tag) { return makeEl(); },
    getElementById(id) {
      if (id === "q") return makeEl();
      if (id === "found") return makeEl();
      if (id === "top") return { offsetHeight: 40 };
      return null;
    },
    querySelector(sel) { return sel === "main[data-ledger]" ? main : null; },
    querySelectorAll() { return []; },
    addEventListener() {},
  };
  const ctx = vm.createContext({
    document: doc,
    window: { addEventListener() {}, removeEventListener() {} },
    location: { hash: "" },
    AbortController,
    fetch: overrides.fetch ?? (async (url, init) => {
      if (init && init.signal && init.signal.aborted) throw new Error("aborted");
      const buf = files[url];
      if (!buf) return { ok: false, status: 404, arrayBuffer: async () => new ArrayBuffer(0) };
      return { ok: true, status: 200, arrayBuffer: async () => buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength) };
    }),
    crypto: globalThis.crypto, TextEncoder, TextDecoder, Uint8Array, BigInt, Number, String, Boolean, Array, Object, Set, Map, RegExp, Error, JSON, Promise, parseInt,
  });
  ctx.globalThis = ctx;
  vm.runInContext(script, ctx, { filename: "merci.js" });
  return { gBtn, gCpFiles, gProofFiles, gClear, gStatus, gDetails, pin };
}

// 1. Standalone, consistent (1->3), empty-genesis (0->3), and equal-head (3==3) sites verify cleanly.
{
  const eStandalone = await setupGossipDom(siteStandalone);
  await eStandalone.gBtn.dispatch("click");
  assert(eStandalone.gStatus.textContent.includes("Gossip CONSISTENT: 1 checkpoint, 0 proofs verified; linear timeline (size 3)."), `standalone: ${eStandalone.gStatus.textContent}`);
  assert.equal(eStandalone.gStatus.className, "note");

  const eCon = await setupGossipDom(siteConsistent);
  await eCon.gBtn.dispatch("click");
  assert(eCon.gStatus.textContent.includes("Gossip CONSISTENT: 2 checkpoints, 1 proof verified; linear timeline (size 1 -> 3)."), `consistent: ${eCon.gStatus.textContent}`);
  assert.equal(eCon.gStatus.className, "note");

  for (const [name, dir] of [["genesis", siteGenesis], ["equal", siteEqual]]) {
    const e = await setupGossipDom(dir);
    await e.gBtn.dispatch("click");
    assert(e.gStatus.textContent.includes("Gossip CONSISTENT"), `${name}: ${e.gStatus.textContent}`);
    assert.equal(e.gStatus.className, "note");
  }
}

// 2. P1 regression: root-only Pin root NEVER fabricates a same-size gossip observation or
//    false EQUIVOCATION verdict. Entering the valid earlier cp1.root on siteConsistent (size 1->3)
//    or fork3.root on siteStandalone reports a root mismatch, while uploading a full fork3.json
//    (with explicit size=3) DOES report EQUIVOCATION DETECTED at size 3.
{
  const eConPin = await setupGossipDom(siteConsistent);
  eConPin.pin.value = fixtures.cp1.root;
  await eConPin.pin.dispatch("input");
  await eConPin.gBtn.dispatch("click");
  assert(
    eConPin.gStatus.textContent.includes("Pinned root mismatch") &&
      eConPin.gStatus.textContent.includes("earlier checkpoint (size 1)") &&
      !eConPin.gStatus.textContent.includes("EQUIVOCATION DETECTED"),
    `valid earlier root in Pin root must NOT claim equivocation: ${eConPin.gStatus.textContent}`
  );
  assert.equal(eConPin.gStatus.className, "note worse");

  const eStandPin = await setupGossipDom(siteStandalone);
  eStandPin.pin.value = fixtures.fork3.root;
  await eStandPin.pin.dispatch("input");
  await eStandPin.gBtn.dispatch("click");
  assert(
    eStandPin.gStatus.textContent.includes("Pinned root mismatch") &&
      !eStandPin.gStatus.textContent.includes("EQUIVOCATION DETECTED"),
    `unknown-size Pin root must report root mismatch, not equivocation: ${eStandPin.gStatus.textContent}`
  );
  assert.equal(eStandPin.gStatus.className, "note worse");

  // Upload full fork3.json (explicit size 3) WITHOUT clearing the mismatched Pin root ->
  // genuine EQUIVOCATION must STILL be detected alongside the pin mismatch!
  eStandPin.gCpFiles.files = [makeFile("fork3.json", fixtures.fork3_json)];
  await eStandPin.gCpFiles.dispatch("change");
  await eStandPin.gBtn.dispatch("click");
  assert(
    eStandPin.gStatus.textContent.includes("EQUIVOCATION DETECTED at size 3: 2 distinct roots across independent checkpoints") &&
      eStandPin.gStatus.textContent.includes("Pinned root mismatch"),
    `uploading fork3.json while Pin root remains populated must surface equivocation alongside pin mismatch: ${eStandPin.gStatus.textContent}`
  );
  assert.equal(eStandPin.gStatus.className, "note worse");

  // Clearing Pin root leaves clean EQUIVOCATION without pin mismatch suffix.
  eStandPin.pin.value = "";
  await eStandPin.pin.dispatch("input");
  await eStandPin.gBtn.dispatch("click");
  assert(
    eStandPin.gStatus.textContent.includes("EQUIVOCATION DETECTED at size 3: 2 distinct roots across independent checkpoints") &&
      !eStandPin.gStatus.textContent.includes("Pinned root mismatch"),
    `explicit size-3 fork3.json without pin must report clean equivocation: ${eStandPin.gStatus.textContent}`
  );
  assert.equal(eStandPin.gStatus.className, "note worse");
}

// 2b. P2 conflict provenance regressions:
//     (a) Proof-vs-proof conflict at size 1 with sole checkpoint at size 3 must NOT claim a checkpoint disagreed.
//     (b) 2 observed roots + 1 third proof-only root at size 2 must report 2 independent checkpoint roots
//         plus 1 proof-only root (not 3 independent checkpoint roots).
{
  const eProofVsProof = await setupGossipDom(siteStandalone);
  eProofVsProof.gProofFiles.files = [
    makeFile("p1_2.json", JSON.stringify(fixtures.p1_2)),
    makeFile("alt_p1_2.json", JSON.stringify(fixtures.alt_p1_2)),
  ];
  await eProofVsProof.gProofFiles.dispatch("change");
  await eProofVsProof.gBtn.dispatch("click");
  assert(
    eProofVsProof.gStatus.textContent.includes("PROOF CONFLICT at size 1: unpinned proof endpoints disagree with each other (2 distinct roots"),
    `proof-vs-proof conflict provenance: ${eProofVsProof.gStatus.textContent}`
  );
  assert(!eProofVsProof.gStatus.textContent.includes("disagrees with checkpoint"));
  assert.equal(eProofVsProof.gStatus.className, "note worse");

  const eMixed3 = await setupGossipDom(siteStandalone);
  eMixed3.gCpFiles.files = [
    makeFile("cp2.json", fixtures.cp2_json),
    makeFile("fork2.json", fixtures.fork2_json),
  ];
  await eMixed3.gCpFiles.dispatch("change");
  eMixed3.gProofFiles.files = [makeFile("alt_p2_3.json", JSON.stringify(fixtures.alt_p2_3))];
  await eMixed3.gProofFiles.dispatch("change");
  await eMixed3.gBtn.dispatch("click");
  assert(
    eMixed3.gStatus.textContent.includes("EQUIVOCATION DETECTED at size 2: 2 distinct roots across independent checkpoints plus 1 proof-only root"),
    `2 observed + 1 proof-only root attribution: ${eMixed3.gStatus.textContent}`
  );
  assert.equal(eMixed3.gStatus.className, "note worse");
}

// 3. Upload cp2 alone on siteConsistent (bridge 1->3 present, missing 1->2 and 2->3) -> INCOMPLETE;
//    then upload cp2 + cp4 and p1_2 + p2_3 + p3_4 -> CONSISTENT (size 1 -> 2 -> 3 -> 4).
{
  const e = await setupGossipDom(siteConsistent);
  e.gCpFiles.files = [makeFile("cp2.json", fixtures.cp2_json)];
  await e.gCpFiles.dispatch("change");
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("Gossip INCOMPLETE") && e.gStatus.textContent.includes("1->2, 2->3"), `incomplete: ${e.gStatus.textContent}`);
  assert.equal(e.gStatus.className, "note worse");

  e.gCpFiles.files = [makeFile("cp2.json", fixtures.cp2_json), makeFile("cp4.json", fixtures.cp4_json)];
  await e.gCpFiles.dispatch("change");
  e.gProofFiles.files = [
    makeFile("p1_2.json", JSON.stringify(fixtures.p1_2)),
    makeFile("p2_3.json", JSON.stringify(fixtures.p2_3)),
    makeFile("p3_4.json", JSON.stringify(fixtures.p3_4)),
  ];
  await e.gProofFiles.dispatch("change");
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("Gossip CONSISTENT") && e.gStatus.textContent.includes("size 1 -> 2 -> 3 -> 4"), `full chain DOM: ${e.gStatus.textContent}`);
  assert.equal(e.gStatus.className, "note");

  // Upload conflicting fork2 + cp2 with duplicate/reserved filenames -> EQUIVOCATION with disambiguated labels!
  e.gCpFiles.files = [
    makeFile("published checkpoint.json", fixtures.cp2_json),
    makeFile("published checkpoint.json", fixtures.fork2_json),
  ];
  await e.gCpFiles.dispatch("change");
  e.gProofFiles.files = [];
  await e.gProofFiles.dispatch("change");
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("EQUIVOCATION DETECTED at size 2"), `equiv DOM: ${e.gStatus.textContent}`);
  assert(e.gDetails.textContent.includes("published checkpoint.json (#2)") && e.gDetails.textContent.includes("published checkpoint.json (#3)"), `disambiguated labels: ${e.gDetails.textContent}`);

  // Upload cp2 + unpinned valid proof from forked ledger -> PROOF CONFLICT!
  e.gCpFiles.files = [makeFile("cp2.json", fixtures.cp2_json)];
  await e.gCpFiles.dispatch("change");
  e.gProofFiles.files = [makeFile("fork-proof.json", JSON.stringify(fixtures.p_fork_2_3))];
  await e.gProofFiles.dispatch("change");
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("PROOF CONFLICT at size 2"), `proof conflict DOM: ${e.gStatus.textContent}`);
  assert.equal(e.gStatus.className, "note worse");

  // Oversized checkpoint upload (>4 KiB) invalidates previous uploads and blocks run until Clear.
  e.gCpFiles.files = [makeFile("huge.json", "{}", 5000)];
  await e.gCpFiles.dispatch("change");
  assert(e.gStatus.textContent.includes("exceeds 4096 byte limit"), `oversized cp: ${e.gStatus.textContent}`);
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("failed to load"), `blocked after oversized cp: ${e.gStatus.textContent}`);

  // Duplicate JSON key in checkpoint fails closed.
  const dupCp = `{"schema":"merci.ledger.checkpoint.v1","size":2,"size":2,"root":"${fixtures.cp3.root}"}`;
  e.gCpFiles.files = [makeFile("dup.json", dupCp)];
  await e.gCpFiles.dispatch("change");
  assert(e.gStatus.textContent.includes("duplicate JSON key"), `dup key cp: ${e.gStatus.textContent}`);

  // Oversized proof upload (>64 KiB), nested-object malformed proof batch, and too many proofs (>128) fail closed.
  e.gProofFiles.files = [makeFile("huge-proof.json", "{}", 70000)];
  await e.gProofFiles.dispatch("change");
  assert(e.gStatus.textContent.includes("exceeds 65536 byte limit"), `oversized proof: ${e.gStatus.textContent}`);
  const nestedMalformedProof = `{"schema":"merci.ledger.consistency_proof.v1","from":${JSON.stringify(fixtures.p1_2.from)},"to":${JSON.stringify(fixtures.p1_2.to)},"proof":[${Array.from({ length: 21000 }, () => "{}").join(",")}]}`;
  e.gProofFiles.files = Array.from({ length: 16 }, (_, i) => makeFile(`bad-${i}.json`, nestedMalformedProof));
  await e.gProofFiles.dispatch("change");
  assert(e.gStatus.textContent.includes("node budget exceeded"), `nested malformed proof upload must fail on node budget: ${e.gStatus.textContent}`);
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("failed to load"), `blocked after malformed proof upload: ${e.gStatus.textContent}`);
  e.gProofFiles.files = Array.from({ length: 129 }, (_, i) => makeFile(`p${i}.json`, "{}"));
  await e.gProofFiles.dispatch("change");
  assert(e.gStatus.textContent.includes("at most 128 allowed"), `too many proofs: ${e.gStatus.textContent}`);

  // Clear restores clean consistent site audit.
  await e.gClear.dispatch("click");
  assert.equal(e.gClear.hidden, true);
  await e.gBtn.dispatch("click");
  assert(e.gStatus.textContent.includes("Gossip CONSISTENT: 2 checkpoints, 1 proof verified"), `restored: ${e.gStatus.textContent}`);
}

// 4. Tampered checkpoint.json SHA-256 and tampered consistency.proof.json SHA-256 fail closed.
{
  const badCp = await setupGossipDom(siteStandalone, {
    cpBytes: Buffer.from(fixtures.fork3_json, "utf8"),
    keepOrigCpSha: true,
  });
  await badCp.gBtn.dispatch("click");
  assert(badCp.gStatus.textContent.includes("checkpoint.json SHA-256 digest does not match"), `tampered cp sha: ${badCp.gStatus.textContent}`);

  const badCon = await setupGossipDom(siteConsistent, {
    conBytes: Buffer.from(JSON.stringify(fixtures.p_fork_2_3), "utf8"),
    keepOrigConSha: true,
  });
  await badCon.gBtn.dispatch("click");
  assert(badCon.gStatus.textContent.includes("consistency.proof.json SHA-256 digest does not match"), `tampered con sha: ${badCon.gStatus.textContent}`);
}

// 5. Streaming overflow cancels reader on oversized consistency.proof.json (>64 KiB, no Content-Length),
//    and editing Pin root aborts obsolete in-flight gossip fetch via AbortController.
{
  const cpBytesOrig = fs.readFileSync(path.join(siteConsistent, "checkpoint.json"));
  let readerCancelled = false;
  let chunks = 0;
  const overflowEnv = await setupGossipDom(siteConsistent, {
    fetch: async (url) => {
      if (url === "checkpoint.json") {
        return { ok: true, status: 200, arrayBuffer: async () => cpBytesOrig.buffer.slice(cpBytesOrig.byteOffset, cpBytesOrig.byteOffset + cpBytesOrig.byteLength) };
      }
      if (url === "consistency.proof.json") {
        return {
          ok: true,
          status: 200,
          headers: { get() { return null; } },
          body: {
            getReader() {
              return {
                async read() {
                  chunks += 1;
                  return { done: false, value: new Uint8Array(32 * 1024) };
                },
                async cancel() { readerCancelled = true; },
                releaseLock() {},
              };
            },
          },
        };
      }
      throw new Error(`unexpected fetch ${url}`);
    },
  });
  await overflowEnv.gBtn.dispatch("click");
  assert.equal(readerCancelled, true, "oversized streamed consistency.proof.json must cancel reader");
  assert.equal(chunks, 3, `expected stop on 3rd 32KiB chunk (>64KiB), got ${chunks}`);
  assert(overflowEnv.gStatus.textContent.includes("exceeds 65536 byte limit"), `stream overflow: ${overflowEnv.gStatus.textContent}`);

  let observedSignal = null;
  const abortEnv = await setupGossipDom(siteStandalone, {
    fetch: async (_url, init) => {
      observedSignal = init.signal;
      return await new Promise((_resolve, reject) => {
        init.signal.addEventListener("abort", () => reject(new Error("aborted")));
      });
    },
  });
  const inflight = abortEnv.gBtn.dispatch("click");
  assert(observedSignal && observedSignal.aborted === false, "in-flight gossip fetch must receive active AbortSignal");
  abortEnv.pin.value = fixtures.cp3.root;
  await abortEnv.pin.dispatch("input");
  assert.equal(observedSignal.aborted, true, "editing Pin root must abort obsolete in-flight gossip fetch");
  await inflight;
}

console.log("ok: gossip auditor verified across Rust and WebCrypto");
"#,
    )
    .unwrap();

    let node_out = Command::new("node")
        .args([
            driver.to_str().unwrap(),
            site_standalone.to_str().unwrap(),
            site_consistent.to_str().unwrap(),
            site_genesis.to_str().unwrap(),
            site_equal.to_str().unwrap(),
            fixture_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "Node gossip WebCrypto test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&node_out.stdout)
            .contains("ok: gossip auditor verified across Rust and WebCrypto")
    );
}
