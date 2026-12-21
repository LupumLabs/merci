//! End-to-end CLI tests chaining `merci verify run --receipt` into `merci ledger`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use merci::capture::toolchain::ScratchDir;
use serde_json::Value;

const BIN: &str = env!("CARGO_BIN_EXE_merci");
const SUITE: &str = "[suite.default]\nrustc_tests=[{source='run.rs'}]\n";
const TEST_V1: &str = "//! v1.\n#[test]\nfn works() {}\n";
const TEST_V2: &str = "//! v2.\n#[test]\nfn works() {}\n#[test]\nfn also_works() {}\n";

struct RepoFixture {
    home: ScratchDir,
    root: PathBuf,
}

impl RepoFixture {
    fn new() -> Self {
        let home = ScratchDir::create("merci-ledger-e2e", false).unwrap();
        let root = home.path().join("repo");
        let this = Self { home, root };
        fs::create_dir_all(this.root.join("proofs")).unwrap();
        this.git(&["init", "-q"]);
        fs::write(this.root.join("proofs/verify.toml"), SUITE).unwrap();
        fs::write(this.root.join("run.rs"), TEST_V1).unwrap();
        this.git(&["add", "."]);
        this.git(&["commit", "-qm", "base"]);
        this
    }

    fn git(&self, args: &[&str]) -> String {
        let out = Command::new("git")
            .current_dir(&self.root)
            .env_clear()
            .env("PATH", std::env::var_os("PATH").unwrap())
            .env("HOME", self.home.path())
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .args([
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=test@example.org",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    }

    fn emit_receipt(&self, run_id: &str, dest: &Path, extra: &[&str]) -> Output {
        Command::new(BIN)
            .current_dir(self.home.path())
            .args(["verify", "run", "--repo-root"])
            .arg(&self.root)
            .args(["--run-id", run_id, "--receipt"])
            .arg(dest)
            .args(extra)
            .output()
            .unwrap()
    }

    fn merci(&self, args: &[&str]) -> Output {
        Command::new(BIN)
            .current_dir(self.home.path())
            .args(args)
            .output()
            .unwrap()
    }
}

fn json_stdout(out: &Output) -> Value {
    assert!(
        out.status.success(),
        "command failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

#[cfg(unix)]
#[test]
fn verify_receipt_chains_into_ledger_and_verifies_offline_proofs() {
    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let r0 = fixture.home.path().join("r0.json");
    let r1 = fixture.home.path().join("r1.json");
    let r2 = fixture.home.path().join("r2.json");
    let run0 = "1".repeat(64);
    let run1 = "2".repeat(64);
    let run2 = "3".repeat(64);

    // Emit three real merci.verify.receipt.v1 files: two passed, one incomplete.
    assert!(fixture.emit_receipt(&run0, &r0, &[]).status.success());

    fs::write(fixture.root.join("run.rs"), TEST_V2).unwrap();
    fixture.git(&["add", "run.rs"]);
    assert!(fixture.emit_receipt(&run1, &r1, &[]).status.success());

    assert!(
        fixture
            .emit_receipt(&run2, &r2, &["--skip-lean"])
            .status
            .success()
    );

    let ledger_str = ledger.to_str().unwrap();
    let r0_str = r0.to_str().unwrap();
    let r1_str = r1.to_str().unwrap();
    let r2_str = r2.to_str().unwrap();

    // Initialize ledger.
    let init = json_stdout(&fixture.merci(&["ledger", "init", ledger_str, "--json"]));
    assert_eq!(init["size"], 0);
    assert_eq!(init["root"].as_str().unwrap().len(), 64);

    // Append receipt 0, reject duplicate run_id, then append receipts 1 and 2.
    let a0 = json_stdout(&fixture.merci(&["ledger", "append", ledger_str, r0_str, "--json"]));
    assert_eq!(a0["index"], 0);
    assert_eq!(a0["run_id"], run0);
    assert_eq!(a0["head"]["size"], 1);
    assert!(a0.get("consistency_proof").is_none());

    let dup = fixture.merci(&["ledger", "append", ledger_str, r0_str]);
    assert!(!dup.status.success());
    assert!(
        String::from_utf8_lossy(&dup.stderr).contains("duplicate receipt run_id"),
        "{}",
        String::from_utf8_lossy(&dup.stderr)
    );

    let a1 = json_stdout(&fixture.merci(&["ledger", "append", ledger_str, r1_str, "--json"]));
    assert_eq!(a1["index"], 1);
    assert_eq!(a1["head"]["size"], 2);
    assert!(a1["consistency_proof"].is_array());

    let a2 = json_stdout(&fixture.merci(&["ledger", "append", ledger_str, r2_str, "--json"]));
    assert_eq!(a2["index"], 2);
    assert_eq!(a2["head"]["size"], 3);

    let h1_root = a0["head"]["root"].as_str().unwrap();
    let h2_root = a1["head"]["root"].as_str().unwrap();
    let h3_root = a2["head"]["root"].as_str().unwrap();

    // Verify full ledger integrity + append-only consistency from size 1.
    let verified = json_stdout(&fixture.merci(&[
        "ledger",
        "verify",
        ledger_str,
        "--previous-size",
        "1",
        "--previous-root",
        h1_root,
        "--json",
    ]));
    assert_eq!(verified["entries"], 3);
    assert_eq!(verified["head"]["size"], 3);
    assert_eq!(verified["head"]["root"], h3_root);
    assert_eq!(verified["consistency_verified"], true);

    // Emit inclusion proof for index 0 and verify offline against pinned head.
    let inc_out = fixture.merci(&["ledger", "prove", ledger_str, "--index", "0", "--json"]);
    assert!(inc_out.status.success());
    let inc_path = fixture.home.path().join("inc0.json");
    fs::write(&inc_path, &inc_out.stdout).unwrap();
    let inc_str = inc_path.to_str().unwrap();

    let vp = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-proof",
        "--entry",
        r0_str,
        "--proof",
        inc_str,
        "--head-size",
        "3",
        "--head-root",
        h3_root,
        "--json",
    ]));
    assert_eq!(vp["index"], 0);
    assert_eq!(vp["run_id"], run0);
    assert_eq!(vp["head"]["root"], h3_root);

    // Wrong receipt or wrong pinned head fails offline verification.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-proof",
                "--entry",
                r1_str,
                "--proof",
                inc_str,
                "--head-size",
                "3",
                "--head-root",
                h3_root,
            ])
            .status
            .success()
    );
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-proof",
                "--entry",
                r0_str,
                "--proof",
                inc_str,
                "--head-size",
                "2",
                "--head-root",
                h2_root,
            ])
            .status
            .success()
    );

    // Emit consistency proof (default compact JSON) and verify offline against pinned heads.
    let cons_out = fixture.merci(&["ledger", "consistency", ledger_str, "--from-size", "1"]);
    assert!(cons_out.status.success());
    let cons_path = fixture.home.path().join("cons13.json");
    fs::write(&cons_path, &cons_out.stdout).unwrap();
    let cons_str = cons_path.to_str().unwrap();

    let vc = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-consistency",
        "--proof",
        cons_str,
        "--from-size",
        "1",
        "--from-root",
        h1_root,
        "--to-size",
        "3",
        "--to-root",
        h3_root,
        "--json",
    ]));
    assert_eq!(vc["ok"], true);
    assert_eq!(vc["from"]["size"], 1);
    assert_eq!(vc["to"]["size"], 3);
    assert_eq!(vc["from_checkpoint_pinned"], true);
    assert_eq!(vc["to_checkpoint_pinned"], true);

    // Unpinned verify-proof explicitly reports checkpoint_pinned = false.
    let unpinned_vp = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-proof",
        "--entry",
        r0_str,
        "--proof",
        inc_str,
        "--json",
    ]));
    assert_eq!(unpinned_vp["checkpoint_pinned"], false);

    // Mismatched pinned from-root fails offline consistency verification.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-consistency",
                "--proof",
                cons_str,
                "--from-size",
                "1",
                "--from-root",
                h2_root,
                "--to-size",
                "3",
                "--to-root",
                h3_root,
            ])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn ledger_cli_rejects_tampering_rollback_equivocation_and_bad_flags() {
    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let forged = fixture.home.path().join("forged");
    let r0 = fixture.home.path().join("r0.json");
    let r1 = fixture.home.path().join("r1.json");
    let r_alt = fixture.home.path().join("r_alt.json");

    assert!(
        fixture
            .emit_receipt(&"a".repeat(64), &r0, &[])
            .status
            .success()
    );
    assert!(
        fixture
            .emit_receipt(&"b".repeat(64), &r1, &[])
            .status
            .success()
    );
    assert!(
        fixture
            .emit_receipt(&"c".repeat(64), &r_alt, &[])
            .status
            .success()
    );

    let ledger_str = ledger.to_str().unwrap();
    let forged_str = forged.to_str().unwrap();
    let r0_str = r0.to_str().unwrap();
    let r1_str = r1.to_str().unwrap();
    let r_alt_str = r_alt.to_str().unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );
    let a0 = json_stdout(&fixture.merci(&["ledger", "append", ledger_str, r0_str, "--json"]));
    let a1 = json_stdout(&fixture.merci(&["ledger", "append", ledger_str, r1_str, "--json"]));
    let h1_root = a0["head"]["root"].as_str().unwrap();
    let h2_root = a1["head"]["root"].as_str().unwrap();

    // Unpaired checkpoint flag fails.
    assert!(
        !fixture
            .merci(&["ledger", "verify", ledger_str, "--previous-size", "1"])
            .status
            .success()
    );

    // Rollback (previous size > current size) fails.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify",
                ledger_str,
                "--previous-size",
                "3",
                "--previous-root",
                h2_root,
            ])
            .status
            .success()
    );

    // Rewritten history in a separate ledger fails consistency against pinned h1_root.
    assert!(
        fixture
            .merci(&["ledger", "init", forged_str])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "append", forged_str, r_alt_str])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "append", forged_str, r1_str])
            .status
            .success()
    );
    let equiv = fixture.merci(&[
        "ledger",
        "verify",
        forged_str,
        "--previous-size",
        "1",
        "--previous-root",
        h1_root,
    ]);
    assert!(!equiv.status.success());

    // Direct byte tampering of the active entries generation file fails verification.
    let entries_path = ledger.join("entries.2.jsonl");
    let raw = fs::read_to_string(&entries_path).unwrap();
    fs::write(&entries_path, raw.replacen("default", "tamperd", 1)).unwrap();
    assert!(
        !fixture
            .merci(&["ledger", "verify", ledger_str])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn verify_run_ledger_checkpoint_ratchet_log_and_show_workflow() {
    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let ledger_str = ledger.to_str().unwrap();
    let cp1 = fixture.home.path().join("cp1.json");
    let cp = fixture.home.path().join("cp.json");
    let cp1_str = cp1.to_str().unwrap();
    let cp_str = cp.to_str().unwrap();

    let run0 = "1".repeat(64);
    let run1 = "2".repeat(64);
    let run2 = "3".repeat(64);
    let r0 = fixture.home.path().join("r0.json");
    let r_dup = fixture.home.path().join("r_dup.json");
    let r1 = fixture.home.path().join("r1.json");
    let r2 = fixture.home.path().join("r2.json");

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );

    // 1. Direct `verify run --receipt ... --run-id ... --ledger ... --json`
    // publishes receipt and appends to ledger in one invocation.
    let v0 = json_stdout(&fixture.emit_receipt(&run0, &r0, &["--ledger", ledger_str, "--json"]));
    assert_eq!(v0["ledger"]["index"], 0);
    assert_eq!(v0["ledger"]["run_id"], run0);
    assert_eq!(v0["ledger"]["head"]["size"], 1);
    assert!(r0.is_file());

    // Write initial checkpoints at size 1.
    let c1_saved = json_stdout(&fixture.merci(&[
        "ledger",
        "checkpoint",
        ledger_str,
        "--out",
        cp1_str,
        "--json",
    ]));
    assert_eq!(c1_saved["head"]["size"], 1);
    assert_eq!(c1_saved["ratcheted"], false);
    let c1 = json_stdout(&fixture.merci(&[
        "ledger",
        "checkpoint",
        ledger_str,
        "--out",
        cp_str,
        "--json",
    ]));
    assert_eq!(c1["head"]["size"], 1);

    // 2. Duplicate run_id fails fast in preflight before writing receipt file.
    let dup = fixture.emit_receipt(&run0, &r_dup, &["--ledger", ledger_str]);
    assert!(!dup.status.success());
    assert!(
        String::from_utf8_lossy(&dup.stderr).contains("duplicate receipt run_id"),
        "{}",
        String::from_utf8_lossy(&dup.stderr)
    );
    assert!(
        !r_dup.exists(),
        "preflight should fail before writing receipt"
    );

    // 3. Failed suite check still publishes the failed receipt AND commits it to --ledger,
    // while preserving non-zero exit status.
    fs::write(
        fixture.root.join("run.rs"),
        "//! Fail.\n#[test]\nfn fails() { panic!(\"boom\"); }\n",
    )
    .unwrap();
    fixture.git(&["add", "run.rs"]);
    let failed_run = fixture.emit_receipt(&run1, &r1, &["--ledger", ledger_str]);
    assert!(!failed_run.status.success());
    assert!(r1.is_file());

    // 4. Restore passing test and run with --skip-lean to record an incomplete entry.
    fs::write(fixture.root.join("run.rs"), TEST_V2).unwrap();
    fixture.git(&["add", "run.rs"]);
    let v2 = json_stdout(&fixture.emit_receipt(
        &run2,
        &r2,
        &["--skip-lean", "--ledger", ledger_str, "--json"],
    ));
    assert_eq!(v2["ledger"]["index"], 2);
    assert_eq!(v2["ledger"]["head"]["size"], 3);

    // 5. Verify ledger against pinned checkpoint at size 1, then ratchet checkpoint to size 3.
    let verified = json_stdout(&fixture.merci(&[
        "ledger",
        "verify",
        ledger_str,
        "--checkpoint",
        cp_str,
        "--json",
    ]));
    assert_eq!(verified["entries"], 3);
    assert_eq!(verified["consistency_verified"], true);

    let ratcheted = json_stdout(&fixture.merci(&[
        "ledger",
        "checkpoint",
        ledger_str,
        "--out",
        cp_str,
        "--json",
    ]));
    assert_eq!(ratcheted["ratcheted"], true);
    assert_eq!(ratcheted["previous"]["size"], 1);
    assert_eq!(ratcheted["head"]["size"], 3);

    // 6. Query with `ledger log` (disposition filter + limit).
    let log_failed =
        json_stdout(&fixture.merci(&["ledger", "log", ledger_str, "--result", "failed", "--json"]));
    assert_eq!(log_failed["total_entries"], 3);
    assert_eq!(log_failed["entries"].as_array().unwrap().len(), 1);
    assert_eq!(log_failed["entries"][0]["index"], 1);
    assert_eq!(log_failed["entries"][0]["run_id"], run1);

    let log_latest =
        json_stdout(&fixture.merci(&["ledger", "log", ledger_str, "--limit", "2", "--json"]));
    let latest_indices: Vec<u64> = log_latest["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| e["index"].as_u64().unwrap())
        .collect();
    assert_eq!(latest_indices, vec![1, 2]);

    // 7. Export exact canonical receipt via `ledger show --run-id ... --raw`, prove inclusion,
    // verify exact byte equality (no trailing newline) and leaf hash, then verify offline
    // directly against the ratcheted checkpoint file.
    let raw_out = fixture.merci(&["ledger", "show", ledger_str, "--run-id", &run0, "--raw"]);
    assert!(raw_out.status.success());
    assert!(
        !raw_out.stdout.ends_with(b"\n"),
        "ledger show --raw must emit exact canonical JSON without a trailing newline"
    );
    let entries_file = fs::read(ledger.join("entries.3.jsonl")).unwrap();
    let first_line = entries_file.split(|&b| b == b'\n').next().unwrap();
    assert_eq!(raw_out.stdout.as_slice(), first_line);
    assert_eq!(
        format!("{:x}", titania::tree::leaf_hash(&raw_out.stdout).digest()),
        v0["ledger"]["leaf_hash"].as_str().unwrap()
    );
    let extracted = fixture.home.path().join("extracted0.json");
    fs::write(&extracted, &raw_out.stdout).unwrap();
    let inc_out = fixture.merci(&["ledger", "prove", ledger_str, "--index", "0"]);
    assert!(inc_out.status.success());
    let inc_path = fixture.home.path().join("inc0.json");
    fs::write(&inc_path, &inc_out.stdout).unwrap();

    let vp = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-proof",
        "--entry",
        extracted.to_str().unwrap(),
        "--proof",
        inc_path.to_str().unwrap(),
        "--checkpoint",
        cp_str,
        "--json",
    ]));
    assert_eq!(vp["index"], 0);
    assert_eq!(vp["run_id"], run0);
    assert_eq!(vp["checkpoint_pinned"], true);

    // 8. Prove consistency from size 1 -> 3 and verify offline using --from-checkpoint + --to-checkpoint.
    let cons_out = fixture.merci(&["ledger", "consistency", ledger_str, "--from-size", "1"]);
    assert!(cons_out.status.success());
    let cons_path = fixture.home.path().join("cons13.json");
    fs::write(&cons_path, &cons_out.stdout).unwrap();

    let vc = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-consistency",
        "--proof",
        cons_path.to_str().unwrap(),
        "--from-checkpoint",
        cp1_str,
        "--to-checkpoint",
        cp_str,
        "--json",
    ]));
    assert_eq!(vc["ok"], true);
    assert_eq!(vc["from_checkpoint_pinned"], true);
    assert_eq!(vc["to_checkpoint_pinned"], true);

    // 9. `--ledger` without `--receipt` is refused.
    assert!(
        !fixture
            .merci(&[
                "verify",
                "run",
                "--repo-root",
                fixture.root.to_str().unwrap(),
                "--ledger",
                ledger_str
            ])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn verify_run_reports_partial_success_when_ledger_is_replaced_during_failed_check() {
    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let backup = fixture.home.path().join("ledger-backup");
    let decoy = fixture.home.path().join("ledger-decoy");
    let ledger_str = ledger.to_str().unwrap();
    let decoy_str = decoy.to_str().unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "init", decoy_str])
            .status
            .success()
    );

    // Stage a test that swaps the ledger directory with `decoy` mid-verification
    // and then fails. Receipt publication succeeds while ledger append must fail
    // with an explicit partial-success diagnostic.
    let swap_test = format!(
        "//! Swap ledger mid-run.\n#[test]\nfn swap_and_fail() {{\n    std::fs::rename({:?}, {:?}).unwrap();\n    std::fs::rename({:?}, {:?}).unwrap();\n    panic!(\"intentional-check-failure\");\n}}\n",
        ledger, backup, decoy, ledger
    );
    fs::write(fixture.root.join("run.rs"), swap_test).unwrap();
    fixture.git(&["add", "run.rs"]);

    let receipt_path = fixture.home.path().join("partial.json");
    let out = fixture.emit_receipt(&"9".repeat(64), &receipt_path, &["--ledger", ledger_str]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("verification receipt published, but ledger append failed"),
        "expected explicit partial-success diagnostic, got: {stderr}"
    );
    assert!(
        !stderr.contains("could not publish verification receipt"),
        "must not claim receipt publication failed when receipt exists: {stderr}"
    );
    assert!(
        receipt_path.is_file(),
        "published receipt must remain on disk"
    );
    let rec: Value = serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
    assert_eq!(rec["result"], "failed");
    // Replacement decoy ledger must remain untouched (0 entries).
    let decoy_state = json_stdout(&fixture.merci(&["ledger", "verify", ledger_str, "--json"]));
    assert_eq!(decoy_state["entries"], 0);
}

#[cfg(unix)]
#[test]
fn ledger_sync_and_diff_cli_workflow() {
    let fixture = RepoFixture::new();
    let src = fixture.home.path().join("src-ledger");
    let dst = fixture.home.path().join("dst-ledger");
    let forked = fixture.home.path().join("forked-ledger");
    let src_str = src.to_str().unwrap();
    let dst_str = dst.to_str().unwrap();
    let forked_str = forked.to_str().unwrap();

    for dir in [src_str, dst_str, forked_str] {
        assert!(fixture.merci(&["ledger", "init", dir]).status.success());
    }

    let r0 = fixture.home.path().join("s0.json");
    let r1 = fixture.home.path().join("s1.json");
    let r2 = fixture.home.path().join("s2.json");
    let r_alt = fixture.home.path().join("s_alt.json");
    assert!(
        fixture
            .emit_receipt(&"1".repeat(64), &r0, &["--ledger", src_str])
            .status
            .success()
    );
    assert!(
        fixture
            .emit_receipt(&"2".repeat(64), &r1, &["--ledger", src_str])
            .status
            .success()
    );

    // Diff shows src extends empty dst by 2 entries; sync copies them atomically.
    let diff1 = json_stdout(&fixture.merci(&["ledger", "diff", dst_str, src_str, "--json"]));
    assert_eq!(diff1["relation"], "target_extends_base");
    assert_eq!(diff1["ahead_entries"].as_array().unwrap().len(), 2);

    let sync1 = json_stdout(&fixture.merci(&["ledger", "sync", src_str, dst_str, "--json"]));
    assert_eq!(sync1["entries_copied"], 2);
    assert_eq!(sync1["head"]["size"], 2);

    let eq = json_stdout(&fixture.merci(&["ledger", "diff", dst_str, src_str, "--json"]));
    assert_eq!(eq["relation"], "equal");

    // Append 3rd receipt to src, sync again, and confirm non-empty consistency proof.
    assert!(
        fixture
            .emit_receipt(&"3".repeat(64), &r2, &["--ledger", src_str])
            .status
            .success()
    );
    let sync2 = json_stdout(&fixture.merci(&["ledger", "sync", src_str, dst_str, "--json"]));
    assert_eq!(sync2["entries_copied"], 1);
    assert_eq!(sync2["head"]["size"], 3);
    assert!(sync2["consistency_proof"].is_array());

    // Fork at index 1 is reported by `ledger diff` and refused by `ledger sync`.
    assert!(
        fixture
            .emit_receipt(&"9".repeat(64), &r_alt, &[])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "append", forked_str, r0.to_str().unwrap()])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "append", forked_str, r_alt.to_str().unwrap()])
            .status
            .success()
    );
    let div = json_stdout(&fixture.merci(&["ledger", "diff", dst_str, forked_str, "--json"]));
    assert_eq!(div["relation"], "diverged");
    assert_eq!(div["first_divergent_index"], 1);
    assert!(
        !fixture
            .merci(&["ledger", "sync", forked_str, dst_str])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn cli_ledger_splice_consistency_and_verify_chain_round_trip() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let ledger_str = ledger.to_str().unwrap();
    let cp_dir = fixture.home.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let proof_dir = fixture.home.path().join("proofs");
    fs::create_dir(&proof_dir).unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );

    // Emit 5 verified receipts, capturing checkpoints at sizes 1, 2, 3, 4, 5 and
    // consistency bundles for 1->2, 2->4, 4->5 (pow2 chain) and 1->3, 3->5 (non-pow2 chain).
    let mut cp_paths = Vec::new();
    let save_proof = |from: &str, name: &str| {
        let out = fixture.merci(&["ledger", "consistency", ledger_str, "--from-size", from]);
        assert!(
            out.status.success(),
            "consistency failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let path = proof_dir.join(name);
        fs::write(&path, &out.stdout).unwrap();
        path
    };

    let mut p1_2 = PathBuf::new();
    let mut p1_3 = PathBuf::new();
    let mut p2_4 = PathBuf::new();
    let mut p3_5 = PathBuf::new();
    let mut p4_5 = PathBuf::new();

    for i in 1u8..=5 {
        let r = fixture.home.path().join(format!("r{i}.json"));
        let run_id = format!("{i:02x}").repeat(32);
        assert!(
            fixture
                .emit_receipt(&run_id, &r, &["--ledger", ledger_str])
                .status
                .success()
        );
        let cp = cp_dir.join(format!("cp{i}.json"));
        assert!(
            fixture
                .merci(&[
                    "ledger",
                    "checkpoint",
                    ledger_str,
                    "--out",
                    cp.to_str().unwrap(),
                ])
                .status
                .success()
        );
        cp_paths.push(cp);
        match i {
            2 => p1_2 = save_proof("1", "c1_2.json"),
            3 => p1_3 = save_proof("1", "c1_3.json"),
            4 => p2_4 = save_proof("2", "c2_4.json"),
            5 => {
                p3_5 = save_proof("3", "c3_5.json");
                p4_5 = save_proof("4", "c4_5.json");
            }
            _ => {}
        }
    }

    // 1. `ledger splice-consistency` splices 1->2 and 2->4 into a standalone 1->4 bundle
    //    accepted by `ledger verify-consistency` against pinned cp1 and cp4.
    let splice_out = fixture.merci(&[
        "ledger",
        "splice-consistency",
        "--first",
        p1_2.to_str().unwrap(),
        "--second",
        p2_4.to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--to-checkpoint",
        cp_paths[3].to_str().unwrap(),
        "--json",
    ]);
    assert!(
        splice_out.status.success(),
        "splice-consistency failed: {}",
        String::from_utf8_lossy(&splice_out.stderr)
    );
    let spliced_path = proof_dir.join("spliced_1_4.json");
    fs::write(&spliced_path, &splice_out.stdout).unwrap();
    let ver_spliced = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-consistency",
        "--proof",
        spliced_path.to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--to-checkpoint",
        cp_paths[3].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(ver_spliced["ok"], true);
    assert_eq!(ver_spliced["from"]["size"], 1);
    assert_eq!(ver_spliced["to"]["size"], 4);

    // 2. Non-power-of-two splice (1->3 + 3->5) is refused by `ledger splice-consistency`.
    let bad_splice = fixture.merci(&[
        "ledger",
        "splice-consistency",
        "--first",
        p1_3.to_str().unwrap(),
        "--second",
        p3_5.to_str().unwrap(),
    ]);
    assert!(!bad_splice.status.success());

    // 3. `ledger verify-chain` verifies all-pow2 chain 1->2->4->5 and returns `spliced`.
    let pow2_chain = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-chain",
        "--proof",
        p1_2.to_str().unwrap(),
        "--proof",
        p2_4.to_str().unwrap(),
        "--proof",
        p4_5.to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--to-checkpoint",
        cp_paths[4].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(pow2_chain["ok"], true);
    assert_eq!(pow2_chain["hops"], 3);
    assert_eq!(pow2_chain["intermediate_sizes"], serde_json::json!([2, 4]));
    assert_eq!(pow2_chain["from_checkpoint_pinned"], true);
    assert_eq!(pow2_chain["to_checkpoint_pinned"], true);
    assert!(pow2_chain["spliced"].is_object());
    assert_eq!(pow2_chain["spliced"]["from"]["size"], 1);
    assert_eq!(pow2_chain["spliced"]["to"]["size"], 5);

    // 4. `ledger verify-chain` verifies non-pow2 chain 1->3->5 transitively without `spliced`.
    let non_pow2_chain = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-chain",
        "--proof",
        p1_3.to_str().unwrap(),
        "--proof",
        p3_5.to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--to-checkpoint",
        cp_paths[4].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(non_pow2_chain["ok"], true);
    assert_eq!(non_pow2_chain["hops"], 2);
    assert_eq!(non_pow2_chain["intermediate_sizes"], serde_json::json!([3]));
    assert!(non_pow2_chain.get("spliced").is_none());

    // 5. Discontinuous chain (1->2 then 4->5) and symlinked proof inputs are refused.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-chain",
                "--proof",
                p1_2.to_str().unwrap(),
                "--proof",
                p4_5.to_str().unwrap(),
            ])
            .status
            .success()
    );
    let sym = proof_dir.join("sym.json");
    std::os::unix::fs::symlink(&p1_2, &sym).unwrap();
    assert!(
        !fixture
            .merci(&["ledger", "verify-chain", "--proof", sym.to_str().unwrap(),])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn cli_ledger_export_and_verify_bundle_round_trip() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let ledger_str = ledger.to_str().unwrap();
    let cp_dir = fixture.home.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let out_dir = fixture.home.path().join("bundles");
    fs::create_dir(&out_dir).unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );

    let mut cp_paths = Vec::new();
    let mut run_ids = Vec::new();
    for i in 1u8..=3 {
        let run_id = format!("{i:02x}").repeat(32);
        let r = fixture.home.path().join(format!("r{i}.json"));
        assert!(
            fixture
                .emit_receipt(&run_id, &r, &["--ledger", ledger_str])
                .status
                .success()
        );
        let cp = cp_dir.join(format!("cp{i}.json"));
        assert!(
            fixture
                .merci(&[
                    "ledger",
                    "checkpoint",
                    ledger_str,
                    "--out",
                    cp.to_str().unwrap(),
                ])
                .status
                .success()
        );
        cp_paths.push(cp);
        run_ids.push(run_id);
    }

    // 1. Export bundle for entry #1 (by --run-id) pinned against earlier cp1.
    let exp = fixture.merci(&[
        "ledger",
        "export-bundle",
        ledger_str,
        "--run-id",
        &run_ids[1],
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--json",
    ]);
    assert!(
        exp.status.success(),
        "export-bundle failed: {}",
        String::from_utf8_lossy(&exp.stderr)
    );
    let bundle_path = out_dir.join("audit1.json");
    fs::write(&bundle_path, &exp.stdout).unwrap();

    // 2. Verify offline with both --checkpoint (cp3) and --from-checkpoint (cp1).
    let ver = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-bundle",
        "--bundle",
        bundle_path.to_str().unwrap(),
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(ver["ok"], true);
    assert_eq!(ver["index"], 1);
    assert_eq!(ver["run_id"], run_ids[1]);
    assert_eq!(ver["consistency_verified"], true);
    assert_eq!(ver["head_checkpoint_pinned"], true);
    assert_eq!(ver["from_checkpoint_pinned"], true);
    assert_eq!(ver["head"]["size"], 3);
    assert_eq!(ver["earlier_head"]["size"], 1);

    // 3. Export without --from-* omits consistency; verify-bundle succeeds with --checkpoint cp3
    //    alone, and fails when --from-checkpoint cp1 is demanded without consistency proof.
    let exp_no_con = fixture.merci(&["ledger", "export-bundle", ledger_str, "--index", "1"]);
    assert!(exp_no_con.status.success());
    let no_con_path = out_dir.join("audit1_no_con.json");
    fs::write(&no_con_path, &exp_no_con.stdout).unwrap();
    let ver_no_con = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-bundle",
        "--bundle",
        no_con_path.to_str().unwrap(),
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(ver_no_con["ok"], true);
    assert_eq!(ver_no_con["consistency_verified"], false);
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-bundle",
                "--bundle",
                no_con_path.to_str().unwrap(),
                "--checkpoint",
                cp_paths[2].to_str().unwrap(),
                "--from-checkpoint",
                cp_paths[0].to_str().unwrap(),
            ])
            .status
            .success()
    );

    // 4. Tampered receipt inside bundle and symlinked --bundle input are rejected.
    let mut tampered: serde_json::Value = serde_json::from_slice(&exp.stdout).unwrap();
    tampered["receipt"]["host_os"] = serde_json::Value::String("forged".into());
    let tampered_path = out_dir.join("tampered.json");
    fs::write(&tampered_path, serde_json::to_vec(&tampered).unwrap()).unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-bundle",
                "--bundle",
                tampered_path.to_str().unwrap(),
            ])
            .status
            .success()
    );
    let sym = out_dir.join("sym.json");
    std::os::unix::fs::symlink(&bundle_path, &sym).unwrap();
    assert!(
        !fixture
            .merci(&["ledger", "verify-bundle", "--bundle", sym.to_str().unwrap(),])
            .status
            .success()
    );

    // 5. Large receipt (14,000 steps: pretty-printed bundle would exceed MAX_AUDIT_BUNDLE_BYTES)
    //    still round-trips cleanly through `export-bundle --json` -> `verify-bundle --json`.
    let big_steps: Vec<serde_json::Value> = (0..14_000)
        .map(|_| serde_json::json!({ "suite": "s", "check": "c", "outcome": "executed" }))
        .collect();
    let big_run_id = "ab".repeat(32);
    let big_receipt = serde_json::json!({
        "schema": merci::ledger::RECEIPT_SCHEMA,
        "run_id": big_run_id,
        "base_head": "11".repeat(20),
        "candidate_tree": "22".repeat(20),
        "producer_sha256": "33".repeat(32),
        "host_os": "macos",
        "host_arch": "aarch64",
        "manifest_sha256": "44".repeat(32),
        "capture_manifest_sha256": "unused",
        "skip_lean": false,
        "skip_cache_get": false,
        "result": "passed",
        "steps": big_steps,
    });
    let big_receipt_path = fixture.home.path().join("big_receipt.json");
    fs::write(&big_receipt_path, serde_json::to_vec(&big_receipt).unwrap()).unwrap();
    let append_big = fixture.merci(&[
        "ledger",
        "append",
        ledger_str,
        big_receipt_path.to_str().unwrap(),
    ]);
    assert!(
        append_big.status.success(),
        "append big receipt failed: {}",
        String::from_utf8_lossy(&append_big.stderr)
    );
    let exp_big = fixture.merci(&[
        "ledger",
        "export-bundle",
        ledger_str,
        "--run-id",
        &big_run_id,
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--json",
    ]);
    assert!(
        exp_big.status.success(),
        "export-bundle --json failed on large receipt: {}",
        String::from_utf8_lossy(&exp_big.stderr)
    );
    assert!(
        exp_big.stdout.len() as u64 <= merci::ledger::MAX_AUDIT_BUNDLE_BYTES,
        "exported bundle size {} exceeded MAX_AUDIT_BUNDLE_BYTES",
        exp_big.stdout.len()
    );
    let big_bundle_path = out_dir.join("big_bundle.json");
    fs::write(&big_bundle_path, &exp_big.stdout).unwrap();
    let ver_big = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-bundle",
        "--bundle",
        big_bundle_path.to_str().unwrap(),
        "--from-checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(ver_big["ok"], true);
    assert_eq!(ver_big["run_id"], big_run_id);
    assert_eq!(ver_big["consistency_verified"], true);
}

#[cfg(unix)]
#[test]
fn cli_ledger_gate_and_verify_bundle_policy_end_to_end() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("ledger");
    let ledger_str = ledger.to_str().unwrap();
    let cp_dir = fixture.home.path().join("checkpoints");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let out_dir = fixture.home.path().join("policy-out");
    fs::create_dir(&out_dir).unwrap();
    fs::set_permissions(&out_dir, fs::Permissions::from_mode(0o700)).unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );

    // Emit 2 real receipts via `merci verify run --receipt --ledger`, capturing checkpoints at size 1 and 2.
    let r1_path = fixture.home.path().join("g1.json");
    let r2_path = fixture.home.path().join("g2.json");
    let run1 = "a1".repeat(32);
    let run2 = "a2".repeat(32);
    assert!(
        fixture
            .emit_receipt(&run1, &r1_path, &["--ledger", ledger_str])
            .status
            .success()
    );
    let cp1 = cp_dir.join("cp1.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                ledger_str,
                "--out",
                cp1.to_str().unwrap()
            ])
            .status
            .success()
    );
    assert!(
        fixture
            .emit_receipt(&run2, &r2_path, &["--ledger", ledger_str])
            .status
            .success()
    );
    let cp2 = cp_dir.join("cp2.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                ledger_str,
                "--out",
                cp2.to_str().unwrap()
            ])
            .status
            .success()
    );

    let r2_doc: Value = serde_json::from_slice(&fs::read(&r2_path).unwrap()).unwrap();
    let tree = r2_doc["candidate_tree"].as_str().unwrap();
    let base = r2_doc["base_head"].as_str().unwrap();
    let manifest = r2_doc["manifest_sha256"].as_str().unwrap();
    let producer = r2_doc["producer_sha256"].as_str().unwrap();
    let host_os = r2_doc["host_os"].as_str().unwrap();
    let host_arch = r2_doc["host_arch"].as_str().unwrap();
    let first_step = &r2_doc["steps"].as_array().unwrap()[0];
    let step_suite = first_step["suite"].as_str().unwrap();
    let step_check = first_step["check"].as_str().unwrap();

    let policy_path = out_dir.join("release-policy.toml");
    let policy_toml = format!(
        r#"
schema = "{schema}"
require_passed = true
require_consistency = true
forbid_duplicate_steps = true
manifest_sha256 = "{manifest}"
allowed_producers = ["{producer}"]

[[allowed_hosts]]
os = "{host_os}"
arch = "{host_arch}"

[[required_steps]]
suite = "{step_suite}"
check = "{step_check}"
"#,
        schema = merci::ledger::POLICY_SCHEMA,
    );
    fs::write(&policy_path, &policy_toml).unwrap();

    // 1. `ledger gate` admits the latest matching entry (#1), verifies consistency against cp1,
    //    and atomically exports a self-contained audit bundle.
    let exported = out_dir.join("release.bundle.json");
    let gate_out = json_stdout(&fixture.merci(&[
        "ledger",
        "gate",
        ledger_str,
        "--policy",
        policy_path.to_str().unwrap(),
        "--checkpoint",
        cp1.to_str().unwrap(),
        "--candidate-tree",
        tree,
        "--base-head",
        base,
        "--export-bundle",
        exported.to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(gate_out["ok"], true);
    assert_eq!(gate_out["admitted"], true);
    assert_eq!(gate_out["consistency_verified"], true);
    assert_eq!(gate_out["matched_entries"], 2);
    assert_eq!(gate_out["selected"]["index"], 1);
    assert_eq!(gate_out["selected"]["run_id"], run2);
    assert_eq!(gate_out["exported_bundle"], exported.to_str().unwrap());

    // 2. Offline `ledger verify-bundle --policy` verifies the exported bundle against cp2 + cp1 + policy.
    let ver_out = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-bundle",
        "--bundle",
        exported.to_str().unwrap(),
        "--checkpoint",
        cp2.to_str().unwrap(),
        "--from-checkpoint",
        cp1.to_str().unwrap(),
        "--policy",
        policy_path.to_str().unwrap(),
        "--candidate-tree",
        tree,
        "--json",
    ]));
    assert_eq!(ver_out["ok"], true);
    assert_eq!(ver_out["policy_admitted"], true);
    assert_eq!(ver_out["consistency_verified"], true);

    // 3. Negative checks:
    //    - Omitting `--checkpoint` fails `require_consistency = true` on `ledger gate`.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap()
            ])
            .status
            .success()
    );
    //    - Re-exporting over existing `exported` refuses to overwrite.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap(),
                "--checkpoint",
                cp1.to_str().unwrap(),
                "--export-bundle",
                exported.to_str().unwrap(),
            ])
            .status
            .success()
    );
    //    - Exporting into a non-private (0755) directory is refused.
    let public_out = fixture.home.path().join("public-policy-out");
    fs::create_dir(&public_out).unwrap();
    fs::set_permissions(&public_out, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap(),
                "--checkpoint",
                cp1.to_str().unwrap(),
                "--export-bundle",
                public_out.join("public.bundle.json").to_str().unwrap(),
            ])
            .status
            .success()
    );
    //    - Exporting inside the ledger directory is refused.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap(),
                "--checkpoint",
                cp1.to_str().unwrap(),
                "--export-bundle",
                ledger.join("nested.bundle.json").to_str().unwrap(),
            ])
            .status
            .success()
    );
    //    - Wrong candidate tree pin fails both `gate` and `verify-bundle --policy`.
    let wrong_tree = "ff".repeat(20);
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap(),
                "--checkpoint",
                cp1.to_str().unwrap(),
                "--candidate-tree",
                &wrong_tree,
            ])
            .status
            .success()
    );
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-bundle",
                "--bundle",
                exported.to_str().unwrap(),
                "--checkpoint",
                cp2.to_str().unwrap(),
                "--from-checkpoint",
                cp1.to_str().unwrap(),
                "--policy",
                policy_path.to_str().unwrap(),
                "--candidate-tree",
                &wrong_tree,
            ])
            .status
            .success()
    );
    //    - `--candidate-tree` on `verify-bundle` without `--policy` is refused.
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-bundle",
                "--bundle",
                exported.to_str().unwrap(),
                "--candidate-tree",
                tree,
            ])
            .status
            .success()
    );
    //    - Policy with an absent required step fails `verify-bundle --policy` with non-zero exit.
    let unmet_policy = out_dir.join("unmet.toml");
    fs::write(
        &unmet_policy,
        format!(
            "schema = \"{}\"\n[[required_steps]]\nsuite = \"nonexistent\"\ncheck = \"missing\"\n",
            merci::ledger::POLICY_SCHEMA
        ),
    )
    .unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-bundle",
                "--bundle",
                exported.to_str().unwrap(),
                "--checkpoint",
                cp2.to_str().unwrap(),
                "--from-checkpoint",
                cp1.to_str().unwrap(),
                "--policy",
                unmet_policy.to_str().unwrap(),
            ])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn cli_ledger_gossip_linearity_gaps_and_equivocation_workflow() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = RepoFixture::new();
    let main_ledger = fixture.home.path().join("gossip-main");
    let fork_ledger = fixture.home.path().join("gossip-fork");
    let main_str = main_ledger.to_str().unwrap();
    let fork_str = fork_ledger.to_str().unwrap();

    let cp_dir = fixture.home.path().join("gossip-cps");
    fs::create_dir(&cp_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let proof_dir = fixture.home.path().join("gossip-proofs");
    fs::create_dir(&proof_dir).unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", main_str])
            .status
            .success()
    );
    assert!(
        fixture
            .merci(&["ledger", "init", fork_str])
            .status
            .success()
    );

    let cp0 = cp_dir.join("cp0.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                main_str,
                "--out",
                cp0.to_str().unwrap()
            ])
            .status
            .success()
    );

    let mut cp_paths = vec![cp0];
    let mut p1_3 = PathBuf::new();
    let mut p3_5 = PathBuf::new();
    for i in 1u8..=5 {
        let r = fixture.home.path().join(format!("gm{i}.json"));
        let run_id = format!("{i:02x}").repeat(32);
        assert!(
            fixture
                .emit_receipt(&run_id, &r, &["--ledger", main_str])
                .status
                .success()
        );
        if matches!(i, 1 | 3 | 5) {
            let cp = cp_dir.join(format!("cp{i}.json"));
            assert!(
                fixture
                    .merci(&[
                        "ledger",
                        "checkpoint",
                        main_str,
                        "--out",
                        cp.to_str().unwrap()
                    ])
                    .status
                    .success()
            );
            cp_paths.push(cp);
        }
        if i == 3 {
            let out = fixture.merci(&["ledger", "consistency", main_str, "--from-size", "1"]);
            assert!(out.status.success());
            p1_3 = proof_dir.join("p1_3.json");
            fs::write(&p1_3, &out.stdout).unwrap();
        }
        if i == 5 {
            let out = fixture.merci(&["ledger", "consistency", main_str, "--from-size", "3"]);
            assert!(out.status.success());
            p3_5 = proof_dir.join("p3_5.json");
            fs::write(&p3_5, &out.stdout).unwrap();
        }
    }

    // Build a conflicting size-3 fork checkpoint.
    for i in 10u8..=12 {
        let r = fixture.home.path().join(format!("gf{i}.json"));
        let run_id = format!("{i:02x}").repeat(32);
        assert!(
            fixture
                .emit_receipt(&run_id, &r, &["--ledger", fork_str])
                .status
                .success()
        );
    }
    let fork_cp3 = cp_dir.join("fork_cp3.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                fork_str,
                "--out",
                fork_cp3.to_str().unwrap()
            ])
            .status
            .success()
    );
    let fork_p1_3_out = fixture.merci(&["ledger", "consistency", fork_str, "--from-size", "1"]);
    assert!(fork_p1_3_out.status.success());
    let fork_p1_3 = proof_dir.join("fork_p1_3.json");
    fs::write(&fork_p1_3, &fork_p1_3_out.stdout).unwrap();

    // 1. Complete gossip across [0, 1, 3, 5] in scrambled order with --require-complete succeeds.
    let ok_gossip = json_stdout(&fixture.merci(&[
        "ledger",
        "gossip",
        "--checkpoint",
        cp_paths[3].to_str().unwrap(),
        "--checkpoint",
        cp_paths[1].to_str().unwrap(),
        "--checkpoint",
        cp_paths[0].to_str().unwrap(),
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--proof",
        p3_5.to_str().unwrap(),
        "--proof",
        p1_3.to_str().unwrap(),
        "--require-complete",
        "--json",
    ]));
    assert_eq!(ok_gossip["verdict"], "consistent");
    assert_eq!(ok_gossip["checkpoints_checked"], 4);
    assert_eq!(ok_gossip["proofs_verified"], 2);
    let tl_sizes: Vec<u64> = ok_gossip["timeline"]
        .as_array()
        .unwrap()
        .iter()
        .map(|h| h["size"].as_u64().unwrap())
        .collect();
    assert_eq!(tl_sizes, vec![0, 1, 3, 5]);

    // 2. Omitting p3_5 reports `incomplete` (exit 0 without --require-complete, exit non-zero with it).
    let inc_out = json_stdout(&fixture.merci(&[
        "ledger",
        "gossip",
        "--checkpoint",
        cp_paths[1].to_str().unwrap(),
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--checkpoint",
        cp_paths[3].to_str().unwrap(),
        "--proof",
        p1_3.to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(inc_out["verdict"], "incomplete");
    assert_eq!(inc_out["gaps"].as_array().unwrap().len(), 1);
    assert_eq!(inc_out["gaps"][0]["from"]["size"], 3);
    assert_eq!(inc_out["gaps"][0]["to"]["size"], 5);

    let req_fail = fixture.merci(&[
        "ledger",
        "gossip",
        "--checkpoint",
        cp_paths[1].to_str().unwrap(),
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--checkpoint",
        cp_paths[3].to_str().unwrap(),
        "--proof",
        p1_3.to_str().unwrap(),
        "--require-complete",
        "--json",
    ]);
    assert!(!req_fail.status.success());

    // 3. Introducing fork_cp3 detects direct equivocation at size 3 and exits non-zero.
    let eq_fail = fixture.merci(&[
        "ledger",
        "gossip",
        "--checkpoint",
        cp_paths[2].to_str().unwrap(),
        "--checkpoint",
        fork_cp3.to_str().unwrap(),
        "--json",
    ]);
    assert!(!eq_fail.status.success());
    let eq_doc: Value = serde_json::from_slice(&eq_fail.stdout).unwrap();
    assert_eq!(eq_doc["verdict"], "equivocation");
    assert_eq!(eq_doc["conflicts"][0]["size"], 3);
    assert_eq!(eq_doc["conflicts"][0]["between_observations"], true);

    // 3b. Supplying an unrelated valid proof from another ledger against a single trusted
    //     checkpoint reports `proof_conflict` (fail-closed, non-zero exit, distinct from
    //     direct multi-observer equivocation).
    let pc_fail = fixture.merci(&[
        "ledger",
        "gossip",
        "--checkpoint",
        cp_paths[1].to_str().unwrap(),
        "--proof",
        fork_p1_3.to_str().unwrap(),
        "--json",
    ]);
    assert!(!pc_fail.status.success());
    let pc_doc: Value = serde_json::from_slice(&pc_fail.stdout).unwrap();
    assert_eq!(pc_doc["verdict"], "proof_conflict");
    assert_eq!(pc_doc["conflicts"][0]["size"], 1);
    assert_eq!(pc_doc["conflicts"][0]["between_observations"], false);
    assert!(
        String::from_utf8_lossy(&pc_fail.stderr).contains("proof-endpoint conflict"),
        "expected proof-endpoint conflict diagnostic, got: {}",
        String::from_utf8_lossy(&pc_fail.stderr)
    );

    // 4. Symlinked checkpoint AND symlinked proof inputs are both refused.
    let sym_cp = proof_dir.join("sym_cp.json");
    std::os::unix::fs::symlink(&cp_paths[1], &sym_cp).unwrap();
    assert!(
        !fixture
            .merci(&["ledger", "gossip", "--checkpoint", sym_cp.to_str().unwrap()])
            .status
            .success()
    );
    let sym_proof = proof_dir.join("sym_proof.json");
    std::os::unix::fs::symlink(&p1_3, &sym_proof).unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gossip",
                "--checkpoint",
                cp_paths[1].to_str().unwrap(),
                "--proof",
                sym_proof.to_str().unwrap(),
            ])
            .status
            .success()
    );
}

#[cfg(unix)]
#[test]
fn cli_ledger_gate_quorum_and_verify_quorum_workflow() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = RepoFixture::new();
    let ledger = fixture.home.path().join("quorum-ledger");
    let ledger_str = ledger.to_str().unwrap();
    let cp_dir = fixture.home.path().join("quorum-cps");
    let out_dir = fixture.home.path().join("quorum-out");
    fs::create_dir(&cp_dir).unwrap();
    fs::create_dir(&out_dir).unwrap();
    fs::set_permissions(&cp_dir, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&out_dir, fs::Permissions::from_mode(0o700)).unwrap();

    assert!(
        fixture
            .merci(&["ledger", "init", ledger_str])
            .status
            .success()
    );

    // Emit two distinct verified receipts for the same candidate_tree/base_head.
    let run1 = "9".repeat(64);
    let run2 = "8".repeat(64);
    let r1_path = fixture.home.path().join("qr1.json");
    let r2_path = fixture.home.path().join("qr2.json");
    assert!(
        fixture
            .emit_receipt(&run1, &r1_path, &["--ledger", ledger_str])
            .status
            .success()
    );
    let cp1 = cp_dir.join("cp1.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                ledger_str,
                "--out",
                cp1.to_str().unwrap()
            ])
            .status
            .success()
    );
    assert!(
        fixture
            .emit_receipt(&run2, &r2_path, &["--ledger", ledger_str])
            .status
            .success()
    );
    let cp2 = cp_dir.join("cp2.json");
    assert!(
        fixture
            .merci(&[
                "ledger",
                "checkpoint",
                ledger_str,
                "--out",
                cp2.to_str().unwrap()
            ])
            .status
            .success()
    );

    let r2_doc: Value = serde_json::from_slice(&fs::read(&r2_path).unwrap()).unwrap();
    let tree = r2_doc["candidate_tree"].as_str().unwrap();
    let base = r2_doc["base_head"].as_str().unwrap();
    let manifest = r2_doc["manifest_sha256"].as_str().unwrap();
    let producer = r2_doc["producer_sha256"].as_str().unwrap();
    let host_os = r2_doc["host_os"].as_str().unwrap();
    let host_arch = r2_doc["host_arch"].as_str().unwrap();
    let first_step = &r2_doc["steps"].as_array().unwrap()[0];
    let step_suite = first_step["suite"].as_str().unwrap();
    let step_check = first_step["check"].as_str().unwrap();

    let policy_path = out_dir.join("quorum-policy.toml");
    let policy_toml = format!(
        r#"
schema = "{schema}"
require_consistency = true
require_distinct_runs = true
require_same_base_head = true
require_same_manifest = true

[[obligations]]
id = "primary-check"
require_passed = true
forbid_duplicate_steps = true
manifest_sha256 = "{manifest}"
allowed_producers = ["{producer}"]
allowed_hosts = [{{ os = "{host_os}", arch = "{host_arch}" }}]
required_steps = [{{ suite = "{step_suite}", check = "{step_check}" }}]

[[obligations]]
id = "independent-witness"
require_passed = true
allowed_producers = ["{producer}"]
required_steps = [{{ suite = "{step_suite}", check = "{step_check}" }}]
"#,
        schema = merci::ledger::QUORUM_POLICY_SCHEMA,
    );
    fs::write(&policy_path, &policy_toml).unwrap();

    // 1. `ledger gate-quorum` finds two distinct runs, verifies consistency against cp1,
    //    and atomically exports a self-contained quorum bundle.
    let exported = out_dir.join("release.quorum.json");
    let gate_out = json_stdout(&fixture.merci(&[
        "ledger",
        "gate-quorum",
        ledger_str,
        "--policy",
        policy_path.to_str().unwrap(),
        "--checkpoint",
        cp1.to_str().unwrap(),
        "--candidate-tree",
        tree,
        "--base-head",
        base,
        "--export-bundle",
        exported.to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(gate_out["ok"], true);
    assert_eq!(gate_out["admitted"], true);
    assert_eq!(gate_out["candidate_tree"], tree);
    assert_eq!(gate_out["consistency_verified"], true);
    assert_eq!(gate_out["exported_bundle"], exported.to_str().unwrap());
    let witnesses = gate_out["witnesses"].as_array().unwrap();
    assert_eq!(witnesses.len(), 2);
    assert_ne!(witnesses[0]["run_id"], witnesses[1]["run_id"]);

    // 2. Offline `ledger verify-quorum` verifies the exported quorum bundle against
    //    pinned cp2 + cp1 + policy.
    let ver_out = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-quorum",
        "--bundle",
        exported.to_str().unwrap(),
        "--checkpoint",
        cp2.to_str().unwrap(),
        "--from-checkpoint",
        cp1.to_str().unwrap(),
        "--policy",
        policy_path.to_str().unwrap(),
        "--candidate-tree",
        tree,
        "--base-head",
        base,
        "--json",
    ]));
    assert_eq!(ver_out["ok"], true);
    assert_eq!(ver_out["policy_admitted"], true);
    assert_eq!(ver_out["consistency_verified"], true);
    assert_eq!(ver_out["head_checkpoint_pinned"], true);
    assert_eq!(ver_out["from_checkpoint_pinned"], true);

    // 3. Cryptographic-only `verify-quorum` without --policy also succeeds.
    let crypto_only = json_stdout(&fixture.merci(&[
        "ledger",
        "verify-quorum",
        "--bundle",
        exported.to_str().unwrap(),
        "--checkpoint",
        cp2.to_str().unwrap(),
        "--from-checkpoint",
        cp1.to_str().unwrap(),
        "--json",
    ]));
    assert_eq!(crypto_only["ok"], true);
    assert!(crypto_only.get("policy_admitted").is_none());

    // 4. Negative checks:
    //    - A 3-obligation distinct-run policy fails on a 2-entry ledger with clear diagnostic.
    let three_ob_path = out_dir.join("three-ob.toml");
    fs::write(
        &three_ob_path,
        format!("{policy_toml}\n[[obligations]]\nid = \"third-witness\"\n"),
    )
    .unwrap();
    let fail_three = fixture.merci(&[
        "ledger",
        "gate-quorum",
        ledger_str,
        "--policy",
        three_ob_path.to_str().unwrap(),
        "--checkpoint",
        cp1.to_str().unwrap(),
    ]);
    assert!(!fail_three.status.success());
    assert!(
        String::from_utf8_lossy(&fail_three.stderr).contains("distinct runs"),
        "expected distinct-run diagnostic, got: {}",
        String::from_utf8_lossy(&fail_three.stderr)
    );

    //    - Duplicate-run replay bundle fails offline verify-quorum with --policy.
    let mut replay_doc: Value = serde_json::from_slice(&fs::read(&exported).unwrap()).unwrap();
    replay_doc["witnesses"][1]["receipt"] = replay_doc["witnesses"][0]["receipt"].clone();
    replay_doc["witnesses"][1]["inclusion"] = replay_doc["witnesses"][0]["inclusion"].clone();
    let replay_path = out_dir.join("replay.quorum.json");
    fs::write(
        &replay_path,
        serde_json::to_vec_pretty(&replay_doc).unwrap(),
    )
    .unwrap();
    let replay_fail = fixture.merci(&[
        "ledger",
        "verify-quorum",
        "--bundle",
        replay_path.to_str().unwrap(),
        "--checkpoint",
        cp2.to_str().unwrap(),
        "--from-checkpoint",
        cp1.to_str().unwrap(),
        "--policy",
        policy_path.to_str().unwrap(),
    ]);
    assert!(!replay_fail.status.success());
    assert!(
        String::from_utf8_lossy(&replay_fail.stderr).contains("reuse run_id"),
        "expected duplicate run_id rejection, got: {}",
        String::from_utf8_lossy(&replay_fail.stderr)
    );

    //    - Exporting into a non-private (0755) directory and symlink inputs are refused.
    let public_out = fixture.home.path().join("public-quorum-out");
    fs::create_dir(&public_out).unwrap();
    fs::set_permissions(&public_out, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "gate-quorum",
                ledger_str,
                "--policy",
                policy_path.to_str().unwrap(),
                "--checkpoint",
                cp1.to_str().unwrap(),
                "--export-bundle",
                public_out.join("q.json").to_str().unwrap(),
            ])
            .status
            .success()
    );
    let sym_bundle = out_dir.join("sym.quorum.json");
    std::os::unix::fs::symlink(&exported, &sym_bundle).unwrap();
    assert!(
        !fixture
            .merci(&[
                "ledger",
                "verify-quorum",
                "--bundle",
                sym_bundle.to_str().unwrap(),
                "--policy",
                policy_path.to_str().unwrap(),
            ])
            .status
            .success()
    );
}
