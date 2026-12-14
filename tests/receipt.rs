//! Black-box tests for the opt-in verification receipt.

use merci::capture::toolchain::ScratchDir;
use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};
use wills::Sha256;

const BIN: &str = env!("CARGO_BIN_EXE_merci");
const SUITE: &str = "[suite.default]\nrustc_tests=[{source='run.rs'}]\n";
const TEST: &str = "//! A test.\n#[test]\nfn works() {}\n";

struct Fixture {
    home: ScratchDir,
    root: PathBuf,
    destination: PathBuf,
}

impl Fixture {
    fn new(manifest: &str, test: &str) -> Self {
        let home = ScratchDir::create("receipt", false).unwrap();
        let root = home.path().join("repo");
        let destination = home.path().join("receipt.json");
        let this = Self {
            home,
            root,
            destination,
        };
        fs::create_dir_all(this.root.join("proofs")).unwrap();
        this.git(&["init", "-q"]);
        fs::write(this.root.join("run.rs"), TEST).unwrap();
        this.git(&["add", "."]);
        this.git(&["commit", "-qm", "base"]);
        fs::write(this.root.join("proofs/verify.toml"), manifest).unwrap();
        fs::write(this.root.join("run.rs"), test).unwrap();
        this.git(&["add", "."]);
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

    fn run(&self, args: &[&str]) -> Output {
        Command::new(BIN)
            .current_dir(self.home.path())
            .args(["verify", "run", "--repo-root"])
            .arg(&self.root)
            .args(["--run-id", &"a".repeat(64), "--receipt"])
            .arg(&self.destination)
            .args(args)
            .output()
            .unwrap()
    }

    fn receipt(&self) -> Value {
        serde_json::from_slice(&fs::read(&self.destination).unwrap()).unwrap()
    }
}

#[test]
fn staged_checkout_and_actual_producer_are_bound_without_replacing_history() {
    let fixture = Fixture::new(SUITE, TEST);
    let tree = fixture.git(&["write-tree"]);
    let base = fixture.git(&["rev-parse", "HEAD"]);
    let run = fixture.run(&[]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(fixture.git(&["write-tree"]), tree);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fixture.destination.metadata().unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    let original = fixture.receipt();
    assert_eq!(
        original,
        json!({
            "schema":"merci.verify.receipt.v1",
            "base_head":base, "candidate_tree":tree, "run_id":"a".repeat(64),
            "manifest_sha256":Sha256::of(SUITE.as_bytes()), "capture_manifest_sha256":"unused",
            "producer_sha256":Sha256::of_reader(fs::File::open(BIN).unwrap()).unwrap(),
            "host_os":std::env::consts::OS, "host_arch":std::env::consts::ARCH,
            "skip_lean":false,"skip_cache_get":false,"result":"passed",
            "steps":[{"suite":"default","check":"rustc_test:0","outcome":"executed"}],
        })
    );
    assert!(!fixture.run(&[]).status.success());
    assert_eq!(fixture.receipt(), original);
}

#[test]
fn failure_retains_exit_and_blocked_remainder_without_child_output() {
    let fixture = Fixture::new(
        &format!("{SUITE}[suite.later]\ncargo_test=true\n"),
        "//! Fail.\n#[test] fn fails() { panic!(\"not-for-receipt\") }",
    );
    let run = fixture.run(&["default", "later"]);
    assert!(!run.status.success());
    let receipt = fixture.receipt();
    assert_eq!(receipt["result"], "failed");
    assert_eq!(
        receipt["steps"],
        json!([
            {"suite":"default","check":"rustc_test:0","outcome":"failed"},
            {"suite":"later","check":"cargo_test","outcome":"blocked"}
        ])
    );
    assert!(!receipt.to_string().contains("not-for-receipt"));
}

#[test]
fn skipped_lean_is_never_a_complete_pass() {
    let fixture = Fixture::new(
        &format!("{SUITE}[suite.default.lean]\ndir='proofs'\n"),
        TEST,
    );
    let run = fixture.run(&["--skip-lean"]);
    assert!(run.status.success(), "{run:?}");
    let receipt = fixture.receipt();
    assert_eq!(receipt["result"], "incomplete");
    assert_eq!(
        receipt["steps"][1],
        json!({"suite":"default","check":"lean","outcome":"skipped"})
    );
}

#[test]
fn untracked_unstaged_and_hidden_edits_withhold_the_receipt() {
    let fixture = Fixture::new(SUITE, TEST);
    let extra = fixture.root.join("extra");
    fs::write(&extra, "not staged").unwrap();
    assert!(!fixture.run(&[]).status.success());
    fs::remove_file(extra).unwrap();
    fixture.git(&["update-index", "--assume-unchanged", "run.rs"]);
    fs::write(fixture.root.join("run.rs"), TEST.replace("works", "other")).unwrap();
    assert!(!fixture.run(&[]).status.success());
    assert!(!fixture.destination.exists());
}

#[test]
fn mutation_during_check_withholds_publication() {
    let fixture = Fixture::new(
        SUITE,
        "//! Mutator.\n#[test] fn edit(){std::fs::write(\"run.rs\", \"changed\").unwrap();}",
    );
    let run = fixture.run(&[]);
    assert!(!run.status.success());
    assert_eq!(fs::read(fixture.root.join("run.rs")).unwrap(), b"changed");
    assert!(!fixture.destination.exists());
}

#[test]
fn preflight_refuses_ambiguous_obligations_and_candidate_destinations() {
    let mut fixture = Fixture::new(SUITE, TEST);
    assert!(!fixture.run(&["default", "default"]).status.success());
    assert!(!fixture.destination.exists());
    fixture.destination = fixture.root.join("record");
    assert!(!fixture.run(&[]).status.success());
    assert!(!fixture.destination.exists());
}

#[test]
fn invalid_capture_setup_binds_the_manifest_and_cannot_pass() {
    let fixture = Fixture::new("[suite.default]\ncaptures_all=true\n", TEST);
    let bytes = b"[not-a-toolchain]";
    fs::write(fixture.root.join("proofs/capture.toml"), bytes).unwrap();
    fixture.git(&["add", "proofs/capture.toml"]);
    assert!(!fixture.run(&[]).status.success());
    let receipt = fixture.receipt();
    assert_eq!(
        receipt["capture_manifest_sha256"],
        Sha256::of(bytes).to_string()
    );
    assert_eq!(receipt["result"], "failed");
    assert_eq!(receipt["steps"][0]["outcome"], "failed");
}

#[test]
fn receipt_flags_are_paired_and_scoped_to_verify_run() {
    for args in [
        &["verify", "list", "--receipt", "ignored"][..],
        &["verify", "run", "--run-id", "unpaired"],
        &["verify", "run", "--receipt", "unpaired"],
        &[
            "verify",
            "run",
            "--receipt",
            "invalid",
            "--run-id",
            "deadbeef",
        ],
    ] {
        let out = Command::new(BIN).args(args).output().unwrap();
        assert!(!out.status.success());
        let detail = String::from_utf8(out.stderr).unwrap();
        assert!(
            detail.contains("--receipt") || detail.contains("--run-id"),
            "{detail}"
        );
    }
}

#[test]
fn bare_receipt_filename_uses_the_external_working_directory() {
    let mut fixture = Fixture::new(SUITE, TEST);
    fixture.destination = "receipt.json".into();
    let run = fixture.run(&[]);
    assert!(run.status.success(), "{run:?}");
    assert!(fixture.home.path().join("receipt.json").is_file());
}

#[test]
fn gitlink_with_hidden_child_edit_is_refused() {
    let fixture = Fixture::new(SUITE, TEST);
    let child = "nested";
    fs::create_dir(fixture.root.join(child)).unwrap();
    fixture.git(&["-C", child, "init", "-q"]);
    let file = fixture.root.join(child).join("input");
    fs::write(&file, "original").unwrap();
    fixture.git(&["-C", child, "add", "input"]);
    fixture.git(&["-C", child, "commit", "-qm", "nested"]);
    fixture.git(&["add", child]);
    fixture.git(&["-C", child, "update-index", "--assume-unchanged", "input"]);
    fs::write(&file, "modified").unwrap();
    let run = fixture.run(&[]);
    assert!(!run.status.success());
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("gitlinks"),
        "{run:?}"
    );
    assert!(!fixture.destination.exists());
}

#[test]
fn oversized_blocked_suffix_is_rejected_before_execution() {
    let name = "a".repeat(65536);
    let rows = "{source='run.rs'},".repeat(16384);
    let manifest = format!("{SUITE}[suite.{name}]\nrustc_tests=[{rows}]\n");
    let fixture = Fixture::new(
        &manifest,
        "//! Marker.\n#[test] fn ran(){std::fs::write(\"../started\", \"yes\").unwrap();}",
    );
    let run = fixture.run(&["--all"]);
    assert!(!run.status.success());
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("trace budget"),
        "{run:?}"
    );
    assert!(!fixture.home.path().join("started").exists());
    assert!(!fixture.destination.exists());
}
