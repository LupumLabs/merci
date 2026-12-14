//! One reviewed implementation claim, a translation and a Lean theorem.
//! Only the opt-in replay executes the checkers. All mutations use private copies.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use merci::capture::toolchain::ScratchDir;
use wills::{
    ClaimId, ClaimStatus, Drift, Evaluator, EvidenceId, Freshness, Loaded, Outcome, PointerWidth,
    ProjectId, Revision, Sha256, Target, Workspace,
    workspace::{read_bounded, write_atomic},
};

const PROJECT: &str = "projects/identity";
const MODEL: &str = "lean/Merci/Identity/Funs.lean";
const PROOF: &str = "lean/Merci/Identity/Proof.lean";
const SOURCE: &str = "pub fn keep(x: bool) -> bool { x }\n";

struct Snapshot {
    manifest: Sha256,
    loaded: Loaded,
}

#[derive(Debug, PartialEq)]
enum Withheld {
    Empty,
    Selection,
    Revision,
    Standing(ClaimStatus),
    Policy,
    Evidence,
}

impl Snapshot {
    fn read(root: &Path) -> Result<Self, String> {
        let workspace = Workspace::open(root).map_err(|e| e.to_string())?;
        let reader = merci::read_evidence(&workspace)?;
        let path = root.join(PROJECT).join("project.toml");
        let manifest = Sha256::of(&read_bounded(&path).map_err(|e| e.to_string())?);
        let id = ProjectId::new("identity").unwrap();
        let loaded = workspace.load(&id).map_err(|e| e.to_string())?;
        reader.unlock().map_err(|e| e.to_string())?;
        Ok(Self { manifest, loaded })
    }

    fn reviewed() -> Self {
        Self::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/certification")).unwrap()
    }

    fn revision(&self) -> &Revision {
        &self.loaded.project.pin.revision
    }

    fn evaluator(&self, width: u8) -> Evaluator<'_> {
        let target = Target {
            pointer_width: Some(PointerWidth::try_from(width).unwrap()),
        };
        Evaluator::new(
            &self.loaded.project,
            &self.loaded.records,
            &self.loaded.observed,
            target,
        )
    }

    fn standing(&self, width: u8) -> ClaimStatus {
        self.evaluator(width)
            .claim(&ClaimId::new("KEEP").unwrap())
            .status
    }

    // Only the fixed KEEP/64 review can authorize a candidate.
    fn require(&self, revision: &Revision, claims: &[&str]) -> Result<(), Withheld> {
        let reviewed = Self::reviewed();
        match claims {
            [] => return Err(Withheld::Empty),
            ["KEEP"] => (),
            _ => return Err(Withheld::Selection),
        }
        if revision != self.revision() || revision != reviewed.revision() {
            return Err(Withheld::Revision);
        }
        if self.manifest != reviewed.manifest {
            return Err(Withheld::Policy);
        }
        let status = self.standing(64);
        if status != ClaimStatus::Supported {
            return Err(Withheld::Standing(status));
        }
        if self.loaded.project.pin != reviewed.loaded.project.pin
            || self.loaded.records != reviewed.loaded.records
            || self.loaded.observed != reviewed.loaded.observed
        {
            return Err(Withheld::Evidence);
        }
        Ok(())
    }
}

struct Demo {
    _scratch: ScratchDir,
    root: PathBuf,
    checkout: PathBuf,
    caller: PathBuf,
    work: PathBuf,
}

impl Demo {
    fn new() -> Self {
        let scratch = ScratchDir::create("certification", false).unwrap();
        let base = scratch.path();
        let root = base.join("evidence");
        let checkout = base.join("checkout");
        let caller = base.join("caller");
        let work = base.join("work");
        for dir in [&checkout, &caller, &work] {
            fs::create_dir(dir).unwrap();
        }
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/certification");
        for file in [
            "projects/identity/project.toml",
            "projects/identity/pin.json",
            "projects/identity/records/extract.json",
            "projects/identity/records/prove.json",
            "lean/Merci/Identity/Types.lean",
            MODEL,
            PROOF,
        ] {
            let dest = root.join(file);
            fs::create_dir_all(dest.parent().unwrap()).unwrap();
            fs::copy(fixture.join(file), dest).unwrap();
        }
        Self {
            _scratch: scratch,
            root,
            checkout,
            caller,
            work,
        }
    }

    fn project(&self, path: &str) -> PathBuf {
        self.root.join(PROJECT).join(path)
    }

    fn read(&self) -> Snapshot {
        Snapshot::read(&self.root).unwrap()
    }

    fn merci(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_merci"));
        cmd.current_dir(&self.caller).arg("--root").arg(&self.root);
        cmd
    }

    fn git(&self, args: &[&str]) -> String {
        let mut cmd = Command::new("git");
        cmd.current_dir(&self.checkout)
            .env_clear()
            .env("PATH", std::env::var_os("PATH").unwrap())
            .env("HOME", &self.caller)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_AUTHOR_DATE", "2026-12-11T12:00:00Z")
            .env("GIT_COMMITTER_DATE", "2026-12-11T12:00:00Z")
            .args([
                "-c",
                "user.name=MerCI",
                "-c",
                "user.email=merci@example.invalid",
            ]);
        success(cmd.args(args))
    }

    fn two_commits(&self) {
        fs::create_dir(self.checkout.join("src")).unwrap();
        fs::write(self.checkout.join("src/lib.rs"), SOURCE).unwrap();
        self.git(&["init", "--object-format=sha1", "-b", "main"]);
        self.git(&["add", "src/lib.rs"]);
        self.git(&["commit", "-m", "subject"]);
        self.git(&["commit", "--allow-empty", "-m", "repin"]);
        assert_eq!(
            self.git(&["rev-parse", "HEAD^"]),
            self.read().revision().as_str()
        );
    }

    fn repin(&self) {
        success(
            self.merci()
                .args(["pin", "identity", "--checkout"])
                .arg(&self.checkout)
                .args(["--to", "HEAD"]),
        );
    }
}

fn success(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(output.status.success(), "{cmd:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
fn a_new_commit_with_identical_bytes_keeps_standing_but_loses_approval() {
    let demo = Demo::new();
    demo.two_commits();
    let reviewed = Snapshot::reviewed();
    let next: Revision = demo.git(&["rev-parse", "HEAD"]).parse().unwrap();
    let pin = demo.project("pin.json");
    let before = fs::read(&pin).unwrap();
    let candidate = demo.read();
    assert_eq!(candidate.require(reviewed.revision(), &["KEEP"]), Ok(()));
    assert_eq!(candidate.require(&next, &["KEEP"]), Err(Withheld::Revision));
    assert_eq!(
        candidate.require(reviewed.revision(), &[]),
        Err(Withheld::Empty)
    );
    assert_eq!(
        candidate.require(reviewed.revision(), &["MODEL"]),
        Err(Withheld::Selection)
    );
    assert_eq!(candidate.standing(32), ClaimStatus::Unsupported);
    success(demo.merci().arg("validate"));
    assert_eq!(fs::read(&pin).unwrap(), before);
    assert!(demo.git(&["status", "--porcelain"]).is_empty());
    assert!(!demo.root.join("target").try_exists().unwrap());

    demo.repin();
    let moved = demo.read();
    assert_eq!(moved.revision(), &next);
    assert_eq!(
        candidate.loaded.project.pin.files,
        moved.loaded.project.pin.files
    );
    assert_eq!(candidate.loaded.records, moved.loaded.records);
    assert_eq!(moved.standing(64), ClaimStatus::Supported);
    assert_eq!(
        moved.require(reviewed.revision(), &["KEEP"]),
        Err(Withheld::Revision)
    );
    assert_eq!(moved.require(&next, &["KEEP"]), Err(Withheld::Revision));
}

#[test]
fn changing_the_statement_or_reported_tool_can_preserve_standing() {
    let reviewed = Snapshot::reviewed();
    for (file, old, new, reason) in [
        (
            "project.toml",
            "keep returns its Boolean input.",
            "keep always returns true.",
            Withheld::Policy,
        ),
        (
            "records/prove.json",
            "Lean (version 4.31.0",
            "Lean (version 4.32.0",
            Withheld::Evidence,
        ),
    ] {
        let demo = Demo::new();
        let path = demo.project(file);
        fs::write(
            &path,
            fs::read_to_string(&path).unwrap().replacen(old, new, 1),
        )
        .unwrap();
        let candidate = demo.read();
        assert_eq!(candidate.standing(64), ClaimStatus::Supported);
        assert_eq!(
            candidate.require(reviewed.revision(), &["KEEP"]),
            Err(reason)
        );
    }
}

#[test]
fn changed_tool_pin_or_generated_input_stales_current_passes() {
    let reviewed = Snapshot::reviewed();
    let demo = Demo::new();
    let manifest = demo.project("project.toml");
    let text = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, text.replace("4.31.0", "4.32.0")).unwrap();
    let candidate = demo.read();
    let proof = EvidenceId::new("prove").unwrap();
    assert_eq!(
        candidate.evaluator(64).evidence(&proof).freshness,
        Freshness::Stale(vec![Drift::Definition])
    );
    assert_eq!(
        candidate.require(reviewed.revision(), &["KEEP"]),
        Err(Withheld::Policy)
    );

    fs::write(&manifest, text).unwrap();
    fs::write(demo.root.join(MODEL), "-- changed\n").unwrap();
    let candidate = demo.read();
    let evaluator = candidate.evaluator(64);
    let Freshness::Stale(drift) = &evaluator.evidence(&proof).freshness else {
        panic!("expected input drift")
    };
    assert!(matches!(drift.as_slice(), [Drift::Input { .. }]));
    let extract = EvidenceId::new("extract").unwrap();
    let Freshness::Stale(drift) = &evaluator.evidence(&extract).freshness else {
        panic!("expected output drift")
    };
    assert!(matches!(drift.as_slice(), [Drift::Output { .. }]));
    assert_eq!(
        candidate.require(reviewed.revision(), &["KEEP"]),
        Err(Withheld::Standing(ClaimStatus::Suspended))
    );
}

#[test]
fn missing_producer_or_consumer_suspends_the_implementation() {
    let reviewed = Snapshot::reviewed();
    for id in ["extract", "prove"] {
        let demo = Demo::new();
        fs::remove_file(demo.project(&format!("records/{id}.json"))).unwrap();
        let candidate = demo.read();
        let evaluator = candidate.evaluator(64);
        assert_eq!(
            evaluator.evidence(&EvidenceId::new(id).unwrap()).freshness,
            Freshness::Missing
        );
        if id == "extract" {
            assert_eq!(
                evaluator.claim(&ClaimId::new("MODEL").unwrap()).status,
                ClaimStatus::Supported
            );
        }
        assert_eq!(
            candidate.require(reviewed.revision(), &["KEEP"]),
            Err(Withheld::Standing(ClaimStatus::Suspended))
        );
    }
}

#[test]
fn current_records_can_still_leave_a_claim_open_failed_or_model_only() {
    let reviewed = Snapshot::reviewed();
    for (name, outcome, status) in [
        (
            "prove",
            Outcome::Open {
                theorems: [(
                    wills::LeanName::new("Merci.Identity.keeps").unwrap(),
                    vec!["sorryAx".to_owned()],
                )]
                .into(),
                sorry: vec![],
                unfinished: vec![],
            },
            ClaimStatus::Open,
        ),
        (
            "prove",
            Outcome::Fail {
                diagnostic: "type mismatch".into(),
            },
            ClaimStatus::Unsupported,
        ),
        (
            "extract",
            Outcome::Refused {
                diagnostic: "outside the supported fragment".into(),
            },
            ClaimStatus::ModelOnly,
        ),
    ] {
        let demo = Demo::new();
        let id = EvidenceId::new(name).unwrap();
        let mut record = reviewed.loaded.records[&id].clone();
        record.outputs.clear();
        record.outcome = outcome;
        fs::write(
            demo.project(&format!("records/{name}.json")),
            record.to_json(),
        )
        .unwrap();
        success(demo.merci().arg("validate"));
        let candidate = demo.read();
        assert_eq!(
            candidate.evaluator(64).evidence(&id).freshness,
            Freshness::Current
        );
        assert_eq!(
            candidate.require(reviewed.revision(), &["KEEP"]),
            Err(Withheld::Standing(status))
        );
    }
}

#[test]
fn readers_retry_during_publication_and_withhold_after_interruption() {
    let demo = Demo::new();
    let reviewed = Snapshot::reviewed();
    let writer = fs::File::open(&demo.root).unwrap();
    writer.try_lock().unwrap();
    write_atomic(&demo.root.join(MODEL), b"-- first replacement\n").unwrap();
    fs::write(demo.project("records/.extract.json.1-0.tmp"), b"{").unwrap();
    assert!(matches!(Snapshot::read(&demo.root), Err(e) if e.contains("holds workspace")));
    let blocked = demo.merci().arg("validate").output().unwrap();
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("holds workspace"));
    // Concurrent tests may briefly inherit the descriptor across fork.
    writer.unlock().unwrap();
    let interrupted = demo.read();
    assert_eq!(
        interrupted.require(reviewed.revision(), &["KEEP"]),
        Err(Withheld::Standing(ClaimStatus::Suspended))
    );
}

#[test]
#[ignore = "requires pinned Charon, Aeneas and a built Lean host"]
fn rechecking_the_new_commit_is_indistinguishable_from_reusing_both_records() {
    let demo = Demo::new();
    demo.two_commits();
    let check = || {
        success(
            demo.merci()
                .arg("--work")
                .arg(&demo.work)
                .args(["check", "identity", "--checkout"])
                .arg(&demo.checkout),
        )
    };
    let records = || {
        ["extract", "prove"]
            .map(|id| fs::read(demo.project(&format!("records/{id}.json"))).unwrap())
    };
    let original = records();
    assert_eq!(check(), "extract\tpass\nprove\tpass");
    assert_eq!(original, records());
    demo.repin();
    assert_eq!(original, records());
    assert_eq!(check(), "extract\tpass\nprove\tpass");
    assert_eq!(original, records());
    let proof = demo.root.join(PROOF);
    fs::write(
        &proof,
        fs::read_to_string(&proof)
            .unwrap()
            .replace("by rfl", "by sorry"),
    )
    .unwrap();
    let output = success(
        demo.merci()
            .arg("--work")
            .arg(&demo.work)
            .args(["check", "identity", "prove", "--checkout"])
            .arg(&demo.checkout),
    );
    assert_eq!(output, "prove\topen");
    assert_eq!(demo.read().standing(64), ClaimStatus::Open);
}
