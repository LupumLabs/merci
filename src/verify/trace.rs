//! Suite obligations in execution order, including checks blocked by an earlier failure.

use serde::Serialize;

use super::{
    CaptureManifest, LeanBoundarySpec, LeanBuildSpec, LeanModulesSpec, RustcTestSpec, VerifyError,
    VerifyManifest, VerifySuite,
};

/// The result of one configured check, without command output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StepEvidence {
    /// Requested suite.
    pub suite: String,
    /// Stable identifier within the suite.
    pub check: String,
    /// Disposition of this check.
    pub outcome: StepOutcome,
}

/// Disposition of one configured check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StepOutcome {
    /// The check ran and passed.
    Executed,
    /// The check or its setup failed.
    Failed,
    /// A runtime option disabled the check.
    Skipped,
    /// An earlier error prevented the check from running.
    Blocked,
}

#[derive(Clone, Copy)]
pub(super) enum Check<'a> {
    Hygiene,
    LeanBoundary(&'a LeanBoundarySpec),
    CargoFmt,
    CargoClippy,
    CargoDoc,
    CargoTest,
    CargoTestFilter(&'a str),
    RustcTest(usize, &'a RustcTestSpec),
    Capture(&'a str),
    Lean(&'a LeanBuildSpec),
    LeanModules(&'a LeanModulesSpec),
}

impl VerifySuite {
    /// Returns the stable step identifiers for this suite in execution order.
    #[must_use]
    pub fn planned_steps(&self, captures: Option<&CaptureManifest>) -> Vec<String> {
        self.checks(captures)
            .map(|check| check.evidence(&self.name, StepOutcome::Executed).check)
            .collect()
    }

    pub(super) fn checks<'a>(
        &'a self,
        captures: Option<&'a CaptureManifest>,
    ) -> impl Iterator<Item = Check<'a>> {
        let fixed = [
            self.hygiene.then_some(Check::Hygiene),
            self.lean_boundary.as_ref().map(Check::LeanBoundary),
            self.cargo_fmt.then_some(Check::CargoFmt),
            self.cargo_clippy.then_some(Check::CargoClippy),
            self.cargo_doc.then_some(Check::CargoDoc),
            self.cargo_test.then_some(Check::CargoTest),
            self.cargo_test_filter
                .as_deref()
                .map(Check::CargoTestFilter),
        ];
        let explicit = (!self.captures_all).then_some(&self.captures);
        let all = captures.filter(|_| self.captures_all);
        // '*' cannot be a capture name. Setup failed before expansion.
        let missing = (self.captures_all && captures.is_none()).then_some(Check::Capture("*"));
        fixed
            .into_iter()
            .flatten()
            .chain(
                self.rustc_tests
                    .iter()
                    .enumerate()
                    .map(|(i, spec)| Check::RustcTest(i, spec)),
            )
            .chain(
                explicit
                    .into_iter()
                    .flatten()
                    .map(|name| Check::Capture(name)),
            )
            .chain(
                all.into_iter()
                    .flat_map(|m| m.captures.keys())
                    .map(|name| Check::Capture(name)),
            )
            .chain(missing)
            .chain(self.lean.as_ref().map(Check::Lean))
            .chain(self.lean_modules.as_ref().map(Check::LeanModules))
    }
}

/// Bound repeated names before allocating any rows, including the blocked suffix.
/// Reserve the envelope and fixed JSON fields, and allow six bytes per escaped byte.
pub(super) fn check_budget(
    manifest: &VerifyManifest,
    names: &[String],
    captures: Option<&CaptureManifest>,
) -> Result<(), VerifyError> {
    let mut remaining = super::MAX_RECEIPT_BYTES - 2048;
    let mut charge = |suite: &str, argument: &str| {
        let bytes = suite
            .len()
            .saturating_add(argument.len())
            .saturating_mul(6)
            .saturating_add(96);
        remaining = remaining.checked_sub(bytes).ok_or_else(|| {
            VerifyError::InvalidManifest("verification receipt exceeds the trace budget".into())
        })?;
        Ok::<_, VerifyError>(())
    };
    for name in names {
        let mut any = false;
        if let Some(suite) = manifest.suites.get(name) {
            for check in suite.checks(captures) {
                let argument = match check {
                    Check::Capture(name) | Check::CargoTestFilter(name) => name,
                    _ => "",
                };
                charge(&suite.name, argument)?;
                any = true;
            }
        }
        if !any {
            charge(name, "")?;
        }
    }
    Ok(())
}

impl Check<'_> {
    pub(super) fn evidence(self, suite: &str, outcome: StepOutcome) -> StepEvidence {
        let check = match self {
            Self::Hygiene => "hygiene".into(),
            Self::LeanBoundary(_) => "lean_boundary".into(),
            Self::CargoFmt => "cargo_fmt".into(),
            Self::CargoClippy => "cargo_clippy".into(),
            Self::CargoDoc => "cargo_doc".into(),
            Self::CargoTest => "cargo_test".into(),
            Self::CargoTestFilter(filter) => format!("cargo_test_filter:{filter}"),
            Self::RustcTest(i, _) => format!("rustc_test:{i}"),
            Self::Capture(name) => format!("capture:{name}"),
            Self::Lean(_) => "lean".into(),
            Self::LeanModules(_) => "lean_modules".into(),
        };
        StepEvidence {
            suite: suite.into(),
            check,
            outcome,
        }
    }
}

// Consume the completed prefix by position. Repeated suites and targets are distinct attempts.
pub(super) fn finish(
    evidence: &mut Vec<StepEvidence>,
    manifest: &VerifyManifest,
    names: &[String],
    captures: Option<&CaptureManifest>,
    skip_lean: bool,
    error: &VerifyError,
) {
    let mut completed = evidence.len();
    let mut failed = evidence
        .last()
        .is_some_and(|step| step.outcome == StepOutcome::Failed);
    for name in names {
        let suite = manifest.suites.get(name);
        let mut checks = suite
            .into_iter()
            .flat_map(|s| s.checks(captures))
            .peekable();
        // Direct callers can also supply an unknown or manually emptied suite.
        if checks.peek().is_none() {
            let outcome = if !failed
                && matches!(
                    error,
                    VerifyError::UnknownSuite(_)
                        | VerifyError::InvalidManifest(_)
                        | VerifyError::Io { .. }
                ) {
                failed = true;
                StepOutcome::Failed
            } else {
                StepOutcome::Blocked
            };
            evidence.push(StepEvidence {
                suite: name.clone(),
                check: "suite".into(),
                outcome,
            });
            continue;
        }
        for check in checks {
            if completed > 0 {
                completed -= 1;
                continue;
            }
            let setup_failed = match error {
                VerifyError::CaptureFailed { .. } => matches!(check, Check::Capture(_)),
                VerifyError::Io { .. } => true,
                _ => false,
            };
            let outcome = if skip_lean
                && matches!(
                    check,
                    Check::Lean(_) | Check::LeanBoundary(_) | Check::LeanModules(_)
                ) {
                StepOutcome::Skipped
            } else if !failed && setup_failed {
                failed = true;
                StepOutcome::Failed
            } else {
                StepOutcome::Blocked
            };
            evidence.push(check.evidence(suite.map_or(name, |s| &s.name), outcome));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use super::StepOutcome::{Blocked, Executed, Failed, Skipped};
    use super::*;
    use crate::verify::{ScratchDir, VerifyOptions, run_suites_traced};

    fn manifest(text: &str) -> VerifyManifest {
        VerifyManifest::parse(text, Path::new("verify.toml")).unwrap()
    }

    fn rows(steps: &[StepEvidence]) -> Vec<(&str, &str, StepOutcome)> {
        steps
            .iter()
            .map(|s| (s.suite.as_str(), s.check.as_str(), s.outcome))
            .collect()
    }

    #[test]
    fn skipped_build_keeps_the_rust_result_and_never_runs_twice() {
        let root = ScratchDir::create("trace-rust", false).unwrap();
        fs::write(
            root.path().join("run.rs"),
            r#"//! Fixture.
#[test]
fn once() { std::fs::File::create_new("ran").unwrap(); }
"#,
        )
        .unwrap();
        let suites = manifest(
            "[suite.local]\nrustc_tests=[{source='run.rs'}]\n[suite.local.lean]\ndir='proofs'\ncache_get=['Demo']",
        );
        let (trace, result) = run_suites_traced(
            &suites,
            &["local".into()],
            root.path(),
            &VerifyOptions {
                skip_lean: true,
                ..Default::default()
            },
        );
        assert!(!result.unwrap()[0].lean_built);
        assert!(root.path().join("ran").is_file());
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite":"local", "check":"rustc_test:0", "outcome":"executed"},
                {"suite":"local", "check":"lean", "outcome":"skipped"}
            ])
        );
    }

    #[test]
    fn selection_failure_precedes_the_first_check() {
        let root = ScratchDir::create("trace-selection", false).unwrap();
        let suites = manifest("[suite.local]\nhygiene=true");
        let (trace, result) = run_suites_traced(
            &suites,
            &["local".into(), "unknown".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::UnknownSuite(_))));
        assert_eq!(
            rows(&trace.steps),
            [("local", "hygiene", Blocked), ("unknown", "suite", Failed)]
        );
    }

    #[test]
    fn failed_check_blocks_the_rest_in_requested_order() {
        let root = ScratchDir::create("trace-early", false).unwrap();
        let suites = manifest(
            r#"
[suite.local]
hygiene=true
cargo_fmt=true
cargo_clippy=true
cargo_test=true
cargo_test_filter='demo::case'
rustc_tests=[{source='a.rs'}, {source='b.rs'}]
[suite.next.lean]
dir='proofs'
"#,
        );
        let (trace, result) = run_suites_traced(
            &suites,
            &["local".into(), "next".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::HygieneFailed { .. })));
        assert_eq!(
            rows(&trace.steps),
            [
                ("local", "hygiene", Failed),
                ("local", "cargo_fmt", Blocked),
                ("local", "cargo_clippy", Blocked),
                ("local", "cargo_test", Blocked),
                ("local", "cargo_test_filter:demo::case", Blocked),
                ("local", "rustc_test:0", Blocked),
                ("local", "rustc_test:1", Blocked),
                ("next", "lean", Blocked),
            ]
        );
    }

    #[test]
    fn a_lean_only_skip_still_fails_the_suite() {
        let root = ScratchDir::create("trace-empty", false).unwrap();
        fs::write(root.path().join("Cargo.toml"), "[workspace]").unwrap();
        let suites = manifest("[suite.rust]\nhygiene=true\n[suite.build.lean]\ndir='proofs'");
        let (trace, result) = run_suites_traced(
            &suites,
            &["rust".into(), "build".into(), "rust".into()],
            root.path(),
            &VerifyOptions {
                skip_lean: true,
                ..Default::default()
            },
        );
        assert!(matches!(result, Err(VerifyError::InvalidManifest(_))));
        assert_eq!(
            rows(&trace.steps),
            [
                ("rust", "hygiene", Executed),
                ("build", "lean", Skipped),
                ("rust", "hygiene", Blocked),
            ]
        );
    }

    #[test]
    fn capture_setup_preserves_known_targets_and_expands_all_when_available() {
        let root = ScratchDir::create("trace-all", false).unwrap();
        let suites = manifest(
            "[suite.rust]\ncargo_fmt=true\n[suite.all]\ncaptures_all=true\n[suite.single]\ncaptures=['z']",
        );
        let run = || {
            run_suites_traced(
                &suites,
                &["rust".into(), "all".into(), "single".into()],
                root.path(),
                &VerifyOptions {
                    aeneas_root: Some(root.path().join("absent")),
                    ..Default::default()
                },
            )
        };
        let (trace, result) = run();
        assert!(matches!(result, Err(VerifyError::CaptureFailed { suite, .. }) if suite == "all"));
        assert_eq!(
            rows(&trace.steps),
            [
                ("rust", "cargo_fmt", Blocked),
                ("all", "capture:*", Failed),
                ("single", "capture:z", Blocked),
            ]
        );

        let hash = "0".repeat(64);
        let mut captures = format!(
            r#"
[toolchain]
charon_version='test'
rust_toolchain='test'
aeneas_version='test'
charon_sha256='{hash}'
charon_driver_sha256='{hash}'
aeneas_sha256='{hash}'
aeneas_zstd_sha256='{hash}'
aeneas_gmp_sha256='{hash}'
rustc_sha256='{hash}'
rustc_driver_file='libdriver.so'
rustc_driver_sha256='{hash}'
rust_sysroot_rlibs_sha256='{hash}'
"#
        );
        for name in ["z", "a"] {
            captures.push_str(&format!(
                r#"
[capture.{name}]
source='src/lib.rs'
crate_name='demo'
edition='2024'
start_from=['crate::test']
namespace='Demo'
subdir='Demo'
"#
            ));
        }
        fs::create_dir(root.path().join("proofs")).unwrap();
        fs::write(root.path().join("proofs/capture.toml"), captures).unwrap();
        let (trace, result) = run();
        assert!(matches!(result, Err(VerifyError::CaptureFailed { suite, .. }) if suite == "all"));
        assert_eq!(
            rows(&trace.steps),
            [
                ("rust", "cargo_fmt", Blocked),
                ("all", "capture:a", Failed),
                ("all", "capture:z", Blocked),
                ("single", "capture:z", Blocked),
            ]
        );
    }

    #[test]
    fn lean_modules_trace_rows_cover_skipped_and_blocked() {
        let root = ScratchDir::create("trace-lean-modules", false).unwrap();
        fs::write(
            root.path().join("run.rs"),
            "//! Fixture.\n#[test]\nfn ok() {}\n",
        )
        .unwrap();
        let skipped_manifest = manifest(
            r#"
[suite.local]
rustc_tests = [{ source = "run.rs" }]
[suite.local.lean_modules]
roots = ["lean"]
all = true
"#,
        );
        let (trace, result) = run_suites_traced(
            &skipped_manifest,
            &["local".into()],
            root.path(),
            &VerifyOptions {
                skip_lean: true,
                ..Default::default()
            },
        );
        assert!(!result.unwrap()[0].lean_built);
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite": "local", "check": "rustc_test:0", "outcome": "executed"},
                {"suite": "local", "check": "lean_modules", "outcome": "skipped"}
            ])
        );

        // An earlier failure blocks lean_modules without running it.
        let blocked_manifest = manifest(
            r#"
[suite.local]
hygiene = true
[suite.local.lean_modules]
roots = ["lean"]
all = true
"#,
        );
        let (trace, result) = run_suites_traced(
            &blocked_manifest,
            &["local".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::HygieneFailed { .. })));
        assert_eq!(
            rows(&trace.steps),
            [
                ("local", "hygiene", Failed),
                ("local", "lean_modules", Blocked),
            ]
        );

        // A lean_modules-only suite fails with --skip-lean while recording skipped + blocked.
        let only_manifest = manifest(
            r#"
[suite.only.lean_modules]
roots = ["lean"]
all = true
[suite.after]
cargo_fmt = true
"#,
        );
        let (trace, result) = run_suites_traced(
            &only_manifest,
            &["only".into(), "after".into()],
            root.path(),
            &VerifyOptions {
                skip_lean: true,
                ..Default::default()
            },
        );
        assert!(matches!(result, Err(VerifyError::InvalidManifest(_))));
        assert_eq!(
            rows(&trace.steps),
            [
                ("only", "lean_modules", Skipped),
                ("after", "cargo_fmt", Blocked),
            ]
        );
    }

    #[test]
    fn check_budget_charges_lean_modules_rows() {
        let big = "a".repeat(2048);
        let suites = manifest(&format!(
            "[suite.{big}.lean_modules]\nroots=['lean']\nall=true\n"
        ));
        let names = vec![big; 100];
        assert!(matches!(
            check_budget(&suites, &names, None),
            Err(VerifyError::InvalidManifest(msg)) if msg.contains("trace budget")
        ));
    }
}
