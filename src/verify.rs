//! Declarative repository verification suites (`proofs/verify.toml`).
//!
//! Replaces per-repository shell verification scripts (`verify.sh`,
//! `proofs/*-check/check.sh`) with a single pure-Rust runner that composes:
//! - Cargo `fmt`, `clippy`, and `test` checks;
//! - standalone `rustc --test` checks for self-contained replay modules;
//! - [`crate::hygiene`] workspace auditing;
//! - [`crate::capture`] Charon/Aeneas extraction verification (reusing a single
//!   verified toolchain across suites);
//! - hermetic Lean 4 Lake cache-fetch and build runs (in-place or staged in an
//!   isolated scratch directory);
//! - Lake-less Lean 4 module-set compiles via [`crate::lean_build::compile`].

mod lean_modules;
mod trace;

pub use lean_modules::{
    AxiomBindingSpec, BoundaryPlanSummary, CompiledLeanModule, ExternalBindingSpec,
    ImportReplacementSpec, LeanBoundaryPlan, LeanCacheSummary, LeanModulesOutcome, LeanModulesPlan,
    LeanModulesSpec, PlannedLeanModule, VerifiedTheorem,
};
use trace::Check;
pub use trace::{StepEvidence, StepOutcome};

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use thiserror::Error;
use wills::exec;

use crate::capture::extract::{CaptureAction, ProofsLock, lock_proofs_dir, run_capture};
use crate::capture::manifest::CaptureManifest;
use crate::capture::toolchain::{
    ScratchDir, VerifiedToolchain, resolve_aeneas_root, verify_and_stage,
};
use crate::hygiene::{HygienePolicy, check_workspace};

/// Upper bound for a single Cargo or `rustc` verification command.
const CARGO_TIMEOUT: Duration = Duration::from_secs(600);
/// Upper bound for a single Lake `cache get` or `lake build` invocation.
const LAKE_TIMEOUT: Duration = Duration::from_secs(1800);

/// Typed error returned by [`VerifyManifest`] parsing and [`run_suite`].
#[derive(Debug, Error)]
pub enum VerifyError {
    /// Filesystem I/O failure with context.
    #[error("{context}: {source}")]
    Io {
        /// Human-readable operation description.
        context: String,
        /// Underlying I/O error.
        #[source]
        source: io::Error,
    },
    /// Manifest TOML failed to deserialize.
    #[error("invalid verify manifest {}: {source}", path.display())]
    Parse {
        /// Path to the manifest file.
        path: PathBuf,
        /// Underlying TOML parser error.
        #[source]
        source: toml::de::Error,
    },
    /// Manifest failed structural or safety validation.
    #[error("invalid verify manifest: {0}")]
    InvalidManifest(String),
    /// Named suite does not exist in the manifest.
    #[error("unknown verification suite `{0}`")]
    UnknownSuite(String),
    /// Hygiene audit reported one or more findings.
    #[error("hygiene audit failed in suite `{suite}`: {detail}")]
    HygieneFailed {
        /// Suite that ran hygiene.
        suite: String,
        /// Finding count or error summary.
        detail: String,
    },
    /// Lean import-boundary policy check failed.
    #[error("lean boundary check failed in suite `{suite}`: {detail}")]
    LeanBoundaryFailed {
        /// Suite that ran the boundary check.
        suite: String,
        /// Violation summary or error detail.
        detail: String,
    },
    /// Lake-less Lean module-set compile failed.
    #[error("lean modules check failed in suite `{suite}`: {detail}")]
    LeanModulesFailed {
        /// Suite that ran the module-set check.
        suite: String,
        /// Setup, closure, or compiler failure detail.
        detail: String,
    },
    /// Capture verification failed.
    #[error("capture check failed in suite `{suite}`: {detail}")]
    CaptureFailed {
        /// Suite that ran capture checks.
        suite: String,
        /// Underlying capture error text.
        detail: String,
    },
    /// External verification command failed or timed out.
    #[error("{step} failed in suite `{suite}`: {detail}")]
    CommandFailed {
        /// Suite name.
        suite: String,
        /// Step label (`cargo fmt`, `lake build`, etc.).
        step: &'static str,
        /// Stdout/stderr or execution failure detail.
        detail: String,
    },
}

impl VerifyError {
    fn io(context: impl Into<String>, source: io::Error) -> Self {
        Self::Io {
            context: context.into(),
            source,
        }
    }
}

/// Top-level `proofs/verify.toml` manifest.
#[derive(Debug, Clone)]
pub struct VerifyManifest {
    /// Relative path to `capture.toml` (defaults to `proofs/capture.toml`).
    pub capture_manifest: String,
    /// Repository-wide hygiene policy used by suites with `hygiene = true`.
    pub hygiene: HygienePolicy,
    /// Named verification suites keyed by suite identifier.
    pub suites: BTreeMap<String, VerifySuite>,
}

/// One named verification suite in `proofs/verify.toml`.
#[derive(Debug, Clone)]
pub struct VerifySuite {
    /// Suite identifier.
    pub name: String,
    /// Run `cargo fmt --all -- --check`.
    pub cargo_fmt: bool,
    /// Run `cargo clippy --locked --workspace --all-features --all-targets -- -D warnings`.
    pub cargo_clippy: bool,
    /// Run `RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --no-deps`.
    pub cargo_doc: bool,
    /// Run `cargo test --locked --workspace --all-features`.
    pub cargo_test: bool,
    /// Run `cargo test --locked --lib <filter>` for a focused module test suite.
    pub cargo_test_filter: Option<String>,
    /// Run `merci hygiene` against the repository root.
    pub hygiene: bool,
    /// Optional static Lean 4 import-boundary check (`merci lean`).
    pub lean_boundary: Option<LeanBoundarySpec>,
    /// Standalone `rustc --test` targets executed in a scratch directory.
    pub rustc_tests: Vec<RustcTestSpec>,
    /// Named capture targets verified via `capture.toml`.
    pub captures: Vec<String>,
    /// Verify every capture target declared in `capture.toml`.
    pub captures_all: bool,
    /// Optional Lean 4 Lake build step.
    pub lean: Option<LeanBuildSpec>,
    /// Optional Lake-less Lean 4 module-set compile step.
    pub lean_modules: Option<LeanModulesSpec>,
}

/// Static Lean 4 import-boundary policy check (`merci lean`).
///
/// Supports either a Lake workspace (`workspace`, with optional `policy`
/// defaulting to `<workspace>/boundary-policy.toml`) or Lake-less source roots
/// (`roots` with `all = true` or `modules`, optional `exclude`, and required
/// `policy`).
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LeanBoundarySpec {
    /// Relative path to a Lake workspace directory (for example `"proofs"`).
    /// Mutually exclusive with `roots`.
    pub workspace: Option<String>,
    /// Relative directories serving as Lake-less Lean source roots (`-R`).
    /// Mutually exclusive with `workspace`.
    #[serde(default)]
    pub roots: Vec<String>,
    /// Explicit entry module names when checking Lake-less `roots`.
    /// Mutually exclusive with `all = true`.
    #[serde(default)]
    pub modules: Vec<String>,
    /// Check every `.lean` module indexed across Lake-less `roots`.
    /// Mutually exclusive with a non-empty `modules` list.
    #[serde(default)]
    pub all: bool,
    /// Module or namespace prefixes excluded (along with transitive dependents)
    /// when checking Lake-less `roots` with `all = true`.
    #[serde(default)]
    pub exclude: Vec<String>,
    /// Relative path to `boundary-policy.toml` (optional in Lake `workspace`
    /// mode; required in Lake-less `roots` mode).
    pub policy: Option<String>,
}

/// Standalone `rustc --test` check configuration.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustcTestSpec {
    /// Relative path to the Rust file to compile with `rustc --test`.
    pub source: String,
    /// Optional rustup toolchain name (for example `nightly-2026-06-01`).
    pub toolchain: Option<String>,
    /// Rust edition (defaults to `"2024"`).
    #[serde(default = "default_edition")]
    pub edition: String,
    /// Pass `-D missing_docs` (defaults to `true`).
    #[serde(default = "default_true")]
    pub deny_missing_docs: bool,
    /// Pass `-F unsafe_code` (defaults to `true`).
    #[serde(default = "default_true")]
    pub forbid_unsafe: bool,
}

/// Hermetic Lean 4 Lake build step configuration.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanBuildSpec {
    /// Relative directory containing `lakefile.toml` / `lean-toolchain`.
    pub dir: String,
    /// Optional explicit elan toolchain (defaults to `<dir>/lean-toolchain`).
    pub toolchain: Option<String>,
    /// Relative files/directories copied from `dir` into a fresh scratch directory
    /// before running Lake. When empty, Lake runs in-place in `dir`.
    #[serde(default)]
    pub stage_copy: Vec<String>,
    /// Mathlib modules fetched via `lake --no-cache exe cache get` before building.
    #[serde(default)]
    pub cache_get: Vec<String>,
    /// Explicit Lake build targets (empty runs default `lake --no-cache build`).
    #[serde(default)]
    pub targets: Vec<String>,
}

/// Runtime options for [`run_suite`].
#[derive(Debug, Clone, Default)]
pub struct VerifyOptions {
    /// Skip `lake exe cache get` (useful for fully offline runs with warm caches).
    pub skip_cache_get: bool,
    /// Skip the Lean build step entirely (run Rust + capture checks only).
    pub skip_lean: bool,
    /// Retain staged scratch directories for debugging.
    pub keep_scratch: bool,
    /// Explicit Charon/Aeneas root override (falls back to `MERCI_AENEAS_ROOT`).
    pub aeneas_root: Option<PathBuf>,
    /// Explicit Lake host workspace override for `lean_modules` steps that omit
    /// `host` (falls back to `MERCI_LEAN_HOST`).
    pub lean_host: Option<PathBuf>,
    /// Optional content-addressed `.olean` cache directory for `lean_modules`
    /// steps (not permitted when publishing verification receipts).
    pub lean_cache: Option<PathBuf>,
}

/// Summary returned after a suite passes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SuiteOutcome {
    /// Suite name.
    pub suite: String,
    /// Number of capture targets checked.
    pub captures_checked: usize,
    /// Whether a Lean build or module-set compile ran and succeeded.
    pub lean_built: bool,
    /// Verified boundary policy digest and static trust summary when
    /// `lean_boundary` ran and succeeded.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_boundary: Option<BoundaryPlanSummary>,
    /// Compiled module digests, theorem axioms, and boundary audit summary when
    /// `lean_modules` ran and succeeded.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_modules: Option<LeanModulesOutcome>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawVerifyManifest {
    #[serde(default = "default_capture_manifest")]
    capture_manifest: String,
    #[serde(default)]
    hygiene: HygienePolicy,
    #[serde(default)]
    suite: BTreeMap<String, RawVerifySuite>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawVerifySuite {
    #[serde(default)]
    cargo_fmt: bool,
    #[serde(default)]
    cargo_clippy: bool,
    #[serde(default)]
    cargo_doc: bool,
    #[serde(default)]
    cargo_test: bool,
    cargo_test_filter: Option<String>,
    #[serde(default)]
    hygiene: bool,
    lean_boundary: Option<LeanBoundarySpec>,
    #[serde(default)]
    rustc_tests: Vec<RustcTestSpec>,
    #[serde(default)]
    captures: Vec<String>,
    #[serde(default)]
    captures_all: bool,
    lean: Option<LeanBuildSpec>,
    lean_modules: Option<LeanModulesSpec>,
}

fn default_capture_manifest() -> String {
    "proofs/capture.toml".to_owned()
}

fn default_edition() -> String {
    "2024".to_owned()
}

const fn default_true() -> bool {
    true
}

impl VerifySuite {
    fn require_checks(&self, skip_lean: bool) -> Result<(), VerifyError> {
        if self.cargo_fmt
            || self.cargo_clippy
            || self.cargo_doc
            || self.cargo_test
            || self.cargo_test_filter.is_some()
            || self.hygiene
            || (self.lean_boundary.is_some() && !skip_lean)
            || !self.rustc_tests.is_empty()
            || !self.captures.is_empty()
            || self.captures_all
            || (self.lean.is_some() && !skip_lean)
            || (self.lean_modules.is_some() && !skip_lean)
        {
            Ok(())
        } else {
            Err(VerifyError::InvalidManifest(format!(
                "suite `{}` has no enabled checks",
                self.name
            )))
        }
    }
}

impl VerifyManifest {
    /// Loads and validates a `verify.toml` manifest from disk.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::Io`], [`VerifyError::Parse`], or
    /// [`VerifyError::InvalidManifest`].
    pub fn load(path: &Path) -> Result<Self, VerifyError> {
        let content = fs::read_to_string(path)
            .map_err(|e| VerifyError::io(format!("cannot read {}", path.display()), e))?;
        Self::parse(&content, path)
    }

    /// Parses and validates `verify.toml` content.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::Parse`] or [`VerifyError::InvalidManifest`].
    pub fn parse(content: &str, path: &Path) -> Result<Self, VerifyError> {
        let raw: RawVerifyManifest =
            toml::from_str(content).map_err(|source| VerifyError::Parse {
                path: path.to_path_buf(),
                source,
            })?;
        validate_relative_path(&raw.capture_manifest, "capture_manifest")?;
        if let Some(inv) = &raw.hygiene.release_inventory {
            validate_relative_path(&inv.to_string_lossy(), "hygiene.release_inventory")?;
        }
        for prefix in &raw.hygiene.allowed_script_prefixes {
            validate_relative_path(
                prefix.trim_end_matches('/'),
                "hygiene.allowed_script_prefixes",
            )?;
        }
        for extra in &raw.hygiene.extra_roots {
            validate_relative_path(extra.trim_end_matches('/'), "hygiene.extra_roots")?;
        }
        if raw.suite.is_empty() {
            return Err(VerifyError::InvalidManifest(
                "manifest must define at least one [suite.<name>]".into(),
            ));
        }

        let mut suites = BTreeMap::new();
        for (name, spec) in raw.suite {
            validate_suite_name(&name)?;
            if spec.captures_all && !spec.captures.is_empty() {
                return Err(VerifyError::InvalidManifest(format!(
                    "suite `{name}` cannot set both `captures_all = true` and `captures`"
                )));
            }
            if let Some(filter) = &spec.cargo_test_filter {
                validate_token(filter, &format!("suite.{name}.cargo_test_filter"))?;
            }
            for test in &spec.rustc_tests {
                validate_relative_path(&test.source, &format!("suite.{name}.rustc_tests.source"))?;
                if !matches!(test.edition.as_str(), "2021" | "2024") {
                    return Err(VerifyError::InvalidManifest(format!(
                        "suite `{name}`: unsupported edition `{}`",
                        test.edition
                    )));
                }
                if let Some(tc) = &test.toolchain {
                    validate_token(tc, &format!("suite.{name}.rustc_tests.toolchain"))?;
                }
            }
            for cap in &spec.captures {
                crate::capture::manifest::validate_capture_name(cap)
                    .map_err(|e| VerifyError::InvalidManifest(format!("suite {name}: {e}")))?;
            }
            if let Some(boundary) = &spec.lean_boundary {
                lean_modules::validate_boundary_spec(&name, boundary)?;
            }
            if let Some(lean) = &spec.lean {
                validate_relative_path(&lean.dir, &format!("suite.{name}.lean.dir"))?;
                if let Some(tc) = &lean.toolchain {
                    validate_token(tc, &format!("suite.{name}.lean.toolchain"))?;
                }
                for entry in &lean.stage_copy {
                    validate_relative_path(entry, &format!("suite.{name}.lean.stage_copy"))?;
                }
                for module in &lean.cache_get {
                    validate_lean_module(module, &format!("suite.{name}.lean.cache_get"))?;
                }
                for target in &lean.targets {
                    validate_lean_module(target, &format!("suite.{name}.lean.targets"))?;
                }
            }
            if let Some(lm) = &spec.lean_modules {
                lean_modules::validate_spec(&name, lm)?;
            }
            let suite = VerifySuite {
                name,
                cargo_fmt: spec.cargo_fmt,
                cargo_clippy: spec.cargo_clippy,
                cargo_doc: spec.cargo_doc,
                cargo_test: spec.cargo_test,
                cargo_test_filter: spec.cargo_test_filter,
                hygiene: spec.hygiene,
                lean_boundary: spec.lean_boundary,
                rustc_tests: spec.rustc_tests,
                captures: spec.captures,
                captures_all: spec.captures_all,
                lean: spec.lean,
                lean_modules: spec.lean_modules,
            };
            suite.require_checks(false)?;
            suites.insert(suite.name.clone(), suite);
        }

        Ok(Self {
            capture_manifest: raw.capture_manifest,
            hygiene: raw.hygiene,
            suites,
        })
    }

    /// Looks up a named suite.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::UnknownSuite`] if `name` is not declared.
    pub fn suite(&self, name: &str) -> Result<&VerifySuite, VerifyError> {
        self.suites
            .get(name)
            .ok_or_else(|| VerifyError::UnknownSuite(name.to_owned()))
    }
}

/// Runs one or more verification suites, sharing one staged Charon/Aeneas
/// toolchain across all capture checks.
///
/// # Errors
///
/// Returns the first [`VerifyError`] encountered.
pub fn run_suites(
    manifest: &VerifyManifest,
    suite_names: &[String],
    repo_root: &Path,
    options: &VerifyOptions,
) -> Result<Vec<SuiteOutcome>, VerifyError> {
    Run::default().execute(manifest, suite_names, repo_root, options)
}

/// Maximum encoded size of a local verification receipt.
pub const MAX_RECEIPT_BYTES: usize = 1024 * 1024;

/// Observations from one invocation, including a partial or failed run.
#[derive(Debug, Default)]
pub struct VerificationTrace {
    /// Obligations in execution order.
    pub steps: Vec<StepEvidence>,
    /// Bytes actually parsed for capture setup, when read.
    pub capture_manifest_sha256: Option<wills::Sha256>,
}

/// Runs the same checks as [`run_suites`], retaining evidence even on failure.
///
/// Evidence follows suite and check order. A failed `captures_all` expansion
/// uses `capture:*` when the manifest could not supply target names.
/// An oversized trace fails before check execution and has no steps.
pub fn run_suites_traced(
    manifest: &VerifyManifest,
    suite_names: &[String],
    repo_root: &Path,
    options: &VerifyOptions,
) -> (VerificationTrace, Result<Vec<SuiteOutcome>, VerifyError>) {
    run_suites_traced_inner(manifest, suite_names, repo_root, options, None)
}

#[cfg(test)]
fn run_suites_traced_with_lean(
    manifest: &VerifyManifest,
    suite_names: &[String],
    repo_root: &Path,
    options: &VerifyOptions,
    compiler: lean_modules::ResolvedLean,
) -> (VerificationTrace, Result<Vec<SuiteOutcome>, VerifyError>) {
    run_suites_traced_inner(manifest, suite_names, repo_root, options, Some(compiler))
}

fn run_suites_traced_inner(
    manifest: &VerifyManifest,
    suite_names: &[String],
    repo_root: &Path,
    options: &VerifyOptions,
    lean_compiler: Option<lean_modules::ResolvedLean>,
) -> (VerificationTrace, Result<Vec<SuiteOutcome>, VerifyError>) {
    let mut trace = VerificationTrace::default();
    if let Err(error) = trace::check_budget(manifest, suite_names, None) {
        return (trace, Err(error));
    }
    #[cfg(not(test))]
    let _ = lean_compiler;
    let mut run = Run {
        captures: None,
        trace: Some(&mut trace),
        #[cfg(test)]
        lean_compiler,
    };
    let result = run.execute(manifest, suite_names, repo_root, options);
    if let Err(error) = &result {
        let captures = run.captures;
        if captures.is_some()
            && trace::check_budget(manifest, suite_names, captures.as_ref()).is_err()
        {
            return (trace, result);
        }
        trace::finish(
            &mut trace.steps,
            manifest,
            suite_names,
            captures.as_ref(),
            options.skip_lean,
            error,
        );
    }
    (trace, result)
}

// Keep the exact manifest used for execution even if toolchain staging fails.
#[derive(Default)]
struct Run<'a> {
    captures: Option<CaptureManifest>,
    trace: Option<&'a mut VerificationTrace>,
    #[cfg(test)]
    lean_compiler: Option<lean_modules::ResolvedLean>,
}

impl Run<'_> {
    fn execute(
        &mut self,
        manifest: &VerifyManifest,
        suite_names: &[String],
        repo_root: &Path,
        options: &VerifyOptions,
    ) -> Result<Vec<SuiteOutcome>, VerifyError> {
        let repo_root = fs::canonicalize(repo_root)
            .map_err(|e| VerifyError::io(format!("cannot resolve {}", repo_root.display()), e))?;

        let selected: Vec<&VerifySuite> = suite_names
            .iter()
            .map(|name| manifest.suite(name))
            .collect::<Result<_, _>>()?;

        let requester = selected
            .iter()
            .find(|s| s.captures_all || !s.captures.is_empty());

        let toolchain = if let Some(requester) = requester {
            let failure = |e: crate::capture::CaptureError| VerifyError::CaptureFailed {
                suite: requester.name.clone(),
                detail: e.to_string(),
            };
            let cap_path = repo_root.join(&manifest.capture_manifest);
            let source = CaptureManifest::read_source(&cap_path).map_err(failure)?;
            if let Some(trace) = &mut self.trace {
                trace.capture_manifest_sha256 = Some(wills::Sha256::of(source.as_bytes()));
            }
            let captures = self
                .captures
                .insert(CaptureManifest::parse(&source).map_err(failure)?);
            if self.trace.is_some() {
                trace::check_budget(manifest, suite_names, Some(captures))?;
            }
            let aeneas_root =
                resolve_aeneas_root(options.aeneas_root.as_deref()).map_err(failure)?;
            Some(verify_and_stage(&captures.toolchain, &aeneas_root, None).map_err(failure)?)
        } else {
            None
        };

        let mut outcomes = Vec::with_capacity(selected.len());
        #[cfg(test)]
        let lean_compiler = self.lean_compiler.as_ref();
        #[cfg(not(test))]
        let lean_compiler: Option<&lean_modules::ResolvedLean> = None;
        for suite in selected {
            outcomes.push(run_suite_inner(
                suite,
                &manifest.hygiene,
                &repo_root,
                self.captures.as_ref().zip(toolchain.as_ref()),
                options,
                self.trace.as_mut().map(|trace| &mut trace.steps),
                lean_compiler,
            )?);
        }
        Ok(outcomes)
    }
}

/// Combined static Lean verification plan for a suite, resolved under a single
/// shared `proofs/` read lease so `lean_boundary` and `lean_modules` observe
/// the same proof generation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SuiteLeanPlan {
    /// Resolved `lean_boundary` plan when configured on the suite.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_boundary: Option<LeanBoundaryPlan>,
    /// Resolved `lean_modules` plan when configured on the suite.
    pub lean_modules: Option<LeanModulesPlan>,
}

/// Resolves a suite's configured `lean_boundary` and `lean_modules` checks
/// under a single shared `proofs/` read lease so a concurrent capture writer
/// cannot publish a different generation between them.
///
/// # Errors
///
/// Returns [`VerifyError::CaptureFailed`] if a capture writer holds `proofs/`,
/// or the underlying [`VerifyError`] from boundary or module-set planning.
pub fn plan_suite_lean(
    suite: &VerifySuite,
    repo_root: &Path,
) -> Result<SuiteLeanPlan, VerifyError> {
    plan_suite_lean_with_hook(suite, repo_root, || {})
}

fn plan_suite_lean_with_hook(
    suite: &VerifySuite,
    repo_root: &Path,
    between: impl FnOnce(),
) -> Result<SuiteLeanPlan, VerifyError> {
    if suite.lean_boundary.is_none() && suite.lean_modules.is_none() {
        return Ok(SuiteLeanPlan {
            lean_boundary: None,
            lean_modules: None,
        });
    }
    let canonical = fs::canonicalize(repo_root)
        .map_err(|e| VerifyError::io(format!("cannot resolve {}", repo_root.display()), e))?;
    let proofs = canonical.join("proofs");
    let _lease = if proofs.is_dir() {
        Some(lock_proofs_dir(&proofs, CaptureAction::Check).map_err(|e| {
            VerifyError::CaptureFailed {
                suite: suite.name.clone(),
                detail: e.to_string(),
            }
        })?)
    } else {
        None
    };
    let lean_boundary = if let Some(spec) = &suite.lean_boundary {
        Some(plan_lean_boundary_checked(&suite.name, &canonical, spec)?)
    } else {
        None
    };
    between();
    let lean_modules = if let Some(spec) = &suite.lean_modules {
        Some(lean_modules::plan(&suite.name, &canonical, spec)?)
    } else {
        None
    };
    Ok(SuiteLeanPlan {
        lean_boundary,
        lean_modules,
    })
}

/// Resolves and audits the static boundary/trust plan for a suite's
/// `lean_boundary` check without invoking Lean.
///
/// Acquires the shared `proofs/` read lease when `proofs/` exists so the audit
/// never observes a half-published capture.
///
/// # Errors
///
/// Returns [`VerifyError::InvalidManifest`] if the suite has no
/// `lean_boundary` check or fails validation, [`VerifyError::CaptureFailed`]
/// if a capture writer holds `proofs/`, or [`VerifyError::LeanBoundaryFailed`]
/// if boundary or proof-trust rules fail.
pub fn plan_lean_boundary(
    suite: &VerifySuite,
    repo_root: &Path,
) -> Result<LeanBoundaryPlan, VerifyError> {
    let spec = suite.lean_boundary.as_ref().ok_or_else(|| {
        VerifyError::InvalidManifest(format!("suite `{}` has no lean_boundary check", suite.name))
    })?;
    let canonical = fs::canonicalize(repo_root)
        .map_err(|e| VerifyError::io(format!("cannot resolve {}", repo_root.display()), e))?;
    let proofs = canonical.join("proofs");
    let _lease = if proofs.is_dir() {
        Some(lock_proofs_dir(&proofs, CaptureAction::Check).map_err(|e| {
            VerifyError::CaptureFailed {
                suite: suite.name.clone(),
                detail: e.to_string(),
            }
        })?)
    } else {
        None
    };
    plan_lean_boundary_checked(&suite.name, &canonical, spec)
}

/// Resolves the static import-ordered compile plan for a suite's
/// `lean_modules` check without invoking Lean.
///
/// Acquires the shared `proofs/` read lease when `proofs/` exists so the plan
/// never observes a half-published capture.
///
/// # Errors
///
/// Returns [`VerifyError::InvalidManifest`] if the suite has no `lean_modules`
/// check or fails validation, [`VerifyError::CaptureFailed`] if a capture
/// writer holds `proofs/`, or [`VerifyError::LeanModulesFailed`] if indexing or
/// closure fails.
pub fn plan_lean_modules(
    suite: &VerifySuite,
    repo_root: &Path,
) -> Result<LeanModulesPlan, VerifyError> {
    let spec = suite.lean_modules.as_ref().ok_or_else(|| {
        VerifyError::InvalidManifest(format!("suite `{}` has no lean_modules check", suite.name))
    })?;
    let canonical = fs::canonicalize(repo_root)
        .map_err(|e| VerifyError::io(format!("cannot resolve {}", repo_root.display()), e))?;
    let proofs = canonical.join("proofs");
    let _lease = if proofs.is_dir() {
        Some(lock_proofs_dir(&proofs, CaptureAction::Check).map_err(|e| {
            VerifyError::CaptureFailed {
                suite: suite.name.clone(),
                detail: e.to_string(),
            }
        })?)
    } else {
        None
    };
    lean_modules::plan(&suite.name, &canonical, spec)
}

/// Runs a single verification suite with [`HygienePolicy::default`].
///
/// # Errors
///
/// Returns [`VerifyError`] if any enabled check fails.
pub fn run_suite(
    suite: &VerifySuite,
    repo_root: &Path,
    capture_ctx: Option<(&CaptureManifest, &VerifiedToolchain)>,
    options: &VerifyOptions,
) -> Result<SuiteOutcome, VerifyError> {
    run_suite_inner(
        suite,
        &HygienePolicy::default(),
        repo_root,
        capture_ctx,
        options,
        None,
        None,
    )
}

fn run_suite_inner(
    suite: &VerifySuite,
    hygiene_policy: &HygienePolicy,
    repo_root: &Path,
    capture_ctx: Option<(&CaptureManifest, &VerifiedToolchain)>,
    options: &VerifyOptions,
    mut evidence: Option<&mut Vec<StepEvidence>>,
    lean_compiler: Option<&lean_modules::ResolvedLean>,
) -> Result<SuiteOutcome, VerifyError> {
    let canonical = fs::canonicalize(repo_root)
        .map_err(|e| VerifyError::io(format!("cannot resolve {}", repo_root.display()), e))?;
    let repo_root = canonical.as_path();
    suite.require_checks(options.skip_lean)?;
    let mut outcome = SuiteOutcome {
        suite: suite.name.clone(),
        captures_checked: 0,
        lean_built: false,
        lean_boundary: None,
        lean_modules: None,
    };
    let mut generation = None;
    for check in suite.checks(capture_ctx.map(|(m, _)| m)) {
        if matches!(
            check,
            Check::Lean(_) | Check::LeanBoundary(_) | Check::LeanModules(_)
        ) && options.skip_lean
        {
            if let Some(steps) = &mut evidence {
                steps.push(check.evidence(&suite.name, StepOutcome::Skipped));
            }
            continue;
        }

        let result = run_check(
            check,
            suite,
            hygiene_policy,
            repo_root,
            capture_ctx,
            options,
            &mut generation,
            lean_compiler,
            &mut outcome,
        );
        if let Some(steps) = &mut evidence {
            let status = if result.is_ok() {
                StepOutcome::Executed
            } else {
                StepOutcome::Failed
            };
            steps.push(check.evidence(&suite.name, status));
        }
        result?;
        match check {
            Check::Capture(_) => outcome.captures_checked += 1,
            Check::Lean(_) | Check::LeanModules(_) => outcome.lean_built = true,
            _ => {}
        }
    }
    Ok(outcome)
}

#[allow(clippy::too_many_arguments)]
fn run_check(
    check: Check<'_>,
    suite: &VerifySuite,
    hygiene_policy: &HygienePolicy,
    repo_root: &Path,
    capture_ctx: Option<(&CaptureManifest, &VerifiedToolchain)>,
    options: &VerifyOptions,
    generation: &mut Option<ProofsLock>,
    lean_compiler: Option<&lean_modules::ResolvedLean>,
    outcome: &mut SuiteOutcome,
) -> Result<(), VerifyError> {
    // Keep the lease across captures and any consuming Lean step.
    if generation.is_none()
        && matches!(
            check,
            Check::LeanBoundary(_) | Check::Capture(_) | Check::Lean(_) | Check::LeanModules(_)
        )
    {
        let proofs = repo_root.join("proofs");
        if matches!(check, Check::Capture(_)) || proofs.is_dir() {
            *generation = Some(lock_proofs_dir(&proofs, CaptureAction::Check).map_err(|e| {
                VerifyError::CaptureFailed {
                    suite: suite.name.clone(),
                    detail: e.to_string(),
                }
            })?);
        }
    }
    match check {
        Check::Hygiene => {
            let report = check_workspace(repo_root, hygiene_policy).map_err(|detail| {
                VerifyError::HygieneFailed {
                    suite: suite.name.clone(),
                    detail,
                }
            })?;
            if !report.is_clean() {
                let preview: Vec<String> = report
                    .findings
                    .iter()
                    .take(5)
                    .map(ToString::to_string)
                    .collect();
                let suffix = if report.findings.len() > 5 {
                    format!(" (and {} more)", report.findings.len() - 5)
                } else {
                    String::new()
                };
                return Err(VerifyError::HygieneFailed {
                    suite: suite.name.clone(),
                    detail: format!(
                        "{} finding(s): {}{suffix}",
                        report.findings.len(),
                        preview.join("; ")
                    ),
                });
            }
        }

        Check::LeanBoundary(spec) => {
            outcome.lean_boundary = Some(run_lean_boundary(&suite.name, repo_root, spec)?);
        }

        Check::CargoFmt => {
            run_checked_command(
                &suite.name,
                "cargo fmt",
                Command::new("cargo")
                    .current_dir(repo_root)
                    .args(["fmt", "--all", "--", "--check"]),
                CARGO_TIMEOUT,
            )?;
        }

        Check::CargoClippy => {
            run_checked_command(
                &suite.name,
                "cargo clippy",
                Command::new("cargo").current_dir(repo_root).args([
                    "clippy",
                    "--locked",
                    "--workspace",
                    "--all-features",
                    "--all-targets",
                    "--",
                    "-D",
                    "warnings",
                ]),
                CARGO_TIMEOUT,
            )?;
        }

        Check::CargoDoc => {
            run_checked_command(
                &suite.name,
                "cargo doc",
                Command::new("cargo")
                    .current_dir(repo_root)
                    .env("RUSTDOCFLAGS", "-D warnings")
                    .args(["doc", "--locked", "--workspace", "--no-deps"]),
                CARGO_TIMEOUT,
            )?;
        }

        Check::CargoTest => {
            run_checked_command(
                &suite.name,
                "cargo test",
                Command::new("cargo").current_dir(repo_root).args([
                    "test",
                    "--locked",
                    "--workspace",
                    "--all-features",
                ]),
                CARGO_TIMEOUT,
            )?;
        }

        Check::CargoTestFilter(filter) => {
            const STEP: &str = "cargo test (filtered)";
            let output = checked_output(
                &suite.name,
                STEP,
                Command::new("cargo").current_dir(repo_root).args([
                    "test", "--locked", "--lib", filter, "--", "--color", "never",
                ]),
                CARGO_TIMEOUT,
            )?;
            let ran_tests = String::from_utf8_lossy(&output.stdout).lines().any(|line| {
                line.strip_prefix("test result: ok. ")
                    .and_then(|s| s.split_once(" passed; "))
                    .and_then(|(count, _)| count.parse::<usize>().ok())
                    .is_some_and(|count| count > 0)
            });
            if !ran_tests {
                return Err(VerifyError::CommandFailed {
                    suite: suite.name.clone(),
                    step: STEP,
                    detail: format!("no passing libtest result for filter {filter:?}"),
                });
            }
        }

        Check::RustcTest(_, test) => {
            run_rustc_test(&suite.name, repo_root, test, options.keep_scratch)?
        }
        Check::Capture(target) => {
            let (cap_manifest, toolchain) =
                capture_ctx.ok_or_else(|| VerifyError::CaptureFailed {
                    suite: suite.name.clone(),
                    detail: "capture toolchain not staged".into(),
                })?;
            let failure = |e: crate::capture::CaptureError| VerifyError::CaptureFailed {
                suite: suite.name.clone(),
                detail: e.to_string(),
            };
            let spec = cap_manifest.capture(target).map_err(failure)?;
            run_capture(
                cap_manifest,
                spec,
                toolchain,
                repo_root,
                CaptureAction::Check,
                options.keep_scratch,
            )
            .map_err(failure)?;
        }
        Check::Lean(spec) => run_lean_build(&suite.name, repo_root, spec, options)?,
        Check::LeanModules(spec) => {
            outcome.lean_modules = Some(lean_modules::run(
                &suite.name,
                repo_root,
                spec,
                options,
                lean_compiler,
            )?);
        }
    }
    Ok(())
}

fn join_repo_rel(dir: &str, file: &str) -> String {
    let mut parts: Vec<String> = Path::new(dir)
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    parts.push(file.to_owned());
    parts.join("/")
}

fn plan_lean_boundary_checked(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanBoundarySpec,
) -> Result<LeanBoundaryPlan, VerifyError> {
    lean_modules::validate_boundary_spec(suite_name, spec)?;
    let Some(workspace) = &spec.workspace else {
        return lean_modules::plan_roots_boundary(suite_name, repo_root, spec);
    };
    let fail = |detail: String| VerifyError::LeanBoundaryFailed {
        suite: suite_name.to_owned(),
        detail,
    };
    let (policy_rel, policy_text) = match &spec.policy {
        Some(rel) => (
            rel.clone(),
            Some(lean_modules::read_policy_file(repo_root, rel).map_err(&fail)?),
        ),
        None => (join_repo_rel(workspace, "boundary-policy.toml"), None),
    };
    let policy_override = policy_text
        .as_deref()
        .map(|text| (policy_rel.as_str(), text));
    let audit =
        mercies::lean::host::check_boundary_in_repo(repo_root, workspace, policy_override, None)
            .map_err(fail)?;
    if !audit.report.is_ok() {
        let preview: Vec<String> = audit
            .report
            .violations
            .iter()
            .take(5)
            .map(|v| mercies::lean::quote::quote(&v.to_string(), 1024))
            .collect();
        return Err(fail(format!(
            "{} boundary violation(s): {}",
            audit.report.total_violations,
            preview.join("; ")
        )));
    }
    Ok(LeanBoundaryPlan {
        suite: suite_name.to_owned(),
        workspace: Some(workspace.clone()),
        roots: Vec::new(),
        modules: Vec::new(),
        excluded: Vec::new(),
        boundary_audit: BoundaryPlanSummary {
            policy: policy_rel,
            policy_sha256: audit.policy_sha256,
            nodes: audit.report.nodes,
            workspace_edges: audit.report.workspace_edges,
            lane_checked: audit.report.lane_checked,
            trust_checked: audit.report.trust_checked,
            trust_forbid: audit
                .trust_forbid
                .into_iter()
                .map(|k| k.as_str().to_owned())
                .collect(),
        },
    })
}

fn run_lean_boundary(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanBoundarySpec,
) -> Result<BoundaryPlanSummary, VerifyError> {
    plan_lean_boundary_checked(suite_name, repo_root, spec).map(|plan| plan.boundary_audit)
}

fn run_rustc_test(
    suite_name: &str,
    repo_root: &Path,
    spec: &RustcTestSpec,
    keep_scratch: bool,
) -> Result<(), VerifyError> {
    let scratch = ScratchDir::create("merci-rustc-test", keep_scratch).map_err(|e| {
        VerifyError::CommandFailed {
            suite: suite_name.to_owned(),
            step: "rustc --test",
            detail: e.to_string(),
        }
    })?;
    let bin = scratch.path().join("test-runner");
    let source = repo_root.join(&spec.source);
    let mut cmd = if let Some(tc) = &spec.toolchain {
        let mut c = Command::new("rustup");
        c.args(["run", tc, "rustc"]);
        c
    } else {
        Command::new("rustc")
    };
    cmd.current_dir(repo_root)
        .arg("--test")
        .arg("--edition")
        .arg(&spec.edition)
        .args(["-D", "warnings"]);
    if spec.deny_missing_docs {
        cmd.args(["-D", "missing_docs"]);
    }
    if spec.forbid_unsafe {
        cmd.args(["-F", "unsafe_code"]);
    }
    cmd.arg(&source).arg("-o").arg(&bin);
    run_checked_command(suite_name, "rustc --test compile", &mut cmd, CARGO_TIMEOUT)?;
    run_checked_command(
        suite_name,
        "rustc --test run",
        Command::new(&bin).current_dir(repo_root),
        CARGO_TIMEOUT,
    )
}

fn run_lean_build(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanBuildSpec,
    options: &VerifyOptions,
) -> Result<(), VerifyError> {
    let src_dir = repo_root.join(&spec.dir);
    let _staged: Option<ScratchDir>;
    let work_dir = if spec.stage_copy.is_empty() {
        _staged = None;
        src_dir.clone()
    } else {
        let scratch =
            ScratchDir::create("merci-verify-lean", options.keep_scratch).map_err(|e| {
                VerifyError::CommandFailed {
                    suite: suite_name.to_owned(),
                    step: "lake stage",
                    detail: e.to_string(),
                }
            })?;
        for rel in &spec.stage_copy {
            copy_recursive(&src_dir.join(rel), &scratch.path().join(rel))?;
        }
        let dir = scratch.path().to_path_buf();
        _staged = Some(scratch);
        dir
    };

    let toolchain = match &spec.toolchain {
        Some(tc) => tc.clone(),
        None => fs::read_to_string(work_dir.join("lean-toolchain"))
            .map_err(|e| {
                VerifyError::io(
                    format!("cannot read {}/lean-toolchain", work_dir.display()),
                    e,
                )
            })?
            .trim()
            .to_owned(),
    };
    if toolchain.is_empty() {
        return Err(VerifyError::InvalidManifest(format!(
            "empty lean-toolchain in {}",
            work_dir.display()
        )));
    }

    if !spec.cache_get.is_empty() && !options.skip_cache_get {
        let mut cmd = hermetic_elan_command(&work_dir);
        cmd.args([
            "run",
            "--install",
            &toolchain,
            "lake",
            "--no-cache",
            "exe",
            "cache",
            "get",
        ]);
        cmd.args(&spec.cache_get);
        run_checked_command(suite_name, "lake cache get", &mut cmd, LAKE_TIMEOUT)?;
    }

    let mut build = hermetic_elan_command(&work_dir);
    build.args(["run", &toolchain, "lake", "--no-cache", "build"]);
    build.args(&spec.targets);
    run_checked_command(suite_name, "lake build", &mut build, LAKE_TIMEOUT)
}

fn hermetic_elan_command(work_dir: &Path) -> Command {
    let mut cmd = Command::new("elan");
    cmd.current_dir(work_dir);
    cmd.env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    if let Some(home) = env::var_os("HOME") {
        let elan_home = env::var_os("ELAN_HOME")
            .unwrap_or_else(|| PathBuf::from(&home).join(".elan").into_os_string());
        cmd.env("HOME", home);
        cmd.env("ELAN_HOME", elan_home);
    } else if let Some(elan_home) = env::var_os("ELAN_HOME") {
        cmd.env("ELAN_HOME", elan_home);
    }
    if let Some(tmpdir) = env::var_os("TMPDIR") {
        cmd.env("TMPDIR", tmpdir);
    }
    cmd.env("GIT_CONFIG_GLOBAL", "/dev/null");
    cmd.env("GIT_CONFIG_NOSYSTEM", "1");
    cmd.env("GIT_ATTR_NOSYSTEM", "1");
    cmd.env("GIT_CONFIG_COUNT", "3");
    cmd.env("GIT_CONFIG_KEY_0", "core.hooksPath");
    cmd.env("GIT_CONFIG_VALUE_0", "/dev/null");
    cmd.env("GIT_CONFIG_KEY_1", "core.autocrlf");
    cmd.env("GIT_CONFIG_VALUE_1", "false");
    cmd.env("GIT_CONFIG_KEY_2", "core.attributesFile");
    cmd.env("GIT_CONFIG_VALUE_2", "/dev/null");
    cmd.env("LAKE_ARTIFACT_CACHE", "false");
    let lake_cache = env::var_os("LAKE_CACHE_DIR")
        .unwrap_or_else(|| work_dir.join(".lake/lake-cache").into_os_string());
    let mathlib_cache = env::var_os("MATHLIB_CACHE_DIR")
        .unwrap_or_else(|| work_dir.join(".lake/mathlib-cache").into_os_string());
    cmd.env("LAKE_CACHE_DIR", lake_cache);
    cmd.env("MATHLIB_CACHE_DIR", mathlib_cache);
    cmd
}

fn copy_recursive(src: &Path, dst: &Path) -> Result<(), VerifyError> {
    let meta = fs::metadata(src)
        .map_err(|e| VerifyError::io(format!("cannot stat {}", src.display()), e))?;
    if meta.is_dir() {
        fs::create_dir_all(dst)
            .map_err(|e| VerifyError::io(format!("cannot create {}", dst.display()), e))?;
        for entry in fs::read_dir(src)
            .map_err(|e| VerifyError::io(format!("cannot read {}", src.display()), e))?
        {
            let entry =
                entry.map_err(|e| VerifyError::io(format!("cannot scan {}", src.display()), e))?;
            copy_recursive(&entry.path(), &dst.join(entry.file_name()))?;
        }
    } else {
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| VerifyError::io(format!("cannot create {}", parent.display()), e))?;
        }
        fs::copy(src, dst).map_err(|e| {
            VerifyError::io(
                format!("cannot copy {} to {}", src.display(), dst.display()),
                e,
            )
        })?;
    }
    Ok(())
}

fn run_checked_command(
    suite_name: &str,
    step: &'static str,
    cmd: &mut Command,
    timeout: Duration,
) -> Result<(), VerifyError> {
    checked_output(suite_name, step, cmd, timeout).map(drop)
}

fn checked_output(
    suite_name: &str,
    step: &'static str,
    cmd: &mut Command,
    timeout: Duration,
) -> Result<exec::Captured, VerifyError> {
    let captured = exec::run(cmd, None, timeout).map_err(|detail| VerifyError::CommandFailed {
        suite: suite_name.to_owned(),
        step,
        detail,
    })?;
    if !captured.status.success() {
        return Err(VerifyError::CommandFailed {
            suite: suite_name.to_owned(),
            step,
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    Ok(captured)
}

fn validate_suite_name(name: &str) -> Result<(), VerifyError> {
    let ok = !name.is_empty()
        && name.as_bytes()[0].is_ascii_alphanumeric()
        && name
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_'));
    if !ok {
        return Err(VerifyError::InvalidManifest(format!(
            "invalid identifier `{name}`"
        )));
    }
    Ok(())
}

fn validate_relative_path(raw: &str, field: &str) -> Result<(), VerifyError> {
    if raw.is_empty() {
        return Err(VerifyError::InvalidManifest(format!("{field} is empty")));
    }
    let path = Path::new(raw);
    if path.is_absolute() {
        return Err(VerifyError::InvalidManifest(format!(
            "{field} must be relative: `{}`",
            mercies::lean::quote::quote(raw, 256)
        )));
    }
    for comp in path.components() {
        if !matches!(comp, Component::Normal(_)) {
            return Err(VerifyError::InvalidManifest(format!(
                "{field} contains forbidden path component: `{}`",
                mercies::lean::quote::quote(raw, 256)
            )));
        }
    }
    Ok(())
}

fn validate_token(raw: &str, field: &str) -> Result<(), VerifyError> {
    if raw.is_empty()
        || raw.starts_with('-')
        || raw.bytes().any(|b| b.is_ascii_whitespace() || b == 0)
    {
        return Err(VerifyError::InvalidManifest(format!(
            "{field} contains invalid token `{raw}`"
        )));
    }
    Ok(())
}

fn validate_lean_module(raw: &str, field: &str) -> Result<(), VerifyError> {
    let ok = !raw.is_empty()
        && !raw.starts_with('-')
        && !raw.starts_with('.')
        && !raw.ends_with('.')
        && !raw.contains("..")
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_'));
    if !ok {
        return Err(VerifyError::InvalidManifest(format!(
            "{field} contains invalid Lean module `{raw}`"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concurrent_capture_write_excludes_a_lean_suite_before_staging() {
        let root = ScratchDir::create("suite-lock", false).unwrap();
        let proofs = root.path().join("proofs");
        fs::create_dir(&proofs).unwrap();
        let manifest = VerifyManifest::parse(
            "[suite.default.lean]\ndir='proofs'\nstage_copy=['A.lean']",
            Path::new("verify.toml"),
        )
        .unwrap();
        let _writer = lock_proofs_dir(&proofs, CaptureAction::Write).unwrap();
        let outcome = run_suite(
            manifest.suite("default").unwrap(),
            root.path(),
            None,
            &VerifyOptions::default(),
        );
        assert!(
            matches!(outcome,Err(VerifyError::CaptureFailed{detail,..}) if detail.contains("another merci capture"))
        );
        let (trace, result) = run_suites_traced(
            &manifest,
            &["default".into(), "default".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::CaptureFailed { .. })));
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite":"default", "check":"lean", "outcome":"failed"},
                {"suite":"default", "check":"lean", "outcome":"blocked"}
            ])
        );
    }

    #[test]
    fn direct_suite_resolves_relative_root_once() {
        let root = ScratchDir::create_in(Path::new("."), "suite-relative", false).unwrap();
        let rel = Path::new(root.path().file_name().unwrap());
        fs::write(
            root.path().join("replay.rs"),
            "//! Fixture.\n#[test] fn it_runs(){}",
        )
        .unwrap();
        let manifest = VerifyManifest::parse(
            "[suite.focus]\nrustc_tests=[{source='replay.rs'}]",
            Path::new("verify.toml"),
        )
        .unwrap();
        run_suite(
            manifest.suite("focus").unwrap(),
            rel,
            None,
            &VerifyOptions::default(),
        )
        .unwrap();
    }

    #[test]
    fn setup_failure_names_the_suite_requesting_capture() {
        let root = ScratchDir::create("suite-setup", false).unwrap();
        let manifest = VerifyManifest::parse(
            "[suite.first]\ncargo_fmt=true\n[suite.second]\ncaptures=['Demo','_kernel']",
            Path::new("verify.toml"),
        )
        .unwrap();
        let result = run_suites(
            &manifest,
            &["first".into(), "second".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::CaptureFailed{suite,..}) if suite=="second"));
    }

    #[test]
    fn empty_or_fully_skipped_suites_fail() {
        let path = Path::new("verify.toml");
        assert!(VerifyManifest::parse("[suite.default]", path).is_err());
        let lean = VerifyManifest::parse("[suite.default.lean]\ndir='proofs'", path).unwrap();
        assert!(lean.suite("default").unwrap().require_checks(true).is_err());
        assert!(VerifyManifest::parse("[suite.default]\ncargo_test_filter='demo'", path).is_ok());
    }

    #[test]
    fn parses_valid_verify_manifest() {
        let toml = r#"
[suite.default]
cargo_fmt = true
cargo_clippy = true
cargo_test = true
captures = ["transverse-slots"]

[suite.default.lean]
dir = "proofs"
stage_copy = ["lean-toolchain", "lakefile.toml", "Mhd.lean", "Mhd"]
cache_get = ["Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring"]
targets = ["Mhd"]

[suite.replay]
rustc_tests = [{ source = "src/signed_current_replay.rs", toolchain = "nightly-2026-06-01" }]
captures = ["signed-current-replay"]

[suite.replay.lean]
dir = "proofs/replay-check"
toolchain = "leanprover/lean4:v4.31.0"
"#;
        let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
        assert_eq!(manifest.capture_manifest, "proofs/capture.toml");
        assert_eq!(manifest.suites.len(), 2);
        let def = manifest.suite("default").unwrap();
        assert!(def.cargo_fmt && def.cargo_clippy && def.cargo_test);
        assert_eq!(def.captures, ["transverse-slots"]);
        let lean = def.lean.as_ref().unwrap();
        assert_eq!(lean.stage_copy.len(), 4);
    }

    #[test]
    fn rejects_path_traversal_and_flag_injection() {
        let bad_path = r#"
[suite.bad]
[suite.bad.lean]
dir = "../outside"
"#;
        assert!(VerifyManifest::parse(bad_path, Path::new("verify.toml")).is_err());

        let bad_flag = r#"
[suite.bad]
[suite.bad.lean]
dir = "proofs"
cache_get = ["--malicious-flag"]
"#;
        assert!(VerifyManifest::parse(bad_flag, Path::new("verify.toml")).is_err());

        let bad_combo = r#"
[suite.bad]
captures_all = true
captures = ["a"]
"#;
        assert!(VerifyManifest::parse(bad_combo, Path::new("verify.toml")).is_err());

        let bad_prefix = r#"
[hygiene]
forbid_scripts = true
allowed_script_prefixes = ["../escape"]

[suite.ok]
hygiene = true
"#;
        assert!(VerifyManifest::parse(bad_prefix, Path::new("verify.toml")).is_err());

        let bad_extra = r#"
[hygiene]
extra_roots = ["../outside"]

[suite.ok]
hygiene = true
"#;
        assert!(VerifyManifest::parse(bad_extra, Path::new("verify.toml")).is_err());
    }

    #[test]
    fn parses_hygiene_and_lean_boundary_config() {
        let toml = r#"
[hygiene]
forbid_scripts = true
allowed_script_prefixes = ["engine/py", "vav/py"]
extra_roots = ["detached/crate"]

[suite.rust]
cargo_doc = true
hygiene = true
lean_boundary = { workspace = "proofs", policy = "proofs/boundary-policy.toml" }
"#;
        let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
        assert!(manifest.hygiene.forbid_scripts);
        assert_eq!(
            manifest.hygiene.allowed_script_prefixes,
            vec!["engine/py", "vav/py"]
        );
        assert_eq!(manifest.hygiene.extra_roots, vec!["detached/crate"]);
        let rust = manifest.suite("rust").unwrap();
        assert!(rust.cargo_doc);
        assert!(rust.hygiene);
        let boundary = rust.lean_boundary.as_ref().unwrap();
        assert_eq!(boundary.workspace.as_deref(), Some("proofs"));
        assert_eq!(
            boundary.policy.as_deref(),
            Some("proofs/boundary-policy.toml")
        );
    }

    #[test]
    fn parses_and_validates_roots_lean_boundary_config() {
        let toml = r#"
[suite.formal.lean_boundary]
roots = ["lean", "tests/formal"]
all = true
exclude = ["Aeneas"]
policy = "proofs/formal-boundary.toml"
"#;
        let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
        let boundary = manifest
            .suite("formal")
            .unwrap()
            .lean_boundary
            .as_ref()
            .unwrap();
        assert_eq!(boundary.workspace, None);
        assert_eq!(boundary.roots, ["lean", "tests/formal"]);
        assert!(boundary.all);
        assert_eq!(boundary.exclude, ["Aeneas"]);
        assert_eq!(
            boundary.policy.as_deref(),
            Some("proofs/formal-boundary.toml")
        );

        let path = Path::new("verify.toml");
        for (label, bad) in [
            (
                "neither workspace nor roots",
                "[suite.bad.lean_boundary]\npolicy='p.toml'\n",
            ),
            (
                "both workspace and roots",
                "[suite.bad.lean_boundary]\nworkspace='proofs'\nroots=['lean']\nall=true\npolicy='p.toml'\n",
            ),
            (
                "workspace with exclude",
                "[suite.bad.lean_boundary]\nworkspace='proofs'\nexclude=['A']\n",
            ),
            (
                "roots without policy",
                "[suite.bad.lean_boundary]\nroots=['lean']\nall=true\n",
            ),
            (
                "roots with neither all nor modules",
                "[suite.bad.lean_boundary]\nroots=['lean']\npolicy='p.toml'\n",
            ),
            (
                "roots with exclude and explicit modules",
                "[suite.bad.lean_boundary]\nroots=['lean']\nmodules=['A']\nexclude=['B']\npolicy='p.toml'\n",
            ),
        ] {
            assert!(
                VerifyManifest::parse(bad, path).is_err(),
                "expected rejection for {label}"
            );
        }

        // Invalid module / exclude strings in lean_boundary report the
        // `lean_boundary` section and quote/bound control characters and length.
        let bad_ctrl = "[suite.bad.lean_boundary]\nroots=['lean']\nall=true\nexclude=[\"bad\\u001b[31m\\nmod\"]\npolicy='p.toml'\n";
        let err = VerifyManifest::parse(bad_ctrl, path)
            .unwrap_err()
            .to_string();
        assert!(err.contains("lean_boundary.exclude"), "{err}");
        assert!(!err.contains("lean_modules"), "{err}");
        assert!(!err.contains('\x1b'), "raw ESC leaked: {err:?}");
        assert!(!err.contains('\n'), "raw newline leaked: {err:?}");

        let bad_huge = format!(
            "[suite.bad.lean_boundary]\nroots=['lean']\nmodules=[\"{}\"]\npolicy='p.toml'\n",
            "x".repeat(4096)
        );
        let err = VerifyManifest::parse(&bad_huge, path)
            .unwrap_err()
            .to_string();
        assert!(err.contains("lean_boundary.modules"), "{err}");
        assert!(!err.contains("lean_modules"), "{err}");
        assert!(
            err.len() < 600,
            "unbounded diagnostic ({} bytes)",
            err.len()
        );
    }

    #[test]
    fn parses_valid_lean_modules_manifest_and_defaults() {
        let toml = r#"
[suite.explicit.lean_modules]
roots = ["lean", "tests/formal"]
modules = ["Merci.Correspondence.Sound", "Composition"]
toolchain = "leanprover/lean4:v4.31.0"
host = "proofs"

[suite.everything.lean_modules]
roots = ["lean"]
all = true
warnings_as_errors = false
"#;
        let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
        let explicit = manifest
            .suite("explicit")
            .unwrap()
            .lean_modules
            .as_ref()
            .unwrap();
        assert_eq!(explicit.roots, ["lean", "tests/formal"]);
        assert_eq!(
            explicit.modules,
            ["Merci.Correspondence.Sound", "Composition"]
        );
        assert!(!explicit.all);
        assert!(explicit.warnings_as_errors);
        assert_eq!(
            explicit.toolchain.as_deref(),
            Some("leanprover/lean4:v4.31.0")
        );
        assert_eq!(explicit.host.as_deref(), Some("proofs"));

        let everything = manifest
            .suite("everything")
            .unwrap()
            .lean_modules
            .as_ref()
            .unwrap();
        assert!(everything.all);
        assert!(everything.modules.is_empty());
        assert!(!everything.warnings_as_errors);
        assert!(everything.toolchain.is_none());
        assert!(everything.host.is_none());

        // A lean_modules-only suite fails require_checks when --skip-lean is set.
        assert!(
            manifest
                .suite("everything")
                .unwrap()
                .require_checks(true)
                .is_err()
        );
    }

    #[test]
    fn rejects_invalid_lean_modules_manifests() {
        let path = Path::new("verify.toml");
        for (label, toml) in [
            (
                "unknown field",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nextra=1\n",
            ),
            (
                "empty roots",
                "[suite.bad.lean_modules]\nroots=[]\nall=true\n",
            ),
            (
                "duplicate roots",
                "[suite.bad.lean_modules]\nroots=['lean', 'lean/']\nall=true\n",
            ),
            (
                "parent dir in root",
                "[suite.bad.lean_modules]\nroots=['../outside']\nall=true\n",
            ),
            (
                "absolute root",
                "[suite.bad.lean_modules]\nroots=['/etc']\nall=true\n",
            ),
            (
                "backslash in root",
                "[suite.bad.lean_modules]\nroots=['lean\\\\sub']\nall=true\n",
            ),
            (
                "parent dir in host",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nhost='../host'\n",
            ),
            (
                "both all and modules",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nmodules=['A']\n",
            ),
            (
                "neither all nor modules",
                "[suite.bad.lean_modules]\nroots=['lean']\n",
            ),
            (
                "flag injection in modules",
                "[suite.bad.lean_modules]\nroots=['lean']\nmodules=['--flag']\n",
            ),
            (
                "path in modules",
                "[suite.bad.lean_modules]\nroots=['lean']\nmodules=['A/B']\n",
            ),
            (
                "escaped module",
                "[suite.bad.lean_modules]\nroots=['lean']\nmodules=['«A»']\n",
            ),
            (
                "duplicate module",
                "[suite.bad.lean_modules]\nroots=['lean']\nmodules=['A', 'A']\n",
            ),
            (
                "flag injection in toolchain",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\ntoolchain='--install'\n",
            ),
            (
                "whitespace in toolchain",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\ntoolchain='a b'\n",
            ),
            (
                "exclude without all",
                "[suite.bad.lean_modules]\nroots=['lean']\nmodules=['A']\nexclude=['B']\n",
            ),
            (
                "duplicate exclude",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nexclude=['A', 'A']\n",
            ),
            (
                "invalid exclude name",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nexclude=['--bad']\n",
            ),
            (
                "invalid theorem name",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.bad; #eval 1']\n",
            ),
            (
                "duplicate theorem",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.ok', 'Demo.ok']\n",
            ),
            (
                "empty bind_externals bindings",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='K'\nbindings=[]\n",
            ),
            (
                "bind_externals source traversal",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='../outside.lean'\nmodule='K'\nbindings=[{signature='f : Nat', target='M.f'}]\n",
            ),
            (
                "bind_externals duplicate signature",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='K'\nbindings=[{signature='f : Nat', target='M.f'}, {signature='f : Nat', target='M.g'}]\n",
            ),
            (
                "bind_externals newline in signature",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='K'\nbindings=[{signature=\"f : Nat\\naxiom g : False\", target='M.f'}]\n",
            ),
            (
                "bind_externals invalid target",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='K'\nbindings=[{signature='f : Nat', target='M.f; #eval 1'}]\n",
            ),
            (
                "bind_externals self import replacement",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='K'\nreplace_import={from='A', to='A'}\nbindings=[{signature='f : Nat', target='M.f'}]\n",
            ),
            (
                "bind_externals case-aliasing module",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K.lean'\nmodule='Demo.K'\nbindings=[{signature='f : Nat', target='M.f'}]\n[[suite.bad.lean_modules.bind_externals]]\nsource='proofs/K2.lean'\nmodule='demo.k'\nbindings=[{signature='g : Nat', target='M.g'}]\n",
            ),
            (
                "boundary_policy path traversal",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy='../outside.toml'\n",
            ),
            (
                "boundary_policy control characters",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy=\"proofs/bad\\u001b[31m.toml\"\n",
            ),
            (
                "boundary_policy newline",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy=\"proofs/bad\\n.toml\"\n",
            ),
            (
                "boundary_policy unicode directional override",
                "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy=\"proofs/bad\\u202e.toml\"\n",
            ),
        ] {
            assert!(
                VerifyManifest::parse(toml, path).is_err(),
                "expected rejection for {label}"
            );
        }

        // Oversized traversal and absolute paths with Unicode bidi controls
        // produce bounded, escaped diagnostics.
        let huge_rel = format!(
            "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy=\"../{}\"\n",
            "x".repeat(4096)
        );
        let err = VerifyManifest::parse(&huge_rel, path).unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.len() < 600,
            "unbounded diagnostic ({} bytes)",
            msg.len()
        );
        assert!(msg.contains('…'), "{msg}");

        let bidi_abs = "[suite.bad.lean_modules]\nroots=['lean']\nall=true\nboundary_policy=\"/etc/\\u202epolicy.toml\"\n";
        let err = VerifyManifest::parse(bidi_abs, path).unwrap_err();
        let msg = err.to_string();
        assert!(
            !msg.contains('\u{202e}'),
            "raw bidi control leaked: {msg:?}"
        );
        assert!(msg.contains("\\u{202e}"), "{msg}");
    }

    #[test]
    fn concurrent_capture_write_excludes_a_lean_modules_suite_before_indexing() {
        let root = ScratchDir::create("suite-lm-lock", false).unwrap();
        let proofs = root.path().join("proofs");
        fs::create_dir(&proofs).unwrap();
        let manifest = VerifyManifest::parse(
            "[suite.default.lean_modules]\nroots=['lean']\nall=true",
            Path::new("verify.toml"),
        )
        .unwrap();
        let _writer = lock_proofs_dir(&proofs, CaptureAction::Write).unwrap();
        let outcome = run_suite(
            manifest.suite("default").unwrap(),
            root.path(),
            None,
            &VerifyOptions::default(),
        );
        assert!(
            matches!(outcome, Err(VerifyError::CaptureFailed { ref detail, .. }) if detail.contains("another merci capture")),
            "{outcome:?}"
        );
        let (trace, result) = run_suites_traced(
            &manifest,
            &["default".into(), "default".into()],
            root.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::CaptureFailed { .. })));
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite":"default", "check":"lean_modules", "outcome":"failed"},
                {"suite":"default", "check":"lean_modules", "outcome":"blocked"}
            ])
        );
    }

    #[test]
    fn roots_lean_boundary_runs_fails_skips_and_respects_capture_lock() {
        let root = ScratchDir::create("suite-lb-roots", false).unwrap();
        let repo = root.path();
        fs::create_dir_all(repo.join("lean/Core")).unwrap();
        fs::create_dir_all(repo.join("proofs")).unwrap();
        fs::write(repo.join("lean/Core/Base.lean"), "").unwrap();
        fs::write(repo.join("lean/Extra.lean"), "").unwrap();
        fs::write(
            repo.join("proofs/boundary.toml"),
            r#"
[[class]]
name = "core"
origin = "workspace"
prefixes = ["Core"]
[[lane]]
name = "core"
origin = "workspace"
prefixes = ["Core"]
allows = ["core"]
"#,
        )
        .unwrap();

        let manifest = VerifyManifest::parse(
            r#"
[suite.s.lean_boundary]
roots = ["lean"]
all = true
policy = "proofs/boundary.toml"

[suite.later]
hygiene = true
"#,
            Path::new("verify.toml"),
        )
        .unwrap();

        // Clean pass records executed lean_boundary step.
        let (trace, result) =
            run_suites_traced(&manifest, &["s".into()], repo, &VerifyOptions::default());
        assert!(result.is_ok(), "{result:?}");
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite": "s", "check": "lean_boundary", "outcome": "executed"}
            ])
        );

        // Concurrent capture write lock excludes lean_boundary.
        let _writer = lock_proofs_dir(&repo.join("proofs"), CaptureAction::Write).unwrap();
        let (_, locked) =
            run_suites_traced(&manifest, &["s".into()], repo, &VerifyOptions::default());
        assert!(
            matches!(locked, Err(VerifyError::CaptureFailed { ref detail, .. }) if detail.contains("another merci capture")),
            "{locked:?}"
        );
        drop(_writer);

        // Concurrent exclusive lock on the owning evidence workspace (parent of `lean/`)
        // also excludes lean_boundary (serializing against `merci check --write-generated`).
        let ws_lock = fs::File::open(repo).unwrap();
        ws_lock.try_lock().unwrap();
        let (_, ws_locked) =
            run_suites_traced(&manifest, &["s".into()], repo, &VerifyOptions::default());
        assert!(
            matches!(ws_locked, Err(VerifyError::LeanBoundaryFailed { ref detail, .. }) if detail.contains("capture writer holds proof workspace")),
            "{ws_locked:?}"
        );
        ws_lock.unlock().unwrap();
        drop(ws_lock);

        // Forbidden import fails lean_boundary and blocks subsequent suite.
        fs::write(repo.join("lean/Core/Base.lean"), "import Extra\n").unwrap();
        let (trace, result) = run_suites_traced(
            &manifest,
            &["s".into(), "later".into()],
            repo,
            &VerifyOptions::default(),
        );
        assert!(
            matches!(result, Err(VerifyError::LeanBoundaryFailed { ref detail, .. }) if detail.contains("lane core")),
            "{result:?}"
        );
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite": "s", "check": "lean_boundary", "outcome": "failed"},
                {"suite": "later", "check": "hygiene", "outcome": "blocked"}
            ])
        );

        // `--skip-lean` skips lean_boundary cleanly when another check exists.
        let with_hygiene = VerifyManifest::parse(
            r#"
[suite.s]
hygiene = true
[suite.s.lean_boundary]
roots = ["lean"]
all = true
policy = "proofs/boundary.toml"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        fs::write(
            repo.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(repo.join("src/lib.rs"), "#![forbid(unsafe_code)]\n").unwrap();
        let (trace, result) = run_suites_traced(
            &with_hygiene,
            &["s".into()],
            repo,
            &VerifyOptions {
                skip_lean: true,
                ..VerifyOptions::default()
            },
        );
        assert!(result.is_ok(), "{result:?}");
        assert_eq!(
            serde_json::to_value(trace.steps).unwrap(),
            serde_json::json!([
                {"suite": "s", "check": "hygiene", "outcome": "executed"},
                {"suite": "s", "check": "lean_boundary", "outcome": "skipped"}
            ])
        );
    }

    #[cfg(unix)]
    #[test]
    fn lake_boundary_plan_refuses_symlinks_external_policies_fifos_and_redacts_pins() {
        let scratch = ScratchDir::create("merci-lake-boundary-sec", false).unwrap();
        let outer = scratch.path();
        let repo = outer.join("repo");
        let external = outer.join("external");
        fs::create_dir_all(repo.join("ws")).unwrap();
        fs::create_dir_all(&external).unwrap();

        let secret = "SECRET_OUTSIDE_REPO_TOKEN_XYZ";
        // External invalid TOML bearing a secret: symlinked policy directory
        // must be refused before reading or parsing.
        fs::write(external.join("policy.toml"), format!("not toml {secret}\n")).unwrap();
        std::os::unix::fs::symlink(&external, repo.join("linkdir")).unwrap();

        let ext_policy_manifest = VerifyManifest::parse(
            r#"
[suite.s.lean_boundary]
workspace = "ws"
policy = "linkdir/policy.toml"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        let err = plan_lean_boundary(ext_policy_manifest.suite("s").unwrap(), &repo).unwrap_err();
        let VerifyError::LeanBoundaryFailed { detail, .. } = err else {
            panic!("expected LeanBoundaryFailed, got {err:?}");
        };
        assert!(detail.contains("symbolic link"), "{detail}");
        assert!(!detail.contains(secret), "leaked external secret: {detail}");

        // Symlinked workspace directory escaping repo is refused.
        let ext_ws_manifest = VerifyManifest::parse(
            r#"
[suite.s.lean_boundary]
workspace = "linkdir"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        let err = plan_lean_boundary(ext_ws_manifest.suite("s").unwrap(), &repo).unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanBoundaryFailed { ref detail, .. } if detail.contains("symbolic link")),
            "{err:?}"
        );

        // Valid policy inside `ws`, testing `lean-toolchain` edge cases.
        fs::write(repo.join("ws/boundary-policy.toml"), "").unwrap();
        let ws_manifest = VerifyManifest::parse(
            r#"
[suite.s.lean_boundary]
workspace = "ws"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        let suite = ws_manifest.suite("s").unwrap();

        // 1. Symlinked lean-toolchain pointing to external secret.
        fs::write(external.join("secret-pin"), format!("{secret}\n")).unwrap();
        let tc_path = repo.join("ws/lean-toolchain");
        std::os::unix::fs::symlink(external.join("secret-pin"), &tc_path).unwrap();
        let err = plan_lean_boundary(suite, &repo).unwrap_err();
        let VerifyError::LeanBoundaryFailed { detail, .. } = err else {
            panic!("expected LeanBoundaryFailed, got {err:?}");
        };
        assert!(detail.contains("symbolic link"), "{detail}");
        assert!(!detail.contains(secret), "leaked symlink secret: {detail}");

        // 2. FIFO lean-toolchain fails immediately without blocking.
        fs::remove_file(&tc_path).unwrap();
        let mkfifo = Command::new("mkfifo").arg(&tc_path).status().unwrap();
        assert!(mkfifo.success());
        let err = plan_lean_boundary(suite, &repo).unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanBoundaryFailed { .. }),
            "{err:?}"
        );

        // 3. Oversized lean-toolchain pin is refused.
        fs::remove_file(&tc_path).unwrap();
        fs::write(&tc_path, "x".repeat(512)).unwrap();
        let err = plan_lean_boundary(suite, &repo).unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanBoundaryFailed { .. }),
            "{err:?}"
        );

        // 4. Secret-bearing invalid lean-toolchain pin is refused without echoing it.
        fs::write(&tc_path, format!("bad pin {secret}\n")).unwrap();
        let err = plan_lean_boundary(suite, &repo).unwrap_err();
        let VerifyError::LeanBoundaryFailed { detail, .. } = err else {
            panic!("expected LeanBoundaryFailed, got {err:?}");
        };
        assert!(detail.contains("invalid lean-toolchain pin"), "{detail}");
        assert!(!detail.contains(secret), "leaked invalid pin: {detail}");

        // 5. Valid-looking alphanumeric secret pin is not echoed when absent.
        fs::write(&tc_path, format!("{secret}\n")).unwrap();
        let err = plan_lean_boundary(suite, &repo).unwrap_err();
        let VerifyError::LeanBoundaryFailed { detail, .. } = err else {
            panic!("expected LeanBoundaryFailed, got {err:?}");
        };
        assert!(!detail.contains(secret), "leaked missing pin: {detail}");
    }

    #[test]
    fn combined_suite_planning_holds_one_shared_proofs_lease_across_boundary_and_modules() {
        let scratch = ScratchDir::create("merci-combined-plan-lease", false).unwrap();
        let repo = scratch.path();
        fs::create_dir_all(repo.join("lean/Core")).unwrap();
        fs::create_dir_all(repo.join("proofs")).unwrap();
        fs::write(
            repo.join("lean/Core/Base.lean"),
            "theorem ok : True := trivial\n",
        )
        .unwrap();
        fs::write(
            repo.join("proofs/boundary.toml"),
            r#"
[trust]
forbid_sorry = true
"#,
        )
        .unwrap();

        let manifest = VerifyManifest::parse(
            r#"
[suite.combined.lean_boundary]
roots = ["lean"]
all = true
policy = "proofs/boundary.toml"

[suite.combined.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/boundary.toml"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        let suite = manifest.suite("combined").unwrap();
        let proofs = repo.join("proofs");

        // Between `lean_boundary` and `lean_modules`, the shared proofs lease
        // must still be held so no concurrent capture writer can publish.
        let mut saw_between = false;
        let combined = plan_suite_lean_with_hook(suite, repo, || {
            saw_between = true;
            assert!(
                lock_proofs_dir(&proofs, CaptureAction::Write).is_err(),
                "capture writer must not acquire exclusive lock between lean_boundary and lean_modules"
            );
        })
        .unwrap();
        assert!(saw_between);
        assert!(combined.lean_boundary.is_some());
        assert!(combined.lean_modules.is_some());

        // After planning finishes, the shared lease is released cleanly.
        let writer = lock_proofs_dir(&proofs, CaptureAction::Write).unwrap();
        // While a writer holds the lease, combined planning fails closed.
        let blocked = plan_suite_lean(suite, repo).unwrap_err();
        assert!(
            matches!(blocked, VerifyError::CaptureFailed { ref detail, .. } if detail.contains("another merci capture")),
            "{blocked:?}"
        );
        drop(writer);
    }
}
