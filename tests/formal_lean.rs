//! Pure-Rust replay harness for the formal Lean experiments in `tests/formal/`.
//!
//! Replaces the legacy `tests/formal/check.sh` script. Both replay tests are
//! `#[ignore]` because they require an external Lean 4.31.0 executable and
//! prebuilt Batteries (and Aeneas/Mathlib for the `--rust` extraction replay).
//! Their module order is the import order MerCI reads from the sources, so
//! no list is kept by hand. The tests that run without Lean check only the
//! plans: every experiment on disk is in one, each plan closes, and the
//! kernel-bound plan orders the text model first. Whether Lean accepts the
//! modules is left to the ignored replays.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use merci::capture::toolchain::ScratchDir;
use merci::lean::{
    host::HostFiles,
    name::ModuleName,
    roots::{MemberId, ModuleSet, SourceRoots},
};
use merci::lean_build::{self, Compiler, Options, Unit};

/// The experiments' source roots below the repository, in index order. The
/// extracted kernel is read from a third root: the committed `proofs`
/// directory, or the replay's rewritten copy of it.
const ROOTS: [&str; 2] = ["lean", "tests/formal"];

/// The Aeneas extraction and the text model that binds its string externals:
/// every experiment importing either replays only with Aeneas on the path.
const EXTRACTED: [&str; 2] = ["Completion.Kernel", "RustText"];

const RUST_EXTERNAL_MODELS: &[(&str, &str)] = &[
    ("axiom core.str.Str.len : Str → Result Std.Usize", "byteLen"),
    (
        "axiom core.str.Str.is_empty : Str → Result Bool",
        "byteEmpty",
    ),
    (
        "axiom Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool",
        "byteEq",
    ),
];

/// Rewrites the three opaque Rust string axioms emitted by Aeneas in
/// `proofs/Completion/Kernel.lean` to their `Merci.Correspondence.RustText`
/// definitions, refusing any missing, repeated, or unexpected external axiom.
fn bind_rust_externals(source: &str) -> Result<String, String> {
    let mut out = String::with_capacity(source.len() + 128);
    let mut imports = 0usize;
    let mut seen = BTreeSet::new();

    for line in source.lines() {
        if line == "import Aeneas" {
            out.push_str("import RustText\n");
            imports += 1;
            continue;
        }
        let first_word = line.split_whitespace().next();
        if matches!(first_word, Some("axiom" | "opaque")) {
            let Some((_, model_name)) = RUST_EXTERNAL_MODELS.iter().find(|(sig, _)| *sig == line)
            else {
                return Err(format!("unexpected Rust external: {line}"));
            };
            if !seen.insert(*model_name) {
                return Err(format!("duplicate Rust external: {line}"));
            }
            let body = line
                .strip_prefix("axiom ")
                .ok_or_else(|| format!("expected `axiom ` prefix: {line}"))?;
            out.push_str(&format!(
                "def {body} := Merci.Correspondence.RustText.{model_name}\n"
            ));
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }

    if imports != 1 {
        return Err(format!(
            "expected exactly 1 `import Aeneas`, found {imports}"
        ));
    }
    for (sig, model_name) in RUST_EXTERNAL_MODELS {
        if !seen.contains(model_name) {
            return Err(format!("missing Rust external: {sig}"));
        }
    }
    Ok(out)
}

fn require_env(var: &str, purpose: &str) -> PathBuf {
    env::var_os(var)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("set {var} to {purpose}"))
}

fn verify_lean_version(lean: &Path) {
    let out = Command::new(lean)
        .arg("--version")
        .output()
        .unwrap_or_else(|e| panic!("cannot run {}: {e}", lean.display()));
    assert!(
        out.status.success(),
        "{} --version failed: {}",
        lean.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let version = String::from_utf8_lossy(&out.stdout);
    assert!(
        version.starts_with("Lean (version 4.31.0,"),
        "expected Lean 4.31.0, got: {}",
        version.trim()
    );
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The source roots: [`ROOTS`] below the repository, then `kernel` if any.
fn root_dirs(kernel: Option<&Path>) -> Vec<PathBuf> {
    let root = repo_root();
    ROOTS
        .iter()
        .map(|dir| root.join(dir))
        .chain(kernel.map(Path::to_path_buf))
        .collect()
}

/// The import closure of `entries` below `dirs`, labelled as [`ROOTS`] and
/// `proofs`, in canonical import order.
fn closure(dirs: &[PathBuf], entries: &[ModuleName]) -> ModuleSet {
    let files: Vec<HostFiles> = dirs
        .iter()
        .map(|dir| HostFiles::open(dir).unwrap())
        .collect();
    let labels = ROOTS.iter().copied().chain(["proofs"]);
    let roots: Vec<(&str, &HostFiles)> = labels.zip(&files).collect();
    SourceRoots::index(&roots)
        .and_then(|index| index.close(entries, &BTreeSet::new()))
        .unwrap_or_else(|error| panic!("formal experiments: {error}"))
}

/// Every `.lean` file below `dir`, as the module its path names, refusing
/// what a replay could not compile from there: a link, a special file, or a
/// file no import can name. Found on disk, not through the index the plans
/// read, so an experiment cannot drop out of both unnoticed.
fn modules_below(dir: &Path) -> Result<Vec<ModuleName>, String> {
    let mut found = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        for entry in fs::read_dir(&at).map_err(|error| format!("{}: {error}", at.display()))? {
            let entry = entry.map_err(|error| format!("{}: {error}", at.display()))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|error| format!("{}: {error}", path.display()))?;
            if kind.is_dir() {
                pending.push(path);
                continue;
            }
            if path.extension().is_none_or(|extension| extension != "lean") {
                continue;
            }
            if !kind.is_file() {
                return Err(format!("{} is not a regular file", path.display()));
            }
            let relative = path.strip_prefix(dir).unwrap().with_extension("");
            let parts: Option<Vec<&str>> = relative
                .components()
                .map(|part| part.as_os_str().to_str())
                .collect();
            let module = parts
                .and_then(|parts| ModuleName::from_components(&parts).ok())
                .ok_or_else(|| format!("no import names {}", path.display()))?;
            found.push(module);
        }
    }
    found.sort();
    Ok(found)
}

/// Every module of `tests/formal`: each experiment is replayed.
fn experiments() -> Vec<ModuleName> {
    modules_below(&repo_root().join(ROOTS[1])).unwrap_or_else(|error| panic!("{error}"))
}

/// Every experiment with the kernel read from `kernel`, and the experiments
/// that replay without the extraction: those importing neither module of
/// [`EXTRACTED`], directly or not.
fn plans(kernel: &Path) -> (ModuleSet, ModuleSet) {
    let all = closure(&root_dirs(Some(kernel)), &experiments());
    let extracted: Vec<MemberId> = EXTRACTED
        .iter()
        .map(|name| {
            all.position(&ModuleName::new(name).unwrap())
                .unwrap_or_else(|| panic!("no experiment reaches {name}"))
        })
        .collect();
    let rust = all.dependents(&extracted);
    let base: Vec<ModuleName> = experiments()
        .into_iter()
        .filter(|name| all.position(name).is_none_or(|id| !rust.contains(&id)))
        .collect();
    (all, closure(&root_dirs(None), &base))
}

/// At most the last `lines` lines of `text`, and of those at most the last
/// `bytes` bytes, cut at a character boundary.
fn last(text: &str, lines: usize, bytes: usize) -> String {
    let mut start = text.len().saturating_sub(bytes);
    while !text.is_char_boundary(start) {
        start += 1;
    }
    let mut kept: Vec<&str> = text[start..].lines().rev().take(lines).collect();
    kept.reverse();
    kept.join("\n")
}

/// Compiles `set` in import order, each module in place below its root in
/// `dirs`, into `out`, as many modules at once as the host has cores, and
/// fails with every module that did not compile.
fn replay(lean: &Path, search: &str, dirs: &[PathBuf], set: &ModuleSet, out: &Path) {
    let jobs = std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN);
    let roots: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
    let build = lean_build::compile(
        set,
        &roots,
        &Compiler { lean, search },
        out,
        None,
        &Options {
            jobs,
            timeout: Duration::from_secs(30 * 60),
            warnings_as_errors: true,
            keep_going: true,
        },
        // Only a failure's output is shown, and its end suffices.
        |_, text| last(&text, 40, 16 << 10),
    )
    .unwrap();
    let failures: Vec<String> = set
        .members()
        .iter()
        .zip(build.units())
        .filter_map(|(member, unit)| match unit {
            Unit::Compiled(_) => None,
            Unit::Rejected(text) | Unit::Unfinished(text) => {
                Some(format!("{}:\n{text}", member.path()))
            }
            Unit::Blocked | Unit::Skipped => Some(format!("{}: not compiled", member.path())),
        })
        .collect();
    assert!(
        failures.is_empty(),
        "lean check failed:\n{}",
        failures.join("\n")
    );
}

#[test]
fn bind_rust_externals_validates_committed_kernel() {
    let kernel_path = repo_root().join("proofs/Completion/Kernel.lean");
    let source = fs::read_to_string(&kernel_path).unwrap();
    let rewritten =
        bind_rust_externals(&source).expect("committed Kernel.lean should bind cleanly");
    assert!(rewritten.contains("import RustText\n"));
    assert!(rewritten.contains(
        "def core.str.Str.len : Str → Result Std.Usize := Merci.Correspondence.RustText.byteLen"
    ));
    assert!(rewritten.contains(
        "def core.str.Str.is_empty : Str → Result Bool := Merci.Correspondence.RustText.byteEmpty"
    ));
    assert!(rewritten.contains("def Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool := Merci.Correspondence.RustText.byteEq"));

    let bad = format!("{source}\naxiom extra.unknown : Nat\n");
    assert!(
        bind_rust_externals(&bad)
            .unwrap_err()
            .contains("unexpected Rust external")
    );
}

/// The kernel the extraction replay compiles: the committed one, its
/// externals bound to the text model, below a scratch root.
fn bound_kernel(scratch: &Path) -> PathBuf {
    let committed = fs::read_to_string(repo_root().join("proofs/Completion/Kernel.lean")).unwrap();
    let kernel = scratch.join("kernel");
    let staged = kernel.join("Completion/Kernel.lean");
    fs::create_dir_all(staged.parent().unwrap()).unwrap();
    fs::write(
        &staged,
        bind_rust_externals(&committed).expect("kernel external binding failed"),
    )
    .unwrap();
    kernel
}

#[test]
fn every_experiment_replays_in_import_order() {
    let roots = |set: &ModuleSet| -> BTreeSet<String> {
        set.external()
            .into_iter()
            .map(|name| name.root().to_owned())
            .collect()
    };
    let position = |set: &ModuleSet, name: &str| set.position(&ModuleName::new(name).unwrap());
    let scratch = ScratchDir::create("merci-formal-plan", false).unwrap();
    // The plan the extraction replay compiles: the bound kernel needs the
    // text model, so the model comes first.
    let (all, base) = plans(&bound_kernel(scratch.path()));
    let formal = experiments();
    assert!(formal.iter().all(|name| all.position(name).is_some()));
    assert_eq!(all.len(), formal.len() + 3);
    assert!(position(&all, "RustText") < position(&all, "Completion.Kernel"));
    assert_eq!(
        roots(&all),
        BTreeSet::from(["Aeneas".to_owned(), "Batteries".to_owned()])
    );
    // Base experiments need Batteries alone, and the same with the kernel
    // as committed.
    assert_eq!(roots(&base), BTreeSet::from(["Batteries".to_owned()]));
    let (_, committed) = plans(&repo_root().join("proofs"));
    assert_eq!(committed, base);
    for name in ["Merci.Correspondence.Sound", "Composition", "Histories"] {
        assert!(position(&base, name).is_some(), "{name}");
    }
    for name in EXTRACTED.iter().chain(&["RustAdapter", "CheckedCost"]) {
        assert!(position(&base, name).is_none(), "{name}");
    }
}

#[test]
fn committed_verify_toml_formal_suites_plan_cleanly_without_lean() {
    let manifest =
        merci::verify::VerifyManifest::load(&repo_root().join("proofs/verify.toml")).unwrap();

    // Default suite enforces the committed formal boundary policy statically.
    // Run the exact configured `[suite.default.lean_boundary]` check directly so
    // any drift in roots, exclusions, or policy path is caught without depending
    // on ambient Lean environment variables.
    let default_suite = manifest.suite("default").unwrap();
    let default_steps = default_suite.planned_steps(None);
    assert!(
        default_steps.iter().any(|step| step == "lean_boundary"),
        "missing lean_boundary in default steps: {default_steps:?}"
    );
    let boundary_only = merci::verify::VerifySuite {
        name: "default-boundary".to_owned(),
        cargo_fmt: false,
        cargo_clippy: false,
        cargo_doc: false,
        cargo_test: false,
        cargo_test_filter: None,
        hygiene: false,
        lean_boundary: default_suite.lean_boundary.clone(),
        rustc_tests: Vec::new(),
        captures: Vec::new(),
        captures_all: false,
        lean: None,
        lean_modules: None,
    };
    merci::verify::run_suite(
        &boundary_only,
        &repo_root(),
        None,
        &merci::verify::VerifyOptions::default(),
    )
    .expect("committed [suite.default.lean_boundary] should pass");

    // Base formal suite excludes Aeneas and Completion.Kernel, leaving Batteries + Lean (probe).
    let base =
        merci::verify::plan_lean_modules(manifest.suite("formal-base").unwrap(), &repo_root())
            .unwrap();
    assert_eq!(base.external_roots, ["Batteries", "Lean"]);
    assert_eq!(
        base.boundary_policy.as_deref(),
        Some("proofs/formal-boundary.toml")
    );
    let base_names: Vec<&str> = base.modules.iter().map(|m| m.name.as_str()).collect();
    for expected in [
        "Merci.Correspondence.Audit",
        "Merci.Correspondence.Sound",
        "Merci.Ledger.Merkle",
        "Merci.Ledger.Protocol",
        "Merci.Ledger.Receipt",
        "Composition",
        "Histories",
        "Completion",
        "CompletionBounds",
    ] {
        assert!(
            base_names.contains(&expected),
            "missing {expected} in {base_names:?}"
        );
    }
    for excluded in [
        "RustText",
        "RustAdapter",
        "CheckedCost",
        "Merci.Marcellus.Budget.Types",
    ] {
        assert!(!base_names.contains(&excluded), "{excluded} not excluded");
        assert!(base.excluded.iter().any(|name| name == excluded));
    }
    let policy_bytes = fs::read(repo_root().join("proofs/formal-boundary.toml")).unwrap();
    let expected_policy_sha = wills::Sha256::of(&policy_bytes).to_string();
    let base_audit = base
        .boundary_audit
        .as_ref()
        .expect("formal-base boundary_audit populated");
    assert_eq!(base_audit.policy, "proofs/formal-boundary.toml");
    assert_eq!(base_audit.policy_sha256, expected_policy_sha);
    assert_eq!(base_audit.trust_checked, base.modules.len());
    assert_eq!(base_audit.trust_forbid.len(), 8);

    // Default suite's Lake-less `lean_boundary` plans and audits the same base set.
    let default_boundary =
        merci::verify::plan_lean_boundary(manifest.suite("default").unwrap(), &repo_root())
            .unwrap();
    assert_eq!(default_boundary.workspace, None);
    assert_eq!(default_boundary.modules.len(), base.modules.len());
    assert_eq!(
        default_boundary.boundary_audit.policy_sha256,
        expected_policy_sha
    );
    assert_eq!(
        default_boundary.boundary_audit.trust_checked,
        base.modules.len()
    );
    assert_eq!(default_boundary.boundary_audit.trust_forbid.len(), 8);

    // Standalone ledger-proofs suite has zero third-party external dependencies
    // (only Lean core for the axiom probe) and enforces the full trust policy.
    let ledger_plan =
        merci::verify::plan_lean_modules(manifest.suite("ledger-proofs").unwrap(), &repo_root())
            .unwrap();
    assert_eq!(ledger_plan.external_roots, ["Lean"]);
    let ledger_names: Vec<&str> = ledger_plan
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    assert_eq!(
        ledger_names,
        [
            "Merci.Ledger.Protocol",
            "Merci.Ledger.Merkle",
            "Merci.Ledger.Receipt",
            "Merci.Ledger.Soundness",
            "Merci.Ledger.Gossip",
            "Merci.Ledger.Policy",
            "Merci.Ledger.Quorum",
        ]
    );
    assert_eq!(ledger_plan.theorems.len(), 64);
    let ledger_audit = ledger_plan
        .boundary_audit
        .as_ref()
        .expect("ledger-proofs boundary_audit populated");
    assert_eq!(ledger_audit.policy_sha256, expected_policy_sha);
    assert_eq!(ledger_audit.trust_checked, 7);
    assert_eq!(ledger_audit.trust_forbid.len(), 8);

    // Extraction suite binds proofs/Completion/Kernel.lean into the overlay root,
    // orders RustText before Completion.Kernel, and covers every experiment on disk
    // on Unix, and fails closed on non-Unix platforms lacking handle-relative O_NOFOLLOW.
    #[cfg(unix)]
    {
        let extraction = merci::verify::plan_lean_modules(
            manifest.suite("formal-extraction").unwrap(),
            &repo_root(),
        )
        .unwrap();
        assert_eq!(extraction.external_roots, ["Aeneas", "Batteries", "Lean"]);
        assert_eq!(
            extraction.boundary_policy.as_deref(),
            Some("proofs/formal-boundary.toml")
        );
        let ext_audit = extraction
            .boundary_audit
            .as_ref()
            .expect("formal-extraction boundary_audit populated");
        assert_eq!(ext_audit.policy_sha256, expected_policy_sha);
        assert_eq!(ext_audit.trust_checked, extraction.modules.len());
        assert_eq!(ext_audit.trust_forbid.len(), 8);
        let ext_names: Vec<&str> = extraction.modules.iter().map(|m| m.name.as_str()).collect();
        let formal = experiments();
        assert_eq!(ext_names.len(), formal.len() + 10);
        assert!(formal.iter().all(|m| ext_names.contains(&m.as_str())));
        let rust_text_pos = ext_names.iter().position(|n| *n == "RustText").unwrap();
        let kernel_pos = ext_names
            .iter()
            .position(|n| *n == "Completion.Kernel")
            .unwrap();
        assert!(rust_text_pos < kernel_pos);
        assert_eq!(extraction.modules[kernel_pos].root, "<bound>");

        // CLI `merci verify plan --all --json` exposes both `lean_boundary` and
        // `lean_modules.boundary_audit` with matching SHA-256 digests.
        let out = Command::new(env!("CARGO_BIN_EXE_merci"))
            .current_dir(repo_root())
            .args(["verify", "plan", "--all", "--json"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "verify plan --all --json failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let suites = doc["suites"].as_array().unwrap();
        let default_json = suites.iter().find(|s| s["name"] == "default").unwrap();
        assert_eq!(
            default_json["lean_boundary"]["boundary_audit"]["policy_sha256"],
            expected_policy_sha
        );
        assert_eq!(
            default_json["lean_boundary"]["boundary_audit"]["trust_checked"],
            base.modules.len()
        );
        let ext_json = suites
            .iter()
            .find(|s| s["name"] == "formal-extraction")
            .unwrap();
        assert_eq!(
            ext_json["lean_modules"]["boundary_audit"]["policy_sha256"],
            expected_policy_sha
        );
        assert_eq!(
            ext_json["lean_modules"]["boundary_audit"]["trust_checked"],
            extraction.modules.len()
        );
    }

    #[cfg(not(unix))]
    {
        let err = merci::verify::plan_lean_modules(
            manifest.suite("formal-extraction").unwrap(),
            &repo_root(),
        )
        .unwrap_err();
        assert!(
            matches!(
                err,
                merci::verify::VerifyError::LeanModulesFailed { ref detail, .. }
                    if detail.contains("not supported on this platform")
            ),
            "{err:?}"
        );
    }
}

#[test]
fn committed_formal_boundary_policy_rejects_layer_violations() {
    let policy_text = fs::read_to_string(repo_root().join("proofs/formal-boundary.toml")).unwrap();
    let check_case = |files: &[(&str, &str)], expected: &[&str]| -> String {
        let scratch = ScratchDir::create("merci-formal-boundary-neg", false).unwrap();
        let root = scratch.path();
        fs::create_dir_all(root.join("proofs")).unwrap();
        fs::write(root.join("proofs/formal-boundary.toml"), &policy_text).unwrap();
        for (rel, body) in files {
            let path = root.join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, body).unwrap();
        }
        let manifest = merci::verify::VerifyManifest::parse(
            r#"
[suite.s.lean_modules]
roots = ["lean", "tests/formal"]
all = true
boundary_policy = "proofs/formal-boundary.toml"
"#,
            Path::new("verify.toml"),
        )
        .unwrap();
        let err = merci::verify::plan_lean_modules(manifest.suite("s").unwrap(), root).unwrap_err();
        let merci::verify::VerifyError::LeanModulesFailed { detail, .. } = err else {
            panic!("expected LeanModulesFailed, got {err:?}");
        };
        for needle in expected {
            assert!(detail.contains(needle), "missing `{needle}` in:\n{detail}");
        }
        detail
    };

    // Core theory importing Aeneas violates both `core_theory` lane and `core_isolated_from_aeneas`.
    check_case(
        &[
            ("lean/Merci/Correspondence/Sound.lean", "import Aeneas\n"),
            ("tests/formal/Composition.lean", ""),
        ],
        &["lane core_theory", "core_isolated_from_aeneas"],
    );

    // A base formal experiment importing a generated Aeneas module violates lane and reachability.
    let gen_header = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [merci]\n";
    check_case(
        &[
            ("lean/Completion/Kernel.lean", gen_header),
            (
                "tests/formal/Composition.lean",
                "import Completion.Kernel\n",
            ),
        ],
        &[
            "lane formal_experiments",
            "experiments_isolated_from_generated",
        ],
    );

    // An Aeneas-generated module importing a formal proof violates `generated_kernel` lane.
    check_case(
        &[
            (
                "lean/Completion/Kernel.lean",
                &format!("{gen_header}import Composition\n"),
            ),
            ("tests/formal/Composition.lean", ""),
        ],
        &["lane generated_kernel"],
    );

    // Proof-trust violations in any checked formal module are rejected statically.
    let _ = check_case(
        &[
            (
                "lean/Merci/Correspondence/Sound.lean",
                "theorem bad : True := by sorry\ntheorem nat : 1 = 1 := by decide +native\n#eval IO.println \"executed\"\n",
            ),
            (
                "tests/formal/Composition.lean",
                "axiom sneak : False\n@[implemented_by bad] def f := 0\nset_option debug.skipKernelTC true\nrun_cmd pure ()\n#eval! 1\n",
            ),
        ],
        &[
            "8 violation(s)",
            "trust sorry in Merci.Correspondence.Sound",
            "trust native_decide in Merci.Correspondence.Sound",
            "trust metaprogram in Merci.Correspondence.Sound (Merci/Correspondence/Sound.lean:3:1)",
            "trust axiom in Composition",
            "trust runtime_override in Composition",
            "trust skip_kernel in Composition",
            "trust metaprogram in Composition (Composition.lean:4:1)",
            "trust metaprogram in Composition (Composition.lean:5:1)",
            "#eval",
            "#eval!",
        ],
    );

    // Interpolated strings carrying `sorry` are caught too, while comments and
    // escaped interpolations stay clean.
    let interp_detail = check_case(
        &[
            (
                "lean/Merci/Correspondence/Sound.lean",
                "-- sorry axiom\ndef ok : String := s!\"\\{sorry}\"\n",
            ),
            (
                "tests/formal/Composition.lean",
                "def sneaky := s!\"val={sorry}\"\n",
            ),
        ],
        &["1 violation(s)", "trust sorry in Composition"],
    );
    assert!(
        !interp_detail.contains("Merci.Correspondence.Sound"),
        "escaped interpolation should stay clean:\n{interp_detail}"
    );
}

#[test]
fn a_replay_keeps_only_the_end_of_an_output() {
    let short = "ab\n".repeat(200_000);
    assert_eq!(last(&short, 3, 1 << 20), "ab\nab\nab");
    let wide = "é".repeat(1 << 20);
    let kept = last(&wide, 40, 16 << 10);
    assert!(kept.len() <= 16 << 10 && kept.chars().all(|c| c == 'é'));
}

#[cfg(unix)]
#[test]
fn an_experiment_that_cannot_be_replayed_is_refused() {
    let scratch = ScratchDir::create("merci-formal-discovery", false).unwrap();
    let dir = scratch.path();
    fs::create_dir(dir.join("Sub")).unwrap();
    fs::write(dir.join("Sub/A.lean"), "").unwrap();
    assert_eq!(
        modules_below(dir).unwrap(),
        [ModuleName::new("Sub.A").unwrap()]
    );
    std::os::unix::fs::symlink(dir.join("Sub/A.lean"), dir.join("Leaf.lean")).unwrap();
    assert!(
        modules_below(dir)
            .unwrap_err()
            .contains("not a regular file")
    );
    fs::remove_file(dir.join("Leaf.lean")).unwrap();
    fs::write(dir.join("my-test.lean"), "").unwrap();
    assert!(modules_below(dir).unwrap_err().contains("no import names"));
}

#[test]
#[ignore = "requires MERCI_LEAN (Lean 4.31.0) and MERCI_BATTERIES"]
fn replay_formal_lean_experiments() {
    let lean = require_env("MERCI_LEAN", "the Lean 4.31.0 executable");
    let batteries = require_env("MERCI_BATTERIES", "the built Batteries library directory");
    verify_lean_version(&lean);

    let (_, base) = plans(&repo_root().join("proofs"));
    let scratch = ScratchDir::create("merci-formal", false).unwrap();
    let search = batteries.display().to_string();
    replay(&lean, &search, &root_dirs(None), &base, scratch.path());
}

#[test]
#[ignore = "requires MERCI_LEAN, MERCI_BATTERIES, MERCI_AENEAS_LEAN, and MERCI_AENEAS_ROOT"]
fn replay_formal_rust_extraction() {
    let lean = require_env("MERCI_LEAN", "the Lean 4.31.0 executable");
    let batteries = require_env("MERCI_BATTERIES", "the built Batteries library directory");
    let aeneas_lean = require_env("MERCI_AENEAS_LEAN", "the Aeneas Lean library search path");
    let _aeneas_root = require_env("MERCI_AENEAS_ROOT", "the pinned capture toolchain root");
    verify_lean_version(&lean);

    let root = repo_root();
    let merci_bin = env::var_os("MERCI_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_merci")));
    let cap_status = Command::new(&merci_bin)
        .current_dir(&root)
        .args(["capture", "check", "completion"])
        .status()
        .unwrap_or_else(|e| panic!("cannot run {}: {e}", merci_bin.display()));
    assert!(
        cap_status.success(),
        "merci capture check completion failed"
    );

    let scratch = ScratchDir::create("merci-formal-rust", false).unwrap();
    let kernel = bound_kernel(scratch.path());

    // One pass: the rewritten kernel imports `RustText`, so the order puts
    // the text model, and everything it needs, before the kernel.
    let (all, _) = plans(&kernel);
    let search = format!("{}:{}", batteries.display(), aeneas_lean.display());
    let out = scratch.path().join("out");
    replay(&lean, &search, &root_dirs(Some(&kernel)), &all, &out);
}

#[test]
#[ignore = "requires MERCI_LEAN_HOST (built Aeneas Lake workspace) and MERCI_AENEAS_ROOT"]
fn replay_committed_verify_toml_formal_suites() {
    let host = require_env(
        "MERCI_LEAN_HOST",
        "a built Lake host workspace providing Batteries and Aeneas",
    );
    let _aeneas_root = require_env("MERCI_AENEAS_ROOT", "the pinned capture toolchain root");
    let root = repo_root();
    let manifest_path = root.join("proofs/verify.toml");
    let manifest =
        merci::verify::VerifyManifest::load(&manifest_path).expect("load committed verify.toml");
    let options = merci::verify::VerifyOptions {
        lean_host: Some(host),
        ..merci::verify::VerifyOptions::default()
    };
    let outcomes = merci::verify::run_suites(
        &manifest,
        &["formal-base".to_owned(), "formal-extraction".to_owned()],
        &root,
        &options,
    )
    .expect("committed formal-base and formal-extraction suites should pass");
    assert_eq!(outcomes.len(), 2);
    assert!(outcomes.iter().all(|outcome| outcome.lean_built));
}

#[test]
#[ignore = "runs Lean 4.31.0 via elan; no external host required"]
fn committed_ledger_proofs_suite_runs_standalone_on_lean_4_31() {
    let manifest =
        merci::verify::VerifyManifest::load(&repo_root().join("proofs/verify.toml")).unwrap();
    let outcomes = merci::verify::run_suites(
        &manifest,
        &["ledger-proofs".to_owned()],
        &repo_root(),
        &merci::verify::VerifyOptions::default(),
    )
    .expect("committed ledger-proofs suite should pass standalone on Lean 4.31.0");
    assert_eq!(outcomes.len(), 1);
    let lm = outcomes[0]
        .lean_modules
        .as_ref()
        .expect("lean_modules outcome present");
    assert_eq!(lm.modules.len(), 7);
    assert_eq!(lm.theorems.len(), 64);
    for thm in &lm.theorems {
        assert!(
            thm.axioms
                .iter()
                .all(|ax| matches!(ax.as_str(), "propext" | "Quot.sound" | "Classical.choice")),
            "unexpected axiom in {}: {:?}",
            thm.theorem,
            thm.axioms
        );
    }
}

#[test]
#[ignore = "runs Lean 4.31.0 via elan; directly evaluates Merci.Ledger.Receipt.admitDisposition"]
fn lean_4_31_admit_disposition_matches_rust_across_all_192_cases() {
    use merci::capture::toolchain::ScratchDir;
    use serde_json::json;

    let scratch = ScratchDir::create("merci-lean-receipt-oracle", false).unwrap();
    let root = repo_root();

    // Compile Receipt.lean into scratch so the Lean driver can import it directly.
    let olean_dir = scratch.path().join("olean/Merci/Ledger");
    fs::create_dir_all(&olean_dir).unwrap();
    let compile = Command::new("elan")
        .args([
            "run",
            "leanprover/lean4:v4.31.0",
            "lean",
            "-R",
            root.join("lean").to_str().unwrap(),
            "-o",
            olean_dir.join("Receipt.olean").to_str().unwrap(),
            root.join("lean/Merci/Ledger/Receipt.lean")
                .to_str()
                .unwrap(),
        ])
        .output()
        .expect("elan must run Lean 4.31.0");
    assert!(
        compile.status.success(),
        "failed to compile Receipt.lean: {}",
        String::from_utf8_lossy(&compile.stderr)
    );

    // Driver evaluates `Merci.Ledger.Receipt.admitDisposition` on all 192 combinations.
    let driver = scratch.path().join("Driver.lean");
    fs::write(
        &driver,
        r#"import Merci.Ledger.Receipt

open Merci.Ledger.Receipt

def outcomes : List StepOutcome := [.executed, .failed, .skipped, .blocked]

def subset (mask : Nat) : List StepOutcome :=
  outcomes.zipIdx.filterMap fun (o, bit) =>
    if (mask / (2 ^ bit)) % 2 == 1 then some o else none

def dispName : Disposition → String
  | .passed => "passed"
  | .failed => "failed"
  | .incomplete => "incomplete"

def main : IO Unit := do
  for d in [Disposition.passed, Disposition.failed, Disposition.incomplete] do
    for sl in [false, true] do
      for sc in [false, true] do
        for mask in List.range 16 do
          let ok := admitDisposition {
            skipLean := sl
            skipCacheGet := sc
            result := d
            steps := subset mask
          }
          IO.println s!"{dispName d},{sl},{sc},{mask},{ok}"
"#,
    )
    .unwrap();

    let eval = Command::new("elan")
        .env("LEAN_PATH", scratch.path().join("olean"))
        .args([
            "run",
            "leanprover/lean4:v4.31.0",
            "lean",
            "--run",
            driver.to_str().unwrap(),
        ])
        .output()
        .expect("elan must run Lean driver");
    assert!(
        eval.status.success(),
        "Lean driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&eval.stdout),
        String::from_utf8_lossy(&eval.stderr)
    );

    let ledger_dir = scratch.path().join("ledger");
    merci::ledger::init_ledger(&ledger_dir).unwrap();
    let outcomes = ["executed", "failed", "skipped", "blocked"];
    let stdout = String::from_utf8(eval.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 192);

    for (idx, line) in lines.iter().enumerate() {
        let parts: Vec<&str> = line.split(',').collect();
        assert_eq!(parts.len(), 5, "unexpected driver line: {line}");
        let result = parts[0];
        let skip_lean: bool = parts[1].parse().unwrap();
        let skip_cache_get: bool = parts[2].parse().unwrap();
        let mask: usize = parts[3].parse().unwrap();
        let lean_ok: bool = parts[4].parse().unwrap();

        let chosen: Vec<&str> = outcomes
            .iter()
            .enumerate()
            .filter_map(|(bit, &name)| ((mask & (1 << bit)) != 0).then_some(name))
            .collect();
        let steps_json: Vec<serde_json::Value> = chosen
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
        let run_id = format!("{idx:064x}");
        let doc = json!({
            "schema": merci::ledger::RECEIPT_SCHEMA,
            "run_id": run_id,
            "base_head": "a".repeat(40),
            "candidate_tree": "b".repeat(40),
            "producer_sha256": "c".repeat(64),
            "host_os": "macos",
            "host_arch": "aarch64",
            "manifest_sha256": "d".repeat(64),
            "capture_manifest_sha256": "unused",
            "skip_lean": skip_lean,
            "skip_cache_get": skip_cache_get,
            "result": result,
            "steps": steps_json
        });
        let rust_ok = match merci::ledger::append_receipt_bytes(
            &ledger_dir,
            &serde_json::to_vec(&doc).unwrap(),
        ) {
            Ok(_) => true,
            Err(merci::ledger::LedgerError::InvalidInput(_)) => false,
            Err(other) => panic!("unexpected non-validation ledger error on {line}: {other}"),
        };
        assert_eq!(rust_ok, lean_ok, "Rust/Lean 4.31 oracle mismatch on {line}");
    }
}

#[test]
#[ignore = "runs Lean 4.31.0 via elan; differential oracle between Merci.Ledger.Merkle and titania::tree"]
fn lean_4_31_merkle_inclusion_consistency_and_splice_match_titania() {
    use merci::capture::toolchain::ScratchDir;
    use merci::titania::tree::{
        ConsistencyProof, InclusionProof, LeafHash, LeafIndex, Sha256Digest, TreeHead, TreeSize,
        VerifiedExtension, consistency_proof, inclusion_proof, leaf_hash, tree_head, try_splice,
        verify_consistency, verify_inclusion,
    };
    use sha2::{Digest as _, Sha256};
    use std::num::NonZeroU64;

    fn eval_sym(expr: &str, leaves: &[LeafHash]) -> Sha256Digest {
        fn parse<'a>(s: &'a str, leaves: &[LeafHash]) -> (Sha256Digest, &'a str) {
            if let Some(rest) = s.strip_prefix('E') {
                return (tree_head(&[]).root(), rest);
            }
            if let Some(rest) = s.strip_prefix("L(") {
                let end = rest.find(')').expect("closing paren for leaf");
                let idx: usize = rest[..end].parse().expect("leaf index");
                return (leaves[idx].digest(), &rest[end + 1..]);
            }
            if let Some(rest) = s.strip_prefix("N(") {
                let (left, after_left) = parse(rest, leaves);
                let after_comma = after_left
                    .strip_prefix(',')
                    .expect("comma between node children");
                let (right, after_right) = parse(after_comma, leaves);
                let tail = after_right
                    .strip_prefix(')')
                    .expect("closing paren for node");
                let mut h = Sha256::new();
                h.update([0x01]);
                h.update(left.as_bytes());
                h.update(right.as_bytes());
                return (Sha256Digest::from_bytes(h.finalize().into()), tail);
            }
            panic!("unexpected symbolic digest expression: {s}");
        }
        let (digest, tail) = parse(expr, leaves);
        assert!(tail.is_empty(), "trailing symbolic tokens: {tail}");
        digest
    }

    let scratch = ScratchDir::create("merci-lean-merkle-oracle", false).unwrap();
    let root = repo_root();
    let olean_dir = scratch.path().join("olean/Merci/Ledger");
    fs::create_dir_all(&olean_dir).unwrap();

    // Compile Receipt, Protocol, Merkle, Soundness, Policy, Gossip, and Quorum with Lean 4.31.0.
    for module in [
        "Receipt",
        "Protocol",
        "Merkle",
        "Soundness",
        "Policy",
        "Gossip",
        "Quorum",
    ] {
        let compile = Command::new("elan")
            .env("LEAN_PATH", scratch.path().join("olean"))
            .args([
                "run",
                "leanprover/lean4:v4.31.0",
                "lean",
                "-R",
                root.join("lean").to_str().unwrap(),
                "-o",
                olean_dir.join(format!("{module}.olean")).to_str().unwrap(),
                root.join(format!("lean/Merci/Ledger/{module}.lean"))
                    .to_str()
                    .unwrap(),
            ])
            .output()
            .expect("elan must run Lean 4.31.0");
        assert!(
            compile.status.success(),
            "failed to compile {module}.lean: {}",
            String::from_utf8_lossy(&compile.stderr)
        );
    }

    // Lean driver evaluates merkleHash, inclusionPath, evalInclusion,
    // verifyInclusionBits, subproof, evalConsistency, verifyConsistencyBits,
    // tampered negatives, and power-of-two splices over sizes 0..=17.
    let driver = scratch.path().join("MerkleDriver.lean");
    fs::write(
        &driver,
        r#"import Merci.Ledger.Merkle
import Merci.Ledger.Soundness
import Merci.Ledger.Policy
import Merci.Ledger.Gossip
import Merci.Ledger.Quorum

open Merci.Ledger.Merkle
open Merci.Ledger.Soundness
open Merci.Ledger.Policy
open Merci.Ledger.Gossip
open Merci.Ledger.Quorum

def symAlg : HashAlg String where
  empty := "E"
  node l r := s!"N({l},{r})"

def mkLeaves (n : Nat) : List String :=
  (List.range n).map fun i => s!"L({i})"

def joinNodes (xs : List String) : String :=
  String.intercalate ";" xs

def main : IO Unit := do
  let maxN := 17
  for n in List.range (maxN + 1) do
    let xs := mkLeaves n
    let r := merkleHash symAlg xs
    IO.println s!"ROOT|{n}|{r}"
  for n in (List.range maxN).map (· + 1) do
    let xs := mkLeaves n
    let r := merkleHash symAlg xs
    for idx in List.range n do
      let leaf := s!"L({idx})"
      let proof := inclusionPath symAlg xs idx
      let evalOk := evalInclusion symAlg leaf idx n proof == some r
      let bitsOk := verifyInclusionBits symAlg leaf idx n r proof
      let badLeafEval := evalInclusion symAlg "L(999)" idx n proof == some r
      let badLeafBits := verifyInclusionBits symAlg "L(999)" idx n r proof
      let truncProof := proof.dropLast
      let badLenEval := if proof.isEmpty then false else evalInclusion symAlg leaf idx n truncProof == some r
      let badLenBits := if proof.isEmpty then false else verifyInclusionBits symAlg leaf idx n r truncProof
      let extraProof := proof ++ ["L(999)"]
      let badExtraEval := evalInclusion symAlg leaf idx n extraProof == some r
      let badExtraBits := verifyInclusionBits symAlg leaf idx n r extraProof
      IO.println s!"INC|{n}|{idx}|{evalOk}|{bitsOk}|{badLeafEval}|{badLeafBits}|{badLenEval}|{badLenBits}|{badExtraEval}|{badExtraBits}|{joinNodes proof}"
  for n in (List.range maxN).map (· + 1) do
    let xs := mkLeaves n
    let rN := merkleHash symAlg xs
    for m in (List.range n).map (· + 1) do
      if m < n then
        let ys := xs.take m
        let rM := merkleHash symAlg ys
        let proof := subproof symAlg xs m true
        let evalOk := evalConsistency symAlg m n rM proof == some (rM, rN)
        let bitsOk := verifyConsistencyBits symAlg m n rM rN proof
        let badOldEval := evalConsistency symAlg m n "L(999)" proof == some ("L(999)", rN)
        let badOldBits := verifyConsistencyBits symAlg m n "L(999)" rN proof
        let badNewEval := evalConsistency symAlg m n rM proof == some (rM, "L(999)")
        let badNewBits := verifyConsistencyBits symAlg m n rM "L(999)" proof
        let truncProof := proof.dropLast
        let badLenEval := evalConsistency symAlg m n rM truncProof == some (rM, rN)
        let badLenBits := verifyConsistencyBits symAlg m n rM rN truncProof
        IO.println s!"CON|{m}|{n}|{evalOk}|{bitsOk}|{badOldEval}|{badOldBits}|{badNewEval}|{badNewBits}|{badLenEval}|{badLenBits}|{joinNodes proof}"
  for n in (List.range maxN).map (· + 1) do
    let xs := mkLeaves n
    for k in [2, 4, 8, 16] do
      if k < n then
        for m in (List.range k).map (· + 1) do
          if m < k then
            let spliced := subproof symAlg (xs.take k) m true ++ subproof symAlg xs k true
            let direct := subproof symAlg xs m true
            IO.println s!"SPLICE|{m}|{k}|{n}|{spliced == direct}|{joinNodes spliced}"
  -- Non-power-of-two intermediate k = 3 (m = 1, n = 5): splicing does NOT equal direct proof.
  let xs5 := mkLeaves 5
  let badSplice := subproof symAlg (xs5.take 3) 1 true ++ subproof symAlg xs5 3 true
  let direct15 := subproof symAlg xs5 1 true
  IO.println s!"BADSPLICE|{badSplice == direct15}"
  -- Multi-hop consistency chains (both all-power-of-two and non-power-of-two intermediates).
  let mkChain (sizes : List Nat) : List (ConsistencyHop String) :=
    let rec go : List Nat → List (ConsistencyHop String)
      | a :: b :: rest =>
          let xsB := mkLeaves b
          let rA := merkleHash symAlg (xsB.take a)
          let rB := merkleHash symAlg xsB
          let p := subproof symAlg xsB a true
          ⟨a, rA, b, rB, p⟩ :: go (b :: rest)
      | _ => []
    go sizes
  for sizes in [[1, 2, 4, 8, 16, 17], [3, 4, 8, 13], [1, 3, 5, 9, 17], [2, 5, 7, 11]] do
    let firstSz := sizes.head!
    let lastSz := sizes.getLast!
    let rFirst := merkleHash symAlg (mkLeaves firstSz)
    let rLast := merkleHash symAlg (mkLeaves lastSz)
    let hops := mkChain sizes
    let okChain := verifyConsistencyChain symAlg firstSz rFirst lastSz rLast hops
    let badEmpty := verifyConsistencyChain symAlg firstSz rFirst lastSz rLast []
    let badFromPin := verifyConsistencyChain symAlg firstSz "L(999)" lastSz rLast hops
    let badToPin := verifyConsistencyChain symAlg firstSz rFirst lastSz "L(999)" hops
    let szStr := String.intercalate "," (sizes.map toString)
    IO.println s!"CHAIN|{szStr}|{okChain}|{badEmpty}|{badFromPin}|{badToPin}"
  -- Same-size divergent-root midpoint: two individually valid proofs (1->2 on A, 2->4 on B)
  -- sharing size 2 with distinct roots must be rejected by verifyConsistencyChain.
  let mkAltLeaves (n : Nat) : List String := (List.range n).map fun i => s!"L({i + 100})"
  let xsA2 := mkLeaves 2
  let rA1 := merkleHash symAlg (xsA2.take 1)
  let rA2 := merkleHash symAlg xsA2
  let hopA : ConsistencyHop String := ⟨1, rA1, 2, rA2, subproof symAlg xsA2 1 true⟩
  let xsB4 := mkAltLeaves 4
  let rB2 := merkleHash symAlg (xsB4.take 2)
  let rB4 := merkleHash symAlg xsB4
  let hopB : ConsistencyHop String := ⟨2, rB2, 4, rB4, subproof symAlg xsB4 2 true⟩
  let hopAOk := verifyConsistencyBits symAlg 1 2 rA1 rA2 hopA.proof
  let hopBOk := verifyConsistencyBits symAlg 2 4 rB2 rB4 hopB.proof
  let divChainOk := verifyConsistencyChain symAlg 1 rA1 4 rB4 [hopA, hopB]
  IO.println s!"DIVMID|{hopAOk}|{hopBOk}|{divChainOk}"
  -- Hop-limit boundary: 64-hop valid chain accepted, 65-hop valid chain rejected.
  let mkUnitChain (hopsCount : Nat) : List (ConsistencyHop String) :=
    (List.range hopsCount).map fun idx =>
      let m := idx + 1
      let n := idx + 2
      let xsN := mkLeaves n
      ⟨m, merkleHash symAlg (xsN.take m), n, merkleHash symAlg xsN, subproof symAlg xsN m true⟩
  let hops64 := mkUnitChain 64
  let hops65 := mkUnitChain 65
  let r1 := merkleHash symAlg (mkLeaves 1)
  let r65 := merkleHash symAlg (mkLeaves 65)
  let r66 := merkleHash symAlg (mkLeaves 66)
  let ok64 := verifyConsistencyChain symAlg 1 r1 65 r65 hops64
  let ok65 := verifyConsistencyChain symAlg 1 r1 66 r66 hops65
  IO.println s!"HOPBOUND|{ok64}|{ok65}"
  -- Offline audit bundle differential check across empty-genesis, same-size,
  -- earlier-checkpoint, omitted-consistency, equivocating, and inadmissible cases.
  let okReceipt : Merci.Ledger.Receipt.ReceiptSpec :=
    { skipLean := false, skipCacheGet := false, result := .passed, steps := [.executed] }
  let badReceipt : Merci.Ledger.Receipt.ReceiptSpec :=
    { skipLean := true, skipCacheGet := false, result := .passed, steps := [.executed] }
  let xs5a := mkLeaves 5
  let r5a := merkleHash symAlg xs5a
  let r2a := merkleHash symAlg (xs5a.take 2)
  let inc2 := inclusionPath symAlg xs5a 2
  let con25 := subproof symAlg xs5a 2 true
  let aEmpty := verifyAuditBundle symAlg okReceipt "L(2)" 2 5 r5a inc2 0 "E" none
  let aSame := verifyAuditBundle symAlg okReceipt "L(2)" 2 5 r5a inc2 5 r5a none
  let aEarlier := verifyAuditBundle symAlg okReceipt "L(2)" 2 5 r5a inc2 2 r2a (some con25)
  let aMissingCon := verifyAuditBundle symAlg okReceipt "L(2)" 2 5 r5a inc2 2 r2a none
  let aBadReceipt := verifyAuditBundle symAlg badReceipt "L(2)" 2 5 r5a inc2 2 r2a (some con25)
  let aEquiv := verifyAuditBundle symAlg okReceipt "L(2)" 2 5 r5a inc2 5 "L(999)" none
  IO.println s!"AUDIT|{aEmpty}|{aSame}|{aEarlier}|{aMissingCon}|{aBadReceipt}|{aEquiv}"
  -- Declarative release-policy differential check against Rust `evaluate_audit_bundle_policy`.
  let fullOk : FullReceipt := {
    baseHead := "baseA",
    candidateTree := "treeA",
    producerSha256 := "prodA",
    hostOs := "macos",
    hostArch := "aarch64",
    manifestSha256 := "manA",
    captureManifestSha256 := "unused",
    skipLean := false,
    skipCacheGet := false,
    result := .passed,
    steps := [
      { suite := "default", check := "cargo_test", outcome := .executed },
      { suite := "formal", check := "lean_modules", outcome := .executed }
    ]
  }
  let fullSmuggle : FullReceipt := {
    fullOk with
    result := .failed,
    steps := [
      { suite := "default", check := "cargo_test", outcome := .failed },
      { suite := "default", check := "cargo_test", outcome := .executed }
    ]
  }
  let fullDupPassed : FullReceipt := {
    fullOk with
    steps := [
      { suite := "default", check := "cargo_test", outcome := .executed },
      { suite := "default", check := "cargo_test", outcome := .executed },
      { suite := "formal", check := "lean_modules", outcome := .executed }
    ]
  }
  let strictPol : AuditPolicy := {
    requirePassed := true,
    requireConsistency := true,
    forbidDuplicateSteps := true,
    candidateTree := some "treeA",
    baseHead := some "baseA",
    manifestSha256 := some "manA",
    captureManifestSha256 := some "unused",
    allowedProducers := ["prodA"],
    allowedHosts := [{ os := "macos", arch := "aarch64" }],
    requiredSteps := [
      { suite := "default", check := "cargo_test" },
      { suite := "formal", check := "lean_modules" }
    ]
  }
  let pOkPinned := verifyAndGateAuditBundle symAlg strictPol fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pOkNoConReq := verifyAndGateAuditBundle symAlg { strictPol with requireConsistency := false } fullOk "L(2)" 2 5 r5a inc2 0 "E" none false
  let pMissCon := verifyAndGateAuditBundle symAlg strictPol fullOk "L(2)" 2 5 r5a inc2 0 "E" none false
  let pBadTree := verifyAndGateAuditBundle symAlg { strictPol with candidateTree := some "treeB" } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pBadBase := verifyAndGateAuditBundle symAlg { strictPol with baseHead := some "baseB" } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pBadMan := verifyAndGateAuditBundle symAlg { strictPol with manifestSha256 := some "manB" } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pBadProd := verifyAndGateAuditBundle symAlg { strictPol with allowedProducers := ["prodB"] } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pBadHost := verifyAndGateAuditBundle symAlg { strictPol with allowedHosts := [{ os := "linux", arch := "x86_64" }] } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pMissStep := verifyAndGateAuditBundle symAlg { strictPol with requiredSteps := [{ suite := "formal", check := "missing" }] } fullOk "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pDupForbid := verifyAndGateAuditBundle symAlg strictPol fullDupPassed "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pDupAllow := verifyAndGateAuditBundle symAlg { strictPol with forbidDuplicateSteps := false } fullDupPassed "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  let pSmuggle := verifyAndGateAuditBundle symAlg { strictPol with requirePassed := false, forbidDuplicateSteps := false, requiredSteps := [{ suite := "default", check := "cargo_test" }] } fullSmuggle "L(2)" 2 5 r5a inc2 2 r2a (some con25) true
  IO.println s!"POLICY|{pOkPinned}|{pOkNoConReq}|{pMissCon}|{pBadTree}|{pBadBase}|{pBadMan}|{pBadProd}|{pBadHost}|{pMissStep}|{pDupForbid}|{pDupAllow}|{pSmuggle}"
  -- Multi-checkpoint gossip differential check against Rust `audit_gossip`.
  let xsG5 := mkLeaves 5
  let rG0 := merkleHash symAlg (mkLeaves 0)
  let rG1 := merkleHash symAlg (mkLeaves 1)
  let rG3 := merkleHash symAlg (mkLeaves 3)
  let rG5 := merkleHash symAlg xsG5
  let rG2 := merkleHash symAlg (mkLeaves 2)
  let rG4 := merkleHash symAlg (mkLeaves 4)
  let rGFork1 := merkleHash symAlg (mkAltLeaves 1)
  let rGFork2 := merkleHash symAlg (mkAltLeaves 2)
  let rGFork3 := merkleHash symAlg (mkAltLeaves 3)
  let gHop12 : ConsistencyHop String := ⟨1, rG1, 2, rG2, subproof symAlg (mkLeaves 2) 1 true⟩
  let gHop24 : ConsistencyHop String := ⟨2, rG2, 4, rG4, subproof symAlg (mkLeaves 4) 2 true⟩
  let gHop13 : ConsistencyHop String := ⟨1, rG1, 3, rG3, subproof symAlg (mkLeaves 3) 1 true⟩
  let gHop35 : ConsistencyHop String := ⟨3, rG3, 5, rG5, subproof symAlg xsG5 3 true⟩
  let gHop15 : ConsistencyHop String := ⟨1, rG1, 5, rG5, subproof symAlg xsG5 1 true⟩
  let gForkHop12 : ConsistencyHop String := ⟨1, rGFork1, 2, rGFork2, subproof symAlg (mkAltLeaves 2) 1 true⟩
  let gTl : List (Checkpoint String) := [⟨0, rG0⟩, ⟨1, rG1⟩, ⟨3, rG3⟩, ⟨5, rG5⟩]
  let gOk := auditGossipLinear symAlg [gHop13, gHop35] gTl
  let gGap := auditGossipLinear symAlg [gHop13, gHop15] [⟨1, rG1⟩, ⟨3, rG3⟩, ⟨5, rG5⟩]
  let gFork := auditGossipLinear symAlg [gHop13, gHop35] [⟨1, rG1⟩, ⟨3, rG3⟩, ⟨3, rGFork3⟩, ⟨5, rG5⟩]
  let gBadProof := auditGossipLinear symAlg [{ gHop13 with proof := ["L(999)"] }, gHop35] gTl
  let gProofConflict := auditGossipLinear symAlg [gForkHop12] [⟨1, rG1⟩]
  let gMissingEp := auditGossipLinear symAlg [gHop12] [⟨1, rG1⟩]
  let gUnionEp := auditGossipLinear symAlg [gHop12] [⟨1, rG1⟩, ⟨2, rG2⟩]
  let gUnlinkedEp := auditGossipLinear symAlg [gHop24] [⟨1, rG1⟩, ⟨2, rG2⟩, ⟨4, rG4⟩]
  IO.println s!"GOSSIP|{gOk}|{gGap}|{gFork}|{gBadProof}|{gProofConflict}|{gMissingEp}|{gUnionEp}|{gUnlinkedEp}"
  -- Multi-receipt quorum differential check against Rust `evaluate_quorum_bundle_policy`.
  let qRecLinux : FullReceipt := {
    baseHead := "baseA",
    candidateTree := "treeA",
    producerSha256 := "prodA",
    hostOs := "linux",
    hostArch := "x86_64",
    manifestSha256 := "manA",
    captureManifestSha256 := "unused",
    skipLean := false,
    skipCacheGet := false,
    result := .passed,
    steps := [{ suite := "default", check := "cargo_test", outcome := .executed }]
  }
  let qRecMac : FullReceipt := {
    baseHead := "baseA",
    candidateTree := "treeA",
    producerSha256 := "prodA",
    hostOs := "macos",
    hostArch := "aarch64",
    manifestSha256 := "manA",
    captureManifestSha256 := "unused",
    skipLean := false,
    skipCacheGet := false,
    result := .passed,
    steps := [
      { suite := "default", check := "cargo_test", outcome := .executed },
      { suite := "formal", check := "lean_modules", outcome := .executed }
    ]
  }
  let qRecDiffBase : FullReceipt := { qRecMac with baseHead := "baseB" }
  let qRecDiffMan : FullReceipt := { qRecMac with manifestSha256 := "manB" }
  let qObPolBase : AuditPolicy := {
    requirePassed := true,
    requireConsistency := false,
    forbidDuplicateSteps := true,
    candidateTree := none,
    baseHead := none,
    manifestSha256 := none,
    captureManifestSha256 := none,
    allowedProducers := ["prodA"],
    allowedHosts := [],
    requiredSteps := [{ suite := "default", check := "cargo_test" }]
  }
  let qObCi : QuorumObligation := {
    id := "ci",
    policy := qObPolBase
  }
  let qObLean : QuorumObligation := {
    id := "lean",
    policy := {
      qObPolBase with
      allowedHosts := [{ os := "macos", arch := "aarch64" }],
      requiredSteps := [{ suite := "formal", check := "lean_modules" }]
    }
  }
  let qPolStrict : QuorumPolicy := {
    requireConsistency := true,
    requireDistinctRuns := true,
    requireSameBaseHead := true,
    requireSameManifest := true,
    candidateTree := some "treeA",
    baseHead := some "baseA",
    obligations := [qObCi, qObLean]
  }
  let inc0 := inclusionPath symAlg xs5a 0
  let inc1 := inclusionPath symAlg xs5a 1
  let wCi : QuorumWitness String := {
    obligationId := "ci", runId := "run0", receipt := qRecLinux,
    leaf := "L(0)", idx := 0, incProof := inc0
  }
  let wLean : QuorumWitness String := {
    obligationId := "lean", runId := "run1", receipt := qRecMac,
    leaf := "L(1)", idx := 1, incProof := inc1
  }
  let wCiReplay : QuorumWitness String := { wLean with obligationId := "ci" }
  let wLeanDiffBase : QuorumWitness String := { wLean with receipt := qRecDiffBase }
  let wLeanDiffMan : QuorumWitness String := { wLean with receipt := qRecDiffMan }
  let wLeanBadProof : QuorumWitness String := { wLean with incProof := ["L(999)"] }
  let q1OkPinned := verifyQuorumBundle symAlg qPolStrict "treeA" 5 r5a 2 r2a (some con25) true [wCi, wLean]
  let q2OkNoConReq := verifyQuorumBundle symAlg { qPolStrict with requireConsistency := false } "treeA" 5 r5a 0 "E" none false [wCi, wLean]
  let q3MissCon := verifyQuorumBundle symAlg qPolStrict "treeA" 5 r5a 0 "E" none false [wCi, wLean]
  let q4DupRunReject := verifyQuorumBundle symAlg qPolStrict "treeA" 5 r5a 2 r2a (some con25) true [wCiReplay, wLean]
  let q5DupRunAllow := verifyQuorumBundle symAlg { qPolStrict with requireDistinctRuns := false } "treeA" 5 r5a 2 r2a (some con25) true [wCiReplay, wLean]
  let q6WrongTree := verifyQuorumBundle symAlg { qPolStrict with candidateTree := some "treeB" } "treeA" 5 r5a 2 r2a (some con25) true [wCi, wLean]
  let q7BaseDiv := verifyQuorumBundle symAlg { qPolStrict with baseHead := none } "treeA" 5 r5a 2 r2a (some con25) true [wCi, wLeanDiffBase]
  let q8ManDiv := verifyQuorumBundle symAlg { qPolStrict with baseHead := none } "treeA" 5 r5a 2 r2a (some con25) true [wCi, wLeanDiffMan]
  let q9MissOb := verifyQuorumBundle symAlg qPolStrict "treeA" 5 r5a 2 r2a (some con25) true [wCi]
  let q10BadInc := verifyQuorumBundle symAlg qPolStrict "treeA" 5 r5a 2 r2a (some con25) true [wCi, wLeanBadProof]
  IO.println s!"QUORUM|{q1OkPinned}|{q2OkNoConReq}|{q3MissCon}|{q4DupRunReject}|{q5DupRunAllow}|{q6WrongTree}|{q7BaseDiv}|{q8ManDiv}|{q9MissOb}|{q10BadInc}"
"#,
    )
    .unwrap();

    let eval = Command::new("elan")
        .env("LEAN_PATH", scratch.path().join("olean"))
        .args([
            "run",
            "leanprover/lean4:v4.31.0",
            "lean",
            "--run",
            driver.to_str().unwrap(),
        ])
        .output()
        .expect("elan must run Lean Merkle driver");
    assert!(
        eval.status.success(),
        "Lean Merkle driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&eval.stdout),
        String::from_utf8_lossy(&eval.stderr)
    );

    const MAX_N: usize = 17;
    let leaves: Vec<LeafHash> = (0..MAX_N)
        .map(|i| leaf_hash(format!("merci-merkle-oracle-leaf-{i}").as_bytes()))
        .collect();

    let mut root_count = 0usize;
    let mut inc_count = 0usize;
    let mut con_count = 0usize;
    let mut splice_count = 0usize;
    let mut chain_count = 0usize;
    let mut divmid_seen = false;
    let mut hopbound_seen = false;
    let mut audit_seen = false;
    let mut policy_seen = false;
    let mut gossip_seen = false;
    let mut quorum_seen = false;

    let stdout = String::from_utf8(eval.stdout).unwrap();
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split('|').collect();
        match parts[0] {
            "ROOT" => {
                let n: usize = parts[1].parse().unwrap();
                let lean_root = eval_sym(parts[2], &leaves);
                let rust_root = tree_head(&leaves[..n]).root();
                assert_eq!(lean_root, rust_root, "root mismatch at size={n}");
                root_count += 1;
            }
            "INC" => {
                let n: usize = parts[1].parse().unwrap();
                let idx: usize = parts[2].parse().unwrap();
                assert_eq!(parts[3], "true", "evalInclusion failed on ({n},{idx})");
                assert_eq!(
                    parts[4], "true",
                    "verifyInclusionBits failed on ({n},{idx})"
                );
                for neg in &parts[5..11] {
                    assert_eq!(*neg, "false", "tampered inclusion accepted on {line}");
                }
                let lean_nodes: Vec<Sha256Digest> = if parts[11].is_empty() {
                    Vec::new()
                } else {
                    parts[11]
                        .split(';')
                        .map(|expr| eval_sym(expr, &leaves))
                        .collect()
                };
                let rust_proof = inclusion_proof(&leaves[..n], LeafIndex::new(idx as u64)).unwrap();
                assert_eq!(
                    lean_nodes.as_slice(),
                    rust_proof.nodes(),
                    "inclusion proof node mismatch at ({n},{idx})"
                );
                let head = tree_head(&leaves[..n]);
                verify_inclusion(leaves[idx], LeafIndex::new(idx as u64), head, &rust_proof)
                    .unwrap();
                let forged_leaf = leaf_hash(b"forged-leaf");
                assert!(
                    verify_inclusion(forged_leaf, LeafIndex::new(idx as u64), head, &rust_proof)
                        .is_err()
                );
                if !rust_proof.nodes().is_empty() {
                    let trunc = InclusionProof::try_from(
                        rust_proof.nodes()[..rust_proof.nodes().len() - 1].to_vec(),
                    )
                    .unwrap();
                    assert!(
                        verify_inclusion(leaves[idx], LeafIndex::new(idx as u64), head, &trunc)
                            .is_err()
                    );
                }
                let mut extended_nodes = rust_proof.nodes().to_vec();
                extended_nodes.push(forged_leaf.digest());
                let extended = InclusionProof::try_from(extended_nodes).unwrap();
                assert!(
                    verify_inclusion(leaves[idx], LeafIndex::new(idx as u64), head, &extended)
                        .is_err()
                );
                inc_count += 1;
            }
            "CON" => {
                let m: usize = parts[1].parse().unwrap();
                let n: usize = parts[2].parse().unwrap();
                assert_eq!(parts[3], "true", "evalConsistency failed on ({m},{n})");
                assert_eq!(
                    parts[4], "true",
                    "verifyConsistencyBits failed on ({m},{n})"
                );
                for neg in &parts[5..11] {
                    assert_eq!(*neg, "false", "tampered consistency accepted on {line}");
                }
                let lean_nodes: Vec<Sha256Digest> = if parts[11].is_empty() {
                    Vec::new()
                } else {
                    parts[11]
                        .split(';')
                        .map(|expr| eval_sym(expr, &leaves))
                        .collect()
                };
                let rust_proof =
                    consistency_proof(&leaves[..n], NonZeroU64::new(m as u64).unwrap()).unwrap();
                assert_eq!(
                    lean_nodes.as_slice(),
                    rust_proof.nodes(),
                    "consistency proof node mismatch at ({m},{n})"
                );
                let earlier = tree_head(&leaves[..m]);
                let later = tree_head(&leaves[..n]);
                verify_consistency(earlier, later, &rust_proof).unwrap();
                let forged_digest = leaf_hash(b"forged-root").digest();
                let bad_earlier =
                    TreeHead::try_from_parts(TreeSize::new(m as u64), forged_digest).unwrap();
                let bad_later =
                    TreeHead::try_from_parts(TreeSize::new(n as u64), forged_digest).unwrap();
                assert!(verify_consistency(bad_earlier, later, &rust_proof).is_err());
                assert!(verify_consistency(earlier, bad_later, &rust_proof).is_err());
                let trunc_nodes = rust_proof.nodes()[..rust_proof.nodes().len() - 1].to_vec();
                if trunc_nodes.is_empty() {
                    assert!(ConsistencyProof::try_from(trunc_nodes).is_err());
                } else {
                    let trunc = ConsistencyProof::try_from(trunc_nodes).unwrap();
                    assert!(verify_consistency(earlier, later, &trunc).is_err());
                }
                con_count += 1;
            }
            "SPLICE" => {
                let m: usize = parts[1].parse().unwrap();
                let k: usize = parts[2].parse().unwrap();
                let n: usize = parts[3].parse().unwrap();
                assert_eq!(parts[4], "true", "Lean splice mismatch on ({m},{k},{n})");
                let lean_nodes: Vec<Sha256Digest> = parts[5]
                    .split(';')
                    .map(|expr| eval_sym(expr, &leaves))
                    .collect();
                let h_m = tree_head(&leaves[..m]);
                let h_k = tree_head(&leaves[..k]);
                let h_n = tree_head(&leaves[..n]);
                let p1 =
                    consistency_proof(&leaves[..k], NonZeroU64::new(m as u64).unwrap()).unwrap();
                let p2 =
                    consistency_proof(&leaves[..n], NonZeroU64::new(k as u64).unwrap()).unwrap();
                let e1 = VerifiedExtension::try_new(h_m, h_k, &p1).unwrap();
                let e2 = VerifiedExtension::try_new(h_k, h_n, &p2).unwrap();
                let spliced = try_splice(e1, e2).unwrap();
                assert_eq!(
                    lean_nodes.as_slice(),
                    spliced.nodes(),
                    "spliced proof mismatch on ({m},{k},{n})"
                );
                verify_consistency(h_m, h_n, &spliced).unwrap();
                splice_count += 1;
            }
            "BADSPLICE" => {
                assert_eq!(
                    parts[1], "false",
                    "non-power-of-two splice (m=1,k=3,n=5) must not match direct proof"
                );
                let h1 = tree_head(&leaves[..1]);
                let h3 = tree_head(&leaves[..3]);
                let h5 = tree_head(&leaves[..5]);
                let p13 = consistency_proof(&leaves[..3], NonZeroU64::new(1).unwrap()).unwrap();
                let p35 = consistency_proof(&leaves[..5], NonZeroU64::new(3).unwrap()).unwrap();
                let e13 = VerifiedExtension::try_new(h1, h3, &p13).unwrap();
                let e35 = VerifiedExtension::try_new(h3, h5, &p35).unwrap();
                assert!(try_splice(e13, e35).is_err());
            }
            "CHAIN" => {
                let sizes: Vec<usize> = parts[1].split(',').map(|s| s.parse().unwrap()).collect();
                assert_eq!(
                    parts[2], "true",
                    "Lean verifyConsistencyChain failed on {line}"
                );
                assert_eq!(parts[3], "false", "Lean accepted empty chain on {line}");
                assert_eq!(parts[4], "false", "Lean accepted wrong from-pin on {line}");
                assert_eq!(parts[5], "false", "Lean accepted wrong to-pin on {line}");

                let bundles: Vec<merci::ledger::ConsistencyBundle> = sizes
                    .windows(2)
                    .map(|w| {
                        let (m, n) = (w[0], w[1]);
                        let from = tree_head(&leaves[..m]);
                        let to = tree_head(&leaves[..n]);
                        let proof =
                            consistency_proof(&leaves[..n], NonZeroU64::new(m as u64).unwrap())
                                .unwrap();
                        merci::ledger::ConsistencyBundle {
                            schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                            from: merci::ledger::LedgerHead::from_tree_head(from),
                            to: merci::ledger::LedgerHead::from_tree_head(to),
                            proof: proof.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        }
                    })
                    .collect();
                let report = merci::ledger::verify_consistency_chain(
                    &bundles,
                    Some(&bundles[0].from),
                    Some(&bundles[bundles.len() - 1].to),
                )
                .expect("Rust verify_consistency_chain must match Lean");
                assert_eq!(report.hops, bundles.len());
                let mids: Vec<u64> = sizes[1..sizes.len() - 1]
                    .iter()
                    .map(|&s| s as u64)
                    .collect();
                assert_eq!(report.intermediate_sizes, mids);
                assert_eq!(
                    report.spliced.is_some(),
                    mids.iter().all(|s| s.is_power_of_two())
                );
                assert!(merci::ledger::verify_consistency_chain(&[], None, None).is_err());
                let mut wrong_from = bundles[0].from.clone();
                wrong_from.root = "0".repeat(64);
                assert!(
                    merci::ledger::verify_consistency_chain(
                        &bundles,
                        Some(&wrong_from),
                        Some(&bundles[bundles.len() - 1].to),
                    )
                    .is_err()
                );
                let mut wrong_to = bundles[bundles.len() - 1].to.clone();
                wrong_to.root = "0".repeat(64);
                assert!(
                    merci::ledger::verify_consistency_chain(
                        &bundles,
                        Some(&bundles[0].from),
                        Some(&wrong_to),
                    )
                    .is_err()
                );
                chain_count += 1;
            }
            "DIVMID" => {
                assert_eq!(parts[1], "true", "Lean hopA must verify individually");
                assert_eq!(parts[2], "true", "Lean hopB must verify individually");
                assert_eq!(
                    parts[3], "false",
                    "Lean must reject same-size divergent-root midpoint"
                );
                let alt_leaves: Vec<LeafHash> = (0..4)
                    .map(|i| leaf_hash(format!("merci-merkle-oracle-alt-{i}").as_bytes()))
                    .collect();
                let mk_b = |src: &[LeafHash], m: usize, n: usize| {
                    let from = tree_head(&src[..m]);
                    let to = tree_head(&src[..n]);
                    let proof =
                        consistency_proof(&src[..n], NonZeroU64::new(m as u64).unwrap()).unwrap();
                    merci::ledger::ConsistencyBundle {
                        schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                        from: merci::ledger::LedgerHead::from_tree_head(from),
                        to: merci::ledger::LedgerHead::from_tree_head(to),
                        proof: proof.nodes().iter().map(|d| format!("{d:x}")).collect(),
                    }
                };
                let hop_a = mk_b(&leaves, 1, 2);
                let hop_b = mk_b(&alt_leaves, 2, 4);
                assert_eq!(hop_a.to.size, hop_b.from.size);
                assert_ne!(hop_a.to.root, hop_b.from.root);
                merci::ledger::verify_consistency_bundle(&hop_a, None, None).unwrap();
                merci::ledger::verify_consistency_bundle(&hop_b, None, None).unwrap();
                assert!(
                    merci::ledger::splice_consistency_bundles(&hop_a, &hop_b, None, None).is_err()
                );
                assert!(
                    merci::ledger::verify_consistency_chain(&[hop_a, hop_b], None, None).is_err()
                );
                divmid_seen = true;
            }
            "HOPBOUND" => {
                assert_eq!(parts[1], "true", "Lean must accept 64-hop valid chain");
                assert_eq!(parts[2], "false", "Lean must reject 65-hop valid chain");
                let bound_leaves: Vec<LeafHash> = (0..66)
                    .map(|i| leaf_hash(format!("merci-merkle-oracle-bound-{i}").as_bytes()))
                    .collect();
                let hops65: Vec<merci::ledger::ConsistencyBundle> = (1..=65)
                    .map(|m| {
                        let from = tree_head(&bound_leaves[..m]);
                        let to = tree_head(&bound_leaves[..m + 1]);
                        let proof = consistency_proof(
                            &bound_leaves[..m + 1],
                            NonZeroU64::new(m as u64).unwrap(),
                        )
                        .unwrap();
                        merci::ledger::ConsistencyBundle {
                            schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                            from: merci::ledger::LedgerHead::from_tree_head(from),
                            to: merci::ledger::LedgerHead::from_tree_head(to),
                            proof: proof.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        }
                    })
                    .collect();
                let ok64 = merci::ledger::verify_consistency_chain(
                    &hops65[..64],
                    Some(&hops65[0].from),
                    Some(&hops65[63].to),
                )
                .expect("Rust must accept 64-hop valid chain");
                assert_eq!(ok64.hops, 64);
                assert!(merci::ledger::verify_consistency_chain(&hops65, None, None).is_err());
                hopbound_seen = true;
            }
            "AUDIT" => {
                assert_eq!(parts[1], "true", "Lean AUDIT empty-genesis failed");
                assert_eq!(parts[2], "true", "Lean AUDIT same-size failed");
                assert_eq!(parts[3], "true", "Lean AUDIT earlier-checkpoint failed");
                assert_eq!(
                    parts[4], "false",
                    "Lean AUDIT must reject omitted consistency"
                );
                assert_eq!(
                    parts[5], "false",
                    "Lean AUDIT must reject inadmissible receipt"
                );
                assert_eq!(
                    parts[6], "false",
                    "Lean AUDIT must reject equivocating checkpoint"
                );

                let mk_receipt_val = |seed: u8, skip_lean: bool| -> serde_json::Value {
                    let h64 = format!("{seed:02x}").repeat(32);
                    let h40 = format!("{seed:02x}").repeat(20);
                    serde_json::json!({
                        "schema": merci::ledger::RECEIPT_SCHEMA,
                        "run_id": h64,
                        "base_head": h40,
                        "candidate_tree": h40,
                        "producer_sha256": h64,
                        "host_os": "macos",
                        "host_arch": "aarch64",
                        "manifest_sha256": h64,
                        "capture_manifest_sha256": "unused",
                        "skip_lean": skip_lean,
                        "skip_cache_get": false,
                        "result": "passed",
                        "steps": [{ "suite": "s", "check": "c", "outcome": "executed" }]
                    })
                };
                let ok_receipts: Vec<serde_json::Value> =
                    (1u8..=5).map(|i| mk_receipt_val(i, false)).collect();
                let r_leaves: Vec<LeafHash> = ok_receipts
                    .iter()
                    .map(|v| {
                        let raw = serde_json::to_vec(v).unwrap();
                        let canon = merci::ledger::canonicalize_json_bytes(&raw).unwrap();
                        leaf_hash(canon.as_bytes())
                    })
                    .collect();
                let h0 = merci::ledger::LedgerHead::empty();
                let h2 = merci::ledger::LedgerHead::from_tree_head(tree_head(&r_leaves[..2]));
                let h5 = merci::ledger::LedgerHead::from_tree_head(tree_head(&r_leaves));
                let inc = inclusion_proof(&r_leaves, LeafIndex::new(2)).unwrap();
                let con = consistency_proof(&r_leaves, NonZeroU64::new(2).unwrap()).unwrap();
                let base_bundle = merci::ledger::AuditBundle {
                    schema: merci::ledger::AUDIT_BUNDLE_SCHEMA.to_owned(),
                    receipt: ok_receipts[2].clone(),
                    inclusion: merci::ledger::InclusionBundle {
                        schema: merci::ledger::INCLUSION_PROOF_SCHEMA.to_owned(),
                        index: 2,
                        leaf_hash: format!("{:x}", r_leaves[2].digest()),
                        head: h5.clone(),
                        proof: inc.nodes().iter().map(|d| format!("{d:x}")).collect(),
                    },
                    consistency: None,
                };
                let with_con = merci::ledger::AuditBundle {
                    consistency: Some(merci::ledger::ConsistencyBundle {
                        schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                        from: h2.clone(),
                        to: h5.clone(),
                        proof: con.nodes().iter().map(|d| format!("{d:x}")).collect(),
                    }),
                    ..base_bundle.clone()
                };
                assert!(
                    merci::ledger::verify_audit_bundle(&base_bundle, Some(&h5), Some(&h0)).is_ok()
                );
                assert!(
                    merci::ledger::verify_audit_bundle(&base_bundle, Some(&h5), Some(&h5)).is_ok()
                );
                assert!(
                    merci::ledger::verify_audit_bundle(&with_con, Some(&h5), Some(&h2)).is_ok()
                );
                assert!(
                    merci::ledger::verify_audit_bundle(&base_bundle, Some(&h5), Some(&h2)).is_err()
                );
                let mut equiv_h5 = h5.clone();
                equiv_h5.root = "0".repeat(64);
                assert!(
                    merci::ledger::verify_audit_bundle(&base_bundle, Some(&h5), Some(&equiv_h5))
                        .is_err()
                );
                // Inadmissible receipt (`skip_lean = true, result = passed`) is rejected even with valid tree.
                let bad_receipt = mk_receipt_val(99, true);
                let bad_canon = merci::ledger::canonicalize_json_bytes(
                    &serde_json::to_vec(&bad_receipt).unwrap(),
                )
                .unwrap();
                let bad_leaf = leaf_hash(bad_canon.as_bytes());
                let bad_head = merci::ledger::LedgerHead::from_tree_head(tree_head(&[bad_leaf]));
                let bad_bundle = merci::ledger::AuditBundle {
                    schema: merci::ledger::AUDIT_BUNDLE_SCHEMA.to_owned(),
                    receipt: bad_receipt,
                    inclusion: merci::ledger::InclusionBundle {
                        schema: merci::ledger::INCLUSION_PROOF_SCHEMA.to_owned(),
                        index: 0,
                        leaf_hash: format!("{:x}", bad_leaf.digest()),
                        head: bad_head.clone(),
                        proof: Vec::new(),
                    },
                    consistency: None,
                };
                assert!(
                    merci::ledger::verify_audit_bundle(&bad_bundle, Some(&bad_head), Some(&h0))
                        .is_err()
                );
                audit_seen = true;
            }
            "POLICY" => {
                let lean_flags: Vec<bool> = parts[1..=12]
                    .iter()
                    .map(|s| match *s {
                        "true" => true,
                        "false" => false,
                        other => panic!("unexpected bool in POLICY line: {other}"),
                    })
                    .collect();
                let tree_a = "aa".repeat(20);
                let tree_b = "bb".repeat(20);
                let base_a = "11".repeat(20);
                let base_b = "22".repeat(20);
                let prod_a = "33".repeat(32);
                let prod_b = "44".repeat(32);
                let man_a = "55".repeat(32);
                let man_b = "66".repeat(32);

                let mk_full = |seed: u8, result: &str, steps: serde_json::Value| {
                    serde_json::json!({
                        "schema": merci::ledger::RECEIPT_SCHEMA,
                        "run_id": format!("{seed:02x}").repeat(32),
                        "base_head": base_a,
                        "candidate_tree": tree_a,
                        "producer_sha256": prod_a,
                        "host_os": "macos",
                        "host_arch": "aarch64",
                        "manifest_sha256": man_a,
                        "capture_manifest_sha256": "unused",
                        "skip_lean": false,
                        "skip_cache_get": false,
                        "result": result,
                        "steps": steps,
                    })
                };
                let ok_steps = serde_json::json!([
                    { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                    { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
                ]);
                let dup_steps = serde_json::json!([
                    { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                    { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                    { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
                ]);
                let smuggle_steps = serde_json::json!([
                    { "suite": "default", "check": "cargo_test", "outcome": "failed" },
                    { "suite": "default", "check": "cargo_test", "outcome": "executed" }
                ]);
                let build_bundle = |target: serde_json::Value, with_con: bool| {
                    let mut recs: Vec<serde_json::Value> = (1u8..=5)
                        .map(|i| mk_full(i, "passed", ok_steps.clone()))
                        .collect();
                    recs[2] = target;
                    let r_leaves: Vec<LeafHash> = recs
                        .iter()
                        .map(|v| {
                            let c = merci::ledger::canonicalize_json_bytes(
                                &serde_json::to_vec(v).unwrap(),
                            )
                            .unwrap();
                            leaf_hash(c.as_bytes())
                        })
                        .collect();
                    let h2 = merci::ledger::LedgerHead::from_tree_head(tree_head(&r_leaves[..2]));
                    let h5 = merci::ledger::LedgerHead::from_tree_head(tree_head(&r_leaves));
                    let inc = inclusion_proof(&r_leaves, LeafIndex::new(2)).unwrap();
                    let con = if with_con {
                        let p = consistency_proof(&r_leaves, NonZeroU64::new(2).unwrap()).unwrap();
                        Some(merci::ledger::ConsistencyBundle {
                            schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                            from: h2.clone(),
                            to: h5.clone(),
                            proof: p.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        })
                    } else {
                        None
                    };
                    let b = merci::ledger::AuditBundle {
                        schema: merci::ledger::AUDIT_BUNDLE_SCHEMA.to_owned(),
                        receipt: recs[2].clone(),
                        inclusion: merci::ledger::InclusionBundle {
                            schema: merci::ledger::INCLUSION_PROOF_SCHEMA.to_owned(),
                            index: 2,
                            leaf_hash: format!("{:x}", r_leaves[2].digest()),
                            head: h5.clone(),
                            proof: inc.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        },
                        consistency: con,
                    };
                    (b, h5, h2)
                };

                let strict = merci::ledger::AuditPolicy {
                    schema: merci::ledger::POLICY_SCHEMA.to_owned(),
                    require_passed: true,
                    require_consistency: true,
                    forbid_duplicate_steps: true,
                    candidate_tree: Some(tree_a.clone()),
                    base_head: Some(base_a.clone()),
                    manifest_sha256: Some(man_a.clone()),
                    capture_manifest_sha256: Some("unused".to_owned()),
                    allowed_producers: vec![prod_a.clone()],
                    allowed_hosts: vec![merci::ledger::HostSpec {
                        os: "macos".to_owned(),
                        arch: "aarch64".to_owned(),
                    }],
                    required_steps: vec![
                        merci::ledger::RequiredStep {
                            suite: "default".to_owned(),
                            check: "cargo_test".to_owned(),
                        },
                        merci::ledger::RequiredStep {
                            suite: "formal".to_owned(),
                            check: "lean_modules".to_owned(),
                        },
                    ],
                };

                let (b_ok_con, h5_ok, h2_ok) =
                    build_bundle(mk_full(3, "passed", ok_steps.clone()), true);
                let (b_ok_nocon, h5_nc, _) =
                    build_bundle(mk_full(3, "passed", ok_steps.clone()), false);
                let (b_dup, h5_dup, h2_dup) = build_bundle(mk_full(3, "passed", dup_steps), true);
                let (b_smug, h5_smug, h2_smug) =
                    build_bundle(mk_full(3, "failed", smuggle_steps), true);

                let eval_ok = |b: &merci::ledger::AuditBundle,
                               h: &merci::ledger::LedgerHead,
                               e: Option<&merci::ledger::LedgerHead>,
                               p: &merci::ledger::AuditPolicy| {
                    merci::ledger::evaluate_audit_bundle_policy(b, Some(h), e, p)
                        .map(|ev| ev.admitted)
                        .unwrap_or(false)
                };

                let rust_flags = vec![
                    eval_ok(&b_ok_con, &h5_ok, Some(&h2_ok), &strict),
                    eval_ok(
                        &b_ok_nocon,
                        &h5_nc,
                        None,
                        &merci::ledger::AuditPolicy {
                            require_consistency: false,
                            ..strict.clone()
                        },
                    ),
                    eval_ok(&b_ok_nocon, &h5_nc, None, &strict),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            candidate_tree: Some(tree_b),
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            base_head: Some(base_b),
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            manifest_sha256: Some(man_b),
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            allowed_producers: vec![prod_b],
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            allowed_hosts: vec![merci::ledger::HostSpec {
                                os: "linux".to_owned(),
                                arch: "x86_64".to_owned(),
                            }],
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_ok_con,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::AuditPolicy {
                            required_steps: vec![merci::ledger::RequiredStep {
                                suite: "formal".to_owned(),
                                check: "missing".to_owned(),
                            }],
                            ..strict.clone()
                        },
                    ),
                    eval_ok(&b_dup, &h5_dup, Some(&h2_dup), &strict),
                    eval_ok(
                        &b_dup,
                        &h5_dup,
                        Some(&h2_dup),
                        &merci::ledger::AuditPolicy {
                            forbid_duplicate_steps: false,
                            ..strict.clone()
                        },
                    ),
                    eval_ok(
                        &b_smug,
                        &h5_smug,
                        Some(&h2_smug),
                        &merci::ledger::AuditPolicy {
                            require_passed: false,
                            forbid_duplicate_steps: false,
                            required_steps: vec![merci::ledger::RequiredStep {
                                suite: "default".to_owned(),
                                check: "cargo_test".to_owned(),
                            }],
                            ..strict.clone()
                        },
                    ),
                ];
                let expected = vec![
                    true, true, false, false, false, false, false, false, false, false, true, false,
                ];
                assert_eq!(lean_flags, expected, "Lean POLICY oracle unexpected flags");
                assert_eq!(
                    rust_flags, lean_flags,
                    "Rust/Lean POLICY differential mismatch"
                );
                policy_seen = true;
            }
            "GOSSIP" => {
                let lean_flags: Vec<bool> = parts[1..=8]
                    .iter()
                    .map(|s| match *s {
                        "true" => true,
                        "false" => false,
                        other => panic!("unexpected bool in GOSSIP line: {other}"),
                    })
                    .collect();
                let alt_leaves: Vec<LeafHash> = (0usize..5)
                    .map(|i| leaf_hash(format!("merci-gossip-oracle-alt-{i}").as_bytes()))
                    .collect();
                let mk_h = |xs: &[LeafHash], n: usize| {
                    merci::ledger::LedgerHead::from_tree_head(tree_head(&xs[..n]))
                };
                let mk_p = |xs: &[LeafHash], f: usize, t: usize| {
                    let p =
                        consistency_proof(&xs[..t], NonZeroU64::new(f as u64).unwrap()).unwrap();
                    merci::ledger::ConsistencyBundle {
                        schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                        from: mk_h(xs, f),
                        to: mk_h(xs, t),
                        proof: p.nodes().iter().map(|d| format!("{d:x}")).collect(),
                    }
                };
                let obs =
                    |l: &str, h: merci::ledger::LedgerHead| merci::ledger::GossipObservation {
                        label: l.to_owned(),
                        head: h,
                    };
                let p12 = mk_p(&leaves, 1, 2);
                let p24 = mk_p(&leaves, 2, 4);
                let p13 = mk_p(&leaves, 1, 3);
                let p35 = mk_p(&leaves, 3, 5);
                let p15 = mk_p(&leaves, 1, 5);
                let fork_p12 = mk_p(&alt_leaves, 1, 2);
                let mut bad_p13 = p13.clone();
                bad_p13.proof[0] = "0".repeat(64);
                let is_consistent =
                    |o: &[merci::ledger::GossipObservation],
                     p: &[merci::ledger::ConsistencyBundle]| {
                        matches!(
                            merci::ledger::audit_gossip(o, p),
                            Ok(r) if r.verdict == merci::ledger::GossipVerdict::Consistent
                        )
                    };
                let expected = vec![true, false, false, false, false, false, true, false];
                assert_eq!(lean_flags, expected, "Lean GOSSIP oracle unexpected flags");
                assert_eq!(
                    is_consistent(
                        &[
                            obs("g0", mk_h(&leaves, 0)),
                            obs("g1", mk_h(&leaves, 1)),
                            obs("g3", mk_h(&leaves, 3)),
                            obs("g5", mk_h(&leaves, 5)),
                        ],
                        &[p13.clone(), p35.clone()],
                    ),
                    lean_flags[0]
                );
                assert_eq!(
                    is_consistent(
                        &[
                            obs("g1", mk_h(&leaves, 1)),
                            obs("g3", mk_h(&leaves, 3)),
                            obs("g5", mk_h(&leaves, 5)),
                        ],
                        &[p13.clone(), p15],
                    ),
                    lean_flags[1]
                );
                assert_eq!(
                    is_consistent(
                        &[
                            obs("g1", mk_h(&leaves, 1)),
                            obs("g3", mk_h(&leaves, 3)),
                            obs("f3", mk_h(&alt_leaves, 3)),
                            obs("g5", mk_h(&leaves, 5)),
                        ],
                        &[p13, p35.clone()],
                    ),
                    lean_flags[2]
                );
                assert_eq!(
                    is_consistent(
                        &[
                            obs("g0", mk_h(&leaves, 0)),
                            obs("g1", mk_h(&leaves, 1)),
                            obs("g3", mk_h(&leaves, 3)),
                            obs("g5", mk_h(&leaves, 5)),
                        ],
                        &[bad_p13, p35],
                    ),
                    lean_flags[3]
                );
                assert_eq!(
                    is_consistent(&[obs("g1", mk_h(&leaves, 1))], &[fork_p12]),
                    lean_flags[4]
                );
                assert_eq!(
                    is_consistent(&[obs("g1", mk_h(&leaves, 1))], &[p12]),
                    lean_flags[6]
                );
                assert_eq!(
                    is_consistent(&[obs("g1", mk_h(&leaves, 1))], &[p24]),
                    lean_flags[7]
                );
                gossip_seen = true;
            }
            "QUORUM" => {
                let lean_flags: Vec<bool> = parts[1..=10]
                    .iter()
                    .map(|s| match *s {
                        "true" => true,
                        "false" => false,
                        other => panic!("unexpected bool in QUORUM line: {other}"),
                    })
                    .collect();
                let tree_a = "1".repeat(40);
                let tree_b = "2".repeat(40);
                let base_a = "3".repeat(40);
                let base_b = "4".repeat(40);
                let prod_a = "5".repeat(64);
                let man_a = "7".repeat(64);
                let man_b = "8".repeat(64);

                let mk_q_receipt = |seed: u8,
                                    tree: &str,
                                    base: &str,
                                    man: &str,
                                    os: &str,
                                    arch: &str,
                                    steps: serde_json::Value| {
                    serde_json::to_vec(&serde_json::json!({
                        "schema": merci::ledger::RECEIPT_SCHEMA,
                        "run_id": format!("{seed:064x}"),
                        "base_head": base,
                        "candidate_tree": tree,
                        "producer_sha256": prod_a,
                        "host_os": os,
                        "host_arch": arch,
                        "manifest_sha256": man,
                        "capture_manifest_sha256": "unused",
                        "skip_lean": false,
                        "skip_cache_get": false,
                        "result": "passed",
                        "steps": steps,
                    }))
                    .unwrap()
                };

                let build_q_bundle = |r0_bytes: &[u8],
                                      r1_bytes: &[u8],
                                      with_con: bool|
                 -> (
                    merci::ledger::QuorumBundle,
                    merci::ledger::LedgerHead,
                    merci::ledger::LedgerHead,
                ) {
                    let mut receipt_bytes: Vec<Vec<u8>> =
                        vec![r0_bytes.to_vec(), r1_bytes.to_vec()];
                    for extra in 2u8..5 {
                        receipt_bytes.push(mk_q_receipt(
                            100 + extra,
                            &tree_b,
                            &base_a,
                            &man_a,
                            "linux",
                            "x86_64",
                            serde_json::json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
                        ));
                    }
                    let q_leaves: Vec<LeafHash> = receipt_bytes
                        .iter()
                        .map(|raw| {
                            let canon = merci::ledger::canonicalize_json_bytes(raw).unwrap();
                            leaf_hash(canon.as_bytes())
                        })
                        .collect();
                    let h2 = merci::ledger::LedgerHead::from_tree_head(tree_head(&q_leaves[..2]));
                    let h5 = merci::ledger::LedgerHead::from_tree_head(tree_head(&q_leaves));
                    let inc0 = inclusion_proof(&q_leaves, LeafIndex::new(0)).unwrap();
                    let inc1 = inclusion_proof(&q_leaves, LeafIndex::new(1)).unwrap();
                    let consistency = with_con.then(|| {
                        let con =
                            consistency_proof(&q_leaves, NonZeroU64::new(2).unwrap()).unwrap();
                        merci::ledger::ConsistencyBundle {
                            schema: merci::ledger::CONSISTENCY_PROOF_SCHEMA.to_owned(),
                            from: h2.clone(),
                            to: h5.clone(),
                            proof: con.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        }
                    });
                    let w0 = merci::ledger::QuorumWitnessEntry {
                        obligation_id: "ci".to_owned(),
                        receipt: serde_json::from_slice(&receipt_bytes[0]).unwrap(),
                        inclusion: merci::ledger::InclusionBundle {
                            schema: merci::ledger::INCLUSION_PROOF_SCHEMA.to_owned(),
                            index: 0,
                            leaf_hash: format!("{:x}", q_leaves[0].digest()),
                            head: h5.clone(),
                            proof: inc0.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        },
                    };
                    let w1 = merci::ledger::QuorumWitnessEntry {
                        obligation_id: "lean".to_owned(),
                        receipt: serde_json::from_slice(&receipt_bytes[1]).unwrap(),
                        inclusion: merci::ledger::InclusionBundle {
                            schema: merci::ledger::INCLUSION_PROOF_SCHEMA.to_owned(),
                            index: 1,
                            leaf_hash: format!("{:x}", q_leaves[1].digest()),
                            head: h5.clone(),
                            proof: inc1.nodes().iter().map(|d| format!("{d:x}")).collect(),
                        },
                    };
                    let qb = merci::ledger::QuorumBundle {
                        schema: merci::ledger::QUORUM_BUNDLE_SCHEMA.to_owned(),
                        candidate_tree: tree_a.clone(),
                        head: h5.clone(),
                        consistency,
                        witnesses: vec![w0, w1],
                    };
                    (qb, h5, h2)
                };

                let r_linux = mk_q_receipt(
                    10,
                    &tree_a,
                    &base_a,
                    &man_a,
                    "linux",
                    "x86_64",
                    serde_json::json!([{ "suite": "default", "check": "cargo_test", "outcome": "executed" }]),
                );
                let r_mac = mk_q_receipt(
                    11,
                    &tree_a,
                    &base_a,
                    &man_a,
                    "macos",
                    "aarch64",
                    serde_json::json!([
                        { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                        { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
                    ]),
                );
                let r_mac_diff_base = mk_q_receipt(
                    12,
                    &tree_a,
                    &base_b,
                    &man_a,
                    "macos",
                    "aarch64",
                    serde_json::json!([
                        { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                        { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
                    ]),
                );
                let r_mac_diff_man = mk_q_receipt(
                    13,
                    &tree_a,
                    &base_a,
                    &man_b,
                    "macos",
                    "aarch64",
                    serde_json::json!([
                        { "suite": "default", "check": "cargo_test", "outcome": "executed" },
                        { "suite": "formal", "check": "lean_modules", "outcome": "executed" }
                    ]),
                );

                let (qb_ok, h5_ok, h2_ok) = build_q_bundle(&r_linux, &r_mac, true);
                let (qb_nc, h5_nc, _) = build_q_bundle(&r_linux, &r_mac, false);
                let (qb_base_div, h5_bd, h2_bd) = build_q_bundle(&r_linux, &r_mac_diff_base, true);
                let (qb_man_div, h5_md, h2_md) = build_q_bundle(&r_linux, &r_mac_diff_man, true);

                let mut qb_replay = qb_ok.clone();
                qb_replay.witnesses[0].receipt = qb_replay.witnesses[1].receipt.clone();
                qb_replay.witnesses[0].inclusion = qb_replay.witnesses[1].inclusion.clone();

                let mut qb_miss = qb_ok.clone();
                qb_miss.witnesses.truncate(1);

                let mut qb_bad_inc = qb_ok.clone();
                qb_bad_inc.witnesses[1].inclusion.proof = vec!["0".repeat(64)];

                let strict_q = merci::ledger::QuorumPolicy {
                    schema: merci::ledger::QUORUM_POLICY_SCHEMA.to_owned(),
                    require_consistency: true,
                    require_distinct_runs: true,
                    require_same_base_head: true,
                    require_same_manifest: true,
                    candidate_tree: Some(tree_a.clone()),
                    base_head: Some(base_a.clone()),
                    obligations: vec![
                        merci::ledger::QuorumObligation {
                            id: "ci".to_owned(),
                            require_passed: true,
                            forbid_duplicate_steps: true,
                            manifest_sha256: None,
                            capture_manifest_sha256: None,
                            allowed_producers: vec![prod_a.clone()],
                            allowed_hosts: vec![],
                            required_steps: vec![merci::ledger::RequiredStep {
                                suite: "default".to_owned(),
                                check: "cargo_test".to_owned(),
                            }],
                        },
                        merci::ledger::QuorumObligation {
                            id: "lean".to_owned(),
                            require_passed: true,
                            forbid_duplicate_steps: true,
                            manifest_sha256: None,
                            capture_manifest_sha256: None,
                            allowed_producers: vec![prod_a.clone()],
                            allowed_hosts: vec![merci::ledger::HostSpec {
                                os: "macos".to_owned(),
                                arch: "aarch64".to_owned(),
                            }],
                            required_steps: vec![merci::ledger::RequiredStep {
                                suite: "formal".to_owned(),
                                check: "lean_modules".to_owned(),
                            }],
                        },
                    ],
                };
                let eval_q = |b: &merci::ledger::QuorumBundle,
                              h: &merci::ledger::LedgerHead,
                              e: Option<&merci::ledger::LedgerHead>,
                              p: &merci::ledger::QuorumPolicy| {
                    merci::ledger::evaluate_quorum_bundle_policy(b, Some(h), e, p)
                        .map(|ev| ev.admitted)
                        .unwrap_or(false)
                };

                let rust_flags = vec![
                    eval_q(&qb_ok, &h5_ok, Some(&h2_ok), &strict_q),
                    eval_q(
                        &qb_nc,
                        &h5_nc,
                        None,
                        &merci::ledger::QuorumPolicy {
                            require_consistency: false,
                            ..strict_q.clone()
                        },
                    ),
                    eval_q(&qb_nc, &h5_nc, None, &strict_q),
                    eval_q(&qb_replay, &h5_ok, Some(&h2_ok), &strict_q),
                    eval_q(
                        &qb_replay,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::QuorumPolicy {
                            require_distinct_runs: false,
                            ..strict_q.clone()
                        },
                    ),
                    eval_q(
                        &qb_ok,
                        &h5_ok,
                        Some(&h2_ok),
                        &merci::ledger::QuorumPolicy {
                            candidate_tree: Some(tree_b.clone()),
                            ..strict_q.clone()
                        },
                    ),
                    eval_q(
                        &qb_base_div,
                        &h5_bd,
                        Some(&h2_bd),
                        &merci::ledger::QuorumPolicy {
                            base_head: None,
                            ..strict_q.clone()
                        },
                    ),
                    eval_q(
                        &qb_man_div,
                        &h5_md,
                        Some(&h2_md),
                        &merci::ledger::QuorumPolicy {
                            base_head: None,
                            ..strict_q.clone()
                        },
                    ),
                    eval_q(&qb_miss, &h5_ok, Some(&h2_ok), &strict_q),
                    eval_q(&qb_bad_inc, &h5_ok, Some(&h2_ok), &strict_q),
                ];
                let expected = vec![
                    true, true, false, false, true, false, false, false, false, false,
                ];
                assert_eq!(lean_flags, expected, "Lean QUORUM oracle unexpected flags");
                assert_eq!(
                    rust_flags, lean_flags,
                    "Rust/Lean QUORUM differential mismatch"
                );
                quorum_seen = true;
            }
            other => panic!("unexpected oracle record kind: {other}"),
        }
    }

    assert_eq!(root_count, MAX_N + 1);
    assert_eq!(inc_count, MAX_N * (MAX_N + 1) / 2);
    assert_eq!(con_count, MAX_N * (MAX_N - 1) / 2);
    assert!(
        splice_count > 100,
        "expected >100 splices, got {splice_count}"
    );
    assert_eq!(chain_count, 4);
    assert!(divmid_seen);
    assert!(hopbound_seen);
    assert!(audit_seen);
    assert!(policy_seen);
    assert!(gossip_seen);
    assert!(quorum_seen);
}
