//! Pure-Rust replay harness for the formal Lean experiments in `tests/formal/`.
//!
//! Replaces the legacy `tests/formal/check.sh` script. Both replay tests are
//! `#[ignore]` because they require an external Lean 4.31.0 executable and
//! prebuilt Batteries (and Aeneas/Mathlib for the `--rust` extraction replay).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use merci::capture::toolchain::ScratchDir;

const BASE_MODULES: &[(&str, &str)] = &[
    ("lean", "Merci/Correspondence/Audit"),
    ("lean", "Merci/Correspondence/Sound"),
    ("tests/formal", "Composition"),
    ("tests/formal", "Prefix"),
    ("tests/formal", "Obligations"),
    ("tests/formal", "Alignment"),
    ("tests/formal", "Bounded"),
    ("tests/formal", "Completion"),
    ("tests/formal", "EarlyRefusal"),
    ("tests/formal", "IndexedScan"),
    ("tests/formal", "CompletionBounds"),
    ("tests/formal", "OpenContext"),
    ("tests/formal", "Residual"),
    ("tests/formal", "Capacity"),
    ("tests/formal", "Provenance"),
    ("tests/formal", "Histories"),
];

const RUST_MODULES: &[(&str, &str)] = &[
    ("tests/formal", "CheckedCost"),
    ("tests/formal", "RustPreflight"),
    ("tests/formal", "RustRecords"),
    ("tests/formal", "RustFold"),
    ("tests/formal", "RustIndex"),
    ("tests/formal", "RustCharges"),
    ("tests/formal", "RustSlots"),
    ("tests/formal", "RustCompare"),
    ("tests/formal", "RustAdapter"),
];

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

fn check_module(lean: &Path, lean_path: &str, root: &Path, out_dir: &Path, module: &str) {
    let olean = out_dir.join(format!("{module}.olean"));
    if let Some(parent) = olean.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let src = root.join(format!("{module}.lean"));
    let output = Command::new(lean)
        .env("LEAN_PATH", lean_path)
        .arg("-DwarningAsError=true")
        .arg("-R")
        .arg(root)
        .arg("-o")
        .arg(&olean)
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("cannot invoke lean for {module}: {e}"));
    assert!(
        output.status.success(),
        "lean check failed for {module}:\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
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

#[test]
#[ignore = "requires MERCI_LEAN (Lean 4.31.0) and MERCI_BATTERIES"]
fn replay_formal_lean_experiments() {
    let lean = require_env("MERCI_LEAN", "the Lean 4.31.0 executable");
    let batteries = require_env("MERCI_BATTERIES", "the built Batteries library directory");
    verify_lean_version(&lean);

    let root = repo_root();
    let scratch = ScratchDir::create("merci-formal", false).unwrap();
    let lean_path = format!("{}:{}", scratch.path().display(), batteries.display());
    for (dir, module) in BASE_MODULES {
        check_module(&lean, &lean_path, &root.join(dir), scratch.path(), module);
    }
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
    let base_lean_path = format!("{}:{}", scratch.path().display(), batteries.display());
    for (dir, module) in BASE_MODULES {
        check_module(
            &lean,
            &base_lean_path,
            &root.join(dir),
            scratch.path(),
            module,
        );
    }

    let rust_lean_path = format!("{base_lean_path}:{}", aeneas_lean.display());
    check_module(
        &lean,
        &rust_lean_path,
        &root.join("tests/formal"),
        scratch.path(),
        "RustText",
    );

    let kernel_src = fs::read_to_string(root.join("proofs/Completion/Kernel.lean")).unwrap();
    let rewritten = bind_rust_externals(&kernel_src).expect("kernel external binding failed");
    let staged_kernel = scratch.path().join("Completion/Kernel.lean");
    fs::create_dir_all(staged_kernel.parent().unwrap()).unwrap();
    fs::write(&staged_kernel, rewritten).unwrap();

    check_module(
        &lean,
        &rust_lean_path,
        scratch.path(),
        scratch.path(),
        "Completion/Kernel",
    );
    for (dir, module) in RUST_MODULES {
        check_module(
            &lean,
            &rust_lean_path,
            &root.join(dir),
            scratch.path(),
            module,
        );
    }
}
