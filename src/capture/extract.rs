//! Isolated Charon + Aeneas extraction, clean-diff verification, and locked
//! publication with rollback.

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::Serialize;

use super::publish_lean_set;
use wills::exec;

use super::CaptureError;
use super::compare::compare_split_outputs;
use super::manifest::{CaptureManifest, CaptureMode, CaptureSpec};
use super::postprocess::{
    dedup_shared_provider, expand_discriminant, omit_discriminants, strip_trailing_blanks,
};
use super::toolchain::{ScratchDir, VerifiedToolchain};

const EXTRACT_TIMEOUT: Duration = Duration::from_secs(300);

const VERIFY_PROFILES: &[(&str, &[&str])] = &[
    (
        "release",
        &[
            "-C",
            "debug-assertions=no",
            "-C",
            "overflow-checks=yes",
            "-C",
            "panic=unwind",
        ],
    ),
    (
        "debug",
        &[
            "-C",
            "debug-assertions=yes",
            "-C",
            "overflow-checks=yes",
            "-C",
            "panic=unwind",
        ],
    ),
];

/// Action performed after running Charon and Aeneas on a capture target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum CaptureAction {
    /// Verify that generated Lean matches committed files (and has zero
    /// external stubs in `check_only` mode) without modifying the repository.
    Check,
    /// Replace the admitted Lean set with rollback under an exclusive lock on
    /// `proofs/`. Refused for `check_only` targets.
    Write,
}

/// Summary of one completed capture execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CaptureOutcome {
    /// Capture target name.
    pub name: String,
    /// Number of Lean files verified or written.
    pub files_checked: usize,
    /// Path to retained scratch directory when `keep_scratch` was requested.
    pub scratch_dir: Option<PathBuf>,
}

fn leaf_wrapper(leaves: &[String]) -> String {
    let mut groups = BTreeMap::<&str, Vec<&str>>::new();
    let mut order = Vec::new();
    for leaf in leaves {
        let (parent, child) = leaf
            .split_once("::")
            .map_or((leaf.as_str(), None), |(a, b)| (a, Some(b)));
        let children = groups.entry(parent).or_insert_with(|| {
            order.push(parent);
            Vec::new()
        });
        children.extend(child);
    }
    let mut wrapper = String::from("#![no_std]\n");
    for parent in order {
        let children = &groups[parent];
        if children.is_empty() {
            wrapper.push_str(&format!("pub(crate) mod {parent};\n"));
        } else {
            wrapper.push_str(&format!("pub mod {parent} {{\n"));
            for child in children {
                wrapper.push_str(&format!("    pub mod {child};\n"));
            }
            wrapper.push_str("}\n");
        }
    }
    wrapper
}

/// Runs one capture target using a cryptographically verified toolchain.
///
/// # Errors
/// Returns [`CaptureError`] on tool failure, external-stub violation, drift
/// against committed Lean files, or write failure.
pub fn run_capture(
    manifest: &CaptureManifest,
    spec: &CaptureSpec,
    toolchain: &VerifiedToolchain,
    repo_root: &Path,
    action: CaptureAction,
    keep_scratch: bool,
) -> Result<CaptureOutcome, CaptureError> {
    let outcomes = run_captures(
        manifest,
        std::slice::from_ref(spec),
        toolchain,
        repo_root,
        action,
        keep_scratch,
    )?;
    Ok(outcomes.into_iter().next().expect("one target selected"))
}

pub(super) fn validate_selection(
    manifest: &CaptureManifest,
    specs: &[CaptureSpec],
    action: CaptureAction,
) -> Result<(), CaptureError> {
    if specs.is_empty() {
        return Err(CaptureError::InvalidManifest(
            "no capture targets selected".into(),
        ));
    }
    for spec in specs {
        let mut expected = manifest.capture(&spec.name)?.clone();
        expected.verify_profiles |= spec.verify_profiles;
        if expected != *spec {
            return Err(CaptureError::InvalidManifest(format!(
                "capture {} differs from manifest",
                spec.name
            )));
        }
        if let Some(name) = &spec.compare_to {
            let target = manifest.capture(name)?;
            if !spec.check_only || !spec.split_files || target.check_only || !target.split_files {
                return Err(CaptureError::InvalidManifest(
                    "comparison requires a split check against committed split files".into(),
                ));
            }
        }
        if action == CaptureAction::Write && spec.check_only {
            return Err(CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: "cannot run write action on a check_only capture".into(),
            });
        }
    }
    Ok(())
}

/// Check or publish all selected targets under a single proof-directory lock.
///
/// # Errors
/// Rejects invalid selections, extraction failures and conflicting outputs
/// before replacing any files. A failed replacement triggers batch rollback.
pub fn run_captures(
    manifest: &CaptureManifest,
    specs: &[CaptureSpec],
    toolchain: &VerifiedToolchain,
    repo_root: &Path,
    action: CaptureAction,
    keep_scratch: bool,
) -> Result<Vec<CaptureOutcome>, CaptureError> {
    validate_selection(manifest, specs, action)?;
    toolchain.check_pins(&manifest.toolchain)?;
    let repo_root = fs::canonicalize(repo_root).map_err(|e| {
        CaptureError::io(
            format!("cannot canonicalize repo root {}", repo_root.display()),
            e,
        )
    })?;
    let proofs = repo_root.join("proofs");
    let _lock = specs
        .iter()
        .any(|spec| !spec.check_only || spec.compare_to.is_some() || spec.shared_provider.is_some())
        .then(|| lock_proofs_dir(&proofs, action))
        .transpose()?;
    let mut outcomes = Vec::with_capacity(specs.len());
    let mut pending = BTreeMap::new();
    for spec in specs {
        let (generated, scratch_dir) = generate(spec, toolchain, &repo_root, keep_scratch)?;
        outcomes.push(CaptureOutcome {
            name: spec.name.clone(),
            files_checked: generated.len(),
            scratch_dir,
        });
        if let Some(target_name) = &spec.compare_to {
            compare_split_outputs(&repo_root, spec, manifest.capture(target_name)?, &generated)?;
        } else if !spec.check_only {
            match action {
                CaptureAction::Check => {
                    verify_committed_match(&proofs.join(&spec.subdir), &spec.name, &generated)?
                }
                CaptureAction::Write => {
                    for (name, bytes) in generated {
                        let dest = Path::new(&spec.subdir).join(name);
                        if pending.insert(dest.clone(), bytes).is_some() {
                            return Err(CaptureError::InvalidManifest(format!(
                                "multiple captures write {}",
                                dest.display()
                            )));
                        }
                    }
                }
            }
        }
    }
    if action == CaptureAction::Write {
        // Deduplication read the committed provider. Publishing a replacement
        // in this batch would invalidate that comparison.
        for provider in specs.iter().filter_map(|s| s.shared_provider.as_ref()) {
            if let Ok(rel) = Path::new(&provider.lean_file).strip_prefix("proofs")
                && pending.contains_key(rel)
            {
                return Err(CaptureError::InvalidManifest(format!(
                    "publish shared provider {} separately",
                    provider.lean_file
                )));
            }
        }
        let files = pending
            .iter()
            .map(|(path, bytes)| (path.clone(), bytes.as_slice()))
            .collect();
        publish_lean_set(&proofs, &files)?;
    }
    Ok(outcomes)
}

type Generated = BTreeMap<String, Vec<u8>>;

fn generate(
    spec: &CaptureSpec,
    toolchain: &VerifiedToolchain,
    repo_root: &Path,
    keep_scratch: bool,
) -> Result<(Generated, Option<PathBuf>), CaptureError> {
    let source_path = repo_root.join(&spec.source);
    let source_meta = fs::symlink_metadata(&source_path)
        .map_err(|e| CaptureError::io(format!("cannot stat {}", source_path.display()), e))?;
    if source_meta.file_type().is_symlink() {
        return Err(CaptureError::SymlinkNotAllowed(source_path));
    }
    let canonical_source = fs::canonicalize(&source_path)
        .map_err(|e| CaptureError::io(format!("cannot resolve {}", source_path.display()), e))?;
    if !canonical_source.starts_with(repo_root) {
        return Err(CaptureError::CheckFailed {
            capture: spec.name.clone(),
            detail: format!("source {} escapes repository root", spec.source),
        });
    }

    let scratch = ScratchDir::create(&format!("merci-capture-{}", spec.name), keep_scratch)?;
    let llbc_path = scratch.path().join("crate.llbc");
    let out_dir = scratch.path().join("lean");
    fs::create_dir_all(&out_dir)
        .map_err(|e| CaptureError::io(format!("cannot create {}", out_dir.display()), e))?;

    let (charon_cwd, entry_file) = match spec.mode {
        CaptureMode::Direct => (repo_root.to_owned(), PathBuf::from(&spec.source)),
        CaptureMode::Leaf => {
            if !spec.leaf_modules.is_empty() {
                let mut all_sources = Vec::with_capacity(1 + spec.extra_sources.len());
                all_sources.push(spec.source.as_str());
                all_sources.extend(spec.extra_sources.iter().map(String::as_str));
                for rel in all_sources {
                    let src = repo_root.join(rel);
                    let meta = fs::symlink_metadata(&src).map_err(|e| {
                        CaptureError::io(format!("cannot stat {}", src.display()), e)
                    })?;
                    if meta.file_type().is_symlink() {
                        return Err(CaptureError::SymlinkNotAllowed(src));
                    }
                    let canon = fs::canonicalize(&src).map_err(|e| {
                        CaptureError::io(format!("cannot resolve {}", src.display()), e)
                    })?;
                    if !canon.starts_with(repo_root) {
                        return Err(CaptureError::CheckFailed {
                            capture: spec.name.clone(),
                            detail: format!("source {rel} escapes repository root"),
                        });
                    }
                    let dest = scratch.path().join(rel);
                    if let Some(parent) = dest.parent() {
                        fs::create_dir_all(parent).map_err(|e| {
                            CaptureError::io(format!("cannot create {}", parent.display()), e)
                        })?;
                    }
                    fs::copy(&canon, &dest)
                        .map_err(|e| CaptureError::io(format!("cannot stage {rel}"), e))?;
                }
                let wrapper = leaf_wrapper(&spec.leaf_modules);
                let staged_root = scratch.path().join("src/lib.rs");
                if let Some(parent) = staged_root.parent() {
                    fs::create_dir_all(parent).map_err(|e| {
                        CaptureError::io(format!("cannot create {}", parent.display()), e)
                    })?;
                }
                fs::write(&staged_root, wrapper)
                    .map_err(|e| CaptureError::io("cannot write leaf wrapper", e))?;
                (scratch.path().to_path_buf(), PathBuf::from("src/lib.rs"))
            } else {
                let module = spec.leaf_module.as_deref().ok_or_else(|| {
                    CaptureError::InvalidManifest(format!(
                        "capture `{}` leaf mode missing leaf_module",
                        spec.name
                    ))
                })?;
                if let Some((outer, inner)) = module.split_once("::") {
                    let staged_dir = scratch.path().join("src").join(outer);
                    fs::create_dir_all(&staged_dir).map_err(|e| {
                        CaptureError::io(format!("cannot create {}", staged_dir.display()), e)
                    })?;
                    let mirrored = staged_dir.join(format!("{inner}.rs"));
                    fs::copy(&canonical_source, &mirrored).map_err(|e| {
                        CaptureError::io(format!("cannot stage leaf source {}", spec.source), e)
                    })?;
                    let staged_root = scratch.path().join("src/lib.rs");
                    let wrapper = format!("mod {outer} {{ mod {inner}; }}\n");
                    fs::write(&staged_root, wrapper)
                        .map_err(|e| CaptureError::io("cannot write leaf wrapper", e))?;
                    (scratch.path().to_path_buf(), PathBuf::from("src/lib.rs"))
                } else {
                    let mirrored = scratch.path().join(&spec.source);
                    if let Some(parent) = mirrored.parent() {
                        fs::create_dir_all(parent).map_err(|e| {
                            CaptureError::io(format!("cannot create {}", parent.display()), e)
                        })?;
                    }
                    fs::copy(&canonical_source, &mirrored).map_err(|e| {
                        CaptureError::io(format!("cannot stage leaf source {}", spec.source), e)
                    })?;
                    let staged_root = scratch.path().join("leaf_root.rs");
                    let wrapper = format!(
                        "#![no_std]\n#[path = {:?}]\npub mod {module};\n",
                        spec.source
                    );
                    fs::write(&staged_root, wrapper)
                        .map_err(|e| CaptureError::io("cannot write leaf wrapper", e))?;
                    (scratch.path().to_path_buf(), PathBuf::from("leaf_root.rs"))
                }
            }
        }
    };

    let generated = if spec.verify_profiles {
        let mut baseline: Option<(&str, BTreeMap<String, Vec<u8>>)> = None;
        for (label, flags) in VERIFY_PROFILES {
            let profile_llbc = scratch.path().join(format!("crate-{label}.llbc"));
            let profile_out = scratch.path().join(format!("lean-{label}"));
            fs::create_dir_all(&profile_out).map_err(|e| {
                CaptureError::io(format!("cannot create {}", profile_out.display()), e)
            })?;
            run_charon(
                toolchain,
                spec,
                &charon_cwd,
                &entry_file,
                &profile_llbc,
                flags,
            )?;
            run_aeneas(toolchain, spec, &profile_llbc, &profile_out)?;
            let produced = collect_generated_lean(repo_root, &profile_out, spec)?;
            if let Some((base_label, base_files)) = &baseline {
                if *base_files != produced {
                    return Err(CaptureError::CheckFailed {
                        capture: spec.name.clone(),
                        detail: format!(
                            "generated Lean diverged between `{base_label}` and `{label}` profiles"
                        ),
                    });
                }
            } else {
                baseline = Some((label, produced));
            }
        }
        baseline.expect("VERIFY_PROFILES is non-empty").1
    } else {
        run_charon(toolchain, spec, &charon_cwd, &entry_file, &llbc_path, &[])?;
        run_aeneas(toolchain, spec, &llbc_path, &out_dir)?;
        collect_generated_lean(repo_root, &out_dir, spec)?
    };
    let retained_scratch = keep_scratch.then(|| scratch.path().to_path_buf());

    Ok((generated, retained_scratch))
}

/// Explicit Charon invocation parameters for downstream proof-tooling crates
/// that reuse [`VerifiedToolchain`] with repository-specific LLBC passes.
#[derive(Debug, Clone)]
pub struct CharonArgs<'a> {
    /// Working directory for `charon rustc`.
    pub cwd: &'a Path,
    /// Relative Rust entry file passed to `rustc`.
    pub entry_file: &'a Path,
    /// Destination `.llbc` output file.
    pub llbc_path: &'a Path,
    /// Crate name passed via `--crate-name`.
    pub crate_name: &'a str,
    /// Rust edition (`"2021"` or `"2024"`).
    pub edition: &'a str,
    /// Extra Charon flags placed before `--` (for example `--start-from`, `--opaque`, `--include`).
    pub charon_flags: &'a [&'a str],
    /// Extra `rustc` flags placed after `--` (for example `--cfg`, `-A`).
    pub rustc_flags: &'a [&'a str],
}

/// Runs the pinned `charon rustc` binary from `toolchain` with isolated environment.
///
/// # Errors
/// Returns [`CaptureError::CommandFailed`] if Charon exits non-zero or does not
/// create `args.llbc_path`.
pub fn run_charon_raw(
    toolchain: &VerifiedToolchain,
    args: &CharonArgs<'_>,
) -> Result<(), CaptureError> {
    let mut cmd = Command::new(toolchain.charon());
    cmd.current_dir(args.cwd);
    cmd.env_clear();
    let mut path_entries = vec![toolchain.rust_sysroot().join("bin")];
    if let Some(existing) = env::var_os("PATH") {
        path_entries.extend(env::split_paths(&existing));
    }
    if let Ok(joined) = env::join_paths(path_entries) {
        cmd.env("PATH", joined);
    }
    cmd.env("CHARON_TOOLCHAIN_IS_IN_PATH", "1");
    cmd.env("CHARON_DRIVER", toolchain.charon_driver());
    cmd.env("RUSTC", toolchain.rustc());
    cmd.env("RUSTUP_TOOLCHAIN", toolchain.rust_toolchain());
    #[cfg(target_os = "macos")]
    cmd.env("DYLD_FALLBACK_LIBRARY_PATH", toolchain.rust_lib_dir());
    #[cfg(all(unix, not(target_os = "macos")))]
    cmd.env("LD_LIBRARY_PATH", toolchain.rust_lib_dir());

    cmd.arg("rustc")
        .arg("--preset=aeneas")
        .arg("--error-on-warnings")
        .arg("--abort-on-error")
        .arg("--sysroot")
        .arg(toolchain.rust_sysroot())
        .args(args.charon_flags)
        .arg("--dest-file")
        .arg(args.llbc_path)
        .arg("--")
        .arg("--crate-name")
        .arg(args.crate_name)
        .arg("--crate-type=lib")
        .arg(format!("--edition={}", args.edition))
        .args(args.rustc_flags)
        .arg(args.entry_file);

    let captured = exec::run(&mut cmd, None, EXTRACT_TIMEOUT).map_err(|detail| {
        CaptureError::CommandFailed {
            tool: "charon",
            detail,
        }
    })?;
    if !captured.status.success() {
        return Err(CaptureError::CommandFailed {
            tool: "charon",
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    if !args.llbc_path.is_file() {
        return Err(CaptureError::CommandFailed {
            tool: "charon",
            detail: "charon exited successfully without producing an LLBC file".into(),
        });
    }
    Ok(())
}

/// Runs the pinned `aeneas` binary from `toolchain` with isolated environment.
///
/// # Errors
/// Returns [`CaptureError::CommandFailed`] if Aeneas exits non-zero.
pub fn run_aeneas_raw(
    toolchain: &VerifiedToolchain,
    llbc_path: &Path,
    out_dir: &Path,
    namespace: &str,
    subdir: &str,
    split_files: bool,
    all_computable: bool,
) -> Result<(), CaptureError> {
    let mut cmd = Command::new(toolchain.aeneas());
    cmd.env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    #[cfg(target_os = "macos")]
    cmd.env("DYLD_FALLBACK_LIBRARY_PATH", toolchain.aeneas_lib_dir());
    #[cfg(all(unix, not(target_os = "macos")))]
    cmd.env("LD_LIBRARY_PATH", toolchain.aeneas_lib_dir());

    cmd.arg("-backend")
        .arg("lean")
        .arg("-sequential")
        .arg("-warnings-as-errors")
        .arg("-abort-on-error")
        .arg("-checks")
        .arg("-no-progress-bar")
        .arg("-namespace")
        .arg(namespace)
        .arg("-subdir")
        .arg(subdir)
        .arg("-dest")
        .arg(out_dir);
    if split_files {
        cmd.arg("-split-files");
    }
    if all_computable {
        cmd.arg("-all-computable");
    }
    cmd.arg(llbc_path);

    let captured = exec::run(&mut cmd, None, EXTRACT_TIMEOUT).map_err(|detail| {
        CaptureError::CommandFailed {
            tool: "aeneas",
            detail,
        }
    })?;
    if !captured.status.success() {
        return Err(CaptureError::CommandFailed {
            tool: "aeneas",
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    Ok(())
}

fn run_charon(
    toolchain: &VerifiedToolchain,
    spec: &CaptureSpec,
    cwd: &Path,
    entry_file: &Path,
    llbc_path: &Path,
    profile_flags: &[&str],
) -> Result<(), CaptureError> {
    let mut cmd = Command::new(toolchain.charon());
    cmd.current_dir(cwd);
    cmd.env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    cmd.env("CHARON_DRIVER", toolchain.charon_driver());
    cmd.env("RUSTC", toolchain.rustc());
    cmd.env("RUSTUP_TOOLCHAIN", toolchain.rust_toolchain());
    #[cfg(target_os = "macos")]
    cmd.env("DYLD_FALLBACK_LIBRARY_PATH", toolchain.rust_lib_dir());
    #[cfg(all(unix, not(target_os = "macos")))]
    cmd.env("LD_LIBRARY_PATH", toolchain.rust_lib_dir());

    cmd.arg("rustc")
        .arg("--preset=aeneas")
        .arg("--error-on-warnings")
        .arg("--abort-on-error");
    if spec.remove_unused_clauses {
        cmd.arg("--remove-unused-clauses");
    }
    if spec.no_dedup_serialized_ast {
        cmd.arg("--no-dedup-serialized-ast");
    }
    cmd.arg("--sysroot")
        .arg(toolchain.rust_sysroot())
        .arg("--dest-file")
        .arg(llbc_path);
    for item in &spec.start_from {
        cmd.arg("--start-from").arg(item);
    }
    for item in &spec.opaque {
        cmd.arg("--opaque").arg(item);
    }
    for item in &spec.include {
        cmd.arg("--include").arg(item);
    }
    cmd.arg("--")
        .arg("--crate-name")
        .arg(&spec.crate_name)
        .arg("--crate-type=lib")
        .arg(format!("--edition={}", spec.edition));
    for feature in &spec.cfg_features {
        cmd.arg("--cfg").arg(format!("feature=\"{feature}\""));
    }
    for lint in &spec.allow_lints {
        cmd.arg("-A").arg(lint);
    }
    cmd.args(profile_flags);
    cmd.arg(entry_file);

    let captured = exec::run(&mut cmd, None, EXTRACT_TIMEOUT).map_err(|detail| {
        CaptureError::CommandFailed {
            tool: "charon",
            detail,
        }
    })?;
    if !captured.status.success() {
        return Err(CaptureError::CommandFailed {
            tool: "charon",
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    if !llbc_path.is_file() {
        return Err(CaptureError::CommandFailed {
            tool: "charon",
            detail: "charon exited successfully without producing an LLBC file".into(),
        });
    }
    Ok(())
}

fn run_aeneas(
    toolchain: &VerifiedToolchain,
    spec: &CaptureSpec,
    llbc_path: &Path,
    out_dir: &Path,
) -> Result<(), CaptureError> {
    let mut cmd = Command::new(toolchain.aeneas());
    cmd.env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    #[cfg(target_os = "macos")]
    cmd.env("DYLD_FALLBACK_LIBRARY_PATH", toolchain.aeneas_lib_dir());
    #[cfg(all(unix, not(target_os = "macos")))]
    cmd.env("LD_LIBRARY_PATH", toolchain.aeneas_lib_dir());

    cmd.arg("-backend")
        .arg("lean")
        .arg("-sequential")
        .arg("-warnings-as-errors")
        .arg("-abort-on-error")
        .arg("-checks")
        .arg("-no-progress-bar")
        .arg("-namespace")
        .arg(&spec.namespace)
        .arg("-subdir")
        .arg(&spec.subdir)
        .arg("-dest")
        .arg(out_dir);
    if spec.split_files {
        cmd.arg("-split-files");
    }
    if spec.all_computable {
        cmd.arg("-all-computable");
    }
    cmd.arg(llbc_path);

    let captured = exec::run(&mut cmd, None, EXTRACT_TIMEOUT).map_err(|detail| {
        CaptureError::CommandFailed {
            tool: "aeneas",
            detail,
        }
    })?;
    if !captured.status.success() {
        return Err(CaptureError::CommandFailed {
            tool: "aeneas",
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    Ok(())
}

fn collect_generated_lean(
    repo_root: &Path,
    out_dir: &Path,
    spec: &CaptureSpec,
) -> Result<BTreeMap<String, Vec<u8>>, CaptureError> {
    let subdir = out_dir.join(&spec.subdir);
    let scan_dir = if subdir.is_dir() { &subdir } else { out_dir };
    let mut produced = BTreeMap::new();
    for entry in fs::read_dir(scan_dir)
        .map_err(|e| CaptureError::io(format!("cannot read {}", scan_dir.display()), e))?
    {
        let entry = entry
            .map_err(|e| CaptureError::io(format!("cannot scan {}", scan_dir.display()), e))?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: "Aeneas generated a non-UTF-8 filename".into(),
            })?
            .to_owned();
        if name.contains("External") {
            return Err(CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: format!("Aeneas emitted unexpected external stub template `{name}`"),
            });
        }
        if name.ends_with(".lean") {
            let mut bytes = fs::read(&path)
                .map_err(|e| CaptureError::io(format!("cannot read {}", path.display()), e))?;
            if let Some(expected) = spec.omit_discriminants {
                bytes = omit_discriminants(&spec.name, &bytes, expected)?;
            }
            if let Some(type_name) = spec.expand_discriminant.as_deref() {
                bytes = expand_discriminant(&spec.name, &spec.namespace, type_name, &bytes)?;
            }
            if let Some(provider) = spec.shared_provider.as_ref() {
                bytes = dedup_shared_provider(
                    repo_root,
                    &spec.name,
                    &spec.namespace,
                    provider,
                    &bytes,
                )?;
            }
            if spec.strip_trailing_blanks {
                bytes = strip_trailing_blanks(&bytes);
            }
            produced.insert(name, bytes);
        }
    }

    if spec.split_files {
        if !produced.contains_key("Types.lean") || !produced.contains_key("Funs.lean") {
            return Err(CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: format!(
                    "expected Types.lean and Funs.lean, found {:?}",
                    produced.keys().collect::<Vec<_>>()
                ),
            });
        }
        Ok(produced)
    } else {
        let lean_file = spec.lean_file.as_deref().ok_or_else(|| {
            CaptureError::InvalidManifest(format!("capture `{}` missing lean_file", spec.name))
        })?;
        if produced.len() != 1 {
            return Err(CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: format!(
                    "expected exactly 1 single-file Lean output, found {:?}",
                    produced.keys().collect::<Vec<_>>()
                ),
            });
        }
        let (_, bytes) = produced.into_iter().next().expect("checked len == 1");
        let mut mapped = BTreeMap::new();
        mapped.insert(lean_file.to_owned(), bytes);
        Ok(mapped)
    }
}

fn verify_committed_match(
    dest_dir: &Path,
    capture: &str,
    generated: &BTreeMap<String, Vec<u8>>,
) -> Result<(), CaptureError> {
    for (filename, expected) in generated {
        let committed_path = dest_dir.join(filename);
        let actual = fs::read(&committed_path).map_err(|e| {
            CaptureError::io(
                format!("missing committed Lean file {}", committed_path.display()),
                e,
            )
        })?;
        if actual != *expected {
            return Err(CaptureError::CheckFailed {
                capture: capture.to_owned(),
                detail: format!(
                    "generated {} differs from committed {}",
                    filename,
                    committed_path.display()
                ),
            });
        }
    }
    Ok(())
}

/// RAII guard for an advisory lock on a `proofs/` directory.
///
/// Explicitly calls `unlock` on drop so concurrent `fork()` calls in other
/// threads cannot keep the advisory lock alive via a pre-`exec` duplicated fd.
#[derive(Debug)]
pub(crate) struct ProofsLock(File);

impl Drop for ProofsLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

pub(crate) fn lock_proofs_dir(
    proofs_dir: &Path,
    action: CaptureAction,
) -> Result<ProofsLock, CaptureError> {
    let handle = File::open(proofs_dir).map_err(|e| {
        CaptureError::io(
            format!("cannot open {} for locking", proofs_dir.display()),
            e,
        )
    })?;
    let locked = match action {
        CaptureAction::Write => handle.try_lock(),
        CaptureAction::Check => handle.try_lock_shared(),
    };
    match locked {
        Ok(()) => Ok(ProofsLock(handle)),
        Err(fs::TryLockError::WouldBlock) => Err(CaptureError::CheckFailed {
            capture: "proofs".into(),
            detail: format!("another merci capture holds {}", proofs_dir.display()),
        }),
        Err(fs::TryLockError::Error(e)) => Err(CaptureError::io(
            format!("cannot lock {}", proofs_dir.display()),
            e,
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reader_and_writer_never_overlap() {
        let scratch = ScratchDir::create("merci-reader", false).unwrap();
        let root = scratch.path();
        let reader = lock_proofs_dir(root, CaptureAction::Check).unwrap();
        let other = lock_proofs_dir(root, CaptureAction::Check).unwrap();
        assert!(lock_proofs_dir(root, CaptureAction::Write).is_err());
        drop((reader, other));
        let writer = lock_proofs_dir(root, CaptureAction::Write).unwrap();
        std::thread::scope(|scope| {
            scope
                .spawn(|| assert!(lock_proofs_dir(root, CaptureAction::Check).is_err()))
                .join()
                .unwrap();
        });
        drop(writer);
        assert!(lock_proofs_dir(root, CaptureAction::Check).is_ok());
    }

    #[test]
    fn sibling_leaves_share_their_outer_module() {
        let wrapper = leaf_wrapper(&["math::add".into(), "plain".into(), "math::sub".into()]);
        assert_eq!(
            wrapper,
            "#![no_std]\npub mod math {\n    pub mod add;\n    pub mod sub;\n}\npub(crate) mod plain;\n"
        );
    }
}
