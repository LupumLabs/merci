//! Host filesystem implementation of [`super::workspace::Files`].
//!
//! Every relative path is walked component by component from the root without
//! following symbolic links, and every read is bounded by the caller's byte
//! limit. Only [`HostFiles::open_packages`] resolves symbolic links on the way
//! to Lake's `.lake` directory once when opening it; no link below it is ever
//! followed.

use std::{
    borrow::Cow,
    collections::BTreeSet,
    env,
    ffi::OsString,
    fmt::Write as _,
    fs::{self, File},
    io::{self, Read as _},
    path::{Component, Path, PathBuf},
};

#[cfg(unix)]
use std::os::fd::{AsFd as _, OwnedFd};
#[cfg(unix)]
use std::sync::Arc;

use sha2::{Digest as _, Sha256};

use super::graph::Graph;
use super::header::Header;
use super::lake::fold;
use super::name::ModuleName;
use super::policy::{Policy, Report};
use super::quote::{DETAIL, quote};
use super::roots::{MemberId, ModuleSet, SourceRoots};
use super::trust::TrustKind;
use super::workspace::{
    Files, Kind, LoadError, MAX_FILES, MAX_INDEX_BYTES, MAX_INDEXED, MAX_SOURCE, MAX_TOTAL,
    Workspace,
};

/// Result of a host boundary audit together with the exact policy digest and
/// active `[trust]` categories evaluated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostAudit {
    /// Boundary and static trust report.
    pub report: Report,
    /// Lowercase SHA-256 hex digest of the exact policy bytes audited.
    pub policy_sha256: String,
    /// Forbidden `[trust]` categories active in the evaluated policy, in
    /// canonical order.
    pub trust_forbid: Vec<TrustKind>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut hex = String::with_capacity(digest.len() * 2);
    for byte in digest {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

/// Maximum bytes allowed for a boundary policy TOML file loaded from the host.
const MAX_POLICY_BYTES: u64 = 1 << 20;
/// Maximum bytes allowed for a `lean-toolchain` pin file.
const MAX_TOOLCHAIN_PIN_BYTES: u64 = 256;
/// Maximum violation witnesses retained by [`check_boundary`] and
/// [`check_roots_boundary`].
const MAX_HOST_VIOLATIONS: usize = 256;

/// Refuse ambient Lean/Lake/Git/Elan override environment variables before
/// reading a host Lean workspace.
///
/// # Errors
///
/// Returns an error naming the first forbidden environment variable found.
pub fn check_lean_env() -> Result<(), String> {
    for var in [
        "LEAN_PATH",
        "LAKE_OVERRIDE_LEAN",
        "LEAN_SYSROOT",
        "LEAN",
        "LAKE_HOME",
        "GIT_DIR",
        "GIT_WORK_TREE",
        "ELAN_TOOLCHAIN",
    ] {
        if env::var_os(var).is_some() {
            return Err(format!("refusing to run with {var} set in environment"));
        }
    }
    Ok(())
}

fn validate_toolchain_pin(spec: &str) -> Result<(), String> {
    if spec.is_empty() {
        return Err("lean-toolchain pin is empty".to_owned());
    }
    let valid_chars = spec
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'/' | b':' | b'+'));
    let slash_count = spec.bytes().filter(|&b| b == b'/').count();
    let colon_count = spec.bytes().filter(|&b| b == b':').count();
    let slash_after_colon = match (spec.find('/'), spec.find(':')) {
        (Some(s), Some(c)) => s > c,
        _ => false,
    };
    if spec.len() > 128
        || !valid_chars
        || spec.contains("..")
        || spec.starts_with(['.', '/', ':'])
        || spec.ends_with(['.', '/', ':'])
        || spec.contains("//")
        || spec.contains("::")
        || spec.contains("/:")
        || spec.contains(":/")
        || slash_count > 1
        || colon_count > 1
        || slash_after_colon
    {
        return Err("invalid lean-toolchain pin".to_owned());
    }
    Ok(())
}

/// Resolve the pinned Lean toolchain `src/lean` directory under `ELAN_HOME`
/// (or `$HOME/.elan`) from pre-read `lean-toolchain` pin text.
///
/// Validates the pin strictly and never echoes raw pin contents in error
/// diagnostics.
///
/// # Errors
///
/// Returns an error if `raw` is empty or malformed, if elan home cannot be
/// located, or if the expected `src/lean` directory is absent.
pub fn locate_toolchain_src_from_pin(raw: &str) -> Result<PathBuf, String> {
    let spec = raw.trim();
    validate_toolchain_pin(spec)?;
    let dir_name = spec.replace('/', "--").replace(':', "---");
    let mut comps = Path::new(&dir_name).components();
    if !matches!(
        (comps.next(), comps.next()),
        (Some(Component::Normal(_)), None)
    ) {
        return Err("invalid lean-toolchain pin".to_owned());
    }
    let elan_home = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .ok_or_else(|| "cannot locate elan home; pass --toolchain DIR".to_owned())?;
    let candidate = elan_home
        .join("toolchains")
        .join(&dir_name)
        .join("src")
        .join("lean");
    if candidate.is_dir() {
        Ok(candidate)
    } else {
        Err(
            "pinned Lean toolchain sources not found under elan toolchains; pass --toolchain DIR"
                .to_owned(),
        )
    }
}

/// Resolve the pinned Lean toolchain `src/lean` directory under `ELAN_HOME`
/// (or `$HOME/.elan`) from `<workspace>/lean-toolchain`.
///
/// Reads `lean-toolchain` through [`HostFiles`] (descriptor-relative
/// `O_NOFOLLOW | O_NONBLOCK` on Unix, bounded regular file only) and never
/// echoes invalid pin contents in diagnostics.
///
/// # Errors
///
/// Returns an error if `lean-toolchain` is missing, a symbolic link, a special
/// file, oversized, non-UTF-8, empty, malformed, if elan home cannot be
/// located, or if the expected `src/lean` directory is absent.
pub fn locate_toolchain_src(workspace: &Path) -> Result<PathBuf, String> {
    let files = HostFiles::open(workspace)
        .map_err(|err| format!("cannot open workspace for lean-toolchain: {err}"))?;
    locate_toolchain_src_in_files(&files)
}

fn locate_toolchain_src_in_files(files: &HostFiles) -> Result<PathBuf, String> {
    let bytes = files
        .read("lean-toolchain", MAX_TOOLCHAIN_PIN_BYTES)
        .map_err(|err| format!("cannot read lean-toolchain: {err}"))?;
    let raw =
        std::str::from_utf8(&bytes).map_err(|_| "lean-toolchain is not valid UTF-8".to_owned())?;
    locate_toolchain_src_from_pin(raw)
}

/// Load a Lean 4 Lake workspace on the host without running Lean and evaluate
/// its declarative direct-import boundary policy.
///
/// Defaults to `<workspace_dir>/boundary-policy.toml` when `policy_path` is
/// `None` and resolves the toolchain via [`locate_toolchain_src`] when
/// `toolchain_dir` is `None`.
///
/// # Errors
///
/// Returns an error if the environment fails [`check_lean_env`], a capture
/// writer holds the proof snapshot, the policy or toolchain cannot be read, or
/// workspace loading / graph construction fails.
pub fn check_boundary(
    workspace_dir: &Path,
    policy_path: Option<&Path>,
    toolchain_dir: Option<&Path>,
) -> Result<Report, String> {
    check_boundary_audited(workspace_dir, policy_path, toolchain_dir).map(|audit| audit.report)
}

/// Like [`check_boundary`], also returning the SHA-256 hex digest of the exact
/// policy bytes evaluated and the active `[trust]` categories.
///
/// When `[trust]` rules are active, workspace modules are loaded in a single
/// pass via [`Workspace::load_with_sources`] so header parsing, Aeneas
/// provenance, and static trust scanning operate on the exact same bytes.
///
/// # Errors
///
/// Returns the same errors as [`check_boundary`].
pub fn check_boundary_audited(
    workspace_dir: &Path,
    policy_path: Option<&Path>,
    toolchain_dir: Option<&Path>,
) -> Result<HostAudit, String> {
    check_lean_env()?;
    check_boundary_inner(workspace_dir, policy_path, toolchain_dir)
}

/// Evaluates a Lake workspace at `workspace_rel` below `repo_root`.
///
/// Pins the validated workspace directory descriptor across snapshot locking,
/// `lean-toolchain` reading, default policy reading, and module loading. When
/// `policy_override` is `Some((label, text))`, those pre-read policy bytes are
/// evaluated directly; otherwise `boundary-policy.toml` is read directly from
/// the pinned workspace descriptor.
///
/// # Errors
///
/// Returns an error if the environment fails [`check_lean_env`], any path
/// component of `workspace_rel` is a symbolic link or escapes `repo_root`, a
/// capture writer holds the workspace or proof root, the policy or toolchain
/// pin cannot be read, or workspace loading / graph construction fails.
pub fn check_boundary_in_repo(
    repo_root: &Path,
    workspace_rel: &str,
    policy_override: Option<(&str, &str)>,
    toolchain_dir: Option<&Path>,
) -> Result<HostAudit, String> {
    check_lean_env()?;
    let (files, pub_roots) = HostFiles::open_no_symlink_with_pub_roots(repo_root, workspace_rel)
        .map_err(|err| {
            format!(
                "cannot open lean_boundary workspace `{}`: {err}",
                quote(workspace_rel, DETAIL)
            )
        })?;
    check_boundary_in_files(
        &files,
        &pub_roots,
        repo_root,
        policy_override,
        toolchain_dir,
    )
}

fn check_boundary_inner(
    workspace_dir: &Path,
    policy_path: Option<&Path>,
    toolchain_dir: Option<&Path>,
) -> Result<HostAudit, String> {
    let _snapshot =
        read_snapshot(workspace_dir).map_err(|e| format!("{}: {e}", workspace_dir.display()))?;
    let policy_file = policy_path.map_or_else(
        || workspace_dir.join("boundary-policy.toml"),
        Path::to_path_buf,
    );
    let policy_text = read_bounded_policy(&policy_file)?;
    let policy_label = quote(&policy_file.to_string_lossy(), DETAIL);
    let files = HostFiles::open(workspace_dir).map_err(|err| err.to_string())?;
    check_boundary_locked(&files, &policy_label, &policy_text, toolchain_dir)
}

fn check_boundary_in_files(
    files: &HostFiles,
    pub_roots: &[HostFiles],
    ancestor_root: &Path,
    policy_override: Option<(&str, &str)>,
    toolchain_dir: Option<&Path>,
) -> Result<HostAudit, String> {
    let _snapshot = read_snapshot_for_files(files, pub_roots, ancestor_root)
        .map_err(|e| format!("cannot lock proof workspace: {e}"))?;
    let owned_policy;
    let (policy_label, policy_text) = if let Some((label, text)) = policy_override {
        (label, text)
    } else {
        let bytes = files
            .read("boundary-policy.toml", MAX_POLICY_BYTES)
            .map_err(|err| format!("cannot read boundary-policy.toml: {err}"))?;
        owned_policy = String::from_utf8(bytes)
            .map_err(|_| "boundary-policy.toml is not valid UTF-8".to_owned())?;
        ("boundary-policy.toml", owned_policy.as_str())
    };
    check_boundary_locked(files, policy_label, policy_text, toolchain_dir)
}

fn check_boundary_locked(
    files: &HostFiles,
    policy_label: &str,
    policy_text: &str,
    toolchain_dir: Option<&Path>,
) -> Result<HostAudit, String> {
    let policy_sha256 = sha256_hex(policy_text.as_bytes());
    let policy = Policy::parse(policy_text).map_err(|err| {
        format!(
            "invalid boundary policy `{}`: {}",
            quote(policy_label, DETAIL),
            quote(&err.to_string(), DETAIL)
        )
    })?;
    let trust_forbid: Vec<TrustKind> = policy.trust.forbidden.iter().copied().collect();

    let resolved_toolchain = match toolchain_dir {
        Some(dir) => dir.to_path_buf(),
        None => locate_toolchain_src_in_files(files)?,
    };

    let toolchain = HostFiles::open(&resolved_toolchain).map_err(|err| err.to_string())?;
    let report = if policy.trust.is_active() {
        let (workspace, texts) = Workspace::load_with_sources(
            files,
            |lake_dir| files.open_packages_relative(lake_dir),
            &toolchain,
            &policy.stand_ins,
        )
        .map_err(|err| err.to_string())?;
        let graph = Graph::of(&workspace).map_err(|err| err.to_string())?;
        let sources = workspace.modules().iter().map(|(name, source)| {
            let text = texts
                .get(name)
                .map(|s| Cow::Borrowed(s.as_str()))
                .ok_or_else(|| "workspace module text missing after single-pass load".to_owned());
            (name, source.path.as_str(), text)
        });
        policy.check_sources_bounded(&graph, sources, MAX_HOST_VIOLATIONS)
    } else {
        let workspace = Workspace::load(
            files,
            |lake_dir| files.open_packages_relative(lake_dir),
            &toolchain,
            &policy.stand_ins,
        )
        .map_err(|err| err.to_string())?;
        let graph = Graph::of(&workspace).map_err(|err| err.to_string())?;
        policy.check_bounded(&graph, MAX_HOST_VIOLATIONS)
    };
    Ok(HostAudit {
        report,
        policy_sha256,
        trust_forbid,
    })
}

/// Load Lake-less Lean 4 source roots on the host without running Lean and
/// evaluate a declarative direct-import boundary policy over their module
/// closure.
///
/// When `modules` is empty, every `.lean` module indexed across `roots` is
/// included (minus any `exclude` prefixes and their transitive dependents).
/// When `modules` is non-empty, only their import closure is checked (and
/// `exclude` must be empty); `modules` also serve as graph anchors.
///
/// # Errors
///
/// Returns an error if the environment fails [`check_lean_env`], a capture
/// writer holds any root or enclosing `proofs` directory, the roots or policy
/// cannot be read or validated, module indexing/closure fails, or the policy
/// uses Lake `[stand_ins]` or anchor-dependent rules without explicit modules.
pub fn check_roots_boundary(
    roots: &[PathBuf],
    modules: &[String],
    exclude: &[String],
    policy_path: &Path,
) -> Result<Report, String> {
    check_lean_env()?;
    check_roots_boundary_inner(roots, modules, exclude, policy_path)
}

fn check_roots_boundary_inner(
    roots: &[PathBuf],
    modules: &[String],
    exclude: &[String],
    policy_path: &Path,
) -> Result<Report, String> {
    if roots.is_empty() {
        return Err("at least one Lean source root is required".to_owned());
    }
    if !modules.is_empty() && !exclude.is_empty() {
        return Err("cannot combine explicit `--module` entries with `--exclude`".to_owned());
    }

    let (canonical_roots, labels) = canonicalize_roots(roots)?;
    // Bind snapshot locks directly to the canonical roots we will index while
    // also locking lexical `proofs` / `lean` ancestors, and refuse retargeting.
    let pairs: Vec<(&Path, &Path)> = roots
        .iter()
        .map(PathBuf::as_path)
        .zip(canonical_roots.iter().map(PathBuf::as_path))
        .collect();
    let _snapshot =
        read_snapshots_bound(&pairs).map_err(|err| format!("cannot lock proof roots: {err}"))?;

    let policy_text = read_bounded_policy(policy_path)?;
    let policy_label = quote(&policy_path.to_string_lossy(), DETAIL);
    let policy = Policy::parse(&policy_text).map_err(|err| {
        format!(
            "invalid boundary policy `{policy_label}`: {}",
            quote(&err.to_string(), DETAIL)
        )
    })?;
    if !policy.stand_ins.is_empty() {
        return Err(format!(
            "boundary policy `{policy_label}` declares Lake [stand_ins], which are not supported \
             by Lake-less source roots"
        ));
    }
    if modules.is_empty() && policy.uses_anchors() {
        return Err(format!(
            "boundary policy `{policy_label}` uses anchor-dependent rules (`from_anchors` / \
             `allow_anchors`), which require explicit `--module` entries"
        ));
    }

    let host_files: Vec<HostFiles> = canonical_roots
        .iter()
        .map(|dir| HostFiles::open(dir).map_err(|err| err.to_string()))
        .collect::<Result<_, _>>()?;
    let indexed_roots: Vec<(&str, &HostFiles)> =
        labels.iter().map(String::as_str).zip(&host_files).collect();
    let index = SourceRoots::index(&indexed_roots).map_err(|err| err.to_string())?;

    let (set, anchors) = if modules.is_empty() {
        let all: Vec<ModuleName> = index.modules().cloned().collect();
        if all.is_empty() {
            return Err("no Lean modules found under configured roots".to_owned());
        }
        let set = if exclude.is_empty() {
            index
                .close(&all, &BTreeSet::new())
                .map_err(|err| err.to_string())?
        } else {
            let exclude_names = parse_unique_modules(exclude, "--exclude")?;
            close_excluding(&index, &host_files, all, &exclude_names)?
        };
        (set, BTreeSet::new())
    } else {
        let entries = parse_unique_modules(modules, "--module")?;
        let set = index
            .close(&entries, &BTreeSet::new())
            .map_err(|err| err.to_string())?;
        let anchors: BTreeSet<ModuleName> = entries.into_iter().collect();
        (set, anchors)
    };
    if set.is_empty() {
        return Err("module closure is empty".to_owned());
    }
    let graph = Graph::of_module_set(&set, &anchors).map_err(|err| err.to_string())?;
    Ok(policy.check_module_set_bounded(&graph, &set, MAX_HOST_VIOLATIONS))
}

fn canonicalize_roots(roots: &[PathBuf]) -> Result<(Vec<PathBuf>, Vec<String>), String> {
    let mut canonical_roots = Vec::with_capacity(roots.len());
    let mut seen_roots = BTreeSet::new();
    let mut labels = Vec::with_capacity(roots.len());
    for root in roots {
        let root_label = quote(&root.to_string_lossy(), DETAIL);
        let canonical = fs::canonicalize(root)
            .map_err(|err| format!("cannot resolve root `{root_label}`: {err}"))?;
        if !canonical.is_dir() {
            return Err(format!("source root is not a directory: `{root_label}`"));
        }
        if !seen_roots.insert(canonical.clone()) {
            return Err(format!("duplicate source root `{root_label}`"));
        }
        canonical_roots.push(canonical);
        labels.push(root.to_string_lossy().into_owned());
    }
    Ok((canonical_roots, labels))
}

fn parse_unique_modules(raw: &[String], flag: &str) -> Result<Vec<ModuleName>, String> {
    let mut parsed = Vec::with_capacity(raw.len());
    let mut seen = BTreeSet::new();
    for entry in raw {
        let module = ModuleName::new(entry).map_err(|err| {
            format!(
                "{flag} contains invalid Lean module `{}`: {err}",
                quote(entry, DETAIL)
            )
        })?;
        if !seen.insert(module.clone()) {
            return Err(format!("duplicate {flag} entry {}", module.quoted()));
        }
        parsed.push(module);
    }
    Ok(parsed)
}

fn read_bounded_policy(policy_path: &Path) -> Result<String, String> {
    let display = quote(&policy_path.to_string_lossy(), DETAIL);
    let file_name = policy_path
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| format!("invalid boundary policy path `{display}`"))?;
    let parent = match policy_path.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    };
    let files = HostFiles::open(parent)
        .map_err(|err| format!("cannot open policy directory for `{display}`: {err}"))?;
    let bytes = files
        .read(file_name, MAX_POLICY_BYTES)
        .map_err(|err| format!("cannot read boundary policy `{display}`: {err}"))?;
    String::from_utf8(bytes).map_err(|_| format!("boundary policy `{display}` is not valid UTF-8"))
}

fn close_excluding(
    index: &SourceRoots<'_, HostFiles>,
    host_files: &[HostFiles],
    all: Vec<ModuleName>,
    exclude_names: &[ModuleName],
) -> Result<ModuleSet, String> {
    let pending = discover_excluded_pending(host_files, &all, exclude_names)?;
    let full = index.close(&all, &pending).map_err(|err| err.to_string())?;
    let mut seeds = Vec::new();
    for ex in exclude_names {
        let mut matched = false;
        for member in full.members() {
            let hits_member = member.name().is_within(ex);
            let hits_external = member.external().iter().any(|ext| ext.is_within(ex));
            let hits_deferred = member.deferred().iter().any(|def| def.is_within(ex));
            if hits_member || hits_external || hits_deferred {
                if let Some(id) = full.position(member.name()) {
                    seeds.push(id);
                }
                matched = true;
            }
        }
        if !matched {
            return Err(format!(
                "excluded module {} matched no indexed module or external import",
                ex.quoted()
            ));
        }
    }
    let excluded_ids: BTreeSet<MemberId> = full.dependents(&seeds).into_iter().collect();
    let remaining: Vec<ModuleName> = all
        .into_iter()
        .filter(|name| {
            full.position(name)
                .is_none_or(|id| !excluded_ids.contains(&id))
        })
        .collect();
    if remaining.is_empty() {
        return Err("all indexed Lean modules were excluded by `--exclude`".to_owned());
    }
    let set = index
        .close(&remaining, &BTreeSet::new())
        .map_err(|err| err.to_string())?;
    verify_exclusion_snapshot(&full, &excluded_ids, &remaining, exclude_names, &set)?;
    Ok(set)
}

fn discover_excluded_pending(
    host_files: &[HostFiles],
    all: &[ModuleName],
    exclude_names: &[ModuleName],
) -> Result<BTreeSet<ModuleName>, String> {
    let indexed: BTreeSet<&ModuleName> = all.iter().collect();
    let owned_roots: BTreeSet<String> = all.iter().map(|m| fold(m.root())).collect();
    let mut pending = BTreeSet::new();
    let mut lookups: usize = 0;
    let mut bytes_read: u64 = 0;
    let mut pending_bytes: u64 = 0;

    for module in all {
        let rel = format!("{}.lean", module.as_str().replace('.', "/"));
        for files in host_files {
            if lookups >= MAX_FILES {
                return Err(format!(
                    "exclusion discovery exceeded lookup budget ({MAX_FILES} lookups)"
                ));
            }
            lookups += 1;
            let remaining = MAX_TOTAL.saturating_sub(bytes_read);
            let read_limit = MAX_SOURCE.min(remaining);
            let bytes = match files.read(&rel, read_limit) {
                Ok(bytes) => bytes,
                Err(LoadError::TooLarge(_)) if read_limit < MAX_SOURCE => {
                    return Err(format!(
                        "exclusion discovery exceeded aggregate byte budget ({MAX_TOTAL} bytes)"
                    ));
                }
                Err(_) => continue,
            };
            bytes_read = bytes_read
                .checked_add(bytes.len() as u64)
                .ok_or_else(|| "exclusion discovery byte counter overflow".to_owned())?;
            if bytes_read > MAX_TOTAL {
                return Err(format!(
                    "exclusion discovery exceeded aggregate byte budget ({MAX_TOTAL} bytes)"
                ));
            }
            let Ok(text) = std::str::from_utf8(&bytes) else {
                continue;
            };
            let Ok(header) = Header::parse(text) else {
                continue;
            };
            for import in header.imports() {
                if !indexed.contains(import)
                    && owned_roots.contains(&fold(import.root()))
                    && exclude_names.iter().any(|ex| import.is_within(ex))
                    && !pending.contains(import)
                {
                    if pending.len() >= MAX_INDEXED {
                        return Err(format!(
                            "exclusion discovery exceeded pending entry budget ({MAX_INDEXED} entries)"
                        ));
                    }
                    let next_bytes = pending_bytes
                        .checked_add(import.as_str().len() as u64)
                        .ok_or_else(|| "exclusion discovery pending byte overflow".to_owned())?;
                    if next_bytes > MAX_INDEX_BYTES {
                        return Err(format!(
                            "exclusion discovery exceeded pending byte budget ({MAX_INDEX_BYTES} bytes)"
                        ));
                    }
                    pending_bytes = next_bytes;
                    let _ = pending.insert(import.clone());
                }
            }
            break;
        }
    }
    Ok(pending)
}

fn verify_exclusion_snapshot(
    full: &ModuleSet,
    excluded_ids: &BTreeSet<MemberId>,
    remaining: &[ModuleName],
    exclude_names: &[ModuleName],
    set: &ModuleSet,
) -> Result<(), String> {
    let expected: BTreeSet<&ModuleName> = remaining.iter().collect();
    if set.len() != expected.len() {
        return Err("source modules changed while computing exclusions".to_owned());
    }
    for member in set.members() {
        if !expected.contains(member.name()) {
            return Err(format!(
                "excluded or unexpected module {} appeared while computing exclusions",
                member.name().quoted()
            ));
        }
        let Some(full_id) = full.position(member.name()) else {
            return Err(format!(
                "module {} changed while computing exclusions",
                member.name().quoted()
            ));
        };
        if excluded_ids.contains(&full_id) {
            return Err(format!(
                "excluded module {} was reintroduced while computing exclusions",
                member.name().quoted()
            ));
        }
        let Some(prev) = full.member(full_id) else {
            return Err("internal exclusion snapshot mismatch".to_owned());
        };
        if prev.root() != member.root()
            || prev.path() != member.path()
            || prev.text() != member.text()
        {
            return Err(format!(
                "{} changed while computing exclusions",
                member.path()
            ));
        }
        if let Some(ext) = member
            .external()
            .iter()
            .find(|ext| exclude_names.iter().any(|ex| ext.is_within(ex)))
        {
            return Err(format!(
                "{} began importing excluded module {} while computing exclusions",
                member.path(),
                ext.quoted()
            ));
        }
    }
    Ok(())
}

/// Shared leases on the workspace and its enclosing proof publication roots.
#[must_use = "hold the snapshot until the graph has been constructed"]
pub struct ProofSnapshot {
    guards: Vec<File>,
}

impl Drop for ProofSnapshot {
    fn drop(&mut self) {
        // Explicit unlock releases the advisory lease deterministically even
        // if another thread briefly holds a pre-exec duplicated fd across fork.
        for guard in &self.guards {
            let _ = guard.unlock();
        }
    }
}

/// Keep generated modules stable through workspace loading and graph construction.
///
/// # Errors
/// Returns immediately if the proof root is inaccessible or a writer holds it.
pub fn read_snapshot(root: &Path) -> io::Result<ProofSnapshot> {
    read_snapshots(&[root.to_path_buf()])
}

/// Acquire shared advisory leases on `roots_in`, every enclosing `proofs`
/// publication directory, and the owning evidence workspace directory for any
/// shared `lean` tree (both lexically and canonically).
///
/// # Errors
/// Returns immediately if any directory is inaccessible or exclusively locked
/// by a concurrent capture or generated-module writer.
pub fn read_snapshots(roots_in: &[PathBuf]) -> io::Result<ProofSnapshot> {
    let mut canonical = Vec::with_capacity(roots_in.len());
    for root in roots_in {
        canonical.push(fs::canonicalize(root)?);
    }
    let pairs: Vec<(&Path, &Path)> = roots_in
        .iter()
        .map(PathBuf::as_path)
        .zip(canonical.iter().map(PathBuf::as_path))
        .collect();
    read_snapshots_bound(&pairs)
}

/// Acquire shared advisory leases bound to pre-resolved `(original, canonical)`
/// root pairs.
///
/// Locks each canonical root, every lexical or canonical enclosing `proofs`
/// directory, and the owning workspace of any `lean` tree, then verifies each
/// `original` root still resolves to its `canonical` target.
///
/// # Errors
/// Returns immediately if any directory is inaccessible, exclusively locked by
/// a concurrent writer, or retargeted between resolution and lock acquisition.
pub fn read_snapshots_bound(pairs: &[(&Path, &Path)]) -> io::Result<ProofSnapshot> {
    let mut roots = BTreeSet::new();
    for &(original, canonical) in pairs {
        let absolute = std::path::absolute(original)?;
        let _ = roots.insert(canonical.to_path_buf());
        // Inspect both lexical and canonical ancestors so symlinked `proofs/`
        // directories and shared `lean/` evidence roots lock the exact inodes
        // that `merci capture write` and `merci check --write-generated` lock.
        for dir in absolute.ancestors().chain(canonical.ancestors()) {
            if dir.file_name().is_some_and(|name| name == "proofs") {
                let _ = roots.insert(fs::canonicalize(dir)?);
            } else if dir.file_name().is_some_and(|name| name == "lean")
                && let Some(owner) = dir.parent()
                && !owner.as_os_str().is_empty()
            {
                let _ = roots.insert(fs::canonicalize(owner)?);
            }
        }
    }
    let mut guards = Vec::with_capacity(roots.len());
    for path in roots {
        let directory = File::open(path)?;
        directory.try_lock_shared().map_err(|err| match err {
            fs::TryLockError::WouldBlock => io::Error::new(
                io::ErrorKind::WouldBlock,
                "capture writer holds proof workspace",
            ),
            fs::TryLockError::Error(err) => err,
        })?;
        guards.push(directory);
    }
    // Verify no root symlink was retargeted between resolution and locking.
    for &(original, canonical) in pairs {
        if fs::canonicalize(original)? != canonical {
            return Err(io::Error::other(
                "source root target changed while acquiring snapshot lock",
            ));
        }
    }
    Ok(ProofSnapshot { guards })
}

fn read_snapshot_for_files(
    files: &HostFiles,
    pub_roots: &[HostFiles],
    ancestor_root: &Path,
) -> io::Result<ProofSnapshot> {
    let mut guards = Vec::with_capacity(pub_roots.len() + 1);
    for pub_root in pub_roots {
        guards.push(pub_root.lock_shared()?);
    }
    guards.push(files.lock_shared()?);
    let absolute_root = std::path::absolute(ancestor_root)?;
    let canonical_root = fs::canonicalize(ancestor_root)?;
    let mut extra = BTreeSet::new();
    for dir in absolute_root.ancestors().chain(canonical_root.ancestors()) {
        if dir.file_name().is_some_and(|name| name == "proofs") {
            let _ = extra.insert(fs::canonicalize(dir)?);
        } else if dir.file_name().is_some_and(|name| name == "lean")
            && let Some(owner) = dir.parent()
            && !owner.as_os_str().is_empty()
        {
            let _ = extra.insert(fs::canonicalize(owner)?);
        }
    }
    for path in extra {
        let directory = File::open(path)?;
        directory.try_lock_shared().map_err(|err| match err {
            fs::TryLockError::WouldBlock => io::Error::new(
                io::ErrorKind::WouldBlock,
                "capture writer holds proof workspace",
            ),
            fs::TryLockError::Error(err) => err,
        })?;
        guards.push(directory);
    }
    Ok(ProofSnapshot { guards })
}

/// A read-only view of one host directory tree.
///
/// Pinned to an open directory descriptor on Unix so subsequent listings and
/// reads never re-resolve the root path and never follow symbolic links or
/// block on FIFOs.
#[derive(Clone, Debug)]
pub struct HostFiles {
    #[cfg(unix)]
    root_fd: Arc<OwnedFd>,
    root: PathBuf,
}

impl HostFiles {
    /// Opens `root` as a directory, verifying that it exists and is a directory.
    ///
    /// # Errors
    ///
    /// [`LoadError::Io`] when `root` cannot be inspected, or
    /// [`LoadError::NotRegular`] when it is not a directory.
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, LoadError> {
        let root = root.into();
        #[cfg(unix)]
        {
            use nix::errno::Errno;
            use nix::fcntl::{OFlag, open};
            use nix::sys::stat::Mode;

            let fd = open(
                &root,
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
                Mode::empty(),
            )
            .map_err(|err| match err {
                Errno::ENOTDIR => LoadError::NotRegular(root.clone()),
                other => LoadError::Io(root.clone(), io::Error::from(other)),
            })?;
            Ok(Self {
                root_fd: Arc::new(fd),
                root,
            })
        }
        #[cfg(not(unix))]
        {
            let meta = fs::metadata(&root).map_err(|err| LoadError::Io(root.clone(), err))?;
            if !meta.is_dir() {
                return Err(LoadError::NotRegular(root));
            }
            Ok(Self { root })
        }
    }

    /// Opens a relative directory `rel` below `base` without following any
    /// symbolic link component, pinning the validated directory descriptor.
    ///
    /// `rel` may be `"."` (opening `base` itself) or a slash-separated sequence
    /// of normal path components.
    ///
    /// # Errors
    ///
    /// [`LoadError::Symlink`] when any component is a symbolic link,
    /// [`LoadError::NotRegular`] when a component is not a directory, or
    /// [`LoadError::Io`] on invalid paths or I/O failure.
    pub fn open_no_symlink(base: &Path, rel: &str) -> Result<Self, LoadError> {
        Self::open_no_symlink_with_pub_roots(base, rel).map(|(files, _)| files)
    }

    fn parse_no_symlink_segments(rel: &str) -> Result<Vec<&str>, LoadError> {
        let mut normals = Vec::new();
        for component in Path::new(rel).components() {
            match component {
                Component::CurDir => {}
                Component::Normal(part) => {
                    let seg = part.to_str().ok_or_else(|| {
                        LoadError::Io(
                            PathBuf::from(rel),
                            io::Error::new(io::ErrorKind::InvalidInput, "non-UTF-8 path component"),
                        )
                    })?;
                    if seg.contains('\\') || seg.contains('\0') {
                        return Err(LoadError::Io(
                            PathBuf::from(rel),
                            io::Error::new(io::ErrorKind::InvalidInput, "invalid relative path"),
                        ));
                    }
                    normals.push(seg);
                }
                _ => {
                    return Err(LoadError::Io(
                        PathBuf::from(rel),
                        io::Error::new(io::ErrorKind::InvalidInput, "invalid relative path"),
                    ));
                }
            }
        }
        Ok(normals)
    }

    /// Walks `rel` below `base` without following symlinks and also retains
    /// pinned [`HostFiles`] handles for every intermediate `proofs` directory
    /// and every owner directory of a `lean` component along the path so
    /// snapshot locking binds the exact traversed publication roots.
    fn open_no_symlink_with_pub_roots(
        base: &Path,
        rel: &str,
    ) -> Result<(Self, Vec<Self>), LoadError> {
        let normals = Self::parse_no_symlink_segments(rel)?;
        let base_files = Self::open(base)?;
        if normals.is_empty() {
            return Ok((base_files, Vec::new()));
        }
        #[cfg(unix)]
        {
            base_files.walk_no_symlink_pub_roots_unix(rel, &normals)
        }
        #[cfg(not(unix))]
        {
            Self::walk_no_symlink_pub_roots_fallback(base, rel, &normals)
        }
    }

    #[cfg(unix)]
    fn walk_no_symlink_pub_roots_unix(
        self,
        rel: &str,
        normals: &[&str],
    ) -> Result<(Self, Vec<Self>), LoadError> {
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag, openat};
        use nix::sys::stat::{Mode, SFlag, fstatat};

        let mut cur_fd = openat(
            self.root_fd.as_fd(),
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|err| LoadError::Io(PathBuf::from(rel), io::Error::from(err)))?;
        let mut label = self.root;
        let mut seen = PathBuf::new();
        let mut pub_roots = Vec::new();
        for (idx, seg) in normals.iter().enumerate() {
            if *seg == "lean" {
                let owner_fd = cur_fd
                    .try_clone()
                    .map_err(|err| LoadError::Io(seen.clone(), err))?;
                pub_roots.push(Self {
                    root_fd: Arc::new(owner_fd),
                    root: label.clone(),
                });
            }
            seen.push(seg);
            cur_fd = match openat(
                cur_fd.as_fd(),
                *seg,
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                Mode::empty(),
            ) {
                Ok(fd) => fd,
                Err(Errno::ELOOP | Errno::EMLINK) => return Err(LoadError::Symlink(seen)),
                Err(Errno::ENOTDIR) => {
                    let is_link = fstatat(cur_fd.as_fd(), *seg, AtFlags::AT_SYMLINK_NOFOLLOW)
                        .is_ok_and(|st| {
                            SFlag::from_bits_truncate(st.st_mode) & SFlag::S_IFMT == SFlag::S_IFLNK
                        });
                    if is_link {
                        return Err(LoadError::Symlink(seen));
                    }
                    if idx + 1 == normals.len() {
                        return Err(LoadError::NotRegular(seen));
                    }
                    return Err(LoadError::Io(
                        seen,
                        io::Error::new(io::ErrorKind::NotADirectory, "not a directory"),
                    ));
                }
                Err(other) => return Err(LoadError::Io(seen, io::Error::from(other))),
            };
            label.push(seg);
            if *seg == "proofs" && idx + 1 < normals.len() {
                let proofs_fd = cur_fd
                    .try_clone()
                    .map_err(|err| LoadError::Io(seen.clone(), err))?;
                pub_roots.push(Self {
                    root_fd: Arc::new(proofs_fd),
                    root: label.clone(),
                });
            }
        }
        Ok((
            Self {
                root_fd: Arc::new(cur_fd),
                root: label,
            },
            pub_roots,
        ))
    }

    #[cfg(not(unix))]
    fn walk_no_symlink_pub_roots_fallback(
        base: &Path,
        rel: &str,
        normals: &[&str],
    ) -> Result<(Self, Vec<Self>), LoadError> {
        let canonical_base =
            fs::canonicalize(base).map_err(|err| LoadError::Io(base.to_path_buf(), err))?;
        let mut cur = canonical_base.clone();
        let mut seen = PathBuf::new();
        let mut pub_roots = Vec::new();
        for (idx, seg) in normals.iter().enumerate() {
            if *seg == "lean" {
                pub_roots.push(Self { root: cur.clone() });
            }
            cur.push(seg);
            seen.push(seg);
            let meta =
                fs::symlink_metadata(&cur).map_err(|err| LoadError::Io(seen.clone(), err))?;
            if meta.file_type().is_symlink() {
                return Err(LoadError::Symlink(seen));
            }
            if !meta.is_dir() {
                return Err(LoadError::NotRegular(seen));
            }
            if *seg == "proofs" && idx + 1 < normals.len() {
                pub_roots.push(Self { root: cur.clone() });
            }
        }
        let canonical =
            fs::canonicalize(&cur).map_err(|err| LoadError::Io(PathBuf::from(rel), err))?;
        if !canonical.starts_with(&canonical_base) {
            return Err(LoadError::Symlink(PathBuf::from(rel)));
        }
        Ok((Self { root: canonical }, pub_roots))
    }

    /// Opens Lake's directory at `lake_dir` below `workspace_root`, resolving
    /// links once on the way to that directory so a symlinked `.lake` volume
    /// works while still refusing every symlink below it.
    ///
    /// # Errors
    ///
    /// [`LoadError::Io`] when `lake_dir` is invalid or cannot be canonicalized,
    /// or [`LoadError::NotRegular`] when the target is not a directory.
    pub fn open_packages(workspace_root: &Path, lake_dir: &str) -> Result<Self, LoadError> {
        let base = Self::open(workspace_root)?;
        base.open_packages_relative(lake_dir)
    }

    /// Opens Lake's directory at `lake_dir` relative to this pinned directory
    /// handle, resolving links once on the way to `lake_dir` itself while
    /// refusing every symlink below it.
    ///
    /// # Errors
    ///
    /// [`LoadError::Io`] when `lake_dir` is invalid or cannot be opened, or
    /// [`LoadError::NotRegular`] when the target is not a directory.
    pub fn open_packages_relative(&self, lake_dir: &str) -> Result<Self, LoadError> {
        let segments = split_relative(lake_dir)?;
        #[cfg(unix)]
        {
            use nix::errno::Errno;
            use nix::fcntl::{OFlag, openat};
            use nix::sys::stat::Mode;

            let mut cur_fd = openat(
                self.root_fd.as_fd(),
                ".",
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
                Mode::empty(),
            )
            .map_err(|err| LoadError::Io(PathBuf::from(lake_dir), io::Error::from(err)))?;
            let mut label = self.root.clone();
            for seg in segments {
                cur_fd = openat(
                    cur_fd.as_fd(),
                    seg,
                    OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
                    Mode::empty(),
                )
                .map_err(|err| match err {
                    Errno::ENOTDIR => LoadError::NotRegular(PathBuf::from(lake_dir)),
                    other => LoadError::Io(PathBuf::from(lake_dir), io::Error::from(other)),
                })?;
                label.push(seg);
            }
            Ok(Self {
                root_fd: Arc::new(cur_fd),
                root: label,
            })
        }
        #[cfg(not(unix))]
        {
            let mut target = self.root.clone();
            for seg in segments {
                target.push(seg);
            }
            let resolved = fs::canonicalize(&target)
                .map_err(|err| LoadError::Io(PathBuf::from(lake_dir), err))?;
            let meta = fs::metadata(&resolved)
                .map_err(|err| LoadError::Io(PathBuf::from(lake_dir), err))?;
            if !meta.is_dir() {
                return Err(LoadError::NotRegular(PathBuf::from(lake_dir)));
            }
            Ok(Self { root: resolved })
        }
    }

    fn lock_shared(&self) -> io::Result<File> {
        #[cfg(unix)]
        let directory = File::from(self.root_fd.try_clone()?);
        #[cfg(not(unix))]
        let directory = File::open(&self.root)?;
        directory.try_lock_shared().map_err(|err| match err {
            fs::TryLockError::WouldBlock => io::Error::new(
                io::ErrorKind::WouldBlock,
                "capture writer holds proof workspace",
            ),
            fs::TryLockError::Error(err) => err,
        })?;
        Ok(directory)
    }

    #[cfg(unix)]
    fn open_subdir_fd(
        &self,
        rel_label: &str,
        segs: &[&str],
        final_not_regular: bool,
    ) -> Result<OwnedFd, LoadError> {
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag, openat};
        use nix::sys::stat::{Mode, SFlag, fstatat};

        let mut cur_fd = openat(
            self.root_fd.as_fd(),
            ".",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|err| LoadError::Io(PathBuf::from(rel_label), io::Error::from(err)))?;
        let mut seen = PathBuf::new();
        for (idx, seg) in segs.iter().enumerate() {
            seen.push(seg);
            cur_fd = match openat(
                cur_fd.as_fd(),
                *seg,
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                Mode::empty(),
            ) {
                Ok(fd) => fd,
                Err(Errno::ELOOP | Errno::EMLINK) => return Err(LoadError::Symlink(seen)),
                Err(Errno::ENOTDIR) => {
                    let is_link = fstatat(cur_fd.as_fd(), *seg, AtFlags::AT_SYMLINK_NOFOLLOW)
                        .is_ok_and(|st| {
                            SFlag::from_bits_truncate(st.st_mode) & SFlag::S_IFMT == SFlag::S_IFLNK
                        });
                    if is_link {
                        return Err(LoadError::Symlink(seen));
                    }
                    if final_not_regular && idx + 1 == segs.len() {
                        return Err(LoadError::NotRegular(seen));
                    }
                    return Err(LoadError::Io(
                        seen,
                        io::Error::new(io::ErrorKind::NotADirectory, "not a directory"),
                    ));
                }
                Err(other) => return Err(LoadError::Io(seen, io::Error::from(other))),
            };
        }
        Ok(cur_fd)
    }

    #[cfg(not(unix))]
    /// Walks `path` component by component below `self.root`, refusing any
    /// symlink along the way. Returns the resolved host path and the metadata
    /// of the final entry (`symlink_metadata`, never following a link).
    fn walk(&self, path: &str) -> Result<(PathBuf, fs::Metadata), LoadError> {
        let segments = split_relative(path)?;
        let mut host = self.root.clone();
        let mut rel = PathBuf::new();
        for (idx, seg) in segments.iter().enumerate() {
            host.push(seg);
            rel.push(seg);
            let meta =
                fs::symlink_metadata(&host).map_err(|err| LoadError::Io(rel.clone(), err))?;
            if meta.file_type().is_symlink() {
                return Err(LoadError::Symlink(rel));
            }
            if idx + 1 == segments.len() {
                return Ok((host, meta));
            }
            if !meta.is_dir() {
                return Err(LoadError::Io(
                    rel,
                    io::Error::new(io::ErrorKind::NotADirectory, "not a directory"),
                ));
            }
        }
        let meta = fs::metadata(&host).map_err(|err| LoadError::Io(rel, err))?;
        Ok((host, meta))
    }
}

fn split_relative(path: &str) -> Result<Vec<&str>, LoadError> {
    if path.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." || seg.contains('\\') || seg.contains('\0') {
            return Err(LoadError::Io(
                PathBuf::from(path),
                io::Error::new(io::ErrorKind::InvalidInput, "invalid relative path"),
            ));
        }
        let mut comps = Path::new(seg).components();
        match (comps.next(), comps.next()) {
            (Some(Component::Normal(_)), None) => out.push(seg),
            _ => {
                return Err(LoadError::Io(
                    PathBuf::from(path),
                    io::Error::new(io::ErrorKind::InvalidInput, "invalid path component"),
                ));
            }
        }
    }
    Ok(out)
}

#[cfg(not(unix))]
fn kind_of(file_type: fs::FileType) -> Kind {
    if file_type.is_symlink() {
        Kind::Link
    } else if file_type.is_dir() {
        Kind::Directory
    } else if file_type.is_file() {
        Kind::File
    } else {
        Kind::Special
    }
}

impl Files for HostFiles {
    fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
        #[cfg(unix)]
        {
            use std::ffi::OsStr;
            use std::os::unix::ffi::OsStrExt as _;

            use nix::dir::{Dir, Type as DirType};
            use nix::fcntl::AtFlags;
            use nix::sys::stat::{SFlag, fstatat};

            let segs = split_relative(path)?;
            let dir_fd = self.open_subdir_fd(path, &segs, true)?;
            let stat_fd = dir_fd
                .try_clone()
                .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            let mut dir = Dir::from_fd(dir_fd)
                .map_err(|err| LoadError::Io(PathBuf::from(path), io::Error::from(err)))?;
            let mut out = Vec::new();
            for entry in dir.iter() {
                let entry = entry
                    .map_err(|err| LoadError::Io(PathBuf::from(path), io::Error::from(err)))?;
                let bytes = entry.file_name().to_bytes();
                if bytes == b"." || bytes == b".." {
                    continue;
                }
                if out.len() >= limit {
                    return Err(LoadError::TooLarge(PathBuf::from(path)));
                }
                let kind = match entry.file_type() {
                    Some(DirType::Symlink) => Kind::Link,
                    Some(DirType::Directory) => Kind::Directory,
                    Some(DirType::File) => Kind::File,
                    Some(_) => Kind::Special,
                    None => {
                        let st = fstatat(
                            stat_fd.as_fd(),
                            entry.file_name(),
                            AtFlags::AT_SYMLINK_NOFOLLOW,
                        )
                        .map_err(|err| LoadError::Io(PathBuf::from(path), io::Error::from(err)))?;
                        match SFlag::from_bits_truncate(st.st_mode) & SFlag::S_IFMT {
                            SFlag::S_IFLNK => Kind::Link,
                            SFlag::S_IFDIR => Kind::Directory,
                            SFlag::S_IFREG => Kind::File,
                            _ => Kind::Special,
                        }
                    }
                };
                out.push((OsStr::from_bytes(bytes).to_os_string(), kind));
            }
            Ok(out)
        }
        #[cfg(not(unix))]
        {
            let (host, meta) = self.walk(path)?;
            if !meta.is_dir() {
                return Err(LoadError::NotRegular(PathBuf::from(path)));
            }
            let entries =
                fs::read_dir(&host).map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            let mut out = Vec::new();
            for entry in entries {
                let entry = entry.map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
                if out.len() >= limit {
                    return Err(LoadError::TooLarge(PathBuf::from(path)));
                }
                let file_type = entry
                    .file_type()
                    .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
                out.push((entry.file_name(), kind_of(file_type)));
            }
            Ok(out)
        }
    }

    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
        #[cfg(unix)]
        {
            use nix::errno::Errno;
            use nix::fcntl::{OFlag, openat};
            use nix::sys::stat::Mode;

            let segs = split_relative(path)?;
            let Some((leaf, parents)) = segs.split_last() else {
                return Err(LoadError::NotRegular(PathBuf::from(path)));
            };
            let owned_parent;
            let parent_fd = if parents.is_empty() {
                self.root_fd.as_fd()
            } else {
                owned_parent = self.open_subdir_fd(path, parents, false)?;
                owned_parent.as_fd()
            };
            let fd = openat(
                parent_fd,
                *leaf,
                OFlag::O_RDONLY | OFlag::O_NONBLOCK | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                Mode::empty(),
            )
            .map_err(|err| match err {
                Errno::ELOOP | Errno::EMLINK => LoadError::Symlink(PathBuf::from(path)),
                other => LoadError::Io(PathBuf::from(path), io::Error::from(other)),
            })?;
            let file = File::from(fd);
            let opened = file
                .metadata()
                .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            if !opened.is_file() {
                return Err(LoadError::NotRegular(PathBuf::from(path)));
            }
            if opened.len() > limit {
                return Err(LoadError::TooLarge(PathBuf::from(path)));
            }
            let mut buf = Vec::new();
            let read = file
                .take(limit.saturating_add(1))
                .read_to_end(&mut buf)
                .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            if (read as u64) > limit {
                return Err(LoadError::TooLarge(PathBuf::from(path)));
            }
            Ok(buf)
        }
        #[cfg(not(unix))]
        {
            let (host, meta) = self.walk(path)?;
            if !meta.is_file() {
                return Err(LoadError::NotRegular(PathBuf::from(path)));
            }
            if meta.len() > limit {
                return Err(LoadError::TooLarge(PathBuf::from(path)));
            }
            let file = File::open(&host).map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            let opened = file
                .metadata()
                .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            if !opened.is_file() {
                return Err(LoadError::NotRegular(PathBuf::from(path)));
            }
            if opened.len() > limit {
                return Err(LoadError::TooLarge(PathBuf::from(path)));
            }
            let mut buf = Vec::new();
            let read = file
                .take(limit.saturating_add(1))
                .read_to_end(&mut buf)
                .map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
            if (read as u64) > limit {
                return Err(LoadError::TooLarge(PathBuf::from(path)));
            }
            Ok(buf)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!(
            "mercies-host-{tag}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        ));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn check_roots_boundary_enforces_lanes_excludes_anchors_and_stand_ins() {
        let dir = temp_dir("roots");
        let lean = dir.join("lean");
        let formal = dir.join("tests/formal");
        fs::create_dir_all(lean.join("Core")).unwrap();
        fs::create_dir_all(&formal).unwrap();
        fs::write(lean.join("Core/Base.lean"), "").unwrap();
        fs::write(formal.join("Exp.lean"), "import Core.Base\n").unwrap();
        fs::write(formal.join("Skipped.lean"), "import Aeneas\n").unwrap();

        let policy = dir.join("policy.toml");
        fs::write(
            &policy,
            r#"
[[class]]
name = "core"
origin = "workspace"
prefixes = ["Core"]
[[lane]]
name = "exp"
origin = "workspace"
modules = ["Exp"]
allows = ["core"]
"#,
        )
        .unwrap();

        let report = check_roots_boundary_inner(
            &[lean.clone(), formal.clone()],
            &[],
            &["Aeneas".to_owned()],
            &policy,
        )
        .unwrap();
        assert!(report.is_ok(), "{:?}", report.violations);
        assert_eq!(report.nodes, 2);

        // Introducing a forbidden import fails with a lane violation.
        fs::write(formal.join("Extra.lean"), "").unwrap();
        fs::write(formal.join("Exp.lean"), "import Core.Base\nimport Extra\n").unwrap();
        let bad = check_roots_boundary_inner(
            &[lean.clone(), formal.clone()],
            &[],
            &["Aeneas".to_owned()],
            &policy,
        )
        .unwrap();
        assert!(!bad.is_ok());
        assert_eq!(bad.total_violations, 1);

        // Anchor-dependent policies require explicit `--module` entries.
        let anchor_policy = dir.join("anchor.toml");
        fs::write(
            &anchor_policy,
            "[[no_path]]\nname = \"a\"\nfrom_anchors = true\n[no_path.to]\nmodules = [\"Extra\"]\n",
        )
        .unwrap();
        let err = check_roots_boundary_inner(
            &[lean.clone(), formal.clone()],
            &[],
            &["Aeneas".to_owned()],
            &anchor_policy,
        )
        .unwrap_err();
        assert!(err.contains("anchor-dependent"), "{err}");

        let explicit =
            check_roots_boundary_inner(&[lean, formal], &["Exp".to_owned()], &[], &anchor_policy)
                .unwrap();
        assert!(!explicit.is_ok());
        assert_eq!(explicit.total_violations, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn check_roots_boundary_refuses_symlinked_policy_and_write_locked_proofs_or_workspace() {
        let dir = temp_dir("sec");
        let published = dir.join("published");
        let published_lean = published.join("nested");
        let repo = dir.join("repo");
        fs::create_dir_all(&published_lean).unwrap();
        fs::create_dir_all(&repo).unwrap();
        fs::write(published_lean.join("A.lean"), "").unwrap();
        // Symlinked `repo/proofs -> published` with nested root `repo/proofs/nested`.
        let proofs_link = repo.join("proofs");
        std::os::unix::fs::symlink(&published, &proofs_link).unwrap();
        let nested_via_link = proofs_link.join("nested");

        let real_policy = dir.join("real.toml");
        fs::write(&real_policy, "").unwrap();
        let link_policy = dir.join("link.toml");
        std::os::unix::fs::symlink(&real_policy, &link_policy).unwrap();

        let err = check_roots_boundary_inner(
            std::slice::from_ref(&nested_via_link),
            &[],
            &[],
            &link_policy,
        )
        .unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");

        // Exclusive lock on the symlinked `proofs` target blocks the nested reader.
        let pub_lock = File::open(&published).unwrap();
        pub_lock.try_lock().unwrap();
        let err = check_roots_boundary_inner(
            std::slice::from_ref(&nested_via_link),
            &[],
            &[],
            &real_policy,
        )
        .unwrap_err();
        assert!(err.contains("capture writer"), "{err}");
        pub_lock.unlock().unwrap();
        drop(pub_lock);

        // Exclusive lock on the owning evidence workspace (parent of `lean/`) blocks reading `lean/`.
        let workspace = dir.join("evidence");
        let shared_lean = workspace.join("lean");
        fs::create_dir_all(&shared_lean).unwrap();
        fs::write(shared_lean.join("A.lean"), "").unwrap();
        let ws_lock = File::open(&workspace).unwrap();
        ws_lock.try_lock().unwrap();
        let err =
            check_roots_boundary_inner(std::slice::from_ref(&shared_lean), &[], &[], &real_policy)
                .unwrap_err();
        assert!(err.contains("capture writer"), "{err}");
        ws_lock.unlock().unwrap();
        drop(ws_lock);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn read_snapshots_bound_locks_resolved_target_and_refuses_retargeting() {
        let dir = temp_dir("retarget");
        let a_proofs = dir.join("a/proofs");
        let a_sub = a_proofs.join("sub");
        let b_sub = dir.join("b/proofs/sub");
        fs::create_dir_all(&a_sub).unwrap();
        fs::create_dir_all(&b_sub).unwrap();

        let link = dir.join("link");
        std::os::unix::fs::symlink(&a_sub, &link).unwrap();
        let canonical_a = fs::canonicalize(&link).unwrap();

        // Retarget `link` from A to B after resolution: `read_snapshots_bound`
        // still locks A's proofs directory (detecting a writer on A) AND
        // refuses the changed resolution even when unlocked.
        fs::remove_file(&link).unwrap();
        std::os::unix::fs::symlink(&b_sub, &link).unwrap();

        let lock_a = File::open(&a_proofs).unwrap();
        lock_a.try_lock().unwrap();
        let err = read_snapshots_bound(&[(&link, &canonical_a)])
            .err()
            .expect("writer on A must block");
        assert!(err.to_string().contains("capture writer"), "{err}");
        lock_a.unlock().unwrap();
        drop(lock_a);

        let err = read_snapshots_bound(&[(&link, &canonical_a)])
            .err()
            .expect("retargeted symlink must be refused");
        assert!(
            err.to_string()
                .contains("changed while acquiring snapshot lock"),
            "{err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn check_boundary_and_roots_enforce_trust_policy() {
        let dir = temp_dir("trust-host");
        let ws = dir.join("ws");
        let tc = dir.join("toolchain");
        fs::create_dir_all(ws.join("Demo")).unwrap();
        fs::create_dir_all(tc.join("lake")).unwrap();

        fs::write(tc.join("Init.lean"), "prelude\n").unwrap();
        fs::write(tc.join("Lean.lean"), "import Init\n").unwrap();
        fs::write(tc.join("lake/Lake.lean"), "import Init\n").unwrap();

        fs::write(
            ws.join("lakefile.toml"),
            "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n",
        )
        .unwrap();
        fs::write(
            ws.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}"#,
        )
        .unwrap();
        let policy = ws.join("boundary-policy.toml");
        fs::write(
            &policy,
            r#"
[trust]
forbid_sorry = true
forbid_axiom = true

[[trust.allow]]
kind = "axiom"
origin = "workspace"
generated = true
"#,
        )
        .unwrap();

        // Clean workspace passes both Lake and Lake-less checks.
        let gen_header = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [merci]\n";
        fs::write(
            ws.join("Demo/Kernel.lean"),
            format!("{gen_header}axiom ext : Nat\n"),
        )
        .unwrap();
        fs::write(ws.join("Demo/Proof.lean"), "theorem ok : True := trivial\n").unwrap();

        let lake_ok = check_boundary_inner(&ws, Some(&policy), Some(&tc)).unwrap();
        assert!(lake_ok.report.is_ok(), "{:?}", lake_ok.report.violations);
        assert_eq!(lake_ok.report.trust_checked, 2);
        assert_eq!(
            lake_ok.policy_sha256,
            sha256_hex(&fs::read(&policy).unwrap())
        );
        assert_eq!(
            lake_ok.trust_forbid,
            vec![TrustKind::Sorry, TrustKind::Axiom]
        );

        let roots_ok =
            check_roots_boundary_inner(std::slice::from_ref(&ws), &[], &[], &policy).unwrap();
        assert!(roots_ok.is_ok(), "{:?}", roots_ok.violations);
        assert_eq!(roots_ok.trust_checked, 2);

        // Introducing `sorry` fails both Lake and Lake-less checks.
        fs::write(
            ws.join("Demo/Proof.lean"),
            "theorem bad : True := by sorry\n",
        )
        .unwrap();

        let lake_bad = check_boundary_inner(&ws, Some(&policy), Some(&tc)).unwrap();
        assert_eq!(lake_bad.report.trust_checked, 2);
        assert_eq!(lake_bad.report.total_violations, 1);
        assert!(
            lake_bad.report.violations[0]
                .to_string()
                .contains("trust sorry")
        );

        let roots_bad =
            check_roots_boundary_inner(std::slice::from_ref(&ws), &[], &[], &policy).unwrap();
        assert_eq!(roots_bad.trust_checked, 2);
        assert_eq!(roots_bad.total_violations, 1);
        assert!(roots_bad.violations[0].to_string().contains("trust sorry"));

        // Witness allocation is bounded even when a single file holds more than
        // MAX_HOST_VIOLATIONS forbidden tokens, while total_violations stays exact.
        let many = "theorem t : True := by sorry\n".repeat(MAX_HOST_VIOLATIONS + 25);
        fs::write(ws.join("Demo/Proof.lean"), many).unwrap();
        let lake_capped = check_boundary_inner(&ws, Some(&policy), Some(&tc)).unwrap();
        assert_eq!(lake_capped.report.trust_checked, 2);
        assert_eq!(
            lake_capped.report.total_violations,
            MAX_HOST_VIOLATIONS + 25
        );
        assert_eq!(lake_capped.report.violations.len(), MAX_HOST_VIOLATIONS);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn locate_toolchain_src_refuses_symlinks_fifos_oversized_and_redacts_secrets() {
        let dir = temp_dir("toolchain-pin");
        let ws = dir.join("ws");
        fs::create_dir_all(&ws).unwrap();

        // Secret-bearing invalid pin must never echo its contents in errors.
        let secret = "TOP_SECRET_API_KEY_9876543210";
        fs::write(ws.join("lean-toolchain"), format!("invalid {secret}\n")).unwrap();
        let err = locate_toolchain_src(&ws).unwrap_err();
        assert!(err.contains("invalid lean-toolchain pin"), "{err}");
        assert!(!err.contains(secret), "secret leaked in error: {err}");

        // Valid-looking alphanumeric secret also must never be echoed when missing.
        fs::write(ws.join("lean-toolchain"), format!("{secret}\n")).unwrap();
        let err = locate_toolchain_src(&ws).unwrap_err();
        assert!(!err.contains(secret), "secret leaked in error: {err}");

        // Oversized pin is refused before reading unboundedly.
        fs::write(
            ws.join("lean-toolchain"),
            "a".repeat(usize::try_from(MAX_TOOLCHAIN_PIN_BYTES).unwrap() + 16),
        )
        .unwrap();
        let err = locate_toolchain_src(&ws).unwrap_err();
        assert!(err.contains("lean-toolchain"), "{err}");

        // Symbolic link to external secret file is refused without reading it.
        #[cfg(unix)]
        {
            let ext_secret = dir.join("secret.txt");
            fs::write(&ext_secret, format!("{secret}\n")).unwrap();
            let tc_path = ws.join("lean-toolchain");
            fs::remove_file(&tc_path).unwrap();
            std::os::unix::fs::symlink(&ext_secret, &tc_path).unwrap();
            let err = locate_toolchain_src(&ws).unwrap_err();
            assert!(!err.contains(secret), "symlink secret leaked: {err}");

            // FIFO must fail immediately without blocking.
            fs::remove_file(&tc_path).unwrap();
            let status = std::process::Command::new("mkfifo")
                .arg(&tc_path)
                .status()
                .expect("mkfifo available on unix");
            assert!(status.success());
            let err = locate_toolchain_src(&ws).unwrap_err();
            assert!(err.contains("lean-toolchain"), "{err}");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn pinned_workspace_descriptor_ignores_post_open_symlink_replacement() {
        let dir = temp_dir("pinned-ws-swap");
        let repo = dir.join("repo");
        let ws = repo.join("ws");
        let relocated = dir.join("ws-relocated");
        let external = dir.join("external");
        let tc = dir.join("toolchain");
        fs::create_dir_all(ws.join("Demo")).unwrap();
        fs::create_dir_all(external.join("Demo")).unwrap();
        fs::create_dir_all(tc.join("lake")).unwrap();

        fs::write(tc.join("Init.lean"), "prelude\n").unwrap();
        fs::write(tc.join("Lean.lean"), "import Init\n").unwrap();
        fs::write(tc.join("lake/Lake.lean"), "import Init\n").unwrap();

        let lakefile = "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n";
        let manifest = r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}"#;
        let policy = "[trust]\nforbid_sorry = true\n";

        // Original repo workspace has a `sorry` violation.
        fs::write(ws.join("lakefile.toml"), lakefile).unwrap();
        fs::write(ws.join("lake-manifest.json"), manifest).unwrap();
        fs::write(ws.join("boundary-policy.toml"), policy).unwrap();
        fs::write(ws.join("Demo/Mod.lean"), "theorem bad : True := by sorry\n").unwrap();

        // External replacement directory is clean: if the audit re-resolved
        // `repo/ws` by pathname after validation, it would falsely pass.
        fs::write(external.join("lakefile.toml"), lakefile).unwrap();
        fs::write(external.join("lake-manifest.json"), manifest).unwrap();
        fs::write(external.join("boundary-policy.toml"), policy).unwrap();
        fs::write(
            external.join("Demo/Mod.lean"),
            "theorem ok : True := trivial\n",
        )
        .unwrap();

        let (pinned, pub_roots) = HostFiles::open_no_symlink_with_pub_roots(&repo, "ws").unwrap();
        // Replace `repo/ws` with a symlink to `external` after validation.
        fs::rename(&ws, &relocated).unwrap();
        std::os::unix::fs::symlink(&external, &ws).unwrap();

        let audit = check_boundary_in_files(&pinned, &pub_roots, &repo, None, Some(&tc)).unwrap();
        assert_eq!(audit.report.trust_checked, 1);
        assert_eq!(audit.report.total_violations, 1);
        assert!(
            audit.report.violations[0]
                .to_string()
                .contains("trust sorry")
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn nested_repo_workspace_audit_locks_intermediate_proofs_and_lean_owners() {
        let dir = temp_dir("nested-pub-locks");
        let repo = dir.join("repo");
        let tc = dir.join("toolchain");
        fs::create_dir_all(tc.join("lake")).unwrap();
        fs::write(tc.join("Init.lean"), "prelude\n").unwrap();
        fs::write(tc.join("Lean.lean"), "import Init\n").unwrap();
        fs::write(tc.join("lake/Lake.lean"), "import Init\n").unwrap();

        let lakefile = "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n";
        let manifest = r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}"#;
        let policy = "[trust]\nforbid_sorry = true\n";

        let setup_ws = |rel: &str| {
            let ws = repo.join(rel);
            fs::create_dir_all(ws.join("Demo")).unwrap();
            fs::write(ws.join("lakefile.toml"), lakefile).unwrap();
            fs::write(ws.join("lake-manifest.json"), manifest).unwrap();
            fs::write(ws.join("boundary-policy.toml"), policy).unwrap();
            fs::write(ws.join("Demo/Mod.lean"), "theorem ok : True := trivial\n").unwrap();
        };

        // Case 1: `evidence/lean/Demo` must lock the owner directory `evidence`.
        setup_ws("evidence/lean/Demo");
        let evidence_lock = File::open(repo.join("evidence")).unwrap();
        evidence_lock.try_lock().unwrap();
        let err = check_boundary_in_repo(&repo, "evidence/lean/Demo", None, Some(&tc)).unwrap_err();
        assert!(
            err.contains("capture writer holds proof workspace"),
            "expected writer lock refusal for `evidence/lean/Demo`, got: {err}"
        );
        evidence_lock.unlock().unwrap();
        drop(evidence_lock);
        let ok = check_boundary_in_repo(&repo, "evidence/lean/Demo", None, Some(&tc)).unwrap();
        assert!(ok.report.is_ok(), "{:?}", ok.report.violations);
        assert_eq!(ok.report.trust_checked, 1);

        // Case 2: `nested/proofs/Demo` must lock the intermediate `nested/proofs` directory.
        setup_ws("nested/proofs/Demo");
        let proofs_lock = File::open(repo.join("nested/proofs")).unwrap();
        proofs_lock.try_lock().unwrap();
        let err = check_boundary_in_repo(&repo, "nested/proofs/Demo", None, Some(&tc)).unwrap_err();
        assert!(
            err.contains("capture writer holds proof workspace"),
            "expected writer lock refusal for `nested/proofs/Demo`, got: {err}"
        );
        proofs_lock.unlock().unwrap();
        drop(proofs_lock);
        let ok = check_boundary_in_repo(&repo, "nested/proofs/Demo", None, Some(&tc)).unwrap();
        assert!(ok.report.is_ok(), "{:?}", ok.report.violations);
        assert_eq!(ok.report.trust_checked, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn locate_toolchain_src_survives_concurrent_symlink_and_fifo_replacement_race() {
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::thread;

        let dir = temp_dir("toolchain-race");
        let ws = dir.join("ws");
        fs::create_dir_all(&ws).unwrap();
        let secret = "RACE_SECRET_TOKEN_777";
        let ext_secret = dir.join("secret.txt");
        fs::write(&ext_secret, format!("bad {secret}\n")).unwrap();
        let fifo_src = dir.join("fifo");
        let mkfifo = std::process::Command::new("mkfifo")
            .arg(&fifo_src)
            .status()
            .unwrap();
        assert!(mkfifo.success());

        let tc_path = ws.join("lean-toolchain");
        fs::write(&tc_path, "leanprover/lean4:v4.31.0\n").unwrap();

        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let ws_bg = ws.clone();
        let ext_bg = ext_secret;
        let fifo_bg = fifo_src;

        let swapper = thread::spawn(move || {
            let tmp_reg = ws_bg.join(".tc.reg");
            let tmp_link = ws_bg.join(".tc.link");
            let tmp_fifo = ws_bg.join(".tc.fifo");
            let target = ws_bg.join("lean-toolchain");
            let mut iter = 0_usize;
            while !stop_bg.load(Ordering::Relaxed) {
                match iter % 3 {
                    0 => {
                        let _ = fs::write(&tmp_reg, "leanprover/lean4:v4.31.0\n");
                        let _ = fs::rename(&tmp_reg, &target);
                    }
                    1 => {
                        let _ = fs::remove_file(&tmp_link);
                        let _ = std::os::unix::fs::symlink(&ext_bg, &tmp_link);
                        let _ = fs::rename(&tmp_link, &target);
                    }
                    _ => {
                        let _ = fs::remove_file(&tmp_fifo);
                        let _ = fs::hard_link(&fifo_bg, &tmp_fifo);
                        let _ = fs::rename(&tmp_fifo, &target);
                    }
                }
                iter += 1;
            }
        });

        // Repeatedly invoke `locate_toolchain_src` under concurrent replacement:
        // it must never block on the FIFO and must never leak `secret`.
        for _ in 0..80 {
            if let Err(err) = locate_toolchain_src(&ws) {
                assert!(!err.contains(secret), "secret leaked under race: {err}");
            }
        }

        stop.store(true, Ordering::Relaxed);
        swapper.join().unwrap();
        let _ = fs::remove_dir_all(&dir);
    }
}
