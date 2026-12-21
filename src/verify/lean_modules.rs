//! Lake-less Lean 4 module-set verification step (`[suite.<name>.lean_modules]`).
//!
//! Indexes relative source roots with [`SourceRoots::index`], closes either an
//! explicit `modules` list or every indexed module (`all = true`) into one
//! canonical topological order, verifies the pinned `lean` binary and external
//! `LEAN_PATH` search entries, and compiles the resulting [`ModuleSet`] in
//! parallel with [`crate::lean_build::compile`].
//!
//! When a Lake host workspace is configured (via `host`, [`VerifyOptions::lean_host`],
//! or `MERCI_LEAN_HOST`), its hermetic `lake env printenv LEAN_PATH` entries
//! (including the host's own build output, so standalone library checkouts such
//! as Batteries or Aeneas can act as a host directly) are checked for
//! containment within the host and Lean sysroot, and every external import is
//! verified to resolve to a unique, non-symlink `.olean` file beneath those
//! verified roots. Unlike `merci check`'s pinned evidence path, this step checks
//! `.olean` availability and containment rather than invoking `lake build
//! --no-build` freshness checks.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Read as _, Write as _};
use std::num::NonZeroUsize;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use mercies::lean::{
    graph::{Graph, is_toolchain_root, is_toolchain_root_folded},
    header::Header,
    host::{HostFiles, ProofSnapshot, check_lean_env, read_snapshots_bound},
    lake::fold,
    name::{ModuleName, id_begin_escape, id_end_escape, id_first, id_rest, whitespace},
    policy::Policy,
    quote::quote,
    roots::{MemberId, ModuleSet, SourceRoots},
    workspace::{
        Files as _, LoadError, MAX_FILES, MAX_INDEX_BYTES, MAX_INDEXED, MAX_SOURCE, MAX_TOTAL,
    },
};
use serde::{Deserialize, Serialize};
use wills::{AXIOM_CEILING, LeanModule, LeanName, Severity, exec, lean_messages};

use super::{
    LAKE_TIMEOUT, VerifyError, VerifyOptions, default_true, hermetic_elan_command,
    validate_relative_path, validate_token,
};
use crate::capture::toolchain::ScratchDir;
use crate::lean_build::{self, Compiler, Options as BuildOptions, Unit};

/// Upper bound for a tool probe (`elan`, `lake env printenv`, `lean --version`).
const TOOL_TIMEOUT: Duration = Duration::from_secs(60);
/// Upper bound on `<host>/lean-toolchain` file size in bytes.
const MAX_TOOLCHAIN_FILE_BYTES: u64 = 4096;
/// Maximum lines retained from one module's compiler output on failure.
const MAX_OUTPUT_LINES: usize = 40;
/// Maximum bytes retained from one module's compiler output on failure.
const MAX_OUTPUT_BYTES: usize = 16 << 10;
/// Maximum bytes kept from a single decoded axiom or declaration name in diagnostics.
const MAX_DIAG_NAME_BYTES: usize = 256;
/// Maximum bytes kept for a complete probe diagnostic message.
const MAX_PROBE_DIAG_BYTES: usize = 2048;
/// Maximum bytes allowed in one `bind_externals` axiom signature line.
const MAX_BINDING_SIGNATURE_BYTES: usize = 512;
/// Maximum total `bind_externals` axiom bindings allowed across one suite.
const MAX_EXTERNAL_BINDINGS: usize = 4096;
/// Maximum bytes allowed for a `boundary_policy` TOML file.
const MAX_POLICY_BYTES: u64 = 1 << 20;
/// Maximum boundary-policy violations printed in one failure diagnostic.
const MAX_POLICY_VIOLATIONS_SHOWN: usize = 20;
/// Synthetic root label used for staged `bind_externals` overlay modules.
const BOUND_ROOT_LABEL: &str = "<bound>";

/// Aggregate resource bounds enforced during excluded-import discovery.
#[derive(Clone, Copy)]
struct DiscoveryLimits {
    max_files: usize,
    max_total_bytes: u64,
    max_pending_entries: usize,
    max_pending_bytes: u64,
}

impl Default for DiscoveryLimits {
    fn default() -> Self {
        Self {
            max_files: MAX_FILES,
            max_total_bytes: MAX_TOTAL,
            max_pending_entries: MAX_INDEXED,
            max_pending_bytes: MAX_INDEX_BYTES,
        }
    }
}

/// Lake-less Lean 4 module-set compile step configuration
/// (`[suite.<name>.lean_modules]`).
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LeanModulesSpec {
    /// Relative directories serving as Lean source roots (`-R`), in index order.
    pub roots: Vec<String>,
    /// Explicit entry module names whose import closure is compiled.
    /// Mutually exclusive with `all = true`.
    #[serde(default)]
    pub modules: Vec<String>,
    /// Compile every `.lean` module indexed across `roots`.
    /// Mutually exclusive with a non-empty `modules` list.
    #[serde(default)]
    pub all: bool,
    /// Module or namespace prefixes excluded (along with every module that
    /// transitively imports them) when `all = true`.
    #[serde(default)]
    pub exclude: Vec<String>,
    /// Qualified Lean theorem names checked after compilation via a framed
    /// Lean 4.31 axiom probe. Every listed name must prove a `Prop` and depend
    /// only on [`wills::AXIOM_CEILING`], with no `sorryAx` or unfinished
    /// declarations in the compiled module set.
    #[serde(default)]
    pub theorems: Vec<String>,
    /// Pass `-DwarningAsError=true` so warnings fail their module (defaults to `true`).
    #[serde(default = "default_true")]
    pub warnings_as_errors: bool,
    /// Optional explicit elan toolchain (for example `leanprover/lean4:v4.31.0`).
    /// When omitted, reads `<host>/lean-toolchain` from the resolved Lake host.
    pub toolchain: Option<String>,
    /// Optional relative path to a Lake host workspace inside the repository
    /// providing `lean` and external `LEAN_PATH` entries (for example `"proofs"`).
    /// When omitted, [`VerifyOptions::lean_host`] or `MERCI_LEAN_HOST` may supply
    /// an external Lake host.
    pub host: Option<String>,
    /// Optional external-axiom binding overlays staged into a private scratch root
    /// before indexing and compilation.
    #[serde(default)]
    pub bind_externals: Vec<ExternalBindingSpec>,
    /// Optional relative path to a declarative Lean import-boundary policy TOML
    /// (`mercies::lean::policy::Policy`) evaluated statically over the closed
    /// module set before invoking Lean.
    pub boundary_policy: Option<String>,
}

/// Declarative external-axiom binding rule staged into a private scratch root
/// before compiling a `lean_modules` suite.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalBindingSpec {
    /// Relative path to the committed Lean source file inside the repository
    /// (for example `"proofs/Completion/Kernel.lean"`).
    pub source: String,
    /// Target Lean module name in the scratch overlay root
    /// (for example `"Completion.Kernel"`).
    pub module: String,
    /// Optional exact import line rewrite (`import <from>` to `import <to>`).
    pub replace_import: Option<ImportReplacementSpec>,
    /// Exact `axiom <signature>` lines rewritten to `def <signature> := <target>`.
    pub bindings: Vec<AxiomBindingSpec>,
}

/// Exact single-line import replacement in a bound Lean module.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ImportReplacementSpec {
    /// Original imported module name (must match `import <from>` exactly once).
    pub from: String,
    /// Replacement imported module name.
    pub to: String,
}

/// Exact binding of one opaque `axiom` stub to a concrete Lean definition.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AxiomBindingSpec {
    /// Exact declaration text following `axiom ` on its source line.
    pub signature: String,
    /// Qualified Lean definition name implementing the external stub.
    pub target: String,
}

/// Summary of a boundary and static proof-trust policy verified during planning.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BoundaryPlanSummary {
    /// Relative path to the boundary policy file.
    pub policy: String,
    /// Lowercase SHA-256 hex digest of the exact policy bytes audited.
    pub policy_sha256: String,
    /// Total import-graph nodes checked.
    pub nodes: usize,
    /// Workspace import edges checked.
    pub workspace_edges: usize,
    /// Workspace modules checked by lane rules.
    pub lane_checked: usize,
    /// Workspace modules audited by `[trust]` rules (0 when `[trust]` is inactive).
    pub trust_checked: usize,
    /// Forbidden `[trust]` categories active in this policy, in canonical order.
    pub trust_forbid: Vec<String>,
}

/// Static boundary and proof-trust audit plan for a `lean_boundary` check,
/// resolved without invoking Lean.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeanBoundaryPlan {
    /// Suite name.
    pub suite: String,
    /// Lake workspace relative path (set in Lake workspace mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub workspace: Option<String>,
    /// Source root labels in index order (set in Lake-less source-roots mode).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub roots: Vec<String>,
    /// Audited modules in canonical topological import order (Lake-less mode).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub modules: Vec<PlannedLeanModule>,
    /// Indexed modules excluded via `exclude` (Lake-less mode).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub excluded: Vec<String>,
    /// Verified boundary policy digest and static trust summary.
    pub boundary_audit: BoundaryPlanSummary,
}

/// Static compile plan for a `lean_modules` check, resolved without running Lean.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeanModulesPlan {
    /// Suite name.
    pub suite: String,
    /// Source root labels in index order: configured relative source roots,
    /// followed by the synthetic `"<bound>"` label when `bind_externals` is
    /// non-empty.
    pub roots: Vec<String>,
    /// Compiled modules in canonical topological import order.
    pub modules: Vec<PlannedLeanModule>,
    /// Indexed modules excluded via `exclude` (directly or transitively).
    pub excluded: Vec<String>,
    /// External imports left to the Lean search path, in name order.
    pub external_imports: Vec<String>,
    /// Top-level external namespaces (first component of each external import).
    pub external_roots: Vec<String>,
    /// Theorems configured for axiom-ceiling verification.
    pub theorems: Vec<String>,
    /// Optional relative path to the boundary policy verified for this module set.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary_policy: Option<String>,
    /// Verified boundary policy digest and static trust summary when
    /// `boundary_policy` is configured.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary_audit: Option<BoundaryPlanSummary>,
}

/// Maximum bytes allowed per compiled `.olean` file when hashing build outputs.
const MAX_OLEAN_BYTES: u64 = 256 << 20;

/// One compiled Lean module recorded after `lean_modules` succeeds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CompiledLeanModule {
    /// Module name as Lean spells it.
    pub name: String,
    /// Source root label providing the module (configured root or `"<bound>"`).
    pub root: String,
    /// Relative `.lean` file path below `root`.
    pub path: String,
    /// Lowercase SHA-256 hex digest of the exact audited source text compiled.
    pub source_sha256: String,
    /// Lowercase SHA-256 hex digest of the compiled `.olean` output artifact.
    pub olean_sha256: String,
}

/// One theorem verified by the framed Lean 4.31 axiom probe.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifiedTheorem {
    /// Fully qualified theorem name.
    pub theorem: String,
    /// Sorted, deduplicated axioms the theorem depends on (all within the
    /// standard Lean axiom ceiling).
    pub axioms: Vec<String>,
}

/// Cache statistics recorded when `lean_modules` runs with a content-addressed
/// `.olean` cache.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeanCacheSummary {
    /// Modules restored from the content-addressed cache without invoking `lean`.
    pub hits: usize,
    /// Eligible modules that missed the cache and were compiled live.
    pub misses: usize,
    /// Modules ineligible for caching (compile-time file reads, metaprogramming,
    /// elaborator/init attributes, or lexical scan errors).
    pub bypassed: usize,
    /// Reachable `.olean` files (external and sysroot) hashed to fingerprint
    /// the build environment.
    pub external_oleans: usize,
}

/// Cryptographic build and audit evidence returned when `lean_modules` passes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeanModulesOutcome {
    /// Domain-separated SHA-256 hex digest committing to the canonical module
    /// order, audited source digests, and compiled `.olean` digests.
    pub bundle_sha256: String,
    /// Compiled modules in canonical topological import order.
    pub modules: Vec<CompiledLeanModule>,
    /// Verified theorems and their exact axiom sets, in configured order.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub theorems: Vec<VerifiedTheorem>,
    /// Verified boundary policy digest and static trust summary when
    /// `boundary_policy` is configured.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary_audit: Option<BoundaryPlanSummary>,
    /// Content-addressed build cache telemetry when `VerifyOptions::lean_cache`
    /// was enabled.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache: Option<LeanCacheSummary>,
}

/// One module in a [`LeanModulesPlan`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PlannedLeanModule {
    /// Module name as Lean spells it.
    pub name: String,
    /// Source root label providing the module (a configured relative root or
    /// `"<bound>"` for a staged `bind_externals` overlay).
    pub root: String,
    /// Relative `.lean` file path below `root`.
    pub path: String,
}

/// Verified `lean` binary, external `LEAN_PATH` search entries, and the subset
/// of search entries belonging to the pinned Lean sysroot.
#[derive(Debug, Clone)]
pub(super) struct ResolvedLean {
    pub(super) lean: PathBuf,
    pub(super) search: String,
    pub(super) sysroot_entries: BTreeSet<PathBuf>,
    pub(super) sysroot: Option<PathBuf>,
    pub(super) version: String,
}

fn validate_lean_relative_path(raw: &str, field: &str) -> Result<(), VerifyError> {
    if raw.contains('\\')
        || raw.chars().any(|c| {
            c.is_control() || matches!(c, '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}')
        })
    {
        return Err(VerifyError::InvalidManifest(format!(
            "{field} contains forbidden path or control character: `{}`",
            quote(raw, MAX_DIAG_NAME_BYTES)
        )));
    }
    validate_relative_path(raw, field)
}

/// Validates a [`LeanModulesSpec`] at both manifest parse time and the
/// execution boundary (so direct library callers cannot bypass validation).
pub(super) fn validate_spec(suite: &str, spec: &LeanModulesSpec) -> Result<(), VerifyError> {
    validate_spec_in_section(suite, "lean_modules", "boundary_policy", spec)
}

fn validate_spec_in_section(
    suite: &str,
    section: &str,
    policy_field: &str,
    spec: &LeanModulesSpec,
) -> Result<(), VerifyError> {
    if spec.roots.is_empty() {
        return Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: {section}.roots must not be empty"
        )));
    }
    let mut seen_roots = BTreeSet::new();
    for root in &spec.roots {
        if root == BOUND_ROOT_LABEL {
            return Err(VerifyError::InvalidManifest(format!(
                "suite `{suite}`: {section} root `{root}` is reserved for bind_externals overlays"
            )));
        }
        validate_lean_relative_path(root, &format!("suite.{suite}.{section}.roots"))?;
        let normalized: PathBuf = Path::new(root).components().collect();
        if !seen_roots.insert(normalized) {
            return Err(VerifyError::InvalidManifest(format!(
                "suite `{suite}`: duplicate {section} root `{}`",
                quote(root, MAX_DIAG_NAME_BYTES)
            )));
        }
    }
    if spec.all && !spec.modules.is_empty() {
        return Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: {section} cannot set both `all = true` and `modules`"
        )));
    }
    if !spec.all && spec.modules.is_empty() {
        return Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: {section} must set `all = true` or a non-empty `modules` list"
        )));
    }
    if !spec.all && !spec.exclude.is_empty() {
        return Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: {section}.exclude requires `all = true`"
        )));
    }
    let mut seen_modules = BTreeSet::new();
    for module in &spec.modules {
        let parsed = ModuleName::new(module).map_err(|error| {
            VerifyError::InvalidManifest(format!(
                "suite.{suite}.{section}.modules contains invalid Lean module `{}`: {error}",
                quote(module, MAX_DIAG_NAME_BYTES)
            ))
        })?;
        if !seen_modules.insert(parsed) {
            return Err(VerifyError::InvalidManifest(format!(
                "suite `{suite}`: duplicate {section}.modules entry `{}`",
                quote(module, MAX_DIAG_NAME_BYTES)
            )));
        }
    }
    let mut seen_exclude = BTreeSet::new();
    for excluded in &spec.exclude {
        let parsed = ModuleName::new(excluded).map_err(|error| {
            VerifyError::InvalidManifest(format!(
                "suite.{suite}.{section}.exclude contains invalid Lean module `{}`: {error}",
                quote(excluded, MAX_DIAG_NAME_BYTES)
            ))
        })?;
        if !seen_exclude.insert(parsed) {
            return Err(VerifyError::InvalidManifest(format!(
                "suite `{suite}`: duplicate {section}.exclude entry `{}`",
                quote(excluded, MAX_DIAG_NAME_BYTES)
            )));
        }
    }
    let mut seen_theorems = BTreeSet::new();
    for theorem in &spec.theorems {
        let parsed = LeanName::new(theorem).map_err(|error| {
            VerifyError::InvalidManifest(format!(
                "suite.{suite}.{section}.theorems contains invalid Lean theorem `{}`: {error}",
                quote(theorem, MAX_DIAG_NAME_BYTES)
            ))
        })?;
        if !seen_theorems.insert(parsed) {
            return Err(VerifyError::InvalidManifest(format!(
                "suite `{suite}`: duplicate {section}.theorems entry `{}`",
                quote(theorem, MAX_DIAG_NAME_BYTES)
            )));
        }
    }
    if let Some(tc) = &spec.toolchain {
        validate_token(tc, &format!("suite.{suite}.{section}.toolchain"))?;
    }
    if let Some(host) = &spec.host {
        validate_lean_relative_path(host, &format!("suite.{suite}.{section}.host"))?;
    }
    if let Some(policy) = &spec.boundary_policy {
        validate_lean_relative_path(policy, &format!("suite.{suite}.{section}.{policy_field}"))?;
    }
    let mut seen_bound_modules = BTreeSet::new();
    let mut total_bindings: usize = 0;
    for (idx, bound) in spec.bind_externals.iter().enumerate() {
        let prefix = format!("suite.{suite}.{section}.bind_externals[{idx}]");
        validate_lean_relative_path(&bound.source, &format!("{prefix}.source"))?;
        let parsed_module = ModuleName::new(&bound.module).map_err(|error| {
            VerifyError::InvalidManifest(format!(
                "{prefix}.module contains invalid Lean module `{}`: {error}",
                quote(&bound.module, MAX_DIAG_NAME_BYTES)
            ))
        })?;
        if !seen_bound_modules.insert(fold(parsed_module.as_str())) {
            return Err(VerifyError::InvalidManifest(format!(
                "{prefix}.module duplicates or aliases another bind_externals module `{}`",
                bound.module
            )));
        }
        if let Some(rep) = &bound.replace_import {
            let from = ModuleName::new(&rep.from).map_err(|error| {
                VerifyError::InvalidManifest(format!(
                    "{prefix}.replace_import.from contains invalid Lean module `{}`: {error}",
                    rep.from
                ))
            })?;
            let to = ModuleName::new(&rep.to).map_err(|error| {
                VerifyError::InvalidManifest(format!(
                    "{prefix}.replace_import.to contains invalid Lean module `{}`: {error}",
                    rep.to
                ))
            })?;
            if from == to {
                return Err(VerifyError::InvalidManifest(format!(
                    "{prefix}.replace_import cannot replace `{}` with itself",
                    rep.from
                )));
            }
        }
        if bound.bindings.is_empty() {
            return Err(VerifyError::InvalidManifest(format!(
                "{prefix}.bindings must not be empty"
            )));
        }
        total_bindings = total_bindings
            .checked_add(bound.bindings.len())
            .filter(|&count| count <= MAX_EXTERNAL_BINDINGS)
            .ok_or_else(|| {
                VerifyError::InvalidManifest(format!(
                    "suite `{suite}`: lean_modules.bind_externals exceeds maximum of \
                     {MAX_EXTERNAL_BINDINGS} bindings"
                ))
            })?;
        let mut seen_sigs = BTreeSet::new();
        for (b_idx, binding) in bound.bindings.iter().enumerate() {
            let sig = &binding.signature;
            if sig.is_empty()
                || sig.len() > MAX_BINDING_SIGNATURE_BYTES
                || sig.trim() != sig.as_str()
                || sig.bytes().any(|b| b < 0x20 || b == 0x7f)
            {
                return Err(VerifyError::InvalidManifest(format!(
                    "{prefix}.bindings[{b_idx}].signature is empty, oversized, padded, or contains control characters"
                )));
            }
            if !seen_sigs.insert(sig.as_str()) {
                return Err(VerifyError::InvalidManifest(format!(
                    "{prefix}.bindings[{b_idx}].signature duplicates an earlier binding"
                )));
            }
            LeanName::new(&binding.target).map_err(|error| {
                VerifyError::InvalidManifest(format!(
                    "{prefix}.bindings[{b_idx}].target contains invalid Lean name `{}`: {error}",
                    binding.target
                ))
            })?;
        }
    }
    Ok(())
}

struct PlannedSet {
    root_dirs: Vec<PathBuf>,
    set: ModuleSet,
    excluded: Vec<ModuleName>,
    bound_sources: Vec<(String, String)>,
    boundary_policy_source: Option<(String, String)>,
    boundary_audit: Option<BoundaryPlanSummary>,
    _bound_scratch: Option<ScratchDir>,
    _snapshot: ProofSnapshot,
}

/// Walks `rel` below `repo_root` without following any symbolic link and reads
/// the regular UTF-8 file within `MAX_SOURCE`.
fn read_repo_file_no_symlink(repo_root: &Path, rel: &str) -> Result<String, String> {
    read_repo_file_no_symlink_bounded(repo_root, rel, MAX_SOURCE, "bound source")
}

/// Walks `rel` below `repo_root` without following any symbolic link and reads
/// the regular UTF-8 file within `limit` bytes.
///
/// On Unix every path component is opened relative to its parent directory
/// descriptor with `O_NOFOLLOW` (`openat`), binding symlink and file-type
/// validation directly to the descriptor that is read.
fn read_repo_file_no_symlink_bounded(
    repo_root: &Path,
    rel: &str,
    limit: u64,
    kind: &str,
) -> Result<String, String> {
    let quoted_rel = quote(rel, MAX_DIAG_NAME_BYTES);
    let comps: Vec<_> = Path::new(rel).components().collect();
    let Some((last_comp, dir_comps)) = comps.split_last() else {
        return Err(format!("empty repository path `{quoted_rel}`"));
    };
    let Component::Normal(file_part) = last_comp else {
        return Err(format!("forbidden path component in `{quoted_rel}`"));
    };
    for component in dir_comps {
        if !matches!(component, Component::Normal(_)) {
            return Err(format!("forbidden path component in `{quoted_rel}`"));
        }
    }

    #[cfg(unix)]
    {
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag, open, openat};
        use nix::sys::stat::{Mode, SFlag, fstatat};

        let mut dir_fd = open(
            repo_root,
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|e| format!("{}: {e}", repo_root.display()))?;

        for component in dir_comps {
            let Component::Normal(part) = component else {
                unreachable!("validated above");
            };
            dir_fd = match openat(
                &dir_fd,
                *part,
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                Mode::empty(),
            ) {
                Ok(fd) => fd,
                Err(Errno::ELOOP | Errno::EMLINK) => {
                    return Err(format!(
                        "refusing symbolic link in repository path `{quoted_rel}`"
                    ));
                }
                Err(Errno::ENOTDIR) => {
                    // macOS returns ENOTDIR (rather than ELOOP) when O_DIRECTORY | O_NOFOLLOW
                    // meets a symlink; classify the already-rejected component for diagnostics.
                    let is_link = fstatat(&dir_fd, *part, AtFlags::AT_SYMLINK_NOFOLLOW)
                        .ok()
                        .is_some_and(|st| {
                            SFlag::from_bits_truncate(st.st_mode) & SFlag::S_IFMT == SFlag::S_IFLNK
                        });
                    if is_link {
                        return Err(format!(
                            "refusing symbolic link in repository path `{quoted_rel}`"
                        ));
                    }
                    return Err(format!("expected directory in `{quoted_rel}`"));
                }
                Err(Errno::ENOENT) => {
                    return Err(format!("{kind} directory not found for `{quoted_rel}`"));
                }
                Err(e) => {
                    return Err(format!("cannot open directory in `{quoted_rel}`: {e}"));
                }
            };
        }

        let file_fd = openat(
            &dir_fd,
            *file_part,
            OFlag::O_RDONLY | OFlag::O_NONBLOCK | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|e| {
            if matches!(e, Errno::ELOOP | Errno::EMLINK) {
                format!("refusing symbolic link in repository path `{quoted_rel}`")
            } else if e == Errno::ENOENT {
                format!("{kind} file not found: `{quoted_rel}`")
            } else {
                format!("cannot open {kind} `{quoted_rel}`: {e}")
            }
        })?;
        let file = fs::File::from(file_fd);
        read_regular_file_bounded(file, limit, &quoted_rel)
    }

    #[cfg(not(unix))]
    {
        let _ = (repo_root, file_part, limit);
        Err(format!(
            "{kind} requires Unix descriptor-relative no-follow opens \
             and is not supported on this platform (for `{quoted_rel}`)"
        ))
    }
}

/// Reads a bounded `boundary_policy` TOML file below `repo_root` without
/// following symbolic links (using descriptor-relative `openat` on Unix and
/// `HostFiles` on non-Unix platforms).
pub(super) fn read_policy_file(repo_root: &Path, rel: &str) -> Result<String, String> {
    #[cfg(unix)]
    {
        read_repo_file_no_symlink_bounded(repo_root, rel, MAX_POLICY_BYTES, "boundary policy")
    }
    #[cfg(not(unix))]
    {
        let quoted_rel = quote(rel, MAX_DIAG_NAME_BYTES);
        let files = HostFiles::open(repo_root).map_err(|e| e.to_string())?;
        let bytes = files
            .read(rel, MAX_POLICY_BYTES)
            .map_err(|e| format!("cannot read boundary policy `{quoted_rel}`: {e}"))?;
        String::from_utf8(bytes)
            .map_err(|_| format!("boundary policy `{quoted_rel}` is not valid UTF-8"))
    }
}

/// Parses and evaluates a declarative Lean import-boundary policy against
/// `set` via [`Graph::of_module_set`], returning the exact policy bytes read
/// and its verified [`BoundaryPlanSummary`].
fn check_boundary_policy(
    repo_root: &Path,
    policy_rel: &str,
    set: &ModuleSet,
    anchors: &BTreeSet<ModuleName>,
    has_anchors: bool,
) -> Result<(String, BoundaryPlanSummary), String> {
    let quoted_rel = quote(policy_rel, MAX_DIAG_NAME_BYTES);
    let text = read_policy_file(repo_root, policy_rel)?;
    let policy_sha256 = wills::Sha256::of(text.as_bytes()).to_string();
    let policy = Policy::parse(&text).map_err(|e| {
        format!(
            "invalid boundary policy `{quoted_rel}`: {}",
            quote(&e.to_string(), MAX_PROBE_DIAG_BYTES)
        )
    })?;
    if !policy.stand_ins.is_empty() {
        return Err(format!(
            "boundary policy `{quoted_rel}` declares Lake [stand_ins], which are not supported \
             by Lake-less lean_modules"
        ));
    }
    if !has_anchors && policy.uses_anchors() {
        return Err(format!(
            "boundary policy `{quoted_rel}` uses anchor-dependent rules (`from_anchors` / \
             `allow_anchors`), which require explicit `modules` instead of `all = true`"
        ));
    }
    let graph = Graph::of_module_set(set, anchors).map_err(|e| {
        format!(
            "cannot build import graph for `{quoted_rel}`: {}",
            quote(&e.to_string(), MAX_PROBE_DIAG_BYTES)
        )
    })?;
    let report = policy.check_module_set_bounded(&graph, set, MAX_POLICY_VIOLATIONS_SHOWN);
    if !report.is_ok() {
        let mut lines: Vec<String> = report
            .violations
            .iter()
            .map(|v| format!("  - {}", quote(&v.to_string(), MAX_PROBE_DIAG_BYTES)))
            .collect();
        if report.total_violations > report.violations.len() {
            lines.push(format!(
                "  ... and {} more violation(s)",
                report.total_violations - report.violations.len()
            ));
        }
        return Err(format!(
            "boundary policy `{quoted_rel}` failed with {} violation(s):\n{}",
            report.total_violations,
            lines.join("\n")
        ));
    }
    let summary = BoundaryPlanSummary {
        policy: policy_rel.to_owned(),
        policy_sha256,
        nodes: report.nodes,
        workspace_edges: report.workspace_edges,
        lane_checked: report.lane_checked,
        trust_checked: report.trust_checked,
        trust_forbid: policy
            .trust
            .forbidden
            .iter()
            .map(|k| k.as_str().to_owned())
            .collect(),
    };
    Ok((text, summary))
}

fn verify_policy_unchanged(
    repo_root: &Path,
    policy_source: Option<&(String, String)>,
) -> Result<(), String> {
    if let Some((policy_rel, expected)) = policy_source {
        let actual = read_policy_file(repo_root, policy_rel)?;
        if actual != *expected {
            return Err(format!(
                "boundary policy `{}` changed while modules were compiled",
                quote(policy_rel, MAX_DIAG_NAME_BYTES)
            ));
        }
    }
    Ok(())
}

/// Exact port of Lean 4.31's `takeDigitsFn`: radix digits with `_` separators
/// where each `_` requires a following digit.
fn lean_digits(
    text: &str,
    mut at: usize,
    digit: fn(char) -> bool,
    mut need: bool,
) -> Result<usize, &'static str> {
    loop {
        match lean_char(text, at) {
            Some(('_', width)) => {
                need = true;
                at += width;
            }
            Some((c, width)) if digit(c) => {
                need = false;
                at += width;
            }
            _ if need => return Err("expected a digit in numeric literal"),
            _ => return Ok(at),
        }
    }
}

/// Exact port of Lean 4.31's `numberFnAux`: binary (`0b`), octal (`0o`),
/// hexadecimal (`0x`), decimal, and scientific literals. Stops at exact
/// Lean 4.31 token boundaries so adjacent keywords (for example `0b1axiom`,
/// `0o7axiom`, or `1e0axiom`) remain visible to the keyword scanner.
fn lean_number_end(text: &str, start: usize) -> Result<usize, &'static str> {
    let bytes = text.as_bytes();
    let decimal: fn(char) -> bool = |c| c.is_ascii_digit();
    if bytes[start] == b'0' {
        match bytes.get(start + 1) {
            Some(b'b' | b'B') => {
                return lean_digits(text, start + 2, |c| matches!(c, '0' | '1'), true);
            }
            Some(b'o' | b'O') => {
                return lean_digits(text, start + 2, |c| matches!(c, '0'..='7'), true);
            }
            Some(b'x' | b'X') => {
                return lean_digits(text, start + 2, |c| c.is_ascii_hexdigit(), true);
            }
            _ => {}
        }
    }
    let mut at = lean_digits(text, start + 1, decimal, false)?;
    match bytes.get(at) {
        Some(b'.') if bytes.get(at + 1) == Some(&b'.') => return Ok(at),
        Some(b'.' | b'e' | b'E') => {}
        _ => return Ok(at),
    }
    let before_dot = at;
    let mut bare = false;
    if bytes.get(at) == Some(&b'.') {
        at += 1;
        if bytes.get(at).is_some_and(u8::is_ascii_digit) {
            at = lean_digits(text, at, decimal, false)?;
        } else {
            bare = true;
        }
    }
    match lean_char(text, at) {
        Some(('e' | 'E', _)) => {
            let mut exponent = at + 1;
            if matches!(bytes.get(exponent), Some(b'-' | b'+')) {
                exponent += 1;
            }
            if bytes.get(exponent).is_some_and(u8::is_ascii_digit) {
                lean_digits(text, exponent, decimal, false)
            } else {
                Err("missing exponent digits in scientific literal")
            }
        }
        Some((c, _)) if bare && (id_first(c) || id_begin_escape(c)) => Ok(before_dot),
        _ => Ok(at),
    }
}

/// Active physical line state for single-pass, constant-auxiliary-memory
/// lexical scanning and rewriting.
struct LineCursor {
    start: usize,
    end: usize,
    raw_end: usize,
    crossed_start: bool,
    crossed_end: bool,
    has_comment: bool,
    external_kw_count: usize,
    first_token_start: Option<usize>,
}

impl LineCursor {
    fn at(source: &str, start: usize) -> Self {
        let bytes = source.as_bytes();
        let nl = bytes[start..]
            .iter()
            .position(|&b| b == b'\n')
            .map(|rel| start + rel);
        let (end, raw_end) = match nl {
            Some(pos) => {
                let end = if pos > start && bytes[pos - 1] == b'\r' {
                    pos - 1
                } else {
                    pos
                };
                (end, pos + 1)
            }
            None => (bytes.len(), bytes.len()),
        };
        Self {
            start,
            end,
            raw_end,
            crossed_start: false,
            crossed_end: false,
            has_comment: false,
            external_kw_count: 0,
            first_token_start: None,
        }
    }
}

struct BindingRewriter<'a> {
    source: &'a str,
    spec: &'a ExternalBindingSpec,
    binding_map: BTreeMap<&'a str, &'a AxiomBindingSpec>,
    expected_import: Option<String>,
    out: String,
    import_matches: usize,
    seen_bindings: BTreeSet<&'a str>,
    cur: LineCursor,
}

impl<'a> BindingRewriter<'a> {
    fn new(source: &'a str, spec: &'a ExternalBindingSpec) -> Self {
        let binding_map = spec
            .bindings
            .iter()
            .map(|binding| (binding.signature.as_str(), binding))
            .collect();
        let expected_import = spec
            .replace_import
            .as_ref()
            .map(|rep| format!("import {}", rep.from));
        Self {
            source,
            spec,
            binding_map,
            expected_import,
            out: String::with_capacity(source.len() + 128),
            import_matches: 0,
            seen_bindings: BTreeSet::new(),
            cur: LineCursor::at(source, 0),
        }
    }

    fn flush_current(&mut self) -> Result<(), String> {
        let line_text = &self.source[self.cur.start..self.cur.end];
        let clean_line = !self.cur.crossed_start && !self.cur.crossed_end && !self.cur.has_comment;

        if clean_line
            && self.cur.external_kw_count == 0
            && self.cur.first_token_start == Some(self.cur.start)
            && let (Some(rep), Some(expected)) = (&self.spec.replace_import, &self.expected_import)
            && line_text == expected
        {
            self.import_matches += 1;
            self.out.push_str(&format!("import {}\n", rep.to));
            return Ok(());
        }

        if self.cur.external_kw_count > 0 {
            let matched = if clean_line
                && self.cur.external_kw_count == 1
                && self.cur.first_token_start == Some(self.cur.start)
            {
                line_text
                    .strip_prefix("axiom ")
                    .and_then(|rest| self.binding_map.get(rest).copied())
            } else {
                None
            };
            let Some(binding) = matched else {
                return Err(format!(
                    "unexpected external declaration in `{}`: `{}`",
                    self.spec.source,
                    quote(line_text, MAX_DIAG_NAME_BYTES)
                ));
            };
            if !self.seen_bindings.insert(binding.signature.as_str()) {
                return Err(format!(
                    "duplicate external binding in `{}`: `{}`",
                    self.spec.source,
                    quote(&binding.signature, MAX_DIAG_NAME_BYTES)
                ));
            }
            self.out.push_str(&format!(
                "def {} := {}\n",
                binding.signature, binding.target
            ));
            return Ok(());
        }

        self.out.push_str(line_text);
        self.out.push('\n');
        Ok(())
    }

    /// Advances the active line cursor so that `pos` lies within `self.cur`.
    fn advance_to(&mut self, pos: usize) -> Result<(), String> {
        while self.cur.raw_end <= pos {
            self.flush_current()?;
            self.cur = LineCursor::at(self.source, self.cur.raw_end);
        }
        Ok(())
    }

    /// Records a lexical span `(start, end)` against the streaming line cursor,
    /// flushing any lines crossed by multiline constructs in `O(1)` extra space.
    fn record_span(&mut self, start: usize, end: usize, is_comment: bool) -> Result<(), String> {
        if start >= end {
            return Ok(());
        }
        self.advance_to(start)?;
        if is_comment {
            self.cur.has_comment = true;
        }
        if end > self.cur.raw_end {
            self.cur.crossed_end = true;
            self.flush_current()?;
            self.cur = LineCursor::at(self.source, self.cur.raw_end);
            while self.cur.raw_end < end {
                self.cur.crossed_start = true;
                self.cur.crossed_end = true;
                if is_comment {
                    self.cur.has_comment = true;
                }
                self.flush_current()?;
                self.cur = LineCursor::at(self.source, self.cur.raw_end);
            }
            self.cur.crossed_start = true;
            if is_comment {
                self.cur.has_comment = true;
            }
        }
        Ok(())
    }
}

/// The character at `at` as Lean 4.31 reads source text (`\r\n` normalized to
/// `\n`), together with the byte width it spans.
fn lean_char(text: &str, at: usize) -> Option<(char, usize)> {
    let ch = text.get(at..)?.chars().next()?;
    if ch == '\r' && text.as_bytes().get(at + 1) == Some(&b'\n') {
        Some(('\n', 2))
    } else {
        Some((ch, ch.len_utf8()))
    }
}

/// Exact port of Lean 4.31's `finishCommentBlock` (`Lean/Parser/Basic.lean`):
/// steps over the character after `/-` before tracking nested `/-` and `-/`
/// so `/-/- text -/` is one complete comment, not two nested openers.
fn lean_block_comment_end(text: &str, open: usize) -> Option<usize> {
    let third = text.get(open + 2..)?.chars().next()?;
    let bytes = text.as_bytes();
    let mut at = open + 2 + third.len_utf8();
    let mut depth: usize = 1;
    loop {
        let current = *bytes.get(at)?;
        at += 1;
        match current {
            b'-' => {
                let next = *bytes.get(at)?;
                if next == b'/' {
                    at += 1;
                    depth -= 1;
                    if depth == 0 {
                        return Some(at);
                    }
                }
            }
            b'/' if *bytes.get(at)? == b'-' => {
                at += 1;
                depth += 1;
            }
            _ => {}
        }
    }
}

/// Lean 4.31 string/character escape (`quotedCharCoreFn`) after `\`.
fn lean_escape(text: &str, at: usize, in_string: bool) -> Result<usize, &'static str> {
    let (ch, width) = lean_char(text, at).ok_or("unterminated escape sequence")?;
    let hex = |mut pos: usize, digits: usize| {
        for _ in 0..digits {
            match lean_char(text, pos) {
                Some((digit, 1)) if digit.is_ascii_hexdigit() => pos += 1,
                Some(_) => return Err("invalid hexadecimal escape"),
                None => return Err("unterminated escape sequence"),
            }
        }
        Ok(pos)
    };
    match ch {
        '\\' | '"' | '\'' | 'r' | 'n' | 't' => Ok(at + width),
        'x' => hex(at + width, 2),
        'u' => hex(at + width, 4),
        '\n' if in_string => {
            let mut pos = at;
            let mut saw_newline = false;
            loop {
                match lean_char(text, pos) {
                    None => return Err("unterminated string literal"),
                    Some(('\n', _)) if saw_newline => {
                        return Err("unexpected newline in string gap");
                    }
                    Some(('\n', w)) => {
                        saw_newline = true;
                        pos += w;
                    }
                    Some((c, w)) if whitespace(c) => pos += w,
                    Some(_) if saw_newline => return Ok(pos),
                    Some(_) => return Err("invalid string gap"),
                }
            }
        }
        _ => Err("invalid escape sequence"),
    }
}

/// Lean 4.31 string literal (`strLitFnAux`) after the opening `"`.
fn lean_string_end(text: &str, mut at: usize) -> Result<usize, &'static str> {
    loop {
        let (ch, width) = lean_char(text, at).ok_or("unterminated string literal")?;
        at += width;
        match ch {
            '"' => return Ok(at),
            '\\' => at = lean_escape(text, at, true)?,
            _ => {}
        }
    }
}

/// Whether `r` at `at` opens a Lean 4.31 raw string (`r#*"..."#*`).
fn lean_raw_opener(bytes: &[u8], at: usize) -> bool {
    let hashes = bytes[at + 1..].iter().take_while(|&&b| b == b'#').count();
    bytes.get(at + 1 + hashes) == Some(&b'"')
}

/// Lean 4.31 raw string literal (`rawStrLitFnAux`) starting at `r`.
fn lean_raw_string_end(text: &str, start: usize) -> Result<usize, &'static str> {
    let bytes = text.as_bytes();
    let hashes = bytes[start + 1..]
        .iter()
        .take_while(|&&b| b == b'#')
        .count();
    let mut at = start + 1 + hashes + 1;
    loop {
        match bytes.get(at) {
            None => return Err("unterminated raw string literal"),
            Some(b'"') => {
                at += 1;
                if hashes == 0 {
                    return Ok(at);
                }
                let mut closing = 0;
                loop {
                    match bytes.get(at) {
                        None => return Err("unterminated raw string literal"),
                        Some(b'#') => {
                            at += 1;
                            closing += 1;
                            if closing == hashes {
                                return Ok(at);
                            }
                        }
                        Some(b'"') => {
                            at += 1;
                            closing = 0;
                        }
                        Some(_) => {
                            at += 1;
                            break;
                        }
                    }
                }
            }
            Some(_) => at += 1,
        }
    }
}

/// Lean 4.31 character literal (`charLitFnAux`) after the opening `'`.
fn lean_char_lit_end(text: &str, at: usize) -> Result<usize, &'static str> {
    let (ch, width) = lean_char(text, at).ok_or("unterminated character literal")?;
    let mut pos = at + width;
    if ch == '\\' {
        pos = lean_escape(text, pos, false)?;
    }
    match lean_char(text, pos) {
        Some(('\'', w)) => Ok(pos + w),
        _ => Err("unterminated character literal"),
    }
}

/// Lean 4.31 dotted identifier (`identFnAux`), returning
/// `(end, part_count, any_escaped)`.
fn lean_identifier_end(text: &str, mut at: usize) -> Result<(usize, usize, bool), &'static str> {
    let mut parts: usize = 0;
    let mut any_escaped = false;
    loop {
        match lean_char(text, at) {
            Some((c, width)) if id_begin_escape(c) => {
                any_escaped = true;
                let begin = at + width;
                let close = begin
                    + text[begin..]
                        .find(id_end_escape)
                        .ok_or("unterminated escaped identifier")?;
                at = close + text[close..].chars().next().map_or(0, char::len_utf8);
            }
            Some((first, width)) if id_first(first) => {
                at += width;
                at += text[at..]
                    .chars()
                    .take_while(|&c| id_rest(c))
                    .map(char::len_utf8)
                    .sum::<usize>();
            }
            _ => return Err("expected identifier"),
        }
        parts += 1;
        let mut tail = text[at..].chars();
        if tail.next() == Some('.')
            && tail
                .next()
                .is_some_and(|c| id_first(c) || id_begin_escape(c))
        {
            at += 1;
        } else {
            return Ok((at, parts, any_escaped));
        }
    }
}

/// Rewrites `source` in a single streaming Lean 4.31 lexical pass with `O(1)`
/// auxiliary memory, enforcing exact single matches for `replace_import` and
/// every configured `axiom` binding while refusing any missing, duplicate, or
/// unexpected `axiom`/`opaque` declaration and unsupported lexical constructs.
fn rewrite_external_bindings(source: &str, spec: &ExternalBindingSpec) -> Result<String, String> {
    let label = &spec.source;
    if source.contains('\0') {
        return Err(format!("NUL byte in bound source `{label}`"));
    }

    let mut rewriter = BindingRewriter::new(source, spec);
    let bytes = source.as_bytes();
    let mut at = 0;

    while at < bytes.len() {
        let Some((ch, width)) = lean_char(source, at) else {
            break;
        };
        if whitespace(ch) {
            rewriter.advance_to(at)?;
            at += width;
            continue;
        }
        if bytes[at..].starts_with(b"--") {
            let end = bytes[at..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(bytes.len(), |rel| at + rel);
            rewriter.record_span(at, end, true)?;
            at = end;
            continue;
        }
        if bytes[at..].starts_with(b"/-") {
            let end = lean_block_comment_end(source, at)
                .ok_or_else(|| format!("unterminated block comment in bound source `{label}`"))?;
            rewriter.record_span(at, end, true)?;
            at = end;
            continue;
        }

        rewriter.advance_to(at)?;
        rewriter.cur.first_token_start.get_or_insert(at);

        if ch == '"' {
            let end = lean_string_end(source, at + width)
                .map_err(|err| format!("{err} in bound source `{label}`"))?;
            rewriter.record_span(at, end, false)?;
            at = end;
            continue;
        }
        if ch == 'r' && lean_raw_opener(bytes, at) {
            let end = lean_raw_string_end(source, at)
                .map_err(|err| format!("{err} in bound source `{label}`"))?;
            rewriter.record_span(at, end, false)?;
            at = end;
            continue;
        }
        if ch == '!' && bytes.get(at + 1) == Some(&b'"') {
            return Err(format!(
                "unsupported interpolated string literal in bound source `{label}`"
            ));
        }
        if ch == '\'' {
            if bytes.get(at + 1) == Some(&b'\'') {
                at += 2;
                continue;
            }
            let end = lean_char_lit_end(source, at + width)
                .map_err(|err| format!("{err} in bound source `{label}`"))?;
            rewriter.record_span(at, end, false)?;
            at = end;
            continue;
        }
        if ch == '`' {
            let mut name_start = at + 1;
            if bytes.get(name_start) == Some(&b'`') {
                name_start += 1;
            }
            if lean_char(source, name_start)
                .is_some_and(|(next, _)| id_first(next) || id_begin_escape(next))
            {
                let (end, _, _) = lean_identifier_end(source, name_start)
                    .map_err(|err| format!("{err} in bound source `{label}`"))?;
                rewriter.record_span(at, end, false)?;
                at = end;
                continue;
            }
            at += width;
            continue;
        }
        if ch.is_ascii_digit() {
            let end = lean_number_end(source, at)
                .map_err(|err| format!("{err} in bound source `{label}`"))?;
            rewriter.record_span(at, end, false)?;
            at = end;
            continue;
        }
        if id_first(ch) || id_begin_escape(ch) {
            let (end, parts, escaped) = lean_identifier_end(source, at)
                .map_err(|err| format!("{err} in bound source `{label}`"))?;
            if source[at..end].ends_with('!') && bytes.get(end) == Some(&b'"') {
                return Err(format!(
                    "unsupported interpolated string literal in bound source `{label}`"
                ));
            }
            if parts == 1 && !escaped && matches!(&source[at..end], "axiom" | "opaque") {
                rewriter.cur.external_kw_count += 1;
            }
            rewriter.record_span(at, end, false)?;
            at = end;
            continue;
        }
        at += width;
    }

    if !source.is_empty() {
        rewriter.flush_current()?;
    }

    if let Some(rep) = &spec.replace_import
        && rewriter.import_matches != 1
    {
        return Err(format!(
            "bound source `{}`: expected exactly 1 `import {}`, found {}",
            spec.source, rep.from, rewriter.import_matches
        ));
    }
    for binding in &spec.bindings {
        if !rewriter.seen_bindings.contains(binding.signature.as_str()) {
            return Err(format!(
                "bound source `{}` is missing expected axiom `{}`",
                spec.source,
                quote(&binding.signature, MAX_DIAG_NAME_BYTES)
            ));
        }
    }
    Ok(rewriter.out)
}

/// Stages all `bind_externals` entries into a private scratch overlay root,
/// returning the scratch directory and original `(relative_path, text)` pairs
/// for post-compile stability verification.
fn stage_bound_externals(
    repo_root: &Path,
    specs: &[ExternalBindingSpec],
    keep_scratch: bool,
) -> Result<(ScratchDir, Vec<(String, String)>), String> {
    let scratch = ScratchDir::create("merci-verify-bound", keep_scratch)
        .map_err(|e| format!("cannot create bound-externals scratch dir: {e}"))?;
    let mut total_bytes: u64 = 0;
    let mut originals = Vec::with_capacity(specs.len());
    for entry in specs {
        let text = read_repo_file_no_symlink(repo_root, &entry.source)?;
        total_bytes = total_bytes
            .checked_add(text.len() as u64)
            .ok_or_else(|| "bind_externals aggregate byte overflow".to_owned())?;
        if total_bytes > MAX_TOTAL {
            return Err(format!(
                "bind_externals exceeded aggregate byte budget ({MAX_TOTAL} bytes)"
            ));
        }
        let rewritten = rewrite_external_bindings(&text, entry)?;
        let module = ModuleName::new(&entry.module)
            .map_err(|e| format!("invalid bound module `{}`: {e}", entry.module))?;
        let mut dest = scratch.path().to_path_buf();
        let parts: Vec<&str> = module.components().collect();
        let Some((leaf, dirs)) = parts.split_last() else {
            return Err(format!("empty bound module `{}`", entry.module));
        };
        for dir in dirs {
            dest.push(dir);
        }
        fs::create_dir_all(&dest).map_err(|e| format!("{}: {e}", dest.display()))?;
        dest.push(format!("{leaf}.lean"));
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&dest)
            .map_err(|e| format!("cannot create {}: {e}", dest.display()))?;
        file.write_all(rewritten.as_bytes())
            .map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
        originals.push((entry.source.clone(), text));
    }
    Ok((scratch, originals))
}

fn verify_bound_sources_unchanged(
    repo_root: &Path,
    bound_sources: &[(String, String)],
) -> Result<(), String> {
    for (rel, expected) in bound_sources {
        let actual = read_repo_file_no_symlink(repo_root, rel)?;
        if actual != *expected {
            return Err(format!("`{rel}` changed while it was compiled"));
        }
    }
    Ok(())
}

/// Discovers concrete imported module names that are missing from `all`, fall
/// under a component already owned by `all`, and match an `exclude` prefix.
/// Enforces aggregate file, byte, and pending-entry bounds matching the
/// workspace loader so oversized trees fail immediately.
fn discover_excluded_pending(
    host_files: &[HostFiles],
    all: &[ModuleName],
    exclude_names: &[ModuleName],
) -> Result<BTreeSet<ModuleName>, String> {
    discover_excluded_pending_with_limits(
        host_files,
        all,
        exclude_names,
        DiscoveryLimits::default(),
    )
}

fn discover_excluded_pending_with_limits(
    host_files: &[HostFiles],
    all: &[ModuleName],
    exclude_names: &[ModuleName],
    limits: DiscoveryLimits,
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
            if lookups >= limits.max_files {
                return Err(format!(
                    "exclusion discovery exceeded lookup budget ({} lookups)",
                    limits.max_files
                ));
            }
            lookups += 1;
            let remaining = limits.max_total_bytes.saturating_sub(bytes_read);
            let read_limit = MAX_SOURCE.min(remaining);
            let bytes = match files.read(&rel, read_limit) {
                Ok(bytes) => bytes,
                Err(LoadError::TooLarge(_)) if read_limit < MAX_SOURCE => {
                    return Err(format!(
                        "exclusion discovery exceeded aggregate byte budget ({} bytes)",
                        limits.max_total_bytes
                    ));
                }
                Err(_) => continue,
            };
            bytes_read = bytes_read
                .checked_add(bytes.len() as u64)
                .ok_or_else(|| "exclusion discovery byte counter overflow".to_owned())?;
            if bytes_read > limits.max_total_bytes {
                return Err(format!(
                    "exclusion discovery exceeded aggregate byte budget ({} bytes)",
                    limits.max_total_bytes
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
                    if pending.len() >= limits.max_pending_entries {
                        return Err(format!(
                            "exclusion discovery exceeded pending entry budget ({} entries)",
                            limits.max_pending_entries
                        ));
                    }
                    let next_bytes = pending_bytes
                        .checked_add(import.as_str().len() as u64)
                        .ok_or_else(|| "exclusion discovery pending byte overflow".to_owned())?;
                    if next_bytes > limits.max_pending_bytes {
                        return Err(format!(
                            "exclusion discovery exceeded pending byte budget ({} bytes)",
                            limits.max_pending_bytes
                        ));
                    }
                    pending_bytes = next_bytes;
                    let _ = pending.insert(import.clone());
                }
            }
            // If two roots provide the same module, `index.close` refuses it as
            // ambiguous; reading one provider here avoids multiplying reads by roots.
            break;
        }
    }
    Ok(pending)
}

/// Ensures the re-closed post-exclusion `set` matches the exact non-excluded
/// members and source bytes observed in `full`, preventing a concurrent edit
/// between the two reads from reintroducing an excluded module or import.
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

/// Opens `spec.roots`, indexes `.lean` files, applies `all`/`modules`/`exclude`,
/// validates theorem-probe module names early, and closes into one canonical
/// topological [`ModuleSet`].
fn plan_set(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanModulesSpec,
    keep_scratch: bool,
) -> Result<PlannedSet, VerifyError> {
    validate_spec(suite_name, spec)?;
    let fail = |detail: String| VerifyError::LeanModulesFailed {
        suite: suite_name.to_owned(),
        detail,
    };

    let mut root_dirs =
        Vec::with_capacity(spec.roots.len() + usize::from(!spec.bind_externals.is_empty()));
    let mut lock_roots = Vec::with_capacity(spec.roots.len());
    let mut root_labels: Vec<&str> = Vec::with_capacity(spec.roots.len() + 1);
    let mut seen_canonical = BTreeSet::new();
    for rel in &spec.roots {
        let canonical = open_repo_dir(repo_root, rel).map_err(&fail)?;
        if !seen_canonical.insert(canonical.clone()) {
            return Err(fail(format!(
                "source root `{}` resolves to the same directory as another root",
                quote(rel, MAX_DIAG_NAME_BYTES)
            )));
        }
        lock_roots.push(repo_root.join(rel));
        root_dirs.push(canonical);
        root_labels.push(rel.as_str());
    }
    // Hold shared advisory leases bound directly to the canonical roots we
    // will index (plus lexical `proofs/` and `lean/` owner ancestors).
    let lock_pairs: Vec<(&Path, &Path)> = lock_roots
        .iter()
        .map(PathBuf::as_path)
        .zip(root_dirs.iter().map(PathBuf::as_path))
        .collect();
    let snapshot = read_snapshots_bound(&lock_pairs)
        .map_err(|e| fail(format!("cannot lock proof roots: {e}")))?;

    let (bound_scratch, bound_sources) = if spec.bind_externals.is_empty() {
        (None, Vec::new())
    } else {
        let (scratch, originals) =
            stage_bound_externals(repo_root, &spec.bind_externals, keep_scratch).map_err(&fail)?;
        root_dirs.push(scratch.path().to_path_buf());
        root_labels.push(BOUND_ROOT_LABEL);
        (Some(scratch), originals)
    };

    let host_files: Vec<HostFiles> = root_dirs
        .iter()
        .map(|dir| HostFiles::open(dir).map_err(|e| fail(e.to_string())))
        .collect::<Result<_, _>>()?;
    let indexed_roots: Vec<(&str, &HostFiles)> = root_labels.into_iter().zip(&host_files).collect();
    let index = SourceRoots::index(&indexed_roots).map_err(|e| fail(e.to_string()))?;

    let (set, excluded, anchors) = if spec.all {
        let all: Vec<ModuleName> = index.modules().cloned().collect();
        if all.is_empty() {
            return Err(fail(
                "no Lean modules found under configured roots".to_owned(),
            ));
        }
        if spec.exclude.is_empty() {
            let set = index
                .close(&all, &BTreeSet::new())
                .map_err(|e| fail(e.to_string()))?;
            (set, Vec::new(), BTreeSet::new())
        } else {
            let exclude_names: Vec<ModuleName> = spec
                .exclude
                .iter()
                .map(|m| {
                    ModuleName::new(m).map_err(|e| fail(format!("invalid exclude `{m}`: {e}")))
                })
                .collect::<Result<_, _>>()?;
            let pending =
                discover_excluded_pending(&host_files, &all, &exclude_names).map_err(&fail)?;
            let full = index
                .close(&all, &pending)
                .map_err(|e| fail(e.to_string()))?;
            let mut seeds = Vec::new();
            for ex in &exclude_names {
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
                    return Err(fail(format!(
                        "excluded module {} matched no indexed module or external import",
                        ex.quoted()
                    )));
                }
            }
            let excluded_ids: BTreeSet<MemberId> = full.dependents(&seeds).into_iter().collect();
            let excluded: Vec<ModuleName> = full
                .members()
                .iter()
                .filter(|member| {
                    full.position(member.name())
                        .is_some_and(|id| excluded_ids.contains(&id))
                })
                .map(|member| member.name().clone())
                .collect();
            let remaining: Vec<ModuleName> = all
                .into_iter()
                .filter(|name| {
                    full.position(name)
                        .is_none_or(|id| !excluded_ids.contains(&id))
                })
                .collect();
            if remaining.is_empty() {
                return Err(fail(
                    "all indexed Lean modules were excluded by `exclude`".to_owned(),
                ));
            }
            let set = index
                .close(&remaining, &BTreeSet::new())
                .map_err(|e| fail(e.to_string()))?;
            verify_exclusion_snapshot(&full, &excluded_ids, &remaining, &exclude_names, &set)
                .map_err(&fail)?;
            (set, excluded, BTreeSet::new())
        }
    } else {
        let entries: Vec<ModuleName> = spec
            .modules
            .iter()
            .map(|m| ModuleName::new(m).map_err(|e| fail(format!("invalid module `{m}`: {e}"))))
            .collect::<Result<_, _>>()?;
        let set = index
            .close(&entries, &BTreeSet::new())
            .map_err(|e| fail(e.to_string()))?;
        let anchors: BTreeSet<ModuleName> = entries.into_iter().collect();
        (set, Vec::new(), anchors)
    };
    if set.is_empty() {
        return Err(fail("module closure is empty".to_owned()));
    }
    let (boundary_policy_source, boundary_audit) = if let Some(policy_rel) = &spec.boundary_policy {
        let has_anchors = !spec.all;
        let (text, summary) =
            check_boundary_policy(repo_root, policy_rel, &set, &anchors, has_anchors)
                .map_err(&fail)?;
        (Some((policy_rel.clone(), text)), Some(summary))
    } else {
        (None, None)
    };
    if !spec.theorems.is_empty() {
        // Validate LeanModule spelling upfront so both `verify plan` and
        // `verify run` fail before invoking Lean on unsupported module names.
        for member in set.members() {
            LeanModule::new(member.name().as_str()).map_err(|error| {
                fail(format!(
                    "theorem probing requires ASCII PascalCase module names; {} cannot be probed: {error}",
                    member.name().quoted()
                ))
            })?;
        }
    }
    Ok(PlannedSet {
        root_dirs,
        set,
        excluded,
        bound_sources,
        boundary_policy_source,
        boundary_audit,
        _bound_scratch: bound_scratch,
        _snapshot: snapshot,
    })
}

/// Computes the exact set of external imports required by `set`, including
/// `Lean` whenever theorem probing is enabled.
fn required_external_imports(set: &ModuleSet, has_theorems: bool) -> BTreeSet<ModuleName> {
    let mut external: BTreeSet<ModuleName> = set.external().into_iter().cloned().collect();
    if has_theorems {
        external.insert(ModuleName::new("Lean").expect("constant module name"));
    }
    external
}

/// Validates a [`super::LeanBoundarySpec`] at both manifest parse time and the
/// execution boundary.
pub(super) fn validate_boundary_spec(
    suite: &str,
    spec: &super::LeanBoundarySpec,
) -> Result<(), VerifyError> {
    match (&spec.workspace, spec.roots.is_empty()) {
        (Some(workspace), true) => {
            validate_lean_relative_path(
                workspace,
                &format!("suite.{suite}.lean_boundary.workspace"),
            )?;
            if spec.all || !spec.modules.is_empty() || !spec.exclude.is_empty() {
                return Err(VerifyError::InvalidManifest(format!(
                    "suite `{suite}`: lean_boundary with `workspace` cannot set `all`, `modules`, or `exclude`"
                )));
            }
            if let Some(policy) = &spec.policy {
                validate_lean_relative_path(
                    policy,
                    &format!("suite.{suite}.lean_boundary.policy"),
                )?;
            }
            Ok(())
        }
        (None, false) => {
            let Some(policy) = &spec.policy else {
                return Err(VerifyError::InvalidManifest(format!(
                    "suite `{suite}`: lean_boundary with `roots` requires `policy`"
                )));
            };
            let synthetic = LeanModulesSpec {
                roots: spec.roots.clone(),
                modules: spec.modules.clone(),
                all: spec.all,
                exclude: spec.exclude.clone(),
                theorems: Vec::new(),
                warnings_as_errors: true,
                toolchain: None,
                host: None,
                bind_externals: Vec::new(),
                boundary_policy: Some(policy.clone()),
            };
            validate_spec_in_section(suite, "lean_boundary", "policy", &synthetic)
        }
        (Some(_), false) => Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: lean_boundary cannot set both `workspace` and `roots`"
        ))),
        (None, true) => Err(VerifyError::InvalidManifest(format!(
            "suite `{suite}`: lean_boundary must set either `workspace` or non-empty `roots`"
        ))),
    }
}

/// Evaluates a Lake-less `lean_boundary` check over `spec.roots` and returns
/// its verified [`LeanBoundaryPlan`].
pub(super) fn plan_roots_boundary(
    suite_name: &str,
    repo_root: &Path,
    spec: &super::LeanBoundarySpec,
) -> Result<LeanBoundaryPlan, VerifyError> {
    validate_boundary_spec(suite_name, spec)?;
    let synthetic = LeanModulesSpec {
        roots: spec.roots.clone(),
        modules: spec.modules.clone(),
        all: spec.all,
        exclude: spec.exclude.clone(),
        theorems: Vec::new(),
        warnings_as_errors: true,
        toolchain: None,
        host: None,
        bind_externals: Vec::new(),
        boundary_policy: spec.policy.clone(),
    };
    let PlannedSet {
        set,
        excluded,
        boundary_audit,
        ..
    } = plan_set(suite_name, repo_root, &synthetic, false).map_err(|err| match err {
        VerifyError::LeanModulesFailed { suite, detail } => {
            VerifyError::LeanBoundaryFailed { suite, detail }
        }
        other => other,
    })?;
    let boundary_audit = boundary_audit.ok_or_else(|| VerifyError::LeanBoundaryFailed {
        suite: suite_name.to_owned(),
        detail: "boundary policy summary missing after Lake-less boundary audit".to_owned(),
    })?;
    let modules = set
        .members()
        .iter()
        .map(|member| PlannedLeanModule {
            name: member.name().as_str().to_owned(),
            root: set.roots()[member.root()].clone(),
            path: member.path().to_owned(),
        })
        .collect();
    Ok(LeanBoundaryPlan {
        suite: suite_name.to_owned(),
        workspace: None,
        roots: set.roots().to_vec(),
        modules,
        excluded: excluded
            .into_iter()
            .map(|name| name.as_str().to_owned())
            .collect(),
        boundary_audit,
    })
}

/// Builds a serializable [`LeanModulesPlan`] without invoking Lean.
pub(super) fn plan(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanModulesSpec,
) -> Result<LeanModulesPlan, VerifyError> {
    let PlannedSet {
        set,
        excluded,
        boundary_audit,
        ..
    } = plan_set(suite_name, repo_root, spec, false)?;
    let external = required_external_imports(&set, !spec.theorems.is_empty());
    let external_imports: Vec<String> = external
        .iter()
        .map(|name| name.as_str().to_owned())
        .collect();
    let external_roots: Vec<String> = external
        .iter()
        .map(|name| name.root().to_owned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let modules = set
        .members()
        .iter()
        .map(|member| PlannedLeanModule {
            name: member.name().as_str().to_owned(),
            root: set.roots()[member.root()].clone(),
            path: member.path().to_owned(),
        })
        .collect();
    Ok(LeanModulesPlan {
        suite: suite_name.to_owned(),
        roots: set.roots().to_vec(),
        modules,
        excluded: excluded
            .into_iter()
            .map(|name| name.as_str().to_owned())
            .collect(),
        external_imports,
        external_roots,
        theorems: spec.theorems.clone(),
        boundary_policy: spec.boundary_policy.clone(),
        boundary_audit,
    })
}

/// Runs a `lean_modules` check, validating the spec at the execution boundary
/// and resolving the Lean compiler unless a test override is supplied.
pub(super) fn run(
    suite_name: &str,
    repo_root: &Path,
    spec: &LeanModulesSpec,
    options: &VerifyOptions,
    compiler_override: Option<&ResolvedLean>,
) -> Result<LeanModulesOutcome, VerifyError> {
    let PlannedSet {
        root_dirs,
        set,
        excluded: _,
        bound_sources,
        boundary_policy_source,
        boundary_audit,
        _bound_scratch,
        _snapshot,
    } = plan_set(suite_name, repo_root, spec, options.keep_scratch)?;

    let fail = |detail: String| VerifyError::LeanModulesFailed {
        suite: suite_name.to_owned(),
        detail,
    };

    let owned_resolved;
    let resolved = match compiler_override {
        Some(compiler) => compiler,
        None => {
            owned_resolved = resolve_compiler(repo_root, spec, options).map_err(&fail)?;
            &owned_resolved
        }
    };

    verify_external_imports(
        &set,
        &resolved.search,
        &resolved.sysroot_entries,
        !spec.theorems.is_empty(),
    )
    .map_err(&fail)?;

    let scratch = ScratchDir::create("merci-verify-lean-modules", options.keep_scratch)
        .map_err(|e| fail(e.to_string()))?;
    let out = scratch.path().join("out");
    let out_str = validate_search_entry(&out, "scratch output directory").map_err(&fail)?;
    let root_slices: Vec<&Path> = root_dirs.iter().map(PathBuf::as_path).collect();
    let compiler = Compiler {
        lean: &resolved.lean,
        search: &resolved.search,
    };
    let build_options = BuildOptions {
        jobs: lean_jobs(),
        timeout: LAKE_TIMEOUT,
        warnings_as_errors: spec.warnings_as_errors,
        keep_going: false,
    };
    let (build, cache_summary) = if let Some(cache_dir) = &options.lean_cache {
        let env_before =
            compute_cache_environment(&set, resolved, scratch.path()).map_err(&fail)?;
        let cache = lean_build::BuildCache {
            dir: cache_dir.clone(),
            environment_digest: env_before.digest,
            verified_pure_externals: env_before.verified_pure_externals,
        };
        let build = lean_build::compile_cached(
            &set,
            &root_slices,
            &compiler,
            &out,
            None,
            &build_options,
            &cache,
            || compute_cache_environment(&set, resolved, scratch.path()).map(|env| env.digest),
            |_, text| last(&text, MAX_OUTPUT_LINES, MAX_OUTPUT_BYTES),
        )
        .map_err(|e| fail(e.to_string()))?;
        let stats = build.cache_stats();
        (
            build,
            Some(LeanCacheSummary {
                hits: stats.hits,
                misses: stats.misses,
                bypassed: stats.bypassed,
                external_oleans: env_before.hashed_oleans,
            }),
        )
    } else {
        let build = lean_build::compile(
            &set,
            &root_slices,
            &compiler,
            &out,
            None,
            &build_options,
            |_, text| last(&text, MAX_OUTPUT_LINES, MAX_OUTPUT_BYTES),
        )
        .map_err(|e| fail(e.to_string()))?;
        (build, None)
    };

    if let Some((at, unit)) = build.failure() {
        let member = &set.members()[at];
        let detail = match unit {
            Unit::Rejected(output) if output.trim().is_empty() => {
                format!("{} ({}) failed", member.name().quoted(), member.path())
            }
            Unit::Rejected(output) => {
                format!(
                    "{} ({}) failed:\n{}",
                    member.name().quoted(),
                    member.path(),
                    output.trim()
                )
            }
            Unit::Unfinished(reason) => {
                format!(
                    "{} ({}) did not finish: {reason}",
                    member.name().quoted(),
                    member.path()
                )
            }
            Unit::Compiled(_) | Unit::Blocked | Unit::Skipped => {
                format!(
                    "{} ({}) did not compile",
                    member.name().quoted(),
                    member.path()
                )
            }
        };
        return Err(fail(detail));
    }
    if !build.passed() {
        return Err(fail("one or more Lean modules did not compile".to_owned()));
    }
    verify_bound_sources_unchanged(repo_root, &bound_sources).map_err(&fail)?;
    verify_policy_unchanged(repo_root, boundary_policy_source.as_ref()).map_err(&fail)?;
    let (modules, bundle_sha256) = hash_compiled_bundle(&out, &set).map_err(&fail)?;
    let theorems = if spec.theorems.is_empty() {
        Vec::new()
    } else {
        let verified = verify_theorems(&set, &spec.theorems, resolved, scratch.path(), out_str)
            .map_err(&fail)?;
        let (_, post_bundle_sha256) = hash_compiled_bundle(&out, &set).map_err(&fail)?;
        if post_bundle_sha256 != bundle_sha256 {
            return Err(fail(
                "compiled `.olean` outputs changed during theorem axiom probing".to_owned(),
            ));
        }
        verified
    };
    Ok(LeanModulesOutcome {
        bundle_sha256,
        modules,
        theorems,
        boundary_audit,
        cache: cache_summary,
    })
}

fn hash_regular_file_streaming(
    mut file: fs::File,
    limit: u64,
    label: &str,
) -> Result<String, String> {
    use sha2::{Digest as _, Sha256};

    let meta = file
        .metadata()
        .map_err(|err| format!("cannot inspect `{label}`: {err}"))?;
    if !meta.file_type().is_file() {
        return Err(format!("`{label}` is not a regular file"));
    }
    if meta.len() > limit {
        return Err(format!("`{label}` exceeds maximum size of {limit} bytes"));
    }
    let mut hasher = Sha256::new();
    let mut buf = [0_u8; 8192];
    let mut total: u64 = 0;
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|err| format!("cannot read `{label}`: {err}"))?;
        if n == 0 {
            break;
        }
        total = total
            .checked_add(n as u64)
            .ok_or_else(|| format!("`{label}` byte counter overflow"))?;
        if total > limit {
            return Err(format!("`{label}` exceeds maximum size of {limit} bytes"));
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

fn hash_olean_no_symlink(out_dir: &Path, rel_olean: &Path) -> Result<String, String> {
    let label = quote(&rel_olean.to_string_lossy(), MAX_DIAG_NAME_BYTES);
    let comps: Vec<_> = rel_olean.components().collect();
    let Some((Component::Normal(file_part), dir_comps)) = comps.split_last() else {
        return Err(format!("invalid compiled olean path `{label}`"));
    };
    for comp in dir_comps {
        if !matches!(comp, Component::Normal(_)) {
            return Err(format!("invalid compiled olean path `{label}`"));
        }
    }

    #[cfg(unix)]
    {
        use nix::errno::Errno;
        use nix::fcntl::{AtFlags, OFlag, open, openat};
        use nix::sys::stat::{Mode, SFlag, fstatat};

        let mut dir_fd = open(
            out_dir,
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|err| match err {
            Errno::ELOOP | Errno::EMLINK => {
                "refusing symbolic link for compiled output root".to_owned()
            }
            Errno::ENOTDIR
                if fs::symlink_metadata(out_dir)
                    .is_ok_and(|meta| meta.file_type().is_symlink()) =>
            {
                "refusing symbolic link for compiled output root".to_owned()
            }
            other => format!("cannot open output directory: {other}"),
        })?;
        for comp in dir_comps {
            let Component::Normal(part) = comp else {
                unreachable!("validated above");
            };
            dir_fd = openat(
                &dir_fd,
                *part,
                OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
                Mode::empty(),
            )
            .map_err(|err| match err {
                Errno::ELOOP | Errno::EMLINK => {
                    format!("refusing symbolic link in compiled output `{label}`")
                }
                Errno::ENOTDIR => {
                    let is_link =
                        fstatat(&dir_fd, *part, AtFlags::AT_SYMLINK_NOFOLLOW).is_ok_and(|st| {
                            SFlag::from_bits_truncate(st.st_mode) & SFlag::S_IFMT == SFlag::S_IFLNK
                        });
                    if is_link {
                        format!("refusing symbolic link in compiled output `{label}`")
                    } else {
                        format!("compiled output path component is not a directory for `{label}`")
                    }
                }
                other => format!("cannot open compiled output directory for `{label}`: {other}"),
            })?;
        }
        let fd = openat(
            &dir_fd,
            *file_part,
            OFlag::O_RDONLY | OFlag::O_NONBLOCK | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|err| match err {
            Errno::ELOOP | Errno::EMLINK => {
                format!("refusing symbolic link for compiled output `{label}`")
            }
            Errno::ENOENT => format!("missing compiled output `{label}`"),
            other => format!("cannot open compiled output `{label}`: {other}"),
        })?;
        hash_regular_file_streaming(fs::File::from(fd), MAX_OLEAN_BYTES, &label)
    }

    #[cfg(not(unix))]
    {
        let root_meta = fs::symlink_metadata(out_dir)
            .map_err(|err| format!("cannot inspect output directory: {err}"))?;
        if root_meta.file_type().is_symlink() {
            return Err("refusing symbolic link for compiled output root".to_owned());
        }
        if !root_meta.is_dir() {
            return Err("compiled output root is not a directory".to_owned());
        }
        let mut path = out_dir.to_path_buf();
        for comp in dir_comps {
            let Component::Normal(part) = comp else {
                unreachable!("validated above");
            };
            path.push(part);
            let meta = fs::symlink_metadata(&path)
                .map_err(|err| format!("cannot inspect compiled output `{label}`: {err}"))?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(format!("invalid compiled output directory for `{label}`"));
            }
        }
        path.push(file_part);
        let meta = fs::symlink_metadata(&path)
            .map_err(|err| format!("cannot inspect compiled output `{label}`: {err}"))?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!("invalid compiled output `{label}`"));
        }
        let file = fs::File::open(&path)
            .map_err(|err| format!("cannot open compiled output `{label}`: {err}"))?;
        hash_regular_file_streaming(file, MAX_OLEAN_BYTES, &label)
    }
}

fn hash_compiled_bundle(
    out_dir: &Path,
    set: &ModuleSet,
) -> Result<(Vec<CompiledLeanModule>, String), String> {
    use sha2::{Digest as _, Sha256};

    let mut modules = Vec::with_capacity(set.len());
    let mut bundle = Sha256::new();
    bundle.update(b"merci.lean_modules.bundle.v1\n");
    for member in set.members() {
        let rel_olean = Path::new(member.path()).with_extension("olean");
        let olean_sha256 = hash_olean_no_symlink(out_dir, &rel_olean)?;
        let source_sha256 = wills::Sha256::of(member.text().as_bytes()).to_string();
        let name = member.name().as_str().to_owned();
        bundle.update(name.as_bytes());
        bundle.update(b"\0");
        bundle.update(source_sha256.as_bytes());
        bundle.update(b"\0");
        bundle.update(olean_sha256.as_bytes());
        bundle.update(b"\n");
        modules.push(CompiledLeanModule {
            name,
            root: set.roots()[member.root()].clone(),
            path: member.path().to_owned(),
            source_sha256,
            olean_sha256,
        });
    }
    Ok((modules, format!("{:x}", bundle.finalize())))
}

const DEPS_PROBE_PREFIX: &str = "merci-verify-deps ";
const MAX_EXTERNAL_OLEANS: usize = 16_384;

const EXTERNAL_DEPS_PRELUDE: &str = r#"import Lean

namespace MerciVerifyDeps
open Lean

private def underAny (path : String) (prefixes : Array String) : Bool :=
  prefixes.any fun p =>
    path == p || path.startsWith (p ++ "/") || path.startsWith (p ++ "\\")

private def isPureExtension (ext : Name) : Bool :=
  match ext.toString with
  | "reducibilityCore"
  | "recExt"
  | "symbolFrequency"
  | "sineQueNon"
  | "Lean.auxRecExt"
  | "Lean.noConfusionExt"
  | "Lean.protectedExt"
  | "Lean.deprecatedModuleExt"
  | "Lean.indirectModUseExt"
  | "Lean.backwardDefeqAttr"
  | "Lean.defeqAttr"
  | "Lean.projectionFnInfoExt"
  | "Lean.declRangeExt"
  | "Lean.docStringExt"
  | "Lean.Compiler.inlineAttrs"
  | "Lean.Compiler.specializeAttr"
  | "Lean.IR.declMapExt"
  | "Lean.Compiler.LCNF.baseExt"
  | "Lean.Compiler.LCNF.monoExt"
  | "Lean.Compiler.LCNF.impureSigExt"
  | "Lean.Compiler.LCNF.specExtension"
  | "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"
  | "Lean.Meta.instanceExtension"
  | "Lean.Meta.congrKindsExt"
  | "Lean.Meta.simpExtension"
  | "Lean.Meta.funIndInfoExt"
  | "Lean.Meta.Grind.grindExt"
  | "Lean.Meta.Rfl.reflExt"
  | "Lean.Meta.Match.Extension.extension"
  | "Lean.Elab.Structural.eqnInfoExt"
  | "_private.Lean.Namespace.0.Lean.namespacesExt"
  | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
  | "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"
  | "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"
  | "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt"
  | "_private.Lean.Structure.0.Lean.structureExt"
  | "_private.Lean.ExtraModUses.0.Lean.extraModUses" => true
  | _ => false

private def isEffectConst (n : Name) : Bool :=
  match n.getRoot with
  | .str .anonymous "IO" | .str .anonymous "EIO" | .str .anonymous "BaseIO" | .str .anonymous "EST" => true
  | .str .anonymous "Lean" => true
  | _ => false

private def isModulePartPure (data : ModuleData) : Bool :=
  data.entries.all (fun (ext, arr) => arr.isEmpty || isPureExtension ext) &&
  data.constants.all fun c =>
    !(c.type.getUsedConstants.any isEffectConst) &&
    match c.value? with
    | some v => !(v.getUsedConstants.any isEffectConst)
    | none => true

def walk (roots : Array Name) (sysPrefixes : Array String) : IO Unit := do
  let sys ← findSysroot
  initSearchPath sys
  let sysLib := (sys / "lib" / "lean").toString
  let allSys := sysPrefixes.push sysLib
  let mut queue := roots
  let mut seen : NameSet := {}
  let mut idx := 0
  let mut reported : Nat := 0
  while idx < queue.size do
    let m := queue[idx]!
    idx := idx + 1
    if seen.contains m then
      continue
    seen := seen.insert m
    let p ← findOLean m
    let ps := p.toString
    let isSys := underAny ps allSys
    let pServer : System.FilePath := ps ++ ".server"
    let pPrivate : System.FilePath := ps ++ ".private"
    let pIr : System.FilePath := p.withExtension "ir"
    let hasServer ← pServer.pathExists
    let hasPrivate ← pPrivate.pathExists
    let hasIr ← pIr.pathExists
    let mut imps : Array Json := #[]
    let mut impSeen : NameSet := {}
    let mut pureMod := false
    if isSys then
      let (data, _) ← readModuleData p
      for imp in data.imports do
        if !impSeen.contains imp.module then
          impSeen := impSeen.insert imp.module
          imps := imps.push (toJson imp.module.toString)
        if !seen.contains imp.module then
          queue := queue.push imp.module
    else
      if hasPrivate && !hasServer then
        throw <| IO.userError s!"orphaned private module artifact without .server: {pPrivate}"
      let mut oleanParts : Array System.FilePath := #[p]
      if hasServer then
        oleanParts := oleanParts.push pServer
        if hasPrivate then
          oleanParts := oleanParts.push pPrivate
      let parts ← readModuleDataParts oleanParts
      let mut allPure := true
      for (data, _) in parts do
        for imp in data.imports do
          if !impSeen.contains imp.module then
            impSeen := impSeen.insert imp.module
            imps := imps.push (toJson imp.module.toString)
          if !seen.contains imp.module then
            queue := queue.push imp.module
        if allPure && !isModulePartPure data then
          allPure := false
      if hasIr then
        let (irData, _) ← readModuleData pIr
        for imp in irData.imports do
          if !impSeen.contains imp.module then
            impSeen := impSeen.insert imp.module
            imps := imps.push (toJson imp.module.toString)
          if !seen.contains imp.module then
            queue := queue.push imp.module
        if allPure && !isModulePartPure irData then
          allPure := false
      pureMod := allPure
    reported := reported + 1
    let json := Json.mkObj [
      ("kind", toJson "olean"),
      ("module", toJson m.toString),
      ("path", toJson ps),
      ("imports", Json.arr imps),
      ("sysroot", toJson isSys),
      ("pure", toJson pureMod)]
    IO.println s!"merci-verify-deps {json.compress}"
  let done := Json.mkObj [
    ("kind", toJson "done"),
    ("count", toJson reported)]
  IO.println s!"merci-verify-deps {done.compress}"

end MerciVerifyDeps
"#;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum DepsRecord {
    Olean {
        module: String,
        path: String,
        #[serde(default)]
        imports: Vec<String>,
        #[serde(default)]
        sysroot: bool,
        #[serde(default)]
        pure: bool,
    },
    Done {
        count: usize,
    },
}

struct ReportedExternalDep {
    path: String,
    imports: Vec<String>,
    sysroot: bool,
    pure: bool,
}

struct CacheEnvironment {
    digest: wills::Sha256,
    hashed_oleans: usize,
    verified_pure_externals: BTreeSet<ModuleName>,
}

fn lean_name_expr(module: &ModuleName) -> Result<String, String> {
    let mut expr = "Lean.Name.anonymous".to_owned();
    for component in module.components() {
        let lit = serde_json::to_string(component)
            .map_err(|e| format!("cannot encode module component: {e}"))?;
        expr = format!("Lean.Name.str ({expr}) {lit}");
    }
    Ok(expr)
}

fn build_external_deps_probe(
    roots: &[&ModuleName],
    sysroot_entries: &BTreeSet<PathBuf>,
) -> Result<String, String> {
    let mut probe = EXTERNAL_DEPS_PRELUDE.to_owned();
    let root_exprs: Vec<String> = roots
        .iter()
        .map(|module| lean_name_expr(module))
        .collect::<Result<Vec<_>, _>>()?;
    let sys_exprs: Vec<String> = sysroot_entries
        .iter()
        .map(|dir| {
            let trimmed = dir.to_string_lossy();
            let trimmed = trimmed.trim_end_matches(['/', '\\']);
            serde_json::to_string(trimmed).map_err(|e| format!("cannot encode sysroot path: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    probe.push_str(&format!(
        "#eval MerciVerifyDeps.walk #[{}] #[{}]\n",
        root_exprs.join(", "),
        sys_exprs.join(", "),
    ));
    Ok(probe)
}

fn strip_deps_line(line: &str) -> Option<&str> {
    let body = if let Some(rest) = line.strip_prefix("ExternalDeps.lean:") {
        let (line_no, rest) = rest.split_once(':')?;
        let (col_no, rest) = rest.split_once(": info: ")?;
        if line_no.is_empty()
            || !line_no.bytes().all(|b| b.is_ascii_digit())
            || col_no.is_empty()
            || !col_no.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        rest
    } else {
        line
    };
    body.strip_prefix(DEPS_PROBE_PREFIX)
}

fn parse_external_deps_stdout(
    stdout: &str,
    required_roots: &[ModuleName],
) -> Result<BTreeMap<String, ReportedExternalDep>, String> {
    let mut reported: BTreeMap<String, ReportedExternalDep> = BTreeMap::new();
    let mut done_count: Option<usize> = None;

    for line in stdout.lines() {
        let Some(payload) = strip_deps_line(line) else {
            continue;
        };
        let record: DepsRecord = serde_json::from_str(payload)
            .map_err(|e| bound_diagnostic(format!("malformed external deps record: {e}")))?;
        match record {
            DepsRecord::Olean {
                module,
                path,
                imports,
                sysroot,
                pure,
            } => {
                if reported.len() >= MAX_EXTERNAL_OLEANS {
                    return Err(format!(
                        "external dependency closure exceeds {MAX_EXTERNAL_OLEANS} modules"
                    ));
                }
                let entry = ReportedExternalDep {
                    path,
                    imports,
                    sysroot,
                    pure,
                };
                if reported.insert(module.clone(), entry).is_some() {
                    return Err(format!(
                        "duplicate external dependency report for `{}`",
                        quote(&module, MAX_DIAG_NAME_BYTES)
                    ));
                }
            }
            DepsRecord::Done { count } => {
                if done_count.is_some() {
                    return Err("duplicate external deps completion sentinel".to_owned());
                }
                done_count = Some(count);
            }
        }
    }

    let Some(expected_count) = done_count else {
        return Err("external dependency probe did not emit completion sentinel".to_owned());
    };
    if reported.len() != expected_count {
        return Err(format!(
            "external dependency probe reported {} module(s), sentinel declared {expected_count}",
            reported.len()
        ));
    }
    for root in required_roots {
        if !reported.contains_key(root.as_str()) {
            return Err(format!(
                "external dependency probe omitted required external import {}",
                root.quoted()
            ));
        }
    }
    Ok(reported)
}

fn is_builtin_core_module(module: &str) -> bool {
    matches!(module.split('.').next(), Some("Init" | "Std"))
}

/// Computes the subset of direct external imports in `direct_externals` whose
/// entire transitive dependency closure in `reported` is verified free of
/// compile-time effects.
fn compute_verified_pure_externals(
    direct_externals: &[ModuleName],
    reported: &BTreeMap<String, ReportedExternalDep>,
) -> BTreeSet<ModuleName> {
    let mut verified = BTreeSet::new();
    for ext in direct_externals {
        let mut stack = vec![ext.as_str()];
        let mut seen = BTreeSet::new();
        let mut all_pure = true;
        while let Some(name) = stack.pop() {
            if !seen.insert(name) {
                continue;
            }
            let Some(dep) = reported.get(name) else {
                all_pure = false;
                break;
            };
            if dep.sysroot {
                if !is_builtin_core_module(name) {
                    all_pure = false;
                    break;
                }
            } else if !dep.pure {
                all_pure = false;
                break;
            }
            for imp in &dep.imports {
                stack.push(imp.as_str());
            }
        }
        if all_pure {
            let _ = verified.insert(ext.clone());
        }
    }
    verified
}

fn hash_optional_rel_no_symlink(root: &Path, rel: &Path) -> Result<Option<String>, String> {
    match fs::symlink_metadata(root.join(rel)) {
        Ok(_) => hash_olean_no_symlink(root, rel).map(Some),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!(
            "cannot inspect external artifact `{}`: {err}",
            rel.display()
        )),
    }
}

fn hash_optional_sibling_no_symlink(
    root: &Path,
    rel_olean: &Path,
    suffix: &str,
) -> Result<Option<String>, String> {
    let mut raw = rel_olean.as_os_str().to_os_string();
    raw.push(suffix);
    hash_optional_rel_no_symlink(root, &PathBuf::from(raw))
}

/// Recursively collects regular files below `root` without following symlinks,
/// failing closed on any directory enumeration error.
fn collect_sysroot_files_no_symlink(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(rel_dir) = pending.pop() {
        let abs_dir = if rel_dir.as_os_str().is_empty() {
            root.to_path_buf()
        } else {
            root.join(&rel_dir)
        };
        let entries = fs::read_dir(&abs_dir)
            .map_err(|e| format!("cannot read sysroot directory {}: {e}", abs_dir.display()))?;
        for entry in entries {
            let entry = entry
                .map_err(|e| format!("cannot read sysroot entry in {}: {e}", abs_dir.display()))?;
            let kind = entry.file_type().map_err(|e| {
                format!("cannot inspect sysroot entry in {}: {e}", abs_dir.display())
            })?;
            let rel = rel_dir.join(entry.file_name());
            if kind.is_symlink() {
                continue;
            }
            if kind.is_dir() {
                pending.push(rel);
            } else if kind.is_file() {
                files.push(rel);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn update_env_len_prefixed(hasher: &mut sha2::Sha256, bytes: &[u8]) {
    use sha2::Digest as _;
    hasher.update((bytes.len() as u64).to_be_bytes());
    hasher.update(bytes);
}

fn update_env_opt_str(hasher: &mut sha2::Sha256, value: Option<&str>) {
    use sha2::Digest as _;
    match value {
        Some(text) => {
            hasher.update([1]);
            hasher.update(text.as_bytes());
        }
        None => hasher.update([0]),
    }
}

/// Computes the caller-verified environment digest for `lean_build::BuildCache`,
/// pinning `lean --version`, sysroot shared libraries, in-set root namespaces,
/// and the full reachable closure of external and sysroot `.olean` files (along
/// with `.olean.private`, `.olean.server`, and `.ir` sidecars). Refuses any
/// external dependency whose root namespace is shadowed by an in-set module.
fn compute_cache_environment(
    set: &ModuleSet,
    resolved: &ResolvedLean,
    scratch: &Path,
) -> Result<CacheEnvironment, String> {
    use sha2::{Digest as _, Sha256};

    let search_dirs: Vec<PathBuf> = resolved
        .search
        .split(':')
        .filter(|entry| !entry.is_empty())
        .map(PathBuf::from)
        .collect();
    let canonical_search_dirs: Vec<PathBuf> = search_dirs
        .iter()
        .filter_map(|dir| {
            let canonical = fs::canonicalize(dir).ok()?;
            canonical.is_dir().then_some(canonical)
        })
        .collect();
    let canonical_sysroot: BTreeSet<PathBuf> = resolved
        .sysroot_entries
        .iter()
        .map(|p| {
            fs::canonicalize(p)
                .map_err(|e| format!("cannot resolve Lean sysroot entry {}: {e}", p.display()))
        })
        .collect::<Result<_, _>>()?;

    let in_set_folded_roots: BTreeSet<String> = set
        .members()
        .iter()
        .map(|member| fold(member.name().root()))
        .collect();

    let search_root_refs: Vec<&Path> = search_dirs.iter().map(PathBuf::as_path).collect();
    let direct_externals: Vec<ModuleName> = set.external().into_iter().cloned().collect();
    let mut probe_roots: Vec<ModuleName> = direct_externals.clone();
    let init_module = ModuleName::new("Init").expect("constant module name");
    let lean_module = ModuleName::new("Lean").expect("constant module name");
    // Validate implicit `Init` and `Lean` toolchain provenance strictly against
    // `resolved.sysroot_entries`, propagating any lookup/symlink/shadowing error.
    let has_init_on_path = verify_optional_toolchain_import(
        &search_root_refs,
        &resolved.sysroot_entries,
        &init_module,
    )?;
    if has_init_on_path && !probe_roots.contains(&init_module) {
        probe_roots.push(init_module);
    }
    if !probe_roots.is_empty() {
        verify_one_external_import(&search_root_refs, &resolved.sysroot_entries, &lean_module)?;
    } else {
        let _ = verify_optional_toolchain_import(
            &search_root_refs,
            &resolved.sysroot_entries,
            &lean_module,
        )?;
    }

    let mut env_hasher = Sha256::new();
    env_hasher.update(b"merci.lean_modules.env.v2\n");
    update_env_len_prefixed(&mut env_hasher, resolved.version.as_bytes());
    env_hasher.update((in_set_folded_roots.len() as u64).to_be_bytes());
    for root in &in_set_folded_roots {
        update_env_len_prefixed(&mut env_hasher, root.as_bytes());
    }

    // Hash sysroot shared libraries (fail closed on read_dir errors).
    env_hasher.update((canonical_sysroot.len() as u64).to_be_bytes());
    for sys_dir in &canonical_sysroot {
        let mut names = Vec::new();
        let entries = fs::read_dir(sys_dir)
            .map_err(|e| format!("cannot read Lean sysroot {}: {e}", sys_dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{}: {e}", sys_dir.display()))?;
            let kind = entry
                .file_type()
                .map_err(|e| format!("{}: {e}", sys_dir.display()))?;
            if !kind.is_file() {
                continue;
            }
            let Some(name) = entry.file_name().to_str().map(ToOwned::to_owned) else {
                continue;
            };
            if name.starts_with("libleanshared") {
                names.push(name);
            }
        }
        names.sort();
        env_hasher.update((names.len() as u64).to_be_bytes());
        for name in names {
            let digest = hash_olean_no_symlink(sys_dir, Path::new(&name))?;
            update_env_len_prefixed(&mut env_hasher, name.as_bytes());
            env_hasher.update(digest.as_bytes());
        }
    }

    let mut hashed_oleans: usize = 0;
    let verified_pure_externals = if !probe_roots.is_empty() {
        let root_refs: Vec<&ModuleName> = probe_roots.iter().collect();
        let probe_src = build_external_deps_probe(&root_refs, &canonical_sysroot)?;
        let probe_file = scratch.join("ExternalDeps.lean");
        fs::write(&probe_file, probe_src)
            .map_err(|e| format!("cannot write ExternalDeps.lean: {e}"))?;
        let mut cmd = Command::new(&resolved.lean);
        cmd.env_clear();
        if let Some(tmpdir) = env::var_os("TMPDIR") {
            cmd.env("TMPDIR", tmpdir);
        }
        if let Some(sysroot) = &resolved.sysroot {
            cmd.env("LEAN_SYSROOT", sysroot);
        }
        cmd.env("LEAN_PATH", &resolved.search)
            .current_dir(scratch)
            .arg("ExternalDeps.lean");
        let ran = exec::run(&mut cmd, None, TOOL_TIMEOUT)
            .map_err(|reason| format!("external dependency probe did not finish: {reason}"))?;
        let _ = fs::remove_file(&probe_file);
        if !ran.status.success() {
            let detail = last(&ran.text(), MAX_OUTPUT_LINES, MAX_OUTPUT_BYTES);
            return Err(format!(
                "external dependency probe failed (exit {}):\n{}",
                ran.status,
                detail.trim()
            ));
        }
        let stdout = String::from_utf8_lossy(&ran.stdout);
        let reported = parse_external_deps_stdout(&stdout, &probe_roots)?;
        hashed_oleans = reported.len();
        env_hasher.update((reported.len() as u64).to_be_bytes());
        for (module, dep) in &reported {
            let ext_root = module.split('.').next().unwrap_or(module.as_str());
            if in_set_folded_roots.contains(&fold(ext_root)) {
                return Err(format!(
                    "in-set module namespace `{ext_root}` shadows external dependency `{}` in output directory",
                    quote(module, MAX_DIAG_NAME_BYTES)
                ));
            }
            let path = Path::new(&dep.path);
            if !path.is_absolute() {
                return Err(format!(
                    "external dependency probe returned non-absolute path for `{}`",
                    quote(module, MAX_DIAG_NAME_BYTES)
                ));
            }
            let canonical = fs::canonicalize(path).map_err(|e| {
                format!(
                    "cannot resolve external dependency `{}` ({}): {e}",
                    quote(module, MAX_DIAG_NAME_BYTES),
                    path.display()
                )
            })?;
            let Some((base_dir, rel)) = canonical_search_dirs.iter().find_map(|dir| {
                // Prefer matching raw path against canonical search dirs so
                // internal symlinks inside a search root are caught by O_NOFOLLOW.
                if let Ok(rel) = path.strip_prefix(dir) {
                    Some((dir.as_path(), rel.to_path_buf()))
                } else {
                    canonical
                        .strip_prefix(dir)
                        .ok()
                        .map(|rel| (dir.as_path(), rel.to_path_buf()))
                }
            }) else {
                return Err(format!(
                    "external dependency `{}` resolves outside LEAN_PATH",
                    quote(module, MAX_DIAG_NAME_BYTES)
                ));
            };
            if !canonical.starts_with(base_dir) {
                return Err(format!(
                    "external dependency `{}` escapes LEAN_PATH via symbolic link",
                    quote(module, MAX_DIAG_NAME_BYTES)
                ));
            }
            if rel.extension().is_none_or(|ext| ext != "olean") {
                return Err(format!(
                    "external dependency `{}` is not an .olean file",
                    quote(module, MAX_DIAG_NAME_BYTES)
                ));
            }
            let olean_sha = hash_olean_no_symlink(base_dir, &rel)?;
            let private_sha = hash_optional_sibling_no_symlink(base_dir, &rel, ".private")?;
            let server_sha = hash_optional_sibling_no_symlink(base_dir, &rel, ".server")?;
            let ir_rel = rel.with_extension("ir");
            let ir_sha = hash_optional_rel_no_symlink(base_dir, &ir_rel)?;
            update_env_len_prefixed(&mut env_hasher, module.as_bytes());
            env_hasher.update(olean_sha.as_bytes());
            update_env_opt_str(&mut env_hasher, private_sha.as_deref());
            update_env_opt_str(&mut env_hasher, server_sha.as_deref());
            update_env_opt_str(&mut env_hasher, ir_sha.as_deref());
        }
        compute_verified_pure_externals(&direct_externals, &reported)
    } else {
        // No Init or external probe roots (for example stand-in toolchains):
        // hash every regular file recursively under sysroot entries so nested
        // sysroot mutations still invalidate the cache.
        env_hasher.update(0u64.to_be_bytes());
        for sys_dir in &canonical_sysroot {
            let files = collect_sysroot_files_no_symlink(sys_dir)?;
            env_hasher.update((files.len() as u64).to_be_bytes());
            for rel in files {
                let digest = hash_olean_no_symlink(sys_dir, &rel)?;
                update_env_len_prefixed(&mut env_hasher, rel.to_string_lossy().as_bytes());
                env_hasher.update(digest.as_bytes());
                if rel.extension().is_some_and(|ext| ext == "olean") {
                    hashed_oleans += 1;
                }
            }
        }
        BTreeSet::new()
    };

    let hex = format!("{:x}", env_hasher.finalize());
    let digest = hex
        .parse::<wills::Sha256>()
        .expect("64 lowercase hex digits");
    Ok(CacheEnvironment {
        digest,
        hashed_oleans,
        verified_pure_externals,
    })
}

const PROBE_PREFIX: &str = "merci-verify-probe ";

/// Cyclic-family-safe linear-time (Tarjan SCC) Lean 4.31 axiom collector and
/// unfinished-declaration sweep. Emits only framed JSON lines prefixed with
/// `merci-verify-probe ` (no graph output) so unrelated text can never
/// overwrite a theorem's axiom list.
const AXIOMS_PROBE_PRELUDE: &str = r#"open Lean Elab Command

namespace MerciVerifyProbe

private structure TarjanState where
  nextIdx : Nat := 0
  index : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  axioms : NameMap (Array Name) := {}
  importedCache : NameMap (Array Name) := {}

private abbrev TarjanM := StateT TarjanState CommandElabM

private def insertAll (into : NameSet) (decls : Array Name) : NameSet :=
  decls.foldl (init := into) fun acc decl => acc.insert decl

private def neighborsOf (env : Environment) (decl : Name) : Array Name :=
  match env.checked.get.find? decl with
  | some (.axiomInfo value) =>
      if (env.getModuleIdxFor? decl).isSome then #[] else value.type.getUsedConstants
  | some (.defnInfo value) => value.type.getUsedConstants ++ value.value.getUsedConstants
  | some (.thmInfo value) => value.type.getUsedConstants ++ value.value.getUsedConstants
  | some (.opaqueInfo value) => value.type.getUsedConstants ++ value.value.getUsedConstants
  | some (.quotInfo _) => #[]
  | some (.ctorInfo value) => value.type.getUsedConstants
  | some (.recInfo value) => value.type.getUsedConstants
  | some (.inductInfo value) => value.type.getUsedConstants ++ value.ctors.toArray
  | none => #[]

private def isLocalAxiom (env : Environment) (decl : Name) : Bool :=
  match env.checked.get.find? decl with
  | some (.axiomInfo _) => (env.getModuleIdxFor? decl).isNone
  | _ => false

private def isImportedAxiom (env : Environment) (decl : Name) : Bool :=
  match env.checked.get.find? decl with
  | some (.axiomInfo _) => (env.getModuleIdxFor? decl).isSome
  | _ => false

private partial def dfs (env : Environment) (v : Name) : TarjanM Unit := do
  if (← get).axioms.contains v then
    return
  if isImportedAxiom env v then
    let axs ← match (← get).importedCache.find? v with
      | some cached => pure cached
      | none =>
          let collected := (← Lean.collectAxioms v).qsort Name.lt
          modify fun st => { st with importedCache := st.importedCache.insert v collected }
          pure collected
    modify fun st => { st with axioms := st.axioms.insert v axs }
    return
  let vIdx := (← get).nextIdx
  modify fun st =>
    { st with
      nextIdx := st.nextIdx + 1
      index := st.index.insert v vIdx
      lowlink := st.lowlink.insert v vIdx
      onStack := st.onStack.insert v
      stack := st.stack.push v }
  let neighbors := neighborsOf env v
  for w in neighbors do
    if (← get).axioms.contains w then
      continue
    match (← get).index.find? w with
    | none =>
        dfs env w
        let wLow := ((← get).lowlink.find? w).getD vIdx
        modify fun st =>
          let vLow := (st.lowlink.find? v).getD vIdx
          if wLow < vLow then { st with lowlink := st.lowlink.insert v wLow } else st
    | some wIdx =>
        if (← get).onStack.contains w then
          modify fun st =>
            let vLow := (st.lowlink.find? v).getD vIdx
            if wIdx < vLow then { st with lowlink := st.lowlink.insert v wIdx } else st
  let vLow := ((← get).lowlink.find? v).getD vIdx
  if vLow == vIdx then
    let mut scc : Array Name := #[]
    repeat
      let st ← get
      let u := st.stack.back!
      set { st with stack := st.stack.pop, onStack := st.onStack.erase u }
      scc := scc.push u
      if u == v then break
    let finalAxioms := (← get).axioms
    let mut acc : NameSet := {}
    for u in scc do
      if isLocalAxiom env u then
        acc := acc.insert u
      for w in neighborsOf env u do
        if let some wAxs := finalAxioms.find? w then
          acc := insertAll acc wAxs
    let sorted := acc.toArray.qsort Name.lt
    modify fun st =>
      let updated := scc.foldl (init := st.axioms) fun m u => m.insert u sorted
      { st with axioms := updated }

private def axiomsOfM (target : Name) : TarjanM (Array Name) := do
  let env ← getEnv
  dfs env target
  match (← get).axioms.find? target with
  | some axioms => return axioms
  | none => throwError m!"axiom provider did not visit '{target}'"

def axiomsOf (target : Name) : CommandElabM (Array Name) :=
  (axiomsOfM target).run' {}

def report (target : Name) : CommandElabM Unit := do
  let axioms := (← axiomsOf target).map (fun ax => toJson ax.toString)
  let json := Json.mkObj [
    ("kind", toJson "theorem"),
    ("theorem", toJson target.toString),
    ("axioms", Json.arr axioms)]
  logInfo m!"merci-verify-probe {json.compress}"

private structure SorryState where
  nextIdx : Nat := 0
  index : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  reachesSorry : NameMap Bool := {}
  importedSorry : NameMap Bool := {}

private abbrev SorryM := StateT SorryState CommandElabM

private partial def dfsSorry (env : Environment) (v : Name) : SorryM Unit := do
  if (← get).reachesSorry.contains v then
    return
  if isImportedAxiom env v then
    let has ← match (← get).importedSorry.find? v with
      | some cached => pure cached
      | none =>
          let collected := (← Lean.collectAxioms v).contains ``sorryAx
          modify fun st => { st with importedSorry := st.importedSorry.insert v collected }
          pure collected
    modify fun st => { st with reachesSorry := st.reachesSorry.insert v has }
    return
  let vIdx := (← get).nextIdx
  modify fun st =>
    { st with
      nextIdx := st.nextIdx + 1
      index := st.index.insert v vIdx
      lowlink := st.lowlink.insert v vIdx
      onStack := st.onStack.insert v
      stack := st.stack.push v }
  for w in neighborsOf env v do
    if (← get).reachesSorry.contains w then
      continue
    match (← get).index.find? w with
    | none =>
        dfsSorry env w
        let wLow := ((← get).lowlink.find? w).getD vIdx
        modify fun st =>
          let vLow := (st.lowlink.find? v).getD vIdx
          if wLow < vLow then { st with lowlink := st.lowlink.insert v wLow } else st
    | some wIdx =>
        if (← get).onStack.contains w then
          modify fun st =>
            let vLow := (st.lowlink.find? v).getD vIdx
            if wIdx < vLow then { st with lowlink := st.lowlink.insert v wIdx } else st
  let vLow := ((← get).lowlink.find? v).getD vIdx
  if vLow == vIdx then
    let mut scc : Array Name := #[]
    repeat
      let st ← get
      let u := st.stack.back!
      set { st with stack := st.stack.pop, onStack := st.onStack.erase u }
      scc := scc.push u
      if u == v then break
    let finalSorry := (← get).reachesSorry
    let mut hasSorry := false
    for u in scc do
      if u == ``sorryAx then
        hasSorry := true
      if !hasSorry then
        for w in neighborsOf env u do
          if (finalSorry.find? w).getD false then
            hasSorry := true
            break
    modify fun st =>
      let updated := scc.foldl (init := st.reachesSorry) fun m u => m.insert u hasSorry
      { st with reachesSorry := updated }

private def reachesSorryM (target : Name) : SorryM Bool := do
  let env ← getEnv
  dfsSorry env target
  match (← get).reachesSorry.find? target with
  | some has => return has
  | none => throwError m!"sorry sweep did not visit '{target}'"

def sweep (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut st : SorryState := {}
  for root in roots do
    let some position := env.getModuleIdx? root
      | throwError m!"module '{root}' is not imported"
    for decl in env.header.moduleData[position.toNat]!.constNames do
      let (hasSorry, next) ← (reachesSorryM decl).run st
      st := next
      if hasSorry then
        let json := Json.mkObj [
          ("kind", toJson "unfinished"),
          ("declaration", toJson decl.toString)]
        logInfo m!"merci-verify-probe {json.compress}"
  let done := Json.mkObj [
    ("kind", toJson "done"),
    ("modules", toJson roots.size)]
  logInfo m!"merci-verify-probe {done.compress}"

end MerciVerifyProbe
"#;

fn build_axiom_probe(modules: &[LeanModule], theorems: &[LeanName]) -> (String, usize) {
    let mut probe: String = modules
        .iter()
        .map(|module| format!("import {module}\n"))
        .collect();
    probe.push_str("import Lean\n");
    probe.push_str(AXIOMS_PROBE_PRELUDE);
    let first = probe.lines().count() + 1;
    for theorem in theorems {
        probe.push_str(&format!(
            "example : Prop := type_of% @{theorem}\n#eval MerciVerifyProbe.report ``{theorem}\n"
        ));
    }
    let roots: Vec<String> = modules.iter().map(|module| format!("`{module}")).collect();
    probe.push_str(&format!(
        "#eval MerciVerifyProbe.sweep #[{}]\n",
        roots.join(", ")
    ));
    (probe, first)
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ProbeRecord {
    Theorem {
        theorem: String,
        axioms: Vec<String>,
    },
    Unfinished {
        declaration: String,
    },
    Done {
        modules: usize,
    },
}

fn strip_probe_line(line: &str) -> Option<&str> {
    let body = if let Some(rest) = line.strip_prefix("Axioms.lean:") {
        let (line_no, rest) = rest.split_once(':')?;
        let (col_no, rest) = rest.split_once(": info: ")?;
        if line_no.is_empty()
            || !line_no.bytes().all(|b| b.is_ascii_digit())
            || col_no.is_empty()
            || !col_no.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        rest
    } else {
        line
    };
    body.strip_prefix(PROBE_PREFIX)
}

fn bound_diagnostic(text: String) -> String {
    if text.len() <= MAX_PROBE_DIAG_BYTES {
        return text;
    }
    let mut end = MAX_PROBE_DIAG_BYTES.saturating_sub('…'.len_utf8());
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}…", &text[..end])
}

/// Parses framed `merci-verify-probe` JSON lines from probe stdout, rejecting
/// malformed records, duplicate or unexpected theorem reports, missing `done`
/// sentinels, forbidden axioms, and unfinished declarations. Every untrusted
/// name echoed in a diagnostic is escaped and bounded.
fn verify_probe_stdout(
    stdout: &str,
    theorems: &[LeanName],
    expected_modules: usize,
) -> Result<Vec<VerifiedTheorem>, String> {
    let expected: BTreeSet<&LeanName> = theorems.iter().collect();
    let mut seen: BTreeMap<LeanName, Vec<String>> = BTreeMap::new();
    let mut unfinished_preview: Vec<String> = Vec::new();
    let mut unfinished_count: usize = 0;
    let mut done_seen = false;

    for line in stdout.lines() {
        let Some(payload) = strip_probe_line(line) else {
            continue;
        };
        let record: ProbeRecord = serde_json::from_str(payload)
            .map_err(|e| bound_diagnostic(format!("malformed theorem probe record: {e}")))?;
        match record {
            ProbeRecord::Theorem { theorem, axioms } => {
                let parsed = LeanName::new(&theorem).map_err(|_| {
                    bound_diagnostic(format!(
                        "malformed theorem name in probe output: `{}`",
                        quote(&theorem, MAX_DIAG_NAME_BYTES)
                    ))
                })?;
                if !expected.contains(&parsed) {
                    return Err(format!(
                        "unexpected theorem report in probe output: {parsed}"
                    ));
                }
                if seen.insert(parsed.clone(), axioms).is_some() {
                    return Err(format!(
                        "duplicate theorem report in probe output: {parsed}"
                    ));
                }
            }
            ProbeRecord::Unfinished { declaration } => {
                unfinished_count = unfinished_count.saturating_add(1);
                if unfinished_preview.len() < 5 {
                    unfinished_preview.push(quote(&declaration, MAX_DIAG_NAME_BYTES));
                }
            }
            ProbeRecord::Done { modules } => {
                if done_seen {
                    return Err("duplicate completion record in theorem probe output".to_owned());
                }
                if modules != expected_modules {
                    return Err(format!(
                        "theorem probe checked {modules} module(s), expected {expected_modules}"
                    ));
                }
                done_seen = true;
            }
        }
    }

    if !done_seen {
        return Err("incomplete theorem probe output (missing completion record)".to_owned());
    }
    let mut verified = Vec::with_capacity(theorems.len());
    for theorem in theorems {
        let Some(mut list) = seen.remove(theorem) else {
            return Err(format!("Lean printed no axioms for {theorem}"));
        };
        if let Some(foreign) = list
            .iter()
            .find(|axiom| !AXIOM_CEILING.contains(&axiom.as_str()))
        {
            return Err(bound_diagnostic(format!(
                "{theorem} depends on forbidden axiom {}",
                quote(foreign, MAX_DIAG_NAME_BYTES)
            )));
        }
        list.sort();
        list.dedup();
        verified.push(VerifiedTheorem {
            theorem: theorem.as_str().to_owned(),
            axioms: list,
        });
    }
    if unfinished_count > 0 {
        let suffix = if unfinished_count > unfinished_preview.len() {
            format!(
                " (and {} more)",
                unfinished_count - unfinished_preview.len()
            )
        } else {
            String::new()
        };
        return Err(bound_diagnostic(format!(
            "compiled modules contain {unfinished_count} unfinished declaration(s): {}{suffix}",
            unfinished_preview.join(", ")
        )));
    }
    Ok(verified)
}

/// Runs a framed Lean 4.31 axiom probe against the compiled `.olean` outputs in
/// `out_str`, refusing non-`Prop` targets, missing or duplicate reports, axioms
/// outside [`AXIOM_CEILING`] (including `sorryAx`), and unfinished declarations.
fn verify_theorems(
    set: &ModuleSet,
    configured: &[String],
    resolved: &ResolvedLean,
    scratch: &Path,
    out_str: &str,
) -> Result<Vec<VerifiedTheorem>, String> {
    let modules: Vec<LeanModule> = set
        .members()
        .iter()
        .map(|member| {
            LeanModule::new(member.name().as_str()).map_err(|error| {
                format!(
                    "theorem probing requires ASCII PascalCase module names; {} cannot be probed: {error}",
                    member.name().quoted()
                )
            })
        })
        .collect::<Result<_, _>>()?;
    let theorems: Vec<LeanName> = configured
        .iter()
        .map(|name| {
            LeanName::new(name).map_err(|error| format!("invalid theorem `{name}`: {error}"))
        })
        .collect::<Result<_, _>>()?;

    let (probe, first) = build_axiom_probe(&modules, &theorems);
    let probe_path = scratch.join("Axioms.lean");
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe_path)
        .map_err(|e| format!("cannot create {}: {e}", probe_path.display()))?;
    file.write_all(probe.as_bytes())
        .map_err(|e| format!("cannot write {}: {e}", probe_path.display()))?;
    drop(file);

    let probe_search = if resolved.search.is_empty() {
        out_str.to_owned()
    } else {
        format!("{out_str}:{}", resolved.search)
    };
    let mut cmd = Command::new(&resolved.lean);
    cmd.arg("Axioms.lean")
        .env("LEAN_PATH", &probe_search)
        .env_remove("LEAN_SYSROOT")
        .current_dir(scratch);
    let ran = exec::run(&mut cmd, None, LAKE_TIMEOUT)?;
    if !ran.status.success() {
        let text = ran.text();
        let diagnostic = lean_messages(&text, "Axioms.lean")
            .into_iter()
            .find(|message| message.severity == Severity::Error)
            .and_then(|message| {
                let line = usize::try_from(message.line).ok()?;
                let offset = line.checked_sub(first)?;
                let theorem = theorems.get(offset / 2)?;
                Some(
                    if offset.is_multiple_of(2) && !message.text.contains("unknown") {
                        format!("{theorem} is not a theorem: it proves no proposition")
                    } else {
                        format!("{theorem}: {}", message.text)
                    },
                )
            })
            .unwrap_or_else(|| last(&text, MAX_OUTPUT_LINES, MAX_OUTPUT_BYTES));
        return Err(format!("theorem axiom probe failed: {diagnostic}"));
    }

    let stdout = std::str::from_utf8(&ran.stdout)
        .map_err(|_| "theorem probe produced non-UTF-8 stdout".to_owned())?;
    verify_probe_stdout(stdout, &theorems, modules.len())
}

/// Walks `rel` below `repo_root` without following any symbolic link, verifying
/// the target is a directory inside `repo_root`.
fn open_repo_dir(repo_root: &Path, rel: &str) -> Result<PathBuf, String> {
    let mut current = repo_root.to_path_buf();
    for component in Path::new(rel).components() {
        let Component::Normal(part) = component else {
            return Err(format!("forbidden path component in `{rel}`"));
        };
        current.push(part);
        let meta =
            fs::symlink_metadata(&current).map_err(|e| format!("{}: {e}", current.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing symbolic link in repository path `{rel}`: {}",
                current.display()
            ));
        }
        if !meta.is_dir() {
            return Err(format!("`{rel}` is not a directory: {}", current.display()));
        }
    }
    let canonical =
        fs::canonicalize(&current).map_err(|e| format!("{}: {e}", current.display()))?;
    if !canonical.starts_with(repo_root) {
        return Err(format!(
            "repository path `{rel}` resolves outside the repository"
        ));
    }
    Ok(canonical)
}

/// Resolves the `lean` executable and external search path from a Lake host
/// (`spec.host`, [`VerifyOptions::lean_host`], or `MERCI_LEAN_HOST`) or an
/// explicit `spec.toolchain`, refusing ambient Lean override variables.
fn resolve_compiler(
    repo_root: &Path,
    spec: &LeanModulesSpec,
    options: &VerifyOptions,
) -> Result<ResolvedLean, String> {
    check_lean_env()?;

    let host = if let Some(rel) = &spec.host {
        Some(open_repo_dir(repo_root, rel)?)
    } else if let Some(explicit) = &options.lean_host {
        Some(open_external_dir(explicit, "--lean-host")?)
    } else if let Some(env_host) = env::var_os("MERCI_LEAN_HOST").filter(|v| !v.is_empty()) {
        Some(open_external_dir(Path::new(&env_host), "MERCI_LEAN_HOST")?)
    } else {
        None
    };

    resolve_compiler_with(
        repo_root,
        spec.toolchain.as_deref(),
        host.as_deref(),
        |dir, tc, var| {
            let mut cmd = hermetic_elan_command(dir);
            cmd.args(["run", tc, "lake", "env", "printenv", var]);
            probe_output(&mut cmd, "lake env printenv")
        },
        |dir, tc| {
            let mut cmd = hermetic_elan_command(dir);
            cmd.args(["run", tc, "lean", "--print-prefix"]);
            probe_output(&mut cmd, "lean --print-prefix")
        },
        |lean| {
            let mut cmd = Command::new(lean);
            cmd.env_clear();
            if let Some(tmpdir) = env::var_os("TMPDIR") {
                cmd.env("TMPDIR", tmpdir);
            }
            cmd.arg("--version");
            probe_output(&mut cmd, "lean --version")
        },
    )
}

fn open_external_dir(path: &Path, label: &str) -> Result<PathBuf, String> {
    let canonical = fs::canonicalize(path)
        .map_err(|e| format!("cannot resolve {label} {}: {e}", path.display()))?;
    if !canonical.is_dir() {
        return Err(format!(
            "{label} is not a directory: {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

fn probe_output(cmd: &mut Command, label: &str) -> Result<String, String> {
    let captured = exec::run(cmd, None, TOOL_TIMEOUT)?;
    if !captured.status.success() {
        return Err(format!(
            "{label} failed (exit {}): {}",
            captured.status,
            captured.text().trim()
        ));
    }
    String::from_utf8(captured.stdout)
        .map(|s| s.trim().to_owned())
        .map_err(|_| format!("{label} returned non-UTF-8 output"))
}

fn resolve_compiler_with<FLake, FPrefix, FVer>(
    repo_root: &Path,
    configured_toolchain: Option<&str>,
    host: Option<&Path>,
    mut lake_env: FLake,
    mut lean_prefix: FPrefix,
    mut lean_version: FVer,
) -> Result<ResolvedLean, String>
where
    FLake: FnMut(&Path, &str, &str) -> Result<String, String>,
    FPrefix: FnMut(&Path, &str) -> Result<String, String>,
    FVer: FnMut(&Path) -> Result<String, String>,
{
    match (host, configured_toolchain) {
        (Some(host), configured) => {
            let toolchain = resolve_host_toolchain(host, configured)?;
            let sysroot_raw = lake_env(host, &toolchain, "LEAN_SYSROOT")?;
            let sysroot = verify_sysroot(&sysroot_raw)?;
            let (lean, version) = verify_lean_binary(&sysroot, &toolchain, &mut lean_version)?;
            let raw_lean_path = lake_env(host, &toolchain, "LEAN_PATH")?;
            let (search, sysroot_entries) =
                verify_host_search_path(host, &sysroot, &raw_lean_path)?;
            Ok(ResolvedLean {
                lean,
                search,
                sysroot_entries,
                sysroot: Some(sysroot),
                version,
            })
        }
        (None, Some(toolchain)) => {
            let prefix_raw = lean_prefix(repo_root, toolchain)?;
            let sysroot = verify_sysroot(&prefix_raw)?;
            let (lean, version) = verify_lean_binary(&sysroot, toolchain, &mut lean_version)?;
            let stdlib = resolve_sysroot_stdlib(&sysroot)?;
            let search = validate_search_entry(&stdlib, "Lean sysroot library path")?.to_owned();
            let sysroot_entries = BTreeSet::from([stdlib]);
            Ok(ResolvedLean {
                lean,
                search,
                sysroot_entries,
                sysroot: Some(sysroot),
                version,
            })
        }
        (None, None) => Err(
            "no Lean toolchain or Lake host configured (set `toolchain` or `host` in \
             lean_modules, pass `--lean-host`, or set `MERCI_LEAN_HOST`)"
                .to_owned(),
        ),
    }
}

/// Reads an already-opened file descriptor after verifying via `fstat` that it
/// is a regular file within `limit` bytes and valid UTF-8.
fn read_regular_file_bounded(file: fs::File, limit: u64, label: &str) -> Result<String, String> {
    let fd_meta = file
        .metadata()
        .map_err(|err| format!("cannot inspect {label}: {err}"))?;
    if !fd_meta.file_type().is_file() {
        return Err(format!("{label} is not a regular file"));
    }
    if fd_meta.len() > limit {
        return Err(format!("{label} exceeds maximum size of {limit} bytes"));
    }
    let mut bytes = Vec::new();
    let read = file
        .take(limit.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|err| format!("cannot read {label}: {err}"))?;
    if (read as u64) > limit {
        return Err(format!("{label} exceeds maximum size of {limit} bytes"));
    }
    String::from_utf8(bytes).map_err(|_| format!("{label} is not valid UTF-8"))
}

/// Reads a bounded regular, non-symlink UTF-8 file, refusing FIFOs, devices,
/// directories, and symbolic links without blocking.
fn read_regular_text_bounded(
    path: &Path,
    limit: u64,
    label: &str,
) -> Result<Option<String>, String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(format!("{label} ({}): {err}", path.display())),
    };
    if meta.file_type().is_symlink() {
        return Err(format!(
            "refusing symbolic link for {label}: {}",
            path.display()
        ));
    }
    if !meta.file_type().is_file() {
        return Err(format!("{label} is not a regular file: {}", path.display()));
    }
    if meta.len() > limit {
        return Err(format!(
            "{label} exceeds maximum size of {limit} bytes: {}",
            path.display()
        ));
    }
    let mut open = fs::OpenOptions::new();
    open.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        open.custom_flags(nix::libc::O_NONBLOCK | nix::libc::O_NOFOLLOW);
    }
    let file = open
        .open(path)
        .map_err(|err| format!("cannot open {label} ({}): {err}", path.display()))?;
    let text = read_regular_file_bounded(file, limit, &format!("{label} ({})", path.display()))?;
    Ok(Some(text))
}

fn resolve_host_toolchain(host: &Path, configured: Option<&str>) -> Result<String, String> {
    let tc_file = host.join("lean-toolchain");
    let host_tc =
        match read_regular_text_bounded(&tc_file, MAX_TOOLCHAIN_FILE_BYTES, "host lean-toolchain")?
        {
            Some(text) => {
                let trimmed = text.trim();
                if trimmed.is_empty() {
                    return Err(format!("{}: empty lean-toolchain", tc_file.display()));
                }
                // Refuse invalid tokens without echoing unvalidated file bytes.
                if validate_token(trimmed, "host lean-toolchain").is_err()
                    || trimmed.len() > 256
                    || !trimmed.bytes().all(|b| b.is_ascii_graphic())
                {
                    return Err(format!(
                        "{}: host lean-toolchain contains an invalid toolchain specification",
                        tc_file.display()
                    ));
                }
                Some(trimmed.to_owned())
            }
            None => None,
        };

    match (configured, host_tc) {
        (Some(expected), Some(actual)) if expected != actual => Err(format!(
            "Lake host {} pins lean-toolchain `{actual}`, which disagrees with configured \
             toolchain `{expected}`",
            host.display()
        )),
        (Some(expected), _) => Ok(expected.to_owned()),
        (None, Some(actual)) => Ok(actual),
        (None, None) => Err(format!(
            "cannot read {}/lean-toolchain and no `toolchain` is configured",
            host.display()
        )),
    }
}

fn verify_sysroot(raw: &str) -> Result<PathBuf, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("empty Lean sysroot".to_owned());
    }
    let sysroot = fs::canonicalize(trimmed)
        .map_err(|e| format!("cannot resolve Lean sysroot `{trimmed}`: {e}"))?;
    if !sysroot.is_dir() {
        return Err(format!(
            "Lean sysroot is not a directory: {}",
            sysroot.display()
        ));
    }
    Ok(sysroot)
}

fn verify_lean_binary<FVer>(
    sysroot: &Path,
    toolchain: &str,
    lean_version: &mut FVer,
) -> Result<(PathBuf, String), String>
where
    FVer: FnMut(&Path) -> Result<String, String>,
{
    let lean = sysroot.join("bin").join(lean_exe_name());
    let meta = fs::metadata(&lean)
        .map_err(|e| format!("cannot inspect Lean binary {}: {e}", lean.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "Lean binary is not a regular file: {}",
            lean.display()
        ));
    }
    let version = lean_version(&lean)?;
    verify_version_output(&version, toolchain)?;
    Ok((lean, version))
}

fn verify_version_output(version: &str, toolchain: &str) -> Result<(), String> {
    if let Some(expected) = expected_lean_version(toolchain) {
        let prefix = format!("Lean (version {expected},");
        if !version.starts_with(&prefix) {
            return Err(format!(
                "found {version:?}, toolchain `{toolchain}` pins Lean {expected}"
            ));
        }
    } else if !version.starts_with("Lean (version ") {
        return Err(format!(
            "unexpected `lean --version` output for toolchain `{toolchain}`: {version:?}"
        ));
    }
    Ok(())
}

/// Expected Lean version prefix extracted from an elan toolchain spec such as
/// `leanprover/lean4:v4.31.0`, `leanprover/lean4:v4.36.0-rc2`, or `v4.31.0`.
/// Returns `None` for non-versioned specs such as nightly tags.
fn expected_lean_version(toolchain: &str) -> Option<&str> {
    let tag = toolchain.rsplit_once(':').map_or(toolchain, |(_, tag)| tag);
    let version = tag.strip_prefix('v')?;
    version
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_digit())
        .then_some(version)
}

/// Resolves and canonicalizes `<canonical_sysroot>/lib/lean`, ensuring it is a
/// directory contained within `canonical_sysroot`.
fn resolve_sysroot_stdlib(canonical_sysroot: &Path) -> Result<PathBuf, String> {
    let raw = canonical_sysroot.join("lib/lean");
    let canonical = fs::canonicalize(&raw).map_err(|e| {
        format!(
            "Lean sysroot library directory missing or unreadable ({}): {e}",
            raw.display()
        )
    })?;
    if !canonical.is_dir() {
        return Err(format!(
            "Lean sysroot library path is not a directory: {}",
            canonical.display()
        ));
    }
    if !canonical.starts_with(canonical_sysroot) {
        return Err(format!(
            "Lean sysroot library path {} resolves outside Lean sysroot {}",
            raw.display(),
            canonical_sysroot.display()
        ));
    }
    Ok(canonical)
}

/// Validates that every `LEAN_PATH` entry returned by `lake env printenv LEAN_PATH`
/// is an absolute path contained within `host`, `host/.lake` (when symlinked), or
/// `sysroot`, contains no `:` separator after canonicalization, and ensures
/// `<sysroot>/lib/lean` is present for external imports.
fn verify_host_search_path(
    host: &Path,
    sysroot: &Path,
    raw_lean_path: &str,
) -> Result<(String, BTreeSet<PathBuf>), String> {
    let canonical_host = fs::canonicalize(host)
        .map_err(|e| format!("cannot resolve Lake host {}: {e}", host.display()))?;
    let canonical_lake = fs::canonicalize(host.join(".lake")).ok();
    let canonical_sysroot = fs::canonicalize(sysroot)
        .map_err(|e| format!("cannot resolve Lean sysroot {}: {e}", sysroot.display()))?;
    let stdlib = resolve_sysroot_stdlib(&canonical_sysroot)?;

    let mut kept = Vec::new();
    let mut seen = BTreeSet::new();
    let mut sysroot_entries = BTreeSet::new();
    for entry in raw_lean_path.split(':').filter(|entry| !entry.is_empty()) {
        if entry.bytes().any(|b| matches!(b, 0 | b'\n' | b'\r')) {
            return Err(format!("invalid character in LEAN_PATH entry {entry:?}"));
        }
        let path = Path::new(entry);
        if !path.is_absolute() || path.components().any(|c| matches!(c, Component::ParentDir)) {
            return Err(format!("refusing non-canonical LEAN_PATH entry `{entry}`"));
        }
        if path.exists() {
            let canonical = fs::canonicalize(path)
                .map_err(|e| format!("cannot resolve LEAN_PATH entry `{entry}`: {e}"))?;
            if !canonical.is_dir() {
                return Err(format!("LEAN_PATH entry is not a directory: `{entry}`"));
            }
            let in_sysroot = canonical.starts_with(&canonical_sysroot);
            let inside = canonical.starts_with(&canonical_host)
                || in_sysroot
                || canonical_lake
                    .as_ref()
                    .is_some_and(|lake| canonical.starts_with(lake));
            if !inside {
                return Err(format!(
                    "LEAN_PATH entry `{entry}` lies outside Lake host {} and Lean sysroot {}",
                    canonical_host.display(),
                    canonical_sysroot.display()
                ));
            }
            let text = validate_search_entry(&canonical, "LEAN_PATH entry")?.to_owned();
            if in_sysroot {
                let _ = sysroot_entries.insert(canonical.clone());
            }
            if seen.insert(canonical) {
                kept.push(text);
            }
        } else {
            if fs::symlink_metadata(path).is_ok_and(|meta| meta.file_type().is_symlink()) {
                return Err(format!("dangling symbolic link in LEAN_PATH: `{entry}`"));
            }
            let inside = path.starts_with(host)
                || path.starts_with(&canonical_host)
                || path.starts_with(sysroot)
                || path.starts_with(&canonical_sysroot)
                || canonical_lake
                    .as_ref()
                    .is_some_and(|lake| path.starts_with(lake));
            if !inside {
                return Err(format!(
                    "LEAN_PATH entry `{entry}` lies outside Lake host {} and Lean sysroot {}",
                    canonical_host.display(),
                    canonical_sysroot.display()
                ));
            }
            // Omit unbuilt/non-existent host entries so `lean` never searches a
            // path that could later be created outside the verified tree.
        }
    }

    let stdlib_text = validate_search_entry(&stdlib, "Lean sysroot library path")?.to_owned();
    let _ = sysroot_entries.insert(stdlib.clone());
    if seen.insert(stdlib) {
        kept.push(stdlib_text);
    }
    Ok((kept.join(":"), sysroot_entries))
}

enum ArtifactLookup {
    Found,
    Missing,
}

/// Walks a module's `.olean` relative path below `root` without following any
/// symbolic links in intermediate directories or the final artifact.
fn lookup_olean_no_symlink(root: &Path, module: &ModuleName) -> Result<ArtifactLookup, String> {
    let parts: Vec<&str> = module.components().collect();
    let Some((leaf, dirs)) = parts.split_last() else {
        return Ok(ArtifactLookup::Missing);
    };
    let mut current = root.to_path_buf();
    for dir in dirs {
        current.push(dir);
        let meta = match fs::symlink_metadata(&current) {
            Ok(meta) => meta,
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                return Ok(ArtifactLookup::Missing);
            }
            Err(err) => {
                return Err(format!(
                    "cannot inspect search path directory {}: {err}",
                    current.display()
                ));
            }
        };
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing symbolic link while resolving external import {}: {}",
                module.quoted(),
                current.display()
            ));
        }
        if !meta.is_dir() {
            return Ok(ArtifactLookup::Missing);
        }
    }
    current.push(format!("{leaf}.olean"));
    let meta = match fs::symlink_metadata(&current) {
        Ok(meta) => meta,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(ArtifactLookup::Missing),
        Err(err) => {
            return Err(format!(
                "cannot inspect external artifact {}: {err}",
                current.display()
            ));
        }
    };
    if meta.file_type().is_symlink() {
        return Err(format!(
            "refusing symbolic link for external import {}: {}",
            module.quoted(),
            current.display()
        ));
    }
    if !meta.file_type().is_file() {
        return Err(format!(
            "external import {} is not a regular file: {}",
            module.quoted(),
            current.display()
        ));
    }
    Ok(ArtifactLookup::Found)
}

fn verify_one_external_import<'a>(
    roots: &[&'a Path],
    sysroot_entries: &BTreeSet<PathBuf>,
    module: &ModuleName,
) -> Result<&'a Path, String> {
    let mut providers = Vec::new();
    for &root in roots {
        if matches!(
            lookup_olean_no_symlink(root, module)?,
            ArtifactLookup::Found
        ) {
            providers.push(root);
        }
    }
    match providers.as_slice() {
        [] => Err(format!(
            "external import {} is not available in the verified Lean search path \
             (configure `host`, pass `--lean-host`, or set `MERCI_LEAN_HOST`)",
            module.quoted()
        )),
        [provider] => {
            if is_toolchain_root_folded(module.root()) {
                if !is_toolchain_root(module.root()) {
                    return Err(format!(
                        "external import {} aliases Lean toolchain namespace with non-canonical casing",
                        module.quoted()
                    ));
                }
                if !sysroot_entries.contains(*provider) {
                    return Err(format!(
                        "external import {} lies under a Lean toolchain namespace but was \
                         provided by non-sysroot path {}",
                        module.quoted(),
                        provider.display()
                    ));
                }
            }
            Ok(*provider)
        }
        many => {
            let list: Vec<String> = many.iter().map(|p| p.display().to_string()).collect();
            Err(format!(
                "external import {} is provided ambiguously by multiple Lean search path entries: {}",
                module.quoted(),
                list.join(", ")
            ))
        }
    }
}

/// Validates an optional toolchain module (`Init` or `Lean`) across `roots`:
/// propagates any lookup/symlink error, rejects non-sysroot or ambiguous
/// providers, and returns `Ok(true)` iff uniquely provided by `sysroot_entries`.
fn verify_optional_toolchain_import(
    roots: &[&Path],
    sysroot_entries: &BTreeSet<PathBuf>,
    module: &ModuleName,
) -> Result<bool, String> {
    let mut providers = Vec::new();
    for &root in roots {
        if matches!(
            lookup_olean_no_symlink(root, module)?,
            ArtifactLookup::Found
        ) {
            providers.push(root);
        }
    }
    match providers.as_slice() {
        [] => Ok(false),
        [provider] => {
            if !sysroot_entries.contains(*provider) {
                return Err(format!(
                    "external import {} lies under a Lean toolchain namespace but was \
                     provided by non-sysroot path {}",
                    module.quoted(),
                    provider.display()
                ));
            }
            Ok(true)
        }
        many => {
            let list: Vec<String> = many.iter().map(|p| p.display().to_string()).collect();
            Err(format!(
                "external import {} is provided ambiguously by multiple Lean search path entries: {}",
                module.quoted(),
                list.join(", ")
            ))
        }
    }
}

/// Verifies every external import of `set` (plus `Lean` when theorem probing is
/// enabled) resolves to a unique, non-symlink regular `.olean` file beneath one
/// entry of `search`, and ensures every toolchain-namespace import uses exact
/// casing and comes exclusively from `sysroot_entries`.
fn verify_external_imports(
    set: &ModuleSet,
    search: &str,
    sysroot_entries: &BTreeSet<PathBuf>,
    require_lean_probe_import: bool,
) -> Result<(), String> {
    let external = required_external_imports(set, require_lean_probe_import);
    if external.is_empty() {
        return Ok(());
    }
    let roots: Vec<&Path> = search
        .split(':')
        .filter(|entry| !entry.is_empty())
        .map(Path::new)
        .collect();
    for module in &external {
        let _ = verify_one_external_import(&roots, sysroot_entries, module)?;
    }
    Ok(())
}

/// Ensures `path` is valid UTF-8 and contains no `:` search-path separator or
/// control byte that would split `LEAN_PATH` in `lean_build::compile`.
fn validate_search_entry<'a>(path: &'a Path, label: &str) -> Result<&'a str, String> {
    let text = path
        .to_str()
        .ok_or_else(|| format!("{label} is not valid UTF-8: {}", path.display()))?;
    if text.contains(':') || text.bytes().any(|b| matches!(b, 0 | b'\n' | b'\r')) {
        return Err(format!(
            "{label} contains forbidden search-path separator or control character: {}",
            path.display()
        ));
    }
    Ok(text)
}

const fn lean_exe_name() -> &'static str {
    if cfg!(windows) { "lean.exe" } else { "lean" }
}

/// Bounded parallelism for Lean module compiles: each process may load Mathlib.
fn lean_jobs() -> NonZeroUsize {
    const MOST: NonZeroUsize = NonZeroUsize::new(4).expect("four is not zero");
    std::thread::available_parallelism().map_or(NonZeroUsize::MIN, |found| found.min(MOST))
}

/// At most the last `lines` lines of `text`, and of those at most the last
/// `bytes` bytes, cut at a UTF-8 character boundary.
fn last(text: &str, lines: usize, bytes: usize) -> String {
    let mut start = text.len().saturating_sub(bytes);
    while !text.is_char_boundary(start) {
        start += 1;
    }
    let mut kept: Vec<&str> = text[start..].lines().rev().take(lines).collect();
    kept.reverse();
    kept.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn expected_lean_version_extracts_tagged_releases_only() {
        assert_eq!(
            expected_lean_version("leanprover/lean4:v4.31.0"),
            Some("4.31.0")
        );
        assert_eq!(
            expected_lean_version("leanprover/lean4:v4.36.0-rc2"),
            Some("4.36.0-rc2")
        );
        assert_eq!(expected_lean_version("v4.31.0"), Some("4.31.0"));
        assert_eq!(
            expected_lean_version("leanprover/lean4:nightly-2026-01-01"),
            None
        );
        assert_eq!(expected_lean_version("stable"), None);
    }

    #[test]
    fn verify_version_output_accepts_matching_and_refuses_mismatch() {
        let banner = "Lean (version 4.31.0, arm64-apple-darwin24.6.0, commit deadbeef, Release)";
        assert!(verify_version_output(banner, "leanprover/lean4:v4.31.0").is_ok());
        assert!(verify_version_output(banner, "leanprover/lean4:nightly-2026-01-01").is_ok());
        assert!(
            verify_version_output(banner, "leanprover/lean4:v4.32.2")
                .unwrap_err()
                .contains("pins Lean 4.32.2")
        );
        assert!(
            verify_version_output("not lean", "stable")
                .unwrap_err()
                .contains("unexpected `lean --version`")
        );
    }

    #[test]
    fn resolve_compiler_with_enforces_host_toolchain_and_search_path_bounds() {
        let scratch = ScratchDir::create("verify-lm-resolve", false).unwrap();
        let repo = scratch.path().join("repo");
        let host = scratch.path().join("host");
        let sysroot = scratch.path().join("sysroot");
        let outside = scratch.path().join("outside");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(host.join(".lake/packages/batteries/.lake/build/lib/lean")).unwrap();
        fs::create_dir_all(sysroot.join("bin")).unwrap();
        fs::create_dir_all(sysroot.join("lib/lean")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(host.join("lean-toolchain"), "leanprover/lean4:v4.31.0\n").unwrap();
        fs::write(sysroot.join("bin").join(lean_exe_name()), "").unwrap();

        let banner = "Lean (version 4.31.0, test, Release)".to_owned();
        let pkg_lib = host.join(".lake/packages/batteries/.lake/build/lib/lean");
        let unbuilt_host_lib = host.join(".lake/build/lib/lean");
        let good_path = format!("{}:{}", unbuilt_host_lib.display(), pkg_lib.display());

        // Matching host toolchain + valid LEAN_PATH succeeds, omits unbuilt dirs,
        // and appends sysroot stdlib.
        let resolved = resolve_compiler_with(
            &repo,
            Some("leanprover/lean4:v4.31.0"),
            Some(&host),
            |_, tc, var| {
                assert_eq!(tc, "leanprover/lean4:v4.31.0");
                match var {
                    "LEAN_SYSROOT" => Ok(sysroot.display().to_string()),
                    "LEAN_PATH" => Ok(good_path.clone()),
                    other => panic!("unexpected var {other}"),
                }
            },
            |_, _| panic!("should not query lean_prefix when host is set"),
            |_| Ok(banner.clone()),
        )
        .unwrap();
        assert_eq!(resolved.lean, sysroot.join("bin").join(lean_exe_name()));
        assert!(resolved.search.contains(&pkg_lib.display().to_string()));
        assert!(
            !resolved
                .search
                .contains(&unbuilt_host_lib.display().to_string())
        );
        assert!(
            resolved
                .search
                .contains(&sysroot.join("lib/lean").display().to_string())
        );

        // Mismatched configured toolchain vs host lean-toolchain is refused.
        let mismatch = resolve_compiler_with(
            &repo,
            Some("leanprover/lean4:v4.32.2"),
            Some(&host),
            |_, _, _| panic!("should fail before querying lake"),
            |_, _| panic!("should not query lean_prefix"),
            |_| Ok(banner.clone()),
        )
        .unwrap_err();
        assert!(mismatch.contains("disagrees"), "{mismatch}");

        // LEAN_PATH entry escaping host and sysroot is refused.
        let escape = resolve_compiler_with(
            &repo,
            None,
            Some(&host),
            |_, _, var| match var {
                "LEAN_SYSROOT" => Ok(sysroot.display().to_string()),
                "LEAN_PATH" => Ok(outside.display().to_string()),
                other => panic!("unexpected var {other}"),
            },
            |_, _| panic!("should not query lean_prefix"),
            |_| Ok(banner.clone()),
        )
        .unwrap_err();
        assert!(escape.contains("lies outside"), "{escape}");

        // Explicit toolchain without host resolves via lean --print-prefix.
        let tc_only = resolve_compiler_with(
            &repo,
            Some("leanprover/lean4:v4.31.0"),
            None,
            |_, _, _| panic!("should not query lake without host"),
            |_, tc| {
                assert_eq!(tc, "leanprover/lean4:v4.31.0");
                Ok(sysroot.display().to_string())
            },
            |_| Ok(banner.clone()),
        )
        .unwrap();
        assert_eq!(tc_only.lean, sysroot.join("bin").join(lean_exe_name()));
        assert_eq!(
            tc_only.search,
            sysroot.join("lib/lean").display().to_string()
        );

        // Neither host nor toolchain fails closed.
        let unpinned = resolve_compiler_with(
            &repo,
            None,
            None,
            |_, _, _| panic!("should not query lake"),
            |_, _| panic!("should not query lean_prefix"),
            |_| panic!("should not run lean"),
        )
        .unwrap_err();
        assert!(
            unpinned.contains("no Lean toolchain or Lake host"),
            "{unpinned}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn host_toolchain_refuses_symlinks_fifos_and_unvalidated_content_echo() {
        let scratch = ScratchDir::create("verify-lm-tc", false).unwrap();
        let secret = scratch.path().join("secret");
        fs::write(&secret, "TOP_SECRET_VALUE with spaces\n").unwrap();

        // Symlinked lean-toolchain is refused without reading or echoing target.
        let host_link = scratch.path().join("host-link");
        fs::create_dir_all(&host_link).unwrap();
        std::os::unix::fs::symlink(&secret, host_link.join("lean-toolchain")).unwrap();
        let err = resolve_host_toolchain(&host_link, None).unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");
        assert!(!err.contains("TOP_SECRET_VALUE"), "{err}");

        // FIFO lean-toolchain is refused immediately without blocking.
        let host_fifo = scratch.path().join("host-fifo");
        fs::create_dir_all(&host_fifo).unwrap();
        let fifo = host_fifo.join("lean-toolchain");
        let status = Command::new("mkfifo").arg(&fifo).status().unwrap();
        assert!(status.success());
        let err = resolve_host_toolchain(&host_fifo, None).unwrap_err();
        assert!(err.contains("not a regular file"), "{err}");

        // Invalid token in regular lean-toolchain does not echo raw contents.
        let host_bad = scratch.path().join("host-bad");
        fs::create_dir_all(&host_bad).unwrap();
        fs::write(host_bad.join("lean-toolchain"), "--flag SECRET_PAYLOAD\n").unwrap();
        let err = resolve_host_toolchain(&host_bad, None).unwrap_err();
        assert!(err.contains("invalid toolchain specification"), "{err}");
        assert!(!err.contains("SECRET_PAYLOAD"), "{err}");
    }

    #[cfg(unix)]
    #[test]
    fn canonical_search_entry_with_colon_separator_is_refused() {
        let scratch = ScratchDir::create("verify-lm-colon", false).unwrap();
        let host = scratch.path().join("host");
        let sysroot = scratch.path().join("sysroot");
        let colon_dir = host.join("cache:outside");
        let link_lib = host.join(".lake/packages/pkg/.lake/build/lib/lean");
        fs::create_dir_all(&colon_dir).unwrap();
        fs::create_dir_all(link_lib.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(&colon_dir, &link_lib).unwrap();
        fs::create_dir_all(sysroot.join("lib/lean")).unwrap();

        let err =
            verify_host_search_path(&host, &sysroot, &link_lib.display().to_string()).unwrap_err();
        assert!(err.contains("search-path separator"), "{err}");

        // Toolchain-only sysroot whose canonical path carries ':' is also refused.
        let colon_sysroot = scratch.path().join("sys:root");
        fs::create_dir_all(colon_sysroot.join("bin")).unwrap();
        fs::create_dir_all(colon_sysroot.join("lib/lean")).unwrap();
        fs::write(colon_sysroot.join("bin").join(lean_exe_name()), "").unwrap();
        let err = resolve_compiler_with(
            scratch.path(),
            Some("leanprover/lean4:v4.31.0"),
            None,
            |_, _, _| panic!("unused"),
            |_, _| Ok(colon_sysroot.display().to_string()),
            |_| Ok("Lean (version 4.31.0, test, Release)".to_owned()),
        )
        .unwrap_err();
        assert!(err.contains("search-path separator"), "{err}");
    }

    #[cfg(unix)]
    #[test]
    fn sysroot_stdlib_refuses_escaping_symlinks_and_deduplicates_in_sysroot_aliases() {
        let scratch = ScratchDir::create("verify-lm-stdlib", false).unwrap();
        let host = scratch.path().join("host");
        let outside = scratch.path().join("outside");
        fs::create_dir_all(&host).unwrap();
        fs::create_dir_all(&outside).unwrap();

        // Escaping symlink at sysroot/lib/lean is refused in both branches.
        let escaped_sysroot = scratch.path().join("sysroot-escape");
        fs::create_dir_all(escaped_sysroot.join("bin")).unwrap();
        fs::create_dir_all(escaped_sysroot.join("lib")).unwrap();
        fs::write(escaped_sysroot.join("bin").join(lean_exe_name()), "").unwrap();
        std::os::unix::fs::symlink(&outside, escaped_sysroot.join("lib/lean")).unwrap();

        let err = resolve_compiler_with(
            scratch.path(),
            Some("leanprover/lean4:v4.31.0"),
            None,
            |_, _, _| panic!("unused"),
            |_, _| Ok(escaped_sysroot.display().to_string()),
            |_| Ok("Lean (version 4.31.0, test, Release)".to_owned()),
        )
        .unwrap_err();
        assert!(err.contains("resolves outside Lean sysroot"), "{err}");

        let err = verify_host_search_path(&host, &escaped_sysroot, "").unwrap_err();
        assert!(err.contains("resolves outside Lean sysroot"), "{err}");

        // In-sysroot alias (`lib/lean -> share/lean`) deduplicates cleanly when
        // Lake also returns `lib/lean` (no false ambiguity for `Init`).
        let aliased_sysroot = scratch.path().join("sysroot-alias");
        let real_stdlib = aliased_sysroot.join("share/lean");
        fs::create_dir_all(&real_stdlib).unwrap();
        fs::create_dir_all(aliased_sysroot.join("lib")).unwrap();
        fs::write(real_stdlib.join("Init.olean"), b"olean").unwrap();
        std::os::unix::fs::symlink(&real_stdlib, aliased_sysroot.join("lib/lean")).unwrap();

        let lake_path = format!(
            "{}:{}",
            aliased_sysroot.join("lib/lean").display(),
            real_stdlib.display()
        );
        let (search, sysroot_entries) =
            verify_host_search_path(&host, &aliased_sysroot, &lake_path).unwrap();
        let entries: Vec<&str> = search.split(':').filter(|s| !s.is_empty()).collect();
        assert_eq!(entries, [real_stdlib.display().to_string()]);
        assert_eq!(sysroot_entries, BTreeSet::from([real_stdlib]));

        let src = scratch.path().join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(src.join("A.lean"), "import Init\n").unwrap();
        let files = HostFiles::open(&src).unwrap();
        let set = SourceRoots::index(&[("src", &files)])
            .unwrap()
            .close(&[ModuleName::new("A").unwrap()], &BTreeSet::new())
            .unwrap();
        assert!(verify_external_imports(&set, &search, &sysroot_entries, false).is_ok());
    }

    #[test]
    fn verify_external_imports_requires_unique_non_symlink_olean_and_sysroot_for_toolchain() {
        let scratch = ScratchDir::create("verify-lm-ext", false).unwrap();
        let src = scratch.path().join("src");
        let ext = scratch.path().join("ext");
        let sysroot = scratch.path().join("sysroot");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&ext).unwrap();
        fs::create_dir_all(&sysroot).unwrap();
        fs::write(src.join("A.lean"), "import Ext.Lib\n").unwrap();
        let files = HostFiles::open(&src).unwrap();
        let set = SourceRoots::index(&[("src", &files)])
            .unwrap()
            .close(&[ModuleName::new("A").unwrap()], &BTreeSet::new())
            .unwrap();
        let sysroot_set = BTreeSet::from([sysroot.clone()]);
        let search = format!("{}:{}", ext.display(), sysroot.display());

        let missing = verify_external_imports(&set, &search, &sysroot_set, false).unwrap_err();
        assert!(missing.contains("Ext.Lib"), "{missing}");

        fs::create_dir_all(ext.join("Ext")).unwrap();
        fs::write(ext.join("Ext/Lib.olean"), b"fake").unwrap();
        assert!(verify_external_imports(&set, &search, &sysroot_set, false).is_ok());

        // Theorem probing additionally requires `Lean.olean` from the verified sysroot.
        let missing_lean = verify_external_imports(&set, &search, &sysroot_set, true).unwrap_err();
        assert!(missing_lean.contains("Lean"), "{missing_lean}");
        // Host-provided `Lean.olean` (outside sysroot) is refused!
        fs::write(ext.join("Lean.olean"), b"host-lean").unwrap();
        let host_lean = verify_external_imports(&set, &search, &sysroot_set, true).unwrap_err();
        assert!(host_lean.contains("non-sysroot"), "{host_lean}");
        fs::remove_file(ext.join("Lean.olean")).unwrap();
        // Sysroot-provided `Lean.olean` passes.
        fs::write(sysroot.join("Lean.olean"), b"sysroot-lean").unwrap();
        assert!(verify_external_imports(&set, &search, &sysroot_set, true).is_ok());

        // Host-provided `Lean.Custom` or case-folded `lean.Custom` is refused.
        fs::create_dir_all(ext.join("Lean")).unwrap();
        fs::write(ext.join("Lean/Custom.olean"), b"fake").unwrap();
        fs::write(src.join("B.lean"), "import Lean.Custom\n").unwrap();
        let set_b = SourceRoots::index(&[("src", &files)])
            .unwrap()
            .close(&[ModuleName::new("B").unwrap()], &BTreeSet::new())
            .unwrap();
        let host_custom =
            verify_external_imports(&set_b, &search, &sysroot_set, false).unwrap_err();
        assert!(host_custom.contains("non-sysroot"), "{host_custom}");

        fs::create_dir_all(ext.join("lean")).unwrap();
        fs::write(ext.join("lean/Custom.olean"), b"fake").unwrap();
        fs::write(src.join("C.lean"), "import lean.Custom\n").unwrap();
        let set_c = SourceRoots::index(&[("src", &files)])
            .unwrap()
            .close(&[ModuleName::new("C").unwrap()], &BTreeSet::new())
            .unwrap();
        let folded_custom =
            verify_external_imports(&set_c, &search, &sysroot_set, false).unwrap_err();
        assert!(
            folded_custom.contains("non-canonical casing"),
            "{folded_custom}"
        );

        // Ambiguous providers across two search roots are refused.
        let ext2 = scratch.path().join("ext2");
        fs::create_dir_all(ext2.join("Ext")).unwrap();
        fs::write(ext2.join("Ext/Lib.olean"), b"fake2").unwrap();
        let both = format!("{}:{}", ext.display(), ext2.display());
        let ambig = verify_external_imports(&set, &both, &sysroot_set, false).unwrap_err();
        assert!(ambig.contains("ambiguously"), "{ambig}");
    }

    #[cfg(unix)]
    #[test]
    fn verify_external_imports_refuses_symlinked_dirs_and_oleans() {
        let scratch = ScratchDir::create("verify-lm-ext-link", false).unwrap();
        let src = scratch.path().join("src");
        let outside = scratch.path().join("outside");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(outside.join("Ext")).unwrap();
        fs::write(src.join("A.lean"), "import Ext.Lib\n").unwrap();
        fs::write(outside.join("Ext/Lib.olean"), b"outside").unwrap();
        let files = HostFiles::open(&src).unwrap();
        let set = SourceRoots::index(&[("src", &files)])
            .unwrap()
            .close(&[ModuleName::new("A").unwrap()], &BTreeSet::new())
            .unwrap();

        // Symlinked intermediate directory (`ext_dir/Ext -> outside/Ext`).
        let ext_dir = scratch.path().join("ext-dir");
        fs::create_dir_all(&ext_dir).unwrap();
        std::os::unix::fs::symlink(outside.join("Ext"), ext_dir.join("Ext")).unwrap();
        let err = verify_external_imports(
            &set,
            &ext_dir.display().to_string(),
            &BTreeSet::new(),
            false,
        )
        .unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");

        // Symlinked `.olean` file (`ext_file/Ext/Lib.olean -> outside/Ext/Lib.olean`).
        let ext_file = scratch.path().join("ext-file");
        fs::create_dir_all(ext_file.join("Ext")).unwrap();
        std::os::unix::fs::symlink(
            outside.join("Ext/Lib.olean"),
            ext_file.join("Ext/Lib.olean"),
        )
        .unwrap();
        let err = verify_external_imports(
            &set,
            &ext_file.display().to_string(),
            &BTreeSet::new(),
            false,
        )
        .unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");
    }

    #[cfg(unix)]
    #[test]
    fn open_repo_dir_refuses_symlinks() {
        let scratch = ScratchDir::create("verify-lm-link", false).unwrap();
        let repo = scratch.path().join("repo");
        let outside = scratch.path().join("outside");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(&outside).unwrap();
        std::os::unix::fs::symlink(&outside, repo.join("lean")).unwrap();
        let err = open_repo_dir(&repo, "lean").unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");
    }

    #[test]
    fn direct_library_mutation_cannot_bypass_spec_validation() {
        let scratch = ScratchDir::create("verify-lm-direct", false).unwrap();
        fs::create_dir_all(scratch.path().join("lean")).unwrap();
        fs::write(scratch.path().join("lean/A.lean"), "").unwrap();

        let mut manifest = crate::verify::VerifyManifest::parse(
            "[suite.direct.lean_modules]\nroots=['lean']\nmodules=['A']\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        manifest
            .suites
            .get_mut("direct")
            .unwrap()
            .lean_modules
            .as_mut()
            .unwrap()
            .modules
            .clear();

        let err = crate::verify::run_suite(
            manifest.suite("direct").unwrap(),
            scratch.path(),
            None,
            &VerifyOptions::default(),
        )
        .unwrap_err();
        assert!(matches!(err, VerifyError::InvalidManifest(_)), "{err:?}");

        let (trace, result) = crate::verify::run_suites_traced(
            &manifest,
            &["direct".into()],
            scratch.path(),
            &VerifyOptions::default(),
        );
        assert!(matches!(result, Err(VerifyError::InvalidManifest(_))));
        assert_eq!(trace.steps.len(), 1);
        assert_eq!(trace.steps[0].outcome, crate::verify::StepOutcome::Failed);
    }

    proptest! {
        #[test]
        fn last_respects_line_and_byte_bounds_for_arbitrary_utf8(
            text in ".{0,256}",
            lines in 0..20_usize,
            bytes in 0..128_usize,
        ) {
            let kept = last(&text, lines, bytes);
            prop_assert!(kept.len() <= bytes);
            prop_assert!(kept.lines().count() <= lines);
        }

        #[test]
        fn unsafe_roots_and_tokens_are_always_refused(
            prefix in prop_oneof![Just("/"), Just("../"), Just("./"), Just("a/../"), Just("a\\")],
            tail in "[a-zA-Z0-9_]{1,12}",
        ) {
            let bad_path = format!("{prefix}{tail}");
            let spec = LeanModulesSpec {
                roots: vec![bad_path.clone()],
                modules: Vec::new(),
                all: true,
                exclude: Vec::new(),
                theorems: Vec::new(),
                warnings_as_errors: true,
                toolchain: None,
                host: None,
                bind_externals: Vec::new(),
                boundary_policy: None,
            };
            prop_assert!(validate_spec("s", &spec).is_err());

            let bad_host = LeanModulesSpec {
                roots: vec!["lean".into()],
                modules: Vec::new(),
                all: true,
                exclude: Vec::new(),
                theorems: Vec::new(),
                warnings_as_errors: true,
                toolchain: None,
                host: Some(bad_path.clone()),
                bind_externals: Vec::new(),
                boundary_policy: None,
            };
            prop_assert!(validate_spec("s", &bad_host).is_err());

            let bad_policy = LeanModulesSpec {
                roots: vec!["lean".into()],
                modules: Vec::new(),
                all: true,
                exclude: Vec::new(),
                theorems: Vec::new(),
                warnings_as_errors: true,
                toolchain: None,
                host: None,
                bind_externals: Vec::new(),
                boundary_policy: Some(bad_path),
            };
            prop_assert!(validate_spec("s", &bad_policy).is_err());

            let bad_tc = LeanModulesSpec {
                roots: vec!["lean".into()],
                modules: Vec::new(),
                all: true,
                exclude: Vec::new(),
                theorems: Vec::new(),
                warnings_as_errors: true,
                toolchain: Some(format!("-{tail}")),
                host: None,
                bind_externals: Vec::new(),
                boundary_policy: None,
            };
            prop_assert!(validate_spec("s", &bad_tc).is_err());
        }
    }

    #[test]
    fn exclude_handles_missing_descendants_of_owned_roots_and_transitive_importers() {
        let scratch = ScratchDir::create("verify-lm-descendant", false).unwrap();
        fs::create_dir_all(scratch.path().join("lean")).unwrap();
        fs::write(scratch.path().join("lean/A.lean"), "").unwrap();
        fs::write(
            scratch.path().join("lean/B.lean"),
            "import A.Generated.Child\n",
        )
        .unwrap();
        fs::write(scratch.path().join("lean/C.lean"), "import B\n").unwrap();

        let manifest = crate::verify::VerifyManifest::parse(
            "[suite.s.lean_modules]\nroots=['lean']\nall=true\nexclude=['A.Generated']\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        let plan =
            crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), scratch.path()).unwrap();
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, ["A"]);
        assert_eq!(plan.excluded, ["B", "C"]);

        // A non-excluded unprovided descendant under the owned root is still refused.
        fs::write(scratch.path().join("lean/D.lean"), "import A.Missing\n").unwrap();
        let err = crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), scratch.path())
            .unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanModulesFailed { ref detail, .. } if detail.contains("A.Missing")),
            "{err:?}"
        );
    }

    #[test]
    fn exclusion_snapshot_rejects_reintroduced_excluded_modules_and_edits() {
        let scratch = ScratchDir::create("verify-lm-snap", false).unwrap();
        let lean_dir = scratch.path().join("lean");
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(lean_dir.join("Keep.lean"), "").unwrap();
        fs::write(lean_dir.join("Drop.lean"), "").unwrap();

        let files = HostFiles::open(&lean_dir).unwrap();
        let index = SourceRoots::index(&[("lean", &files)]).unwrap();
        let all: Vec<ModuleName> = index.modules().cloned().collect();
        let full = index.close(&all, &BTreeSet::new()).unwrap();
        let drop_name = ModuleName::new("Drop").unwrap();
        let keep_name = ModuleName::new("Keep").unwrap();
        let excluded_ids = BTreeSet::from([full.position(&drop_name).unwrap()]);
        let remaining = vec![keep_name];

        // Mutate `Keep.lean` between the first and second closure to import `Drop`.
        fs::write(lean_dir.join("Keep.lean"), "import Drop\n").unwrap();
        let mutated = index.close(&remaining, &BTreeSet::new()).unwrap();
        let err = verify_exclusion_snapshot(
            &full,
            &excluded_ids,
            &remaining,
            std::slice::from_ref(&drop_name),
            &mutated,
        )
        .unwrap_err();
        assert!(err.contains("changed while computing exclusions"), "{err}");
    }

    #[test]
    fn plan_includes_lean_external_import_and_validates_module_names_for_theorems() {
        let scratch = ScratchDir::create("verify-lm-plan-thm", false).unwrap();
        fs::create_dir_all(scratch.path().join("lean")).unwrap();
        fs::write(scratch.path().join("lean/Demo.lean"), "").unwrap();

        let manifest = crate::verify::VerifyManifest::parse(
            "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.ok']\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        let plan =
            crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), scratch.path()).unwrap();
        assert_eq!(plan.external_imports, ["Lean"]);
        assert_eq!(plan.external_roots, ["Lean"]);
        let encoded = serde_json::to_value(&plan).unwrap();
        assert_eq!(encoded["external_imports"], serde_json::json!(["Lean"]));
        assert_eq!(encoded["external_roots"], serde_json::json!(["Lean"]));

        // Lowercase module name fails upfront during planning when `theorems` is set.
        fs::write(scratch.path().join("lean/lower.lean"), "").unwrap();
        let err = crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), scratch.path())
            .unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanModulesFailed { ref detail, .. } if detail.contains("ASCII PascalCase")),
            "{err:?}"
        );
    }

    #[test]
    fn probe_parser_rejects_spoofed_duplicate_and_truncated_reports() {
        let thm = vec![LeanName::new("Demo.bad").unwrap()];

        // Conflicting text inside unrelated output does not overwrite a real violation.
        let spoofed_unrelated = concat!(
            "Axioms.lean:10:0: info: merci-verify-probe {\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[\"Demo.cheat\"]}\n",
            "Axioms.lean:11:0: info: some-other-log \"merci-verify-probe {\\\"kind\\\":\\\"theorem\\\",\\\"theorem\\\":\\\"Demo.bad\\\",\\\"axioms\\\":[]}\"\n",
            "Axioms.lean:12:0: info: merci-verify-probe {\"kind\":\"done\",\"modules\":1}\n",
        );
        let err = verify_probe_stdout(spoofed_unrelated, &thm, 1).unwrap_err();
        assert!(err.contains("forbidden axiom Demo.cheat"), "{err}");

        // Duplicate framed theorem record (even attempting to overwrite with empty axioms) is rejected.
        let duplicate = concat!(
            "Axioms.lean:10:0: info: merci-verify-probe {\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[\"Demo.cheat\"]}\n",
            "Axioms.lean:11:0: info: merci-verify-probe {\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[]}\n",
            "Axioms.lean:12:0: info: merci-verify-probe {\"kind\":\"done\",\"modules\":1}\n",
        );
        let err = verify_probe_stdout(duplicate, &thm, 1).unwrap_err();
        assert!(err.contains("duplicate theorem report"), "{err}");

        // Missing completion sentinel is rejected.
        let truncated = "Axioms.lean:10:0: info: merci-verify-probe {\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[]}\n";
        let err = verify_probe_stdout(truncated, &thm, 1).unwrap_err();
        assert!(err.contains("missing completion record"), "{err}");

        // Wrong module count in completion sentinel is rejected.
        let wrong_count = concat!(
            "Axioms.lean:10:0: info: merci-verify-probe {\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[]}\n",
            "Axioms.lean:11:0: info: merci-verify-probe {\"kind\":\"done\",\"modules\":2}\n",
        );
        let err = verify_probe_stdout(wrong_count, &thm, 1).unwrap_err();
        assert!(err.contains("checked 2 module(s), expected 1"), "{err}");

        // Control characters, newlines, and oversized names in axiom and unfinished
        // diagnostics are escaped and bounded.
        let evil_axiom = format!("Evil\n\u{1b}[2J{}", "a".repeat(1000));
        let evil_axiom_line = serde_json::json!({
            "kind": "theorem",
            "theorem": "Demo.bad",
            "axioms": [evil_axiom],
        });
        let evil_stdout = format!(
            "Axioms.lean:10:0: info: merci-verify-probe {evil_axiom_line}\n\
             Axioms.lean:11:0: info: merci-verify-probe {{\"kind\":\"done\",\"modules\":1}}\n"
        );
        let err = verify_probe_stdout(&evil_stdout, &thm, 1).unwrap_err();
        assert!(!err.contains('\n') && !err.contains('\u{1b}'), "{err:?}");
        assert!(err.contains("\\u{a}") && err.contains("\\u{1b}"), "{err}");
        assert!(err.len() <= MAX_PROBE_DIAG_BYTES, "len={}", err.len());

        let evil_decl = format!("Unfin\n\u{1b}[31m{}", "b".repeat(1000));
        let evil_unfin_line = serde_json::json!({
            "kind": "unfinished",
            "declaration": evil_decl,
        });
        let evil_unfin_stdout = format!(
            "Axioms.lean:10:0: info: merci-verify-probe {{\"kind\":\"theorem\",\"theorem\":\"Demo.bad\",\"axioms\":[]}}\n\
             Axioms.lean:11:0: info: merci-verify-probe {evil_unfin_line}\n\
             Axioms.lean:12:0: info: merci-verify-probe {{\"kind\":\"done\",\"modules\":1}}\n"
        );
        let err = verify_probe_stdout(&evil_unfin_stdout, &thm, 1).unwrap_err();
        assert!(!err.contains('\n') && !err.contains('\u{1b}'), "{err:?}");
        assert!(err.contains("\\u{a}") && err.contains("\\u{1b}"), "{err}");
        assert!(err.len() <= MAX_PROBE_DIAG_BYTES, "len={}", err.len());
    }

    #[test]
    fn exclusion_discovery_enforces_aggregate_byte_file_and_pending_budgets() {
        let scratch = ScratchDir::create("verify-lm-budget", false).unwrap();
        let lean_dir = scratch.path().join("lean");
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(lean_dir.join("A.lean"), "-- padding 0123456789\n").unwrap();
        fs::write(
            lean_dir.join("B.lean"),
            "import A.Gen.One\nimport A.Gen.Two\n-- padding 0123456789\n",
        )
        .unwrap();
        let files = HostFiles::open(&lean_dir).unwrap();
        let all = vec![ModuleName::new("A").unwrap(), ModuleName::new("B").unwrap()];
        let exclude = vec![ModuleName::new("A.Gen").unwrap()];

        // Aggregate byte limit stops reads immediately.
        let err = discover_excluded_pending_with_limits(
            std::slice::from_ref(&files),
            &all,
            &exclude,
            DiscoveryLimits {
                max_files: 10,
                max_total_bytes: 30,
                max_pending_entries: 10,
                max_pending_bytes: 1024,
            },
        )
        .unwrap_err();
        assert!(err.contains("aggregate byte budget"), "{err}");

        // Pending entry limit stops unbounded pending collection.
        let err = discover_excluded_pending_with_limits(
            std::slice::from_ref(&files),
            &all,
            &exclude,
            DiscoveryLimits {
                max_files: 10,
                max_total_bytes: 1024,
                max_pending_entries: 1,
                max_pending_bytes: 1024,
            },
        )
        .unwrap_err();
        assert!(err.contains("pending entry budget"), "{err}");

        // Lookup budget charges failed multi-root lookups before each read:
        // a single module with one empty root before the provider needs 2 lookups.
        let empty_root = scratch.path().join("empty_root");
        fs::create_dir_all(&empty_root).unwrap();
        let empty_files = HostFiles::open(&empty_root).unwrap();
        let one = [ModuleName::new("B").unwrap()];
        let err = discover_excluded_pending_with_limits(
            &[empty_files, files],
            &one,
            &exclude,
            DiscoveryLimits {
                max_files: 1,
                max_total_bytes: 1024,
                max_pending_entries: 10,
                max_pending_bytes: 1024,
            },
        )
        .unwrap_err();
        assert!(err.contains("lookup budget"), "{err}");
    }

    #[test]
    fn rewrite_external_bindings_enforces_exact_matches_and_comment_safety() {
        let spec = ExternalBindingSpec {
            source: "proofs/Kernel.lean".into(),
            module: "Demo.Kernel".into(),
            replace_import: Some(ImportReplacementSpec {
                from: "Aeneas".into(),
                to: "RustText".into(),
            }),
            bindings: vec![AxiomBindingSpec {
                signature: "foo : Nat → Nat".into(),
                target: "Demo.Model.foo".into(),
            }],
        };

        let good = r##"-- comment mentioning axiom and opaque
/- nested /- block comment with axiom -/ still comment -/
import Aeneas
def label := "string containing axiom and opaque"
def multiline := "line 1
axiom hidden_in_string : False
line 3"
def raw_lit := r#"
axiom hidden_in_raw : False
"#
def quote_char := '"'
def «axiom» := 1
def name_lit := `axiom
axiom foo : Nat → Nat
def my_axiom (x' : Nat) := foo x'
"##;
        let rewritten = rewrite_external_bindings(good, &spec).unwrap();
        assert!(rewritten.contains("import RustText\n"));
        assert!(!rewritten.contains("import Aeneas\n"));
        assert!(rewritten.contains("def foo : Nat → Nat := Demo.Model.foo\n"));
        assert!(rewritten.contains("def «axiom» := 1\n"));
        assert!(rewritten.contains("def my_axiom (x' : Nat) := foo x'\n"));

        for (label, bad, needle) in [
            (
                "unexpected axiom",
                "import Aeneas\naxiom foo : Nat → Nat\naxiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "private axiom",
                "import Aeneas\naxiom foo : Nat → Nat\nprivate axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "opaque declaration",
                "import Aeneas\naxiom foo : Nat → Nat\nopaque extra : Nat\n",
                "unexpected external declaration",
            ),
            (
                "axiom after mid-line block comment close",
                "import Aeneas\naxiom foo : Nat → Nat\n/- comment -/ axiom sneak : False\n",
                "unexpected external declaration",
            ),
            (
                "trailing comment on bound axiom",
                "import Aeneas\naxiom foo : Nat → Nat -- trailing\n",
                "unexpected external declaration",
            ),
            (
                "duplicate bound axiom",
                "import Aeneas\naxiom foo : Nat → Nat\naxiom foo : Nat → Nat\n",
                "duplicate external binding",
            ),
            (
                "missing bound axiom",
                "import Aeneas\ndef ok := 1\n",
                "missing expected axiom",
            ),
            (
                "missing import",
                "axiom foo : Nat → Nat\n",
                "expected exactly 1 `import Aeneas`",
            ),
            (
                "duplicate import",
                "import Aeneas\nimport Aeneas\naxiom foo : Nat → Nat\n",
                "expected exactly 1 `import Aeneas`",
            ),
            (
                "unterminated block comment",
                "import Aeneas\naxiom foo : Nat → Nat\n/- open\n",
                "unterminated block comment",
            ),
            (
                "Lean 4.31 /-/- single-comment opener hides extra axiom",
                "import Aeneas\naxiom foo : Nat → Nat\n/-/- text -/\naxiom extra : False\n-- -/\n",
                "unexpected external declaration",
            ),
            (
                "apparent binding inside multiline string literal",
                "import Aeneas\ndef s := \"\naxiom foo : Nat → Nat\n\"\n",
                "missing expected axiom",
            ),
            (
                "apparent binding inside string gap literal",
                "import Aeneas\ndef s := \"\\\n  axiom foo : Nat → Nat\n\"\n",
                "missing expected axiom",
            ),
            (
                "apparent binding inside raw string literal",
                "import Aeneas\ndef s := r#\"\naxiom foo : Nat → Nat\n\"#\n",
                "missing expected axiom",
            ),
            (
                "apparent binding inside zero-hash raw string literal",
                "import Aeneas\ndef s := r\"\naxiom foo : Nat → Nat\n\"\n",
                "missing expected axiom",
            ),
            (
                "apparent binding inside multiline escaped identifier",
                "import Aeneas\ndef «\naxiom foo : Nat → Nat\n» := 1\n",
                "missing expected axiom",
            ),
            (
                "apparent import inside multiline string literal",
                "def s := \"\nimport Aeneas\n\"\naxiom foo : Nat → Nat\n",
                "expected exactly 1 `import Aeneas`",
            ),
            (
                "axiom immediately after closing multiline string on same line",
                "import Aeneas\naxiom foo : Nat → Nat\ndef s := \"\n\" axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "interpolated string refused conservatively",
                "import Aeneas\naxiom foo : Nat → Nat\ndef s := s!\"hello { \"world\" }\"\n",
                "unsupported interpolated string literal",
            ),
            (
                "unterminated string literal",
                "import Aeneas\naxiom foo : Nat → Nat\ndef s := \"unterminated\n",
                "unterminated string literal",
            ),
            (
                "unterminated raw string literal",
                "import Aeneas\naxiom foo : Nat → Nat\ndef s := r#\"unterminated\n",
                "unterminated raw string literal",
            ),
            (
                "unterminated escaped identifier",
                "import Aeneas\naxiom foo : Nat → Nat\ndef «unterminated := 1\n",
                "unterminated escaped identifier",
            ),
            (
                "unterminated character literal",
                "import Aeneas\naxiom foo : Nat → Nat\ndef c := 'a\n",
                "unterminated character literal",
            ),
            (
                "axiom adjacent to binary numeral",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 0b1axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "axiom adjacent to octal numeral",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 0o7axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "axiom adjacent to scientific numeral",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 1e0axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "axiom adjacent to negative-exponent scientific numeral",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 1.5e-2axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "axiom adjacent to bare-dot numeral",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 1.axiom extra : False\n",
                "unexpected external declaration",
            ),
            (
                "malformed binary numeral refused conservatively",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 0b_\n",
                "expected a digit in numeric literal",
            ),
            (
                "malformed scientific exponent refused conservatively",
                "import Aeneas\naxiom foo : Nat → Nat\ndef n := 1e+\n",
                "missing exponent digits in scientific literal",
            ),
        ] {
            let err = rewrite_external_bindings(bad, &spec).unwrap_err();
            assert!(err.contains(needle), "{label}: {err}");
        }

        // Dense-newline input streams in O(1) auxiliary memory without per-line vectors.
        let mut dense = String::with_capacity(200_128);
        dense.push_str("import Aeneas\n");
        for _ in 0..200_000 {
            dense.push('\n');
        }
        dense.push_str("axiom foo : Nat → Nat\n");
        let rewritten_dense = rewrite_external_bindings(&dense, &spec).unwrap();
        assert!(rewritten_dense.starts_with("import RustText\n"));
        assert!(rewritten_dense.ends_with("def foo : Nat → Nat := Demo.Model.foo\n"));
    }

    #[test]
    fn bind_externals_scales_linearithmically_and_enforces_binding_and_root_limits() {
        // Rewriting MAX_EXTERNAL_BINDINGS distinct bindings uses map lookup, not O(N^2).
        let mut source = String::from("import Aeneas\n");
        let mut bindings = Vec::with_capacity(MAX_EXTERNAL_BINDINGS);
        for i in 0..MAX_EXTERNAL_BINDINGS {
            let sig = format!("f{i} : Nat");
            source.push_str(&format!("axiom {sig}\n"));
            bindings.push(AxiomBindingSpec {
                signature: sig,
                target: format!("Model.f{i}"),
            });
        }
        let spec = ExternalBindingSpec {
            source: "proofs/Many.lean".into(),
            module: "Demo.Many".into(),
            replace_import: Some(ImportReplacementSpec {
                from: "Aeneas".into(),
                to: "RustText".into(),
            }),
            bindings: bindings.clone(),
        };
        let rewritten = rewrite_external_bindings(&source, &spec).unwrap();
        assert!(rewritten.contains("def f0 : Nat := Model.f0\n"));
        assert!(rewritten.contains(&format!(
            "def f{last} : Nat := Model.f{last}\n",
            last = MAX_EXTERNAL_BINDINGS - 1
        )));

        // Exceeding MAX_EXTERNAL_BINDINGS is rejected at manifest validation.
        bindings.push(AxiomBindingSpec {
            signature: "overflow : Nat".into(),
            target: "Model.overflow".into(),
        });
        let too_many = LeanModulesSpec {
            roots: vec!["lean".into()],
            modules: Vec::new(),
            all: true,
            exclude: Vec::new(),
            theorems: Vec::new(),
            warnings_as_errors: true,
            toolchain: None,
            host: None,
            bind_externals: vec![ExternalBindingSpec {
                source: "proofs/Many.lean".into(),
                module: "Demo.Many".into(),
                replace_import: None,
                bindings,
            }],
            boundary_policy: None,
        };
        let err = validate_spec("s", &too_many).unwrap_err();
        assert!(
            matches!(err, VerifyError::InvalidManifest(ref msg) if msg.contains("exceeds maximum")),
            "{err:?}"
        );

        // Configuring the reserved `<bound>` root label is refused.
        let reserved = LeanModulesSpec {
            roots: vec![BOUND_ROOT_LABEL.into()],
            modules: Vec::new(),
            all: true,
            exclude: Vec::new(),
            theorems: Vec::new(),
            warnings_as_errors: true,
            toolchain: None,
            host: None,
            bind_externals: Vec::new(),
            boundary_policy: None,
        };
        let err = validate_spec("s", &reserved).unwrap_err();
        assert!(
            matches!(err, VerifyError::InvalidManifest(ref msg) if msg.contains("reserved")),
            "{err:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn bind_externals_refuses_symlinks_fifos_and_mid_compile_source_changes() {
        let scratch = ScratchDir::create("verify-lm-bind-sec", false).unwrap();
        let repo = scratch.path().join("repo");
        let outside_dir = scratch.path().join("outside");
        let outside_file = outside_dir.join("Real.lean");
        fs::create_dir_all(repo.join("proofs")).unwrap();
        fs::create_dir_all(&outside_dir).unwrap();
        fs::write(&outside_file, "axiom foo : Nat\n").unwrap();

        // Symlinked bound source is refused.
        std::os::unix::fs::symlink(&outside_file, repo.join("proofs/Link.lean")).unwrap();
        let err = read_repo_file_no_symlink(&repo, "proofs/Link.lean").unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");

        // FIFO bound source is refused without blocking.
        let fifo = repo.join("proofs/Fifo.lean");
        assert!(
            Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .unwrap()
                .success()
        );
        let err = read_repo_file_no_symlink(&repo, "proofs/Fifo.lean").unwrap_err();
        assert!(err.contains("not a regular file"), "{err}");

        // Mutating a bound source file during compilation is caught.
        let real = repo.join("proofs/Real.lean");
        fs::write(&real, "axiom foo : Nat\n").unwrap();
        let rel = "proofs/Real.lean".to_owned();
        let orig = read_repo_file_no_symlink(&repo, &rel).unwrap();
        assert!(verify_bound_sources_unchanged(&repo, &[(rel.clone(), orig.clone())]).is_ok());
        fs::write(&real, "axiom bar : Nat\n").unwrap();
        let err =
            verify_bound_sources_unchanged(&repo, &[(rel.clone(), orig.clone())]).unwrap_err();
        assert!(err.contains("changed while it was compiled"), "{err}");

        // Replacing an intermediate parent directory with a symlink to an outside
        // directory containing an identical copy is refused during stability verification.
        fs::remove_dir_all(repo.join("proofs")).unwrap();
        std::os::unix::fs::symlink(&outside_dir, repo.join("proofs")).unwrap();
        let err = verify_bound_sources_unchanged(&repo, &[(rel, orig)]).unwrap_err();
        assert!(err.contains("symbolic link"), "{err}");
    }

    #[test]
    fn plan_lean_modules_refuses_unmatched_exclude_and_all_excluded() {
        let scratch = ScratchDir::create("verify-lm-exclude", false).unwrap();
        fs::create_dir_all(scratch.path().join("lean")).unwrap();
        fs::write(scratch.path().join("lean/Base.lean"), "").unwrap();
        fs::write(scratch.path().join("lean/Dep.lean"), "import Base\n").unwrap();

        let typo = crate::verify::VerifyManifest::parse(
            "[suite.s.lean_modules]\nroots=['lean']\nall=true\nexclude=['Nonexistent']\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        let err =
            crate::verify::plan_lean_modules(typo.suite("s").unwrap(), scratch.path()).unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanModulesFailed { ref detail, .. } if detail.contains("matched no indexed module")),
            "{err:?}"
        );

        let empty = crate::verify::VerifyManifest::parse(
            "[suite.s.lean_modules]\nroots=['lean']\nall=true\nexclude=['Base']\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        let err = crate::verify::plan_lean_modules(empty.suite("s").unwrap(), scratch.path())
            .unwrap_err();
        assert!(
            matches!(err, VerifyError::LeanModulesFailed { ref detail, .. } if detail.contains("all indexed Lean modules were excluded")),
            "{err:?}"
        );
    }

    #[test]
    fn plan_lean_modules_respects_concurrent_capture_write_lease() {
        let scratch = ScratchDir::create("verify-lm-plan-lock", false).unwrap();
        let proofs = scratch.path().join("proofs");
        fs::create_dir_all(&proofs).unwrap();
        fs::create_dir_all(scratch.path().join("lean")).unwrap();
        fs::write(scratch.path().join("lean/A.lean"), "").unwrap();

        let manifest = crate::verify::VerifyManifest::parse(
            "[suite.s.lean_modules]\nroots=['lean']\nall=true\n",
            Path::new("verify.toml"),
        )
        .unwrap();
        let _writer = crate::capture::extract::lock_proofs_dir(
            &proofs,
            crate::capture::extract::CaptureAction::Write,
        )
        .unwrap();
        let err = crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), scratch.path())
            .unwrap_err();
        assert!(
            matches!(err, VerifyError::CaptureFailed { ref detail, .. } if detail.contains("another merci capture")),
            "{err:?}"
        );
    }

    /// Stand-in `lean` matching the checks of `src/lean_build/tests.rs`, plus
    /// synthetic framed `Axioms.lean` probe responses keyed on theorem suffixes:
    /// `*.ok` -> ceiling axioms; `*.cheat` -> forbidden custom axiom;
    /// `*.sorry_thm` -> `sorryAx`; `*.unfinished_thm` -> `unfinished` record;
    /// `*.not_prop` -> error on the `example : Prop` line.
    #[cfg(unix)]
    const STAND_IN_LEAN: &str = r##"#!/bin/sh
if [ "$1" = "Axioms.lean" ]; then
  first=${LEAN_PATH%%:*}
  mod_count=0
  while IFS= read -r line; do
    case $line in
      "import Lean") ;;
      "import "*) path=$(printf '%s' "${line#import }" | tr . /)
        [ -f "$first/$path.olean" ] || { echo "Axioms.lean:1:0: error: unknown $path"; exit 1; }
        mod_count=$((mod_count + 1)) ;;
    esac
  done < "Axioms.lean"
  lineno=0
  while IFS= read -r line; do
    lineno=$((lineno + 1))
    case $line in
      "example : Prop := type_of% @"*.not_prop)
        echo "Axioms.lean:$lineno:0: error: type mismatch"
        exit 1 ;;
      "#eval MerciVerifyProbe.report \`\`"*.ok)
        name=${line##*\`\`}
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"theorem","theorem":"%s","axioms":["propext","Classical.choice","Quot.sound"]}\n' "$lineno" "$name" ;;
      "#eval MerciVerifyProbe.report \`\`"*.cheat)
        name=${line##*\`\`}
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"theorem","theorem":"%s","axioms":["propext","Demo.custom_axiom"]}\n' "$lineno" "$name" ;;
      "#eval MerciVerifyProbe.report \`\`"*.sorry_thm)
        name=${line##*\`\`}
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"theorem","theorem":"%s","axioms":["sorryAx"]}\n' "$lineno" "$name" ;;
      "#eval MerciVerifyProbe.report \`\`"*.unfinished_thm)
        name=${line##*\`\`}
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"theorem","theorem":"%s","axioms":[]}\n' "$lineno" "$name"
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"unfinished","declaration":"Demo.helper_sorry"}\n' "$lineno" ;;
    esac
  done < "Axioms.lean"
  printf 'Axioms.lean:%d:0: info: merci-verify-probe {"kind":"done","modules":%d}\n' "$lineno" "$mod_count"
  exit 0
fi
warn_as_error=0
for arg; do file=$arg; done
while [ $# -gt 1 ]; do
  case $1 in
    -o) olean=$2; shift ;;
    -i) ilean=$2; shift ;;
    -DwarningAsError=true) warn_as_error=1 ;;
  esac
  shift
done
first=${LEAN_PATH%%:*}
while IFS= read -r line; do
  case $line in
    "import Ext."*) ;;
    "import "*) path=$(printf '%s' "${line#import }" | tr . /)
      [ -f "$first/$path.olean" ] || { echo "$file: unknown $path"; exit 3; } ;;
  esac
done < "$file"
grep -q DATA "$file" && { [ -f "$(dirname "$file")/data.txt" ] || { echo "$file: no data.txt"; exit 4; }; }
grep -q WARN "$file" && [ "$warn_as_error" -eq 1 ] && { echo "$file:1:0: error: warning treated as error"; exit 2; }
grep -q FAIL "$file" && { echo "$file:1:0: error: refused"; exit 1; }
: > "$olean"; : > "$ilean"
"##;

    #[cfg(unix)]
    mod stand_in {
        use std::os::unix::fs::PermissionsExt as _;

        use super::*;
        use crate::verify::{StepOutcome, VerifyManifest, run_suites_traced_with_lean};

        struct Fixture {
            scratch: ScratchDir,
            repo: PathBuf,
            compiler: ResolvedLean,
        }

        impl Fixture {
            fn new(files: &[(&str, &str)], externals: &[&str]) -> Self {
                let scratch = ScratchDir::create("verify-lean-modules", false).unwrap();
                let lean = scratch.path().join("lean");
                fs::write(&lean, STAND_IN_LEAN).unwrap();
                fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();

                let ext = scratch.path().join("ext");
                let sysroot = scratch.path().join("sysroot");
                fs::create_dir_all(&ext).unwrap();
                fs::create_dir_all(&sysroot).unwrap();
                for rel in externals {
                    let root_name = rel
                        .split('/')
                        .next()
                        .unwrap_or("")
                        .trim_end_matches(".olean");
                    let dest_root = if is_toolchain_root(root_name) {
                        &sysroot
                    } else {
                        &ext
                    };
                    let file = dest_root.join(rel);
                    fs::create_dir_all(file.parent().unwrap()).unwrap();
                    fs::write(file, b"olean").unwrap();
                }

                let repo = scratch.path().join("repo");
                fs::create_dir_all(&repo).unwrap();
                for (path, text) in files {
                    let file = repo.join(path);
                    fs::create_dir_all(file.parent().unwrap()).unwrap();
                    fs::write(file, text).unwrap();
                }

                Self {
                    scratch,
                    repo,
                    compiler: ResolvedLean {
                        lean,
                        search: format!("{}:{}", ext.display(), sysroot.display()),
                        sysroot_entries: BTreeSet::from([sysroot]),
                        sysroot: None,
                        version: "Lean (version 4.31.0, stand-in)".to_owned(),
                    },
                }
            }

            fn run(
                &self,
                toml: &str,
                suites: &[&str],
                options: &VerifyOptions,
            ) -> (
                crate::verify::VerificationTrace,
                Result<Vec<crate::verify::SuiteOutcome>, VerifyError>,
            ) {
                let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
                let names: Vec<String> = suites.iter().map(|s| (*s).to_owned()).collect();
                run_suites_traced_with_lean(
                    &manifest,
                    &names,
                    &self.repo,
                    options,
                    self.compiler.clone(),
                )
            }
        }

        #[test]
        fn multi_root_all_and_explicit_closure_execute_with_stand_in_lean() {
            let fixture = Fixture::new(
                &[
                    ("lean/Merci/Core.lean", "import Ext.Lib\n-- DATA\n"),
                    ("lean/Merci/data.txt", "beside module\n"),
                    ("tests/formal/Exp.lean", "import Merci.Core\n"),
                    ("tests/formal/Broken.lean", "-- FAIL\n"),
                ],
                &["Ext/Lib.olean"],
            );

            // Explicit `modules` compiles only the closure of `Exp`, ignoring `Broken`.
            let explicit_toml = r#"
[suite.formal.lean_modules]
roots = ["lean", "tests/formal"]
modules = ["Exp"]
"#;
            let (trace, result) =
                fixture.run(explicit_toml, &["formal"], &VerifyOptions::default());
            let outcomes = result.unwrap();
            assert_eq!(outcomes.len(), 1);
            assert!(outcomes[0].lean_built);
            assert_eq!(
                serde_json::to_value(trace.steps).unwrap(),
                serde_json::json!([
                    {"suite": "formal", "check": "lean_modules", "outcome": "executed"}
                ])
            );

            // Removing `Broken.lean` lets `all = true` compile every root module.
            fs::remove_file(fixture.repo.join("tests/formal/Broken.lean")).unwrap();
            let all_toml = r#"
[suite.formal.lean_modules]
roots = ["lean", "tests/formal"]
all = true
"#;
            let (trace, result) = fixture.run(all_toml, &["formal"], &VerifyOptions::default());
            assert!(result.unwrap()[0].lean_built);
            assert_eq!(trace.steps.len(), 1);
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);
        }

        #[test]
        fn warnings_as_errors_is_enforced_by_default_and_configurable() {
            let fixture = Fixture::new(&[("lean/Warn.lean", "-- WARN\n")], &[]);
            let strict = "[suite.s.lean_modules]\nroots=['lean']\nall=true\n";
            let (trace, result) = fixture.run(strict, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("warning treated as error")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            let relaxed =
                "[suite.s.lean_modules]\nroots=['lean']\nall=true\nwarnings_as_errors=false\n";
            let (trace, result) = fixture.run(relaxed, &["s"], &VerifyOptions::default());
            assert!(result.is_ok(), "{result:?}");
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);
        }

        #[test]
        fn failed_module_attributes_serial_first_failure_and_blocks_remainder() {
            let fixture = Fixture::new(
                &[
                    ("lean/X.lean", "-- FAIL\n"),
                    ("lean/Y.lean", "-- FAIL\n"),
                    ("lean/Z.lean", "import X\nimport Y\n"),
                ],
                &[],
            );
            let toml = r#"
[suite.formal.lean_modules]
roots = ["lean"]
modules = ["Z"]

[suite.later]
cargo_test = true
"#;
            let (trace, result) =
                fixture.run(toml, &["formal", "later"], &VerifyOptions::default());
            // Canonical order puts X before Y, so serial-equivalent attribution reports X.
            let Err(VerifyError::LeanModulesFailed { suite, detail }) = result else {
                panic!("expected LeanModulesFailed, got {result:?}");
            };
            assert_eq!(suite, "formal");
            assert!(detail.starts_with("X (X.lean) failed:"), "{detail}");
            assert!(detail.contains("error: refused"), "{detail}");
            assert_eq!(
                serde_json::to_value(trace.steps).unwrap(),
                serde_json::json!([
                    {"suite": "formal", "check": "lean_modules", "outcome": "failed"},
                    {"suite": "later", "check": "cargo_test", "outcome": "blocked"}
                ])
            );
        }

        #[test]
        fn refuses_empty_all_root_cycles_and_missing_external_oleans() {
            let fixture = Fixture::new(&[], &[]);
            fs::create_dir_all(fixture.repo.join("empty")).unwrap();
            let empty_toml = "[suite.s.lean_modules]\nroots=['empty']\nall=true\n";
            let (trace, result) = fixture.run(empty_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("no Lean modules")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // Cycle refused before lean runs.
            let cycle = Fixture::new(
                &[("lean/A.lean", "import B\n"), ("lean/B.lean", "import A\n")],
                &[],
            );
            let cycle_toml = "[suite.s.lean_modules]\nroots=['lean']\nall=true\n";
            let (trace, result) = cycle.run(cycle_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("import cycle")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // Missing external `.olean` refused before lean runs.
            let missing_ext = Fixture::new(&[("lean/A.lean", "import Ext.Missing\n")], &[]);
            let (trace, result) = missing_ext.run(cycle_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("Ext.Missing")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);
            let _ = &fixture.scratch;
        }

        #[test]
        fn theorem_axiom_probe_enforces_ceiling_prop_and_no_unfinished() {
            let fixture = Fixture::new(&[("lean/Demo.lean", "")], &["Lean.olean"]);

            // Theorem depending only on AXIOM_CEILING passes.
            let ok_toml =
                "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.ok']\n";
            let (trace, result) = fixture.run(ok_toml, &["s"], &VerifyOptions::default());
            assert!(result.is_ok(), "{result:?}");
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);

            // Custom axiom outside AXIOM_CEILING fails.
            let cheat_toml =
                "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.cheat']\n";
            let (trace, result) = fixture.run(cheat_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("forbidden axiom Demo.custom_axiom")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // `sorryAx` fails.
            let sorry_toml =
                "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.sorry_thm']\n";
            let (trace, result) = fixture.run(sorry_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("sorryAx")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // Unfinished declaration anywhere in the compiled modules fails.
            let unfinished_toml = "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.unfinished_thm']\n";
            let (trace, result) = fixture.run(unfinished_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("Demo.helper_sorry")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // Non-Prop declaration fails with clear theorem attribution.
            let non_prop_toml =
                "[suite.s.lean_modules]\nroots=['lean']\nall=true\ntheorems=['Demo.not_prop']\n";
            let (trace, result) = fixture.run(non_prop_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(result, Err(VerifyError::LeanModulesFailed { ref detail, .. }) if detail.contains("Demo.not_prop is not a theorem")),
                "{result:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);
        }

        #[test]
        fn exclude_omits_excluded_modules_and_dependents_from_compile() {
            let fixture = Fixture::new(
                &[
                    ("lean/Good.lean", ""),
                    ("lean/BadBase.lean", "-- FAIL\n"),
                    ("lean/BadDep.lean", "import BadBase\n"),
                ],
                &[],
            );
            let toml = "[suite.s.lean_modules]\nroots=['lean']\nall=true\nexclude=['BadBase']\n";
            let (trace, result) = fixture.run(toml, &["s"], &VerifyOptions::default());
            assert!(result.is_ok(), "{result:?}");
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);
        }

        #[test]
        fn bind_externals_stages_rewritten_module_in_import_order_without_mutating_source() {
            let kernel_src = "import Ext.Aeneas\naxiom strLen : Nat\n";
            let fixture = Fixture::new(
                &[
                    ("lean/RustText.lean", "import Ext.Aeneas\n"),
                    ("proofs/Completion/Kernel.lean", kernel_src),
                    ("tests/formal/Adapter.lean", "import Completion.Kernel\n"),
                ],
                &["Ext/Aeneas.olean", "Lean.olean"],
            );
            let toml = r#"
[suite.ext.lean_modules]
roots = ["lean", "tests/formal"]
all = true
theorems = ["Adapter.ok"]

[[suite.ext.lean_modules.bind_externals]]
source = "proofs/Completion/Kernel.lean"
module = "Completion.Kernel"
replace_import = { from = "Ext.Aeneas", to = "RustText" }
bindings = [{ signature = "strLen : Nat", target = "RustText.byteLen" }]
"#;
            let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
            let plan =
                crate::verify::plan_lean_modules(manifest.suite("ext").unwrap(), &fixture.repo)
                    .unwrap();
            let order: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
            assert_eq!(order, ["RustText", "Completion.Kernel", "Adapter"]);
            assert_eq!(plan.modules[1].root, BOUND_ROOT_LABEL);
            assert!(plan.roots.contains(&BOUND_ROOT_LABEL.to_owned()));

            let (trace, result) = fixture.run(toml, &["ext"], &VerifyOptions::default());
            assert!(result.is_ok(), "{result:?}");
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);
            // The committed source file on disk is never modified.
            assert_eq!(
                fs::read_to_string(fixture.repo.join("proofs/Completion/Kernel.lean")).unwrap(),
                kernel_src
            );
        }

        #[test]
        fn boundary_policy_blocks_before_compile_rejects_stand_ins_symlinks_and_passes_when_clean()
        {
            let policy = r#"
[[class]]
name = "core"
origin = "workspace"
prefixes = ["Core"]

[[lane]]
name = "core"
origin = "workspace"
prefixes = ["Core"]
allows = ["core"]
"#;
            let fixture = Fixture::new(
                &[
                    ("lean/Core/A.lean", "import Secret\n"),
                    ("lean/Secret.lean", ""),
                    ("proofs/policy.toml", policy),
                ],
                &[],
            );
            let toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/policy.toml"
"#;
            // Violation fails in both `plan_lean_modules` and `verify run` before compiling.
            let manifest = VerifyManifest::parse(toml, Path::new("verify.toml")).unwrap();
            let plan_err =
                crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap_err();
            assert!(
                matches!(
                    plan_err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("lane core: Core.A may not import Secret")
                ),
                "{plan_err:?}"
            );
            let (trace, run_err) = fixture.run(toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(
                    run_err,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("boundary policy `proofs/policy.toml` failed")
                ),
                "{run_err:?}"
            );
            assert_eq!(trace.steps[0].outcome, StepOutcome::Failed);

            // Removing the forbidden import lets both plan and run pass.
            fs::write(fixture.repo.join("lean/Core/A.lean"), "").unwrap();
            let plan =
                crate::verify::plan_lean_modules(manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap();
            assert_eq!(plan.boundary_policy.as_deref(), Some("proofs/policy.toml"));
            let (trace, run_ok) = fixture.run(toml, &["s"], &VerifyOptions::default());
            assert!(run_ok.is_ok(), "{run_ok:?}");
            assert_eq!(trace.steps[0].outcome, StepOutcome::Executed);

            // Lake [stand_ins] are refused for Lake-less lean_modules.
            let stand_in_policy = format!(
                "{policy}\n[stand_ins.foo]\nsha256 = \"{}\"\n[stand_ins.foo.lakefile]\nname = \"foo\"\n",
                "a".repeat(64)
            );
            fs::write(fixture.repo.join("proofs/standin.toml"), stand_in_policy).unwrap();
            let stand_in_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/standin.toml"
"#;
            let stand_in_manifest =
                VerifyManifest::parse(stand_in_toml, Path::new("verify.toml")).unwrap();
            let err = crate::verify::plan_lean_modules(
                stand_in_manifest.suite("s").unwrap(),
                &fixture.repo,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("Lake [stand_ins]")
                ),
                "{err:?}"
            );

            // Symlinked boundary policy is refused.
            let outside_policy = fixture.scratch.path().join("outside-policy.toml");
            fs::write(&outside_policy, policy).unwrap();
            std::os::unix::fs::symlink(&outside_policy, fixture.repo.join("proofs/link.toml"))
                .unwrap();
            let link_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/link.toml"
"#;
            let link_manifest = VerifyManifest::parse(link_toml, Path::new("verify.toml")).unwrap();
            let err =
                crate::verify::plan_lean_modules(link_manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("symbolic link")
                ),
                "{err:?}"
            );

            // Oversized boundary policy is refused.
            let huge = "#".repeat((MAX_POLICY_BYTES as usize) + 1);
            fs::write(fixture.repo.join("proofs/huge.toml"), huge).unwrap();
            let huge_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/huge.toml"
"#;
            let huge_manifest = VerifyManifest::parse(huge_toml, Path::new("verify.toml")).unwrap();
            let err =
                crate::verify::plan_lean_modules(huge_manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("exceeds maximum size")
                ),
                "{err:?}"
            );

            // Misspelled policy rules/selectors are refused in both `plan` and `run`.
            fs::write(
                fixture.repo.join("proofs/typo.toml"),
                "[[no_paths]]\nname = \"x\"\n",
            )
            .unwrap();
            let typo_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/typo.toml"
"#;
            let typo_manifest = VerifyManifest::parse(typo_toml, Path::new("verify.toml")).unwrap();
            let err =
                crate::verify::plan_lean_modules(typo_manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("unknown key")
                ),
                "{err:?}"
            );
            let (_, run_typo) = fixture.run(typo_toml, &["s"], &VerifyOptions::default());
            assert!(
                matches!(
                    run_typo,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("unknown key")
                ),
                "{run_typo:?}"
            );

            // Oversized malformed policy diagnostic is quoted and bounded (no raw ESC sequences).
            let raw_esc = format!("\x1b[31m{}\x1b[0m = [", "z".repeat(4096));
            fs::write(fixture.repo.join("proofs/bad_diag.toml"), raw_esc).unwrap();
            let bad_diag_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/bad_diag.toml"
"#;
            let bad_diag_manifest =
                VerifyManifest::parse(bad_diag_toml, Path::new("verify.toml")).unwrap();
            let err = crate::verify::plan_lean_modules(
                bad_diag_manifest.suite("s").unwrap(),
                &fixture.repo,
            )
            .unwrap_err();
            let VerifyError::LeanModulesFailed { detail, .. } = err else {
                panic!("expected LeanModulesFailed, got {err:?}");
            };
            assert!(!detail.contains('\x1b'), "raw ESC leaked: {detail:?}");
            assert!(
                detail.len() < MAX_PROBE_DIAG_BYTES + 256,
                "unbounded diagnostic ({} bytes)",
                detail.len()
            );

            // Missing boundary policy reports a boundary-policy error (not "bound source").
            let missing_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/does_not_exist.toml"
"#;
            let missing_manifest =
                VerifyManifest::parse(missing_toml, Path::new("verify.toml")).unwrap();
            let err = crate::verify::plan_lean_modules(
                missing_manifest.suite("s").unwrap(),
                &fixture.repo,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("boundary policy file not found")
                ),
                "{err:?}"
            );

            // Mutating the boundary policy after planning is caught by `verify_policy_unchanged`.
            let snapshot = Some((
                "proofs/policy.toml".to_owned(),
                fs::read_to_string(fixture.repo.join("proofs/policy.toml")).unwrap(),
            ));
            assert!(verify_policy_unchanged(&fixture.repo, snapshot.as_ref()).is_ok());
            fs::write(fixture.repo.join("proofs/policy.toml"), "# mutated\n").unwrap();
            let err = verify_policy_unchanged(&fixture.repo, snapshot.as_ref()).unwrap_err();
            assert!(err.contains("changed while modules were compiled"), "{err}");
        }

        #[test]
        fn anchor_dependent_boundary_policy_requires_explicit_modules_and_enforces_on_them() {
            let anchor_policy = r#"
[[no_path]]
name = "anchors-no-secret"
from_anchors = true
[no_path.to]
modules = ["Secret"]
"#;
            let fixture = Fixture::new(
                &[
                    ("lean/Entry.lean", "import Secret\n"),
                    ("lean/Secret.lean", ""),
                    ("lean/Excluded.lean", ""),
                    ("proofs/anchor.toml", anchor_policy),
                ],
                &[],
            );

            // `all = true` (without exclude) refuses anchor-dependent policy.
            let all_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/anchor.toml"
"#;
            let all_manifest = VerifyManifest::parse(all_toml, Path::new("verify.toml")).unwrap();
            let err =
                crate::verify::plan_lean_modules(all_manifest.suite("s").unwrap(), &fixture.repo)
                    .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("anchor-dependent")
                ),
                "{err:?}"
            );

            // `all = true` with `exclude` ALSO refuses anchor-dependent policy.
            let all_excl_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
exclude = ["Excluded"]
boundary_policy = "proofs/anchor.toml"
"#;
            let all_excl_manifest =
                VerifyManifest::parse(all_excl_toml, Path::new("verify.toml")).unwrap();
            let err = crate::verify::plan_lean_modules(
                all_excl_manifest.suite("s").unwrap(),
                &fixture.repo,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("anchor-dependent")
                ),
                "{err:?}"
            );

            // Explicit `modules` supplies anchors and enforces `from_anchors = true`.
            let explicit_toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
modules = ["Entry"]
boundary_policy = "proofs/anchor.toml"
"#;
            let explicit_manifest =
                VerifyManifest::parse(explicit_toml, Path::new("verify.toml")).unwrap();
            let err = crate::verify::plan_lean_modules(
                explicit_manifest.suite("s").unwrap(),
                &fixture.repo,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("anchors-no-secret")
                ),
                "{err:?}"
            );

            // Removing the forbidden import from the explicit anchor lets it pass.
            fs::write(fixture.repo.join("lean/Entry.lean"), "").unwrap();
            assert!(
                crate::verify::plan_lean_modules(
                    explicit_manifest.suite("s").unwrap(),
                    &fixture.repo
                )
                .is_ok()
            );
        }

        #[test]
        fn lean_modules_outcome_records_exact_digests_bundle_theorems_and_boundary() {
            use sha2::{Digest as _, Sha256};

            let base_src = "theorem ok : True := trivial\n";
            let top_src = "import Base\ntheorem ok : True := Base.ok\n";
            let policy_src = "[trust]\nforbid_sorry = true\nforbid_axiom = true\n";
            let make_stand_in = |tag: &str, mutate_on_probe: bool| -> String {
                let probe_hook = if mutate_on_probe {
                    "first=${LEAN_PATH%%:*}\n  printf 'tampered\\n' > \"$first/Base.olean\"\n"
                } else {
                    ""
                };
                format!(
                    r##"#!/bin/sh
if [ "$1" = "Axioms.lean" ]; then
  {probe_hook}mod_count=0
  lineno=0
  while IFS= read -r line; do
    lineno=$((lineno + 1))
    case "$line" in
      "import Lean") ;;
      "import "*) mod_count=$((mod_count + 1)) ;;
      "#eval MerciVerifyProbe.report ``"*.ok)
        name=${{line##*\`\`}}
        printf 'Axioms.lean:%d:0: info: merci-verify-probe {{"kind":"theorem","theorem":"%s","axioms":["propext","Classical.choice","Quot.sound"]}}\n' "$lineno" "$name" ;;
    esac
  done < "Axioms.lean"
  printf 'Axioms.lean:%d:0: info: merci-verify-probe {{"kind":"done","modules":%d}}\n' "$lineno" "$mod_count"
  exit 0
fi
for arg; do file=$arg; done
while [ $# -gt 1 ]; do
  case $1 in
    -o) olean=$2; shift ;;
    -i) ilean=$2; shift ;;
  esac
  shift
done
printf '{tag}:%s\n' "$file" > "$olean"
: > "$ilean"
"##
                )
            };

            let fixture = Fixture::new(
                &[
                    ("lean/Base.lean", base_src),
                    ("lean/Top.lean", top_src),
                    ("proofs/policy.toml", policy_src),
                ],
                &["Lean.olean"],
            );
            fs::write(&fixture.compiler.lean, make_stand_in("v1", false)).unwrap();

            let toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
boundary_policy = "proofs/policy.toml"
theorems = ["Top.ok", "Base.ok"]
"#;

            let (_trace, result) = fixture.run(toml, &["s"], &VerifyOptions::default());
            let outcomes = result.unwrap();
            assert_eq!(outcomes.len(), 1);
            assert!(outcomes[0].lean_built);
            let lm = outcomes[0]
                .lean_modules
                .as_ref()
                .expect("lean_modules outcome recorded");

            let base_src_sha = wills::Sha256::of(base_src.as_bytes()).to_string();
            let top_src_sha = wills::Sha256::of(top_src.as_bytes()).to_string();
            let base_olean_sha = wills::Sha256::of(b"v1:Base.lean\n").to_string();
            let top_olean_sha = wills::Sha256::of(b"v1:Top.lean\n").to_string();
            assert_ne!(base_olean_sha, top_olean_sha);
            assert_eq!(lm.modules.len(), 2);
            assert_eq!(lm.modules[0].name, "Base");
            assert_eq!(lm.modules[0].source_sha256, base_src_sha);
            assert_eq!(lm.modules[0].olean_sha256, base_olean_sha);
            assert_eq!(lm.modules[1].name, "Top");
            assert_eq!(lm.modules[1].source_sha256, top_src_sha);
            assert_eq!(lm.modules[1].olean_sha256, top_olean_sha);

            // Independently recompute the domain-separated bundle SHA-256.
            let mut expected_bundle = Sha256::new();
            expected_bundle.update(b"merci.lean_modules.bundle.v1\n");
            expected_bundle.update(format!("Base\0{base_src_sha}\0{base_olean_sha}\n"));
            expected_bundle.update(format!("Top\0{top_src_sha}\0{top_olean_sha}\n"));
            assert_eq!(
                lm.bundle_sha256,
                format!("{:x}", expected_bundle.finalize())
            );

            // Configured theorem order is preserved with sorted axiom sets.
            assert_eq!(
                lm.theorems,
                vec![
                    VerifiedTheorem {
                        theorem: "Top.ok".to_owned(),
                        axioms: vec![
                            "Classical.choice".to_owned(),
                            "Quot.sound".to_owned(),
                            "propext".to_owned(),
                        ],
                    },
                    VerifiedTheorem {
                        theorem: "Base.ok".to_owned(),
                        axioms: vec![
                            "Classical.choice".to_owned(),
                            "Quot.sound".to_owned(),
                            "propext".to_owned(),
                        ],
                    },
                ]
            );

            // Boundary audit digest and trust counts are carried into the run outcome.
            let audit = lm.boundary_audit.as_ref().expect("boundary_audit recorded");
            assert_eq!(
                audit.policy_sha256,
                wills::Sha256::of(policy_src.as_bytes()).to_string()
            );
            assert_eq!(audit.trust_checked, 2);
            assert_eq!(audit.trust_forbid, vec!["sorry", "axiom"]);

            // Changing compiled `.olean` bytes while keeping source fixed changes
            // both `olean_sha256` and `bundle_sha256` (while `source_sha256` holds).
            fs::write(&fixture.compiler.lean, make_stand_in("v2", false)).unwrap();
            let (_trace_v2, result_v2) = fixture.run(toml, &["s"], &VerifyOptions::default());
            let lm_v2 = result_v2.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_v2.modules[0].source_sha256, base_src_sha);
            assert_eq!(
                lm_v2.modules[0].olean_sha256,
                wills::Sha256::of(b"v2:Base.lean\n").to_string()
            );
            assert_ne!(lm_v2.bundle_sha256, lm.bundle_sha256);

            // A theorem probe that mutates a compiled `.olean` fails verification.
            fs::write(&fixture.compiler.lean, make_stand_in("v2", true)).unwrap();
            let (_trace_tamper, result_tamper) =
                fixture.run(toml, &["s"], &VerifyOptions::default());
            let err = result_tamper.unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("changed during theorem axiom probing")
                ),
                "{err:?}"
            );

            // A replaced symlinked output root is refused by `hash_olean_no_symlink`.
            let external = fixture.scratch.path().join("external-out");
            fs::create_dir_all(&external).unwrap();
            fs::write(external.join("Base.olean"), b"evil").unwrap();
            let link_out = fixture.scratch.path().join("link-out");
            std::os::unix::fs::symlink(&external, &link_out).unwrap();
            let err = hash_olean_no_symlink(&link_out, Path::new("Base.olean")).unwrap_err();
            assert!(err.contains("symbolic link"), "{err}");

            // Modifying source changes both `source_sha256` and `bundle_sha256`.
            fs::write(&fixture.compiler.lean, make_stand_in("v1", false)).unwrap();
            fs::write(
                fixture.repo.join("lean/Base.lean"),
                "theorem ok : True := by trivial\n",
            )
            .unwrap();
            let (_trace2, result2) = fixture.run(toml, &["s"], &VerifyOptions::default());
            let lm2 = result2.unwrap()[0].lean_modules.clone().unwrap();
            assert_ne!(lm2.modules[0].source_sha256, lm.modules[0].source_sha256);
            assert_ne!(lm2.bundle_sha256, lm.bundle_sha256);
        }

        #[test]
        fn lean_modules_cached_run_hits_warm_cache_and_invalidates_on_external_olean_change() {
            let mut fixture = Fixture::new(
                &[
                    (
                        "lean/Base.lean",
                        "import Ext.Dep\ntheorem ok : True := trivial\n",
                    ),
                    (
                        "lean/Top.lean",
                        "import Base\ntheorem ok : True := trivial\n",
                    ),
                ],
                &["Ext/Dep.olean", "Lean.olean"],
            );
            let ext_dir = PathBuf::from(fixture.compiler.search.split(':').next().unwrap());
            let ext_olean = ext_dir.join("Ext/Dep.olean");
            fs::write(&ext_olean, b"ext-olean-v1").unwrap();
            let ext_ir = ext_dir.join("Ext/Dep.ir");
            fs::write(&ext_ir, b"ext-ir-v1").unwrap();
            let lib_olean = ext_dir.join("Lib/X.olean");
            fs::create_dir_all(lib_olean.parent().unwrap()).unwrap();
            fs::write(&lib_olean, b"lib-x-v1").unwrap();
            let sysroot_dir = fixture
                .compiler
                .sysroot_entries
                .iter()
                .next()
                .unwrap()
                .clone();
            let nested_sys = sysroot_dir.join("Std/Nested.olean");
            fs::create_dir_all(nested_sys.parent().unwrap()).unwrap();
            fs::write(&nested_sys, b"std-nested-v1").unwrap();

            let log_path = fixture.scratch.path().join("compile.log");
            let ambient_path = fixture.scratch.path().join("ambient.txt");
            fs::write(&ambient_path, b"ambient-v1").unwrap();
            let pure_flag_path = fixture.scratch.path().join("ext_pure.flag");
            fs::write(&pure_flag_path, "true").unwrap();
            let mutate_ext_flag = fixture.scratch.path().join("mutate_ext.flag");

            let script = format!(
                r##"#!/bin/sh
for arg; do file=$arg; done
if [ "$file" = "ExternalDeps.lean" ]; then
  pure=$(cat "{pure_flag}")
  printf 'merci-verify-deps {{"kind":"olean","module":"Ext.Dep","path":"{ext}","imports":["Lib.X","Std.Nested"],"sysroot":false,"pure":%s}}\n' "$pure"
  printf 'merci-verify-deps {{"kind":"olean","module":"Lib.X","path":"{libx}","imports":[],"sysroot":false,"pure":true}}\n'
  printf 'merci-verify-deps {{"kind":"olean","module":"Std.Nested","path":"{nested}","imports":[],"sysroot":true,"pure":false}}\n'
  printf 'merci-verify-deps {{"kind":"done","count":3}}\n'
  exit 0
fi
if [ "$file" = "Axioms.lean" ]; then
  printf 'Axioms.lean:1:0: info: merci-verify-probe {{"kind":"theorem","theorem":"Top.ok","axioms":["propext"]}}\n'
  printf 'Axioms.lean:2:0: info: merci-verify-probe {{"kind":"done","modules":2}}\n'
  exit 0
fi
while [ $# -gt 1 ]; do
  case $1 in -o) olean=$2;; -i) ilean=$2;; esac
  shift
done
printf '%s\n' "$file" >> "{log}"
if [ -f "{mut_flag}" ]; then
  printf 'ext-mutated-mid-build' > "{ext}"
fi
printf 'built:%s:%s:%s:%s\n' "$file" "$(cat "{ext}")" "$(cat "{ext_ir}")" "$(cat "{ambient}")" > "$olean"
printf 'ilean:%s\n' "$file" > "$ilean"
printf 'ir:%s\n' "$file" > "${{olean%.olean}}.ir"
"##,
                pure_flag = pure_flag_path.display(),
                ext = ext_olean.display(),
                ext_ir = ext_ir.display(),
                libx = lib_olean.display(),
                nested = nested_sys.display(),
                log = log_path.display(),
                ambient = ambient_path.display(),
                mut_flag = mutate_ext_flag.display(),
            );
            fs::write(&fixture.compiler.lean, script).unwrap();
            fs::set_permissions(&fixture.compiler.lean, fs::Permissions::from_mode(0o755)).unwrap();

            let toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
theorems = ["Top.ok"]
"#;
            let cache_dir = fixture.scratch.path().join("lean-cache");
            let opts = VerifyOptions {
                lean_cache: Some(cache_dir),
                ..VerifyOptions::default()
            };

            // Cold run: 0 hits, 2 misses, 3 reachable oleans hashed (Ext.Dep, Lib.X, Std.Nested).
            let (_t1, r1) = fixture.run(toml, &["s"], &opts);
            let lm1 = r1.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(
                lm1.cache,
                Some(LeanCacheSummary {
                    hits: 0,
                    misses: 2,
                    bypassed: 0,
                    external_oleans: 3,
                })
            );
            assert_eq!(fs::read_to_string(&log_path).unwrap().lines().count(), 2);

            // Warm run: 2 hits, 0 misses, zero live compiles, identical bundle + theorems.
            let _ = fs::remove_file(&log_path);
            let (_t2, r2) = fixture.run(toml, &["s"], &opts);
            let lm2 = r2.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(
                lm2.cache,
                Some(LeanCacheSummary {
                    hits: 2,
                    misses: 0,
                    bypassed: 0,
                    external_oleans: 3,
                })
            );
            assert!(
                !log_path.exists(),
                "warm hit should not invoke lean compiler"
            );
            assert_eq!(lm2.bundle_sha256, lm1.bundle_sha256);
            assert_eq!(lm2.modules, lm1.modules);
            assert_eq!(lm2.theorems, lm1.theorems);

            // Mutating external Ext/Dep.olean invalidates cache.
            fs::write(&ext_olean, b"ext-olean-v2").unwrap();
            let (_t3, r3) = fixture.run(toml, &["s"], &opts);
            let lm3 = r3.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm3.cache.as_ref().unwrap().hits, 0);
            assert_ne!(lm3.bundle_sha256, lm1.bundle_sha256);

            // Mutating external Ext/Dep.ir while keeping .olean fixed invalidates cache.
            let _ = fs::remove_file(&log_path);
            fs::write(&ext_ir, b"ext-ir-v2").unwrap();
            let (_t_ir, r_ir) = fixture.run(toml, &["s"], &opts);
            let lm_ir = r_ir.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_ir.cache.as_ref().unwrap().hits, 0);
            assert_ne!(lm_ir.bundle_sha256, lm3.bundle_sha256);
            assert_eq!(fs::read_to_string(&log_path).unwrap().lines().count(), 2);

            // Mutating nested sysroot Std/Nested.olean invalidates cache.
            let _ = fs::remove_file(&log_path);
            fs::write(&nested_sys, b"std-nested-v2").unwrap();
            let (_t_sys, r_sys) = fixture.run(toml, &["s"], &opts);
            let lm_sys = r_sys.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_sys.cache.as_ref().unwrap().hits, 0);
            assert_eq!(fs::read_to_string(&log_path).unwrap().lines().count(), 2);

            // Impure external library (`pure: false`, e.g. external elaborator reading
            // ambient input) bypasses cache for Base and transitively for Top, so
            // changing ambient input is observed live on the next run.
            fs::write(&pure_flag_path, "false").unwrap();
            let _ = fs::remove_file(&log_path);
            let (_t_imp1, r_imp1) = fixture.run(toml, &["s"], &opts);
            let lm_imp1 = r_imp1.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(
                lm_imp1.cache,
                Some(LeanCacheSummary {
                    hits: 0,
                    misses: 0,
                    bypassed: 2,
                    external_oleans: 3,
                })
            );
            fs::write(&ambient_path, b"ambient-v2").unwrap();
            let _ = fs::remove_file(&log_path);
            let (_t_imp2, r_imp2) = fixture.run(toml, &["s"], &opts);
            let lm_imp2 = r_imp2.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_imp2.cache.as_ref().unwrap().bypassed, 2);
            assert_ne!(lm_imp2.bundle_sha256, lm_imp1.bundle_sha256);
            assert_eq!(fs::read_to_string(&log_path).unwrap().lines().count(), 2);

            // Mid-build external dependency mutation triggers revalidation failure.
            fs::write(&pure_flag_path, "true").unwrap();
            fs::write(&ext_olean, b"ext-olean-v3").unwrap();
            fs::write(&mutate_ext_flag, "1").unwrap();
            let (_t_mut, r_mut) = fixture.run(toml, &["s"], &opts);
            let err_mut = r_mut.unwrap_err();
            assert!(
                matches!(
                    err_mut,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("changed while it was compiled")
                ),
                "{err_mut:?}"
            );
            let _ = fs::remove_file(&mutate_ext_flag);

            // Adding an in-set module `lib.Y` (mixed case!) that folds to the same
            // namespace `Lib` as external transitive dependency `Lib.X` is refused.
            fs::create_dir_all(fixture.repo.join("lean/lib")).unwrap();
            fs::write(fixture.repo.join("lean/lib/Y.lean"), "def y := 1\n").unwrap();
            let toml_no_thm = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
"#;
            let (_t_shadow, r_shadow) = fixture.run(toml_no_thm, &["s"], &opts);
            let err_shadow = r_shadow.unwrap_err();
            assert!(
                matches!(
                    err_shadow,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("shadows external dependency")
                ),
                "{err_shadow:?}"
            );

            // Ensure parse_external_deps_stdout rejects missing sentinel, count mismatch,
            // duplicate modules, and omitted roots.
            let req = ModuleName::new("Ext.Dep").unwrap();
            assert!(parse_external_deps_stdout("", std::slice::from_ref(&req)).is_err());
            assert!(
                parse_external_deps_stdout(
                    "merci-verify-deps {\"kind\":\"done\",\"count\":1}\n",
                    std::slice::from_ref(&req)
                )
                .is_err()
            );
            assert!(
                parse_external_deps_stdout(
                    "merci-verify-deps {\"kind\":\"olean\",\"module\":\"Other\",\"path\":\"/x.olean\"}\n\
                     merci-verify-deps {\"kind\":\"done\",\"count\":1}\n",
                    std::slice::from_ref(&req)
                )
                .is_err()
            );
            let _ = &mut fixture;
        }

        #[test]
        fn cached_theorem_free_run_refuses_host_provided_toolchain_modules() {
            let fixture = Fixture::new(&[("lean/A.lean", "def a := 1\n")], &[]);
            let ext_dir = PathBuf::from(fixture.compiler.search.split(':').next().unwrap());
            let sysroot_dir = fixture
                .compiler
                .sysroot_entries
                .iter()
                .next()
                .unwrap()
                .clone();
            // Fail loudly if the stand-in compiler is ever invoked before provenance checks.
            fs::write(
                &fixture.compiler.lean,
                "#!/bin/sh\necho SHOULD_NOT_RUN >&2\nexit 99\n",
            )
            .unwrap();
            fs::set_permissions(&fixture.compiler.lean, fs::Permissions::from_mode(0o755)).unwrap();

            let toml = r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
"#;
            let opts = VerifyOptions {
                lean_cache: Some(fixture.scratch.path().join("cache")),
                ..VerifyOptions::default()
            };

            // 1. Host-provided Init.olean is refused even with no theorems or explicit externals.
            fs::write(ext_dir.join("Init.olean"), b"rogue-init").unwrap();
            let (_, r_host_init) = fixture.run(toml, &["s"], &opts);
            assert!(
                matches!(
                    r_host_init,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("non-sysroot") && !detail.contains("SHOULD_NOT_RUN")
                ),
                "{r_host_init:?}"
            );
            fs::remove_file(ext_dir.join("Init.olean")).unwrap();

            // 2. Sysroot Init.olean + host-provided Lean.olean is refused before ExternalDeps.lean.
            fs::write(sysroot_dir.join("Init.olean"), b"sys-init").unwrap();
            fs::write(ext_dir.join("Lean.olean"), b"rogue-lean").unwrap();
            let (_, r_host_lean) = fixture.run(toml, &["s"], &opts);
            assert!(
                matches!(
                    r_host_lean,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("non-sysroot") && !detail.contains("SHOULD_NOT_RUN")
                ),
                "{r_host_lean:?}"
            );
            fs::remove_file(ext_dir.join("Lean.olean")).unwrap();

            // 3. Symlinked Init.olean lookup error is propagated rather than silently ignored.
            fs::remove_file(sysroot_dir.join("Init.olean")).unwrap();
            let decoy = fixture.scratch.path().join("decoy.olean");
            fs::write(&decoy, b"decoy").unwrap();
            std::os::unix::fs::symlink(&decoy, sysroot_dir.join("Init.olean")).unwrap();
            let (_, r_sym_init) = fixture.run(toml, &["s"], &opts);
            assert!(
                matches!(
                    r_sym_init,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("symbolic link") && !detail.contains("SHOULD_NOT_RUN")
                ),
                "{r_sym_init:?}"
            );
        }

        #[test]
        #[ignore = "requires MERCI_LEAN pointing to a Lean 4.31.0 executable"]
        fn lean_4_31_module_ir_warm_cache_and_sorry_sweep_scaling() {
            let lean_path = PathBuf::from(
                env::var_os("MERCI_LEAN").expect("set MERCI_LEAN to the Lean 4.31.0 executable"),
            );
            let sysroot = lean_path
                .parent()
                .and_then(Path::parent)
                .expect("lean binary under <sysroot>/bin/lean")
                .to_path_buf();
            let stdlib = sysroot.join("lib/lean");
            let version =
                probe_output(Command::new(&lean_path).arg("--version"), "lean --version").unwrap();
            let resolved = ResolvedLean {
                lean: lean_path.clone(),
                search: stdlib.display().to_string(),
                sysroot_entries: BTreeSet::from([stdlib.clone()]),
                sysroot: Some(sysroot.clone()),
                version: version.clone(),
            };

            // 1. Lean 4.31 `module` source emits `.ir` + `.olean.private` + `.olean.server`;
            // verify warm cache restore succeeds with the live theorem probe.
            let scratch = ScratchDir::create("merci-lean431-mod-cache", false).unwrap();
            let repo = scratch.path().join("repo");
            fs::create_dir_all(repo.join("lean")).unwrap();
            fs::write(
                repo.join("lean/ModTest.lean"),
                "module\n@[expose] public def helper : Nat := 1 + 1\npublic theorem ok : helper = 2 := rfl\n",
            )
            .unwrap();
            let manifest = VerifyManifest::parse(
                r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
theorems = ["ok"]
"#,
                Path::new("verify.toml"),
            )
            .unwrap();
            let cache_dir = scratch.path().join("cache");
            let opts = VerifyOptions {
                lean_cache: Some(cache_dir),
                ..VerifyOptions::default()
            };
            let (_, r_cold) = run_suites_traced_with_lean(
                &manifest,
                &["s".to_owned()],
                &repo,
                &opts,
                resolved.clone(),
            );
            let lm_cold = r_cold.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_cold.cache.as_ref().unwrap().hits, 0);
            assert_eq!(lm_cold.cache.as_ref().unwrap().misses, 1);

            let (_, r_warm) = run_suites_traced_with_lean(
                &manifest,
                &["s".to_owned()],
                &repo,
                &opts,
                resolved.clone(),
            );
            let lm_warm = r_warm.unwrap()[0].lean_modules.clone().unwrap();
            assert_eq!(lm_warm.cache.as_ref().unwrap().hits, 1);
            assert_eq!(lm_warm.cache.as_ref().unwrap().misses, 0);
            assert_eq!(lm_warm.bundle_sha256, lm_cold.bundle_sha256);
            assert_eq!(lm_warm.theorems, lm_cold.theorems);

            // 2. External `module`-system library with a private `initialize` hook vs a
            // pure external `module`-system library: `readModuleDataParts` catches the
            // private initializer and bypasses cache for its importer, while caching the
            // pure external importer.
            let ext_src = scratch.path().join("ext_src");
            let ext_out = scratch.path().join("ext_out");
            fs::create_dir_all(&ext_src).unwrap();
            fs::create_dir_all(&ext_out).unwrap();
            fs::write(
                ext_src.join("ExtInit.lean"),
                "module\npublic def answer : Nat := 42\ninitialize _ : Unit ← do\n  let _ ← IO.getEnv \"MERCI_TEST_INIT\"\n",
            )
            .unwrap();
            fs::write(
                ext_src.join("ExtPure.lean"),
                "module\n@[expose] public def pureAnswer : Nat := 7\n",
            )
            .unwrap();
            for name in ["ExtInit", "ExtPure"] {
                let status = Command::new(&lean_path)
                    .current_dir(&ext_src)
                    .env("LEAN_SYSROOT", &sysroot)
                    .env("LEAN_PATH", &stdlib)
                    .arg(format!("--root={}", ext_src.display()))
                    .arg("-o")
                    .arg(ext_out.join(format!("{name}.olean")))
                    .arg("-i")
                    .arg(ext_out.join(format!("{name}.ilean")))
                    .arg(format!("{name}.lean"))
                    .status()
                    .unwrap();
                assert!(status.success(), "failed to compile {name}.lean");
            }
            let ext_resolved = ResolvedLean {
                lean: lean_path,
                search: format!("{}:{}", ext_out.display(), stdlib.display()),
                sysroot_entries: BTreeSet::from([stdlib]),
                sysroot: Some(sysroot),
                version,
            };
            let repo_ext = scratch.path().join("repo_ext");
            fs::create_dir_all(repo_ext.join("lean")).unwrap();
            fs::write(
                repo_ext.join("lean/UseInit.lean"),
                "import ExtInit\ndef useInit : Nat := answer\n",
            )
            .unwrap();
            fs::write(
                repo_ext.join("lean/UsePure.lean"),
                "import ExtPure\ntheorem usePure : pureAnswer = 7 := rfl\n",
            )
            .unwrap();
            let manifest_ext = VerifyManifest::parse(
                r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
"#,
                Path::new("verify.toml"),
            )
            .unwrap();
            let ext_cache = scratch.path().join("ext_cache");
            let ext_opts = VerifyOptions {
                lean_cache: Some(ext_cache),
                ..VerifyOptions::default()
            };
            let (_, r_ext1) = run_suites_traced_with_lean(
                &manifest_ext,
                &["s".to_owned()],
                &repo_ext,
                &ext_opts,
                ext_resolved.clone(),
            );
            let c1 = r_ext1.unwrap()[0]
                .lean_modules
                .as_ref()
                .unwrap()
                .cache
                .clone()
                .unwrap();
            assert_eq!(c1.hits, 0);
            assert_eq!(c1.misses, 1);
            assert_eq!(c1.bypassed, 1);

            let (_, r_ext2) = run_suites_traced_with_lean(
                &manifest_ext,
                &["s".to_owned()],
                &repo_ext,
                &ext_opts,
                ext_resolved.clone(),
            );
            let c2 = r_ext2.unwrap()[0]
                .lean_modules
                .as_ref()
                .unwrap()
                .cache
                .clone()
                .unwrap();
            assert_eq!(c2.hits, 1);
            assert_eq!(c2.misses, 0);
            assert_eq!(c2.bypassed, 1);

            // Removing `.olean.server` while leaving `.olean.private` behind must
            // fail closed before deserializing an invalid module-part sequence.
            fs::remove_file(ext_out.join("ExtPure.olean.server")).unwrap();
            let (_, r_orphan) = run_suites_traced_with_lean(
                &manifest_ext,
                &["s".to_owned()],
                &repo_ext,
                &ext_opts,
                ext_resolved,
            );
            assert!(
                matches!(
                    r_orphan,
                    Err(VerifyError::LeanModulesFailed { ref detail, .. })
                        if detail.contains("orphaned private module artifact")
                ),
                "{r_orphan:?}"
            );

            // 3. Scaling regression for boolean sorryAx sweep: a chain of 64 distinct
            // axioms plus a cyclic sorryAx pair must complete rapidly and report only
            // the unfinished cyclic declarations.
            let mut chain = String::new();
            for i in 0..64 {
                chain.push_str(&format!("axiom distinctAx{i} : True\n"));
                if i == 0 {
                    chain.push_str("def link0 : True := distinctAx0\n");
                } else {
                    chain.push_str(&format!(
                        "def link{i} : True := let _ := link{}; distinctAx{i}\n",
                        i - 1
                    ));
                }
            }
            chain.push_str(
                "theorem bad : True := by sorry\n\
                 mutual\n\
                   def cycA : Nat → Nat | 0 => 0 | n + 1 => cycB n\n\
                   def cycB : Nat → Nat | 0 => let _ := bad; 0 | n + 1 => cycA n\n\
                 end\n\
                 theorem clean : True := trivial\n",
            );
            let repo2 = scratch.path().join("repo2");
            fs::create_dir_all(repo2.join("lean")).unwrap();
            fs::write(repo2.join("lean/Chain.lean"), chain).unwrap();
            let manifest2 = VerifyManifest::parse(
                r#"
[suite.s.lean_modules]
roots = ["lean"]
all = true
warnings_as_errors = false
theorems = ["clean"]
"#,
                Path::new("verify.toml"),
            )
            .unwrap();
            let (_, r_chain) = run_suites_traced_with_lean(
                &manifest2,
                &["s".to_owned()],
                &repo2,
                &VerifyOptions::default(),
                resolved,
            );
            let err = r_chain.unwrap_err();
            assert!(
                matches!(
                    err,
                    VerifyError::LeanModulesFailed { ref detail, .. }
                        if detail.contains("unfinished declaration")
                            && detail.contains("cycA")
                            && !detail.contains("link63")
                ),
                "{err:?}"
            );
        }
    }
}
