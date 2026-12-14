//! Workspace and crate hygiene auditing powered by `toml` and `syn`.
//!
//! Replaces per-repository ad-hoc Rust/TOML lexers with one shared policy engine:
//! - manifest & `.cargo/config.toml` redirection checks (`[patch]`, `[replace]`,
//!   `paths`, `rustc-wrapper`, `build.rs`);
//! - optional zero-external-dependency `Cargo.lock` verification (for standalone
//!   libraries such as `max`);
//! - `syn`-parsed source and doctest checks for `unsafe` code and source-routing
//!   attributes.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Serialize};

use crate::audit;

const fn default_true() -> bool {
    true
}

/// Declarative hygiene policy evaluated against a Rust repository root.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct HygienePolicy {
    /// Refuse `unsafe` functions, traits, impls, and blocks in member `src/` trees
    /// and require `unsafe_code = "forbid"` in crate roots or manifests.
    #[serde(default = "default_true")]
    pub forbid_unsafe: bool,
    /// Refuse `build.rs` files and custom `[package].build` scripts.
    #[serde(default = "default_true")]
    pub forbid_build_scripts: bool,
    /// Refuse `[patch]` / `[replace]` tables and untrusted `.cargo/config(.toml)`
    /// overrides (`paths`, `rustc-wrapper`, `rustc-workspace-wrapper`, `linker`).
    #[serde(default = "default_true")]
    pub forbid_manifest_redirections: bool,
    /// Require `Cargo.lock` to contain only local workspace packages with zero
    /// external registry or git dependencies.
    pub require_zero_external_deps: bool,
    /// Scan fenced Rust code blocks in doc comments for `unsafe` code.
    #[serde(default = "default_true")]
    pub scan_doctests: bool,
    /// Refuse `#[path]` attributes in `src/` files.
    #[serde(default = "default_true")]
    pub forbid_path_attrs: bool,
    /// Refuse Python, shell, and batch scripts (`.py`, `.sh`, `.bash`, `.zsh`,
    /// `.fish`, `.ps1`, `.bat`, `.cmd`, and extensionless `#!` scripts) outside
    /// [`Self::allowed_script_prefixes`].
    pub forbid_scripts: bool,
    /// Refuse tracked references to untracked research-query IDs (tokens of
    /// the form `RQ<digits>` / `rq<digits>`) in filenames and UTF-8 text files.
    pub forbid_rq_refs: bool,
    /// Repo-relative directory prefixes exempt from [`Self::forbid_scripts`]
    /// (for example `["engine/py", "vav/py"]` for shipped Python bindings).
    pub allowed_script_prefixes: Vec<String>,
    /// Additional repo-relative crate directories (such as detached crates
    /// listed in `workspace.exclude`) audited alongside workspace members.
    pub extra_roots: Vec<String>,
    /// Optional repo-relative path to a newline-delimited release file inventory
    /// (for example `verification/release-files.txt`) verified against regular
    /// files on disk and, when `.git` is present, against `git ls-files`.
    pub release_inventory: Option<PathBuf>,
}

impl Default for HygienePolicy {
    fn default() -> Self {
        Self {
            forbid_unsafe: true,
            forbid_build_scripts: true,
            forbid_manifest_redirections: true,
            require_zero_external_deps: false,
            scan_doctests: true,
            forbid_path_attrs: true,
            forbid_scripts: false,
            forbid_rq_refs: false,
            allowed_script_prefixes: Vec::new(),
            extra_roots: Vec::new(),
            release_inventory: None,
        }
    }
}

/// One hygiene violation found in a repository.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HygieneFinding {
    /// Repository-relative path where the violation occurred.
    pub path: String,
    /// Stable rule identifier (e.g. `manifest.redirection`, `source.unsafe`).
    pub rule: &'static str,
    /// Concise diagnostic message.
    pub message: String,
}

impl fmt::Display for HygieneFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}: {}", self.rule, self.path, self.message)
    }
}

/// Complete output of a hygiene audit run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HygieneReport {
    /// Number of Cargo manifests checked.
    pub manifests_checked: usize,
    /// Number of Rust source files parsed and checked.
    pub rust_files_checked: usize,
    /// Violations discovered, in deterministic order.
    pub findings: Vec<HygieneFinding>,
}

impl HygieneReport {
    /// Returns `true` when zero violations were found.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty()
    }
}

/// Runs the configured [`HygienePolicy`] against `repo_root`.
///
/// # Errors
/// Returns an error string if `repo_root` cannot be canonicalized or its root
/// `Cargo.toml` cannot be read.
pub fn check_workspace(repo_root: &Path, policy: &HygienePolicy) -> Result<HygieneReport, String> {
    let root = fs::canonicalize(repo_root)
        .map_err(|e| format!("cannot canonicalize {}: {e}", repo_root.display()))?;
    let root_manifest_path = root.join("Cargo.toml");
    let root_manifest_text = fs::read_to_string(&root_manifest_path)
        .map_err(|e| format!("cannot read {}: {e}", root_manifest_path.display()))?;
    let root_toml: toml::Table = root_manifest_text
        .parse()
        .map_err(|e| format!("invalid TOML in Cargo.toml: {e}"))?;

    let mut report = HygieneReport {
        manifests_checked: 0,
        rust_files_checked: 0,
        findings: Vec::new(),
    };

    if policy.forbid_manifest_redirections {
        check_cargo_configs(&root, &mut report.findings);
    }

    let excluded: Vec<_> = root_toml
        .get("workspace")
        .and_then(|w| w.get("exclude"))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str)
        .map(|p| root.join(p))
        .collect();
    let mut package_dirs = BTreeSet::new();
    if root_toml.contains_key("package") {
        package_dirs.insert(root.clone());
    }
    if let Some(members) = root_toml
        .get("workspace")
        .and_then(|w| w.get("members"))
        .and_then(toml::Value::as_array)
    {
        for member in members {
            let Some(rel) = member.as_str() else {
                continue;
            };
            if rel.contains('*') || rel.contains('?') {
                report.findings.push(HygieneFinding {
                    path: "Cargo.toml".into(),
                    rule: "manifest.workspace_glob",
                    message: format!("wildcard workspace member `{rel}` is not admitted"),
                });
                continue;
            }
            if rel != "." {
                match fs::canonicalize(root.join(rel)) {
                    Ok(path) if path.starts_with(&root) => {
                        package_dirs.insert(path);
                    }
                    _ => report.findings.push(HygieneFinding {
                        path: "Cargo.toml".into(),
                        rule: "manifest.workspace_member",
                        message: format!("unresolved workspace member {rel}"),
                    }),
                }
            }
        }
    }

    for extra in &policy.extra_roots {
        let trimmed = extra.trim_end_matches('/');
        if trimmed.is_empty()
            || Path::new(trimmed).is_absolute()
            || Path::new(trimmed)
                .components()
                .any(|c| !matches!(c, Component::Normal(_)))
        {
            report.findings.push(HygieneFinding {
                path: extra.clone(),
                rule: "manifest.extra_root",
                message: format!("extra root `{extra}` must be a plain repo-relative path"),
            });
            continue;
        }
        match fs::canonicalize(root.join(trimmed)) {
            Ok(path) if path.starts_with(&root) && path.is_dir() => {
                package_dirs.insert(path);
            }
            _ => report.findings.push(HygieneFinding {
                path: trimmed.to_owned(),
                rule: "manifest.extra_root",
                message: format!("unresolved extra crate root {extra}"),
            }),
        }
    }

    // Check root manifest redirections even when virtual.
    if policy.forbid_manifest_redirections {
        check_manifest_redirections("Cargo.toml", &root_toml, &mut report.findings);
    }

    let mut inventory = BTreeMap::new();
    let mut visited = BTreeSet::new();
    while let Some(dir) = package_dirs.pop_first() {
        if !visited.insert(dir.clone()) {
            continue;
        }
        let manifest_path = dir.join("Cargo.toml");
        let manifest_rel = rel_display(&root, &manifest_path);
        let text = match fs::read_to_string(&manifest_path) {
            Ok(text) => text,
            Err(e) => {
                report.findings.push(HygieneFinding {
                    path: manifest_rel,
                    rule: "manifest.unreadable",
                    message: format!("cannot read manifest: {e}"),
                });
                continue;
            }
        };
        let parsed: toml::Table = match text.parse() {
            Ok(parsed) => parsed,
            Err(e) => {
                report.findings.push(HygieneFinding {
                    path: manifest_rel,
                    rule: "manifest.invalid_toml",
                    message: format!("TOML parse error: {e}"),
                });
                continue;
            }
        };
        report.manifests_checked += 1;
        let mut deps = BTreeSet::new();
        for (name, path) in dependencies(&parsed, &root_toml, &dir, &root) {
            let Some(path) = path else {
                if policy.require_zero_external_deps {
                    report.findings.push(HygieneFinding {
                        path: manifest_rel.clone(),
                        rule: "manifest.external_dep",
                        message: format!("dependency {name} must be a local workspace path"),
                    });
                }
                continue;
            };
            deps.insert(name);
            match fs::canonicalize(&path) {
                Ok(dep)
                    if dep.starts_with(&root) && !excluded.iter().any(|p| dep.starts_with(p)) =>
                {
                    package_dirs.insert(dep);
                }
                Ok(_) if policy.require_zero_external_deps => {
                    report.findings.push(HygieneFinding {
                        path: manifest_rel.clone(),
                        rule: "manifest.external_dep",
                        message: format!("{} is outside the audited workspace", path.display()),
                    })
                }
                Ok(_) => (),
                Err(e) => report.findings.push(HygieneFinding {
                    path: manifest_rel.clone(),
                    rule: "manifest.path_dependency",
                    message: format!("cannot resolve {}: {e}", path.display()),
                }),
            }
        }

        if let Some(name) = parsed
            .get("package")
            .and_then(|p| p.get("name"))
            .and_then(toml::Value::as_str)
        {
            let version = parsed["package"].get("version");
            let version = match version {
                Some(v) if v.get("workspace").and_then(toml::Value::as_bool) == Some(true) => {
                    root_toml
                        .get("workspace")
                        .and_then(|t| t.get("package"))
                        .and_then(|t| t.get("version"))
                        .and_then(toml::Value::as_str)
                }
                Some(v) => v.as_str(),
                None => Some("0.0.0"),
            };
            let previous = inventory.insert(
                name.to_owned(),
                LocalPackage {
                    version: version.unwrap_or_default().to_owned(),
                    deps,
                },
            );
            if policy.require_zero_external_deps
                && (version.is_none_or(str::is_empty) || previous.is_some())
            {
                report.findings.push(HygieneFinding {
                    path: manifest_rel.clone(),
                    rule: "manifest.package",
                    message: format!("duplicate package or invalid version for {name}"),
                });
            }
        } else if policy.require_zero_external_deps {
            report.findings.push(HygieneFinding {
                path: manifest_rel.clone(),
                rule: "manifest.package",
                message: "missing workspace package name".into(),
            });
        }

        if policy.forbid_manifest_redirections && dir != root {
            check_manifest_redirections(&manifest_rel, &parsed, &mut report.findings);
        }

        if policy.forbid_build_scripts {
            check_build_script(&root, &dir, &manifest_rel, &parsed, &mut report.findings);
        }

        let local = parsed.get("lints");
        let lints = if local
            .and_then(|v| v.get("workspace"))
            .and_then(toml::Value::as_bool)
            == Some(true)
        {
            root_toml.get("workspace").and_then(|w| w.get("lints"))
        } else {
            local
        };
        let manifest_forbids_unsafe = lints
            .and_then(|l| l.get("rust"))
            .and_then(|r| r.get("unsafe_code"))
            .is_some_and(is_forbid_lint);
        let src_dir = dir.join("src");
        let mut rs_files = Vec::new();
        if src_dir.is_dir() {
            collect_rs_files(&root, &src_dir, &mut rs_files, &mut report.findings);
        }
        let roots = crate_roots(&dir, &parsed, &rs_files);
        for path in &roots {
            if !path.strip_prefix(&dir).is_ok_and(is_safe_relative_path) {
                report.findings.push(HygieneFinding {
                    path: manifest_rel.clone(),
                    rule: "manifest.crate_root",
                    message: format!("invalid crate root {}", path.display()),
                });
            } else if !rs_files.contains(path) {
                if fs::canonicalize(path)
                    .is_ok_and(|resolved| resolved == *path && resolved.is_file())
                {
                    rs_files.push(path.clone());
                } else {
                    report.findings.push(HygieneFinding {
                        path: rel_display(&root, path),
                        rule: "manifest.crate_root",
                        message: "expected a plain crate root".into(),
                    });
                }
            }
        }
        rs_files.sort();
        for file in rs_files {
            let rel = rel_display(&root, &file);
            let source = match fs::read_to_string(&file) {
                Ok(source) => source,
                Err(e) => {
                    report.findings.push(HygieneFinding {
                        path: rel,
                        rule: "source.unreadable",
                        message: format!("cannot read file: {e}"),
                    });
                    continue;
                }
            };
            let ast = match audit::syn::parse_file(&source) {
                Ok(ast) => ast,
                Err(e) => {
                    report.findings.push(HygieneFinding {
                        path: rel,
                        rule: "source.parse",
                        message: format!("Rust syntax error: {e}"),
                    });
                    continue;
                }
            };
            report.rust_files_checked += 1;

            if policy.forbid_unsafe {
                if roots.contains(&file)
                    && !manifest_forbids_unsafe
                    && !has_forbid_unsafe_attr(&ast.attrs)
                {
                    report.findings.push(HygieneFinding {
                        path: rel.clone(),
                        rule: "manifest.forbid_unsafe",
                        message: "crate root requires forbid(unsafe_code) in source or manifest"
                            .into(),
                    });
                }
                check_unsafe(&rel, &ast, &mut report.findings);
            }
            if policy.forbid_path_attrs {
                check_path_attrs(&rel, &ast, &mut report.findings);
            }
            if policy.scan_doctests {
                check_doctests(&rel, &ast, policy.forbid_unsafe, &mut report.findings);
            }
        }
    }

    if policy.require_zero_external_deps {
        check_zero_external_deps(&root, &inventory, &mut report.findings);
    }

    if let Some(inventory_rel) = &policy.release_inventory {
        check_release_inventory(&root, inventory_rel, &mut report.findings);
    }

    if policy.forbid_scripts {
        check_forbidden_scripts(&root, &policy.allowed_script_prefixes, &mut report.findings);
    }

    if policy.forbid_rq_refs {
        check_rq_references(&root, &mut report.findings);
    }

    Ok(report)
}

// Cargo follows local dependency edges even if the package is absent from
// members. An inherited path is relative to the workspace manifest.
fn dependencies(
    package: &toml::Table,
    workspace: &toml::Table,
    dir: &Path,
    root: &Path,
) -> Vec<(String, Option<PathBuf>)> {
    let mut paths = Vec::new();
    let targets = package
        .get("target")
        .and_then(toml::Value::as_table)
        .into_iter()
        .flat_map(|t| t.values())
        .filter_map(toml::Value::as_table);
    let shared = workspace
        .get("workspace")
        .and_then(|w| w.get("dependencies"));
    for table in std::iter::once(package).chain(targets) {
        for key in [
            "dependencies",
            "build-dependencies",
            "dev-dependencies",
            "build_dependencies",
            "dev_dependencies",
        ] {
            let Some(deps) = table.get(key).and_then(toml::Value::as_table) else {
                continue;
            };
            for (name, dep) in deps {
                let (base, spec) =
                    if dep.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                        (root, shared.and_then(|t| t.get(name)))
                    } else {
                        (dir, Some(dep))
                    };
                let actual = spec
                    .and_then(|d| d.get("package"))
                    .and_then(toml::Value::as_str)
                    .unwrap_or(name);
                let path = spec
                    .filter(|d| d.get("git").is_none())
                    .and_then(|d| d.get("path"))
                    .and_then(toml::Value::as_str)
                    .map(|p| base.join(p));
                paths.push((actual.to_owned(), path));
            }
        }
    }
    paths
}

fn check_cargo_configs(root: &Path, findings: &mut Vec<HygieneFinding>) {
    for rel in [".cargo/config.toml", ".cargo/config"] {
        let path = root.join(rel);
        if !path.exists() {
            continue;
        }
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) => {
                findings.push(HygieneFinding {
                    path: rel.into(),
                    rule: "config.unreadable",
                    message: format!("cannot read cargo config: {e}"),
                });
                continue;
            }
        };
        let parsed: toml::Table = match text.parse() {
            Ok(parsed) => parsed,
            Err(e) => {
                findings.push(HygieneFinding {
                    path: rel.into(),
                    rule: "config.invalid_toml",
                    message: format!("cargo config TOML parse error: {e}"),
                });
                continue;
            }
        };
        for key in ["patch", "replace", "source"] {
            if parsed.contains_key(key) {
                findings.push(HygieneFinding {
                    path: rel.into(),
                    rule: "config.redirection",
                    message: format!("dependency override in [{key}]"),
                });
            }
        }
        if parsed.contains_key("paths") {
            findings.push(HygieneFinding {
                path: rel.into(),
                rule: "config.paths",
                message: "cargo config carries a `paths` override".into(),
            });
        }
        if let Some(build) = parsed.get("build").and_then(toml::Value::as_table) {
            for forbidden in [
                "rustc",
                "rustc-wrapper",
                "rustc-workspace-wrapper",
                "rustdoc",
            ] {
                if build.contains_key(forbidden) {
                    findings.push(HygieneFinding {
                        path: rel.into(),
                        rule: "config.build_override",
                        message: format!("cargo config overrides `build.{forbidden}`"),
                    });
                }
            }
        }
        if let Some(targets) = parsed.get("target").and_then(toml::Value::as_table) {
            for (triple, cfg) in targets {
                if cfg
                    .as_table()
                    .is_some_and(|t| t.contains_key("linker") || t.contains_key("runner"))
                {
                    findings.push(HygieneFinding {
                        path: rel.into(),
                        rule: "config.target_override",
                        message: format!(
                            "cargo config overrides linker/runner for target `{triple}`"
                        ),
                    });
                }
            }
        }
    }
}

fn check_manifest_redirections(
    manifest_rel: &str,
    parsed: &toml::Table,
    findings: &mut Vec<HygieneFinding>,
) {
    for table in ["patch", "replace"] {
        if parsed.contains_key(table) {
            findings.push(HygieneFinding {
                path: manifest_rel.into(),
                rule: "manifest.redirection",
                message: format!("manifest contains `[{table}]` dependency redirection"),
            });
        }
    }
}

fn check_build_script(
    root: &Path,
    crate_dir: &Path,
    manifest_rel: &str,
    parsed: &toml::Table,
    findings: &mut Vec<HygieneFinding>,
) {
    let build_rs = crate_dir.join("build.rs");
    if build_rs.exists() {
        findings.push(HygieneFinding {
            path: rel_display(root, &build_rs),
            rule: "manifest.build_script",
            message: "build.rs build script is forbidden by policy".into(),
        });
    }
    if let Some(build_val) = parsed.get("package").and_then(|p| p.get("build"))
        && build_val != &toml::Value::Boolean(false)
    {
        findings.push(HygieneFinding {
            path: manifest_rel.into(),
            rule: "manifest.build_script",
            message: format!("custom [package].build = {build_val} is forbidden by policy"),
        });
    }
}

#[derive(PartialEq, Eq)]
struct LocalPackage {
    version: String,
    deps: BTreeSet<String>,
}

fn check_zero_external_deps(
    root: &Path,
    workspace_packages: &BTreeMap<String, LocalPackage>,
    findings: &mut Vec<HygieneFinding>,
) {
    let lock_path = root.join("Cargo.lock");
    let text = match fs::read_to_string(&lock_path) {
        Ok(text) => text,
        Err(e) => {
            findings.push(HygieneFinding {
                path: "Cargo.lock".into(),
                rule: "lockfile.missing",
                message: format!("cannot read Cargo.lock: {e}"),
            });
            return;
        }
    };
    let parsed: toml::Table = match text.parse() {
        Ok(parsed) => parsed,
        Err(e) => {
            findings.push(HygieneFinding {
                path: "Cargo.lock".into(),
                rule: "lockfile.invalid",
                message: format!("Cargo.lock parse error: {e}"),
            });
            return;
        }
    };
    let Some(packages) = parsed.get("package").and_then(toml::Value::as_array) else {
        findings.push(HygieneFinding {
            path: "Cargo.lock".into(),
            rule: "lockfile.empty",
            message: "Cargo.lock has no [[package]] entries".into(),
        });
        return;
    };
    let mut locked = BTreeMap::new();
    for pkg in packages {
        let name = pkg
            .get("name")
            .and_then(toml::Value::as_str)
            .unwrap_or_default();
        if pkg.get("source").is_some()
            || pkg.get("checksum").is_some()
            || !workspace_packages.contains_key(name)
        {
            findings.push(HygieneFinding {
                path: "Cargo.lock".into(),
                rule: "lockfile.external_dep",
                message: format!(
                    "external or unknown package {name:?} is forbidden by zero-deps policy"
                ),
            });
            continue;
        }
        let version = pkg
            .get("version")
            .and_then(toml::Value::as_str)
            .unwrap_or_default();
        let mut deps = BTreeSet::new();
        let valid_deps = pkg.get("dependencies").is_none_or(|v| {
            v.as_array().is_some_and(|entries| {
                entries.iter().all(|d| {
                    d.as_str().is_some_and(|id| {
                        workspace_packages.contains_key(id) && deps.insert(id.to_owned())
                    })
                })
            })
        });
        let duplicate = locked
            .insert(
                name.to_owned(),
                LocalPackage {
                    version: version.into(),
                    deps,
                },
            )
            .is_some();
        if name.is_empty() || version.is_empty() || duplicate || !valid_deps {
            findings.push(HygieneFinding {
                path: "Cargo.lock".into(),
                rule: "lockfile.invalid",
                message: format!("invalid or duplicate local package {name:?}"),
            });
        }
    }
    if locked.is_empty() || &locked != workspace_packages {
        findings.push(HygieneFinding {
            path: "Cargo.lock".into(),
            rule: "lockfile.inventory",
            message:
                "locked packages, versions and local dependencies must match the audited manifests"
                    .into(),
        });
    }
}

fn crate_roots(dir: &Path, parsed: &toml::Table, rs_files: &[PathBuf]) -> BTreeSet<PathBuf> {
    let src_dir = dir.join("src");
    let mut roots = BTreeSet::new();
    if let Some(path) = parsed
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(toml::Value::as_str)
    {
        roots.insert(dir.join(path));
    } else if src_dir.join("lib.rs").is_file() {
        roots.insert(src_dir.join("lib.rs"));
    }
    let auto = parsed
        .get("package")
        .and_then(|p| p.get("autobins"))
        .and_then(toml::Value::as_bool)
        != Some(false);
    let bins = parsed
        .get("bin")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten();
    for bin in bins {
        if let Some(path) = bin.get("path").and_then(toml::Value::as_str) {
            roots.insert(dir.join(path));
        } else if let Some(name) = bin.get("name").and_then(toml::Value::as_str) {
            for candidate in [
                src_dir.join("bin").join(format!("{name}.rs")),
                src_dir.join("bin").join(name).join("main.rs"),
            ] {
                if candidate.is_file() {
                    roots.insert(candidate);
                }
            }
            if parsed
                .get("package")
                .and_then(|pkg| pkg.get("name"))
                .and_then(toml::Value::as_str)
                == Some(name)
                && src_dir.join("main.rs").is_file()
            {
                roots.insert(src_dir.join("main.rs"));
            }
        }
    }
    if auto {
        let bin = src_dir.join("bin");
        for file in rs_files {
            if file == &src_dir.join("main.rs")
                || file.parent() == Some(&bin)
                || (file.ends_with("main.rs") && file.parent().and_then(Path::parent) == Some(&bin))
            {
                roots.insert(file.clone());
            }
        }
    }
    roots
}

fn is_forbid_lint(value: &toml::Value) -> bool {
    if value.as_str() == Some("forbid") {
        return true;
    }
    value
        .as_table()
        .and_then(|t| t.get("level"))
        .and_then(toml::Value::as_str)
        == Some("forbid")
}

fn has_forbid_unsafe_attr(attrs: &[audit::syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !matches!(attr.style, audit::syn::AttrStyle::Inner(_)) || !attr.path().is_ident("forbid")
        {
            return false;
        }
        let mut found = false;
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("unsafe_code") {
                found = true;
            }
            Ok(())
        });
        found
    })
}

fn check_path_attrs(rel: &str, ast: &syn::File, findings: &mut Vec<HygieneFinding>) {
    use syn::visit::{self, Visit};
    fn redirects(meta: &syn::Meta) -> bool {
        if meta.path().is_ident("path") {
            return true;
        }
        if !meta.path().is_ident("cfg_attr") {
            return false;
        }
        let Ok(list) = meta.require_list() else {
            return true;
        };
        let args = list.parse_args_with(
            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
        );
        match args {
            Ok(args) => args.iter().skip(1).any(redirects),
            Err(_) => true,
        }
    }
    struct Check<'a> {
        rel: &'a str,
        findings: &'a mut Vec<HygieneFinding>,
    }
    impl<'ast> Visit<'ast> for Check<'_> {
        fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
            if module.attrs.iter().any(|a| redirects(&a.meta)) {
                self.findings.push(HygieneFinding {
                    path: self.rel.into(),
                    rule: "source.path_attr",
                    message: format!(
                        "mod {}: explicit or conditional #[path] is forbidden",
                        module.ident
                    ),
                });
            }
            visit::visit_item_mod(self, module);
        }
    }
    Check { rel, findings }.visit_file(ast);
}

fn check_unsafe(rel: &str, ast: &syn::File, findings: &mut Vec<HygieneFinding>) {
    use syn::visit::{self, Visit};
    struct Check<'a> {
        rel: &'a str,
        findings: &'a mut Vec<HygieneFinding>,
    }
    impl Check<'_> {
        fn report(&mut self, message: impl Into<String>) {
            self.findings.push(HygieneFinding {
                path: self.rel.into(),
                rule: "source.unsafe",
                message: message.into(),
            });
        }
    }
    impl<'ast> Visit<'ast> for Check<'_> {
        fn visit_signature(&mut self, sig: &'ast syn::Signature) {
            if sig.unsafety.is_some() {
                self.report(format!("unsafe fn `{}` is forbidden", sig.ident));
            }
            visit::visit_signature(self, sig);
        }
        fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
            if item.unsafety.is_some() {
                self.report(format!("unsafe trait `{}` is forbidden", item.ident));
            }
            visit::visit_item_trait(self, item);
        }
        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            if item.unsafety.is_some() {
                self.report("unsafe impl is forbidden");
            }
            visit::visit_item_impl(self, item);
        }
        fn visit_item_foreign_mod(&mut self, item: &'ast syn::ItemForeignMod) {
            self.report("extern block is forbidden under forbid_unsafe policy");
            visit::visit_item_foreign_mod(self, item);
        }
        fn visit_expr_unsafe(&mut self, expr: &'ast syn::ExprUnsafe) {
            self.report("unsafe block is forbidden");
            visit::visit_expr_unsafe(self, expr);
        }
    }
    Check { rel, findings }.visit_file(ast);
}

fn check_doctests(
    rel: &str,
    ast: &syn::File,
    forbid_unsafe: bool,
    findings: &mut Vec<HygieneFinding>,
) {
    use syn::visit::{self, Visit};
    if !forbid_unsafe {
        return;
    }
    struct Docs<'a> {
        path: &'a str,
        text: String,
        findings: &'a mut Vec<HygieneFinding>,
    }
    impl Docs<'_> {
        fn flush(&mut self) {
            let mut open = None;
            let mut code = String::new();
            for line in self.text.lines().chain(std::iter::once("")) {
                let trimmed = line.trim_start();
                let marker = trimmed.chars().next().filter(|c| matches!(c, '~' | '\x60'));
                let width = trimmed.chars().take_while(|c| Some(*c) == marker).count();
                if let Some((kind, size, rust)) = open {
                    if marker == Some(kind) && width >= size && trimmed[width..].trim().is_empty() {
                        if rust {
                            check_example(self.path, &code, self.findings);
                        }
                        code.clear();
                        open = None;
                    } else if rust {
                        code.push_str(trimmed.strip_prefix("# ").unwrap_or(line));
                        code.push('\n');
                    }
                } else if let Some(marker) = marker
                    && width >= 3
                {
                    let info = trimmed[width..].trim();
                    let rust = info.is_empty()
                        || info.split([',', ' ', '\t']).any(|tag| {
                            matches!(
                                tag,
                                "rust"
                                    | "compile_fail"
                                    | "no_run"
                                    | "should_panic"
                                    | "ignore"
                                    | "edition2015"
                                    | "edition2018"
                                    | "edition2021"
                                    | "edition2024"
                            )
                        });
                    open = Some((marker, width, rust));
                }
            }
            if matches!(open, Some((_, _, true))) {
                check_example(self.path, &code, self.findings);
            }
            self.text.clear();
        }
    }
    impl<'ast> Visit<'ast> for Docs<'_> {
        fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
            if attr.path().is_ident("doc")
                && let syn::Meta::NameValue(nv) = &attr.meta
                && let syn::Expr::Lit(expr) = &nv.value
                && let syn::Lit::Str(text) = &expr.lit
            {
                self.text.push_str(&text.value());
                self.text.push('\n');
            }
        }
        fn visit_item(&mut self, v: &'ast syn::Item) {
            self.flush();
            visit::visit_item(self, v);
            self.flush();
        }
        fn visit_impl_item(&mut self, v: &'ast syn::ImplItem) {
            self.flush();
            visit::visit_impl_item(self, v);
            self.flush();
        }
        fn visit_trait_item(&mut self, v: &'ast syn::TraitItem) {
            self.flush();
            visit::visit_trait_item(self, v);
            self.flush();
        }
        fn visit_field(&mut self, v: &'ast syn::Field) {
            self.flush();
            visit::visit_field(self, v);
            self.flush();
        }
        fn visit_variant(&mut self, v: &'ast syn::Variant) {
            self.flush();
            visit::visit_variant(self, v);
            self.flush();
        }
        fn visit_foreign_item(&mut self, v: &'ast syn::ForeignItem) {
            self.flush();
            visit::visit_foreign_item(self, v);
            self.flush();
        }
    }
    let mut docs = Docs {
        path: rel,
        text: String::new(),
        findings,
    };
    docs.visit_file(ast);
    docs.flush();
}

fn check_example(rel: &str, code: &str, findings: &mut Vec<HygieneFinding>) {
    let (rule, message) = match audit::identifier_lines(code, "unsafe") {
        Ok(lines) if lines.is_empty() => return,
        Ok(_) => ("doctest.unsafe", "doctest contains unsafe token".into()),
        Err(e) => ("doctest.parse", e),
    };
    findings.push(HygieneFinding {
        path: rel.into(),
        rule,
        message,
    });
}

fn collect_rs_files(
    root: &Path,
    dir: &Path,
    out: &mut Vec<PathBuf>,
    findings: &mut Vec<HygieneFinding>,
) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) => {
            findings.push(HygieneFinding {
                path: rel_display(root, dir),
                rule: "source.unreadable",
                message: format!("cannot read directory: {e}"),
            });
            return;
        }
    };
    collect_entries(
        root,
        dir,
        entries.map(|e| e.map(|entry| entry.path())),
        out,
        findings,
    );
}

fn collect_entries(
    root: &Path,
    dir: &Path,
    entries: impl Iterator<Item = std::io::Result<PathBuf>>,
    out: &mut Vec<PathBuf>,
    findings: &mut Vec<HygieneFinding>,
) {
    for entry in entries {
        let path = match entry {
            Ok(path) => path,
            Err(e) => {
                findings.push(HygieneFinding {
                    path: rel_display(root, dir),
                    rule: "source.unreadable",
                    message: format!("cannot read directory entry: {e}"),
                });
                continue;
            }
        };
        let meta = match fs::symlink_metadata(&path) {
            Ok(meta) => meta,
            Err(e) => {
                findings.push(HygieneFinding {
                    path: rel_display(root, &path),
                    rule: "source.unreadable",
                    message: format!("cannot inspect source entry: {e}"),
                });
                continue;
            }
        };
        if meta.file_type().is_symlink() {
            findings.push(HygieneFinding {
                path: rel_display(root, &path),
                rule: "source.symlink",
                message: "symlink inside src/ is forbidden".into(),
            });
            continue;
        }
        if meta.is_dir() {
            collect_rs_files(root, &path, out, findings);
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn check_release_inventory(root: &Path, inventory_rel: &Path, findings: &mut Vec<HygieneFinding>) {
    let inv_display = inventory_rel.to_string_lossy().replace('\\', "/");
    if !is_safe_relative_path(inventory_rel) {
        findings.push(HygieneFinding {
            path: inv_display,
            rule: "release.inventory_path",
            message: "release inventory path must be a safe repository-relative path".into(),
        });
        return;
    }
    let inv_path = root.join(inventory_rel);
    match fs::symlink_metadata(&inv_path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            findings.push(HygieneFinding {
                path: inv_display,
                rule: "release.inventory_symlink",
                message: "release inventory file must not be a symlink".into(),
            });
            return;
        }
        Ok(meta) if !meta.is_file() => {
            findings.push(HygieneFinding {
                path: inv_display,
                rule: "release.inventory_unreadable",
                message: "release inventory path is not a regular file".into(),
            });
            return;
        }
        Ok(_) => {}
        Err(e) => {
            findings.push(HygieneFinding {
                path: inv_display,
                rule: "release.inventory_unreadable",
                message: format!("cannot stat release inventory: {e}"),
            });
            return;
        }
    }
    let text = match fs::read_to_string(&inv_path) {
        Ok(text) => text,
        Err(e) => {
            findings.push(HygieneFinding {
                path: inv_display,
                rule: "release.inventory_unreadable",
                message: format!("cannot read release inventory: {e}"),
            });
            return;
        }
    };

    let mut declared = BTreeSet::new();
    let mut roots = BTreeSet::new();
    for (idx, line) in text.lines().enumerate() {
        let entry_path = Path::new(line);
        if line.is_empty() || line.contains('\\') || !is_safe_relative_path(entry_path) {
            findings.push(HygieneFinding {
                path: inv_display.clone(),
                rule: "release.inventory_entry",
                message: format!("line {} has invalid relative path `{line}`", idx + 1),
            });
            continue;
        }
        if !declared.insert(line.to_owned()) {
            findings.push(HygieneFinding {
                path: inv_display.clone(),
                rule: "release.inventory_duplicate",
                message: format!("duplicate inventory entry `{line}`"),
            });
            continue;
        }
        if let Some(Component::Normal(first)) = entry_path.components().next()
            && let Some(first_str) = first.to_str()
        {
            roots.insert(first_str.to_owned());
        }
        let full = root.join(entry_path);
        match fs::symlink_metadata(&full) {
            Ok(meta) if meta.file_type().is_symlink() => {
                findings.push(HygieneFinding {
                    path: line.to_owned(),
                    rule: "release.inventory_symlink",
                    message: "declared release file must not be a symlink".into(),
                });
            }
            Ok(meta) if !meta.is_file() => {
                findings.push(HygieneFinding {
                    path: line.to_owned(),
                    rule: "release.inventory_missing",
                    message: "declared release path is not a regular file".into(),
                });
            }
            Ok(_) => {}
            Err(e) => {
                findings.push(HygieneFinding {
                    path: line.to_owned(),
                    rule: "release.inventory_missing",
                    message: format!("declared release file is missing: {e}"),
                });
            }
        }
    }

    if root.join(".git").exists() && !roots.is_empty() {
        let output = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["ls-files", "--cached", "-z", "--"])
            .args(&roots)
            .output();
        match output {
            Ok(out) if out.status.success() => {
                let mut tracked = BTreeSet::new();
                for raw in out.stdout.split(|&b| b == 0) {
                    if raw.is_empty() {
                        continue;
                    }
                    match std::str::from_utf8(raw) {
                        Ok(path) => {
                            tracked.insert(path.to_owned());
                        }
                        Err(_) => {
                            findings.push(HygieneFinding {
                                path: inv_display.clone(),
                                rule: "release.inventory_git",
                                message: "git ls-files returned a non-UTF-8 path".into(),
                            });
                        }
                    }
                }
                for missing in tracked.difference(&declared) {
                    findings.push(HygieneFinding {
                        path: missing.clone(),
                        rule: "release.inventory_missing",
                        message: format!(
                            "tracked file is missing from release inventory `{inv_display}`"
                        ),
                    });
                }
                for extra in declared.difference(&tracked) {
                    findings.push(HygieneFinding {
                        path: extra.clone(),
                        rule: "release.inventory_untracked",
                        message: format!(
                            "entry in release inventory `{inv_display}` is not tracked by git"
                        ),
                    });
                }
            }
            Ok(out) => {
                findings.push(HygieneFinding {
                    path: inv_display,
                    rule: "release.inventory_git",
                    message: format!("git ls-files failed with status {}", out.status),
                });
            }
            Err(e) => {
                findings.push(HygieneFinding {
                    path: inv_display,
                    rule: "release.inventory_git",
                    message: format!("cannot invoke git to verify release inventory: {e}"),
                });
            }
        }
    }
}

fn check_forbidden_scripts(
    root: &Path,
    allowed_prefixes: &[String],
    findings: &mut Vec<HygieneFinding>,
) {
    let mut normalized_prefixes = Vec::with_capacity(allowed_prefixes.len());
    for raw in allowed_prefixes {
        let trimmed = raw.trim_end_matches('/');
        let path = Path::new(trimmed);
        if !is_safe_relative_path(path) {
            findings.push(HygieneFinding {
                path: trimmed.to_owned(),
                rule: "hygiene.allowed_script_prefix",
                message: format!("invalid allowed_script_prefix `{raw}`"),
            });
            continue;
        }
        normalized_prefixes.push(trimmed.replace('\\', "/"));
    }

    let files = collect_repo_files(root);
    for rel in files {
        if normalized_prefixes
            .iter()
            .any(|prefix| rel == *prefix || rel.starts_with(&format!("{prefix}/")))
        {
            continue;
        }
        let full = root.join(&rel);
        if let Some(kind) = classify_forbidden_script(&full) {
            findings.push(HygieneFinding {
                path: rel,
                rule: "repo.forbidden_script",
                message: format!("forbidden {kind} script outside allowed_script_prefixes"),
            });
        }
    }
}

fn collect_repo_files(root: &Path) -> BTreeSet<String> {
    if root.join(".git").exists()
        && let Ok(out) = Command::new("git")
            .current_dir(root)
            .args([
                "ls-files",
                "--cached",
                "--others",
                "--exclude-standard",
                "-z",
            ])
            .output()
        && out.status.success()
    {
        let mut files = BTreeSet::new();
        for entry in out.stdout.split(|&b| b == 0).filter(|e| !e.is_empty()) {
            let rel = String::from_utf8_lossy(entry).replace('\\', "/");
            if root.join(&rel).is_file() {
                files.insert(rel);
            }
        }
        return files;
    }

    let mut files = BTreeSet::new();
    walk_repo_files(root, root, &mut files);
    files
}

fn walk_repo_files(root: &Path, dir: &Path, out: &mut BTreeSet<String>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let skip = path.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                matches!(
                    n,
                    ".git"
                        | "target"
                        | ".lake"
                        | ".helen"
                        | ".claude"
                        | ".codex"
                        | "node_modules"
                        | ".venv"
                        | "__pycache__"
                )
            });
            if !skip {
                walk_repo_files(root, &path, out);
            }
        } else if meta.is_file() {
            out.insert(rel_display(root, &path));
        }
    }
}

fn check_rq_references(root: &Path, findings: &mut Vec<HygieneFinding>) {
    const MAX_SCAN_BYTES: u64 = 4 << 20;
    for rel in collect_repo_files(root) {
        if let Some(tok) = find_rq_token(&rel) {
            findings.push(HygieneFinding {
                path: rel.clone(),
                rule: "repo.rq_reference",
                message: format!("path contains untracked research-query reference `{tok}`"),
            });
            continue;
        }
        let full = root.join(&rel);
        let Ok(meta) = fs::metadata(&full) else {
            continue;
        };
        if meta.len() > MAX_SCAN_BYTES {
            continue;
        }
        let Ok(text) = fs::read_to_string(&full) else {
            continue;
        };
        for (idx, line) in text.lines().enumerate() {
            if let Some(tok) = find_rq_token(line) {
                findings.push(HygieneFinding {
                    path: rel.clone(),
                    rule: "repo.rq_reference",
                    message: format!(
                        "line {} contains untracked research-query reference `{tok}`",
                        idx + 1
                    ),
                });
                break;
            }
        }
    }
}

fn find_rq_token(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 2 < bytes.len() {
        if (bytes[i] == b'r' || bytes[i] == b'R')
            && (bytes[i + 1] == b'q' || bytes[i + 1] == b'Q')
            && bytes[i + 2].is_ascii_digit()
        {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            if before_ok {
                let mut end = i + 2;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                let after_ok = end == bytes.len() || !bytes[end].is_ascii_alphanumeric();
                if after_ok {
                    return text.get(i..end);
                }
            }
        }
        i += 1;
    }
    None
}

fn classify_forbidden_script(path: &Path) -> Option<&'static str> {
    if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
        return match ext.to_ascii_lowercase().as_str() {
            "py" => Some("Python"),
            "sh" | "bash" | "zsh" | "fish" => Some("shell"),
            "ps1" | "bat" | "cmd" => Some("batch/PowerShell"),
            _ => None,
        };
    }
    // Check extensionless files for a `#!` interpreter line (first 128 bytes).
    let file = fs::File::open(path).ok()?;
    let mut buf = [0u8; 128];
    let n = std::io::Read::read(&mut file.take(128), &mut buf).ok()?;
    let head = std::str::from_utf8(&buf[..n]).ok()?;
    let first_line = head.lines().next()?;
    let rest = first_line.strip_prefix("#!")?.trim();
    if rest.contains("python") {
        Some("Python (shebang)")
    } else if rest.split_whitespace().any(|tok| {
        tok == "sh"
            || tok == "bash"
            || tok == "zsh"
            || tok == "dash"
            || tok == "ksh"
            || tok == "fish"
            || tok.ends_with("/sh")
            || tok.ends_with("/bash")
            || tok.ends_with("/zsh")
            || tok.ends_with("/dash")
            || tok.ends_with("/ksh")
            || tok.ends_with("/fish")
    }) {
        Some("shell (shebang)")
    } else {
        None
    }
}

fn is_safe_relative_path(path: &Path) -> bool {
    let mut saw_normal = false;
    for comp in path.components() {
        match comp {
            Component::Normal(_) => saw_normal = true,
            _ => return false,
        }
    }
    saw_normal
}

fn rel_display(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_dependencies_are_audited_transitively_with_exclusions() {
        let temp = crate::capture::toolchain::ScratchDir::create("implicit", false).unwrap();
        let root = temp.path();
        for name in ["app", "mid", "leaf", "external"] {
            fs::create_dir(root.join(name)).unwrap();
            fs::write(
                root.join(name).join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.0.0'\n"),
            )
            .unwrap();
        }
        fs::write(root.join("Cargo.toml"),"[workspace]\nmembers=['app']\nexclude=['external']\n[workspace.dependencies]\nmid={path='mid'}").unwrap();
        fs::write(root.join("app/Cargo.toml"),"[package]\nname='app'\n[dependencies]\nmid.workspace=true\nexternal.path='../external'").unwrap();
        fs::write(
            root.join("mid/Cargo.toml"),
            "[package]\nname='mid'\n[target.'cfg(unix)'.build-dependencies]\nleaf.path='../leaf'",
        )
        .unwrap();
        for name in ["leaf", "external"] {
            fs::write(root.join(name).join("build.rs"), "fn main(){}").unwrap();
        }
        let report = check_workspace(root, &HygienePolicy::default()).unwrap();
        assert_eq!(report.manifests_checked, 3);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(report.findings[0].path, "leaf/build.rs");
    }

    #[test]
    fn routing_is_forbidden_even_inside_functions_and_within_src() {
        let ast = syn::parse_file(
            r#"
            #[path = "local.rs"] mod local;
            fn f(){ #[cfg_attr(unix, cfg_attr(test, path = "other.rs"))] mod other; }
            #[cfg_attr(feature = "path", allow(dead_code))] mod fine;
        "#,
        )
        .unwrap();
        let mut findings = Vec::new();
        check_path_attrs("src/lib.rs", &ast, &mut findings);
        assert_eq!(findings.len(), 2);
        assert!(findings.iter().all(|f| f.rule == "source.path_attr"));
    }

    #[test]
    fn incomplete_enumeration_reports_both_entry_and_metadata_failure() {
        let root = crate::capture::toolchain::ScratchDir::create("enumerate", false).unwrap();
        let dir = root.path().join("src");
        let mut findings = Vec::new();
        collect_entries(
            root.path(),
            &dir,
            [
                Err(std::io::Error::other("directory changed")),
                Ok(dir.join("gone.rs")),
            ]
            .into_iter(),
            &mut vec![],
            &mut findings,
        );
        assert_eq!(
            findings.iter().map(|f| f.path.as_str()).collect::<Vec<_>>(),
            ["src", "src/gone.rs"]
        );
        assert!(findings.iter().all(|f| f.rule == "source.unreadable"));
    }

    #[test]
    fn method_examples_keep_language_and_item_boundaries() {
        let ast = syn::parse_file(
            r#"
            trait Demo {
                /// ~~~text
                /// unsafe
                /// ~~~
                /// ~~~rust
                /// unsafe {}
                /// ~~~
                fn show();
            }
            impl A {
                /// ```rust
                /// unsafe {}
                /// ```
                fn other(){}
                /// ```
                /// {
                /// ```
                fn broken(){}
            }
        "#,
        )
        .unwrap();
        let mut findings = Vec::new();
        check_doctests("src/lib.rs", &ast, true, &mut findings);
        assert_eq!(
            findings.iter().map(|f| f.rule).collect::<Vec<_>>(),
            ["doctest.unsafe", "doctest.unsafe", "doctest.parse"]
        );
    }

    #[test]
    fn lint_applies_to_each_crate_root_and_can_be_inherited() {
        let root = std::env::temp_dir().join(format!("merci-roots-{}", std::process::id()));
        fs::create_dir_all(root.join("src/bin/nested")).unwrap();
        let manifest = "[package]\nname='roots'\nversion='1.0.0'\nedition='2024'\n[[bin]]\nname='custom'\npath='src/custom.rs'\n[workspace.lints.rust]\nunsafe_code='forbid'\n";
        fs::write(root.join("Cargo.toml"), manifest).unwrap();
        fs::write(root.join("src/lib.rs"), "#![forbid(unsafe_code)]").unwrap();
        let paths = [
            "src/bin/another.rs",
            "src/bin/nested/main.rs",
            "src/custom.rs",
            "src/main.rs",
        ];
        for path in paths {
            fs::write(root.join(path), "fn main() {}").unwrap();
        }
        let audit = || check_workspace(&root, &HygienePolicy::default()).unwrap();
        assert_eq!(
            audit()
                .findings
                .iter()
                .map(|f| f.path.as_str())
                .collect::<Vec<_>>(),
            paths
        );
        fs::write(
            root.join("Cargo.toml"),
            format!("{manifest}[lints]\nworkspace=true\n"),
        )
        .unwrap();
        assert!(audit().is_clean());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn visits_unsafe_blocks_in_initializers_and_async_expressions() {
        let ast=syn::parse_file("const C: () = unsafe {}; static S: () = unsafe {}; async fn f(){async { unsafe {} }.await; unsafe {future()}.await;}").unwrap();
        let mut findings = Vec::new();
        check_unsafe("src/lib.rs", &ast, &mut findings);
        assert_eq!(findings.len(), 4);
    }

    #[test]
    fn both_cargo_config_names_reject_patches() {
        let tmp = crate::capture::toolchain::ScratchDir::create("patch", false).unwrap();
        fs::create_dir(tmp.path().join(".cargo")).unwrap();
        for name in [".cargo/config", ".cargo/config.toml"] {
            fs::write(
                tmp.path().join(name),
                "[patch.crates-io]\ndemo={path='local'}",
            )
            .unwrap();
        }
        let mut findings = vec![];
        check_cargo_configs(tmp.path(), &mut findings);
        assert_eq!(findings.len(), 2);
        assert!(findings.iter().all(|f| f.rule == "config.redirection"));
    }

    #[test]
    fn zero_deps_matches_local_inventory_and_declarations() {
        let tmp = crate::capture::toolchain::ScratchDir::create("inventory", false).unwrap();
        let dir = tmp.path();
        fs::create_dir(dir.join("child")).unwrap();
        let manifest = "[package]\nname='demo'\nversion='0.1.0'\n[dependencies]\nalias={package='child',path='child'}\n";
        fs::write(dir.join("Cargo.toml"), manifest).unwrap();
        fs::write(
            dir.join("child/Cargo.toml"),
            "[package]\nname='child'\nversion='1.0.0'",
        )
        .unwrap();
        let policy = HygienePolicy {
            require_zero_external_deps: true,
            ..HygienePolicy::default()
        };
        let audit = || check_workspace(dir, &policy).unwrap();
        let first = "[[package]]\nname='demo'\nversion='0.1.0'\ndependencies=['child']\n";
        let lock = format!("{first}[[package]]\nname='child'\nversion='1.0.0'\n");
        for bad in [
            "package=[]",
            first,
            &lock.replace("1.0.0", "2.0.0"),
            &lock.replace("['child']", "[]"),
            &lock.replace("['child']", "42"),
        ] {
            fs::write(dir.join("Cargo.lock"), bad).unwrap();
            assert!(!audit().is_clean(), "{bad}");
        }
        fs::write(dir.join("Cargo.lock"), lock).unwrap();
        assert!(audit().is_clean());
        fs::write(dir.join("Cargo.toml"), format!("{manifest}external='1'\n")).unwrap();
        assert!(!audit().is_clean());
    }

    #[test]
    fn clean_zero_dep_workspace_passes_and_mutations_fail() {
        let dir = std::env::temp_dir().join(format!("merci-hygiene-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            dir.join("Cargo.lock"),
            "version = 4\n\n[[package]]\nname = \"demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/lib.rs"),
            "#![forbid(unsafe_code)]\n/// Safe example.\n/// ```\n/// let x = 1 + 1;\n/// ```\npub fn add(a: u64, b: u64) -> u64 { a + b }\n",
        )
        .unwrap();

        let policy = HygienePolicy {
            require_zero_external_deps: true,
            ..HygienePolicy::default()
        };
        let clean = check_workspace(&dir, &policy).unwrap();
        assert!(clean.is_clean(), "findings: {:?}", clean.findings);
        assert_eq!(clean.manifests_checked, 1);
        assert_eq!(clean.rust_files_checked, 1);

        // Adding a build.rs or unsafe doctest is caught.
        fs::write(dir.join("build.rs"), "fn main() {}\n").unwrap();
        let dirty = check_workspace(&dir, &policy).unwrap();
        assert!(
            dirty
                .findings
                .iter()
                .any(|f| f.rule == "manifest.build_script")
        );
        fs::remove_file(dir.join("build.rs")).unwrap();

        fs::write(
            dir.join("src/lib.rs"),
            "#![forbid(unsafe_code)]\n/// ```\n/// unsafe { }\n/// ```\npub fn f() {}\n",
        )
        .unwrap();
        let dirty = check_workspace(&dir, &policy).unwrap();
        assert!(dirty.findings.iter().any(|f| f.rule == "doctest.unsafe"));

        // Release inventory checks regular-file presence, duplicates, and traversal.
        fs::write(
            dir.join("src/lib.rs"),
            "#![forbid(unsafe_code)]\npub fn add(a: u64, b: u64) -> u64 { a + b }\n",
        )
        .unwrap();
        fs::write(
            dir.join("files.txt"),
            "Cargo.toml\nCargo.lock\nsrc/lib.rs\n",
        )
        .unwrap();
        let inv_policy = HygienePolicy {
            require_zero_external_deps: true,
            release_inventory: Some(PathBuf::from("files.txt")),
            ..HygienePolicy::default()
        };
        let clean_inv = check_workspace(&dir, &inv_policy).unwrap();
        assert!(clean_inv.is_clean(), "findings: {:?}", clean_inv.findings);

        fs::write(
            dir.join("files.txt"),
            "Cargo.toml\nCargo.toml\n../escape.rs\nmissing.rs\n",
        )
        .unwrap();
        let bad_inv = check_workspace(&dir, &inv_policy).unwrap();
        assert!(
            bad_inv
                .findings
                .iter()
                .any(|f| f.rule == "release.inventory_duplicate")
        );
        assert!(
            bad_inv
                .findings
                .iter()
                .any(|f| f.rule == "release.inventory_entry")
        );
        assert!(
            bad_inv
                .findings
                .iter()
                .any(|f| f.rule == "release.inventory_missing")
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn forbid_scripts_flags_python_shell_and_shebangs_outside_allowed_prefixes() {
        let scratch =
            crate::capture::toolchain::ScratchDir::create("forbid-scripts", false).unwrap();
        let dir = scratch.path();
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::create_dir_all(dir.join("bindings/py")).unwrap();
        fs::create_dir_all(dir.join("bindings/py_other")).unwrap();
        fs::create_dir_all(dir.join("scripts")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/lib.rs"),
            "#![forbid(unsafe_code)]\npub fn ok() -> u32 { 1 }\n",
        )
        .unwrap();
        // Allowed under bindings/py
        fs::write(dir.join("bindings/py/mod.py"), "x = 1\n").unwrap();
        // Forbidden: prefix-confusion directory, top-level .sh, extensionless shebang
        fs::write(dir.join("bindings/py_other/bad.py"), "x = 2\n").unwrap();
        fs::write(dir.join("verify.sh"), "#!/bin/sh\necho hi\n").unwrap();
        fs::write(
            dir.join("scripts/docs"),
            "#!/usr/bin/env python3\nprint(1)\n",
        )
        .unwrap();
        // Non-script extensionless file must not trigger
        fs::write(dir.join("LICENSE"), "MIT\n").unwrap();

        let policy = HygienePolicy {
            forbid_scripts: true,
            allowed_script_prefixes: vec!["bindings/py".into()],
            ..HygienePolicy::default()
        };
        let report = check_workspace(dir, &policy).unwrap();
        let script_paths: Vec<&str> = report
            .findings
            .iter()
            .filter(|f| f.rule == "repo.forbidden_script")
            .map(|f| f.path.as_str())
            .collect();
        assert_eq!(
            script_paths,
            vec!["bindings/py_other/bad.py", "scripts/docs", "verify.sh"]
        );
    }

    #[test]
    fn extra_roots_audits_detached_crates_and_rejects_traversal() {
        let scratch = crate::capture::toolchain::ScratchDir::create("extra-roots", false).unwrap();
        let dir = scratch.path();
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::create_dir_all(dir.join("detached/src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\nexclude = [\"detached\"]\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/lib.rs"),
            "#![forbid(unsafe_code)]\npub fn ok() -> u32 { 1 }\n",
        )
        .unwrap();
        fs::write(
            dir.join("detached/Cargo.toml"),
            "[package]\nname = \"detached\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            dir.join("detached/src/lib.rs"),
            "pub fn missing_forbid() -> u32 { 2 }\n",
        )
        .unwrap();

        // Without extra_roots, detached crate is skipped.
        let base = check_workspace(dir, &HygienePolicy::default()).unwrap();
        assert!(base.is_clean(), "{:?}", base.findings);
        assert_eq!(base.manifests_checked, 1);

        // With extra_roots, detached crate is audited and bad traversal is flagged.
        let policy = HygienePolicy {
            extra_roots: vec!["detached".into(), "../escape".into()],
            ..HygienePolicy::default()
        };
        let report = check_workspace(dir, &policy).unwrap();
        assert_eq!(report.manifests_checked, 2);
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.path == "detached/src/lib.rs" && f.rule == "manifest.forbid_unsafe"),
            "unexpected findings: {:?}",
            report.findings
        );
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.path == "../escape" && f.rule == "manifest.extra_root")
        );
    }

    #[test]
    fn forbid_rq_refs_flags_paths_and_text_without_false_positives() {
        let scratch = crate::capture::toolchain::ScratchDir::create("forbid-rq", false).unwrap();
        let dir = scratch.path();
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        let bad_ref = concat!("R", "Q", "848");
        let bad_file = concat!("r", "q", "123", "_notes.md");
        fs::write(
            dir.join("src/lib.rs"),
            format!("#![forbid(unsafe_code)]\n// See {bad_ref} for details.\npub fn ok() -> u32 {{ 1 }}\n"),
        )
        .unwrap();
        fs::write(dir.join(bad_file), "plain text\n").unwrap();
        fs::write(
            dir.join("README.md"),
            "torque123 and barq9 are ordinary words\n",
        )
        .unwrap();

        let policy = HygienePolicy {
            forbid_rq_refs: true,
            ..HygienePolicy::default()
        };
        let report = check_workspace(dir, &policy).unwrap();
        let rq_paths: Vec<&str> = report
            .findings
            .iter()
            .filter(|f| f.rule == "repo.rq_reference")
            .map(|f| f.path.as_str())
            .collect();
        assert_eq!(rq_paths, vec![bad_file, "src/lib.rs"]);
    }
}
