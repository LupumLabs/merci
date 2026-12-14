//! Host filesystem implementation of [`super::workspace::Files`].
//!
//! Every relative path is walked component by component from the root without
//! following symbolic links, and every read is bounded by the caller's byte
//! limit. Only [`HostFiles::open_packages`] resolves symbolic links on the way
//! to Lake's `.lake` directory once when opening it; no link below it is ever
//! followed.

use std::{
    env,
    ffi::OsString,
    fs::{self, File},
    io::{self, Read as _},
    path::{Component, Path, PathBuf},
};

use super::graph::Graph;
use super::policy::{Policy, Report};
use super::workspace::{Files, Kind, LoadError, Workspace};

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

/// Resolve the pinned Lean toolchain `src/lean` directory under `ELAN_HOME`
/// (or `$HOME/.elan`) from `<workspace>/lean-toolchain`.
///
/// # Errors
///
/// Returns an error if `lean-toolchain` cannot be read or is empty, if elan
/// home cannot be located, or if the expected `src/lean` directory is absent.
pub fn locate_toolchain_src(workspace: &Path) -> Result<PathBuf, String> {
    let tc_file = workspace.join("lean-toolchain");
    let raw =
        fs::read_to_string(&tc_file).map_err(|err| format!("{}: {err}", tc_file.display()))?;
    let spec = raw.trim();
    if spec.is_empty() {
        return Err(format!("{}: empty toolchain pin", tc_file.display()));
    }
    let dir_name = spec.replace('/', "--").replace(':', "---");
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
        Err(format!(
            "toolchain sources not found at {}; pass --toolchain DIR",
            candidate.display()
        ))
    }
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
    check_lean_env()?;
    let _snapshot =
        read_snapshot(workspace_dir).map_err(|e| format!("{}: {e}", workspace_dir.display()))?;
    let policy_file = policy_path.map_or_else(
        || workspace_dir.join("boundary-policy.toml"),
        Path::to_path_buf,
    );
    let policy_text = fs::read_to_string(&policy_file)
        .map_err(|err| format!("{}: {err}", policy_file.display()))?;
    let policy =
        Policy::parse(&policy_text).map_err(|err| format!("{}: {err}", policy_file.display()))?;

    let resolved_toolchain = match toolchain_dir {
        Some(dir) => dir.to_path_buf(),
        None => locate_toolchain_src(workspace_dir)?,
    };

    let files = HostFiles::open(workspace_dir).map_err(|err| err.to_string())?;
    let toolchain = HostFiles::open(&resolved_toolchain).map_err(|err| err.to_string())?;
    let workspace = Workspace::load(
        &files,
        |lake_dir| HostFiles::open_packages(workspace_dir, lake_dir),
        &toolchain,
        &policy.stand_ins,
    )
    .map_err(|err| err.to_string())?;
    let graph = Graph::of(&workspace).map_err(|err| err.to_string())?;
    Ok(policy.check(&graph))
}

/// Shared leases on the workspace and its enclosing proof publication roots.
#[must_use = "hold the snapshot until the graph has been constructed"]
pub struct ProofSnapshot {
    _guards: Vec<File>,
}

/// Keep generated modules stable through workspace loading and graph construction.
///
/// # Errors
/// Returns immediately if the proof root is inaccessible or a writer holds it.
pub fn read_snapshot(root: &Path) -> io::Result<ProofSnapshot> {
    let absolute = std::path::absolute(root)?;
    let canonical = fs::canonicalize(root)?;
    // The Lake root can be nested, e.g. proofs/replay-check. Inspect the
    // lexical path as well when the proofs directory itself is a symlink.
    let mut roots = std::collections::BTreeSet::from([canonical.clone()]);
    for dir in absolute.ancestors().chain(canonical.ancestors()) {
        if dir.file_name().is_some_and(|name| name == "proofs") {
            let _ = roots.insert(fs::canonicalize(dir)?);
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
    Ok(ProofSnapshot { _guards: guards })
}

/// A read-only view of one host directory tree.
#[derive(Clone, Debug)]
pub struct HostFiles {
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
        let meta = fs::metadata(&root).map_err(|err| LoadError::Io(root.clone(), err))?;
        if !meta.is_dir() {
            return Err(LoadError::NotRegular(root));
        }
        Ok(Self { root })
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
        let segments = split_relative(lake_dir)?;
        let mut target = workspace_root.to_path_buf();
        for seg in segments {
            target.push(seg);
        }
        let resolved =
            fs::canonicalize(&target).map_err(|err| LoadError::Io(PathBuf::from(lake_dir), err))?;
        let meta =
            fs::metadata(&resolved).map_err(|err| LoadError::Io(PathBuf::from(lake_dir), err))?;
        if !meta.is_dir() {
            return Err(LoadError::NotRegular(PathBuf::from(lake_dir)));
        }
        Ok(Self { root: resolved })
    }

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
        let (host, meta) = self.walk(path)?;
        if !meta.is_dir() {
            return Err(LoadError::NotRegular(PathBuf::from(path)));
        }
        let entries = fs::read_dir(&host).map_err(|err| LoadError::Io(PathBuf::from(path), err))?;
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

    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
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
