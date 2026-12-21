//! A Lean workspace as Lake 4.31 lays it out.
//!
//! It holds its modules, the source roots of its libraries, of its pinned
//! packages and of its toolchain, the package modules its imports reach, and
//! every other `.lean` file beside them.
//!
//! The loader reads through [`Files`] and nothing else: it opens nothing and
//! asks the host nothing, so what it decides follows from what an
//! implementation returns. Paths in a [`LoadError`] the loader returns are
//! relative to the workspace's root, as the loader names them to [`Files`];
//! a path in the toolchain is shown below `<toolchain>`.
//!
//! A source root is a directory, its owner, and the names its libraries
//! claim there (`isBuildableModule`: a glob matches the name, or it lies
//! within a root a glob matches). The roots are these, and only these:
//!
//! * each library source directory of the workspace's `lakefile.toml`; a
//!   `lakefile.lean` beside it, which Lake would load instead, refuses the
//!   load;
//! * each library source directory of each package Lake loads, the closure
//!   of `require` from the root lakefile, each pinned by the manifest and
//!   found below `.lake/packages` at its checkout and `subDir`; its libraries
//!   come from its `lakefile.toml` or, for a `lakefile.lean`, which is never
//!   evaluated, from the [`StandIn`] bound to the SHA-256 of its bytes. A
//!   required package left unpinned, a pinned one nothing requires, a missing
//!   or mismatched stand-in, or package overrides refuse the load;
//! * the toolchain's core source directory, claiming the names under
//!   `Init`, `Lean`, `Leanc`, `LeanChecker`, `LeanIR` and `Std`, and Lake's
//!   own at `lake` below it, claiming the names under `Lake` and `LakeMain`.
//!
//! Claims come first, as in Lake (`Workspace.findModules`,
//! `Config/Workspace.lean:283`, through `isBuildableModule`,
//! `Config/LeanLibConfig.lean:128`), and only then the file. One local
//! (workspace or package) root claims `A.B.C`: it provides it when it holds
//! `A/B/C.lean` under that spelling and nothing else folds to it there, and
//! the name is unknown when it holds none, whoever else does, since Lake
//! builds that missing file and fails. Two or more claim it: ambiguous.
//! None: the toolchain provides it when it holds the file, since Lean then
//! takes the name from its search path, whose last entry is the
//! toolchain's, and nothing ahead of it holds the name (precondition 3
//! below). A local claimant holding a file the toolchain also holds
//! wins only by that search order, so it is ambiguous. This is sound
//! because a module Lake compiles is `srcDir/A/B/C.lean` of the library that
//! claims it (`Module.leanFile`, `Config/Module.lean:89`).
//!
//! What Lake 4.31 consults between an import and the file it compiles:
//!
//! | input | here |
//! | --- | --- |
//! | root `lakefile.lean`, else `lakefile.toml` | `.lean` refused; `.toml` read |
//! | library `name`, `srcDir`, `roots`, `globs` | read |
//! | package `srcDir`, `packagesDir`; nested source directories | refused |
//! | `require`: `name` | read: the manifest pins exactly its closure; a repeated name, or one naming its own package or the root, refused |
//! | `require`: `git` string, `rev`, `subDir`, `scope`, `version` | cannot move a module: the pin and `HEAD` fix the checkout |
//! | `require`: `path`, `source`, `options`, `git` table | refused |
//! | `lean_exe` roots | cannot provide an import: `findModule?` searches libraries |
//! | other lakefile keys (targets, options, facets, drivers, release builds) | cannot move a module's file |
//! | manifest `version` 1.x, `lakeDir` `.lake`, `packagesDir` `.lake/packages` | read; other values refused |
//! | manifest package `name`, `type` git, `rev`, `subDir`, `configFile` | read; `type` path refused |
//! | manifest `url`, `scope`, `inputRev`, `inherited`, `manifestFile`, `fixedToolchain` | cannot move a checkout pinned at `rev` |
//! | `.lake/package-overrides.json` | refused when present, under any spelling |
//! | Lake's options `--packages`, `-K`, `-R` | precondition 1, discharged by the runner of `lake build` |
//! | a package's `lakefile.lean` | read only through its stand-in |
//! | `.lake/config/N/lakefile.olean` | precondition 4, discharged by the runner of `lake build` |
//! | checkout `.git/HEAD` | read: detached at `rev`, beside `objects` and `refs` |
//! | remote URL, `LAKE_PKG_URL_MAP` | cannot move a checkout whose `HEAD` is `rev`: Lake consults them only to fetch and check out `rev` |
//! | `GIT_DIR`, `GIT_WORK_TREE` | precondition 5, discharged by `mercies lean` in its environment and the runner in the build's |
//! | build outputs, traces, Lake's artifact cache | cannot move a module's file: they decide whether it is compiled, not which |
//! | `LEAN_PATH`, package build directories, Lake's library directory | precondition 3, discharged by `mercies lean` for `LEAN_PATH` in its environment and the runner for the rest |
//! | `LEAN_SRC_PATH` | cannot move a file: the build does not read it |
//! | the toolchain | `--toolchain`, else `lean-toolchain` at Lake 4.31; `ELAN_TOOLCHAIN` and elan overrides refused by `mercies lean` |
//! | `LAKE_OVERRIDE_LEAN`, `LEAN_SYSROOT`, `LEAN`, `LAKE_HOME` | precondition 2, discharged by `mercies lean` in its environment and the runner in the build's |
//! | path case, separators, drives | one folding rule; separators and drives refused |
//!
//! # What the build must hold
//!
//! The graph is the one `lake build` compiles, provided:
//!
//! 1. Lake runs without `--packages`, `-K` or `-R`, which change its
//!    configuration; the runner that launches `lake build` discharges this.
//! 2. Lake uses the toolchain whose sources were indexed, with no
//!    `LAKE_OVERRIDE_LEAN`, `LEAN_SYSROOT`, `LEAN` or `LAKE_HOME` redirect;
//!    `mercies lean` discharges this in its environment, the runner in the
//!    build's.
//! 3. No `.olean` for a name no library claims lies ahead of the toolchain
//!    on the search path (a package's build directory, Lake's library
//!    directory, `LEAN_PATH`); `mercies lean` discharges `LEAN_PATH` in its
//!    environment, the runner the rest.
//! 4. `.lake/config` holds Lake's own output for the bytes read here; the
//!    runner discharges this.
//! 5. Git reports the `HEAD` read here, with no `GIT_DIR` or `GIT_WORK_TREE`
//!    redirect; `mercies lean` discharges this in its environment, the
//!    runner in the build's.
//!
//! Out of scope, and how each is kept from passing silently: a `srcDir`
//! that leaves its package's directory, refused because every Lake path
//! read is relative and holds no `..`; and a name no library claims that
//! Lake satisfies from a stale `.olean`: this reader reads sources only, so
//! such a name is unknown here, which is a violation.
//!
//! Invariants established by [`Workspace::load`]:
//!
//! * each of the three trees (the workspace, Lake's directory, the
//!   toolchain) is listed into one snapshot, each directory at most once,
//!   and every lookup, the walk and the index read that snapshot only;
//! * every name the loader looks up by spelling (`lakefile.lean`,
//!   `lakefile.toml`, `lake-manifest.json`, Lake's directory and its
//!   package overrides, the packages directory, each package's root and
//!   configuration file, `.git` and its `objects`, `refs` and `HEAD`, each
//!   source directory, the toolchain's `Init.lean` and `lake`) is found
//!   under one case folding, and an entry stored under another spelling of
//!   it refuses the load; a module name an import makes is matched under
//!   the same folding, and a match under another spelling is ambiguous;
//! * every insertion into a snapshot, an index, a resolution or a table of
//!   the graph built from the workspace is charged at one choke point, so
//!   together they hold at most [`MAX_INDEXED`] entries of
//!   [`MAX_INDEX_BYTES`], or the load is refused; an index holds each file
//!   of its tree once, however many source roots enclose it;
//! * a module is a file `src/M.lean` where a library on `src` claims `M`;
//!   two such files for one name refuse the load; any other `.lean` file is
//!   loose, which Lake never builds;
//! * no file Lake builds escapes: a file a library's globs build under a name
//!   this reader cannot spell (one Lake would escape, such as `A/B-C.lean`,
//!   `A/B.C.lean` or anything below a hidden directory), or under a name a
//!   glob stem gives it only under case folding, whatever an exact claim
//!   names it, is refused;
//! * every library source directory is reached from the root one listed
//!   component at a time, each under exactly the spelling the lakefile
//!   gives, or the load is refused;
//! * where Lake reads, below a library source directory or on the way to
//!   one, an entry listed as a symbolic link, or a `.lean` entry listed as a
//!   special file, is refused; elsewhere such an entry is skipped, never
//!   listed or read;
//! * an entry name that is not UTF-8 is refused, unless it is hidden and no
//!   glob walk of Lake's enters its directory; hidden entries are visited
//!   only where a glob walk of Lake's would enter them, or on the way to a
//!   library source directory;
//! * every walk is iterative and enters no directory deeper than
//!   [`MAX_DEPTH`], or the load is refused;
//! * Lake's directory is never the workspace's root, a library source
//!   directory, on the way to one, a directory a glob walk of Lake's
//!   enters, or one below which a library's root or glob stem names a
//!   module, so the walk, which skips it, skips nothing Lake builds;
//!   otherwise the load is refused;
//! * Lake's directory, when present, is opened as a second root; every
//!   loaded package's checkout is a directory whose `.git` is a directory
//!   holding `objects`, `refs` and a `HEAD` detached at the manifest's
//!   commit, and its root holds the configuration file Lake loads, or the
//!   load is refused;
//! * a package or toolchain root is indexed by a walk that enters only
//!   directories whose names an import can spell (never `.lake` or `.git`)
//!   and refuses a link or special file whose name an import can spell,
//!   which Lake would follow or block on;
//! * every file is read once, through [`Files::read`], and its header and its
//!   provenance come from those same bytes; every module's header parsed,
//!   every package module an import reaches read for its own imports, and
//!   loose files keep their parse outcome;
//! * every name an import makes, from the workspace or from a package module
//!   an import reached, has a [`Resolution`]. A toolchain module is placed,
//!   never read: the toolchain was built before any workspace and imports
//!   nothing of it.
//!
//! [`Workspace::anchors`] are the modules each library presents as entry
//! points: its roots and the stems of its exact and `.*` globs that have a
//! file. That is a fact of the libraries' declarations alone, so default
//! targets and facets, which pick what `lake build` compiles and not what a
//! library declares, are not read.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ffi::OsString,
    fmt::{self, Write as _},
    io,
    path::{Path, PathBuf},
    rc::Rc,
};

use sha2::{Digest as _, Sha256};

use super::{
    aeneas::{self, Emission},
    header::{Header, HeaderError},
    lake::{
        LAKE_DIR, LakeError, Lakefile, MAX_LAKE_FILE, Manifest, PACKAGES_DIR, Package, RelDir,
        StandIn, fold,
    },
    name::{Glob, ModuleName},
    quote,
};

/// Largest source file read, in bytes.
pub const MAX_SOURCE: u64 = 16 << 20;
/// Most `.lean` files read, workspace and package modules together.
pub const MAX_FILES: usize = 200_000;
/// Most bytes read in one load, all files together.
pub const MAX_TOTAL: u64 = 1 << 30;
/// Most entries one directory may hold.
pub const MAX_LISTED: usize = 1 << 16;
/// Deepest directory a walk enters, in components below its root.
pub const MAX_DEPTH: usize = 256;
/// Most packages a manifest may pin.
pub const MAX_PINNED: usize = 1 << 10;
/// Most entries one load holds in its snapshots, indexes, resolutions and
/// graph tables together: each insertion into any of them is charged.
pub const MAX_INDEXED: usize = 1 << 22;
/// Most bytes those entries hold together.
pub const MAX_INDEX_BYTES: u64 = 1 << 28;
/// Largest `.git/HEAD` read, in bytes.
const MAX_HEAD: u64 = 1 << 10;
/// The packages directory below Lake's directory.
const PACKAGES: &str = "packages";
/// The file below Lake's directory whose entries replace the manifest's.
const OVERRIDES: &str = "package-overrides.json";

/// The toolchain's source roots below its `src/lean`, each with the root
/// names its libraries claim there.
pub(super) const TOOLCHAIN: [(&str, &[&str]); 2] = [
    (
        "",
        &["Init", "Lean", "Leanc", "LeanChecker", "LeanIR", "Std"],
    ),
    ("lake", &["Lake", "LakeMain"]),
];

/// What a pinned package's checkout holds in place of a `HEAD` detached at
/// the manifest's commit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Head {
    /// No `.git`, or no `HEAD` in it.
    Missing,
    /// `.git` is not a directory: a worktree's or a submodule's pointer, or
    /// a link, none of which is followed.
    Pointer,
    /// `.git` lacks the `objects` or `refs` directory, so Git would take an
    /// enclosing repository's `HEAD` instead (`is_git_directory`).
    Unrepository,
    /// A symbolic `HEAD`, naming a branch.
    Symbolic,
    /// Neither a commit nor a symbolic reference.
    Malformed,
    /// Another commit.
    Commit(String),
}

impl fmt::Display for Head {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing => f.write_str("has no .git/HEAD"),
            Self::Pointer => f.write_str("has a .git that is not a directory"),
            Self::Unrepository => {
                f.write_str("has a .git without objects or refs, which Git looks past")
            }
            Self::Symbolic => f.write_str("has a symbolic HEAD"),
            Self::Malformed => f.write_str("has a malformed HEAD"),
            Self::Commit(found) => write!(f, "is at {found}"),
        }
    }
}

/// Why a workspace could not be loaded. Every path in an error a load
/// returns is relative to the workspace's root.
#[derive(Debug)]
pub enum LoadError {
    /// A file or directory could not be read.
    Io(PathBuf, io::Error),
    /// A Lake file was refused.
    Lake(PathBuf, LakeError),
    /// A `lakefile.lean` at the workspace's root, which Lake loads before
    /// `lakefile.toml` and this reader never evaluates.
    LeanConfig(PathBuf),
    /// A pinned package configured by a `lakefile.lean` with no stand-in
    /// declared for it, or one bound to other bytes.
    StandIn {
        /// The package.
        package: String,
        /// Its `lakefile.lean`.
        path: PathBuf,
        /// The SHA-256 of that file, to declare.
        digest: String,
        /// The digest the declared stand-in is bound to.
        declared: Option<String>,
    },
    /// A pinned package's checkout is not at the manifest's commit, or this
    /// reader cannot tell.
    Revision {
        /// The package.
        package: String,
        /// The manifest's commit.
        rev: String,
        /// What the checkout holds instead.
        head: Head,
    },
    /// The toolchain lacks a directory or file of the source layout this
    /// reader supports.
    Toolchain(PathBuf),
    /// Lake's directory holds package overrides, which replace the
    /// manifest's checkouts.
    Overrides(PathBuf),
    /// A package `require` reaches from the root that the manifest does not
    /// pin.
    Unpinned(String),
    /// A package the manifest pins that no `require` reaches from the root.
    Unrequired(String),
    /// One source directory of a tree lies within another, so a file there
    /// would have two module names.
    Nested(PathBuf, PathBuf),
    /// A symbolic link where the module documentation refuses one: an entry
    /// where Lake reads, a library source directory, a pinned package's
    /// root, an entry an import could name in a package or toolchain root,
    /// or a link [`Files`] met on its way.
    Symlink(PathBuf),
    /// A `.lean` entry, or a file read, that is neither a regular file nor
    /// a directory.
    NotRegular(PathBuf),
    /// An entry changed while an implementation of [`Files`] read it.
    Changed(PathBuf),
    /// A file exceeds its bound, a directory holds more than [`MAX_LISTED`]
    /// entries, the manifest pins more than [`MAX_PINNED`] packages, the load
    /// reads more than [`MAX_FILES`] files or holds more than [`MAX_INDEXED`]
    /// entries or [`MAX_INDEX_BYTES`], or the files together, each counted
    /// once per module it is, exceed [`MAX_TOTAL`].
    TooLarge(PathBuf),
    /// An entry the loader looked up under this name is stored under
    /// another spelling of it under case folding: a case-insensitive file
    /// system opens it as that name, a sensitive one does not.
    Alias(PathBuf, String),
    /// A directory deeper than [`MAX_DEPTH`].
    TooDeep(PathBuf),
    /// A file or an entry's name is not UTF-8.
    NotUtf8(PathBuf),
    /// A module's header was refused.
    Header(PathBuf, HeaderError),
    /// A library source directory is missing, or not reached under the
    /// spelling the lakefile gives.
    MissingSource(RelDir),
    /// A library's globs build this file under a name this reader cannot
    /// spell: one Lake would escape.
    Unspellable(PathBuf),
    /// A library's globs build this file under this name, which a glob stem
    /// gives it only under case folding: on a case-insensitive file system
    /// Lake builds a module this reader names otherwise.
    Folded(PathBuf, ModuleName),
    /// Libraries claim this name in each of these files.
    Ambiguous(ModuleName, Vec<PathBuf>),
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let path = |path: &Path| quote::path(path);
        let spelled = |text: &str| quote::quote(text, quote::SPELLING);
        match self {
            Self::Io(at, error) if at.as_os_str().is_empty() => write!(f, "{error}"),
            Self::Io(at, error) => write!(f, "{}: {error}", path(at)),
            Self::Lake(file, error) => write!(f, "{}: {error}", path(file)),
            Self::LeanConfig(at) => write!(
                f,
                "{}: a Lean configuration, which Lake loads before lakefile.toml and this reader \
                 never evaluates",
                path(at)
            ),
            Self::StandIn {
                package,
                path: at,
                digest,
                declared: None,
            } => write!(
                f,
                "package {package} is configured by {}, which is never evaluated: declare a \
                 stand-in for it with sha256 = \"{digest}\"",
                path(at)
            ),
            Self::StandIn {
                package,
                path: at,
                digest,
                declared: Some(declared),
            } => write!(
                f,
                "package {package}: the stand-in declared for {} is bound to sha256 {declared}, \
                 the file's is {digest}",
                path(at)
            ),
            Self::Revision { package, rev, head } => write!(
                f,
                "package {package} is pinned to {rev}, but its checkout {head}"
            ),
            Self::Overrides(at) => write!(
                f,
                "{}: package overrides, which replace the manifest's checkouts, are not read",
                path(at)
            ),
            Self::Unpinned(package) => {
                write!(f, "package {} is required, unpinned", spelled(package))
            }
            Self::Unrequired(package) => {
                write!(f, "package {} is pinned, unrequired", spelled(package))
            }
            Self::Nested(outer, inner) => write!(
                f,
                "source directory {} lies within {}, so a file there would have two names",
                path(inner),
                path(outer)
            ),
            Self::Toolchain(at) => write!(
                f,
                "not the toolchain source layout this reader supports: {} is missing",
                path(at)
            ),
            Self::Symlink(at) => write!(f, "symbolic link in the Lean tree: {}", path(at)),
            Self::NotRegular(at) => write!(f, "not a regular file: {}", path(at)),
            Self::Changed(at) => write!(f, "replaced while it was read: {}", path(at)),
            Self::TooLarge(at) => write!(f, "over the size bound: {}", path(at)),
            Self::Alias(at, name) => write!(
                f,
                "{} is spelled otherwise than {}, which a case-insensitive file system opens it as",
                path(at),
                quote::quote(name, quote::DETAIL)
            ),
            Self::TooDeep(at) => write!(f, "deeper than {MAX_DEPTH} directories: {}", path(at)),
            Self::NotUtf8(at) => write!(f, "not UTF-8: {}", path(at)),
            Self::Header(at, error) => write!(f, "{}: {error}", path(at)),
            Self::MissingSource(dir) => write!(
                f,
                "missing library source directory: {}",
                quote::quote(dir.as_str(), quote::DETAIL)
            ),
            Self::Unspellable(at) => write!(
                f,
                "Lake builds {} under a module name this reader cannot spell",
                path(at)
            ),
            Self::Folded(at, module) => write!(
                f,
                "on a case-insensitive file system Lake builds {} as {}",
                path(at),
                module.quoted()
            ),
            Self::Ambiguous(module, paths) => {
                write!(f, "libraries claim {} in", module.quoted())?;
                for (index, at) in paths.iter().enumerate() {
                    let separator = if index == 0 { " " } else { " and " };
                    write!(f, "{separator}{}", path(at))?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for LoadError {}

/// What a directory entry is, as found, a link itself examined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A directory.
    Directory,
    /// A regular file.
    File,
    /// A symbolic link, valid or dangling.
    Link,
    /// Anything else: a FIFO, a socket, a device.
    Special,
}

/// The files of one workspace, below a root the implementation holds: the
/// only way [`Workspace::load`] reads.
///
/// A path is empty for the root, or names joined by `/`. An implementation
/// must:
///
/// - refuse a path one of whose names is not one plain name (empty, `.`,
///   `..`, or holding a separator or a prefix), whatever the caller asks;
/// - reach each directory on the way to a path from the root without
///   following a link, refusing a link there as [`LoadError::Symlink`] and a
///   missing entry as [`LoadError::Io`] of kind [`io::ErrorKind::NotFound`];
/// - in [`Files::list`], return each entry of the directory once, under
///   exactly the name the directory stores, with its [`Kind`] as found, no
///   link followed and `.` and `..` left out, and refuse a directory of more
///   than `limit` entries as [`LoadError::TooLarge`];
/// - in [`Files::read`], open the file without following a link and without
///   waiting on a FIFO or a device, judge what was opened, refuse a link as
///   [`LoadError::Symlink`] and anything else but a regular file as
///   [`LoadError::NotRegular`], and refuse a file of more than `limit` bytes
///   as [`LoadError::TooLarge`].
///
/// The loader relies on nothing else: not on the order of a listing, and not
/// on two calls finding the same entry. It lists each directory at most once
/// per load and answers every lookup (configuration files, `.git`, source
/// directories, the walk, the index) from that one listing, so its graph
/// follows from one view of each directory. Each file is read by path, once;
/// a file no longer what its listing showed (missing, a link, a special
/// file, oversized) is detected by that read's refusal, and a changed but
/// regular file is read as it then is.
pub trait Files {
    /// The entries of the directory at `path`, by name, with their kinds.
    ///
    /// # Errors
    ///
    /// What the contract above refuses, and a directory that cannot be read.
    fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError>;

    /// The bytes of the regular file at `path`.
    ///
    /// # Errors
    ///
    /// What the contract above refuses, and a file that cannot be read.
    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError>;
}

/// Who provides a module.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    /// A file of this workspace.
    Workspace,
    /// A pinned Lake package, by name.
    Package(String),
    /// The Lean toolchain's sources.
    Core,
}

/// A parsed source file.
#[derive(Clone, Debug)]
pub struct Source {
    /// Path relative to the workspace root, `/`-separated.
    pub path: String,
    /// The header, or why it was refused.
    pub header: Result<Header, HeaderError>,
    /// Aeneas provenance, when the file is generated, shared with the graph.
    pub provenance: Option<Rc<Emission>>,
}

/// How one import resolved: see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Resolution {
    /// Exactly one root provides it, under its exact spelling.
    Resolved(Origin),
    /// Each file that could provide it, as shown: several, or one that
    /// matches only under case folding.
    Ambiguous(Vec<String>),
    /// No root claims it and holds its file.
    Unknown,
}

/// One pinned package, as the loader found it.
#[derive(Clone, Debug)]
pub struct Pinned {
    /// Its name.
    pub name: String,
    /// Its root, below the packages directory.
    pub root: RelDir,
    /// Its libraries, from its `lakefile.toml` or its stand-in.
    pub lakefile: Lakefile,
}

/// A pinned package's module an import resolved to.
#[derive(Clone, Debug)]
pub struct Provided {
    /// The package.
    pub package: String,
    /// The module's file, below the workspace's root.
    pub source: Source,
}

/// Which tree a source root lies in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Base {
    Workspace,
    Packages,
    Toolchain,
}

/// Whose libraries claim names in a source root.
#[derive(Clone, Debug)]
enum Claimer {
    /// The libraries on this source directory of the workspace's lakefile
    /// (`None`) or of the pinned package at this index.
    Lake(Option<usize>, RelDir),
    /// The toolchain's: the names under these roots.
    Toolchain(&'static [&'static str]),
}

/// A source root: see the module documentation.
#[derive(Clone, Debug)]
struct Root {
    owner: Origin,
    base: Base,
    /// The directory, below its base; empty for the base itself.
    dir: String,
    claimer: Claimer,
}

/// The `.lean` files of one tree an import can name below some source root
/// of it, by path below the tree's root under [`fold`]: every exact path
/// that folds to it. Each file is held once, however many roots enclose
/// it, so an index holds at most the files its tree's snapshot lists.
#[derive(Clone, Debug, Default)]
struct Index(BTreeMap<String, Vec<String>>);

impl Index {
    /// Holds the file at `path`, charged once; a file held already is not
    /// held again.
    fn insert(&mut self, path: String, budget: &mut Budget) -> Result<(), LoadError> {
        let held = self.0.entry(fold(&path)).or_default();
        if !held.contains(&path) {
            budget.hold(1, 2 * path.len(), &path)?;
            held.push(path);
        }
        Ok(())
    }

    /// The files whose path folds to `key`'s folding.
    fn get(&self, key: &str) -> &[String] {
        self.0.get(&fold(key)).map_or(&[], Vec::as_slice)
    }
}

/// The stem of `name` when it is a `.lean` file's under case folding, and
/// whether the extension is spelled exactly.
fn lean_stem(name: &str) -> Option<(&str, bool)> {
    let (stem, extension) = name.split_at_checked(name.len().checked_sub(".lean".len())?)?;
    extension
        .eq_ignore_ascii_case(".lean")
        .then_some((stem, extension == ".lean"))
}

/// Whether an import can spell `name` as one component.
fn spellable(name: &str) -> bool {
    ModuleName::from_components(&[name]).is_ok()
}

/// Whether an import can name the file at `relative`, a path below a root:
/// a `.lean` file, under case folding, whose directories and stem make a
/// module name.
fn importable(relative: &str) -> bool {
    let mut parts: Vec<&str> = relative.split('/').collect();
    let Some(last) = parts.last_mut() else {
        return false;
    };
    let Some((stem, _)) = lean_stem(last) else {
        return false;
    };
    *last = stem;
    ModuleName::from_components(&parts).is_ok()
}

/// The path of a directory the lakefile or manifest names: empty for `.`.
fn rel(dir: &RelDir) -> &str {
    if dir.as_str() == "." {
        ""
    } else {
        dir.as_str()
    }
}

/// `dir/name`: `name` below the root, `dir` itself for an empty name.
pub(super) fn join(dir: &str, name: &str) -> String {
    match (dir, name) {
        ("", _) => name.to_owned(),
        (_, "") => dir.to_owned(),
        _ => format!("{dir}/{name}"),
    }
}

/// The kind of the entry the listing of `dir` holds under `name`, compared
/// under [`fold`]: `None` when no entry folds to it. An entry that folds to
/// it under another spelling refuses the load as [`LoadError::Alias`].
pub(super) fn find(
    listing: &[(OsString, Kind)],
    dir: &str,
    name: &str,
) -> Result<Option<Kind>, LoadError> {
    let wanted = fold(name);
    let mut found = None;
    for (held, kind) in listing {
        let Some(held) = held.to_str() else {
            continue;
        };
        if held == name {
            found = Some(*kind);
        } else if fold(held) == wanted {
            return Err(LoadError::Alias(
                PathBuf::from(join(dir, held)),
                name.to_owned(),
            ));
        }
    }
    Ok(found)
}

/// The Lake file `name` at the root of the snapshot `listings`, found under
/// [`fold`], read whole as UTF-8 text.
fn config_text(
    listings: &mut Listings<'_, impl Files>,
    name: &str,
    budget: &mut Budget,
) -> Result<String, LoadError> {
    match listings.lookup(name, budget)? {
        Some(Kind::File) => {}
        Some(Kind::Link) => return Err(LoadError::Symlink(PathBuf::from(name))),
        Some(_) => return Err(LoadError::NotRegular(PathBuf::from(name))),
        None => {
            return Err(LoadError::Io(
                PathBuf::from(name),
                io::ErrorKind::NotFound.into(),
            ));
        }
    }
    let bytes = budget.read(listings.files, name, MAX_LAKE_FILE)?;
    String::from_utf8(bytes).map_err(|_| LoadError::NotUtf8(PathBuf::from(name)))
}

/// The path of `module`'s file below the directory `dir`.
fn module_path(dir: &str, module: &ModuleName) -> String {
    let mut path = module
        .components()
        .fold(dir.to_owned(), |at, component| join(&at, component));
    path.push_str(".lean");
    path
}

/// `error`, which an opener or a [`Files`] reported relative to `dir`, with
/// its path below `dir`.
pub(super) fn rerooted(error: LoadError, dir: &str) -> LoadError {
    let under = |path: PathBuf| {
        if path.as_os_str().is_empty() {
            PathBuf::from(dir)
        } else {
            Path::new(dir).join(path)
        }
    };
    match error {
        LoadError::Io(path, error) => LoadError::Io(under(path), error),
        LoadError::Lake(path, error) => LoadError::Lake(under(path), error),
        LoadError::LeanConfig(path) => LoadError::LeanConfig(under(path)),
        LoadError::StandIn {
            package,
            path,
            digest,
            declared,
        } => LoadError::StandIn {
            package,
            path: under(path),
            digest,
            declared,
        },
        LoadError::Toolchain(path) => LoadError::Toolchain(under(path)),
        LoadError::Overrides(path) => LoadError::Overrides(under(path)),
        LoadError::Nested(outer, inner) => LoadError::Nested(under(outer), under(inner)),
        LoadError::Symlink(path) => LoadError::Symlink(under(path)),
        LoadError::NotRegular(path) => LoadError::NotRegular(under(path)),
        LoadError::Changed(path) => LoadError::Changed(under(path)),
        LoadError::TooLarge(path) => LoadError::TooLarge(under(path)),
        LoadError::Alias(path, name) => LoadError::Alias(under(path), name),
        LoadError::TooDeep(path) => LoadError::TooDeep(under(path)),
        LoadError::NotUtf8(path) => LoadError::NotUtf8(under(path)),
        LoadError::Header(path, error) => LoadError::Header(under(path), error),
        LoadError::Unspellable(path) => LoadError::Unspellable(under(path)),
        LoadError::Folded(path, module) => LoadError::Folded(under(path), module),
        LoadError::Ambiguous(module, paths) => {
            LoadError::Ambiguous(module, paths.into_iter().map(under).collect())
        }
        // Only the workspace's own lakefile names a source directory; the
        // rest name packages.
        error @ (LoadError::MissingSource(_)
        | LoadError::Revision { .. }
        | LoadError::Unpinned(_)
        | LoadError::Unrequired(_)) => error,
    }
}

/// What one load has spent of its bounds, across every root, and what the
/// graph built from it spends after it.
#[derive(Clone, Debug, Default)]
pub(super) struct Budget {
    files: usize,
    bytes: u64,
    held: usize,
    held_bytes: u64,
}

impl Budget {
    /// Reads the file at `at` whole, charging it against [`MAX_FILES`] and
    /// [`MAX_TOTAL`].
    pub(super) fn read(
        &mut self,
        files: &impl Files,
        at: &str,
        limit: u64,
    ) -> Result<Vec<u8>, LoadError> {
        self.files += 1;
        if self.files > MAX_FILES {
            return Err(LoadError::TooLarge(PathBuf::from(at)));
        }
        let bytes = files.read(at, limit)?;
        self.keep(bytes.len(), at)?;
        Ok(bytes)
    }

    /// Charges `bytes` of source more against [`MAX_TOTAL`]: a source kept
    /// once more, for a second module name.
    fn keep(&mut self, bytes: usize, at: &str) -> Result<(), LoadError> {
        self.bytes = self
            .bytes
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if self.bytes > MAX_TOTAL {
            return Err(LoadError::TooLarge(PathBuf::from(at)));
        }
        Ok(())
    }

    /// The entries and bytes held so far.
    #[cfg(test)]
    pub(super) const fn held(&self) -> (usize, u64) {
        (self.held, self.held_bytes)
    }

    /// The one charge for every insertion into a snapshot, an index, a
    /// resolution or a graph table: `entries` more of `bytes`, against
    /// [`MAX_INDEXED`] and [`MAX_INDEX_BYTES`]; `at` names the insertion.
    pub(super) fn hold(&mut self, entries: usize, bytes: usize, at: &str) -> Result<(), LoadError> {
        self.held = self.held.saturating_add(entries);
        self.held_bytes = self
            .held_bytes
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if self.held > MAX_INDEXED || self.held_bytes > MAX_INDEX_BYTES {
            return Err(LoadError::TooLarge(PathBuf::from(at)));
        }
        Ok(())
    }
}

/// The snapshot of one root: each directory listed at most once, charged
/// to the budget, `None` for one that is missing. Every lookup the loader
/// makes below that root is answered from it.
struct Listings<'f, F> {
    files: &'f F,
    held: BTreeMap<String, Option<Vec<(OsString, Kind)>>>,
}

impl<'f, F: Files> Listings<'f, F> {
    const fn new(files: &'f F) -> Self {
        Self {
            files,
            held: BTreeMap::new(),
        }
    }

    fn list(
        &mut self,
        dir: &str,
        budget: &mut Budget,
    ) -> Result<Option<&[(OsString, Kind)]>, LoadError> {
        if !self.held.contains_key(dir) {
            let listing = match self.files.list(dir, MAX_LISTED) {
                Ok(listing) => {
                    let bytes: usize = listing.iter().map(|(name, _)| name.len()).sum();
                    budget.hold(1 + listing.len(), dir.len() + bytes, dir)?;
                    Some(listing)
                }
                Err(LoadError::Io(_, error)) if error.kind() == io::ErrorKind::NotFound => None,
                Err(error) => return Err(error),
            };
            let _ = self.held.insert(dir.to_owned(), listing);
        }
        Ok(self.held[dir].as_deref())
    }

    /// The kind of the entry at `path`, each name on the way found by
    /// [`find`] in its parent's listing: [`Kind::Link`] for a link met on
    /// the way or at `path`, the entry's own kind at `path`, `None` when a
    /// name is missing or a directory on the way is not one.
    fn lookup(&mut self, path: &str, budget: &mut Budget) -> Result<Option<Kind>, LoadError> {
        let mut at = String::new();
        let mut names = path.split('/').filter(|_| !path.is_empty()).peekable();
        while let Some(name) = names.next() {
            let Some(listing) = self.list(&at, budget)? else {
                return Ok(None);
            };
            let found = find(listing, &at, name)?;
            if names.peek().is_none() {
                return Ok(found);
            }
            match found {
                Some(Kind::Directory) => at = join(&at, name),
                Some(Kind::Link) => return Ok(Some(Kind::Link)),
                _ => return Ok(None),
            }
        }
        Ok(Some(Kind::Directory))
    }
}

/// Whether `name` is a `.lean` file under exactly that spelling, as Lake's
/// glob walk takes it. One whose extension matches only under case folding
/// is never built, but an import may open it: it is indexed, and matches
/// only ambiguously.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "the exact spelling is Lean's"
)]
fn lean_file(name: &str) -> bool {
    name.ends_with(".lean")
}

/// The components of the workspace-relative `relative` below `src`, if it
/// lies below it.
fn below<'r>(relative: &'r str, src: &RelDir) -> Option<Vec<&'r str>> {
    let inner = if src.as_str() == "." {
        relative
    } else {
        relative.strip_prefix(src.as_str())?.strip_prefix('/')?
    };
    Some(inner.split('/').collect())
}

/// The components of the name Lake gives the `.lean` file at `relative`
/// below `src`: its path components, the last without its extension.
fn file_name_below<'r>(relative: &'r str, src: &RelDir) -> Option<Vec<&'r str>> {
    let mut components = below(relative, src)?;
    let last = components.last_mut()?;
    *last = last.strip_suffix(".lean")?;
    Some(components)
}

/// The walk over a workspace for its `.lean` files.
struct Walk<'a> {
    lakefile: &'a Lakefile,
    sources: Vec<&'a RelDir>,
    /// Lake's directory, never walked.
    skip: &'a str,
    found: Vec<String>,
    /// `.lean` files whose extension is spelled otherwise, which an import
    /// opens on a case-insensitive file system but no glob builds.
    odd: Vec<String>,
}

impl Walk<'_> {
    /// Whether a library's glob walk enters the directory `relative`, under
    /// its spelling or another a file system folds to it.
    fn walked(&self, relative: &str) -> bool {
        self.sources.iter().any(|src| {
            below(relative, src)
                .is_some_and(|components| self.lakefile.walks_folded(src, &components))
        })
    }

    /// Whether a library's globs build the `.lean` file `relative`, under
    /// its spelling or another a file system folds to it.
    fn built(&self, relative: &str) -> bool {
        self.sources.iter().any(|src| {
            file_name_below(relative, src)
                .is_some_and(|components| self.lakefile.builds_folded(src, &components))
        })
    }

    /// Whether `relative` is a library source directory or lies on the way
    /// to one, under [`fold`]: Lake reaches it whatever its name.
    fn toward_source(&self, relative: &str) -> bool {
        let relative = fold(relative);
        self.sources.iter().any(|src| {
            fold(src.as_str())
                .strip_prefix(&relative)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        })
    }

    /// Whether a library claims a module whose file lies below the directory
    /// `relative`, under [`fold`]: one of its roots or glob stems is named by
    /// the path below its source directory, or lies under it.
    fn claims_below(&self, relative: &str) -> bool {
        let relative = fold(relative);
        self.lakefile.libraries().iter().any(|lib| {
            let src = fold(lib.src_dir.as_str());
            let prefix: Option<Vec<&str>> = if src == "." {
                Some(relative.split('/').collect())
            } else {
                relative
                    .strip_prefix(&src)
                    .and_then(|rest| rest.strip_prefix('/'))
                    .map(|rest| rest.split('/').collect())
            };
            prefix.is_some_and(|prefix| {
                lib.roots
                    .iter()
                    .chain(lib.globs.iter().map(Glob::stem))
                    .any(|stem| {
                        let stem: Vec<String> = stem.components().map(fold).collect();
                        stem.len() >= prefix.len()
                            && stem
                                .iter()
                                .zip(&prefix)
                                .all(|(held, wanted)| held == wanted)
                    })
            })
        })
    }

    /// Whether skipping the directory `relative` could hide a file Lake
    /// builds: it is the root, a source directory or on the way to one, a
    /// glob walk enters it, or a library names a module below it.
    fn may_hide(&self, relative: &str) -> bool {
        relative.is_empty()
            || self.toward_source(relative)
            || self.walked(relative)
            || self.claims_below(relative)
    }

    /// Whether Lake reads at `relative`: below a library source directory,
    /// at one, or on the way to one.
    fn read_by_lake(&self, relative: &str) -> bool {
        self.toward_source(relative)
            || self
                .sources
                .iter()
                .any(|src| below(relative, src).is_some())
    }

    /// Collects the `.lean` files below the root from its snapshot, one
    /// directory at a time from a stack, so that no depth of nesting grows
    /// the call stack.
    fn walk(
        &mut self,
        listings: &mut Listings<'_, impl Files>,
        budget: &mut Budget,
    ) -> Result<(), LoadError> {
        let mut pending = vec![(String::new(), 0_usize)];
        while let Some((relative, depth)) = pending.pop() {
            if depth > MAX_DEPTH {
                return Err(LoadError::TooDeep(PathBuf::from(relative)));
            }
            // A directory its parent listed that is gone by now changed
            // under the loader.
            let mut entries = listings
                .list(&relative, budget)?
                .ok_or_else(|| LoadError::Changed(PathBuf::from(&relative)))?
                .to_vec();
            // Reverse name order onto the stack: directories come off it in
            // name order.
            entries.sort_by(|left, right| right.0.cmp(&left.0));
            for (name, kind) in entries {
                let hidden = name.as_encoded_bytes().first() == Some(&b'.');
                let Some(name) = name.to_str() else {
                    // A name no import or glob can spell matters only where
                    // Lake walks; elsewhere a hidden one is skipped like the
                    // rest.
                    if hidden && !self.walked(&relative) {
                        continue;
                    }
                    return Err(LoadError::NotUtf8(Path::new(&relative).join(&name)));
                };
                let rel = join(&relative, name);
                // Hidden entries are visited only where Lake would build from
                // them: a glob walk enters the directory, or builds the file,
                // or the directory is a library's source directory or on the
                // way.
                if hidden
                    && !(self.walked(&rel)
                        || self.toward_source(&rel)
                        || (lean_file(name) && self.built(&rel)))
                {
                    continue;
                }
                // Where Lake reads, an entry it would follow or block on is
                // refused; elsewhere it is skipped, never listed or read.
                match kind {
                    Kind::Link if self.read_by_lake(&rel) => {
                        return Err(LoadError::Symlink(PathBuf::from(rel)));
                    }
                    Kind::Directory if rel != self.skip => pending.push((rel, depth + 1)),
                    Kind::Special if lean_file(name) && self.read_by_lake(&rel) => {
                        return Err(LoadError::NotRegular(PathBuf::from(rel)));
                    }
                    Kind::File if lean_stem(name).is_some() => {
                        if self.found.len() + self.odd.len() >= MAX_FILES {
                            return Err(LoadError::TooLarge(PathBuf::from(relative)));
                        }
                        budget.hold(1, rel.len(), &rel)?;
                        if lean_file(name) {
                            self.found.push(rel);
                        } else {
                            self.odd.push(rel);
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

/// The source at `relative` below `files`, read once within the budget;
/// `shown` is its path below the workspace's root.
fn read_source(
    files: &impl Files,
    relative: &str,
    shown: String,
    budget: &mut Budget,
) -> Result<(Source, String), LoadError> {
    let bytes = budget.read(files, relative, MAX_SOURCE)?;
    // Relative to its reader, as every error a reader's caller reroots.
    let text = String::from_utf8(bytes).map_err(|_| LoadError::NotUtf8(PathBuf::from(relative)))?;
    let source = Source {
        path: shown,
        header: Header::parse(&text),
        provenance: aeneas::provenance(&text).map(Rc::new),
    };
    Ok((source, text))
}

/// The configuration file Lake loads for `package`, below the packages
/// directory: the manifest's `configFile`, else `lakefile.lean` when its
/// root holds one, else `lakefile.toml`. `None` when there is none, which
/// Lake refuses.
fn config_file(
    listings: &mut Listings<'_, impl Files>,
    package: &super::lake::Package,
    root: &str,
    budget: &mut Budget,
) -> Result<Option<String>, LoadError> {
    let base = package
        .config_file
        .as_ref()
        .map_or("lakefile", RelDir::as_str);
    let named = join(root, base);
    if Path::new(base).extension().is_some() {
        return Ok(listings.lookup(&named, budget)?.map(|_| named));
    }
    for extension in ["lean", "toml"] {
        let candidate = format!("{named}.{extension}");
        if listings.lookup(&candidate, budget)?.is_some() {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

/// The hex digits of `bytes`' SHA-256.
fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .fold(String::with_capacity(64), |mut hex, byte| {
            let _ = write!(hex, "{byte:02x}");
            hex
        })
}

/// A pinned package's libraries, read from its configuration `path` within
/// the budget: a `lakefile.toml` itself, a `lakefile.lean` through the
/// stand-in bound to its bytes, and whether a stand-in was used. Errors are
/// relative to `files`.
fn configuration(
    files: &impl Files,
    package: &Package,
    path: &str,
    stand_ins: &BTreeMap<String, StandIn>,
    budget: &mut Budget,
) -> Result<(Lakefile, bool), LoadError> {
    let extension = Path::new(path).extension().and_then(|ext| ext.to_str());
    if !matches!(extension, Some("lean" | "toml")) {
        return Err(LoadError::Io(
            PathBuf::from(path),
            io::Error::new(io::ErrorKind::InvalidInput, "not a Lake configuration file"),
        ));
    }
    let bytes = budget.read(files, path, MAX_LAKE_FILE)?;
    if extension == Some("lean") {
        let digest = sha256(&bytes);
        let refused = |declared| LoadError::StandIn {
            package: package.name.clone(),
            path: PathBuf::from(path),
            digest: digest.clone(),
            declared,
        };
        return match stand_ins.get(&package.name) {
            None => Err(refused(None)),
            Some(stand_in) if stand_in.sha256() != digest => {
                Err(refused(Some(stand_in.sha256().to_owned())))
            }
            Some(stand_in) => Ok((stand_in.lakefile().clone(), true)),
        };
    }
    let text = String::from_utf8(bytes).map_err(|_| LoadError::NotUtf8(PathBuf::from(path)))?;
    Lakefile::dependency(&text)
        .map(|lakefile| (lakefile, false))
        .map_err(|error| LoadError::Lake(PathBuf::from(path), error))
}

/// Refuses `package` unless its checkout's `.git` is a directory whose
/// `HEAD` is detached at the manifest's commit; one file is read, and no
/// pointer or link is followed.
fn check_head(
    listings: &mut Listings<'_, impl Files>,
    files: &impl Files,
    package: &Package,
    budget: &mut Budget,
) -> Result<(), LoadError> {
    let git = join(&join(PACKAGES, package.checkout().as_str()), ".git");
    let at = join(&git, "HEAD");
    let kind = listings.lookup(&git, budget)?;
    let repository = kind == Some(Kind::Directory)
        && listings.lookup(&join(&git, "objects"), budget)? == Some(Kind::Directory)
        && listings.lookup(&join(&git, "refs"), budget)? == Some(Kind::Directory);
    let head = match kind {
        Some(Kind::Directory) if listings.lookup(&at, budget)?.is_none() => Head::Missing,
        Some(Kind::Directory) if !repository => Head::Unrepository,
        Some(Kind::Directory) => match budget.read(files, &at, MAX_HEAD) {
            Ok(bytes) => {
                let text = String::from_utf8_lossy(&bytes);
                let text = text.strip_suffix('\n').unwrap_or(&text);
                if text.starts_with("ref:") {
                    Head::Symbolic
                } else if text.len() == 40 && text.bytes().all(|b| b.is_ascii_hexdigit()) {
                    let commit = text.to_ascii_lowercase();
                    if commit == package.rev {
                        return Ok(());
                    }
                    Head::Commit(commit)
                } else {
                    Head::Malformed
                }
            }
            Err(LoadError::Io(_, error)) if error.kind() == io::ErrorKind::NotFound => {
                Head::Missing
            }
            Err(LoadError::Symlink(_) | LoadError::NotRegular(_)) => Head::Pointer,
            Err(error) => return Err(error),
        },
        Some(_) => Head::Pointer,
        None => Head::Missing,
    };
    Err(LoadError::Revision {
        package: package.name.clone(),
        rev: package.rev.clone(),
        head,
    })
}

/// One pinned package below Lake's directory, from its snapshot `held`, as
/// Lake would load it: its checkout at the manifest's commit, its root a
/// directory holding its configuration file, and its libraries read from
/// that file or its stand-in; and whether a stand-in was used. Errors are
/// relative to Lake's directory.
fn pin_one(
    held: &mut Listings<'_, impl Files>,
    package: &Package,
    stand_ins: &BTreeMap<String, StandIn>,
    budget: &mut Budget,
) -> Result<(Pinned, bool), LoadError> {
    let opened = held.files;
    let root = package.root();
    let at = join(PACKAGES, rel(&root));
    match held.lookup(&at, budget)? {
        Some(Kind::Directory) => {}
        Some(Kind::Link) => return Err(LoadError::Symlink(PathBuf::from(at))),
        found => {
            let error = if found.is_some() {
                io::Error::new(io::ErrorKind::NotADirectory, "not a directory")
            } else {
                io::ErrorKind::NotFound.into()
            };
            return Err(LoadError::Io(PathBuf::from(at), error));
        }
    }
    check_head(held, opened, package, budget)?;
    let Some(path) = config_file(held, package, &at, budget)? else {
        return Err(LoadError::Io(
            PathBuf::from(at),
            io::Error::new(io::ErrorKind::NotFound, "no Lake configuration file"),
        ));
    };
    let (lakefile, stood) = configuration(opened, package, &path, stand_ins, budget)?;
    let pinned = Pinned {
        name: package.name.clone(),
        root,
        lakefile,
    };
    Ok((pinned, stood))
}

/// The packages Lake loads, in manifest order: those `require` reaches from
/// the root lakefile, each pinned by the manifest and loaded by [`pin_one`]
/// from the snapshot of Lake's directory, `held`; and those read through
/// stand-ins. A required package the manifest does not pin, or one it pins
/// that nothing requires, refuses the load.
fn pin<F: Files>(
    held: Option<&mut Listings<'_, F>>,
    root: &Lakefile,
    manifest: &Manifest,
    stand_ins: &BTreeMap<String, StandIn>,
    budget: &mut Budget,
) -> Result<(Vec<Pinned>, BTreeSet<String>), LoadError> {
    let entries: BTreeMap<&str, &Package> = manifest
        .packages
        .iter()
        .map(|package| (package.name.as_str(), package))
        .collect();
    // Lake takes a require of the root's name as the root itself, never its
    // pinned namesake.
    if entries.contains_key(root.name()) {
        return Err(LoadError::Lake(
            PathBuf::from("lake-manifest.json"),
            LakeError::Duplicate(quote::quote(root.name(), quote::SPELLING)),
        ));
    }
    let mut loaded: BTreeMap<String, Pinned> = BTreeMap::new();
    let mut stood_in = BTreeSet::new();
    let mut pending: Vec<String> = root.requires().to_vec();
    let mut held = held;
    while let Some(name) = pending.pop() {
        if loaded.contains_key(&name) {
            continue;
        }
        let Some(package) = entries.get(name.as_str()) else {
            return Err(LoadError::Unpinned(name));
        };
        let Some(held) = held.as_deref_mut() else {
            return Err(LoadError::Io(
                PathBuf::from(PACKAGES_DIR),
                io::ErrorKind::NotFound.into(),
            ));
        };
        let (pinned, stood) =
            pin_one(held, package, stand_ins, budget).map_err(|error| rerooted(error, LAKE_DIR))?;
        if stood {
            let _ = stood_in.insert(name.clone());
        }
        pending.extend(pinned.lakefile.requires().iter().cloned());
        let _ = loaded.insert(name, pinned);
    }
    let mut pinned = Vec::with_capacity(loaded.len());
    for package in &manifest.packages {
        let Some(found) = loaded.remove(&package.name) else {
            return Err(LoadError::Unrequired(package.name.clone()));
        };
        pinned.push(found);
    }
    Ok((pinned, stood_in))
}

/// Refuses package overrides in the snapshot `held` of Lake's directory:
/// Lake replaces the manifest's checkouts with them (`materializeDeps`,
/// `Load/Resolve.lean:569`).
fn refuse_overrides(
    held: &mut Listings<'_, impl Files>,
    budget: &mut Budget,
) -> Result<(), LoadError> {
    match held
        .lookup(OVERRIDES, budget)
        .map_err(|error| rerooted(error, LAKE_DIR))?
    {
        Some(_) => Err(LoadError::Overrides(PathBuf::from(join(
            LAKE_DIR, OVERRIDES,
        )))),
        None => Ok(()),
    }
}

/// The first pair of `dirs`, paths below one root, where one lies within
/// the other.
fn nested<'d>(dirs: impl IntoIterator<Item = &'d str>) -> Option<(String, String)> {
    let dirs: BTreeSet<&str> = dirs.into_iter().collect();
    dirs.iter().find_map(|outer| {
        dirs.iter()
            .find(|inner| {
                inner != &outer
                    && (outer.is_empty()
                        || inner
                            .strip_prefix(*outer)
                            .is_some_and(|rest| rest.starts_with('/')))
            })
            .map(|inner| ((*outer).to_owned(), (*inner).to_owned()))
    })
}

/// Holds in `index` the `.lean` files below `dir` whose paths below it an
/// import can spell, from the snapshot `listings`, walking only directories
/// whose names an import can spell; a missing `dir` holds none. A link or
/// special file whose name an import can spell is refused: Lake would
/// follow it, or block on it.
fn index_tree(
    listings: &mut Listings<'_, impl Files>,
    dir: &str,
    index: &mut Index,
    budget: &mut Budget,
) -> Result<(), LoadError> {
    let mut pending = vec![(String::new(), 0_usize)];
    while let Some((relative, depth)) = pending.pop() {
        let at = join(dir, &relative);
        if depth > MAX_DEPTH {
            return Err(LoadError::TooDeep(PathBuf::from(at)));
        }
        let Some(listing) = listings.list(&at, budget)? else {
            if relative.is_empty() {
                break;
            }
            return Err(LoadError::Changed(PathBuf::from(at)));
        };
        let entries = listing.to_vec();
        for (name, kind) in entries {
            let Some(name) = name.to_str() else {
                continue;
            };
            let below = join(&relative, name);
            let file = importable(&below);
            match kind {
                Kind::Directory if spellable(name) => pending.push((below, depth + 1)),
                Kind::File if file => index.insert(join(dir, &below), budget)?,
                Kind::Link if file || spellable(name) => {
                    return Err(LoadError::Symlink(PathBuf::from(join(dir, &below))));
                }
                Kind::Special if file || spellable(name) => {
                    return Err(LoadError::NotRegular(PathBuf::from(join(dir, &below))));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// `error`, which the toolchain's [`Files`] reported relative to it, with
/// its path below `<toolchain>`.
fn in_toolchain(error: LoadError) -> LoadError {
    rerooted(error, "<toolchain>")
}

/// The toolchain's source roots and their index, its layout checked first,
/// all from one snapshot of `toolchain`.
fn toolchain_roots(
    toolchain: &impl Files,
    budget: &mut Budget,
) -> Result<(Vec<Root>, Index), LoadError> {
    let mut listings = Listings::new(toolchain);
    for (path, kind) in [("Init.lean", Kind::File), ("lake", Kind::Directory)] {
        if listings.lookup(path, budget).map_err(in_toolchain)? != Some(kind) {
            return Err(LoadError::Toolchain(Path::new("<toolchain>").join(path)));
        }
    }
    let mut roots = Vec::new();
    let mut index = Index::default();
    for (dir, names) in TOOLCHAIN {
        index_tree(&mut listings, dir, &mut index, budget).map_err(in_toolchain)?;
        roots.push(Root {
            owner: Origin::Core,
            base: Base::Toolchain,
            dir: dir.to_owned(),
            claimer: Claimer::Toolchain(names),
        });
    }
    Ok((roots, index))
}

/// Modules by name, each with its source.
type Modules = BTreeMap<ModuleName, Source>;
/// Loose files by path, each with its source.
type Loose = BTreeMap<String, Source>;

/// The name a glob stem of a library on `src` gives the file whose name
/// below `src` has the components `components`, when the two agree only
/// under case folding and a glob of that library builds it.
fn folded_name(lakefile: &Lakefile, src: &RelDir, components: &[&str]) -> Option<ModuleName> {
    lakefile
        .libraries()
        .iter()
        .filter(|lib| lib.src_dir == *src)
        .flat_map(|lib| lib.roots.iter().chain(lib.globs.iter().map(Glob::stem)))
        .find_map(|stem| {
            let stem: Vec<&str> = stem.components().collect();
            let prefix = components.get(..stem.len())?;
            let agree = prefix
                .iter()
                .zip(&stem)
                .all(|(held, wanted)| fold(held) == fold(wanted));
            if !agree || prefix == stem.as_slice() {
                return None;
            }
            let renamed: Vec<&str> = stem
                .iter()
                .chain(&components[stem.len()..])
                .copied()
                .collect();
            lakefile
                .builds(src, &renamed)
                .then(|| ModuleName::from_components(&renamed).ok())
                .flatten()
        })
}

/// Reads each found file once, as the modules libraries claim it as or as
/// a loose file: what [`Workspace::load`] keeps of the walk. When
/// `retain_texts` is `Some`, each claimed workspace module's exact loaded UTF-8
/// text is moved into the map without re-reading or cloning.
fn read_sources(
    files: &impl Files,
    lakefile: &Lakefile,
    sources: &BTreeSet<&RelDir>,
    found: Vec<String>,
    budget: &mut Budget,
    mut retain_texts: Option<&mut BTreeMap<ModuleName, String>>,
) -> Result<(Modules, Loose), LoadError> {
    let mut modules: Modules = BTreeMap::new();
    let mut loose = BTreeMap::new();
    for relative in found {
        // Source directories do not nest, so a file has one name at most.
        let mut named = None;
        for src in sources {
            let Some(components) = file_name_below(&relative, src) else {
                continue;
            };
            match ModuleName::from_components(&components) {
                // Whatever an exact claim names it, a glob stem that agrees
                // only under case folding builds it under another name.
                Ok(module) => {
                    if let Some(other) = folded_name(lakefile, src, &components) {
                        return Err(LoadError::Folded(PathBuf::from(&relative), other));
                    }
                    if lakefile.claims(src, &components) {
                        named = Some(module);
                    }
                }
                Err(_) if lakefile.builds_folded(src, &components) => {
                    return Err(LoadError::Unspellable(PathBuf::from(&relative)));
                }
                Err(_) => {}
            }
        }
        let (source, text) = read_source(files, &relative, relative.clone(), budget)?;
        let Some(module) = named else {
            let _ = loose.insert(relative, source);
            continue;
        };
        if let Err(error) = &source.header {
            return Err(LoadError::Header(PathBuf::from(&relative), error.clone()));
        }
        if let Some(other) = modules.get(&module) {
            let paths = [other.path.as_str(), relative.as_str()].map(PathBuf::from);
            return Err(LoadError::Ambiguous(module, Vec::from(paths)));
        }
        if let Some(texts) = retain_texts.as_deref_mut() {
            let _ = texts.insert(module.clone(), text);
        }
        let _ = modules.insert(module, source);
    }
    Ok((modules, loose))
}

/// A loaded workspace. See the module documentation for its invariants.
#[derive(Debug)]
pub struct Workspace {
    lakefile: Lakefile,
    manifest: Manifest,
    pinned: Vec<Pinned>,
    roots: Vec<Root>,
    modules: BTreeMap<ModuleName, Source>,
    loose: BTreeMap<String, Source>,
    provided: BTreeMap<ModuleName, Provided>,
    resolutions: BTreeMap<ModuleName, Rc<Resolution>>,
    anchors: BTreeSet<ModuleName>,
    /// The workspace's, the packages' and the toolchain's index.
    indexes: [Index; 3],
    stood_in: BTreeSet<String>,
    budget: Budget,
}

impl Workspace {
    /// Loads the workspace `files` holds: its Lake files, every regular
    /// `.lean` file outside Lake's directory that the invariants above let
    /// it visit, the loaded packages' checkouts and libraries, the package
    /// and toolchain roots, the package modules imports reach, and every
    /// import's resolution.
    ///
    /// `packages` opens Lake's directory, given its path below the
    /// workspace's root, and is called once, only when the workspace lists
    /// it as a directory or a link. Its errors, and those of the [`Files`]
    /// it returns, name paths relative to Lake's directory. An opener must
    /// resolve the links on the way to it once, when it opens it; the
    /// directory it resolves to is trusted as the owner's configuration, and
    /// no link below it is followed. `toolchain` holds the toolchain's
    /// `src/lean`, and `stand_ins` each package's stand-in by name.
    ///
    /// # Errors
    ///
    /// When a Lake file is refused, a `lakefile.lean` stands at the root,
    /// Lake's directory holds package overrides, the manifest pins other
    /// packages than `require` reaches, the packages directory or a
    /// package's root cannot be opened as a directory or holds no
    /// configuration file, a checkout is not at its commit, source
    /// directories nest, a stand-in is missing or bound to other bytes, the
    /// toolchain is not of the supported layout, a library source directory
    /// is missing, an entry is a symbolic link, a special file or not UTF-8
    /// where the module documentation refuses one, a file or directory is
    /// unreadable, a file is oversized or not UTF-8, a directory too full, a
    /// tree too deep or too large, a module's header is refused, Lake would
    /// build a file this reader cannot name or names otherwise, libraries
    /// claim one name in two files, or `files` refuses what the loader asks.
    pub fn load<P: Files>(
        files: &impl Files,
        packages: impl FnOnce(&str) -> Result<P, LoadError>,
        toolchain: &impl Files,
        stand_ins: &BTreeMap<String, StandIn>,
    ) -> Result<Self, LoadError> {
        Self::load_inner(files, packages, toolchain, stand_ins, None)
    }

    /// Loads the workspace identically to [`Workspace::load`], also returning
    /// the exact UTF-8 source text read for each claimed workspace module so
    /// downstream static audits (such as `[trust]` policy evaluation) inspect
    /// the first-pass bytes without re-reading.
    ///
    /// Every file is still read once under [`MAX_SOURCE`] and [`MAX_TOTAL`];
    /// loose `.lean` files and package modules are not retained in the returned
    /// map.
    ///
    /// # Errors
    ///
    /// Returns the same [`LoadError`] variants as [`Workspace::load`].
    pub fn load_with_sources<P: Files>(
        files: &impl Files,
        packages: impl FnOnce(&str) -> Result<P, LoadError>,
        toolchain: &impl Files,
        stand_ins: &BTreeMap<String, StandIn>,
    ) -> Result<(Self, BTreeMap<ModuleName, String>), LoadError> {
        let mut texts = BTreeMap::new();
        let workspace = Self::load_inner(files, packages, toolchain, stand_ins, Some(&mut texts))?;
        Ok((workspace, texts))
    }

    fn load_inner<P: Files>(
        files: &impl Files,
        packages: impl FnOnce(&str) -> Result<P, LoadError>,
        toolchain: &impl Files,
        stand_ins: &BTreeMap<String, StandIn>,
        retain_texts: Option<&mut BTreeMap<ModuleName, String>>,
    ) -> Result<Self, LoadError> {
        let mut budget = Budget::default();
        // One snapshot of the workspace answers every lookup below; Lake
        // loads `lakefile.lean` before `lakefile.toml`.
        let mut listings = Listings::new(files);
        if listings.lookup("lakefile.lean", &mut budget)?.is_some() {
            return Err(LoadError::LeanConfig(PathBuf::from("lakefile.lean")));
        }
        let lakefile = Lakefile::parse(&config_text(&mut listings, "lakefile.toml", &mut budget)?)
            .map_err(|e| LoadError::Lake(PathBuf::from("lakefile.toml"), e))?;
        let manifest = Manifest::parse(&config_text(
            &mut listings,
            "lake-manifest.json",
            &mut budget,
        )?)
        .map_err(|e| LoadError::Lake(PathBuf::from("lake-manifest.json"), e))?;
        let sources: BTreeSet<&RelDir> = lakefile
            .libraries()
            .iter()
            .map(|lib| &lib.src_dir)
            .collect();
        for src in &sources {
            match listings.lookup(rel(src), &mut budget)? {
                Some(Kind::Directory) => {}
                Some(Kind::Link) => return Err(LoadError::Symlink(PathBuf::from(rel(src)))),
                _ => return Err(LoadError::MissingSource((*src).clone())),
            }
        }
        if let Some((outer, inner)) = nested(sources.iter().map(|src| rel(src))) {
            return Err(LoadError::Nested(
                PathBuf::from(outer),
                PathBuf::from(inner),
            ));
        }
        let mut walk = Walk {
            lakefile: &lakefile,
            sources: sources.iter().copied().collect(),
            skip: LAKE_DIR,
            found: Vec::new(),
            odd: Vec::new(),
        };
        if walk.may_hide(LAKE_DIR) {
            return Err(LoadError::Lake(
                PathBuf::from("lakefile.toml"),
                LakeError::Path(LAKE_DIR.to_owned()),
            ));
        }
        if manifest.packages.len() > MAX_PINNED {
            return Err(LoadError::TooLarge(PathBuf::from("lake-manifest.json")));
        }
        // Lake's directory is the second root, its links resolved once by
        // the opener; package overrides there are refused.
        let opened = match listings.lookup(LAKE_DIR, &mut budget)? {
            Some(Kind::Directory | Kind::Link) => {
                Some(packages(LAKE_DIR).map_err(|error| rerooted(error, LAKE_DIR))?)
            }
            _ => None,
        };
        let mut held = opened.as_ref().map(Listings::new);
        if let Some(held) = &mut held {
            refuse_overrides(held, &mut budget)?;
        }
        let (pinned, stood_in) = pin(held.as_mut(), &lakefile, &manifest, stand_ins, &mut budget)?;
        walk.walk(&mut listings, &mut budget)?;
        let (found, odd) = (walk.found, walk.odd);
        let mut roots: Vec<Root> = sources
            .iter()
            .map(|src| Root {
                owner: Origin::Workspace,
                base: Base::Workspace,
                dir: rel(src).to_owned(),
                claimer: Claimer::Lake(None, (*src).clone()),
            })
            .collect();
        let workspace_index = workspace_index(&sources, &found, &odd, &mut budget)?;
        let mut packages_index = Index::default();
        if let Some(held) = &mut held {
            roots.extend(
                package_roots(held, &pinned, &mut packages_index, &mut budget)
                    .map_err(|error| rerooted(error, LAKE_DIR))?,
            );
        }
        let (toolchain_roots, toolchain_index) = toolchain_roots(toolchain, &mut budget)?;
        roots.extend(toolchain_roots);
        let (modules, loose) =
            read_sources(files, &lakefile, &sources, found, &mut budget, retain_texts)?;
        let mut workspace = Self {
            lakefile,
            manifest,
            pinned,
            roots,
            modules,
            loose,
            provided: BTreeMap::new(),
            resolutions: BTreeMap::new(),
            anchors: BTreeSet::new(),
            indexes: [workspace_index, packages_index, toolchain_index],
            stood_in,
            budget: Budget::default(),
        };
        workspace.anchors = workspace.entry_points();
        workspace.resolve_imports(opened.as_ref(), &mut budget)?;
        workspace.budget = budget;
        Ok(workspace)
    }

    /// Each library's roots and the stems of its exact and `.*` globs that
    /// are modules of that library's source directory.
    fn entry_points(&self) -> BTreeSet<ModuleName> {
        let mut anchors = BTreeSet::new();
        for lib in self.lakefile.libraries() {
            let src = rel(&lib.src_dir);
            anchors.extend(
                lib.anchors()
                    .filter(|name| {
                        self.modules
                            .get(*name)
                            .is_some_and(|source| source.path == module_path(src, name))
                    })
                    .cloned(),
            );
        }
        anchors
    }

    /// Whether the libraries of `root` claim `module`, of `components`.
    fn claims(&self, root: &Root, module: &ModuleName, components: &[&str]) -> bool {
        match &root.claimer {
            Claimer::Lake(None, src) => self.lakefile.claims(src, components),
            Claimer::Lake(Some(index), src) => self
                .pinned
                .get(*index)
                .is_some_and(|package| package.lakefile.claims(src, components)),
            Claimer::Toolchain(names) => names.contains(&module.root()),
        }
    }

    /// The index of the tree `base`.
    const fn index(&self, base: Base) -> &Index {
        let [workspace, packages, toolchain] = &self.indexes;
        match base {
            Base::Workspace => workspace,
            Base::Packages => packages,
            Base::Toolchain => toolchain,
        }
    }

    /// Who provides `module`, as the module documentation lays out, and,
    /// for a package's module, its file below Lake's directory.
    ///
    /// Lake picks a module's library by declaration before it opens a file
    /// (`Workspace.findModules`, `Config/Workspace.lean:283`, through
    /// `LeanLib.findModule?`, `Config/Module.lean:41`, which is
    /// `isBuildableModule`, `Config/LeanLibConfig.lean:128`), so claims come
    /// first: no claimant falls through to another holder. With no local
    /// claimant, Lean takes the name from its search path, whose last entry is
    /// the toolchain's; a local claimant whose name the toolchain also holds
    /// wins only by search-path order, so that is ambiguous here.
    fn resolve(&self, module: &ModuleName) -> (Resolution, Option<String>) {
        let components: Vec<&str> = module.components().collect();
        let wanted = module_path("", module);
        let (local, toolchain): (Vec<&Root>, Vec<&Root>) = self
            .roots
            .iter()
            .filter(|root| self.claims(root, module, &components))
            .partition(|root| root.base != Base::Toolchain);
        let held = |root: &Root| -> Vec<(Base, String, bool)> {
            let path = join(&root.dir, &wanted);
            self.index(root.base)
                .get(&path)
                .iter()
                .map(|held| (root.base, held.clone(), *held == path))
                .collect()
        };
        let shown = |base: Base, path: &str| match base {
            Base::Workspace => path.to_owned(),
            Base::Packages => join(LAKE_DIR, path),
            Base::Toolchain => join("<toolchain>", path),
        };
        let in_toolchain: Vec<(Base, String, bool)> =
            toolchain.iter().flat_map(|root| held(root)).collect();
        match local.as_slice() {
            [] => match in_toolchain.as_slice() {
                [] => (Resolution::Unknown, None),
                [(_, _, true)] => (Resolution::Resolved(Origin::Core), None),
                files => (
                    Resolution::Ambiguous(
                        files
                            .iter()
                            .map(|(base, path, _)| shown(*base, path))
                            .collect(),
                    ),
                    None,
                ),
            },
            [root] => {
                let files = held(root);
                match (files.as_slice(), in_toolchain.is_empty()) {
                    // Lake builds the claimant's missing file and fails
                    // there; the toolchain is never consulted.
                    ([], _) => (Resolution::Unknown, None),
                    ([(base, path, true)], true) => (
                        Resolution::Resolved(root.owner.clone()),
                        (*base == Base::Packages).then(|| path.clone()),
                    ),
                    _ => {
                        let candidates = files
                            .iter()
                            .chain(&in_toolchain)
                            .map(|(base, path, _)| shown(*base, path))
                            .collect();
                        (Resolution::Ambiguous(candidates), None)
                    }
                }
            }
            claimants => {
                // Each claimant's file, or the one Lake would open for it.
                let mut candidates: BTreeSet<(Base, String)> = BTreeSet::new();
                for root in claimants {
                    let files = held(root);
                    if files.is_empty() {
                        let _ = candidates.insert((root.base, join(&root.dir, &wanted)));
                    }
                    candidates.extend(files.into_iter().map(|(base, path, _)| (base, path)));
                }
                candidates.extend(in_toolchain.into_iter().map(|(base, path, _)| (base, path)));
                (
                    Resolution::Ambiguous(
                        candidates
                            .iter()
                            .map(|(base, path)| shown(*base, path))
                            .collect(),
                    ),
                    None,
                )
            }
        }
    }

    /// Resolves every imported name, reading each package module an import
    /// reaches and resolving its imports in turn, within the budget.
    fn resolve_imports(
        &mut self,
        opened: Option<&impl Files>,
        budget: &mut Budget,
    ) -> Result<(), LoadError> {
        let mut pending: VecDeque<ModuleName> = self
            .modules
            .values()
            .chain(self.loose.values())
            .filter_map(|source| source.header.as_ref().ok())
            .flat_map(Header::imports)
            .cloned()
            .collect();
        while let Some(module) = pending.pop_front() {
            if self.resolutions.contains_key(&module) {
                continue;
            }
            let (resolution, file) = self.resolve(&module);
            let shown: usize = match &resolution {
                Resolution::Ambiguous(files) => files.iter().map(String::len).sum(),
                _ => 0,
            };
            let held = match &resolution {
                Resolution::Ambiguous(files) => files.len(),
                _ => 0,
            };
            budget.hold(1 + held, module.as_str().len() + shown, module.as_str())?;
            if let (Resolution::Resolved(Origin::Package(package)), Some(path), Some(files)) =
                (&resolution, file, opened)
            {
                let shown = join(LAKE_DIR, &path);
                let (source, _) = read_source(files, &path, shown, budget)
                    .map_err(|error| rerooted(error, LAKE_DIR))?;
                if let Ok(header) = &source.header {
                    pending.extend(header.imports().iter().cloned());
                }
                budget.hold(1, module.as_str().len(), module.as_str())?;
                let _ = self.provided.insert(
                    module.clone(),
                    Provided {
                        package: package.clone(),
                        source,
                    },
                );
            }
            let _ = self.resolutions.insert(module, Rc::new(resolution));
        }
        Ok(())
    }

    /// The parsed `lakefile.toml`.
    #[must_use]
    pub const fn lakefile(&self) -> &Lakefile {
        &self.lakefile
    }

    /// The parsed `lake-manifest.json`.
    #[must_use]
    pub const fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    /// The pinned packages, in manifest order, as the loader found them.
    #[must_use]
    pub fn pinned(&self) -> &[Pinned] {
        &self.pinned
    }

    /// Every module, by name.
    #[must_use]
    pub const fn modules(&self) -> &BTreeMap<ModuleName, Source> {
        &self.modules
    }

    /// Every `.lean` file that is not a module, by relative path.
    #[must_use]
    pub const fn loose(&self) -> &BTreeMap<String, Source> {
        &self.loose
    }

    /// Every package module an import resolved to, by name.
    #[must_use]
    pub const fn provided(&self) -> &BTreeMap<ModuleName, Provided> {
        &self.provided
    }

    /// How each imported name resolved, each resolution held once.
    #[must_use]
    pub const fn resolutions(&self) -> &BTreeMap<ModuleName, Rc<Resolution>> {
        &self.resolutions
    }

    /// The packages read through a stand-in, by name.
    #[must_use]
    pub const fn stood_in(&self) -> &BTreeSet<String> {
        &self.stood_in
    }

    /// What the load spent of its bounds, for what is built from it.
    pub(super) fn budget(&self) -> Budget {
        self.budget.clone()
    }

    /// Each library's roots and the stems of its exact and `.*` globs that
    /// have a file, the modules a library presents as entry points. Not what
    /// `lake build` compiles: a default target's `.*` and `.+` globs also
    /// build every module below them.
    #[must_use]
    pub const fn anchors(&self) -> &BTreeSet<ModuleName> {
        &self.anchors
    }
}

/// The pinned packages' source roots, their files held in `index`, from the
/// snapshot of Lake's directory `held`. Each source directory is found
/// under the folding rule before it is indexed; one that is missing holds
/// no file, and one within another of its package refuses the load.
fn package_roots(
    held: &mut Listings<'_, impl Files>,
    pinned: &[Pinned],
    index: &mut Index,
    budget: &mut Budget,
) -> Result<Vec<Root>, LoadError> {
    let mut roots = Vec::new();
    for (at, package) in pinned.iter().enumerate() {
        let root = join(PACKAGES, rel(&package.root));
        let sources: BTreeSet<&RelDir> = package
            .lakefile
            .libraries()
            .iter()
            .map(|lib| &lib.src_dir)
            .collect();
        if let Some((outer, inner)) = nested(sources.iter().map(|src| rel(src))) {
            return Err(LoadError::Nested(
                PathBuf::from(join(&root, &outer)),
                PathBuf::from(join(&root, &inner)),
            ));
        }
        for src in sources {
            let dir = join(&root, rel(src));
            match held.lookup(&dir, budget)? {
                Some(Kind::Directory) => index_tree(held, &dir, index, budget)?,
                Some(Kind::Link) => return Err(LoadError::Symlink(PathBuf::from(dir))),
                _ => {}
            }
            roots.push(Root {
                owner: Origin::Package(package.name.clone()),
                base: Base::Packages,
                dir,
                claimer: Claimer::Lake(Some(at), src.clone()),
            });
        }
    }
    Ok(roots)
}

/// The workspace's index: each walked file an import can name below some
/// library source directory, held once.
fn workspace_index(
    sources: &BTreeSet<&RelDir>,
    found: &[String],
    odd: &[String],
    budget: &mut Budget,
) -> Result<Index, LoadError> {
    let mut index = Index::default();
    for path in found.iter().chain(odd) {
        let named = sources.iter().any(|src| {
            below(path, src).is_some_and(|components| importable(&components.join("/")))
        });
        if named {
            index.insert(path.clone(), budget)?;
        }
    }
    Ok(index)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_insertion_is_charged_at_one_choke_point() {
        // Counted, never allocated: the bound holds across every table.
        let mut budget = Budget::default();
        assert!(budget.hold(MAX_INDEXED, 0, "a").is_ok());
        assert!(matches!(
            budget.hold(1, 0, "b"),
            Err(LoadError::TooLarge(path)) if path == Path::new("b")
        ));
        let mut budget = Budget::default();
        let bytes = usize::try_from(MAX_INDEX_BYTES).unwrap();
        assert!(budget.hold(1, bytes, "c").is_ok());
        assert!(matches!(
            budget.hold(0, 1, "d"),
            Err(LoadError::TooLarge(_))
        ));
    }

    #[test]
    fn an_index_holds_each_file_once() {
        // However many roots enclose a file, it is held, and charged, once.
        let mut budget = Budget::default();
        let mut index = Index::default();
        for _ in 0..120 {
            index.insert("a/b/C.lean".to_owned(), &mut budget).unwrap();
        }
        index.insert("a/b/c.lean".to_owned(), &mut budget).unwrap();
        assert_eq!(index.get("A/B/C.LEAN"), ["a/b/C.lean", "a/b/c.lean"]);
        assert_eq!(budget.held, 2);
    }

    #[test]
    fn load_with_sources_reads_each_workspace_module_once() {
        use std::cell::RefCell;

        use super::super::{
            graph::Graph,
            policy::Policy,
            tests::{Entry, Tree},
        };

        struct CountingFiles {
            inner: Tree,
            reads: RefCell<BTreeMap<String, usize>>,
        }

        impl Files for CountingFiles {
            fn list(&self, dir: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
                self.inner.list(dir, limit)
            }

            fn read(&self, path: &str, max: u64) -> Result<Vec<u8>, LoadError> {
                *self.reads.borrow_mut().entry(path.to_owned()).or_insert(0) += 1;
                self.inner.read(path, max)
            }
        }

        let mut ws_tree = Tree::default();
        ws_tree.insert(
            "lakefile.toml",
            Entry::File(b"name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n".to_vec()),
        );
        ws_tree.insert(
            "lake-manifest.json",
            Entry::File(
                br#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}"#.to_vec(),
            ),
        );
        ws_tree.insert(
            "Demo/Clean.lean",
            Entry::File(b"theorem ok : True := trivial\n".to_vec()),
        );
        ws_tree.insert(
            "Demo/Bad.lean",
            Entry::File(b"theorem bad : True := by sorry\n".to_vec()),
        );
        // Loose file not claimed by `Demo`: read once for header, not retained in `texts`.
        ws_tree.insert(
            "Scratch.lean",
            Entry::File(b"theorem loose : True := by sorry\n".to_vec()),
        );

        let mut tc = Tree::default();
        tc.insert("Init.lean", Entry::File(b"prelude\n".to_vec()));
        tc.insert("lake/Lake.lean", Entry::File(b"import Init\n".to_vec()));

        let counted = CountingFiles {
            inner: ws_tree,
            reads: RefCell::new(BTreeMap::new()),
        };
        let (workspace, texts) = Workspace::load_with_sources(
            &counted,
            |_| -> Result<Tree, LoadError> { Ok(Tree::default()) },
            &tc,
            &BTreeMap::new(),
        )
        .unwrap();

        // Every file read during load was read literally once.
        let reads = counted.reads.borrow();
        assert_eq!(reads.get("Demo/Clean.lean"), Some(&1));
        assert_eq!(reads.get("Demo/Bad.lean"), Some(&1));
        assert_eq!(reads.get("Scratch.lean"), Some(&1));
        // Only claimed workspace modules are retained in `texts`.
        assert_eq!(texts.len(), 2);
        assert!(texts.contains_key(&ModuleName::new("Demo.Clean").unwrap()));
        assert!(texts.contains_key(&ModuleName::new("Demo.Bad").unwrap()));

        // Policy evaluation uses the exact first-pass bytes with zero re-reads.
        let policy = Policy::parse("[trust]\nforbid_sorry = true\n").unwrap();
        let graph = Graph::of(&workspace).unwrap();
        let report = policy.check_sources_bounded(
            &graph,
            workspace.modules().iter().map(|(name, src)| {
                (
                    name,
                    src.path.as_str(),
                    Ok(std::borrow::Cow::Borrowed(texts[name].as_str())),
                )
            }),
            16,
        );
        assert_eq!(report.trust_checked, 2);
        assert_eq!(report.total_violations, 1);
        assert!(report.violations[0].to_string().contains("Demo.Bad"));
    }
}
