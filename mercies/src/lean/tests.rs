//! Loading tests over workspaces held in memory, through the [`Files`]
//! contract exactly, and properties of the claim index and of provider
//! placement over generated lakefiles and packages. A link or a special file
//! is an entry of its kind, on any host.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    fmt::Write as _,
    io,
    path::{Path, PathBuf},
};

use proptest::prelude::*;

use super::{
    aeneas::MARKER,
    graph::Graph,
    lake::{LakeError, Lakefile, StandIn},
    name::ModuleName,
    quote::raw,
    workspace::{Files, Head, Kind, LoadError, MAX_DEPTH, Origin, Resolution, Workspace, find},
};

const REV: &str = "0123456789abcdef0123456789abcdef01234567";

/// An entry of a [`Tree`].
#[derive(Clone, Debug)]
pub(super) enum Entry {
    Directory,
    File(Vec<u8>),
    Link,
    Special,
}

impl Tree {
    /// Inserts or replaces an entry at a `/`-separated path, creating parent directories.
    pub(super) fn insert(&mut self, path: &str, entry: Entry) {
        let mut prefix = String::new();
        let parts: Vec<&str> = path.split('/').collect();
        for dir in &parts[..parts.len().saturating_sub(1)] {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(dir);
            let _ = self.0.entry(prefix.clone()).or_insert(Entry::Directory);
        }
        let _ = self.0.insert(path.to_owned(), entry);
    }
}

/// A workspace in memory, by path below its root: [`Files`] as its contract
/// states it, and nothing more. It fails the test, rather than answer, when
/// the loader names a path that is not plain names joined by `/`.
#[derive(Clone, Debug, Default)]
pub(super) struct Tree(BTreeMap<String, Entry>);

impl Tree {
    pub(super) fn new(files: &[(&str, &str)]) -> Self {
        let mut tree = Self::default();
        for (path, text) in files {
            tree.put(path, Entry::File(text.as_bytes().to_vec()));
        }
        tree
    }

    /// Puts `entry` at `path`, its directories made on the way; a
    /// `.git/HEAD` comes with the `objects` and `refs` of a repository.
    pub(super) fn put(&mut self, path: &str, entry: Entry) {
        let mut at = String::new();
        for name in path.split('/') {
            if !at.is_empty() {
                let _ = self.0.entry(at.clone()).or_insert(Entry::Directory);
                at.push('/');
            }
            at.push_str(name);
        }
        if let Some(git) = at
            .strip_suffix("/.git/HEAD")
            .map(|root| format!("{root}/.git"))
        {
            for held in ["objects", "refs"] {
                let _ = self
                    .0
                    .entry(format!("{git}/{held}"))
                    .or_insert(Entry::Directory);
            }
        }
        let _ = self.0.insert(at, entry);
    }

    pub(super) fn link(&mut self, path: &str) {
        self.put(path, Entry::Link);
    }

    fn special(&mut self, path: &str) {
        self.put(path, Entry::Special);
    }

    pub(super) fn load(&self) -> Result<Workspace, LoadError> {
        self.load_with(&BTreeMap::new())
    }

    /// Loads with these stand-ins and the [`toolchain`] fixture.
    fn load_with(&self, stand_ins: &BTreeMap<String, StandIn>) -> Result<Workspace, LoadError> {
        Workspace::load(self, |dir| self.subtree(dir), &toolchain(), stand_ins)
    }

    /// `package` checked out at the commit every fixture manifest pins.
    fn checked_out(mut self, package: &str) -> Self {
        self.put(
            &format!(".lake/packages/{package}/.git/HEAD"),
            Entry::File(format!("{REV}\n").into_bytes()),
        );
        self
    }

    /// The directory `dir` as a tree of its own, as an opener of the
    /// packages directory returns it: its refusal names that directory.
    pub(super) fn subtree(&self, dir: &str) -> Result<Self, LoadError> {
        self.reach(dir).map_err(|error| match error {
            LoadError::Io(_, error) => LoadError::Io(PathBuf::new(), error),
            LoadError::Symlink(_) => LoadError::Symlink(PathBuf::new()),
            other => other,
        })?;
        let prefix = format!("{dir}/");
        Ok(Self(
            self.0
                .iter()
                .filter_map(|(path, entry)| {
                    Some((path.strip_prefix(&prefix)?.to_owned(), entry.clone()))
                })
                .collect(),
        ))
    }

    /// Reaches the directory `path` as the contract says: each name plain,
    /// each directory on the way one, never through a link.
    fn reach(&self, path: &str) -> Result<(), LoadError> {
        let mut at = String::new();
        for name in path.split('/').filter(|_| !path.is_empty()) {
            assert!(
                !name.is_empty() && name != "." && name != ".." && !name.contains('\\'),
                "the loader asked for {path:?}"
            );
            if !at.is_empty() {
                at.push('/');
            }
            at.push_str(name);
            match self.0.get(&at) {
                Some(Entry::Directory) => {}
                Some(Entry::Link) => return Err(LoadError::Symlink(PathBuf::from(&at))),
                Some(_) => {
                    return Err(LoadError::Io(
                        PathBuf::from(&at),
                        io::ErrorKind::NotADirectory.into(),
                    ));
                }
                None => {
                    return Err(LoadError::Io(
                        PathBuf::from(&at),
                        io::ErrorKind::NotFound.into(),
                    ));
                }
            }
        }
        Ok(())
    }
}

impl Files for Tree {
    fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
        self.reach(path)?;
        let prefix = if path.is_empty() {
            String::new()
        } else {
            format!("{path}/")
        };
        let listing: Vec<(OsString, Kind)> = self
            .0
            .iter()
            .filter_map(|(held, entry)| {
                let name = held.strip_prefix(&prefix)?;
                let kind = match entry {
                    Entry::Directory => Kind::Directory,
                    Entry::File(_) => Kind::File,
                    Entry::Link => Kind::Link,
                    Entry::Special => Kind::Special,
                };
                (!name.contains('/')).then(|| (OsString::from(name), kind))
            })
            .collect();
        if listing.len() > limit {
            return Err(LoadError::TooLarge(PathBuf::from(path)));
        }
        Ok(listing)
    }

    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
        self.reach(path.rsplit_once('/').map_or("", |(dir, _)| dir))?;
        let shown = PathBuf::from(path);
        match self.0.get(path) {
            Some(Entry::File(bytes)) if bytes.len() as u64 > limit => {
                Err(LoadError::TooLarge(shown))
            }
            Some(Entry::File(bytes)) => Ok(bytes.clone()),
            Some(Entry::Link) => Err(LoadError::Symlink(shown)),
            Some(_) => Err(LoadError::NotRegular(shown)),
            None => Err(LoadError::Io(shown, io::ErrorKind::NotFound.into())),
        }
    }
}

/// A toolchain's `src/lean`, of the layout the loader supports.
pub(super) fn toolchain() -> Tree {
    Tree::new(&[
        ("Init.lean", ""),
        ("Init/Data.lean", ""),
        ("Lean.lean", ""),
        ("Lean/Elab.lean", ""),
        ("Lean/Meta.lean", ""),
        ("Std.lean", ""),
        ("lake/Lake.lean", ""),
        ("lake/LakeMain.lean", ""),
    ])
}

pub(super) fn manifest() -> String {
    format!(
        "{{\"version\": \"1.2.0\", \"packagesDir\": \".lake/packages\", \"packages\": \
         [{{\"type\": \"git\", \"name\": \"p\", \"rev\": \"{REV}\"}}]}}"
    )
}

/// The configuration of the package [`manifest`] pins: one library, `P`,
/// which claims `P` and every name within it. A load refuses a pinned
/// package that is not checked out.
pub(super) const PINNED: (&str, &str) = (
    ".lake/packages/p/lakefile.toml",
    "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
);

/// The checkout of [`PINNED`] at the commit [`manifest`] pins.
pub(super) const PINNED_HEAD: (&str, &str) = (
    ".lake/packages/p/.git/HEAD",
    "0123456789abcdef0123456789abcdef01234567\n",
);

/// [`LAKEFILE`] requiring `packages` instead of `p`.
fn requiring(packages: &[&str]) -> String {
    let requires = packages.iter().fold(String::new(), |mut text, package| {
        let _ = writeln!(text, "[[require]]\nname = \"{package}\"");
        text
    });
    LAKEFILE.replace("[[require]]\nname = \"p\"\n", &requires)
}

/// The manifest pinning `packages`, in that order, by name.
fn manifest_of(packages: &[&str]) -> String {
    let entries: Vec<String> = packages
        .iter()
        .map(|package| {
            format!("{{\"type\": \"git\", \"name\": \"{package}\", \"rev\": \"{REV}\"}}")
        })
        .collect();
    format!(
        "{{\"version\": \"1.2.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{}]}}",
        entries.join(", ")
    )
}

pub(super) fn name(text: &str) -> ModuleName {
    ModuleName::new(text).unwrap()
}

const LAKEFILE: &str = "name = \"W\"\ndefaultTargets = [\"A\", \"G\"]\n\
    [[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"src\"\n\
    [[lean_lib]]\nname = \"G\"\nsrcDir = \"src\"\nglobs = [\"G.*\"]\n";

pub(super) fn sample() -> Tree {
    let generated =
        format!("{MARKER}\n-- [k]: function definitions\nimport G.N\nimport P.Q\nimport A\n");
    let manifest = manifest();
    Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        (".lake/packages/p/P.lean", ""),
        (".lake/packages/p/P/Q.lean", "import A\n"),
        (".hidden/H.lean", "import Nowhere\n"),
        ("src/A.lean", "import A.Core.X\nimport A.Opt.Y\n"),
        (
            "src/A/Core/X.lean",
            "import Init.Data\nimport A.Test.T\nimport P\nimport A.Gone\n",
        ),
        ("src/A/Core/Z.lean", "module\n"),
        ("src/A/Test/T.lean", ""),
        ("src/A/Opt/Y.lean", ""),
        ("src/G/M.lean", &generated),
        ("src/G/N.lean", ""),
        ("scripts/run.lean", "import A\nimport Nope\n"),
        ("scripts/notes.lean", "/- unclosed\nimport A\n"),
    ])
}

#[test]
fn imports_resolve_as_lake_places_them() {
    let tree = sample();
    let workspace = tree.load().unwrap();
    let modules: Vec<_> = workspace.modules().keys().map(ModuleName::as_str).collect();
    assert_eq!(
        modules,
        [
            "A", "A.Core.X", "A.Core.Z", "A.Opt.Y", "A.Test.T", "G.M", "G.N"
        ]
    );
    let loose: Vec<_> = workspace.loose().keys().cloned().collect();
    assert_eq!(
        loose,
        ["scripts/notes.lean", "scripts/run.lean"],
        "hidden and package trees are not walked"
    );
    assert!(workspace.loose()["scripts/notes.lean"].header.is_err());
    let resolution = |module: &str| (*workspace.resolutions()[&name(module)]).clone();
    assert_eq!(
        resolution("A.Core.X"),
        Resolution::Resolved(Origin::Workspace)
    );
    assert_eq!(
        resolution("P"),
        Resolution::Resolved(Origin::Package("p".to_owned()))
    );
    assert_eq!(
        resolution("P.Q"),
        Resolution::Resolved(Origin::Package("p".to_owned()))
    );
    assert_eq!(resolution("Init.Data"), Resolution::Resolved(Origin::Core));
    assert_eq!(
        resolution("A.Gone"),
        Resolution::Unknown,
        "claimed, no file"
    );
    assert_eq!(resolution("Nope"), Resolution::Unknown);
    assert!(workspace.modules()[&name("G.M")].provenance.is_some());

    let graph = Graph::of(&workspace).unwrap();
    let x = graph.module(&name("A.Core.X")).unwrap();
    let imports: Vec<_> = graph
        .imports(x)
        .iter()
        .map(|&id| graph.label(id).unwrap())
        .collect();
    assert_eq!(imports, ["A.Test.T", "Init.Data", "P"]);
    // A package module's imports resolve in the same workspace: P.Q
    // imports the workspace's A back.
    let p_q = graph.module(&name("P.Q")).unwrap();
    let back: Vec<_> = graph
        .imports(p_q)
        .iter()
        .map(|&id| graph.label(id).unwrap())
        .collect();
    assert_eq!(back, ["A"]);
    assert!(!graph.unread(p_q));
    let dangling: Vec<_> = graph
        .dangling()
        .iter()
        .map(|d| (graph.label(d.from).unwrap(), d.module.as_str().to_owned()))
        .collect();
    assert_eq!(
        dangling,
        [
            ("A.Core.X".to_owned(), "A.Gone".to_owned()),
            ("scripts/run.lean".to_owned(), "Nope".to_owned()),
        ]
    );
}

#[test]
fn trees_lean_could_misread_are_refused() {
    let manifest = manifest();
    let base = |extra: &[(&'static str, &'static str)]| {
        let mut files = vec![
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", manifest.as_str()),
            PINNED,
            PINNED_HEAD,
        ];
        files.extend_from_slice(extra);
        Tree::new(&files)
    };
    let tree = base(&[("src/A.lean", "import A.\n")]);
    assert!(matches!(tree.load(), Err(LoadError::Header(..))));

    let tree = base(&[]);
    assert!(matches!(tree.load(), Err(LoadError::MissingSource(_))));

    let mut tree = base(&[("src/A.lean", "")]);
    tree.link("src/B.lean");
    assert!(matches!(tree.load(), Err(LoadError::Symlink(_))));
}

#[test]
fn a_name_several_roots_provide_is_ambiguous_whatever_their_order() {
    let lakefile = "name = \"W\"\n\
        [[require]]\nname = \"p\"\n[[require]]\nname = \"q\"\n\
        [[lean_lib]]\nname = \"A\"\nsrcDir = \"x\"\n\
        [[lean_lib]]\nname = \"Lean\"\nsrcDir = \"z\"\n";
    let manifest = manifest_of(&["p", "q"]);
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        (
            "x/A.lean",
            "import Lean.Elab\nimport Lean.Meta\nimport P\nimport Q\n",
        ),
        ("z/Lean/Elab.lean", ""),
        PINNED,
        PINNED_HEAD,
        (".lake/packages/p/P.lean", ""),
        (
            ".lake/packages/q/lakefile.toml",
            "name = \"q\"\n[[lean_lib]]\nname = \"P\"\nsrcDir = \"src\"\n\
             [[lean_lib]]\nname = \"Q\"\nsrcDir = \"src\"\n",
        ),
        (".lake/packages/q/src/P.lean", ""),
        (".lake/packages/q/src/Q.lean", ""),
    ])
    .checked_out("q");
    let workspace = tree.load().unwrap();
    let resolution = |module: &str| (*workspace.resolutions()[&name(module)]).clone();
    // Lake would search the workspace first, then the packages in manifest
    // order: here each is a candidate, named, never ordered.
    assert_eq!(
        resolution("Lean.Elab"),
        Resolution::Ambiguous(vec![
            "z/Lean/Elab.lean".to_owned(),
            "<toolchain>/Lean/Elab.lean".to_owned()
        ])
    );
    assert_eq!(
        resolution("P"),
        Resolution::Ambiguous(vec![
            ".lake/packages/p/P.lean".to_owned(),
            ".lake/packages/q/src/P.lean".to_owned()
        ])
    );
    // The workspace claims `Lean.Meta` but holds no file for it: Lake builds
    // that missing file and fails, never taking the toolchain's.
    assert_eq!(resolution("Lean.Meta"), Resolution::Unknown);
    assert_eq!(
        resolution("Q"),
        Resolution::Resolved(Origin::Package("q".to_owned()))
    );
}
fn refused(tree: &Tree) -> LoadError {
    tree.load().expect_err("the tree must be refused")
}

#[test]
fn names_lake_would_escape_are_refused_where_lake_builds_them() {
    let manifest = manifest();
    // `W.*` walks src/W; the root `R` is built, and its submodules only on
    // import, so nothing walks src/R.
    let lakefile = "name = \"W\"\n\
        [[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"W\"\nsrcDir = \"src\"\nglobs = [\"W.*\"]\n\
        [[lean_lib]]\nname = \"R\"\nsrcDir = \"src\"\n";
    let base = |extra: (&'static str, &'static str)| {
        Tree::new(&[
            ("lakefile.toml", lakefile),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/W.lean", ""),
            ("src/R.lean", ""),
            extra,
        ])
    };
    for walked in [
        "src/W/B.C.lean",
        "src/W/B-C.lean",
        "src/W/\u{41f}.lean",
        "src/W/.hidden/X.lean",
        "src/W/.X.lean",
    ] {
        let tree = base((walked, "import Nowhere\n"));
        assert!(
            matches!(refused(&tree), LoadError::Unspellable(_)),
            "{walked}"
        );
    }
    // Where no glob walks, such a file is loose, and never the module
    // `R.B.C`; a hidden directory there is not visited at all.
    let tree = base(("src/R/B.C.lean", ""));
    let workspace = tree.load().unwrap();
    assert!(workspace.loose().contains_key("src/R/B.C.lean"));
    assert!(!workspace.modules().contains_key(&name("R.B.C")));
    let tree = base(("src/R/.cache/X.lean", "import Nowhere\n"));
    assert!(tree.load().unwrap().loose().is_empty());
}

#[test]
fn one_name_claimed_in_two_files_is_refused() {
    let manifest = manifest();
    // `Early`'s root claims `A.B` in x, `Late` claims it in y.
    let lakefile = "name = \"W\"\n\
        [[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"Early\"\nsrcDir = \"x\"\nroots = [\"A\"]\n\
        [[lean_lib]]\nname = \"Late\"\nsrcDir = \"y\"\nroots = [\"A.B\"]\n";
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("x/A.lean", ""),
        ("x/A/B.lean", ""),
        ("y/A/B.lean", ""),
    ]);
    let LoadError::Ambiguous(module, paths) = refused(&tree) else {
        panic!("two files for one name");
    };
    assert_eq!(module, name("A.B"));
    assert_eq!(paths, [Path::new("x/A/B.lean"), Path::new("y/A/B.lean")]);
}
#[test]
fn a_match_under_case_folding_is_ambiguous() {
    // On a case-insensitive file system `A/core/X` opens src/A/Core/X.lean,
    // on any other nothing: this reader cannot tell which, so it refuses.
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", "import A.core.X\nimport P.Q\n"),
        ("src/A/Core/X.lean", ""),
        (".lake/packages/p/P/Q.lean", ""),
        (".lake/packages/p/P/q.lean", ""),
    ]);
    let workspace = tree.load().unwrap();
    assert_eq!(
        *workspace.resolutions()[&name("A.core.X")],
        Resolution::Ambiguous(vec!["src/A/Core/X.lean".to_owned()])
    );
    // Two files equal under case folding collide, whichever is exact.
    assert_eq!(
        *workspace.resolutions()[&name("P.Q")],
        Resolution::Ambiguous(vec![
            ".lake/packages/p/P/Q.lean".to_owned(),
            ".lake/packages/p/P/q.lean".to_owned()
        ])
    );
    let graph = Graph::of(&workspace).unwrap();
    let dangling: Vec<_> = graph
        .dangling()
        .iter()
        .map(|d| (graph.label(d.from).unwrap(), d.module.as_str().to_owned()))
        .collect();
    assert_eq!(
        dangling,
        [
            ("A".to_owned(), "A.core.X".to_owned()),
            ("A".to_owned(), "P.Q".to_owned())
        ]
    );
}

#[test]
fn a_glob_stem_matching_a_directory_only_under_case_folding_is_refused() {
    // On a case-insensitive file system `G.*` walks src/g and builds its
    // file as `G.Bad`, a module this reader would leave loose.
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
        ("src/g/Bad.lean", ""),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Folded(path, module) if path == Path::new("src/g/Bad.lean") && module == name("G.Bad"))
    );
}
#[test]
fn entries_lake_cannot_read_as_files_are_refused() {
    let manifest = manifest();
    let base = || {
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/A.lean", ""),
        ])
    };
    // A special file where a module belongs: Lake would read whatever it
    // serves.
    let mut tree = base();
    tree.special("src/G.lean");
    assert!(matches!(refused(&tree), LoadError::NotRegular(_)));
    // A link is refused wherever Lake looks, hidden or not; a hidden one
    // where nothing builds is not visited, like `.lake` beside a library.
    let mut tree = base();
    tree.link("src/G/.loop");
    assert!(matches!(refused(&tree), LoadError::Symlink(_)));
    let mut tree = base();
    tree.link("src/.lake");
    assert!(tree.load().is_ok());
}

/// [`Tree`] on a case-insensitive file system: a path reaches the entry
/// stored under any case, and a listing returns names as stored.
struct Folding(Tree);

impl Folding {
    /// The stored spelling of `path`, each name matched in any case.
    fn stored(&self, path: &str) -> String {
        let mut at = String::new();
        for name in path.split('/').filter(|_| !path.is_empty()) {
            let prefix = if at.is_empty() {
                String::new()
            } else {
                format!("{at}/")
            };
            let held = self.0.0.keys().find_map(|held| {
                let rest = held.strip_prefix(&prefix)?;
                (!rest.contains('/') && rest.eq_ignore_ascii_case(name)).then(|| held.clone())
            });
            at = held.unwrap_or_else(|| format!("{prefix}{name}"));
        }
        at
    }
}

impl Files for Folding {
    fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
        self.0.list(&self.stored(path), limit)
    }

    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
        self.0.read(&self.stored(path), limit)
    }
}

#[test]
fn a_source_directory_is_reached_under_its_exact_spelling() {
    // On a case-insensitive file system `SRC/lib` opens the stored
    // `src/lib`, whose files the walk names by the stored spelling: Lake's
    // build would read them as `SRC/lib`, so the library is refused, never
    // left with its files loose.
    let lakefile = "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"SRC/lib\"\n";
    let manifest = manifest();
    let tree = Folding(Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/lib/A.lean", ""),
    ]));
    let refused = Workspace::load(
        &tree,
        |dir| tree.0.subtree(dir),
        &toolchain(),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(
        matches!(&refused, LoadError::Alias(path, name) if path == Path::new("src") && name == "SRC"),
        "{refused}"
    );
}

#[test]
fn anchors_are_roots_and_exact_and_dot_star_stems_with_a_file() {
    // Default targets and facets are not read: neither moves an anchor.
    let lakefile = "name = \"W\"\ndefaultTargets = [\"Lone\"]\n\
        [[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"src\"\nglobs = [\"A\", \"A.Sub.*\", \"A.Plus.+\"]\n\
        [[lean_lib]]\nname = \"B\"\nsrcDir = \"src\"\ndefaultFacets = []\n\
        [[lean_lib]]\nname = \"Lone\"\nsrcDir = \"src\"\nglobs = [\"Lone.*\", \"Gone\"]\n";
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
        ("src/A/Sub.lean", ""),
        ("src/A/Sub/X.lean", ""),
        ("src/A/Plus.lean", ""),
        ("src/A/Plus/Y.lean", ""),
        ("src/B.lean", ""),
        ("src/Lone/M.lean", ""),
    ]);
    let workspace = tree.load().unwrap();
    let anchors: Vec<&str> = workspace.anchors().iter().map(ModuleName::as_str).collect();
    // Below a stem is no anchor, a `.+` stem is none, nor is a name without
    // a file.
    assert_eq!(anchors, ["A", "A.Sub", "B"]);
}

#[test]
fn the_walk_is_bounded_in_depth_without_recursion() {
    let manifest = manifest();
    let deep = |levels: usize| {
        let mut path = "deep/".repeat(levels);
        path.push_str("X.lean");
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/A.lean", ""),
            (&path, ""),
        ])
    };
    // A chain far past the bound, on a small stack: refused, typed.
    let tree = deep(4 * MAX_DEPTH);
    let refused = std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || tree.load().map(|_| ()))
        .unwrap()
        .join()
        .unwrap();
    assert!(matches!(refused, Err(LoadError::TooDeep(_))), "{refused:?}");
    assert!(deep(MAX_DEPTH - 1).load().is_ok());
}

#[test]
fn every_file_is_read_once() {
    /// A tree that counts the reads of each path.
    struct Counted(Tree, std::cell::RefCell<BTreeMap<String, usize>>);
    impl Files for Counted {
        fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
            self.0.list(path, limit)
        }
        fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
            *self.1.borrow_mut().entry(path.to_owned()).or_default() += 1;
            self.0.read(path, limit)
        }
    }
    let counted = Counted(sample(), std::cell::RefCell::default());
    let workspace = Workspace::load(
        &counted,
        |dir| counted.0.subtree(dir),
        &toolchain(),
        &BTreeMap::new(),
    )
    .unwrap();
    let reads = counted.1.into_inner();
    assert!(reads.values().all(|&count| count == 1), "{reads:?}");
    assert_eq!(
        reads.len(),
        2 + workspace.modules().len() + workspace.loose().len(),
        "the Lake files and every module and loose file: {reads:?}"
    );
}

#[test]
fn diagnostics_quote_untrusted_paths() {
    let manifest = manifest();
    let mut tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    tree.link("src/\u{1b}[2J\u{202e}\n.lean");
    let message = refused(&tree).to_string();
    assert!(message.contains("\\u{1b}[2J\\u{202e}\\u{a}"), "{message}");
    assert!(
        message.chars().all(|c| raw(c) || "\\`…".contains(c)),
        "{message:?}"
    );
    let lakefile = "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"src\"\n\"x\\u001b[2J\" = 1\n";
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
    ]);
    let message = refused(&tree).to_string();
    assert!(message.contains("\\u{1b}[2J"), "{message}");
}

#[test]
fn a_hidden_source_directory_is_walked() {
    // Lake builds what a glob claims below a source directory whatever that
    // directory is called, so a hidden one, or one below a hidden directory,
    // is walked and its imports are checked.
    let lakefile = "name = \"W\"\n\
        [[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"src\"\n\
        [[lean_lib]]\nname = \"Gen\"\nsrcDir = \".gen\"\nglobs = [\"Gen.*\"]\n\
        [[lean_lib]]\nname = \"Deep\"\nsrcDir = \".x/deep\"\nglobs = [\"Deep.*\"]\n";
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
        (".gen/Gen/X.lean", "import A\n"),
        (".x/deep/Deep/Y.lean", "import A\n"),
    ]);
    let workspace = tree.load().unwrap();
    let graph = Graph::of(&workspace).unwrap();
    let importers: Vec<_> = graph
        .ids()
        .filter(|&id| {
            graph
                .imports(id)
                .iter()
                .any(|&to| graph.label(to).unwrap() == "A")
        })
        .map(|id| graph.label(id).unwrap())
        .collect();
    assert_eq!(importers, ["Deep.Y", "Gen.X"]);
}

#[test]
fn a_pinned_package_must_be_checked_out() {
    // Absent, its imports would read as broken rules, and a name it shares
    // with the workspace as the workspace's alone.
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        ("src/A.lean", "import P\n"),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Io(path, _) if path == Path::new(".lake/packages"))
    );
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        (".lake/packages/q/Q.lean", ""),
        ("src/A.lean", "import P\n"),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Io(path, _) if path == Path::new(".lake/packages/p"))
    );
    // Checked out but with no configuration file, which Lake refuses.
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED_HEAD,
        (".lake/packages/p/P.lean", ""),
        ("src/A.lean", "import P\n"),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Io(path, _) if path == Path::new(".lake/packages/p"))
    );
    // Checked out, a name both claim and hold is ambiguous.
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        (
            ".lake/packages/p/lakefile.toml",
            "name = \"p\"\n[[lean_lib]]\nname = \"Mine\"\nglobs = [\"A.*\"]\n",
        ),
        PINNED_HEAD,
        (".lake/packages/p/A/Core.lean", ""),
        ("src/A.lean", "import A.Core\n"),
        ("src/A/Core.lean", ""),
    ]);
    assert_eq!(
        *tree.load().unwrap().resolutions()[&name("A.Core")],
        Resolution::Ambiguous(vec![
            "src/A/Core.lean".to_owned(),
            ".lake/packages/p/A/Core.lean".to_owned()
        ])
    );
}

#[test]
fn a_package_provides_what_its_libraries_claim_and_hold() {
    // p holds an unclaimed `P.lean` at its root; q declares `P` under `src`
    // and holds it there, so q alone provides `P`.
    let manifest = manifest_of(&["p", "q"]);
    let lakefile = requiring(&["p", "q"]);
    let tree = Tree::new(&[
        ("lakefile.toml", &lakefile),
        ("lake-manifest.json", &manifest),
        (
            ".lake/packages/p/lakefile.toml",
            "name = \"p\"\n[[lean_lib]]\nname = \"Other\"\n",
        ),
        PINNED_HEAD,
        (".lake/packages/p/P.lean", "import A\n"),
        (
            ".lake/packages/q/lakefile.toml",
            "name = \"q\"\n[[lean_lib]]\nname = \"P\"\nsrcDir = \"src\"\n",
        ),
        (".lake/packages/q/src/P.lean", ""),
        (".lake/packages/q/src/P/Q.lean", ""),
        (".lake/packages/q/src/P/B.C.lean", ""),
        (
            "src/A.lean",
            "import P\nimport P.Missing\nimport P.q\nimport Other\nimport P.B.C\n",
        ),
    ])
    .checked_out("q");
    let workspace = tree.load().unwrap();
    let resolution = |module: &str| (*workspace.resolutions()[&name(module)]).clone();
    assert_eq!(
        resolution("P"),
        Resolution::Resolved(Origin::Package("q".to_owned()))
    );
    assert_eq!(
        workspace.provided()[&name("P")].source.path,
        ".lake/packages/q/src/P.lean"
    );
    // Claimed, but no file: Lake's build fails there, or reads an `.olean`.
    assert_eq!(resolution("P.Missing"), Resolution::Unknown);
    assert_eq!(resolution("Other"), Resolution::Unknown);
    // `P/Q.lean` matches `P.q` only under case folding.
    assert_eq!(
        resolution("P.q"),
        Resolution::Ambiguous(vec![".lake/packages/q/src/P/Q.lean".to_owned()])
    );
    // `B.C.lean` is one component, `«B.C»`, never `B` then `C`.
    assert_eq!(resolution("P.B.C"), Resolution::Unknown);
}
/// The SHA-256 of `bytes`, as a stand-in spells it.
pub(super) fn digest(bytes: &[u8]) -> String {
    use sha2::{Digest as _, Sha256};
    Sha256::digest(bytes)
        .iter()
        .fold(String::new(), |mut hex, byte| {
            let _ = write!(hex, "{byte:02x}");
            hex
        })
}

/// The stand-in for `u` a policy declares, bound to `sha256`, whose one
/// library `U` claims `U` and below.
fn stand_in(sha256: &str) -> BTreeMap<String, StandIn> {
    let table: toml::Table = "name = \"u\"\n[[lean_lib]]\nname = \"U\"\n"
        .parse()
        .unwrap();
    [("u".to_owned(), StandIn::new(sha256, &table).unwrap())].into()
}

#[test]
fn a_lean_configuration_is_read_from_the_stand_in_bound_to_it() {
    let config: &[u8] = b"import Lake\nlean_lib U\n";
    let manifest = manifest_of(&["u"]);
    let lakefile = requiring(&["u"]);
    let tree = Tree::new(&[
        ("lakefile.toml", &lakefile),
        ("lake-manifest.json", &manifest),
        (".lake/packages/u/U.lean", ""),
        ("src/A.lean", "import U\n"),
    ])
    .checked_out("u");
    let mut tree = tree;
    tree.put(
        ".lake/packages/u/lakefile.lean",
        Entry::File(config.to_vec()),
    );
    // Undeclared: the error names the package, the file and the digest.
    let LoadError::StandIn {
        package,
        path,
        digest: found,
        declared: None,
    } = tree.load().unwrap_err()
    else {
        panic!("an undeclared lakefile.lean");
    };
    assert_eq!(
        (package.as_str(), path.as_path(), found.clone()),
        (
            "u",
            Path::new(".lake/packages/u/lakefile.lean"),
            digest(config)
        )
    );
    // Bound to other bytes: refused, both digests named.
    let stale = stand_in(&"0".repeat(64));
    assert!(matches!(
        tree.load_with(&stale),
        Err(LoadError::StandIn { declared: Some(declared), .. }) if declared == "0".repeat(64)
    ));
    // Bound to these bytes: its libraries place `U`.
    let workspace = tree.load_with(&stand_in(&found)).unwrap();
    assert_eq!(
        *workspace.resolutions()[&name("U")],
        Resolution::Resolved(Origin::Package("u".to_owned()))
    );
    // A stand-in no package uses changes nothing.
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &self::manifest()),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    assert!(tree.load_with(&stand_in(&found)).is_ok());
}

#[test]
fn every_name_looked_up_is_compared_under_case_folding() {
    // A case-insensitive file system opens each of these under the name the
    // loader asks for; another spelling refuses the load, never a fallback.
    let manifest = manifest();
    let base = |extra: &[(&'static str, &'static str)]| {
        let mut files = vec![
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", manifest.as_str()),
            ("src/A.lean", ""),
        ];
        files.extend_from_slice(extra);
        Tree::new(&files)
    };
    let pinned = [PINNED, PINNED_HEAD];
    for (extra, stored, asked) in [
        (
            &[("Lakefile.lean", "")][..],
            "Lakefile.lean",
            "lakefile.lean",
        ),
        (
            &[(".lake/packages/p/Lakefile.lean", ""), PINNED, PINNED_HEAD],
            ".lake/packages/p/Lakefile.lean",
            "lakefile.lean",
        ),
        (
            &[PINNED, (".lake/packages/p/.Git/HEAD", "x")],
            ".lake/packages/p/.Git",
            ".git",
        ),
        (
            &[PINNED, (".lake/packages/p/.git/head", "x")],
            ".lake/packages/p/.git/head",
            "HEAD",
        ),
        (&[pinned[0], pinned[1], (".Lake/x", "")], ".Lake", ".lake"),
    ] {
        let refused = refused(&base(extra));
        assert!(
            matches!(&refused, LoadError::Alias(path, name) if path == Path::new(stored) && name == asked),
            "{stored}: {refused}"
        );
    }
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("Lake-Manifest.json", &manifest),
        ("src/A.lean", ""),
    ]);
    assert!(matches!(refused(&tree), LoadError::Alias(..)));
    // An exact claim does not hide a glob stem that agrees only under case
    // folding: `G.+` builds `g/Bad.lean` as `G.Bad` there too.
    let lakefile = "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"L\"\nsrcDir = \"src\"\n\
        roots = [\"g\"]\nglobs = [\"g\", \"G.+\"]\n";
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/g.lean", ""),
        ("src/g/Bad.lean", ""),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Folded(path, module) if path == Path::new("src/g/Bad.lean") && module == name("G.Bad"))
    );
    // A glob walks a directory stored under another case there too, hidden
    // entries included, so what it would build below is refused as well.
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
        ("src/g/.x/B.lean", ""),
    ]);
    assert!(
        matches!(refused(&tree), LoadError::Unspellable(path) if path == Path::new("src/g/.x/B.lean"))
    );
}

#[test]
fn one_snapshot_answers_every_lookup() {
    /// A tree whose root listing gains `lakefile.lean` after the first
    /// listing, or loses it, as a tree changing under the loader would.
    struct Shifting(Tree, Tree, std::cell::Cell<usize>);
    impl Files for Shifting {
        fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
            if path.is_empty() {
                self.2.set(self.2.get() + 1);
                if self.2.get() > 1 {
                    return self.1.list(path, limit);
                }
            }
            self.0.list(path, limit)
        }
        fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
            self.1.read(path, limit)
        }
    }
    let manifest = manifest();
    let without = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    let mut with = without.clone();
    with.put("lakefile.lean", Entry::File(b"import Lake\n".to_vec()));
    let load = |files: &Shifting| {
        Workspace::load(
            files,
            |dir| files.1.subtree(dir),
            &toolchain(),
            &BTreeMap::new(),
        )
    };
    // Appearing after the first listing: the loader never lists the root
    // again, so it neither sees it nor reads it as a source.
    let shifting = Shifting(without.clone(), with.clone(), std::cell::Cell::new(0));
    let workspace = load(&shifting).unwrap();
    assert_eq!(shifting.2.get(), 1);
    assert!(workspace.loose().is_empty());
    // Present in that one listing: Lake would load it, so the load refuses.
    let shifting = Shifting(with, without, std::cell::Cell::new(0));
    assert!(matches!(load(&shifting), Err(LoadError::LeanConfig(_))));
    assert_eq!(shifting.2.get(), 1);
}

#[test]
fn each_import_of_a_name_shares_its_one_resolution() {
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", "import P.Q\n"),
        ("src/G/M.lean", "import P.Q\n"),
        (".lake/packages/p/P/Q.lean", ""),
        (".lake/packages/p/P/q.lean", ""),
    ]);
    let workspace = tree.load().unwrap();
    let graph = Graph::of(&workspace).unwrap();
    let [first, second] = graph.dangling() else {
        panic!("two imports of one ambiguous name");
    };
    assert!(std::rc::Rc::ptr_eq(&first.resolution, &second.resolution));
    assert!(std::rc::Rc::ptr_eq(
        &first.resolution,
        &workspace.resolutions()[&name("P.Q")]
    ));
}

#[test]
fn a_root_lean_configuration_is_refused() {
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lakefile.lean", "import Lake\n"),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    assert!(matches!(refused(&tree), LoadError::LeanConfig(_)));
}

#[test]
fn no_source_directory_leaves_its_package() {
    let escape = "name = \"q\"\n[[lean_lib]]\nname = \"Q\"\nsrcDir = \"../p\"\n";
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        (".lake/packages/p/lakefile.toml", escape),
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    assert!(matches!(
        refused(&tree),
        LoadError::Lake(path, LakeError::Path(_)) if path == Path::new(".lake/packages/p/lakefile.toml")
    ));
    let workspace = "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"src/../..\"\n";
    assert!(matches!(
        Lakefile::parse(workspace),
        Err(LakeError::Path(_))
    ));
    let stand_in: toml::Table = "name = \"u\"\n[[lean_lib]]\nname = \"U\"\nsrcDir = \"..\"\n"
        .parse()
        .unwrap();
    assert!(matches!(
        StandIn::new(&"0".repeat(64), &stand_in),
        Err(LakeError::Path(_))
    ));
}

#[test]
fn a_checkout_must_be_detached_at_its_commit() {
    let manifest = manifest();
    let base = || {
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            ("src/A.lean", ""),
        ])
    };
    let head = |text: &str| {
        let mut tree = base();
        tree.put(
            ".lake/packages/p/.git/HEAD",
            Entry::File(text.as_bytes().to_vec()),
        );
        tree.load()
    };
    assert!(head(&format!("{REV}\n")).is_ok());
    let other = "f".repeat(40);
    for (text, expected) in [
        (format!("{other}\n"), Head::Commit(other)),
        ("ref: refs/heads/main\n".to_owned(), Head::Symbolic),
        ("main\n".to_owned(), Head::Malformed),
    ] {
        assert!(
            matches!(head(&text), Err(LoadError::Revision { head, .. }) if head == expected),
            "{text}"
        );
    }
    // No `.git`, and a `.git` file pointing elsewhere: not followed.
    assert!(matches!(
        base().load(),
        Err(LoadError::Revision {
            head: Head::Missing,
            ..
        })
    ));
    let mut tree = base();
    tree.put(
        ".lake/packages/p/.git",
        Entry::File(b"gitdir: ../../.git/modules/p\n".to_vec()),
    );
    assert!(matches!(
        tree.load(),
        Err(LoadError::Revision {
            head: Head::Pointer,
            ..
        })
    ));
    // A `.git` Git would look past, to the workspace's own repository.
    let mut tree = base();
    tree.put(
        ".lake/packages/p/.git/HEAD",
        Entry::File(format!("{REV}\n").into_bytes()),
    );
    let _ = tree.0.remove(".lake/packages/p/.git/objects");
    assert!(matches!(
        tree.load(),
        Err(LoadError::Revision {
            head: Head::Unrepository,
            ..
        })
    ));
}

#[test]
fn the_toolchain_must_have_the_supported_layout() {
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
    ]);
    let flat = Tree::new(&[("Init.lean", ""), ("Lake.lean", "")]);
    let refused = Workspace::load(&tree, |dir| tree.subtree(dir), &flat, &BTreeMap::new());
    assert!(
        matches!(refused, Err(LoadError::Toolchain(path)) if path == Path::new("<toolchain>/lake"))
    );
}
#[test]
fn a_link_an_import_could_name_in_a_package_root_is_refused() {
    // Lake would follow it; what it imports, or holds below it, is not
    // established. A link no import can name is passed over.
    let manifest = manifest();
    let base = || {
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/A.lean", "import P\n"),
            (".lake/packages/p/P.lean", ""),
        ])
    };
    for link in [".lake/packages/p/Q.lean", ".lake/packages/p/Sub"] {
        let mut tree = base();
        tree.link(link);
        assert!(
            matches!(refused(&tree), LoadError::Symlink(path) if path == Path::new(link)),
            "{link}"
        );
    }
    let mut tree = base();
    tree.link(".lake/packages/p/README.md");
    tree.link(".lake/packages/p/.lake");
    assert!(tree.load().is_ok());
    // The package's root itself is never a link.
    let mut tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        ("src/A.lean", "import P\n"),
    ]);
    tree.link(".lake/packages/p");
    assert!(matches!(refused(&tree), LoadError::Symlink(_)));
}
#[test]
fn lakes_own_directories_are_the_defaults_and_hide_nothing() {
    // Another packages directory, or Lake directory, is refused, never
    // modelled.
    let lakefile = requiring(&[]);
    for (key, value) in [("packagesDir", "vendor"), ("lakeDir", "build")] {
        let manifest =
            format!("{{\"version\": \"1.2.0\", \"{key}\": \"{value}\", \"packages\": []}}");
        let tree = Tree::new(&[
            ("lakefile.toml", &lakefile),
            ("lake-manifest.json", &manifest),
            ("src/A.lean", ""),
        ]);
        assert!(
            matches!(
                refused(&tree),
                LoadError::Lake(_, LakeError::Unsupported(_))
            ),
            "{key}"
        );
    }
    // The walk skips Lake's directory, so no source directory lies there.
    let lakefile = "name = \"W\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \".lake/src\"\n";
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest_of(&[])),
        (".lake/src/A.lean", ""),
    ]);
    assert!(matches!(
        refused(&tree),
        LoadError::Lake(_, LakeError::Path(_))
    ));
}

#[test]
fn names_outside_ascii_resolve_by_their_spelling() {
    // Paths and keys come from the name itself, never from what a
    // diagnostic shows of it.
    let lakefile = "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"W\"\nsrcDir = \"src\"\n\
        globs = [\"A\", \"ℕ.*\", \"\u{1d49c}.*\"]\n";
    let manifest = manifest();
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        (
            "src/A.lean",
            "import ℕ\nimport \u{1d49c}.\u{3a1}\nimport \u{1f00}\n",
        ),
        ("src/ℕ.lean", ""),
        ("src/\u{1d49c}/\u{3a1}.lean", ""),
    ]);
    let workspace = tree.load().unwrap();
    let sources: Vec<(&str, &str)> = workspace
        .modules()
        .iter()
        .map(|(name, source)| (name.as_str(), source.path.as_str()))
        .collect();
    assert_eq!(
        sources,
        [
            ("A", "src/A.lean"),
            ("ℕ", "src/ℕ.lean"),
            ("\u{1d49c}.\u{3a1}", "src/\u{1d49c}/\u{3a1}.lean"),
        ]
    );
    let resolution = |module: &str| (*workspace.resolutions()[&name(module)]).clone();
    assert_eq!(resolution("ℕ"), Resolution::Resolved(Origin::Workspace));
    assert_eq!(
        resolution("\u{1d49c}.\u{3a1}"),
        Resolution::Resolved(Origin::Workspace)
    );
    assert_eq!(resolution("\u{1f00}"), Resolution::Unknown);
    let graph = Graph::of(&workspace).unwrap();
    let natural = graph.module(&name("ℕ")).unwrap();
    assert_eq!(graph.label(natural).unwrap(), "\\u{2115}");
}

#[test]
fn a_name_is_found_under_case_folding_and_an_alias_refused() {
    let listing = [
        (OsString::from("Q.lean"), Kind::File),
        (OsString::from("R"), Kind::Directory),
    ];
    assert_eq!(find(&listing, "d", "Q.lean").unwrap(), Some(Kind::File));
    assert_eq!(find(&listing, "d", "R").unwrap(), Some(Kind::Directory));
    for other in ["Q.lean ", "Q", "S"] {
        assert_eq!(find(&listing, "d", other).unwrap(), None, "{other}");
    }
    // Another spelling of a stored name is what a case-insensitive file
    // system opens: refused, naming the entry stored.
    for folded in ["q.lean", "Q.LEAN", "r"] {
        assert!(
            matches!(find(&listing, "d", folded), Err(LoadError::Alias(path, name)) if path.starts_with("d") && name == folded),
            "{folded}"
        );
    }
}

#[test]
fn only_where_lake_reads_are_links_and_special_files_refused() {
    let manifest = manifest();
    let base = |lakefile: &'static str, source: (&'static str, &'static str)| {
        Tree::new(&[
            ("lakefile.toml", lakefile),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            source,
            ("docs/notes.lean", ""),
        ])
    };
    // Outside every source directory and the way to one: skipped, never
    // listed or read.
    let mut tree = base(LAKEFILE, ("src/A.lean", ""));
    tree.link("docs/src");
    tree.special("docs/s.lean");
    let workspace = tree.load().unwrap();
    assert_eq!(
        workspace.loose().keys().collect::<Vec<_>>(),
        ["docs/notes.lean"]
    );
    // Below a source directory, refused.
    let mut tree = base(LAKEFILE, ("src/A.lean", ""));
    tree.link("src/docs");
    assert!(matches!(refused(&tree), LoadError::Symlink(_)));
    // On the way to one, refused.
    let lakefile =
        "name = \"W\"\n[[require]]\nname = \"p\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"a/src\"\n";
    let mut tree = base(lakefile, ("docs/src/A.lean", ""));
    tree.link("a");
    assert!(matches!(refused(&tree), LoadError::Symlink(_)));
}

#[test]
fn claims_come_first_and_a_claimant_without_its_file_is_unknown() {
    // The workspace claims `A.Gone` and holds no file for it, which p holds
    // unclaimed; nothing local claims `Std`, though the workspace holds a
    // file of that name; p and q both claim `P.Two`, which p alone holds.
    let lakefile = requiring(&["p", "q"]);
    let manifest = manifest_of(&["p", "q"]);
    let tree = Tree::new(&[
        ("lakefile.toml", &lakefile),
        ("lake-manifest.json", &manifest),
        ("src/A.lean", "import A.Gone\nimport Std\nimport P.Two\n"),
        ("src/Std.lean", ""),
        PINNED,
        PINNED_HEAD,
        (".lake/packages/p/A/Gone.lean", ""),
        (".lake/packages/p/P/Two.lean", ""),
        (
            ".lake/packages/q/lakefile.toml",
            "name = \"q\"\n[[lean_lib]]\nname = \"P\"\nsrcDir = \"src\"\n",
        ),
        (".lake/packages/q/src/Q.lean", ""),
    ])
    .checked_out("q");
    let workspace = tree.load().unwrap();
    let resolution = |module: &str| (*workspace.resolutions()[&name(module)]).clone();
    // Lake builds the claimant's missing file and fails: no fall-through.
    assert_eq!(resolution("A.Gone"), Resolution::Unknown);
    // No claimant: Lean takes the name from its search path.
    assert_eq!(resolution("Std"), Resolution::Resolved(Origin::Core));
    assert!(workspace.loose().contains_key("src/Std.lean"));
    // Two claimants: Lake fetches both, each from its own file, held or not.
    assert_eq!(
        resolution("P.Two"),
        Resolution::Ambiguous(vec![
            ".lake/packages/p/P/Two.lean".to_owned(),
            ".lake/packages/q/src/P/Two.lean".to_owned()
        ])
    );
}

#[test]
fn the_packages_loaded_are_the_closure_of_require() {
    // The root requires p, and p requires q.
    let config = ".lake/packages/p/lakefile.toml";
    let through = "name = \"p\"\n[[require]]\nname = \"q\"\n[[lean_lib]]\nname = \"P\"\n";
    let base = |root: &str, manifest: &str, p: &str| {
        Tree::new(&[
            ("lakefile.toml", root),
            ("lake-manifest.json", manifest),
            (config, p),
            (
                ".lake/packages/q/lakefile.toml",
                "name = \"q\"\n[[lean_lib]]\nname = \"Q\"\n",
            ),
            (".lake/packages/q/Q.lean", ""),
            ("src/A.lean", "import Q\n"),
        ])
        .checked_out("p")
        .checked_out("q")
    };
    let both = manifest_of(&["p", "q"]);
    let workspace = base(LAKEFILE, &both, through).load().unwrap();
    assert_eq!(
        *workspace.resolutions()[&name("Q")],
        Resolution::Resolved(Origin::Package("q".to_owned()))
    );
    // Pinned, but nothing requires it: Lake never loads it.
    assert!(matches!(
        refused(&base(LAKEFILE, &both, PINNED.1)),
        LoadError::Unrequired(package) if package == "q"
    ));
    // Required, but not pinned, from the root or from a package.
    assert!(matches!(
        refused(&base(LAKEFILE, &manifest(), through)),
        LoadError::Unpinned(package) if package == "q"
    ));
    assert!(matches!(
        refused(&base(&requiring(&["p", "r"]), &both, through)),
        LoadError::Unpinned(package) if package == "r"
    ));
    // A package's require that would move a checkout.
    let moved = "name = \"p\"\n[[require]]\nname = \"q\"\npath = \"../q\"\n";
    assert!(matches!(
        refused(&base(LAKEFILE, &both, moved)),
        LoadError::Lake(path, LakeError::Unsupported(_)) if path == Path::new(config)
    ));
    // A pin under the root's own name, which Lake resolves to the root.
    assert!(matches!(
        refused(&base(LAKEFILE, &manifest_of(&["p", "q", "W"]), through)),
        LoadError::Lake(path, LakeError::Duplicate(_)) if path == Path::new("lake-manifest.json")
    ));
}

#[test]
fn package_overrides_are_refused_wherever_lake_would_read_them() {
    let manifest = manifest();
    let base = || {
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/A.lean", ""),
        ])
    };
    let overrides = |name: &str| {
        let mut tree = base();
        tree.put(&format!(".lake/{name}"), Entry::File(b"{}".to_vec()));
        tree
    };
    assert!(matches!(
        refused(&overrides("package-overrides.json")),
        LoadError::Overrides(path) if path == Path::new(".lake/package-overrides.json")
    ));
    // Under a spelling a case-insensitive file system opens for it.
    assert!(matches!(
        refused(&overrides("Package-Overrides.json")),
        LoadError::Alias(path, _) if path == Path::new(".lake/Package-Overrides.json")
    ));
    // Behind a link, which the opener of Lake's directory resolves.
    let behind = overrides("package-overrides.json")
        .subtree(".lake")
        .unwrap();
    let mut tree = base();
    tree.link(".lake");
    let refused = Workspace::load(
        &tree,
        |_| Ok(behind.clone()),
        &toolchain(),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(
        matches!(&refused, LoadError::Overrides(path) if path == Path::new(".lake/package-overrides.json")),
        "{refused}"
    );
}

#[test]
fn nested_source_directories_are_refused() {
    let manifest = manifest();
    let lakefile = "name = \"W\"\n[[require]]\nname = \"p\"\n\
        [[lean_lib]]\nname = \"A\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"B\"\nsrcDir = \"src/b\"\n";
    let tree = Tree::new(&[
        ("lakefile.toml", lakefile),
        ("lake-manifest.json", &manifest),
        PINNED,
        PINNED_HEAD,
        ("src/A.lean", ""),
        ("src/b/B.lean", ""),
    ]);
    assert!(matches!(
        refused(&tree),
        LoadError::Nested(outer, inner) if outer == Path::new("src") && inner == Path::new("src/b")
    ));
    // A package's root encloses every other directory of it.
    let config =
        "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n[[lean_lib]]\nname = \"Q\"\nsrcDir = \"q\"\n";
    let tree = Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        (".lake/packages/p/lakefile.toml", config),
        PINNED_HEAD,
        (".lake/packages/p/q/Q.lean", ""),
        ("src/A.lean", ""),
    ]);
    let refused = refused(&tree);
    assert!(
        matches!(&refused, LoadError::Nested(outer, inner)
            if outer == Path::new(".lake/packages/p") && inner == Path::new(".lake/packages/p/q")),
        "{refused:?}"
    );
}

#[test]
fn a_package_source_directory_is_found_under_the_folding_rule() {
    let manifest = manifest();
    let config = "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nsrcDir = \"Src\"\n";
    let tree = Folding(Tree::new(&[
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", &manifest),
        (".lake/packages/p/lakefile.toml", config),
        PINNED_HEAD,
        (".lake/packages/p/src/P.lean", ""),
        ("src/A.lean", "import P\n"),
    ]));
    let refused = Workspace::load(
        &tree,
        |dir| tree.0.subtree(dir).map(Folding),
        &toolchain(),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(
        matches!(&refused, LoadError::Alias(path, name) if path == Path::new(".lake/packages/p/src") && name == "Src"),
        "{refused}"
    );
}

#[test]
fn an_error_names_its_path_from_the_workspace_once() {
    let manifest = manifest();
    let base = || {
        Tree::new(&[
            ("lakefile.toml", LAKEFILE),
            ("lake-manifest.json", &manifest),
            PINNED,
            PINNED_HEAD,
            ("src/A.lean", "import P\n"),
        ])
    };
    let not_utf8 = |path: &str| {
        let mut tree = base();
        tree.put(path, Entry::File(vec![0xff]));
        refused(&tree)
    };
    // The workspace's own file, and a package's, read below Lake's directory.
    for path in ["src/G/X.lean", ".lake/packages/p/P.lean"] {
        let refused = not_utf8(path);
        assert!(
            matches!(&refused, LoadError::NotUtf8(at) if at == Path::new(path)),
            "{refused}"
        );
    }
    // A package's configuration.
    let refused = not_utf8(".lake/packages/p/lakefile.toml");
    assert!(
        matches!(&refused, LoadError::NotUtf8(at) if at == Path::new(".lake/packages/p/lakefile.toml")),
        "{refused}"
    );
    // The toolchain's, below `<toolchain>`.
    let mut toolchain = toolchain();
    toolchain.link("Lean/Link.lean");
    let tree = base();
    let refused =
        Workspace::load(&tree, |dir| tree.subtree(dir), &toolchain, &BTreeMap::new()).unwrap_err();
    assert!(
        matches!(&refused, LoadError::Symlink(at) if at == Path::new("<toolchain>/Lean/Link.lean")),
        "{refused}"
    );
}

fn component() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec!["A", "B", "C"])
}

pub(super) fn module_name() -> impl Strategy<Value = String> {
    prop::collection::vec(component(), 1..4).prop_map(|parts| parts.join("."))
}

pub(super) fn glob() -> impl Strategy<Value = String> {
    (module_name(), prop::sample::select(vec!["", ".*", ".+"]))
        .prop_map(|(stem, suffix)| format!("{stem}{suffix}"))
}

proptest! {
    #[test]
    fn the_claim_index_agrees_with_the_claim_rule(
        libraries in prop::collection::vec(
            (
                prop::collection::vec(module_name(), 0..3),
                prop::option::of(prop::collection::vec(glob(), 0..3)),
                prop::sample::select(vec!["x", "y"]),
            ),
            1..5,
        ),
        probes in prop::collection::vec(module_name(), 1..12),
    ) {
        let mut text = String::from("name = \"W\"\n");
        for (index, (roots, globs, src)) in libraries.iter().enumerate() {
            let list = |items: &[String]| {
                items.iter().map(|item| format!("\"{item}\"")).collect::<Vec<_>>().join(", ")
            };
            let _ = writeln!(text, "[[lean_lib]]\nname = \"L{index}\"\nsrcDir = \"{src}\"\nroots = [{}]", list(roots));
            if let Some(globs) = globs {
                let _ = writeln!(text, "globs = [{}]", list(globs));
            }
        }
        let lakefile = Lakefile::parse(&text).unwrap();
        for probe in &probes {
            let module = name(probe);
            for src in ["x", "y"] {
                let dir = super::lake::RelDir::new(src).unwrap();
                let claimed = lakefile
                    .libraries()
                    .iter()
                    .any(|lib| lib.src_dir == dir && lib.claims(&module));
                prop_assert_eq!(lakefile.claims(&dir, &module.components().collect::<Vec<_>>()), claimed);
                let built = lakefile.libraries().iter().any(|lib| {
                    lib.src_dir == dir && lib.globs.iter().any(|glob| glob.matches(&module))
                });
                prop_assert_eq!(lakefile.builds(&dir, &module.components().collect::<Vec<_>>()), built);
            }
        }
    }

    #[test]
    fn providers_do_not_depend_on_the_order_roots_come_in(
        (packages, order) in prop::collection::vec(
            (prop::collection::vec(module_name(), 0..4), prop::collection::vec(glob(), 1..3)),
            1..4,
        )
        .prop_flat_map(|packages| {
            let order: Vec<usize> = (0..packages.len()).collect();
            (Just(packages), Just(order).prop_shuffle())
        }),
        probes in prop::collection::vec(module_name(), 1..8),
    ) {
        let list = |items: &[String]| {
            items.iter().map(|item| format!("\"{item}\"")).collect::<Vec<_>>().join(", ")
        };
        let imports = probes.iter().fold(String::new(), |mut text, probe| {
            let _ = writeln!(text, "import {probe}");
            text
        });
        let load = |order: &[usize]| {
            let names: Vec<String> = order.iter().map(|index| format!("k{index}")).collect();
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            let manifest = manifest_of(&names);
            let lakefile = requiring(&names);
            let mut tree = Tree::new(&[
                ("lakefile.toml", &lakefile),
                ("lake-manifest.json", &manifest),
                ("src/A.lean", &imports),
            ]);
            for (index, (held, globs)) in packages.iter().enumerate() {
                let root = format!(".lake/packages/k{index}");
                let config = format!(
                    "name = \"k{index}\"\n[[lean_lib]]\nname = \"L\"\nglobs = [{}]\n",
                    list(globs)
                );
                tree.put(&format!("{root}/lakefile.toml"), Entry::File(config.into_bytes()));
                for module in held {
                    let path = format!("{root}/{}.lean", module.replace('.', "/"));
                    tree.put(&path, Entry::File(Vec::new()));
                }
                tree = tree.checked_out(&format!("k{index}"));
            }
            tree.load().unwrap().resolutions().clone()
        };
        let identity: Vec<usize> = (0..packages.len()).collect();
        prop_assert_eq!(load(&identity), load(&order));
    }
}
