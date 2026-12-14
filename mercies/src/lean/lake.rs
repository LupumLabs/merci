//! The two Lake files that fix where modules come from: `lakefile.toml`
//! (the workspace's libraries) and `lake-manifest.json` (pinned packages).
//!
//! Only the keys that place modules are read, and each is validated. The
//! workspace's own lakefile that declares targets this reader cannot place
//! (executables, external libraries) is refused rather than half-read. A
//! pinned package's `lakefile.toml` is read for its libraries alone
//! ([`Lakefile::dependency`]). A package configured by a `lakefile.lean`,
//! which only Lean evaluates, is read from a [`StandIn`] in the same schema.
//! Every path is relative and holds no `..`, so no `srcDir` leaves its
//! package's directory.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use super::{
    fields::Fields,
    name::{Glob, ModuleName, NameError},
    quote::{DETAIL, SPELLING, quote},
};

/// Largest Lake file read, in bytes.
pub const MAX_LAKE_FILE: u64 = 1 << 20;
/// Lake's directory below the workspace's root, the only one accepted.
pub const LAKE_DIR: &str = ".lake";
/// The packages directory below the workspace's root, the only one accepted.
pub const PACKAGES_DIR: &str = ".lake/packages";

/// Why a Lake file was refused. Every text a Lake file supplies (its keys,
/// names and values are untrusted) is quoted when the error is made, so an
/// error holds only bounded, printable spellings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LakeError {
    /// Not TOML or JSON of the expected shape.
    Syntax(String),
    /// A module, root or glob that is not a module name.
    Name(String, NameError),
    /// A path that is absolute, climbs with `..`, or is otherwise unsafe.
    Path(String),
    /// A table this reader does not place.
    Unsupported(String),
    /// A package that is not a pinned Git checkout.
    Package(String),
    /// Two libraries or two packages share a name.
    Duplicate(String),
}

impl fmt::Display for LakeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(detail) => write!(f, "malformed Lake file: {detail}"),
            Self::Name(at, error) => write!(f, "{at}: {error}"),
            Self::Path(path) => write!(f, "unsafe Lake path: `{path}`"),
            Self::Unsupported(table) => write!(f, "unsupported Lake table: {table}"),
            Self::Package(detail) => write!(f, "unsupported Lake package: {detail}"),
            Self::Duplicate(name) => write!(f, "duplicate Lake name: `{name}`"),
        }
    }
}

/// A Lake file's text, quoted for an error.
fn spelling(text: &str) -> String {
    quote(text, SPELLING)
}

/// A refusal of the Lake file's shape, its message quoted.
fn syntax(message: impl AsRef<str>) -> LakeError {
    LakeError::Syntax(quote(message.as_ref(), DETAIL))
}

impl std::error::Error for LakeError {}

/// A relative directory with no `..`, no empty or `.` components beyond a
/// lone `.`, and no backslash or colon: nothing a `Path::join` on any
/// platform reads as a root, a drive or a share.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelDir(String);

impl RelDir {
    /// Validates and normalizes (`./a/` becomes `a`, `.` stays `.`).
    ///
    /// # Errors
    ///
    /// When the path is absolute or contains `..`, `\`, `:`, or an empty
    /// component.
    pub fn new(path: &str) -> Result<Self, LakeError> {
        let parts: Vec<&str> = path
            .trim_end_matches('/')
            .split('/')
            .filter(|part| *part != ".")
            .collect();
        let safe = !path.starts_with('/')
            && !path.contains(['\\', ':'])
            && parts.iter().all(|part| !part.is_empty() && *part != "..");
        if !safe {
            return Err(LakeError::Path(spelling(path)));
        }
        Ok(Self(if parts.is_empty() {
            ".".to_owned()
        } else {
            parts.join("/")
        }))
    }

    /// The normalized spelling.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// `self/other`, normalized.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self.0.as_str(), other.0.as_str()) {
            (".", _) => other.clone(),
            (_, ".") => self.clone(),
            (left, right) => Self(format!("{left}/{right}")),
        }
    }
}

/// One `[[lean_lib]]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    /// The target name.
    pub name: String,
    /// Source directory, relative to the workspace.
    pub src_dir: RelDir,
    /// Root modules; Lake defaults them to the library name.
    pub roots: Vec<ModuleName>,
    /// Module globs; Lake defaults them to the roots.
    pub globs: Vec<Glob>,
}

impl Library {
    /// Whether Lake builds `module` as part of this library
    /// (`LeanLibConfig.isBuildableModule`): a glob matches it, or it lies
    /// under a root that a glob matches.
    #[must_use]
    pub fn claims(&self, module: &ModuleName) -> bool {
        self.globs.iter().any(|glob| glob.matches(module))
            || self.roots.iter().any(|root| {
                module.is_within(root) && self.globs.iter().any(|glob| glob.matches(root))
            })
    }

    /// The modules this library presents as entry points: its roots and the
    /// stems of its exact and `.*` globs.
    pub fn anchors(&self) -> impl Iterator<Item = &ModuleName> {
        self.roots
            .iter()
            .chain(self.globs.iter().filter_map(|glob| match glob {
                Glob::One(name) | Glob::AndSubmodules(name) => Some(name),
                Glob::Submodules(_) => None,
            }))
    }
}

/// The parts of `lakefile.toml` that place modules. Built only by
/// [`Lakefile::parse`] and [`Lakefile::dependency`], so its indexes always
/// match its libraries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lakefile {
    name: String,
    libraries: Vec<Library>,
    /// The packages it requires, by name.
    requires: Vec<String>,
    /// What the libraries on each source directory claim there: their globs
    /// and matched roots.
    claims: BTreeMap<RelDir, Claims>,
    /// What a library's default build compiles from each source directory:
    /// the globs of the libraries on it.
    builds: BTreeMap<RelDir, Claims>,
    /// The same, each stem under [`fold`].
    folded: BTreeMap<RelDir, Claims>,
}

/// The one case folding names are compared under where a file system may
/// fold them.
#[must_use]
pub fn fold(name: &str) -> String {
    name.to_lowercase()
}

/// The glob stems (and, for claims, the roots a glob of their own library
/// matches) of some libraries, keyed by components joined with `/`, which no
/// component holds: whether they claim a name follows from its prefixes
/// alone, whatever the number of libraries and globs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Claims {
    /// `Glob::One`: exactly the name.
    one: BTreeSet<String>,
    /// `Glob::AndSubmodules` and matched roots: the name and below.
    within: BTreeSet<String>,
    /// `Glob::Submodules`: strictly below the name.
    below: BTreeSet<String>,
}

fn key(components: &[&str]) -> String {
    components.join("/")
}

fn name_key(name: &ModuleName) -> String {
    key(&name.components().collect::<Vec<_>>())
}

impl Claims {
    fn add_glob(&mut self, glob: &Glob) {
        let _ = match glob {
            Glob::One(name) => self.one.insert(name_key(name)),
            Glob::AndSubmodules(name) => self.within.insert(name_key(name)),
            Glob::Submodules(name) => self.below.insert(name_key(name)),
        };
    }

    /// Whether a glob matches the name of `components`, or it lies within a
    /// matched root.
    fn covers(&self, components: &[&str]) -> bool {
        let mut prefix = String::new();
        for (index, component) in components.iter().enumerate() {
            if index > 0 {
                prefix.push('/');
            }
            prefix.push_str(component);
            let last = index + 1 == components.len();
            if self.within.contains(&prefix)
                || (!last && self.below.contains(&prefix))
                || (last && self.one.contains(&prefix))
            {
                return true;
            }
        }
        false
    }

    /// Whether a `.*` or `.+` glob stem is the directory of `components` or
    /// one of its ancestors: Lake's glob walk enters that directory and
    /// takes every `.lean` file below it, whatever its name.
    fn walked(&self, components: &[&str]) -> bool {
        (1..=components.len()).any(|end| {
            let prefix = key(&components[..end]);
            self.within.contains(&prefix) || self.below.contains(&prefix)
        })
    }
}

/// Top-level keys that do not move where modules come from.
const INERT_KEYS: [&str; 5] = [
    "defaultTargets",
    "version",
    "leanOptions",
    "moreLeanArgs",
    "testDriver",
];

/// Keys of a `require` table that do not move where modules come from: the
/// manifest pins each package, and its checkout is checked against the pin.
const INERT_REQUIRE_KEYS: [&str; 5] = ["git", "rev", "subDir", "scope", "version"];

/// The name each `require` table of `raw` requires. A path dependency, a
/// `source` table, `options` (which a Lean configuration may read) and a
/// `git` table are refused: the trees this reader checks use none of them.
fn requires(raw: &[&toml::Table], reading: Reading) -> Result<Vec<String>, LakeError> {
    let mut names: Vec<String> = Vec::with_capacity(raw.len());
    for table in raw {
        let mut fields = Fields::new("require", table);
        let name = fields.required("name").map_err(syntax)?;
        if !package_name(name) {
            return Err(LakeError::Package(format!(
                "unsafe name `{}`",
                spelling(name)
            )));
        }
        let at = |key: &str| format!("require {}: {}", spelling(name), spelling(key));
        for key in ["path", "source", "options"] {
            if table.contains_key(key) {
                return Err(LakeError::Unsupported(at(key)));
            }
        }
        if table.get("git").is_some_and(|git| !git.is_str()) {
            return Err(LakeError::Unsupported(at("git")));
        }
        for key in INERT_REQUIRE_KEYS {
            fields.skip(key);
        }
        if let (Reading::Workspace, Some(key)) = (reading, fields.unread()) {
            return Err(LakeError::Unsupported(at(key)));
        }
        // Lake keeps the last of two requires of one name; neither is
        // modelled.
        if names.iter().any(|held| held == name) {
            return Err(LakeError::Duplicate(spelling(name)));
        }
        names.push(name.to_owned());
    }
    Ok(names)
}

/// Whose lakefile is read: the workspace's own or a stand-in, every key
/// accounted for, or a pinned package's, for its libraries alone.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Workspace,
    Dependency,
}

/// Library keys that do not move where modules come from.
const INERT_LIBRARY_KEYS: [&str; 4] = [
    "leanOptions",
    "moreLeanArgs",
    "precompileModules",
    "defaultFacets",
];

impl Lakefile {
    /// Parses and validates the workspace's `lakefile.toml`: every key is
    /// read or known not to move where modules come from.
    ///
    /// # Errors
    ///
    /// On malformed TOML, an unsupported key or target table, a bad name or
    /// path, or a duplicate library.
    pub fn parse(text: &str) -> Result<Self, LakeError> {
        Self::read(text, Reading::Workspace)
    }

    /// Parses a pinned package's `lakefile.toml` for what places its
    /// modules: the package's `srcDir` and each library's name, `srcDir`,
    /// roots and globs. Every other key and target table is passed over,
    /// since none of them moves a module.
    ///
    /// # Errors
    ///
    /// On malformed TOML, or a name, path, root or glob this reader cannot
    /// read as Lake does.
    pub fn dependency(text: &str) -> Result<Self, LakeError> {
        Self::read(text, Reading::Dependency)
    }

    fn read(text: &str, reading: Reading) -> Result<Self, LakeError> {
        // The parser's message without its excerpt of the source, which
        // would copy a whole line.
        let table: toml::Table = text.parse().map_err(|error: toml::de::Error| {
            let at = error.span().map_or(0, |span| span.start);
            syntax(format!("byte {at}: {}", error.message()))
        })?;
        Self::table(&table, reading)
    }

    fn table(table: &toml::Table, reading: Reading) -> Result<Self, LakeError> {
        let mut top = Fields::new("lakefile", table);
        let name = top.required("name").map_err(syntax)?.to_owned();
        // A package-level `srcDir` moves every library; no tree this reader
        // checks sets one, so it is refused rather than modelled.
        if table.contains_key("srcDir") {
            return Err(LakeError::Unsupported(spelling("srcDir")));
        }
        let raw_libraries = top.tables("lean_lib").map_err(syntax)?;
        let requires = requires(&top.tables("require").map_err(syntax)?, reading)?;
        // Lake refuses a package that requires itself.
        if requires.contains(&name) {
            return Err(LakeError::Duplicate(spelling(&name)));
        }
        for key in INERT_KEYS {
            top.skip(key);
        }
        if let (Reading::Workspace, Some(key)) = (reading, top.unread()) {
            return Err(LakeError::Unsupported(spelling(key)));
        }
        let mut names = BTreeSet::new();
        let mut libraries = Vec::with_capacity(raw_libraries.len());
        for raw in raw_libraries {
            libraries.push(Self::library(raw, &mut names, reading)?);
        }
        let mut claims: BTreeMap<RelDir, Claims> = BTreeMap::new();
        let mut builds: BTreeMap<RelDir, Claims> = BTreeMap::new();
        let mut folded: BTreeMap<RelDir, Claims> = BTreeMap::new();
        for library in &libraries {
            let mut own = Claims::default();
            for glob in &library.globs {
                own.add_glob(glob);
                builds
                    .entry(library.src_dir.clone())
                    .or_default()
                    .add_glob(glob);
                let held = folded.entry(library.src_dir.clone()).or_default();
                let _ = match glob {
                    Glob::One(name) => held.one.insert(fold(&name_key(name))),
                    Glob::AndSubmodules(name) => held.within.insert(fold(&name_key(name))),
                    Glob::Submodules(name) => held.below.insert(fold(&name_key(name))),
                };
            }
            // A root claims what lies within it once a glob of its own
            // library matches it.
            let held = claims.entry(library.src_dir.clone()).or_default();
            for root in &library.roots {
                if own.covers(&root.components().collect::<Vec<_>>()) {
                    let _ = held.within.insert(name_key(root));
                }
            }
            held.one.extend(own.one);
            held.within.extend(own.within);
            held.below.extend(own.below);
        }
        Ok(Self {
            name,
            libraries,
            requires,
            claims,
            builds,
            folded,
        })
    }

    fn library(
        raw: &toml::Table,
        names: &mut BTreeSet<String>,
        reading: Reading,
    ) -> Result<Library, LakeError> {
        let mut fields = Fields::new("lean_lib", raw);
        let name = fields.required("name").map_err(syntax)?.to_owned();
        if !names.insert(name.clone()) {
            return Err(LakeError::Duplicate(spelling(&name)));
        }
        let at = |what: &str| format!("lean_lib {}: {}", spelling(&name), spelling(what));
        let src_dir = RelDir::new(fields.string("srcDir").map_err(syntax)?.unwrap_or("."))?;
        let roots: Vec<ModuleName> = match fields.strings("roots").map_err(syntax)? {
            None => {
                vec![ModuleName::new(&name).map_err(|error| LakeError::Name(at("name"), error))?]
            }
            Some(roots) => roots
                .into_iter()
                .map(|root| ModuleName::new(root).map_err(|error| LakeError::Name(at(root), error)))
                .collect::<Result<_, _>>()?,
        };
        let globs = match fields.strings("globs").map_err(syntax)? {
            None => roots.iter().cloned().map(Glob::One).collect(),
            Some(globs) => globs
                .into_iter()
                .map(|glob| Glob::new(glob).map_err(|error| LakeError::Name(at(glob), error)))
                .collect::<Result<_, _>>()?,
        };
        for key in INERT_LIBRARY_KEYS {
            fields.skip(key);
        }
        if let (Reading::Workspace, Some(key)) = (reading, fields.unread()) {
            return Err(LakeError::Unsupported(at(key)));
        }
        Ok(Library {
            name,
            src_dir,
            roots,
            globs,
        })
    }
}

impl Lakefile {
    /// The package name.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The libraries, in declaration order.
    #[must_use]
    pub fn libraries(&self) -> &[Library] {
        &self.libraries
    }

    /// The packages it requires, by name, in declaration order.
    #[must_use]
    pub fn requires(&self) -> &[String] {
        &self.requires
    }

    /// Whether a library on `src` claims the name whose components are
    /// `components`, each taken whole (`isBuildableModule`): Lake names a
    /// module after its path, so a file `A/B.C.lean` is `A.«B.C»` to it,
    /// never `A.B.C`.
    #[must_use]
    pub fn claims(&self, src: &RelDir, components: &[&str]) -> bool {
        self.claims
            .get(src)
            .is_some_and(|claims| claims.covers(components))
    }

    /// Whether a library on `src` builds, by default, the file whose path
    /// below `src` has the components `components` (its name, each taken
    /// whole): one of its globs matches that name. Lake compiles such a file
    /// whether or not anything imports it, and whatever library an import
    /// of the name resolves to.
    #[must_use]
    pub fn builds(&self, src: &RelDir, components: &[&str]) -> bool {
        self.builds
            .get(src)
            .is_some_and(|claims| claims.covers(components))
    }

    /// Whether the default build of a library on `src` walks the directory
    /// whose path below `src` has the components `components`, so that
    /// every `.lean` file below it is a module, hidden or not.
    #[must_use]
    pub fn walks(&self, src: &RelDir, components: &[&str]) -> bool {
        self.builds
            .get(src)
            .is_some_and(|claims| claims.walked(components))
    }

    /// Whether a library on `src` builds the file of `components` under
    /// its spelling or, on a case-insensitive file system, under another:
    /// [`Lakefile::builds`] with each name under [`fold`].
    #[must_use]
    pub fn builds_folded(&self, src: &RelDir, components: &[&str]) -> bool {
        let components: Vec<String> = components.iter().map(|name| fold(name)).collect();
        let components: Vec<&str> = components.iter().map(String::as_str).collect();
        self.folded
            .get(src)
            .is_some_and(|claims| claims.covers(&components))
    }

    /// Whether the default build of a library on `src` walks the directory
    /// of `components` under any spelling a file system folds to it:
    /// [`Lakefile::walks`] with each name under [`fold`].
    #[must_use]
    pub fn walks_folded(&self, src: &RelDir, components: &[&str]) -> bool {
        let components: Vec<String> = components.iter().map(|name| fold(name)).collect();
        let components: Vec<&str> = components.iter().map(String::as_str).collect();
        self.folded
            .get(src)
            .is_some_and(|claims| claims.walked(&components))
    }
}

/// A pinned package's libraries, declared by a policy for its `lakefile.lean`.
///
/// That file is never evaluated. The stand-in is in Lake's `lakefile.toml`
/// schema, bound to the SHA-256 of the bytes it stands in for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandIn {
    sha256: String,
    lakefile: Lakefile,
}

impl StandIn {
    /// The stand-in bound to `sha256`, 64 lowercase hex digits, whose
    /// libraries `table` declares, read as [`Lakefile::parse`] reads the
    /// workspace's own lakefile.
    ///
    /// # Errors
    ///
    /// When `sha256` is not such a digest ([`LakeError::Syntax`]), or as
    /// [`Lakefile::parse`].
    pub fn new(sha256: &str, table: &toml::Table) -> Result<Self, LakeError> {
        if sha256.len() != 64
            || !sha256
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(syntax("sha256 must be 64 lowercase hex digits"));
        }
        Ok(Self {
            sha256: sha256.to_owned(),
            lakefile: Lakefile::table(table, Reading::Workspace)?,
        })
    }

    /// The digest of the `lakefile.lean` bytes it stands in for.
    #[must_use]
    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    /// The libraries it declares.
    #[must_use]
    pub const fn lakefile(&self) -> &Lakefile {
        &self.lakefile
    }
}

/// One pinned package of `lake-manifest.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Package {
    /// The package name, also its directory under the packages directory.
    pub name: String,
    /// The pinned commit, 40 lowercase hex digits.
    pub rev: String,
    /// The Lean package inside the checkout, if not at its root.
    pub sub_dir: Option<RelDir>,
    /// Its configuration file below the package's root, as the manifest
    /// records it: with no extension, Lake tries `.lean` then `.toml`.
    pub config_file: Option<RelDir>,
}

impl Package {
    /// The package's checkout, relative to the packages directory.
    #[must_use]
    pub fn checkout(&self) -> RelDir {
        RelDir(self.name.clone())
    }

    /// The package's search root, relative to the packages directory.
    #[must_use]
    pub fn root(&self) -> RelDir {
        let dir = RelDir(self.name.clone());
        self.sub_dir
            .as_ref()
            .map_or_else(|| dir.clone(), |sub| dir.join(sub))
    }
}

/// The parts of `lake-manifest.json` that place packages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    /// Where packages are checked out, relative to the workspace.
    pub packages_dir: RelDir,
    /// The packages, in manifest order.
    pub packages: Vec<Package>,
}

fn package_name(name: &str) -> bool {
    !name.is_empty()
        && name != "."
        && name != ".."
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

fn commit(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// The first key, decoded, that one object of the JSON `text` repeats. Read
/// after `serde_json` accepted `text`, which keeps the last of such keys.
fn repeated_key(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    // The keys of each open object; `None` for an open array.
    let mut open: Vec<Option<BTreeSet<String>>> = Vec::new();
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        match byte {
            b'{' => open.push(Some(BTreeSet::new())),
            b'[' => open.push(None),
            b'}' | b']' => {
                let _ = open.pop();
            }
            b'"' => {
                let start = at;
                at += 1;
                while let Some(&inner) = bytes.get(at) {
                    match inner {
                        b'\\' => at += 2,
                        b'"' => break,
                        _ => at += 1,
                    }
                }
                let string = text.get(start..=at)?;
                if text.get(at + 1..)?.trim_start().starts_with(':')
                    && let Some(Some(keys)) = open.last_mut()
                {
                    let key: String = serde_json::from_str(string).ok()?;
                    if !keys.insert(key.clone()) {
                        return Some(key);
                    }
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

impl Manifest {
    /// Parses and validates `lake-manifest.json`.
    ///
    /// # Errors
    ///
    /// On malformed JSON, a key repeated in one object, a package that is not
    /// a Git checkout pinned to a full commit, an unsafe name or path, or a
    /// duplicate package.
    pub fn parse(text: &str) -> Result<Self, LakeError> {
        let raw: serde_json::Value =
            serde_json::from_str(text).map_err(|error| syntax(error.to_string()))?;
        if let Some(key) = repeated_key(text) {
            return Err(LakeError::Syntax(format!(
                "manifest: key `{}` repeated in one object",
                spelling(&key)
            )));
        }
        let field =
            |value: &'_ serde_json::Value, key: &str| -> Result<Option<String>, LakeError> {
                match value.get(key) {
                    None | Some(serde_json::Value::Null) => Ok(None),
                    Some(serde_json::Value::String(text)) => Ok(Some(text.clone())),
                    Some(_) => Err(syntax(format!("manifest: {key} must be a string"))),
                }
            };
        let version = field(&raw, "version")?.unwrap_or_default();
        if !version.starts_with("1.") {
            return Err(LakeError::Unsupported(format!(
                "manifest version `{}`",
                spelling(&version)
            )));
        }
        // Lake's own directories, which no tree this reader checks moves;
        // absent, Lake takes these defaults (`Manifest.fromJson?`).
        for (key, default) in [("lakeDir", LAKE_DIR), ("packagesDir", PACKAGES_DIR)] {
            let value = field(&raw, key)?;
            if let Some(value) = value.filter(|value| value != default) {
                return Err(LakeError::Unsupported(format!(
                    "manifest {key} `{}`, not `{default}`",
                    spelling(&value)
                )));
            }
        }
        let packages_dir = RelDir::new(PACKAGES_DIR)?;
        let raw_packages = raw
            .get("packages")
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| syntax("manifest: packages must be an array"))?;
        let mut names = BTreeSet::new();
        let mut packages = Vec::with_capacity(raw_packages.len());
        for package in raw_packages {
            let required = |key: &str| {
                field(package, key)?
                    .ok_or_else(|| syntax(format!("manifest package: {key} is required")))
            };
            let (kind, name, rev) = (required("type")?, required("name")?, required("rev")?);
            if kind != "git" {
                return Err(LakeError::Package(format!(
                    "{} is {}",
                    spelling(&name),
                    spelling(&kind)
                )));
            }
            if !package_name(&name) {
                return Err(LakeError::Package(format!(
                    "unsafe name `{}`",
                    spelling(&name)
                )));
            }
            if !commit(&rev) {
                return Err(LakeError::Package(format!(
                    "{} is pinned to `{}`, not a commit",
                    spelling(&name),
                    spelling(&rev)
                )));
            }
            if !names.insert(name.clone()) {
                return Err(LakeError::Duplicate(spelling(&name)));
            }
            packages.push(Package {
                sub_dir: field(package, "subDir")?
                    .as_deref()
                    .map(RelDir::new)
                    .transpose()?,
                config_file: field(package, "configFile")?
                    .as_deref()
                    .map(RelDir::new)
                    .transpose()?,
                name,
                rev,
            });
        }
        Ok(Self {
            packages_dir,
            packages,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const REV: &str = "0123456789abcdef0123456789abcdef01234567";

    fn name(text: &str) -> ModuleName {
        ModuleName::new(text).unwrap()
    }

    #[test]
    fn default_targets_and_facets_are_not_read() {
        // Neither moves a claim or an entry point, so neither is checked.
        let lakefile = Lakefile::parse(
            "name = \"W\"\ndefaultTargets = [\"C\", \"«x»\"]\n\
             [[lean_lib]]\nname = \"B\"\ndefaultFacets = []\n",
        )
        .unwrap();
        assert_eq!(
            lakefile.libraries()[0].anchors().collect::<Vec<_>>(),
            [&name("B"), &name("B")]
        );
    }

    #[test]
    fn a_dependency_is_read_for_its_claims_alone() {
        // Executables, scripts and options claim no importable module.
        let text = "name = \"q\"\ndefaultTargets = [\"q\"]\n\
            testDriver = \"t\"\nlintDriver = \"l\"\n\
            [[lean_exe]]\nname = \"q\"\nroot = \"Main\"\n\
            [[lean_lib]]\nname = \"Q\"\nsrcDir = \"src\"\nextraDepTargets = [\"x\"]\nglobs = [\"Q.*\"]\n";
        let lakefile = Lakefile::dependency(text).unwrap();
        let src = RelDir::new("src").unwrap();
        assert!(lakefile.claims(&src, &["Q", "A"]));
        assert!(!lakefile.claims(&src, &["Main"]));
        assert!(matches!(
            Lakefile::parse(text),
            Err(LakeError::Unsupported(_))
        ));
        // What it cannot read as Lake does stays a refusal, and so does a
        // package-level `srcDir`, which moves every library.
        assert!(
            Lakefile::dependency("name = \"q\"\n[[lean_lib]]\nname = \"Q\"\nglobs = \"Q.*\"\n")
                .is_err()
        );
        assert!(matches!(
            Lakefile::dependency("name = \"q\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Q\"\n"),
            Err(LakeError::Unsupported(_))
        ));
    }

    #[test]
    fn requires_are_read_by_name_and_what_moves_a_checkout_is_refused() {
        let read = |require: &str| {
            Lakefile::parse(&format!(
                "name = \"W\"\n{require}[[lean_lib]]\nname = \"A\"\n"
            ))
        };
        let lakefile = read(
            "[[require]]\nname = \"p\"\ngit = \"https://x\"\nrev = \"main\"\nsubDir = \"s\"\n\
             scope = \"o\"\nversion = \"1\"\n[[require]]\nname = \"q\"\n",
        )
        .unwrap();
        assert_eq!(lakefile.requires(), ["p", "q"]);
        for key in [
            "path = \"../p\"",
            "source = {}",
            "options = {}",
            "git = { url = \"https://x\" }",
            "stray = 1",
        ] {
            assert!(
                matches!(
                    read(&format!("[[require]]\nname = \"p\"\n{key}\n")),
                    Err(LakeError::Unsupported(_))
                ),
                "{key}"
            );
        }
        // A dependency's unknown keys are passed over, never what moves one.
        let dependency = |require: &str| {
            Lakefile::dependency(&format!(
                "name = \"q\"\n[[require]]\nname = \"p\"\n{require}\n"
            ))
        };
        assert!(dependency("stray = 1").is_ok());
        assert!(matches!(
            dependency("path = \"x\""),
            Err(LakeError::Unsupported(_))
        ));
        // Two requires of one name, a package requiring itself, an unsafe
        // name: refused.
        assert!(matches!(
            read("[[require]]\nname = \"p\"\n[[require]]\nname = \"p\"\n"),
            Err(LakeError::Duplicate(_))
        ));
        assert!(matches!(
            read("[[require]]\nname = \"W\"\n"),
            Err(LakeError::Duplicate(_))
        ));
        assert!(matches!(
            read("[[require]]\nname = \"../p\"\n"),
            Err(LakeError::Package(_))
        ));
    }

    #[test]
    fn libraries_take_lakes_defaults() {
        let lakefile = Lakefile::parse(
            "name = \"W\"\nversion = \"0.1.0\"\ndefaultTargets = [\"A\"]\n[leanOptions]\nx = true\n\
             [[require]]\nname = \"p\"\n\
             [[lean_lib]]\nname = \"A\"\n\
             [[lean_lib]]\nname = \"B\"\nsrcDir = \"./b/\"\nroots = [\"B.X\", \"B.Y\"]\n\
             [[lean_lib]]\nname = \"C\"\nglobs = [\"C.*\", \"D.+\"]\n",
        )
        .unwrap();
        assert_eq!(lakefile.name, "W");
        let [a, b, c] = &lakefile.libraries[..] else {
            panic!("three libraries");
        };
        assert_eq!(
            (a.src_dir.as_str(), &a.roots[..], &a.globs[..]),
            (".", &[name("A")][..], &[Glob::One(name("A"))][..])
        );
        assert_eq!(b.src_dir.as_str(), "b");
        assert_eq!(b.globs, [Glob::One(name("B.X")), Glob::One(name("B.Y"))]);
        assert_eq!(
            c.anchors().cloned().collect::<Vec<_>>(),
            [name("C"), name("C")],
            "the root, then the `.*` anchor; a `.+` glob anchors nothing"
        );
    }

    #[test]
    fn a_lakefile_is_never_half_read() {
        for (text, error) in [
            (
                "name = \"W\"\n[[lean_exe]]\nname = \"x\"\n",
                LakeError::Unsupported("lean_exe".to_owned()),
            ),
            (
                "name = \"W\"\npackagesDir = \"p\"\n",
                LakeError::Unsupported("packagesDir".to_owned()),
            ),
            (
                "name = \"W\"\n[[lean_lib]]\nname = \"A\"\nextraDepTargets = []\n",
                LakeError::Unsupported("lean_lib A: extraDepTargets".to_owned()),
            ),
            (
                "name = \"W\"\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"A\"\n",
                LakeError::Duplicate("A".to_owned()),
            ),
            (
                "name = \"W\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"../x\"\n",
                LakeError::Path("../x".to_owned()),
            ),
            (
                "name = \"W\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"/x\"\n",
                LakeError::Path("/x".to_owned()),
            ),
        ] {
            assert_eq!(Lakefile::parse(text), Err(error), "{text}");
        }
        assert!(matches!(
            Lakefile::parse("[[lean_lib]]\nname = \"A\"\n"),
            Err(LakeError::Syntax(_))
        ));
        assert!(matches!(
            Lakefile::parse("name = \"W\"\n[[lean_lib]]\nname = \"A-B\"\n"),
            Err(LakeError::Name(..))
        ));
        assert!(matches!(
            Lakefile::parse("name = \"W\"\n[[lean_lib]]\nname = \"A\"\nglobs = [\"A.**\"]\n"),
            Err(LakeError::Name(..))
        ));
    }

    #[test]
    fn rel_dirs_normalize_and_refuse_escapes() {
        assert_eq!(RelDir::new("./a/b/").unwrap().as_str(), "a/b");
        assert_eq!(RelDir::new(".").unwrap().as_str(), ".");
        assert_eq!(
            RelDir::new("a")
                .unwrap()
                .join(&RelDir::new(".").unwrap())
                .as_str(),
            "a"
        );
        // Nor anything a `Path::join` on any platform reads as a root, a
        // drive or a share, which would replace the workspace's root.
        for bad in [
            "",
            "..",
            "a/../b",
            "/a",
            "a\\b",
            "a//b",
            "D:/packages",
            "D:packages",
            "D:",
            "a/D:b",
            "//server/share",
            "\\\\server\\share",
            "\\\\?\\D:\\packages",
            "\\packages",
        ] {
            assert!(RelDir::new(bad).is_err(), "{bad}");
        }
    }

    fn manifest(packages: &str) -> String {
        format!(
            "{{\"version\": \"1.2.0\", \"packagesDir\": \".lake/packages\", \"name\": \"W\", \"packages\": [{packages}]}}"
        )
    }

    #[test]
    fn packages_are_pinned_git_checkouts() {
        let parsed = Manifest::parse(&manifest(&format!(
            "{{\"type\": \"git\", \"name\": \"aeneas\", \"rev\": \"{REV}\", \"subDir\": \"backends/lean\", \"url\": \"u\"}},\
             {{\"type\": \"git\", \"name\": \"mathlib\", \"rev\": \"{REV}\", \"subDir\": null}}"
        )))
        .unwrap();
        assert_eq!(parsed.packages_dir.as_str(), ".lake/packages");
        assert_eq!(parsed.packages[0].root().as_str(), "aeneas/backends/lean");
        assert_eq!(parsed.packages[1].root().as_str(), "mathlib");
        for (packages, refused) in [
            (
                format!("{{\"type\": \"path\", \"name\": \"p\", \"rev\": \"{REV}\"}}"),
                "path",
            ),
            (
                "{\"type\": \"git\", \"name\": \"p\", \"rev\": \"main\"}".to_owned(),
                "not a commit",
            ),
            (
                format!("{{\"type\": \"git\", \"name\": \"..\", \"rev\": \"{REV}\"}}"),
                "unsafe",
            ),
            (
                format!(
                    "{{\"type\": \"git\", \"name\": \"p\", \"rev\": \"{REV}\", \"subDir\": \"../x\"}}"
                ),
                "../x",
            ),
        ] {
            let error = Manifest::parse(&manifest(&packages))
                .unwrap_err()
                .to_string();
            assert!(error.contains(refused), "{error}");
        }
        let twice = format!("{{\"type\": \"git\", \"name\": \"p\", \"rev\": \"{REV}\"}}");
        assert_eq!(
            Manifest::parse(&manifest(&format!("{twice},{twice}"))),
            Err(LakeError::Duplicate("p".to_owned()))
        );
        assert!(matches!(
            Manifest::parse("{\"version\": \"2.0.0\", \"packagesDir\": \"p\", \"packages\": []}"),
            Err(LakeError::Unsupported(_))
        ));
    }

    #[test]
    fn a_key_repeated_in_one_object_is_refused() {
        let package = |extra: &str| {
            format!("{{\"type\": \"git\", \"name\": \"p\", \"rev\": \"{REV}\"{extra}}}")
        };
        for text in [
            "{\"version\": \"1.2.0\", \"packagesDir\": \"a\", \"packagesDir\": \"b\", \"packages\": []}"
                .to_owned(),
            // The same key under another spelling.
            "{\"version\": \"1.2.0\", \"packagesDir\": \"a\", \"packages\\u0044ir\": \"b\", \"packages\": []}"
                .to_owned(),
            manifest(&package(", \"name\": \"q\"")),
        ] {
            assert!(
                matches!(Manifest::parse(&text), Err(LakeError::Syntax(detail)) if detail.contains("repeated")),
                "{text}"
            );
        }
        // One key in two objects is no repetition, nor a key spelled in a
        // value.
        let two = format!(
            "{}, {}",
            package(", \"url\": \"name\""),
            package("").replace("\"p\"", "\"q\"")
        );
        assert_eq!(Manifest::parse(&manifest(&two)).unwrap().packages.len(), 2);
    }
}
