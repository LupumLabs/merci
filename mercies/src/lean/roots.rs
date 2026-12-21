//! Lean source roots as `lean -R` and `LEAN_PATH` read them, without Lake.
//!
//! `lean -R ROOT FILE` names `FILE` by its path below `ROOT`. Lean then finds
//! each import on its search path by the import's first component
//! ([`ModuleName::root`]): the first directory holding that component serves
//! every module under it. A compile whose output directory leads the search
//! path is therefore authoritative for each component it compiles: an import
//! under such a component comes from that output or from nowhere.
//! [`ModuleSet`] is the module set such a compile builds.
//!
//! [`SourceRoots::index`] lists, once, every directory below each root an
//! import can name, and indexes each `.lean` file by the module name its path
//! spells. [`SourceRoots::close`] then reads the import closure of some
//! entries, each file once and within the workspace loader's bounds, through
//! the one header grammar ([`Header`]). An import the roots provide is a
//! member; one under a component no member owns is external, left to the
//! search path. The rest is refused, never guessed:
//!
//! - an entry no root provides;
//! - an import no root provides, under a component a member owns;
//! - a module two roots provide, or two names that differ only under
//!   [`fold`], which a case-insensitive file system stores as one output;
//! - a member under a component the Lean toolchain provides (`Init`, `Std`,
//!   `Lean`, `Lake`, ...), which every compile also reads, implicitly or
//!   through its external imports;
//! - an import cycle;
//! - a refused header, a file that is not UTF-8, a link or a special file
//!   where a lookup would read, and any bound the loader keeps.
//!
//! A link or a special file is refused only when a lookup reaches it: one
//! no import names does not concern the compile. A component a package
//! needs only indirectly, below an external import, is not known here; a
//! member under it fails at compile time instead.
//!
//! Members come in one canonical topological order, imports first and ties
//! by name, whatever the order of the entries, so a schedule or a report
//! built on it does not depend on how the set was asked for. Each member
//! keeps the exact text its imports were read from.

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
    path::{Path, PathBuf},
};

use super::{
    header::Header,
    lake::fold,
    name::ModuleName,
    quote,
    workspace::{
        Budget, Files, Kind, LoadError, MAX_DEPTH, MAX_FILES, MAX_LISTED, MAX_SOURCE, TOOLCHAIN,
        join, rerooted,
    },
};

/// A member's position in its set's canonical order, meaningful to that set
/// alone. Every import of a member holds a smaller position than the member.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MemberId(u32);

impl MemberId {
    /// The position, from zero.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }

    fn of(index: usize) -> Self {
        // A set holds at most `MAX_FILES` members.
        Self(u32::try_from(index).unwrap_or(u32::MAX))
    }
}

/// Why a module set could not be read. Every path is shown below the label
/// of its root; a bound a pending name exceeds is shown as that name.
#[derive(Debug)]
pub enum SetError {
    /// A root could not be listed, or a member could not be read.
    Load(LoadError),
    /// An entry no root provides.
    Missing(ModuleName),
    /// An import no root provides, under a component a member owns: the
    /// compile's output shadows every other provider of it.
    Unprovided {
        /// The importing member.
        importer: ModuleName,
        /// The import.
        module: ModuleName,
    },
    /// A module several roots provide, in each of these files.
    Ambiguous(ModuleName, Vec<PathBuf>),
    /// A name, and an indexed one that differs from it only under [`fold`].
    Alias(ModuleName, ModuleName),
    /// A member under a component the Lean toolchain provides.
    Toolchain(ModuleName),
    /// An import cycle: each member imports the next, the last the first.
    Cycle(Vec<ModuleName>),
}

impl fmt::Display for SetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Load(error) => error.fmt(f),
            Self::Missing(module) => write!(f, "no source root provides {}", module.quoted()),
            Self::Unprovided { importer, module } => write!(
                f,
                "{} imports {}, which no source root provides, under a component this set \
                 compiles",
                importer.quoted(),
                module.quoted()
            ),
            Self::Ambiguous(module, paths) => {
                write!(f, "source roots provide {} in", module.quoted())?;
                for (index, at) in paths.iter().enumerate() {
                    let separator = if index == 0 { " " } else { " and " };
                    write!(f, "{separator}{}", quote::path(at))?;
                }
                Ok(())
            }
            Self::Alias(module, indexed) => write!(
                f,
                "{} and {} differ only in case, which a case-insensitive file system stores \
                 as one",
                module.quoted(),
                indexed.quoted()
            ),
            Self::Toolchain(module) => write!(
                f,
                "{} lies under {}, which the Lean toolchain provides",
                module.quoted(),
                quote::quote(module.root(), quote::SPELLING)
            ),
            Self::Cycle(cycle) => {
                f.write_str("import cycle: ")?;
                for (index, module) in cycle.iter().chain(cycle.first()).enumerate() {
                    let separator = if index == 0 { "" } else { " imports " };
                    write!(f, "{separator}{}", module.quoted())?;
                }
                Ok(())
            }
        }
    }
}

impl Error for SetError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Load(error) => Some(error),
            _ => None,
        }
    }
}

impl From<LoadError> for SetError {
    fn from(error: LoadError) -> Self {
        Self::Load(error)
    }
}

/// The `.lean` files an import can name below some roots, indexed once.
pub struct SourceRoots<'f, F> {
    roots: Vec<(String, &'f F)>,
    /// Each module name, with every root and path below it providing it.
    exact: BTreeMap<ModuleName, Vec<(usize, String)>>,
    /// Each indexed name under [`fold`], with its spellings.
    folded: BTreeMap<String, BTreeSet<ModuleName>>,
    /// Links and special files where a `.lean` file of a module would be,
    /// by that module's name under [`fold`], each with its refusal's path
    /// and whether it is a link: that module is refused.
    poisoned_files: BTreeMap<String, (PathBuf, bool)>,
    /// Links where a directory of modules would be, the same way: every
    /// module strictly below that name is refused.
    poisoned_dirs: BTreeMap<String, PathBuf>,
    /// Files indexed, against [`MAX_FILES`].
    files: usize,
    budget: Budget,
}

impl<F> fmt::Debug for SourceRoots<'_, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SourceRoots")
            .field(
                "roots",
                &self
                    .roots
                    .iter()
                    .map(|(label, _)| label)
                    .collect::<Vec<_>>(),
            )
            .field("modules", &self.exact.len())
            .finish_non_exhaustive()
    }
}

/// A member as read, before it is placed.
struct Draft {
    root: usize,
    path: String,
    text: Box<str>,
    header: Header,
}

impl<'f, F: Files> SourceRoots<'f, F> {
    /// Lists every directory below each root that an import can name, once,
    /// and indexes each `.lean` file by the module name its path spells. A
    /// directory or a file no import can spell is skipped, never listed or
    /// read. A link or a special file one could name is recorded, and
    /// refused by [`SourceRoots::close`] once a lookup reaches it. Each root
    /// comes with the label its paths are shown under.
    ///
    /// # Errors
    ///
    /// [`SetError::Load`] for a root that cannot be listed, or a bound the
    /// loader keeps.
    pub fn index(roots: &[(&str, &'f F)]) -> Result<Self, SetError> {
        let mut index = Self {
            roots: roots
                .iter()
                .map(|&(label, files)| (label.to_owned(), files))
                .collect(),
            exact: BTreeMap::new(),
            folded: BTreeMap::new(),
            poisoned_files: BTreeMap::new(),
            poisoned_dirs: BTreeMap::new(),
            files: 0,
            budget: Budget::default(),
        };
        for (root, &(label, files)) in roots.iter().enumerate() {
            index
                .walk(root, files)
                .map_err(|error| SetError::Load(rerooted(error, label)))?;
        }
        Ok(index)
    }

    /// Indexes the root `root`, one directory at a time from a stack, so
    /// no depth of nesting grows the call stack, each listing in name order,
    /// so what is found and refused does not depend on the file system's.
    fn walk(&mut self, root: usize, files: &F) -> Result<(), LoadError> {
        let mut pending = vec![(String::new(), 0_usize)];
        while let Some((relative, depth)) = pending.pop() {
            if depth > MAX_DEPTH {
                return Err(LoadError::TooDeep(PathBuf::from(relative)));
            }
            let mut entries = files.list(&relative, MAX_LISTED)?;
            let names = entries.iter().map(|(name, _)| name.len()).sum();
            self.budget.hold(entries.len(), names, &relative)?;
            // Reverse name order onto the stack: directories come off it in
            // name order.
            entries.sort_by(|left, right| right.0.cmp(&left.0));
            for (name, kind) in entries {
                // No import spells a name that is not UTF-8.
                let Some(name) = name.to_str() else { continue };
                let rel = join(&relative, name);
                let stem = name.strip_suffix(".lean").filter(|stem| spellable(stem));
                match kind {
                    Kind::Directory if spellable(name) => {
                        // The stack holds the whole path until it is listed.
                        self.budget.hold(1, rel.len(), &rel)?;
                        pending.push((rel, depth + 1));
                    }
                    Kind::Link | Kind::Special if stem.is_some() => {
                        let stem = stem.unwrap_or(name);
                        self.poison(root, &relative, stem, &rel, Some(kind == Kind::Link))?;
                    }
                    Kind::Link if spellable(name) => {
                        self.poison(root, &relative, name, &rel, None)?;
                    }
                    Kind::File => {
                        if let Some(stem) = stem {
                            self.insert(root, &relative, stem, rel)?;
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// The module name of `stem` in the directory `relative`, unless it is
    /// too long for any import.
    fn spelled(relative: &str, stem: &str) -> Option<ModuleName> {
        let parts: Vec<&str> = relative
            .split('/')
            .filter(|part| !part.is_empty())
            .chain([stem])
            .collect();
        ModuleName::from_components(&parts).ok()
    }

    /// Indexes the file `rel` of `root` under the name its directories and
    /// stem spell.
    fn insert(
        &mut self,
        root: usize,
        relative: &str,
        stem: &str,
        rel: String,
    ) -> Result<(), LoadError> {
        let Some(module) = Self::spelled(relative, stem) else {
            return Ok(());
        };
        self.files += 1;
        if self.files > MAX_FILES {
            return Err(LoadError::TooLarge(PathBuf::from(rel)));
        }
        self.budget
            .hold(1, 2 * module.as_str().len() + rel.len(), &rel)?;
        let _ = self
            .folded
            .entry(fold(module.as_str()))
            .or_default()
            .insert(module.clone());
        self.exact.entry(module).or_default().push((root, rel));
        Ok(())
    }

    /// Records the link or special file `rel` of `root`, standing where the
    /// file of `stem` in `relative` would be, a link when `file` holds
    /// `true`, or where its directory would be, when `file` is `None`.
    fn poison(
        &mut self,
        root: usize,
        relative: &str,
        stem: &str,
        rel: &str,
        file: Option<bool>,
    ) -> Result<(), LoadError> {
        let Some(module) = Self::spelled(relative, stem) else {
            return Ok(());
        };
        self.budget
            .hold(1, module.as_str().len() + rel.len(), rel)?;
        let shown = self.shown(root, rel);
        let key = fold(module.as_str());
        match file {
            Some(link) => {
                let _ = self.poisoned_files.entry(key).or_insert((shown, link));
            }
            None => {
                let _ = self.poisoned_dirs.entry(key).or_insert(shown);
            }
        }
        Ok(())
    }

    /// Every indexed module name, in name order: what the roots could
    /// provide, read or not.
    pub fn modules(&self) -> impl Iterator<Item = &ModuleName> {
        self.exact.keys()
    }

    /// Refuses `name` when a lookup of its file would reach a link or a
    /// special file: at its own file, or at a directory above it.
    fn reachable(&self, name: &ModuleName) -> Result<(), SetError> {
        let folded = fold(name.as_str());
        if let Some((at, link)) = self.poisoned_files.get(&folded) {
            let at = at.clone();
            return Err(SetError::Load(if *link {
                LoadError::Symlink(at)
            } else {
                LoadError::NotRegular(at)
            }));
        }
        for (end, _) in folded.match_indices('.') {
            if let Some(at) = self.poisoned_dirs.get(&folded[..end]) {
                return Err(SetError::Load(LoadError::Symlink(at.clone())));
            }
        }
        Ok(())
    }

    /// Refuses `name` when another indexed spelling differs from it only
    /// under [`fold`]: a case-insensitive file system holds both as one file.
    fn spelled_once(&self, name: &ModuleName) -> Result<(), SetError> {
        let other = self
            .folded
            .get(&fold(name.as_str()))
            .into_iter()
            .flatten()
            .find(|spelled| *spelled != name);
        other.map_or(Ok(()), |other| {
            Err(SetError::Alias(name.clone(), other.clone()))
        })
    }

    /// The one root and path providing `name`, `None` when no root does.
    fn provider(&self, name: &ModuleName) -> Result<Option<(usize, &str)>, SetError> {
        self.reachable(name)?;
        self.spelled_once(name)?;
        match self.exact.get(name).map(Vec::as_slice) {
            None | Some([]) => Ok(None),
            Some([(root, path)]) => Ok(Some((*root, path))),
            Some(many) => Err(SetError::Ambiguous(
                name.clone(),
                many.iter()
                    .map(|(root, path)| self.shown(*root, path))
                    .collect(),
            )),
        }
    }

    fn shown(&self, root: usize, path: &str) -> PathBuf {
        Path::new(&self.roots[root].0).join(path)
    }

    /// Reads the import closure of `entries`, each file once and within the
    /// loader's bounds, and orders it canonically. A name in `pending` is
    /// one the compile provides without its file being read yet, as a
    /// producer's output is before the producer runs: importing it is
    /// neither external nor refused, and it orders nothing.
    ///
    /// # Errors
    ///
    /// What the module documentation refuses.
    pub fn close(
        &self,
        entries: &[ModuleName],
        pending: &BTreeSet<ModuleName>,
    ) -> Result<ModuleSet, SetError> {
        let mut budget = self.budget.clone();
        // A producer writes each pending module's file: it must be spelled
        // once, among the indexed files and the other pending modules.
        let mut spellings: BTreeMap<String, &ModuleName> = BTreeMap::new();
        for name in pending {
            self.reachable(name)?;
            self.spelled_once(name)?;
            let folded = fold(name.as_str());
            budget.hold(1, folded.len(), name.as_str())?;
            if let Some(other) = spellings.insert(folded, name) {
                return Err(SetError::Alias(name.clone(), other.clone()));
            }
        }
        drop(spellings);
        // Every deferred name the set keeps is charged once.
        let mut deferred = BTreeSet::new();
        let mut defer = |name: &ModuleName, budget: &mut Budget| -> Result<(), SetError> {
            if !deferred.contains(name) {
                budget.hold(1, name.as_str().len(), name.as_str())?;
                let _ = deferred.insert(name.clone());
            }
            Ok(())
        };
        // Everything in name order, so a refusal does not depend on the
        // order of the entries.
        let mut queue = BTreeSet::new();
        let mut sorted: Vec<&ModuleName> = entries.iter().collect();
        sorted.sort_unstable();
        for entry in sorted {
            if pending.contains(entry) {
                defer(entry, &mut budget)?;
            } else if self.provider(entry)?.is_some() {
                let _ = queue.insert(entry.clone());
            } else {
                return Err(SetError::Missing(entry.clone()));
            }
        }
        let mut read: BTreeMap<ModuleName, Draft> = BTreeMap::new();
        while let Some(name) = queue.pop_first() {
            let Some((root, path)) = self.provider(&name)? else {
                continue;
            };
            let (label, files) = &self.roots[root];
            let bytes = budget
                .read(*files, path, MAX_SOURCE)
                .map_err(|error| rerooted(error, label))?;
            let shown = self.shown(root, path);
            let text = String::from_utf8(bytes).map_err(|_| LoadError::NotUtf8(shown.clone()))?;
            let header = Header::parse(&text).map_err(|error| LoadError::Header(shown, error))?;
            for import in header.imports() {
                if pending.contains(import) {
                    defer(import, &mut budget)?;
                } else if !read.contains_key(import)
                    && import != &name
                    && self.provider(import)?.is_some()
                {
                    let _ = queue.insert(import.clone());
                }
            }
            // The draft, then its member, keep the name, the path and each
            // import's name: once in the header, once more as an edge, an
            // external or a deferred name.
            let imported: usize = header
                .imports()
                .iter()
                .map(|import| import.as_str().len())
                .sum();
            budget
                .hold(
                    2 + 2 * header.imports().len(),
                    2 * name.as_str().len() + path.len() + 2 * imported,
                    path,
                )
                .map_err(|error| rerooted(error, label))?;
            let _ = read.insert(
                name,
                Draft {
                    root,
                    path: path.to_owned(),
                    text: text.into_boxed_str(),
                    header,
                },
            );
        }
        ModuleSet::place(
            self.roots.iter().map(|(label, _)| label.clone()).collect(),
            read,
            deferred,
        )
    }
}

/// Whether an import can spell `name` as one component.
fn spellable(name: &str) -> bool {
    ModuleName::from_components(&[name]).is_ok()
}

/// One module of a [`ModuleSet`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    name: ModuleName,
    root: usize,
    path: String,
    text: Box<str>,
    imports: Vec<MemberId>,
    external: Vec<ModuleName>,
    deferred: Vec<ModuleName>,
}

impl Member {
    /// The module name.
    #[must_use]
    pub const fn name(&self) -> &ModuleName {
        &self.name
    }

    /// The root providing it, as an index into [`ModuleSet::roots`].
    #[must_use]
    pub const fn root(&self) -> usize {
        self.root
    }

    /// Its file below that root, `/`-separated.
    #[must_use]
    pub fn path(&self) -> &str {
        &self.path
    }

    /// The text its header was read from, exactly.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Its imports among the members, each once, in order: every one before
    /// this member.
    #[must_use]
    pub fn imports(&self) -> &[MemberId] {
        &self.imports
    }

    /// Its imports left to the search path, in the order of the header.
    #[must_use]
    pub fn external(&self) -> &[ModuleName] {
        &self.external
    }

    /// Its imports the compile provides unread, in the order of the header.
    #[must_use]
    pub fn deferred(&self) -> &[ModuleName] {
        &self.deferred
    }
}

/// The import closure of some modules below source roots, in canonical
/// topological order: see the module documentation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleSet {
    roots: Vec<String>,
    members: Vec<Member>,
    positions: BTreeMap<ModuleName, MemberId>,
    deferred: BTreeSet<ModuleName>,
}

impl ModuleSet {
    /// Orders `read`, refusing an import that falls under a component the
    /// set owns without a provider, and a cycle.
    fn place(
        roots: Vec<String>,
        read: BTreeMap<ModuleName, Draft>,
        deferred: BTreeSet<ModuleName>,
    ) -> Result<Self, SetError> {
        let toolchain: BTreeSet<String> = TOOLCHAIN
            .iter()
            .flat_map(|(_, names)| names.iter().map(|name| fold(name)))
            .collect();
        if let Some(name) = read
            .keys()
            .chain(&deferred)
            .find(|name| toolchain.contains(&fold(name.root())))
        {
            return Err(SetError::Toolchain(name.clone()));
        }
        let owned: BTreeSet<String> = read
            .keys()
            .chain(&deferred)
            .map(|name| fold(name.root()))
            .collect();
        // Drafts in name order: a member's draft index is its name's rank.
        let (names, drafts): (Vec<ModuleName>, Vec<Draft>) = read.into_iter().unzip();
        let at = |import: &ModuleName| names.binary_search(import).ok();
        let mut needs: Vec<Vec<usize>> = Vec::with_capacity(names.len());
        for (name, draft) in names.iter().zip(&drafts) {
            let mut inside = Vec::new();
            for import in draft.header.imports() {
                if let Some(index) = at(import) {
                    inside.push(index);
                } else if !deferred.contains(import) && owned.contains(&fold(import.root())) {
                    return Err(SetError::Unprovided {
                        importer: name.clone(),
                        module: import.clone(),
                    });
                }
            }
            needs.push(inside);
        }
        let order = topological(&needs).map_err(|cycle| {
            SetError::Cycle(
                cycle
                    .into_iter()
                    .map(|index| names[index].clone())
                    .collect(),
            )
        })?;
        let mut position = vec![MemberId::of(0); names.len()];
        for (rank, &index) in order.iter().enumerate() {
            position[index] = MemberId::of(rank);
        }
        let mut drafts: Vec<Option<Draft>> = drafts.into_iter().map(Some).collect();
        let mut members = Vec::with_capacity(order.len());
        let mut positions = BTreeMap::new();
        for &index in &order {
            let Some(draft) = drafts[index].take() else {
                continue;
            };
            let mut imports: Vec<MemberId> = needs[index]
                .iter()
                .map(|&needed| position[needed])
                .collect();
            imports.sort_unstable();
            let (mut external, mut waits) = (Vec::new(), Vec::new());
            for import in draft.header.imports() {
                if at(import).is_some() {
                    continue;
                }
                if deferred.contains(import) {
                    waits.push(import.clone());
                } else {
                    external.push(import.clone());
                }
            }
            let name = names[index].clone();
            let _ = positions.insert(name.clone(), position[index]);
            members.push(Member {
                name,
                root: draft.root,
                path: draft.path,
                text: draft.text,
                imports,
                external,
                deferred: waits,
            });
        }
        Ok(Self {
            roots,
            members,
            positions,
            deferred,
        })
    }

    /// The labels of the roots, in the order they were indexed.
    #[must_use]
    pub fn roots(&self) -> &[String] {
        &self.roots
    }

    /// The members, in canonical topological order.
    #[must_use]
    pub fn members(&self) -> &[Member] {
        &self.members
    }

    /// The member at `id`, `None` beyond the set.
    #[must_use]
    pub fn member(&self, id: MemberId) -> Option<&Member> {
        self.members.get(id.index())
    }

    /// The position of the member named `name`.
    #[must_use]
    pub fn position(&self, name: &ModuleName) -> Option<MemberId> {
        self.positions.get(name).copied()
    }

    /// The number of members.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.members.len()
    }

    /// Whether the set has no member.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// Every import left to the search path, each once, in name order.
    #[must_use]
    pub fn external(&self) -> BTreeSet<&ModuleName> {
        self.members
            .iter()
            .flat_map(|member| &member.external)
            .collect()
    }

    /// The provided but unread names the closure reached.
    #[must_use]
    pub const fn deferred(&self) -> &BTreeSet<ModuleName> {
        &self.deferred
    }

    /// `seeds` and every member importing one of them, directly or not, in
    /// order: the members a change to the seeds' sources can affect. Ids
    /// beyond the set are ignored.
    #[must_use]
    pub fn dependents(&self, seeds: &[MemberId]) -> Vec<MemberId> {
        let mut hit = vec![false; self.members.len()];
        for seed in seeds {
            if let Some(slot) = hit.get_mut(seed.index()) {
                *slot = true;
            }
        }
        // Imports precede their importers, so one pass in order closes it.
        for (index, member) in self.members.iter().enumerate() {
            if !hit[index] && member.imports.iter().any(|import| hit[import.index()]) {
                hit[index] = true;
            }
        }
        (0..self.members.len())
            .filter(|&index| hit[index])
            .map(MemberId::of)
            .collect()
    }
}

/// Kahn's order over `needs` (each node's prerequisites), ties broken by
/// the smaller node; on a cycle, one cycle, from its smallest node.
fn topological(needs: &[Vec<usize>]) -> Result<Vec<usize>, Vec<usize>> {
    let mut waiting: Vec<usize> = needs.iter().map(Vec::len).collect();
    let mut users = vec![Vec::new(); needs.len()];
    for (user, prerequisites) in needs.iter().enumerate() {
        for &needed in prerequisites {
            users[needed].push(user);
        }
    }
    let mut ready: BTreeSet<usize> = (0..needs.len())
        .filter(|&node| waiting[node] == 0)
        .collect();
    let mut order = Vec::with_capacity(needs.len());
    while let Some(node) = ready.pop_first() {
        order.push(node);
        for &user in &users[node] {
            waiting[user] -= 1;
            if waiting[user] == 0 {
                let _ = ready.insert(user);
            }
        }
    }
    if order.len() == needs.len() {
        return Ok(order);
    }
    // Every node left waits on another node left: following the smallest
    // such prerequisite from the smallest node left must close a cycle.
    let left: BTreeSet<usize> = (0..needs.len()).filter(|node| waiting[*node] > 0).collect();
    let mut path = Vec::new();
    let mut seen = BTreeMap::new();
    let mut at = left.first().copied().unwrap_or_default();
    loop {
        if let Some(&start) = seen.get(&at) {
            // Each node on the path needs, so imports, the next.
            let mut cycle: Vec<usize> = path.split_off(start);
            let smallest = cycle
                .iter()
                .enumerate()
                .min_by_key(|(_, node)| **node)
                .map_or(0, |(index, _)| index);
            cycle.rotate_left(smallest);
            return Err(cycle);
        }
        let _ = seen.insert(at, path.len());
        path.push(at);
        at = needs[at]
            .iter()
            .copied()
            .filter(|needed| left.contains(needed))
            .min()
            .unwrap_or(at);
    }
}

#[cfg(test)]
mod tests;
