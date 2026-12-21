//! The direct-import graph of a loaded Lean workspace or Lake-less [`ModuleSet`].
//!
//! For a Lake [`Workspace`] ([`Graph::of`]), nodes are workspace modules, loose
//! files, and the package and toolchain modules imports reach. Edges are
//! resolved imports, deduplicated, in name order; the implicit `import Init` is
//! not an edge. A package module's edges are the imports its header declares,
//! read and resolved as the workspace's are, so a path that leaves the
//! workspace through a package and comes back is in the graph. A package module
//! whose header was refused is [`Graph::unread`]: its imports are unknown, and
//! a rule that walks through it cannot be decided there. A toolchain module has
//! no out-edges: the toolchain was built before any workspace and imports
//! nothing of it. Imports that do not resolve to one module are kept apart as
//! [`Dangling`] facts.
//!
//! For a Lake-less [`ModuleSet`] ([`Graph::of_module_set`]), compiled members
//! become [`Origin::Workspace`] nodes with parsed Aeneas provenance, exact
//! toolchain namespaces become [`Origin::Core`] leaves, and all other external
//! imports become opaque [`Origin::Package`] leaves whose outgoing edges are
//! unknown ([`Graph::has_opaque_packages`] is `true`). Any deferred imports
//! become [`Dangling`] facts, and insertions are charged to a fresh graph
//! budget ([`MAX_INDEXED`](super::workspace::MAX_INDEXED) entries,
//! [`MAX_INDEX_BYTES`](super::workspace::MAX_INDEX_BYTES) bytes).
//!
//! A graph also keeps what a policy bound to it must agree with: the packages
//! its manifest pins (or external package roots for a [`ModuleSet`]), those
//! read through stand-ins, and the entry-point anchors.
//!
//! Every insertion into a table of the graph is charged to the budget (the
//! workspace's remaining budget for [`Graph::of`], or a fresh budget for
//! [`Graph::of_module_set`]), so it holds at most
//! [`MAX_INDEXED`](super::workspace::MAX_INDEXED) entries of
//! [`MAX_INDEX_BYTES`](super::workspace::MAX_INDEX_BYTES). A resolution is held
//! once per imported name, and each dangling edge shares it.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    rc::Rc,
};

use super::{
    aeneas::{self, Emission},
    lake::fold,
    name::ModuleName,
    quote::{DETAIL, quote},
    roots::ModuleSet,
    workspace::{Budget, LoadError, Origin, Resolution, TOOLCHAIN, Workspace},
};

/// Whether `root` exactly matches a Lean toolchain top-level module namespace
/// (`Init`, `Std`, `Lean`, `Lake`, ...).
#[must_use]
pub fn is_toolchain_root(root: &str) -> bool {
    TOOLCHAIN
        .iter()
        .flat_map(|(_, names)| names.iter().copied())
        .any(|name| name == root)
}

/// Whether `root` matches a Lean toolchain top-level module namespace under
/// case folding ([`fold`]).
#[must_use]
pub fn is_toolchain_root_folded(root: &str) -> bool {
    let folded = fold(root);
    TOOLCHAIN
        .iter()
        .flat_map(|(_, names)| names.iter().copied())
        .any(|name| fold(name) == folded)
}

/// A node's index in the graph that issued it: meaningful to that graph
/// alone. Another graph answers nothing for an id beyond its nodes and, for
/// one within them, about its own node at that index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u32);

impl NodeId {
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }

    fn of(index: usize) -> Self {
        Self(u32::try_from(index).unwrap_or(u32::MAX))
    }
}

/// A set of nodes of one graph, one bit per node, over exactly the graph's
/// length: an id at or beyond it is never in the set.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeSet {
    len: usize,
    words: Vec<u64>,
}

impl NodeSet {
    /// The empty set over a graph of `len` nodes.
    #[must_use]
    pub fn new(len: usize) -> Self {
        Self {
            len,
            words: vec![0; len.div_ceil(64)],
        }
    }

    /// Whether `id` is in the set; an id beyond the graph never is.
    #[must_use]
    pub fn contains(&self, id: NodeId) -> bool {
        id.index() < self.len
            && self
                .words
                .get(id.index() / 64)
                .is_some_and(|word| word & (1 << (id.index() % 64)) != 0)
    }

    /// Adds `id`; an id beyond the graph is ignored.
    pub fn insert(&mut self, id: NodeId) {
        if id.index() < self.len
            && let Some(word) = self.words.get_mut(id.index() / 64)
        {
            *word |= 1 << (id.index() % 64);
        }
    }

    /// Clears the bits past the set's length in its last word.
    fn mask(&mut self) {
        let spare = self.len % 64;
        if spare != 0
            && let Some(last) = self.words.last_mut()
        {
            *last &= (1 << spare) - 1;
        }
    }

    /// Adds every node of `other` within this set's length.
    pub fn union(&mut self, other: &Self) {
        for (word, more) in self.words.iter_mut().zip(&other.words) {
            *word |= more;
        }
        self.mask();
    }

    /// Removes `id`.
    pub fn remove(&mut self, id: NodeId) {
        if let Some(word) = self.words.get_mut(id.index() / 64) {
            *word &= !(1 << (id.index() % 64));
        }
    }

    /// Removes every node of `other`.
    pub fn subtract(&mut self, other: &Self) {
        for (word, less) in self.words.iter_mut().zip(&other.words) {
            *word &= !less;
        }
    }

    /// Whether the two sets share a node.
    #[must_use]
    pub fn intersects(&self, other: &Self) -> bool {
        self.iter().any(|id| other.contains(id))
    }

    /// Whether the set is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&word| word == 0)
    }

    /// The nodes, in node order.
    pub fn iter(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.words
            .iter()
            .enumerate()
            .flat_map(|(index, &word)| {
                (0..64)
                    .filter(move |bit| word & (1 << bit) != 0)
                    .map(move |bit| index * 64 + bit)
            })
            .take_while(|&index| index < self.len)
            .map(NodeId::of)
    }
}

/// A node of the import graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// A module: of the workspace, a package, or the toolchain.
    Module {
        /// The module name.
        name: ModuleName,
        /// Where it resolved.
        origin: Origin,
        /// Aeneas provenance, for a generated workspace module, shared with
        /// the workspace.
        provenance: Option<Rc<Emission>>,
    },
    /// A `.lean` file that is not a module, by workspace-relative path.
    Loose(String),
}

impl Node {
    /// The module name, unless the node is a loose file.
    #[must_use]
    pub const fn name(&self) -> Option<&ModuleName> {
        match self {
            Self::Module { name, .. } => Some(name),
            Self::Loose(_) => None,
        }
    }
}

/// An import that did not resolve to exactly one module.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Dangling {
    /// The importing node.
    pub from: NodeId,
    /// The name it imports.
    pub module: ModuleName,
    /// Ambiguous or unknown, shared by every import of the name.
    pub resolution: Rc<Resolution>,
}

/// The import graph. Node order is deterministic: workspace modules by name,
/// then loose files by path, then external modules by name.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    nodes: Vec<Node>,
    names: BTreeMap<ModuleName, NodeId>,
    paths: BTreeMap<String, NodeId>,
    out: Vec<Vec<NodeId>>,
    dangling: Vec<Dangling>,
    packages: BTreeSet<String>,
    stood_in: BTreeSet<String>,
    anchors: BTreeSet<ModuleName>,
    unread: BTreeSet<NodeId>,
    opaque_packages: bool,
}

impl Graph {
    fn push(&mut self, node: Node) -> NodeId {
        let id = NodeId::of(self.nodes.len());
        match &node {
            Node::Module { name, .. } => {
                let _ = self.names.insert(name.clone(), id);
            }
            Node::Loose(path) => {
                let _ = self.paths.insert(path.clone(), id);
            }
        }
        self.nodes.push(node);
        self.out.push(Vec::new());
        id
    }

    /// Builds the graph of `workspace`, each insertion charged to the budget
    /// its load left.
    ///
    /// # Errors
    ///
    /// [`LoadError::TooLarge`] when the load and the graph together would
    /// hold more than [`MAX_INDEXED`](super::workspace::MAX_INDEXED) entries
    /// or [`MAX_INDEX_BYTES`](super::workspace::MAX_INDEX_BYTES).
    pub fn of(workspace: &Workspace) -> Result<Self, LoadError> {
        let mut budget = workspace.budget();
        let mut held = |bytes: usize, at: &str| budget.hold(1, bytes, at);
        let mut graph = Self::default();
        for package in &workspace.manifest().packages {
            held(package.name.len(), &package.name)?;
            let _ = graph.packages.insert(package.name.clone());
        }
        for package in workspace.stood_in() {
            held(package.len(), package)?;
            let _ = graph.stood_in.insert(package.clone());
        }
        for anchor in workspace.anchors() {
            held(anchor.as_str().len(), anchor.as_str())?;
            let _ = graph.anchors.insert(anchor.clone());
        }
        for (name, source) in workspace.modules() {
            // Provenance is bounded ([`MAX_CRATE`](super::aeneas::MAX_CRATE),
            // a quoted note) and charged with the node that keeps it.
            let provenance = source
                .provenance
                .as_ref()
                .map_or(0, |emission| emission.to_string().len());
            held(2 * name.as_str().len() + provenance, name.as_str())?;
            let _ = graph.push(Node::Module {
                name: name.clone(),
                origin: Origin::Workspace,
                provenance: source.provenance.clone(),
            });
        }
        for path in workspace.loose().keys() {
            held(2 * path.len(), path)?;
            let _ = graph.push(Node::Loose(path.clone()));
        }
        for (name, resolution) in workspace.resolutions() {
            if let Resolution::Resolved(origin @ (Origin::Package(_) | Origin::Core)) =
                &**resolution
            {
                held(2 * name.as_str().len(), name.as_str())?;
                let _ = graph.push(Node::Module {
                    name: name.clone(),
                    origin: origin.clone(),
                    provenance: None,
                });
            }
        }
        for (name, provided) in workspace.provided() {
            if provided.source.header.is_err() {
                held(0, name.as_str())?;
                let _ = graph.unread.insert(graph.names[name]);
            }
        }
        let sources = workspace
            .modules()
            .iter()
            .map(|(name, source)| (graph.names[name], source))
            .chain(
                workspace
                    .loose()
                    .iter()
                    .map(|(path, source)| (graph.paths[path], source)),
            )
            .chain(
                workspace
                    .provided()
                    .iter()
                    .map(|(name, provided)| (graph.names[name], &provided.source)),
            );
        let mut edges = Vec::new();
        let mut dangling = Vec::new();
        for (from, source) in sources {
            let Ok(header) = &source.header else { continue };
            let mut targets = BTreeSet::new();
            for import in header.imports() {
                // Every import a load reads has a resolution.
                let resolution = &workspace.resolutions()[import];
                if matches!(**resolution, Resolution::Resolved(_)) {
                    if targets.insert(graph.names[import]) {
                        held(size_of::<NodeId>(), import.as_str())?;
                    }
                } else {
                    held(import.as_str().len(), import.as_str())?;
                    dangling.push(Dangling {
                        from,
                        module: import.clone(),
                        resolution: Rc::clone(resolution),
                    });
                }
            }
            edges.push((from, targets));
        }
        for (from, targets) in edges {
            if let Some(out) = graph.out.get_mut(from.index()) {
                *out = targets.into_iter().collect();
            }
        }
        dangling.sort();
        dangling.dedup();
        graph.dangling = dangling;
        Ok(graph)
    }

    /// Builds the direct-import graph of a Lake-less [`ModuleSet`], with
    /// optional entry-point `anchors` (for `from_anchors` / `allow_anchors`
    /// policy rules).
    ///
    /// Compiled members become [`Origin::Workspace`] nodes with Aeneas
    /// provenance parsed from each member's text. External imports become
    /// [`Origin::Core`] (for Lean toolchain roots) or opaque
    /// [`Origin::Package`] leaf nodes whose outgoing imports are unknown
    /// ([`Graph::has_opaque_packages`] is `true`), so [`super::policy::Policy::check`]
    /// fails closed when a rule depends on edges leaving an external package.
    /// Any deferred imports recorded in `set` become [`Dangling`] facts.
    ///
    /// # Errors
    ///
    /// [`LoadError::TooLarge`] when the graph would exceed
    /// [`MAX_INDEXED`](super::workspace::MAX_INDEXED) entries or
    /// [`MAX_INDEX_BYTES`](super::workspace::MAX_INDEX_BYTES).
    pub fn of_module_set(
        set: &ModuleSet,
        anchors: &BTreeSet<ModuleName>,
    ) -> Result<Self, LoadError> {
        let mut budget = Budget::default();
        let mut held = |bytes: usize, at: &str| budget.hold(1, bytes, at);
        let mut graph = Self {
            opaque_packages: true,
            ..Self::default()
        };

        for anchor in anchors {
            held(anchor.as_str().len(), anchor.as_str())?;
            let _ = graph.anchors.insert(anchor.clone());
        }

        // Insert workspace modules in deterministic name order (matching `Graph::of`).
        let mut by_name: BTreeMap<&ModuleName, usize> = BTreeMap::new();
        for (idx, member) in set.members().iter().enumerate() {
            let _ = by_name.insert(member.name(), idx);
        }
        for (&name, &idx) in &by_name {
            let member = &set.members()[idx];
            let provenance = aeneas::provenance(member.text()).map(Rc::new);
            let prov_bytes = provenance
                .as_ref()
                .map_or(0, |emission| emission.to_string().len());
            held(2 * name.as_str().len() + prov_bytes, name.as_str())?;
            let _ = graph.push(Node::Module {
                name: name.clone(),
                origin: Origin::Workspace,
                provenance,
            });
        }

        // Insert external modules in deterministic name order. Only exact
        // toolchain namespace spellings are classified as `Origin::Core`;
        // callers executing Lean must still verify those artifacts come from
        // the pinned sysroot rather than a host package directory.
        let external: BTreeSet<&ModuleName> = set.external().into_iter().collect();
        for ext in external {
            let origin = if is_toolchain_root(ext.root()) {
                Origin::Core
            } else {
                let pkg = ext.root();
                if !graph.packages.contains(pkg) {
                    held(pkg.len(), pkg)?;
                    let _ = graph.packages.insert(pkg.to_owned());
                }
                Origin::Package(pkg.to_owned())
            };
            held(2 * ext.as_str().len(), ext.as_str())?;
            let _ = graph.push(Node::Module {
                name: ext.clone(),
                origin,
                provenance: None,
            });
        }

        let unknown = Rc::new(Resolution::Unknown);
        let mut dangling = Vec::new();
        for (&name, &idx) in &by_name {
            let member = &set.members()[idx];
            let from = graph.names[name];
            let mut targets = BTreeSet::new();
            for &dep_id in member.imports() {
                let dep = &set.members()[dep_id.index()];
                let to = graph.names[dep.name()];
                if targets.insert(to) {
                    held(size_of::<NodeId>(), dep.name().as_str())?;
                }
            }
            for ext in member.external() {
                let to = graph.names[ext];
                if targets.insert(to) {
                    held(size_of::<NodeId>(), ext.as_str())?;
                }
            }
            for deferred in member.deferred() {
                held(deferred.as_str().len(), deferred.as_str())?;
                dangling.push(Dangling {
                    from,
                    module: deferred.clone(),
                    resolution: Rc::clone(&unknown),
                });
            }
            if let Some(out) = graph.out.get_mut(from.index()) {
                *out = targets.into_iter().collect();
            }
        }
        dangling.sort();
        dangling.dedup();
        graph.dangling = dangling;
        Ok(graph)
    }

    /// Whether external [`Origin::Package`] nodes in this graph are opaque
    /// leaves whose outgoing imports were not read (true for graphs built with
    /// [`Graph::of_module_set`], false for Lake workspaces built with
    /// [`Graph::of`]).
    #[must_use]
    pub const fn has_opaque_packages(&self) -> bool {
        self.opaque_packages
    }

    /// The packages the manifest pins, by name.
    #[must_use]
    pub const fn packages(&self) -> &BTreeSet<String> {
        &self.packages
    }

    /// The packages read through a stand-in, by name.
    #[must_use]
    pub const fn stood_in(&self) -> &BTreeSet<String> {
        &self.stood_in
    }

    /// The modules the libraries present as entry points:
    /// [`Workspace::anchors`].
    #[must_use]
    pub const fn anchors(&self) -> &BTreeSet<ModuleName> {
        &self.anchors
    }

    /// Whether `id` is a package module whose imports are unknown: its
    /// header was refused.
    #[must_use]
    pub fn unread(&self, id: NodeId) -> bool {
        self.unread.contains(&id)
    }

    /// The number of nodes.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the graph has no node.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Module nodes named `name` or below it, in node order of names: a
    /// module sorts directly before its submodules, so they are one range.
    pub fn within<'a>(&'a self, name: &'a ModuleName) -> impl Iterator<Item = NodeId> + 'a {
        self.names
            .range(name..)
            .take_while(move |(held, _)| held.is_within(name))
            .map(|(_, &id)| id)
    }

    /// Every node id, in node order.
    pub fn ids(&self) -> impl Iterator<Item = NodeId> + use<'_> {
        (0..self.nodes.len()).map(NodeId::of)
    }

    /// The node behind `id`, `None` for an id beyond the graph.
    #[must_use]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(id.index())
    }

    /// The node of a module, if it is in the graph.
    #[must_use]
    pub fn module(&self, name: &ModuleName) -> Option<NodeId> {
        self.names.get(name).copied()
    }

    /// The node of a loose file, if any.
    #[must_use]
    pub fn loose(&self, path: &str) -> Option<NodeId> {
        self.paths.get(path).copied()
    }

    /// Direct imports of `id`, by node order; none for an id beyond the
    /// graph.
    #[must_use]
    pub fn imports(&self, id: NodeId) -> &[NodeId] {
        self.out.get(id.index()).map_or(&[], Vec::as_slice)
    }

    /// Imports that did not resolve.
    #[must_use]
    pub fn dangling(&self) -> &[Dangling] {
        &self.dangling
    }

    /// Display name: the module name, or the loose file's path, quoted;
    /// `None` for an id beyond the graph.
    #[must_use]
    pub fn label(&self, id: NodeId) -> Option<String> {
        Some(match self.node(id)? {
            Node::Module { name, .. } => name.quoted().to_string(),
            Node::Loose(path) => quote(path, DETAIL),
        })
    }

    /// Breadth-first search from `roots`, expanding only nodes `expand`
    /// admits. Every reached node records the node it was reached from; a
    /// root beyond the graph is never reached.
    #[must_use]
    pub fn reach(&self, roots: &[NodeId], expand: impl Fn(NodeId) -> bool) -> Reach {
        let mut parent = BTreeMap::new();
        let mut queue = VecDeque::new();
        for &root in roots.iter().filter(|root| root.index() < self.nodes.len()) {
            if parent.insert(root, None).is_none() {
                queue.push_back(root);
            }
        }
        while let Some(at) = queue.pop_front() {
            if !expand(at) {
                continue;
            }
            for &next in self.imports(at) {
                if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(next) {
                    let _ = slot.insert(Some(at));
                    queue.push_back(next);
                }
            }
        }
        Reach { parent }
    }
}

/// What a search reached, with a shortest route back to a root for each.
#[derive(Clone, Debug, Default)]
pub struct Reach {
    parent: BTreeMap<NodeId, Option<NodeId>>,
}

impl Reach {
    /// Every reached node, roots included, in node order.
    pub fn nodes(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.parent.keys().copied()
    }

    /// Whether `id` was reached.
    #[must_use]
    pub fn contains(&self, id: NodeId) -> bool {
        self.parent.contains_key(&id)
    }

    /// A shortest import chain from a root to `id`, root first; `None`
    /// when the search did not reach `id`.
    #[must_use]
    pub fn path(&self, id: NodeId) -> Option<Vec<NodeId>> {
        let _ = self.parent.get(&id)?;
        let mut path = vec![id];
        let mut at = id;
        while let Some(&Some(previous)) = self.parent.get(&at) {
            path.push(previous);
            at = previous;
        }
        path.reverse();
        Some(path)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use proptest::prelude::*;

    use super::*;

    /// A change to a set, by node index, indices past its length included.
    #[derive(Clone, Debug)]
    enum Change {
        Insert(usize),
        Remove(usize),
        Union(Vec<usize>),
        Subtract(Vec<usize>),
    }

    fn change() -> impl Strategy<Value = Change> {
        let indices = || prop::collection::vec(0..200_usize, 0..24);
        prop_oneof![
            (0..200_usize).prop_map(Change::Insert),
            (0..200_usize).prop_map(Change::Remove),
            indices().prop_map(Change::Union),
            indices().prop_map(Change::Subtract),
        ]
    }

    /// The set over `len` nodes holding `indices`, those below it.
    fn set_of(len: usize, indices: &[usize]) -> (NodeSet, BTreeSet<usize>) {
        let mut set = NodeSet::new(len);
        for &index in indices {
            set.insert(NodeId::of(index));
        }
        (
            set,
            indices
                .iter()
                .copied()
                .filter(|&index| index < len)
                .collect(),
        )
    }

    proptest! {
        #[test]
        fn a_node_set_is_the_set_of_its_ids_below_its_length(
            len in 0..150_usize,
            other in 0..200_usize,
            changes in prop::collection::vec(change(), 0..32),
            probes in prop::collection::vec(0..200_usize, 0..24),
        ) {
            let mut set = NodeSet::new(len);
            let mut model = BTreeSet::new();
            for change in changes {
                match change {
                    Change::Insert(index) => {
                        set.insert(NodeId::of(index));
                        if index < len {
                            let _ = model.insert(index);
                        }
                    }
                    Change::Remove(index) => {
                        set.remove(NodeId::of(index));
                        let _ = model.remove(&index);
                    }
                    Change::Union(indices) => {
                        let (more, held) = set_of(other, &indices);
                        set.union(&more);
                        model.extend(held.into_iter().filter(|&index| index < len));
                    }
                    Change::Subtract(indices) => {
                        let (less, held) = set_of(other, &indices);
                        set.subtract(&less);
                        model.retain(|index| !held.contains(index));
                    }
                }
                let held: BTreeSet<usize> = set.iter().map(NodeId::index).collect();
                prop_assert_eq!(&held, &model);
                prop_assert_eq!(set.is_empty(), model.is_empty());
            }
            for &probe in &probes {
                prop_assert_eq!(set.contains(NodeId::of(probe)), model.contains(&probe));
            }
            let (probed, held) = set_of(other, &probes);
            prop_assert_eq!(set.intersects(&probed), !model.is_disjoint(&held));
        }
    }

    #[test]
    fn only_a_reached_node_has_a_path() {
        let mut graph = Graph::default();
        let ids: Vec<NodeId> = ["a", "b", "c"]
            .iter()
            .map(|path| graph.push(Node::Loose((*path).to_owned())))
            .collect();
        graph.out[0].push(ids[1]);
        let beyond = NodeId::of(graph.len());
        let reach = graph.reach(&[ids[0], beyond], |_| true);
        assert_eq!(reach.path(ids[0]), Some(vec![ids[0]]));
        assert_eq!(reach.path(ids[1]), Some(vec![ids[0], ids[1]]));
        assert_eq!(reach.path(ids[2]), None);
        assert_eq!(reach.path(beyond), None);
        assert_eq!(reach.nodes().collect::<Vec<_>>(), [ids[0], ids[1]]);
        // Every query answers an id beyond the graph with nothing.
        assert!(graph.node(beyond).is_none() && graph.label(beyond).is_none());
        assert!(graph.imports(beyond).is_empty() && !graph.unread(beyond));
    }
}
