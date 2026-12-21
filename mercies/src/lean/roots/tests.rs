//! Module sets over trees held in memory, through the [`Files`] contract.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    ffi::OsString,
    fmt::Write as _,
};

use proptest::prelude::*;

use super::*;
use crate::lean::{
    tests::{Entry, Tree},
    workspace::{Budget, MAX_INDEX_BYTES},
};

fn name(text: &str) -> ModuleName {
    ModuleName::new(text).unwrap()
}

fn names(set: &ModuleSet) -> Vec<&str> {
    set.members()
        .iter()
        .map(|member| member.name().as_str())
        .collect()
}

fn close_with(
    roots: &[(&str, &Tree)],
    entries: &[&str],
    pending: &[&str],
) -> Result<ModuleSet, SetError> {
    let entries: Vec<ModuleName> = entries.iter().map(|entry| name(entry)).collect();
    let pending: BTreeSet<ModuleName> = pending.iter().map(|entry| name(entry)).collect();
    SourceRoots::index(roots)?.close(&entries, &pending)
}

fn close(roots: &[(&str, &Tree)], entries: &[&str]) -> Result<ModuleSet, SetError> {
    close_with(roots, entries, &[])
}

/// Two roots shaped like `MerCI`'s own: a namespaced library and flat
/// experiments importing it.
fn sample() -> (Tree, Tree) {
    let lean = Tree::new(&[
        ("Merci/A.lean", "import Batteries.Data.List.Perm\n"),
        ("Merci/B.lean", "import Merci.A\n"),
        ("Merci/Unused.lean", "import Nowhere\n"),
    ]);
    let formal = Tree::new(&[
        ("Composition.lean", "import Merci.B\n"),
        ("Prefix.lean", "-- prefix\nimport Merci.B\n"),
        (
            "Obligations.lean",
            "import Prefix\nimport Composition\ndef x := 0\n",
        ),
    ]);
    (lean, formal)
}

#[test]
fn members_follow_imports_then_names_whatever_the_entries() {
    let (lean, formal) = sample();
    let roots = [("lean", &lean), ("tests/formal", &formal)];
    let set = close(&roots, &["Obligations"]).unwrap();
    assert_eq!(
        names(&set),
        ["Merci.A", "Merci.B", "Composition", "Prefix", "Obligations"]
    );
    assert_eq!(set.roots(), ["lean", "tests/formal"]);
    let obligations = &set.members()[4];
    assert_eq!(obligations.root(), 1);
    assert_eq!(obligations.path(), "Obligations.lean");
    assert_eq!(
        obligations.text(),
        "import Prefix\nimport Composition\ndef x := 0\n"
    );
    assert_eq!(obligations.imports(), [MemberId::of(2), MemberId::of(3)]);
    assert_eq!(
        set.external()
            .into_iter()
            .map(ModuleName::as_str)
            .collect::<Vec<_>>(),
        ["Batteries.Data.List.Perm"]
    );
    assert_eq!(set.position(&name("Prefix")), Some(MemberId::of(3)));
    assert!(set.position(&name("Merci.Unused")).is_none());
    let again = close(&roots, &["Prefix", "Obligations", "Merci.A"]).unwrap();
    assert_eq!(again, set);
    assert_eq!(
        set.dependents(&[MemberId::of(2), MemberId::of(99)]),
        [MemberId::of(2), MemberId::of(4)]
    );
}

#[test]
fn an_unprovided_import_under_a_compiled_component_is_refused() {
    let lean = Tree::new(&[
        ("Merci/A.lean", "import Merci.Gone\n"),
        ("Merci/B.lean", "import Other.Gone\n"),
    ]);
    let roots = [("lean", &lean)];
    assert!(matches!(
        close(&roots, &["Merci.A"]),
        Err(SetError::Unprovided { importer, module })
            if importer.as_str() == "Merci.A" && module.as_str() == "Merci.Gone"
    ));
    // Owned under case folding, and by a provided but unread module.
    let folded = Tree::new(&[("Merci/A.lean", "import merci.Gone\n")]);
    assert!(matches!(
        close(&[("lean", &folded)], &["Merci.A"]),
        Err(SetError::Unprovided { module, .. }) if module.as_str() == "merci.Gone"
    ));
    let waits = Tree::new(&[("Merci/P.lean", "import Gen.Funs\nimport Gen.Other\n")]);
    assert!(matches!(
        close_with(&[("lean", &waits)], &["Merci.P"], &["Gen.Funs"]),
        Err(SetError::Unprovided { module, .. }) if module.as_str() == "Gen.Other"
    ));
    // A component no member owns is the search path's.
    let set = close(&roots, &["Merci.B"]).unwrap();
    assert_eq!(set.members()[0].external(), [name("Other.Gone")]);
    assert!(
        matches!(close(&roots, &["Nope"]), Err(SetError::Missing(module)) if module.as_str() == "Nope")
    );
}

#[test]
fn a_producer_output_is_provided_unread() {
    let lean = Tree::new(&[("Merci/Proof.lean", "import Merci.Gen.Funs\nimport Aeneas\n")]);
    let roots = [("lean", &lean)];
    assert!(matches!(
        close(&roots, &["Merci.Proof"]),
        Err(SetError::Unprovided { .. })
    ));
    let set = close_with(
        &roots,
        &["Merci.Proof", "Merci.Gen.Types"],
        &["Merci.Gen.Funs", "Merci.Gen.Types"],
    )
    .unwrap();
    assert_eq!(names(&set), ["Merci.Proof"]);
    assert_eq!(set.members()[0].deferred(), [name("Merci.Gen.Funs")]);
    assert_eq!(set.members()[0].external(), [name("Aeneas")]);
    assert_eq!(
        set.deferred()
            .iter()
            .map(ModuleName::as_str)
            .collect::<Vec<_>>(),
        ["Merci.Gen.Funs", "Merci.Gen.Types"]
    );
}

#[test]
fn two_providers_or_two_spellings_are_refused() {
    let lean = Tree::new(&[("Shared.lean", ""), ("Merci/A.lean", "import Shared\n")]);
    let formal = Tree::new(&[("Shared.lean", "")]);
    let roots = [("lean", &lean), ("tests/formal", &formal)];
    let Err(SetError::Ambiguous(module, paths)) = close(&roots, &["Merci.A"]) else {
        panic!("expected two providers");
    };
    assert_eq!(module.as_str(), "Shared");
    assert_eq!(
        paths,
        [
            PathBuf::from("lean/Shared.lean"),
            PathBuf::from("tests/formal/Shared.lean")
        ]
    );

    let lean = Tree::new(&[("Merci/A.lean", "import merci.B\n"), ("Merci/B.lean", "")]);
    assert!(matches!(
        close(&[("lean", &lean)], &["Merci.A"]),
        Err(SetError::Alias(module, indexed))
            if module.as_str() == "merci.B" && indexed.as_str() == "Merci.B"
    ));
    let upper = Tree::new(&[("Foo.lean", "")]);
    let lower = Tree::new(&[("foo.lean", "")]);
    assert!(matches!(
        close(&[("a", &upper), ("b", &lower)], &["Foo"]),
        Err(SetError::Alias(..))
    ));
}

#[test]
fn a_cycle_is_reported_from_its_smallest_member() {
    let tree = Tree::new(&[
        ("Top.lean", "import C\n"),
        ("C.lean", "import A\n"),
        ("A.lean", "import B\n"),
        ("B.lean", "import C\n"),
        ("Self.lean", "import Self\n"),
    ]);
    let roots = [("r", &tree)];
    let Err(SetError::Cycle(cycle)) = close(&roots, &["Top"]) else {
        panic!("expected a cycle");
    };
    assert_eq!(
        cycle.iter().map(ModuleName::as_str).collect::<Vec<_>>(),
        ["A", "B", "C"]
    );
    assert_eq!(
        SetError::Cycle(cycle).to_string(),
        "import cycle: A imports B imports C imports A"
    );
    assert!(matches!(
        close(&roots, &["Self"]),
        Err(SetError::Cycle(cycle)) if cycle == [name("Self")]
    ));
}

/// A [`Tree`] that records the directories listed and refuses chosen reads,
/// as a file replaced by a link after its listing would be.
struct Watched {
    tree: Tree,
    listed: RefCell<Vec<String>>,
    linked: Vec<&'static str>,
}

impl Files for Watched {
    fn list(&self, path: &str, limit: usize) -> Result<Vec<(OsString, Kind)>, LoadError> {
        self.listed.borrow_mut().push(path.to_owned());
        self.tree.list(path, limit)
    }

    fn read(&self, path: &str, limit: u64) -> Result<Vec<u8>, LoadError> {
        if self.linked.contains(&path) {
            return Err(LoadError::Symlink(PathBuf::from(path)));
        }
        self.tree.read(path, limit)
    }
}

#[test]
fn only_what_an_import_could_name_is_indexed() {
    let mut tree = Tree::new(&[
        ("Merci/A.lean", ""),
        ("my-file.lean", ""),
        ("Dotted.Name.lean", ""),
        (".lake/packages/x/X.lean", ""),
        ("build-out/Y.lean", ""),
        ("Odd.LEAN", ""),
        ("notes.txt", ""),
    ]);
    tree.link("my-link");
    tree.link(".lake/packages/x/L.lean");
    tree.put("build-out/S.lean", Entry::Special);
    tree.put("fifo", Entry::Special);
    let watched = Watched {
        tree,
        listed: RefCell::default(),
        linked: Vec::new(),
    };
    let index = SourceRoots::index(&[("r", &watched)]).unwrap();
    assert_eq!(
        index.modules().map(ModuleName::as_str).collect::<Vec<_>>(),
        ["Merci.A"]
    );
    // A directory no import can spell is never listed.
    assert_eq!(*watched.listed.borrow(), ["", "Merci"]);
}

#[test]
fn a_link_or_a_special_file_is_refused_where_a_lookup_reaches_it() {
    let mut tree = Tree::new(&[
        ("Merci/A.lean", "import Batteries\n"),
        ("Merci/B.lean", "import Merci.L\n"),
        ("Merci/C.lean", "import Merci.Sub.X\n"),
        ("Merci/D.lean", "import S\n"),
        ("Merci/E.lean", "import merci.sub.Y\n"),
    ]);
    tree.link("LICENSE");
    tree.link("Merci/L.lean");
    tree.link("Merci/Sub");
    tree.put("S.lean", Entry::Special);
    let roots = [("lean", &tree)];
    // Unrelated to the closure: not a refusal.
    assert!(close(&roots, &["Merci.A"]).is_ok());
    for (entry, at, link) in [
        ("Merci.B", "lean/Merci/L.lean", true),
        ("Merci.C", "lean/Merci/Sub", true),
        ("Merci.E", "lean/Merci/Sub", true),
        ("Merci.D", "lean/S.lean", false),
    ] {
        let error = close(&roots, &[entry]).unwrap_err();
        assert!(
            matches!(&error, SetError::Load(LoadError::Symlink(path)) if link && path == Path::new(at))
                || matches!(&error, SetError::Load(LoadError::NotRegular(path)) if !link && path == Path::new(at)),
            "{entry}: {error}"
        );
    }
}

#[test]
fn a_link_at_a_file_or_a_directory_refuses_only_what_it_would_hold() {
    let mut file = Tree::new(&[("Foo/Bar.lean", "")]);
    file.link("Foo.lean");
    let roots = [("lean", &file)];
    assert!(close(&roots, &["Foo.Bar"]).is_ok());
    assert!(matches!(
        close(&roots, &["Foo"]),
        Err(SetError::Load(LoadError::Symlink(at))) if at == Path::new("lean/Foo.lean")
    ));
    let mut dir = Tree::new(&[("Foo.lean", "")]);
    dir.link("Foo");
    let roots = [("lean", &dir)];
    assert!(close(&roots, &["Foo"]).is_ok());
    assert!(matches!(
        close_with(&roots, &["Foo"], &["Foo.Gen"]),
        Err(SetError::Load(LoadError::Symlink(at))) if at == Path::new("lean/Foo")
    ));
}

#[test]
fn a_pending_module_is_spelled_once_among_files_and_pending_modules() {
    let tree = Tree::new(&[("Merci/Demo/TYPES.lean", ""), ("Merci/P.lean", "")]);
    let roots = [("lean", &tree)];
    assert!(matches!(
        close_with(&roots, &["Merci.P"], &["Merci.Demo.Types"]),
        Err(SetError::Alias(module, indexed))
            if module.as_str() == "Merci.Demo.Types" && indexed.as_str() == "Merci.Demo.TYPES"
    ));
    assert!(matches!(
        close_with(&roots, &["Merci.P"], &["Gen.Funs", "Gen.FUNS"]),
        Err(SetError::Alias(..))
    ));
    // Validated even when nothing is read.
    assert!(matches!(
        close_with(&[], &["Gen.Funs"], &["Gen.Funs", "Gen.FUNS"]),
        Err(SetError::Alias(..))
    ));
    assert!(close_with(&roots, &["Merci.P"], &["Merci.Demo.TYPES"]).is_ok());
}

#[test]
fn what_an_index_and_a_set_keep_is_charged() {
    let long = "L".repeat(200);
    let mut files = Vec::new();
    for wide in 0..8 {
        files.push((format!("{long}/{long}/W{wide}/M.lean"), String::new()));
    }
    let mut imports = String::new();
    for at in 0..16 {
        let _ = writeln!(imports, "import Ext{long}{at}");
    }
    files.push((format!("{long}/Top.lean"), imports.clone()));
    let refs: Vec<(&str, &str)> = files
        .iter()
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();
    let tree = Tree::new(&refs);
    let index = SourceRoots::index(&[("lean", &tree)]).unwrap();
    // Each directory's whole path is held on the stack until it is listed.
    let paths: usize = [long.len(), 2 * long.len() + 1]
        .into_iter()
        .chain((0..8).map(|_| 2 * long.len() + 4))
        .sum();
    let (_, indexed) = index.budget.held();
    assert!(indexed >= paths as u64, "{indexed} < {paths}");
    // Room for the paths and names, not for each import's name twice.
    let top = name(&format!("{long}.Top"));
    let mut index = index;
    let mut nearly = Budget::default();
    let room = usize::try_from(MAX_INDEX_BYTES).unwrap() - imports.len() - 2 * long.len();
    nearly.hold(0, room, "").unwrap();
    index.budget = nearly;
    assert!(matches!(
        index.close(&[top], &BTreeSet::new()),
        Err(SetError::Load(LoadError::TooLarge(at)))
            if at == Path::new("lean").join(&long).join("Top.lean")
    ));
}

#[test]
fn pending_modules_are_charged_and_checked_in_one_pass() {
    // Many outputs, none colliding: one folded map, not a scan per name.
    let pending: Vec<String> = (0..20_000).map(|at| format!("Gen.M{at}")).collect();
    let pending: Vec<&str> = pending.iter().map(String::as_str).collect();
    let set = close_with(&[], &pending, &pending).unwrap();
    assert_eq!(set.deferred().len(), pending.len());
    assert!(set.is_empty());
    // A closure of pending modules alone still keeps their names, charged.
    let mut index = SourceRoots::<Tree>::index(&[]).unwrap();
    let mut nearly = Budget::default();
    let room = usize::try_from(MAX_INDEX_BYTES).unwrap() - "gen.m0".len() - 1;
    nearly.hold(0, room, "").unwrap();
    index.budget = nearly;
    assert!(matches!(
        index.close(&[name("Gen.M0")], &BTreeSet::from([name("Gen.M0")])),
        Err(SetError::Load(LoadError::TooLarge(at))) if at == Path::new("Gen.M0")
    ));
}

#[test]
fn a_member_never_lies_under_a_toolchain_component() {
    let tree = Tree::new(&[
        ("Std/Extra.lean", ""),
        ("init/Mine.lean", ""),
        ("Merci/A.lean", "import Std.Extra\n"),
    ]);
    let roots = [("lean", &tree)];
    for entry in ["Merci.A", "Std.Extra", "init.Mine"] {
        assert!(
            matches!(close(&roots, &[entry]), Err(SetError::Toolchain(_))),
            "{entry}"
        );
    }
    assert!(matches!(
        close_with(&[("lean", &Tree::new(&[("Merci/A.lean", "import Lean.X\n")]))], &["Merci.A"], &["Lean.X"]),
        Err(SetError::Toolchain(module)) if module.as_str() == "Lean.X"
    ));
}

#[test]
fn every_refusal_names_its_root_and_does_not_depend_on_entry_order() {
    let deep = (0..=MAX_DEPTH)
        .map(|level| format!("D{level}"))
        .collect::<Vec<_>>()
        .join("/");
    let tree = Tree::new(&[(&format!("{deep}/X.lean"), "")]);
    assert!(matches!(
        SourceRoots::index(&[("lean", &tree)]),
        Err(SetError::Load(LoadError::TooDeep(at))) if at.starts_with("lean/D0")
    ));

    let watched = Watched {
        tree: Tree::new(&[("Merci/A.lean", "")]),
        listed: RefCell::default(),
        linked: vec!["Merci/A.lean"],
    };
    let index = SourceRoots::index(&[("lean", &watched)]).unwrap();
    assert!(matches!(
        index.close(&[name("Merci.A")], &BTreeSet::new()),
        Err(SetError::Load(LoadError::Symlink(at))) if at == Path::new("lean/Merci/A.lean")
    ));

    let tree = Tree::new(&[("Merci/A.lean", "")]);
    for entries in [["Zz", "Aa"], ["Aa", "Zz"]] {
        assert!(matches!(
            close(&[("lean", &tree)], &entries),
            Err(SetError::Missing(module)) if module.as_str() == "Aa"
        ));
    }
}

#[test]
fn a_member_whose_header_cannot_be_read_is_refused() {
    let mut tree = Tree::new(&[("Bad.lean", "public import X\n")]);
    tree.put("Raw.lean", Entry::File(vec![0xff, 0xfe]));
    let roots = [("lean", &tree)];
    assert!(matches!(
        close(&roots, &["Bad"]),
        Err(SetError::Load(LoadError::Header(at, _))) if at == Path::new("lean/Bad.lean")
    ));
    assert!(matches!(
        close(&roots, &["Raw"]),
        Err(SetError::Load(LoadError::NotUtf8(at))) if at == Path::new("lean/Raw.lean")
    ));
}

/// A generated tree: module `i` is named by `spelling(i)`, lives in root
/// `roots[i]`, imports `edges[i]` (generation indices) and, when
/// `foreign[i]`, a module of a component no root provides.
#[derive(Clone, Debug)]
struct Model {
    roots: Vec<usize>,
    edges: Vec<BTreeSet<usize>>,
    foreign: Vec<bool>,
}

/// Names that do not sort in generation order: a nested prefix on some.
fn spelling(index: usize) -> String {
    match index % 3 {
        0 => format!("M{index}"),
        1 => format!("P.M{index}"),
        _ => format!("Q.R.M{index}"),
    }
}

impl Model {
    fn text(&self, index: usize) -> String {
        let mut text = String::new();
        for &import in &self.edges[index] {
            let _ = writeln!(text, "import {}", spelling(import));
        }
        if self.foreign[index] {
            let _ = writeln!(text, "import Ext.X{index}");
        }
        text.push_str("def x := 0\n");
        text
    }

    fn trees(&self) -> [Tree; 2] {
        let mut trees = [Tree::default(), Tree::default()];
        for index in 0..self.edges.len() {
            let path = format!("{}.lean", spelling(index).replace('.', "/"));
            trees[self.roots[index]].put(&path, Entry::File(self.text(index).into_bytes()));
        }
        trees
    }

    /// Generation indices reachable from `entries`.
    fn closure(&self, entries: &[usize]) -> BTreeSet<usize> {
        let mut seen: BTreeSet<usize> = entries.iter().copied().collect();
        let mut queue: VecDeque<usize> = seen.iter().copied().collect();
        while let Some(at) = queue.pop_front() {
            for &next in &self.edges[at] {
                if seen.insert(next) {
                    queue.push_back(next);
                }
            }
        }
        seen
    }
}

/// An acyclic model: each module imports only modules generated before it.
fn model() -> impl Strategy<Value = Model> {
    (1..12_usize).prop_flat_map(|len| {
        (
            prop::collection::vec(0..2_usize, len),
            (0..len)
                .map(|index| prop::collection::btree_set(0..index.max(1), 0..=index.min(3)))
                .collect::<Vec<_>>(),
            prop::collection::vec(any::<bool>(), len),
        )
            .prop_map(|(roots, edges, foreign)| {
                let edges = edges
                    .into_iter()
                    .enumerate()
                    .map(|(index, set)| set.into_iter().filter(|&to| to < index).collect())
                    .collect();
                Model {
                    roots,
                    edges,
                    foreign,
                }
            })
    })
}

fn load(model: &Model, entries: &[usize]) -> Result<ModuleSet, SetError> {
    let trees = model.trees();
    let names: Vec<String> = entries.iter().map(|&index| spelling(index)).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    close(&[("a", &trees[0]), ("b", &trees[1])], &names)
}

proptest! {
    #[test]
    fn a_set_is_the_closure_in_its_least_topological_order(
        model in model(),
        picks in prop::collection::vec(any::<prop::sample::Index>(), 1..4),
        seeds in prop::collection::vec(any::<prop::sample::Index>(), 0..3),
    ) {
        let len = model.edges.len();
        let entries: Vec<usize> = picks.iter().map(|pick| pick.index(len)).collect();
        let set = load(&model, &entries).unwrap();
        let closure = model.closure(&entries);
        let by_name: BTreeMap<ModuleName, usize> =
            (0..len).map(|index| (name(&spelling(index)), index)).collect();

        // Exactly the closure, each member with its text and its edges.
        let held: BTreeSet<usize> =
            set.members().iter().map(|member| by_name[member.name()]).collect();
        prop_assert_eq!(&held, &closure);
        let mut emitted = BTreeSet::new();
        for (rank, member) in set.members().iter().enumerate() {
            let index = by_name[member.name()];
            prop_assert_eq!(member.text(), model.text(index));
            prop_assert_eq!(member.root(), model.roots[index]);
            let imports: BTreeSet<usize> = member
                .imports()
                .iter()
                .map(|id| {
                    assert!(id.index() < rank, "an import after its importer");
                    by_name[set.member(*id).unwrap().name()]
                })
                .collect();
            prop_assert_eq!(&imports, &model.edges[index]);
            prop_assert_eq!(member.external().len(), usize::from(model.foreign[index]));
            // The least ready name comes next.
            let ready = closure
                .iter()
                .filter(|&&candidate| {
                    !emitted.contains(&candidate)
                        && model.edges[candidate].iter().all(|import| emitted.contains(import))
                })
                .map(|&candidate| name(&spelling(candidate)))
                .min();
            prop_assert_eq!(Some(member.name().clone()), ready);
            let _ = emitted.insert(index);
        }

        // The entries' order and repetition do not matter.
        let mut shuffled = entries.clone();
        shuffled.reverse();
        shuffled.extend(entries.iter().copied());
        prop_assert_eq!(&load(&model, &shuffled).unwrap(), &set);

        // Dependents are the reverse closure within the set.
        let seeds: Vec<MemberId> = seeds
            .iter()
            .map(|seed| MemberId::of(seed.index(set.len().max(1))))
            .collect();
        let mut expected: BTreeSet<usize> = seeds
            .iter()
            .filter(|seed| seed.index() < set.len())
            .map(|seed| by_name[set.member(*seed).unwrap().name()])
            .collect();
        loop {
            let more: BTreeSet<usize> = held
                .iter()
                .copied()
                .filter(|&index| model.edges[index].iter().any(|to| expected.contains(to)))
                .collect();
            if more.is_subset(&expected) {
                break;
            }
            expected.extend(more);
        }
        let found: BTreeSet<usize> = set
            .dependents(&seeds)
            .iter()
            .map(|id| by_name[set.member(*id).unwrap().name()])
            .collect();
        prop_assert_eq!(found, expected);
    }

    #[test]
    fn a_back_edge_is_reported_as_a_cycle_of_imports(
        model in model().prop_filter("a module with an import", |model| {
            model.edges.iter().any(|edges| !edges.is_empty())
        }),
        pick in any::<prop::sample::Index>(),
    ) {
        let mut model = model;
        let importers: Vec<usize> = (0..model.edges.len())
            .filter(|&index| !model.edges[index].is_empty())
            .collect();
        let from = importers[pick.index(importers.len())];
        let to = *model.edges[from].iter().next().unwrap();
        // `to` now imports `from` back.
        let _ = model.edges[to].insert(from);
        let Err(SetError::Cycle(cycle)) = load(&model, &[from]) else {
            panic!("expected a cycle");
        };
        let by_name: BTreeMap<ModuleName, usize> =
            (0..model.edges.len()).map(|index| (name(&spelling(index)), index)).collect();
        prop_assert!(!cycle.is_empty());
        prop_assert_eq!(cycle.iter().min(), cycle.first());
        for (at, next) in cycle.iter().zip(cycle.iter().cycle().skip(1)) {
            prop_assert!(model.edges[by_name[at]].contains(&by_name[next]));
        }
    }
}
