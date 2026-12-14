//! A prepared fragment is reusable across link contexts, never a standalone proof.

use merci::audit::correspondence::{
    Atom::{self, Reference, Value},
    Declaration, Error, Limits, Rename, Resource, Side, audit, link, prepare,
};
use proptest::prelude::*;

fn limits(declarations: usize, atoms: usize, bytes: usize) -> Limits {
    Limits {
        declarations: declarations.try_into().unwrap(),
        atoms: atoms.try_into().unwrap(),
        bytes: bytes.try_into().unwrap(),
    }
}

fn generous() -> Limits {
    limits(usize::MAX, usize::MAX, usize::MAX)
}

fn declaration<'a>(name: &'a str, atoms: &'a [Atom<'a>]) -> Declaration<'a> {
    Declaration { name, atoms }
}

fn rename<'a>(source: &'a str, target: &'a str) -> Rename<'a> {
    Rename { source, target }
}

#[test]
fn the_same_client_distinguishes_opposite_cycles() {
    let l = generous();
    let source = [declaration("client", &[Reference("a")])];
    let target = [declaration("client", &[Reference("b")])];
    let names = [rename("client", "client")];
    let client = prepare(&source, &target, &names, l).unwrap();
    let triple = ["a", "b", "c"].map(|name| declaration(name, &[Value("v")]));
    let forward = [rename("a", "b"), rename("b", "c"), rename("c", "a")];
    let reverse = [rename("a", "c"), rename("b", "a"), rename("c", "b")];
    let right = prepare(&triple, &triple, &forward, l).unwrap();
    let wrong = prepare(&triple, &triple, &reverse, l).unwrap();

    assert_eq!(link(&[], l).unwrap_err(), Error::Empty(Side::Source));
    assert!(link(&[&client], l).is_err());
    link(&[&client, &right], l).unwrap();
    assert_eq!(
        link(&[&wrong, &client], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 3,
            atom: 0
        }
    );
    link(&[&right, &client], l).unwrap();
}

#[test]
fn two_clients_can_be_each_others_providers() {
    let l = generous();
    let source = [
        declaration("x", &[Reference("y"), Reference("y")]),
        declaration("y", &[Reference("x")]),
    ];
    let target = [
        declaration("x1", &[Reference("y1"), Reference("y1")]),
        declaration("y1", &[Reference("x1")]),
    ];
    let map = [rename("x", "x1"), rename("y", "y1")];
    let left = prepare(&source[..1], &target[..1], &map[..1], l).unwrap();
    let right = prepare(&source[1..], &target[1..], &map[1..], l).unwrap();
    for single in [&left, &right] {
        assert!(single.can_complete(l));
        assert!(link(&[single], l).is_err());
    }
    link(&[&left, &right], l).unwrap();
    link(&[&right, &left], l).unwrap();
}

#[test]
fn unchanged_references_can_be_redirected_or_captured() {
    let l = generous();
    let source = [declaration("old", &[Value("unit")])];
    let target = [declaration("new", &[Value("unit")])];
    let names = [rename("old", "new")];
    let provider = prepare(&source, &target, &names, l).unwrap();
    for name in ["old", "new", "", "external"] {
        let atoms = [Value("old"), Reference(name)];
        let body = [declaration("caller", &atoms)];
        let map = [rename("caller", "caller")];
        let client = prepare(&body, &body, &map, l).unwrap();
        link(&[&client], l).unwrap();
        assert_eq!(
            link(&[&client, &provider], l).is_ok(),
            name.is_empty() || name == "external"
        );
    }
}

#[test]
fn source_order_selects_the_first_failure_but_coordinates_follow_the_map() {
    let l = generous();
    let source = [
        declaration("one", &[Value("x"), Reference("z"), Reference("z")]),
        declaration("two", &[Reference("a")]),
    ];
    let target = [
        declaration("second", &[Reference("b")]),
        declaration("first", &[Value("x"), Reference("y"), Reference("y")]),
    ];
    let names = [rename("two", "second"), rename("one", "first")];
    let clients = prepare(&source, &target, &names, l).unwrap();
    assert_eq!(
        link(&[&clients], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 1,
            atom: 1
        }
    );
    let old = [declaration("z", &[Reference("one")])];
    let new = [declaration("y", &[Reference("first")])];
    let map = [rename("z", "y")];
    let provider = prepare(&old, &new, &map, l).unwrap();
    assert_eq!(
        link(&[&provider, &clients], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 1,
            atom: 0
        }
    );
}

#[test]
fn independent_orders_preserve_local_images_and_charge_one_external_provider() {
    let source = [
        declaration(
            "s",
            &[Value("猫"), Reference("τ"), Reference("é"), Reference("o")],
        ),
        declaration(
            "τ",
            &[
                Reference("s"),
                Reference("é"),
                Reference("free"),
                Reference(""),
            ],
        ),
        declaration("o", &[Reference("τ")]),
    ];
    let target = [
        declaration("c", &[Reference("b")]),
        declaration(
            "α",
            &[
                Value("猫"),
                Reference("b"),
                Reference("e\u{301}"),
                Reference("c"),
            ],
        ),
        declaration(
            "b",
            &[
                Reference("α"),
                Reference("e\u{301}"),
                Reference("free"),
                Reference(""),
            ],
        ),
    ];
    let names = [rename("τ", "b"), rename("o", "c"), rename("s", "α")];
    let clients = prepare(&source, &target, &names, generous()).unwrap();
    assert_eq!(
        link(&[&clients], generous()).unwrap_err(),
        Error::AtomMismatch {
            declaration: 2,
            atom: 2
        }
    );

    // Local charges are 21, 22 and 8 bytes. Both occurrences of é
    // require the same provider, adding 2, 3 and 5 bytes respectively.
    let old = [declaration("é", &[Value("")])];
    let new = [declaration("e\u{301}", &[Value("")])];
    let map = [rename("é", "e\u{301}")];
    let provider = prepare(&old, &new, &map, generous()).unwrap();
    let exact = limits(4, 10, 25);
    assert!(clients.can_complete(exact));
    link(&[&clients, &provider], exact).unwrap();
    for below in [limits(3, 10, 25), limits(4, 9, 25), limits(4, 10, 24)] {
        assert!(!clients.can_complete(below));
        assert!(link(&[&clients, &provider], below).is_err());
    }
}

#[test]
fn distinct_obligations_for_the_same_name_must_all_hold() {
    let l = generous();
    let before = [declaration("x", &[Reference("a"), Reference("a")])];
    let after = [declaration("x", &[Reference("b"), Reference("c")])];
    let same = [rename("x", "x")];
    let x = prepare(&before, &after, &same, l).unwrap();
    assert!(!x.can_complete(l));
    let old = [declaration("a", &[Value("")])];
    let new = [declaration("b", &[Value("")])];
    let moved = [rename("a", "b")];
    let provider = prepare(&old, &new, &moved, l).unwrap();
    assert_eq!(
        link(&[&x, &provider], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 0,
            atom: 1
        }
    );
}

#[test]
fn competing_sources_preserve_the_first_bad_coordinate_and_later_local_checks() {
    let l = generous();
    let source = [declaration(
        "x",
        &[Reference("a"), Reference("b"), Value("v")],
    )];
    let target = [declaration(
        "x",
        &[Reference("a"), Reference("a"), Value("v")],
    )];
    let names = [rename("x", "x")];
    let fragment = prepare(&source, &target, &names, l).unwrap();
    assert!(!fragment.can_complete(l));
    assert_eq!(
        link(&[&fragment], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 0,
            atom: 1
        }
    );
    let changed = [declaration(
        "x",
        &[Reference("a"), Reference("a"), Value("w")],
    )];
    assert_eq!(
        prepare(&source, &changed, &names, l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 0,
            atom: 2
        }
    );

    let old = [declaration("a", &[Value("")])];
    let new = [declaration("z", &[Value("")])];
    let moved = [rename("a", "z")];
    let provider = prepare(&old, &new, &moved, l).unwrap();
    assert_eq!(
        link(&[&fragment, &provider], l).unwrap_err(),
        Error::AtomMismatch {
            declaration: 0,
            atom: 0
        }
    );
}

#[test]
fn local_refusals_cannot_be_deferred_to_another_fragment() {
    let l = generous();
    let source = [declaration("old", &[Reference("old")])];
    let map = [rename("old", "new")];
    for candidate in [Reference("old"), Value("new")] {
        let body = [candidate];
        let target = [declaration("new", &body)];
        assert_eq!(
            prepare(&source, &target, &map, l).unwrap_err(),
            Error::AtomMismatch {
                declaration: 0,
                atom: 0
            }
        );
    }
    assert_eq!(
        prepare(&source, &source, &[], l).unwrap_err(),
        Error::Cardinality
    );
    assert_eq!(
        prepare(&source, &source, &map, l).unwrap_err(),
        Error::MissingDeclaration(Side::Target, 0)
    );
    let identity = [rename("old", "old")];
    assert_eq!(
        prepare(&source, &source, &identity, limits(1, 1, 5)).unwrap_err(),
        Error::Limit(Side::Source, Resource::Bytes)
    );
}

#[test]
fn limits_and_duplicate_names_have_the_same_precedence_as_a_direct_audit() {
    let l = generous();
    let left = [declaration("x", &[Value("")])];
    let right = [
        declaration("x", &[Value("")]),
        declaration("y", &[Value("long")]),
    ];
    let keep = [rename("x", "x"), rename("y", "y")];
    let a = prepare(&left, &left, &keep[..1], l).unwrap();
    let b = prepare(&right, &right, &keep, l).unwrap();
    let parts = [&a, &b];
    assert_eq!(
        link(&parts, limits(2, 1, 1)).unwrap_err(),
        Error::Limit(Side::Source, Resource::Declarations)
    );
    assert_eq!(
        link(&parts, limits(3, 1, 1)).unwrap_err(),
        Error::Limit(Side::Source, Resource::Atoms)
    );
    assert_eq!(
        link(&parts, limits(3, 2, 1)).unwrap_err(),
        Error::Limit(Side::Source, Resource::Bytes)
    );
    assert_eq!(
        link(&parts, limits(3, 2, 2)).unwrap_err(),
        Error::DuplicateDeclaration(Side::Source, 1)
    );
    let z = [declaration("z", &[Value("")])];
    let mapping = [rename("z", "x")];
    let other = prepare(&z, &left, &mapping, l).unwrap();
    assert_eq!(
        link(&[&a, &other], l).unwrap_err(),
        Error::DuplicateDeclaration(Side::Target, 1)
    );
    let identity = [rename("z", "z")];
    let c = prepare(&z, &z, &identity, l).unwrap();
    assert_eq!(
        link(&[&a, &c], limits(2, 2, 3)).unwrap_err(),
        Error::Limit(Side::Map, Resource::Bytes)
    );
    link(&[&a, &c], limits(2, 2, 4)).unwrap();
}

#[test]
fn duplicate_demands_charge_one_provider_against_each_ceiling() {
    // The three threshold cases from Completion.Examples.boundaries.
    for (x, y, bytes) in [("λ", "b", 8), ("a", "λ", 8), ("a", "b", 6)] {
        let before = [Reference(x); 2];
        let after = [Reference(y); 2];
        let source = [declaration("cc", &before)];
        let target = [declaration("cc", &after)];
        let identity = [rename("cc", "cc")];
        let local = limits(1, 2, bytes);
        let part = prepare(&source, &target, &identity, local).unwrap();
        assert!(!part.can_complete(local));
        assert!(!part.can_complete(limits(1, 3, bytes)));
        assert!(!part.can_complete(limits(2, 2, bytes)));
        assert!(!part.can_complete(limits(2, 3, bytes - 1)));
        let exact = limits(2, 3, bytes);
        assert!(part.can_complete(exact));

        // A hypothetical provider is never charged to the actual batch.
        assert_eq!(
            link(&[&part], local).unwrap_err(),
            Error::AtomMismatch {
                declaration: 0,
                atom: 0
            }
        );
        let old = [declaration(x, &[Value("")])];
        let new = [declaration(y, &[Value("")])];
        let map = [rename(x, y)];
        let provider = prepare(&old, &new, &map, exact).unwrap();
        link(&[&part, &provider], exact).unwrap();
    }
}

#[test]
fn an_impossible_pair_cannot_hide_an_earlier_contextual_failure() {
    let l = generous();
    let old = [declaration("a", &[Value("")])];
    let new = [declaration("b", &[Value("")])];
    let moved = [rename("a", "b")];
    let provider = prepare(&old, &new, &moved, l).unwrap();
    let map = [rename("second", "z"), rename("first", "y")];
    for (from, to) in [("", "x"), ("x", ""), ("z", "z"), ("x", "y")] {
        let before = [Reference("a"), Reference(from)];
        let after = [Reference("b"), Reference(to)];
        let source = [
            declaration("first", &before),
            declaration("second", &[Reference("unbound")]),
        ];
        let target = [
            declaration("z", &[Reference("missing")]),
            declaration("y", &after),
        ];
        let bad = prepare(&source, &target, &map, l).unwrap();
        assert!(!bad.can_complete(l));
        assert_eq!(
            link(&[&bad], l).unwrap_err(),
            Error::AtomMismatch {
                declaration: 1,
                atom: 0
            }
        );
        assert_eq!(
            link(&[&provider, &bad], l).unwrap_err(),
            Error::AtomMismatch {
                declaration: 2,
                atom: 1
            }
        );

        let mut changed = target;
        changed[0].atoms = &[Value("local")];
        assert_eq!(
            prepare(&source, &changed, &map, l).unwrap_err(),
            Error::AtomMismatch {
                declaration: 0,
                atom: 0
            }
        );
    }
}

#[test]
fn structural_checks_still_precede_a_guaranteed_first_mismatch() {
    let l = generous();
    let source = [declaration("xx", &[Reference("")])];
    let target = [declaration("yy", &[Reference("a")])];
    let map = [rename("xx", "yy")];
    let bad = prepare(&source, &target, &map, l).unwrap();
    assert!(!bad.can_complete(l));
    assert_eq!(
        link(&[&bad, &bad], l).unwrap_err(),
        Error::DuplicateDeclaration(Side::Source, 1)
    );
    let z = [declaration("z", &[Value("")])];
    let both = [rename("z", "yy")];
    let repeated = [declaration("yy", &[Value("")])];
    let other = prepare(&z, &repeated, &both, l).unwrap();
    assert_eq!(
        link(&[&bad, &other], l).unwrap_err(),
        Error::DuplicateDeclaration(Side::Target, 1)
    );
    for (bytes, side) in [(1, Side::Source), (2, Side::Target), (3, Side::Map)] {
        assert_eq!(
            link(&[&bad], limits(1, 1, bytes)).unwrap_err(),
            Error::Limit(side, Resource::Bytes)
        );
    }
}

// All partial injections available after reserving l -> t. Allow t on the
// source side and l on the target side so the search also covers cycles.
fn provider_maps() -> Vec<Vec<Rename<'static>>> {
    let mut maps = vec![Vec::<Rename>::new()];
    for x in ["a", "β", "t"] {
        for i in 0..maps.len() {
            for y in ["a", "β", "l"] {
                if !maps[i].iter().any(|r| r.target == y) {
                    let mut next = maps[i].clone();
                    next.push(rename(x, y));
                    maps.push(next);
                }
            }
        }
    }
    maps
}

#[test]
fn preflight_agrees_with_exhaustive_provider_search() {
    let maps = provider_maps();
    assert_eq!(maps.len(), 34);
    let pairs: Vec<_> = ["", "a", "β", "t"]
        .into_iter()
        .flat_map(|x| ["", "a", "β", "l", "t"].map(|y| (Reference(x), Reference(y))))
        .collect();
    let budgets = [
        generous(),
        limits(1, 2, 5),
        limits(2, 3, 6),
        limits(3, 3, 10),
        limits(3, 4, 8),
    ];
    for &(x, y) in &pairs {
        for &(u, v) in &pairs {
            let before = [x, u];
            let after = [y, v];
            let original = [declaration("l", &before)];
            let candidate = [declaration("t", &after)];
            let local = [rename("l", "t")];
            let part = prepare(&original, &candidate, &local, generous()).unwrap();
            let mut found = budgets.map(|_| false);
            for entries in &maps {
                let mut source = original.to_vec();
                let mut target = candidate.to_vec();
                let mut renames = local.to_vec();
                for r in entries {
                    source.push(declaration(r.source, &[Value("")]));
                    target.push(declaration(r.target, &[Value("")]));
                    renames.push(*r);
                }
                let extra = (!entries.is_empty())
                    .then(|| prepare(&source[1..], &target[1..], entries, generous()).unwrap());
                for (l, any) in budgets.iter().zip(&mut found) {
                    let direct = audit(&source, &target, &renames, *l).map(|_| ());
                    *any |= direct.is_ok();
                    let linked = match &extra {
                        None => link(&[&part], *l).map(|_| ()),
                        Some(p) => link(&[&part, p], *l).map(|_| ()),
                    };
                    assert_eq!(linked, direct, "{source:?} {target:?} {l:?}");
                }
            }
            assert_eq!(
                budgets.map(|l| part.can_complete(l)),
                found,
                "{before:?} {after:?}"
            );
        }
    }
}

fn encode<'a>(rows: &[(bool, Vec<u8>)], names: &'a [String]) -> Vec<Vec<Atom<'a>>> {
    rows.iter()
        .map(|(_, edges)| {
            edges
                .iter()
                .map(|edge| match edge % 5 {
                    0 => Value("β"),
                    1 => Reference("outside"),
                    _ => Reference(&names[usize::from(*edge) % names.len()]),
                })
                .collect()
        })
        .collect()
}

fn borrows_in_order<'a, T: 'a>(records: impl Iterator<Item = &'a T>, expected: &[T]) -> bool {
    records
        .map(std::ptr::from_ref)
        .eq(expected.iter().map(std::ptr::from_ref))
}

proptest! {
    // Distinct changed pairs form a partial injection, including a cycle.
    // The two spellings of é are different byte strings.
    #[test]
    fn preflight_matches_the_least_utf8_providers(
        demands in prop::collection::vec(prop::sample::select(vec![
            ("", ""), ("free", "free"), ("a", "λ"), ("λ", "a"),
            ("é", "e\u{301}"), ("long name", "x"), ("b", "🧭"),
        ]), 1..48),
    ) {
        let before: Vec<_> = demands.iter().map(|&(s, _)| Reference(s)).collect();
        let after: Vec<_> = demands.iter().map(|&(_, t)| Reference(t)).collect();
        let mut source = vec![declaration("client", &before)];
        let mut target = vec![declaration("new", &after)];
        let mut map = vec![rename("client", "new")];
        let providers: std::collections::BTreeSet<_> =
            demands.iter().copied().filter(|(s, t)| s != t).collect();
        for (s, t) in providers {
            source.push(declaration(s, &[Value("")]));
            target.push(declaration(t, &[Value("")]));
            map.push(rename(s, t));
        }
        let local = prepare(&source[..1], &target[..1], &map[..1], generous()).unwrap();
        let count = map.len();
        let atoms = demands.len() + count - 1;
        let names = |ds: &[Declaration<'_>]| ds.iter().map(|d| d.name.len()).sum::<usize>();
        let original = names(&source) + demands.iter().map(|(s, _)| s.len()).sum::<usize>();
        let candidate = names(&target) + demands.iter().map(|(_, t)| t.len()).sum::<usize>();
        let bytes = original.max(candidate).max(names(&source) + names(&target));
        let exact = limits(count, atoms, bytes);
        prop_assert!(local.can_complete(exact));
        prop_assert_eq!(audit(&source, &target, &map, exact).map(|_| ()), Ok(()));

        // A nonzero ceiling of one has no representable predecessor.
        let below = [
            (count > 1).then(|| limits(count - 1, atoms, bytes)),
            (atoms > 1).then(|| limits(count, atoms - 1, bytes)),
            Some(limits(count, atoms, bytes - 1)),
        ];
        for budget in below.into_iter().flatten() {
            prop_assert!(!local.can_complete(budget));
            prop_assert!(audit(&source, &target, &map, budget).is_err());
        }
    }

    // Every block owns a total bijection. Edges can cross any number of
    // boundaries in either direction, including cycles and repeated references.
    #[test]
    fn partitioning_preserves_outcomes_and_first_refusals(
        rows in prop::collection::vec((any::<bool>(), prop::collection::vec(any::<u8>(), 1..10)), 1..18),
        seed in any::<usize>(),
        fault in 0..5u8,
        bytes in 1usize..640,
        atoms in 1usize..100,
        declarations in 1usize..20,
    ) {
        let n = rows.len();
        let original: Vec<_> = (0..n).map(|i| format!("s{i}")).collect();
        let renamed: Vec<_> = (0..n).map(|i| format!("τ{i}")).collect();
        let before = encode(&rows, &original);
        let mut after = encode(&rows, &renamed);
        let row = &mut after[seed % n];
        let at = seed % row.len();
        match fault {
            1 => row[at] = Reference("unbound"),
            2 => row[at] = Reference(&renamed[seed % n]),
            3 => row[at] = Value("changed"),
            4 => row.push(Value("extra")),
            _ => {}
        }
        let source: Vec<_> = (0..n).map(|i| declaration(&original[i], &before[i])).collect();
        let mut target: Vec<_> = (0..n).map(|i| declaration(&renamed[i], &after[i])).collect();
        let mut map: Vec<_> = (0..n).map(|i| rename(&original[i], &renamed[i])).collect();
        let mut ranges = Vec::new();
        let mut start = 0;
        for (i, (cut, _)) in rows.iter().enumerate() {
            if *cut || i + 1 == n {
                let end = i + 1;
                target[start..end].reverse();
                map[start..end].rotate_left(seed % (end - start));
                ranges.push(start..end);
                start = end;
            }
        }

        let prepared: Result<Vec<_>, _> = ranges.into_iter().map(|r| {
            prepare(&source[r.clone()], &target[r.clone()], &map[r], generous())
        }).collect();
        let direct = |l| audit(&source, &target, &map, l).map(|_| ());
        if fault == 0 {
            prop_assert!(direct(generous()).is_ok());
        }
        match prepared {
            Err(_) => prop_assert!(direct(generous()).is_err()),
            Ok(parts) => {
                let group: Vec<_> = parts.iter().collect();
                for l in [generous(), limits(declarations, atoms, bytes), limits(n, usize::MAX, bytes)] {
                    let linked = link(&group, l);
                    prop_assert_eq!(linked.as_ref().map(|_| ()).map_err(|e| *e), direct(l));
                    if let Ok(result) = linked {
                        prop_assert!(parts.iter().all(|part| part.can_complete(l)));
                        prop_assert!(borrows_in_order(result.source(), &source));
                        prop_assert!(borrows_in_order(result.target(), &target));
                        prop_assert!(borrows_in_order(result.renames(), &map));
                    }
                }
            }
        }
    }
}
