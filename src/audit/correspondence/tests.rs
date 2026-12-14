use super::*;
use proptest::prelude::*;

fn limits() -> Limits {
    Limits {
        declarations: NonZeroUsize::new(64).unwrap(),
        atoms: NonZeroUsize::new(4096).unwrap(),
        bytes: NonZeroUsize::new(65536).unwrap(),
    }
}

fn encode<'a>(names: &'a [String], edges: &[Vec<u8>], literal: &'a str) -> Vec<Vec<Atom<'a>>> {
    edges
        .iter()
        .map(|row| {
            let mut atoms = vec![Atom::Value(literal), Atom::Reference("external")];
            atoms.extend(
                row.iter()
                    .map(|edge| Atom::Reference(names[usize::from(*edge) % names.len()].as_str())),
            );
            atoms
        })
        .collect()
}

proptest! {
    // Both endpoints are generated from an abstract graph. The target's
    // declaration order is reversed independently of its reference labels.
    #[test]
    fn renaming_preserves_generated_graphs(
        edges in prop::collection::vec(prop::collection::vec(any::<u8>(), 0..12), 1..16),
        literal in ".{0,24}",
        order in any::<usize>(),
    ) {
        let source_names: Vec<_> = (0..edges.len()).map(|i| format!("source.{i}")).collect();
        let target_names: Vec<_> = (0..edges.len()).map(|i| format!("target.{i}")).collect();
        let source_atoms = encode(&source_names, &edges, &literal);
        let target_atoms = encode(&target_names, &edges, &literal);
        let source: Vec<_> = source_names.iter().zip(&source_atoms)
            .map(|(name, atoms)| Declaration { name, atoms }).collect();
        let mut target: Vec<_> = target_names.iter().zip(&target_atoms)
            .map(|(name, atoms)| Declaration { name, atoms }).collect();
        target.reverse();
        target.rotate_left(order % edges.len());
        let mut renames: Vec<_> = source_names.iter().zip(&target_names)
            .map(|(source, target)| Rename { source, target }).collect();
        renames.reverse();
        let witness = audit(&source, &target, &renames, limits()).unwrap();
        prop_assert_eq!(witness.source().len(), edges.len());
        prop_assert_eq!(witness.target().len(), edges.len());
        prop_assert_eq!(witness.renames().len(), edges.len());

        prop_assert_eq!(audit(&source, &target[1..], &renames, limits()).unwrap_err(),
            if edges.len() == 1 { Error::Empty(Side::Target) } else { Error::Cardinality });
        prop_assert_eq!(audit(&source, &target, &renames[1..], limits()).unwrap_err(), Error::Cardinality);
    }

    #[test]
    fn values_are_never_renamed(value in ".{0,64}") {
        let changed = format!("{value}!");
        let a = [Declaration { name: "a", atoms: &[Atom::Value(&value)] }];
        let b = [Declaration { name: "b", atoms: &[Atom::Value(&changed)] }];
        let map = [Rename { source: "a", target: "b" }];
        prop_assert_eq!(audit(&a, &b, &map, limits()).unwrap_err(),
            Error::AtomMismatch { declaration: 0, atom: 0 });
    }

    #[test]
    fn wrong_local_reference_is_refused(size in 2usize..16, picked in any::<usize>()) {
        let from: Vec<_> = (0..size).map(|i| format!("source.{i}")).collect();
        let to: Vec<_> = (0..size).map(|i| format!("target.{i}")).collect();
        let picked = picked % size;
        let source_atoms: Vec<_> = from.iter().map(|name| [Atom::Reference(name)]).collect();
        let mut target_atoms: Vec<_> = to.iter().map(|name| [Atom::Reference(name)]).collect();
        target_atoms[picked] = [Atom::Reference(&to[(picked + 1) % size])];
        let source: Vec<_> = from.iter().zip(&source_atoms)
            .map(|(name, atoms)| Declaration { name, atoms }).collect();
        let target: Vec<_> = to.iter().zip(&target_atoms)
            .map(|(name, atoms)| Declaration { name, atoms }).collect();
        let map: Vec<_> = from.iter().zip(&to).map(|(source, target)| Rename { source, target }).collect();
        prop_assert_eq!(audit(&source, &target, &map, limits()).unwrap_err(),
            Error::AtomMismatch { declaration: picked, atom: 0 });
    }

    #[test]
    fn budget_addition_is_total_and_transactional(total in any::<usize>(), amount in any::<usize>(), limit in any::<usize>()) {
        let mut observed = total;
        let accepted = add_bounded(&mut observed, amount, limit);
        let sum = total as u128 + amount as u128;
        prop_assert_eq!(accepted, sum <= limit as u128);
        prop_assert_eq!(observed as u128, if accepted { sum } else { total as u128 });
    }

    #[test]
    fn atom_kind_and_external_identity_are_preserved(value in ".{0,64}") {
        let source = [Declaration { name: "a", atoms: &[Atom::Value(&value)] }];
        let target = [Declaration { name: "b", atoms: &[Atom::Reference(&value)] }];
        let map = [Rename { source: "a", target: "b" }];
        prop_assert!(audit(&source, &target, &map, limits()).is_err());
        let external = format!("external.{value}");
        let source = [Declaration { name: "a", atoms: &[Atom::Reference(&external)] }];
        let target = [Declaration { name: &external, atoms: &[Atom::Reference(&external)] }];
        let map = [Rename { source: "a", target: &external }];
        prop_assert!(matches!(audit(&source, &target, &map, limits()), Err(Error::AtomMismatch { .. })), "external capture must fail");
    }
}

#[test]
fn external_references_cannot_be_captured() {
    let source = [Declaration {
        name: "local",
        atoms: &[Atom::Reference("external")],
    }];
    let target = [Declaration {
        name: "external",
        atoms: &[Atom::Reference("external")],
    }];
    let map = [Rename {
        source: "local",
        target: "external",
    }];
    assert_eq!(
        audit(&source, &target, &map, limits()).unwrap_err(),
        Error::AtomMismatch {
            declaration: 0,
            atom: 0
        }
    );
}

#[test]
fn literal_that_spells_a_declaration_stays_literal() {
    let source = [Declaration {
        name: "a",
        atoms: &[Atom::Value("a")],
    }];
    let target = [Declaration {
        name: "b",
        atoms: &[Atom::Value("a")],
    }];
    let map = [Rename {
        source: "a",
        target: "b",
    }];
    assert!(audit(&source, &target, &map, limits()).is_ok());
}

#[test]
fn malformed_maps_and_records_are_refused() {
    let source = [
        Declaration {
            name: "a",
            atoms: &[Atom::Value("v")],
        },
        Declaration {
            name: "b",
            atoms: &[Atom::Value("v")],
        },
    ];
    let target = [
        Declaration {
            name: "c",
            atoms: &[Atom::Value("v")],
        },
        Declaration {
            name: "d",
            atoms: &[Atom::Value("v")],
        },
    ];
    let map = [
        Rename {
            source: "a",
            target: "c",
        },
        Rename {
            source: "b",
            target: "c",
        },
    ];
    assert_eq!(
        audit(&source, &target, &map, limits()).unwrap_err(),
        Error::DuplicateMapping(Side::Target, 1)
    );
    let map = [
        Rename {
            source: "a",
            target: "c",
        },
        Rename {
            source: "a",
            target: "d",
        },
    ];
    assert_eq!(
        audit(&source, &target, &map, limits()).unwrap_err(),
        Error::DuplicateMapping(Side::Source, 1)
    );
    let map = [
        Rename {
            source: "a",
            target: "c",
        },
        Rename {
            source: "missing",
            target: "d",
        },
    ];
    assert_eq!(
        audit(&source, &target, &map, limits()).unwrap_err(),
        Error::MissingDeclaration(Side::Source, 1)
    );
    assert_eq!(
        audit(&[source[0], source[0]], &target, &map, limits()).unwrap_err(),
        Error::DuplicateDeclaration(Side::Source, 1)
    );
    assert_eq!(
        audit(&[], &target, &map, limits()).unwrap_err(),
        Error::Empty(Side::Source)
    );
}

#[test]
fn ceilings_are_inclusive_and_independent() {
    let source = [Declaration {
        name: "a",
        atoms: &[Atom::Value("x"), Atom::Reference("a")],
    }];
    let target = [Declaration {
        name: "b",
        atoms: &[Atom::Value("x"), Atom::Reference("b")],
    }];
    let map = [Rename {
        source: "a",
        target: "b",
    }];
    let exact = Limits {
        declarations: NonZeroUsize::new(1).unwrap(),
        atoms: NonZeroUsize::new(2).unwrap(),
        bytes: NonZeroUsize::new(3).unwrap(),
    };
    assert!(audit(&source, &target, &map, exact).is_ok());
    assert_eq!(
        audit(
            &source,
            &target,
            &map,
            Limits {
                atoms: NonZeroUsize::new(1).unwrap(),
                ..exact
            }
        )
        .unwrap_err(),
        Error::Limit(Side::Source, Resource::Atoms)
    );
    assert_eq!(
        audit(
            &source,
            &target,
            &map,
            Limits {
                bytes: NonZeroUsize::new(2).unwrap(),
                ..exact
            }
        )
        .unwrap_err(),
        Error::Limit(Side::Source, Resource::Bytes)
    );
}

#[test]
fn mismatch_names_the_mapping_index_after_reordering() {
    let source = [
        Declaration {
            name: "a",
            atoms: &[Atom::Value("old")],
        },
        Declaration {
            name: "b",
            atoms: &[Atom::Value("stable")],
        },
    ];
    let target = [
        Declaration {
            name: "x",
            atoms: &[Atom::Value("new")],
        },
        Declaration {
            name: "y",
            atoms: &[Atom::Value("stable")],
        },
    ];
    let map = [
        Rename {
            source: "b",
            target: "y",
        },
        Rename {
            source: "a",
            target: "x",
        },
    ];
    assert_eq!(
        audit(&source, &target, &map, limits()).unwrap_err(),
        Error::AtomMismatch {
            declaration: 1,
            atom: 0
        }
    );
}
