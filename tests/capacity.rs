//! One-reference clients from the fixed family in formal/Capacity.lean.

use std::collections::BTreeSet;

use merci::audit::correspondence::{
    Atom, Declaration, Error, Limits, Rename, audit, link, prepare,
};

fn names(prefix: char, n: usize) -> Vec<String> {
    (0..n)
        .map(|i| format!("{prefix}{}", "x".repeat(i)))
        .collect()
}

fn data(names: &[String]) -> Vec<Declaration<'_>> {
    names
        .iter()
        .map(|name| Declaration {
            name,
            atoms: &[Atom::Value("")],
        })
        .collect()
}

// Source and target stay fixed. Recover the permutation from Boolean answers
// alone, checking that each negative answer has the right cause.
fn observed_images(order: &[usize]) -> Vec<usize> {
    let n = order.len();
    let originals = names('s', n);
    let candidates = names('t', n);
    let source = data(&originals);
    let target = data(&candidates);
    let map: Vec<_> = originals
        .iter()
        .zip(order)
        .map(|(source, &i)| Rename {
            source,
            target: &candidates[i],
        })
        .collect();
    let mass = originals
        .iter()
        .chain(&candidates)
        .map(String::len)
        .sum::<usize>();
    let limits = Limits {
        declarations: (n + 1).try_into().unwrap(),
        atoms: (n + 1).try_into().unwrap(),
        bytes: (2 * (mass + 1)).try_into().unwrap(),
    };
    let provider = prepare(&source, &target, &map, limits).unwrap();
    link(&[&provider], limits).unwrap();
    let identity = [Rename {
        source: "z",
        target: "z",
    }];
    let mut images = Vec::new();
    for x in &originals {
        let before = [Declaration {
            name: "z",
            atoms: &[Atom::Reference(x)],
        }];
        let mut image = None;
        for (position, y) in candidates.iter().enumerate() {
            let after = [Declaration {
                name: "z",
                atoms: &[Atom::Reference(y)],
            }];
            let client = prepare(&before, &after, &identity, limits).unwrap();
            let linked = link(&[&provider, &client], limits).map(|_| ());
            let direct = audit(
                &[&source[..], &before].concat(),
                &[&target[..], &after].concat(),
                &[&map[..], &identity].concat(),
                limits,
            )
            .map(|_| ());
            assert_eq!(linked, direct);
            match linked {
                Ok(()) => assert!(image.replace(position).is_none()),
                Err(error) => assert_eq!(
                    error,
                    Error::AtomMismatch {
                        declaration: n,
                        atom: 0
                    }
                ),
            }
        }
        images.push(image.unwrap());
    }
    assert_eq!(images, order);
    images
}

fn permutations(order: &mut [usize], fixed: usize, visit: &mut impl FnMut(&[usize])) {
    if fixed == order.len() {
        visit(order);
        return;
    }
    for next in fixed..order.len() {
        order.swap(fixed, next);
        permutations(order, fixed + 1, visit);
        order.swap(fixed, next);
    }
}

#[test]
fn restricting_clients_to_k_sources_gives_the_falling_factorial() {
    let mut states: [_; 6] = std::array::from_fn(|_| BTreeSet::new());
    permutations(&mut [0, 1, 2, 3, 4], 0, &mut |order| {
        let images = observed_images(order);
        for (k, seen) in states.iter_mut().enumerate() {
            seen.insert(images[..k].to_vec());
        }
    });
    assert_eq!(
        states.each_ref().map(BTreeSet::len),
        [1, 5, 20, 60, 120, 120]
    );
}

#[test]
fn the_fifty_fifth_source_separates_two_maps_at_the_same_budget() {
    let mut order: Vec<_> = (0..58).collect();
    let left = observed_images(&order);
    order.swap(54, 55);
    let right = observed_images(&order);
    assert_eq!(left[..54], right[..54]);
    assert_ne!(left[..55], right[..55]);
}
