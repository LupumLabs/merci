//! Finite cross-check of the Lean linking law against the bounded Rust audit.

use merci::audit::correspondence::{
    Atom, Declaration, Error, Limits, Rename, Resource, Side, audit, link, prepare,
};

#[derive(Clone, Copy, Debug)]
struct Singleton {
    source: &'static str,
    target: &'static str,
    before: Atom<'static>,
    after: Atom<'static>,
}

impl Singleton {
    // With one declaration, the only possible local reference is a self-reference.
    fn accepted_alone(self) -> bool {
        if self.source.is_empty() || self.target.is_empty() {
            return false;
        }
        match self.before {
            Atom::Reference(name) if name == self.source => {
                self.after == Atom::Reference(self.target)
            }
            Atom::Reference(name) => name != self.target && self.before == self.after,
            Atom::Value(_) => self.before == self.after,
        }
    }

    fn moves_import_of(self, other: Self) -> bool {
        let Atom::Reference(name) = other.before else {
            return false;
        };
        name != other.source
            && self.source != self.target
            && (name == self.source || name == self.target)
    }

    fn compatible(self, other: Self) -> bool {
        self.source != other.source
            && self.target != other.target
            && !self.moves_import_of(other)
            && !other.moves_import_of(self)
    }

    // The three ceilings apply separately, even when their numeric limit is identical.
    fn bytes(self) -> [usize; 3] {
        let size = |atom: Atom<'_>| match atom {
            Atom::Value(s) | Atom::Reference(s) => s.len(),
        };
        [
            self.source.len() + size(self.before),
            self.target.len() + size(self.after),
            self.source.len() + self.target.len(),
        ]
    }
}

struct Records<'a, const N: usize> {
    source: [Declaration<'a>; N],
    target: [Declaration<'a>; N],
    map: [Rename<'a>; N],
}

fn records<const N: usize>(pieces: &[Singleton; N]) -> Records<'_, N> {
    Records {
        source: pieces.each_ref().map(|p| Declaration {
            name: p.source,
            atoms: std::slice::from_ref(&p.before),
        }),
        target: pieces.each_ref().map(|p| Declaration {
            name: p.target,
            atoms: std::slice::from_ref(&p.after),
        }),
        map: pieces.map(|p| Rename {
            source: p.source,
            target: p.target,
        }),
    }
}

fn limits(count: usize, bytes: usize) -> Limits {
    Limits {
        declarations: count.try_into().unwrap(),
        atoms: count.try_into().unwrap(),
        bytes: bytes.try_into().unwrap(),
    }
}

fn observe<const N: usize>(pieces: [Singleton; N], bytes: usize) -> Result<(), Error> {
    let r = records(&pieces);
    audit(&r.source, &r.target, &r.map, limits(N, bytes)).map(|_| ())
}

#[test]
fn linking_every_pair_of_accepted_singletons_agrees_at_each_byte_limit() {
    use Atom::{Reference, Value};
    let names = ["", "a", "b", "β", "c"];
    let atoms = [
        Value(""),
        Value("∗"),
        Reference(""),
        Reference("a"),
        Reference("b"),
        Reference("β"),
        Reference("c"),
        Reference("external"),
    ];
    let mut accepted = Vec::new();
    for source in names {
        for target in names {
            for before in atoms {
                for after in atoms {
                    let piece = Singleton {
                        source,
                        target,
                        before,
                        after,
                    };
                    let expected = piece.accepted_alone();
                    assert_eq!(observe([piece], usize::MAX).is_ok(), expected, "{piece:?}");
                    if expected {
                        accepted.push(piece);
                    }
                }
            }
        }
    }
    assert_eq!(accepted.len(), 116);
    let inputs: Vec<_> = accepted
        .iter()
        .map(|p| records(std::array::from_ref(p)))
        .collect();
    let prepared: Vec<_> = inputs
        .iter()
        .map(|r| prepare(&r.source, &r.target, &r.map, limits(1, usize::MAX)).unwrap())
        .collect();
    for (&p, left) in accepted.iter().zip(&prepared) {
        for (&q, right) in accepted.iter().zip(&prepared) {
            let compatible = p.compatible(q);
            let needed = p
                .bytes()
                .into_iter()
                .zip(q.bytes())
                .map(|(a, b)| a + b)
                .max()
                .unwrap();
            // Two two-byte names and two eight-byte references fit in 20 bytes.
            for bytes in 1..=20 {
                let direct = observe([p, q], bytes);
                assert_eq!(
                    link(&[left, right], limits(2, bytes)).map(|_| ()),
                    direct,
                    "{p:?} with {q:?} at {bytes} bytes"
                );
                assert_eq!(
                    direct.is_ok(),
                    compatible && needed <= bytes,
                    "{p:?} with {q:?} at {bytes} bytes"
                );
            }
        }
    }
}

#[test]
fn identical_name_sets_can_have_different_link_costs() {
    let constant = |name, value| Singleton {
        source: name,
        target: name,
        before: Atom::Value(value),
        after: Atom::Value(value),
    };
    let small = constant("a", "");
    let large = constant("a", "∗");
    let context = constant("b", "y");
    for p in [small, large, context] {
        observe([p], 5).unwrap();
    }
    observe([small, context], 5).unwrap();
    assert_eq!(
        observe([large, context], 5),
        Err(Error::Limit(Side::Source, Resource::Bytes))
    );
}

proptest::proptest! {
    // Empty values consume atom slots even when they contribute no bytes.
    #[test]
    fn linked_costs_have_three_independent_thresholds(
        a in 1usize..32, b in 1usize..32, value in ".{0,24}"
    ) {
        let left = vec![Atom::Value(""); a];
        let right = vec![Atom::Value(&value); b];
        let declarations = [
            Declaration { name: "a", atoms: &left },
            Declaration { name: "β", atoms: &right },
        ];
        let map = declarations.map(|d| Rename { source: d.name, target: d.name });
        let check = |count: usize, atoms: usize, bytes: usize| {
            let limits = Limits {
                declarations: count.try_into().unwrap(),
                atoms: atoms.try_into().unwrap(),
                bytes: bytes.try_into().unwrap(),
            };
            audit(&declarations, &declarations, &map, limits).is_ok()
        };
        let atoms = a + b;
        let bytes = (3 + b * value.len()).max(6);
        proptest::prop_assert!(check(2, atoms, bytes));
        proptest::prop_assert!(!check(1, atoms, bytes));
        proptest::prop_assert!(!check(2, atoms - 1, bytes));
        proptest::prop_assert!(!check(2, atoms, bytes - 1));
    }
}
