//! Ordered passes over borrowed records. Keep collection operations in the caller.

use super::{
    Atom, Declaration, Destination, Error, Reference, Rename, Resource, Side, Site, add_bounded,
};

// A single fallible loop lets the translator handle nested passes and
// makes the state returned by each successful callback explicit.
fn fold_records<T, S>(
    items: &[T],
    mut state: S,
    step: impl Fn(S, usize, &T) -> Result<S, Error>,
) -> Result<S, Error> {
    for (i, item) in items.iter().enumerate() {
        state = step(state, i, item)?;
    }
    Ok(state)
}

// Alignment and the arity check establish equal lengths before each pass.
fn paired<T, U, S>(
    left: &[T],
    right: &[U],
    state: S,
    step: impl Fn(S, usize, &T, &U) -> Result<S, Error>,
) -> Result<S, Error> {
    fold_records(left, state, |s, i, a| step(s, i, a, &right[i]))
}

fn atom_bytes(atom: Atom<'_>) -> usize {
    match atom {
        Atom::Value(s) => s.len(),
        Atom::Reference(s) => s.len(),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Totals {
    pub(super) atoms: usize,
    pub(super) bytes: usize,
}

fn charge<T>(
    mut totals: Totals,
    name: &str,
    atoms: &[T],
    size: impl Fn(&T) -> usize,
    position: usize,
    side: Side,
    limits: (usize, usize),
) -> Result<Totals, Error> {
    let (atom_limit, byte_limit) = limits;
    let count = atoms.len();
    if name.is_empty() {
        return Err(Error::EmptyName(side, position));
    }
    if count == 0 {
        return Err(Error::EmptyDeclaration(side, position));
    }
    if !add_bounded(&mut totals.atoms, count, atom_limit) {
        return Err(Error::Limit(side, Resource::Atoms));
    }
    if !add_bounded(&mut totals.bytes, name.len(), byte_limit) {
        return Err(Error::Limit(side, Resource::Bytes));
    }
    fold_records(atoms, totals, |mut cost, _, atom| {
        if add_bounded(&mut cost.bytes, size(atom), byte_limit) {
            Ok(cost)
        } else {
            Err(Error::Limit(side, Resource::Bytes))
        }
    })
}

pub(super) fn declarations<'a, F: FnMut(&'a str, usize, usize) -> bool>(
    records: &[Declaration<'a>],
    side: Side,
    atom_limit: usize,
    byte_limit: usize,
    insert: F,
) -> Result<(Totals, F), Error> {
    let empty = Totals { atoms: 0, bytes: 0 };
    fold_records(
        records,
        (empty, insert),
        |(before, mut insert), position, &d| match charge(
            before,
            d.name,
            d.atoms,
            |a| atom_bytes(*a),
            position,
            side,
            (atom_limit, byte_limit),
        ) {
            Err(e) => Err(e),
            Ok(cost) => {
                if insert(d.name, position, cost.bytes - before.bytes) {
                    Ok((cost, insert))
                } else {
                    Err(Error::DuplicateDeclaration(side, position))
                }
            }
        },
    )
}

pub(super) fn mappings<'a, F: FnMut(usize, Rename<'a>) -> Result<(), Error>>(
    records: &[Rename<'a>],
    limit: usize,
    assign: F,
) -> Result<(usize, F), Error> {
    fold_records(
        records,
        (0, assign),
        |(mut bytes, mut assign), position, &r| {
            if r.source.is_empty() || r.target.is_empty() {
                return Err(Error::EmptyName(Side::Map, position));
            }
            if !add_bounded(&mut bytes, r.source.len(), limit)
                || !add_bounded(&mut bytes, r.target.len(), limit)
            {
                return Err(Error::Limit(Side::Map, Resource::Bytes));
            }
            match assign(position, r) {
                Ok(()) => Ok((bytes, assign)),
                Err(e) => Err(e),
            }
        },
    )
}

fn compare_atom<'a>(
    left: Atom<'a>,
    right: Atom<'a>,
    site: Site,
    image: &impl Fn(&'a str) -> Option<&'a str>,
    external: &mut impl FnMut(Reference<'a>) -> bool,
) -> bool {
    match (left, right) {
        (Atom::Value(a), Atom::Value(b)) => a == b,
        (Atom::Reference(a), Atom::Reference(b)) => match image(a) {
            Some(name) => name == b,
            None => external(Reference {
                source: a,
                target: b,
                site,
            }),
        },
        _ => false,
    }
}

fn compare_body<'a, F: FnMut(Reference<'a>) -> bool>(
    d: Declaration<'a>,
    dst: Destination<'a>,
    image: &impl Fn(&'a str) -> Option<&'a str>,
    external: F,
) -> Result<F, Error> {
    let mapping = dst.mapping;
    paired(
        d.atoms,
        dst.target.atoms,
        external,
        |mut external, atom, &left, &right| {
            let site = Site { mapping, atom };
            if compare_atom(left, right, site, image, &mut external) {
                Ok(external)
            } else {
                Err(Error::AtomMismatch {
                    declaration: mapping,
                    atom,
                })
            }
        },
    )
}

pub(super) fn compare<'a, F: FnMut(Reference<'a>) -> bool>(
    source: &[Declaration<'a>],
    destinations: &[Destination<'a>],
    image: impl Fn(&'a str) -> Option<&'a str>,
    external: F,
) -> Result<F, Error> {
    paired(source, destinations, external, |external, i, &d, &dst| {
        if d.atoms.len() != dst.target.atoms.len() {
            return Err(Error::Arity(i));
        }
        compare_body(d, dst, &image, external)
    })
}
