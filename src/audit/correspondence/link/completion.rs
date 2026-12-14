//! Least completion cost for an already validated local alignment.

use core::cmp::max;

#[derive(Debug)]
pub(super) struct Cost {
    pub(super) declarations: usize,
    pub(super) atoms: usize,
    pub(super) source: usize,
    pub(super) target: usize,
    pub(super) map: usize,
}

#[derive(Debug)]
pub(super) enum Completion<S> {
    Requires {
        declarations: usize,
        atoms: usize,
        bytes: usize,
    },
    // The actual batch determines the link error, even after overflow.
    Overflow,
    // Report this site only if all preceding references hold.
    Blocked(S),
}

impl Cost {
    // Match checked sums explicitly so extraction needs no Try trait model.
    fn with_provider(self, source: usize, target: usize) -> Option<Self> {
        let map = match self.map.checked_add(source) {
            Some(sum) => sum.checked_add(target),
            None => None,
        };
        match (
            self.declarations.checked_add(1),
            self.atoms.checked_add(1),
            self.source.checked_add(source),
            self.target.checked_add(target),
            map,
        ) {
            (Some(declarations), Some(atoms), Some(source), Some(target), Some(map)) => {
                Some(Self {
                    declarations,
                    atoms,
                    source,
                    target,
                    map,
                })
            }
            _ => None,
        }
    }
}

/// Each retained change needs one provider with one empty value atom.
/// The projection supplies its two UTF-8 lengths, or None for an identity.
pub(super) fn minimum<T, S>(
    mut cost: Cost,
    pending: &[T],
    blocked: Option<S>,
    provider: impl Fn(&T) -> Option<(usize, usize)>,
) -> Completion<S> {
    if let Some(site) = blocked {
        return Completion::Blocked(site);
    }
    for r in pending {
        if let Some((source, target)) = provider(r) {
            match cost.with_provider(source, target) {
                Some(next) => cost = next,
                None => return Completion::Overflow,
            }
        }
    }
    Completion::Requires {
        declarations: cost.declarations,
        atoms: cost.atoms,
        bytes: max(max(cost.source, cost.target), cost.map),
    }
}

pub(super) const fn fits<S>(
    min: &Completion<S>,
    declarations: usize,
    atoms: usize,
    bytes: usize,
) -> bool {
    match min {
        Completion::Requires {
            declarations: d,
            atoms: a,
            bytes: b,
        } => *d <= declarations && *a <= atoms && *b <= bytes,
        Completion::Blocked(_) | Completion::Overflow => false,
    }
}
