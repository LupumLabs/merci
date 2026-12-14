//! Deferred reference checking for assemblies of independently prepared fragments.

mod completion;

use std::collections::{BTreeMap, BTreeSet};

use completion::{Completion, Cost};

use super::{
    Alignment, Declaration, Error, Limits, Reference, Rename, Resource, Side, Site, add_bounded,
};

/// A local bijection whose external references still need a linking context.
///
/// Preparation borrows the exact inputs and caches pending reference pairs.
/// Even an unchanged reference can be captured by a provider. Only [`link`]
/// can validate the whole set.
#[must_use = "a prepared fragment still needs to be linked"]
#[derive(Debug)]
pub struct Fragment<'a> {
    source: &'a [Declaration<'a>],
    target: &'a [Declaration<'a>],
    renames: &'a [Rename<'a>],
    images: Vec<&'a str>,
    source_bytes: Vec<usize>,
    target_bytes: Vec<usize>,
    map_bytes: usize,
    atoms: usize,
    peak_bytes: usize,
    pending: Vec<Reference<'a>>,
    completion: Completion<Site>,
}

impl Fragment<'_> {
    /// Can some extension, possibly empty, pass under these combined limits?
    ///
    /// This constant-time preflight allows arbitrary resolved records. Each
    /// distinct changed reference forces one provider. An unchanged reference
    /// may stay external. A positive answer does not certify a particular batch
    /// or establish that real providers exist. Use [`link`] for diagnostics.
    #[must_use]
    pub const fn can_complete(&self, limits: Limits) -> bool {
        completion::fits(
            &self.completion,
            limits.declarations.get(),
            limits.atoms.get(),
            limits.bytes.get(),
        )
    }

    fn resolve(
        &self,
        offset: usize,
        mut holds: impl FnMut(&Reference<'_>) -> bool,
    ) -> Result<(), Error> {
        for r in &self.pending {
            if !holds(r) {
                return Err(r.site.mismatch(offset));
            }
        }
        if let Completion::Blocked(site) = self.completion {
            return Err(site.mismatch(offset));
        }
        Ok(())
    }
}

/// Check a nonempty fragment and defer references outside its source names.
///
/// Keep each declaration with its candidate and map entry in the same
/// fragment. All three slices may have independent orders. Preparation is
/// linear in the input size apart from ordered name and reference lookups.
/// Impossible external demands stop collection, but local checks still run.
/// [`Fragment::can_complete`] tests whether any linking context can succeed.
///
/// # Errors
///
/// Refuses malformed declarations, invalid local bijections, changes to
/// values, kinds, arities or local references, and exceeded local limits.
pub fn prepare<'a>(
    source: &'a [Declaration<'a>],
    target: &'a [Declaration<'a>],
    renames: &'a [Rename<'a>],
    limits: Limits,
) -> Result<Fragment<'a>, Error> {
    let mut source_bytes = Vec::new();
    let mut target_bytes = Vec::new();
    let alignment = Alignment::new(
        source,
        target,
        renames,
        limits,
        |n| source_bytes.push(n),
        |n| target_bytes.push(n),
    )?;
    let (pending, completion) = obligations(&alignment)?;
    let images = alignment
        .destinations
        .iter()
        .map(|destination| destination.target.name)
        .collect();
    Ok(Fragment {
        source,
        target,
        renames,
        images,
        source_bytes,
        target_bytes,
        map_bytes: alignment.map_bytes,
        atoms: alignment.source_index.totals.atoms,
        peak_bytes: alignment
            .source_index
            .totals
            .bytes
            .max(alignment.target_index.totals.bytes)
            .max(alignment.map_bytes),
        pending,
        completion,
    })
}

// Successful pairs form a partial injection including uncaptured identities.
// Keep the first impossible site's coordinates, since an earlier reference
// can still fail first in a particular batch.
fn obligations<'a>(
    alignment: &Alignment<'a>,
) -> Result<(Vec<Reference<'a>>, Completion<Site>), Error> {
    let mut images = BTreeMap::new();
    let mut targets = BTreeSet::new();
    let mut pending = Vec::new();
    let mut blocked = None;
    alignment.compare(|r| {
        if blocked.is_some() || (r.source.is_empty() && r.target.is_empty()) {
            return true;
        }
        let impossible = match images.insert(r.source, r.target) {
            Some(previous) if previous == r.target => return true,
            Some(_) => true,
            None => {
                r.source.is_empty()
                    || r.target.is_empty()
                    || alignment.target_index.names.contains_key(r.target)
                    || !targets.insert(r.target)
            }
        };
        if impossible {
            blocked = Some(r.site);
        } else {
            pending.push(r);
        }
        true
    })?;
    let local = local_cost(
        alignment.source,
        alignment.source_index.totals,
        alignment.target_index.totals,
        alignment.map_bytes,
    );
    let completion = completion::minimum(local, &pending, blocked, provider);
    Ok((pending, completion))
}

// The bijection and equal arities give equal counts on both sides.
fn local_cost(
    declarations: &[Declaration<'_>],
    source: super::traversal::Totals,
    target: super::traversal::Totals,
    map: usize,
) -> Cost {
    Cost {
        declarations: declarations.len(),
        atoms: source.atoms,
        source: source.bytes,
        target: target.bytes,
        map,
    }
}

fn provider(r: &Reference<'_>) -> Option<(usize, usize)> {
    if r.source == r.target {
        None
    } else {
        Some((r.source.len(), r.target.len()))
    }
}

/// A successful audit of the concatenated records, valid only for this assembly.
#[derive(Debug)]
pub struct Linked<'a> {
    fragments: &'a [&'a Fragment<'a>],
}

impl<'a> Linked<'a> {
    /// Original declarations in link order.
    pub fn source(&self) -> impl Iterator<Item = &'a Declaration<'a>> {
        self.fragments.iter().flat_map(|fragment| fragment.source)
    }

    /// Candidate declarations in link order.
    pub fn target(&self) -> impl Iterator<Item = &'a Declaration<'a>> {
        self.fragments.iter().flat_map(|fragment| fragment.target)
    }

    /// The combined bijection in link order.
    pub fn renames(&self) -> impl Iterator<Item = &'a Rename<'a>> {
        self.fragments.iter().flat_map(|fragment| fragment.renames)
    }
}

/// Replay the per-declaration charges in the same order as the direct audit.
/// Aggregating a whole fragment first could hide an earlier duplicate name.
fn assemble<'a, T>(
    declarations: impl Iterator<Item = (&'a Declaration<'a>, usize, T)>,
    side: Side,
    limits: Limits,
) -> Result<BTreeMap<&'a str, T>, Error> {
    let mut names = BTreeMap::new();
    let mut atoms = 0;
    let mut bytes = 0;
    for (position, (declaration, cost, value)) in declarations.enumerate() {
        if !add_bounded(&mut atoms, declaration.atoms.len(), limits.atoms.get()) {
            return Err(Error::Limit(side, Resource::Atoms));
        }
        if !add_bounded(&mut bytes, cost, limits.bytes.get()) {
            return Err(Error::Limit(side, Resource::Bytes));
        }
        if names.insert(declaration.name, value).is_some() {
            return Err(Error::DuplicateDeclaration(side, position));
        }
    }
    Ok(names)
}

/// Check the concatenation of prepared fragments under one set of limits.
///
/// Resolves references in both directions, including cycles. No declaration
/// bodies are rescanned. A single fragment within its actual resource limits
/// needs no new index. Otherwise work depends on declarations and retained
/// reference pairs, with ordered lookups in the combined namespace.
///
/// # Examples
///
/// ```
/// use merci::audit::correspondence::{Atom, Declaration, Limits, Rename, link, prepare};
/// let limits = Limits {
///     declarations: 2.try_into()?, atoms: 2.try_into()?, bytes: 64.try_into()?,
/// };
/// let before = [Declaration { name: "client", atoms: &[Atom::Reference("old")] }];
/// let after = [Declaration { name: "client", atoms: &[Atom::Reference("new")] }];
/// let client = prepare(&before, &after, &[Rename { source: "client", target: "client" }], limits)?;
/// assert!(client.can_complete(limits));
/// assert!(!client.can_complete(Limits { declarations: 1.try_into()?, ..limits }));
/// assert!(link(&[&client], limits).is_err());
/// let old = [Declaration { name: "old", atoms: &[Atom::Value("unit")] }];
/// let new = [Declaration { name: "new", atoms: &[Atom::Value("unit")] }];
/// let provider = prepare(&old, &new, &[Rename { source: "old", target: "new" }], limits)?;
/// let parts = [&client, &provider];
/// let checked = link(&parts, limits)?;
/// assert_eq!(checked.source().count(), 2);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
///
/// Returns the same first refusal and coordinates as [`super::audit`] on
/// the three concatenated slices. Empty assemblies fail.
pub fn link<'a>(fragments: &'a [&'a Fragment<'a>], limits: Limits) -> Result<Linked<'a>, Error> {
    if fragments.is_empty() {
        return Err(Error::Empty(Side::Source));
    }
    let mut count = 0;
    for fragment in fragments {
        if !add_bounded(&mut count, fragment.source.len(), limits.declarations.get()) {
            return Err(Error::Limit(Side::Source, Resource::Declarations));
        }
    }
    // Preparation established local uniqueness and excluded occupied targets.
    // When the actual charges fit, retained pairs need only agree literally.
    if let [only] = fragments
        && only.atoms <= limits.atoms.get()
        && only.peak_bytes <= limits.bytes.get()
    {
        only.resolve(0, |r| r.source == r.target)?;
        return Ok(Linked { fragments });
    }

    let sources = assemble(
        fragments.iter().flat_map(|part| {
            part.source
                .iter()
                .enumerate()
                .map(|(i, d)| (d, part.source_bytes[i], part.images[i]))
        }),
        Side::Source,
        limits,
    )?;
    let targets = assemble(
        fragments.iter().flat_map(|part| {
            part.target
                .iter()
                .enumerate()
                .map(|(i, d)| (d, part.target_bytes[i], ()))
        }),
        Side::Target,
        limits,
    )?;
    // Distinct endpoints make the union of local bijections a bijection.
    let mut map_bytes = 0;
    for fragment in fragments {
        if !add_bounded(&mut map_bytes, fragment.map_bytes, limits.bytes.get()) {
            return Err(Error::Limit(Side::Map, Resource::Bytes));
        }
    }
    let mut offset = 0;
    for fragment in fragments {
        fragment.resolve(offset, |r| match sources.get(r.source) {
            Some(&image) => image == r.target,
            None => r.source == r.target && !targets.contains_key(r.target),
        })?;
        // Each map has exactly as many entries as its source. The total fits.
        offset += fragment.renames.len();
    }
    Ok(Linked { fragments })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::audit::correspondence::Atom::{self, Reference};

    #[test]
    fn a_single_distinct_endpoint_needs_at_most_two_pending_records() {
        let repeated = [Reference("a"); 4096];
        let fan: Vec<_> = ["b", "b", "c", "d"]
            .into_iter()
            .cycle()
            .take(repeated.len())
            .map(Reference)
            .collect();
        let one = [Declaration {
            name: "client",
            atoms: &repeated,
        }];
        let many = [Declaration {
            name: "client",
            atoms: &fan,
        }];
        let map = [Rename {
            source: "client",
            target: "client",
        }];
        let limits = Limits {
            declarations: 1.try_into().unwrap(),
            atoms: repeated.len().try_into().unwrap(),
            bytes: (repeated.len() + "client".len()).try_into().unwrap(),
        };
        for (source, target) in [(&one, &one), (&one, &many), (&many, &one)] {
            let fragment = prepare(source, target, &map, limits).unwrap();
            let blocker = usize::from(matches!(fragment.completion, Completion::Blocked(_)));
            assert!(fragment.pending.len() + blocker <= 2);
        }
    }

    #[test]
    fn an_impossible_demand_retains_no_later_pairs() {
        let map = [Rename {
            source: "x",
            target: "y",
        }];
        let limits = Limits {
            declarations: 1.try_into().unwrap(),
            atoms: 5.try_into().unwrap(),
            bytes: 64.try_into().unwrap(),
        };
        for (left, right) in [("a", "y"), ("y", "y"), ("", "a"), ("a", "")] {
            let before = ["", "v", left, "b", "c"].map(Reference);
            let after = ["", "v", right, "b", "c"].map(Reference);
            let source = [Declaration {
                name: "x",
                atoms: &before,
            }];
            let target = [Declaration {
                name: "y",
                atoms: &after,
            }];
            let fragment = prepare(&source, &target, &map, limits).unwrap();
            assert_eq!(fragment.pending.len(), 1);
            assert_eq!(
                link(&[&fragment], limits).unwrap_err(),
                Error::AtomMismatch {
                    declaration: 0,
                    atom: 2
                }
            );
        }
    }

    #[test]
    fn completion_overflow_does_not_choose_the_link_error() {
        let limits = Limits {
            declarations: 2.try_into().unwrap(),
            atoms: 2.try_into().unwrap(),
            bytes: usize::MAX.try_into().unwrap(),
        };
        let source = [Declaration {
            name: "x",
            atoms: &[Reference("λ")],
        }];
        let target = [Declaration {
            name: "y",
            atoms: &[Reference("b")],
        }];
        let map = [Rename {
            source: "x",
            target: "y",
        }];
        let old = [Declaration {
            name: "λ",
            atoms: &[Atom::Value("")],
        }];
        let new = [Declaration {
            name: "b",
            atoms: &[Atom::Value("")],
        }];
        let moved = [Rename {
            source: "λ",
            target: "b",
        }];
        let provider = prepare(&old, &new, &moved, limits).unwrap();

        // Simulate a large local charge at both the preflight and replay
        // boundaries. The provider adds two, one and three bytes respectively.
        for (side, extra) in [(Side::Source, 2), (Side::Target, 1), (Side::Map, 3)] {
            for excess in 0..=1 {
                let charge = usize::MAX - extra + excess;
                let mut client = prepare(&source, &target, &map, limits).unwrap();
                let mut alignment =
                    Alignment::new(&source, &target, &map, limits, |_| {}, |_| {}).unwrap();
                match side {
                    Side::Source => {
                        alignment.source_index.totals.bytes = charge;
                        client.source_bytes[0] = charge;
                    }
                    Side::Target => {
                        alignment.target_index.totals.bytes = charge;
                        client.target_bytes[0] = charge;
                    }
                    Side::Map => {
                        alignment.map_bytes = charge;
                        client.map_bytes = charge;
                    }
                }
                client.peak_bytes = charge;
                (client.pending, client.completion) = obligations(&alignment).unwrap();
                assert_eq!(client.can_complete(limits), excess == 0);
                assert_eq!(
                    link(&[&client], limits).unwrap_err(),
                    Error::AtomMismatch {
                        declaration: 0,
                        atom: 0
                    }
                );
                let actual = link(&[&client, &provider], limits).map(|_| ());
                assert_eq!(
                    actual,
                    if excess == 0 {
                        Ok(())
                    } else {
                        Err(Error::Limit(side, Resource::Bytes))
                    }
                );
            }
        }
    }
}
