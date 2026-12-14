//! Independent renaming audits over caller-supplied declaration records.
//!
//! References must already be resolved by the frontend. Values are compared
//! exactly; only references may follow the supplied bijection. This module
//! checks those records, not their source binding or language semantics.
//!
//! Use [`audit`] for a complete artifact. For repeated checks of related
//! fragments, [`prepare`] each local bijection and [`link`] the selected set.
//! [`Fragment::can_complete`] rules out impossible fragments before searching
//! for providers. Only a successful link discharges cross-fragment references.

use std::{collections::BTreeMap, fmt, num::NonZeroUsize};

mod budget;
mod link;
mod traversal;

use budget::add_bounded;
pub use link::{Fragment, Linked, link, prepare};

/// One structural value or resolved reference in a frontend's ordered encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom<'a> {
    /// A value whose spelling cannot be changed by renaming.
    Value(&'a str),
    /// A fully resolved declaration name.
    Reference(&'a str),
}

/// A declaration and its complete, ordered frontend encoding.
#[derive(Clone, Copy, Debug)]
pub struct Declaration<'a> {
    /// Artifact-local declaration identity.
    pub name: &'a str,
    /// Includes the declaration kind, type, body, and relevant metadata.
    pub atoms: &'a [Atom<'a>],
}

/// One proposed correspondence between declaration identities.
#[derive(Clone, Copy, Debug)]
pub struct Rename<'a> {
    /// Declaration in the original artifact.
    pub source: &'a str,
    /// Declaration in the candidate artifact.
    pub target: &'a str,
}

/// Caller-owned ceilings, enforced separately for each artifact and the map.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Maximum declarations or mapping entries.
    pub declarations: NonZeroUsize,
    /// Maximum atoms across one artifact.
    pub atoms: NonZeroUsize,
    /// Maximum name and value bytes across one artifact or the map.
    pub bytes: NonZeroUsize,
}

/// Input carrying a refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// Original declarations.
    Source,
    /// Candidate declarations.
    Target,
    /// Proposed declaration map.
    Map,
}

/// Exhausted audit resource.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// Declaration or mapping count.
    Declarations,
    /// Structural atom count.
    Atoms,
    /// Name and value bytes.
    Bytes,
}

/// A structural audit refusal. Coordinates refer to input order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Empty artifacts cannot establish a renaming application.
    Empty(Side),
    /// A checked resource sum exceeds the caller's ceiling.
    Limit(Side, Resource),
    /// A declaration or map entry has an empty name.
    EmptyName(Side, usize),
    /// An artifact declares the same identity twice.
    DuplicateDeclaration(Side, usize),
    /// A declaration's encoding is empty.
    EmptyDeclaration(Side, usize),
    /// The two artifacts and their map have different cardinalities.
    Cardinality,
    /// A map entry names a declaration absent from an endpoint.
    MissingDeclaration(Side, usize),
    /// Two map entries share a source or target declaration.
    DuplicateMapping(Side, usize),
    /// Corresponding declarations have different encoding lengths.
    Arity(usize),
    /// Corresponding atoms differ, including redirected or captured references.
    AtomMismatch {
        /// Index of the mismatched declaration in the correspondence map.
        declaration: usize,
        /// Index of the mismatched atom within the declaration body.
        atom: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "declaration correspondence refused: {self:?}")
    }
}

impl std::error::Error for Error {}

/// An audit witness borrowing the exact records and map that were checked.
#[derive(Debug)]
pub struct Correspondence<'a> {
    source: &'a [Declaration<'a>],
    target: &'a [Declaration<'a>],
    renames: &'a [Rename<'a>],
}

impl<'a> Correspondence<'a> {
    /// Original records bound to this witness.
    #[must_use]
    pub const fn source(&self) -> &'a [Declaration<'a>] {
        self.source
    }

    /// Candidate records bound to this witness.
    #[must_use]
    pub const fn target(&self) -> &'a [Declaration<'a>] {
        self.target
    }

    /// Complete bijection checked against both endpoints.
    #[must_use]
    pub const fn renames(&self) -> &'a [Rename<'a>] {
        self.renames
    }
}

struct Index<'a> {
    names: BTreeMap<&'a str, usize>,
    totals: traversal::Totals,
}

fn index<'a>(
    declarations: &[Declaration<'a>],
    side: Side,
    limits: Limits,
    mut record_bytes: impl FnMut(usize),
) -> Result<Index<'a>, Error> {
    if declarations.is_empty() {
        return Err(Error::Empty(side));
    }
    if declarations.len() > limits.declarations.get() {
        return Err(Error::Limit(side, Resource::Declarations));
    }
    let mut names = BTreeMap::new();
    let (totals, _) = traversal::declarations(
        declarations,
        side,
        limits.atoms.get(),
        limits.bytes.get(),
        |name, position, bytes| {
            record_bytes(bytes);
            names.insert(name, position).is_none()
        },
    )?;
    Ok(Index { names, totals })
}

#[derive(Clone, Copy)]
struct Destination<'a> {
    target: &'a Declaration<'a>,
    mapping: usize,
}

struct Alignment<'a> {
    source: &'a [Declaration<'a>],
    source_index: Index<'a>,
    target_index: Index<'a>,
    destinations: Vec<Destination<'a>>,
    map_bytes: usize,
}

impl<'a> Alignment<'a> {
    fn new(
        source: &'a [Declaration<'a>],
        target: &'a [Declaration<'a>],
        renames: &[Rename<'_>],
        limits: Limits,
        source_bytes: impl FnMut(usize),
        target_bytes: impl FnMut(usize),
    ) -> Result<Self, Error> {
        let source_index = index(source, Side::Source, limits, source_bytes)?;
        let target_index = index(target, Side::Target, limits, target_bytes)?;
        if renames.len() > limits.declarations.get() {
            return Err(Error::Limit(Side::Map, Resource::Declarations));
        }
        if source.len() != target.len() || source.len() != renames.len() {
            return Err(Error::Cardinality);
        }
        let mut destinations = vec![None; source.len()];
        let mut used = vec![false; target.len()];
        let (map_bytes, _) =
            traversal::mappings(renames, limits.bytes.get(), |position, rename| {
                let from = *source_index
                    .names
                    .get(rename.source)
                    .ok_or(Error::MissingDeclaration(Side::Source, position))?;
                let to = *target_index
                    .names
                    .get(rename.target)
                    .ok_or(Error::MissingDeclaration(Side::Target, position))?;
                if destinations[from].is_some() {
                    return Err(Error::DuplicateMapping(Side::Source, position));
                }
                if used[to] {
                    return Err(Error::DuplicateMapping(Side::Target, position));
                }
                destinations[from] = Some(Destination {
                    target: &target[to],
                    mapping: position,
                });
                used[to] = true;
                Ok(())
            })?;
        let destinations = destinations
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(Error::Cardinality)?;
        Ok(Self {
            source,
            source_index,
            target_index,
            destinations,
            map_bytes,
        })
    }

    fn compare(&self, external: impl FnMut(Reference<'a>) -> bool) -> Result<(), Error> {
        traversal::compare(
            self.source,
            &self.destinations,
            |name| {
                self.source_index
                    .names
                    .get(name)
                    .map(|&from| self.destinations[from].target.name)
            },
            external,
        )
        .map(|_| ())
    }
}

#[derive(Debug, Clone, Copy)]
struct Site {
    mapping: usize,
    atom: usize,
}

impl Site {
    fn mismatch(self, offset: usize) -> Error {
        Error::AtomMismatch {
            declaration: offset + self.mapping,
            atom: self.atom,
        }
    }
}

#[derive(Debug)]
struct Reference<'a> {
    source: &'a str,
    target: &'a str,
    site: Site,
}

/// Audits a total bijection and every atom of both declaration artifacts.
///
/// External references must stay external and unchanged. A candidate cannot
/// capture one by giving a renamed local declaration the same name.
///
/// # Errors
///
/// Returns a typed refusal for incomplete maps, changed records, redirected
/// references, ambiguous identities, or exhausted resource ceilings.
pub fn audit<'a>(
    source: &'a [Declaration<'a>],
    target: &'a [Declaration<'a>],
    renames: &'a [Rename<'a>],
    limits: Limits,
) -> Result<Correspondence<'a>, Error> {
    let alignment = Alignment::new(source, target, renames, limits, |_| {}, |_| {})?;
    alignment.compare(|r| {
        r.source == r.target && !alignment.target_index.names.contains_key(r.target)
    })?;
    Ok(Correspondence {
        source,
        target,
        renames,
    })
}

#[cfg(test)]
mod tests;
