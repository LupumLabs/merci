//! Lean proof-graph component and integration-gap analyzer for MerCI projects.
//!
//! `merciful` partitions the Lean declaration graphs recorded by `merci check`
//! into connected components (*forests* joined by `uses` edges) and finds pairs
//! of disconnected forests that the project manifest still relates via a claim
//! premise, a component `uses` dependency, or a shared declaration name
//! (*bridges*). Within each forest, it also reports *loose* top-level
//! declarations (written declarations used by nothing and held by no claim's
//! cone), along with the nearby claims they reach. Results are deterministic and
//! depend only on committed records.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use wills::less::{Cone, Less, Merged, Withheld, name_components};
use wills::{
    Check, ClaimId, ComponentId, Evaluator, EvidenceId, ImplementationSupport, LeanModule, Project,
    Subject,
};

/// Declarations joined by `uses` edges, read in either direction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Forest {
    /// Its least claimed theorem, else its least written root, else its
    /// least declaration. Forests are disjoint, so names are unique.
    pub name: String,
    /// Claims whose own theorems lie in it, sorted. A premise's theorems
    /// count for the premise, not for the claim that lists it.
    pub claims: Vec<ClaimId>,
    /// Modules that define its declarations, sorted.
    pub modules: Vec<LeanModule>,
    /// How many of its declarations someone wrote.
    pub written: usize,
    /// How many Lean derived from written ones.
    pub derived: usize,
    /// Its loose declarations, sorted.
    pub loose: Vec<Loose>,
}

/// A written declaration that nothing uses and no claim's cone holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loose {
    /// The declaration.
    pub declaration: String,
    /// Claims whose cones hold a declaration it reaches, sorted: where it
    /// might be used. Empty in a forest that holds no claim.
    pub near: Vec<ClaimId>,
}

/// Two forests the project relates though no declaration joins them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bridge {
    /// The two forests, by name, in order.
    pub forests: [String; 2],
    /// Why they seem to belong together, sorted: what the manifest states
    /// comes before what names suggest.
    pub links: Vec<Link>,
}

impl Bridge {
    /// How many links the manifest states rather than names suggest.
    #[must_use]
    pub fn stated(&self) -> usize {
        self.links
            .iter()
            .filter(|link| !matches!(link, Link::Name { .. }))
            .count()
    }
}

/// One reason two forests seem to belong together.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Link {
    /// `claim` lists `premise`, whose own theorems lie only in the other
    /// forest: the manifest composes what the proofs keep apart.
    Premise {
        /// The claim.
        claim: ClaimId,
        /// Its premise.
        premise: ClaimId,
    },
    /// `component` uses `used`, and the claims about each are proved apart.
    Uses {
        /// The using component.
        component: ComponentId,
        /// The component it uses.
        used: ComponentId,
        /// A claim about `component`.
        claim: ClaimId,
        /// A claim about `used`.
        about: ClaimId,
        /// Whether `component` declares that it relies on `about`.
        relied: bool,
    },
    /// The two forests, and no other, write a declaration whose name ends
    /// in `component`.
    Name {
        /// The shared last name component.
        component: String,
        /// Those declarations in the first forest, sorted.
        first: Vec<String>,
        /// Those in the second, sorted.
        second: Vec<String>,
    },
}

/// The forests over one evaluated project.
pub struct Ful<'a> {
    evaluator: &'a Evaluator<'a>,
    project: &'a Project,
    less: Less<'a>,
    /// Every recorded declaration, merged by name across checks.
    nodes: BTreeMap<&'a str, Merged<'a>>,
}

/// The forests of one set of cones, and where each declaration lies.
struct Layout<'a> {
    forests: Vec<Forest>,
    /// Declaration to the index of its forest.
    of: BTreeMap<&'a str, usize>,
}

impl<'a> Ful<'a> {
    /// Merges the graphs the project's Lean records hold.
    #[must_use]
    pub fn new(evaluator: &'a Evaluator<'a>) -> Self {
        let less = Less::new(evaluator);
        let nodes = less.merged();
        Self {
            evaluator,
            project: evaluator.project(),
            less,
            nodes,
        }
    }

    /// Every claim's cone, or why graph-wide answers must wait. Forests
    /// span every check, so a Lean check that captured no graph withholds
    /// them even when no claim needs it: it could hold the declaration that
    /// joins two forests. A captured graph counts however empty.
    fn cones(&self) -> Result<BTreeMap<ClaimId, Cone>, Withheld> {
        let cones = self.less.cones();
        let mut withheld = self.less.withheld(&cones).unwrap_or_default();
        let ungraphed = self.project.evidence().filter(|evidence| {
            matches!(evidence.check, Check::Lean(_))
                && self
                    .evaluator
                    .record(&evidence.id)
                    .is_none_or(|record| record.graph.is_none())
        });
        let mut ungraphed: BTreeSet<EvidenceId> =
            ungraphed.map(|evidence| evidence.id.clone()).collect();
        ungraphed.extend(withheld.ungraphed);
        withheld.ungraphed = ungraphed.into_iter().collect();
        if withheld.ungraphed.is_empty() && withheld.stale.is_empty() {
            Ok(cones)
        } else {
            Err(withheld)
        }
    }

    /// The forests, sorted by name.
    ///
    /// # Errors
    ///
    /// Withholds the answer while any recorded graph is stale or any Lean
    /// check has none: a missing edge could join two forests.
    pub fn forests(&self) -> Result<Vec<Forest>, Withheld> {
        let cones = self.cones()?;
        let mut forests = self.layout(&cones).forests;
        forests.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(forests)
    }

    /// Pairs of forests the project relates, most stated links first.
    ///
    /// # Errors
    ///
    /// Withholds the answer on the same terms as [`Ful::forests`].
    pub fn bridges(&self) -> Result<Vec<Bridge>, Withheld> {
        let cones = self.cones()?;
        let layout = self.layout(&cones);
        let mut links: BTreeMap<[usize; 2], BTreeSet<Link>> = BTreeMap::new();
        let mut link = |a: usize, b: usize, reason: Link| {
            let pair = if layout.forests[a].name < layout.forests[b].name {
                [a, b]
            } else {
                [b, a]
            };
            links.entry(pair).or_default().insert(reason);
        };
        let forests_of = |claim: &ClaimId| -> BTreeSet<usize> {
            theorems(self.project, claim)
                .into_iter()
                .filter_map(|theorem| layout.of.get(theorem).copied())
                .collect()
        };
        // Every pair across two disjoint, non-empty sets of forests. Sets
        // that share a forest are joined already: nothing to bridge.
        let apart = |one: &BTreeSet<usize>, other: &BTreeSet<usize>| -> Vec<(usize, usize)> {
            if one.is_disjoint(other) {
                one.iter()
                    .flat_map(|a| other.iter().map(move |b| (*a, *b)))
                    .collect()
            } else {
                Vec::new()
            }
        };
        for claim in self.project.claims() {
            let here = forests_of(&claim.id);
            for premise in &claim.premises {
                for (a, b) in apart(&here, &forests_of(premise)) {
                    link(
                        a,
                        b,
                        Link::Premise {
                            claim: claim.id.clone(),
                            premise: premise.clone(),
                        },
                    );
                }
            }
        }
        let mut about: BTreeMap<&ComponentId, Vec<&ClaimId>> = BTreeMap::new();
        for claim in self.project.claims() {
            if let Subject::Implementation { component, .. } = &claim.subject {
                about.entry(component).or_default().push(&claim.id);
            }
        }
        for component in self.project.components() {
            for used in &component.uses {
                for claim in about.get(&component.id).into_iter().flatten() {
                    for other in about.get(used).into_iter().flatten() {
                        for (a, b) in apart(&forests_of(claim), &forests_of(other)) {
                            link(
                                a,
                                b,
                                Link::Uses {
                                    component: component.id.clone(),
                                    used: used.clone(),
                                    claim: (*claim).clone(),
                                    about: (*other).clone(),
                                    relied: component.relies.contains(other),
                                },
                            );
                        }
                    }
                }
            }
        }
        // Last name component to the forests that write it, and where.
        let mut written: BTreeMap<&str, BTreeMap<usize, Vec<String>>> = BTreeMap::new();
        for (name, node) in &self.nodes {
            if node.derived {
                continue;
            }
            if let Some(last) = name_components(name).last().copied() {
                written
                    .entry(last)
                    .or_default()
                    .entry(layout.of[name])
                    .or_default()
                    .push((*name).to_owned());
            }
        }
        for (component, by_forest) in written {
            // A name three forests write is common vocabulary, not a twin.
            let [(a, first), (b, second)]: [(usize, Vec<String>); 2] =
                match by_forest.into_iter().collect::<Vec<_>>().try_into() {
                    Ok(pair) => pair,
                    Err(_) => continue,
                };
            let (first, second) = if layout.forests[a].name < layout.forests[b].name {
                (first, second)
            } else {
                (second, first)
            };
            link(
                a,
                b,
                Link::Name {
                    component: component.to_owned(),
                    first,
                    second,
                },
            );
        }
        let mut bridges: Vec<Bridge> = links
            .into_iter()
            .map(|([a, b], links)| Bridge {
                forests: [
                    layout.forests[a].name.clone(),
                    layout.forests[b].name.clone(),
                ],
                links: links.into_iter().collect(),
            })
            .collect();
        bridges.sort_by(|a, b| {
            b.stated()
                .cmp(&a.stated())
                .then_with(|| b.links.len().cmp(&a.links.len()))
                .then_with(|| a.forests.cmp(&b.forests))
        });
        Ok(bridges)
    }

    /// The forests of the merged graphs, with their claims and loose
    /// declarations under `cones`.
    fn layout(&self, cones: &BTreeMap<ClaimId, Cone>) -> Layout<'a> {
        let parts = partition(&self.nodes, |node| &node.uses);
        let mut of = BTreeMap::new();
        for (index, part) in parts.iter().enumerate() {
            for name in part {
                of.insert(*name, index);
            }
        }
        // Each claim's own theorems, by forest.
        let mut claims: Vec<BTreeSet<ClaimId>> = vec![BTreeSet::new(); parts.len()];
        let mut claimed: Vec<BTreeSet<&str>> = vec![BTreeSet::new(); parts.len()];
        for claim in self.project.claims() {
            for theorem in theorems(self.project, &claim.id) {
                // A theorem no graph holds withholds the answer before here.
                if let Some(&index) = of.get(theorem) {
                    claims[index].insert(claim.id.clone());
                    claimed[index].insert(theorem);
                }
            }
        }
        let used: BTreeSet<&str> = self
            .nodes
            .values()
            .flat_map(|node| node.uses.iter().copied())
            .collect();
        let reached: BTreeSet<&str> = cones
            .values()
            .flat_map(|cone| cone.declarations.iter().map(String::as_str))
            .collect();
        let roots = |part: &[&'a str]| -> Vec<&'a str> {
            part.iter()
                .copied()
                .filter(|name| !self.nodes[name].derived && !used.contains(name))
                .collect()
        };
        let near = self.near(cones);
        let forests = parts
            .iter()
            .zip(claims.into_iter().zip(claimed))
            .map(|(part, (claims, claimed))| {
                let roots = roots(part);
                let name = claimed
                    .first()
                    .or_else(|| roots.first())
                    .or_else(|| part.first())
                    .map_or_else(String::new, |name| (*name).to_owned());
                let derived = part.iter().filter(|name| self.nodes[*name].derived).count();
                Forest {
                    name,
                    claims: claims.into_iter().collect(),
                    modules: part
                        .iter()
                        .map(|name| self.nodes[name].module)
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .cloned()
                        .collect(),
                    written: part.len() - derived,
                    derived,
                    loose: roots
                        .into_iter()
                        .filter(|root| !reached.contains(root))
                        .map(|root| Loose {
                            declaration: root.to_owned(),
                            near: near
                                .get(root)
                                .map(|claims| claims.iter().cloned().collect())
                                .unwrap_or_default(),
                        })
                        .collect(),
                }
            })
            .collect();
        Layout { forests, of }
    }

    /// For each declaration that reaches some claim's cone without lying in
    /// it, those claims. One backward walk per claim, from its cone through
    /// the declarations that use what is already found.
    fn near(&self, cones: &BTreeMap<ClaimId, Cone>) -> BTreeMap<&'a str, BTreeSet<ClaimId>> {
        let mut users: BTreeMap<&str, Vec<&'a str>> = BTreeMap::new();
        for (name, node) in &self.nodes {
            for used in &node.uses {
                users.entry(*used).or_default().push(*name);
            }
        }
        let mut near: BTreeMap<&'a str, BTreeSet<ClaimId>> = BTreeMap::new();
        for (claim, cone) in cones {
            let mut found: BTreeSet<&str> = BTreeSet::new();
            let mut queue: VecDeque<&str> = cone.declarations.iter().map(String::as_str).collect();
            while let Some(name) = queue.pop_front() {
                for user in users.get(name).into_iter().flatten() {
                    if cone.declarations.contains(*user) || !found.insert(*user) {
                        continue;
                    }
                    near.entry(*user).or_default().insert(claim.clone());
                    queue.push_back(*user);
                }
            }
        }
        near
    }
}

/// The theorems a claim's own supports name, through the model claims they
/// carry. Premises stay out: they are claims of their own.
fn theorems<'p>(project: &'p Project, claim: &ClaimId) -> BTreeSet<&'p str> {
    let mut theorems = BTreeSet::new();
    let Some(claim) = project.claim(claim) else {
        return theorems;
    };
    let mut model = |claim: &'p wills::Claim| {
        if let Subject::Model { supports, .. } = &claim.subject {
            theorems.extend(supports.iter().map(|support| support.theorem.as_str()));
        }
    };
    match &claim.subject {
        Subject::Model { .. } => model(claim),
        Subject::Implementation { supports, .. } => {
            for support in supports {
                if let ImplementationSupport::ViaModel { claim, .. } = support
                    && let Some(carried) = project.claim(claim)
                {
                    model(carried);
                }
            }
        }
    }
    theorems
}

/// Splits a graph into the sets of names its edges join, read in either
/// direction. Each set is sorted, and the sets are ordered by least member.
/// Edges to names the graph does not list are ignored.
fn partition<'n, V>(
    graph: &BTreeMap<&'n str, V>,
    uses: impl Fn(&V) -> &BTreeSet<&'n str>,
) -> Vec<Vec<&'n str>> {
    let names: Vec<&str> = graph.keys().copied().collect();
    let index: BTreeMap<&str, usize> = names
        .iter()
        .enumerate()
        .map(|(at, name)| (*name, at))
        .collect();
    let mut parent: Vec<usize> = (0..names.len()).collect();
    let mut size = vec![1_usize; names.len()];
    // Path halving keeps every find near constant without recursion.
    let find = |parent: &mut [usize], mut at: usize| {
        while parent[at] != at {
            parent[at] = parent[parent[at]];
            at = parent[at];
        }
        at
    };
    for (at, node) in graph.values().enumerate() {
        for used in uses(node) {
            let Some(&other) = index.get(used) else {
                continue;
            };
            let (a, b) = (find(&mut parent, at), find(&mut parent, other));
            if a != b {
                let (small, large) = if size[a] < size[b] { (a, b) } else { (b, a) };
                parent[small] = large;
                size[large] += size[small];
            }
        }
    }
    // Names arrive sorted, so each set is sorted and the sets come in
    // order of their least member.
    let mut slot: BTreeMap<usize, usize> = BTreeMap::new();
    let mut parts: Vec<Vec<&str>> = Vec::new();
    for (at, name) in names.iter().enumerate() {
        let root = find(&mut parent, at);
        let next = parts.len();
        let into = *slot.entry(root).or_insert(next);
        if into == next {
            parts.push(Vec::new());
        }
        parts[into].push(*name);
    }
    parts
}

#[cfg(test)]
mod tests;
