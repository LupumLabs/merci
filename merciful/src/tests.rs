use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;
use wills::{
    Artifact, Check, ClaimId, ComponentId, Declaration, EvidenceId, LeanModule, Observed, Outcome,
    Pin, ProjectId, RECORD_SCHEMA, Record, RelPath, Sha256, Target,
};

use super::*;

/// `audit` uses `ledger`, and AUDIT lists LEDGER as a premise; each is
/// proved through a hand model by its own Lean check.
const MANIFEST: &str = r#"
[project]
id = "demo"
name = "Demo"
summary = "Two checked functions, one using the other."
origin = "https://example.invalid/demo"

[[configuration]]
id = "lean"
lean = "4.31.0"
lean-library = "daa85d7e89400fa978be83fedbc7e475a83f0889"

[[component]]
id = "ledger"
kind = "function"
item = "demo::ledger"
file = "src/ledger.rs"

[[component]]
id = "audit"
kind = "function"
item = "demo::audit"
file = "src/lib.rs"
uses = ["ledger"]
relies = ["LEDGER"]

[[model]]
id = "ledger-model"
declaration = "Demo.Ledger.add"
module = "Demo.Ledger"

[[model]]
id = "audit-model"
declaration = "Demo.Audit.check"
module = "Demo.Audit"

[[evidence]]
id = "ledger-lean"
summary = "Lean checks the ledger model."
configuration = "lean"
checker = "lean"
modules = ["Demo.Ledger"]
theorems = ["Demo.Ledger.spec"]

[[evidence]]
id = "audit-lean"
summary = "Lean checks the audit model."
configuration = "lean"
checker = "lean"
modules = ["Demo.Audit"]
theorems = ["Demo.Audit.spec"]

[[correspondence]]
id = "ledger-open"
component = "ledger"
model = "ledger-model"
method = "open"
obligation = "Show that ledger refines Demo.Ledger.add."

[[correspondence]]
id = "audit-open"
component = "audit"
model = "audit-model"
method = "open"
obligation = "Show that audit refines Demo.Audit.check."

[[claim]]
id = "LEDGER"
component = "ledger"
statement = "ledger adds exactly."
supports = [{ claim = "LEDGER-MODEL", correspondence = "ledger-open" }]

[[claim]]
id = "LEDGER-MODEL"
model = "ledger-model"
statement = "The ledger model adds exactly."
supports = [{ evidence = "ledger-lean", theorem = "Demo.Ledger.spec" }]

[[claim]]
id = "AUDIT"
component = "audit"
statement = "audit refuses overdrafts."
premises = ["LEDGER"]
supports = [{ claim = "AUDIT-MODEL", correspondence = "audit-open" }]

[[claim]]
id = "AUDIT-MODEL"
model = "audit-model"
statement = "The audit model refuses overdrafts."
supports = [{ evidence = "audit-lean", theorem = "Demo.Audit.spec" }]
"#;

fn pin() -> Pin {
    Pin {
        project: ProjectId::new("demo").unwrap(),
        origin: "https://example.invalid/demo".into(),
        revision: "1111111111111111111111111111111111111111".parse().unwrap(),
        files: ["src/ledger.rs", "src/lib.rs"]
            .into_iter()
            .map(|path| (RelPath::new(path).unwrap(), Sha256::of(path.as_bytes())))
            .collect(),
    }
}

fn claim(text: &str) -> ClaimId {
    ClaimId::new(text).unwrap()
}

fn node(name: &str, module: &str, uses: &[&str]) -> Declaration {
    Declaration {
        name: name.into(),
        module: LeanModule::new(module).unwrap(),
        uses: uses.iter().map(|used| (*used).into()).collect(),
        reaches: Vec::new(),
        derived: name.ends_with(".match_1"),
        mentioned: false,
    }
}

fn ledger_graph() -> Vec<Declaration> {
    vec![
        node(
            "Demo.Ledger.add",
            "Demo.Ledger",
            &["Demo.Ledger.add.match_1"],
        ),
        node("Demo.Ledger.add.match_1", "Demo.Ledger", &[]),
        node("Demo.Ledger.lookup", "Demo.Ledger", &[]),
        node(
            "Demo.Ledger.spec",
            "Demo.Ledger",
            &["Demo.Ledger.add", "Demo.Ledger.lookup"],
        ),
    ]
}

/// `helper` builds on the claimed material without any claim using it;
/// `island` touches nothing.
fn audit_graph() -> Vec<Declaration> {
    vec![
        node("Demo.Audit.check", "Demo.Audit", &["Demo.Audit.lookup"]),
        node("Demo.Audit.helper", "Demo.Audit", &["Demo.Audit.lookup"]),
        node("Demo.Audit.island", "Demo.Audit", &[]),
        node("Demo.Audit.lookup", "Demo.Audit", &[]),
        node("Demo.Audit.spec", "Demo.Audit", &["Demo.Audit.check"]),
    ]
}

/// Every Merci file the project reads, at a fixed digest.
fn observed(project: &Project) -> Observed {
    Observed::new(
        Observed::needed(project)
            .into_iter()
            .map(|path| {
                let digest = Sha256::of(path.as_str().as_bytes());
                (path, Some(digest))
            })
            .collect(),
    )
}

/// Passing, current records holding the given graphs.
fn records(
    project: &Project,
    graphs: &[(&str, Option<Vec<Declaration>>)],
) -> BTreeMap<EvidenceId, Record> {
    graphs
        .iter()
        .map(|(id, graph)| {
            let id = EvidenceId::new(id).unwrap();
            let evidence = project.evidence_item(&id).unwrap();
            let digest = |artifact: &Artifact| match artifact {
                Artifact::Pinned(path) => project.pin.files[path],
                Artifact::Merci(path) => Sha256::of(path.as_str().as_bytes()),
            };
            let Check::Lean(lean) = &evidence.check else {
                panic!("{id} is not Lean evidence");
            };
            let record = Record {
                schema: RECORD_SCHEMA,
                evidence: id.clone(),
                definition: project.definition(evidence),
                inputs: evidence
                    .inputs()
                    .iter()
                    .map(|artifact| (artifact.clone(), digest(artifact)))
                    .collect(),
                outputs: BTreeMap::new(),
                tools: BTreeMap::new(),
                outcome: Outcome::Pass {
                    theorems: lean
                        .theorems
                        .iter()
                        .map(|theorem| (theorem.clone(), vec!["propext".into()]))
                        .collect(),
                    checks: None,
                },
                graph: graph.clone(),
            };
            (id, record)
        })
        .collect()
}

fn project(manifest: &str) -> Project {
    Project::new(manifest, pin()).unwrap()
}

#[test]
fn proofs_the_manifest_composes_but_never_join_are_a_bridge() {
    let project = project(MANIFEST);
    let observed = observed(&project);
    let records = records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit_graph())),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let ful = Ful::new(&evaluator);

    let forests = ful.forests().unwrap();
    assert_eq!(
        forests,
        [
            Forest {
                name: "Demo.Audit.island".into(),
                claims: Vec::new(),
                modules: vec![LeanModule::new("Demo.Audit").unwrap()],
                written: 1,
                derived: 0,
                loose: vec![Loose {
                    declaration: "Demo.Audit.island".into(),
                    near: Vec::new(),
                }],
            },
            Forest {
                name: "Demo.Audit.spec".into(),
                claims: vec![claim("AUDIT"), claim("AUDIT-MODEL")],
                modules: vec![LeanModule::new("Demo.Audit").unwrap()],
                written: 4,
                derived: 0,
                loose: vec![Loose {
                    declaration: "Demo.Audit.helper".into(),
                    near: vec![claim("AUDIT"), claim("AUDIT-MODEL")],
                }],
            },
            Forest {
                name: "Demo.Ledger.spec".into(),
                claims: vec![claim("LEDGER"), claim("LEDGER-MODEL")],
                modules: vec![LeanModule::new("Demo.Ledger").unwrap()],
                written: 3,
                derived: 1,
                loose: Vec::new(),
            },
        ]
    );

    let component = |id: &str| ComponentId::new(id).unwrap();
    assert_eq!(
        ful.bridges().unwrap(),
        [Bridge {
            forests: ["Demo.Audit.spec".into(), "Demo.Ledger.spec".into()],
            links: vec![
                Link::Premise {
                    claim: claim("AUDIT"),
                    premise: claim("LEDGER"),
                },
                Link::Uses {
                    component: component("audit"),
                    used: component("ledger"),
                    claim: claim("AUDIT"),
                    about: claim("LEDGER"),
                    relied: true,
                },
                Link::Name {
                    component: "lookup".into(),
                    first: vec!["Demo.Audit.lookup".into()],
                    second: vec!["Demo.Ledger.lookup".into()],
                },
                Link::Name {
                    component: "spec".into(),
                    first: vec!["Demo.Audit.spec".into()],
                    second: vec!["Demo.Ledger.spec".into()],
                },
            ],
        }]
    );
}

#[test]
fn a_premise_the_proofs_use_joins_the_forests() {
    // The audit check compiles the ledger too, and its theorem uses the
    // ledger's: one forest, so nothing to bridge.
    let manifest = MANIFEST.replacen(
        r#"modules = ["Demo.Audit"]"#,
        r#"modules = ["Demo.Ledger", "Demo.Audit"]"#,
        1,
    );
    let project = project(&manifest);
    let observed = observed(&project);
    let mut audit = ledger_graph();
    audit.extend(audit_graph().into_iter().map(|mut node| {
        if node.name == "Demo.Audit.spec" {
            node.uses.push("Demo.Ledger.spec".into());
        }
        node
    }));
    audit.sort_by(|a, b| a.name.cmp(&b.name));
    let records = records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit)),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let ful = Ful::new(&evaluator);
    let forests = ful.forests().unwrap();
    let names: Vec<&str> = forests.iter().map(|forest| forest.name.as_str()).collect();
    // A declaration two checks compile is one declaration.
    assert_eq!(names, ["Demo.Audit.island", "Demo.Audit.spec"]);
    assert_eq!(forests[1].written, 7);
    assert_eq!(
        forests[1].claims,
        [
            claim("AUDIT"),
            claim("AUDIT-MODEL"),
            claim("LEDGER"),
            claim("LEDGER-MODEL")
        ]
    );
    assert_eq!(ful.bridges().unwrap(), []);
}

#[test]
fn a_missing_or_stale_graph_withholds_both_answers() {
    let project = project(MANIFEST);
    let observed = observed(&project);
    let records = records(
        &project,
        &[("ledger-lean", Some(ledger_graph())), ("audit-lean", None)],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let ful = Ful::new(&evaluator);
    let audit = EvidenceId::new("audit-lean").unwrap();
    let withheld = Withheld {
        ungraphed: vec![audit.clone()],
        stale: Vec::new(),
    };
    assert_eq!(ful.forests(), Err(withheld.clone()));
    assert_eq!(ful.bridges(), Err(withheld));

    let mut records = self::records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit_graph())),
        ],
    );
    for digest in records.get_mut(&audit).unwrap().inputs.values_mut() {
        *digest = Sha256::of(b"before the edit");
    }
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let ful = Ful::new(&evaluator);
    assert_eq!(
        ful.bridges(),
        Err(Withheld {
            ungraphed: Vec::new(),
            stale: vec![audit],
        })
    );
}

#[test]
fn a_check_no_claim_needs_still_withholds_forests_until_graphed() {
    // Its module could hold the lemma that joins the ledger and the audit.
    let manifest = format!(
        "{MANIFEST}\n[[evidence]]\nid = \"glue-lean\"\nsummary = \"Lean checks lemmas about both.\"\nconfiguration = \"lean\"\nchecker = \"lean\"\nmodules = [\"Demo.Ledger\", \"Demo.Audit\", \"Demo.Glue\"]\n"
    );
    let project = project(&manifest);
    let observed = observed(&project);
    let records = records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit_graph())),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let ful = Ful::new(&evaluator);
    assert_eq!(
        ful.bridges(),
        Err(Withheld {
            ungraphed: vec![EvidenceId::new("glue-lean").unwrap()],
            stale: Vec::new(),
        })
    );
    // merciless needs only what claims rest on.
    assert!(Less::new(&evaluator).unreached().is_ok());
}

#[test]
fn a_check_of_modules_that_define_nothing_records_an_empty_graph_not_a_gap() {
    let manifest = format!(
        "{MANIFEST}\n[[evidence]]\nid = \"notes-lean\"\nsummary = \"Lean checks a module of notation only.\"\nconfiguration = \"lean\"\nchecker = \"lean\"\nmodules = [\"Demo.Notes\"]\n"
    );
    let project = project(&manifest);
    let observed = observed(&project);
    let graphs = |notes: Option<Vec<Declaration>>| {
        records(
            &project,
            &[
                ("ledger-lean", Some(ledger_graph())),
                ("audit-lean", Some(audit_graph())),
                ("notes-lean", notes),
            ],
        )
    };
    let captured = graphs(Some(Vec::new()));
    let evaluator = Evaluator::new(&project, &captured, &observed, Target::default());
    let ful = Ful::new(&evaluator);
    assert_eq!(ful.forests().unwrap().len(), 3);
    assert_eq!(ful.bridges().unwrap().len(), 1);
    let missing = graphs(None);
    let evaluator = Evaluator::new(&project, &missing, &observed, Target::default());
    assert_eq!(
        Ful::new(&evaluator).bridges(),
        Err(Withheld {
            ungraphed: vec![EvidenceId::new("notes-lean").unwrap()],
            stale: Vec::new(),
        })
    );
}

#[test]
fn a_name_three_forests_write_is_vocabulary_not_a_twin() {
    let project = project(MANIFEST);
    let observed = observed(&project);
    let mut audit = audit_graph();
    // The island now writes `lookup` too, under its own namespace.
    audit.push(node("Demo.Island.lookup", "Demo.Audit", &[]));
    audit.retain(|node| node.name != "Demo.Audit.island");
    let records = records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit)),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let bridges = Ful::new(&evaluator).bridges().unwrap();
    let names: Vec<&str> = bridges
        .iter()
        .flat_map(|bridge| &bridge.links)
        .filter_map(|link| match link {
            Link::Name { component, .. } => Some(component.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(names, ["spec"]);
}

#[test]
fn a_private_name_is_judged_by_what_follows_its_prefix() {
    let project = project(MANIFEST);
    let observed = observed(&project);
    let mut audit = audit_graph();
    for node in &mut audit {
        if node.name == "Demo.Audit.lookup" {
            node.name = "_private.Demo.Audit.0.Demo.Audit.lookup".into();
        }
        for used in &mut node.uses {
            if used == "Demo.Audit.lookup" {
                *used = "_private.Demo.Audit.0.Demo.Audit.lookup".into();
            }
        }
    }
    audit.sort_by(|a, b| a.name.cmp(&b.name));
    let records = records(
        &project,
        &[
            ("ledger-lean", Some(ledger_graph())),
            ("audit-lean", Some(audit)),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let bridges = Ful::new(&evaluator).bridges().unwrap();
    assert!(bridges[0].links.contains(&Link::Name {
        component: "lookup".into(),
        first: vec!["_private.Demo.Audit.0.Demo.Audit.lookup".into()],
        second: vec!["Demo.Ledger.lookup".into()],
    }));
}

/// Names `n0`..`n{size}` and edges between them, self edges and edges to
/// unlisted names included.
fn graphs() -> impl Strategy<Value = BTreeMap<String, BTreeSet<String>>> {
    (1_usize..14).prop_flat_map(|size| {
        proptest::collection::vec(proptest::collection::btree_set(0..size + 2, 0..4), size)
            .prop_map(|edges| {
                edges
                    .into_iter()
                    .enumerate()
                    .map(|(at, uses)| {
                        (
                            format!("n{at:02}"),
                            uses.into_iter().map(|to| format!("n{to:02}")).collect(),
                        )
                    })
                    .collect()
            })
    })
}

proptest! {
    #[test]
    fn forests_partition_the_graph_into_connected_parts(graph in graphs()) {
        let edges: BTreeMap<&str, BTreeSet<&str>> = graph
            .iter()
            .map(|(name, uses)| (name.as_str(), uses.iter().map(String::as_str).collect()))
            .collect();
        let parts = partition(&edges, |uses| uses);
        // Every listed name in exactly one part, each part sorted, the parts
        // ordered by least member.
        let flat: Vec<&str> = parts.iter().flatten().copied().collect();
        let mut sorted = flat.clone();
        sorted.sort_unstable();
        sorted.dedup();
        prop_assert_eq!(sorted.len(), flat.len());
        prop_assert_eq!(sorted, edges.keys().copied().collect::<Vec<_>>());
        for part in &parts {
            prop_assert!(part.is_sorted());
        }
        prop_assert!(parts.is_sorted_by_key(|part| part[0]));
        let of: BTreeMap<&str, usize> = parts
            .iter()
            .enumerate()
            .flat_map(|(at, part)| part.iter().map(move |name| (*name, at)))
            .collect();
        // No edge between listed names crosses parts.
        for (name, uses) in &edges {
            for used in uses.iter().filter(|used| of.contains_key(*used)) {
                prop_assert_eq!(of[name], of[used]);
            }
        }
        // Each part is connected, edges read in either direction.
        let mut adjacent: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for (name, uses) in &edges {
            for used in uses.iter().filter(|used| edges.contains_key(*used)) {
                adjacent.entry(name).or_default().insert(used);
                adjacent.entry(used).or_default().insert(name);
            }
        }
        for part in &parts {
            let mut seen = BTreeSet::from([part[0]]);
            let mut frontier = vec![part[0]];
            while let Some(name) = frontier.pop() {
                for next in adjacent.get(name).into_iter().flatten() {
                    if seen.insert(*next) {
                        frontier.push(*next);
                    }
                }
            }
            prop_assert_eq!(seen.len(), part.len());
        }
    }
}

#[test]
fn a_claim_through_a_model_counts_the_model_theorems_as_its_own() {
    let project = project(MANIFEST);
    assert_eq!(
        theorems(&project, &claim("AUDIT")),
        BTreeSet::from(["Demo.Audit.spec"])
    );
    // A premise's theorems are the premise's.
    assert!(!theorems(&project, &claim("AUDIT")).contains("Demo.Ledger.spec"));
    assert_eq!(
        theorems(&project, &claim("LEDGER-MODEL")),
        BTreeSet::from(["Demo.Ledger.spec"])
    );
}
