//! `merciful`: read-only Lean proof-graph component and integration-gap CLI
//! over committed `merci check` records.

use std::path::PathBuf;
use std::process::ExitCode;

use merciful::{Bridge, Forest, Ful, Link};
use serde_json::{Value, json};
use wills::less::Withheld;
use wills::workspace::repair_advice_for;
use wills::{Evaluator, Loaded, ProjectId, Target, Workspace};

const USAGE: &str = "\
usage: merciful [--root DIR] [--json] COMMAND

  forests PROJECT    declarations joined by use, with their claims and loose ends
  bridges PROJECT    forests the project relates though no declaration joins them

Both wait on `merci check` while a Lean record's graph is missing or stale.
";

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("merciful: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run(raw: Vec<String>) -> Result<(), String> {
    let mut root: PathBuf = PathBuf::from(".");
    let mut json = false;
    let mut words = Vec::new();
    let mut raw = raw.into_iter();
    while let Some(arg) = raw.next() {
        match arg.as_str() {
            "--root" => {
                let value = raw.next().ok_or("--root needs a value")?;
                root = PathBuf::from(&value);
            }
            "--json" => json = true,
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(());
            }
            "--version" | "-V" => {
                println!("merciful {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            flag if flag.starts_with("--") => return Err(format!("unknown flag {flag}\n{USAGE}")),
            _ => words.push(arg),
        }
    }
    let [command, project] = words.as_slice() else {
        return Err(USAGE.into());
    };
    let workspace = Workspace::open(&root).map_err(|error| error.to_string())?;
    let _snapshot = merci::read_evidence(&workspace)?;
    let id = ProjectId::new(project).map_err(|error| error.to_string())?;
    let root_opt = workspace.root().to_str();
    let loaded = workspace.load(&id).map_err(|error| error.to_string())?;
    let evaluator = Evaluator::new(
        &loaded.project,
        &loaded.records,
        &loaded.observed,
        Target::default(),
    );
    let ful = Ful::new(&evaluator);
    let output = match (command.as_str(), json) {
        ("forests", true) => ful
            .forests()
            .map_or_else(
                |withheld| withheld_json(&withheld),
                |forests| forests_json(&forests),
            )
            .to_string(),
        ("forests", false) => ful.forests().map_or_else(
            |withheld| withheld_text(&withheld, &loaded, root_opt),
            |forests| forests_text(&forests),
        ),
        ("bridges", true) => ful
            .bridges()
            .map_or_else(
                |withheld| withheld_json(&withheld),
                |bridges| bridges_json(&bridges),
            )
            .to_string(),
        ("bridges", false) => ful.bridges().map_or_else(
            |withheld| withheld_text(&withheld, &loaded, root_opt),
            |bridges| bridges_text(&bridges),
        ),
        _ => return Err(USAGE.into()),
    };
    println!("{}", output.trim_end());
    Ok(())
}

fn strings<T: ToString>(items: impl IntoIterator<Item = T>) -> Vec<String> {
    items.into_iter().map(|item| item.to_string()).collect()
}

fn withheld_json(withheld: &Withheld) -> Value {
    json!({ "withheld": {
        "stale": strings(&withheld.stale),
        "ungraphed": strings(&withheld.ungraphed),
    }})
}

fn withheld_text(withheld: &Withheld, loaded: &Loaded, root: Option<&str>) -> String {
    let repair = repair_advice_for(
        loaded,
        root,
        withheld.stale.iter().chain(&withheld.ungraphed),
    );
    format!(
        "withheld: graphs stale for [{}], missing for [{}]; {repair}\n",
        strings(&withheld.stale).join(" "),
        strings(&withheld.ungraphed).join(" ")
    )
}

fn forests_json(forests: &[Forest]) -> Value {
    Value::Array(
        forests
            .iter()
            .map(|forest| {
                json!({
                    "name": forest.name,
                    "claims": strings(&forest.claims),
                    "modules": strings(&forest.modules),
                    "written": forest.written,
                    "derived": forest.derived,
                    "loose": forest.loose.iter().map(|loose| json!({
                        "declaration": loose.declaration,
                        "near": strings(&loose.near),
                    })).collect::<Vec<_>>(),
                })
            })
            .collect(),
    )
}

fn forests_text(forests: &[Forest]) -> String {
    let claimed = forests
        .iter()
        .filter(|forest| !forest.claims.is_empty())
        .count();
    let mut out = format!(
        "{} {}, {claimed} holding claims. Two forests share no checked declaration.\n",
        forests.len(),
        if forests.len() == 1 {
            "forest"
        } else {
            "forests"
        }
    );
    for forest in forests {
        out.push_str(&format!(
            "{}\t{}\t{} written, {} derived, in {}\n",
            forest.name,
            if forest.claims.is_empty() {
                "no claim".to_owned()
            } else {
                strings(&forest.claims).join(" ")
            },
            forest.written,
            forest.derived,
            strings(&forest.modules).join(" ")
        ));
        for loose in &forest.loose {
            out.push_str(&format!(
                "  loose {}\t{}\n",
                loose.declaration,
                if loose.near.is_empty() {
                    "reaches no claim's cone".to_owned()
                } else {
                    format!("reaches the cones of {}", strings(&loose.near).join(" "))
                }
            ));
        }
    }
    out
}

fn link_json(link: &Link) -> Value {
    match link {
        Link::Premise { claim, premise } => json!({
            "kind": "premise",
            "claim": claim.as_str(),
            "premise": premise.as_str(),
        }),
        Link::Uses {
            component,
            used,
            claim,
            about,
            relied,
        } => json!({
            "kind": "uses",
            "component": component.as_str(),
            "used": used.as_str(),
            "claim": claim.as_str(),
            "about": about.as_str(),
            "relied": relied,
        }),
        Link::Name {
            component,
            first,
            second,
        } => json!({
            "kind": "name",
            "component": component,
            "first": first,
            "second": second,
        }),
    }
}

fn link_text(link: &Link) -> String {
    match link {
        Link::Premise { claim, premise } => {
            format!("premise\t{claim} lists {premise}; their theorems are proved apart")
        }
        Link::Uses {
            component,
            used,
            claim,
            about,
            relied,
        } => format!(
            "uses\t{component} uses {used}{}; {claim} and {about} are proved apart",
            if *relied {
                format!(" and relies on {about}")
            } else {
                String::new()
            }
        ),
        Link::Name {
            component,
            first,
            second,
        } => format!(
            "name\t{component}, written only here: {} | {}",
            first.join(" "),
            second.join(" ")
        ),
    }
}

fn bridges_json(bridges: &[Bridge]) -> Value {
    Value::Array(
        bridges
            .iter()
            .map(|bridge| {
                json!({
                    "forests": bridge.forests,
                    "links": bridge.links.iter().map(link_json).collect::<Vec<_>>(),
                })
            })
            .collect(),
    )
}

fn bridges_text(bridges: &[Bridge]) -> String {
    if bridges.is_empty() {
        return "no two forests the project relates are apart\n".into();
    }
    let mut out = String::from(
        "Forests the project relates though no declaration joins them. A lemma, premise,\n\
         or shared definition between them would let one argument use the other.\n",
    );
    for bridge in bridges {
        out.push_str(&format!("{} ~ {}\n", bridge.forests[0], bridge.forests[1]));
        for link in &bridge.links {
            out.push_str(&format!("  {}\n", link_text(link)));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use wills::{ClaimId, ComponentId, LeanModule};

    fn claim(text: &str) -> ClaimId {
        ClaimId::new(text).unwrap()
    }

    #[test]
    fn a_bridge_names_the_relation_the_proofs_lack_in_both_formats() {
        let bridge = Bridge {
            forests: ["Demo.Audit.spec".into(), "Demo.Ledger.spec".into()],
            links: vec![
                Link::Uses {
                    component: ComponentId::new("audit").unwrap(),
                    used: ComponentId::new("ledger").unwrap(),
                    claim: claim("AUDIT"),
                    about: claim("LEDGER"),
                    relied: true,
                },
                Link::Name {
                    component: "lookup".into(),
                    first: vec!["Demo.Audit.lookup".into()],
                    second: vec!["Demo.Ledger.lookup".into()],
                },
            ],
        };
        let text = bridges_text(std::slice::from_ref(&bridge));
        assert!(
            text.contains("Demo.Audit.spec ~ Demo.Ledger.spec"),
            "{text}"
        );
        assert!(
            text.contains(
                "audit uses ledger and relies on LEDGER; AUDIT and LEDGER are proved apart"
            ),
            "{text}"
        );
        assert!(text.contains("lookup, written only here: Demo.Audit.lookup | Demo.Ledger.lookup"));
        let json = bridges_json(&[bridge]);
        assert_eq!(json[0]["links"][0]["kind"], "uses");
        assert_eq!(json[0]["links"][0]["relied"], true);
        assert_eq!(json[0]["links"][1]["first"], json!(["Demo.Audit.lookup"]));
    }

    #[test]
    fn a_loose_declaration_says_where_it_reaches() {
        let forest = Forest {
            name: "Demo.Audit.spec".into(),
            claims: vec![claim("AUDIT-MODEL")],
            modules: vec![LeanModule::new("Demo.Audit").unwrap()],
            written: 3,
            derived: 1,
            loose: vec![
                merciful::Loose {
                    declaration: "Demo.Audit.helper".into(),
                    near: vec![claim("AUDIT-MODEL")],
                },
                merciful::Loose {
                    declaration: "Demo.Audit.island".into(),
                    near: Vec::new(),
                },
            ],
        };
        let text = forests_text(std::slice::from_ref(&forest));
        assert!(text.starts_with("1 forest, 1 holding claims"), "{text}");
        assert!(text.contains("loose Demo.Audit.helper\treaches the cones of AUDIT-MODEL"));
        assert!(text.contains("loose Demo.Audit.island\treaches no claim's cone"));
        assert_eq!(forests_json(&[forest])[0]["loose"][1]["near"], json!([]));
    }

    #[test]
    fn without_bridges_the_report_says_so() {
        assert_eq!(
            bridges_text(&[]),
            "no two forests the project relates are apart\n"
        );
    }
}
