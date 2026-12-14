//! `merciless`: read-only Lean claim dependency-cone, unreached-declaration,
//! and `sorry`-blocker CLI over committed `merci check` records.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::ExitCode;

use merciless::{Blocker, Cone, Less, Unreached};
use serde_json::{Value, json};
use wills::workspace::repair_advice_for;
use wills::{ClaimId, Evaluator, EvidenceId, ProjectId, Target, Workspace};

const USAGE: &str = "\
usage: merciless [--root DIR] [--json] COMMAND

  cone PROJECT CLAIM      checks, modules, and declarations CLAIM rests on
  unreached PROJECT       declarations no claim rests on, by module
  sorry PROJECT           open proofs, ranked by the claims they hold back

A cone is incomplete where a Lean record holds no graph; `merci check`
records one.
";

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("merciless: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run(raw: Vec<String>) -> Result<(), String> {
    let mut root = PathBuf::from(".");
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
                println!("merciless {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            flag if flag.starts_with("--") => return Err(format!("unknown flag {flag}\n{USAGE}")),
            _ => words.push(arg),
        }
    }
    let (command, project) = match words.as_slice() {
        [command, project, ..] => (command.as_str(), project),
        _ => return Err(USAGE.into()),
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
    let less = Less::new(&evaluator);
    let output = match (command, &words[2..]) {
        ("cone", [claim]) => {
            let claim = ClaimId::new(claim).map_err(|error| error.to_string())?;
            if loaded.project.claim(&claim).is_none() {
                return Err(format!("{id} has no claim {claim}"));
            }
            let cone = less.cone(&claim);
            if json {
                cone_json(&claim, &cone).to_string()
            } else {
                cone_text(&claim, &cone, |ids| {
                    repair_advice_for(&loaded, root_opt, ids)
                })
            }
        }
        ("unreached", []) => match less.unreached() {
            Ok(unreached) if json => unreached_json(&unreached).to_string(),
            Ok(unreached) => unreached_text(&unreached),
            Err(withheld) if json => json!({ "withheld": {
                "stale": strings(&withheld.stale),
                "ungraphed": strings(&withheld.ungraphed),
            }})
            .to_string(),
            Err(withheld) => {
                let repair = repair_advice_for(
                    &loaded,
                    root_opt,
                    withheld.stale.iter().chain(&withheld.ungraphed),
                );
                format!(
                    "withheld: graphs stale for [{}], missing for [{}]; {repair}\n",
                    strings(&withheld.stale).join(" "),
                    strings(&withheld.ungraphed).join(" ")
                )
            }
        },
        ("sorry", []) => {
            let (blockers, unsettled) = less.blockers_with_unsettled();
            if json {
                blockers_json(&blockers).to_string()
            } else {
                let repair = (!unsettled.is_empty())
                    .then(|| repair_advice_for(&loaded, root_opt, &unsettled));
                blockers_text(&blockers, repair.as_deref().unwrap_or(""))
            }
        }
        _ => return Err(USAGE.into()),
    };
    println!("{}", output.trim_end());
    Ok(())
}

fn strings<T: ToString>(items: impl IntoIterator<Item = T>) -> Vec<String> {
    items.into_iter().map(|item| item.to_string()).collect()
}

fn cone_json(claim: &ClaimId, cone: &Cone) -> Value {
    json!({
        "claim": claim.as_str(),
        "claims": strings(&cone.claims),
        "evidence": strings(&cone.evidence),
        "modules": strings(&cone.modules),
        "declarations": cone.declarations,
        "reaches": cone.reaches,
        "ungraphed": strings(&cone.ungraphed),
        "stale": strings(&cone.stale),
    })
}

fn cone_text(
    claim: &ClaimId,
    cone: &Cone,
    repair_for: impl Fn(&BTreeSet<EvidenceId>) -> String,
) -> String {
    let mut out = format!(
        "{claim} rests on {} claims, {} checks, {} modules, {} declarations\n",
        cone.claims.len(),
        cone.evidence.len(),
        cone.modules.len(),
        cone.declarations.len()
    );
    for (label, items) in [
        ("claims", strings(&cone.claims)),
        ("checks", strings(&cone.evidence)),
        ("modules", strings(&cone.modules)),
        ("uses modules", strings(&cone.reaches)),
    ] {
        if !items.is_empty() {
            out.push_str(&format!("{label}\t{}\n", items.join(" ")));
        }
    }
    for declaration in &cone.declarations {
        out.push_str(&format!("declaration\t{declaration}\n"));
    }
    if !cone.ungraphed.is_empty() {
        out.push_str(&format!(
            "incomplete: no graph from {}\n",
            strings(&cone.ungraphed).join(" ")
        ));
    }
    if !cone.stale.is_empty() {
        out.push_str(&format!(
            "stale: the graph of {} predates its sources\n",
            strings(&cone.stale).join(" ")
        ));
    }
    let to_repair: BTreeSet<EvidenceId> = cone
        .ungraphed
        .iter()
        .chain(cone.stale.iter())
        .cloned()
        .collect();
    if !to_repair.is_empty() {
        out.push_str(&format!("repair: {}\n", repair_for(&to_repair)));
    }
    out
}

fn unreached_json(unreached: &[Unreached]) -> Value {
    Value::Array(
        unreached
            .iter()
            .map(|item| {
                json!({
                    "module": item.module.as_str(),
                    "generated": item.generated,
                    "declarations": item.declarations,
                    "mentioned": item.mentioned,
                    "auxiliary": item.auxiliary,
                })
            })
            .collect(),
    )
}

fn unreached_text(unreached: &[Unreached]) -> String {
    if unreached
        .iter()
        .all(|item| item.declarations.is_empty() && item.mentioned.is_empty())
    {
        return "every written declaration is in some claim's recorded proof dependencies\n".into();
    }
    let mut out = String::from(
        "Written declarations in no claim's recorded proof dependencies. Proof terms can\n\
         omit what tactics used: recompile without one before removing it.\n",
    );
    for item in unreached {
        if item.declarations.is_empty() && item.mentioned.is_empty() {
            continue;
        }
        out.push_str(&format!(
            "{}\t{} unnamed elsewhere, {} named in source, {} derived by Lean{}\n",
            item.module,
            item.declarations.len(),
            item.mentioned.len(),
            item.auxiliary.len(),
            if item.generated {
                ", generated: narrow the translation's start set"
            } else {
                ""
            }
        ));
        for declaration in &item.declarations {
            out.push_str(&format!("  {declaration}\n"));
        }
        for declaration in &item.mentioned {
            out.push_str(&format!("  {declaration}\t(named in source)\n"));
        }
    }
    out
}

fn blockers_json(blockers: &[Blocker]) -> Value {
    Value::Array(
        blockers
            .iter()
            .map(|blocker| {
                json!({
                    "declaration": blocker.declaration,
                    "evidence": blocker.evidence.as_str(),
                    "current": blocker.current,
                    "claims": strings(&blocker.claims),
                    "certain": blocker.certain,
                })
            })
            .collect(),
    )
}

fn blockers_text(blockers: &[Blocker], repair: &str) -> String {
    if blockers.is_empty() {
        return "no recorded declaration depends on sorry\n".into();
    }
    let unsettled = "by graphs that are missing or stale";
    let mut out = String::new();
    let mut any_uncertain = false;
    for blocker in blockers {
        if !blocker.certain {
            any_uncertain = true;
        }
        out.push_str(&format!(
            "{}\t{}\tholds back {}{}\n",
            blocker.declaration,
            blocker.evidence,
            // Missing graphs can hide claims and stale ones can name claims
            // that no longer depend on it: no bound either way.
            match (blocker.claims.is_empty(), blocker.certain) {
                (true, true) => "nothing: in no claim's recorded proof dependencies".to_owned(),
                (true, false) => format!("no claim, {unsettled}"),
                (false, true) => strings(&blocker.claims).join(" "),
                (false, false) => format!("{}, {unsettled}", strings(&blocker.claims).join(" ")),
            },
            if blocker.current {
                ""
            } else {
                " (record stale)"
            }
        ));
    }
    if any_uncertain && !repair.is_empty() {
        out.push_str(&format!(
            "incomplete: graphs are missing or stale; {repair}\n"
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use wills::workspace::{check_command, repair_advice};

    #[test]
    fn a_cone_from_a_stale_or_missing_graph_says_so_in_both_formats() {
        let claim = ClaimId::new("C").unwrap();
        let lean = EvidenceId::new("lean").unwrap();
        let project = ProjectId::new("marcellus").unwrap();
        let expected = check_command(&project, Some("/tmp/my 'ws'"), [&lean]);
        assert!(
            expected.ends_with(" --root '/tmp/my '\\''ws'\\''' check marcellus lean"),
            "{expected}"
        );
        let repair =
            |ids: &BTreeSet<EvidenceId>| repair_advice(&project, Some("/tmp/my 'ws'"), ids);
        let cone = Cone {
            stale: [lean.clone()].into(),
            ..Cone::default()
        };
        let stale_text = cone_text(&claim, &cone, repair);
        assert!(stale_text.contains("stale: the graph of lean predates its sources"));
        assert!(stale_text.contains(&expected));
        assert_eq!(cone_json(&claim, &cone)["stale"], json!(["lean"]));
        let cone = Cone {
            ungraphed: [lean.clone()].into(),
            ..Cone::default()
        };
        let missing_text = cone_text(&claim, &cone, repair);
        assert!(missing_text.contains("incomplete: no graph from lean"));
        assert!(missing_text.contains(&expected));
        assert_eq!(cone_json(&claim, &cone)["ungraphed"], json!(["lean"]));
        let other = EvidenceId::new("lean-other").unwrap();
        let combined = Cone {
            ungraphed: [lean.clone()].into(),
            stale: [other.clone()].into(),
            ..Cone::default()
        };
        let both_text = cone_text(&claim, &combined, repair);
        assert!(both_text.contains("incomplete: no graph from lean\n"));
        assert!(both_text.contains("stale: the graph of lean-other predates its sources\n"));
        assert_eq!(both_text.matches("repair: ").count(), 1, "{both_text}");
        let union_cmd = check_command(&project, Some("/tmp/my 'ws'"), [&lean, &other]);
        assert!(both_text.contains(&union_cmd), "{both_text}");
    }
}

#[cfg(test)]
mod wording {
    use super::*;
    use wills::{EvidenceId, LeanModule};

    /// Absence from proof terms is reported as that, never as license to
    /// delete.
    #[test]
    fn reports_state_absence_from_proof_terms_not_removability() {
        let unreached = [Unreached {
            module: LeanModule::new("Demo.Proofs").unwrap(),
            generated: false,
            declarations: vec!["Demo.unused".into()],
            mentioned: vec!["Demo.helper".into()],
            auxiliary: Vec::new(),
        }];
        let text = unreached_text(&unreached);
        assert!(text.contains("recompile without one before removing it"));
        assert!(text.contains("Demo.helper\t(named in source)"));
        let blockers = [Blocker {
            declaration: "Demo.open".into(),
            evidence: EvidenceId::new("lean").unwrap(),
            current: true,
            claims: Vec::new(),
            certain: true,
        }];
        let text = blockers_text(&blockers, "merci check demo");
        assert!(!text.contains("can go"), "{text}");
        assert!(text.contains("no claim's recorded proof dependencies"));
    }

    /// A stale graph can name a claim whose theorem no longer uses the open
    /// declaration, so unsettled claims are no lower bound.
    #[test]
    fn unsettled_claims_are_qualified_without_a_bound() {
        let blocker = |claims: Vec<wills::ClaimId>| Blocker {
            declaration: "Demo.open".into(),
            evidence: EvidenceId::new("lean").unwrap(),
            current: false,
            claims,
            certain: false,
        };
        let repair = "run `merci check demo`";
        let text = blockers_text(
            &[
                blocker(vec![wills::ClaimId::new("ADD").unwrap()]),
                blocker(Vec::new()),
            ],
            repair,
        );
        assert!(!text.contains("at least"), "{text}");
        assert!(
            text.contains("holds back ADD, by graphs that are missing or stale (record stale)\n")
        );
        assert!(
            text.contains(
                "holds back no claim, by graphs that are missing or stale (record stale)\n"
            )
        );
        assert_eq!(text.matches(repair).count(), 1, "{text}");
        assert!(text.ends_with(&format!(
            "incomplete: graphs are missing or stale; {repair}\n"
        )));
    }
}
