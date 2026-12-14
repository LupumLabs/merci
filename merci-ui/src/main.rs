//! `merci-ui`: render `merci.dev` static assurance pages from a Merci tree.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use wills::exec;
use wills::git::Checkout;
use wills::{Evaluator, Pin, ProjectId, Target, Workspace, publish_site};

const USAGE: &str = "\
usage: merci-ui [--root DIR] site --out DIR [--compare PROJECT=REV]...

  site    write merci.dev for every public project into DIR, which then holds
          exactly that render; --compare shows what moving a pin to REV reruns
";

#[derive(Debug, PartialEq, Eq)]
struct SiteArgs {
    root: PathBuf,
    out: PathBuf,
    compare: BTreeMap<ProjectId, String>,
}

fn parse(raw: impl IntoIterator<Item = String>) -> Result<SiteArgs, String> {
    let mut root: PathBuf = PathBuf::from(".");
    let mut out = None;
    let mut compare = BTreeMap::new();
    let mut command = None;
    let mut raw = raw.into_iter();
    while let Some(arg) = raw.next() {
        let mut value = |flag: &str| raw.next().ok_or(format!("{flag} needs a value"));
        match arg.as_str() {
            "--root" => root = value("--root")?.into(),
            "--out" if out.is_none() => out = Some(PathBuf::from(value("--out")?)),
            "--out" => return Err("--out is given twice".into()),
            "--compare" => {
                let spec = value("--compare")?;
                let (project, revision) =
                    spec.split_once('=').ok_or("--compare takes PROJECT=REV")?;
                let project = ProjectId::new(project).map_err(|error| error.to_string())?;
                if compare.insert(project, revision.to_owned()).is_some() {
                    return Err(format!("--compare names {spec} twice"));
                }
            }
            "--help" | "-h" => return Err(USAGE.into()),
            flag if flag.starts_with('-') => return Err(format!("unknown flag {flag}\n{USAGE}")),
            _ if command.is_none() => command = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    match command.as_deref() {
        Some("site") => Ok(SiteArgs {
            root,
            out: out.ok_or("site needs --out DIR")?,
            compare,
        }),
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    match parse(std::env::args().skip(1)).and_then(|args| site(&args)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("merci-ui: {message}");
            ExitCode::FAILURE
        }
    }
}

fn site(args: &SiteArgs) -> Result<(), String> {
    exec::install_cancellation()?;
    let workspace = Workspace::open(&args.root).map_err(|error| error.to_string())?;
    let _snapshot = merci::read_evidence(&workspace)?;
    let mut loaded = Vec::new();
    for id in workspace.projects().map_err(|error| error.to_string())? {
        loaded.push(workspace.load(&id).map_err(|error| error.to_string())?);
    }
    if let Some(unknown) = args
        .compare
        .keys()
        .find(|id| !loaded.iter().any(|item| item.project.id == **id))
    {
        return Err(format!("no project {unknown} to compare"));
    }
    let mut moves: BTreeMap<ProjectId, Pin> = BTreeMap::new();
    for item in &loaded {
        if let Some(revision) = args.compare.get(&item.project.id) {
            let checkout = Checkout::open(
                &merci::sibling_checkout(&workspace, &item.project.id)
                    .map_err(|error| error.to_string())?,
            )?;
            let revision = checkout.resolve(revision)?;
            let (next, _) = checkout.pin(&item.project.id, &item.project.pin.origin, revision)?;
            moves.insert(item.project.id.clone(), next);
        }
    }
    let evaluators: Vec<Evaluator<'_>> = loaded
        .iter()
        .map(|item| {
            Evaluator::new(
                &item.project,
                &item.records,
                &item.observed,
                Target::default(),
            )
        })
        .collect();
    let pages: Vec<merci_ui::Page<'_>> = evaluators
        .iter()
        .map(|evaluator| merci_ui::Page {
            evaluator,
            moved: moves
                .get(&evaluator.project().id)
                .map(|next| (next.revision.clone(), evaluator.impact(next))),
        })
        .collect();
    let removed =
        publish_site(&args.out, &merci_ui::render(&pages)).map_err(|error| error.to_string())?;
    for path in &removed {
        println!("removed {path}");
    }
    println!("merci.dev written to {}", args.out.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &[&str]) -> Result<SiteArgs, String> {
        parse(words.iter().map(|word| (*word).to_owned()))
    }

    #[test]
    fn site_takes_one_output_and_one_move_per_project() {
        let parsed = args(&[
            "--root",
            "/r",
            "site",
            "--out",
            "/o",
            "--compare",
            "marcellus=main",
        ])
        .unwrap();
        assert_eq!(parsed.root, PathBuf::from("/r"));
        assert_eq!(parsed.out, PathBuf::from("/o"));
        assert_eq!(
            parsed.compare,
            BTreeMap::from([(ProjectId::new("marcellus").unwrap(), "main".to_owned())])
        );
        assert!(args(&["site"]).unwrap_err().contains("--out"));
        assert!(args(&["site", "--out", "/o", "--out", "/p"]).is_err());
        assert!(args(&["site", "--out", "/o", "--compare", "marcellus"]).is_err());
        assert!(
            args(&[
                "site",
                "--out",
                "/o",
                "--compare",
                "m=a",
                "--compare",
                "m=b"
            ])
            .is_err()
        );
        assert!(args(&["serve", "--out", "/o"]).is_err());
        assert!(args(&["site", "--out", "/o", "--frobnicate"]).is_err());
    }
}
