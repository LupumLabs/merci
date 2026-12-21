//! `merci-ui`: render `merci.dev` static assurance pages and verified receipt
//! ledger explorers from a Merci tree.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use merci::ledger::publish_ledger_site_with_policies;
use wills::exec;
use wills::git::Checkout;
use wills::{Evaluator, Pin, ProjectId, Target, Workspace, publish_site};

const USAGE: &str = "\
usage:
  merci-ui [--root DIR] site --out DIR [--compare PROJECT=REV]...
  merci-ui ledger --ledger DIR --out DIR [--checkpoint FILE] [--policy FILE] [--quorum-policy FILE] [--candidate-tree OID] [--base-head OID] [--title TEXT]

  site    write merci.dev for every public project into DIR, which then holds
          exactly that render; --compare shows what moving a pin to REV reruns
  ledger  verify an RFC 9162 receipt ledger (and optional pinned checkpoint,
          release policy, and multi-receipt quorum policy) and write a static
          HTML + JSON explorer into DIR
";

#[derive(Debug, PartialEq, Eq)]
struct SiteArgs {
    root: PathBuf,
    out: PathBuf,
    compare: BTreeMap<ProjectId, String>,
}

#[derive(Debug, PartialEq, Eq)]
struct LedgerArgs {
    ledger: PathBuf,
    out: PathBuf,
    checkpoint: Option<PathBuf>,
    policy: Option<PathBuf>,
    quorum_policy: Option<PathBuf>,
    candidate_tree: Option<String>,
    base_head: Option<String>,
    title: String,
}

#[derive(Debug, PartialEq, Eq)]
enum Command {
    Site(SiteArgs),
    Ledger(LedgerArgs),
}

fn parse(raw: impl IntoIterator<Item = String>) -> Result<Command, String> {
    let mut root: Option<PathBuf> = None;
    let mut out = None;
    let mut ledger = None;
    let mut checkpoint = None;
    let mut policy = None;
    let mut quorum_policy = None;
    let mut candidate_tree = None;
    let mut base_head = None;
    let mut title = None;
    let mut compare = BTreeMap::new();
    let mut command = None;
    let mut raw = raw.into_iter();
    while let Some(arg) = raw.next() {
        let mut value = |flag: &str| raw.next().ok_or(format!("{flag} needs a value"));
        match arg.as_str() {
            "--root" if root.is_none() => root = Some(PathBuf::from(value("--root")?)),
            "--root" => return Err("--root is given twice".into()),
            "--out" if out.is_none() => out = Some(PathBuf::from(value("--out")?)),
            "--out" => return Err("--out is given twice".into()),
            "--ledger" if ledger.is_none() => ledger = Some(PathBuf::from(value("--ledger")?)),
            "--ledger" => return Err("--ledger is given twice".into()),
            "--checkpoint" if checkpoint.is_none() => {
                checkpoint = Some(PathBuf::from(value("--checkpoint")?));
            }
            "--checkpoint" => return Err("--checkpoint is given twice".into()),
            "--policy" if policy.is_none() => {
                policy = Some(PathBuf::from(value("--policy")?));
            }
            "--policy" => return Err("--policy is given twice".into()),
            "--quorum-policy" if quorum_policy.is_none() => {
                quorum_policy = Some(PathBuf::from(value("--quorum-policy")?));
            }
            "--quorum-policy" => return Err("--quorum-policy is given twice".into()),
            "--candidate-tree" if candidate_tree.is_none() => {
                candidate_tree = Some(value("--candidate-tree")?);
            }
            "--candidate-tree" => return Err("--candidate-tree is given twice".into()),
            "--base-head" if base_head.is_none() => {
                base_head = Some(value("--base-head")?);
            }
            "--base-head" => return Err("--base-head is given twice".into()),
            "--title" if title.is_none() => {
                let text = value("--title")?;
                if text.is_empty() || text.chars().any(char::is_control) {
                    return Err("--title must be non-empty and free of control characters".into());
                }
                title = Some(text);
            }
            "--title" => return Err("--title is given twice".into()),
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
        Some("site") => {
            if ledger.is_some()
                || checkpoint.is_some()
                || policy.is_some()
                || quorum_policy.is_some()
                || candidate_tree.is_some()
                || base_head.is_some()
                || title.is_some()
            {
                return Err(
                    "--ledger, --checkpoint, --policy, --quorum-policy, --candidate-tree, --base-head, and --title require `ledger`"
                        .into(),
                );
            }
            Ok(Command::Site(SiteArgs {
                root: root.unwrap_or_else(|| PathBuf::from(".")),
                out: out.ok_or("site needs --out DIR")?,
                compare,
            }))
        }
        Some("ledger") => {
            if root.is_some() || !compare.is_empty() {
                return Err("--root and --compare are not valid for `ledger`".into());
            }
            if policy.is_none()
                && quorum_policy.is_none()
                && (candidate_tree.is_some() || base_head.is_some())
            {
                return Err(
                    "--candidate-tree and --base-head require --policy FILE or --quorum-policy FILE"
                        .into(),
                );
            }
            Ok(Command::Ledger(LedgerArgs {
                ledger: ledger.ok_or("ledger needs --ledger DIR")?,
                out: out.ok_or("ledger needs --out DIR")?,
                checkpoint,
                policy,
                quorum_policy,
                candidate_tree,
                base_head,
                title: title.unwrap_or_else(|| "Receipt Ledger".to_owned()),
            }))
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let result = parse(std::env::args().skip(1)).and_then(|cmd| match cmd {
        Command::Site(args) => site(&args),
        Command::Ledger(args) => render_ledger_cmd(&args),
    });
    match result {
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

fn render_ledger_cmd(args: &LedgerArgs) -> Result<(), String> {
    // Leave default OS signal handling in place: this command spawns no
    // subprocesses, so SIGINT/SIGTERM must terminate immediately rather than
    // being captured by `wills::exec`'s subprocess-only cancellation flag.
    let published = publish_ledger_site_with_policies(
        &args.ledger,
        &args.out,
        args.checkpoint.as_deref(),
        args.policy.as_deref(),
        args.quorum_policy.as_deref(),
        args.candidate_tree.as_deref(),
        args.base_head.as_deref(),
        |snapshot, policy, quorum_policy| {
            merci_ui::render_ledger_with_policies(snapshot, &args.title, policy, quorum_policy)
        },
    )
    .map_err(|error| error.to_string())?;
    for path in &published.removed {
        println!("removed {path}");
    }
    println!(
        "ledger explorer written to {} ({} entries, size={}, root={})",
        args.out.display(),
        published.snapshot.entries.len(),
        published.snapshot.head.size,
        published.snapshot.head.root
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &[&str]) -> Result<Command, String> {
        parse(words.iter().map(|word| (*word).to_owned()))
    }

    #[test]
    fn site_takes_one_output_and_one_move_per_project() {
        let Command::Site(parsed) = args(&[
            "--root",
            "/r",
            "site",
            "--out",
            "/o",
            "--compare",
            "marcellus=main",
        ])
        .unwrap() else {
            panic!("expected site command");
        };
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
                "marcellus=a",
                "--compare",
                "marcellus=b",
            ])
            .is_err()
        );
        assert!(args(&["site", "--out", "/o", "--ledger", "/l"]).is_err());
        assert!(args(&["serve", "--out", "/o"]).is_err());
        assert!(args(&["site", "--out", "/o", "--frobnicate"]).is_err());
        assert!(args(&["ledger", "--ledger", "/l", "--out", "/o", "--frobnicate"]).is_err());
    }

    #[test]
    fn ledger_subcommand_parses_and_scopes_flags_strictly() {
        let Command::Ledger(parsed) = args(&[
            "ledger",
            "--ledger",
            "/l",
            "--out",
            "/o",
            "--checkpoint",
            "/cp.json",
            "--policy",
            "/policy.toml",
            "--candidate-tree",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "--base-head",
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            "--title",
            "CI Ledger",
        ])
        .unwrap() else {
            panic!("expected ledger command");
        };
        assert_eq!(parsed.ledger, PathBuf::from("/l"));
        assert_eq!(parsed.out, PathBuf::from("/o"));
        assert_eq!(parsed.checkpoint, Some(PathBuf::from("/cp.json")));
        assert_eq!(parsed.policy, Some(PathBuf::from("/policy.toml")));
        assert_eq!(parsed.quorum_policy, None);
        assert_eq!(
            parsed.candidate_tree.as_deref(),
            Some("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
        );
        assert_eq!(
            parsed.base_head.as_deref(),
            Some("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb")
        );
        assert_eq!(parsed.title, "CI Ledger");

        // Quorum policy alone (with OID overrides) and combined with --policy both parse.
        let Command::Ledger(quorum_only) = args(&[
            "ledger",
            "--ledger",
            "/l",
            "--out",
            "/o",
            "--quorum-policy",
            "/quorum.toml",
            "--candidate-tree",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        ])
        .unwrap() else {
            panic!("expected ledger command");
        };
        assert_eq!(quorum_only.policy, None);
        assert_eq!(
            quorum_only.quorum_policy,
            Some(PathBuf::from("/quorum.toml"))
        );

        let Command::Ledger(both_policies) = args(&[
            "ledger",
            "--ledger",
            "/l",
            "--out",
            "/o",
            "--policy",
            "/policy.toml",
            "--quorum-policy",
            "/quorum.toml",
        ])
        .unwrap() else {
            panic!("expected ledger command");
        };
        assert_eq!(both_policies.policy, Some(PathBuf::from("/policy.toml")));
        assert_eq!(
            both_policies.quorum_policy,
            Some(PathBuf::from("/quorum.toml"))
        );

        // Policy overrides without --policy/--quorum-policy, duplicate --quorum-policy,
        // and policy flags on site are refused.
        assert!(
            args(&[
                "ledger",
                "--ledger",
                "/l",
                "--out",
                "/o",
                "--candidate-tree",
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
            ])
            .is_err()
        );
        assert!(
            args(&[
                "ledger",
                "--ledger",
                "/l",
                "--out",
                "/o",
                "--quorum-policy",
                "/q1.toml",
                "--quorum-policy",
                "/q2.toml"
            ])
            .is_err()
        );
        assert!(args(&["site", "--out", "/o", "--policy", "/policy.toml"]).is_err());
        assert!(args(&["site", "--out", "/o", "--quorum-policy", "/quorum.toml"]).is_err());

        // Default title when omitted.
        let Command::Ledger(default_title) =
            args(&["ledger", "--ledger", "/l", "--out", "/o"]).unwrap()
        else {
            panic!("expected ledger command");
        };
        assert_eq!(default_title.title, "Receipt Ledger");

        // Missing required flags, duplicates, control chars, or site-only flags are refused.
        assert!(args(&["ledger", "--out", "/o"]).is_err());
        assert!(args(&["ledger", "--ledger", "/l"]).is_err());
        assert!(args(&["ledger", "--ledger", "/l", "--ledger", "/l2", "--out", "/o"]).is_err());
        assert!(args(&["ledger", "--ledger", "/l", "--out", "/o", "--root", "/r"]).is_err());
        assert!(
            args(&[
                "ledger",
                "--ledger",
                "/l",
                "--out",
                "/o",
                "--compare",
                "marcellus=main"
            ])
            .is_err()
        );
        assert!(
            args(&[
                "ledger",
                "--ledger",
                "/l",
                "--out",
                "/o",
                "--title",
                "bad\ntitle"
            ])
            .is_err()
        );
    }
}
