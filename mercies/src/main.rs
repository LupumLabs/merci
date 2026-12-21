//! `mercies`: check a Lean 4 Lake workspace's direct-import boundary policy
//! without running Lean.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use mercies::lean::{
    host::{check_boundary, check_roots_boundary},
    quote::{DETAIL, quote},
};
use serde_json::json;

const USAGE: &str = "\
usage: mercies lean [--workspace DIR] [--policy FILE] [--toolchain DIR] [--json]
       mercies lean --source-root DIR [--source-root DIR ...] [--module MOD ...] [--exclude MOD ...] --policy FILE [--json]
       mercies -h | --help | -V | --version

  lean    load a Lean 4 Lake workspace or Lake-less source roots without Lean
          and check a declarative boundary policy (Lake defaults: --workspace proofs,
          --policy DIR/boundary-policy.toml)
";

#[derive(Debug, PartialEq, Eq)]
enum LeanTarget {
    Workspace {
        workspace: PathBuf,
        policy: Option<PathBuf>,
        toolchain: Option<PathBuf>,
    },
    Roots {
        roots: Vec<PathBuf>,
        modules: Vec<String>,
        exclude: Vec<String>,
        policy: PathBuf,
    },
}

#[derive(Debug, PartialEq, Eq)]
struct LeanArgs {
    target: LeanTarget,
    json: bool,
}

fn parse(raw: impl IntoIterator<Item = String>) -> Result<LeanArgs, String> {
    let mut workspace: Option<PathBuf> = None;
    let mut policy: Option<PathBuf> = None;
    let mut toolchain: Option<PathBuf> = None;
    let mut source_roots: Vec<PathBuf> = Vec::new();
    let mut modules: Vec<String> = Vec::new();
    let mut exclude: Vec<String> = Vec::new();
    let mut json_flag = false;
    let mut command = None;
    let mut raw = raw.into_iter();
    while let Some(arg) = raw.next() {
        let mut value = |flag: &str| raw.next().ok_or(format!("{flag} needs a value"));
        match arg.as_str() {
            "--workspace" if workspace.is_none() => {
                workspace = Some(PathBuf::from(value("--workspace")?));
            }
            "--workspace" => return Err("--workspace is given twice".into()),
            "--policy" if policy.is_none() => policy = Some(PathBuf::from(value("--policy")?)),
            "--policy" => return Err("--policy is given twice".into()),
            "--toolchain" if toolchain.is_none() => {
                toolchain = Some(PathBuf::from(value("--toolchain")?));
            }
            "--toolchain" => return Err("--toolchain is given twice".into()),
            "--source-root" => source_roots.push(PathBuf::from(value("--source-root")?)),
            "--module" => modules.push(value("--module")?),
            "--exclude" => exclude.push(value("--exclude")?),
            "--json" => json_flag = true,
            "--help" | "-h" => return Err(USAGE.into()),
            flag if flag.starts_with('-') => return Err(format!("unknown flag {flag}\n{USAGE}")),
            _ if command.is_none() => command = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    if command.as_deref() != Some("lean") {
        return Err(USAGE.into());
    }
    if !source_roots.is_empty() {
        if workspace.is_some() || toolchain.is_some() {
            return Err("--source-root cannot be combined with --workspace or --toolchain".into());
        }
        if !modules.is_empty() && !exclude.is_empty() {
            return Err("--module cannot be combined with --exclude".into());
        }
        let Some(policy) = policy else {
            return Err("--source-root requires --policy FILE".into());
        };
        return Ok(LeanArgs {
            target: LeanTarget::Roots {
                roots: source_roots,
                modules,
                exclude,
                policy,
            },
            json: json_flag,
        });
    }
    if !modules.is_empty() || !exclude.is_empty() {
        return Err("--module and --exclude require --source-root".into());
    }
    Ok(LeanArgs {
        target: LeanTarget::Workspace {
            workspace: workspace.unwrap_or_else(|| PathBuf::from("proofs")),
            policy,
            toolchain,
        },
        json: json_flag,
    })
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    if matches!(raw.as_slice(), [flag] if flag == "--version" || flag == "-V") {
        println!("mercies {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if raw.is_empty() || matches!(raw.as_slice(), [flag] if flag == "--help" || flag == "-h") {
        print!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    match parse(raw).and_then(|args| lean(&args)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("mercies: {message}");
            ExitCode::FAILURE
        }
    }
}

fn lean(args: &LeanArgs) -> Result<(), String> {
    let started = Instant::now();
    let report = match &args.target {
        LeanTarget::Workspace {
            workspace,
            policy,
            toolchain,
        } => check_boundary(workspace, policy.as_deref(), toolchain.as_deref())?,
        LeanTarget::Roots {
            roots,
            modules,
            exclude,
            policy,
        } => check_roots_boundary(roots, modules, exclude, policy)?,
    };
    let elapsed_ms = started.elapsed().as_millis();

    if args.json {
        let violations: Vec<String> = report.violations.iter().map(ToString::to_string).collect();
        let doc = json!({
            "ok": report.is_ok(),
            "nodes": report.nodes,
            "workspace_edges": report.workspace_edges,
            "lane_checked": report.lane_checked,
            "trust_checked": report.trust_checked,
            "total_violations": report.total_violations,
            "elapsed_ms": elapsed_ms,
            "violations": violations,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&doc).map_err(|err| err.to_string())?
        );
    } else if report.trust_checked > 0 {
        println!(
            "lean boundary check: {} nodes, {} workspace edges, {} lane-checked modules, {} trust-scanned modules ({} ms)",
            report.nodes,
            report.workspace_edges,
            report.lane_checked,
            report.trust_checked,
            elapsed_ms
        );
    } else {
        println!(
            "lean boundary check: {} nodes, {} workspace edges, {} lane-checked modules ({} ms)",
            report.nodes, report.workspace_edges, report.lane_checked, elapsed_ms
        );
    }
    if !args.json {
        for violation in &report.violations {
            eprintln!("violation: {}", quote(&violation.to_string(), DETAIL));
        }
        if report.total_violations > report.violations.len() {
            eprintln!(
                "... and {} more violation(s)",
                report.total_violations - report.violations.len()
            );
        }
    }

    if report.is_ok() {
        Ok(())
    } else {
        Err(format!("{} boundary violation(s)", report.total_violations))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &[&str]) -> Result<LeanArgs, String> {
        parse(words.iter().map(|word| (*word).to_owned()))
    }

    #[test]
    fn lean_command_parses_workspace_policy_and_json_flags() {
        let parsed = args(&[
            "lean",
            "--workspace",
            "/tmp/proofs",
            "--policy",
            "/tmp/policy.toml",
            "--toolchain",
            "/tmp/lean",
            "--json",
        ])
        .unwrap();
        assert_eq!(
            parsed.target,
            LeanTarget::Workspace {
                workspace: PathBuf::from("/tmp/proofs"),
                policy: Some(PathBuf::from("/tmp/policy.toml")),
                toolchain: Some(PathBuf::from("/tmp/lean")),
            }
        );
        assert!(parsed.json);
        assert!(args(&["lean", "--out", "/o"]).is_err());
        assert!(args(&["site"]).is_err());
    }

    #[test]
    fn lean_command_parses_source_roots_mode_and_refuses_conflicts() {
        let parsed = args(&[
            "lean",
            "--source-root",
            "lean",
            "--source-root",
            "tests/formal",
            "--exclude",
            "Aeneas",
            "--policy",
            "proofs/formal-boundary.toml",
            "--json",
        ])
        .unwrap();
        assert_eq!(
            parsed.target,
            LeanTarget::Roots {
                roots: vec![PathBuf::from("lean"), PathBuf::from("tests/formal")],
                modules: Vec::new(),
                exclude: vec!["Aeneas".to_owned()],
                policy: PathBuf::from("proofs/formal-boundary.toml"),
            }
        );
        assert!(parsed.json);
        assert!(args(&["lean", "--source-root", "lean"]).is_err());
        assert!(
            args(&[
                "lean",
                "--source-root",
                "lean",
                "--workspace",
                "proofs",
                "--policy",
                "p.toml"
            ])
            .is_err()
        );
        assert!(
            args(&[
                "lean",
                "--source-root",
                "lean",
                "--module",
                "A",
                "--exclude",
                "B",
                "--policy",
                "p.toml"
            ])
            .is_err()
        );
        assert!(args(&["lean", "--exclude", "A"]).is_err());
    }
}
