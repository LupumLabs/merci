//! `mercies`: check a Lean 4 Lake workspace's direct-import boundary policy
//! without running Lean.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use mercies::lean::host::check_boundary;
use serde_json::json;

const USAGE: &str = "\
usage: mercies lean [--workspace DIR] [--policy FILE] [--toolchain DIR] [--json]
       mercies -h | --help | -V | --version

  lean    load a Lean 4 Lake workspace without Lean and check its declarative
          boundary policy (defaults: --workspace proofs, --policy DIR/boundary-policy.toml)
";

#[derive(Debug, PartialEq, Eq)]
struct LeanArgs {
    workspace: PathBuf,
    policy: Option<PathBuf>,
    toolchain: Option<PathBuf>,
    json: bool,
}

fn parse(raw: impl IntoIterator<Item = String>) -> Result<LeanArgs, String> {
    let mut workspace: Option<PathBuf> = None;
    let mut policy: Option<PathBuf> = None;
    let mut toolchain: Option<PathBuf> = None;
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
            "--json" => json_flag = true,
            "--help" | "-h" => return Err(USAGE.into()),
            flag if flag.starts_with('-') => return Err(format!("unknown flag {flag}\n{USAGE}")),
            _ if command.is_none() => command = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    match command.as_deref() {
        Some("lean") => {
            let workspace = workspace.unwrap_or_else(|| PathBuf::from("proofs"));
            Ok(LeanArgs {
                workspace,
                policy,
                toolchain,
                json: json_flag,
            })
        }
        _ => Err(USAGE.into()),
    }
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
    let report = check_boundary(
        &args.workspace,
        args.policy.as_deref(),
        args.toolchain.as_deref(),
    )?;
    let elapsed_ms = started.elapsed().as_millis();

    if args.json {
        let violations: Vec<String> = report.violations.iter().map(ToString::to_string).collect();
        let doc = json!({
            "ok": report.is_ok(),
            "nodes": report.nodes,
            "workspace_edges": report.workspace_edges,
            "lane_checked": report.lane_checked,
            "elapsed_ms": elapsed_ms,
            "violations": violations,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&doc).map_err(|err| err.to_string())?
        );
    } else {
        println!(
            "lean boundary check: {} nodes, {} workspace edges, {} lane-checked modules ({} ms)",
            report.nodes, report.workspace_edges, report.lane_checked, elapsed_ms
        );
        for violation in &report.violations {
            eprintln!("violation: {violation}");
        }
    }

    if report.is_ok() {
        Ok(())
    } else {
        Err(format!("{} boundary violation(s)", report.violations.len()))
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
        assert_eq!(parsed.workspace, PathBuf::from("/tmp/proofs"));
        assert_eq!(parsed.policy, Some(PathBuf::from("/tmp/policy.toml")));
        assert_eq!(parsed.toolchain, Some(PathBuf::from("/tmp/lean")));
        assert!(parsed.json);
        assert!(args(&["lean", "--out", "/o"]).is_err());
        assert!(args(&["site"]).is_err());
    }
}
