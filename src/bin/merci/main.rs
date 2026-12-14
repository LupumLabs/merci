//! `merci`: pin projects, run configured checkers, check Lean import boundaries,
//! and verify repositories.
//!
//! For read-only judgement queries (`status`, `relies`, `evidence`, `stale`),
//! use `wills`.

mod check;
mod helen;
mod receipt;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use merci::capture::extract::{CaptureAction, run_captures};
use merci::capture::manifest::CaptureManifest;
use merci::capture::toolchain::{resolve_aeneas_root, verify_and_stage};
use merci::hygiene::{HygienePolicy, check_workspace};
use merci::verify::{VerifyManifest, VerifyOptions, run_suites};
use mercies::lean::host::check_boundary;
use serde_json::json;
use wills::exec;
use wills::git::Checkout;
use wills::{
    Artifact, Check, Evidence, EvidenceId, Project, ProjectId, Workspace, workspace::write_atomic,
};

const USAGE: &str = "\
usage: merci [--root DIR] [--work DIR] COMMAND

  validate                                  validate every project
  pin PROJECT [--to REV] [--checkout DIR]   pin every file at REV (default HEAD)
  check PROJECT [EVIDENCE...] [--checkout DIR] [--write-generated]
                                            run checks and write their records
  lean [--workspace DIR] [--policy FILE] [--toolchain DIR] [--json]
                                            check a Lean 4 Lake workspace boundary policy
  capture list [--repo-root DIR] [--manifest FILE] [--json]
                                            list declarative capture.toml targets
  capture verify-pins [--repo-root DIR] [--manifest FILE] [--aeneas-root DIR]
                                            verify pinned Charon/Aeneas/rustc toolchain
  capture check [TARGET... | --all] [--repo-root DIR] [--manifest FILE] [--aeneas-root DIR] [--verify-profiles] [--keep-scratch]
                                            extract and verify Lean outputs without writing
  capture write TARGET... [--repo-root DIR] [--manifest FILE] [--aeneas-root DIR] [--verify-profiles] [--keep-scratch]
                                            extract and publish committed Lean outputs under lock
  hygiene [--repo-root DIR] [--manifest FILE] [--zero-deps] [--forbid-scripts] [--forbid-rq-refs] [--allow-script-prefix DIR ...] [--release-inventory FILE] [--json]
                                            audit Cargo manifests, configs, lockfile, sources, doctests, and scripts
  verify list [--repo-root DIR] [--manifest FILE] [--json]
                                            list declarative verify.toml suites
  verify run [SUITE... | --all] [--repo-root DIR] [--manifest FILE] [--aeneas-root DIR] [--skip-cache-get] [--skip-lean] [--keep-scratch] [--receipt FILE --run-id HEX64]
                                            run Cargo, capture, and hermetic Lean verification suites
  verify helen --executor FILE --executor-sha256 HEX64 --subject SUBJECT [--repo-root DIR]
               [--command-timeout SECONDS] [--max-lines N] [--pathspec PATH ...] [--verbose]
                                            run pinned native Helen verification only (Unix)
  -h, --help                                print this help message
  -V, --version                             print the merci version

The project root defaults to the current directory. Checkouts live beside
that root, under the manifest's checkout name or the project id.
For read-only judgement queries (`status`, `relies`, `evidence`, `stale`),
use `wills`.
";

struct Args {
    root: PathBuf,
    work: Option<PathBuf>,
    words: Vec<String>,
    flags: BTreeMap<String, Vec<String>>,
    switches: Vec<String>,
}

fn parse(mut raw: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut args = Args {
        root: PathBuf::from("."),
        work: None,
        words: Vec::new(),
        flags: BTreeMap::new(),
        switches: Vec::new(),
    };
    let mut seen_root = false;
    while let Some(arg) = raw.next() {
        match arg.as_str() {
            "--verbose" if args.has_switch("--verbose") => {
                return Err("--verbose given twice".into());
            }
            "--verbose" | "--write-generated" | "--json" | "--all" | "--keep-scratch"
            | "--zero-deps" | "--forbid-scripts" | "--forbid-rq-refs" | "--verify-profiles"
            | "--skip-cache-get" | "--skip-lean" | "--help" | "-h" | "--version" | "-V" => {
                args.switches.push(arg)
            }
            flag if flag.starts_with("--") => {
                let value = raw
                    .next()
                    .filter(|v| !v.starts_with("--") && !v.is_empty())
                    .ok_or_else(|| format!("{flag} needs a value"))?;
                match flag {
                    "--root" if !seen_root => {
                        args.root = value.into();
                        seen_root = true;
                    }
                    "--root" => return Err("--root given twice".into()),
                    "--work" if args.work.is_some() => return Err(format!("{flag} given twice")),
                    "--work" => args.work = Some(value.into()),
                    "--to"
                    | "--checkout"
                    | "--workspace"
                    | "--policy"
                    | "--toolchain"
                    | "--repo-root"
                    | "--manifest"
                    | "--aeneas-root"
                    | "--executor"
                    | "--executor-sha256"
                    | "--subject"
                    | "--command-timeout"
                    | "--max-lines"
                    | "--pathspec"
                    | "--receipt"
                    | "--run-id"
                    | "--release-inventory"
                    | "--allow-script-prefix" => {
                        args.flags
                            .entry(flag[2..].to_owned())
                            .or_default()
                            .push(value);
                    }
                    _ => return Err(format!("unknown flag {flag}")),
                }
            }
            _ => args.words.push(arg),
        }
    }
    if seen_root
        && !matches!(
            args.words.first().map(String::as_str),
            Some("pin" | "check" | "validate")
        )
    {
        return Err("--root requires validate, pin or check".into());
    }
    Ok(args)
}

impl Args {
    fn validate(&self) -> Result<(), String> {
        let words = &self.words;
        let sub = words.get(1).map(String::as_str);
        let allowed: &[&str] = match words[0].as_str() {
            "validate" if words.len() == 1 => &[],
            "pin" if words.len() == 2 => &["to", "checkout"],
            "check" if words.len() >= 2 => &["checkout", "write-generated", "work"],
            "lean" if words.len() == 1 => &["workspace", "policy", "toolchain", "json"],
            "hygiene" if words.len() == 1 => &[
                "repo-root",
                "manifest",
                "zero-deps",
                "forbid-scripts",
                "forbid-rq-refs",
                "allow-script-prefix",
                "release-inventory",
                "json",
            ],
            "capture" | "verify" if sub == Some("list") && words.len() == 2 => {
                &["repo-root", "manifest", "json"]
            }
            "capture" if sub == Some("verify-pins") && words.len() == 2 => {
                &["repo-root", "manifest", "aeneas-root"]
            }
            "capture" if sub == Some("check") => &[
                "repo-root",
                "manifest",
                "aeneas-root",
                "keep-scratch",
                "verify-profiles",
                "all",
            ],
            "capture" if sub == Some("write") && words.len() > 2 => &[
                "repo-root",
                "manifest",
                "aeneas-root",
                "keep-scratch",
                "verify-profiles",
            ],
            "verify" if sub == Some("helen") && words.len() == 2 => &[
                "executor",
                "executor-sha256",
                "subject",
                "repo-root",
                "command-timeout",
                "max-lines",
                "pathspec",
                "verbose",
            ],
            "verify" if sub == Some("run") => &[
                "repo-root",
                "manifest",
                "aeneas-root",
                "keep-scratch",
                "all",
                "skip-cache-get",
                "skip-lean",
                "receipt",
                "run-id",
            ],
            _ => return Err(format!("invalid command or operand count\n{USAGE}")),
        };
        for key in self
            .flags
            .keys()
            .map(String::as_str)
            .chain(self.switches.iter().map(|s| s.trim_start_matches('-')))
            .chain(self.work.as_ref().map(|_| "work"))
        {
            if !allowed.contains(&key) {
                return Err(format!("--{key} is not valid for this command"));
            }
            if !matches!(key, "pathspec" | "allow-script-prefix") {
                self.one(key)?;
            }
        }
        Ok(())
    }

    fn one(&self, flag: &str) -> Result<Option<&str>, String> {
        match self.flags.get(flag).map(Vec::as_slice) {
            None => Ok(None),
            Some([value]) => Ok(Some(value)),
            Some(_) => Err(format!("--{flag} given twice")),
        }
    }

    fn has_switch(&self, switch: &str) -> bool {
        self.switches.iter().any(|item| item == switch)
    }

    fn checkout(&self, workspace: &Workspace, project: &ProjectId) -> Result<Checkout, String> {
        let dir = match self.one("checkout")? {
            Some(dir) => PathBuf::from(dir),
            None => {
                merci::sibling_checkout(workspace, project).map_err(|error| error.to_string())?
            }
        };
        Checkout::open(&dir)
    }

    /// Absolute, because checkers run in subdirectories of it.
    fn work(&self, workspace: &Workspace, project: &ProjectId) -> Result<PathBuf, String> {
        let base = self
            .work
            .clone()
            .unwrap_or_else(|| workspace.root().join("target/merci"));
        std::path::absolute(base.join(project.as_str())).map_err(|error| format!("--work: {error}"))
    }
}

/// An exclusive advisory lock on a project's directory for one command, so
/// concurrent `check` or `pin` runs cannot interleave writes to its pin or
/// records. It ends with the process.
fn lock_project(workspace: &Workspace, project: &ProjectId) -> Result<std::fs::File, String> {
    let dir = workspace.root().join("projects").join(project.as_str());
    let handle =
        std::fs::File::open(&dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    match handle.try_lock() {
        Ok(()) => Ok(handle),
        Err(std::fs::TryLockError::WouldBlock) => {
            Err(format!("another merci command holds {}", dir.display()))
        }
        Err(std::fs::TryLockError::Error(error)) => Err(format!("{}: {error}", dir.display())),
    }
}

/// An exclusive workspace-wide advisory lock serializing commands that read or
/// write the shared `lean/` tree across all projects in `workspace`. Always
/// acquired in a consistent order after [`lock_project`] using non-blocking
/// `try_lock`, and held through all record writes.
fn lock_workspace_generated(workspace: &Workspace) -> Result<std::fs::File, String> {
    let dir = workspace.root();
    let handle = std::fs::File::open(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    match handle.try_lock() {
        Ok(()) => Ok(handle),
        Err(std::fs::TryLockError::WouldBlock) => Err(format!(
            "another merci command holds workspace {}",
            dir.display()
        )),
        Err(std::fs::TryLockError::Error(error)) => Err(format!("{}: {error}", dir.display())),
    }
}

fn project_id(text: Option<&String>) -> Result<ProjectId, String> {
    ProjectId::new(text.ok_or("missing PROJECT")?).map_err(|error| error.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(error) => {
            eprintln!("merci: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<ExitCode, String> {
    let raw = std::env::args_os()
        .skip(1)
        .map(std::ffi::OsString::into_string)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "arguments must be valid UTF-8")?;
    let args = parse(raw.into_iter())?;
    if (args.has_switch("--version") || args.has_switch("-V"))
        && args.words.is_empty()
        && args.flags.is_empty()
        && args.work.is_none()
    {
        println!("merci {}", env!("CARGO_PKG_VERSION"));
        return Ok(ExitCode::SUCCESS);
    }
    if args.has_switch("--help") || args.has_switch("-h") || args.words.is_empty() {
        print!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    args.validate()?;
    if args.words == ["verify", "helen"] {
        // Helen owns signal handling and supervision from process replacement onward.
        return helen::run(&args);
    }
    exec::install_cancellation()?;
    let command = args.words[0].as_str();
    let operands = &args.words[1..];
    match command {
        "validate" => {
            let workspace = Workspace::open(&args.root).map_err(|error| error.to_string())?;
            let _snapshot = merci::read_evidence(&workspace)?;
            for id in workspace.projects().map_err(|error| error.to_string())? {
                let loaded = workspace.load(&id).map_err(|error| error.to_string())?;
                println!(
                    "{id}: {} claims, {} evidence, {} records, pinned at {}",
                    loaded.project.claims().count(),
                    loaded.project.evidence().count(),
                    loaded.records.len(),
                    loaded.project.pin.revision.short()
                );
            }
            Ok(ExitCode::SUCCESS)
        }
        "pin" => {
            let workspace = Workspace::open(&args.root).map_err(|error| error.to_string())?;
            pin(&args, &workspace, &project_id(operands.first())?)
        }
        "check" => {
            let workspace = Workspace::open(&args.root).map_err(|error| error.to_string())?;
            check(
                &args,
                &workspace,
                &project_id(operands.first())?,
                &operands[1..],
            )
        }
        "lean" => {
            if !operands.is_empty() {
                return Err(format!("lean takes no positional arguments\n{USAGE}"));
            }
            lean(&args)?;
            Ok(ExitCode::SUCCESS)
        }
        "capture" => {
            capture(&args, operands)?;
            Ok(ExitCode::SUCCESS)
        }
        "hygiene" => {
            if !operands.is_empty() {
                return Err(format!("hygiene takes no positional arguments\n{USAGE}"));
            }
            hygiene(&args)?;
            Ok(ExitCode::SUCCESS)
        }
        "verify" => {
            verify_cmd(&args, operands)?;
            Ok(ExitCode::SUCCESS)
        }
        "site" => Err("`site` lives in `merci-ui`; run `merci-ui site ...`".into()),
        other => Err(format!("unknown command {other}\n{USAGE}")),
    }
}

fn pin(args: &Args, workspace: &Workspace, id: &ProjectId) -> Result<ExitCode, String> {
    let _lock = lock_project(workspace, id)?;
    let _workspace_lock = lock_workspace_generated(workspace)?;
    let checkout = args.checkout(workspace, id)?;
    let (declared, origin) = workspace.header(id).map_err(|error| error.to_string())?;
    if declared != *id {
        return Err(format!(
            "projects/{id}/project.toml declares project {declared}"
        ));
    }
    let current = workspace
        .pin_path(id)
        .exists()
        .then(|| workspace.pin(id))
        .transpose()
        .map_err(|error| error.to_string())?;
    let revision = checkout.resolve(args.one("to")?.unwrap_or("HEAD"))?;
    let (next, files) = checkout.pin(id, &origin, revision)?;
    let project = workspace
        .project_at(id, next.clone())
        .map_err(|error| error.to_string())?;
    if let Some(lost) = lost_anchors(&project, &files).first() {
        return Err(lost.clone());
    }
    write_atomic(&workspace.pin_path(id), next.to_json().as_bytes())
        .map_err(|error| error.to_string())?;
    println!(
        "{id}: pinned {} files at {}",
        next.files.len(),
        next.revision
    );
    for (path, before, after) in current
        .map(|current| current.changed(&next))
        .unwrap_or_default()
    {
        let mark = match (before, after) {
            (None, _) => "added",
            (_, None) => "removed",
            _ => "changed",
        };
        println!("  {mark}\t{path}");
    }
    Ok(ExitCode::SUCCESS)
}

/// Components whose file or anchor is missing from `files`.
fn lost_anchors(project: &Project, files: &BTreeMap<wills::RelPath, Vec<u8>>) -> Vec<String> {
    project
        .components()
        .filter_map(|component| {
            let file = component.file.as_ref()?;
            let Some(bytes) = files.get(file) else {
                return Some(format!("component {}: {file} is gone", component.id));
            };
            let anchor = component.anchor.as_ref()?;
            (!String::from_utf8_lossy(bytes).contains(anchor.as_str())).then(|| {
                format!(
                    "component {}: anchor {anchor:?} is gone from {file}",
                    component.id
                )
            })
        })
        .collect()
}

/// Returns the first input artifact of `evidence` whose upstream producer failed
/// or was refused earlier in the same batch.
fn blocked_by_failed_producer(
    evidence: &Evidence,
    failed_outputs: &BTreeSet<Artifact>,
) -> Option<Artifact> {
    evidence
        .inputs()
        .into_iter()
        .find(|artifact| failed_outputs.contains(artifact))
}

/// Returns `true` when `outcome` must fail the `merci check` exit status.
///
/// Any `Outcome::Fail` fails the run; any non-`Pass` outcome on an artifact
/// producer (such as a refused translation) also exits nonzero even in a
/// producer-only invocation so callers never launch downstream proofs against
/// stale generated files.
fn should_fail_exit(evidence: &Evidence, outcome: &wills::Outcome) -> bool {
    matches!(outcome, wills::Outcome::Fail { .. })
        || (!evidence.outputs().is_empty() && !matches!(outcome, wills::Outcome::Pass { .. }))
}

fn run_batch<F>(
    selected: &[&Evidence],
    workspace: &Workspace,
    id: &ProjectId,
    mut run_one: F,
) -> Result<ExitCode, String>
where
    F: FnMut(&Evidence) -> Result<wills::Record, String>,
{
    let mut failed = false;
    let mut failed_outputs: BTreeSet<Artifact> = BTreeSet::new();
    for &evidence in selected {
        if let Some(artifact) = blocked_by_failed_producer(evidence, &failed_outputs) {
            eprintln!(
                "{}: skipped because upstream producer did not pass for {artifact}",
                evidence.id
            );
            failed_outputs.extend(evidence.outputs());
            failed = true;
            continue;
        }
        let record = run_one(evidence).map_err(|error| format!("{}: {error}", evidence.id))?;
        let path = workspace.record_path(id, &evidence.id);
        // Refused before it replaces the previous record, so a check whose
        // record would be too large to read back leaves the old one in place.
        let json = record
            .to_json_bounded()
            .map_err(|error| error.to_string())?;
        write_atomic(&path, json.as_bytes()).map_err(|error| error.to_string())?;
        println!("{}\t{}", evidence.id, record.outcome.verdict());
        if !matches!(record.outcome, wills::Outcome::Pass { .. }) {
            failed_outputs.extend(evidence.outputs());
        }
        failed |= should_fail_exit(evidence, &record.outcome);
    }
    Ok(if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

fn check(
    args: &Args,
    workspace: &Workspace,
    id: &ProjectId,
    named: &[String],
) -> Result<ExitCode, String> {
    let _lock = lock_project(workspace, id)?;
    // Acquire the workspace-wide lock in consistent order after the project lock
    // BEFORE `workspace.load` hashes generated files or validates records, and
    // hold it across preflight, checks, generated writes, and record writes.
    let _workspace_lock = lock_workspace_generated(workspace)?;
    let loaded = workspace.load(id).map_err(|error| error.to_string())?;
    let project = &loaded.project;
    let checkout = args.checkout(workspace, id)?;
    let wanted: Vec<EvidenceId> = named
        .iter()
        .map(|name| EvidenceId::new(name).map_err(|error| error.to_string()))
        .collect::<Result<_, _>>()?;
    if let Some(unknown) = wanted.iter().find(|id| project.evidence_item(id).is_none()) {
        return Err(format!("{id} declares no evidence {unknown}"));
    }
    // Producers before consumers: translations write what Lean reads.
    let rank = |check: &Check| match check {
        Check::Translation(_) => 0,
        Check::Lean(_) => 1,
        Check::Kani(_) => 2,
    };
    let mut selected: Vec<_> = project
        .evidence()
        .filter(|evidence| wanted.is_empty() || wanted.contains(&evidence.id))
        .collect();
    selected.sort_by_key(|evidence| rank(&evidence.check));
    let write_generated = args.has_switch("--write-generated");
    let context = check::Context {
        workspace,
        project,
        checkout: &checkout,
        work: args.work(workspace, id)?,
        write_generated,
    };
    // Verify the full pin union and host Lean builds before running any check.
    context.preflight(&selected)?;
    run_batch(&selected, workspace, id, |evidence| context.run(evidence))
}

fn lean(args: &Args) -> Result<(), String> {
    let started = Instant::now();
    let workspace_dir = args
        .one("workspace")?
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("proofs"));
    let policy_path = args.one("policy")?.map(PathBuf::from);
    let toolchain_dir = args.one("toolchain")?.map(PathBuf::from);
    let report = check_boundary(
        &workspace_dir,
        policy_path.as_deref(),
        toolchain_dir.as_deref(),
    )?;
    let elapsed_ms = started.elapsed().as_millis();

    if args.has_switch("--json") {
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

fn capture(args: &Args, operands: &[String]) -> Result<(), String> {
    let Some((sub, targets)) = operands.split_first() else {
        return Err(format!(
            "capture requires a subcommand (list, verify-pins, check, write)\n{USAGE}"
        ));
    };
    let repo_root = match args.one("repo-root")? {
        Some(dir) => PathBuf::from(dir),
        None => std::env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?,
    };
    let manifest_path = match args.one("manifest")? {
        Some(path) => PathBuf::from(path),
        None => repo_root.join("proofs/capture.toml"),
    };
    let manifest = CaptureManifest::load(&manifest_path).map_err(|e| e.to_string())?;
    let aeneas_explicit = args.one("aeneas-root")?.map(PathBuf::from);
    let keep_scratch = args.has_switch("--keep-scratch");
    let force_verify_profiles = args.has_switch("--verify-profiles");

    match sub.as_str() {
        "list" => {
            if !targets.is_empty() {
                return Err("capture list takes no target names".into());
            }
            if args.has_switch("--json") {
                let items: Vec<_> = manifest
                    .captures
                    .values()
                    .map(|spec| {
                        let kind = if spec.check_only {
                            "check-only"
                        } else if spec.split_files {
                            "split"
                        } else {
                            "single"
                        };
                        json!({
                            "name": spec.name,
                            "kind": kind,
                            "source": spec.source,
                            "items": spec.start_from.len(),
                        })
                    })
                    .collect();
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({
                        "toolchain": manifest.toolchain,
                        "captures": items,
                    }))
                    .map_err(|e| e.to_string())?
                );
            } else {
                for spec in manifest.captures.values() {
                    let kind = if spec.check_only {
                        "check-only"
                    } else if spec.split_files {
                        "split"
                    } else {
                        "single"
                    };
                    println!(
                        "{}\t{}\t{}\t{} item(s)",
                        spec.name,
                        kind,
                        spec.source,
                        spec.start_from.len()
                    );
                }
            }
            Ok(())
        }
        "verify-pins" => {
            if !targets.is_empty() {
                return Err("capture verify-pins takes no target names".into());
            }
            let aeneas_root =
                resolve_aeneas_root(aeneas_explicit.as_deref()).map_err(|e| e.to_string())?;
            let verified = verify_and_stage(&manifest.toolchain, &aeneas_root, None)
                .map_err(|e| e.to_string())?;
            println!(
                "verified pinned toolchain: charon {} / aeneas {} / {}",
                manifest.toolchain.charon_version,
                manifest.toolchain.aeneas_version,
                verified.rust_toolchain()
            );
            Ok(())
        }
        "check" | "write" => {
            let action = if sub == "write" {
                CaptureAction::Write
            } else {
                CaptureAction::Check
            };
            let selected: Vec<&str> = if args.has_switch("--all") {
                if !targets.is_empty() || action == CaptureAction::Write {
                    return Err("--all requires capture check without explicit names".into());
                }
                manifest.captures.keys().map(String::as_str).collect()
            } else if !targets.is_empty() {
                targets.iter().map(String::as_str).collect()
            } else {
                return Err(format!("capture {sub} requires target name(s)"));
            };
            let specs: Vec<_> = selected
                .into_iter()
                .map(|name| {
                    let mut spec = manifest.capture(name).map_err(|e| e.to_string())?.clone();
                    spec.verify_profiles |= force_verify_profiles;
                    Ok::<_, String>(spec)
                })
                .collect::<Result<_, _>>()?;
            let aeneas_root =
                resolve_aeneas_root(aeneas_explicit.as_deref()).map_err(|e| e.to_string())?;
            let verified = verify_and_stage(&manifest.toolchain, &aeneas_root, None)
                .map_err(|e| e.to_string())?;
            for outcome in run_captures(
                &manifest,
                &specs,
                &verified,
                &repo_root,
                action,
                keep_scratch,
            )
            .map_err(|e| e.to_string())?
            {
                match action {
                    CaptureAction::Check => println!(
                        "capture {}\tok ({} file(s))",
                        outcome.name, outcome.files_checked
                    ),
                    CaptureAction::Write => println!(
                        "capture {}\twrote {} file(s)",
                        outcome.name, outcome.files_checked
                    ),
                }
            }
            Ok(())
        }
        other => Err(format!(
            "unknown capture subcommand `{other}` (expected list, verify-pins, check, or write)"
        )),
    }
}

fn resolve_hygiene_policy(args: &Args, repo_root: &Path) -> Result<HygienePolicy, String> {
    let mut policy = match args.one("manifest")? {
        Some(path) => {
            VerifyManifest::load(Path::new(path))
                .map_err(|e| e.to_string())?
                .hygiene
        }
        None => {
            let default_manifest = repo_root.join("proofs/verify.toml");
            if default_manifest.is_file() {
                VerifyManifest::load(&default_manifest)
                    .map_err(|e| e.to_string())?
                    .hygiene
            } else {
                HygienePolicy::default()
            }
        }
    };
    if args.has_switch("--zero-deps") {
        policy.require_zero_external_deps = true;
    }
    if args.has_switch("--forbid-scripts") {
        policy.forbid_scripts = true;
    }
    if args.has_switch("--forbid-rq-refs") {
        policy.forbid_rq_refs = true;
    }
    if let Some(prefixes) = args.flags.get("allow-script-prefix") {
        for prefix in prefixes {
            if !policy.allowed_script_prefixes.contains(prefix) {
                policy.allowed_script_prefixes.push(prefix.clone());
            }
        }
    }
    if let Some(inv) = args.one("release-inventory")? {
        policy.release_inventory = Some(PathBuf::from(inv));
    }
    Ok(policy)
}

fn hygiene(args: &Args) -> Result<(), String> {
    let repo_root = match args.one("repo-root")? {
        Some(dir) => PathBuf::from(dir),
        None => std::env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?,
    };
    let policy = resolve_hygiene_policy(args, &repo_root)?;
    let report = check_workspace(&repo_root, &policy)?;
    if args.has_switch("--json") {
        let findings: Vec<_> = report
            .findings
            .iter()
            .map(|f| {
                json!({
                    "path": f.path,
                    "rule": f.rule,
                    "message": f.message,
                })
            })
            .collect();
        let doc = json!({
            "ok": report.is_clean(),
            "manifests_checked": report.manifests_checked,
            "rust_files_checked": report.rust_files_checked,
            "findings": findings,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "hygiene: {} manifest(s), {} Rust file(s), {} finding(s)",
            report.manifests_checked,
            report.rust_files_checked,
            report.findings.len()
        );
        for finding in &report.findings {
            eprintln!("finding: {finding}");
        }
    }
    if report.is_clean() {
        Ok(())
    } else {
        Err(format!("{} hygiene finding(s)", report.findings.len()))
    }
}

fn verify_cmd(args: &Args, operands: &[String]) -> Result<(), String> {
    let Some((sub, rest)) = operands.split_first() else {
        return Err(format!(
            "verify requires a subcommand (list, run or helen)\n{USAGE}"
        ));
    };
    let repo_root = match args.one("repo-root")? {
        Some(dir) => PathBuf::from(dir),
        None => std::env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?,
    };
    let manifest_path = match args.one("manifest")? {
        Some(file) => PathBuf::from(file),
        None => repo_root.join("proofs/verify.toml"),
    };
    let (manifest, job) = match (args.one("receipt")?, args.one("run-id")?) {
        (None, None) => (
            VerifyManifest::load(&manifest_path).map_err(|e| e.to_string())?,
            None,
        ),
        (Some(path), Some(id)) => {
            let (manifest, job) =
                receipt::Job::prepare(&repo_root, &manifest_path, Path::new(path), id)
                    .map_err(|e| e.to_string())?;
            (manifest, Some(job))
        }
        _ => return Err("--receipt and --run-id must be supplied together".into()),
    };
    match sub.as_str() {
        "list" => {
            if !rest.is_empty() {
                return Err("verify list takes no positional arguments".into());
            }
            if args.has_switch("--json") {
                let suites: Vec<_> = manifest
                    .suites
                    .iter()
                    .map(|(name, suite)| {
                        json!({
                            "name": name,
                            "captures_all": suite.captures_all,
                            "captures": suite.captures,
                            "lean_dir": suite.lean.as_ref().map(|l| l.dir.as_str()),
                            "lean_boundary": suite.lean_boundary,
                            "hygiene": suite.hygiene,
                            "cargo_fmt": suite.cargo_fmt,
                            "cargo_clippy": suite.cargo_clippy,
                            "cargo_doc": suite.cargo_doc,
                            "cargo_test": suite.cargo_test,
                        })
                    })
                    .collect();
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({
                        "capture_manifest": manifest.capture_manifest,
                        "suites": suites,
                    }))
                    .map_err(|e| e.to_string())?
                );
            } else {
                for (name, suite) in &manifest.suites {
                    let lean_dir = suite.lean.as_ref().map_or("-", |l| l.dir.as_str());
                    let cap_label = if suite.captures_all {
                        "all".to_owned()
                    } else {
                        format!("{} capture(s)", suite.captures.len())
                    };
                    println!("{name}\t{cap_label}\tlean={lean_dir}");
                }
            }
            Ok(())
        }
        "run" => {
            let selected: Vec<String> = if args.has_switch("--all") {
                if !rest.is_empty() {
                    return Err("verify run: cannot combine --all with explicit suite names".into());
                }
                manifest.suites.keys().cloned().collect()
            } else if !rest.is_empty() {
                rest.to_vec()
            } else if manifest.suites.contains_key("default") {
                vec!["default".to_owned()]
            } else {
                return Err("verify run requires suite name(s) or --all".into());
            };
            let options = VerifyOptions {
                skip_cache_get: args.has_switch("--skip-cache-get"),
                skip_lean: args.has_switch("--skip-lean"),
                keep_scratch: args.has_switch("--keep-scratch"),
                aeneas_root: args.one("aeneas-root")?.map(PathBuf::from),
            };
            let outcomes = match job {
                Some(job) => job
                    .run(&manifest, &selected, &options)
                    .map_err(|e| e.to_string())?,
                None => run_suites(&manifest, &selected, &repo_root, &options)
                    .map_err(|e| e.to_string())?,
            };
            for outcome in outcomes {
                let lean_status = if outcome.lean_built {
                    "built"
                } else {
                    match manifest.suites.get(&outcome.suite) {
                        Some(s) if s.lean.is_some() => "skipped",
                        Some(s) if s.lean_boundary.is_some() && options.skip_lean => {
                            "boundary=skipped"
                        }
                        Some(s) if s.lean_boundary.is_some() => "boundary",
                        _ => "none",
                    }
                };
                println!(
                    "verify {}\tok ({} capture(s), lean={lean_status})",
                    outcome.suite, outcome.captures_checked,
                );
            }
            Ok(())
        }
        other => Err(format!(
            "unknown verify subcommand `{other}` (expected list, run or helen)"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &[&str]) -> Result<Args, String> {
        parse(words.iter().map(|word| (*word).to_owned()))
    }

    #[test]
    fn flags_take_one_value_and_unknown_flags_are_refused() {
        let parsed = args(&["--root", "/r", "check", "p", "e", "--write-generated"]).unwrap();
        assert_eq!(parsed.root, PathBuf::from("/r"));
        assert_eq!(parsed.words, ["check", "p", "e"]);
        assert!(args(&["--frobnicate", "x"]).is_err());
        assert!(args(&["pin", "p", "--to"]).is_err());
        let twice = args(&["pin", "p", "--to", "a", "--to", "b"]).unwrap();
        assert!(twice.one("to").is_err());
    }

    #[test]
    fn a_project_lock_excludes_a_second_holder() {
        let root = std::env::temp_dir().join(format!("merci-lock-{}", std::process::id()));
        std::fs::create_dir_all(root.join("projects/demo")).unwrap();
        let workspace = Workspace::open(&root).unwrap();
        let id = ProjectId::new("demo").unwrap();
        let held = lock_project(&workspace, &id).unwrap();
        assert!(
            lock_project(&workspace, &id)
                .unwrap_err()
                .contains("another merci command")
        );
        drop(held);
        let released = (0..200).any(|_| {
            lock_project(&workspace, &id).is_ok() || {
                std::thread::sleep(std::time::Duration::from_millis(10));
                false
            }
        });
        assert!(released);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_relative_work_directory_becomes_absolute() {
        let root = std::env::temp_dir().join(format!("merci-work-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("projects")).unwrap();
        let workspace = Workspace::open(&root).unwrap();
        let parsed = args(&["--work", "scratch", "check", "demo"]).unwrap();
        let work = parsed
            .work(&workspace, &ProjectId::new("demo").unwrap())
            .unwrap();
        assert!(
            work.is_absolute() && work.ends_with("scratch/demo"),
            "{}",
            work.display()
        );
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn failed_producer_blocks_dependent_consumer_only() {
        let project = Project::new(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "tr"
aeneas = { commit = "1111111111111111111111111111111111111111", sha256 = "2222222222222222222222222222222222222222222222222222222222222222" }
charon = { commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-06-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }
pointer-width = 64

[[configuration]]
id = "lean"
lean = "4.31.0"
lean-library = "1111111111111111111111111111111111111111"

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "translate-a"
summary = "translate a"
configuration = "tr"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo.A"

[[evidence]]
id = "prove-a"
summary = "prove a"
configuration = "lean"
checker = "lean"
modules = ["Merci.Demo.A.Types", "Merci.Demo.A.Funs", "Merci.Demo.A.Proof"]
theorems = ["Merci.Demo.A.Proof.t"]

[[evidence]]
id = "prove-other"
summary = "prove other"
configuration = "lean"
checker = "lean"
modules = ["Merci.Demo.Other"]
theorems = ["Merci.Demo.Other.t"]
"#,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"6666666666666666666666666666666666666666","files":{"src/lib.rs":"7777777777777777777777777777777777777777777777777777777777777777"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let prod = project
            .evidence_item(&EvidenceId::new("translate-a").unwrap())
            .unwrap();
        let dep = project
            .evidence_item(&EvidenceId::new("prove-a").unwrap())
            .unwrap();
        let indep = project
            .evidence_item(&EvidenceId::new("prove-other").unwrap())
            .unwrap();

        let failed_outputs = prod.outputs();
        assert!(blocked_by_failed_producer(dep, &failed_outputs).is_some());
        assert!(blocked_by_failed_producer(indep, &failed_outputs).is_none());

        let root = std::env::temp_dir().join(format!("merci-batch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("projects/demo/records")).unwrap();
        let workspace = Workspace::open(&root).unwrap();
        let id = ProjectId::new("demo").unwrap();

        let make_record = |evidence: &Evidence, outcome: wills::Outcome| wills::Record {
            schema: wills::RECORD_SCHEMA,
            evidence: evidence.id.clone(),
            definition: project.definition(evidence),
            inputs: BTreeMap::new(),
            outputs: BTreeMap::new(),
            tools: BTreeMap::new(),
            outcome,
            graph: None,
        };

        let prod_only = run_batch(&[prod], &workspace, &id, |ev| {
            Ok(make_record(
                ev,
                wills::Outcome::Refused {
                    diagnostic: "unsupported construct".into(),
                },
            ))
        })
        .unwrap();
        assert_eq!(prod_only, ExitCode::FAILURE);
        let prod_record = std::fs::read_to_string(workspace.record_path(&id, &prod.id)).unwrap();
        assert!(
            prod_record.contains("unsupported construct"),
            "{prod_record}"
        );

        let host_error = run_batch(&[prod], &workspace, &id, |_| {
            Err("cannot read committed module".into())
        });
        assert!(host_error.is_err());
        assert_eq!(
            std::fs::read_to_string(workspace.record_path(&id, &prod.id)).unwrap(),
            prod_record
        );

        let dep_record_path = workspace.record_path(&id, &dep.id);
        std::fs::write(&dep_record_path, "prior-consumer-record").unwrap();
        let mut executed = Vec::new();
        let mixed = run_batch(&[prod, dep, indep], &workspace, &id, |ev| {
            executed.push(ev.id.clone());
            let outcome = if ev.id == prod.id {
                wills::Outcome::Refused {
                    diagnostic: "refused translation".into(),
                }
            } else {
                wills::Outcome::Pass {
                    theorems: BTreeMap::new(),
                    checks: None,
                }
            };
            Ok(make_record(ev, outcome))
        })
        .unwrap();
        assert_eq!(mixed, ExitCode::FAILURE);
        assert_eq!(executed, vec![prod.id.clone(), indep.id.clone()]);
        assert_eq!(
            std::fs::read_to_string(&dep_record_path).unwrap(),
            "prior-consumer-record"
        );
        assert!(workspace.record_path(&id, &indep.id).is_file());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn check_preflight_failure_leaves_records_and_generated_files_untouched() {
        let root =
            std::env::temp_dir().join(format!("merci-preflight-abort-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws_root = root.join("merci");
        let checkout_dir = root.join("checkout");
        let project_dir = ws_root.join("projects/demo");
        let shared_dir = ws_root.join("lean/Merci/Demo");
        std::fs::create_dir_all(&checkout_dir).unwrap();
        std::fs::create_dir_all(&project_dir).unwrap();
        std::fs::create_dir_all(&shared_dir).unwrap();

        let status = std::process::Command::new("git")
            .args(["init", "-q"])
            .arg(&checkout_dir)
            .status()
            .unwrap();
        assert!(status.success());

        std::fs::write(
            project_dir.join("project.toml"),
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "lean-a"
lean = "4.30.0"
lean-library = "1111111111111111111111111111111111111111"

[[configuration]]
id = "lean-b"
lean = "4.31.0"
lean-library = "1111111111111111111111111111111111111111"

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-a"
summary = "a"
configuration = "lean-a"
checker = "lean"
modules = ["Merci.Demo.Types"]
theorems = ["Merci.Demo.Types.t"]

[[evidence]]
id = "ev-b"
summary = "b"
configuration = "lean-b"
checker = "lean"
modules = ["Merci.Demo.Types"]
theorems = ["Merci.Demo.Types.u"]
"#,
        )
        .unwrap();
        std::fs::write(
            project_dir.join("pin.json"),
            r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"6666666666666666666666666666666666666666","files":{"src/lib.rs":"7777777777777777777777777777777777777777777777777777777777777777"}}"#,
        )
        .unwrap();

        let workspace = Workspace::open(&ws_root).unwrap();
        let target = workspace.root().join("lean/Merci/Demo/Types.lean");
        std::fs::write(&target, b"committed-types").unwrap();

        let mut flags = BTreeMap::new();
        flags.insert(
            "checkout".to_owned(),
            vec![checkout_dir.display().to_string()],
        );
        let args = Args {
            root: workspace.root().to_path_buf(),
            work: Some(root.join("work")),
            words: Vec::new(),
            flags,
            switches: vec!["--write-generated".to_owned()],
        };
        let id = ProjectId::new("demo").unwrap();
        let err = check(&args, &workspace, &id, &[]).unwrap_err();
        assert!(err.contains("incompatible lean pins"), "{err}");
        assert_eq!(std::fs::read(&target).unwrap(), b"committed-types");
        assert!(
            !workspace
                .record_path(&id, &EvidenceId::new("ev-a").unwrap())
                .exists()
        );
        assert!(
            !workspace
                .record_path(&id, &EvidenceId::new("ev-b").unwrap())
                .exists()
        );

        // A sibling test may be mid-spawn, briefly holding a forked copy of the
        // flock descriptor from the first `check` until its exec closes it.
        let held = (0..200)
            .find_map(|_| match lock_workspace_generated(&workspace) {
                Ok(file) => Some(file),
                Err(_) => {
                    std::thread::sleep(std::time::Duration::from_millis(10));
                    None
                }
            })
            .expect("workspace lock should become available after check returns");
        let blocked = check(&args, &workspace, &id, &[]).unwrap_err();
        assert!(
            blocked.contains("another merci command holds workspace"),
            "{blocked}"
        );
        drop(held);

        let records_dir = ws_root.join("projects/demo/records");
        std::fs::create_dir_all(&records_dir).unwrap();
        std::fs::write(records_dir.join("stray.json"), b"{not valid json").unwrap();
        // A sibling test may be mid-spawn, with a forked child briefly holding
        // a copy of the descriptor until its exec closes it; wait for release.
        let mut bad_rec = String::new();
        for _ in 0..200 {
            let err = check(&args, &workspace, &id, &[]).unwrap_err();
            if err.contains("another merci command holds") {
                std::thread::sleep(std::time::Duration::from_millis(10));
                continue;
            }
            bad_rec = err;
            break;
        }
        assert!(bad_rec.contains("stray.json"), "{bad_rec}");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn version_and_list_json_flags_validate_strictly() {
        let ver = parse(["--version".to_owned()].into_iter()).unwrap();
        assert!(ver.has_switch("--version"));
        assert!(ver.words.is_empty());

        let bad_ver = parse(
            [
                "verify".to_owned(),
                "helen".to_owned(),
                "--version".to_owned(),
            ]
            .into_iter(),
        )
        .unwrap();
        assert!(bad_ver.validate().is_err());

        for cmd in ["capture", "verify"] {
            let list_json =
                parse([cmd.to_owned(), "list".to_owned(), "--json".to_owned()].into_iter())
                    .unwrap();
            list_json.validate().unwrap();
        }
    }

    #[test]
    fn hygiene_autoloads_verify_toml_and_merges_cli_flags() {
        let root = std::env::temp_dir().join(format!("merci-hygiene-cfg-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("proofs")).unwrap();
        std::fs::write(
            root.join("proofs/verify.toml"),
            r#"
[hygiene]
forbid_scripts = true
allowed_script_prefixes = ["engine/py"]
extra_roots = ["detached"]

[suite.default]
hygiene = true
"#,
        )
        .unwrap();

        let parsed = args(&["hygiene", "--allow-script-prefix", "vav/py", "--zero-deps"]).unwrap();
        parsed.validate().unwrap();
        let policy = resolve_hygiene_policy(&parsed, &root).unwrap();
        assert!(policy.forbid_scripts);
        assert!(policy.require_zero_external_deps);
        assert_eq!(policy.allowed_script_prefixes, vec!["engine/py", "vav/py"]);
        assert_eq!(policy.extra_roots, vec!["detached"]);

        let missing = args(&["hygiene", "--manifest", "no-such-file.toml"]).unwrap();
        missing.validate().unwrap();
        assert!(resolve_hygiene_policy(&missing, &root).is_err());

        let _ = std::fs::remove_dir_all(&root);
    }
}
