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
use merci::ledger::{
    AuditCheckpointRef, EntrySelector, GossipObservation, GossipVerdict, LedgerHead,
    LedgerRelation, MAX_AUDIT_BUNDLE_BYTES, MAX_CONSISTENCY_CHAIN_HOPS, MAX_GOSSIP_CHECKPOINTS,
    MAX_GOSSIP_PROOFS, MAX_PROOF_BUNDLE_BYTES, ReceiptDisposition, append_receipt_file,
    audit_gossip, diff_ledgers, evaluate_and_export_ledger_policy,
    evaluate_and_export_ledger_quorum, evaluate_audit_bundle_policy, evaluate_quorum_bundle_policy,
    export_audit_bundle, get_entry, init_ledger, list_entries, parse_audit_bundle,
    parse_consistency_bundle, parse_inclusion_bundle, prove_consistency, prove_inclusion,
    read_audit_policy_file, read_checkpoint_file, read_quorum_bundle_file, read_quorum_policy_file,
    read_regular_input, splice_consistency_bundles, sync_ledger, verify_audit_bundle,
    verify_consistency_bundle, verify_consistency_chain, verify_inclusion_bundle, verify_ledger,
    verify_quorum_bundle, write_checkpoint,
};
use merci::verify::{
    MAX_RECEIPT_BYTES, SuiteLeanPlan, VerifyManifest, VerifyOptions, plan_suite_lean, run_suites,
};
use mercies::lean::{
    host::{check_boundary, check_roots_boundary},
    quote::{DETAIL, quote},
};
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
       [--source-root DIR ...] [--module MOD ...] [--exclude MOD ...]
                                            check a Lean 4 Lake workspace or Lake-less roots boundary policy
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
  verify plan [SUITE... | --all] [--repo-root DIR] [--manifest FILE] [--json]
                                            resolve suite checks and static Lean module closures without running Lean
  verify run [SUITE... | --all] [--repo-root DIR] [--manifest FILE] [--aeneas-root DIR] [--lean-host DIR] [--lean-cache DIR] [--skip-cache-get] [--skip-lean] [--keep-scratch] [--receipt FILE --run-id HEX64 [--ledger DIR]] [--json]
                                            run Cargo, capture, and hermetic Lean verification suites
  verify helen --executor FILE --executor-sha256 HEX64 --subject SUBJECT [--repo-root DIR]
               [--command-timeout SECONDS] [--max-lines N] [--pathspec PATH ...] [--verbose]
                                            run pinned native Helen verification only (Unix)
  ledger init DIR [--json]                  initialize an empty private RFC 9162 receipt ledger
  ledger append DIR RECEIPT [--json]        canonicalize and append a verification receipt to the ledger
  ledger verify DIR [--previous-size N --previous-root HEX64 | --checkpoint FILE] [--json]
                                            verify ledger integrity and optional append-only consistency
  ledger checkpoint DIR --out FILE [--json] verify the ledger and atomically write or ratchet a checkpoint file
  ledger log DIR [--result passed|failed|incomplete] [--limit N] [--json]
                                            list verified receipt summaries (latest N when --limit is set)
  ledger show DIR (--index N | --run-id HEX64) [--raw | --json]
                                            show one verified receipt entry (or emit exact canonical JSON with --raw)
  ledger sync SRC DST [--json]              verify and atomically replicate missing suffix entries from SRC into DST
  ledger diff BASE TARGET [--json]          verify both ledgers and compare their append-only relationship
  ledger prove DIR --index N [--json]       emit an offline RFC 9162 inclusion proof bundle for leaf N
  ledger consistency DIR --from-size N [--json]
                                            emit an offline RFC 9162 consistency proof from size N to head
  ledger verify-proof --entry FILE --proof FILE [--head-size N --head-root HEX64 | --checkpoint FILE] [--json]
                                            verify a receipt inclusion proof offline (pin --head-* or --checkpoint for independent trust; without them, verifies internal proof consistency only)
  ledger verify-consistency --proof FILE [--from-size N --from-root HEX64 | --from-checkpoint FILE] [--to-size M --to-root HEX64 | --to-checkpoint FILE] [--json]
                                            verify a consistency proof bundle offline (pin --from-*/--to-* or checkpoints for independent trust; without them, verifies internal proof consistency only)
  ledger splice-consistency --first FILE --second FILE [--from-size N --from-root HEX64 | --from-checkpoint FILE] [--to-size M --to-root HEX64 | --to-checkpoint FILE] [--json]
                                            verify and splice two power-of-two-aligned consistency proof bundles offline
  ledger verify-chain --proof FILE [--proof FILE]... [--from-size N --from-root HEX64 | --from-checkpoint FILE] [--to-size M --to-root HEX64 | --to-checkpoint FILE] [--json]
                                            verify a contiguous multi-hop chain of RFC 9162 consistency proof bundles offline
  ledger export-bundle DIR (--index N | --run-id HEX64) [--from-size N [--from-root HEX64] | --from-checkpoint FILE] [--json]
                                            export a self-contained offline audit bundle (receipt + inclusion + optional consistency proof)
  ledger verify-bundle --bundle FILE [--head-size N --head-root HEX64 | --checkpoint FILE] [--from-size N --from-root HEX64 | --from-checkpoint FILE] [--policy FILE [--candidate-tree OID] [--base-head OID]] [--json]
                                            verify a self-contained offline audit bundle against optional pinned checkpoints and release policy
  ledger gate DIR --policy FILE [--previous-size N --previous-root HEX64 | --checkpoint FILE] [--candidate-tree OID] [--base-head OID] [--export-bundle FILE] [--json]
                                            verify a ledger against a declarative release policy and optionally export the admitting audit bundle
  ledger gate-quorum DIR --policy FILE [--previous-size N --previous-root HEX64 | --checkpoint FILE] [--candidate-tree OID] [--base-head OID] [--export-bundle FILE] [--json]
                                            verify a ledger against a multi-receipt quorum release policy (with exact distinct-run matching) and optionally export the admitting quorum bundle
  ledger verify-quorum --bundle FILE [--head-size N --head-root HEX64 | --checkpoint FILE] [--from-size N --from-root HEX64 | --from-checkpoint FILE] [--policy FILE [--candidate-tree OID] [--base-head OID]] [--json]
                                            verify a self-contained multi-receipt quorum bundle offline against optional pinned checkpoints and quorum policy
  ledger gossip --checkpoint FILE [--checkpoint FILE]... [--proof FILE]... [--require-complete] [--json]
                                            audit multiple independently observed checkpoints and RFC 9162 consistency proofs for split-view equivocation and linearity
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
            | "--skip-cache-get" | "--skip-lean" | "--raw" | "--require-complete" | "--help"
            | "-h" | "--version" | "-V" => args.switches.push(arg),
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
                    | "--source-root"
                    | "--module"
                    | "--exclude"
                    | "--repo-root"
                    | "--manifest"
                    | "--aeneas-root"
                    | "--lean-host"
                    | "--lean-cache"
                    | "--executor"
                    | "--executor-sha256"
                    | "--subject"
                    | "--command-timeout"
                    | "--max-lines"
                    | "--pathspec"
                    | "--receipt"
                    | "--run-id"
                    | "--ledger"
                    | "--checkpoint"
                    | "--from-checkpoint"
                    | "--to-checkpoint"
                    | "--out"
                    | "--result"
                    | "--limit"
                    | "--previous-size"
                    | "--previous-root"
                    | "--index"
                    | "--from-size"
                    | "--from-root"
                    | "--to-size"
                    | "--to-root"
                    | "--entry"
                    | "--proof"
                    | "--bundle"
                    | "--export-bundle"
                    | "--candidate-tree"
                    | "--base-head"
                    | "--first"
                    | "--second"
                    | "--head-size"
                    | "--head-root"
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
            "lean" if words.len() == 1 => &[
                "workspace",
                "policy",
                "toolchain",
                "source-root",
                "module",
                "exclude",
                "json",
            ],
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
            "verify" if sub == Some("plan") => &["repo-root", "manifest", "all", "json"],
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
                "lean-host",
                "lean-cache",
                "keep-scratch",
                "all",
                "skip-cache-get",
                "skip-lean",
                "receipt",
                "run-id",
                "ledger",
                "json",
            ],
            "ledger" if sub == Some("init") && words.len() == 3 => &["json"],
            "ledger" if sub == Some("append") && words.len() == 4 => &["json"],
            "ledger" if sub == Some("verify") && words.len() == 3 => {
                &["previous-size", "previous-root", "checkpoint", "json"]
            }
            "ledger" if sub == Some("checkpoint") && words.len() == 3 => &["out", "json"],
            "ledger" if sub == Some("log") && words.len() == 3 => &["result", "limit", "json"],
            "ledger" if sub == Some("show") && words.len() == 3 => {
                &["index", "run-id", "raw", "json"]
            }
            "ledger" if sub == Some("sync") && words.len() == 4 => &["json"],
            "ledger" if sub == Some("diff") && words.len() == 4 => &["json"],
            "ledger" if sub == Some("prove") && words.len() == 3 => &["index", "json"],
            "ledger" if sub == Some("consistency") && words.len() == 3 => &["from-size", "json"],
            "ledger" if sub == Some("verify-proof") && words.len() == 2 => &[
                "entry",
                "proof",
                "head-size",
                "head-root",
                "checkpoint",
                "json",
            ],
            "ledger" if sub == Some("verify-consistency") && words.len() == 2 => &[
                "proof",
                "from-size",
                "from-root",
                "from-checkpoint",
                "to-size",
                "to-root",
                "to-checkpoint",
                "json",
            ],
            "ledger" if sub == Some("splice-consistency") && words.len() == 2 => &[
                "first",
                "second",
                "from-size",
                "from-root",
                "from-checkpoint",
                "to-size",
                "to-root",
                "to-checkpoint",
                "json",
            ],
            "ledger" if sub == Some("verify-chain") && words.len() == 2 => &[
                "proof",
                "from-size",
                "from-root",
                "from-checkpoint",
                "to-size",
                "to-root",
                "to-checkpoint",
                "json",
            ],
            "ledger" if sub == Some("export-bundle") && words.len() == 3 => &[
                "index",
                "run-id",
                "from-size",
                "from-root",
                "from-checkpoint",
                "json",
            ],
            "ledger" if sub == Some("verify-bundle") && words.len() == 2 => &[
                "bundle",
                "head-size",
                "head-root",
                "checkpoint",
                "from-size",
                "from-root",
                "from-checkpoint",
                "policy",
                "candidate-tree",
                "base-head",
                "json",
            ],
            "ledger" if sub == Some("gate") && words.len() == 3 => &[
                "policy",
                "previous-size",
                "previous-root",
                "checkpoint",
                "candidate-tree",
                "base-head",
                "export-bundle",
                "json",
            ],
            "ledger" if sub == Some("gate-quorum") && words.len() == 3 => &[
                "policy",
                "previous-size",
                "previous-root",
                "checkpoint",
                "candidate-tree",
                "base-head",
                "export-bundle",
                "json",
            ],
            "ledger" if sub == Some("verify-quorum") && words.len() == 2 => &[
                "bundle",
                "head-size",
                "head-root",
                "checkpoint",
                "from-size",
                "from-root",
                "from-checkpoint",
                "policy",
                "candidate-tree",
                "base-head",
                "json",
            ],
            "ledger" if sub == Some("gossip") && words.len() == 2 => {
                &["checkpoint", "proof", "require-complete", "json"]
            }
            _ => return Err(format!("invalid command or operand count\n{USAGE}")),
        };
        let repeatable_proof =
            words[0] == "ledger" && matches!(sub, Some("verify-chain" | "gossip"));
        let repeatable_checkpoint = words[0] == "ledger" && sub == Some("gossip");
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
            if !matches!(
                key,
                "pathspec" | "allow-script-prefix" | "source-root" | "module" | "exclude"
            ) && !(repeatable_proof && key == "proof")
                && !(repeatable_checkpoint && key == "checkpoint")
            {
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
        "ledger" => {
            ledger_cmd(&args, operands)?;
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
    let source_roots: Vec<PathBuf> = args
        .flags
        .get("source-root")
        .into_iter()
        .flatten()
        .map(PathBuf::from)
        .collect();
    let modules: Vec<String> = args
        .flags
        .get("module")
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    let exclude: Vec<String> = args
        .flags
        .get("exclude")
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    let workspace_flag = args.one("workspace")?.map(PathBuf::from);
    let policy_path = args.one("policy")?.map(PathBuf::from);
    let toolchain_dir = args.one("toolchain")?.map(PathBuf::from);

    let report = if !source_roots.is_empty() {
        if workspace_flag.is_some() || toolchain_dir.is_some() {
            return Err("--source-root cannot be combined with --workspace or --toolchain".into());
        }
        if !modules.is_empty() && !exclude.is_empty() {
            return Err("--module cannot be combined with --exclude".into());
        }
        let Some(policy) = policy_path else {
            return Err("--source-root requires --policy FILE".into());
        };
        check_roots_boundary(&source_roots, &modules, &exclude, &policy)?
    } else {
        if !modules.is_empty() || !exclude.is_empty() {
            return Err("--module and --exclude require --source-root".into());
        }
        let workspace_dir = workspace_flag.unwrap_or_else(|| PathBuf::from("proofs"));
        check_boundary(
            &workspace_dir,
            policy_path.as_deref(),
            toolchain_dir.as_deref(),
        )?
    };
    let elapsed_ms = started.elapsed().as_millis();

    if args.has_switch("--json") {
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
    } else {
        if report.trust_checked > 0 {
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
            "verify requires a subcommand (list, plan, run or helen)\n{USAGE}"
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
    let ledger_arg = args.one("ledger")?.map(Path::new);
    let (manifest, job) = match (args.one("receipt")?, args.one("run-id")?) {
        (None, None) => {
            if ledger_arg.is_some() {
                return Err("--ledger requires --receipt and --run-id".into());
            }
            (
                VerifyManifest::load(&manifest_path).map_err(|e| e.to_string())?,
                None,
            )
        }
        (Some(path), Some(id)) => {
            let (manifest, job) =
                receipt::Job::prepare(&repo_root, &manifest_path, Path::new(path), id, ledger_arg)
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
                            "lean_modules": suite.lean_modules,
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
                    let lean_label = match (&suite.lean, &suite.lean_modules) {
                        (Some(l), Some(m)) => format!("{},modules({})", l.dir, m.roots.join(",")),
                        (Some(l), None) => l.dir.clone(),
                        (None, Some(m)) => format!("modules({})", m.roots.join(",")),
                        (None, None) => "-".to_owned(),
                    };
                    let cap_label = if suite.captures_all {
                        "all".to_owned()
                    } else {
                        format!("{} capture(s)", suite.captures.len())
                    };
                    println!("{name}\t{cap_label}\tlean={lean_label}");
                }
            }
            Ok(())
        }
        "plan" => {
            let selected: Vec<String> = if args.has_switch("--all") {
                if !rest.is_empty() {
                    return Err(
                        "verify plan: cannot combine --all with explicit suite names".into(),
                    );
                }
                manifest.suites.keys().cloned().collect()
            } else if !rest.is_empty() {
                rest.to_vec()
            } else if manifest.suites.contains_key("default") {
                vec!["default".to_owned()]
            } else {
                return Err("verify plan requires suite name(s) or --all".into());
            };
            let suites: Vec<_> = selected
                .iter()
                .map(|name| manifest.suite(name))
                .collect::<Result<_, _>>()
                .map_err(|e| e.to_string())?;
            let needs_captures = suites.iter().any(|suite| suite.captures_all);
            let captures = if needs_captures {
                let cap_path = repo_root.join(&manifest.capture_manifest);
                Some(
                    CaptureManifest::load(&cap_path)
                        .map_err(|e| format!("cannot load {}: {e}", cap_path.display()))?,
                )
            } else {
                None
            };
            let mut plans = Vec::with_capacity(suites.len());
            for suite in suites {
                let steps = suite.planned_steps(captures.as_ref());
                let SuiteLeanPlan {
                    lean_boundary,
                    lean_modules,
                } = plan_suite_lean(suite, &repo_root).map_err(|e| e.to_string())?;
                plans.push((suite.name.as_str(), steps, lean_boundary, lean_modules));
            }
            if args.has_switch("--json") {
                let suites: Vec<_> = plans
                    .into_iter()
                    .map(|(name, steps, lean_boundary, lean_modules)| {
                        let mut obj = serde_json::Map::new();
                        obj.insert("name".to_owned(), json!(name));
                        obj.insert("steps".to_owned(), json!(steps));
                        if let Some(boundary) = lean_boundary {
                            obj.insert("lean_boundary".to_owned(), json!(boundary));
                        }
                        obj.insert("lean_modules".to_owned(), json!(lean_modules));
                        serde_json::Value::Object(obj)
                    })
                    .collect();
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({ "suites": suites }))
                        .map_err(|e| e.to_string())?
                );
            } else {
                for (name, steps, lean_boundary, lean_modules) in plans {
                    println!("suite {name}: {}", steps.join(", "));
                    if let Some(plan) = lean_boundary {
                        let audit = &plan.boundary_audit;
                        let digest = &audit.policy_sha256[..12.min(audit.policy_sha256.len())];
                        let trust_suffix = if audit.trust_forbid.is_empty() {
                            String::new()
                        } else {
                            format!(
                                ", trust={} ({} rule(s))",
                                audit.trust_checked,
                                audit.trust_forbid.len()
                            )
                        };
                        if let Some(ws) = &plan.workspace {
                            println!(
                                "  lean_boundary: workspace={}, policy={} (sha256={digest}..){trust_suffix}",
                                mercies::lean::quote::quote(ws, 256),
                                mercies::lean::quote::quote(&audit.policy, 256),
                            );
                        } else {
                            println!(
                                "  lean_boundary: {} module(s), {} excluded, policy={} (sha256={digest}..){trust_suffix}",
                                plan.modules.len(),
                                plan.excluded.len(),
                                mercies::lean::quote::quote(&audit.policy, 256),
                            );
                        }
                    }
                    if let Some(plan) = lean_modules {
                        let ext = if plan.external_roots.is_empty() {
                            "none".to_owned()
                        } else {
                            plan.external_roots.join(",")
                        };
                        let boundary = match &plan.boundary_audit {
                            Some(audit) => {
                                let digest =
                                    &audit.policy_sha256[..12.min(audit.policy_sha256.len())];
                                let trust = if audit.trust_forbid.is_empty() {
                                    String::new()
                                } else {
                                    format!(
                                        ", trust={} ({} rule(s))",
                                        audit.trust_checked,
                                        audit.trust_forbid.len()
                                    )
                                };
                                format!(
                                    ", boundary={} (sha256={digest}..){trust}",
                                    mercies::lean::quote::quote(&audit.policy, 256)
                                )
                            }
                            None => plan
                                .boundary_policy
                                .as_deref()
                                .map_or_else(String::new, |p| {
                                    format!(", boundary={}", mercies::lean::quote::quote(p, 256))
                                }),
                        };
                        println!(
                            "  lean_modules: {} module(s), {} excluded, external=[{ext}], {} theorem(s){boundary}",
                            plan.modules.len(),
                            plan.excluded.len(),
                            plan.theorems.len(),
                        );
                        for module in &plan.modules {
                            println!("    {}\t({}/{})", module.name, module.root, module.path);
                        }
                    }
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
            let explicit_cache = args.one("lean-cache")?.map(PathBuf::from);
            if job.is_some() && explicit_cache.is_some() {
                return Err(
                    "--lean-cache cannot be used with --receipt: receipts require a fresh uncached Lean build"
                        .into(),
                );
            }
            let lean_cache = if job.is_some() {
                None
            } else {
                explicit_cache.or_else(|| {
                    std::env::var_os("MERCI_LEAN_CACHE")
                        .filter(|v| !v.is_empty())
                        .map(PathBuf::from)
                })
            };
            let options = VerifyOptions {
                skip_cache_get: args.has_switch("--skip-cache-get"),
                skip_lean: args.has_switch("--skip-lean"),
                keep_scratch: args.has_switch("--keep-scratch"),
                aeneas_root: args.one("aeneas-root")?.map(PathBuf::from),
                lean_host: args.one("lean-host")?.map(PathBuf::from),
                lean_cache,
            };
            let (outcomes, ledger_commit) = match job {
                Some(job) => job
                    .run(&manifest, &selected, &options)
                    .map_err(|e| e.to_string())?,
                None => (
                    run_suites(&manifest, &selected, &repo_root, &options)
                        .map_err(|e| e.to_string())?,
                    None,
                ),
            };
            if args.has_switch("--json") {
                let doc = match &ledger_commit {
                    Some(committed) => json!({ "suites": outcomes, "ledger": committed }),
                    None => json!({ "suites": outcomes }),
                };
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                for outcome in outcomes {
                    let lean_status = if let Some(lm) = &outcome.lean_modules {
                        let bundle = &lm.bundle_sha256[..12.min(lm.bundle_sha256.len())];
                        let thm = if lm.theorems.is_empty() {
                            String::new()
                        } else {
                            format!(", {} theorem(s)", lm.theorems.len())
                        };
                        let cache_note = lm.cache.as_ref().map_or_else(String::new, |c| {
                            if c.bypassed > 0 {
                                format!(
                                    ", cache={} hit/{} miss/{} bypassed",
                                    c.hits, c.misses, c.bypassed
                                )
                            } else {
                                format!(", cache={} hit/{} miss", c.hits, c.misses)
                            }
                        });
                        format!(
                            "built ({} module(s), bundle={bundle}..{thm}{cache_note})",
                            lm.modules.len()
                        )
                    } else if outcome.lean_built {
                        "built".to_owned()
                    } else if let Some(boundary) = &outcome.lean_boundary {
                        let digest =
                            &boundary.policy_sha256[..12.min(boundary.policy_sha256.len())];
                        if boundary.trust_forbid.is_empty() {
                            format!("boundary ({digest}..)")
                        } else {
                            format!("boundary ({digest}.., trust={})", boundary.trust_checked)
                        }
                    } else {
                        match manifest.suites.get(&outcome.suite) {
                            Some(s) if s.lean.is_some() || s.lean_modules.is_some() => {
                                "skipped".to_owned()
                            }
                            Some(s) if s.lean_boundary.is_some() && options.skip_lean => {
                                "boundary=skipped".to_owned()
                            }
                            Some(s) if s.lean_boundary.is_some() => "boundary".to_owned(),
                            _ => "none".to_owned(),
                        }
                    };
                    println!(
                        "verify {}\tok ({} capture(s), lean={lean_status})",
                        outcome.suite, outcome.captures_checked,
                    );
                }
                if let Some(committed) = ledger_commit {
                    println!(
                        "ledger append: index={} run_id={} size={} root={}",
                        committed.index, committed.run_id, committed.head.size, committed.head.root
                    );
                }
            }
            Ok(())
        }
        other => Err(format!(
            "unknown verify subcommand `{other}` (expected list, plan, run or helen)"
        )),
    }
}

fn parse_tree_size(flag: &str, raw: &str) -> Result<u64, String> {
    raw.parse::<titania::tree::TreeSize>()
        .map(titania::tree::TreeSize::get)
        .map_err(|e| format!("invalid --{flag} `{raw}`: {e}"))
}

fn parse_optional_head(
    args: &Args,
    size_flag: &str,
    root_flag: &str,
) -> Result<Option<LedgerHead>, String> {
    match (args.one(size_flag)?, args.one(root_flag)?) {
        (Some(size_raw), Some(root)) => {
            let head = LedgerHead {
                size: parse_tree_size(size_flag, size_raw)?,
                root: root.to_owned(),
            };
            head.to_tree_head().map_err(|e| e.to_string())?;
            Ok(Some(head))
        }
        (None, None) => Ok(None),
        _ => Err(format!(
            "--{size_flag} and --{root_flag} must be supplied together"
        )),
    }
}

fn parse_optional_head_or_checkpoint(
    args: &Args,
    size_flag: &str,
    root_flag: &str,
    checkpoint_flag: &str,
) -> Result<Option<LedgerHead>, String> {
    if let Some(cp_path) = args.one(checkpoint_flag)? {
        if args.one(size_flag)?.is_some() || args.one(root_flag)?.is_some() {
            return Err(format!(
                "--{checkpoint_flag} cannot be combined with --{size_flag} or --{root_flag}"
            ));
        }
        return read_checkpoint_file(Path::new(cp_path))
            .map(Some)
            .map_err(|e| e.to_string());
    }
    parse_optional_head(args, size_flag, root_flag)
}

fn ledger_cmd(args: &Args, operands: &[String]) -> Result<(), String> {
    let Some((sub, rest)) = operands.split_first() else {
        return Err(format!(
            "ledger requires a subcommand (init, append, verify, checkpoint, log, show, sync, diff, prove, consistency, verify-proof, verify-consistency, splice-consistency, verify-chain, export-bundle, verify-bundle, gate, gate-quorum, verify-quorum, gossip)\n{USAGE}"
        ));
    };
    let as_json = args.has_switch("--json");
    match sub.as_str() {
        "init" => {
            let head = init_ledger(Path::new(&rest[0])).map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&head).map_err(|e| e.to_string())?
                );
            } else {
                println!("ledger init: size={} root={}", head.size, head.root);
            }
            Ok(())
        }
        "append" => {
            let outcome = append_receipt_file(Path::new(&rest[0]), Path::new(&rest[1]))
                .map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&outcome).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "ledger append: index={} run_id={} size={} root={}",
                    outcome.index, outcome.run_id, outcome.head.size, outcome.head.root
                );
            }
            Ok(())
        }
        "verify" => {
            let previous = parse_optional_head_or_checkpoint(
                args,
                "previous-size",
                "previous-root",
                "checkpoint",
            )?;
            let report =
                verify_ledger(Path::new(&rest[0]), previous.as_ref()).map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            } else {
                let consistent = if report.consistency_verified {
                    ", consistent"
                } else {
                    ""
                };
                println!(
                    "ledger verify: ok ({} entries, size={}, root={}{consistent})",
                    report.entries, report.head.size, report.head.root
                );
            }
            Ok(())
        }
        "checkpoint" => {
            let out_path = args
                .one("out")?
                .ok_or("ledger checkpoint requires --out FILE")?;
            let report = write_checkpoint(Path::new(&rest[0]), Path::new(out_path))
                .map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            } else {
                let mode = if report.ratcheted {
                    "ratcheted"
                } else if report.previous.is_some() {
                    "unchanged"
                } else {
                    "created"
                };
                println!(
                    "ledger checkpoint: {mode} (size={}, root={})",
                    report.head.size, report.head.root
                );
            }
            Ok(())
        }
        "log" => {
            let disposition = match args.one("result")? {
                Some(raw) => Some(
                    raw.parse::<ReceiptDisposition>()
                        .map_err(|e| e.to_string())?,
                ),
                None => None,
            };
            let limit = match args.one("limit")? {
                Some(raw) => {
                    let n = parse_tree_size("limit", raw)?;
                    let capped = usize::try_from(n)
                        .map_err(|_| format!("--limit `{raw}` exceeds platform range"))?;
                    Some(capped)
                }
                None => None,
            };
            let report =
                list_entries(Path::new(&rest[0]), disposition, limit).map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "ledger log: {} shown of {} entries (size={}, root={})",
                    report.entries.len(),
                    report.total_entries,
                    report.head.size,
                    report.head.root
                );
                for entry in &report.entries {
                    let short_run = &entry.run_id[..12.min(entry.run_id.len())];
                    let short_tree = &entry.candidate_tree[..12.min(entry.candidate_tree.len())];
                    println!(
                        "  #{}\t{}\trun={short_run}..\ttree={short_tree}..\tsteps={}",
                        entry.index, entry.result, entry.step_count
                    );
                }
            }
            Ok(())
        }
        "show" => {
            let as_raw = args.has_switch("--raw");
            if as_raw && as_json {
                return Err("ledger show cannot combine --raw and --json".into());
            }
            let selector = match (args.one("index")?, args.one("run-id")?) {
                (Some(index_raw), None) => {
                    EntrySelector::Index(parse_tree_size("index", index_raw)?)
                }
                (None, Some(run_id)) => EntrySelector::RunId(run_id.to_owned()),
                (Some(_), Some(_)) => {
                    return Err("ledger show cannot combine --index and --run-id".into());
                }
                (None, None) => {
                    return Err("ledger show requires --index N or --run-id HEX64".into());
                }
            };
            let entry = get_entry(Path::new(&rest[0]), &selector).map_err(|e| e.to_string())?;
            if as_raw {
                use std::io::Write as _;
                let mut stdout = std::io::stdout().lock();
                stdout
                    .write_all(entry.canonical_json.as_bytes())
                    .map_err(|e| format!("cannot write canonical entry to stdout: {e}"))?;
                stdout
                    .flush()
                    .map_err(|e| format!("cannot flush stdout: {e}"))?;
            } else if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&entry).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "ledger show: index={} run_id={} result={} steps={} base_head={} candidate_tree={} leaf_hash={}",
                    entry.summary.index,
                    entry.summary.run_id,
                    entry.summary.result,
                    entry.summary.step_count,
                    entry.summary.base_head,
                    entry.summary.candidate_tree,
                    entry.summary.leaf_hash
                );
            }
            Ok(())
        }
        "sync" => {
            let report =
                sync_ledger(Path::new(&rest[0]), Path::new(&rest[1])).map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            } else if report.entries_copied == 0 {
                println!(
                    "ledger sync: up to date (size={}, root={})",
                    report.head.size, report.head.root
                );
            } else {
                println!(
                    "ledger sync: copied {} entries (size {} -> {}, root={})",
                    report.entries_copied,
                    report.previous_head.size,
                    report.head.size,
                    report.head.root
                );
            }
            Ok(())
        }
        "diff" => {
            let report = diff_ledgers(Path::new(&rest[0]), Path::new(&rest[1]))
                .map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            } else {
                match report.relation {
                    LedgerRelation::Equal => println!(
                        "ledger diff: equal (size={}, root={})",
                        report.base_head.size, report.base_head.root
                    ),
                    LedgerRelation::TargetExtendsBase => println!(
                        "ledger diff: target_extends_base (+{} entries, base={}, target={})",
                        report.ahead_entries.len(),
                        report.base_head.size,
                        report.target_head.size
                    ),
                    LedgerRelation::BaseExtendsTarget => println!(
                        "ledger diff: base_extends_target (-{} entries, base={}, target={})",
                        report.behind_entries.len(),
                        report.base_head.size,
                        report.target_head.size
                    ),
                    LedgerRelation::Diverged => println!(
                        "ledger diff: diverged at index {} (common_prefix={}, base={}, target={})",
                        report.first_divergent_index.unwrap_or(0),
                        report.common_prefix_entries,
                        report.base_head.size,
                        report.target_head.size
                    ),
                }
            }
            Ok(())
        }
        "prove" => {
            let index_raw = args
                .one("index")?
                .ok_or("ledger prove requires --index N")?;
            let index = parse_tree_size("index", index_raw)?;
            let bundle = prove_inclusion(Path::new(&rest[0]), index).map_err(|e| e.to_string())?;
            let encoded = if as_json {
                serde_json::to_string_pretty(&bundle)
            } else {
                serde_json::to_string(&bundle)
            }
            .map_err(|e| e.to_string())?;
            println!("{encoded}");
            Ok(())
        }
        "consistency" => {
            let from_raw = args
                .one("from-size")?
                .ok_or("ledger consistency requires --from-size N")?;
            let from_size = parse_tree_size("from-size", from_raw)?;
            let bundle =
                prove_consistency(Path::new(&rest[0]), from_size).map_err(|e| e.to_string())?;
            let encoded = if as_json {
                serde_json::to_string_pretty(&bundle)
            } else {
                serde_json::to_string(&bundle)
            }
            .map_err(|e| e.to_string())?;
            println!("{encoded}");
            Ok(())
        }
        "verify-proof" => {
            let entry_path = args
                .one("entry")?
                .ok_or("ledger verify-proof requires --entry FILE")?;
            let proof_path = args
                .one("proof")?
                .ok_or("ledger verify-proof requires --proof FILE")?;
            let expected_head =
                parse_optional_head_or_checkpoint(args, "head-size", "head-root", "checkpoint")?;
            let entry_bytes = read_regular_input(Path::new(entry_path), MAX_RECEIPT_BYTES as u64)
                .map_err(|e| e.to_string())?;
            let proof_bytes = read_regular_input(Path::new(proof_path), MAX_PROOF_BUNDLE_BYTES)
                .map_err(|e| e.to_string())?;
            let bundle = parse_inclusion_bundle(&proof_bytes).map_err(|e| e.to_string())?;
            let verified = verify_inclusion_bundle(&entry_bytes, &bundle, expected_head.as_ref())
                .map_err(|e| e.to_string())?;
            let pinned_head = expected_head.is_some();
            if as_json {
                let doc = json!({
                    "index": verified.index,
                    "run_id": verified.run_id,
                    "leaf_hash": verified.leaf_hash,
                    "head": verified.head,
                    "checkpoint_pinned": pinned_head,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let trust = if pinned_head {
                    "pinned head"
                } else {
                    "unpinned bundle head, internal proof consistency only"
                };
                println!(
                    "ledger verify-proof: ok ({trust}; index={}, run_id={}, size={}, root={})",
                    verified.index, verified.run_id, verified.head.size, verified.head.root
                );
            }
            Ok(())
        }
        "verify-consistency" => {
            let proof_path = args
                .one("proof")?
                .ok_or("ledger verify-consistency requires --proof FILE")?;
            let expected_from = parse_optional_head_or_checkpoint(
                args,
                "from-size",
                "from-root",
                "from-checkpoint",
            )?;
            let expected_to =
                parse_optional_head_or_checkpoint(args, "to-size", "to-root", "to-checkpoint")?;
            let proof_bytes = read_regular_input(Path::new(proof_path), MAX_PROOF_BUNDLE_BYTES)
                .map_err(|e| e.to_string())?;
            let bundle = parse_consistency_bundle(&proof_bytes).map_err(|e| e.to_string())?;
            verify_consistency_bundle(&bundle, expected_from.as_ref(), expected_to.as_ref())
                .map_err(|e| e.to_string())?;
            let pinned_from = expected_from.is_some();
            let pinned_to = expected_to.is_some();
            if as_json {
                let doc = json!({
                    "ok": true,
                    "from": bundle.from,
                    "to": bundle.to,
                    "proof_nodes": bundle.proof.len(),
                    "from_checkpoint_pinned": pinned_from,
                    "to_checkpoint_pinned": pinned_to,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let trust = match (pinned_from, pinned_to) {
                    (true, true) => "pinned from/to heads",
                    (true, false) => "pinned from head only",
                    (false, true) => "pinned to head only",
                    (false, false) => "unpinned bundle heads, internal proof consistency only",
                };
                println!(
                    "ledger verify-consistency: ok ({trust}; from size={} to size={}, {} proof node(s))",
                    bundle.from.size,
                    bundle.to.size,
                    bundle.proof.len()
                );
            }
            Ok(())
        }
        "splice-consistency" => {
            let first_path = args
                .one("first")?
                .ok_or("ledger splice-consistency requires --first FILE")?;
            let second_path = args
                .one("second")?
                .ok_or("ledger splice-consistency requires --second FILE")?;
            let expected_from = parse_optional_head_or_checkpoint(
                args,
                "from-size",
                "from-root",
                "from-checkpoint",
            )?;
            let expected_to =
                parse_optional_head_or_checkpoint(args, "to-size", "to-root", "to-checkpoint")?;
            let first_bytes = read_regular_input(Path::new(first_path), MAX_PROOF_BUNDLE_BYTES)
                .map_err(|e| e.to_string())?;
            let second_bytes = read_regular_input(Path::new(second_path), MAX_PROOF_BUNDLE_BYTES)
                .map_err(|e| e.to_string())?;
            let first = parse_consistency_bundle(&first_bytes).map_err(|e| e.to_string())?;
            let second = parse_consistency_bundle(&second_bytes).map_err(|e| e.to_string())?;
            let spliced = splice_consistency_bundles(
                &first,
                &second,
                expected_from.as_ref(),
                expected_to.as_ref(),
            )
            .map_err(|e| e.to_string())?;
            let encoded = if as_json {
                serde_json::to_string_pretty(&spliced)
            } else {
                serde_json::to_string(&spliced)
            }
            .map_err(|e| e.to_string())?;
            println!("{encoded}");
            Ok(())
        }
        "verify-chain" => {
            let proof_paths = args
                .flags
                .get("proof")
                .map(Vec::as_slice)
                .filter(|paths| !paths.is_empty())
                .ok_or("ledger verify-chain requires at least one --proof FILE")?;
            if proof_paths.len() > MAX_CONSISTENCY_CHAIN_HOPS {
                return Err(format!(
                    "ledger verify-chain received {} --proof files, exceeding maximum of {MAX_CONSISTENCY_CHAIN_HOPS}",
                    proof_paths.len()
                ));
            }
            let expected_from = parse_optional_head_or_checkpoint(
                args,
                "from-size",
                "from-root",
                "from-checkpoint",
            )?;
            let expected_to =
                parse_optional_head_or_checkpoint(args, "to-size", "to-root", "to-checkpoint")?;
            let mut bundles = Vec::with_capacity(proof_paths.len());
            for (idx, path) in proof_paths.iter().enumerate() {
                let bytes = read_regular_input(Path::new(path), MAX_PROOF_BUNDLE_BYTES)
                    .map_err(|e| format!("hop {idx}: {e}"))?;
                let bundle =
                    parse_consistency_bundle(&bytes).map_err(|e| format!("hop {idx}: {e}"))?;
                bundles.push(bundle);
            }
            let report =
                verify_consistency_chain(&bundles, expected_from.as_ref(), expected_to.as_ref())
                    .map_err(|e| e.to_string())?;
            let pinned_from = expected_from.is_some();
            let pinned_to = expected_to.is_some();
            if as_json {
                let mut doc = json!({
                    "ok": true,
                    "from": report.from,
                    "to": report.to,
                    "hops": report.hops,
                    "intermediate_sizes": report.intermediate_sizes,
                    "from_checkpoint_pinned": pinned_from,
                    "to_checkpoint_pinned": pinned_to,
                });
                if let Some(spliced) = report.spliced {
                    doc["spliced"] = serde_json::to_value(spliced).map_err(|e| e.to_string())?;
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let trust = match (pinned_from, pinned_to) {
                    (true, true) => "pinned from/to heads",
                    (true, false) => "pinned from head only",
                    (false, true) => "pinned to head only",
                    (false, false) => "unpinned bundle heads, internal chain consistency only",
                };
                let splice_note = match &report.spliced {
                    Some(b) => format!("spliced {} proof node(s)", b.proof.len()),
                    None => "transitive multi-hop only".to_owned(),
                };
                println!(
                    "ledger verify-chain: ok ({trust}; {} hop(s), from size={} to size={}, {splice_note})",
                    report.hops, report.from.size, report.to.size
                );
            }
            Ok(())
        }
        "export-bundle" => {
            let selector = match (args.one("index")?, args.one("run-id")?) {
                (Some(index_raw), None) => {
                    EntrySelector::Index(parse_tree_size("index", index_raw)?)
                }
                (None, Some(run_id)) => EntrySelector::RunId(run_id.to_owned()),
                (Some(_), Some(_)) => {
                    return Err("ledger export-bundle cannot combine --index and --run-id".into());
                }
                (None, None) => {
                    return Err("ledger export-bundle requires --index N or --run-id HEX64".into());
                }
            };
            let from_ref = match (
                args.one("from-checkpoint")?,
                args.one("from-size")?,
                args.one("from-root")?,
            ) {
                (Some(cp_path), None, None) => {
                    let head =
                        read_checkpoint_file(Path::new(cp_path)).map_err(|e| e.to_string())?;
                    Some(AuditCheckpointRef::FromCheckpoint(head))
                }
                (Some(_), _, _) => {
                    return Err(
                        "cannot combine --from-checkpoint with --from-size or --from-root".into(),
                    );
                }
                (None, Some(size_raw), Some(root)) => {
                    Some(AuditCheckpointRef::FromCheckpoint(LedgerHead {
                        size: parse_tree_size("from-size", size_raw)?,
                        root: root.to_owned(),
                    }))
                }
                (None, Some(size_raw), None) => Some(AuditCheckpointRef::FromSize(
                    parse_tree_size("from-size", size_raw)?,
                )),
                (None, None, Some(_)) => {
                    return Err("--from-root requires --from-size".into());
                }
                (None, None, None) => None,
            };
            let bundle = export_audit_bundle(Path::new(&rest[0]), &selector, from_ref.as_ref())
                .map_err(|e| e.to_string())?;
            let encoded = if as_json {
                let pretty = serde_json::to_string_pretty(&bundle).map_err(|e| e.to_string())?;
                if (pretty.len() as u64).saturating_add(1) <= MAX_AUDIT_BUNDLE_BYTES {
                    pretty
                } else {
                    serde_json::to_string(&bundle).map_err(|e| e.to_string())?
                }
            } else {
                serde_json::to_string(&bundle).map_err(|e| e.to_string())?
            };
            println!("{encoded}");
            Ok(())
        }
        "verify-bundle" => {
            let bundle_path = args
                .one("bundle")?
                .ok_or("ledger verify-bundle requires --bundle FILE")?;
            let expected_head =
                parse_optional_head_or_checkpoint(args, "head-size", "head-root", "checkpoint")?;
            let expected_earlier = parse_optional_head_or_checkpoint(
                args,
                "from-size",
                "from-root",
                "from-checkpoint",
            )?;
            let candidate_tree = args.one("candidate-tree")?;
            let base_head = args.one("base-head")?;
            let policy = match args.one("policy")? {
                Some(policy_path) => {
                    let loaded = read_audit_policy_file(Path::new(policy_path))
                        .map_err(|e| e.to_string())?;
                    Some(
                        loaded
                            .with_pin_overrides(candidate_tree, base_head)
                            .map_err(|e| e.to_string())?,
                    )
                }
                None => {
                    if candidate_tree.is_some() || base_head.is_some() {
                        return Err(
                            "--candidate-tree and --base-head on verify-bundle require --policy FILE"
                                .into(),
                        );
                    }
                    None
                }
            };
            let bundle_bytes = read_regular_input(Path::new(bundle_path), MAX_AUDIT_BUNDLE_BYTES)
                .map_err(|e| e.to_string())?;
            let bundle = parse_audit_bundle(&bundle_bytes).map_err(|e| e.to_string())?;
            let (verified, policy_admitted) = if let Some(pol) = &policy {
                let eval = evaluate_audit_bundle_policy(
                    &bundle,
                    expected_head.as_ref(),
                    expected_earlier.as_ref(),
                    pol,
                )
                .map_err(|e| e.to_string())?;
                if !eval.admitted {
                    let total = eval.violations.len();
                    let msgs: Vec<String> = eval
                        .violations
                        .iter()
                        .take(5)
                        .map(ToString::to_string)
                        .collect();
                    let extra = total.saturating_sub(5);
                    let suffix = if extra > 0 {
                        format!(" (+{extra} more)")
                    } else {
                        String::new()
                    };
                    return Err(format!(
                        "ledger verify-bundle: policy rejected ({total} violation(s): {}{suffix})",
                        msgs.join("; ")
                    ));
                }
                (eval.verified, Some(true))
            } else {
                let ver =
                    verify_audit_bundle(&bundle, expected_head.as_ref(), expected_earlier.as_ref())
                        .map_err(|e| e.to_string())?;
                (ver, None)
            };
            let pinned_head = expected_head.is_some();
            let pinned_from = expected_earlier.is_some();
            if as_json {
                let mut doc = json!({
                    "ok": true,
                    "index": verified.index,
                    "run_id": verified.run_id,
                    "result": verified.result,
                    "leaf_hash": verified.leaf_hash,
                    "head": verified.head,
                    "consistency_verified": verified.consistency_verified,
                    "head_checkpoint_pinned": pinned_head,
                    "from_checkpoint_pinned": pinned_from,
                });
                if let Some(earlier) = verified.earlier_head {
                    doc["earlier_head"] =
                        serde_json::to_value(earlier).map_err(|e| e.to_string())?;
                }
                if let Some(admitted) = policy_admitted {
                    doc["policy_admitted"] = json!(admitted);
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let trust = match (pinned_head, pinned_from) {
                    (true, true) => "pinned head and earlier checkpoint",
                    (true, false) => "pinned head only",
                    (false, true) => "pinned earlier checkpoint only",
                    (false, false) => "unpinned bundle heads, internal proof consistency only",
                };
                let con_note = if verified.consistency_verified {
                    ", consistent"
                } else {
                    ""
                };
                let pol_note = if policy_admitted == Some(true) {
                    ", policy admitted"
                } else {
                    ""
                };
                println!(
                    "ledger verify-bundle: ok ({trust}; index={}, run_id={}, result={}, size={}, root={}{con_note}{pol_note})",
                    verified.index,
                    verified.run_id,
                    verified.result,
                    verified.head.size,
                    verified.head.root
                );
            }
            Ok(())
        }
        "gate" => {
            let policy_path = args
                .one("policy")?
                .ok_or("ledger gate requires --policy FILE")?;
            let expected_earlier = parse_optional_head_or_checkpoint(
                args,
                "previous-size",
                "previous-root",
                "checkpoint",
            )?;
            let loaded_policy =
                read_audit_policy_file(Path::new(policy_path)).map_err(|e| e.to_string())?;
            let policy = loaded_policy
                .with_pin_overrides(args.one("candidate-tree")?, args.one("base-head")?)
                .map_err(|e| e.to_string())?;
            let ledger_dir = Path::new(&rest[0]);
            let export_path = args.one("export-bundle")?;
            let outcome = evaluate_and_export_ledger_policy(
                ledger_dir,
                expected_earlier.as_ref(),
                &policy,
                export_path.map(Path::new),
            )
            .map_err(|e| e.to_string())?;
            let exported_bundle = export_path.map(str::to_owned);
            if as_json {
                let mut doc = json!({
                    "ok": true,
                    "admitted": outcome.evaluation.admitted,
                    "head": outcome.head,
                    "consistency_verified": outcome.consistency_verified,
                    "matched_entries": outcome.matched_entries,
                    "selected": {
                        "index": outcome.evaluation.verified.index,
                        "run_id": outcome.evaluation.verified.run_id,
                        "result": outcome.evaluation.verified.result,
                        "leaf_hash": outcome.evaluation.verified.leaf_hash,
                    },
                });
                if let Some(earlier) = outcome.earlier_head {
                    doc["earlier_head"] =
                        serde_json::to_value(earlier).map_err(|e| e.to_string())?;
                }
                if let Some(path) = exported_bundle {
                    doc["exported_bundle"] = json!(path);
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let con_note = if outcome.consistency_verified {
                    ", consistent"
                } else {
                    ""
                };
                let export_note = exported_bundle
                    .as_deref()
                    .map(|p| format!(", exported={p}"))
                    .unwrap_or_default();
                println!(
                    "ledger gate: admitted (index={}, run_id={}, matched={}, size={}, root={}{con_note}{export_note})",
                    outcome.evaluation.verified.index,
                    outcome.evaluation.verified.run_id,
                    outcome.matched_entries,
                    outcome.head.size,
                    outcome.head.root
                );
            }
            Ok(())
        }
        "gate-quorum" => {
            let policy_path = args
                .one("policy")?
                .ok_or("ledger gate-quorum requires --policy FILE")?;
            let expected_earlier = parse_optional_head_or_checkpoint(
                args,
                "previous-size",
                "previous-root",
                "checkpoint",
            )?;
            let loaded_policy =
                read_quorum_policy_file(Path::new(policy_path)).map_err(|e| e.to_string())?;
            let policy = loaded_policy
                .with_pin_overrides(args.one("candidate-tree")?, args.one("base-head")?)
                .map_err(|e| e.to_string())?;
            let ledger_dir = Path::new(&rest[0]);
            let export_path = args.one("export-bundle")?;
            let outcome = evaluate_and_export_ledger_quorum(
                ledger_dir,
                expected_earlier.as_ref(),
                &policy,
                export_path.map(Path::new),
            )
            .map_err(|e| e.to_string())?;
            let exported_bundle = export_path.map(str::to_owned);
            if as_json {
                let mut doc = json!({
                    "ok": true,
                    "admitted": outcome.evaluation.admitted,
                    "candidate_tree": outcome.candidate_tree,
                    "head": outcome.head,
                    "consistency_verified": outcome.consistency_verified,
                    "witnesses": outcome.evaluation.verified.witnesses,
                });
                if let Some(earlier) = outcome.earlier_head {
                    doc["earlier_head"] =
                        serde_json::to_value(earlier).map_err(|e| e.to_string())?;
                }
                if let Some(path) = exported_bundle {
                    doc["exported_bundle"] = json!(path);
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let con_note = if outcome.consistency_verified {
                    ", consistent"
                } else {
                    ""
                };
                let export_note = exported_bundle
                    .as_deref()
                    .map(|p| format!(", exported={p}"))
                    .unwrap_or_default();
                println!(
                    "ledger gate-quorum: admitted (candidate_tree={}, witnesses={}, size={}, root={}{con_note}{export_note})",
                    outcome.candidate_tree,
                    outcome.evaluation.verified.witnesses.len(),
                    outcome.head.size,
                    outcome.head.root
                );
            }
            Ok(())
        }
        "verify-quorum" => {
            let bundle_path = args
                .one("bundle")?
                .ok_or("ledger verify-quorum requires --bundle FILE")?;
            let expected_head =
                parse_optional_head_or_checkpoint(args, "head-size", "head-root", "checkpoint")?;
            let expected_earlier = parse_optional_head_or_checkpoint(
                args,
                "from-size",
                "from-root",
                "from-checkpoint",
            )?;
            let candidate_tree = args.one("candidate-tree")?;
            let base_head = args.one("base-head")?;
            let policy = match args.one("policy")? {
                Some(policy_path) => {
                    let loaded = read_quorum_policy_file(Path::new(policy_path))
                        .map_err(|e| e.to_string())?;
                    Some(
                        loaded
                            .with_pin_overrides(candidate_tree, base_head)
                            .map_err(|e| e.to_string())?,
                    )
                }
                None => {
                    if candidate_tree.is_some() || base_head.is_some() {
                        return Err(
                            "--candidate-tree and --base-head on verify-quorum require --policy FILE"
                                .into(),
                        );
                    }
                    None
                }
            };
            let bundle =
                read_quorum_bundle_file(Path::new(bundle_path)).map_err(|e| e.to_string())?;
            let (verified, policy_admitted) = if let Some(pol) = &policy {
                let eval = evaluate_quorum_bundle_policy(
                    &bundle,
                    expected_head.as_ref(),
                    expected_earlier.as_ref(),
                    pol,
                )
                .map_err(|e| e.to_string())?;
                if !eval.admitted {
                    let total = eval.violations.len();
                    let msgs: Vec<String> = eval
                        .violations
                        .iter()
                        .take(5)
                        .map(ToString::to_string)
                        .collect();
                    let extra = total.saturating_sub(5);
                    let suffix = if extra > 0 {
                        format!(" (+{extra} more)")
                    } else {
                        String::new()
                    };
                    return Err(format!(
                        "ledger verify-quorum: policy rejected ({total} violation(s): {}{suffix})",
                        msgs.join("; ")
                    ));
                }
                (eval.verified, Some(true))
            } else {
                let ver = verify_quorum_bundle(
                    &bundle,
                    expected_head.as_ref(),
                    expected_earlier.as_ref(),
                )
                .map_err(|e| e.to_string())?;
                (ver, None)
            };
            let pinned_head = expected_head.is_some();
            let pinned_from = expected_earlier.is_some();
            if as_json {
                let mut doc = json!({
                    "ok": true,
                    "candidate_tree": verified.candidate_tree,
                    "head": verified.head,
                    "consistency_verified": verified.consistency_verified,
                    "head_checkpoint_pinned": pinned_head,
                    "from_checkpoint_pinned": pinned_from,
                    "witnesses": verified.witnesses,
                });
                if let Some(earlier) = verified.earlier_head {
                    doc["earlier_head"] =
                        serde_json::to_value(earlier).map_err(|e| e.to_string())?;
                }
                if let Some(admitted) = policy_admitted {
                    doc["policy_admitted"] = json!(admitted);
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?
                );
            } else {
                let trust = match (pinned_head, pinned_from) {
                    (true, true) => "pinned head and earlier checkpoint",
                    (true, false) => "pinned head only",
                    (false, true) => "pinned earlier checkpoint only",
                    (false, false) => "unpinned bundle heads, internal proof consistency only",
                };
                let con_note = if verified.consistency_verified {
                    ", consistent"
                } else {
                    ""
                };
                let pol_note = if policy_admitted == Some(true) {
                    ", policy admitted"
                } else {
                    ""
                };
                println!(
                    "ledger verify-quorum: ok ({trust}; candidate_tree={}, witnesses={}, size={}, root={}{con_note}{pol_note})",
                    verified.candidate_tree,
                    verified.witnesses.len(),
                    verified.head.size,
                    verified.head.root
                );
            }
            Ok(())
        }
        "gossip" => {
            let cp_paths = args
                .flags
                .get("checkpoint")
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            if cp_paths.is_empty() {
                return Err("ledger gossip requires at least one --checkpoint FILE".into());
            }
            if cp_paths.len() > MAX_GOSSIP_CHECKPOINTS {
                return Err(format!(
                    "ledger gossip accepts at most {MAX_GOSSIP_CHECKPOINTS} --checkpoint files, got {}",
                    cp_paths.len()
                ));
            }
            let proof_paths = args.flags.get("proof").map(Vec::as_slice).unwrap_or(&[]);
            if proof_paths.len() > MAX_GOSSIP_PROOFS {
                return Err(format!(
                    "ledger gossip accepts at most {MAX_GOSSIP_PROOFS} --proof files, got {}",
                    proof_paths.len()
                ));
            }
            let require_complete = args.has_switch("--require-complete");

            let mut observations = Vec::with_capacity(cp_paths.len());
            for cp_path in cp_paths {
                let head = read_checkpoint_file(Path::new(cp_path)).map_err(|e| e.to_string())?;
                observations.push(GossipObservation {
                    label: cp_path.clone(),
                    head,
                });
            }
            let mut proofs = Vec::with_capacity(proof_paths.len());
            for proof_path in proof_paths {
                let bytes = read_regular_input(Path::new(proof_path), MAX_PROOF_BUNDLE_BYTES)
                    .map_err(|e| e.to_string())?;
                proofs.push(parse_consistency_bundle(&bytes).map_err(|e| e.to_string())?);
            }

            let report = audit_gossip(&observations, &proofs).map_err(|e| e.to_string())?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
            }
            match report.verdict {
                GossipVerdict::Consistent => {
                    if !as_json {
                        let sizes: Vec<String> =
                            report.timeline.iter().map(|h| h.size.to_string()).collect();
                        println!(
                            "ledger gossip: consistent ({} checkpoint(s), {} proof(s), sizes=[{}])",
                            report.checkpoints_checked,
                            report.proofs_verified,
                            sizes.join(", ")
                        );
                    }
                    Ok(())
                }
                GossipVerdict::Incomplete => {
                    let gap_desc: Vec<String> = report
                        .gaps
                        .iter()
                        .take(5)
                        .map(|g| format!("{}->{}", g.from.size, g.to.size))
                        .collect();
                    let extra = report.gaps.len().saturating_sub(5);
                    let suffix = if extra > 0 {
                        format!(" (+{extra} more)")
                    } else {
                        String::new()
                    };
                    if require_complete {
                        Err(format!(
                            "ledger gossip: incomplete ({} unlinked gap(s): {}{suffix})",
                            report.gaps.len(),
                            gap_desc.join(", ")
                        ))
                    } else {
                        if !as_json {
                            println!(
                                "ledger gossip: incomplete ({} checkpoint(s), {} proof(s), {} gap(s): {}{suffix})",
                                report.checkpoints_checked,
                                report.proofs_verified,
                                report.gaps.len(),
                                gap_desc.join(", ")
                            );
                        }
                        Ok(())
                    }
                }
                GossipVerdict::Equivocation | GossipVerdict::ProofConflict => {
                    let conflict_desc: Vec<String> = report
                        .conflicts
                        .iter()
                        .take(5)
                        .map(|c| {
                            let scope = if c.between_observations {
                                "between observations"
                            } else {
                                "involving unpinned proof endpoint"
                            };
                            let witnesses: Vec<String> = c
                                .witnesses
                                .iter()
                                .take(4)
                                .map(|w| {
                                    format!(
                                        "{}={}",
                                        quote(&w.label, 64),
                                        &w.root[..12.min(w.root.len())]
                                    )
                                })
                                .collect();
                            format!(
                                "size {} ({scope}; {} distinct roots: {})",
                                c.size,
                                c.roots.len(),
                                witnesses.join(", ")
                            )
                        })
                        .collect();
                    let extra = report.conflicts.len().saturating_sub(5);
                    let suffix = if extra > 0 {
                        format!(" (+{extra} more)")
                    } else {
                        String::new()
                    };
                    let header = match report.verdict {
                        GossipVerdict::Equivocation => {
                            "EQUIVOCATION detected between observed checkpoints"
                        }
                        GossipVerdict::ProofConflict => {
                            "proof-endpoint conflict detected (unauthenticated proof disagrees with observed checkpoint or another proof)"
                        }
                        _ => unreachable!(),
                    };
                    Err(format!(
                        "ledger gossip: {header} ({} conflict(s): {}{suffix})",
                        report.conflicts.len(),
                        conflict_desc.join("; ")
                    ))
                }
            }
        }
        other => Err(format!(
            "unknown ledger subcommand `{other}` (expected init, append, verify, checkpoint, log, show, sync, diff, prove, consistency, verify-proof, verify-consistency, splice-consistency, verify-chain, export-bundle, verify-bundle, gate, gate-quorum, verify-quorum, or gossip)"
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

        let lean_roots = args(&[
            "lean",
            "--source-root",
            "lean",
            "--source-root",
            "tests/formal",
            "--exclude",
            "Aeneas",
            "--exclude",
            "Completion.Kernel",
            "--policy",
            "proofs/formal-boundary.toml",
            "--json",
        ])
        .unwrap();
        assert!(lean_roots.validate().is_ok());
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

    #[test]
    fn lean_host_flag_is_scoped_to_verify_run() {
        let ok = args(&["verify", "run", "formal", "--lean-host", "/tmp/host"]).unwrap();
        ok.validate().unwrap();
        assert_eq!(ok.one("lean-host").unwrap(), Some("/tmp/host"));

        let twice = args(&[
            "verify",
            "run",
            "formal",
            "--lean-host",
            "/a",
            "--lean-host",
            "/b",
        ])
        .unwrap();
        assert!(twice.validate().is_err());

        let wrong_cmd = args(&["verify", "list", "--lean-host", "/tmp/host"]).unwrap();
        assert!(wrong_cmd.validate().is_err());

        let plan_ok = args(&["verify", "plan", "--all", "--json"]).unwrap();
        plan_ok.validate().unwrap();

        let plan_bad = args(&["verify", "plan", "--skip-lean"]).unwrap();
        assert!(plan_bad.validate().is_err());

        let plan_receipt = args(&[
            "verify",
            "plan",
            "--receipt",
            "/tmp/rec.json",
            "--run-id",
            &"0".repeat(64),
        ])
        .unwrap();
        assert!(plan_receipt.validate().is_err());

        let cache_ok = args(&["verify", "run", "formal", "--lean-cache", "/tmp/cache"]).unwrap();
        cache_ok.validate().unwrap();
        assert_eq!(cache_ok.one("lean-cache").unwrap(), Some("/tmp/cache"));

        let cache_twice = args(&[
            "verify",
            "run",
            "formal",
            "--lean-cache",
            "/a",
            "--lean-cache",
            "/b",
        ])
        .unwrap();
        assert!(cache_twice.validate().is_err());

        let cache_plan = args(&["verify", "plan", "--lean-cache", "/tmp/cache"]).unwrap();
        assert!(cache_plan.validate().is_err());
    }

    #[test]
    fn ledger_subcommands_and_flags_validate_strictly() {
        let root_hex = "0".repeat(64);
        for ok_case in [
            vec!["ledger", "init", "/tmp/l", "--json"],
            vec!["ledger", "append", "/tmp/l", "/tmp/r.json"],
            vec![
                "ledger",
                "verify",
                "/tmp/l",
                "--previous-size",
                "1",
                "--previous-root",
                &root_hex,
                "--json",
            ],
            vec!["ledger", "prove", "/tmp/l", "--index", "0", "--json"],
            vec!["ledger", "consistency", "/tmp/l", "--from-size", "1"],
            vec![
                "ledger",
                "verify-proof",
                "--entry",
                "/tmp/r.json",
                "--proof",
                "/tmp/p.json",
                "--head-size",
                "2",
                "--head-root",
                &root_hex,
            ],
            vec![
                "ledger",
                "verify-consistency",
                "--proof",
                "/tmp/c.json",
                "--from-size",
                "1",
                "--from-root",
                &root_hex,
                "--to-size",
                "2",
                "--to-root",
                &root_hex,
                "--json",
            ],
            vec!["ledger", "verify", "/tmp/l", "--checkpoint", "/tmp/cp.json"],
            vec![
                "ledger",
                "checkpoint",
                "/tmp/l",
                "--out",
                "/tmp/cp.json",
                "--json",
            ],
            vec![
                "ledger", "log", "/tmp/l", "--result", "passed", "--limit", "5", "--json",
            ],
            vec!["ledger", "show", "/tmp/l", "--index", "0", "--raw"],
            vec!["ledger", "show", "/tmp/l", "--run-id", &root_hex, "--json"],
            vec!["ledger", "sync", "/tmp/src", "/tmp/dst", "--json"],
            vec!["ledger", "diff", "/tmp/base", "/tmp/target", "--json"],
            vec![
                "ledger",
                "verify-proof",
                "--entry",
                "/tmp/r.json",
                "--proof",
                "/tmp/p.json",
                "--checkpoint",
                "/tmp/cp.json",
            ],
            vec![
                "ledger",
                "verify-consistency",
                "--proof",
                "/tmp/c.json",
                "--from-checkpoint",
                "/tmp/cp1.json",
                "--to-checkpoint",
                "/tmp/cp2.json",
            ],
            vec![
                "ledger",
                "splice-consistency",
                "--first",
                "/tmp/c1.json",
                "--second",
                "/tmp/c2.json",
                "--from-checkpoint",
                "/tmp/cp1.json",
                "--to-checkpoint",
                "/tmp/cp3.json",
                "--json",
            ],
            vec![
                "ledger",
                "verify-chain",
                "--proof",
                "/tmp/c1.json",
                "--proof",
                "/tmp/c2.json",
                "--from-checkpoint",
                "/tmp/cp1.json",
                "--to-checkpoint",
                "/tmp/cp3.json",
                "--json",
            ],
            vec![
                "ledger",
                "export-bundle",
                "/tmp/l",
                "--index",
                "0",
                "--from-size",
                "1",
                "--json",
            ],
            vec![
                "ledger",
                "export-bundle",
                "/tmp/l",
                "--run-id",
                &root_hex,
                "--from-checkpoint",
                "/tmp/cp1.json",
            ],
            vec![
                "ledger",
                "verify-bundle",
                "--bundle",
                "/tmp/b.json",
                "--checkpoint",
                "/tmp/cp2.json",
                "--from-checkpoint",
                "/tmp/cp1.json",
                "--policy",
                "/tmp/policy.toml",
                "--candidate-tree",
                &root_hex,
                "--base-head",
                &root_hex,
                "--json",
            ],
            vec![
                "ledger",
                "gate",
                "/tmp/l",
                "--policy",
                "/tmp/policy.toml",
                "--checkpoint",
                "/tmp/cp1.json",
                "--candidate-tree",
                &root_hex,
                "--base-head",
                &root_hex,
                "--export-bundle",
                "/tmp/out.bundle.json",
                "--json",
            ],
            vec![
                "ledger",
                "gossip",
                "--checkpoint",
                "/tmp/cp1.json",
                "--checkpoint",
                "/tmp/cp2.json",
                "--proof",
                "/tmp/p1_2.json",
                "--proof",
                "/tmp/p2_3.json",
                "--require-complete",
                "--json",
            ],
            vec![
                "ledger",
                "gate-quorum",
                "/tmp/l",
                "--policy",
                "/tmp/quorum.toml",
                "--checkpoint",
                "/tmp/cp.json",
                "--candidate-tree",
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                "--base-head",
                "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                "--export-bundle",
                "/tmp/quorum.bundle.json",
                "--json",
            ],
            vec![
                "ledger",
                "verify-quorum",
                "--bundle",
                "/tmp/quorum.bundle.json",
                "--checkpoint",
                "/tmp/head.json",
                "--from-checkpoint",
                "/tmp/earlier.json",
                "--policy",
                "/tmp/quorum.toml",
                "--candidate-tree",
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                "--base-head",
                "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                "--json",
            ],
            vec![
                "verify",
                "run",
                "--receipt",
                "/tmp/r.json",
                "--run-id",
                &root_hex,
                "--ledger",
                "/tmp/l",
            ],
        ] {
            args(&ok_case).unwrap().validate().unwrap();
        }

        // Wrong operand counts or misplaced flags are rejected.
        for bad_case in [
            vec!["ledger", "init"],
            vec!["ledger", "init", "/tmp/l", "/tmp/extra"],
            vec!["ledger", "init", "/tmp/l", "--index", "0"],
            vec!["ledger", "append", "/tmp/l"],
            vec!["ledger", "verify", "/tmp/l", "--index", "0"],
            vec!["ledger", "checkpoint", "/tmp/l", "--index", "0"],
            vec!["ledger", "log", "/tmp/l", "--raw"],
            vec!["ledger", "show", "/tmp/l", "--limit", "1"],
            vec!["ledger", "sync", "/tmp/src"],
            vec!["ledger", "sync", "/tmp/src", "/tmp/dst", "--index", "0"],
            vec!["ledger", "diff", "/tmp/base"],
            vec!["ledger", "diff", "/tmp/base", "/tmp/target", "--raw"],
            vec!["ledger", "prove", "/tmp/l", "--from-size", "1"],
            vec!["ledger", "consistency", "/tmp/l", "--index", "0"],
            vec![
                "ledger",
                "verify-proof",
                "/tmp/pos",
                "--entry",
                "/tmp/r.json",
            ],
            vec!["ledger", "verify-consistency", "--entry", "/tmp/r.json"],
            vec![
                "ledger",
                "verify-consistency",
                "--proof",
                "/tmp/c1.json",
                "--proof",
                "/tmp/c2.json",
            ],
            vec![
                "ledger",
                "splice-consistency",
                "/tmp/pos",
                "--first",
                "/tmp/c1.json",
                "--second",
                "/tmp/c2.json",
            ],
            vec![
                "ledger",
                "splice-consistency",
                "--first",
                "/tmp/c1.json",
                "--proof",
                "/tmp/c2.json",
            ],
            vec![
                "ledger",
                "verify-chain",
                "/tmp/pos",
                "--proof",
                "/tmp/c1.json",
            ],
            vec!["ledger", "verify-chain", "--first", "/tmp/c1.json"],
            vec!["ledger", "export-bundle", "--index", "0"],
            vec![
                "ledger",
                "export-bundle",
                "/tmp/l",
                "--bundle",
                "/tmp/b.json",
            ],
            vec![
                "ledger",
                "verify-bundle",
                "/tmp/pos",
                "--bundle",
                "/tmp/b.json",
            ],
            vec!["ledger", "verify-bundle", "--proof", "/tmp/b.json"],
            vec!["ledger", "gate", "--policy", "/tmp/policy.toml"],
            vec![
                "ledger",
                "gate",
                "/tmp/l",
                "--policy",
                "/tmp/policy.toml",
                "--bundle",
                "/tmp/b.json",
            ],
            vec!["ledger", "gate-quorum", "--policy", "/tmp/quorum.toml"],
            vec![
                "ledger",
                "gate-quorum",
                "/tmp/l",
                "--policy",
                "/tmp/quorum.toml",
                "--bundle",
                "/tmp/q.json",
            ],
            vec![
                "ledger",
                "verify-quorum",
                "/tmp/pos",
                "--bundle",
                "/tmp/q.json",
            ],
            vec!["ledger", "verify-quorum", "--proof", "/tmp/q.json"],
            vec![
                "ledger",
                "gossip",
                "/tmp/pos",
                "--checkpoint",
                "/tmp/cp1.json",
            ],
            vec![
                "ledger",
                "verify",
                "/tmp/l",
                "--checkpoint",
                "/tmp/cp1.json",
                "--checkpoint",
                "/tmp/cp2.json",
            ],
            vec!["ledger", "verify", "/tmp/l", "--require-complete"],
            vec!["verify", "run", "--previous-size", "1"],
            vec!["verify", "plan", "--ledger", "/tmp/l"],
        ] {
            assert!(
                args(&bad_case).unwrap().validate().is_err(),
                "expected invalid: {bad_case:?}"
            );
        }

        // Unpaired checkpoint flags, conflicting checkpoint+size, and non-canonical sizes are rejected.
        let unpaired = args(&["ledger", "verify", "/tmp/l", "--previous-size", "1"]).unwrap();
        assert!(parse_optional_head(&unpaired, "previous-size", "previous-root").is_err());
        let conflict = args(&[
            "ledger",
            "verify",
            "/tmp/l",
            "--checkpoint",
            "/tmp/cp.json",
            "--previous-size",
            "1",
        ])
        .unwrap();
        assert!(
            parse_optional_head_or_checkpoint(
                &conflict,
                "previous-size",
                "previous-root",
                "checkpoint"
            )
            .is_err()
        );
        assert!(parse_tree_size("index", "01").is_err());
        assert!(parse_tree_size("index", "+1").is_err());
        assert_eq!(parse_tree_size("index", "0").unwrap(), 0);
    }
}
