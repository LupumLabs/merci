//! Optional local execution record for an exact staged Git candidate.
//! This is neither a claim judgement nor authority to reuse a check.

use merci::{
    capture::toolchain::ScratchDir,
    ledger::{
        AppendOutcome, LedgerError, PreflightLedger, append_receipt_bytes_checked, preflight_append,
    },
    verify::{
        MAX_RECEIPT_BYTES, StepEvidence, StepOutcome, SuiteOutcome, VerifyError, VerifyManifest,
        VerifyOptions, run_suites_traced,
    },
};
use serde::Serialize;
use std::{
    collections::BTreeSet,
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};
use thiserror::Error;
use wills::{Sha256, exec, workspace::read_bounded};

#[derive(Debug, Error)]
pub(super) enum Error {
    #[error("verification receipt: {0}")]
    Invalid(&'static str),
    #[error("verification receipt: git {operation} {cause}")]
    Git {
        operation: &'static str,
        cause: &'static str,
    },
    #[error("verification receipt: {0}")]
    Io(#[from] io::Error),
    #[error("verification receipt: {0}")]
    Encoding(#[from] serde_json::Error),
    #[error("verification receipt: {0}")]
    Ledger(#[from] LedgerError),
    #[error(transparent)]
    Check(#[from] VerifyError),
    #[error("{check}; could not publish verification receipt: {publication}")]
    Both {
        check: VerifyError,
        publication: Box<Error>,
    },
    #[error("verification receipt published, but ledger append failed: {ledger}")]
    PublishedButLedgerFailed { ledger: LedgerError },
    #[error("{check}; verification receipt published, but ledger append failed: {ledger}")]
    CheckAndLedgerFailed {
        check: VerifyError,
        ledger: Box<LedgerError>,
    },
}

#[derive(PartialEq, Serialize)]
struct Candidate {
    base_head: String,
    candidate_tree: String,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Completion {
    Passed,
    Failed,
    Incomplete,
}

#[derive(Serialize)]
struct Receipt<'a> {
    schema: &'static str,
    run_id: Sha256,
    #[serde(flatten)]
    candidate: &'a Candidate,
    producer_sha256: Sha256,
    host_os: &'static str,
    host_arch: &'static str,
    manifest_sha256: Sha256,
    capture_manifest_sha256: String,
    skip_lean: bool,
    skip_cache_get: bool,
    result: Completion,
    steps: &'a [StepEvidence],
}

pub(super) struct Job {
    root: PathBuf,
    manifest_path: PathBuf,
    manifest_sha256: Sha256,
    destination: PathBuf,
    ledger: Option<PreflightLedger>,
    run_id: Sha256,
    candidate: Candidate,
    producer: Sha256,
}

impl Job {
    pub(super) fn prepare(
        root: &Path,
        manifest: &Path,
        destination: &Path,
        id: &str,
        ledger: Option<&Path>,
    ) -> Result<(VerifyManifest, Self), Error> {
        let root = root.canonicalize()?;
        let run_id = id
            .parse()
            .map_err(|_| Error::Invalid("expected 64 lowercase hex digits for --run-id"))?;
        let destination = env::current_dir()?.join(destination);
        let parent = destination
            .parent()
            .ok_or(Error::Invalid("missing receipt directory"))?
            .canonicalize()?;
        let name = destination
            .file_name()
            .ok_or(Error::Invalid("missing receipt filename"))?;
        let destination = parent.join(name);
        if parent.starts_with(&root) || !parent.is_dir() {
            return Err(Error::Invalid("use an external receipt directory"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if parent.metadata()?.permissions().mode() & 0o077 != 0 {
                return Err(Error::Invalid("receipt directory must be private (0700)"));
            }
        }
        if !matches!(fs::symlink_metadata(&destination), Err(e) if e.kind() == io::ErrorKind::NotFound)
        {
            return Err(Error::Invalid("receipt destination must be new"));
        }
        let ledger = match ledger {
            Some(dir) => {
                let mut preflight = preflight_append(dir, id)?;
                preflight.ensure_outside(&root)?;
                preflight.ensure_not_containing(&root)?;
                preflight.ensure_not_containing(&parent)?;
                Some(preflight)
            }
            None => None,
        };
        let candidate = Candidate::observe(&root)?;
        let bytes = candidate.input(&root, manifest)?;
        let text = std::str::from_utf8(&bytes)
            .map_err(|_| Error::Invalid("expected a UTF-8 suite manifest"))?;
        let parsed = VerifyManifest::parse(text, manifest)?;
        let job = Self {
            root,
            run_id,
            destination,
            ledger,
            candidate,
            producer: producer()?,
            manifest_sha256: Sha256::of(&bytes),
            manifest_path: manifest.to_path_buf(),
        };
        Ok((parsed, job))
    }

    pub(super) fn run(
        self,
        manifest: &VerifyManifest,
        selected: &[String],
        options: &VerifyOptions,
    ) -> Result<(Vec<SuiteOutcome>, Option<AppendOutcome>), Error> {
        if options.lean_cache.is_some() {
            return Err(Error::Invalid(
                "--lean-cache cannot be used with --receipt: receipts require a fresh uncached Lean build",
            ));
        }
        let mut names = BTreeSet::new();
        let mut captures = false;
        for name in selected {
            let suite = manifest.suite(name)?;
            if !names.insert(name)
                || suite.captures.iter().collect::<BTreeSet<_>>().len() != suite.captures.len()
            {
                return Err(Error::Invalid("duplicate suite or capture obligation"));
            }
            captures |= suite.captures_all || !suite.captures.is_empty();
        }
        let capture_path = self.root.join(&manifest.capture_manifest);
        let capture_digest = || -> Result<String, Error> {
            if !captures {
                return Ok("unused".into());
            }
            Ok(Sha256::of(&self.candidate.input(&self.root, &capture_path)?).to_string())
        };
        let capture_manifest_sha256 = capture_digest()?;
        let (trace, result) = run_suites_traced(manifest, selected, &self.root, options);
        let steps = trace.steps;
        if steps.is_empty() {
            result?;
            return Err(Error::Invalid("empty verification trace"));
        }
        let publish_receipt = || -> Result<Vec<u8>, Error> {
            if let Some(actual) = trace.capture_manifest_sha256
                && actual.to_string() != capture_manifest_sha256
            {
                return Err(Error::Invalid("capture manifest changed during setup"));
            }
            if Candidate::observe(&self.root)? != self.candidate
                || producer()? != self.producer
                || Sha256::of(&self.candidate.input(&self.root, &self.manifest_path)?)
                    != self.manifest_sha256
                || capture_digest()? != capture_manifest_sha256
            {
                return Err(Error::Invalid(
                    "verification inputs changed during execution",
                ));
            }
            let completion = if result.is_err() {
                Completion::Failed
            } else if options.skip_lean
                || options.skip_cache_get
                || steps
                    .iter()
                    .any(|step| step.outcome != StepOutcome::Executed)
            {
                Completion::Incomplete
            } else {
                Completion::Passed
            };
            let receipt = Receipt {
                schema: "merci.verify.receipt.v1",
                run_id: self.run_id,
                candidate: &self.candidate,
                producer_sha256: self.producer,
                host_os: env::consts::OS,
                host_arch: env::consts::ARCH,
                manifest_sha256: self.manifest_sha256,
                capture_manifest_sha256,
                skip_lean: options.skip_lean,
                skip_cache_get: options.skip_cache_get,
                result: completion,
                steps: &steps,
            };
            let mut buffer = vec![0; MAX_RECEIPT_BYTES];
            let mut rest = buffer.as_mut_slice();
            serde_json::to_writer(&mut rest, &receipt)?;
            let written = MAX_RECEIPT_BYTES - rest.len();
            buffer.truncate(written);
            publish_new(&self.destination, &buffer)?;
            Ok(buffer)
        };
        let published = publish_receipt();
        let ledger_result = match (&published, &self.ledger) {
            (Ok(receipt_bytes), Some(preflight)) => {
                Some(append_receipt_bytes_checked(preflight, receipt_bytes))
            }
            _ => None,
        };
        match (result, published, ledger_result) {
            (Ok(outcomes), Ok(_), None) => Ok((outcomes, None)),
            (Ok(outcomes), Ok(_), Some(Ok(committed))) => Ok((outcomes, Some(committed))),
            (Ok(_), Ok(_), Some(Err(ledger))) => Err(Error::PublishedButLedgerFailed { ledger }),
            (Ok(_), Err(error), _) => Err(error),
            (Err(check), Ok(_), None | Some(Ok(_))) => Err(check.into()),
            (Err(check), Ok(_), Some(Err(ledger))) => Err(Error::CheckAndLedgerFailed {
                check,
                ledger: Box::new(ledger),
            }),
            (Err(check), Err(error), _) => Err(Error::Both {
                check,
                publication: Box::new(error),
            }),
        }
    }
}

fn producer() -> Result<Sha256, Error> {
    Ok(Sha256::of_reader(fs::File::open(env::current_exe()?)?)?)
}

fn git_command(root: &Path, index: Option<&Path>) -> Command {
    let mut cmd = Command::new("git");
    cmd.current_dir(root).env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    if let Some(path) = index {
        cmd.env("GIT_INDEX_FILE", path);
    }
    cmd.env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .args([
            "--no-replace-objects",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.sparseCheckout=false",
            "-c",
            "core.ignoreStat=false",
        ]);
    cmd
}

fn git(
    root: &Path,
    index: Option<&Path>,
    operation: &'static str,
    args: &[&str],
) -> Result<String, Error> {
    let output = exec::run(
        git_command(root, index).arg(operation).args(args),
        None,
        Duration::from_secs(60),
    )
    .map_err(|_| Error::Git {
        operation,
        cause: "unavailable, timed out or interrupted",
    })?;
    if !output.status.success() {
        let cause = match operation {
            "diff-files" | "update-index" => {
                "found unstaged changes or could not refresh the index"
            }
            _ => "exited unsuccessfully",
        };
        return Err(Error::Git { operation, cause });
    }
    String::from_utf8(output.stdout).map_err(|_| Error::Git {
        operation,
        cause: "returned invalid text",
    })
}

impl Candidate {
    fn observe(root: &Path) -> Result<Self, Error> {
        if git(root, None, "rev-parse", &["--show-prefix"])? != "\n" {
            return Err(Error::Invalid("expected the Git checkout root"));
        }
        let base_head = git(root, None, "rev-parse", &["--verify", "HEAD^{commit}"])?
            .trim()
            .to_owned();
        let candidate_tree = git(root, None, "write-tree", &[])?.trim().to_owned();
        // A superproject index cannot vouch for the contents of a gitlink.
        // Stay below the command runner's capture ceiling so a suffix cannot be lost.
        let modes = git(
            root,
            None,
            "ls-tree",
            &["-r", "--format=%(objectmode)", &candidate_tree],
        )?;
        if modes.len() > 8 * 1024 * 1024 {
            return Err(Error::Invalid("candidate exceeds the tree inventory limit"));
        }
        if modes.lines().any(|mode| mode == "160000") {
            return Err(Error::Invalid(
                "gitlinks require independent submodule verification",
            ));
        }
        // A fresh index has no cached stat data or assume-unchanged bits.
        let scratch = ScratchDir::create("merci-index", false)
            .map_err(|_| Error::Invalid("cannot allocate verification index"))?;
        let index = scratch.path().join("index");
        let check = |operation, args: &[&str]| git(root, Some(&index), operation, args);
        check("read-tree", &[&candidate_tree])?;
        check("update-index", &["--really-refresh"])?;
        check("diff-files", &["--quiet", "--ignore-submodules=none", "--"])?;
        if !check("ls-files", &["--others", "--exclude-standard", "-z"])?.is_empty() {
            return Err(Error::Invalid(
                "untracked inputs, stage all changes and retry",
            ));
        }
        Ok(Self {
            base_head,
            candidate_tree,
        })
    }

    fn input(&self, root: &Path, path: &Path) -> Result<Vec<u8>, Error> {
        let canonical = path.canonicalize()?;
        let relative = canonical
            .strip_prefix(root)
            .ok()
            .and_then(Path::to_str)
            .ok_or(Error::Invalid("manifest must belong to the checkout"))?;
        if !fs::symlink_metadata(path)?.is_file() {
            return Err(Error::Invalid("manifest must be a regular file"));
        }
        let bytes =
            read_bounded(path).map_err(|_| Error::Invalid("cannot read bounded manifest"))?;
        let oid = format!("{}:{relative}", self.candidate_tree);
        let blob = exec::run(
            git_command(root, None).args(["hash-object", "--stdin"]),
            Some(bytes.clone()),
            Duration::from_secs(60),
        )
        .map_err(|_| Error::Invalid("cannot hash manifest"))?;
        if !blob.status.success()
            || blob.stdout != git(root, None, "rev-parse", &["--verify", &oid])?.as_bytes()
        {
            return Err(Error::Invalid("manifest differs from staged bytes"));
        }
        Ok(bytes)
    }
}

/// The final name appears only after writing a complete document. Never replace
/// another invocation's result, even when two publishers race.
fn publish_new(destination: &Path, bytes: &[u8]) -> Result<(), Error> {
    let parent = destination
        .parent()
        .ok_or(Error::Invalid("missing receipt directory"))?;
    let scratch = ScratchDir::create_in(parent, "merci-receipt", false)
        .map_err(|_| Error::Invalid("cannot allocate private receipt staging"))?;
    let temp = scratch.path().join("record");
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(&temp)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    fs::hard_link(temp, destination)?;
    Ok(())
}
