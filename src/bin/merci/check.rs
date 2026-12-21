//! The three checkers. Each verifies its tools against the configuration,
//! stages pinned bytes from Git, runs, and returns a record. Nothing here
//! decides what a verdict means for a claim; the evaluator does.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use merci::lean::{
    host::HostFiles,
    name::ModuleName,
    roots::{MemberId, ModuleSet, SetError, SourceRoots},
};
use merci::lean_build::{self, Compiler, Options as BuildOptions, Unit};
use wills::{
    AXIOM_CEILING, Artifact, Check, Configuration, ConfigurationId, Declaration, Evidence,
    KaniCheck, LEAN_ROOT, LeanCheck, LeanModule, Outcome, PointerWidth, Project, RECORD_SCHEMA,
    Record, RelPath, Revision, Sha256, SorrySite, ToolPin, TranslationCheck, Workspace,
    aeneas_refusal, kani_summary, lean_axiom_probe, lean_axioms, lean_graph, lean_messages,
    lean_unfinished,
    less::{mentioned_in, source_words, word_counts, written_in},
    workspace::read_bounded,
};

use wills::exec;
use wills::git::Checkout;

const TOOL: Duration = Duration::from_secs(60);
const TRANSLATE: Duration = Duration::from_secs(20 * 60);
const PROVE: Duration = Duration::from_secs(60 * 60);

/// Tool versions as each tool reported them.
type Tools = BTreeMap<String, String>;
/// Committed files a check produced, by digest.
type Outputs = BTreeMap<Artifact, Sha256>;

/// Where checks run and where their tools come from.
pub struct Context<'a> {
    pub workspace: &'a Workspace,
    pub project: &'a Project,
    pub checkout: &'a Checkout,
    /// Scratch directory for this project's runs.
    pub work: PathBuf,
    /// Copy regenerated models over the committed ones.
    pub write_generated: bool,
}

fn evidence_scratch(
    work: &Path,
    id: &str,
) -> Result<merci::capture::toolchain::ScratchDir, String> {
    fs::create_dir_all(work).map_err(|e| format!("{}: {e}", work.display()))?;
    merci::capture::toolchain::ScratchDir::create_in(work, id, false).map_err(|e| e.to_string())
}

/// An environment path made absolute, since checkers change directory.
fn tool_root(variable: &str) -> Result<Option<PathBuf>, String> {
    std::env::var_os(variable)
        .map(|value| {
            std::path::absolute(PathBuf::from(value))
                .map_err(|error| format!("{variable}: {error}"))
        })
        .transpose()
}

fn write_under(root: &Path, path: &RelPath, bytes: &[u8]) -> Result<PathBuf, String> {
    let file = path
        .components()
        .fold(root.to_owned(), |file, component| file.join(component));
    if let Some(parent) = file.parent() {
        fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
    }
    fs::write(&file, bytes).map_err(|error| format!("{}: {error}", file.display()))?;
    Ok(file)
}

fn tail(text: &str, lines: usize) -> String {
    // From the end, so memory follows the lines kept, not the output.
    let mut kept: Vec<&str> = text
        .lines()
        .rev()
        .filter(|line| !line.trim().is_empty())
        .take(lines)
        .collect();
    kept.reverse();
    kept.join("\n")
}

/// Verified ambient Kani toolchain matching a pinned configuration.
struct VerifiedKani {
    version: String,
}

/// Verified ambient Charon + Aeneas toolchain matching a pinned configuration.
struct VerifiedTranslation {
    charon: PathBuf,
    driver: PathBuf,
    rustc: String,
    aeneas: PathBuf,
    tools: Tools,
}

/// Verified ambient Lean + Lake host workspace matching a pinned configuration.
struct VerifiedLean {
    host: PathBuf,
    binary: PathBuf,
    search: String,
    tools: Tools,
}

/// Merged pin union across all configurations referenced by a batch.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct PinUnion {
    pub lean: Option<String>,
    pub lean_library: Option<Revision>,
    pub aeneas: Option<ToolPin>,
    pub charon: Option<ToolPin>,
    pub kani: Option<String>,
    pub pointer_width: Option<PointerWidth>,
}

/// Merges every pinned tool axis across all configurations referenced by `selected`
/// field by field. Admits compatible partial pins (such as a
/// Charon pin omitting `rustc` / `driver-sha256` alongside a complete Charon pin
/// with the same commit and digest) and refuses conflicting values before any tool
/// runs or generated file is written.
pub(crate) fn merge_batch_pins(
    project: &Project,
    selected: &[&Evidence],
) -> Result<PinUnion, String> {
    fn merge_field<T: PartialEq + Clone>(
        axis: &str,
        slot: &mut Option<(ConfigurationId, T)>,
        config: &ConfigurationId,
        value: Option<&T>,
    ) -> Result<(), String> {
        let Some(value) = value else {
            return Ok(());
        };
        if let Some((first_config, first_value)) = slot.as_ref() {
            if first_value != value {
                return Err(format!(
                    "incompatible {axis} pins in batch: configuration {first_config} conflicts with {config}"
                ));
            }
        } else {
            *slot = Some((config.clone(), value.clone()));
        }
        Ok(())
    }

    #[derive(Default)]
    struct MergedToolPin {
        commit: Option<(ConfigurationId, Revision)>,
        sha256: Option<(ConfigurationId, Sha256)>,
        rustc: Option<(ConfigurationId, String)>,
        driver_sha256: Option<(ConfigurationId, Sha256)>,
    }

    impl MergedToolPin {
        fn merge(
            &mut self,
            axis: &str,
            config: &ConfigurationId,
            pin: &ToolPin,
        ) -> Result<(), String> {
            merge_field(
                &format!("{axis}.commit"),
                &mut self.commit,
                config,
                Some(&pin.commit),
            )?;
            merge_field(
                &format!("{axis}.sha256"),
                &mut self.sha256,
                config,
                Some(&pin.sha256),
            )?;
            merge_field(
                &format!("{axis}.rustc"),
                &mut self.rustc,
                config,
                pin.rustc.as_ref(),
            )?;
            merge_field(
                &format!("{axis}.driver-sha256"),
                &mut self.driver_sha256,
                config,
                pin.driver_sha256.as_ref(),
            )?;
            Ok(())
        }

        fn finish(self) -> Option<ToolPin> {
            let (_, commit) = self.commit?;
            let (_, sha256) = self.sha256?;
            Some(ToolPin {
                commit,
                sha256,
                rustc: self.rustc.map(|(_, value)| value),
                driver_sha256: self.driver_sha256.map(|(_, value)| value),
            })
        }
    }

    let mut lean = None;
    let mut lean_library = None;
    let mut aeneas = MergedToolPin::default();
    let mut charon = MergedToolPin::default();
    let mut kani = None;
    let mut pointer_width = None;

    for evidence in selected {
        let config = project
            .configuration(&evidence.configuration)
            .expect("validated configuration");
        merge_field("lean", &mut lean, &config.id, config.lean.as_ref())?;
        merge_field(
            "lean-library",
            &mut lean_library,
            &config.id,
            config.lean_library.as_ref(),
        )?;
        if let Some(pin) = &config.aeneas {
            aeneas.merge("aeneas", &config.id, pin)?;
        }
        if let Some(pin) = &config.charon {
            charon.merge("charon", &config.id, pin)?;
        }
        merge_field("kani", &mut kani, &config.id, config.kani.as_ref())?;
        merge_field(
            "pointer-width",
            &mut pointer_width,
            &config.id,
            config.pointer_width.as_ref(),
        )?;
    }

    Ok(PinUnion {
        lean: lean.map(|(_, v)| v),
        lean_library: lean_library.map(|(_, v)| v),
        aeneas: aeneas.finish(),
        charon: charon.finish(),
        kani: kani.map(|(_, v)| v),
        pointer_width: pointer_width.map(|(_, v)| v),
    })
}

fn verify_pointer_width(width: PointerWidth) -> Result<(), String> {
    if u32::from(u8::from(width)) != usize::BITS {
        return Err(format!(
            "this host has {}-bit usize; configuration pins {width}",
            usize::BITS
        ));
    }
    Ok(())
}

fn verify_kani_version(expected: &str) -> Result<String, String> {
    let version = exec::output(Command::new("kani").arg("--version"), TOOL)?
        .trim()
        .to_owned();
    if version != format!("kani {expected}") {
        return Err(format!(
            "found {version:?}, configuration pins kani {expected}"
        ));
    }
    Ok(version)
}

fn find_aeneas_root() -> Result<PathBuf, String> {
    match tool_root("MERCI_AENEAS_ROOT")? {
        Some(root) => Ok(root),
        None => tool_root("AENEAS_ROOT")?
            .ok_or_else(|| "set MERCI_AENEAS_ROOT to the pinned Aeneas checkout".into()),
    }
}

/// Upper bound on a pinned tool binary read for SHA-256 verification.
const MAX_TOOL_BINARY: u64 = 512 << 20;

struct BoundedReader<R> {
    inner: R,
    limit: u64,
    read: u64,
}

impl<R: Read> Read for BoundedReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.read > self.limit {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("tool binary exceeds maximum size of {} bytes", self.limit),
            ));
        }
        let max_next = (self.limit - self.read + 1).min(buf.len() as u64) as usize;
        let n = self.inner.read(&mut buf[..max_next])?;
        self.read = self.read.saturating_add(n as u64);
        if self.read > self.limit {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("tool binary exceeds maximum size of {} bytes", self.limit),
            ));
        }
        Ok(n)
    }
}

#[cfg(unix)]
fn verify_executable_permission(path: &Path, meta: &fs::Metadata) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    if meta.permissions().mode() & 0o111 == 0 {
        return Err(format!(
            "{}: pinned tool binary is not executable",
            path.display()
        ));
    }
    let ran = exec::run(Command::new("test").arg("-x").arg(path), None, TOOL)?;
    if !ran.status.success() {
        return Err(format!(
            "{}: pinned tool binary is not executable by the current process",
            path.display()
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_executable_permission(_path: &Path, _meta: &fs::Metadata) -> Result<(), String> {
    Ok(())
}

/// Platform `O_NONBLOCK` bit for [`std::os::unix::fs::OpenOptionsExt::custom_flags`]
/// without adding external dependencies to `wills`.
#[cfg(unix)]
const fn unix_o_nonblock() -> Option<i32> {
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly"
    ))]
    {
        Some(0x0004)
    }
    #[cfg(all(
        any(target_os = "linux", target_os = "android"),
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
            target_arch = "s390x",
            target_arch = "powerpc64",
            target_arch = "powerpc"
        )
    ))]
    {
        Some(0x0800)
    }
    #[cfg(not(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly",
        all(
            any(target_os = "linux", target_os = "android"),
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "powerpc64",
                target_arch = "powerpc"
            )
        )
    )))]
    {
        None
    }
}

/// Opens `path` in non-blocking mode on Unix (so a FIFO or race-swapped special
/// file can never block `open`), validates the opened file descriptor's type,
/// size bound, and execute permission, and hashes it with a bounded reader.
fn hash_regular_executable_bounded(path: &Path, limit: u64) -> Result<Sha256, String> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    let mut nonblocking = false;
    #[cfg(unix)]
    if let Some(flag) = unix_o_nonblock() {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(flag);
        nonblocking = true;
    }
    if !nonblocking {
        let meta = fs::metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
        if !meta.file_type().is_file() {
            return Err(format!(
                "{}: refusing non-regular tool binary",
                path.display()
            ));
        }
        if meta.len() > limit {
            return Err(format!(
                "{}: tool binary is {} bytes, exceeding limit {limit}",
                path.display(),
                meta.len()
            ));
        }
    }
    let file = options
        .open(path)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let fd_meta = file
        .metadata()
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if !fd_meta.file_type().is_file() {
        return Err(format!(
            "{}: refusing non-regular tool binary",
            path.display()
        ));
    }
    if fd_meta.len() > limit {
        return Err(format!(
            "{}: tool binary is {} bytes, exceeding limit {limit}",
            path.display(),
            fd_meta.len()
        ));
    }
    verify_executable_permission(path, &fd_meta)?;
    Sha256::of_reader(BoundedReader {
        inner: file,
        limit,
        read: 0,
    })
    .map_err(|error| format!("{}: {error}", path.display()))
}

fn hash_regular_executable(path: &Path) -> Result<Sha256, String> {
    hash_regular_executable_bounded(path, MAX_TOOL_BINARY)
}

fn verify_git_and_binary(
    name: &str,
    dir: &Path,
    binary: &Path,
    pin: &ToolPin,
) -> Result<(), String> {
    let commit = exec::output(
        Command::new("git")
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .arg("-C")
            .arg(dir)
            .args(["rev-parse", "HEAD"]),
        TOOL,
    )?;
    if commit.trim() != pin.commit.as_str() {
        return Err(format!(
            "{name} checkout is {}, configuration pins {}",
            commit.trim(),
            pin.commit
        ));
    }
    let digest = hash_regular_executable(binary)?;
    if digest != pin.sha256 {
        return Err(format!(
            "{name} binary is {digest}, configuration pins {}",
            pin.sha256
        ));
    }
    Ok(())
}

fn verify_aeneas_pin(root: &Path, pin: &ToolPin) -> Result<PathBuf, String> {
    if pin.rustc.is_some() || pin.driver_sha256.is_some() {
        return Err("aeneas pin specifies unsupported rustc or driver-sha256 field".into());
    }
    let aeneas = root.join("bin/aeneas");
    verify_git_and_binary("aeneas", root, &aeneas, pin)?;
    Ok(aeneas)
}

fn charon_environment(cmd: &mut Command, driver: &Path, rustc: &str) {
    cmd.env_clear();
    for key in ["HOME", "RUSTUP_HOME", "CARGO_HOME", "PATH", "TMPDIR"] {
        if let Some(value) = std::env::var_os(key) {
            cmd.env(key, value);
        }
    }
    cmd.env("CHARON_DRIVER", driver)
        .env("RUSTUP_TOOLCHAIN", rustc);
}

fn verify_charon_pin(
    root: &Path,
    pin: &ToolPin,
) -> Result<(PathBuf, Option<String>, Option<Sha256>), String> {
    // Charon runs the `charon-driver` beside its own resolved path, so the
    // resolved executable is the one checked and launched.
    let charon = fs::canonicalize(root.join("charon/bin/charon"))
        .map_err(|error| format!("charon: {error}"))?;
    let driver_digest = if let Some(expected_driver) = pin.driver_sha256 {
        let driver = charon.with_file_name("charon-driver");
        let digest = hash_regular_executable(&driver)?;
        if digest != expected_driver {
            return Err(format!(
                "charon-driver is {digest}, configuration pins {expected_driver}"
            ));
        }
        Some(digest)
    } else {
        None
    };
    verify_git_and_binary("charon", &root.join("charon"), &charon, pin)?;
    let rustc = if let Some(expected_rustc) = pin.rustc.as_deref() {
        let mut probe = Command::new(&charon);
        charon_environment(
            &mut probe,
            &charon.with_file_name("charon-driver"),
            expected_rustc,
        );
        let actual = exec::output(probe.arg("toolchain-version"), TOOL)?
            .trim()
            .to_owned();
        if actual != expected_rustc {
            return Err(format!(
                "charon drives {actual}, configuration pins {expected_rustc:?}"
            ));
        }
        Some(actual)
    } else {
        None
    };
    Ok((charon, rustc, driver_digest))
}

fn verify_lean_union_with<F>(
    host: &Path,
    expected_lean: Option<&str>,
    pinned_library: Option<&Revision>,
    mut lake_env: F,
) -> Result<Option<String>, String>
where
    F: FnMut(&str) -> Result<String, String>,
{
    let host_packages = if let Some(pinned) = pinned_library {
        let packages = lake_packages(host)?;
        let library = packages
            .get("aeneas")
            .ok_or("the host workspace resolves no aeneas package")?;
        if library != pinned.as_str() {
            return Err(format!(
                "host resolves aeneas {library}, configuration pins {pinned}"
            ));
        }
        Some(packages)
    } else {
        None
    };

    let sysroot = if expected_lean.is_some() || host_packages.is_some() {
        Some(PathBuf::from(lake_env("LEAN_SYSROOT")?))
    } else {
        None
    };

    // Whenever `lean-library` is pinned, verify the resolved Aeneas package
    // checkout on `LEAN_PATH` (clean tree, exact revision, manifest agreement)
    // even when `lean` itself is not pinned.
    let search = if let Some(packages) = host_packages.as_ref() {
        let lean_path = lake_env("LEAN_PATH")?;
        let sysroot = sysroot.as_deref().expect("resolved sysroot");
        Some(verified_search_path(host, sysroot, &lean_path, packages)?)
    } else {
        sysroot
            .as_deref()
            .map(|root| root.join("lib/lean").display().to_string())
    };

    if let Some(expected) = expected_lean {
        let sysroot = sysroot.as_deref().expect("resolved sysroot");
        let binary = sysroot.join("bin/lean");
        let version = exec::output(Command::new(&binary).arg("--version"), TOOL)?
            .trim()
            .to_owned();
        if !version.starts_with(&format!("Lean (version {expected},")) {
            return Err(format!(
                "found {version:?}, configuration pins Lean {expected}"
            ));
        }
    }
    Ok(search)
}

/// Verifies every external Lean import resolves to a built `.olean` inside the
/// filtered `search` path (which excludes the host project's own build output),
/// so preflight refuses unavailable host-only imports before publication.
fn verify_external_imports_in_search_path(
    search: &str,
    external: &BTreeSet<String>,
) -> Result<(), String> {
    let roots: Vec<&Path> = search
        .split(':')
        .filter(|entry| !entry.is_empty())
        .map(Path::new)
        .collect();
    for module in external {
        let rel = format!("{}.olean", module.replace('.', "/"));
        let found = roots
            .iter()
            .any(|root| fs::metadata(root.join(&rel)).is_ok_and(|meta| meta.file_type().is_file()));
        if !found {
            return Err(format!(
                "imported module {module} is not available in the verified Lean search path"
            ));
        }
    }
    Ok(())
}

fn verify_host_builds_fresh_with<F>(
    host: &Path,
    external: &BTreeSet<String>,
    mut check_builds: F,
) -> Result<(), String>
where
    F: FnMut(&Path, &BTreeSet<String>) -> Result<Option<String>, String>,
{
    if external.is_empty() {
        return Ok(());
    }
    if let Some(detail) = check_builds(host, external)? {
        return Err(format!(
            "the host's builds of {} are not up to date with their sources; build them in {}\n{detail}",
            external.iter().cloned().collect::<Vec<_>>().join(", "),
            host.display(),
        ));
    }
    Ok(())
}

fn verify_host_builds_fresh(host: &Path, external: &BTreeSet<String>) -> Result<(), String> {
    verify_host_builds_fresh_with(host, external, |host, modules| {
        let mut fresh = Command::new("lake");
        fresh.args(["build", "--no-build"]).current_dir(host);
        for module in modules {
            fresh.arg(format!("+{module}"));
        }
        let ran = exec::run(&mut fresh, None, PROVE)?;
        if ran.status.success() {
            Ok(None)
        } else {
            Ok(Some(tail(&ran.text(), 10)))
        }
    })
}

fn preflight_lean_external_imports(
    lean_root: &Path,
    selected: &[&Evidence],
    has_lean_library: bool,
) -> Result<BTreeSet<String>, String> {
    // Outputs of selected translations are left to the producer in both
    // `--write-generated` and comparison modes so preflight never blocks on
    // missing, invalid, or obsolete destination files before the producer runs.
    let mut produced = BTreeSet::new();
    for evidence in selected {
        if let Check::Translation(translation) = &evidence.check {
            for module in translation.outputs() {
                produced.insert(module_name(&module)?);
            }
        }
    }
    let mut external = BTreeSet::new();
    let mut has_produced_lean_output = false;
    for evidence in selected {
        if let Check::Lean(lean) = &evidence.check {
            let names = lean
                .modules
                .iter()
                .map(module_name)
                .collect::<Result<Vec<_>, _>>()?;
            has_produced_lean_output |= names.iter().any(|name| produced.contains(name));
            let set = lean_closure(lean_root, &names, &produced)
                .map_err(|error| error.to_string())
                .and_then(|set| require_listed_closure(&set, &names).map(|()| set))
                .map_err(|error| format!("{}: {error}", evidence.id.as_str()))?;
            external.extend(
                set.external()
                    .into_iter()
                    .map(|name| name.as_str().to_owned()),
            );
        }
    }
    if has_produced_lean_output && has_lean_library {
        external.insert("Aeneas".to_owned());
    }
    Ok(external)
}

impl Context<'_> {
    fn configuration(&self, evidence: &Evidence) -> &Configuration {
        self.project
            .configuration(&evidence.configuration)
            .expect("validated configuration")
    }

    /// Validates the full merged pin union of `selected` against ambient tools
    /// and verifies required host Lean builds before any check executes or
    /// writes generated outputs.
    pub(crate) fn preflight(&self, selected: &[&Evidence]) -> Result<(), String> {
        let union = merge_batch_pins(self.project, selected)?;
        let checks_host_width = selected
            .iter()
            .any(|evidence| matches!(evidence.check, Check::Kani(_) | Check::Translation(_)));
        if checks_host_width && let Some(width) = union.pointer_width {
            verify_pointer_width(width).map_err(|error| format!("preflight: {error}"))?;
        }
        if let Some(expected) = union.kani.as_deref() {
            verify_kani_version(expected).map_err(|error| format!("preflight kani: {error}"))?;
        }
        if union.aeneas.is_some() || union.charon.is_some() {
            let root = find_aeneas_root().map_err(|error| format!("preflight: {error}"))?;
            if let Some(aeneas_pin) = &union.aeneas {
                verify_aeneas_pin(&root, aeneas_pin)
                    .map_err(|error| format!("preflight aeneas: {error}"))?;
            }
            if let Some(charon_pin) = &union.charon {
                verify_charon_pin(&root, charon_pin)
                    .map_err(|error| format!("preflight charon: {error}"))?;
            }
        }
        if union.lean.is_some() || union.lean_library.is_some() {
            let (host, search) = self
                .verify_lean_union(union.lean.as_deref(), union.lean_library.as_ref())
                .map_err(|error| format!("preflight lean: {error}"))?;
            let external = preflight_lean_external_imports(
                &self.workspace.root().join(LEAN_ROOT),
                selected,
                union.lean_library.is_some(),
            )
            .map_err(|error| format!("preflight lean: {error}"))?;
            if let Some(search) = search.as_deref() {
                verify_external_imports_in_search_path(search, &external)
                    .map_err(|error| format!("preflight lean: {error}"))?;
            }
            verify_host_builds_fresh(&host, &external)
                .map_err(|error| format!("preflight lean: {error}"))?;
        }
        Ok(())
    }

    fn verify_kani_tools(&self, configuration: &Configuration) -> Result<VerifiedKani, String> {
        let expected = configuration.kani.as_deref().expect("validated kani");
        let version = verify_kani_version(expected)?;
        // Kani verifies for the host target only, which is also the target this
        // binary was built for. Its evidence covers exactly that width.
        let width = configuration
            .pointer_width
            .expect("validated pointer width");
        verify_pointer_width(width)?;
        Ok(VerifiedKani { version })
    }

    fn verify_translation_tools(
        &self,
        configuration: &Configuration,
    ) -> Result<VerifiedTranslation, String> {
        let (aeneas_pin, charon_pin) = (
            configuration.aeneas.as_ref().expect("validated aeneas"),
            configuration.charon.as_ref().expect("validated charon"),
        );
        let root = find_aeneas_root()?;
        let aeneas = verify_aeneas_pin(&root, aeneas_pin)?;
        let (charon, rustc, driver_digest) = verify_charon_pin(&root, charon_pin)?;
        let rustc = rustc.expect("validated charon rustc");
        let driver_digest = driver_digest.expect("validated charon driver digest");
        // Charon compiles for the host target, which is also this binary's.
        let width = configuration
            .pointer_width
            .expect("validated pointer width");
        verify_pointer_width(width)?;
        let tools = BTreeMap::from([
            ("aeneas".into(), aeneas_pin.commit.to_string()),
            ("charon".into(), charon_pin.commit.to_string()),
            ("charon-rustc".into(), rustc.clone()),
            ("charon-driver".into(), driver_digest.to_string()),
            ("target-pointer-width".into(), usize::BITS.to_string()),
        ]);
        Ok(VerifiedTranslation {
            driver: charon.with_file_name("charon-driver"),
            rustc,
            charon,
            aeneas,
            tools,
        })
    }

    fn verify_lean_union(
        &self,
        expected_lean: Option<&str>,
        pinned_library: Option<&Revision>,
    ) -> Result<(PathBuf, Option<String>), String> {
        let host =
            tool_root("MERCI_LEAN_HOST")?.unwrap_or_else(|| self.workspace.root().join("proofs"));
        let search = verify_lean_union_with(&host, expected_lean, pinned_library, |name| {
            // elan picks the toolchain from the working directory's lean-toolchain.
            exec::output(
                Command::new("lake")
                    .args(["env", "printenv", name])
                    .current_dir(&host),
                TOOL,
            )
            .map(|value| value.trim().to_owned())
        })?;
        Ok((host, search))
    }

    fn verify_lean_tools(&self, configuration: &Configuration) -> Result<VerifiedLean, String> {
        let host =
            tool_root("MERCI_LEAN_HOST")?.unwrap_or_else(|| self.workspace.root().join("proofs"));
        let pinned = configuration
            .lean_library
            .as_ref()
            .expect("validated lean library");
        let host_packages = lake_packages(&host)?;
        let library = host_packages
            .get("aeneas")
            .ok_or("the host workspace resolves no aeneas package")?
            .clone();
        if library != pinned.as_str() {
            return Err(format!(
                "host resolves aeneas {library}, configuration pins {pinned}"
            ));
        }
        let lake_env = |name: &str| {
            // elan picks the toolchain from the working directory's lean-toolchain.
            exec::output(
                Command::new("lake")
                    .args(["env", "printenv", name])
                    .current_dir(&host),
                TOOL,
            )
            .map(|value| value.trim().to_owned())
        };
        let sysroot = PathBuf::from(lake_env("LEAN_SYSROOT")?);
        let lean_path = lake_env("LEAN_PATH")?;
        let binary = sysroot.join("bin/lean");
        let version = exec::output(Command::new(&binary).arg("--version"), TOOL)?
            .trim()
            .to_owned();
        let expected = configuration.lean.as_deref().expect("validated lean");
        if !version.starts_with(&format!("Lean (version {expected},")) {
            return Err(format!(
                "found {version:?}, configuration pins Lean {expected}"
            ));
        }
        let search = verified_search_path(&host, &sysroot, &lean_path, &host_packages)?;
        let mut tools =
            BTreeMap::from([("lean".into(), version), ("lean-library".into(), library)]);
        for (name, revision) in &host_packages {
            tools.insert(format!("lean-package {name}"), revision.clone());
        }
        Ok(VerifiedLean {
            host,
            binary,
            search,
            tools,
        })
    }

    fn digests(
        &self,
        artifacts: &BTreeSet<Artifact>,
    ) -> Result<BTreeMap<Artifact, Sha256>, String> {
        artifacts
            .iter()
            .map(|artifact| {
                let digest = match artifact {
                    Artifact::Pinned(path) => *self
                        .project
                        .pin
                        .files
                        .get(path)
                        .ok_or_else(|| format!("{path} is not pinned"))?,
                    Artifact::Merci(path) => Sha256::of(
                        &read_bounded(&self.workspace.file(path))
                            .map_err(|error| error.to_string())?,
                    ),
                };
                Ok((artifact.clone(), digest))
            })
            .collect()
    }

    /// Runs one piece of evidence and returns its record.
    pub fn run(&self, evidence: &Evidence) -> Result<Record, String> {
        let owned = evidence_scratch(&self.work, evidence.id.as_str())?;
        let scratch = owned.path();
        let before = self.digests(&evidence.inputs())?;
        let mut graph = None;
        let (tools, outcome, outputs) = match &evidence.check {
            Check::Kani(kani) => {
                let (tools, outcome) = self.kani(evidence, kani, scratch)?;
                (tools, outcome, BTreeMap::new())
            }
            Check::Translation(translation) => self.translation(evidence, translation, scratch)?,
            Check::Lean(lean) => {
                let (tools, outcome) = self.lean(evidence, lean, scratch, &mut graph)?;
                (tools, outcome, BTreeMap::new())
            }
        };
        let inputs = self.digests(&evidence.inputs())?;
        if before != inputs {
            return Err(format!("an input of {} changed while it ran", evidence.id));
        }
        Ok(Record {
            schema: RECORD_SCHEMA,
            evidence: evidence.id.clone(),
            definition: self.project.definition(evidence),
            inputs,
            outputs,
            tools,
            outcome,
            graph,
        })
    }

    fn kani(
        &self,
        evidence: &Evidence,
        kani: &KaniCheck,
        scratch: &Path,
    ) -> Result<(Tools, Outcome), String> {
        let VerifiedKani { version } = self.verify_kani_tools(self.configuration(evidence))?;
        let staged = self
            .checkout
            .staged(&self.project.pin, std::slice::from_ref(&kani.file))?;
        let file = write_under(&scratch.join("stage"), &kani.file, &staged[&kani.file])?;
        let run = exec::run(
            Command::new("kani")
                .arg(&file)
                .args([
                    "--harness",
                    kani.harness.as_str(),
                    "--output-format",
                    "terse",
                    "--target-dir",
                ])
                .arg(scratch.join("target"))
                .current_dir(scratch),
            None,
            PROVE,
        )?;
        let text = run.text();
        let outcome = match kani_summary(&text) {
            Some(summary) if summary.successful && run.status.success() => Outcome::Pass {
                theorems: BTreeMap::new(),
                checks: Some(summary.checks),
            },
            Some(summary) => Outcome::Fail {
                diagnostic: Outcome::bounded(&format!(
                    "{} of {} checks failed\n{}",
                    summary.failed,
                    summary.checks,
                    tail(&text, 20)
                )),
            },
            None => Outcome::Fail {
                diagnostic: Outcome::bounded(&tail(&text, 20)),
            },
        };
        let tools = BTreeMap::from([
            ("kani".into(), version),
            ("target-pointer-width".into(), usize::BITS.to_string()),
        ]);
        Ok((tools, outcome))
    }

    fn translation(
        &self,
        evidence: &Evidence,
        translation: &TranslationCheck,
        scratch: &Path,
    ) -> Result<(Tools, Outcome, Outputs), String> {
        let VerifiedTranslation {
            driver,
            rustc,
            charon,
            aeneas,
            tools,
        } = self.verify_translation_tools(self.configuration(evidence))?;

        let stage = scratch.join("stage");
        let staged = self
            .checkout
            .staged(&self.project.pin, &translation.files)?;
        for (path, bytes) in &staged {
            write_under(&stage, path, bytes)?;
        }
        let lib = RelPath::new("src/lib.rs").expect("constant path");
        if !staged.contains_key(&lib) {
            write_under(&stage, &lib, crate_root(&translation.files)?.as_bytes())?;
        }
        let llbc = scratch.join("model.llbc");
        let mut charon_run = Command::new(&charon);
        charon_environment(&mut charon_run, &driver, &rustc);
        charon_run.args([
            "rustc",
            "--preset=aeneas",
            "--error-on-warnings",
            "--abort-on-error",
        ]);
        for start in &translation.start {
            charon_run.args(["--start-from", start.as_str()]);
        }
        charon_run
            .arg("--dest-file")
            .arg(&llbc)
            .args([
                "--",
                "--edition",
                translation.edition.as_str(),
                "--crate-name",
                translation.crate_name.as_str(),
                "--crate-type",
                "lib",
                "src/lib.rs",
            ])
            .current_dir(&stage);
        let ran = exec::run(&mut charon_run, None, TRANSLATE)?;
        if !ran.status.success() {
            return Ok((
                tools,
                Outcome::Fail {
                    diagnostic: Outcome::bounded(&tail(&ran.text(), 20)),
                },
                BTreeMap::new(),
            ));
        }
        let generated = scratch.join("lean");
        let subdir = translation.module.as_str().replace('.', "/");
        let ran = exec::run(
            Command::new(&aeneas)
                .args([
                    "-backend",
                    "lean",
                    "-split-files",
                    "-warnings-as-errors",
                    "-abort-on-error",
                    "-no-progress-bar",
                    "-dest",
                ])
                .arg(&generated)
                .args(["-subdir", &subdir])
                .arg(&llbc),
            None,
            TRANSLATE,
        )?;
        if !ran.status.success() {
            let text = ran.text();
            let outcome = aeneas_refusal(&text).map_or_else(
                || Outcome::Fail {
                    diagnostic: Outcome::bounded(&tail(&text, 20)),
                },
                |reason| Outcome::Refused {
                    diagnostic: Outcome::bounded(&reason),
                },
            );
            return Ok((tools, outcome, BTreeMap::new()));
        }

        let expected = translation
            .outputs()
            .map(|m| m.file())
            .into_iter()
            .collect();
        let outputs =
            match translation_outputs(self.workspace, &generated, &expected, self.write_generated)?
            {
                TranslationOutputs::Accepted(outputs) => outputs,
                TranslationOutputs::Rejected(diagnostic) => {
                    return Ok((tools, Outcome::Fail { diagnostic }, BTreeMap::new()));
                }
            };
        Ok((
            tools,
            Outcome::Pass {
                theorems: BTreeMap::new(),
                checks: None,
            },
            outputs,
        ))
    }

    /// Runs Lean evidence; a run that reaches the probe also fills `graph`.
    fn lean(
        &self,
        evidence: &Evidence,
        lean: &LeanCheck,
        scratch: &Path,
        graph: &mut Option<Vec<Declaration>>,
    ) -> Result<(Tools, Outcome), String> {
        let VerifiedLean {
            host,
            binary,
            search,
            tools,
        } = self.verify_lean_tools(self.configuration(evidence))?;
        let sources = self.workspace.root().join(LEAN_ROOT);
        // Producers have run: every listed module is read now. A list the
        // sources do not support fails the evidence, as the compile would;
        // sources that cannot be read stop the check.
        let names = lean
            .modules
            .iter()
            .map(module_name)
            .collect::<Result<Vec<_>, _>>()?;
        let set = match lean_closure(&sources, &names, &BTreeSet::new()) {
            Ok(set) => set,
            Err(error @ (SetError::Load(_) | SetError::Missing(_))) => {
                return Err(error.to_string());
            }
            Err(error) => {
                return Ok((
                    tools,
                    Outcome::Fail {
                        diagnostic: Outcome::bounded(&error.to_string()),
                    },
                ));
            }
        };
        if let Err(diagnostic) = require_listed_closure(&set, &names) {
            return Ok((
                tools,
                Outcome::Fail {
                    diagnostic: Outcome::bounded(&diagnostic),
                },
            ));
        }
        let external = set
            .external()
            .into_iter()
            .map(|name| name.as_str().to_owned())
            .collect();
        verify_external_imports_in_search_path(&search, &external)?;
        verify_host_builds_fresh(&host, &external)?;

        let oleans = scratch.join("oleans");
        // The listed order is a topological order of the set, so the build
        // attributes a failure as the serial loop over the list did.
        let order = names
            .iter()
            .map(|name| set.position(name))
            .collect::<Option<Vec<MemberId>>>()
            .ok_or("a listed module is not in its closure")?;
        let build = lean_build::compile(
            &set,
            &[sources.as_path()],
            &Compiler {
                lean: &binary,
                search: &search,
            },
            &oleans,
            Some(&order),
            &BuildOptions {
                jobs: lean_jobs(),
                timeout: PROVE,
                warnings_as_errors: false,
                keep_going: false,
            },
            |member, text| Messages::of(member.path(), &text),
        )
        .map_err(|error| error.to_string())?;
        let search = format!("{}:{search}", oleans.display());
        let mut sorry = Vec::new();
        for (module, id) in lean.modules.iter().zip(&order) {
            let file = set.members()[id.index()].path();
            let (kept, rejected) = match &build.units()[id.index()] {
                Unit::Compiled(kept) => (kept, false),
                Unit::Rejected(kept) => (kept, true),
                Unit::Unfinished(reason) => return Err(format!("{file}: {reason}")),
                Unit::Blocked | Unit::Skipped => {
                    return Err(format!("{file} was not compiled"));
                }
            };
            if rejected || kept.errors.is_some() {
                let diagnostic = kept.errors.clone().unwrap_or_else(|| kept.tail.clone());
                return Ok((tools, Outcome::Fail { diagnostic }));
            }
            sorry.extend(kept.sorry.iter().map(|&(line, column)| SorrySite {
                module: module.clone(),
                line,
                column,
            }));
        }

        // Axioms come from Merci's provider, not `#print axioms`: on Lean 4.31
        // the built-in one can under-count imported cyclic families.
        let (probe, first) = lean_axiom_probe(&lean.modules, &lean.theorems);
        let probe_file = scratch.join("Axioms.lean");
        fs::write(&probe_file, probe).map_err(|error| error.to_string())?;
        let ran = exec::run(
            Command::new(&binary)
                .arg("Axioms.lean")
                .env("LEAN_PATH", &search)
                .current_dir(scratch),
            None,
            PROVE,
        )?;
        let text = ran.text();
        if !ran.status.success() {
            let diagnostic = lean_messages(&text, "Axioms.lean")
                .into_iter()
                .find(|message| message.severity == wills::Severity::Error)
                .and_then(|message| {
                    let line = usize::try_from(message.line).ok()?;
                    let theorem = lean.theorems.get(line.checked_sub(first)? / 2)?;
                    Some(if (line - first).is_multiple_of(2) {
                        format!("{theorem} is not a theorem: it proves no proposition")
                    } else {
                        format!("{theorem}: {}", message.text)
                    })
                })
                .unwrap_or_else(|| tail(&text, 20));
            return Ok((
                tools,
                Outcome::Fail {
                    diagnostic: Outcome::bounded(&diagnostic),
                },
            ));
        }
        let mut axioms = lean_axioms(&text);
        let mut theorems = BTreeMap::new();
        for theorem in &lean.theorems {
            let Some(list) = axioms.remove(theorem) else {
                return Ok((
                    tools,
                    Outcome::Fail {
                        diagnostic: format!("Lean printed no axioms for {theorem}"),
                    },
                ));
            };
            if let Some(foreign) = list
                .iter()
                .find(|axiom| !AXIOM_CEILING.contains(&axiom.as_str()) && *axiom != "sorryAx")
            {
                return Ok((
                    tools,
                    Outcome::Fail {
                        diagnostic: format!("{theorem} depends on axiom {foreign}"),
                    },
                ));
            }
            theorems.insert(theorem.clone(), list);
        }
        let unfinished = lean_unfinished(&text);
        // Captured, however empty: a check of modules that define nothing
        // records an empty graph, not a missing one.
        let captured = graph.insert(lean_graph(&text)?);
        let texts = checked_sources(&sources, &lean.modules, captured)?;
        mark_provenance(captured, &texts);
        let open = !sorry.is_empty()
            || !unfinished.is_empty()
            || theorems
                .values()
                .any(|list| list.iter().any(|axiom| axiom == "sorryAx"));
        let outcome = if open {
            Outcome::Open {
                theorems,
                sorry,
                unfinished,
            }
        } else {
            Outcome::Pass {
                theorems,
                checks: None,
            }
        };
        Ok((tools, outcome))
    }
}

// Only checker verdicts belong in the evidence record. Host I/O errors propagate.
enum TranslationOutputs {
    Accepted(Outputs),
    Rejected(String),
}

fn translation_outputs(
    workspace: &Workspace,
    generated: &Path,
    expected: &BTreeSet<String>,
    write: bool,
) -> Result<TranslationOutputs, String> {
    let mut produced = BTreeSet::new();
    collect_files(generated, generated, &mut produced)?;
    if let Some(extra) = produced.difference(expected).next() {
        return Ok(TranslationOutputs::Rejected(format!(
            "unexpected output {extra}: the translation needs a hand model, which this check does not admit"
        )));
    }
    if let Some(missing) = expected.difference(&produced).next() {
        return Ok(TranslationOutputs::Rejected(format!(
            "missing translation output {missing}"
        )));
    }
    let mut outputs = BTreeMap::new();
    let mut files = BTreeMap::new();
    for file in expected {
        let bytes = read_bounded(&generated.join(file)).map_err(|error| error.to_string())?;
        let committed = RelPath::new(&format!("{LEAN_ROOT}/{file}")).map_err(|e| e.to_string())?;
        if !write
            && read_bounded(&workspace.file(&committed)).map_err(|error| error.to_string())?
                != bytes
        {
            return Ok(TranslationOutputs::Rejected(format!(
                "regeneration differs from committed {committed}; rerun with --write-generated after review"
            )));
        }
        outputs.insert(Artifact::Merci(committed), Sha256::of(&bytes));
        files.insert(PathBuf::from(format!("{LEAN_ROOT}/{file}")), bytes);
    }
    if write {
        let batch = files
            .iter()
            .map(|(path, bytes)| (path.clone(), bytes.as_slice()))
            .collect();
        merci::capture::publish_lean_set(workspace.root(), &batch).map_err(|e| e.to_string())?;
    }
    Ok(TranslationOutputs::Accepted(outputs))
}

fn collect_files(base: &Path, dir: &Path, into: &mut BTreeSet<String>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))? {
        let path = entry.map_err(|error| error.to_string())?.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if !meta.is_dir() && !meta.is_file() {
            return Err(format!("non-plain output {}", path.display()));
        }
        if meta.is_dir() {
            collect_files(base, &path, into)?;
        } else {
            let relative = path.strip_prefix(base).map_err(|error| error.to_string())?;
            into.insert(relative.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
}

/// A crate root that declares the staged files as modules. A staged file
/// declares its own children, so only modules without a file are written
/// inline. `src/a/b.rs` alone becomes `pub mod a { pub mod b; }`.
pub fn crate_root(files: &[RelPath]) -> Result<String, String> {
    #[derive(Default)]
    struct Node {
        file: bool,
        children: BTreeMap<String, Node>,
    }
    let mut root = Node::default();
    for file in files {
        let mut segments: Vec<&str> = file.components().collect();
        if segments.first() != Some(&"src") {
            return Err(format!("{file} is not under src/"));
        }
        segments.remove(0);
        let last = segments.pop().ok_or("empty module path")?;
        let leaf = last
            .strip_suffix(".rs")
            .ok_or_else(|| format!("{file} is not a Rust file"))?;
        if leaf != "mod" {
            segments.push(leaf);
        }
        let mut node = &mut root;
        for segment in segments {
            node = node.children.entry(segment.to_owned()).or_default();
        }
        node.file = true;
    }
    fn render(node: &Node, depth: usize, out: &mut String) {
        for (name, child) in &node.children {
            let indent = "    ".repeat(depth);
            if child.file {
                out.push_str(&format!("{indent}pub mod {name};\n"));
            } else {
                out.push_str(&format!("{indent}pub mod {name} {{\n"));
                render(child, depth + 1, out);
                out.push_str(&format!("{indent}}}\n"));
            }
        }
    }
    let mut out = String::from("// Generated by merci: declares the staged files as modules.\n");
    render(&root, 0, &mut out);
    Ok(out)
}

/// Package name and revision for every package a Lake workspace resolves.
fn lake_packages(workspace: &Path) -> Result<BTreeMap<String, String>, String> {
    let path = workspace.join("lake-manifest.json");
    let manifest: serde_json::Value =
        serde_json::from_slice(&read_bounded(&path).map_err(|error| error.to_string())?)
            .map_err(|error| format!("{}: {error}", path.display()))?;
    manifest["packages"]
        .as_array()
        .ok_or_else(|| format!("{}: no packages", path.display()))?
        .iter()
        .map(|package| {
            let name = package["name"].as_str();
            let revision = package["rev"].as_str();
            name.zip(revision)
                .map(|(name, revision)| (name.to_owned(), revision.to_owned()))
                .ok_or_else(|| format!("{}: a package lacks a name or rev", path.display()))
        })
        .collect()
}

/// The host's Lean search path, reduced to Lean's own library and the
/// packages the pinned Aeneas commit determines, each verified.
///
/// The host's own build output is dropped, so Merci's Lean cannot import the
/// host project's modules. Every remaining package must be a clean Git
/// checkout at the revision the host manifest names, and the host must name
/// the same revisions as the pinned Aeneas commit's own manifest. The Lean
/// version check covers Lean's own library.
fn verified_search_path(
    host: &Path,
    sysroot: &Path,
    lean_path: &str,
    host_packages: &BTreeMap<String, String>,
) -> Result<String, String> {
    let canonical = |path: &Path| fs::canonicalize(path).unwrap_or_else(|_| path.to_owned());
    let host_build = canonical(&host.join(".lake/build"));
    let sysroot = canonical(sysroot);
    let mut kept = Vec::new();
    let mut aeneas_manifest = None;
    for entry in lean_path.split(':').filter(|entry| !entry.is_empty()) {
        let path = canonical(Path::new(entry));
        if path.starts_with(&host_build) {
            continue;
        }
        if path.starts_with(&sysroot) {
            kept.push(entry.to_owned());
            continue;
        }
        let root = entry
            .strip_suffix("/.lake/build/lib/lean")
            .ok_or_else(|| format!("unexpected Lean search path entry {entry}"))?;
        let name = root
            .rsplit_once("/packages/")
            .map(|(_, rest)| rest.split('/').next().unwrap_or(rest))
            .ok_or_else(|| format!("{entry} is not under a Lake packages directory"))?;
        let expected = host_packages
            .get(name)
            .ok_or_else(|| format!("{entry} is not a package the host manifest names"))?;
        let head = exec::output(
            Command::new("git")
                .env("GIT_NO_REPLACE_OBJECTS", "1")
                .args(["-C", root, "rev-parse", "HEAD"]),
            TOOL,
        )?;
        if head.trim() != expected {
            return Err(format!(
                "package {name} is at {}, the host manifest names {expected}",
                head.trim()
            ));
        }
        let status = exec::output(
            Command::new("git")
                .env("GIT_NO_REPLACE_OBJECTS", "1")
                .args(["-C", root, "status", "--porcelain", "--untracked-files=no"]),
            TOOL,
        )?;
        if !status.trim().is_empty() {
            return Err(format!("package {name} has local modifications in {root}"));
        }
        // An untracked or ignored module could be built and imported although
        // the pinned tree lacks it.
        let extra = exec::output(
            Command::new("git")
                .env("GIT_NO_REPLACE_OBJECTS", "1")
                .args(["-C", root, "ls-files", "--others", "--", "*.lean"]),
            TOOL,
        )?;
        if let Some(file) = extra.lines().next() {
            return Err(format!(
                "package {name} has a Lean file outside its pinned tree: {root}/{file}"
            ));
        }
        if name == "aeneas" {
            aeneas_manifest = Some(lake_packages(Path::new(root))?);
        }
        kept.push(entry.to_owned());
    }
    let aeneas_manifest = aeneas_manifest.ok_or("aeneas is not on the host's Lean search path")?;
    for (name, revision) in host_packages {
        if name != "aeneas" && aeneas_manifest.get(name) != Some(revision) {
            return Err(format!(
                "host resolves {name} {revision}; the pinned Aeneas commit names {:?}",
                aeneas_manifest.get(name)
            ));
        }
    }
    Ok(kept.join(":"))
}

/// The source of every checked module, those that define nothing included,
/// and of every module the graph names.
fn checked_sources(
    sources: &Path,
    modules: &[LeanModule],
    graph: &[Declaration],
) -> Result<BTreeMap<LeanModule, String>, String> {
    let mut texts = BTreeMap::new();
    for module in modules.iter().chain(graph.iter().map(|node| &node.module)) {
        if !texts.contains_key(module) {
            let file = sources.join(module.file());
            let bytes = read_bounded(&file).map_err(|error| error.to_string())?;
            let text =
                String::from_utf8(bytes).map_err(|_| format!("{}: not UTF-8", file.display()))?;
            texts.insert(module.clone(), text);
        }
    }
    Ok(texts)
}

/// Marks each declaration derived when its module's source never spells its
/// name, and mentioned when the checked sources name it beyond that. Every
/// source counts: a tactic or an `attribute` line in one module can name a
/// declaration of another. `texts` holds every module the graph names.
fn mark_provenance(graph: &mut [Declaration], texts: &BTreeMap<LeanModule, String>) {
    let words: BTreeMap<&LeanModule, BTreeSet<&str>> = texts
        .iter()
        .map(|(module, text)| (module, source_words(text)))
        .collect();
    let counts = word_counts(texts.values().map(String::as_str));
    for node in graph {
        let written = written_in(&node.name, &words[&node.module]);
        node.derived = !written;
        node.mentioned = written && mentioned_in(&node.name, &counts);
    }
}

/// What a Lean check keeps of one module's output, read as soon as its
/// process ends: its errors, the tail shown when it fails naming none, and
/// where it uses `sorry`. Diagnostics are bounded as a record bounds them.
struct Messages {
    errors: Option<String>,
    tail: String,
    sorry: Vec<(u32, u32)>,
}

impl Messages {
    fn of(file: &str, text: &str) -> Self {
        let messages = lean_messages(text, file);
        let errors: Vec<String> = messages
            .iter()
            .filter(|message| message.severity == wills::Severity::Error)
            .map(|message| {
                format!(
                    "{file}:{}:{}: {}",
                    message.line, message.column, message.text
                )
            })
            .collect();
        Self {
            errors: (!errors.is_empty()).then(|| Outcome::bounded(&errors.join("\n"))),
            tail: Outcome::bounded(&tail(text, 20)),
            sorry: messages
                .iter()
                .filter(|message| message.is_sorry())
                .map(|message| (message.line, message.column))
                .collect(),
        }
    }
}

/// Lean processes one evidence compiles at once: each may load Mathlib.
fn lean_jobs() -> NonZeroUsize {
    const MOST: NonZeroUsize = NonZeroUsize::new(4).expect("four is not zero");
    std::thread::available_parallelism().map_or(NonZeroUsize::MIN, |found| found.min(MOST))
}

fn module_name(module: &LeanModule) -> Result<ModuleName, String> {
    ModuleName::new(module.as_str()).map_err(|error| format!("{}: {error}", module.as_str()))
}

/// The import closure of `modules` below the Lean root, read through the one
/// header grammar. A module in `pending` is a selected producer's output: the
/// check provides it, unread until the producer runs.
fn lean_closure(
    sources: &Path,
    modules: &[ModuleName],
    pending: &BTreeSet<ModuleName>,
) -> Result<ModuleSet, SetError> {
    // Before a first generation there may be no Lean root yet: then only
    // pending modules can be listed, and they are checked against each other.
    if !sources.exists() && modules.iter().all(|module| pending.contains(module)) {
        return SourceRoots::<HostFiles>::index(&[])?.close(modules, pending);
    }
    let files = HostFiles::open(sources)?;
    SourceRoots::index(&[(LEAN_ROOT, &files)])?.close(modules, pending)
}

/// Refuses a module list that is not the closure it checks, each module
/// after the modules it imports. The check compiles exactly the listed
/// modules, in order, ahead of the search path: an unlisted or later import
/// would not be compiled from the pinned sources.
fn require_listed_closure(set: &ModuleSet, modules: &[ModuleName]) -> Result<(), String> {
    let listed: BTreeMap<&ModuleName, usize> = modules
        .iter()
        .enumerate()
        .map(|(at, module)| (module, at))
        .collect();
    for member in set.members() {
        // An unlisted member is reported at the listed member importing it.
        let Some(&at) = listed.get(member.name()) else {
            continue;
        };
        let imports = member
            .imports()
            .iter()
            .filter_map(|id| set.member(*id).map(|import| import.name()))
            .chain(member.deferred());
        for import in imports {
            match listed.get(import) {
                None => {
                    return Err(format!(
                        "{} imports {}, which `modules` does not list",
                        member.name().quoted(),
                        import.quoted()
                    ));
                }
                Some(&before) if before > at => {
                    return Err(format!(
                        "`modules` lists {} before its import {}",
                        member.name().quoted(),
                        import.quoted()
                    ));
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn shared_work_preserves_preexisting_and_active_directories() {
        let base = merci::capture::toolchain::ScratchDir::create("collision", false).unwrap();
        let old = base.path().join(format!("proof.{}", std::process::id()));
        fs::create_dir(&old).unwrap();
        fs::write(old.join("input"), b"original").unwrap();
        let first = evidence_scratch(base.path(), "proof").unwrap();
        fs::write(first.path().join("input"), b"running").unwrap();
        let second = evidence_scratch(base.path(), "proof").unwrap();
        assert_ne!(first.path(), second.path());
        drop(second);
        assert_eq!(fs::read(first.path().join("input")).unwrap(), b"running");
        assert_eq!(fs::read(old.join("input")).unwrap(), b"original");
    }

    use super::*;

    fn paths(files: &[&str]) -> Vec<RelPath> {
        files
            .iter()
            .map(|file| RelPath::new(file).unwrap())
            .collect()
    }

    #[test]
    fn translation_selects_only_the_verified_driver() {
        let mut cmd = Command::new("charon");
        cmd.env("CHARON_DRIVER", "other")
            .env("RUSTC_WRAPPER", "other")
            .env("CHARON_TOOLCHAIN_IS_IN_PATH", "1");
        charon_environment(
            &mut cmd,
            Path::new("/verified/charon-driver"),
            "nightly-test",
        );
        let selected = cmd
            .get_envs()
            .filter_map(|(k, v)| v.map(|v| (k.to_string_lossy(), v.to_string_lossy())))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(selected["CHARON_DRIVER"], "/verified/charon-driver");
        assert_eq!(selected["RUSTUP_TOOLCHAIN"], "nightly-test");
        assert!(!selected.contains_key("RUSTC_WRAPPER"));
        assert!(!selected.contains_key("CHARON_TOOLCHAIN_IS_IN_PATH"));
    }

    #[test]
    fn missing_second_module_leaves_previous_translation_intact() {
        let scratch = merci::capture::toolchain::ScratchDir::create("translation", false).unwrap();
        let root = scratch.path();
        for dir in ["projects", "lean/A", "generated/A"] {
            fs::create_dir_all(root.join(dir)).unwrap();
        }
        let workspace = Workspace::open(root).unwrap();
        let generated = root.join("generated");
        let expected = BTreeSet::from(["A/Types.lean".to_owned(), "A/Funs.lean".to_owned()]);
        fs::write(generated.join("A/Types.lean"), "new types").unwrap();
        let target = root.join("lean/A/Types.lean");
        fs::write(&target, "old types").unwrap();
        let publish = || translation_outputs(&workspace, &generated, &expected, true).unwrap();
        assert!(
            matches!(publish(),TranslationOutputs::Rejected(message) if message.contains("missing translation output A/Funs.lean"))
        );
        assert_eq!(fs::read(&target).unwrap(), b"old types");
        fs::write(generated.join("A/Funs.lean"), "new funs").unwrap();
        assert!(matches!(publish(),TranslationOutputs::Accepted(outputs) if outputs.len()==2));
        assert_eq!(fs::read(&target).unwrap(), b"new types");
        fs::remove_file(&target).unwrap();
        fs::create_dir(&target).unwrap();
        let Err(error) = translation_outputs(&workspace, &generated, &expected, false) else {
            panic!("host failure became a verdict")
        };
        assert!(error.contains("Types.lean"));
    }

    #[test]
    fn a_nested_file_alone_gets_inline_ancestors() {
        let root = crate_root(&paths(&["src/correspondence/budget.rs"])).unwrap();
        assert!(
            root.ends_with("pub mod correspondence {\n    pub mod budget;\n}\n"),
            "{root}"
        );
    }

    #[test]
    fn a_staged_parent_declares_its_own_children() {
        let root = crate_root(&paths(&[
            "src/correspondence.rs",
            "src/correspondence/budget.rs",
        ]))
        .unwrap();
        assert!(root.ends_with("\npub mod correspondence;\n"), "{root}");
        let root = crate_root(&paths(&["src/a/mod.rs", "src/a/b.rs"])).unwrap();
        assert!(root.ends_with("\npub mod a;\n"), "{root}");
    }

    fn temporary(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("merci-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn a_checked_module_that_defines_nothing_still_names_what_it_tags() {
        let root = temporary("provenance");
        fs::create_dir_all(root.join("Merci")).unwrap();
        fs::write(
            root.join("Merci/A.lean"),
            "namespace Merci.A\ntheorem helper : True := trivial\nend Merci.A\n",
        )
        .unwrap();
        fs::write(
            root.join("Merci/B.lean"),
            "import Merci.A\nattribute [simp] Merci.A.helper\n",
        )
        .unwrap();
        let (a, b) = (
            LeanModule::new("Merci.A").unwrap(),
            LeanModule::new("Merci.B").unwrap(),
        );
        let helper = || {
            vec![Declaration {
                name: "Merci.A.helper".into(),
                module: a.clone(),
                uses: Vec::new(),
                reaches: Vec::new(),
                derived: false,
                mentioned: false,
            }]
        };
        // B defines no declaration, so the graph never names it.
        let mut graph = helper();
        let texts = checked_sources(&root, &[a.clone(), b], &graph).unwrap();
        mark_provenance(&mut graph, &texts);
        assert!(!graph[0].derived && graph[0].mentioned);
        let mut graph = helper();
        let texts = checked_sources(&root, std::slice::from_ref(&a), &graph).unwrap();
        mark_provenance(&mut graph, &texts);
        assert!(!graph[0].derived && !graph[0].mentioned);
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn an_unused_escaped_identifier_is_recorded_as_written() {
        let module = LeanModule::new("Merci.A").unwrap();
        let mut graph = vec![Declaration {
            name: "Merci.A.«helper-name»".into(),
            module: module.clone(),
            uses: Vec::new(),
            reaches: Vec::new(),
            derived: true,
            mentioned: true,
        }];
        let texts = BTreeMap::from([(
            module,
            "namespace Merci.A\ndef «helper-name» : Nat := 0\nend Merci.A\n".to_owned(),
        )]);
        mark_provenance(&mut graph, &texts);
        assert!(!graph[0].derived && !graph[0].mentioned);
    }

    #[test]
    fn a_tail_keeps_the_last_lines_that_say_something() {
        let many = "x\n\n".repeat(100_000);
        assert_eq!(tail(&format!("{many}one\n  \ntwo\n"), 3), "x\none\ntwo");
        assert_eq!(tail("", 20), "");
        assert_eq!(tail("only", 20), "only");
    }

    #[test]
    fn lean_modules_are_listed_as_their_closure_in_import_order() {
        let root = temporary("imports");
        fs::create_dir_all(root.join("Merci")).unwrap();
        fs::write(
            root.join("Merci/A.lean"),
            "import Merci.B\nimport Batteries.Data.List.Perm\nimport Foo.Bar\n-- import Not.This\ndef x := 1\n",
        )
        .unwrap();
        fs::write(root.join("Merci/B.lean"), "import Aeneas\n").unwrap();
        let names = |listed: &[&str]| -> Vec<ModuleName> {
            listed
                .iter()
                .map(|name| ModuleName::new(name).unwrap())
                .collect()
        };
        let listed = |modules: &[&str]| {
            let modules = names(modules);
            lean_closure(&root, &modules, &BTreeSet::new())
                .map_err(|error| error.to_string())
                .and_then(|set| require_listed_closure(&set, &modules).map(|()| set))
        };
        let set = listed(&["Merci.B", "Merci.A"]).unwrap();
        let found: Vec<&str> = set.external().into_iter().map(ModuleName::as_str).collect();
        assert_eq!(found, ["Aeneas", "Batteries.Data.List.Perm", "Foo.Bar"]);
        let unlisted = listed(&["Merci.A"]).unwrap_err();
        assert!(
            unlisted.contains("which `modules` does not list"),
            "{unlisted}"
        );
        let early = listed(&["Merci.A", "Merci.B"]).unwrap_err();
        assert!(early.contains("before its import"), "{early}");
        // A producer's pending output orders its importers, unread.
        let pending = BTreeSet::from([ModuleName::new("Merci.B").unwrap()]);
        fs::write(root.join("Merci/B.lean"), [0xff]).unwrap();
        let modules = names(&["Merci.B", "Merci.A"]);
        let set = lean_closure(&root, &modules, &pending).unwrap();
        require_listed_closure(&set, &modules).unwrap();
        assert!(require_listed_closure(&set, &names(&["Merci.A", "Merci.B"])).is_err());
        // A producer's output is spelled once, even before the Lean root
        // exists, and never like a file of another spelling.
        let generated = BTreeSet::from([ModuleName::new("Merci.Gen").unwrap()]);
        let listed_generated = names(&["Merci.Gen"]);
        assert!(lean_closure(&root.join("absent"), &listed_generated, &generated).is_ok());
        fs::write(root.join("Merci/GEN.lean"), "").unwrap();
        assert!(matches!(
            lean_closure(&root, &listed_generated, &generated),
            Err(SetError::Alias(..))
        ));
        fs::remove_file(root.join("Merci/GEN.lean")).unwrap();
        // A Merci import no file provides, and a header Lean refuses, fail
        // before any tool runs.
        fs::write(root.join("Merci/B.lean"), "import Merci.Gone\n").unwrap();
        assert!(
            listed(&["Merci.B"])
                .unwrap_err()
                .contains("no source root provides")
        );
        fs::write(root.join("Merci/B.lean"), "public import Aeneas\n").unwrap();
        assert!(listed(&["Merci.B"]).is_err());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn the_search_path_admits_only_named_packages() {
        let root = temporary("search");
        let (host, sysroot) = (root.join("host"), root.join("sys"));
        fs::create_dir_all(host.join(".lake/build/lib/lean")).unwrap();
        fs::create_dir_all(sysroot.join("lib/lean")).unwrap();
        let packages = BTreeMap::from([("aeneas".to_owned(), "1".repeat(40))]);
        let entry = |path: &Path| path.display().to_string();
        let base = format!(
            "{}:{}",
            entry(&host.join(".lake/build/lib/lean")),
            entry(&sysroot.join("lib/lean"))
        );
        let stray = verified_search_path(
            &host,
            &sysroot,
            &format!("{base}:/elsewhere/lib"),
            &packages,
        )
        .unwrap_err();
        assert!(
            stray.contains("unexpected Lean search path entry"),
            "{stray}"
        );
        let ghost = format!("{base}:/x/packages/ghost/.lake/build/lib/lean");
        let ghost = verified_search_path(&host, &sysroot, &ghost, &packages).unwrap_err();
        assert!(
            ghost.contains("not a package the host manifest names"),
            "{ghost}"
        );
        let missing = verified_search_path(&host, &sysroot, &base, &packages).unwrap_err();
        assert!(missing.contains("aeneas is not on the host"), "{missing}");
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn refuses_files_outside_src() {
        assert!(crate_root(&paths(&["tests/a.rs"])).is_err());
        assert!(crate_root(&paths(&["src/a.txt"])).is_err());
    }

    #[test]
    fn merge_batch_pins_handles_disjoint_partial_and_conflicting_axes() {
        let project = Project::new(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "lean-a"
lean = "4.31.0"
lean-library = "1111111111111111111111111111111111111111"
charon = { commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444" }

[[configuration]]
id = "lean-b"
lean = "4.30.0"
lean-library = "1111111111111111111111111111111111111111"

[[configuration]]
id = "tr-full"
aeneas = { commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", sha256 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }
charon = { commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-06-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }
pointer-width = 64

[[configuration]]
id = "tr-conflict"
aeneas = { commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", sha256 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }
charon = { commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-07-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }
pointer-width = 64

[[configuration]]
id = "kani-64"
kani = "0.62.0"
pointer-width = 64

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-lean-a"
summary = "lean a"
configuration = "lean-a"
checker = "lean"
modules = ["Merci.A"]
theorems = ["Merci.A.t"]

[[evidence]]
id = "ev-lean-b"
summary = "lean b"
configuration = "lean-b"
checker = "lean"
modules = ["Merci.B"]
theorems = ["Merci.B.t"]

[[evidence]]
id = "ev-tr"
summary = "tr"
configuration = "tr-full"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo"

[[evidence]]
id = "ev-tr-conflict"
summary = "tr conflict"
configuration = "tr-conflict"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo2"

[[evidence]]
id = "ev-kani"
summary = "kani"
configuration = "kani-64"
checker = "kani"
file = "src/lib.rs"
harness = "check"
"#,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"2222222222222222222222222222222222222222","files":{"src/lib.rs":"3333333333333333333333333333333333333333333333333333333333333333"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let lean_a = project
            .evidence_item(&wills::EvidenceId::new("ev-lean-a").unwrap())
            .unwrap();
        let lean_b = project
            .evidence_item(&wills::EvidenceId::new("ev-lean-b").unwrap())
            .unwrap();
        let tr = project
            .evidence_item(&wills::EvidenceId::new("ev-tr").unwrap())
            .unwrap();
        let tr_conflict = project
            .evidence_item(&wills::EvidenceId::new("ev-tr-conflict").unwrap())
            .unwrap();
        let kani = project
            .evidence_item(&wills::EvidenceId::new("ev-kani").unwrap())
            .unwrap();

        // Partial Charon pin on lean-a merges cleanly with complete Charon pin on tr-full.
        let merged = merge_batch_pins(&project, &[lean_a, tr, kani]).unwrap();
        let charon = merged.charon.expect("merged charon pin");
        assert_eq!(charon.rustc.as_deref(), Some("nightly-2026-06-01"));
        assert!(charon.driver_sha256.is_some());
        assert_eq!(merged.kani.as_deref(), Some("0.62.0"));

        let lean_conflict = merge_batch_pins(&project, &[lean_a, lean_b]).unwrap_err();
        assert!(
            lean_conflict.contains("incompatible lean pins"),
            "{lean_conflict}"
        );
        let rustc_conflict = merge_batch_pins(&project, &[tr, tr_conflict]).unwrap_err();
        assert!(
            rustc_conflict.contains("incompatible charon.rustc pins"),
            "{rustc_conflict}"
        );
    }

    #[test]
    fn preflight_verifies_supplemental_kani_pin_on_translation_only_batch() {
        let root = std::env::temp_dir().join(format!("wills-preflight-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("projects")).unwrap();
        let workspace = Workspace::open(&root).unwrap();
        let manifest = format!(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "tr-plus-kani"
aeneas = {{ commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", sha256 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }}
charon = {{ commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-06-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }}
kani = "0.0.0-invalid-supplemental-pin"
pointer-width = {}

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-tr"
summary = "tr"
configuration = "tr-plus-kani"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo"
"#,
            usize::BITS
        );
        let project = Project::new(
            &manifest,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"2222222222222222222222222222222222222222","files":{"src/lib.rs":"3333333333333333333333333333333333333333333333333333333333333333"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let checkout_dir = root.join("checkout");
        fs::create_dir_all(&checkout_dir).unwrap();
        let status = Command::new("git")
            .args(["init", "-q"])
            .arg(&checkout_dir)
            .status()
            .unwrap();
        assert!(status.success());
        let checkout = Checkout::open(&checkout_dir).unwrap();
        let context = Context {
            workspace: &workspace,
            project: &project,
            checkout: &checkout,
            work: root.join("work/demo"),
            write_generated: true,
        };
        let tr = project
            .evidence_item(&wills::EvidenceId::new("ev-tr").unwrap())
            .unwrap();
        let err = context.preflight(&[tr]).unwrap_err();
        assert!(err.contains("preflight kani"), "{err}");
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn lean_library_only_pin_verifies_resolved_aeneas_package_checkout() {
        let root = temporary("lean-lib-only");
        let host = root.join("host");
        let sysroot = root.join("sysroot");
        let aeneas_pkg = host.join(".lake/packages/aeneas");
        let aeneas_lib = aeneas_pkg.join(".lake/build/lib/lean");
        fs::create_dir_all(&aeneas_lib).unwrap();
        fs::create_dir_all(sysroot.join("lib/lean")).unwrap();

        // Initialize a real git checkout for aeneas at some actual commit,
        // while lake-manifest.json and the translation config pin a DIFFERENT rev.
        let run_git = |args: &[&str]| {
            let status = Command::new("git")
                .current_dir(&aeneas_pkg)
                .env("GIT_AUTHOR_NAME", "test")
                .env("GIT_AUTHOR_EMAIL", "test@example.invalid")
                .env("GIT_COMMITTER_NAME", "test")
                .env("GIT_COMMITTER_EMAIL", "test@example.invalid")
                .args(args)
                .status()
                .unwrap();
            assert!(status.success(), "git {:?} failed", args);
        };
        run_git(&["init", "-q"]);
        fs::write(aeneas_pkg.join("lake-manifest.json"), r#"{"packages":[]}"#).unwrap();
        run_git(&["add", "lake-manifest.json"]);
        run_git(&["commit", "-q", "-m", "init"]);

        let pinned_rev = "1".repeat(40);
        fs::write(
            host.join("lake-manifest.json"),
            format!(r#"{{"packages":[{{"name":"aeneas","rev":"{pinned_rev}"}}]}}"#),
        )
        .unwrap();

        let manifest = format!(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "tr-with-lean-lib"
aeneas = {{ commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", sha256 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }}
charon = {{ commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-06-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }}
lean-library = "{pinned_rev}"
pointer-width = {}

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-tr"
summary = "tr"
configuration = "tr-with-lean-lib"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo"
"#,
            usize::BITS
        );
        let project = Project::new(
            &manifest,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"2222222222222222222222222222222222222222","files":{"src/lib.rs":"3333333333333333333333333333333333333333333333333333333333333333"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let tr = project
            .evidence_item(&wills::EvidenceId::new("ev-tr").unwrap())
            .unwrap();
        let union = merge_batch_pins(&project, &[tr]).unwrap();
        assert!(union.lean.is_none());
        assert_eq!(
            union.lean_library.as_ref().map(Revision::as_str),
            Some(pinned_rev.as_str())
        );
        let lean_path = format!(
            "{}:{}",
            sysroot.join("lib/lean").display(),
            aeneas_lib.display()
        );
        let err = verify_lean_union_with(
            &host,
            union.lean.as_deref(),
            union.lean_library.as_ref(),
            |var| match var {
                "LEAN_SYSROOT" => Ok(sysroot.display().to_string()),
                "LEAN_PATH" => Ok(lean_path.clone()),
                other => Err(format!("unexpected env {other}")),
            },
        )
        .unwrap_err();
        assert!(
            err.contains("package aeneas is at") && err.contains("the host manifest names"),
            "{err}"
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn hash_regular_executable_rejects_non_executable_fifo_and_oversized_files() {
        let root = temporary("tool-hash");
        fs::create_dir_all(&root).unwrap();
        let regular = root.join("tool-bin");
        fs::write(&regular, b"0123456789").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            // Bytes match, but missing execute bit must be rejected before preflight passes.
            fs::set_permissions(&regular, fs::Permissions::from_mode(0o644)).unwrap();
            let no_exec = hash_regular_executable_bounded(&regular, 10).unwrap_err();
            assert!(no_exec.contains("not executable"), "{no_exec}");
            fs::set_permissions(&regular, fs::Permissions::from_mode(0o755)).unwrap();
        }
        assert_eq!(
            hash_regular_executable_bounded(&regular, 10).unwrap(),
            Sha256::of(b"0123456789")
        );
        let too_big = hash_regular_executable_bounded(&regular, 5).unwrap_err();
        assert!(too_big.contains("exceeding limit 5"), "{too_big}");

        #[cfg(unix)]
        {
            let fifo = root.join("tool-fifo");
            let status = Command::new("mkfifo").arg(&fifo).status().unwrap();
            assert!(status.success());
            let err = hash_regular_executable(&fifo).unwrap_err();
            assert!(err.contains("refusing non-regular tool binary"), "{err}");
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn preflight_rejects_stale_host_builds_before_mixed_batch_publication() {
        let root = temporary("stale-host-build");
        let host = root.join("host");
        let lean_root = root.join("merci/lean");
        fs::create_dir_all(lean_root.join("Merci/Demo")).unwrap();
        fs::create_dir_all(&host).unwrap();
        fs::write(
            lean_root.join("Merci/Demo/Types.lean"),
            "import Aeneas\nnamespace Merci.Demo\nend Merci.Demo\n",
        )
        .unwrap();
        fs::write(
            lean_root.join("Merci/Demo/Proof.lean"),
            "import Merci.Demo.Types\nimport Aeneas\n",
        )
        .unwrap();

        let manifest = format!(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "tr"
aeneas = {{ commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", sha256 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }}
charon = {{ commit = "3333333333333333333333333333333333333333", sha256 = "4444444444444444444444444444444444444444444444444444444444444444", rustc = "nightly-2026-06-01", driver-sha256 = "5555555555555555555555555555555555555555555555555555555555555555" }}
pointer-width = {}

[[configuration]]
id = "lean"
lean = "4.31.0"
lean-library = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-tr"
summary = "translate"
configuration = "tr"
checker = "translation"
crate = "demo"
edition = "2021"
files = ["src/lib.rs"]
start = ["crate::f"]
module = "Merci.Demo"

[[evidence]]
id = "ev-lean"
summary = "prove"
configuration = "lean"
checker = "lean"
modules = ["Merci.Demo.Types", "Merci.Demo.Funs", "Merci.Demo.Proof"]
theorems = ["Merci.Demo.Proof.t"]
"#,
            usize::BITS
        );
        let project = Project::new(
            &manifest,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"2222222222222222222222222222222222222222","files":{"src/lib.rs":"3333333333333333333333333333333333333333333333333333333333333333"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let tr = project
            .evidence_item(&wills::EvidenceId::new("ev-tr").unwrap())
            .unwrap();
        let lean = project
            .evidence_item(&wills::EvidenceId::new("ev-lean").unwrap())
            .unwrap();

        // Case 1: comparison mode with a missing generated destination (Funs.lean
        // does not exist yet): preflight must NOT abort on the missing destination
        // file so the producer can run, record the mismatch, and skip its consumer.
        let external = preflight_lean_external_imports(&lean_root, &[tr, lean], true).unwrap();
        assert_eq!(external, BTreeSet::from(["Aeneas".to_owned()]));
        let err = verify_host_builds_fresh_with(&host, &external, |_host, modules| {
            assert!(modules.contains("Aeneas"));
            Ok(Some("Aeneas.olean is out of date".to_owned()))
        })
        .unwrap_err();
        assert!(
            err.contains("are not up to date with their sources") && err.contains("Aeneas"),
            "{err}"
        );

        // Case 2: replacing invalid UTF-8 bytes at existing generated destinations
        // must not fail preflight, and preflight still requires Aeneas freshness.
        fs::write(lean_root.join("Merci/Demo/Types.lean"), [0xff, 0xfe, 0x00]).unwrap();
        fs::write(lean_root.join("Merci/Demo/Funs.lean"), [0x80, 0x81]).unwrap();
        fs::write(
            lean_root.join("Merci/Demo/Proof.lean"),
            "import Merci.Demo.Funs\n",
        )
        .unwrap();
        let external_invalid =
            preflight_lean_external_imports(&lean_root, &[tr, lean], true).unwrap();
        assert_eq!(external_invalid, BTreeSet::from(["Aeneas".to_owned()]));

        // Case 3: host-only module (`import Wills`) whose .olean lives only in
        // host/.lake/build/lib/lean (stripped from verified search path) is refused
        // during preflight even if present in the host build directory.
        let sysroot = root.join("sysroot");
        let aeneas_lib = host.join(".lake/packages/aeneas/.lake/build/lib/lean");
        let host_own_lib = host.join(".lake/build/lib/lean");
        fs::create_dir_all(sysroot.join("lib/lean")).unwrap();
        fs::create_dir_all(&aeneas_lib).unwrap();
        fs::create_dir_all(&host_own_lib).unwrap();
        fs::write(aeneas_lib.join("Aeneas.olean"), b"aeneas-olean").unwrap();
        fs::write(host_own_lib.join("Wills.olean"), b"host-only-olean").unwrap();
        let filtered_search = format!(
            "{}:{}",
            sysroot.join("lib/lean").display(),
            aeneas_lib.display()
        );
        verify_external_imports_in_search_path(
            &filtered_search,
            &BTreeSet::from(["Aeneas".to_owned()]),
        )
        .unwrap();
        let host_only_err = verify_external_imports_in_search_path(
            &filtered_search,
            &BTreeSet::from(["Aeneas".to_owned(), "Wills".to_owned()]),
        )
        .unwrap_err();
        assert!(
            host_only_err.contains("imported module Wills is not available"),
            "{host_only_err}"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn preflight_allows_lean_only_configuration_with_non_host_pointer_width() {
        let root = temporary("lean-pointer-width");
        let ws_root = root.join("merci");
        let checkout_dir = root.join("checkout");
        fs::create_dir_all(ws_root.join("projects/demo")).unwrap();
        fs::create_dir_all(&checkout_dir).unwrap();
        let status = Command::new("git")
            .args(["init", "-q"])
            .arg(&checkout_dir)
            .status()
            .unwrap();
        assert!(status.success());

        let other_width = if usize::BITS == 64 { 32 } else { 64 };
        let manifest = format!(
            r#"
[project]
id = "demo"
name = "demo"
summary = "demo"
origin = "https://example.invalid/demo"
visibility = "public"

[[configuration]]
id = "lean-other-width"
lean = "4.31.0"
lean-library = "1111111111111111111111111111111111111111"
pointer-width = {other_width}

[[component]]
id = "c"
kind = "module"
item = "demo"
file = "src/lib.rs"

[[evidence]]
id = "ev-lean"
summary = "prove model for other pointer width"
configuration = "lean-other-width"
checker = "lean"
modules = ["Merci.Demo.Types"]
theorems = ["Merci.Demo.Types.t"]
"#
        );
        let project = Project::new(
            &manifest,
            wills::Pin::from_json(
                r#"{"project":"demo","origin":"https://example.invalid/demo","revision":"2222222222222222222222222222222222222222","files":{"src/lib.rs":"3333333333333333333333333333333333333333333333333333333333333333"}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let workspace = Workspace::open(&ws_root).unwrap();
        let checkout = Checkout::open(&checkout_dir).unwrap();
        let context = Context {
            workspace: &workspace,
            project: &project,
            checkout: &checkout,
            work: root.join("work/demo"),
            write_generated: false,
        };
        let lean_ev = project
            .evidence_item(&wills::EvidenceId::new("ev-lean").unwrap())
            .unwrap();
        // Preflight must NOT fail with host pointer-width mismatch for a Lean-only batch
        // (it proceeds past pointer-width checks to the Lean host check).
        let err = context.preflight(&[lean_ev]).unwrap_err();
        assert!(
            !err.contains("this host has") && err.contains("preflight lean"),
            "{err}"
        );
        let _ = fs::remove_dir_all(&root);
    }
}
