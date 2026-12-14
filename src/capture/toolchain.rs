//! Pinned Charon, Aeneas, and nightly `rustc` verification and private staging.

use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use sha2::{Digest, Sha256};
use wills::exec;

use super::CaptureError;
use super::manifest::{Sha256Hex, ToolchainPins};

const PROBE_TIMEOUT: Duration = Duration::from_secs(60);
const MAX_BINARY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_SYSROOT_FILES: usize = 512;
const MAX_SYSROOT_TOTAL_BYTES: u64 = 1024 * 1024 * 1024;
const HASH_CHUNK_BYTES: usize = 64 * 1024;

/// Environment variables that could redirect dynamic linking, compiler drivers,
/// or translator binaries.
const FORBIDDEN_ENV_VARS: &[&str] = &[
    "DYLD_LIBRARY_PATH",
    "DYLD_FALLBACK_LIBRARY_PATH",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_FRAMEWORK_PATH",
    "LD_LIBRARY_PATH",
    "LD_PRELOAD",
    "RUSTFLAGS",
    "CARGO_ENCODED_RUSTFLAGS",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "CHARON",
    "AENEAS",
];

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Owned temporary directory removed automatically on drop (unless preserved).
#[derive(Debug)]
pub struct ScratchDir {
    path: PathBuf,
    keep: bool,
}

impl ScratchDir {
    /// Creates a unique private directory under `TMPDIR` (or `std::env::temp_dir()`).
    ///
    /// # Errors
    /// Returns [`CaptureError::Io`] if directory creation or permission setup fails.
    pub fn create(prefix: &str, keep: bool) -> Result<Self, CaptureError> {
        Self::create_in(&env::temp_dir(), prefix, keep)
    }

    pub(super) fn preserve(&mut self) {
        self.keep = true;
    }

    /// Allocate a private directory below an existing work directory.
    ///
    /// # Errors
    /// Rejects path-like prefixes and fails after bounded exclusive attempts.
    pub fn create_in(base: &Path, prefix: &str, keep: bool) -> Result<Self, CaptureError> {
        if prefix.is_empty() || Path::new(prefix).file_name() != Some(prefix.as_ref()) {
            return Err(CaptureError::InvalidManifest(
                "invalid scratch directory prefix".into(),
            ));
        }
        let pid = std::process::id();
        for _ in 0..64 {
            let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("{prefix}-{pid}-{seq}"));
            #[cfg_attr(not(unix), allow(unused_mut))]
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&candidate) {
                Ok(()) => {
                    let mut owned = Self {
                        path: candidate,
                        keep: false,
                    };
                    owned.path = fs::canonicalize(&owned.path).map_err(|e| {
                        CaptureError::io(format!("cannot canonicalize {}", owned.path.display()), e)
                    })?;
                    owned.keep = keep;
                    return Ok(owned);
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(CaptureError::io(
                        format!("cannot create scratch dir {}", candidate.display()),
                        e,
                    ));
                }
            }
        }
        Err(CaptureError::io(
            "failed to allocate unique scratch directory",
            io::Error::new(io::ErrorKind::AlreadyExists, "exhausted scratch attempts"),
        ))
    }

    /// Returns the path of this scratch directory.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        if !self.keep {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

/// Cryptographically verified and privately staged Charon, Aeneas, and nightly
/// `rustc` toolchain. Holding a value of this type witnesses that every pinned
/// binary, dynamic library, version string, and sysroot `.rlib` matched its
/// manifest digest at staging time.
#[derive(Debug)]
pub struct VerifiedToolchain {
    _stage: ScratchDir,
    charon: PathBuf,
    charon_driver: PathBuf,
    aeneas: PathBuf,
    aeneas_lib_dir: PathBuf,
    rust_sysroot: PathBuf,
    rustc: PathBuf,
    rust_lib_dir: PathBuf,
    pins: ToolchainPins,
}

pub(super) fn require_matching_pins(
    staged: &ToolchainPins,
    requested: &ToolchainPins,
) -> Result<(), CaptureError> {
    if requested != staged {
        return Err(CaptureError::InvalidManifest(
            "staged toolchain does not match the requested pins".into(),
        ));
    }
    Ok(())
}

impl VerifiedToolchain {
    pub(super) fn check_pins(&self, requested: &ToolchainPins) -> Result<(), CaptureError> {
        require_matching_pins(&self.pins, requested)
    }

    /// Path to the privately staged `charon` binary.
    #[must_use]
    pub fn charon(&self) -> &Path {
        &self.charon
    }

    /// Path to the privately staged `charon-driver` binary.
    #[must_use]
    pub fn charon_driver(&self) -> &Path {
        &self.charon_driver
    }

    /// Path to the privately staged `aeneas` binary.
    #[must_use]
    pub fn aeneas(&self) -> &Path {
        &self.aeneas
    }

    /// Directory containing the privately staged Aeneas dynamic libraries.
    #[must_use]
    pub fn aeneas_lib_dir(&self) -> &Path {
        &self.aeneas_lib_dir
    }

    /// Privately staged Rust sysroot directory.
    #[must_use]
    pub fn rust_sysroot(&self) -> &Path {
        &self.rust_sysroot
    }

    /// Privately staged `rustc` binary.
    #[must_use]
    pub fn rustc(&self) -> &Path {
        &self.rustc
    }

    /// Directory containing the staged `librustc_driver`.
    #[must_use]
    pub fn rust_lib_dir(&self) -> &Path {
        &self.rust_lib_dir
    }

    /// Pinned rustup toolchain name (e.g. `nightly-2026-06-01`).
    #[must_use]
    pub fn rust_toolchain(&self) -> &str {
        &self.pins.rust_toolchain
    }
}

/// Rejects any forbidden loader, compiler, or translator override in the ambient
/// process environment.
///
/// # Errors
/// Returns [`CaptureError::ForbiddenEnv`] on the first forbidden variable set.
pub fn check_clean_environment() -> Result<(), CaptureError> {
    for &var in FORBIDDEN_ENV_VARS {
        if env::var_os(var).is_some() {
            return Err(CaptureError::ForbiddenEnv(var));
        }
    }
    Ok(())
}

/// Resolves the Aeneas root checkout directory from an explicit argument or
/// `MERCI_AENEAS_ROOT` / `MAX_AENEAS_ROOT` / `NAVIER_AENEAS_ROOT`.
///
/// # Errors
/// Returns [`CaptureError::Io`] if no root is supplied or the path cannot be canonicalized.
pub fn resolve_aeneas_root(explicit: Option<&Path>) -> Result<PathBuf, CaptureError> {
    let raw = match explicit {
        Some(path) => path.to_path_buf(),
        None => env::var_os("MERCI_AENEAS_ROOT")
            .or_else(|| env::var_os("MAX_AENEAS_ROOT"))
            .or_else(|| env::var_os("NAVIER_AENEAS_ROOT"))
            .map(PathBuf::from)
            .ok_or_else(|| {
                CaptureError::io(
                    "pass --aeneas-root or set MERCI_AENEAS_ROOT",
                    io::Error::new(io::ErrorKind::NotFound, "missing Aeneas root"),
                )
            })?,
    };
    fs::canonicalize(&raw)
        .map_err(|e| CaptureError::io(format!("cannot resolve Aeneas root {}", raw.display()), e))
}

/// Verifies every binary, dynamic library, sysroot `.rlib`, and tool version
/// declared in `pins`, staging verified copies privately under `TMPDIR`.
///
/// # Errors
/// Returns [`CaptureError`] if the environment is tainted, any pin fails, or a
/// version check disagrees.
pub fn verify_and_stage(
    pins: &ToolchainPins,
    aeneas_root: &Path,
    explicit_rust_root: Option<&Path>,
) -> Result<VerifiedToolchain, CaptureError> {
    let [zstd, gmp] = library_names(env::consts::OS)?;
    check_clean_environment()?;
    let root = fs::canonicalize(aeneas_root).map_err(|e| {
        CaptureError::io(
            format!("cannot resolve Aeneas root {}", aeneas_root.display()),
            e,
        )
    })?;

    let stage = ScratchDir::create("merci-toolchain", false)?;
    let bin_dir = stage.path().join("bin");
    let aeneas_lib_dir = stage.path().join("aeneas-lib");
    let rust_sysroot = stage.path().join("rust-sysroot");
    let rust_bin_dir = rust_sysroot.join("bin");
    let rust_lib_dir = rust_sysroot.join("lib");
    for dir in [&bin_dir, &aeneas_lib_dir, &rust_bin_dir, &rust_lib_dir] {
        fs::create_dir_all(dir)
            .map_err(|e| CaptureError::io(format!("cannot create {}", dir.display()), e))?;
    }

    let charon_src =
        first_existing_file(&root, &["charon/bin/charon", "bin/charon"], "charon binary")?;
    let charon_driver_src = first_existing_file(
        &root,
        &["charon/bin/charon-driver", "bin/charon-driver"],
        "charon-driver binary",
    )?;
    let aeneas_src = first_existing_file(&root, &["bin/aeneas"], "aeneas binary")?;

    let charon = stage_verified_file(&charon_src, &pins.charon_sha256, &bin_dir, "charon", true)?;
    let charon_driver = stage_verified_file(
        &charon_driver_src,
        &pins.charon_driver_sha256,
        &bin_dir,
        "charon-driver",
        true,
    )?;
    let aeneas = stage_verified_file(&aeneas_src, &pins.aeneas_sha256, &bin_dir, "aeneas", true)?;

    let charon_ver = run_probe(&charon, None, &["version"], "charon")?;
    if charon_ver != pins.charon_version {
        return Err(CaptureError::VersionMismatch {
            tool: "charon",
            expected: pins.charon_version.clone(),
            actual: charon_ver,
        });
    }
    let charon_tc = run_probe(&charon, None, &["toolchain-version"], "charon")?;
    if charon_tc != pins.rust_toolchain {
        return Err(CaptureError::VersionMismatch {
            tool: "charon toolchain",
            expected: pins.rust_toolchain.clone(),
            actual: charon_tc,
        });
    }

    for (name, digest) in [
        (zstd, &pins.aeneas_zstd_sha256),
        (gmp, &pins.aeneas_gmp_sha256),
    ] {
        let library = locate_dylib(&aeneas_src, name)?;
        stage_verified_file(&library, digest, &aeneas_lib_dir, name, false)?;
    }

    let aeneas_ver = run_probe(&aeneas, Some(&aeneas_lib_dir), &["-version"], "aeneas")?;
    if aeneas_ver != pins.aeneas_version {
        return Err(CaptureError::VersionMismatch {
            tool: "aeneas",
            expected: pins.aeneas_version.clone(),
            actual: aeneas_ver,
        });
    }

    let rust_root = match explicit_rust_root {
        Some(path) => fs::canonicalize(path).map_err(|e| {
            CaptureError::io(format!("cannot resolve rust root {}", path.display()), e)
        })?,
        None => resolve_rustup_toolchain_dir(&pins.rust_toolchain)?,
    };

    let rustc_src = rust_root.join("bin/rustc");
    let driver_src = rust_root.join("lib").join(&pins.rustc_driver_file);
    let rustc = stage_verified_file(&rustc_src, &pins.rustc_sha256, &rust_bin_dir, "rustc", true)?;
    let _driver = stage_verified_file(
        &driver_src,
        &pins.rustc_driver_sha256,
        &rust_lib_dir,
        &pins.rustc_driver_file,
        false,
    )?;

    stage_llvm(
        &rust_root.join("lib"),
        &rust_lib_dir,
        &pins.rust_llvm_sha256,
    )?;
    let host_triple = query_rustc_host_triple(&rustc, &rust_lib_dir)?;
    let rlib_rel = Path::new("lib/rustlib").join(&host_triple).join("lib");
    let src_rlib_dir = rust_root.join(&rlib_rel);
    let dst_rlib_dir = rust_sysroot.join(&rlib_rel);
    let actual_rlibs = stage_and_hash_sysroot_rlibs(&src_rlib_dir, &dst_rlib_dir)?;
    if actual_rlibs != pins.rust_sysroot_rlibs_sha256.as_str() {
        return Err(CaptureError::PinMismatch {
            path: src_rlib_dir,
            expected: pins.rust_sysroot_rlibs_sha256.as_str().to_owned(),
            actual: actual_rlibs,
        });
    }

    let library = Path::new("lib/rustlib/src/rust/library");
    let source = rust_root.join(library);
    if pins.rust_src_sha256.is_some() || source.is_dir() {
        let digest = stage_sources(&source, &rust_sysroot.join(library))?;
        if let Some(expected) = &pins.rust_src_sha256
            && digest != expected.as_str()
        {
            return Err(CaptureError::PinMismatch {
                path: source,
                expected: expected.as_str().to_owned(),
                actual: digest,
            });
        }
    }

    Ok(VerifiedToolchain {
        _stage: stage,
        charon,
        charon_driver,
        aeneas,
        aeneas_lib_dir,
        rust_sysroot,
        rustc,
        rust_lib_dir,
        pins: pins.clone(),
    })
}

fn first_existing_file(
    root: &Path,
    candidates: &[&str],
    label: &str,
) -> Result<PathBuf, CaptureError> {
    for rel in candidates {
        let candidate = root.join(rel);
        if candidate.is_file() {
            return fs::canonicalize(&candidate).map_err(|e| {
                CaptureError::io(format!("cannot resolve {}", candidate.display()), e)
            });
        }
    }
    Err(CaptureError::io(
        format!("cannot locate {label} under {}", root.display()),
        io::Error::new(io::ErrorKind::NotFound, "missing tool binary"),
    ))
}

// The driver can load LLVM before rustc processes even the -vV probe.
fn stage_llvm(
    source: &Path,
    destination: &Path,
    libraries: &std::collections::BTreeMap<String, Sha256Hex>,
) -> Result<(), CaptureError> {
    for (name, hash) in libraries {
        if !name.starts_with("libLLVM") || Path::new(name).file_name() != Some(name.as_ref()) {
            return Err(CaptureError::InvalidManifest(
                "expected a plain LLVM runtime filename".into(),
            ));
        }
        stage_verified_file(&source.join(name), hash, destination, name, false)?;
    }
    Ok(())
}

/// Copies a regular file into `dst_dir/dst_name` while computing SHA-256 and
/// verifying it against `expected`.
fn stage_verified_file(
    src: &Path,
    expected: &Sha256Hex,
    dst_dir: &Path,
    dst_name: &str,
    executable: bool,
) -> Result<PathBuf, CaptureError> {
    #[cfg(not(unix))]
    let _ = executable;
    let resolved = fs::canonicalize(src)
        .map_err(|e| CaptureError::io(format!("cannot resolve {}", src.display()), e))?;
    let meta = fs::metadata(&resolved)
        .map_err(|e| CaptureError::io(format!("cannot stat {}", resolved.display()), e))?;
    if !meta.is_file() {
        return Err(CaptureError::io(
            format!("{} is not a regular file", resolved.display()),
            io::Error::new(io::ErrorKind::InvalidInput, "not a regular file"),
        ));
    }
    if meta.len() > MAX_BINARY_BYTES {
        return Err(CaptureError::FileTooLarge {
            path: resolved,
            limit: MAX_BINARY_BYTES,
        });
    }

    let mut reader = File::open(&resolved)
        .map_err(|e| CaptureError::io(format!("cannot open {}", resolved.display()), e))?;
    let dst_path = dst_dir.join(dst_name);
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(if executable { 0o700 } else { 0o600 });
    }
    let mut writer = opts
        .open(&dst_path)
        .map_err(|e| CaptureError::io(format!("cannot stage {}", dst_path.display()), e))?;

    let mut hasher = Sha256::new();
    let mut buf = [0u8; HASH_CHUNK_BYTES];
    let mut copied = 0u64;
    loop {
        let n = reader
            .read(&mut buf)
            .map_err(|e| CaptureError::io(format!("cannot read {}", resolved.display()), e))?;
        if n == 0 {
            break;
        }
        copied = copied.saturating_add(n as u64);
        if copied > MAX_BINARY_BYTES {
            return Err(CaptureError::FileTooLarge {
                path: resolved,
                limit: MAX_BINARY_BYTES,
            });
        }
        hasher.update(&buf[..n]);
        writer
            .write_all(&buf[..n])
            .map_err(|e| CaptureError::io(format!("cannot write {}", dst_path.display()), e))?;
    }
    writer
        .flush()
        .map_err(|e| CaptureError::io(format!("cannot flush {}", dst_path.display()), e))?;

    let actual = hex_lower(&hasher.finalize());
    if actual != expected.as_str() {
        let _ = fs::remove_file(&dst_path);
        return Err(CaptureError::PinMismatch {
            path: resolved,
            expected: expected.as_str().to_owned(),
            actual,
        });
    }
    Ok(dst_path)
}

fn library_names(os: &str) -> Result<[&'static str; 2], CaptureError> {
    match os {
        "macos" => Ok(["libzstd.1.dylib", "libgmp.10.dylib"]),
        "linux" => Ok(["libzstd.so.1", "libgmp.so.10"]),
        _ => Err(CaptureError::CommandFailed {
            tool: "aeneas",
            detail: format!("unsupported capture host {os}"),
        }),
    }
}

/// Locates a dynamic library linked by `binary` using `otool -L` on macOS,
/// falling back to standard Homebrew prefixes.
fn locate_dylib(binary: &Path, filename: &str) -> Result<PathBuf, CaptureError> {
    #[cfg(target_os = "macos")]
    {
        let mut cmd = Command::new("/usr/bin/otool");
        cmd.arg("-L").arg(binary);
        if let Ok(cap) = exec::run(&mut cmd, None, PROBE_TIMEOUT)
            && cap.status.success()
        {
            let stdout = String::from_utf8_lossy(&cap.stdout);
            for line in stdout.lines().skip(1) {
                let candidate = line.trim().split(" (").next().unwrap_or("").trim();
                if candidate.ends_with(filename) && Path::new(candidate).exists() {
                    return fs::canonicalize(candidate).map_err(|e| {
                        CaptureError::io(format!("cannot resolve dylib {candidate}"), e)
                    });
                }
            }
        }
    }

    #[cfg(target_os = "macos")]
    let prefixes = [
        "/opt/homebrew/opt/zstd/lib",
        "/opt/homebrew/opt/gmp/lib",
        "/opt/homebrew/lib",
        "/usr/local/lib",
    ]
    .map(PathBuf::from);
    #[cfg(not(target_os = "macos"))]
    let prefixes = linux_library_paths(env::consts::ARCH);
    for prefix in prefixes {
        let candidate = prefix.join(filename);
        if candidate.exists() {
            return fs::canonicalize(&candidate).map_err(|e| {
                CaptureError::io(format!("cannot resolve dylib {}", candidate.display()), e)
            });
        }
    }
    Err(CaptureError::io(
        format!(
            "cannot locate dynamic library {filename} for {}",
            binary.display()
        ),
        io::Error::new(io::ErrorKind::NotFound, "missing dylib"),
    ))
}

fn resolve_rustup_toolchain_dir(toolchain: &str) -> Result<PathBuf, CaptureError> {
    let rustup_home = env::var_os("RUSTUP_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".rustup")))
        .ok_or_else(|| {
            CaptureError::io(
                "cannot locate RUSTUP_HOME",
                io::Error::new(io::ErrorKind::NotFound, "missing RUSTUP_HOME"),
            )
        })?;
    let toolchains_dir = rustup_home.join("toolchains");
    let entries = fs::read_dir(&toolchains_dir)
        .map_err(|e| CaptureError::io(format!("cannot read {}", toolchains_dir.display()), e))?;
    let prefix = format!("{toolchain}-");
    let mut matches = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| {
            CaptureError::io(format!("cannot scan {}", toolchains_dir.display()), e)
        })?;
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str == toolchain || name_str.starts_with(&prefix) {
            matches.push(entry.path());
        }
    }
    matches.sort();
    let chosen = matches.into_iter().next().ok_or_else(|| {
        CaptureError::io(
            format!(
                "rustup toolchain `{toolchain}` not found under {}",
                toolchains_dir.display()
            ),
            io::Error::new(io::ErrorKind::NotFound, "missing rustup toolchain"),
        )
    })?;
    fs::canonicalize(&chosen)
        .map_err(|e| CaptureError::io(format!("cannot resolve {}", chosen.display()), e))
}

fn run_probe(
    binary: &Path,
    lib_dir: Option<&Path>,
    args: &[&str],
    tool: &'static str,
) -> Result<String, CaptureError> {
    let mut cmd = Command::new(binary);
    cmd.env_clear();
    if let Some(path) = env::var_os("PATH") {
        cmd.env("PATH", path);
    }
    if let Some(dir) = lib_dir {
        #[cfg(target_os = "macos")]
        cmd.env("DYLD_FALLBACK_LIBRARY_PATH", dir);
        #[cfg(all(unix, not(target_os = "macos")))]
        cmd.env("LD_LIBRARY_PATH", dir);
        #[cfg(not(unix))]
        let _ = dir;
    }
    cmd.args(args);
    let captured = exec::run(&mut cmd, None, PROBE_TIMEOUT)
        .map_err(|detail| CaptureError::CommandFailed { tool, detail })?;
    if !captured.status.success() {
        return Err(CaptureError::CommandFailed {
            tool,
            detail: format!("exit {}: {}", captured.status, captured.text().trim()),
        });
    }
    Ok(String::from_utf8_lossy(&captured.stdout).trim().to_owned())
}

fn query_rustc_host_triple(rustc: &Path, lib_dir: &Path) -> Result<String, CaptureError> {
    let out = run_probe(rustc, Some(lib_dir), &["-vV"], "rustc")?;
    out.lines()
        .find_map(|line| line.strip_prefix("host: "))
        .map(str::trim)
        .filter(|triple| !triple.is_empty())
        .map(ToOwned::to_owned)
        .ok_or_else(|| CaptureError::CommandFailed {
            tool: "rustc",
            detail: "rustc -vV output did not contain a `host:` line".into(),
        })
}

/// Stages and hashes all `.rlib` and `.rmeta` files in `src_rlib_dir` using the
/// canonical wire format `name || 0u8 || len.to_le_bytes() || bytes`.
fn stage_and_hash_sysroot_rlibs(
    src_rlib_dir: &Path,
    dst_rlib_dir: &Path,
) -> Result<String, CaptureError> {
    let mut names = Vec::new();
    let mut has_rlib = false;
    for entry in fs::read_dir(src_rlib_dir)
        .map_err(|e| CaptureError::io(format!("cannot read {}", src_rlib_dir.display()), e))?
    {
        let entry = entry
            .map_err(|e| CaptureError::io(format!("cannot scan {}", src_rlib_dir.display()), e))?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| CaptureError::io(format!("cannot stat {}", path.display()), e))?;
        if meta.file_type().is_symlink() {
            return Err(CaptureError::SymlinkNotAllowed(path));
        }
        if meta.is_file()
            && let Some(name) = path.file_name().and_then(|n| n.to_str())
        {
            if name.ends_with(".rlib") {
                has_rlib = true;
                names.push(name.to_owned());
            } else if name.ends_with(".rmeta") {
                names.push(name.to_owned());
            }
        }
    }
    names.sort();
    if !has_rlib || names.is_empty() {
        return Err(CaptureError::io(
            format!("no .rlib files found in {}", src_rlib_dir.display()),
            io::Error::new(io::ErrorKind::NotFound, "empty sysroot rlib directory"),
        ));
    }
    if names.len() > MAX_SYSROOT_FILES {
        return Err(CaptureError::io(
            format!("sysroot exceeds {MAX_SYSROOT_FILES} library files"),
            io::Error::new(io::ErrorKind::InvalidData, "too many sysroot files"),
        ));
    }
    fs::create_dir_all(dst_rlib_dir)
        .map_err(|e| CaptureError::io(format!("cannot create {}", dst_rlib_dir.display()), e))?;

    let mut hasher = Sha256::new();
    let mut total = 0u64;
    let mut buf = [0u8; HASH_CHUNK_BYTES];
    for name in names {
        let src_path = src_rlib_dir.join(&name);
        let dst_path = dst_rlib_dir.join(&name);
        let meta = fs::symlink_metadata(&src_path)
            .map_err(|e| CaptureError::io(format!("cannot stat {}", src_path.display()), e))?;
        if meta.file_type().is_symlink() {
            return Err(CaptureError::SymlinkNotAllowed(src_path));
        }
        let file_len = meta.len();
        total = total.saturating_add(file_len);
        if total > MAX_SYSROOT_TOTAL_BYTES {
            return Err(CaptureError::FileTooLarge {
                path: src_path,
                limit: MAX_SYSROOT_TOTAL_BYTES,
            });
        }
        hasher.update(name.as_bytes());
        hasher.update([0u8]);
        hasher.update(file_len.to_le_bytes());

        let mut reader = File::open(&src_path)
            .map_err(|e| CaptureError::io(format!("cannot open {}", src_path.display()), e))?;
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let mut writer = opts
            .open(&dst_path)
            .map_err(|e| CaptureError::io(format!("cannot stage {}", dst_path.display()), e))?;

        let mut hashed = 0u64;
        loop {
            let n = reader
                .read(&mut buf)
                .map_err(|e| CaptureError::io(format!("cannot read {}", src_path.display()), e))?;
            if n == 0 {
                break;
            }
            hashed = hashed.saturating_add(n as u64);
            if hashed > file_len {
                return Err(CaptureError::io(
                    format!("sysroot file {} grew during staging", src_path.display()),
                    io::Error::new(io::ErrorKind::InvalidData, "file size changed"),
                ));
            }
            hasher.update(&buf[..n]);
            writer
                .write_all(&buf[..n])
                .map_err(|e| CaptureError::io(format!("cannot write {}", dst_path.display()), e))?;
        }
        if hashed != file_len {
            return Err(CaptureError::io(
                format!("sysroot file {} shrank during staging", src_path.display()),
                io::Error::new(io::ErrorKind::InvalidData, "file size changed"),
            ));
        }
    }
    Ok(hex_lower(&hasher.finalize()))
}

fn stage_sources(root: &Path, destination: &Path) -> Result<String, CaptureError> {
    let mut files = Vec::new();
    let mut total = 0u64;
    collect_regular_files(root, root, &mut files, 0)?;
    files.sort();
    let mut hasher = Sha256::new();
    let mut buf = [0u8; HASH_CHUNK_BYTES];
    for rel in files {
        let full = root.join(&rel);
        let meta = fs::symlink_metadata(&full)
            .map_err(|e| CaptureError::io(format!("cannot stat {}", full.display()), e))?;
        if meta.file_type().is_symlink() {
            return Err(CaptureError::SymlinkNotAllowed(full));
        }
        let len = meta.len();
        total = total.saturating_add(len);
        if total > MAX_SYSROOT_TOTAL_BYTES {
            return Err(CaptureError::FileTooLarge {
                path: root.to_owned(),
                limit: MAX_SYSROOT_TOTAL_BYTES,
            });
        }
        let output = destination.join(&rel);
        fs::create_dir_all(output.parent().expect("relative file")).map_err(|e| {
            CaptureError::io(format!("create directory for {}", output.display()), e)
        })?;
        let mut staged = File::create_new(&output)
            .map_err(|e| CaptureError::io(format!("stage {}", output.display()), e))?;
        let mut remaining = len;
        hasher.update(rel.as_bytes());
        hasher.update([0u8]);
        hasher.update(len.to_le_bytes());
        let mut file = File::open(&full)
            .map_err(|e| CaptureError::io(format!("cannot open {}", full.display()), e))?;
        loop {
            let n = file
                .read(&mut buf)
                .map_err(|e| CaptureError::io(format!("cannot read {}", full.display()), e))?;
            if n == 0 {
                break;
            }
            remaining = remaining.checked_sub(n as u64).ok_or_else(|| {
                CaptureError::io(
                    format!("source grew: {}", full.display()),
                    io::Error::from(io::ErrorKind::InvalidData),
                )
            })?;
            hasher.update(&buf[..n]);
            staged
                .write_all(&buf[..n])
                .map_err(|e| CaptureError::io(format!("write {}", output.display()), e))?;
        }
        if remaining != 0 {
            return Err(CaptureError::io(
                format!("source shrank: {}", full.display()),
                io::Error::from(io::ErrorKind::UnexpectedEof),
            ));
        }
    }
    Ok(hex_lower(&hasher.finalize()))
}

fn collect_regular_files(
    root: &Path,
    dir: &Path,
    out: &mut Vec<String>,
    depth: usize,
) -> Result<(), CaptureError> {
    if depth > 32 {
        return Err(CaptureError::io(
            format!("directory nesting exceeded depth cap at {}", dir.display()),
            io::Error::new(io::ErrorKind::InvalidData, "directory too deep"),
        ));
    }
    for entry in fs::read_dir(dir)
        .map_err(|e| CaptureError::io(format!("cannot read {}", dir.display()), e))?
    {
        let entry =
            entry.map_err(|e| CaptureError::io(format!("cannot scan {}", dir.display()), e))?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| CaptureError::io(format!("cannot stat {}", path.display()), e))?;
        if meta.file_type().is_symlink() {
            return Err(CaptureError::SymlinkNotAllowed(path));
        }
        if meta.is_dir() {
            collect_regular_files(root, &path, out, depth + 1)?;
        } else if meta.is_file() {
            let rel = path
                .strip_prefix(root)
                .map_err(|_| {
                    CaptureError::io(
                        "path escaped tree root",
                        io::Error::new(io::ErrorKind::InvalidInput, "path escape"),
                    )
                })?
                .to_str()
                .ok_or_else(|| {
                    CaptureError::io(
                        format!("non-UTF-8 path {}", path.display()),
                        io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 path"),
                    )
                })?;
            out.push(rel.replace('\\', "/"));
        }
    }
    Ok(())
}

pub(crate) fn hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

#[cfg(any(not(target_os = "macos"), test))]
fn linux_library_paths(arch: &str) -> Vec<PathBuf> {
    let mut paths = Vec::new();
    let multiarch = match arch {
        "x86_64" => Some("x86_64-linux-gnu"),
        "x86" => Some("i386-linux-gnu"),
        "aarch64" => Some("aarch64-linux-gnu"),
        "arm" => Some("arm-linux-gnueabihf"),
        "riscv64" => Some("riscv64-linux-gnu"),
        _ => None,
    };
    if let Some(triple) = multiarch {
        paths.extend(["/usr/lib", "/lib"].map(|root| Path::new(root).join(triple)));
    }
    paths.extend(["/usr/lib64", "/lib64", "/usr/lib", "/lib", "/usr/local/lib"].map(PathBuf::from));
    paths
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_llvm_soname_is_staged_only_after_hash_verification() {
        let base = ScratchDir::create("runtime", false).unwrap();
        let source = base.path().join("lib");
        let dest = base.path().join("staged");
        fs::create_dir(&source).unwrap();
        fs::create_dir(&dest).unwrap();
        let name = "libLLVM.so.22.1-rust-1.98.0-nightly";
        let bytes = b"library";
        let hash = Sha256Hex::parse("runtime", &hex_lower(&Sha256::digest(bytes))).unwrap();
        let pins = std::collections::BTreeMap::from([(name.to_owned(), hash)]);
        fs::write(source.join(name), b"changed").unwrap();
        assert!(matches!(
            stage_llvm(&source, &dest, &pins),
            Err(CaptureError::PinMismatch { .. })
        ));
        assert!(!dest.join(name).exists());
        fs::write(source.join(name), bytes).unwrap();
        stage_llvm(&source, &dest, &pins).unwrap();
        fs::remove_file(source.join(name)).unwrap();
        assert_eq!(fs::read(dest.join(name)).unwrap(), bytes);
    }

    #[test]
    fn staged_sources_are_independent_of_live_edits() {
        let temp = ScratchDir::create("sources", false).unwrap();
        let src = temp.path().join("src");
        let dst = temp.path().join("stage");
        fs::create_dir_all(src.join("core")).unwrap();
        fs::write(src.join("core/lib.rs"), "original").unwrap();
        let hash = stage_sources(&src, &dst).unwrap();
        fs::write(src.join("core/lib.rs"), "changed").unwrap();
        assert_eq!(fs::read(dst.join("core/lib.rs")).unwrap(), b"original");
        assert_eq!(
            stage_sources(&dst, &temp.path().join("copy")).unwrap(),
            hash
        );
    }

    #[test]
    fn capture_resolves_host_library_names() {
        assert_eq!(
            library_names("linux").unwrap(),
            ["libzstd.so.1", "libgmp.so.10"]
        );
        assert_eq!(
            library_names("macos").unwrap(),
            ["libzstd.1.dylib", "libgmp.10.dylib"]
        );
        assert!(library_names("unknown").is_err());
        assert!(
            linux_library_paths("aarch64").contains(&PathBuf::from("/usr/lib/aarch64-linux-gnu"))
        );
        assert!(
            linux_library_paths("x86_64").contains(&PathBuf::from("/usr/lib/x86_64-linux-gnu"))
        );
    }
}
