//! Content-addressed `.olean` build cache for [`super::compile_cached`].
//!
//! Each cacheable module is keyed by a domain-separated SHA-256 over the
//! resolved `lean` executable digest, caller-verified environment digest,
//! compiler flags, module name, relative path, source digest, and every direct
//! in-set import's transitive dependency fingerprint and compiled artifact
//! digests (`.olean`, `.olean.private`, `.olean.server`, `.ir`).
//!
//! Storage layout under `cache_dir`:
//! - `v2/blobs/<sha[0..2]>/<sha>`: immutable content-addressed artifact blobs
//! - `v2/entries/<key[0..2]>/<key>.json`: atomic entry metadata commit point
//!
//! On Unix, the cache root and every traversed subdirectory and read file must
//! be owned by the effective user and neither group- nor world-writable.
//! Corrupt, truncated, symlinked, untrusted, or digest-mismatched cache entries
//! are treated as cache misses and recompiled live. Cache writes are deferred
//! until after the caller verifies that every source file, the compiler
//! executable, and the external environment remained unchanged across the build.

use std::{
    collections::BTreeSet,
    env,
    ffi::OsString,
    fs::{self, File},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use mercies::lean::{
    name::ModuleName,
    roots::{Member, ModuleSet},
    trust::{CachePurity, classify_cache_purity},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256 as Sha256Hasher};
use wills::Sha256;

use super::{BuildError, Options};

const CACHE_KEY_DOMAIN: &[u8] = b"merci.lean_build.cache.v2\n";
const DEP_FINGERPRINT_DOMAIN: &[u8] = b"merci.lean_build.dep.v2\n";
const CACHE_ENTRY_SCHEMA: &str = "merci.lean_build.cache_entry.v2";
const CACHE_VERSION_DIR: &str = "v2";

/// Maximum `lean` compiler executable size hashed for cache keying (512 MiB).
const MAX_COMPILER_BYTES: u64 = 512 * 1024 * 1024;
/// Maximum cached artifact size (`.olean`, `.ilean`, `.ir`, or sidecar) (256 MiB).
const MAX_ARTIFACT_BYTES: u64 = 256 * 1024 * 1024;
/// Maximum cached compiler stdout+stderr text retained per module (4 MiB).
pub(super) const MAX_CACHED_OUTPUT_BYTES: usize = 4 * 1024 * 1024;
/// Aggregate memory budget for buffered compiler output text pending commit
/// across an entire build (16 MiB).
pub(super) const MAX_PENDING_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
/// Maximum entry JSON metadata size read on lookup (8 MiB).
const MAX_ENTRY_JSON_BYTES: u64 = 8 * 1024 * 1024;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Content-addressed `.olean` build cache configuration for
/// [`super::compile_cached`].
#[derive(Clone, Debug)]
pub struct BuildCache {
    /// Root directory where content-addressed artifacts and entries are stored.
    pub dir: PathBuf,
    /// Caller-verified digest pinning external search-path dependencies and
    /// toolchain libraries beyond the `lean` executable binary itself.
    pub environment_digest: Sha256,
    /// External module imports whose compile-time effects have been verified
    /// pure. Members importing any external module outside this set (and all
    /// transitive in-set importers) bypass caching.
    pub verified_pure_externals: BTreeSet<ModuleName>,
}

/// Per-build cache statistics reported by [`super::Build::cache_stats`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    /// Modules restored from the content-addressed cache without invoking `lean`.
    pub hits: usize,
    /// Eligible modules that missed the cache and were compiled live.
    pub misses: usize,
    /// Modules ineligible for caching due to compile-time file reads,
    /// metaprogramming, elaborator/init attributes, unverified external
    /// imports, or lexical scan errors.
    pub bypassed: usize,
}

/// Static cache eligibility of a member in a [`ModuleSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Eligibility {
    Cacheable,
    Bypassed,
}

/// Verified artifact digests for one compiled or restored module.
#[derive(Clone, Debug)]
pub(super) struct ArtifactDigests {
    pub(super) olean: Sha256,
    pub(super) ilean: Option<Sha256>,
    pub(super) olean_private: Option<Sha256>,
    pub(super) olean_server: Option<Sha256>,
    pub(super) ir: Option<Sha256>,
}

/// Identity propagated from a completed module to downstream importers.
#[derive(Clone, Debug)]
pub(super) struct CompiledIdentity {
    pub(super) source_sha256: Sha256,
    pub(super) artifacts: Option<ArtifactDigests>,
    /// Complete transitive dependency fingerprint covering inputs and outputs,
    /// populated even for locally bypassed (`include_str`) modules when every
    /// upstream import had a complete fingerprint and `.olean` artifact.
    pub(super) dep_fingerprint: Option<Sha256>,
}

/// Deferred cache store flushed only after post-build source, compiler, and
/// environment revalidation succeeds.
#[derive(Clone, Debug)]
pub(super) struct PendingStore {
    pub(super) member_index: usize,
    pub(super) key: Sha256,
    pub(super) artifacts: ArtifactDigests,
    pub(super) output: String,
}

/// Bounded accumulator of pending cache writes held until post-build validation.
#[derive(Default)]
pub(super) struct PendingStoreBatch {
    pub(super) entries: Vec<PendingStore>,
    pub(super) output_bytes: usize,
}

/// Restored cache hit returned before running `lean`.
pub(super) struct RestoredEntry {
    pub(super) artifacts: ArtifactDigests,
    pub(super) output: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CacheEntry {
    schema: String,
    key: String,
    olean_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ilean_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    olean_private_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    olean_server_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ir_sha256: Option<String>,
    output: String,
}

/// Computes cache eligibility for every member of `set`.
///
/// Modules with `CachePurity::TransitiveEffect`, lexical scan errors, or any
/// direct external import outside `verified_pure_externals` taint themselves
/// and all transitive importers. Modules with `CachePurity::LocalEffect`
/// (`include_str` / `include_bin`) bypass caching locally while allowing pure
/// downstream importers to key on their transitive dependency fingerprint and
/// freshly compiled artifact digests.
pub(super) fn compute_eligibility(
    set: &ModuleSet,
    verified_pure_externals: &BTreeSet<ModuleName>,
) -> Vec<Eligibility> {
    let len = set.len();
    let mut transitive_tainted = vec![false; len];
    let mut eligibility = vec![Eligibility::Bypassed; len];
    // `set.members()` is in topological order: every import index is < `idx`.
    for (idx, member) in set.members().iter().enumerate() {
        let purity = classify_cache_purity(member.text()).unwrap_or(CachePurity::TransitiveEffect);
        let unverified_external = member
            .external()
            .iter()
            .any(|ext| !verified_pure_externals.contains(ext));
        let imported_taint = member
            .imports()
            .iter()
            .any(|dep| transitive_tainted[dep.index()]);
        if purity == CachePurity::TransitiveEffect || unverified_external || imported_taint {
            transitive_tainted[idx] = true;
            eligibility[idx] = Eligibility::Bypassed;
        } else if purity == CachePurity::Pure {
            eligibility[idx] = Eligibility::Cacheable;
        } else {
            eligibility[idx] = Eligibility::Bypassed;
        }
    }
    eligibility
}

/// Computes the domain-separated input fingerprint (used as cache key for
/// eligible members and as input to [`compute_dep_fingerprint`] for all
/// members) once every direct in-set import has populated `identities`.
///
/// Returns `None` if any direct import lacks a complete dependency fingerprint
/// or `.olean` artifact, disabling downstream cache reuse.
pub(super) fn compute_input_fingerprint(
    compiler_sha256: &Sha256,
    environment_digest: &Sha256,
    options: &Options,
    set: &ModuleSet,
    member: &Member,
    source_sha256: &Sha256,
    identities: &[Option<CompiledIdentity>],
) -> Option<Sha256> {
    let mut deps: Vec<(&str, &CompiledIdentity)> = Vec::with_capacity(member.imports().len());
    for dep_id in member.imports() {
        let dep_member = &set.members()[dep_id.index()];
        let identity = identities[dep_id.index()].as_ref()?;
        identity.artifacts.as_ref()?;
        identity.dep_fingerprint.as_ref()?;
        deps.push((dep_member.name().as_str(), identity));
    }
    deps.sort_by_key(|(name, _)| *name);

    let mut hasher = Sha256Hasher::new();
    hasher.update(CACHE_KEY_DOMAIN);
    hasher.update(compiler_sha256.to_string().as_bytes());
    hasher.update(b"\n");
    hasher.update(environment_digest.to_string().as_bytes());
    hasher.update(b"\n");
    hasher.update([u8::from(options.warnings_as_errors)]);
    update_len_prefixed(&mut hasher, member.name().as_str().as_bytes());
    update_len_prefixed(&mut hasher, member.path().as_bytes());
    hasher.update(source_sha256.to_string().as_bytes());
    hasher.update((deps.len() as u64).to_be_bytes());
    for (name, id) in deps {
        let artifacts = id.artifacts.as_ref()?;
        let dep_fp = id.dep_fingerprint.as_ref()?;
        update_len_prefixed(&mut hasher, name.as_bytes());
        hasher.update(id.source_sha256.to_string().as_bytes());
        hasher.update(dep_fp.to_string().as_bytes());
        hasher.update(artifacts.olean.to_string().as_bytes());
        update_opt_sha(&mut hasher, artifacts.olean_private.as_ref());
        update_opt_sha(&mut hasher, artifacts.olean_server.as_ref());
        update_opt_sha(&mut hasher, artifacts.ir.as_ref());
    }
    Some(finish_sha256(hasher))
}

/// Combines a member's `input_fingerprint` with its compiled artifact digests
/// to produce the transitive dependency fingerprint propagated to importers.
pub(super) fn compute_dep_fingerprint(
    input_fingerprint: &Sha256,
    artifacts: &ArtifactDigests,
) -> Sha256 {
    let mut hasher = Sha256Hasher::new();
    hasher.update(DEP_FINGERPRINT_DOMAIN);
    hasher.update(input_fingerprint.to_string().as_bytes());
    hasher.update(artifacts.olean.to_string().as_bytes());
    update_opt_sha(&mut hasher, artifacts.olean_private.as_ref());
    update_opt_sha(&mut hasher, artifacts.olean_server.as_ref());
    update_opt_sha(&mut hasher, artifacts.ir.as_ref());
    finish_sha256(hasher)
}

fn update_len_prefixed(hasher: &mut Sha256Hasher, bytes: &[u8]) {
    hasher.update((bytes.len() as u64).to_be_bytes());
    hasher.update(bytes);
}

fn update_opt_sha(hasher: &mut Sha256Hasher, sha: Option<&Sha256>) {
    match sha {
        Some(digest) => {
            hasher.update([1]);
            hasher.update(digest.to_string().as_bytes());
        }
        None => hasher.update([0]),
    }
}

fn finish_sha256(hasher: Sha256Hasher) -> Sha256 {
    let bytes = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for byte in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex.parse().expect("64 lowercase hex digits")
}

/// Normalizes `FileStat::st_mode` to `u32` across Unix platforms (`u16` on macOS, `u32` on Linux).
#[cfg(unix)]
#[allow(clippy::useless_conversion)]
fn unix_stat_mode(st: &nix::sys::stat::FileStat) -> u32 {
    u32::from(st.st_mode)
}

/// Pure Unix ownership and mode check shared by root, subdirectory, and file
/// verification.
pub(super) fn verify_trusted_unix_stat(
    uid: u32,
    mode: u32,
    expected_uid: u32,
    label: &str,
) -> Result<(), String> {
    if uid != expected_uid {
        return Err(format!(
            "cache path {label} is owned by uid {uid}, expected {expected_uid}"
        ));
    }
    if mode & 0o022 != 0 {
        return Err(format!(
            "cache path {label} must not be group- or world-writable"
        ));
    }
    Ok(())
}

/// Resolves `lean` (either a path or a bare executable on `PATH`) and hashes
/// the canonical regular file bytes.
pub(super) fn hash_compiler_executable(lean: &Path) -> Result<Sha256, BuildError> {
    let resolved = if lean.components().nth(1).is_some() {
        fs::canonicalize(lean).map_err(|source| BuildError::Io {
            context: lean.display().to_string(),
            source,
        })?
    } else {
        find_executable_on_path(lean).ok_or_else(|| BuildError::Io {
            context: lean.display().to_string(),
            source: io::Error::new(
                io::ErrorKind::NotFound,
                "compiler executable not found on PATH",
            ),
        })?
    };
    hash_regular_file_direct(&resolved, MAX_COMPILER_BYTES).map_err(|source| BuildError::Io {
        context: resolved.display().to_string(),
        source,
    })
}

fn find_executable_on_path(name: &Path) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(name);
        let Ok(canonical) = fs::canonicalize(&candidate) else {
            continue;
        };
        let Ok(meta) = fs::metadata(&canonical) else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            if meta.permissions().mode() & 0o111 == 0 {
                continue;
            }
        }
        return Some(canonical);
    }
    None
}

fn hash_regular_file_direct(path: &Path, max_bytes: u64) -> io::Result<Sha256> {
    #[cfg(unix)]
    let file = {
        use nix::fcntl::{OFlag, open};
        use nix::sys::stat::{Mode, SFlag, fstat};
        let fd = open(
            path,
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(io::Error::from)?;
        let stat = fstat(&fd).map_err(io::Error::from)?;
        if !SFlag::from_bits_truncate(stat.st_mode).contains(SFlag::S_IFREG) {
            return Err(io::Error::other("not a regular file"));
        }
        File::from(fd)
    };
    #[cfg(not(unix))]
    let file = {
        let meta = fs::symlink_metadata(path)?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(io::Error::other("not a regular file"));
        }
        File::open(path)?
    };
    hash_reader_bounded(file, max_bytes)
}

fn hash_reader_bounded(mut reader: impl Read, max_bytes: u64) -> io::Result<Sha256> {
    let mut hasher = Sha256Hasher::new();
    let mut buf = [0u8; 32 * 1024];
    let mut total: u64 = 0;
    loop {
        let read = reader.read(&mut buf)?;
        if read == 0 {
            break;
        }
        total = total.saturating_add(read as u64);
        if total > max_bytes {
            return Err(io::Error::other("file exceeds cache size limit"));
        }
        hasher.update(&buf[..read]);
    }
    Ok(finish_sha256(hasher))
}

/// Artifact paths relative to `out` for `member.path()`.
struct ArtifactRelPaths {
    olean: PathBuf,
    ilean: PathBuf,
    olean_private: PathBuf,
    olean_server: PathBuf,
    ir: PathBuf,
}

fn artifact_rel_paths(member_path: &str) -> ArtifactRelPaths {
    let base = Path::new(member_path);
    let olean = base.with_extension("olean");
    let ilean = base.with_extension("ilean");
    let olean_private = append_os_suffix(&olean, ".private");
    let olean_server = append_os_suffix(&olean, ".server");
    let ir = base.with_extension("ir");
    ArtifactRelPaths {
        olean,
        ilean,
        olean_private,
        olean_server,
        ir,
    }
}

fn append_os_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut raw: OsString = path.as_os_str().to_os_string();
    raw.push(suffix);
    PathBuf::from(raw)
}

/// Hashes all compiled artifacts present for `member` under `out` without
/// following symlinks. Returns `Ok(None)` when the `.olean` does not exist.
pub(super) fn hash_compiled_artifacts(
    out: &Path,
    member_path: &str,
) -> io::Result<Option<ArtifactDigests>> {
    let rels = artifact_rel_paths(member_path);
    let Some(olean) = hash_under_no_symlink(out, &rels.olean, MAX_ARTIFACT_BYTES)? else {
        return Ok(None);
    };
    let ilean = hash_under_no_symlink(out, &rels.ilean, MAX_ARTIFACT_BYTES)?;
    let olean_private = hash_under_no_symlink(out, &rels.olean_private, MAX_ARTIFACT_BYTES)?;
    let olean_server = hash_under_no_symlink(out, &rels.olean_server, MAX_ARTIFACT_BYTES)?;
    let ir = hash_under_no_symlink(out, &rels.ir, MAX_ARTIFACT_BYTES)?;
    Ok(Some(ArtifactDigests {
        olean,
        ilean,
        olean_private,
        olean_server,
        ir,
    }))
}

fn hash_under_no_symlink(base: &Path, rel: &Path, max_bytes: u64) -> io::Result<Option<Sha256>> {
    match open_regular_under_no_symlink(base, rel) {
        Ok(file) => hash_reader_bounded(file, max_bytes).map(Some),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(err),
    }
}

#[cfg(unix)]
fn open_dir_no_symlink(path: &Path) -> io::Result<std::os::fd::OwnedFd> {
    use nix::errno::Errno;
    use nix::fcntl::{OFlag, open};
    use nix::sys::stat::Mode;

    open(
        path,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => io::Error::other("refusing symlinked directory"),
        Errno::ENOTDIR
            if fs::symlink_metadata(path)
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(false) =>
        {
            io::Error::other("refusing symlinked directory")
        }
        other => io::Error::from(other),
    })
}

#[cfg(unix)]
fn open_regular_under_no_symlink(base: &Path, rel: &Path) -> io::Result<File> {
    use nix::errno::Errno;
    use nix::fcntl::{OFlag, openat};
    use nix::sys::stat::{Mode, SFlag, fstat};

    let mut dir_fd = open_dir_no_symlink(base)?;
    let parts: Vec<&std::ffi::OsStr> = rel
        .components()
        .map(|component| match component {
            Component::Normal(part) => Ok(part),
            _ => Err(io::Error::other("invalid relative artifact path")),
        })
        .collect::<io::Result<Vec<_>>>()?;
    let (file_name, parents) = parts
        .split_last()
        .ok_or_else(|| io::Error::other("empty relative artifact path"))?;

    for parent in parents {
        dir_fd = openat(
            &dir_fd,
            *parent,
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| match errno {
            Errno::ELOOP => io::Error::other("refusing symlink in output path"),
            other => io::Error::from(other),
        })?;
    }

    let file_fd = openat(
        &dir_fd,
        *file_name,
        OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
        Mode::empty(),
    )
    .map_err(|errno| match errno {
        Errno::ELOOP => io::Error::other("refusing symlinked artifact"),
        other => io::Error::from(other),
    })?;
    let stat = fstat(&file_fd).map_err(io::Error::from)?;
    if !SFlag::from_bits_truncate(stat.st_mode).contains(SFlag::S_IFREG) {
        return Err(io::Error::other("artifact is not a regular file"));
    }
    Ok(File::from(file_fd))
}

#[cfg(not(unix))]
fn open_regular_under_no_symlink(base: &Path, rel: &Path) -> io::Result<File> {
    let root_meta = fs::symlink_metadata(base)?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(io::Error::other("refusing symlinked directory"));
    }
    let mut cur = base.to_path_buf();
    for component in rel.components() {
        let Component::Normal(part) = component else {
            return Err(io::Error::other("invalid relative artifact path"));
        };
        cur.push(part);
        let meta = fs::symlink_metadata(&cur)?;
        if meta.file_type().is_symlink() {
            return Err(io::Error::other("refusing symlink in output path"));
        }
    }
    let meta = fs::symlink_metadata(&cur)?;
    if !meta.file_type().is_file() {
        return Err(io::Error::other("artifact is not a regular file"));
    }
    File::open(&cur)
}

/// Pinned handle to the content-addressed cache root.
pub(super) struct CacheStore {
    #[cfg(unix)]
    root_fd: std::os::fd::OwnedFd,
    #[cfg(unix)]
    euid: u32,
    #[cfg(not(unix))]
    root: PathBuf,
}

impl CacheStore {
    /// Opens or creates the cache root directory, refusing symlinks, foreign
    /// ownership, and group- or world-writable directories on Unix.
    pub(super) fn open(dir: &Path) -> Result<Self, BuildError> {
        let dir = super::absolute(dir)?;
        match fs::symlink_metadata(&dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(BuildError::Plan(format!(
                        "cache directory {} must not be a symlink",
                        dir.display()
                    )));
                }
                if !meta.file_type().is_dir() {
                    return Err(BuildError::Plan(format!(
                        "cache path {} is not a directory",
                        dir.display()
                    )));
                }
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                create_private_dir(&dir).map_err(|source| BuildError::Io {
                    context: dir.display().to_string(),
                    source,
                })?;
            }
            Err(source) => {
                return Err(BuildError::Io {
                    context: dir.display().to_string(),
                    source,
                });
            }
        }

        #[cfg(unix)]
        {
            use nix::sys::stat::fstat;
            use nix::unistd::geteuid;

            let euid = geteuid().as_raw();
            let root_fd = open_dir_no_symlink(&dir).map_err(|source| BuildError::Io {
                context: dir.display().to_string(),
                source,
            })?;
            let stat = fstat(&root_fd).map_err(|errno| BuildError::Io {
                context: dir.display().to_string(),
                source: io::Error::from(errno),
            })?;
            verify_trusted_unix_stat(
                stat.st_uid,
                unix_stat_mode(&stat),
                euid,
                &dir.display().to_string(),
            )
            .map_err(BuildError::Plan)?;

            // Verify any pre-existing top-level cache directories immediately
            // so untrusted descendants fail fast before compiling.
            let store = Self { root_fd, euid };
            for top in [CACHE_VERSION_DIR] {
                match store.open_trusted_subdir(&store.root_fd, top, false) {
                    Ok(v_fd) => {
                        for sub in ["blobs", "entries"] {
                            match store.open_trusted_subdir(&v_fd, sub, false) {
                                Ok(_) => {}
                                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                                Err(err) => return Err(BuildError::Plan(err.to_string())),
                            }
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                    Err(err) => return Err(BuildError::Plan(err.to_string())),
                }
            }
            Ok(store)
        }
        #[cfg(not(unix))]
        {
            Ok(Self { root: dir })
        }
    }

    /// Attempts to restore all artifacts for `key` into `out` for `member_path`.
    ///
    /// Any missing, corrupt, symlinked, untrusted, or digest-mismatched entry
    /// cleans up partial output files and returns `None` so the caller compiles
    /// live.
    pub(super) fn try_restore(
        &self,
        key: &Sha256,
        out: &Path,
        member_path: &str,
    ) -> Option<RestoredEntry> {
        let key_hex = key.to_string();
        let entry_bytes = self.read_entry_json(&key_hex).ok()?;
        let entry: CacheEntry = serde_json::from_slice(&entry_bytes).ok()?;
        if entry.schema != CACHE_ENTRY_SCHEMA || entry.key != key_hex {
            return None;
        }
        if entry.output.len() > MAX_CACHED_OUTPUT_BYTES {
            return None;
        }
        let olean = entry.olean_sha256.parse::<Sha256>().ok()?;
        let ilean = entry
            .ilean_sha256
            .as_deref()
            .map(str::parse::<Sha256>)
            .transpose()
            .ok()?;
        let olean_private = entry
            .olean_private_sha256
            .as_deref()
            .map(str::parse::<Sha256>)
            .transpose()
            .ok()?;
        let olean_server = entry
            .olean_server_sha256
            .as_deref()
            .map(str::parse::<Sha256>)
            .transpose()
            .ok()?;
        let ir = entry
            .ir_sha256
            .as_deref()
            .map(str::parse::<Sha256>)
            .transpose()
            .ok()?;

        let rels = artifact_rel_paths(member_path);
        let mut written: Vec<PathBuf> = Vec::with_capacity(5);
        let mut restore_one = |digest: &Sha256, rel: &Path| -> bool {
            let dest = out.join(rel);
            if self.restore_blob_to(digest, &dest).is_ok() {
                written.push(dest);
                true
            } else {
                false
            }
        };

        let mut ok = restore_one(&olean, &rels.olean);
        if ok && let Some(ref digest) = ilean {
            ok = restore_one(digest, &rels.ilean);
        }
        if ok && let Some(ref digest) = olean_private {
            ok = restore_one(digest, &rels.olean_private);
        }
        if ok && let Some(ref digest) = olean_server {
            ok = restore_one(digest, &rels.olean_server);
        }
        if ok && let Some(ref digest) = ir {
            ok = restore_one(digest, &rels.ir);
        }

        if !ok {
            for path in written {
                let _ = fs::remove_file(path);
            }
            return None;
        }

        Some(RestoredEntry {
            artifacts: ArtifactDigests {
                olean,
                ilean,
                olean_private,
                olean_server,
                ir,
            },
            output: entry.output,
        })
    }

    /// Persists one verified compiled entry into the cache.
    ///
    /// Blobs are written and atomically renamed before the entry JSON commit
    /// point. Any I/O or verification error is returned for the caller to
    /// ignore without invalidating the passing build.
    pub(super) fn store(
        &self,
        out: &Path,
        member_path: &str,
        pending: &PendingStore,
    ) -> io::Result<()> {
        if pending.output.len() > MAX_CACHED_OUTPUT_BYTES {
            return Ok(());
        }
        let rels = artifact_rel_paths(member_path);
        self.store_blob_from(out, &rels.olean, &pending.artifacts.olean)?;
        if let Some(ref digest) = pending.artifacts.ilean {
            self.store_blob_from(out, &rels.ilean, digest)?;
        }
        if let Some(ref digest) = pending.artifacts.olean_private {
            self.store_blob_from(out, &rels.olean_private, digest)?;
        }
        if let Some(ref digest) = pending.artifacts.olean_server {
            self.store_blob_from(out, &rels.olean_server, digest)?;
        }
        if let Some(ref digest) = pending.artifacts.ir {
            self.store_blob_from(out, &rels.ir, digest)?;
        }

        let key_hex = pending.key.to_string();
        let entry = CacheEntry {
            schema: CACHE_ENTRY_SCHEMA.to_owned(),
            key: key_hex.clone(),
            olean_sha256: pending.artifacts.olean.to_string(),
            ilean_sha256: pending.artifacts.ilean.map(|d| d.to_string()),
            olean_private_sha256: pending.artifacts.olean_private.map(|d| d.to_string()),
            olean_server_sha256: pending.artifacts.olean_server.map(|d| d.to_string()),
            ir_sha256: pending.artifacts.ir.map(|d| d.to_string()),
            output: pending.output.clone(),
        };
        let encoded = serde_json::to_vec(&entry).map_err(io::Error::other)?;
        if encoded.len() as u64 > MAX_ENTRY_JSON_BYTES {
            return Ok(());
        }
        self.write_entry_json(&key_hex, &encoded)
    }

    #[cfg(unix)]
    fn open_trusted_subdir(
        &self,
        parent: &std::os::fd::OwnedFd,
        name: &str,
        create: bool,
    ) -> io::Result<std::os::fd::OwnedFd> {
        use nix::errno::Errno;
        use nix::fcntl::{OFlag, openat};
        use nix::sys::stat::{Mode, fstat, mkdirat};

        if create {
            match mkdirat(parent, name, Mode::from_bits_truncate(0o700)) {
                Ok(()) | Err(Errno::EEXIST) => {}
                Err(errno) => return Err(io::Error::from(errno)),
            }
        }
        let fd = openat(
            parent,
            name,
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(|errno| match errno {
            Errno::ELOOP => io::Error::other("refusing symlink inside cache"),
            other => io::Error::from(other),
        })?;
        let stat = fstat(&fd).map_err(io::Error::from)?;
        verify_trusted_unix_stat(stat.st_uid, unix_stat_mode(&stat), self.euid, name)
            .map_err(io::Error::other)?;
        Ok(fd)
    }

    #[cfg(unix)]
    fn read_entry_json(&self, key_hex: &str) -> io::Result<Vec<u8>> {
        use nix::fcntl::{OFlag, openat};
        use nix::sys::stat::{Mode, SFlag, fstat};

        let ver = self.open_trusted_subdir(&self.root_fd, CACHE_VERSION_DIR, false)?;
        let entries = self.open_trusted_subdir(&ver, "entries", false)?;
        let shard = self.open_trusted_subdir(&entries, &key_hex[..2], false)?;
        let filename = format!("{key_hex}.json");
        let fd = openat(
            &shard,
            filename.as_str(),
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(io::Error::from)?;
        let stat = fstat(&fd).map_err(io::Error::from)?;
        if !SFlag::from_bits_truncate(stat.st_mode).contains(SFlag::S_IFREG) {
            return Err(io::Error::other("cache entry is not a regular file"));
        }
        verify_trusted_unix_stat(stat.st_uid, unix_stat_mode(&stat), self.euid, &filename)
            .map_err(io::Error::other)?;
        read_bounded_vec(File::from(fd), MAX_ENTRY_JSON_BYTES)
    }

    #[cfg(not(unix))]
    fn read_entry_json(&self, key_hex: &str) -> io::Result<Vec<u8>> {
        let rel = Path::new(CACHE_VERSION_DIR)
            .join("entries")
            .join(&key_hex[..2])
            .join(format!("{key_hex}.json"));
        let file = open_regular_under_no_symlink(&self.root, &rel)?;
        read_bounded_vec(file, MAX_ENTRY_JSON_BYTES)
    }

    #[cfg(unix)]
    fn open_blob_for_read(&self, sha_hex: &str) -> io::Result<File> {
        use nix::fcntl::{OFlag, openat};
        use nix::sys::stat::{Mode, SFlag, fstat};

        let ver = self.open_trusted_subdir(&self.root_fd, CACHE_VERSION_DIR, false)?;
        let blobs = self.open_trusted_subdir(&ver, "blobs", false)?;
        let shard = self.open_trusted_subdir(&blobs, &sha_hex[..2], false)?;
        let fd = openat(
            &shard,
            sha_hex,
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .map_err(io::Error::from)?;
        let stat = fstat(&fd).map_err(io::Error::from)?;
        if !SFlag::from_bits_truncate(stat.st_mode).contains(SFlag::S_IFREG) {
            return Err(io::Error::other("cache blob is not a regular file"));
        }
        verify_trusted_unix_stat(stat.st_uid, unix_stat_mode(&stat), self.euid, sha_hex)
            .map_err(io::Error::other)?;
        Ok(File::from(fd))
    }

    #[cfg(not(unix))]
    fn open_blob_for_read(&self, sha_hex: &str) -> io::Result<File> {
        let rel = Path::new(CACHE_VERSION_DIR)
            .join("blobs")
            .join(&sha_hex[..2])
            .join(sha_hex);
        open_regular_under_no_symlink(&self.root, &rel)
    }

    fn restore_blob_to(&self, expected: &Sha256, dest: &Path) -> io::Result<()> {
        let sha_hex = expected.to_string();
        let mut src = self.open_blob_for_read(&sha_hex)?;
        let parent = dest
            .parent()
            .ok_or_else(|| io::Error::other("artifact path missing parent"))?;
        let tmp_name = unique_temp_name("restore");
        let tmp_path = parent.join(tmp_name);
        let mut guard = PathRemoveGuard::new(tmp_path.clone());

        let mut dst = create_new_private_file(&tmp_path)?;
        let actual = copy_and_hash_bounded(&mut src, &mut dst, MAX_ARTIFACT_BYTES)?;
        dst.flush()?;
        drop(dst);
        if actual != *expected {
            return Err(io::Error::other("cached blob digest mismatch"));
        }
        fs::rename(&tmp_path, dest)?;
        guard.disarm();
        Ok(())
    }

    #[cfg(unix)]
    fn store_blob_from(&self, out: &Path, rel: &Path, expected: &Sha256) -> io::Result<()> {
        use nix::fcntl::{OFlag, openat, renameat};
        use nix::sys::stat::{Mode, SFlag, fstat};

        let sha_hex = expected.to_string();
        let ver = self.open_trusted_subdir(&self.root_fd, CACHE_VERSION_DIR, true)?;
        let blobs = self.open_trusted_subdir(&ver, "blobs", true)?;
        let shard = self.open_trusted_subdir(&blobs, &sha_hex[..2], true)?;

        // Keep an existing blob only if it is regular, trusted, and digest-verified.
        if let Ok(fd) = openat(
            &shard,
            sha_hex.as_str(),
            OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK | OFlag::O_CLOEXEC,
            Mode::empty(),
        ) && fstat(&fd)
            .map(|s| {
                SFlag::from_bits_truncate(s.st_mode).contains(SFlag::S_IFREG)
                    && verify_trusted_unix_stat(s.st_uid, unix_stat_mode(&s), self.euid, &sha_hex)
                        .is_ok()
            })
            .unwrap_or(false)
            && hash_reader_bounded(File::from(fd), MAX_ARTIFACT_BYTES)
                .map(|actual| actual == *expected)
                .unwrap_or(false)
        {
            return Ok(());
        }

        let mut src = open_regular_under_no_symlink(out, rel)?;
        let tmp_name = unique_temp_name("blob");
        let tmp_fd = openat(
            &shard,
            tmp_name.as_str(),
            OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::from_bits_truncate(0o600),
        )
        .map_err(io::Error::from)?;
        let mut guard = DirUnlinkGuard::new(&shard, tmp_name.clone());
        let mut dst = File::from(tmp_fd);
        let actual = copy_and_hash_bounded(&mut src, &mut dst, MAX_ARTIFACT_BYTES)?;
        dst.flush()?;
        drop(dst);
        if actual != *expected {
            return Err(io::Error::other("artifact changed before cache store"));
        }
        renameat(&shard, tmp_name.as_str(), &shard, sha_hex.as_str()).map_err(io::Error::from)?;
        guard.disarm();
        Ok(())
    }

    #[cfg(not(unix))]
    fn store_blob_from(&self, out: &Path, rel: &Path, expected: &Sha256) -> io::Result<()> {
        let sha_hex = expected.to_string();
        let shard_dir = self
            .root
            .join(CACHE_VERSION_DIR)
            .join("blobs")
            .join(&sha_hex[..2]);
        fs::create_dir_all(&shard_dir)?;
        let final_path = shard_dir.join(&sha_hex);
        if let Ok(existing) = hash_regular_file_direct(&final_path, MAX_ARTIFACT_BYTES)
            && existing == *expected
        {
            return Ok(());
        }
        let mut src = open_regular_under_no_symlink(out, rel)?;
        let tmp_path = shard_dir.join(unique_temp_name("blob"));
        let mut guard = PathRemoveGuard::new(tmp_path.clone());
        let mut dst = create_new_private_file(&tmp_path)?;
        let actual = copy_and_hash_bounded(&mut src, &mut dst, MAX_ARTIFACT_BYTES)?;
        dst.flush()?;
        drop(dst);
        if actual != *expected {
            return Err(io::Error::other("artifact changed before cache store"));
        }
        fs::rename(&tmp_path, &final_path)?;
        guard.disarm();
        Ok(())
    }

    #[cfg(unix)]
    fn write_entry_json(&self, key_hex: &str, bytes: &[u8]) -> io::Result<()> {
        use nix::fcntl::{OFlag, openat, renameat};
        use nix::sys::stat::Mode;

        let ver = self.open_trusted_subdir(&self.root_fd, CACHE_VERSION_DIR, true)?;
        let entries = self.open_trusted_subdir(&ver, "entries", true)?;
        let shard = self.open_trusted_subdir(&entries, &key_hex[..2], true)?;
        let tmp_name = unique_temp_name("entry");
        let final_name = format!("{key_hex}.json");
        let tmp_fd = openat(
            &shard,
            tmp_name.as_str(),
            OFlag::O_WRONLY | OFlag::O_CREAT | OFlag::O_EXCL | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::from_bits_truncate(0o600),
        )
        .map_err(io::Error::from)?;
        let mut guard = DirUnlinkGuard::new(&shard, tmp_name.clone());
        let mut dst = File::from(tmp_fd);
        dst.write_all(bytes)?;
        dst.flush()?;
        drop(dst);
        renameat(&shard, tmp_name.as_str(), &shard, final_name.as_str())
            .map_err(io::Error::from)?;
        guard.disarm();
        Ok(())
    }

    #[cfg(not(unix))]
    fn write_entry_json(&self, key_hex: &str, bytes: &[u8]) -> io::Result<()> {
        let shard_dir = self
            .root
            .join(CACHE_VERSION_DIR)
            .join("entries")
            .join(&key_hex[..2]);
        fs::create_dir_all(&shard_dir)?;
        let tmp_path = shard_dir.join(unique_temp_name("entry"));
        let final_path = shard_dir.join(format!("{key_hex}.json"));
        let mut guard = PathRemoveGuard::new(tmp_path.clone());
        let mut dst = create_new_private_file(&tmp_path)?;
        dst.write_all(bytes)?;
        dst.flush()?;
        drop(dst);
        fs::rename(&tmp_path, &final_path)?;
        guard.disarm();
        Ok(())
    }
}

fn create_private_dir(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt as _;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(path)
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(path)
    }
}

fn create_new_private_file(path: &Path) -> io::Result<File> {
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        opts.mode(0o600);
    }
    opts.open(path)
}

fn copy_and_hash_bounded(
    src: &mut impl Read,
    dst: &mut impl Write,
    max_bytes: u64,
) -> io::Result<Sha256> {
    let mut hasher = Sha256Hasher::new();
    let mut buf = [0u8; 32 * 1024];
    let mut total: u64 = 0;
    loop {
        let read = src.read(&mut buf)?;
        if read == 0 {
            break;
        }
        total = total.saturating_add(read as u64);
        if total > max_bytes {
            return Err(io::Error::other("artifact exceeds cache size limit"));
        }
        hasher.update(&buf[..read]);
        dst.write_all(&buf[..read])?;
    }
    Ok(finish_sha256(hasher))
}

fn read_bounded_vec(mut reader: impl Read, max_bytes: u64) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut buf = [0u8; 16 * 1024];
    loop {
        let read = reader.read(&mut buf)?;
        if read == 0 {
            break;
        }
        if (out.len() as u64).saturating_add(read as u64) > max_bytes {
            return Err(io::Error::other("cache entry exceeds size limit"));
        }
        out.extend_from_slice(&buf[..read]);
    }
    Ok(out)
}

fn unique_temp_name(tag: &str) -> String {
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    format!(".tmp.{tag}.{}.{seq}", std::process::id())
}

struct PathRemoveGuard {
    path: Option<PathBuf>,
}

impl PathRemoveGuard {
    const fn new(path: PathBuf) -> Self {
        Self { path: Some(path) }
    }

    fn disarm(&mut self) {
        self.path = None;
    }
}

impl Drop for PathRemoveGuard {
    fn drop(&mut self) {
        if let Some(path) = self.path.take() {
            let _ = fs::remove_file(path);
        }
    }
}

#[cfg(unix)]
struct DirUnlinkGuard<'a> {
    dir_fd: &'a std::os::fd::OwnedFd,
    name: Option<String>,
}

#[cfg(unix)]
impl<'a> DirUnlinkGuard<'a> {
    const fn new(dir_fd: &'a std::os::fd::OwnedFd, name: String) -> Self {
        Self {
            dir_fd,
            name: Some(name),
        }
    }

    fn disarm(&mut self) {
        self.name = None;
    }
}

#[cfg(unix)]
impl Drop for DirUnlinkGuard<'_> {
    fn drop(&mut self) {
        if let Some(name) = self.name.take() {
            let _ = nix::unistd::unlinkat(
                self.dir_fd,
                name.as_str(),
                nix::unistd::UnlinkatFlags::NoRemoveDir,
            );
        }
    }
}
