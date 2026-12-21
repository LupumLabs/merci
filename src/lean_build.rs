//! Lean module sets compiled in import order, several modules at once.
//!
//! [`compile`] compiles each member of a [`ModuleSet`] in place, below its
//! root, with one `lean` into one new output directory that leads the search
//! path: the compile [`ModuleSet`] models. A module reads what it would read
//! compiled by hand, `include_str` files included. A member starts once every
//! import it has in the set has compiled; at most `jobs` run at once. Each
//! module's output goes to the caller's digest as soon as its process ends,
//! so a build holds what the caller keeps, not what `lean` printed.
//!
//! The members are compiled in a priority order: any topological order of
//! the set, its canonical order unless the caller names another. A failure
//! stops launches past it in that order, but members before it still run.
//! The first failure in that order is therefore the one a serial compile in
//! that order meets, whatever the schedule, and every member before it
//! compiled. A member that was not compiled is reported as blocked or
//! skipped, never as compiled. A member already running past a failure is
//! not stopped: the runner offers no cancellation of one process, so the
//! build ends when it finishes or reaches its timeout.
//!
//! Each member's file is compared with the text the set read, through
//! [`HostFiles`], which follows no link on the way, before the first module
//! starts and after the last one ends. That refuses a build whose sources
//! moved on, not one whose sources changed and changed back while it ran:
//! the caller keeps the roots still for the build, as `merci check` does
//! under its workspace lock and pinned input digests.

use std::{
    any::Any,
    collections::BTreeSet,
    fs, io,
    num::NonZeroUsize,
    panic::{self, AssertUnwindSafe},
    path::{self, Path, PathBuf},
    process::Command,
    sync::{Condvar, Mutex, PoisonError},
    thread,
    time::Duration,
};

use mercies::lean::{
    host::HostFiles,
    roots::{Member, MemberId, ModuleSet},
    workspace::{Files as _, LoadError},
};
use thiserror::Error;
use wills::{Sha256, exec};

mod cache;
pub use cache::{BuildCache, CacheStats};

/// Longest a module may run: past it, a deadline is no bound.
pub const MAX_TIMEOUT: Duration = Duration::from_secs(7 * 24 * 60 * 60);

/// How to compile.
#[derive(Clone, Debug)]
pub struct Options {
    /// Most `lean` processes at once.
    pub jobs: NonZeroUsize,
    /// Upper bound for one module, at most [`MAX_TIMEOUT`].
    pub timeout: Duration,
    /// Pass `-DwarningAsError=true`, so a warning fails its module.
    pub warnings_as_errors: bool,
    /// Compile every member whose imports compiled, past any failure.
    pub keep_going: bool,
}

/// The compiler and what it reads besides the set.
#[derive(Clone, Copy, Debug)]
pub struct Compiler<'a> {
    /// The `lean` executable, verified by the caller: a bare name is found
    /// on `PATH`, any other path is taken from the caller's directory.
    pub lean: &'a Path,
    /// Search path entries after the output directory, `:`-separated, for
    /// the imports the set leaves external; may be empty. Relative entries
    /// are taken from the caller's directory.
    pub search: &'a str,
}

/// What became of one member; `T` is what the caller kept of its output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unit<T> {
    /// `lean` exited successfully.
    Compiled(T),
    /// `lean` exited unsuccessfully.
    Rejected(T),
    /// `lean` could not start or finish, as the runner reports it: a
    /// timeout, a cancellation, a missing executable.
    Unfinished(String),
    /// An import of it in the set failed or was blocked.
    Blocked,
    /// Not launched: an earlier failure in priority order stopped the run.
    Skipped,
}

impl<T> Unit<T> {
    const fn failed(&self) -> bool {
        matches!(self, Self::Rejected(_) | Self::Unfinished(_))
    }

    const fn blocked(&self) -> bool {
        matches!(self, Self::Blocked)
    }
}

/// The units of one compile, one per member, in the set's order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Build<T> {
    units: Vec<Unit<T>>,
    /// Member positions in priority order.
    order: Vec<usize>,
    /// Whether each member (by member position) was restored from cache.
    cached: Vec<bool>,
    /// Per-build cache statistics (all zeros when caching was not enabled).
    cache_stats: CacheStats,
}

impl<T> Build<T> {
    /// Every unit, by member position.
    #[must_use]
    pub fn units(&self) -> &[Unit<T>] {
        &self.units
    }

    /// The unit of member `id`.
    #[must_use]
    pub fn unit(&self, id: MemberId) -> Option<&Unit<T>> {
        self.units.get(id.index())
    }

    /// The position of the first failed member in priority order, with its
    /// unit: the failure a serial compile in that order meets.
    #[must_use]
    pub fn failure(&self) -> Option<(usize, &Unit<T>)> {
        self.order
            .iter()
            .map(|&at| (at, &self.units[at]))
            .find(|(_, unit)| unit.failed())
    }

    /// Whether every member compiled.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.units
            .iter()
            .all(|unit| matches!(unit, Unit::Compiled(_)))
    }

    /// Cache statistics for this build (all zeros when compiled without a
    /// [`BuildCache`]).
    #[must_use]
    pub const fn cache_stats(&self) -> CacheStats {
        self.cache_stats
    }

    /// Whether member `id` was restored from the content-addressed cache
    /// without invoking `lean`.
    #[must_use]
    pub fn was_cached(&self, id: MemberId) -> bool {
        self.cached.get(id.index()).copied().unwrap_or(false)
    }
}

/// Why a compile could not run, or its result cannot stand.
#[derive(Debug, Error)]
pub enum BuildError {
    /// A root, a member, or the output directory could not be reached.
    #[error("{context}: {source}")]
    Io {
        /// The path concerned.
        context: String,
        /// The underlying error.
        #[source]
        source: io::Error,
    },
    /// A member's file is not the regular file of the text the set read,
    /// before the build or after it.
    #[error("{0} changed while it was compiled")]
    Changed(PathBuf),
    /// What was asked does not fit the set: roots other than one per root
    /// of the set, a priority order that is not a topological order of every
    /// member, names the set defers, an output directory that is not new, or
    /// a timeout past [`MAX_TIMEOUT`].
    #[error("{0}")]
    Plan(String),
}

fn io_error(path: &Path) -> impl FnOnce(io::Error) -> BuildError + '_ {
    move |source| BuildError::Io {
        context: path.display().to_string(),
        source,
    }
}

/// Member positions in priority order: `order` when given, checked to be a
/// topological order of every member, else the canonical one.
fn priority(set: &ModuleSet, order: Option<&[MemberId]>) -> Result<Vec<usize>, BuildError> {
    let Some(order) = order else {
        return Ok((0..set.len()).collect());
    };
    let mut rank = vec![None; set.len()];
    for (at, id) in order.iter().enumerate() {
        match rank.get_mut(id.index()) {
            Some(slot @ None) => *slot = Some(at),
            _ => {
                return Err(BuildError::Plan(format!(
                    "priority order repeats or exceeds member {}",
                    id.index()
                )));
            }
        }
    }
    if order.len() != set.len() {
        return Err(BuildError::Plan("priority order leaves members out".into()));
    }
    for (at, id) in order.iter().enumerate() {
        let member = &set.members()[id.index()];
        if let Some(import) = member
            .imports()
            .iter()
            .find(|import| rank[import.index()].is_none_or(|before| before > at))
        {
            return Err(BuildError::Plan(format!(
                "priority order puts {} before its import {}",
                member.name().as_str(),
                set.members()[import.index()].name().as_str()
            )));
        }
    }
    Ok(order.iter().map(|id| id.index()).collect())
}

/// Refuses a member whose file, reached without following a link, is not
/// the text the set read: other bytes, a link or a special file on the way,
/// or nothing there any more. A file that cannot be read is an I/O error.
fn unchanged(files: &HostFiles, root: &Path, member: &Member) -> Result<(), BuildError> {
    let limit = u64::try_from(member.text().len()).unwrap_or(u64::MAX);
    let path = root.join(member.path());
    match files.read(member.path(), limit) {
        Ok(bytes) if bytes == member.text().as_bytes() => Ok(()),
        Err(LoadError::Io(_, source))
            if !matches!(
                source.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            Err(BuildError::Io {
                context: path.display().to_string(),
                source,
            })
        }
        Ok(_)
        | Err(
            LoadError::Io(..)
            | LoadError::TooLarge(_)
            | LoadError::Symlink(_)
            | LoadError::NotRegular(_)
            | LoadError::Changed(_),
        ) => Err(BuildError::Changed(path)),
        Err(other) => Err(BuildError::Io {
            context: path.display().to_string(),
            source: io::Error::other(other.to_string()),
        }),
    }
}

/// `path` from the caller's directory.
fn absolute(path: &Path) -> Result<PathBuf, BuildError> {
    path::absolute(path).map_err(io_error(path))
}

/// Compiles `set` into `out`, each member in place below the directory of
/// its root (`roots`, one per [`ModuleSet::roots`]), in priority `order`
/// (see the module documentation), and gives each member's output to
/// `keep` as soon as its process ends. `out` must be new or empty; it is
/// made if missing. Relative paths are taken from the caller's directory.
///
/// # Errors
///
/// [`BuildError::Plan`] for what does not fit the set, [`BuildError::Changed`]
/// for a member that is not the text the set read, before or after the
/// build, and [`BuildError::Io`] when a root, a member or the output
/// directory cannot be reached. A member that does not compile is a
/// [`Unit`] of the returned [`Build`].
pub fn compile<T: Send>(
    set: &ModuleSet,
    roots: &[&Path],
    compiler: &Compiler<'_>,
    out: &Path,
    order: Option<&[MemberId]>,
    options: &Options,
    keep: impl Fn(&Member, String) -> T + Sync,
) -> Result<Build<T>, BuildError> {
    compile_inner(
        set,
        roots,
        compiler,
        out,
        order,
        options,
        None,
        || unreachable!("uncached compile does not revalidate environment"),
        keep,
    )
}

/// Like [`compile`], backed by a content-addressed `.olean` [`BuildCache`].
///
/// Cacheable modules whose compiler binary, environment digest, flags, source
/// bytes, and direct in-set import dependency fingerprints match a verified
/// cache entry are restored into `out` without invoking `lean`, passing the
/// cached compiler output text to `keep`. Modules using compile-time file
/// reads, metaprogramming, elaborator/init attributes, or unverified external
/// imports bypass the cache.
///
/// Newly compiled entries are persisted only after post-build verification
/// confirms that every member source file, the `lean` compiler binary, and
/// `revalidate_environment()` still match their pre-build digests. If any of
/// them changed mid-build, pending stores are discarded and
/// [`BuildError::Changed`] is returned.
///
/// # Errors
///
/// Same as [`compile`], plus [`BuildError::Plan`] or [`BuildError::Io`] when
/// `cache.dir` is invalid (such as a symlink, foreign-owned, group- or
/// world-writable directory, or overlapping with `out`), `compiler.lean` cannot
/// be resolved and hashed, or `revalidate_environment` fails.
#[allow(clippy::too_many_arguments)]
pub fn compile_cached<T: Send>(
    set: &ModuleSet,
    roots: &[&Path],
    compiler: &Compiler<'_>,
    out: &Path,
    order: Option<&[MemberId]>,
    options: &Options,
    cache: &BuildCache,
    revalidate_environment: impl Fn() -> Result<Sha256, String>,
    keep: impl Fn(&Member, String) -> T + Sync,
) -> Result<Build<T>, BuildError> {
    compile_inner(
        set,
        roots,
        compiler,
        out,
        order,
        options,
        Some(cache),
        revalidate_environment,
        keep,
    )
}

struct ActiveCache {
    store: cache::CacheStore,
    compiler_sha256: Sha256,
    environment_digest: Sha256,
    eligibility: Vec<cache::Eligibility>,
    source_sha256s: Vec<Sha256>,
    identities: Mutex<Vec<Option<cache::CompiledIdentity>>>,
    pending_stores: Mutex<cache::PendingStoreBatch>,
    cached_flags: Mutex<Vec<bool>>,
}

#[allow(clippy::too_many_arguments)]
fn compile_inner<T: Send>(
    set: &ModuleSet,
    roots: &[&Path],
    compiler: &Compiler<'_>,
    out: &Path,
    order: Option<&[MemberId]>,
    options: &Options,
    cache_cfg: Option<&BuildCache>,
    revalidate_environment: impl Fn() -> Result<Sha256, String>,
    keep: impl Fn(&Member, String) -> T + Sync,
) -> Result<Build<T>, BuildError> {
    if roots.len() != set.roots().len() {
        return Err(BuildError::Plan(format!(
            "{} root directories for {} roots",
            roots.len(),
            set.roots().len()
        )));
    }
    if let Some(deferred) = set.deferred().first() {
        return Err(BuildError::Plan(format!(
            "{} is deferred: its producer has not run",
            deferred.as_str()
        )));
    }
    if options.timeout > MAX_TIMEOUT {
        return Err(BuildError::Plan(format!(
            "a timeout of {} s is past the bound of {} s",
            options.timeout.as_secs(),
            MAX_TIMEOUT.as_secs()
        )));
    }
    let order = priority(set, order)?;
    let roots = roots
        .iter()
        .map(|root| absolute(root))
        .collect::<Result<Vec<_>, _>>()?;
    let files = roots
        .iter()
        .map(|root| {
            HostFiles::open(root).map_err(|error| BuildError::Io {
                context: root.display().to_string(),
                source: io::Error::other(error.to_string()),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let out = absolute(out)?;
    let active_cache = if let Some(cfg) = cache_cfg {
        let cache_dir = absolute(&cfg.dir)?;
        if cache_dir == out || cache_dir.starts_with(&out) || out.starts_with(&cache_dir) {
            return Err(BuildError::Plan(format!(
                "cache directory {} must not overlap output directory {}",
                cache_dir.display(),
                out.display()
            )));
        }
        let store = cache::CacheStore::open(&cache_dir)?;
        let compiler_sha256 = cache::hash_compiler_executable(compiler.lean)?;
        let eligibility = cache::compute_eligibility(set, &cfg.verified_pure_externals);
        let source_sha256s = set
            .members()
            .iter()
            .map(|member| Sha256::of(member.text().as_bytes()))
            .collect();
        Some(ActiveCache {
            store,
            compiler_sha256,
            environment_digest: cfg.environment_digest,
            eligibility,
            source_sha256s,
            identities: Mutex::new(vec![None; set.len()]),
            pending_stores: Mutex::new(cache::PendingStoreBatch::default()),
            cached_flags: Mutex::new(vec![false; set.len()]),
        })
    } else {
        None
    };
    fs::create_dir_all(&out).map_err(io_error(&out))?;
    if fs::read_dir(&out).map_err(io_error(&out))?.next().is_some() {
        return Err(BuildError::Plan(format!(
            "output directory {} is not empty",
            out.display()
        )));
    }
    // A path with a directory in it would otherwise be taken from a root.
    let lean = if compiler.lean.components().nth(1).is_some() {
        absolute(compiler.lean)?
    } else {
        compiler.lean.to_path_buf()
    };
    let mut search = out.display().to_string();
    for entry in compiler.search.split(':').filter(|entry| !entry.is_empty()) {
        search.push(':');
        search.push_str(&absolute(Path::new(entry))?.display().to_string());
    }
    for member in set.members() {
        let root = member.root();
        unchanged(&files[root], &roots[root], member)?;
        let olean = out.join(member.path());
        if let Some(parent) = olean.parent() {
            fs::create_dir_all(parent).map_err(io_error(parent))?;
        }
    }
    let mut rank = vec![0; set.len()];
    for (at, &member) in order.iter().enumerate() {
        rank[member] = at;
    }
    let imports: Vec<Vec<usize>> = order
        .iter()
        .map(|&member| {
            set.members()[member]
                .imports()
                .iter()
                .map(|id| rank[id.index()])
                .collect()
        })
        .collect();
    let ranked = schedule(&imports, options.jobs, options.keep_going, |at| {
        let member_idx = order[at];
        let member = &set.members()[member_idx];
        let (input_fingerprint, eligible) = if let Some(ctx) = active_cache.as_ref() {
            let ids = ctx
                .identities
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let fp = cache::compute_input_fingerprint(
                &ctx.compiler_sha256,
                &ctx.environment_digest,
                options,
                set,
                member,
                &ctx.source_sha256s[member_idx],
                &ids,
            );
            (
                fp,
                ctx.eligibility[member_idx] == cache::Eligibility::Cacheable,
            )
        } else {
            (None, false)
        };

        if eligible
            && let (Some(ctx), Some(key)) = (active_cache.as_ref(), input_fingerprint)
            && let Some(restored) = ctx.store.try_restore(&key, &out, member.path())
        {
            let dep_fp = cache::compute_dep_fingerprint(&key, &restored.artifacts);
            ctx.identities
                .lock()
                .unwrap_or_else(PoisonError::into_inner)[member_idx] =
                Some(cache::CompiledIdentity {
                    source_sha256: ctx.source_sha256s[member_idx],
                    artifacts: Some(restored.artifacts),
                    dep_fingerprint: Some(dep_fp),
                });
            ctx.cached_flags
                .lock()
                .unwrap_or_else(PoisonError::into_inner)[member_idx] = true;
            return Unit::Compiled(keep(member, restored.output));
        }

        let root = &roots[member.root()];
        let olean = out.join(member.path()).with_extension("olean");
        let mut command = Command::new(&lean);
        command
            .current_dir(root)
            .env("LEAN_PATH", &search)
            .arg(format!("--root={}", root.display()))
            .arg("-o")
            .arg(&olean)
            .arg("-i")
            .arg(olean.with_extension("ilean"));
        if options.warnings_as_errors {
            command.arg("-DwarningAsError=true");
        }
        command.arg(member.path());
        match exec::run(&mut command, None, options.timeout) {
            Ok(ran) if ran.status.success() => {
                let text = ran.text();
                if let Some(ctx) = active_cache.as_ref() {
                    let artifacts = cache::hash_compiled_artifacts(&out, member.path())
                        .ok()
                        .flatten();
                    let dep_fp = match (input_fingerprint, artifacts.as_ref()) {
                        (Some(fp), Some(art)) => Some(cache::compute_dep_fingerprint(&fp, art)),
                        _ => None,
                    };
                    ctx.identities
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)[member_idx] =
                        Some(cache::CompiledIdentity {
                            source_sha256: ctx.source_sha256s[member_idx],
                            artifacts: artifacts.clone(),
                            dep_fingerprint: dep_fp,
                        });
                    if eligible
                        && text.len() <= cache::MAX_CACHED_OUTPUT_BYTES
                        && let (Some(key), Some(artifacts)) = (input_fingerprint, artifacts)
                    {
                        let mut pending = ctx
                            .pending_stores
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner);
                        if pending.output_bytes.saturating_add(text.len())
                            <= cache::MAX_PENDING_OUTPUT_BYTES
                        {
                            pending.output_bytes += text.len();
                            pending.entries.push(cache::PendingStore {
                                member_index: member_idx,
                                key,
                                artifacts,
                                output: text.clone(),
                            });
                        }
                    }
                }
                Unit::Compiled(keep(member, text))
            }
            Ok(ran) => Unit::Rejected(keep(member, ran.text())),
            Err(reason) => Unit::Unfinished(reason),
        }
    });
    for member in set.members() {
        let root = member.root();
        unchanged(&files[root], &roots[root], member)?;
    }

    let mut units: Vec<Option<Unit<T>>> = std::iter::repeat_with(|| None).take(set.len()).collect();
    for (at, unit) in ranked.into_iter().enumerate() {
        units[order[at]] = Some(unit);
    }
    let units: Vec<Unit<T>> = units
        .into_iter()
        .map(|unit| unit.unwrap_or(Unit::Skipped))
        .collect();

    let (cached, cache_stats) = if let Some(ctx) = active_cache {
        // Revalidate compiler binary and external environment before accepting
        // cache hits or publishing newly compiled entries.
        let compiler_after = cache::hash_compiler_executable(compiler.lean)?;
        if compiler_after != ctx.compiler_sha256 {
            return Err(BuildError::Changed(compiler.lean.to_path_buf()));
        }
        let env_after = revalidate_environment().map_err(|reason| BuildError::Io {
            context: "cache environment revalidation".to_owned(),
            source: io::Error::other(reason),
        })?;
        if env_after != ctx.environment_digest {
            return Err(BuildError::Changed(PathBuf::from(
                "external build environment",
            )));
        }

        let pending = ctx
            .pending_stores
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        for item in &pending.entries {
            let member_path = set.members()[item.member_index].path();
            let _ = ctx.store.store(&out, member_path, item);
        }
        let cached = ctx
            .cached_flags
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        let mut stats = CacheStats::default();
        for (idx, unit) in units.iter().enumerate() {
            if cached[idx] {
                stats.hits += 1;
            } else if matches!(
                unit,
                Unit::Compiled(_) | Unit::Rejected(_) | Unit::Unfinished(_)
            ) {
                if ctx.eligibility[idx] == cache::Eligibility::Bypassed {
                    stats.bypassed += 1;
                } else {
                    stats.misses += 1;
                }
            }
        }
        (cached, stats)
    } else {
        (vec![false; set.len()], CacheStats::default())
    };

    Ok(Build {
        units,
        order,
        cached,
        cache_stats,
    })
}

/// What the workers share.
struct Run<T> {
    /// Imports each node waits on.
    waiting: Vec<usize>,
    /// Nodes whose imports all compiled, not yet launched.
    ready: BTreeSet<usize>,
    /// Nodes from this one on are not launched: the least failure so far.
    bound: usize,
    running: usize,
    units: Vec<Option<Unit<T>>>,
    /// The first panic of `run`, raised again once every worker stopped.
    panic: Option<Box<dyn Any + Send>>,
}

/// Runs `run` on each node of the order `imports` describes (each node's
/// imports, all before it), once each node's imports have succeeded, at
/// most `jobs` at once, ready nodes least first. Without `keep_going`, a
/// failure at a node stops launches of later nodes but not of earlier ones.
fn schedule<T: Send>(
    imports: &[Vec<usize>],
    jobs: NonZeroUsize,
    keep_going: bool,
    run: impl Fn(usize) -> Unit<T> + Sync,
) -> Vec<Unit<T>> {
    let len = imports.len();
    let mut importers = vec![Vec::new(); len];
    for (node, needs) in imports.iter().enumerate() {
        for &needed in needs {
            importers[needed].push(node);
        }
    }
    let state = Mutex::new(Run {
        waiting: imports.iter().map(Vec::len).collect(),
        ready: (0..len).filter(|&node| imports[node].is_empty()).collect(),
        bound: len,
        running: 0,
        units: std::iter::repeat_with(|| None).take(len).collect(),
        panic: None,
    });
    let wake = Condvar::new();
    let lock = || state.lock().unwrap_or_else(PoisonError::into_inner);
    let worker = || {
        loop {
            let node = {
                let mut shared = lock();
                loop {
                    if let Some(&next) = shared.ready.first()
                        && next < shared.bound
                    {
                        let _ = shared.ready.pop_first();
                        shared.running += 1;
                        break Some(next);
                    }
                    if shared.running == 0 {
                        break None;
                    }
                    shared = wake.wait(shared).unwrap_or_else(PoisonError::into_inner);
                }
            };
            let Some(node) = node else {
                wake.notify_all();
                return;
            };
            // A panic must not strand the other workers waiting on it.
            let ran = panic::catch_unwind(AssertUnwindSafe(|| run(node)));
            let mut shared = lock();
            shared.running -= 1;
            let unit = match ran {
                Ok(unit) => unit,
                Err(payload) => {
                    shared.bound = 0;
                    let _ = shared.panic.get_or_insert(payload);
                    Unit::Unfinished("the runner panicked".into())
                }
            };
            if unit.failed() {
                if !keep_going {
                    shared.bound = shared.bound.min(node);
                }
            } else {
                for &importer in &importers[node] {
                    shared.waiting[importer] -= 1;
                    if shared.waiting[importer] == 0 {
                        let _ = shared.ready.insert(importer);
                    }
                }
            }
            shared.units[node] = Some(unit);
            drop(shared);
            wake.notify_all();
        }
    };
    thread::scope(|scope| {
        for _ in 1..jobs.get().min(len.max(1)) {
            let _ = scope.spawn(worker);
        }
        worker();
    });
    let shared = state.into_inner().unwrap_or_else(PoisonError::into_inner);
    if let Some(payload) = shared.panic {
        panic::resume_unwind(payload);
    }
    let mut units: Vec<Unit<T>> = Vec::with_capacity(len);
    for (node, unit) in shared.units.into_iter().enumerate() {
        let unit = unit.unwrap_or_else(|| {
            // Imports come first, so theirs are settled already.
            if imports[node]
                .iter()
                .any(|&needed| units[needed].failed() || units[needed].blocked())
            {
                Unit::Blocked
            } else {
                Unit::Skipped
            }
        });
        units.push(unit);
    }
    units
}

#[cfg(test)]
mod tests;
