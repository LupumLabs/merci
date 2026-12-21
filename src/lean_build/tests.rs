//! The schedule over generated import orders, and `compile` over a stand-in
//! `lean` that checks what a real one would need.

use std::{
    collections::BTreeSet,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

use mercies::lean::{host::HostFiles, name::ModuleName, roots::SourceRoots};
use proptest::prelude::*;

use super::*;

/// An order: each node imports some earlier nodes.
fn order() -> impl Strategy<Value = Vec<Vec<usize>>> {
    (0..14_usize).prop_flat_map(|len| {
        (0..len)
            .map(|node| prop::collection::btree_set(0..node.max(1), 0..=node.min(3)))
            .collect::<Vec<_>>()
            .prop_map(|sets| {
                sets.into_iter()
                    .enumerate()
                    .map(|(node, set)| set.into_iter().filter(|&to| to < node).collect())
                    .collect()
            })
    })
}

/// What a schedule did, observed from inside `run`.
#[derive(Default)]
struct Trace {
    started: Mutex<Vec<usize>>,
    finished: Mutex<BTreeSet<usize>>,
    running: AtomicUsize,
    most: AtomicUsize,
}

fn observe(
    imports: &[Vec<usize>],
    fails: &BTreeSet<usize>,
    jobs: usize,
    keep_going: bool,
) -> (Vec<Unit<String>>, Trace) {
    let trace = Trace::default();
    let units = schedule(
        imports,
        NonZeroUsize::new(jobs).unwrap(),
        keep_going,
        |node| {
            {
                let finished = trace.finished.lock().unwrap();
                assert!(
                    imports[node].iter().all(|needed| finished.contains(needed)),
                    "{node} started before its imports compiled"
                );
            }
            trace.started.lock().unwrap().push(node);
            let now = trace.running.fetch_add(1, Ordering::SeqCst) + 1;
            let _ = trace.most.fetch_max(now, Ordering::SeqCst);
            for _ in 0..node % 3 {
                thread::yield_now();
            }
            let _ = trace.running.fetch_sub(1, Ordering::SeqCst);
            if fails.contains(&node) {
                Unit::Rejected(format!("{node}"))
            } else {
                let _ = trace.finished.lock().unwrap().insert(node);
                Unit::Compiled(String::new())
            }
        },
    );
    (units, trace)
}

proptest! {
    #[test]
    fn a_failure_is_the_one_the_serial_order_meets(
        imports in order(),
        fails in prop::collection::btree_set(0..14_usize, 0..3),
        jobs in 1..5_usize,
    ) {
        let (units, trace) = observe(&imports, &fails, jobs, false);
        prop_assert!(trace.most.load(Ordering::SeqCst) <= jobs);
        let started = trace.started.into_inner().unwrap();
        prop_assert_eq!(
            started.iter().collect::<BTreeSet<_>>().len(),
            started.len(),
            "a node ran twice"
        );
        let first = fails.iter().copied().find(|&node| node < imports.len());
        let build = Build {
            units: units.clone(),
            order: (0..imports.len()).collect(),
            cached: vec![false; imports.len()],
            cache_stats: CacheStats::default(),
        };
        match first {
            None => prop_assert!(build.passed()),
            Some(first) => {
                prop_assert!(units[..first].iter().all(|unit| matches!(unit, Unit::Compiled(_))));
                prop_assert_eq!(&units[first], &Unit::Rejected(first.to_string()));
                prop_assert_eq!(build.failure().map(|(at, _)| at), Some(first));
                prop_assert!(!build.passed());
                if jobs == 1 {
                    prop_assert_eq!(started, (0..=first).collect::<Vec<_>>());
                }
            }
        }
        for (node, unit) in units.iter().enumerate() {
            let imported = imports[node].iter().map(|&needed| &units[needed]);
            match unit {
                Unit::Compiled(_) | Unit::Rejected(_) => {
                    prop_assert!(imported.clone().all(|unit| matches!(unit, Unit::Compiled(_))));
                }
                Unit::Blocked => prop_assert!(imported.clone().any(|unit| unit.failed() || *unit == Unit::Blocked)),
                Unit::Skipped => {
                    prop_assert!(first.is_some_and(|first| node > first));
                    prop_assert!(!imported.clone().any(|unit| unit.failed() || *unit == Unit::Blocked));
                }
                Unit::Unfinished(_) => prop_assert!(false, "no run was unfinished"),
            }
        }
    }

    #[test]
    fn keep_going_compiles_everything_a_failure_does_not_block(
        imports in order(),
        fails in prop::collection::btree_set(0..14_usize, 0..3),
        jobs in 1..5_usize,
    ) {
        let (units, trace) = observe(&imports, &fails, jobs, true);
        prop_assert!(trace.most.load(Ordering::SeqCst) <= jobs);
        for (node, unit) in units.iter().enumerate() {
            let clear = imports[node].iter().all(|&needed| matches!(units[needed], Unit::Compiled(_)));
            let expected = if !clear {
                Unit::Blocked
            } else if fails.contains(&node) {
                Unit::Rejected(node.to_string())
            } else {
                Unit::Compiled(String::new())
            };
            prop_assert_eq!(unit, &expected);
        }
    }
}

#[test]
fn a_panicking_run_stops_the_schedule_and_is_raised() {
    // Node 2 becomes ready only after node 1 panicked: nothing may start it,
    // even when the schedule keeps going past failures.
    let imports = vec![vec![], vec![], vec![0]];
    let late = AtomicUsize::new(0);
    let panicking = AtomicUsize::new(0);
    let raised = std::panic::catch_unwind(|| {
        schedule(&imports, NonZeroUsize::new(2).unwrap(), true, |node| {
            match node {
                // Ends well after node 1 has begun to panic.
                0 => {
                    while panicking.load(Ordering::SeqCst) == 0 {
                        thread::yield_now();
                    }
                    thread::sleep(Duration::from_millis(500));
                }
                1 => {
                    let _ = panicking.fetch_add(1, Ordering::SeqCst);
                    panic!("run panicked at {node}")
                }
                _ => {
                    let _ = late.fetch_add(1, Ordering::SeqCst);
                }
            }
            Unit::Compiled(String::new())
        })
    });
    assert!(raised.is_err());
    assert_eq!(late.load(Ordering::SeqCst), 0);
}

/// Every node of `rendezvous` waits, up to a deadline, until all of them
/// run at once: under a schedule that runs them one at a time, they fail.
/// Any other node is slow, so idle workers are parked when it ends.
fn meet(arrived: &AtomicUsize, rendezvous: &[usize], node: usize) -> Unit<()> {
    if !rendezvous.contains(&node) {
        thread::sleep(Duration::from_millis(200));
        return Unit::Compiled(());
    }
    let _ = arrived.fetch_add(1, Ordering::SeqCst);
    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    while arrived.load(Ordering::SeqCst) < rendezvous.len() && std::time::Instant::now() < deadline
    {
        thread::yield_now();
    }
    if arrived.load(Ordering::SeqCst) >= rendezvous.len() {
        Unit::Compiled(())
    } else {
        Unit::Rejected(())
    }
}

#[test]
fn independent_nodes_run_at_once() {
    // Ready from the start, and ready together only once their import
    // compiled: the second needs every worker awake and waiting.
    for (imports, rendezvous) in [
        (vec![vec![], vec![]], vec![0, 1]),
        (vec![vec![], vec![0], vec![0], vec![0]], vec![1, 2, 3]),
    ] {
        let arrived = AtomicUsize::new(0);
        let units = schedule(
            &imports,
            NonZeroUsize::new(rendezvous.len()).unwrap(),
            false,
            |node| meet(&arrived, &rendezvous, node),
        );
        assert!(
            units.iter().all(|unit| *unit == Unit::Compiled(())),
            "{units:?}"
        );
    }
}

#[test]
fn an_empty_order_compiles_nothing() {
    let units: Vec<Unit<()>> = schedule(&[], NonZeroUsize::new(4).unwrap(), false, |_| {
        unreachable!("no node to run")
    });
    assert!(units.is_empty());
    assert!(
        Build {
            units,
            order: Vec::new(),
            cached: Vec::new(),
            cache_stats: CacheStats::default(),
        }
        .passed()
    );
}

/// A stand-in `lean`: refuses to run before an import's output exists below
/// the first search path entry, needs `data.txt` beside the module when it
/// says `DATA`, as `include_str` would, fails a module saying `FAIL`, hangs on one saying `HANG`, and
/// otherwise writes its outputs and echoes where it ran.
#[cfg(unix)]
const LEAN: &str = r#"#!/bin/sh
for arg; do file=$arg; done
while [ $# -gt 1 ]; do
  case $1 in -o) olean=$2;; -i) ilean=$2;; esac
  shift
done
first=${LEAN_PATH%%:*}
while IFS= read -r line; do
  case $line in
    "import Ext."*) ;;
    "import "*) path=$(printf '%s' "${line#import }" | tr . /)
      [ -f "$first/$path.olean" ] || { echo "$file: unknown $path"; exit 3; } ;;
  esac
done < "$file"
grep -q DATA "$file" && { [ -f "$(dirname "$file")/data.txt" ] || { echo "$file: no data.txt"; exit 4; }; }
grep -q HANG "$file" && sleep 30
grep -q FAIL "$file" && { echo "$file:1:0: error: refused"; exit 1; }
: > "$olean"; : > "$ilean"
echo "$file root=$PWD path=$LEAN_PATH"
"#;

#[cfg(unix)]
mod stand_in {
    use std::os::unix::fs::PermissionsExt as _;

    use super::*;
    use crate::capture::toolchain::ScratchDir;

    pub(super) struct Fixture {
        pub(super) scratch: ScratchDir,
        pub(super) lean: PathBuf,
        pub(super) source: PathBuf,
    }

    impl Fixture {
        pub(super) fn new(files: &[(&str, &str)]) -> Self {
            let scratch = ScratchDir::create("lean-build", false).unwrap();
            let lean = scratch.path().join("lean");
            fs::write(&lean, LEAN).unwrap();
            fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();
            let source = scratch.path().join("src");
            for (path, text) in files {
                let file = source.join(path);
                fs::create_dir_all(file.parent().unwrap()).unwrap();
                fs::write(file, text).unwrap();
            }
            Self {
                scratch,
                lean,
                source,
            }
        }

        pub(super) fn set(&self, entries: &[&str]) -> ModuleSet {
            let files = HostFiles::open(&self.source).unwrap();
            let entries: Vec<ModuleName> = entries
                .iter()
                .map(|entry| ModuleName::new(entry).unwrap())
                .collect();
            SourceRoots::index(&[("src", &files)])
                .unwrap()
                .close(&entries, &BTreeSet::new())
                .unwrap()
        }

        pub(super) fn compile(
            &self,
            set: &ModuleSet,
            out: &Path,
            order: Option<&[MemberId]>,
            timeout: Duration,
        ) -> Result<Build<String>, BuildError> {
            self.compile_with(set, &self.lean, "/ext/lib", out, order, timeout)
        }

        pub(super) fn compile_with(
            &self,
            set: &ModuleSet,
            lean: &Path,
            search: &str,
            out: &Path,
            order: Option<&[MemberId]>,
            timeout: Duration,
        ) -> Result<Build<String>, BuildError> {
            compile(
                set,
                &[self.source.as_path()],
                &Compiler { lean, search },
                out,
                order,
                &Options {
                    jobs: NonZeroUsize::new(3).unwrap(),
                    timeout,
                    warnings_as_errors: true,
                    keep_going: false,
                },
                |_, text| text,
            )
        }
    }
}

#[cfg(unix)]
#[test]
fn compile_runs_in_place_the_bytes_the_set_read() {
    let fixture = stand_in::Fixture::new(&[
        ("Merci/A.lean", "import Ext.Lib\n-- DATA\n"),
        ("Merci/data.txt", "read beside its module\n"),
        ("Merci/B.lean", "import Merci.A\n"),
        ("Top.lean", "import Merci.B\nimport Merci.A\n"),
    ]);
    let set = fixture.set(&["Top"]);
    let out = fixture.scratch.path().join("out");
    let minute = Duration::from_secs(60);
    // A member that is not the text the set read refuses the build.
    fs::write(fixture.source.join("Merci/A.lean"), "FAIL\n").unwrap();
    assert!(matches!(
        fixture.compile(&set, &out, None, minute),
        Err(BuildError::Changed(at)) if at.ends_with("Merci/A.lean")
    ));
    fs::write(
        fixture.source.join("Merci/A.lean"),
        "import Ext.Lib\n-- DATA\n",
    )
    .unwrap();
    // Relative to the caller, the compiler, a search entry and the output
    // directory are taken from the caller's directory.
    let here = std::env::current_dir().unwrap();
    let out = fixture.scratch.path().join("out-relative");
    let build = fixture
        .compile_with(
            &set,
            &pathdiff(&fixture.lean, &here),
            &pathdiff(Path::new("/ext/lib"), &here).display().to_string(),
            &pathdiff(&out, &here),
            None,
            minute,
        )
        .unwrap();
    assert!(build.passed(), "{build:?}");
    let Unit::Compiled(text) = &build.units()[2] else {
        panic!("Top did not compile: {build:?}");
    };
    let (root, path) = text
        .trim()
        .strip_prefix("Top.lean root=")
        .and_then(|rest| rest.split_once(" path="))
        .unwrap();
    assert_eq!(Path::new(root), fs::canonicalize(&fixture.source).unwrap());
    let (first, rest) = path.split_once(':').unwrap();
    assert!(Path::new(first).is_absolute() && Path::new(rest).is_absolute());
    assert!(rest.ends_with("/ext/lib"), "{rest}");
    assert_eq!(
        fs::canonicalize(first).unwrap(),
        fs::canonicalize(&out).unwrap()
    );
    assert!(out.join("Merci/B.olean").is_file() && out.join("Merci/B.ilean").is_file());
}

#[cfg(unix)]
#[test]
fn what_does_not_fit_the_set_is_refused_before_lean_runs() {
    let fixture = stand_in::Fixture::new(&[
        ("Merci/A.lean", "-- FAIL\n"),
        ("Merci/P.lean", "import Merci.Gen\n"),
    ]);
    let minute = Duration::from_secs(60);
    let set = fixture.set(&["Merci.A"]);
    let fresh = |name: &str| fixture.scratch.path().join(name);
    // An output directory with anything in it could shadow the search path.
    fs::create_dir_all(fresh("used/Stale")).unwrap();
    assert!(matches!(
        fixture.compile(&set, &fresh("used"), None, minute),
        Err(BuildError::Plan(_))
    ));
    // A deadline past the bound, before any module starts.
    assert!(matches!(
        fixture.compile(&set, &fresh("late"), None, Duration::MAX),
        Err(BuildError::Plan(_))
    ));
    assert!(!fresh("late").exists());
    // A producer's output the set defers is not compiled here.
    let files = HostFiles::open(&fixture.source).unwrap();
    let deferred = SourceRoots::index(&[("src", &files)])
        .unwrap()
        .close(
            &[ModuleName::new("Merci.P").unwrap()],
            &BTreeSet::from([ModuleName::new("Merci.Gen").unwrap()]),
        )
        .unwrap();
    assert!(matches!(
        fixture.compile(&deferred, &fresh("deferred"), None, minute),
        Err(BuildError::Plan(text)) if text.contains("Merci.Gen")
    ));
    // A directory swapped for a link to the same bytes is not the tree read.
    let moved = fixture.scratch.path().join("moved");
    fs::rename(fixture.source.join("Merci"), &moved).unwrap();
    std::os::unix::fs::symlink(&moved, fixture.source.join("Merci")).unwrap();
    assert!(matches!(
        fixture.compile(&set, &fresh("linked"), None, minute),
        Err(BuildError::Changed(at)) if at.ends_with("Merci/A.lean")
    ));
}

#[cfg(unix)]
#[test]
fn an_unreadable_member_is_an_io_error_not_a_change() {
    use std::os::unix::fs::PermissionsExt as _;

    let fixture = stand_in::Fixture::new(&[("A.lean", "")]);
    let set = fixture.set(&["A"]);
    let file = fixture.source.join("A.lean");
    fs::set_permissions(&file, fs::Permissions::from_mode(0o000)).unwrap();
    // Unless permissions do not bind, as for a superuser.
    let unreadable = fs::File::open(&file).is_err();
    let result = fixture.compile(
        &set,
        &fixture.scratch.path().join("out"),
        None,
        Duration::from_secs(60),
    );
    fs::set_permissions(&file, fs::Permissions::from_mode(0o644)).unwrap();
    if unreadable {
        assert!(matches!(result, Err(BuildError::Io { .. })), "{result:?}");
    }
}

#[cfg(unix)]
#[test]
fn a_build_keeps_only_what_the_caller_digests() {
    let fixture = stand_in::Fixture::new(&[("A.lean", ""), ("B.lean", "import A\n")]);
    let set = fixture.set(&["B"]);
    let build = compile(
        &set,
        &[fixture.source.as_path()],
        &Compiler {
            lean: &fixture.lean,
            search: "",
        },
        &fixture.scratch.path().join("out"),
        None,
        &Options {
            jobs: NonZeroUsize::new(2).unwrap(),
            timeout: Duration::from_secs(60),
            warnings_as_errors: false,
            keep_going: false,
        },
        |member, text| (member.name().as_str().to_owned(), text.len()),
    )
    .unwrap();
    let kept: Vec<&str> = build
        .units()
        .iter()
        .map(|unit| match unit {
            Unit::Compiled((name, len)) if *len > 0 => name.as_str(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(kept, ["A", "B"]);
}

/// `path` relative to `base`, through `..` where needed.
fn pathdiff(path: &Path, base: &Path) -> PathBuf {
    let path: Vec<_> = path.components().collect();
    let base: Vec<_> = base.components().collect();
    let shared = path
        .iter()
        .zip(&base)
        .take_while(|(left, right)| left == right)
        .count();
    let mut relative: PathBuf = base[shared..].iter().map(|_| "..").collect();
    relative.extend(&path[shared..]);
    relative
}

#[cfg(unix)]
#[test]
fn a_failure_is_reported_in_the_priority_order_asked_for() {
    let fixture = stand_in::Fixture::new(&[
        ("X.lean", "-- FAIL\n"),
        ("Y.lean", "-- FAIL\n"),
        ("Z.lean", "import X\nimport Y\n"),
    ]);
    let set = fixture.set(&["Z"]);
    let minute = Duration::from_secs(60);
    let ids = |names: &[&str]| -> Vec<MemberId> {
        names
            .iter()
            .map(|name| set.position(&ModuleName::new(name).unwrap()).unwrap())
            .collect()
    };
    for (order, first) in [(None, "X"), (Some(ids(&["Y", "X", "Z"])), "Y")] {
        let out = fixture.scratch.path().join(format!("out-{first}"));
        let build = fixture
            .compile(&set, &out, order.as_deref(), minute)
            .unwrap();
        let (at, unit) = build.failure().unwrap();
        assert_eq!(set.members()[at].name().as_str(), first);
        assert!(matches!(unit, Unit::Rejected(text) if text.contains("error: refused")));
        assert_eq!(build.units()[2], Unit::Blocked);
    }
    for bad in [
        ids(&["Z", "X", "Y"]),
        ids(&["X", "Y"]),
        ids(&["X", "X", "Z"]),
    ] {
        let out = fixture.scratch.path().join("out-bad");
        assert!(matches!(
            fixture.compile(&set, &out, Some(&bad), minute),
            Err(BuildError::Plan(_))
        ));
    }
    // A run that outlives its deadline is unfinished, not rejected.
    fs::write(fixture.source.join("X.lean"), "-- HANG\n").unwrap();
    let set = fixture.set(&["X"]);
    let out = fixture.scratch.path().join("out-hang");
    let build = fixture
        .compile(&set, &out, None, Duration::from_millis(300))
        .unwrap();
    assert!(
        matches!(build.failure(), Some((0, Unit::Unfinished(_)))),
        "{build:?}"
    );
}

#[cfg(unix)]
mod cache_tests {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    use super::*;
    use crate::capture::toolchain::ScratchDir;

    /// Stand-in `lean` that records every live invocation in `INVOCATIONS_LOG`,
    /// writes distinct `.olean`, `.ilean`, `.olean.private`, and `.olean.server`
    /// outputs derived from the source (plus `data.txt` when `include_str` is
    /// present), honors `-DwarningAsError=true` on `-- WARN`, fails on `-- FAIL`,
    /// and optionally mutates a file on `-- MUTATE`.
    const LOGGING_LEAN: &str = r#"#!/bin/sh
warn_err=0
for arg; do
  case "$arg" in
    -DwarningAsError=true) warn_err=1 ;;
  esac
  file=$arg
done
while [ $# -gt 1 ]; do
  case $1 in -o) olean=$2;; -i) ilean=$2;; esac
  shift
done
if [ -n "$INVOCATIONS_LOG" ]; then
  printf '%s\n' "$file" >> "$INVOCATIONS_LOG"
fi
first=${LEAN_PATH%%:*}
while IFS= read -r line; do
  case $line in
    "import Ext."*) ;;
    "import "*) path=$(printf '%s' "${line#import }" | tr . /)
      [ -f "$first/$path.olean" ] || { echo "$file: unknown $path"; exit 3; } ;;
  esac
done < "$file"
grep -q "FAIL" "$file" && { echo "$file:1:0: error: refused"; exit 1; }
if grep -q "WARN" "$file"; then
  echo "$file:1:0: warning: synthetic"
  if [ "$warn_err" -eq 1 ]; then exit 1; fi
fi
if grep -q "MUTATE" "$file"; then
  printf '\n-- mutated mid-build\n' >> "$file"
fi
extra=""
if grep -q "include_str" "$file" && [ -f "$(dirname "$file")/data.txt" ]; then
  extra=$(cat "$(dirname "$file")/data.txt")
fi
printf 'olean:%s:%s:%s\n' "$file" "$(cat "$file")" "$extra" > "$olean"
printf 'ilean:%s\n' "$file" > "$ilean"
printf 'priv:%s\n' "$file" > "$olean.private"
printf 'srv:%s\n' "$file" > "$olean.server"
printf 'ir:%s\n' "$file" > "${olean%.olean}.ir"
if grep -q "BIGOUT" "$file"; then
  dd if=/dev/zero bs=1048576 count=5 2>/dev/null | tr '\0' 'x'
fi
printf 'compiled:%s:warn_err=%d\n' "$file" "$warn_err"
"#;

    struct CacheFixture {
        scratch: ScratchDir,
        lean: PathBuf,
        source: PathBuf,
        cache_dir: PathBuf,
        log: PathBuf,
    }

    impl CacheFixture {
        fn new(files: &[(&str, &str)]) -> Self {
            let scratch = ScratchDir::create("lean-build-cache", false).unwrap();
            let lean = scratch.path().join("lean");
            let log = scratch.path().join("invocations.log");
            let script =
                LOGGING_LEAN.replace("$INVOCATIONS_LOG", &format!("\"{}\"", log.display()));
            fs::write(&lean, script).unwrap();
            fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();
            let source = scratch.path().join("src");
            fs::create_dir_all(&source).unwrap();
            for (path, text) in files {
                let file = source.join(path);
                fs::create_dir_all(file.parent().unwrap()).unwrap();
                fs::write(file, text).unwrap();
            }
            let cache_dir = scratch.path().join("cache");
            Self {
                scratch,
                lean,
                source,
                cache_dir,
                log,
            }
        }

        fn set(&self, entries: &[&str]) -> ModuleSet {
            let files = HostFiles::open(&self.source).unwrap();
            let names: Vec<ModuleName> = entries
                .iter()
                .map(|name| ModuleName::new(name).unwrap())
                .collect();
            SourceRoots::index(&[("src", &files)])
                .unwrap()
                .close(&names, &BTreeSet::new())
                .unwrap()
        }

        fn run(
            &self,
            set: &ModuleSet,
            out_name: &str,
            options: &Options,
            env_digest: Sha256,
        ) -> Result<Build<String>, BuildError> {
            self.run_with(
                set,
                out_name,
                options,
                env_digest,
                BTreeSet::new(),
                move || Ok(env_digest),
            )
        }

        fn run_with(
            &self,
            set: &ModuleSet,
            out_name: &str,
            options: &Options,
            env_digest: Sha256,
            verified_pure_externals: BTreeSet<ModuleName>,
            revalidate_environment: impl Fn() -> Result<Sha256, String>,
        ) -> Result<Build<String>, BuildError> {
            let _ = fs::remove_file(&self.log);
            let out = self.scratch.path().join(out_name);
            let cache = BuildCache {
                dir: self.cache_dir.clone(),
                environment_digest: env_digest,
                verified_pure_externals,
            };
            compile_cached(
                set,
                &[self.source.as_path()],
                &Compiler {
                    lean: &self.lean,
                    search: "",
                },
                &out,
                None,
                options,
                &cache,
                revalidate_environment,
                |_, text| text,
            )
        }

        fn invocations(&self) -> Vec<String> {
            match fs::read_to_string(&self.log) {
                Ok(text) => text.lines().map(ToOwned::to_owned).collect(),
                Err(err) if err.kind() == io::ErrorKind::NotFound => Vec::new(),
                Err(err) => panic!("read log: {err}"),
            }
        }
    }

    fn default_opts() -> Options {
        Options {
            jobs: NonZeroUsize::new(2).unwrap(),
            timeout: Duration::from_secs(60),
            warnings_as_errors: false,
            keep_going: false,
        }
    }

    #[test]
    fn cold_miss_populates_cache_and_warm_hit_restores_all_artifacts_without_running_lean() {
        let fixture = CacheFixture::new(&[
            ("Base.lean", "def base : Nat := 1\n"),
            ("Mid.lean", "import Base\ndef mid : Nat := base + 1\n"),
            ("Top.lean", "import Mid\ntheorem top : mid = 2 := rfl\n"),
        ]);
        let set = fixture.set(&["Top"]);
        let env = Sha256::of(b"env-v1");

        // Cold build: 3 misses, 0 hits.
        let cold = fixture.run(&set, "out-cold", &default_opts(), env).unwrap();
        assert!(cold.passed());
        assert_eq!(
            cold.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 3,
                bypassed: 0,
            }
        );
        assert_eq!(fixture.invocations().len(), 3);
        for id in set
            .members()
            .iter()
            .enumerate()
            .map(|(i, _)| set.position(set.members()[i].name()).unwrap())
        {
            assert!(!cold.was_cached(id));
        }

        // Warm build: 3 hits, 0 compiler invocations, identical artifacts & output text.
        let warm = fixture.run(&set, "out-warm", &default_opts(), env).unwrap();
        assert!(warm.passed());
        assert_eq!(
            warm.cache_stats(),
            CacheStats {
                hits: 3,
                misses: 0,
                bypassed: 0,
            }
        );
        assert!(fixture.invocations().is_empty());
        assert_eq!(warm.units(), cold.units());
        for member in set.members() {
            let id = set.position(member.name()).unwrap();
            assert!(warm.was_cached(id));
            let base_rel = Path::new(member.path()).with_extension("olean");
            for suffix in ["", ".private", ".server"] {
                let rel = if suffix.is_empty() {
                    base_rel.clone()
                } else {
                    PathBuf::from(format!("{}{suffix}", base_rel.display()))
                };
                assert_eq!(
                    fs::read(fixture.scratch.path().join("out-cold").join(&rel)).unwrap(),
                    fs::read(fixture.scratch.path().join("out-warm").join(&rel)).unwrap(),
                );
            }
            let ilean_rel = Path::new(member.path()).with_extension("ilean");
            assert_eq!(
                fs::read(fixture.scratch.path().join("out-cold").join(&ilean_rel)).unwrap(),
                fs::read(fixture.scratch.path().join("out-warm").join(&ilean_rel)).unwrap(),
            );
            let ir_rel = Path::new(member.path()).with_extension("ir");
            assert_eq!(
                fs::read(fixture.scratch.path().join("out-cold").join(&ir_rel)).unwrap(),
                fs::read(fixture.scratch.path().join("out-warm").join(&ir_rel)).unwrap(),
            );
        }

        // Editing Mid invalidates Mid and Top while Base still hits cache.
        fs::write(
            fixture.source.join("Mid.lean"),
            "import Base\ndef mid : Nat := base + 2\n",
        )
        .unwrap();
        let set2 = fixture.set(&["Top"]);
        let incr = fixture
            .run(&set2, "out-incr", &default_opts(), env)
            .unwrap();
        assert!(incr.passed());
        assert_eq!(
            incr.cache_stats(),
            CacheStats {
                hits: 1,
                misses: 2,
                bypassed: 0,
            }
        );
        assert_eq!(fixture.invocations(), ["Mid.lean", "Top.lean"]);
    }

    #[test]
    fn flags_environment_and_compiler_changes_invalidate_cache() {
        let fixture = CacheFixture::new(&[("A.lean", "-- WARN\ndef a := 1\n")]);
        let set = fixture.set(&["A"]);
        let env1 = Sha256::of(b"env-1");
        let env2 = Sha256::of(b"env-2");

        // Compile with warnings_as_errors = false succeeds and populates cache.
        let ok = fixture.run(&set, "out-1", &default_opts(), env1).unwrap();
        assert!(ok.passed());

        // Flipping warnings_as_errors = true must NOT serve cached pass; it must fail.
        let strict = Options {
            warnings_as_errors: true,
            ..default_opts()
        };
        let rejected = fixture.run(&set, "out-2", &strict, env1).unwrap();
        assert!(!rejected.passed());
        assert_eq!(rejected.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["A.lean"]);

        // Changing environment_digest misses cache.
        let diff_env = fixture.run(&set, "out-3", &default_opts(), env2).unwrap();
        assert!(diff_env.passed());
        assert_eq!(diff_env.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["A.lean"]);

        // Modifying compiler executable bytes misses cache.
        let mut script = fs::read_to_string(&fixture.lean).unwrap();
        script.push_str("# compiler revision 2\n");
        fs::write(&fixture.lean, script).unwrap();
        fs::set_permissions(&fixture.lean, fs::Permissions::from_mode(0o755)).unwrap();
        let diff_compiler = fixture.run(&set, "out-4", &default_opts(), env1).unwrap();
        assert!(diff_compiler.passed());
        assert_eq!(diff_compiler.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["A.lean"]);
    }

    #[test]
    fn corrupt_or_symlinked_cache_entries_fall_back_to_live_compile() {
        let fixture = CacheFixture::new(&[("A.lean", "def a := 1\n")]);
        let set = fixture.set(&["A"]);
        let env = Sha256::of(b"env");

        let cold = fixture.run(&set, "out-cold", &default_opts(), env).unwrap();
        assert!(cold.passed());

        // Corrupt every blob in v2/blobs -> must detect digest mismatch and recompile live.
        let blobs_root = fixture.cache_dir.join("v2/blobs");
        for shard in fs::read_dir(&blobs_root).unwrap() {
            for blob in fs::read_dir(shard.unwrap().path()).unwrap() {
                fs::write(blob.unwrap().path(), b"tampered-bytes").unwrap();
            }
        }
        let healed = fixture
            .run(&set, "out-healed", &default_opts(), env)
            .unwrap();
        assert!(healed.passed());
        assert_eq!(healed.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["A.lean"]);
        // Recompile heals the cache entry so the next run hits cleanly again.
        let warm = fixture.run(&set, "out-warm", &default_opts(), env).unwrap();
        assert!(warm.passed());
        assert_eq!(warm.cache_stats().hits, 1);
        assert!(fixture.invocations().is_empty());

        // Replace a blob with a symlink -> O_NOFOLLOW rejects it and triggers live compile.
        let decoy = fixture.scratch.path().join("decoy");
        fs::write(&decoy, b"decoy").unwrap();
        for shard in fs::read_dir(&blobs_root).unwrap() {
            for blob in fs::read_dir(shard.unwrap().path()).unwrap() {
                let p = blob.unwrap().path();
                fs::remove_file(&p).unwrap();
                symlink(&decoy, &p).unwrap();
            }
        }
        let after_link = fixture
            .run(&set, "out-after-link", &default_opts(), env)
            .unwrap();
        assert!(after_link.passed());
        assert_eq!(after_link.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["A.lean"]);
    }

    #[test]
    fn unsafe_cache_directories_are_refused() {
        let fixture = CacheFixture::new(&[("A.lean", "def a := 1\n")]);
        let set = fixture.set(&["A"]);
        let env = Sha256::of(b"env");

        // Symlinked cache root refused.
        let real_dir = fixture.scratch.path().join("real-cache");
        fs::create_dir(&real_dir).unwrap();
        let link_dir = fixture.scratch.path().join("link-cache");
        symlink(&real_dir, &link_dir).unwrap();
        let err = compile_cached(
            &set,
            &[fixture.source.as_path()],
            &Compiler {
                lean: &fixture.lean,
                search: "",
            },
            &fixture.scratch.path().join("out-sym"),
            None,
            &default_opts(),
            &BuildCache {
                dir: link_dir,
                environment_digest: env,
                verified_pure_externals: BTreeSet::new(),
            },
            || Ok(env),
            |_, text| text,
        )
        .unwrap_err();
        assert!(matches!(err, BuildError::Plan(msg) if msg.contains("symlink")));

        // World-writable cache root refused.
        let wide_dir = fixture.scratch.path().join("wide-cache");
        fs::create_dir(&wide_dir).unwrap();
        fs::set_permissions(&wide_dir, fs::Permissions::from_mode(0o777)).unwrap();
        let err = compile_cached(
            &set,
            &[fixture.source.as_path()],
            &Compiler {
                lean: &fixture.lean,
                search: "",
            },
            &fixture.scratch.path().join("out-wide"),
            None,
            &default_opts(),
            &BuildCache {
                dir: wide_dir,
                environment_digest: env,
                verified_pure_externals: BTreeSet::new(),
            },
            || Ok(env),
            |_, text| text,
        )
        .unwrap_err();
        assert!(matches!(err, BuildError::Plan(msg) if msg.contains("world-writable")));

        // Group-writable cache root refused.
        let group_dir = fixture.scratch.path().join("group-cache");
        fs::create_dir(&group_dir).unwrap();
        fs::set_permissions(&group_dir, fs::Permissions::from_mode(0o770)).unwrap();
        let err = compile_cached(
            &set,
            &[fixture.source.as_path()],
            &Compiler {
                lean: &fixture.lean,
                search: "",
            },
            &fixture.scratch.path().join("out-group"),
            None,
            &default_opts(),
            &BuildCache {
                dir: group_dir,
                environment_digest: env,
                verified_pure_externals: BTreeSet::new(),
            },
            || Ok(env),
            |_, text| text,
        )
        .unwrap_err();
        assert!(matches!(err, BuildError::Plan(msg) if msg.contains("group-")));

        // Group-writable pre-existing cache subdirectory refused.
        let sub_dir = fixture.scratch.path().join("sub-cache");
        fs::create_dir_all(sub_dir.join("v2/entries")).unwrap();
        fs::set_permissions(&sub_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(sub_dir.join("v2"), fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(
            sub_dir.join("v2/entries"),
            fs::Permissions::from_mode(0o770),
        )
        .unwrap();
        let err = compile_cached(
            &set,
            &[fixture.source.as_path()],
            &Compiler {
                lean: &fixture.lean,
                search: "",
            },
            &fixture.scratch.path().join("out-sub"),
            None,
            &default_opts(),
            &BuildCache {
                dir: sub_dir,
                environment_digest: env,
                verified_pure_externals: BTreeSet::new(),
            },
            || Ok(env),
            |_, text| text,
        )
        .unwrap_err();
        assert!(matches!(err, BuildError::Plan(msg) if msg.contains("group-")));

        // Pure Unix stat check rejects foreign ownership and group/world write bits.
        assert!(cache::verify_trusted_unix_stat(1000, 0o700, 1000, "ok").is_ok());
        assert!(cache::verify_trusted_unix_stat(1000, 0o755, 1000, "ok").is_ok());
        assert!(
            cache::verify_trusted_unix_stat(2000, 0o700, 1000, "foreign")
                .unwrap_err()
                .contains("owned by uid 2000")
        );
        assert!(
            cache::verify_trusted_unix_stat(1000, 0o770, 1000, "group")
                .unwrap_err()
                .contains("group-")
        );

        // Overlapping cache and output directory refused.
        let overlap = fixture.scratch.path().join("overlap");
        let err = compile_cached(
            &set,
            &[fixture.source.as_path()],
            &Compiler {
                lean: &fixture.lean,
                search: "",
            },
            &overlap,
            None,
            &default_opts(),
            &BuildCache {
                dir: overlap.clone(),
                environment_digest: env,
                verified_pure_externals: BTreeSet::new(),
            },
            || Ok(env),
            |_, text| text,
        )
        .unwrap_err();
        assert!(matches!(err, BuildError::Plan(msg) if msg.contains("overlap")));
    }

    #[test]
    fn mid_build_source_mutation_never_pollutes_cache() {
        let fixture = CacheFixture::new(&[("M.lean", "-- MUTATE\ndef m := 1\n")]);
        let set = fixture.set(&["M"]);
        let env = Sha256::of(b"env");

        let err = fixture
            .run(&set, "out-mut", &default_opts(), env)
            .unwrap_err();
        assert!(matches!(err, BuildError::Changed(_)));

        // Restore original text and compile with a clean script: must be a cache miss.
        let entries_dir = fixture.cache_dir.join("v2/entries");
        assert!(
            !entries_dir.exists() || fs::read_dir(&entries_dir).unwrap().next().is_none(),
            "cache must stay empty when BuildError::Changed occurs"
        );
    }

    #[test]
    fn include_str_bypasses_locally_and_metaprogram_taints_transitively() {
        let fixture = CacheFixture::new(&[
            ("Inc.lean", "def raw := include_str \"data.txt\"\n"),
            ("UseInc.lean", "import Inc\ndef used := raw\n"),
            ("Meta.lean", "macro \"hi\" : term => `(1)\n"),
            ("UseMeta.lean", "import Meta\ndef x := 1\n"),
        ]);
        fs::write(fixture.source.join("data.txt"), "v1").unwrap();
        let set = fixture.set(&["UseInc", "UseMeta"]);
        let env = Sha256::of(b"env");

        // Cold build: Inc, Meta, UseMeta are bypassed; UseInc is eligible (miss).
        let cold = fixture.run(&set, "out-1", &default_opts(), env).unwrap();
        assert!(cold.passed());
        assert_eq!(
            cold.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 1,
                bypassed: 3,
            }
        );

        // Warm build with data.txt unchanged: Inc recompiles live (identical .olean),
        // UseInc hits cache! Meta and UseMeta both recompile live (transitive taint).
        let warm = fixture.run(&set, "out-2", &default_opts(), env).unwrap();
        assert!(warm.passed());
        assert_eq!(
            warm.cache_stats(),
            CacheStats {
                hits: 1,
                misses: 0,
                bypassed: 3,
            }
        );
        let use_inc_id = set.position(&ModuleName::new("UseInc").unwrap()).unwrap();
        assert!(warm.was_cached(use_inc_id));
        let inv = fixture.invocations();
        assert!(inv.iter().any(|f| f == "Inc.lean"));
        assert!(inv.iter().any(|f| f == "Meta.lean"));
        assert!(inv.iter().any(|f| f == "UseMeta.lean"));
        assert!(!inv.iter().any(|f| f == "UseInc.lean"));

        // Change data.txt: Inc's .olean changes -> UseInc MUST miss cache!
        fs::write(fixture.source.join("data.txt"), "v2").unwrap();
        let changed = fixture.run(&set, "out-3", &default_opts(), env).unwrap();
        assert!(changed.passed());
        assert_eq!(
            changed.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 1,
                bypassed: 3,
            }
        );
        assert!(!changed.was_cached(use_inc_id));
    }

    #[test]
    fn partial_failure_caches_earlier_passing_modules_and_never_caches_rejected() {
        let fixture = CacheFixture::new(&[
            ("A.lean", "def a := 1\n"),
            ("B.lean", "import A\n-- FAIL\n"),
        ]);
        let set = fixture.set(&["B"]);
        let env = Sha256::of(b"env");

        let first = fixture.run(&set, "out-1", &default_opts(), env).unwrap();
        assert!(!first.passed());
        assert_eq!(first.failure().map(|(at, _)| at), Some(1));
        assert_eq!(
            first.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 2,
                bypassed: 0,
            }
        );

        // Second run: A hits cache, B still fails live (never cached).
        let second = fixture.run(&set, "out-2", &default_opts(), env).unwrap();
        assert!(!second.passed());
        assert_eq!(second.failure().map(|(at, _)| at), Some(1));
        assert_eq!(
            second.cache_stats(),
            CacheStats {
                hits: 1,
                misses: 1,
                bypassed: 0,
            }
        );
        assert_eq!(fixture.invocations(), ["B.lean"]);
    }

    #[test]
    fn by_elab_and_unverified_externals_taint_transitively() {
        let fixture = CacheFixture::new(&[
            (
                "Elab.lean",
                "def x : String := by_elab return Lean.mkStrLit \"v\"\n",
            ),
            ("UseElab.lean", "import Elab\ndef y := x\n"),
            ("ExtUser.lean", "import Ext.Impure\ndef z := 1\n"),
            ("UseExt.lean", "import ExtUser\ndef w := z\n"),
            ("PureExtUser.lean", "import Ext.Pure\ndef p := 1\n"),
        ]);
        let set = fixture.set(&["UseElab", "UseExt", "PureExtUser"]);
        let env = Sha256::of(b"env");
        let pure_ext = BTreeSet::from([ModuleName::new("Ext.Pure").unwrap()]);

        let cold = fixture
            .run_with(
                &set,
                "out-1",
                &default_opts(),
                env,
                pure_ext.clone(),
                || Ok(env),
            )
            .unwrap();
        assert!(cold.passed());
        assert_eq!(
            cold.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 1,
                bypassed: 4,
            }
        );

        let warm = fixture
            .run_with(&set, "out-2", &default_opts(), env, pure_ext, || Ok(env))
            .unwrap();
        assert!(warm.passed());
        assert_eq!(
            warm.cache_stats(),
            CacheStats {
                hits: 1,
                misses: 0,
                bypassed: 4,
            }
        );
        let pure_id = set
            .position(&ModuleName::new("PureExtUser").unwrap())
            .unwrap();
        assert!(warm.was_cached(pure_id));
        let inv = fixture.invocations();
        assert!(inv.iter().any(|f| f == "Elab.lean"));
        assert!(inv.iter().any(|f| f == "UseElab.lean"));
        assert!(inv.iter().any(|f| f == "ExtUser.lean"));
        assert!(inv.iter().any(|f| f == "UseExt.lean"));
        assert!(!inv.iter().any(|f| f == "PureExtUser.lean"));
    }

    #[test]
    fn upstream_change_through_locally_bypassed_module_invalidates_downstream() {
        // A -> B (include_str) -> C: changing A leaves B's source and compiled
        // olean identical, yet C MUST miss cache because dep_fingerprint(B)
        // commits transitively to dep_fingerprint(A).
        let fixture = CacheFixture::new(&[
            ("A.lean", "def a := 1\n"),
            ("B.lean", "import A\ndef raw := include_str \"data.txt\"\n"),
            ("C.lean", "import B\ntheorem c : a = 1 := rfl\n"),
        ]);
        fs::write(fixture.source.join("data.txt"), "const").unwrap();
        let set1 = fixture.set(&["C"]);
        let env = Sha256::of(b"env");

        let cold = fixture.run(&set1, "out-1", &default_opts(), env).unwrap();
        assert!(cold.passed());
        assert_eq!(
            cold.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 2,
                bypassed: 1,
            }
        );

        let warm = fixture.run(&set1, "out-2", &default_opts(), env).unwrap();
        assert!(warm.passed());
        assert_eq!(
            warm.cache_stats(),
            CacheStats {
                hits: 2,
                misses: 0,
                bypassed: 1,
            }
        );

        // Mutate A while keeping B.lean and B.olean bytes identical.
        fs::write(fixture.source.join("A.lean"), "def a := 2\n").unwrap();
        let set2 = fixture.set(&["C"]);
        let after_a = fixture.run(&set2, "out-3", &default_opts(), env).unwrap();
        assert!(after_a.passed());
        assert_eq!(
            after_a.cache_stats(),
            CacheStats {
                hits: 0,
                misses: 2,
                bypassed: 1,
            }
        );
        let c_id = set2.position(&ModuleName::new("C").unwrap()).unwrap();
        assert!(!after_a.was_cached(c_id));
        assert_eq!(fixture.invocations(), ["A.lean", "B.lean", "C.lean"]);
    }

    #[test]
    fn mid_build_environment_mutation_discards_pending_cache_stores() {
        let fixture = CacheFixture::new(&[("A.lean", "def a := 1\n")]);
        let set = fixture.set(&["A"]);
        let env_before = Sha256::of(b"env-before");
        let env_after = Sha256::of(b"env-after");

        let err = fixture
            .run_with(
                &set,
                "out-env-drift",
                &default_opts(),
                env_before,
                BTreeSet::new(),
                || Ok(env_after),
            )
            .unwrap_err();
        assert!(matches!(err, BuildError::Changed(_)));

        let entries_dir = fixture.cache_dir.join("v2/entries");
        assert!(
            !entries_dir.exists() || fs::read_dir(&entries_dir).unwrap().next().is_none(),
            "cache must stay empty when environment changes mid-build"
        );
    }

    #[test]
    fn oversized_compiler_output_is_not_cached() {
        let fixture = CacheFixture::new(&[("Big.lean", "-- BIGOUT\ndef big := 1\n")]);
        let set = fixture.set(&["Big"]);
        let env = Sha256::of(b"env");

        let first = fixture
            .run(&set, "out-big-1", &default_opts(), env)
            .unwrap();
        assert!(first.passed());
        let second = fixture
            .run(&set, "out-big-2", &default_opts(), env)
            .unwrap();
        assert!(second.passed());
        assert_eq!(second.cache_stats().hits, 0);
        assert_eq!(fixture.invocations(), ["Big.lean"]);
    }
}
