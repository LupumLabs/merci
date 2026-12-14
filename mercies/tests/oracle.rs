//! Differential test of `mercies::lean::header` against Lean's own two
//! header readers: Lake's `parseImports'` and the elaborator's
//! `Parser.parseHeader`, and of the character classes the reader ports
//! against Lean's own.
//!
//! `the_reader_ports_leans_character_classes` needs no Lean and always runs.
//! The rest are ignored by default: they run the pinned toolchain, which
//! `MERCI_LEAN` names by its absolute path. Selected with `--ignored`, each
//! fails, saying what to set, unless that `lean` reports the release
//! `mercies/tests/lean-toolchain` pins. Plain `lean --run` (no Lake,
//! empty environment) runs `oracle.lean`, which projects each reader's result
//! onto the header it read: whether it is a module, whether `prelude` drops
//! the implicit `Init` imports, and each import's name, as components, with
//! its flags. A reader whose result cannot be projected (an antiquotation, a
//! panic of Lean's own) is unusable, and the native reader must refuse there.
//!
//! ```sh
//! MERCI_LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean \
//!   cargo test -p mercies --test oracle -- --ignored --nocapture
//! ```
//!
//! Wherever the native reader returns imports, both of Lean's readers must
//! read the same header, with those names; wherever they disagree, refuse,
//! or are unusable, the native reader must refuse. The tests read every
//! `.lean` file below `lean/` (or `MERCI_LEAN_CORPUS`) outside hidden directories, a corpus of edge
//! cases, every Unicode scalar in three places, and generated headers.

mod lean_classes;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use mercies::lean::header::{self, HeaderError};
use sha2::{Digest, Sha256};

/// How the native reader stands to Lean's two on one text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// The names of the header both of Lean's readers read alike, or a
    /// refusal where either refuses or the two read different headers.
    Agrees,
    /// A refusal where both of Lean's readers read the same header.
    Conservative,
    /// A refusal where a reading of Lean's is unusable.
    Unusable,
    /// Names where Lean's readers read other names or other headers, or
    /// where a reading of Lean's is unusable.
    Unsound,
}

/// Each case and how the native reader must stand on it.
const CORPUS: [(&str, Class); 104] = [
    ("import Mathlib\n", Class::Agrees),
    // `ℕ`, and a name in each identifier run a diagnostic escapes.
    (
        "import ℕ\nimport \u{3a1}\nimport \u{3ca}\nimport \u{1f00}\nimport \u{1d49c}.\u{2115}\n",
        Class::Agrees,
    ),
    (
        "/- `import Aeneas` here is inert. -/\nimport Mathlib\n",
        Class::Agrees,
    ),
    ("/-! Module doc. -/\nimport A\n", Class::Agrees),
    ("/-- Doc. -/\nimport A\n", Class::Agrees),
    ("import A\n/-! Doc. -/\nimport B\n", Class::Agrees),
    ("private import A\n", Class::Agrees),
    ("module\nmeta public import A\n", Class::Agrees),
    ("prelude\nmodule\nimport A\n", Class::Agrees),
    ("module\nmodule\nimport A\n", Class::Agrees),
    (
        "module\npublic meta import A\nimport all B\n",
        Class::Agrees,
    ),
    (
        "prelude\nimport Init.Core\nimport Init.Core\n",
        Class::Agrees,
    ),
    ("import A import B", Class::Agrees),
    ("import A\r\nimport B\r\n", Class::Agrees),
    ("import A\npublic section\n", Class::Agrees),
    ("/- a ---/ import A", Class::Agrees),
    ("/--/ import A", Class::Agrees),
    ("\u{feff}import A", Class::Agrees),
    ("import A\u{3b1}.B\u{2081}", Class::Agrees),
    ("import A--c\nimport B", Class::Agrees),
    ("import A/-c-/import B", Class::Agrees),
    ("import A\n\timport B", Class::Agrees),
    ("import\tA", Class::Agrees),
    ("import A\rimport B", Class::Agrees),
    ("/- unterminated", Class::Agrees),
    ("import A /- unterminated", Class::Agrees),
    ("public import A", Class::Agrees),
    ("meta import A", Class::Agrees),
    ("import all A", Class::Agrees),
    ("module\npublic import all A", Class::Agrees),
    ("import module", Class::Agrees),
    ("module\nimport all fun", Class::Agrees),
    (
        "import Foo.fun\nimport fun.Foo\nimport funs\nimport at",
        Class::Agrees,
    ),
    ("/- a --/ import A", Class::Agrees),
    ("/- a ----/ import A", Class::Agrees),
    ("importA", Class::Agrees),
    ("import allocator", Class::Agrees),
    ("import A.B.", Class::Agrees),
    ("import", Class::Agrees),
    // Both readers step over the character after `/-`: one comment, and the
    // import after it counts (gate round 3).
    (
        "/-/- text -/ import Lean\ndef marker := \"-/\"\n",
        Class::Agrees,
    ),
    // Without `prelude` or imports, the elaborator's first-token read is final.
    ("at\t ", Class::Agrees),
    ("\u{ab}", Class::Agrees),
    ("module\n_/-", Class::Agrees),
    ("/-!\tx", Class::Agrees),
    ("x/-\t-/ \t", Class::Agrees),
    ("\"\\q\"", Class::Agrees),
    ("import A\nat\t", Class::Agrees),
    ("prelude\n@[\t", Class::Agrees),
    // Antiquotations stand for imports to the elaborator (fuzz seed
    // 0x686f726f735f3031): refused, and unusable to the projection.
    ("prelude$preludeB.C  ", Class::Unusable),
    ("import _1\n$B.CB.C", Class::Unusable),
    // A doc comment opener right after a name is read with its whitespace.
    ("import\r\nFoo.Bar/--/-", Class::Agrees),
    ("import at/--/-ximport module", Class::Agrees),
    ("import A /-!\t-/", Class::Agrees),
    ("@[simp] theorem t : True := trivial\n", Class::Agrees),
    // Any `$` where a header token may stand is an antiquotation or splice
    // to the elaborator, and a `%$` right after a header keyword a token
    // antiquotation; Lake reads neither (gate round 6). Refused. Where the
    // elaborator accepts one, its header holds an antiquotation where
    // `HeaderSyntax.imports` expects an import or a name: unusable.
    ("import A\n$[import B]*\nimport C\n", Class::Unusable),
    ("import A\n$[import B]*", Class::Unusable),
    ("$[import B]*\nimport C\n", Class::Unusable),
    ("module\nprelude\n$[import B]*\nimport C\n", Class::Unusable),
    ("import A\n$x*\nimport C\n", Class::Unusable),
    ("import A\n$x,*\nimport C\n", Class::Unusable),
    ("import A\n$x\nimport C\n", Class::Unusable),
    ("import A\n$x:import\nimport C\n", Class::Unusable),
    ("import A\n$$x\nimport C\n", Class::Unusable),
    ("import A\n$_\nimport C\n", Class::Unusable),
    ("import A\n$(x)\nimport C\n", Class::Unusable),
    ("prelude\n$x\nimport C\n", Class::Unusable),
    ("module\n$x:public import A\n", Class::Unusable),
    ("module\n$[public]? import A\n", Class::Unusable),
    ("module\npublic $x:meta import A\n", Class::Unusable),
    ("module\npublic $[meta]? import A\n", Class::Unusable),
    ("module\nimport $[all]? A\n", Class::Unusable),
    ("import $x\n", Class::Unusable),
    ("import A.$x\n", Class::Unusable),
    ("import%$x A\n", Class::Agrees),
    ("import A\nimport%$y B\n", Class::Agrees),
    ("module\nimport%$x all A\n", Class::Agrees),
    ("module\nimport all%$x A\n", Class::Agrees),
    ("import A.%$x\n", Class::Agrees),
    ("module %$x\nimport A\n", Class::Agrees),
    ("import A\n%$x\nimport C\n", Class::Agrees),
    ("import A %$x\nimport C\n", Class::Agrees),
    ("import A\nimport\tB", Class::Conservative),
    // An antiquotation where the elaborator's whole header stands:
    // `HeaderSyntax.imports` panics, which the old projection previously read
    // as `[]`, matching Lake instead of refusing.
    ("module\n$[prelude]?\nimport A\n", Class::Unusable),
    ("module\n$x\nimport C\n", Class::Unusable),
    ("$h\n", Class::Unusable),
    ("$h:header\nimport A\n", Class::Unusable),
    ("import A\n$[import B]?\nimport C\n", Class::Conservative),
    ("import A\n$[import B],*\nimport C\n", Class::Conservative),
    ("import A\n$ x\nimport C\n", Class::Conservative),
    ("import A\n$\nimport C\n", Class::Conservative),
    ("import A\n$[\nimport C\n", Class::Conservative),
    ("module\npublic $x? import A\n", Class::Conservative),
    ("module\npublic $x import A\n", Class::Conservative),
    ("module\npublic $x:public import A\n", Class::Conservative),
    ("module\nmeta $x:meta import A\n", Class::Conservative),
    ("module%$x\nimport A\n", Class::Conservative),
    ("prelude%$x\nimport A\n", Class::Conservative),
    ("module\npublic%$x import A\n", Class::Conservative),
    ("module\nmeta%$x import A\n", Class::Conservative),
    ("module\npublic meta%$x import A\n", Class::Conservative),
    // Lake takes the `module` prefix, the elaborator the identifier
    // `moduleX`: the two read different headers.
    ("moduleX\nimport A", Class::Agrees),
    ("import A.\u{ab}b\u{bb}", Class::Conservative),
    ("import A,", Class::Conservative),
    ("import A\u{a0}", Class::Conservative),
];

/// Identifier-shaped tokens of Lean 4.31's header parser; the native reader
/// refuses each as a module name and holds exactly this many.
const KEYWORDS: usize = 140;

/// Every token of that table; the native reader lexes a first command
/// against exactly this many.
const TOKENS: usize = 241;

/// The Unicode scalars.
const SCALARS: usize = 0x11_0000 - 0x800;

/// `lean --run` processes run at once.
const WORKERS: usize = 4;

/// One import as one of Lean's readers reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Import {
    name: Vec<String>,
    meta: bool,
    all: bool,
    exported: bool,
}

/// A header as one of Lean's readers reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Header {
    module: bool,
    prelude: bool,
    imports: Vec<Import>,
}

impl Header {
    fn names(&self) -> Vec<Vec<String>> {
        self.imports
            .iter()
            .map(|import| import.name.clone())
            .collect()
    }
}

/// How one of Lean's readers read one text.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Reference {
    Read(Header),
    Refused(String),
    /// A result the projection cannot stand behind: syntax it does not know,
    /// a broken invariant, or a panic of Lean's own.
    Unusable(String),
}

/// The native reading: every imported name as its components, in order,
/// repeats included. The reader refuses quoted components, so its names
/// split at their dots.
type Native = Result<Vec<Vec<String>>, String>;

fn native(text: &str) -> Native {
    let names = header::imports(text).map_err(|error| error.to_string())?;
    Ok(names
        .into_iter()
        .map(|name| name.split('.').map(str::to_owned).collect())
        .collect())
}

/// Whether the native reader refuses `text` because a module name is one of
/// the header parser's keywords.
fn keyword_refused(text: &str) -> bool {
    matches!(header::Header::parse(text), Err(HeaderError::Keyword(_)))
}

/// The Lean release `mercies/tests/lean-toolchain` pins, such as `4.31.0`.
fn pinned_release() -> String {
    let pin = include_str!("lean-toolchain");
    pin.trim()
        .strip_prefix("leanprover/lean4:v")
        .unwrap_or_else(|| panic!("mercies/tests/lean-toolchain pins no Lean release: {pin:?}"))
        .to_owned()
}

/// Fails the test that asked for Lean, saying what to set.
fn no_lean(problem: &str, release: &str) -> ! {
    panic!(
        "{problem}; set MERCI_LEAN to the absolute path of the `lean` of Lean {release}, the \
         release mercies/tests/lean-toolchain pins"
    )
}

/// The pinned `lean`, from `MERCI_LEAN`, once it reports the pinned release.
/// Only ignored tests call this, so a run that selected one and gave no such
/// `lean` fails rather than passing untested.
fn lean_binary() -> PathBuf {
    let release = pinned_release();
    let Some(lean) = std::env::var_os("MERCI_LEAN").map(PathBuf::from) else {
        no_lean("MERCI_LEAN is not set", &release);
    };
    if !lean.is_absolute() {
        no_lean("MERCI_LEAN is not an absolute path", &release);
    }
    let output = Command::new(&lean)
        .arg("--version")
        .env_clear()
        .output()
        .unwrap_or_else(|error| no_lean(&format!("MERCI_LEAN does not run: {error}"), &release));
    let reported = String::from_utf8_lossy(&output.stdout);
    if !output.status.success() || !reported.starts_with(&format!("Lean (version {release},")) {
        no_lean(
            &format!("MERCI_LEAN reports {:?}", reported.trim()),
            &release,
        );
    }
    lean
}

fn program() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/oracle.lean")
}

/// Every `.lean` file below `proofs`, sorted, outside hidden directories
/// (`.lake` among them) and through no link.
fn tree_files(proofs: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut pending = vec![proofs.to_owned()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name();
            let kind = entry.file_type().unwrap();
            if name.to_string_lossy().starts_with('.') {
                continue;
            }
            if kind.is_dir() {
                pending.push(entry.path());
            } else if kind.is_file() && Path::new(&name).extension() == Some("lean".as_ref()) {
                found.push(entry.path());
            }
        }
    }
    found.sort();
    found
}

fn reference(value: &serde_json::Value) -> Reference {
    let flag = |value: &serde_json::Value, key: &str| value[key].as_bool().unwrap();
    if let Some(header) = value.get("header") {
        Reference::Read(Header {
            module: flag(header, "module"),
            prelude: flag(header, "prelude"),
            imports: header["imports"]
                .as_array()
                .unwrap()
                .iter()
                .map(|import| Import {
                    name: import["name"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|part| part.as_str().unwrap().to_owned())
                        .collect(),
                    meta: flag(import, "meta"),
                    all: flag(import, "all"),
                    exported: flag(import, "exported"),
                })
                .collect(),
        })
    } else if let Some(error) = value.get("error") {
        Reference::Refused(error.as_str().unwrap().to_owned())
    } else if let Some(reason) = value.get("unusable") {
        Reference::Unusable(reason.as_str().unwrap().to_owned())
    } else {
        panic!("unexpected reading {value}")
    }
}

fn classify(native: &Native, lake: &Reference, lean: &Reference) -> Class {
    use Reference::{Read, Unusable};
    match (native, lake, lean) {
        // A native success needs both of Lean's readings to stand behind it.
        (Ok(_), Unusable(_), _) | (Ok(_), _, Unusable(_)) => Class::Unsound,
        (Err(_), Unusable(_), _) | (Err(_), _, Unusable(_)) => Class::Unusable,
        (Ok(names), Read(lake), Read(lean)) if lake == lean && lake.names() == *names => {
            Class::Agrees
        }
        (Ok(_), _, _) => Class::Unsound,
        (Err(_), Read(lake), Read(lean)) if lake == lean => Class::Conservative,
        (Err(_), _, _) => Class::Agrees,
    }
}

/// Lean's readings of `inputs`, each one JSON string on a line of its own,
/// by `lean --run oracle.lean [mode]`, in order. Lean runs with `LEAN_ABORT_ON_PANIC=1`: a panic of its
/// own ends the process after the lines it flushed, so the input it was
/// reading is the next one. That input reads as unusable to both readers, and
/// a new process takes the rest.
fn run_lean(
    lean: &Path,
    program: &Path,
    mode: Option<&str>,
    inputs: &[String],
) -> Vec<(Reference, Reference)> {
    let mut readings = Vec::with_capacity(inputs.len());
    while readings.len() < inputs.len() {
        let rest = &inputs[readings.len()..];
        let mut child = Command::new(lean)
            .arg("--run")
            .arg(program)
            .args(mode)
            .env_clear()
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let input: String = rest.iter().map(|line| format!("{line}\n")).collect();
        let mut stdin = child.stdin.take().unwrap();
        // A panic closes the pipe early; what was left unwritten is retried.
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(input.as_bytes());
        });
        let mut stderr = child.stderr.take().unwrap();
        let errors = std::thread::spawn(move || {
            let mut text = String::new();
            let _ = stderr.read_to_string(&mut text);
            text
        });
        let before = readings.len();
        for line in BufReader::new(child.stdout.take().unwrap()).lines() {
            let value: serde_json::Value = serde_json::from_str(&line.unwrap()).unwrap();
            readings.push((reference(&value["lake"]), reference(&value["lean"])));
        }
        let status = child.wait().unwrap();
        writer.join().unwrap();
        let errors = errors.join().unwrap();
        let read = readings.len() - before;
        if read == rest.len() {
            assert!(status.success(), "lean --run failed: {status:?}: {errors}");
            break;
        }
        let panic = errors.lines().find(|line| line.contains("PANIC"));
        let Some(panic) = panic else {
            panic!(
                "lean --run stopped after {read} of {} inputs: {status:?}: {errors}",
                rest.len()
            );
        };
        let unusable = Reference::Unusable(panic.to_owned());
        readings.push((unusable.clone(), unusable));
    }
    readings
}

/// [`run_lean`] by [`WORKERS`] processes at once, each taking a contiguous
/// share of `inputs`; the readings come back in order.
fn readings(
    lean: &Path,
    program: &Path,
    mode: Option<&str>,
    inputs: &[String],
) -> Vec<(Reference, Reference)> {
    let share = inputs.len().div_ceil(WORKERS).max(1);
    std::thread::scope(|scope| {
        let workers: Vec<_> = inputs
            .chunks(share)
            .map(|chunk| scope.spawn(move || run_lean(lean, program, mode, chunk)))
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().unwrap())
            .collect()
    })
}

/// `path` as `oracle.lean` reads a file's path: one JSON string, so a path
/// holding a line break stays one input. A path that is not UTF-8 is refused
/// rather than read as another.
fn frame(path: &Path) -> Result<String, String> {
    let text = path.to_str().ok_or_else(|| {
        format!(
            "{} is not UTF-8, so the oracle cannot name it to Lean",
            path.display()
        )
    })?;
    serde_json::to_string(text).map_err(|error| error.to_string())
}

/// Lean's readings of `texts`.
fn read_texts(lean: &Path, texts: &[String]) -> Vec<(Reference, Reference)> {
    let encoded: Vec<String> = texts
        .iter()
        .map(|text| serde_json::to_string(text).unwrap())
        .collect();
    readings(lean, &program(), Some("texts"), &encoded)
}

#[test]
fn paths_reach_lean_as_one_json_string_each() {
    let path = Path::new("dir\nwith \"quotes\" and \\ a backslash/A.lean");
    let framed = frame(path).unwrap();
    assert!(!framed.contains('\n'), "{framed}");
    assert_eq!(
        serde_json::from_str::<String>(&framed).unwrap(),
        path.to_str().unwrap()
    );
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt as _;
        let refusal = frame(Path::new(std::ffi::OsStr::from_bytes(b"x\xff.lean"))).unwrap_err();
        assert!(refusal.contains("not UTF-8"), "{refusal}");
    }
}

#[test]
fn the_table_was_derived_from_the_pinned_release() {
    // A moved pin needs the table derived again, and the reader checked
    // against it: no Lean needed to notice.
    assert_eq!(pinned_release(), lean_classes::RELEASE);
}

#[test]
fn the_reader_ports_leans_character_classes() {
    // Over every Unicode scalar, each character predicate the header reader
    // calls holds exactly where Lean 4.31's does, as derived from the
    // toolchain into the committed table: no Lean needed here.
    for ((class, table), (name, predicate)) in
        lean_classes::CLASSES.iter().zip(lean_classes::PREDICATES)
    {
        assert_eq!(*class, name);
        assert_eq!(
            lean_classes::runs(predicate),
            *table,
            "{class}: the reader's runs differ from Lean 4.31's"
        );
    }
}

#[test]
#[ignore = "runs the pinned Lean toolchain; set MERCI_LEAN to its absolute `lean` path"]
fn leans_character_classes_are_the_table() {
    let lean = lean_binary();
    // The table names the sources it was derived from; a toolchain whose
    // sources differ derives it anew, and the hashes with it.
    let toolchain = lean.parent().and_then(Path::parent).unwrap();
    for (source, digest) in lean_classes::SOURCES {
        let bytes = std::fs::read(toolchain.join(source)).unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(&bytes)),
            digest,
            "{source} differs from the source the table was derived from"
        );
    }
    let output = Command::new(&lean)
        .arg("--run")
        .arg(program())
        .arg("classes")
        .env_clear()
        .output()
        .unwrap();
    assert!(output.status.success(), "lean --run classes failed");
    let derived: BTreeMap<String, Vec<(u32, u32)>> =
        serde_json::from_slice(&output.stdout).unwrap();
    let table: BTreeMap<String, Vec<(u32, u32)>> = lean_classes::CLASSES
        .iter()
        .map(|(class, runs)| ((*class).to_owned(), runs.to_vec()))
        .collect();
    assert_eq!(
        derived, table,
        "Lean derives other classes than the table holds"
    );
    // And the reader's predicates, against what Lean derived.
    for (class, predicate) in lean_classes::PREDICATES {
        assert_eq!(lean_classes::runs(predicate), derived[class], "{class}");
    }
    println!(
        "classes: {} derived from the toolchain equal the table and the reader's predicates",
        derived.len()
    );
}

#[test]
#[ignore = "runs the pinned Lean toolchain; set MERCI_LEAN to its absolute `lean` path"]
fn the_native_reader_agrees_with_lean() {
    let lean = lean_binary();
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let proofs = std::env::var_os("MERCI_LEAN_CORPUS")
        .map(PathBuf::from)
        .unwrap_or_else(|| manifest.join("../lean"));
    let tree = tree_files(&proofs.canonicalize().expect("read Lean corpus"));
    assert!(
        !tree.is_empty(),
        "empty Lean corpus at {}",
        proofs.display()
    );
    let corpus_dir =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("merci-oracle-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&corpus_dir);
    std::fs::create_dir_all(&corpus_dir).unwrap();
    let listed = Command::new(&lean)
        .arg("--run")
        .arg(program())
        .arg("keywords")
        .env_clear()
        .output()
        .unwrap();
    assert!(listed.status.success(), "lean --run keywords failed");
    let table: serde_json::Value = serde_json::from_slice(&listed.stdout).unwrap();
    assert_eq!(
        table["first_token_safe"], true,
        "a token of the pinned table breaks the native first-token rule"
    );
    let keywords: Vec<String> = serde_json::from_value(table["keywords"].clone()).unwrap();
    let tokens: Vec<String> = serde_json::from_value(table["tokens"].clone()).unwrap();
    assert_eq!(
        tokens.len(),
        TOKENS,
        "the header parser's token table changed"
    );
    assert_eq!(
        keywords.len(),
        KEYWORDS,
        "the header parser's keywords changed"
    );
    let mut discrepancies = Vec::new();
    // After `module` and `all`, every keyword, `all` included, sits where a
    // name must be, so the refusal can only come from the keyword table.
    for keyword in &keywords {
        let text = format!("module\nimport all {keyword}\n");
        if !keyword_refused(&text) {
            discrepancies.push(format!("keyword {keyword}: native {:?}", native(&text)));
        }
    }
    // Each token as a first command: followed by a tab, which the
    // elaborator must refuse, and by a word, which it accepts. The native
    // reader must never read these unsoundly; how often it refuses is counted.
    let cases = CORPUS
        .iter()
        .map(|(text, class)| ((*text).to_owned(), Some(*class)))
        .chain(
            keywords
                .iter()
                .map(|k| (format!("import {k}\n"), Some(Class::Agrees))),
        )
        .chain(
            tokens
                .iter()
                .flat_map(|t| [(format!("{t}\t"), None), (format!("{t} x\n"), None)]),
        );
    let mut corpus = Vec::new();
    for (index, (text, class)) in cases.enumerate() {
        let path = corpus_dir.join(format!("{index:03}.lean"));
        std::fs::write(&path, &text).unwrap();
        corpus.push((path, text, class));
    }
    let paths: Vec<String> = tree
        .iter()
        .chain(corpus.iter().map(|(path, _, _)| path))
        .map(|path| frame(path).unwrap_or_else(|refusal| panic!("{refusal}")))
        .collect();
    let read = readings(&lean, &program(), None, &paths);
    std::fs::remove_dir_all(&corpus_dir).unwrap();
    assert_eq!(read.len(), paths.len(), "one reading per file");

    let mut counts = BTreeMap::new();
    for (path, (lake, lean)) in tree.iter().zip(&read) {
        let bytes = std::fs::read(path).unwrap();
        let native = std::str::from_utf8(&bytes)
            .map_err(|_| "not UTF-8".to_owned())
            .and_then(native);
        let class = classify(&native, lake, lean);
        *counts.entry(format!("{class:?}")).or_insert(0usize) += 1;
        if class != Class::Agrees {
            discrepancies.push(format!(
                "{}: {class:?}: native {native:?}, lake {lake:?}, lean {lean:?}",
                path.display()
            ));
        }
    }
    let (mut named_counts, mut token_counts) = (BTreeMap::new(), BTreeMap::new());
    for ((_, text, expected), (lake, lean)) in corpus.iter().zip(&read[tree.len()..]) {
        let native = native(text);
        let class = classify(&native, lake, lean);
        if expected.is_some() {
            *named_counts.entry(format!("{class:?}")).or_insert(0usize) += 1;
        } else {
            *token_counts.entry(format!("{class:?}")).or_insert(0usize) += 1;
            if class == Class::Conservative {
                println!("conservative first token: {text:?}");
            }
        }
        if expected.map_or(class == Class::Unsound, |expected| class != expected) {
            discrepancies.push(format!(
                "corpus {text:?}: {class:?}, expected {expected:?}: native {native:?}, \
                 lake {lake:?}, lean {lean:?}"
            ));
        }
    }
    println!(
        "oracle: {} tree files {counts:?}; {} corpus cases: {} named and keyword cases \
         {named_counts:?} ({} of them keywords), {} first tokens {token_counts:?}",
        tree.len(),
        corpus.len(),
        corpus.len() - 2 * tokens.len(),
        keywords.len(),
        2 * tokens.len()
    );
    assert!(discrepancies.is_empty(), "{}", discrepancies.join("\n"));
}

/// A text built around one scalar.
type Place = fn(char) -> String;

/// The places a scalar is put in: continuing a name, starting one, and as a
/// first command before a tab.
const PLACES: [(&str, Place); 3] = [
    ("`import A` c LF", |c| format!("import A{c}\n")),
    ("`import ` c LF", |c| format!("import {c}\n")),
    ("c TAB", |c| format!("{c}\t")),
];

/// Texts per call of [`read_texts`] in the sweep, which bounds what it holds.
const SWEEP_CHUNK: usize = 200_000;

/// Every Unicode scalar in each of [`PLACES`]: wherever the native reader
/// returns imports, both of Lean's readers read that header, with those
/// names. Only the texts the native reader accepts go to Lean.
#[test]
#[ignore = "runs the pinned Lean toolchain; set MERCI_LEAN to its absolute `lean` path"]
fn every_scalar_reads_soundly_in_three_places() {
    let lean = lean_binary();
    let mut unsound = Vec::new();
    for (place, text) in PLACES {
        let accepted: Vec<String> = (0..=0x10_FFFF_u32)
            .filter_map(char::from_u32)
            .map(text)
            .filter(|text| native(text).is_ok())
            .collect();
        let mut counts = BTreeMap::new();
        for chunk in accepted.chunks(SWEEP_CHUNK) {
            for (text, (lake, lean)) in chunk.iter().zip(read_texts(&lean, chunk)) {
                let native = native(text);
                let class = classify(&native, &lake, &lean);
                *counts.entry(format!("{class:?}")).or_insert(0usize) += 1;
                if class == Class::Unsound {
                    unsound.push(format!(
                        "{place}: {text:?}: native {native:?}, lake {lake:?}, lean {lean:?}"
                    ));
                }
            }
        }
        println!(
            "sweep {place}: {SCALARS} scalars, {} read by the native reader: {counts:?}",
            accepted.len()
        );
    }
    for case in unsound.iter().take(40) {
        println!("unsound: {case}");
    }
    assert!(unsound.is_empty(), "{} unsound readings", unsound.len());
}

/// The seed of the generated headers, so a run is reproducible.
const SEED: u64 = 0x686f_726f_735f_3031;

/// Generated headers per run.
const GENERATED: usize = 40_000;

/// Pieces of free text, some repeated for weight: header
/// keywords and modifiers, comment delimiters, whitespace a reader may refuse,
/// names (dotted, keyword, near miss, non-ASCII, quoted), a definition
/// whose string holds a comment delimiter, and the pieces of antiquotations,
/// splices, kinds, suffixes, and token antiquotations.
const PIECES: [&str; 90] = [
    "import ",
    "import ",
    "import",
    " ",
    " ",
    " ",
    "\n",
    "\n",
    "\r\n",
    "\r",
    "\t",
    "module",
    "module\n",
    "prelude",
    "prelude\n",
    "public ",
    "private ",
    "meta ",
    "all ",
    "/-",
    "/-",
    "-/",
    "-/",
    "--",
    "/",
    "-",
    "/--",
    "/-!",
    "\"",
    "A",
    "B.C",
    "Foo.Bar",
    "fun",
    "at",
    "Type",
    "_",
    "\u{ab}",
    "\u{bb}",
    "\u{3b1}",
    ".",
    "x",
    "def marker := \"-/\"\n",
    "def y := \"/-\"\n",
    "-- c\n",
    "@[",
    "1",
    "'",
    "`",
    "r\"",
    "$",
    "\u{feff}",
    "#eval ",
    "(",
    "{",
    "0x",
    "1.5",
    "1_",
    "1e",
    "'a'",
    "'\\q'",
    "\"s\"",
    "\"\\",
    "`x",
    "r#\"",
    "\"#",
    "$x",
    "%",
    "\u{2190}",
    "\u{27e8}",
    ":=",
    "..",
    "$[",
    "]*",
    "]?",
    "]",
    "[",
    "$(",
    ")",
    "$x:ident",
    "$x:import",
    ":meta",
    "$$x",
    "$_",
    "%$x",
    ",*",
    "*",
    "?",
    "$x*",
    "$x?",
    "$h",
];

/// What a shaped header may put where a header token may stand: every form
/// of antiquotation and splice the elaborator's header parser admits, near
/// misses (`$ x`, a lone `$`, an unclosed `$[`), and a token antiquotation.
const QUOTATIONS: [&str; 22] = [
    "$x",
    "$_",
    "$(x)",
    "$$x",
    "$x:import",
    "$x:ident",
    "$x:public",
    "$x:meta",
    "$x*",
    "$x?",
    "$x,*",
    "$[import B]*",
    "$[import B]?",
    "$[public]?",
    "$[meta]?",
    "$[all]?",
    "$[prelude]?",
    "$[module]?",
    "$ x",
    "$",
    "$[",
    "%$x",
];

/// SplitMix64, and the scalars on either side of every edge of every
/// character class the reader ports, by Lean's table and by the reader's own
/// predicates: a class edge one of them gets wrong is drawn by construction.
struct Generator {
    state: u64,
    edges: Vec<char>,
}

impl Generator {
    fn new(seed: u64) -> Self {
        let mut edges = BTreeSet::new();
        for (_, table) in lean_classes::CLASSES {
            edges.extend(lean_classes::edges(table));
        }
        for (_, predicate) in lean_classes::PREDICATES {
            edges.extend(lean_classes::edges(&lean_classes::runs(predicate)));
        }
        Self {
            state: seed,
            edges: edges.into_iter().collect(),
        }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[(self.next() % from.len() as u64) as usize]
    }

    /// One of the class edges.
    fn edge(&mut self) -> char {
        let index = (self.next() % self.edges.len() as u64) as usize;
        self.edges[index]
    }

    /// Free text over [`PIECES`] and the class edges.
    fn free(&mut self) -> String {
        let pieces = 1 + self.next() % 16;
        (0..pieces)
            .map(|_| {
                if self.next().is_multiple_of(8) {
                    self.edge().to_string()
                } else {
                    self.pick(&PIECES).to_owned()
                }
            })
            .collect()
    }

    /// A name: one of [`NAMES`], or a class edge continuing or starting one.
    fn name(&mut self) -> String {
        match self.next() % 4 {
            0 => format!("A{}", self.edge()),
            1 => self.edge().to_string(),
            _ => self.pick(&NAMES).to_owned(),
        }
    }

    /// Sometimes one of [`QUOTATIONS`] and a separator: at every place a
    /// header token may stand.
    fn quotation(&mut self, text: &mut String) {
        if self.next().is_multiple_of(6) {
            text.push_str(self.pick(&QUOTATIONS));
            text.push_str(self.pick(&SEPARATORS));
        }
    }

    /// `word`, sometimes run into a token antiquotation, and a separator.
    fn keyword(&mut self, text: &mut String, word: &str) {
        text.push_str(word);
        if self.next().is_multiple_of(8) {
            text.push_str("%$x");
        }
        text.push_str(self.pick(&SEPARATORS));
    }

    /// A header of the grammar's shape, separators and names drawn from
    /// [`SEPARATORS`] and [`Generator::name`], with [`QUOTATIONS`] where a
    /// header token may stand, then free text.
    fn shaped(&mut self) -> String {
        let mut text = String::from(self.pick(&SEPARATORS));
        self.quotation(&mut text);
        for keyword in ["module", "prelude"] {
            if self.next().is_multiple_of(3) {
                self.keyword(&mut text, keyword);
                self.quotation(&mut text);
            }
        }
        for _ in 0..self.next() % 4 {
            for modifier in ["public", "meta"] {
                if self.next().is_multiple_of(4) {
                    self.keyword(&mut text, modifier);
                    self.quotation(&mut text);
                }
            }
            self.keyword(&mut text, "import");
            if self.next().is_multiple_of(4) {
                self.keyword(&mut text, "all");
            }
            self.quotation(&mut text);
            let name = self.name();
            text.push_str(&name);
            text.push_str(self.pick(&SEPARATORS));
            self.quotation(&mut text);
        }
        let tail = self.free();
        text + &tail
    }

    /// Alternately free and shaped headers.
    fn header(&mut self) -> String {
        if self.next().is_multiple_of(2) {
            self.free()
        } else {
            self.shaped()
        }
    }
}

/// What a shaped header puts between its words.
const SEPARATORS: [&str; 16] = [
    " ",
    " ",
    "\n",
    "\r\n",
    "",
    "\t",
    "\r",
    "--c\n",
    "/-c-/",
    "/- /- -/ -/",
    "/-/- x -/ ",
    "/--d-/",
    "/-!d-/",
    "/- --/ ",
    "/- ---/ ",
    "\n\n",
];

/// The names a shaped header imports.
const NAMES: [&str; 14] = [
    "A",
    "B.C",
    "Foo.Bar",
    "fun",
    "at",
    "Type",
    "_x",
    "\u{3b1}",
    "\u{ab}a\u{bb}",
    "A.",
    "x1",
    "module",
    "A.fun",
    "\u{2081}",
];

/// Differential fuzzing: generated headers from a fixed seed, read by both of
/// Lean's readers. Whenever the native reader returns imports, both Lean
/// readers must read that header, with those names; whenever they disagree,
/// refuse or are unusable, the native reader must refuse. Run like the
/// oracle; `MERCI_FUZZ_SEED` (decimal or `0x` hexadecimal) and
/// `MERCI_FUZZ_HEADERS` replace [`SEED`] and [`GENERATED`] for exploratory
/// runs:
///
/// ```sh
/// MERCI_LEAN=... cargo test -p mercies --test oracle -- --ignored --nocapture
/// ```
#[test]
#[ignore = "runs the pinned Lean toolchain; set MERCI_LEAN to its absolute `lean` path"]
fn the_native_reader_agrees_with_lean_on_generated_headers() {
    let lean = lean_binary();
    let seed = std::env::var("MERCI_FUZZ_SEED").map_or(SEED, |seed| {
        match seed.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => seed.parse(),
        }
        .expect("MERCI_FUZZ_SEED must be a decimal or 0x-hexadecimal u64")
    });
    let generated = std::env::var("MERCI_FUZZ_HEADERS").map_or(GENERATED, |count| {
        count.parse().expect("MERCI_FUZZ_HEADERS must be a count")
    });
    let mut generator = Generator::new(seed);
    let texts: Vec<String> = (0..generated).map(|_| generator.header()).collect();
    let mut counts = BTreeMap::new();
    let mut unsound = Vec::new();
    // Refusals the `$` rule makes although both readers agree.
    let mut quoted = 0usize;
    for (text, (lake, lean)) in texts.iter().zip(read_texts(&lean, &texts)) {
        let native = native(text);
        let class = classify(&native, &lake, &lean);
        *counts.entry(format!("{class:?}")).or_insert(0usize) += 1;
        if class == Class::Conservative && text.contains('$') {
            quoted += 1;
        }
        if class == Class::Unsound {
            unsound.push(format!(
                "{text:?}: native {native:?}, lake {lake:?}, lean {lean:?}"
            ));
        }
    }
    println!(
        "fuzz: seed {seed:#x}, {generated} headers, {} class edges: {counts:?}, {quoted} of the \
         conservative ones holding a `$`",
        generator.edges.len()
    );
    for case in unsound.iter().take(40) {
        println!("unsound: {case}");
    }
    assert!(unsound.is_empty(), "{} unsound readings", unsound.len());
}
