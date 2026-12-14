use proptest::prelude::*;

use super::{
    lex::{KEYWORDS, TOKENS},
    *,
};
use crate::lean::quote::raw;

/// Every imported name as spelled, in order, repeats included.
fn read(source: &str) -> Result<Vec<String>, HeaderError> {
    super::imports(source).map(|names| names.into_iter().map(str::to_owned).collect())
}

fn imports(source: &str) -> Vec<String> {
    Header::parse(source)
        .unwrap()
        .imports()
        .iter()
        .map(|name| name.as_str().to_owned())
        .collect()
}

#[test]
fn imports_end_at_the_first_other_token() {
    assert_eq!(
        imports("import A\nimport B.C\n\ndef x := 1\nimport D\n"),
        ["A", "B.C"]
    );
    assert_eq!(imports(""), Vec::<String>::new());
    assert_eq!(
        imports("-- c\n/- a /- nested -/ b -/ import A -- t\nimport B"),
        ["A", "B"]
    );
    assert_eq!(
        imports("module\npublic section\nimport A\n"),
        Vec::<String>::new()
    );
    assert_eq!(
        imports("module\nmeta def x := 1\nimport A\n"),
        Vec::<String>::new()
    );
    let source = "/- # Title\n  with /- nested -/ text -/\nmodule\n\
        import Aeneas -- library\npublic import Merci.A\nimport all Batteries.Data.List.Perm\n\
        /- import Not.This -/\nnamespace X\nimport Never\n";
    assert_eq!(
        imports(source),
        ["Aeneas", "Merci.A", "Batteries.Data.List.Perm"]
    );
    assert_eq!(imports("import A--comment\nimport B"), ["A", "B"]);
}

#[test]
fn repeated_imports_collapse_in_first_order() {
    assert_eq!(
        read("import B\nimport A\nimport B\n").unwrap(),
        ["B", "A", "B"]
    );
    assert_eq!(imports("import B\nimport A\nimport B\n"), ["B", "A"]);
}

#[test]
fn a_parsed_name_keeps_its_exact_spelling() {
    // Both of Lean's readers read these as names: `ℕ`, and one name in each
    // identifier run a diagnostic escapes.
    let names = ["ℕ", "\u{3a1}", "\u{3ca}", "\u{1f00}", "\u{1d49c}.\u{2115}"];
    let source = names.map(|name| format!("import {name}\n")).concat();
    let header = Header::parse(&source).unwrap();
    let spelled: Vec<&str> = header.imports().iter().map(ModuleName::as_str).collect();
    assert_eq!(spelled, names);
    assert_eq!(super::imports(&source).unwrap(), names);
    // What a diagnostic shows is not the name.
    let shown: Vec<String> = header
        .imports()
        .iter()
        .map(|name| name.quoted().to_string())
        .collect();
    assert_eq!(
        shown,
        [
            "\\u{2115}",
            "\\u{3a1}",
            "\\u{3ca}",
            "\\u{1f00}",
            "\\u{1d49c}.\\u{2115}"
        ]
    );
}

/// Each case here and in [`refuses_what_lean_refuses_or_reads_otherwise`] was
/// read by Lean 4.31's `parseImports'` and header parser;
/// `merci/mercies/tests/oracle.rs` replays them against the pinned toolchain.
#[test]
fn reads_what_both_readers_read() {
    for (source, expected) in [
        // A doc comment is a token: it ends the header.
        ("/-! Module doc. -/\nimport A\n", &[][..]),
        ("/-- Doc. -/\nimport A\n", &[]),
        ("/--/ import A", &[]),
        ("import A\n/-! Doc. -/\nimport B\n", &["A"]),
        // `private` is no import modifier, and modifiers keep their order.
        ("private import A\n", &[]),
        ("module\nmeta public import A\n", &[]),
        ("prelude\nmodule\nimport A\n", &[]),
        ("module\nmodule\nimport A\n", &[]),
        ("module\npublic meta import A\nimport all B\n", &["A", "B"]),
        ("import A import B", &["A", "B"]),
        ("import A\r\nimport B\r\n", &["A", "B"]),
        ("import A\npublic section\n", &["A"]),
        // Both readers close this comment at the same `-/`.
        ("/- a ---/ import A", &["A"]),
        // Both step over the character after `/-`: one comment, not two.
        (
            "/-/- text -/ import Lean\ndef marker := \"-/\"\n",
            &["Lean"],
        ),
        ("/--/ -/ import A", &[]),
        ("import A\u{3b1}.B\u{2081}", &["A\u{3b1}.B\u{2081}"]),
        // After an import or `prelude`, the next token's errors are discarded.
        ("import A\nat\t", &["A"]),
        ("import A /-!\t-/", &["A"]),
        ("import A/-- doc -/", &["A"]),
        ("prelude\n@[\t", &[]),
        ("/-! Module doc. -/\nnamespace X\n", &[]),
        ("theorem t : True := trivial\n", &[]),
        // Any first command the elaborator lexes without error.
        ("@[simp] theorem t : True := True.intro\n", &[]),
        ("\u{feff}import A", &[]),
        ("#eval 1\n", &[]),
        ("\"unterminated", &[]),
        ("1.x", &[]),
        ("\u{ab}x\u{bb} y", &[]),
        ("%\t", &[]),
        // A `%` after whitespace is no token antiquotation: the header ends
        // before it for both readers.
        ("module %$x\nimport A\n", &[]),
        ("import A\n%$x\nimport C\n", &["A"]),
        ("import A %$x\nimport C\n", &["A"]),
        // A keyword inside a dotted name, or a near miss, is a name.
        (
            "import Foo.fun\nimport fun.Foo\nimport funs\nimport at",
            &["Foo.fun", "fun.Foo", "funs", "at"],
        ),
    ] {
        assert_eq!(
            read(source).ok(),
            Some(expected.iter().map(ToString::to_string).collect()),
            "{source:?}"
        );
    }
}

#[test]
fn refuses_what_lean_refuses_or_reads_otherwise() {
    for source in [
        // Lean refuses these.
        "import A\n\timport B",
        "import\tA",
        "import A\rimport B",
        "/- unterminated",
        "import A /- unterminated",
        "public import A",
        "meta import A",
        "import all A",
        "module\npublic import all A",
        "import module",
        "module\nimport all fun",
        "import _",
        "import Type",
        // Lake and Lean read these differently.
        "/- a --/ import A",
        "/- a ----/ import A",
        "importA",
        "import allocator",
        "moduleX\nimport A",
        // In a header without imports, the elaborator reads the next token
        // without backtracking: its errors refuse the header.
        "at\t",
        "module\nfun_\t",
        "/-!\tdoc -/",
        "x /- unterminated",
        "@[\t",
        // An opener right after a name.
        "import A/-!\t-/",
        // Lexical errors the elaborator reports in a first command.
        "1.\tx",
        "'a",
        "0x",
        "\"\\q\"",
        "\u{ab}x",
        // Syntax-quotation forms the elaborator's header parser reads and
        // Lake does not: any `$` where a header token may stand, at the
        // start, after `module` or `prelude`, before, inside, between and
        // after imports, whatever follows it, and a `%` right after a
        // header keyword.
        "$[import B]*\nimport C\n",
        "$h\n",
        "module\n$[prelude]?\nimport A\n",
        "module\n$x\nimport C\n",
        "prelude\n$x",
        "prelude\n$x\nimport C\n",
        "import A\n$x",
        "import A\n$[import B]*\nimport C\n",
        "import A\n$[import B]*",
        "import A\n$[import B]?\nimport C\n",
        "import A\n$x*\nimport C\n",
        "import A\n$x,*\nimport C\n",
        "import A\n$x:import\nimport C\n",
        "import A\n$$x\nimport C\n",
        "import A\n$_\nimport C\n",
        "import A\n$(x)\nimport C\n",
        "import A\n$ x\nimport C\n",
        "import A\n$",
        "import A\n/- c -/ $x",
        "module\n$x:public import A\n",
        "module\n$[public]? import A\n",
        "module\npublic $x:meta import A\n",
        "module\npublic $[meta]? import A\n",
        "module\npublic $x? import A\n",
        "module\nmeta $x:meta import A\n",
        "module\nimport $[all]? A\n",
        "module\nimport all $x\n",
        "import $x\n",
        "import A.$x\n",
        "module%$x\nimport A\n",
        "prelude%$x\nimport A\n",
        "module\npublic%$x import A\n",
        "module\nmeta%$x import A\n",
        "module\npublic meta%$x import A\n",
        "import%$x A\n",
        "module\nimport all%$x A\n",
        "import A.%$x\n",
        // Spellings this reader does not model.
        "import A.«b»",
        "import A.B.",
        "import A,",
        "import A\u{a0}",
        "import «Batteries».Data.List.Perm\nimport Aeneas\n",
        "import",
    ] {
        assert!(read(source).is_err(), "{source:?}: {:?}", read(source));
    }
}

#[test]
fn refusals_are_typed() {
    for (source, error) in [
        ("import A\n\timport B", HeaderError::Tab),
        ("import A\rimport B", HeaderError::CarriageReturn),
        ("/- open\nimport A\n", HeaderError::UnterminatedComment),
        ("/- a --/ import A", HeaderError::CommentSplit),
        ("public import A", HeaderError::ModifierWithoutModule),
        ("module\npublic import all A", HeaderError::PublicAll),
        ("import module", HeaderError::Keyword("module")),
        ("module\nimport all fun", HeaderError::Keyword("fun")),
        (
            "importA",
            HeaderError::KeywordPrefix {
                keyword: "import",
                spelling: "importA".to_owned(),
            },
        ),
        ("import $x\n", HeaderError::Antiquotation("$x".to_owned())),
        ("import%$x A\n", HeaderError::TokenAntiquotation("import")),
        ("import A.«b»", HeaderError::Escaped("A.".to_owned())),
        ("import", HeaderError::MissingName(None)),
        ("import\n,", HeaderError::MissingName(Some(",".to_owned()))),
        ("import A.\n", HeaderError::RunOn("A".to_owned())),
        ("'a", HeaderError::FirstCommand(LexError::CharacterUnclosed)),
        ("0x", HeaderError::FirstCommand(LexError::Digit)),
        ("\"\\q\"", HeaderError::FirstCommand(LexError::Escape)),
    ] {
        assert_eq!(read(source), Err(error), "{source:?}");
    }
    let long = format!("import {}\n", "A".repeat(crate::lean::name::MAX_NAME + 1));
    assert_eq!(
        Header::parse(&long),
        Err(HeaderError::Name(NameError::TooLong))
    );
}

#[test]
fn a_refused_header_yields_no_imports() {
    // Each first import is one both readers accept; what follows refuses
    // the header, and with it the import before.
    let long = format!(
        "import A\nimport {}\n",
        "B".repeat(crate::lean::name::MAX_NAME + 1)
    );
    for (source, error) in [
        (
            "import A\npublic import B",
            HeaderError::ModifierWithoutModule,
        ),
        ("import A\n\timport B", HeaderError::Tab),
        ("import A\nimport module", HeaderError::Keyword("module")),
        (long.as_str(), HeaderError::Name(NameError::TooLong)),
    ] {
        assert_eq!(super::imports(source), Err(error.clone()), "{source:?}");
        assert_eq!(Header::parse(source), Err(error), "{source:?}");
    }
}

#[test]
fn names_arrive_borrowed_and_refusals_quote_little() {
    let source = "import A\n".repeat(10_000);
    let names = super::imports(&source).unwrap();
    // Every name is a slice of the source: none was allocated.
    let distinct: std::collections::BTreeSet<_> = names.iter().map(|name| name.as_ptr()).collect();
    assert_eq!((names.len(), distinct.len()), (10_000, 10_000));
    assert_eq!(Header::parse(&source).unwrap().imports().len(), 1);
    let long = format!("import {}, x", "A".repeat(100_000));
    let error = read(&long).unwrap_err().to_string();
    assert!(error.len() < 200, "{} bytes", error.len());
}

/// A refused spelling reaches a diagnostic escaped onto one line: no line
/// break, no terminal control sequence, nothing invisible.
#[test]
fn refusals_quote_spellings_on_one_line() {
    for (source, escaped) in [
        ("importA\u{1b}[2J\nimport B", "\\u{1b}[2J"),
        ("import\u{202e}A", "\\u{202e}"),
        ("$x\u{7}\u{9b}31m", "\\u{7}\\u{9b}31m"),
        ("import A\n$[\u{200b}x]*", "\\u{200b}"),
        ("importA\\B", "importA\\u{5c}B"),
        // A language tag passes as no control character, and prints as
        // nothing.
        ("import \u{e0001}", "found `\\u{e0001}`"),
    ] {
        let error = read(source).unwrap_err().to_string();
        assert!(error.contains(escaped), "{source:?}: {error}");
        assert!(
            error.chars().all(|c| raw(c) || "\\`…".contains(c)),
            "{source:?}: {error:?}"
        );
    }
}

#[test]
fn a_subscript_sign_ends_a_name() {
    // Both of Lean's readers end `A` before a subscript sign, U+208A to
    // U+208F, and read `A`; a name never takes one in.
    for code in 0x208a..=0x208f {
        let sign = char::from_u32(code).unwrap();
        assert_eq!(
            read(&format!("import A{sign}\n")),
            Err(HeaderError::RunOn("A".to_owned())),
            "U+{code:04X}"
        );
    }
    // The subscript digits and letters on either side continue it.
    for code in [0x2080, 0x2089, 0x2090, 0x209c] {
        let letter = char::from_u32(code).unwrap();
        assert_eq!(
            read(&format!("import A{letter}\n")).unwrap(),
            [format!("A{letter}")]
        );
    }
}

#[test]
fn the_token_tables_agree() {
    assert!(TOKENS.windows(2).all(|pair| pair[0] < pair[1]));
    let identifiers: Vec<&str> = TOKENS
        .iter()
        .copied()
        .filter(|token| crate::lean::name::identifier(token))
        .collect();
    assert_eq!(identifiers, KEYWORDS);
}

#[test]
fn the_keyword_table_is_sorted_and_identifier_shaped() {
    assert!(KEYWORDS.windows(2).all(|pair| pair[0] < pair[1]));
    for keyword in KEYWORDS {
        assert!(crate::lean::name::identifier(keyword), "{keyword}");
    }
}

fn word() -> impl Strategy<Value = String> {
    "[A-Z][a-z0-9_]{0,3}(\\.[A-Z][a-z0-9_]{0,3}){0,2}"
}

proptest! {
    #[test]
    fn rendered_imports_read_back(
        module in any::<bool>(),
        prelude in any::<bool>(),
        rows in prop::collection::vec((word(), any::<bool>(), any::<bool>(), any::<bool>()), 0..6),
        gap in prop::sample::select(vec![" ", "\n", "\n-- c\n", " /- c /- d -/ -/ "]),
    ) {
        let mut text = String::new();
        if module { text.push_str("module"); text.push_str(gap); }
        if prelude { text.push_str("prelude"); text.push_str(gap); }
        for (name, public, meta, all) in &rows {
            // Modifiers need `module`, and `all` excludes `public`.
            if module && *public && !*all { text.push_str("public "); }
            if module && *meta { text.push_str("meta "); }
            text.push_str("import ");
            if module && *all { text.push_str("all "); }
            text.push_str(name);
            text.push_str(gap);
        }
        text.push_str("def body := 0\n");
        let names: Vec<String> = rows.iter().map(|(name, ..)| name.clone()).collect();
        prop_assert_eq!(read(&text), Ok(names));
    }

    #[test]
    fn any_text_reads_or_is_refused(text in "\\PC{0,64}") {
        let _ = Header::parse(&text);
    }

    #[test]
    fn a_preview_quotes_what_the_whole_spelling_would(
        rest in prop::collection::vec(prop::sample::select(vec!["$", "x", "β", "\u{10348}", " ", "\n", "\u{3000}"]), 0..120),
    ) {
        // Looking at a bounded window changes nothing a reader sees.
        let rest = rest.concat();
        let whole = rest.find(char::is_whitespace).unwrap_or(rest.len());
        prop_assert_eq!(preview(&rest), quote(&rest[..whole], SPELLING));
    }
}
