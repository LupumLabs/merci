//! The character classes of Lean 4.31.0 that `mercies::lean::header` ports, as
//! maximal runs of Unicode scalars, `(first, last)`, a run broken by the
//! surrogates, which are no scalars.
//!
//! Derived with the real toolchain, not copied from its source: `lean --run
//! oracle.lean classes` evaluates each of Lean's predicates on every scalar.
//! The toolchain's sources that define them hash as [`SOURCES`] says. The
//! ignored `leans_character_classes_are_the_table` in `oracle.rs` derives the
//! table again and checks those hashes; `the_reader_ports_leans_character_classes`,
//! there too and not ignored, checks the reader's predicates against it with
//! no Lean at hand.

/// The Lean release the table was derived from.
pub const RELEASE: &str = "4.31.0";

/// The sources of the toolchain the table was derived from, below its root,
/// by SHA-256.
pub const SOURCES: [(&str, &str); 2] = [
    (
        "src/lean/Init/Meta/Defs.lean",
        "293adf32a669d46d2a7295101e4c0188d9b632229c96742d6daf489ee6dd84ff",
    ),
    (
        "src/lean/Init/Data/Char/Basic.lean",
        "70fae2b9cd8cf833bee0c1913b7f129451b09ae7906f749dc852bbfc33d86c4d",
    ),
];

/// Each class, by Lean's name for its predicate, and its runs.
pub const CLASSES: [(&str, &[(u32, u32)]); 10] = [
    (
        "isIdFirst",
        &[
            (0x41, 0x5A),
            (0x5F, 0x5F),
            (0x61, 0x7A),
            (0xC0, 0xD6),
            (0xD8, 0xF6),
            (0xF8, 0x17F),
            (0x391, 0x39F),
            (0x3A1, 0x3A2),
            (0x3A4, 0x3A9),
            (0x3B1, 0x3BA),
            (0x3BC, 0x3FB),
            (0x1F00, 0x1FFE),
            (0x2100, 0x214F),
            (0x1D49C, 0x1D59F),
        ],
    ),
    (
        "isIdRest",
        &[
            (0x21, 0x21),
            (0x27, 0x27),
            (0x30, 0x39),
            (0x3F, 0x3F),
            (0x41, 0x5A),
            (0x5F, 0x5F),
            (0x61, 0x7A),
            (0xC0, 0xD6),
            (0xD8, 0xF6),
            (0xF8, 0x17F),
            (0x391, 0x39F),
            (0x3A1, 0x3A2),
            (0x3A4, 0x3A9),
            (0x3B1, 0x3BA),
            (0x3BC, 0x3FB),
            (0x1D62, 0x1D6A),
            (0x1F00, 0x1FFE),
            (0x2080, 0x2089),
            (0x2090, 0x209C),
            (0x2100, 0x214F),
            (0x2C7C, 0x2C7C),
            (0x1D49C, 0x1D59F),
        ],
    ),
    (
        "isLetterLike",
        &[
            (0xC0, 0xD6),
            (0xD8, 0xF6),
            (0xF8, 0x17F),
            (0x391, 0x39F),
            (0x3A1, 0x3A2),
            (0x3A4, 0x3A9),
            (0x3B1, 0x3BA),
            (0x3BC, 0x3FB),
            (0x1F00, 0x1FFE),
            (0x2100, 0x214F),
            (0x1D49C, 0x1D59F),
        ],
    ),
    (
        "isSubScriptAlnum",
        &[
            (0x1D62, 0x1D6A),
            (0x2080, 0x2089),
            (0x2090, 0x209C),
            (0x2C7C, 0x2C7C),
        ],
    ),
    ("isIdBeginEscape", &[(0xAB, 0xAB)]),
    ("isIdEndEscape", &[(0xBB, 0xBB)]),
    ("Char.isWhitespace", &[(0x9, 0xA), (0xD, 0xD), (0x20, 0x20)]),
    ("Char.isAlpha", &[(0x41, 0x5A), (0x61, 0x7A)]),
    ("Char.isDigit", &[(0x30, 0x39)]),
    (
        "Char.isHexDigit",
        &[(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)],
    ),
];

/// A character predicate.
pub type Predicate = fn(char) -> bool;

/// The reader's predicate for each class in [`CLASSES`], in that order: its
/// own ports, and the standard library's ASCII predicates where it calls
/// those.
pub const PREDICATES: [(&str, Predicate); 10] = [
    ("isIdFirst", mercies::lean::name::id_first),
    ("isIdRest", mercies::lean::name::id_rest),
    ("isLetterLike", mercies::lean::name::letter_like),
    ("isSubScriptAlnum", mercies::lean::name::subscript_alnum),
    ("isIdBeginEscape", mercies::lean::name::id_begin_escape),
    ("isIdEndEscape", mercies::lean::name::id_end_escape),
    ("Char.isWhitespace", mercies::lean::name::whitespace),
    ("Char.isAlpha", |c| c.is_ascii_alphabetic()),
    ("Char.isDigit", |c| c.is_ascii_digit()),
    ("Char.isHexDigit", |c| c.is_ascii_hexdigit()),
];

/// The maximal runs of scalars on which `holds` is true, derived as
/// `oracle.lean` derives Lean's: each code point in turn, a surrogate ending
/// a run.
pub fn runs(holds: impl Fn(char) -> bool) -> Vec<(u32, u32)> {
    let mut found = Vec::new();
    let mut start = None;
    for code in 0..=0x10_FFFF_u32 {
        match (start, char::from_u32(code).is_some_and(&holds)) {
            (None, true) => start = Some(code),
            (Some(first), false) => {
                found.push((first, code - 1));
                start = None;
            }
            _ => {}
        }
    }
    if let Some(first) = start {
        found.push((first, 0x10_FFFF));
    }
    found
}

/// The scalars on either side of every edge of `runs`: each run's first and
/// last, the one before its first and the one after its last.
pub fn edges(runs: &[(u32, u32)]) -> Vec<char> {
    runs.iter()
        .flat_map(|&(first, last)| [first.wrapping_sub(1), first, last, last + 1])
        .filter_map(char::from_u32)
        .collect()
}
