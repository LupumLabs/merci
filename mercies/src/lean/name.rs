//! Lean module names and Lake's module globs.

use std::{cmp::Ordering, fmt, str::FromStr};

use super::quote::{SPELLING, quote};

/// Longest module name accepted, in bytes.
pub const MAX_NAME: usize = 1024;

/// A dotted Lean module name whose every component is a plain identifier.
///
/// Escaped components (`«a b»`) are refused: no module in a checked tree needs
/// one, and refusing them keeps one spelling per module. A component is an
/// identifier by Lean 4.31's own classes ([`id_first`], [`id_rest`]), so a
/// name is spelled exactly as Lean prints it and as the header reader reads
/// it; anything Lean would escape is refused.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct ModuleName(Box<str>);

/// Why a string is not a [`ModuleName`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameError {
    /// The name is empty or has an empty component.
    Empty,
    /// The name exceeds [`MAX_NAME`] bytes.
    TooLong,
    /// A component uses `«»` escaping.
    Escaped,
    /// A component is not a Lean identifier: its spelling, quoted, so at
    /// most [`SPELLING`] bytes of it.
    Component(String),
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("empty module name or component"),
            Self::TooLong => write!(f, "module name longer than {MAX_NAME} bytes"),
            Self::Escaped => f.write_str("escaped `«»` module name component"),
            Self::Component(spelling) => write!(f, "not a Lean identifier: `{spelling}`"),
        }
    }
}

impl std::error::Error for NameError {}

// The character classes of Lean 4.31 the header reader ports, each by the
// name Lean gives it. `merci/mercies/tests/oracle.rs` compares each with a
// table derived from the toolchain, over every Unicode scalar, and, given
// the toolchain, derives that table again with Lean.

/// Lean's identifier start (`isIdFirst` in Lean 4.31's `Init/Meta/Defs.lean`):
/// an ASCII letter, `_`, or a letter-like symbol. Other scripts are not
/// identifiers to Lean, so neither are they here.
#[must_use]
pub fn id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || letter_like(c)
}

/// Lean's identifier continuation (`isIdRest`): a start, an ASCII digit,
/// `'`, `!`, `?`, or a subscript letter or digit.
#[must_use]
pub fn id_rest(c: char) -> bool {
    id_first(c) || c.is_ascii_digit() || matches!(c, '\'' | '!' | '?') || subscript_alnum(c)
}

/// One run of code points an identifier admits, both ends included, and
/// whether every code point in it is known to print as a visible letter or
/// digit.
#[derive(Clone, Copy)]
struct Run {
    first: u32,
    last: u32,
    visible: bool,
}

impl Run {
    const fn new(first: u32, last: u32, visible: bool) -> Self {
        Self {
            first,
            last,
            visible,
        }
    }

    fn holds(self, c: char) -> bool {
        (self.first..=self.last).contains(&u32::from(c))
    }
}

/// The runs of [`subscript_alnum`]. Every one is an assigned, visible letter
/// or digit.
const SUBSCRIPT: [Run; 4] = [
    Run::new(0x2080, 0x2089, true),
    Run::new(0x2090, 0x209c, true),
    Run::new(0x1d62, 0x1d6a, true),
    Run::new(0x2c7c, 0x2c7c, true),
];

/// The runs of [`letter_like`], its exclusions cut out. Visible: lower
/// Greek, Latin-1 and Latin Extended-A letters, and upper Greek but the run
/// holding U+03A2, which is unassigned. The rest hold unassigned code points
/// or symbols: Coptic and Greek symbols, polytonic Greek, the letter-like
/// symbols, and the mathematical alphanumerics.
const LETTER_LIKE: [Run; 13] = [
    // Lower Greek, but λ.
    Run::new(0x3b1, 0x3ba, true),
    Run::new(0x3bc, 0x3c9, true),
    // Upper Greek, but Π and Σ.
    Run::new(0x391, 0x39f, true),
    Run::new(0x3a1, 0x3a2, false),
    Run::new(0x3a4, 0x3a9, true),
    Run::new(0x3ca, 0x3fb, false),
    Run::new(0x1f00, 0x1ffe, false),
    Run::new(0x2100, 0x214f, false),
    Run::new(0x1d49c, 0x1d59f, false),
    // Latin-1 letters, but × and ÷.
    Run::new(0xc0, 0xd6, true),
    Run::new(0xd8, 0xf6, true),
    Run::new(0xf8, 0xff, true),
    // Latin Extended-A.
    Run::new(0x100, 0x17f, true),
];

/// Whether `c` is a non-ASCII character an identifier admits that is known
/// to print as a visible letter or digit: a quoted text shows only these
/// raw, beside ASCII.
pub(super) fn visible(c: char) -> bool {
    LETTER_LIKE
        .iter()
        .chain(&SUBSCRIPT)
        .any(|run| run.visible && run.holds(c))
}

/// Lean's `isSubScriptAlnum`: the subscript digits U+2080 to U+2089, the
/// subscript letters U+2090 to U+209C, U+1D62 to U+1D6A and U+2C7C. The
/// subscript signs between them, U+208A to U+208F, are none.
#[must_use]
pub fn subscript_alnum(c: char) -> bool {
    SUBSCRIPT.iter().any(|run| run.holds(c))
}

/// Lean's `isIdBeginEscape`: `«`, which opens a quoted name component.
#[must_use]
pub const fn id_begin_escape(c: char) -> bool {
    c == '«'
}

/// Lean's `isIdEndEscape`: `»`, which closes a quoted name component.
#[must_use]
pub const fn id_end_escape(c: char) -> bool {
    c == '»'
}

/// Lean's `Char.isWhitespace`: a space, a tab, a carriage return or a line
/// feed, and nothing else.
#[must_use]
pub const fn whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// Lean's `isLetterLike`: Greek but λ, Π and Σ, Coptic, polytonic Greek,
/// letter-like symbols, mathematical alphanumerics, Latin-1 letters but ×
/// and ÷, and Latin Extended-A.
#[must_use]
pub fn letter_like(c: char) -> bool {
    LETTER_LIKE.iter().any(|run| run.holds(c))
}

/// Whether `component` is one plain identifier.
#[must_use]
pub fn identifier(component: &str) -> bool {
    let mut chars = component.chars();
    chars.next().is_some_and(id_first) && chars.all(id_rest)
}

/// Checks `name` as [`ModuleName::new`] does, allocating only for a refused
/// component's quoted spelling.
pub(super) fn check(name: &str) -> Result<(), NameError> {
    if name.len() > MAX_NAME {
        return Err(NameError::TooLong);
    }
    for component in name.split('.') {
        let mut chars = component.chars();
        match chars.next() {
            None => return Err(NameError::Empty),
            Some(first) if id_begin_escape(first) => return Err(NameError::Escaped),
            Some(first) if id_first(first) && chars.all(id_rest) => {}
            Some(_) => return Err(NameError::Component(quote(component, SPELLING))),
        }
    }
    Ok(())
}

impl ModuleName {
    /// Validates a dotted module name.
    ///
    /// # Errors
    ///
    /// When the name is empty, too long, escaped, or has a component that is
    /// not a Lean identifier.
    pub fn new(name: &str) -> Result<Self, NameError> {
        check(name)?;
        Ok(Self(name.into()))
    }

    /// The name itself, as Lean spells it: what a path, a registry row, a
    /// key or a comparison is made from.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// The name as a diagnostic shows it, not the name: [`quote`]d, so an
    /// identifier character not known to print visibly is escaped. A
    /// `ModuleName` has no `Display`, so its text is never taken from this by
    /// accident; [`ModuleName::as_str`] is the spelling.
    #[must_use]
    pub fn quoted(&self) -> impl fmt::Display + '_ {
        Quoted(&self.0, "")
    }

    /// The name whose components are `components`, each checked whole, so
    /// a component holding a dot (the file `B.C.lean`) is refused instead
    /// of read as two.
    ///
    /// # Errors
    ///
    /// When there are no components, or the name or one component is not
    /// accepted by [`ModuleName::new`].
    pub fn from_components(components: &[&str]) -> Result<Self, NameError> {
        // The length is bounded before anything is joined: the separators
        // count, and a sum past `usize` is too long as well.
        let length = components
            .iter()
            .try_fold(components.len().saturating_sub(1), |total, part| {
                total.checked_add(part.len())
            });
        if length.is_none_or(|length| length > MAX_NAME) {
            return Err(NameError::TooLong);
        }
        if let Some(dotted) = components.iter().find(|part| part.contains('.')) {
            return Err(NameError::Component(quote(dotted, SPELLING)));
        }
        Self::new(&components.join("."))
    }

    /// The components, outermost first.
    pub fn components(&self) -> impl Iterator<Item = &str> {
        self.0.split('.')
    }

    /// The first component: the name Lean's search path resolves.
    #[must_use]
    pub fn root(&self) -> &str {
        self.0.split('.').next().unwrap_or(&self.0)
    }

    /// Whether `self` is `other` or one of its submodules.
    #[must_use]
    pub fn is_within(&self, other: &Self) -> bool {
        self.0
            .strip_prefix(&*other.0)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }

    /// Whether `self` is a strict submodule of `other`.
    #[must_use]
    pub fn is_below(&self, other: &Self) -> bool {
        self.0.len() > other.0.len() && self.is_within(other)
    }
}

impl FromStr for ModuleName {
    type Err = NameError;

    fn from_str(name: &str) -> Result<Self, Self::Err> {
        Self::new(name)
    }
}

/// A name and a suffix of the reader's own, as a diagnostic shows them.
struct Quoted<'a>(&'a str, &'static str);

impl fmt::Display for Quoted<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", quote(self.0, MAX_NAME), self.1)
    }
}

/// [`ModuleName::quoted`] in backticks: a diagnostic rendering, not the name.
impl fmt::Debug for ModuleName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}`", self.quoted())
    }
}

/// Component-wise order, so a module sorts directly before its submodules.
impl Ord for ModuleName {
    fn cmp(&self, other: &Self) -> Ordering {
        self.components().cmp(other.components())
    }
}

impl PartialOrd for ModuleName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Lake's module glob: `A.B` is the module, `A.B.*` it and its submodules,
/// `A.B.+` its submodules only.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Glob {
    /// Exactly one module.
    One(ModuleName),
    /// A module and every submodule (`.*`).
    AndSubmodules(ModuleName),
    /// Every strict submodule (`.+`).
    Submodules(ModuleName),
}

impl Glob {
    /// Parses Lake's spelling.
    ///
    /// # Errors
    ///
    /// When the stem is not a [`ModuleName`].
    pub fn new(spelling: &str) -> Result<Self, NameError> {
        match (spelling.strip_suffix(".*"), spelling.strip_suffix(".+")) {
            (Some(stem), _) => ModuleName::new(stem).map(Self::AndSubmodules),
            (None, Some(stem)) => ModuleName::new(stem).map(Self::Submodules),
            (None, None) => ModuleName::new(spelling).map(Self::One),
        }
    }

    /// Whether the glob covers `module`.
    #[must_use]
    pub fn matches(&self, module: &ModuleName) -> bool {
        match self {
            Self::One(name) => module == name,
            Self::AndSubmodules(name) => module.is_within(name),
            Self::Submodules(name) => module.is_below(name),
        }
    }

    /// The module the glob is anchored at.
    #[must_use]
    pub const fn stem(&self) -> &ModuleName {
        match self {
            Self::One(name) | Self::AndSubmodules(name) | Self::Submodules(name) => name,
        }
    }

    /// The glob as a diagnostic shows it, not its spelling: its stem
    /// [`ModuleName::quoted`], then `.*` or `.+`.
    #[must_use]
    pub fn quoted(&self) -> impl fmt::Display + '_ {
        let suffix = match self {
            Self::One(_) => "",
            Self::AndSubmodules(_) => ".*",
            Self::Submodules(_) => ".+",
        };
        Quoted(self.stem().as_str(), suffix)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn name(text: &str) -> ModuleName {
        ModuleName::new(text).unwrap()
    }

    #[test]
    fn only_plain_identifiers_name_modules() {
        for good in [
            "A",
            "A.B",
            "_a.b'?!",
            "Λ.α₁",
            "Mathlib.Data.Nat",
            "\u{2115}",
            "Aé.Bᵢ",
        ] {
            assert!(ModuleName::new(good).is_ok(), "{good}");
        }
        for (bad, error) in [
            ("", NameError::Empty),
            ("A.", NameError::Empty),
            (".A", NameError::Empty),
            ("A..B", NameError::Empty),
            ("«A»", NameError::Escaped),
            ("A.«B c»", NameError::Escaped),
            ("1A", NameError::Component("1A".to_owned())),
            ("A-B", NameError::Component("A-B".to_owned())),
            ("A B", NameError::Component("A B".to_owned())),
            ("A/B", NameError::Component("A/B".to_owned())),
            // Lean's own classes: other scripts, λ, and × are no identifier.
            ("\u{41f}", NameError::Component("\\u{41f}".to_owned())),
            ("\u{3bb}x", NameError::Component("\\u{3bb}x".to_owned())),
            ("A.\u{d7}", NameError::Component("\\u{d7}".to_owned())),
        ] {
            assert_eq!(ModuleName::new(bad), Err(error), "{bad:?}");
        }
        assert_eq!(
            ModuleName::new(&"A".repeat(MAX_NAME + 1)),
            Err(NameError::TooLong)
        );
    }

    #[test]
    fn a_run_is_shown_raw_only_when_every_code_point_is_a_letter_or_digit() {
        // The standard library's Unicode properties, in a test only: each
        // run's flag is what they say of every code point in it.
        for run in LETTER_LIKE.iter().chain(&SUBSCRIPT) {
            let letters = (run.first..=run.last)
                .all(|code| char::from_u32(code).is_some_and(char::is_alphanumeric));
            assert_eq!(run.visible, letters, "{:#x}..={:#x}", run.first, run.last);
        }
    }

    #[test]
    fn a_name_shows_only_visible_characters() {
        // Lean's letter-like class admits U+03A2, which is unassigned.
        let name = ModuleName::new("A\u{3a2}.αé").unwrap();
        assert_eq!(name.as_str(), "A\u{3a2}.αé");
        assert_eq!(name.quoted().to_string(), "A\\u{3a2}.αé");
        assert_eq!(format!("{name:?}"), "`A\\u{3a2}.αé`");
    }

    #[test]
    fn refused_components_are_quoted_and_bounded() {
        assert_eq!(
            ModuleName::new("\u{1b}[2J"),
            Err(NameError::Component("\\u{1b}[2J".to_owned()))
        );
        let Err(NameError::Component(spelling)) = ModuleName::new(&format!("{}-", "A".repeat(500)))
        else {
            panic!("a hyphen is no identifier character");
        };
        assert!(spelling.len() <= SPELLING + '…'.len_utf8(), "{spelling}");
    }

    #[test]
    fn components_are_taken_whole() {
        assert_eq!(ModuleName::from_components(&["A", "B"]), Ok(name("A.B")));
        assert_eq!(
            ModuleName::from_components(&["A", "B.C"]),
            Err(NameError::Component("B.C".to_owned()))
        );
        assert_eq!(ModuleName::from_components(&[]), Err(NameError::Empty));
    }

    #[test]
    fn components_are_bounded_before_they_are_joined() {
        // Too long in all, by the separators too: refused before a join.
        let half = "A".repeat(MAX_NAME / 2);
        assert_eq!(
            ModuleName::from_components(&[&half, &half]),
            Err(NameError::TooLong)
        );
        assert_eq!(
            ModuleName::from_components(&[&half, &half[1..]]).map(|name| name.as_str().len()),
            Ok(MAX_NAME)
        );
        let huge = format!("{}.B", "A".repeat(1 << 20));
        assert_eq!(
            ModuleName::from_components(&[&huge]),
            Err(NameError::TooLong)
        );
        // A dotted component within the bound is copied only as far as a
        // quoted spelling goes.
        let dotted = format!("{}.B", "A".repeat(200));
        let Err(NameError::Component(spelling)) = ModuleName::from_components(&[&dotted]) else {
            panic!("a dotted component is refused");
        };
        assert!(spelling.len() <= SPELLING + '…'.len_utf8(), "{spelling}");
    }

    #[test]
    fn order_is_by_component_not_by_byte() {
        // `'` sorts before `.` as a byte, but `A` is a prefix of `A'`.
        assert!(name("A.C") < name("A'.B"));
        assert!("A'.B" < "A.C");
        assert!(name("A") < name("A.B"));
        assert!(name("A.B.C") < name("A.C"));
    }

    #[test]
    fn nesting_follows_components() {
        assert!(name("A.B").is_within(&name("A")));
        assert!(name("A").is_within(&name("A")));
        assert!(!name("AB").is_within(&name("A")));
        assert!(name("A.B").is_below(&name("A")));
        assert!(!name("A").is_below(&name("A")));
        assert_eq!(name("A.B").root(), "A");
    }

    #[test]
    fn globs_are_lakes() {
        let (one, and_sub, sub) = (
            Glob::new("A.B").unwrap(),
            Glob::new("A.B.*").unwrap(),
            Glob::new("A.B.+").unwrap(),
        );
        for (module, expected) in [
            ("A.B", [true, true, false]),
            ("A.B.C", [false, true, true]),
            ("A.B.C.D", [false, true, true]),
            ("A.BC", [false, false, false]),
            ("A", [false, false, false]),
        ] {
            let module = name(module);
            assert_eq!(
                [
                    one.matches(&module),
                    and_sub.matches(&module),
                    sub.matches(&module)
                ],
                expected,
                "{module:?}"
            );
        }
        assert_eq!(and_sub.quoted().to_string(), "A.B.*");
        assert_eq!(
            Glob::new("ℕ.+").unwrap().quoted().to_string(),
            "\\u{2115}.+"
        );
        assert!(Glob::new("A.*.B").is_err());
        assert!(Glob::new("*").is_err());
    }

    fn component() -> impl Strategy<Value = String> {
        "[A-Za-z_][A-Za-z0-9_'!?]{0,4}"
    }

    proptest! {
        #[test]
        fn names_split_and_join(parts in prop::collection::vec(component(), 1..5)) {
            let module = ModuleName::new(&parts.join(".")).unwrap();
            prop_assert_eq!(module.components().collect::<Vec<_>>(), parts.iter().map(String::as_str).collect::<Vec<_>>());
            prop_assert_eq!(module.as_str().parse::<ModuleName>(), Ok(module));
        }

        #[test]
        fn glob_matching_is_definitional(
            stem in prop::collection::vec(component(), 1..3),
            tail in prop::collection::vec(component(), 0..3),
        ) {
            let base = name(&stem.join("."));
            let module = name(&stem.iter().chain(&tail).cloned().collect::<Vec<_>>().join("."));
            prop_assert_eq!(Glob::One(base.clone()).matches(&module), tail.is_empty());
            prop_assert!(Glob::AndSubmodules(base.clone()).matches(&module));
            prop_assert_eq!(Glob::Submodules(base).matches(&module), !tail.is_empty());
        }
    }
}
