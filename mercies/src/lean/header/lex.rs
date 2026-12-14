//! The elaborator's lexer (`tokenFnAux` in Lean 4.31's `Lean/Parser/Basic.lean`),
//! ported for the one token it reads outside any backtracking: the first
//! command after a header with neither `prelude` nor an import. An error
//! there refuses the whole header, so the port must find exactly the errors
//! Lean finds, over the pinned token table below.

use std::fmt;

use crate::lean::name::{id_begin_escape, id_end_escape, id_first, id_rest, whitespace};

/// The identifier-shaped tokens of Lean 4.31's header parser: its token
/// table (`Parser.Module.updateTokens (getTokenTable (← mkEmptyEnvironment))`)
/// filtered by `isIdFirst` and `isIdRest`. The elaborator reads each as a
/// keyword, never as a module name; Lake reads it as a name. Sorted bytewise.
/// `merci/mercies/tests/oracle.rs` recomputes the table from the toolchain.
pub const KEYWORDS: [&str; 140] = [
    "Prop",
    "Sort",
    "StateRefT",
    "Type",
    "_",
    "abbrev",
    "add_decl_doc",
    "all",
    "assert!",
    "assert_not_exists",
    "assert_not_imported",
    "attribute",
    "axiom",
    "binder_predicate",
    "break",
    "builtin_initialize",
    "by",
    "catch",
    "class",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "dbg_trace",
    "debug_assert!",
    "declare_syntax_cat",
    "decreasing_by",
    "def",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "do",
    "docs_to_verso",
    "elab",
    "elab_rules",
    "else",
    "end",
    "example",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "grind_pattern",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "inductive_fixpoint",
    "inferInstanceAs",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_tmp",
    "local",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "meta",
    "module",
    "mut",
    "mutual",
    "namespace",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "panic!",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "prelude",
    "private",
    "protected",
    "public",
    "recommended_spelling",
    "register_error_explanation",
    "register_tactic_tag",
    "renaming",
    "repeat",
    "return",
    "scoped",
    "section",
    "set_option",
    "show",
    "show_term_elab",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_extension",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "termination_by?",
    "then",
    "theorem",
    "throwNamedError",
    "throwNamedErrorAt",
    "trailing_parser",
    "try",
    "universe",
    "unless",
    "unlock_limits",
    "unreachable!",
    "unsafe",
    "until",
    "variable",
    "where",
    "while",
    "with",
    "with_weak_namespace",
];

/// Every token of Lean 4.31's header parser, from the same table as
/// [`KEYWORDS`], sorted bytewise. The elaborator lexes the first command
/// after a header against it by longest match; the oracle checks the table
/// against the pinned toolchain.
pub const TOKENS: [&str; 241] = [
    "!",
    "#check",
    "#check_assertions",
    "#check_failure",
    "#dump_async_env_state",
    "#eval",
    "#eval!",
    "#exit",
    "#import_path",
    "#print",
    "#show_deprecated_modules",
    "#synth",
    "#version",
    "#where",
    "#with_exporting",
    "$",
    "&",
    "(",
    ")",
    "*",
    "+",
    ",",
    ",*",
    "-",
    "->",
    ".",
    ".(",
    "..",
    ".{",
    "/-!",
    "/--",
    ":",
    "::",
    ":=",
    ";",
    ";*",
    "<",
    "<-",
    "<=",
    "<|",
    "=/=",
    "=>",
    "=?=",
    "?",
    "@",
    "@&",
    "@[",
    "Prop",
    "Sort",
    "StateRefT",
    "Type",
    "[",
    "]",
    "_",
    "`",
    "`(",
    "`(tactic|",
    "abbrev",
    "add_decl_doc",
    "all",
    "assert!",
    "assert_not_exists",
    "assert_not_imported",
    "attribute",
    "axiom",
    "binder_predicate",
    "binop%",
    "binop_lazy%",
    "binrel%",
    "binrel_no_prop%",
    "break",
    "builtin_initialize",
    "by",
    "catch",
    "class",
    "clear%",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "dbg_trace",
    "debug_assert!",
    "decl_name%",
    "declare_syntax_cat",
    "decreasing_by",
    "def",
    "default_or_ofNonempty%",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "do",
    "docs_to_verso",
    "elab",
    "elabToSyntax%",
    "elab_rules",
    "else",
    "end",
    "ensure_expected_type%",
    "ensure_type_of%",
    "example",
    "export",
    "extends",
    "finally",
    "for",
    "for_in%",
    "for_in'%",
    "forall",
    "from",
    "fun",
    "gen_injective_theorems%",
    "grind_pattern",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "inductive_fixpoint",
    "inferInstanceAs",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "leftact%",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_mvar%",
    "let_tmp",
    "let_λ",
    "local",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "meta",
    "module",
    "mut",
    "mutual",
    "namespace",
    "no_error_if_unused%",
    "no_implicit_lambda%",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "panic!",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "prelude",
    "private",
    "private_decl%",
    "protected",
    "public",
    "recommended_spelling",
    "register_error_explanation",
    "register_tactic_tag",
    "renaming",
    "repeat",
    "return",
    "rightact%",
    "scoped",
    "section",
    "sepBy(",
    "sepBy1(",
    "set_option",
    "show",
    "show_term_elab",
    "sorry",
    "struct_inst_default%",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_extension",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "termination_by?",
    "then",
    "theorem",
    "throwNamedError",
    "throwNamedErrorAt",
    "trailing_parser",
    "try",
    "type_of%",
    "unicode(",
    "universe",
    "unless",
    "unlock_limits",
    "unop%",
    "unreachable!",
    "unsafe",
    "until",
    "value_of%",
    "variable",
    "wait_if_contains_mvar%",
    "wait_if_type_contains_mvar%",
    "wait_if_type_mvar%",
    "where",
    "while",
    "with",
    "with_decl_name%",
    "with_weak_namespace",
    "{",
    "|",
    "|*",
    "|>.",
    "}",
    "·",
    "λ",
    "←",
    "→",
    "↦",
    "∀",
    "⋯",
    "▸",
    "▸*",
    "⟨",
    "⟩",
    "⦃",
    "⦄",
];

/// A lexical error the elaborator reports in the first command after a
/// header, named by Lean's own message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LexError {
    /// `unterminated identifier escape`: a `«` without its `»`.
    UnterminatedEscape,
    /// `expected an identifier`.
    Identifier,
    /// The input ends inside an escape sequence.
    EscapeEnd,
    /// `invalid hexadecimal numeral`, in `\x` or `\u`.
    Hexadecimal,
    /// A second newline in a string gap.
    GapNewline,
    /// A string gap without a newline.
    GapWithoutNewline,
    /// `invalid escape sequence`.
    Escape,
    /// The input ends inside a character literal.
    CharacterEnd,
    /// `missing end of character literal`.
    CharacterUnclosed,
    /// `expected a digit`, after `_` or a radix prefix.
    Digit,
    /// `missing exponent digits in scientific literal`.
    Exponent,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::UnterminatedEscape => "unterminated identifier escape",
            Self::Identifier => "expected an identifier",
            Self::EscapeEnd => "unexpected end of input in an escape",
            Self::Hexadecimal => "invalid hexadecimal numeral",
            Self::GapNewline => "unexpected additional newline in string gap",
            Self::GapWithoutNewline => "expecting newline in string gap",
            Self::Escape => "invalid escape sequence",
            Self::CharacterEnd => "unexpected end of input in a character literal",
            Self::CharacterUnclosed => "missing end of character literal",
            Self::Digit => "expected a digit",
            Self::Exponent => "missing exponent digits in scientific literal",
        })
    }
}

/// The character at `at` as the elaborator reads the text, after it turns
/// each `\r\n` into `\n`, with the bytes it spans.
pub fn lean_char(text: &str, at: usize) -> Option<(char, usize)> {
    let c = text.get(at..)?.chars().next()?;
    if c == '\r' && text.as_bytes().get(at + 1) == Some(&b'\n') {
        Some(('\n', 2))
    } else {
        Some((c, c.len_utf8()))
    }
}

/// How the lexer ends on one token.
pub enum Lexed {
    /// It failed at the token's start, consuming nothing: the header parser
    /// backtracks and reports nothing.
    Nothing,
    /// It read a token ending here; the whitespace after it is read next.
    Token(usize),
    /// It failed after consuming input: the header is refused.
    Failed(LexError),
}

/// `tokenFnAux` at `at`: string, character, number, name and raw string
/// literals, identifiers with `«»` escapes, and symbols by longest match
/// over [`TOKENS`], where a token at least as long as an identifier wins.
pub fn token(text: &str, at: usize) -> Lexed {
    let Some((first, width)) = lean_char(text, at) else {
        return Lexed::Nothing;
    };
    // Lean reads past the end as `'A'`, which starts an identifier.
    let next = lean_char(text, at + width).map_or('A', |(c, _)| c);
    match first {
        '"' => string(text, at + 1),
        '\'' if next != '\'' => character(text, at + 1),
        digit if digit.is_ascii_digit() => number(text, at),
        '`' if id_first(next) || id_begin_escape(next) => {
            identifier(text, at + 1).map_or_else(Lexed::Failed, Lexed::Token)
        }
        'r' if raw_opener(text.as_bytes(), at) => raw_string(text, at),
        _ => {
            let rest = &text[at..];
            let longest = TOKENS
                .iter()
                .filter(|token| rest.starts_with(**token))
                .map(|token| token.len())
                .max();
            if id_first(first) || id_begin_escape(first) {
                match identifier(text, at) {
                    Ok(end) => match longest {
                        Some(length) if length >= end - at => Lexed::Token(at + length),
                        _ => Lexed::Token(end),
                    },
                    Err(error) => Lexed::Failed(error),
                }
            } else {
                longest.map_or(Lexed::Nothing, |length| Lexed::Token(at + length))
            }
        }
    }
}

/// Whether the `r` at `at` opens a raw string: `r`, any `#`s, then `"`.
fn raw_opener(bytes: &[u8], at: usize) -> bool {
    let hashes = bytes[at + 1..].iter().take_while(|&&b| b == b'#').count();
    bytes.get(at + 1 + hashes) == Some(&b'"')
}

/// `identFnAux`: dotted parts, each an identifier or a `«»` escape.
fn identifier(text: &str, mut at: usize) -> Result<usize, LexError> {
    loop {
        match lean_char(text, at) {
            Some((c, width)) if id_begin_escape(c) => {
                let begin = at + width;
                let close = begin
                    + text[begin..]
                        .find(id_end_escape)
                        .ok_or(LexError::UnterminatedEscape)?;
                at = close + text[close..].chars().next().map_or(0, char::len_utf8);
            }
            Some((first, width)) if id_first(first) => {
                at += width;
                at += text[at..]
                    .chars()
                    .take_while(|&c| id_rest(c))
                    .map(char::len_utf8)
                    .sum::<usize>();
            }
            _ => return Err(LexError::Identifier),
        }
        let mut tail = text[at..].chars();
        if tail.next() == Some('.')
            && tail
                .next()
                .is_some_and(|c| id_first(c) || id_begin_escape(c))
        {
            at += 1;
        } else {
            return Ok(at);
        }
    }
}

/// `strLitFnAux` after the opening `"`. Unterminated, it fails at its start.
fn string(text: &str, mut at: usize) -> Lexed {
    loop {
        let Some((c, width)) = lean_char(text, at) else {
            return Lexed::Nothing;
        };
        at += width;
        match c {
            '"' => return Lexed::Token(at),
            '\\' => match escape(text, at, true) {
                Ok(next) => at = next,
                Err(error) => return Lexed::Failed(error),
            },
            _ => {}
        }
    }
}

/// `quotedCharCoreFn` after a `\`: `\\ \" \' \r \n \t`, `\xHH`, `\uHHHH`,
/// and in strings a gap: a newline and whitespace holding exactly one.
fn escape(text: &str, at: usize, in_string: bool) -> Result<usize, LexError> {
    let (c, width) = lean_char(text, at).ok_or(LexError::EscapeEnd)?;
    let hex = |mut at: usize, digits: usize| {
        for _ in 0..digits {
            match lean_char(text, at) {
                Some((digit, 1)) if digit.is_ascii_hexdigit() => at += 1,
                Some(_) => return Err(LexError::Hexadecimal),
                None => return Err(LexError::EscapeEnd),
            }
        }
        Ok(at)
    };
    match c {
        '\\' | '"' | '\'' | 'r' | 'n' | 't' => Ok(at + width),
        'x' => hex(at + width, 2),
        'u' => hex(at + width, 4),
        '\n' if in_string => {
            let (mut at, mut newline) = (at, false);
            loop {
                match lean_char(text, at) {
                    // At the end, the string itself is unterminated.
                    None => return Ok(at),
                    Some(('\n', _)) if newline => return Err(LexError::GapNewline),
                    Some(('\n', width)) => {
                        newline = true;
                        at += width;
                    }
                    Some((c, width)) if whitespace(c) => at += width,
                    Some(_) if newline => return Ok(at),
                    Some(_) => return Err(LexError::GapWithoutNewline),
                }
            }
        }
        _ => Err(LexError::Escape),
    }
}

/// `charLitFnAux` after the opening `'`.
fn character(text: &str, at: usize) -> Lexed {
    let Some((c, width)) = lean_char(text, at) else {
        return Lexed::Failed(LexError::CharacterEnd);
    };
    let mut at = at + width;
    if c == '\\' {
        match escape(text, at, false) {
            Ok(next) => at = next,
            Err(error) => return Lexed::Failed(error),
        }
    }
    match lean_char(text, at) {
        Some(('\'', width)) => Lexed::Token(at + width),
        _ => Lexed::Failed(LexError::CharacterUnclosed),
    }
}

/// `takeDigitsFn`: digits with `_` separators, each `_` needing a digit after.
fn digits(
    text: &str,
    mut at: usize,
    digit: fn(char) -> bool,
    mut need: bool,
) -> Result<usize, LexError> {
    loop {
        match lean_char(text, at) {
            Some(('_', width)) => {
                need = true;
                at += width;
            }
            Some((c, width)) if digit(c) => {
                need = false;
                at += width;
            }
            _ if need => return Err(LexError::Digit),
            _ => return Ok(at),
        }
    }
}

/// `numberFnAux`: binary, octal, hexadecimal, decimal and scientific.
fn number(text: &str, start: usize) -> Lexed {
    let bytes = text.as_bytes();
    let decimal: fn(char) -> bool = |c| c.is_ascii_digit();
    let radix = |digit: fn(char) -> bool| {
        digits(text, start + 2, digit, true).map_or_else(Lexed::Failed, Lexed::Token)
    };
    if bytes[start] == b'0' {
        match bytes.get(start + 1) {
            Some(b'b' | b'B') => return radix(|c| matches!(c, '0' | '1')),
            Some(b'o' | b'O') => return radix(|c| matches!(c, '0'..='7')),
            Some(b'x' | b'X') => return radix(|c| c.is_ascii_hexdigit()),
            _ => {}
        }
    }
    let scan = || -> Result<Lexed, LexError> {
        let mut at = digits(text, start + 1, decimal, false)?;
        match bytes.get(at) {
            Some(b'.') if bytes.get(at + 1) == Some(&b'.') => return Ok(Lexed::Token(at)),
            Some(b'.' | b'e' | b'E') => {}
            _ => return Ok(Lexed::Token(at)),
        }
        let mut bare = false;
        if bytes.get(at) == Some(&b'.') {
            at += 1;
            if bytes.get(at).is_some_and(u8::is_ascii_digit) {
                at = digits(text, at, decimal, false)?;
            } else {
                bare = true;
            }
        }
        match lean_char(text, at) {
            Some(('e' | 'E', _)) => {
                let mut exponent = at + 1;
                if matches!(bytes.get(exponent), Some(b'-' | b'+')) {
                    exponent += 1;
                }
                if bytes.get(exponent).is_some_and(u8::is_ascii_digit) {
                    Ok(Lexed::Token(digits(text, exponent, decimal, false)?))
                } else {
                    Err(LexError::Exponent)
                }
            }
            // An identifier after a bare dot fails at the number's start.
            Some((c, _)) if bare && (id_first(c) || id_begin_escape(c)) => Ok(Lexed::Nothing),
            _ => Ok(Lexed::Token(at)),
        }
    };
    scan().unwrap_or_else(Lexed::Failed)
}

/// `rawStrLitFnAux` at the `r` of `r#…"…"#…`. Unterminated, it fails at
/// its start.
fn raw_string(text: &str, start: usize) -> Lexed {
    let bytes = text.as_bytes();
    let hashes = bytes[start + 1..]
        .iter()
        .take_while(|&&b| b == b'#')
        .count();
    let mut at = start + 1 + hashes + 1;
    loop {
        match bytes.get(at) {
            None => return Lexed::Nothing,
            Some(b'"') => {
                at += 1;
                if hashes == 0 {
                    return Lexed::Token(at);
                }
                let mut closing = 0;
                loop {
                    match bytes.get(at) {
                        None => return Lexed::Nothing,
                        Some(b'#') => {
                            at += 1;
                            closing += 1;
                            if closing == hashes {
                                return Lexed::Token(at);
                            }
                        }
                        Some(b'"') => {
                            at += 1;
                            closing = 0;
                        }
                        Some(_) => {
                            at += 1;
                            break;
                        }
                    }
                }
            }
            Some(_) => at += 1,
        }
    }
}
