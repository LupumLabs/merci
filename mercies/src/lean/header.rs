//! The module header of a Lean source, read the way both of Lean 4.31's
//! readers read it, or refused.
//!
//! Lean has two header readers: Lake's (`Lean.parseImports'`, which decides
//! what Lake builds first) and the elaborator's (`Lean.Parser.Module.header`,
//! which decides what the module imports). They differ on some inputs. This
//! reader is a function-by-function port of both, with this contract:
//!
//! ```text
//! for every input s:  read(s) is not a refusal  implies  lake(s) = elaborator(s) = read(s)
//! ```
//!
//! It refuses what the elaborator refuses, what the two read differently,
//! and what it does not model. `merci/mercies/tests/oracle.rs` checks the
//! contract against the pinned toolchain on every file of the tree, a named
//! corpus, and generated headers.
//!
//! The grammar both accept:
//!
//! ```text
//! header := ("module")? ("prelude")? import*
//! import := ("public")? ("meta")? "import" ("all")? name
//! ```
//!
//! Plain comments (`--`, nested `/- -/`) are whitespace; a doc comment
//! (`/--`, `/-!`) is a token and ends the header, as any other token does.
//! The implicit `import Init` of a file without `prelude` is not reported.

mod lex;

use std::{collections::HashSet, fmt};

pub use lex::LexError;
use lex::{KEYWORDS, Lexed};

use super::{
    name::{self, ModuleName, NameError, id_begin_escape, id_first, id_rest, whitespace},
    quote::{SPELLING, quote},
};

/// Why a header was refused. Spellings copied from the source are quoted:
/// escaped onto one line and cut to [`SPELLING`] bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderError {
    /// A tab between header tokens, which the elaborator refuses.
    Tab,
    /// A carriage return outside a `\r\n` line break, which the elaborator
    /// refuses.
    CarriageReturn,
    /// A block comment that never closes.
    UnterminatedComment,
    /// Lake and the elaborator close a block comment at different places:
    /// Lake's reader steps over the character after each `-`.
    CommentSplit,
    /// `public`, `meta` or `all` without `module`.
    ModifierWithoutModule,
    /// `all` with `public import`.
    PublicAll,
    /// A module named by one of the elaborator's keywords, such as
    /// `import module`.
    Keyword(&'static str),
    /// A keyword run into identifier characters, such as `importFoo`: Lake
    /// reads the keyword, the elaborator a longer identifier.
    KeywordPrefix {
        /// The keyword.
        keyword: &'static str,
        /// The spelling up to the next whitespace, quoted.
        spelling: String,
    },
    /// A `$` where a header token may stand: an antiquotation or a splice
    /// to the elaborator, nothing to Lake.
    Antiquotation(String),
    /// A `%` directly after a header keyword: a token antiquotation to the
    /// elaborator, nothing to Lake.
    TokenAntiquotation(&'static str),
    /// A quoted `«name»` in an import, which this reader does not model.
    Escaped(String),
    /// `import` followed by no module name: the character found, quoted, or
    /// `None` at the end of the file.
    MissingName(Option<String>),
    /// A module name run into anything but whitespace, a comment, or the
    /// end of the file, a trailing `.` included.
    RunOn(String),
    /// A lexical error in the first command after a header with neither
    /// `prelude` nor an import, which the elaborator reads without
    /// backtracking.
    FirstCommand(LexError),
    /// An imported name that is no [`ModuleName`] (one too long).
    Name(NameError),
}

impl fmt::Display for HeaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Tab => f.write_str("a tab in the header; Lean refuses tabs"),
            Self::CarriageReturn => f.write_str("a carriage return outside a line break"),
            Self::UnterminatedComment => f.write_str("unterminated comment"),
            Self::CommentSplit => {
                f.write_str("Lake and Lean close this comment at different places")
            }
            Self::ModifierWithoutModule => f.write_str("`public`, `meta` and `all` need `module`"),
            Self::PublicAll => f.write_str("`all` with `public import`"),
            Self::Keyword(word) => write!(
                f,
                "import {word}: Lean's elaborator reads `{word}` as a keyword, not a module name"
            ),
            Self::KeywordPrefix { keyword, spelling } => write!(
                f,
                "`{spelling}` begins with the keyword `{keyword}`, which Lake and Lean read \
                 differently"
            ),
            Self::Antiquotation(spelling) => write!(
                f,
                "`{spelling}`: Lean's elaborator reads a `$` here as an antiquotation or splice \
                 of the header"
            ),
            Self::TokenAntiquotation(word) => write!(
                f,
                "`{word}%`: Lean's elaborator reads a token antiquotation after a header keyword"
            ),
            Self::Escaped(spelling) => write!(
                f,
                "unsupported import syntax: import {spelling}…: a quoted «name»"
            ),
            Self::MissingName(None) => {
                f.write_str("expected a module name after `import`, found the end of the file")
            }
            Self::MissingName(Some(found)) => {
                write!(f, "expected a module name after `import`, found `{found}`")
            }
            Self::RunOn(name) => write!(
                f,
                "unsupported import syntax: import {name} is followed by other text"
            ),
            Self::FirstCommand(error) => write!(f, "the first command after the header: {error}"),
            Self::Name(error) => write!(f, "unsupported import: {error}"),
        }
    }
}

impl std::error::Error for HeaderError {}

/// A parsed header: the modules it imports, each once, in the order of
/// their first import.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Header {
    imports: Vec<ModuleName>,
}

impl Header {
    /// Reads the header at the start of `source`. Repeated imports collapse
    /// as they arrive, so memory follows the distinct names, whatever the
    /// file repeats; a refused header yields no header at all.
    ///
    /// # Errors
    ///
    /// What [`imports`] refuses.
    pub fn parse(source: &str) -> Result<Self, HeaderError> {
        let mut seen = HashSet::new();
        let mut distinct = Vec::new();
        scan(source, |name| {
            if seen.insert(name) {
                distinct.push(name);
            }
        })?;
        // The scan accepted each name as a module name already.
        let imports = distinct
            .into_iter()
            .map(ModuleName::new)
            .collect::<Result<_, _>>()
            .map_err(HeaderError::Name)?;
        Ok(Self { imports })
    }

    /// The imported modules, each once, in the order of their first import.
    #[must_use]
    pub fn imports(&self) -> &[ModuleName] {
        &self.imports
    }
}

/// The imports of the header at the start of `source`, as Lake and the
/// elaborator both read it.
///
/// Every imported name as spelled, borrowed from `source`, in order,
/// repeats included, returned only once the whole header is accepted: a
/// refused header yields none, not even the imports before the refusal.
///
/// # Errors
///
/// Refuses, so a header Lean refuses never yields imports and no import
/// escapes unnoticed:
///
/// - what the elaborator refuses: a tab or a lone carriage return between
///   header tokens, an unterminated comment, `public`, `meta` or `all`
///   without `module`, `all` with `public`, a module named by one of its
///   keywords, such as `import module`, an error in the whitespace after a
///   doc comment opener that directly follows a module name, and, in a
///   header without `prelude` or imports, a lexical error in the first
///   command after it or in the whitespace after that command's first token;
/// - what Lake and the elaborator read differently: a keyword run into
///   identifier characters, such as `importFoo`, a block comment the two
///   close at different places, a `$` wherever a header token may stand
///   (before `module`, before `prelude`, before or inside an import, and
///   right after the last one), which the elaborator reads as an
///   antiquotation (`$x`, `$_`, `$(…)`, `$$x`, `$x:import`) or a splice
///   (`$[…]*`, `$[…]?`, `$x*`, `$x?`), and a `%` directly after a header
///   keyword, a token antiquotation (`import%$x`);
/// - what this reader does not model: a quoted `«name»` in an import, and a
///   name run into anything but whitespace, a comment, or the end of the
///   file, a trailing `.` included;
/// - an imported name that is no [`ModuleName`]: one too long.
pub fn imports(source: &str) -> Result<Vec<&str>, HeaderError> {
    let mut names = Vec::new();
    scan(source, |name| names.push(name))?;
    Ok(names)
}

/// Reads the header of `source`, calling `each` with every imported name as
/// it is read. On a refusal `each` has seen the imports before it, so only
/// [`imports`] and [`Header::parse`] call this, and each publishes nothing
/// unless it returns `Ok`.
fn scan<'a>(source: &'a str, mut each: impl FnMut(&'a str)) -> Result<(), HeaderError> {
    let mut header = Cursor {
        text: source,
        at: 0,
    };
    header.whitespace()?;
    let module = header.keyword("module")?;
    let first = header.at;
    let prelude = header.keyword("prelude")?;
    let mut any = false;
    loop {
        let public = header.keyword("public")?;
        let meta = header.keyword("meta")?;
        // Without `import`, the modifiers belong to the first command.
        if !header.keyword("import")? {
            if !prelude && !any {
                header.first_token(first)?;
            }
            return Ok(());
        }
        let all = header.keyword("all")?;
        if !module && (public || meta || all) {
            return Err(HeaderError::ModifierWithoutModule);
        }
        if public && all {
            return Err(HeaderError::PublicAll);
        }
        let name = header.module_name()?;
        any = true;
        each(name);
    }
}

/// Where the block comment whose `/-` sits at `open` ends, as one of Lean
/// 4.31's two readers finds it, or `None` if it is unterminated.
///
/// A literal port of `whitespace` and `finishCommentBlock` in
/// `Lean/Elab/ParseImportsFast.lean` (`lake`) and `Lean/Parser/Basic.lean`.
/// Both readers step over the character after `/-` before scanning, so
/// `/-/-` opens one comment, not two. On a `-` not followed by `/`, Lake's
/// reader steps over the next character too; the elaborator reads it again.
/// A byte of a non-ASCII character is never `-` or `/`, so stepping one byte
/// where Lean steps one character changes nothing.
fn comment_end(bytes: &[u8], open: usize, lake: bool) -> Option<usize> {
    let (mut at, mut depth) = (open + 3, 1_usize);
    loop {
        let current = *bytes.get(at)?;
        at += 1;
        match current {
            b'-' => {
                let next = *bytes.get(at)?;
                if next == b'/' {
                    at += 1;
                    depth -= 1;
                    if depth == 0 {
                        return Some(at);
                    }
                } else if lake {
                    at += 1;
                }
            }
            b'/' if *bytes.get(at)? == b'-' => {
                at += 1;
                depth += 1;
            }
            _ => {}
        }
    }
}

/// The spelling at the start of `rest` up to its first whitespace, quoted to
/// [`SPELLING`] bytes: only the bytes that preview can show are looked at.
fn preview(rest: &str) -> String {
    // A character is at most four bytes: past them, `quote` cuts and marks.
    let mut window = rest.len().min(SPELLING + 4);
    while !rest.is_char_boundary(window) {
        window -= 1;
    }
    let end = rest[..window].find(char::is_whitespace).unwrap_or(window);
    quote(&rest[..end], SPELLING)
}

/// Which readers scan a stretch of whitespace.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Readers {
    /// Inside the header, where both read: their comment scans must agree.
    Both,
    /// Past the header's last token, where only the elaborator reads.
    Elaborator,
}

/// A cursor over a Lean header.
struct Cursor<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Cursor<'a> {
    /// Skips whitespace and comments up to the next token, as both readers
    /// do. A doc comment (`/--`, `/-!`) is a token, so it ends the header.
    fn whitespace(&mut self) -> Result<(), HeaderError> {
        self.skip(Readers::Both)
    }

    fn skip(&mut self, readers: Readers) -> Result<(), HeaderError> {
        let bytes = self.text.as_bytes();
        loop {
            match bytes.get(self.at) {
                Some(b'\r') if bytes.get(self.at + 1) == Some(&b'\n') => self.at += 2,
                Some(b'\r') => return Err(HeaderError::CarriageReturn),
                Some(b'\t') => return Err(HeaderError::Tab),
                Some(&byte) if whitespace(char::from(byte)) => self.at += 1,
                Some(b'-') if bytes.get(self.at + 1) == Some(&b'-') => {
                    self.at = bytes[self.at..]
                        .iter()
                        .position(|&byte| byte == b'\n')
                        .map_or(bytes.len(), |offset| self.at + offset);
                }
                Some(b'/')
                    if bytes.get(self.at + 1) == Some(&b'-')
                        && !matches!(bytes.get(self.at + 2), Some(b'-' | b'!')) =>
                {
                    let lean = comment_end(bytes, self.at, false);
                    let lake = match readers {
                        Readers::Both => comment_end(bytes, self.at, true),
                        Readers::Elaborator => lean,
                    };
                    self.at = match (lake, lean) {
                        (Some(lake), Some(lean)) if lake == lean => lean,
                        (None, None) => return Err(HeaderError::UnterminatedComment),
                        _ => return Err(HeaderError::CommentSplit),
                    };
                }
                _ => return Ok(()),
            }
        }
    }

    /// Consumes `word` and the whitespace after it if the next token is
    /// that keyword. Lake matches a keyword as a prefix and the elaborator
    /// reads a longer identifier, so a keyword run into identifier
    /// characters is refused rather than read either way.
    fn keyword(&mut self, word: &'static str) -> Result<bool, HeaderError> {
        self.no_antiquotation()?;
        let rest = &self.text[self.at..];
        let Some(after) = rest.strip_prefix(word) else {
            return Ok(false);
        };
        let mut chars = after.chars();
        let longer = match chars.next() {
            Some('.') => chars
                .next()
                .is_some_and(|c| id_first(c) || id_begin_escape(c)),
            Some(c) => id_rest(c),
            None => false,
        };
        if longer {
            return Err(HeaderError::KeywordPrefix {
                keyword: word,
                spelling: preview(rest),
            });
        }
        // Every header keyword is a `symbol`, which the elaborator lets a
        // token antiquotation `%$x` follow directly; Lake does not.
        if after.starts_with('%') {
            return Err(HeaderError::TokenAntiquotation(word));
        }
        self.at += word.len();
        self.whitespace()?;
        Ok(true)
    }

    /// Refuses a `$` where a header token may stand. The elaborator reads
    /// it as an antiquotation (`$x`, `$_`, `$(…)`, `$$x`, `$x:import`) or a
    /// splice (`$[…]*`, `$[…]?`, `$x*`, `$x?`) of the header, of `module`,
    /// `prelude`, an import, a modifier, or a name; Lake reads none of them.
    fn no_antiquotation(&self) -> Result<(), HeaderError> {
        let rest = &self.text[self.at..];
        if rest.starts_with('$') {
            return Err(HeaderError::Antiquotation(preview(rest)));
        }
        Ok(())
    }

    /// A dotted module name, borrowed from the text, and the whitespace
    /// after it.
    fn module_name(&mut self) -> Result<&'a str, HeaderError> {
        self.no_antiquotation()?;
        let text = self.text;
        let rest = &text[self.at..];
        let mut end = 0;
        loop {
            match rest[end..].chars().next() {
                Some(first) if id_first(first) => {
                    end += first.len_utf8();
                    end += rest[end..]
                        .chars()
                        .take_while(|&c| id_rest(c))
                        .map(char::len_utf8)
                        .sum::<usize>();
                }
                Some(c) if id_begin_escape(c) => {
                    return Err(HeaderError::Escaped(quote(&rest[..end], SPELLING)));
                }
                other => {
                    return Err(HeaderError::MissingName(
                        other.map(|c| quote(c.encode_utf8(&mut [0; 4]), SPELLING)),
                    ));
                }
            }
            let mut tail = rest[end..].chars();
            if tail.next() == Some('.')
                && tail
                    .next()
                    .is_some_and(|c| id_first(c) || id_begin_escape(c))
            {
                end += 1;
            } else {
                break;
            }
        }
        let name = &rest[..end];
        let bytes = rest.as_bytes();
        let separated = match rest[end..].chars().next() {
            None => true,
            Some(c) if whitespace(c) => true,
            Some('-' | '/') => bytes.get(end + 1) == Some(&b'-'),
            Some(_) => false,
        };
        if !separated {
            return Err(HeaderError::RunOn(quote(name, SPELLING)));
        }
        if let Ok(index) = KEYWORDS.binary_search(&name) {
            return Err(HeaderError::Keyword(KEYWORDS[index]));
        }
        self.at += end;
        // A doc comment opener right after the name: the elaborator reads it,
        // and the whitespace after it, looking for a trailing `.`, without
        // backtracking.
        if rest[end..].starts_with("/--") || rest[end..].starts_with("/-!") {
            let mut probe = Cursor {
                text,
                at: self.at + 3,
            };
            probe.skip(Readers::Elaborator)?;
        }
        self.whitespace()?;
        name::check(name).map_err(HeaderError::Name)?;
        Ok(name)
    }

    /// Lexes the token at `at` and the whitespace after it, as the
    /// elaborator's header parser does when neither `prelude` nor an import
    /// came first: it reads that token outside any backtracking, so an error
    /// there refuses the whole header. (After `prelude` or an import, the
    /// next token is read inside `atomic` and its errors are discarded.)
    fn first_token(&mut self, at: usize) -> Result<(), HeaderError> {
        match lex::token(self.text, at) {
            Lexed::Nothing => Ok(()),
            Lexed::Token(end) => {
                self.at = end;
                self.skip(Readers::Elaborator)
            }
            Lexed::Failed(error) => Err(HeaderError::FirstCommand(error)),
        }
    }
}

#[cfg(test)]
mod tests;
