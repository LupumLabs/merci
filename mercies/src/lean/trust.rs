//! Fail-closed static Lean 4.31 lexical proof-trust scanner.
//!
//! Scans Lean source text in a single pass with bounded auxiliary memory,
//! using Lean 4.31's own character classes from [`super::name`], to report
//! trust-sensitive constructs without running Lean:
//!
//! - incomplete proofs (`sorry`, `admit`, `sorryAx`),
//! - unverified assumptions (`axiom`),
//! - opaque declarations (`opaque`),
//! - unsafe declarations (`unsafe`),
//! - compiler-trusted evaluation (`native_decide`, `decide +native`,
//!   `decide (native := ...)`, `decide (config := ...)`, `Lean.ofReduceBool`,
//!   `Lean.ofReduceNat`, `Lean.trustCompiler`),
//! - runtime/compiler override attributes (`@[implemented_by]`, `@[extern]`,
//!   `@[csimp]`, and `attribute [...]` forms),
//! - kernel bypasses (any `set_option debug.skipKernelTC`), and
//! - metaprogramming / elaboration-time execution (`macro`, `macro_rules`,
//!   `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, `initialize`,
//!   `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`,
//!   `#eval`, `#eval!`).
//!
//! Comments (`--`, nested `/- ... -/` matching Lean 4.31's outer opener rule),
//! plain strings (`"..."`), raw strings (`r#"..."#`), character literals
//! (`'a'`), and name literals (`` `foo ``) never produce findings. Built-in
//! Lean 4.31 interpolated string forms (`s!`, `f!`, `println!`, `dbg_trace`,
//! `Macro.trace[...]`, `*Named{Error,Warning}*`, and `Lean.*` forms such as
//! `m!`, `throwError*`, `trace[...]`, `trace_goal[...]`, `report*Issue!`) are
//! scanned inside `{ ... }` expressions while respecting `\{` escapes; ordinary
//! functions ending in `!` are never treated as interpolation triggers, and
//! every trigger fails closed with [`ScanError::AmbiguousInterpolation`]
//! whenever its plain and interpolated closing quotes disagree (preventing
//! custom `notation` or `prelude` shadowing from hiding declarations).

use std::{fmt, str::FromStr};

use super::{
    name::{id_begin_escape, id_end_escape, id_first, id_rest, whitespace},
    quote::{SPELLING, quote},
};

/// Maximum nesting depth for interpolated strings, attribute brackets,
/// `decide` configuration contexts, or interpolation triggers.
pub const MAX_NESTING: usize = 64;

/// Category of a trust-sensitive Lean 4.31 construct.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrustKind {
    /// Incomplete proof (`sorry`, `admit`, or `sorryAx`).
    Sorry,
    /// Unverified `axiom` declaration.
    Axiom,
    /// Opaque declaration (`opaque`).
    Opaque,
    /// Unsafe declaration or cast (`unsafe`).
    Unsafe,
    /// Compiler-trusted evaluation (`native_decide`, native-configured
    /// `decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`).
    NativeDecide,
    /// Runtime or compiler override attribute (`implemented_by`, `extern`,
    /// `csimp`).
    RuntimeOverride,
    /// Any `set_option debug.skipKernelTC` directive (forbids mentioning the
    /// bypass option regardless of value, since `false` is the default).
    SkipKernel,
    /// Metaprogramming or elaboration-time execution (`macro`, `macro_rules`,
    /// `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, `initialize`,
    /// `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`,
    /// `#eval`, `#eval!`).
    Metaprogram,
}

impl TrustKind {
    /// All trust categories in canonical order.
    pub const ALL: [Self; 8] = [
        Self::Sorry,
        Self::Axiom,
        Self::Opaque,
        Self::Unsafe,
        Self::NativeDecide,
        Self::RuntimeOverride,
        Self::SkipKernel,
        Self::Metaprogram,
    ];

    /// Single-bit mask identifying this category for O(1) membership checks.
    #[must_use]
    pub const fn bit(self) -> u8 {
        match self {
            Self::Sorry => 1 << 0,
            Self::Axiom => 1 << 1,
            Self::Opaque => 1 << 2,
            Self::Unsafe => 1 << 3,
            Self::NativeDecide => 1 << 4,
            Self::RuntimeOverride => 1 << 5,
            Self::SkipKernel => 1 << 6,
            Self::Metaprogram => 1 << 7,
        }
    }

    /// Stable TOML/JSON/diagnostic identifier for this category.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sorry => "sorry",
            Self::Axiom => "axiom",
            Self::Opaque => "opaque",
            Self::Unsafe => "unsafe",
            Self::NativeDecide => "native_decide",
            Self::RuntimeOverride => "runtime_override",
            Self::SkipKernel => "skip_kernel",
            Self::Metaprogram => "metaprogram",
        }
    }
}

impl fmt::Display for TrustKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Error returned when parsing an unknown [`TrustKind`] name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnknownTrustKind {
    /// Bounded, escaped copy of the rejected input.
    pub raw: String,
}

impl fmt::Display for UnknownTrustKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "unknown trust kind `{}`", self.raw)
    }
}

impl std::error::Error for UnknownTrustKind {}

impl FromStr for TrustKind {
    type Err = UnknownTrustKind;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "sorry" => Ok(Self::Sorry),
            "axiom" => Ok(Self::Axiom),
            "opaque" => Ok(Self::Opaque),
            "unsafe" => Ok(Self::Unsafe),
            "native_decide" => Ok(Self::NativeDecide),
            "runtime_override" => Ok(Self::RuntimeOverride),
            "skip_kernel" => Ok(Self::SkipKernel),
            "metaprogram" => Ok(Self::Metaprogram),
            other => Err(UnknownTrustKind {
                raw: quote(other, SPELLING),
            }),
        }
    }
}

/// One trust-sensitive construct found in a Lean module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustFinding {
    /// Category of the finding.
    pub kind: TrustKind,
    /// Quoted, length-bounded token spelling from source.
    pub spelling: String,
    /// 1-based line number where the construct starts.
    pub line: usize,
    /// 1-based Unicode scalar column where the construct starts.
    pub column: usize,
}

impl fmt::Display for TrustFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}: {} `{}`",
            self.line, self.column, self.kind, self.spelling
        )
    }
}

/// Bounded scan outcome returned by [`scan_bounded`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScanReport {
    /// Up to the caller's cap of findings in source order.
    pub findings: Vec<TrustFinding>,
    /// Exact total number of findings observed across the entire file.
    pub total_findings: usize,
}

/// Static compile-time effect classification for build caching.
///
/// Determines whether a Lean module's `.olean` output depends only on its
/// source text, compiler, and explicit imports, or whether compile-time
/// constructs may read ambient files or execute elaboration hooks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum CachePurity {
    /// No compile-time file reads, metaprogramming, or elaborator/init
    /// attributes were detected.
    #[default]
    Pure,
    /// References `include_str` or `include_bin`, making this module's output
    /// depend on ambient files. Downstream importers still depend only on this
    /// module's freshly compiled `.olean`.
    LocalEffect,
    /// Uses metaprogramming (`#eval`, `macro`, `elab`, `syntax`, `initialize`,
    /// `run_cmd`, etc.) or elaborator/init attributes (`@[init]`,
    /// `@[term_elab]`, `@[command_elab]`, `@[tactic]`, etc.), tainting both
    /// this module and any transitive importer.
    TransitiveEffect,
}

/// Why a Lean source file could not be lexically scanned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScanError {
    /// A `/- ... -/` block comment was never closed.
    UnterminatedComment,
    /// A string or interpolated string literal was never closed.
    UnterminatedString,
    /// A `r#"..."#` raw string literal was never closed.
    UnterminatedRawString,
    /// A `«...»` escaped identifier was never closed.
    UnterminatedEscape,
    /// A string or character literal contained an invalid escape sequence.
    InvalidEscape,
    /// A character literal was malformed or unclosed.
    InvalidCharLiteral,
    /// A numeric literal had a malformed radix or exponent.
    InvalidNumber,
    /// An interpolation trigger that is not guaranteed active has different
    /// closing quotes as a plain string vs an interpolated string.
    AmbiguousInterpolation,
    /// Lexical nesting exceeded [`MAX_NESTING`].
    NestingTooDeep,
}

impl fmt::Display for ScanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::UnterminatedComment => "unterminated block comment",
            Self::UnterminatedString => "unterminated string literal",
            Self::UnterminatedRawString => "unterminated raw string literal",
            Self::UnterminatedEscape => "unterminated identifier escape",
            Self::InvalidEscape => "invalid escape sequence",
            Self::InvalidCharLiteral => "invalid or unterminated character literal",
            Self::InvalidNumber => "invalid numeric literal",
            Self::AmbiguousInterpolation => {
                "ambiguous string interpolation boundary under trigger not guaranteed active"
            }
            Self::NestingTooDeep => "lexical nesting exceeds depth bound",
        })
    }
}

impl std::error::Error for ScanError {}

/// Scans `source` for all trust-sensitive Lean 4.31 constructs.
///
/// # Errors
///
/// Returns [`ScanError`] when `source` contains unclosed comments, strings,
/// identifier escapes, malformed literals, ambiguous interpolations, or
/// excessive lexical nesting.
pub fn scan(source: &str) -> Result<Vec<TrustFinding>, ScanError> {
    Ok(scan_bounded(source, usize::MAX)?.findings)
}

/// Scans `source`, counting every finding in [`ScanReport::total_findings`]
/// while retaining at most `max_findings` entries in [`ScanReport::findings`].
///
/// # Errors
///
/// Returns [`ScanError`] when `source` fails closed on a lexical error.
pub fn scan_bounded(source: &str, max_findings: usize) -> Result<ScanReport, ScanError> {
    scan_filtered_bounded(source, max_findings, |_| true)
}

/// Scans `source` for findings matching `keep`, capping retained entries.
///
/// Counts every matching finding in [`ScanReport::total_findings`] while
/// retaining at most `max_findings` entries in [`ScanReport::findings`].
/// Filtering before capping prevents non-forbidden or allowlisted constructs
/// from exhausting the retention budget and hiding forbidden findings later in
/// the same file.
///
/// # Errors
///
/// Returns [`ScanError`] when `source` fails closed on a lexical error.
pub fn scan_filtered_bounded<F>(
    source: &str,
    max_findings: usize,
    mut keep: F,
) -> Result<ScanReport, ScanError>
where
    F: FnMut(TrustKind) -> bool,
{
    let mut keep_mask = 0_u8;
    for kind in TrustKind::ALL {
        if keep(kind) {
            keep_mask |= kind.bit();
        }
    }
    let mut scanner = Scanner::new(source, max_findings, keep_mask);
    scanner.run(None)?;
    Ok(scanner.report)
}

/// Classifies `source` for incremental build-cache eligibility using the same
/// Lean 4.31 lexical scanner as [`scan`].
///
/// # Errors
///
/// Returns [`ScanError`] when `source` fails closed on a lexical error.
pub fn classify_cache_purity(source: &str) -> Result<CachePurity, ScanError> {
    let mut scanner = Scanner::new(source, 0, 0);
    scanner.run(None)?;
    Ok(scanner.cache_purity)
}

/// Tracks byte offset and 1-based `(line, column)` with `\r\n` folded to `\n`.
#[derive(Clone, Copy)]
struct Cursor<'a> {
    src: &'a str,
    at: usize,
    line: usize,
    column: usize,
}

impl<'a> Cursor<'a> {
    const fn new(src: &'a str) -> Self {
        Self {
            src,
            at: 0,
            line: 1,
            column: 1,
        }
    }

    fn peek(&self) -> Option<(char, usize)> {
        lean_char(self.src, self.at)
    }

    fn peek_after(&self, width: usize) -> Option<(char, usize)> {
        lean_char(self.src, self.at + width)
    }

    fn bump(&mut self) -> Option<char> {
        let (c, width) = self.peek()?;
        self.at += width;
        if c == '\n' {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        Some(c)
    }

    fn starts_with(&self, prefix: &str) -> bool {
        self.src[self.at..].starts_with(prefix)
    }
}

fn lean_char(text: &str, at: usize) -> Option<(char, usize)> {
    let c = text.get(at..)?.chars().next()?;
    if c == '\r' && text.as_bytes().get(at + 1) == Some(&b'\n') {
        Some(('\n', 2))
    } else {
        Some((c, c.len_utf8()))
    }
}

fn raw_opener(bytes: &[u8], at: usize) -> bool {
    let hashes = bytes[at + 1..].iter().take_while(|&&b| b == b'#').count();
    bytes.get(at + 1 + hashes) == Some(&b'"')
}

struct AttrFrame {
    inner_depth: usize,
    expect_attr_name: bool,
}

struct InterpFrame {
    brace_depth: usize,
    /// Enclosing `paren_depth` restored when `{ ... }` closes.
    saved_paren_depth: usize,
    /// Enclosing `group_depth` restored when `{ ... }` closes.
    saved_group_depth: usize,
    /// Enclosing `decide_stack` length preserved across `{ ... }`.
    decide_floor: usize,
    /// Enclosing `interp_expect_stack` length preserved across `{ ... }`.
    interp_expect_floor: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InterpExpect {
    /// Inside contiguous `trace[...]` / `Macro.trace[...]` / `trace_goal[...]`,
    /// opened when `group_depth` reached `open_group_depth`.
    Bracket { open_group_depth: usize },
    /// Expecting `remaining` (`>= 1`) leading `term:max` / `ident` arguments
    /// before the message (`throwErrorAt`, `*Named{Error,Warning}*`).
    WantAtom { remaining: u8, after_dot: bool },
    /// Inside a balanced `(...)`/`[...]`/`{...}`/`⟨...⟩` group that forms or
    /// postfixes a leading argument, anchored at global `open_group_depth`.
    InGroup {
        remaining_after: u8,
        open_group_depth: usize,
    },
    /// Completed a leading argument ending at `atom_end`. Contiguous `[...]`,
    /// `.ident`/`.num`, or `!`/`?` extend this same argument; otherwise a
    /// non-string message token expires the expectation cleanly.
    PostAtom {
        remaining_after: u8,
        atom_end: usize,
        after_dot: bool,
    },
    /// Entered when a multi-argument trigger sees punctuation that could belong
    /// either to custom `term:max` notation (`throwErrorAt |def| "{sorry}"`,
    /// `throwErrorAt |;| "{sorry}"`) or to an ordinary binder/reference
    /// (`(throwErrorAt : Nat)`, `throwErrorAt = 1`). Persists across keywords
    /// and `;` (which can appear inside custom notation) and expires only when
    /// an enclosing group closes (`group_depth < open_group_depth`).
    Uncertain { open_group_depth: usize },
    /// Next `"` is an interpolated string (`s!`, `f!`, `println!`, `dbg_trace`,
    /// `m!`, `throwError`, `report*Issue!`, or right after `*trace[...]`).
    Direct,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DecideState {
    /// Directly after `decide` or a completed `optConfig` item.
    Ready,
    /// Saw `+` in `decide` `optConfig`.
    AfterPlus,
    /// Saw `-` in `decide` `optConfig`.
    AfterMinus,
    /// Saw `(` in `decide` `optConfig` at global `paren_depth == open_depth`.
    ParenStart { open_depth: usize },
    /// Saw option identifier inside `decide (name ...`; waiting for `:=`.
    ParenAfterName {
        open_depth: usize,
        is_native: bool,
        is_config: bool,
        line: usize,
        column: usize,
    },
    /// Skipping a `decide (opt := ...)` group opened at `open_depth`;
    /// completes only when global `paren_depth` drops below `open_depth`.
    ParenSkip { open_depth: usize },
}

/// Mutually exclusive one-token lookahead expectation after a keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NextExpect {
    None,
    /// Expect an option name after `set_option`.
    OptionName,
    /// Expect `[` after `attribute`.
    AttrBracket,
    /// Immediately after `def`/`theorem`/`abbrev`/`opaque`/`axiom`/`let` so a
    /// trigger name followed by `:=` or spaced `:` (such as
    /// `def throwErrorAt : String := "{sorry}"`) is recognized as a declaration
    /// name rather than a macro call.
    DeclHead,
}

struct Scanner<'a> {
    cur: Cursor<'a>,
    max_findings: usize,
    keep_mask: u8,
    report: ScanReport,
    next_expect: NextExpect,
    /// Global `(`..`)` depth within the current interpolation expression,
    /// maintained independently of `decide_stack` so discarded inner `decide`
    /// probes never corrupt enclosing option groups.
    paren_depth: usize,
    /// Global `(`/`[`/`{`/`⟨` nesting depth within the current interpolation
    /// expression, anchoring `InterpExpect::Bracket` and `UntilString`.
    group_depth: usize,
    attr_stack: Vec<AttrFrame>,
    interp_stack: Vec<InterpFrame>,
    interp_expect_stack: Vec<InterpExpect>,
    decide_stack: Vec<DecideState>,
    /// Inherited nesting depth for sub-scanners so `MAX_NESTING` holds globally.
    interp_depth_offset: usize,
    cache_purity: CachePurity,
}

impl<'a> Scanner<'a> {
    const fn new(source: &'a str, max_findings: usize, keep_mask: u8) -> Self {
        Self {
            cur: Cursor::new(source),
            max_findings,
            keep_mask,
            report: ScanReport {
                findings: Vec::new(),
                total_findings: 0,
            },
            next_expect: NextExpect::None,
            paren_depth: 0,
            group_depth: 0,
            attr_stack: Vec::new(),
            interp_stack: Vec::new(),
            interp_expect_stack: Vec::new(),
            decide_stack: Vec::new(),
            interp_depth_offset: 0,
            cache_purity: CachePurity::Pure,
        }
    }

    fn decide_floor(&self) -> usize {
        self.interp_stack.last().map_or(0, |f| f.decide_floor)
    }

    fn interp_expect_floor(&self) -> usize {
        self.interp_stack
            .last()
            .map_or(0, |f| f.interp_expect_floor)
    }

    fn note_cache_purity(&mut self, purity: CachePurity) {
        if purity > self.cache_purity {
            self.cache_purity = purity;
        }
    }

    fn record(&mut self, kind: TrustKind, raw: &str, line: usize, column: usize) {
        if kind == TrustKind::Metaprogram {
            self.note_cache_purity(CachePurity::TransitiveEffect);
        }
        if self.keep_mask & kind.bit() == 0 {
            return;
        }
        self.report.total_findings = self.report.total_findings.saturating_add(1);
        if self.report.findings.len() < self.max_findings {
            self.report.findings.push(TrustFinding {
                kind,
                spelling: quote(raw, SPELLING),
                line,
                column,
            });
        }
    }

    /// Scans tokens until EOF (when `stop_on_interp_close` is `None`) or until
    /// an active interpolated string closes back to `Some(target_depth)`.
    fn run(&mut self, stop_on_interp_close: Option<usize>) -> Result<(), ScanError> {
        while let Some((ch, width)) = self.cur.peek() {
            if whitespace(ch) {
                let _ = self.cur.bump();
                continue;
            }
            if self.cur.starts_with("--") {
                self.skip_line_comment();
                continue;
            }
            if self.cur.starts_with("/-") {
                self.skip_block_comment()?;
                continue;
            }
            if self.scan_token(ch, width, stop_on_interp_close)? {
                return Ok(());
            }
        }
        let target = stop_on_interp_close.unwrap_or(0);
        if self.interp_stack.len() > target {
            return Err(ScanError::UnterminatedString);
        }
        Ok(())
    }

    fn skip_line_comment(&mut self) {
        while let Some(c) = self.cur.bump() {
            if c == '\n' {
                break;
            }
        }
    }

    fn skip_block_comment(&mut self) -> Result<(), ScanError> {
        // Lean 4.31's comment opener consumes `/-` plus the following character
        // (covering `/--` and `/-!` doc comments as well as `/-/-`) before
        // entering `finishCommentBlock`, so outer `/-/-` opens depth 1.
        let _ = self.cur.bump();
        let _ = self.cur.bump();
        if self.cur.bump().is_none() {
            return Err(ScanError::UnterminatedComment);
        }
        let mut depth = 1_usize;
        while depth > 0 {
            if self.cur.starts_with("/-") {
                let _ = self.cur.bump();
                let _ = self.cur.bump();
                depth = depth.checked_add(1).ok_or(ScanError::NestingTooDeep)?;
            } else if self.cur.starts_with("-/") {
                let _ = self.cur.bump();
                let _ = self.cur.bump();
                depth -= 1;
            } else if self.cur.bump().is_none() {
                return Err(ScanError::UnterminatedComment);
            }
        }
        Ok(())
    }

    fn scan_token(
        &mut self,
        ch: char,
        width: usize,
        stop_on_interp_close: Option<usize>,
    ) -> Result<bool, ScanError> {
        let next = self.cur.peek_after(width).map(|(c, _)| c);
        match ch {
            '"' => {
                let start = self.cur.at;
                self.next_expect = NextExpect::None;
                self.advance_decide_other();
                self.consume_non_name_attr_token();
                if let Some(was_direct) = self.take_string_interp_expect() {
                    self.scan_ambiguous_interpolated_string()?;
                    if was_direct {
                        self.advance_interp_atom(start, self.cur.at, false);
                    }
                } else {
                    self.scan_string()?;
                    self.advance_interp_atom(start, self.cur.at, false);
                }
                Ok(false)
            }
            'r' if raw_opener(self.cur.src.as_bytes(), self.cur.at) => {
                let start = self.cur.at;
                self.next_expect = NextExpect::None;
                self.advance_decide_other();
                self.consume_non_name_attr_token();
                self.scan_raw_string()?;
                self.advance_interp_atom(start, self.cur.at, false);
                Ok(false)
            }
            '\'' => {
                let start = self.cur.at;
                self.next_expect = NextExpect::None;
                self.advance_decide_other();
                self.consume_non_name_attr_token();
                if start > 0 && self.cur.src.as_bytes()[start - 1] == b']' {
                    // Lean 4 allows `]'` as the proof-carrying indexing separator
                    // (`xs[i]'h`, `xs[i]'(by ...)`) AND allows a character literal
                    // after `]` when custom notation ends in `]` (`foo]'"'`).
                    // Fail closed whenever a valid character literal starts here
                    // so custom notation can never smuggle a quote or comment
                    // delimiter past the scanner.
                    if probe_char_literal(self.cur) {
                        return Err(ScanError::InvalidCharLiteral);
                    }
                    let _ = self.cur.bump();
                    self.advance_interp_punct('\'', start, self.cur.at);
                } else if next == Some('\'') {
                    while self.cur.peek().is_some_and(|(c, _)| c == '\'') {
                        let _ = self.cur.bump();
                    }
                    self.advance_interp_atom(start, self.cur.at, false);
                } else {
                    self.scan_char_literal()?;
                    self.advance_interp_atom(start, self.cur.at, false);
                }
                Ok(false)
            }
            '`' => {
                let start = self.cur.at;
                self.next_expect = NextExpect::None;
                self.advance_decide_other();
                self.consume_non_name_attr_token();
                self.scan_backtick()?;
                self.advance_interp_atom(start, self.cur.at, false);
                Ok(false)
            }
            d if d.is_ascii_digit() => {
                let start = self.cur.at;
                self.next_expect = NextExpect::None;
                self.advance_decide_other();
                self.consume_non_name_attr_token();
                self.scan_number()?;
                self.advance_interp_atom(start, self.cur.at, false);
                Ok(false)
            }
            c if id_first(c) || id_begin_escape(c) => {
                self.scan_identifier_token()?;
                Ok(false)
            }
            _ => self.scan_punctuation(ch, stop_on_interp_close),
        }
    }

    fn consume_non_name_attr_token(&mut self) {
        if let Some(frame) = self.attr_stack.last_mut()
            && frame.inner_depth == 0
        {
            frame.expect_attr_name = false;
        }
    }

    /// Consumes a ready interpolation expectation right before `"`, returning
    /// `Some(was_direct_prefix)` so a direct trigger like `s!"foo".ref` inside
    /// a `WantAtom` still advances its enclosing argument.
    fn take_string_interp_expect(&mut self) -> Option<bool> {
        let floor = self.interp_expect_floor();
        if self.interp_expect_stack.len() <= floor {
            return None;
        }
        match *self.interp_expect_stack.last()? {
            InterpExpect::Direct => {
                let _ = self.interp_expect_stack.pop();
                Some(true)
            }
            InterpExpect::PostAtom {
                remaining_after: 0,
                after_dot: false,
                ..
            } => {
                let _ = self.interp_expect_stack.pop();
                Some(false)
            }
            InterpExpect::Uncertain { open_group_depth }
                if self.group_depth == open_group_depth =>
            {
                // Keep `Uncertain` active until statement/group end so custom
                // location notations containing string literals (e.g. `|"a"|`)
                // still audit the following message string.
                Some(false)
            }
            _ => None,
        }
    }

    fn advance_interp_atom(&mut self, start: usize, end: usize, is_terminator_kw: bool) {
        let floor = self.interp_expect_floor();
        while self.interp_expect_stack.len() > floor {
            let top = *self.interp_expect_stack.last().expect("non-empty");
            match top {
                InterpExpect::Bracket { .. }
                | InterpExpect::InGroup { .. }
                | InterpExpect::Uncertain { .. } => return,
                InterpExpect::Direct => {
                    let _ = self.interp_expect_stack.pop();
                }
                InterpExpect::WantAtom {
                    remaining,
                    after_dot,
                } => {
                    if !after_dot && is_terminator_kw {
                        let _ = self.interp_expect_stack.pop();
                        continue;
                    }
                    *self.interp_expect_stack.last_mut().expect("non-empty") =
                        InterpExpect::PostAtom {
                            remaining_after: remaining.saturating_sub(1),
                            atom_end: end,
                            after_dot: false,
                        };
                    return;
                }
                InterpExpect::PostAtom {
                    remaining_after,
                    atom_end,
                    after_dot,
                } => {
                    if after_dot && start == atom_end {
                        *self.interp_expect_stack.last_mut().expect("non-empty") =
                            InterpExpect::PostAtom {
                                remaining_after,
                                atom_end: end,
                                after_dot: false,
                            };
                        return;
                    }
                    if remaining_after == 0 || is_terminator_kw {
                        let _ = self.interp_expect_stack.pop();
                        continue;
                    }
                    *self.interp_expect_stack.last_mut().expect("non-empty") =
                        InterpExpect::PostAtom {
                            remaining_after: remaining_after - 1,
                            atom_end: end,
                            after_dot: false,
                        };
                    return;
                }
            }
        }
    }

    fn advance_interp_punct(&mut self, ch: char, start: usize, end: usize) {
        let floor = self.interp_expect_floor();
        while self.interp_expect_stack.len() > floor {
            let top = *self.interp_expect_stack.last().expect("non-empty");
            match top {
                InterpExpect::Direct => {
                    let _ = self.interp_expect_stack.pop();
                }
                InterpExpect::Bracket { open_group_depth } => {
                    if self.group_depth < open_group_depth {
                        *self.interp_expect_stack.last_mut().expect("non-empty") =
                            InterpExpect::Direct;
                    }
                    return;
                }
                InterpExpect::InGroup {
                    remaining_after,
                    open_group_depth,
                } => {
                    if self.group_depth < open_group_depth {
                        *self.interp_expect_stack.last_mut().expect("non-empty") =
                            InterpExpect::PostAtom {
                                remaining_after,
                                atom_end: end,
                                after_dot: false,
                            };
                    }
                    return;
                }
                InterpExpect::Uncertain { open_group_depth } => {
                    if self.group_depth < open_group_depth {
                        let _ = self.interp_expect_stack.pop();
                        continue;
                    }
                    return;
                }
                InterpExpect::WantAtom {
                    remaining,
                    after_dot,
                } => match step_want_atom_punct(remaining, after_dot, ch, self.group_depth) {
                    Some(next) => {
                        *self.interp_expect_stack.last_mut().expect("non-empty") = next;
                        return;
                    }
                    None => {
                        let _ = self.interp_expect_stack.pop();
                    }
                },
                InterpExpect::PostAtom {
                    remaining_after,
                    atom_end,
                    after_dot,
                } => match step_post_atom_punct(
                    remaining_after,
                    atom_end,
                    after_dot,
                    ch,
                    start,
                    end,
                    self.group_depth,
                ) {
                    Some(next) => {
                        *self.interp_expect_stack.last_mut().expect("non-empty") = next;
                        return;
                    }
                    None => {
                        let _ = self.interp_expect_stack.pop();
                    }
                },
            }
        }
    }

    fn push_interp_expect(&mut self, expect: InterpExpect) -> Result<(), ScanError> {
        let floor = self.interp_expect_floor();
        if self.interp_expect_stack.len() > floor
            && matches!(
                self.interp_expect_stack.last(),
                Some(
                    InterpExpect::Direct
                        | InterpExpect::PostAtom {
                            remaining_after: 0,
                            after_dot: false,
                            ..
                        }
                )
            )
        {
            let _ = self.interp_expect_stack.pop();
        }
        if self.interp_expect_stack.len() >= MAX_NESTING {
            return Err(ScanError::NestingTooDeep);
        }
        self.interp_expect_stack.push(expect);
        Ok(())
    }

    fn push_decide_ready(&mut self) -> Result<(), ScanError> {
        if self.decide_stack.len() >= MAX_NESTING {
            return Err(ScanError::NestingTooDeep);
        }
        self.decide_stack.push(DecideState::Ready);
        Ok(())
    }

    fn advance_decide_other(&mut self) {
        let floor = self.decide_floor();
        while self.decide_stack.len() > floor {
            if matches!(
                self.decide_stack.last(),
                Some(DecideState::ParenSkip { .. })
            ) {
                return;
            }
            let _ = self.decide_stack.pop();
        }
    }

    fn advance_decide_ident(
        &mut self,
        raw: &str,
        meta: IdentMeta<'_>,
        line: usize,
        column: usize,
    ) -> Result<(), ScanError> {
        let is_decide_kw = meta.single_unescaped && raw == "decide";
        let floor = self.decide_floor();
        if self.decide_stack.len() <= floor {
            return if is_decide_kw {
                self.push_decide_ready()
            } else {
                Ok(())
            };
        }
        match *self.decide_stack.last().expect("non-empty") {
            DecideState::Ready => {
                if !is_decide_kw {
                    let _ = self.decide_stack.pop();
                }
            }
            DecideState::AfterPlus => {
                if meta.last_segment == "native" {
                    self.record(TrustKind::NativeDecide, "+native", line, column);
                }
                *self.decide_stack.last_mut().expect("non-empty") = DecideState::Ready;
            }
            DecideState::AfterMinus => {
                *self.decide_stack.last_mut().expect("non-empty") = DecideState::Ready;
            }
            DecideState::ParenStart { open_depth } => {
                *self.decide_stack.last_mut().expect("non-empty") = DecideState::ParenAfterName {
                    open_depth,
                    is_native: meta.last_segment == "native",
                    is_config: meta.last_segment == "config",
                    line,
                    column,
                };
            }
            DecideState::ParenAfterName { .. } => {
                let _ = self.decide_stack.pop();
                if is_decide_kw {
                    self.push_decide_ready()?;
                }
            }
            DecideState::ParenSkip { .. } => {
                if is_decide_kw {
                    self.push_decide_ready()?;
                }
            }
        }
        Ok(())
    }

    fn advance_decide_assign(&mut self) {
        let floor = self.decide_floor();
        if self.decide_stack.len() > floor
            && let Some(&DecideState::ParenAfterName {
                open_depth,
                is_native,
                is_config,
                line,
                column,
            }) = self.decide_stack.last()
        {
            if is_native {
                // Record immediately at `:=` so source ordering holds even
                // when the option value contains nested findings (e.g.
                // `decide (native := by sorry)`).
                if !is_literal_false_option_group(self.cur) {
                    self.record(
                        TrustKind::NativeDecide,
                        "decide (native := ...)",
                        line,
                        column,
                    );
                }
            } else if is_config {
                self.record(
                    TrustKind::NativeDecide,
                    "decide (config := ...)",
                    line,
                    column,
                );
            }
            *self.decide_stack.last_mut().expect("non-empty") =
                DecideState::ParenSkip { open_depth };
            return;
        }
        self.advance_decide_other();
    }

    fn advance_decide_punct(&mut self, ch: char) {
        let floor = self.decide_floor();
        while self.decide_stack.len() > floor {
            let top = *self.decide_stack.last().expect("non-empty");
            match top {
                DecideState::Ready => match ch {
                    '+' => {
                        *self.decide_stack.last_mut().expect("non-empty") = DecideState::AfterPlus;
                        return;
                    }
                    '-' => {
                        *self.decide_stack.last_mut().expect("non-empty") = DecideState::AfterMinus;
                        return;
                    }
                    '(' => {
                        *self.decide_stack.last_mut().expect("non-empty") =
                            DecideState::ParenStart {
                                open_depth: self.paren_depth,
                            };
                        return;
                    }
                    _ => {
                        let _ = self.decide_stack.pop();
                    }
                },
                DecideState::ParenSkip { open_depth } => {
                    if ch == ')' && self.paren_depth < open_depth {
                        *self.decide_stack.last_mut().expect("non-empty") = DecideState::Ready;
                    }
                    return;
                }
                _ => {
                    let _ = self.decide_stack.pop();
                }
            }
        }
    }

    fn advance_attr_punct(&mut self, ch: char) -> Result<(), ScanError> {
        match ch {
            '{' | '[' | '(' => {
                if let Some(frame) = self.attr_stack.last_mut() {
                    frame.inner_depth = frame
                        .inner_depth
                        .checked_add(1)
                        .ok_or(ScanError::NestingTooDeep)?;
                    frame.expect_attr_name = false;
                }
            }
            ']' => {
                if let Some(frame) = self.attr_stack.last_mut() {
                    if frame.inner_depth == 0 {
                        let _ = self.attr_stack.pop();
                    } else {
                        frame.inner_depth -= 1;
                        frame.expect_attr_name = false;
                    }
                }
            }
            '}' | ')' => {
                if let Some(frame) = self.attr_stack.last_mut() {
                    frame.inner_depth = frame.inner_depth.saturating_sub(1);
                    frame.expect_attr_name = false;
                }
            }
            ',' => {
                if let Some(frame) = self.attr_stack.last_mut()
                    && frame.inner_depth == 0
                {
                    frame.expect_attr_name = true;
                }
            }
            '-' => {
                // Keep `expect_attr_name` across attribute erasure `[-attr]`.
            }
            _ => self.consume_non_name_attr_token(),
        }
        Ok(())
    }

    fn try_scan_hash_eval(&mut self, start: usize) -> bool {
        let tok = if self.cur.starts_with("#eval!") {
            "#eval!"
        } else if self.cur.starts_with("#eval") {
            "#eval"
        } else {
            return false;
        };
        let line = self.cur.line;
        let column = self.cur.column;
        for _ in 0..tok.len() {
            let _ = self.cur.bump();
        }
        self.next_expect = NextExpect::None;
        self.advance_decide_other();
        self.consume_non_name_attr_token();
        self.advance_interp_punct('#', start, self.cur.at);
        self.record(TrustKind::Metaprogram, tok, line, column);
        true
    }

    fn scan_punctuation(
        &mut self,
        ch: char,
        stop_on_interp_close: Option<usize>,
    ) -> Result<bool, ScanError> {
        let start = self.cur.at;
        if (ch == '@' && self.cur.starts_with("@["))
            || (ch == '[' && self.next_expect == NextExpect::AttrBracket)
        {
            self.next_expect = NextExpect::None;
            self.advance_decide_other();
            let _ = self.cur.bump();
            if ch == '@' {
                let _ = self.cur.bump();
            }
            self.group_depth = self
                .group_depth
                .checked_add(1)
                .ok_or(ScanError::NestingTooDeep)?;
            self.advance_interp_punct('[', start, self.cur.at);
            self.push_attr_frame()?;
            return Ok(false);
        }
        if ch == '#' && self.try_scan_hash_eval(start) {
            return Ok(false);
        }
        if ch == ':' && self.cur.starts_with(":=") {
            self.next_expect = NextExpect::None;
            let _ = self.cur.bump();
            let _ = self.cur.bump();
            self.advance_interp_punct(':', start, self.cur.at);
            self.advance_decide_assign();
            self.consume_non_name_attr_token();
            return Ok(false);
        }

        self.next_expect = NextExpect::None;
        let _ = self.cur.bump();
        let end = self.cur.at;

        if ch == '{' {
            if let Some(interp) = self.interp_stack.last_mut() {
                interp.brace_depth = interp
                    .brace_depth
                    .checked_add(1)
                    .ok_or(ScanError::NestingTooDeep)?;
            }
        } else if ch == '}'
            && let Some(interp) = self.interp_stack.last_mut()
        {
            interp.brace_depth -= 1;
            if interp.brace_depth == 0 {
                let frame = self.interp_stack.pop().expect("non-empty");
                self.paren_depth = frame.saved_paren_depth;
                self.group_depth = frame.saved_group_depth;
                self.decide_stack.truncate(frame.decide_floor);
                self.interp_expect_stack.truncate(frame.interp_expect_floor);
                let closed = self.scan_interpolated_string(false)?;
                if closed && stop_on_interp_close == Some(self.interp_stack.len()) {
                    return Ok(true);
                }
                return Ok(false);
            }
        }

        match ch {
            '(' => {
                self.paren_depth = self
                    .paren_depth
                    .checked_add(1)
                    .ok_or(ScanError::NestingTooDeep)?;
                self.group_depth = self
                    .group_depth
                    .checked_add(1)
                    .ok_or(ScanError::NestingTooDeep)?;
            }
            ')' => {
                self.paren_depth = self.paren_depth.saturating_sub(1);
                self.group_depth = self.group_depth.saturating_sub(1);
            }
            '[' | '{' | '⟨' => {
                self.group_depth = self
                    .group_depth
                    .checked_add(1)
                    .ok_or(ScanError::NestingTooDeep)?;
            }
            ']' | '}' | '⟩' => {
                self.group_depth = self.group_depth.saturating_sub(1);
            }
            _ => {}
        }
        self.advance_interp_punct(ch, start, end);
        self.advance_attr_punct(ch)?;
        self.advance_decide_punct(ch);
        Ok(false)
    }

    fn push_attr_frame(&mut self) -> Result<(), ScanError> {
        if self.attr_stack.len() >= MAX_NESTING {
            return Err(ScanError::NestingTooDeep);
        }
        self.attr_stack.push(AttrFrame {
            inner_depth: 0,
            expect_attr_name: true,
        });
        Ok(())
    }

    fn scan_identifier_token(&mut self) -> Result<(), ScanError> {
        let start = self.cur.at;
        let line = self.cur.line;
        let column = self.cur.column;
        self.consume_identifier()?;
        let end = self.cur.at;
        let raw = &self.cur.src[start..end];

        let prior_expect = std::mem::replace(&mut self.next_expect, NextExpect::None);

        if prior_expect == NextExpect::OptionName && is_skip_kernel_option(raw) {
            self.record(TrustKind::SkipKernel, raw, line, column);
        }

        let meta = inspect_ident(raw);
        self.advance_decide_ident(raw, meta, line, column)?;

        // Contiguous `Macro.trace[`, `trace[`, `trace_goal[` tokens include `[`
        // without intervening whitespace.
        let contiguous_bracket = self.cur.peek().is_some_and(|(c, _)| c == '[');
        let skip_decl_name =
            prior_expect == NextExpect::DeclHead && self.followed_by_decl_colon_or_assign();
        if let Some((next_expect, consume_bracket)) =
            interp_trigger(raw, meta, contiguous_bracket, self.group_depth)
                .filter(|_| !skip_decl_name)
        {
            if consume_bracket {
                let _ = self.cur.bump();
                self.group_depth = self
                    .group_depth
                    .checked_add(1)
                    .ok_or(ScanError::NestingTooDeep)?;
            }
            self.push_interp_expect(next_expect)?;
        } else {
            let is_term_kw = meta.single_unescaped && is_decl_terminator_keyword(raw);
            self.advance_interp_atom(start, end, is_term_kw);
        }

        if meta.single_unescaped {
            if matches!(
                raw,
                "def" | "theorem" | "abbrev" | "opaque" | "axiom" | "let"
            ) {
                self.next_expect = NextExpect::DeclHead;
            }
            match raw {
                "sorry" | "admit" => self.record(TrustKind::Sorry, raw, line, column),
                "axiom" => self.record(TrustKind::Axiom, raw, line, column),
                "opaque" => self.record(TrustKind::Opaque, raw, line, column),
                "unsafe" => self.record(TrustKind::Unsafe, raw, line, column),
                "native_decide" => self.record(TrustKind::NativeDecide, raw, line, column),
                "macro" | "macro_rules" | "elab" | "elab_rules" | "syntax"
                | "declare_syntax_cat" | "initialize" | "builtin_initialize" | "run_cmd"
                | "run_elab" | "run_meta" | "run_tac" | "by_elab" => {
                    self.record(TrustKind::Metaprogram, raw, line, column);
                }
                "set_option" => self.next_expect = NextExpect::OptionName,
                "attribute" => self.next_expect = NextExpect::AttrBracket,
                _ => {}
            }
        }

        match meta.last_segment {
            "sorryAx" => self.record(TrustKind::Sorry, raw, line, column),
            "ofReduceBool" | "ofReduceNat" | "trustCompiler" => {
                self.record(TrustKind::NativeDecide, raw, line, column);
            }
            "include_str" | "include_bin" => {
                self.note_cache_purity(CachePurity::LocalEffect);
            }
            "by_elab" => {
                self.note_cache_purity(CachePurity::TransitiveEffect);
            }
            _ => {}
        }

        let (is_runtime_override, is_elab_or_init_attr) = if let Some(frame) =
            self.attr_stack.last_mut()
            && frame.inner_depth == 0
            && frame.expect_attr_name
            && !(meta.single_unescaped && matches!(raw, "local" | "scoped"))
        {
            frame.expect_attr_name = false;
            (
                matches!(meta.last_segment, "implemented_by" | "extern" | "csimp"),
                is_elab_or_init_attr(meta.last_segment),
            )
        } else {
            (false, false)
        };
        if is_runtime_override {
            self.record(TrustKind::RuntimeOverride, raw, line, column);
        }
        if is_elab_or_init_attr {
            self.note_cache_purity(CachePurity::TransitiveEffect);
        }
        Ok(())
    }

    /// Whether the next non-whitespace token is `:=` or a standalone `:` (not
    /// attached to an identifier like `:ref`), indicating a declaration header
    /// such as `def throwErrorAt : String := ...` or `def throwErrorAt := ...`.
    fn followed_by_decl_colon_or_assign(&self) -> bool {
        let mut probe = self.cur;
        while let Some((c, _)) = probe.peek() {
            if whitespace(c) {
                let _ = probe.bump();
            } else {
                break;
            }
        }
        if probe.starts_with(":=") {
            return true;
        }
        if probe.peek().is_some_and(|(c, _)| c == ':') {
            return probe.peek_after(1).is_none_or(|(c, _)| whitespace(c));
        }
        false
    }

    fn consume_identifier(&mut self) -> Result<(), ScanError> {
        loop {
            match self.cur.peek() {
                Some((c, _)) if id_begin_escape(c) => {
                    let _ = self.cur.bump();
                    loop {
                        match self.cur.bump() {
                            Some(end) if id_end_escape(end) => break,
                            Some(_) => {}
                            None => return Err(ScanError::UnterminatedEscape),
                        }
                    }
                }
                Some((c, _)) if id_first(c) => {
                    let _ = self.cur.bump();
                    while self.cur.peek().is_some_and(|(next, _)| id_rest(next)) {
                        let _ = self.cur.bump();
                    }
                }
                _ => return Err(ScanError::UnterminatedEscape),
            }
            if self.cur.peek().is_some_and(|(c, _)| c == '.')
                && self
                    .cur
                    .peek_after(1)
                    .is_some_and(|(c, _)| id_first(c) || id_begin_escape(c))
            {
                let _ = self.cur.bump();
            } else {
                return Ok(());
            }
        }
    }

    fn scan_backtick(&mut self) -> Result<(), ScanError> {
        let _ = self.cur.bump();
        if self.cur.peek().is_some_and(|(c, _)| c == '`') {
            let _ = self.cur.bump();
        }
        if self
            .cur
            .peek()
            .is_some_and(|(c, _)| id_first(c) || id_begin_escape(c))
        {
            self.consume_identifier()?;
        }
        Ok(())
    }

    fn scan_string(&mut self) -> Result<(), ScanError> {
        let (end, _) = probe_plain_string(self.cur)?;
        self.cur = end;
        Ok(())
    }

    /// Scans an interpolated string piece. Returns `Ok(true)` if the closing `"`
    /// was reached, or `Ok(false)` if `{` pushed a new interpolation frame.
    fn scan_interpolated_string(&mut self, consume_open_quote: bool) -> Result<bool, ScanError> {
        if consume_open_quote {
            let _ = self.cur.bump();
        }
        while let Some(c) = self.cur.bump() {
            match c {
                '"' => return Ok(true),
                '\\' => scan_escape(&mut self.cur, true, true)?,
                '{' => {
                    if self.interp_depth_offset + self.interp_stack.len() >= MAX_NESTING {
                        return Err(ScanError::NestingTooDeep);
                    }
                    self.interp_stack.push(InterpFrame {
                        brace_depth: 1,
                        saved_paren_depth: self.paren_depth,
                        saved_group_depth: self.group_depth,
                        decide_floor: self.decide_stack.len(),
                        interp_expect_floor: self.interp_expect_stack.len(),
                    });
                    self.paren_depth = 0;
                    self.group_depth = 0;
                    return Ok(false);
                }
                _ => {}
            }
        }
        Err(ScanError::UnterminatedString)
    }

    /// Audits an interpolated string candidate while verifying plain-string vs
    /// interpolated closing-quote agreement. Refuses any string whose plain and
    /// interpolated closing quotes disagree so custom `notation` or `prelude`
    /// shadowing can never conceal declarations across lines.
    fn scan_ambiguous_interpolated_string(&mut self) -> Result<(), ScanError> {
        let start = self.cur;
        let plain = probe_plain_string(start);
        if let Ok((plain_end, false)) = plain {
            self.cur = plain_end;
            return Ok(());
        }
        let inherited_depth = self.interp_depth_offset + self.interp_stack.len();
        if inherited_depth >= MAX_NESTING {
            return Err(ScanError::NestingTooDeep);
        }

        let room = self.max_findings.saturating_sub(self.report.findings.len());
        let mut sub = Scanner {
            cur: start,
            max_findings: room,
            keep_mask: self.keep_mask,
            report: ScanReport::default(),
            next_expect: NextExpect::None,
            paren_depth: 0,
            group_depth: 0,
            attr_stack: Vec::new(),
            interp_stack: Vec::new(),
            interp_expect_stack: Vec::new(),
            decide_stack: Vec::new(),
            interp_depth_offset: inherited_depth,
            cache_purity: CachePurity::Pure,
        };
        let sub_res = match sub.scan_interpolated_string(true) {
            Ok(true) => Ok(sub.cur),
            Ok(false) => sub.run(Some(0)).map(|()| sub.cur),
            Err(err) => Err(err),
        };
        let sub_report = sub.report;
        let sub_purity = sub.cache_purity;

        match (plain, sub_res) {
            (Ok((plain_end, _)), Ok(interp_end)) => {
                if plain_end.at != interp_end.at {
                    return Err(ScanError::AmbiguousInterpolation);
                }
                self.merge_report(sub_report);
                self.note_cache_purity(sub_purity);
                self.cur = interp_end;
                Ok(())
            }
            (Err(_), Ok(interp_end)) => {
                self.merge_report(sub_report);
                self.note_cache_purity(sub_purity);
                self.cur = interp_end;
                Ok(())
            }
            (Ok(_), Err(ScanError::NestingTooDeep)) => Err(ScanError::NestingTooDeep),
            (Ok(_), Err(_)) => Err(ScanError::AmbiguousInterpolation),
            (Err(plain_err), Err(_)) => Err(plain_err),
        }
    }

    fn merge_report(&mut self, sub: ScanReport) {
        self.report.total_findings = self
            .report
            .total_findings
            .saturating_add(sub.total_findings);
        for finding in sub.findings {
            if self.report.findings.len() < self.max_findings {
                self.report.findings.push(finding);
            }
        }
    }

    fn scan_char_literal(&mut self) -> Result<(), ScanError> {
        let _ = self.cur.bump();
        let Some(c) = self.cur.bump() else {
            return Err(ScanError::InvalidCharLiteral);
        };
        if c == '\\' {
            scan_escape(&mut self.cur, false, false)?;
        }
        match self.cur.bump() {
            Some('\'') => Ok(()),
            _ => Err(ScanError::InvalidCharLiteral),
        }
    }

    fn scan_raw_string(&mut self) -> Result<(), ScanError> {
        let _ = self.cur.bump();
        let mut hashes = 0_usize;
        while self.cur.peek().is_some_and(|(c, _)| c == '#') {
            let _ = self.cur.bump();
            hashes += 1;
        }
        let _ = self.cur.bump();
        while let Some(c) = self.cur.bump() {
            if c != '"' {
                continue;
            }
            if hashes == 0 {
                return Ok(());
            }
            let mut closing = 0_usize;
            loop {
                match self.cur.bump() {
                    None => return Err(ScanError::UnterminatedRawString),
                    Some('#') => {
                        closing += 1;
                        if closing == hashes {
                            return Ok(());
                        }
                    }
                    Some('"') => closing = 0,
                    Some(_) => break,
                }
            }
        }
        Err(ScanError::UnterminatedRawString)
    }

    fn scan_number(&mut self) -> Result<(), ScanError> {
        let first = self.cur.bump();
        if first == Some('0') {
            match self.cur.peek().map(|(c, _)| c) {
                Some('b' | 'B') => {
                    let _ = self.cur.bump();
                    return self.scan_digits(|c| matches!(c, '0' | '1'), true);
                }
                Some('o' | 'O') => {
                    let _ = self.cur.bump();
                    return self.scan_digits(|c| matches!(c, '0'..='7'), true);
                }
                Some('x' | 'X') => {
                    let _ = self.cur.bump();
                    return self.scan_digits(|c| c.is_ascii_hexdigit(), true);
                }
                _ => {}
            }
        }
        self.scan_digits(|c| c.is_ascii_digit(), false)?;
        if self.cur.starts_with("..") {
            return Ok(());
        }
        if self.cur.peek().is_some_and(|(c, _)| c == '.') {
            let after_dot = self.cur.peek_after(1).map(|(c, _)| c);
            let is_bare_exp = after_dot.is_some_and(|c| matches!(c, 'e' | 'E'))
                && match self.cur.peek_after(2).map(|(c, _)| c) {
                    Some('+' | '-') => self
                        .cur
                        .peek_after(3)
                        .is_some_and(|(c, _)| c.is_ascii_digit()),
                    Some(c) => c.is_ascii_digit(),
                    None => false,
                };
            if !is_bare_exp && after_dot.is_some_and(|c| id_first(c) || id_begin_escape(c)) {
                return Ok(());
            }
            let _ = self.cur.bump();
            if self.cur.peek().is_some_and(|(c, _)| c.is_ascii_digit()) {
                self.scan_digits(|c| c.is_ascii_digit(), false)?;
            }
        }
        if self.cur.peek().is_some_and(|(c, _)| matches!(c, 'e' | 'E')) {
            let _ = self.cur.bump();
            if self.cur.peek().is_some_and(|(c, _)| matches!(c, '+' | '-')) {
                let _ = self.cur.bump();
            }
            if !self.cur.peek().is_some_and(|(c, _)| c.is_ascii_digit()) {
                return Err(ScanError::InvalidNumber);
            }
            self.scan_digits(|c| c.is_ascii_digit(), false)?;
        }
        Ok(())
    }

    fn scan_digits(&mut self, digit: fn(char) -> bool, mut need: bool) -> Result<(), ScanError> {
        loop {
            match self.cur.peek() {
                Some(('_', _)) => {
                    need = true;
                    let _ = self.cur.bump();
                }
                Some((c, _)) if digit(c) => {
                    need = false;
                    let _ = self.cur.bump();
                }
                _ if need => return Err(ScanError::InvalidNumber),
                _ => return Ok(()),
            }
        }
    }
}

/// Skips Lean 4.31 whitespace and line/block comments. Returns `false` if an
/// unterminated block comment is encountered.
fn skip_ws_and_comments(cur: &mut Cursor<'_>) -> bool {
    loop {
        if cur.peek().is_some_and(|(c, _)| whitespace(c)) {
            let _ = cur.bump();
        } else if cur.starts_with("--") {
            while let Some(c) = cur.bump() {
                if c == '\n' {
                    break;
                }
            }
        } else if cur.starts_with("/-") {
            let _ = cur.bump();
            let _ = cur.bump();
            if cur.bump().is_none() {
                return false;
            }
            let mut depth = 1_usize;
            while depth > 0 {
                if cur.starts_with("/-") {
                    let _ = cur.bump();
                    let _ = cur.bump();
                    let Some(next) = depth.checked_add(1) else {
                        return false;
                    };
                    depth = next;
                } else if cur.starts_with("-/") {
                    let _ = cur.bump();
                    let _ = cur.bump();
                    depth -= 1;
                } else if cur.bump().is_none() {
                    return false;
                }
            }
        } else {
            return true;
        }
    }
}

fn is_elab_or_init_attr(last_segment: &str) -> bool {
    matches!(
        last_segment,
        "init"
            | "builtin_init"
            | "term_elab"
            | "builtin_term_elab"
            | "command_elab"
            | "builtin_command_elab"
            | "tactic"
            | "builtin_tactic"
            | "macro"
            | "builtin_macro"
            | "app_elaborator"
            | "builtin_app_elaborator"
            | "delab"
            | "app_delab"
            | "linter"
            | "builtin_linter"
            | "deriving_handler"
    )
}

/// Whether the `decide (native := ...)` value immediately after `:=` consists
/// solely of the unescaped literal `false` followed by `)`.
fn is_literal_false_option_group(mut cur: Cursor<'_>) -> bool {
    if !skip_ws_and_comments(&mut cur) || !cur.starts_with("false") {
        return false;
    }
    for _ in 0..5 {
        let _ = cur.bump();
    }
    if cur.peek().is_some_and(|(c, _)| id_rest(c)) {
        return false;
    }
    skip_ws_and_comments(&mut cur) && cur.peek().is_some_and(|(c, _)| c == ')')
}

fn probe_char_literal(mut cur: Cursor<'_>) -> bool {
    let _ = cur.bump(); // opening `'`
    let Some(c) = cur.bump() else {
        return false;
    };
    if c == '\\' && scan_escape(&mut cur, false, false).is_err() {
        return false;
    }
    matches!(cur.bump(), Some('\''))
}

fn probe_plain_string(mut cur: Cursor<'_>) -> Result<(Cursor<'_>, bool), ScanError> {
    let _ = cur.bump(); // opening `"`
    let mut saw_brace = false;
    while let Some(c) = cur.bump() {
        match c {
            '"' => return Ok((cur, saw_brace)),
            '{' => saw_brace = true,
            '\\' => scan_escape(&mut cur, true, false)?,
            _ => {}
        }
    }
    Err(ScanError::UnterminatedString)
}

fn scan_escape(
    cur: &mut Cursor<'_>,
    in_string: bool,
    in_interpolated: bool,
) -> Result<(), ScanError> {
    let Some(c) = cur.bump() else {
        return Err(ScanError::InvalidEscape);
    };
    match c {
        '\\' | '"' | '\'' | 'r' | 'n' | 't' => Ok(()),
        '{' if in_interpolated => Ok(()),
        'x' => scan_hex_digits(cur, 2),
        'u' => scan_hex_digits(cur, 4),
        '\n' if in_string => {
            while let Some((next, _)) = cur.peek() {
                if next == '\n' {
                    return Err(ScanError::InvalidEscape);
                }
                if whitespace(next) {
                    let _ = cur.bump();
                } else {
                    break;
                }
            }
            Ok(())
        }
        _ => Err(ScanError::InvalidEscape),
    }
}

fn scan_hex_digits(cur: &mut Cursor<'_>, count: usize) -> Result<(), ScanError> {
    for _ in 0..count {
        match cur.bump() {
            Some(c) if c.is_ascii_hexdigit() => {}
            _ => return Err(ScanError::InvalidEscape),
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct IdentMeta<'a> {
    single_unescaped: bool,
    last_segment: &'a str,
}

fn next_segment(raw: &str, at: usize) -> Option<(&str, bool, usize)> {
    let rest = raw.get(at..)?;
    let first = rest.chars().next()?;
    if id_begin_escape(first) {
        let inner_start = at + first.len_utf8();
        let close_rel = raw[inner_start..].find(id_end_escape)?;
        let inner_end = inner_start + close_rel;
        let close_width = raw[inner_end..].chars().next()?.len_utf8();
        Some((&raw[inner_start..inner_end], true, inner_end + close_width))
    } else {
        let len = rest.find('.').unwrap_or(rest.len());
        Some((&raw[at..at + len], false, at + len))
    }
}

fn inspect_ident(raw: &str) -> IdentMeta<'_> {
    let mut at = 0;
    let mut segments = 0;
    let mut any_escaped = false;
    let mut last_segment = "";
    while let Some((seg, escaped, end)) = next_segment(raw, at) {
        segments += 1;
        any_escaped |= escaped;
        last_segment = seg;
        at = if raw.as_bytes().get(end) == Some(&b'.') {
            end + 1
        } else {
            break;
        };
    }
    IdentMeta {
        single_unescaped: segments == 1 && !any_escaped,
        last_segment,
    }
}

fn is_skip_kernel_option(raw: &str) -> bool {
    let Some((first, _, end1)) = next_segment(raw, 0) else {
        return false;
    };
    if first != "debug" || raw.as_bytes().get(end1) != Some(&b'.') {
        return false;
    }
    let Some((second, _, end2)) = next_segment(raw, end1 + 1) else {
        return false;
    };
    second == "skipKernelTC" && end2 == raw.len()
}

/// Transitions a `WantAtom` expectation on punctuation. Unrecognized
/// punctuation enters [`InterpExpect::Uncertain`] rather than failing eagerly,
/// so ordinary binders/references (`(throwErrorAt : Nat)`, `throwErrorAt = 1`)
/// stay clean while custom location notations (`throwErrorAt |ref| "{sorry}"`)
/// still audit any following message string at the same group depth.
const fn step_want_atom_punct(
    remaining: u8,
    after_dot: bool,
    ch: char,
    group_depth: usize,
) -> Option<InterpExpect> {
    if !after_dot {
        match ch {
            '@' => {
                return Some(InterpExpect::WantAtom {
                    remaining,
                    after_dot: false,
                });
            }
            '.' => {
                return Some(InterpExpect::WantAtom {
                    remaining,
                    after_dot: true,
                });
            }
            '(' | '[' | '{' | '⟨' => {
                return Some(InterpExpect::InGroup {
                    remaining_after: remaining.saturating_sub(1),
                    open_group_depth: group_depth,
                });
            }
            ';' | ',' | ')' | ']' | '}' | '⟩' => return None,
            _ => {
                return Some(InterpExpect::Uncertain {
                    open_group_depth: group_depth,
                });
            }
        }
    }
    Some(InterpExpect::Uncertain {
        open_group_depth: group_depth,
    })
}

const fn step_post_atom_punct(
    remaining_after: u8,
    atom_end: usize,
    after_dot: bool,
    ch: char,
    start: usize,
    end: usize,
    group_depth: usize,
) -> Option<InterpExpect> {
    if after_dot {
        // Explicit universe instantiation (`loc.{0}`, `loc.{u, v}`).
        if start == atom_end && ch == '{' {
            return Some(InterpExpect::InGroup {
                remaining_after,
                open_group_depth: group_depth,
            });
        }
        return Some(InterpExpect::Uncertain {
            open_group_depth: group_depth,
        });
    }
    if start == atom_end {
        match ch {
            '[' => {
                return Some(InterpExpect::InGroup {
                    remaining_after,
                    open_group_depth: group_depth,
                });
            }
            '.' => {
                return Some(InterpExpect::PostAtom {
                    remaining_after,
                    atom_end: end,
                    after_dot: true,
                });
            }
            '!' | '?' => {
                return Some(InterpExpect::PostAtom {
                    remaining_after,
                    atom_end: end,
                    after_dot: false,
                });
            }
            '\'' => {
                // Proof-carrying indexing (`xs[i]'h` / `xs[i]'(by ...)`):
                // the contiguous proof term still belongs to this argument.
                return Some(InterpExpect::WantAtom {
                    remaining: remaining_after.saturating_add(1),
                    after_dot: false,
                });
            }
            _ => {}
        }
    }
    if remaining_after > 0 {
        return step_want_atom_punct(remaining_after, false, ch, group_depth);
    }
    None
}

/// Guaranteed Lean 4.31 keywords (never valid bare location identifiers like
/// `lemma`) that terminate a pending `WantAtom` expectation.
fn is_decl_terminator_keyword(raw: &str) -> bool {
    matches!(
        raw,
        "def"
            | "theorem"
            | "axiom"
            | "opaque"
            | "example"
            | "abbrev"
            | "structure"
            | "inductive"
            | "class"
            | "instance"
            | "namespace"
            | "section"
            | "end"
            | "private"
            | "protected"
            | "public"
            | "set_option"
            | "attribute"
            | "open"
            | "export"
            | "variable"
            | "universe"
            | "let"
            | "have"
            | "return"
            | "for"
            | "while"
            | "if"
            | "match"
    )
}

/// Returns `(expectation, consume_contiguous_bracket)` when `raw` starts a
/// Lean 4.31 interpolation syntax form.
fn interp_trigger(
    raw: &str,
    meta: IdentMeta<'_>,
    contiguous_bracket: bool,
    group_depth: usize,
) -> Option<(InterpExpect, bool)> {
    if raw == "Macro.trace" && contiguous_bracket {
        return Some((
            InterpExpect::Bracket {
                open_group_depth: group_depth + 1,
            },
            true,
        ));
    }
    if !meta.single_unescaped {
        return None;
    }
    match raw {
        "s!" | "f!" | "println!" | "dbg_trace" | "m!" | "throwError" | "reportIssue!"
        | "reportDbgIssue!" | "reportEMatchIssue!" => Some((InterpExpect::Direct, false)),
        "throwErrorAt" | "throwNamedError" | "logNamedError" | "logNamedWarning" => Some((
            InterpExpect::WantAtom {
                remaining: 1,
                after_dot: false,
            },
            false,
        )),
        "throwNamedErrorAt" | "logNamedErrorAt" | "logNamedWarningAt" => Some((
            InterpExpect::WantAtom {
                remaining: 2,
                after_dot: false,
            },
            false,
        )),
        "trace" | "trace_goal" if contiguous_bracket => Some((
            InterpExpect::Bracket {
                open_group_depth: group_depth + 1,
            },
            true,
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn kinds(src: &str) -> Vec<TrustKind> {
        scan(src)
            .expect("valid lean")
            .into_iter()
            .map(|f| f.kind)
            .collect()
    }

    #[test]
    fn detects_every_trust_kind_with_positions() {
        let src = "\
theorem a : True := by sorry
theorem b : True := by admit
def c : Nat := _root_.«sorryAx» Nat false
axiom d : Prop
opaque e : Nat
unsafe def f : Nat := 0
theorem g : True := by native_decide
def h := Lean.ofReduceBool
def i := «Lean».«ofReduceNat»
def j := trustCompiler
@[simp, local «implemented_by» f] def k := 0
attribute [scoped csimp] a
@[extern \"c_fn\"] def l : Nat := 0
set_option «debug».«skipKernelTC» true
macro \"m\" : term => `(0)
initialize pure ()
run_cmd pure ()
run_elab pure ()
run_meta pure ()
theorem m : True := by run_tac pure ()
#eval IO.println \"executed\"
#eval!(1 + 1)
";
        let findings = scan(src).unwrap();
        let summary: Vec<(usize, TrustKind)> = findings.iter().map(|f| (f.line, f.kind)).collect();
        assert_eq!(
            summary,
            vec![
                (1, TrustKind::Sorry),
                (2, TrustKind::Sorry),
                (3, TrustKind::Sorry),
                (4, TrustKind::Axiom),
                (5, TrustKind::Opaque),
                (6, TrustKind::Unsafe),
                (7, TrustKind::NativeDecide),
                (8, TrustKind::NativeDecide),
                (9, TrustKind::NativeDecide),
                (10, TrustKind::NativeDecide),
                (11, TrustKind::RuntimeOverride),
                (12, TrustKind::RuntimeOverride),
                (13, TrustKind::RuntimeOverride),
                (14, TrustKind::SkipKernel),
                (15, TrustKind::Metaprogram),
                (16, TrustKind::Metaprogram),
                (17, TrustKind::Metaprogram),
                (18, TrustKind::Metaprogram),
                (19, TrustKind::Metaprogram),
                (20, TrustKind::Metaprogram),
                (21, TrustKind::Metaprogram),
                (22, TrustKind::Metaprogram),
            ]
        );
        assert_eq!(findings[0].column, 24);
        assert_eq!(findings[0].spelling, "sorry");
        assert_eq!(findings[20].spelling, "#eval");
        assert_eq!(findings[21].spelling, "#eval!");
    }

    #[test]
    fn outer_block_comment_matches_lean_4_31_and_exposes_following_axiom() {
        let src = "/-/- text -/\naxiom extra : False\n-- -/\n";
        assert_eq!(kinds(src), vec![TrustKind::Axiom]);

        assert_eq!(
            scan("/- /-/- a -/ -/\n"),
            Err(ScanError::UnterminatedComment)
        );
        assert_eq!(scan("/- /--/ -/\ndef ok := 1\n").unwrap(), Vec::new());
        assert_eq!(scan("/--/\n"), Err(ScanError::UnterminatedComment));
    }

    #[test]
    fn detects_native_configured_decide_including_nested_and_interpolated_contexts() {
        let clean = "\
theorem a : 1 = 1 := by decide
theorem b : 1 = 1 := by decide +kernel
theorem c : 1 = 1 := by decide -native
theorem d : 1 = 1 := by decide (native := false)
theorem d2 : 1 = 1 := by decide (native := -- ok
  false /- ok -/)
theorem e : 1 = 1 := by decide (revert := false)
def f : Bool := decide (1 = 1)
def g (x y : Nat) : Bool := decide (x = y)
";
        assert_eq!(scan(clean).unwrap(), Vec::new());

        for bad in [
            "theorem t : 1 = 1 := by decide +native",
            "theorem t : 1 = 1 := by decide -- c\n +native",
            "theorem t : 1 = 1 := by decide +revert +native",
            "theorem t : 1 = 1 := by decide (native := true)",
            "theorem t : 1 = 1 := by decide (revert := false) (native := true)",
            "theorem t : 1 = 1 := by decide (native := flag)",
            "theorem t : 1 = 1 := by decide (native := false_flag)",
            "theorem t : 1 = 1 := by decide (config := { native := true })",
            "theorem t : 1 = 1 := by decide (config := cfg)",
            // Nested `decide +native` inside an outer `decide`'s argument group.
            "def demo := decide (h := isTrue (by decide +native)) True",
            // Outer `decide ... +native` preserved across an inner interpolation.
            "theorem t : True := by decide (revert := s!\"{1}\" == \"1\") +native",
            // Outer `+native` preserved after nested benign `decide +kernel`.
            "def demo := decide (h := isTrue (by decide +kernel)) +native",
            // Nested term-level `decide (1 = 1)` preserves outer paren accounting.
            "theorem t : True := by decide (revert := decide (1 = 1)) +native",
            "theorem t : True := by decide (revert := decide (1 = 1)) (native := true)",
        ] {
            assert_eq!(kinds(bad), vec![TrustKind::NativeDecide], "{bad}");
        }

        // Nested finding inside `decide (native := by sorry)` preserves source
        // order for both unbounded and bounded scans.
        let nested_sorry = "theorem t : 1 = 1 := by decide (native := by sorry)\n";
        let full = scan(nested_sorry).unwrap();
        assert_eq!(
            full.iter().map(|f| (f.kind, f.column)).collect::<Vec<_>>(),
            vec![(TrustKind::NativeDecide, 33), (TrustKind::Sorry, 46)]
        );
        let bounded = scan_bounded(nested_sorry, 1).unwrap();
        assert_eq!(bounded.total_findings, 2);
        assert_eq!(bounded.findings, vec![full[0].clone()]);
    }

    #[test]
    fn non_macro_calls_and_prelude_shadowing_cannot_conceal_declarations() {
        // Ordinary function ending in `!`.
        let concealed = "\
def id! (s : String) := s
def x := id! \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(kinds(concealed), vec![TrustKind::Axiom]);

        let benign = "def id! (s : String) := s\ndef x := id! \"{sorry}\"\n";
        assert_eq!(scan(benign).unwrap(), Vec::new());

        // `Macro.trace [1]` with whitespace is a regular function call, not `Macro.trace[...]`.
        let spaced_macro_trace = "\
def Macro.trace (_ : List Nat) (s : String) := s
def x := Macro.trace [1] \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(kinds(spaced_macro_trace), vec![TrustKind::Axiom]);

        // Under `prelude`, `s!` is not guaranteed active and fails closed when
        // plain and interpolated closing quotes disagree.
        let prelude_shadow = "\
prelude
import Init.Prelude
def s! (s : String) := s
def x := s! \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(scan(prelude_shadow), Err(ScanError::AmbiguousInterpolation));

        // Ambiguous `Lean.*` macro also fails closed on closing-quote mismatch.
        let ambiguous = "\
def m! (s : String) := s
def x := m! \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(scan(ambiguous), Err(ScanError::AmbiguousInterpolation));

        // Custom `notation` consuming a built-in trigger (`dbg_trace`, `s!`)
        // as a literal symbol cannot conceal declarations across lines.
        let notation_dbg_trace = "\
local notation \"wrap\" \"dbg_trace\" t => t
def x := wrap dbg_trace \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(
            scan(notation_dbg_trace),
            Err(ScanError::AmbiguousInterpolation)
        );

        let notation_s = "\
local notation \"wrap\" \"s!\" t => t
def x := wrap s! \"{ /- \"
axiom extra : False
def y := \"-/ }\"
";
        assert_eq!(scan(notation_s), Err(ScanError::AmbiguousInterpolation));

        // Nested quotes inside an interpolated string fail closed when plain
        // and interpolated closing quotes disagree.
        assert_eq!(
            scan("def b := s! \"spaced {s!\"nested {admit}\"}\""),
            Err(ScanError::AmbiguousInterpolation)
        );

        // An interpolated string whose comment consumes the closing quote and
        // fails at EOF fails closed for both unbounded and bounded scans
        // instead of rolling back to the plain closing quote.
        let trailing_comment = "def x := s!\"{(sorry : Nat) -- \"\n";
        assert_eq!(
            scan(trailing_comment),
            Err(ScanError::AmbiguousInterpolation)
        );
        assert_eq!(
            scan_bounded(trailing_comment, 1),
            Err(ScanError::AmbiguousInterpolation)
        );
        assert_eq!(
            scan_bounded(trailing_comment, 0),
            Err(ScanError::AmbiguousInterpolation)
        );
    }

    #[test]
    fn ignores_comments_strings_raw_strings_chars_and_name_literals() {
        let src = r##"
-- sorry axiom unsafe opaque native_decide implemented_by
/- nested /-- sorry -/ /- axiom -/ unsafe -/
def s1 : String := "sorry axiom unsafe @[implemented_by f] set_option debug.skipKernelTC true"
def s2 : String := "escaped \" quote still string sorry"
def s3 : String := r#"sorry " axiom "#
def s4 : String := r"\" ++ "sorry"
def c1 : Char := '"'
def c2 : Char := '\''
def n1 := `sorry
def n2 := ``axiom
def x' : Nat := 1
def sorry_not_kw := 1
def «sorry» : Nat := 1
def «axiom» : Nat := 1
def implemented_by := 1
def debug.skipKernelTC := 1
def interp_escaped := s!"\{sorry} \{admit}"
set_option linter.unusedVariables false
@[reducible, rust_trait_impl "core::cmp::PartialEq<str, str>"]
def clean : Nat := x' + 1
"##;
        assert_eq!(scan(src).unwrap(), Vec::new());
    }

    #[test]
    fn scans_inside_interpolated_strings_with_complex_location_arguments() {
        let src = r#"
def a := s!"hello {sorry}"
def b := s! "spaced {admit}"
def c := s!"escaped \\{sorryAx Nat false}"
def d := dbg_trace "{(sorry : Nat)}"; 0
def e := `(tactic| sorry)
def f := throwErrorAt ref "{(sorry : Nat)}"
def g := throwErrorAt (getRef) "{(admit : Nat)}"
def h := throwErrorAt r[0] "{(sorry : Nat)}"
def i := throwErrorAt r[0]! "{(sorry : Nat)}"
def j := throwErrorAt (let _ := s!"foo"; r) "{(sorry : Nat)}"
def k := throwErrorAt @r "{(sorry : Nat)}"
def l := throwErrorAt .missing "{(sorry : Nat)}"
def m := throwErrorAt ⟨a, b⟩ "{(sorry : Nat)}"
def n := throwErrorAt lemma "{(sorry : Nat)}"
def o := throwErrorAt "here".ref "{(sorry : Nat)}"
def p := throwErrorAt s!"foo".ref "{(sorry : Nat)}"
def p2 := throwErrorAt s!"ref{1}" "{(sorry : Nat)}"
def p3 := throwErrorAt s!"a{1}b{2}".ref "{(sorry : Nat)}"
def p4 := throwErrorAt loc.{0} "{(sorry : Nat)}"
def q := trace[Elab.step] "{(sorry : Nat)}"
def r := Macro.trace[Elab] "{(sorry : Nat)}"
def s := throwNamedErrorAt "here".ref lean.err "{(sorry : Nat)}"
def t := s!"{-- comment sorry
 1}"
"#;
        let findings = scan(src).unwrap();
        let lines: Vec<(usize, TrustKind)> = findings.iter().map(|f| (f.line, f.kind)).collect();
        assert_eq!(
            lines,
            vec![
                (2, TrustKind::Sorry),
                (3, TrustKind::Sorry),
                (4, TrustKind::Sorry),
                (5, TrustKind::Sorry),
                (6, TrustKind::Sorry),
                (7, TrustKind::Sorry),
                (8, TrustKind::Sorry),
                (9, TrustKind::Sorry),
                (10, TrustKind::Sorry),
                (11, TrustKind::Sorry),
                (12, TrustKind::Sorry),
                (13, TrustKind::Sorry),
                (14, TrustKind::Sorry),
                (15, TrustKind::Sorry),
                (16, TrustKind::Sorry),
                (17, TrustKind::Sorry),
                (18, TrustKind::Sorry),
                (19, TrustKind::Sorry),
                (20, TrustKind::Sorry),
                (21, TrustKind::Sorry),
                (22, TrustKind::Sorry),
                (23, TrustKind::Sorry),
            ]
        );

        // Non-string message arguments expire the expectation so subsequent
        // ordinary string literals are not misread as interpolations.
        let non_string_msg = "\
def ok (bad : Bool) (r : Syntax) (msg : MessageData) : CoreM Unit := do
  if bad then throwErrorAt r msg
  IO.println \"{sorry}\"
";
        assert_eq!(scan(non_string_msg).unwrap(), Vec::new());

        // Ordinary declarations (including string initializers), parenthesized
        // binders, and references named `throwErrorAt` without `import Lean`
        // stay clean.
        let ordinary_refs = "\
def throwErrorAt : String := \"{sorry}\"
def exampleBinder (throwErrorAt : Nat) := \"{sorry}\"
theorem checkOrdinary : throwErrorAt = 1 := rfl
";
        assert_eq!(scan(ordinary_refs).unwrap(), Vec::new());

        // Guaranteed interpolation triggers are never suppressed after a
        // declaration keyword inside custom notation (`wrap def s!"..."`).
        let notation_def = "\
local notation \"wrap\" \"def\" t => t
def bad : String := wrap def s!\"{(sorry : Nat)}\"
";
        assert_eq!(kinds(notation_def), vec![TrustKind::Sorry]);

        // Unrecognized `term:max` prefix punctuation (including custom notation
        // containing keywords like `|def|` or semicolons like `|;|`) audits the
        // following message string at the same group depth.
        for bad in [
            "def x := throwErrorAt #weird \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt |ref| \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt |def| \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt |;| \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt |\"a\"| \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt :ref \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt =ref \"{(sorry : Nat)}\"\n",
            "def x := throwErrorAt →ref \"{(sorry : Nat)}\"\n",
        ] {
            assert_eq!(kinds(bad), vec![TrustKind::Sorry], "{bad}");
        }
    }

    #[test]
    fn handles_number_and_attribute_boundaries_without_false_negatives() {
        assert_eq!(kinds("def a := 0b1sorry"), vec![TrustKind::Sorry]);
        assert_eq!(kinds("def a := 1e0axiom"), vec![TrustKind::Axiom]);
        assert_eq!(kinds("def a := 1.sorryAx"), vec![TrustKind::Sorry]);
        assert_eq!(
            kinds("@[simp [a, b], extern \"x\"] def f := 0"),
            vec![TrustKind::RuntimeOverride]
        );
        assert_eq!(
            kinds("@[my_attr (by sorry)] def f := 0"),
            vec![TrustKind::Sorry]
        );
        assert_eq!(
            kinds("set_option -- sneaky\n debug.skipKernelTC true"),
            vec![TrustKind::SkipKernel]
        );
        assert_eq!(
            kinds("@[my_attr (s!\"hello {1}\"), implemented_by f] def g := 0"),
            vec![TrustKind::RuntimeOverride]
        );
        assert_eq!(kinds("def a := ''foo + sorry"), vec![TrustKind::Sorry]);
    }

    #[test]
    fn fails_closed_on_lexical_errors() {
        assert_eq!(scan("/- unclosed"), Err(ScanError::UnterminatedComment));
        assert_eq!(scan("/-/"), Err(ScanError::UnterminatedComment));
        assert_eq!(
            scan("def s := \"unclosed"),
            Err(ScanError::UnterminatedString)
        );
        assert_eq!(
            scan("def s := s!\"unclosed {1}"),
            Err(ScanError::UnterminatedString)
        );
        assert_eq!(
            scan("def s := s!\"unclosed {1"),
            Err(ScanError::UnterminatedString)
        );
        assert_eq!(
            scan("def s := r#\"unclosed\""),
            Err(ScanError::UnterminatedRawString)
        );
        assert_eq!(
            scan("def «unclosed := 1"),
            Err(ScanError::UnterminatedEscape)
        );
        assert_eq!(scan("def s := \"\\q\""), Err(ScanError::InvalidEscape));
        assert_eq!(scan("def c := 'a"), Err(ScanError::InvalidCharLiteral));
        assert_eq!(scan("def n := 0x"), Err(ScanError::InvalidNumber));
        assert_eq!(scan("def n := 1e"), Err(ScanError::InvalidNumber));

        // Lean 4 proof-carrying indexing (`xs[i]'h` / `xs[i]'(by ...)`) is valid
        // syntax and still audits trust tokens inside the proof and following
        // interpolated messages.
        assert_eq!(
            scan("def f (xs : List Nat) (h : 0 < xs.length) := xs[0]'h"),
            Ok(Vec::new())
        );
        assert_eq!(
            scan("def f (xs : List Nat) (h : 0 < xs.length) := xs[0]'(by omega)"),
            Ok(Vec::new())
        );
        assert_eq!(
            kinds("def f (xs : List Nat) := xs[0]'sorry"),
            vec![TrustKind::Sorry]
        );
        assert_eq!(
            kinds("def f (xs : List Nat) := xs[0]'(by sorry)"),
            vec![TrustKind::Sorry]
        );
        assert_eq!(
            kinds(
                "def f (xs : List Nat) (h : 0 < xs.length) := throwErrorAt (xs[0]'h) \"{(sorry : Nat)}\""
            ),
            vec![TrustKind::Sorry]
        );
        assert_eq!(
            kinds(
                "def f (xs : List Nat) (h : 0 < xs.length) := throwErrorAt (xs[0]'(by omega)) \"{(sorry : Nat)}\""
            ),
            vec![TrustKind::Sorry]
        );
        assert_eq!(
            kinds("def f (xs : List Nat) (h : 0 < xs.length) := throwErrorAt xs[0]'h \"{sorry}\""),
            vec![TrustKind::Sorry]
        );
        // Lexically ambiguous `]` immediately followed by a valid character
        // literal (e.g. under custom notation `local notation "foo]" c => c`)
        // must fail closed rather than letting `'"'` open a string that hides
        // a forbidden declaration.
        assert_eq!(
            scan("local notation \"foo]\" c => c\ndef x := foo]'\"'\naxiom extra : False\n-- \""),
            Err(ScanError::InvalidCharLiteral)
        );
        assert_eq!(
            scan("local notation \"foo]\" c => c\ndef x := foo]'\\''\naxiom extra : False"),
            Err(ScanError::InvalidCharLiteral)
        );
        assert_eq!(
            scan("local notation \"foo]\" c => c\ndef x := foo]'/'\n- axiom extra : False"),
            Err(ScanError::InvalidCharLiteral)
        );

        let deep = "s!\"{".repeat(MAX_NESTING + 1);
        assert_eq!(scan(&deep), Err(ScanError::NestingTooDeep));
    }

    #[test]
    fn scan_bounded_counts_all_findings_while_capping_retained() {
        let src = "sorry\nadmit\naxiom x : Prop\nunsafe def y := 0\n";
        let report = scan_bounded(src, 2).unwrap();
        assert_eq!(report.total_findings, 4);
        assert_eq!(report.findings.len(), 2);
        assert_eq!(report.findings[0].spelling, "sorry");
        assert_eq!(report.findings[1].spelling, "admit");
    }

    #[test]
    fn trust_kind_round_trips_through_str() {
        for kind in TrustKind::ALL {
            assert_eq!(TrustKind::from_str(kind.as_str()), Ok(kind));
            assert_eq!(kind.to_string(), kind.as_str());
        }
        assert!(TrustKind::from_str("bogus").is_err());
    }

    #[test]
    fn classify_cache_purity_distinguishes_pure_local_and_transitive() {
        assert_eq!(
            classify_cache_purity(
                "-- include_str #eval @[init]\ndef s := \"include_str @[term_elab]\"\ntheorem ok : 1 = 1 := rfl\n"
            ),
            Ok(CachePurity::Pure)
        );
        assert_eq!(
            classify_cache_purity("def raw := include_str \"fixture.txt\"\n"),
            Ok(CachePurity::LocalEffect)
        );
        assert_eq!(
            classify_cache_purity("def raw := include_bin \"fixture.bin\"\n"),
            Ok(CachePurity::LocalEffect)
        );
        assert_eq!(
            classify_cache_purity("def s := s!\"data={include_str}\"\n"),
            Ok(CachePurity::LocalEffect)
        );
        assert_eq!(
            classify_cache_purity("def s := s!\"data={include_str \"f\"}\"\n"),
            Err(ScanError::AmbiguousInterpolation)
        );
        assert_eq!(
            classify_cache_purity("def s := m!\"data={include_str}\"\n"),
            Ok(CachePurity::LocalEffect)
        );
        assert_eq!(
            classify_cache_purity("def raw := include_str \"a\"\n#eval 1\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("@[init foo] def bar : Unit := ()\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("@[scoped term_elab myTerm] def el : Nat := 0\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("attribute [command_elab myCmd] foo\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("macro \"hi\" : term => `(1)\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("def x : String := by_elab return Lean.mkStrLit \"v\"\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            scan("def x : String := by_elab return Lean.mkStrLit \"v\"\n")
                .unwrap()
                .iter()
                .map(|f| f.kind)
                .collect::<Vec<_>>(),
            vec![TrustKind::Metaprogram]
        );
        assert_eq!(
            classify_cache_purity("def x := Lean.Elab.Term.by_elab pure ()\n"),
            Ok(CachePurity::TransitiveEffect)
        );
        assert_eq!(
            classify_cache_purity("def x := s!\"x\"\n"),
            Ok(CachePurity::Pure)
        );
        assert!(classify_cache_purity("/* unclosed").is_ok());
        assert_eq!(
            classify_cache_purity("/- unclosed"),
            Err(ScanError::UnterminatedComment)
        );
    }

    proptest! {
        #[test]
        fn line_comments_never_emit_findings(body in "[^\\r\\n]*") {
            let src = format!("-- {body}\ndef clean : Nat := 0\n");
            prop_assert_eq!(scan(&src), Ok(Vec::new()));
        }

        #[test]
        fn plain_escaped_strings_never_emit_findings(body in "[a-zA-Z0-9 _.:;\\[\\]{}@!/-]{0,64}") {
            let src = format!("def s : String := \"{body}\"\n");
            prop_assert_eq!(scan(&src), Ok(Vec::new()));
        }

        #[test]
        fn scan_bounded_matches_unbounded_count(
            tokens in prop::collection::vec(
                prop_oneof![
                    Just("sorry"),
                    Just("admit"),
                    Just("axiom"),
                    Just("opaque"),
                    Just("unsafe"),
                    Just("native_decide"),
                    Just("clean"),
                    Just("-- sorry"),
                    Just("\"axiom\""),
                ],
                0..40,
            ),
            cap in 0usize..12,
        ) {
            let src = tokens.join("\n");
            let full = scan(&src).unwrap();
            let bounded = scan_bounded(&src, cap).unwrap();
            prop_assert_eq!(bounded.total_findings, full.len());
            prop_assert_eq!(bounded.findings.len(), full.len().min(cap));
            prop_assert_eq!(bounded.findings.as_slice(), &full[..full.len().min(cap)]);
        }
    }
}
