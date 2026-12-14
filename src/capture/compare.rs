//! Layout-preserving Lean 4 comparison for `compare_to` capture targets.
//!
//! When a direct capture (for example `navier_arith::unit_sign::kernel::*`)
//! is compared against a shorter leaf capture (`navier::kernel::*`), Aeneas's
//! 80-column pretty-printer may wrap lines differently solely because the
//! qualified module prefix is longer. This module compares the comment-preserving,
//! indentation-layout-preserving token streams of `Types.lean` and `Funs.lean`
//! after rewriting only the declared namespace, import path, crate header,
//! doc-comment crate/module prefix, and Lean module prefix.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

use sha2::{Digest, Sha256};

use super::CaptureError;
use super::manifest::CaptureSpec;

fn raw_opener(src: &str) -> Option<&str> {
    let rest = src.strip_prefix('r')?;
    let after = rest.trim_start_matches('#');
    after
        .starts_with('"')
        .then(|| &rest[..rest.len() - after.len()])
}

const MAX_LEAN_LAYOUT_TOKENS: usize = 2_000_000;
const MAX_LEAN_LAYOUT_DEPTH: usize = 4_096;
const MAX_LEAN_BLOCK_COMMENT_BYTES: usize = 1_048_576;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeanLayoutToken<'a> {
    LineComment(&'a str),
    BlockComment(&'a str),
    Literal(&'a str),
    Code(&'a str),
    BlockStart,
    StmtSep,
    BlockEnd,
    TopSep,
}

#[derive(Clone, Copy, Debug)]
struct DelimFrame {
    base_indent_len: usize,
    in_do: bool,
}

/// Compares generated split `{Types,Funs}.lean` files against a `compare_to`
/// target's committed Lean files using normalized layout-preserving digests.
///
/// # Errors
/// Returns [`CaptureError`] if files are missing, invalid UTF-8, violate lexer
/// caps, or diverge in normalized layout tokens.
pub(super) fn compare_split_outputs(
    repo_root: &Path,
    spec: &CaptureSpec,
    target: &CaptureSpec,
    generated: &BTreeMap<String, Vec<u8>>,
) -> Result<(), CaptureError> {
    let target_dir = repo_root.join("proofs").join(&target.subdir);
    let src_mod = common_start_module_prefix(&spec.start_from);
    let dst_mod = common_start_module_prefix(&target.start_from);
    let rewrite = RewritePlan {
        src_namespace: &spec.namespace,
        dst_namespace: &target.namespace,
        src_import: format!("{}.Types", spec.subdir.replace('/', ".")),
        dst_import: format!("{}.Types", target.subdir.replace('/', ".")),
        src_crate_hdr: format!("-- [{}]:", spec.crate_name),
        dst_crate_hdr: format!("-- [{}]:", target.crate_name),
        src_rust_doc: if src_mod.is_empty() || dst_mod.is_empty() {
            String::new()
        } else {
            format!("[{}::{}::", spec.crate_name, src_mod.join("::"))
        },
        dst_rust_doc: if src_mod.is_empty() || dst_mod.is_empty() {
            String::new()
        } else {
            format!("[{}::{}::", target.crate_name, dst_mod.join("::"))
        },
        src_lean_mod: if src_mod.is_empty() || dst_mod.is_empty() {
            String::new()
        } else {
            format!("{}.", src_mod.join("."))
        },
        dst_lean_mod: if src_mod.is_empty() || dst_mod.is_empty() {
            String::new()
        } else {
            format!("{}.", dst_mod.join("."))
        },
    };

    for filename in ["Types.lean", "Funs.lean"] {
        let gen_bytes = generated
            .get(filename)
            .ok_or_else(|| CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: format!("missing generated {filename}"),
            })?;
        let target_path = target_dir.join(filename);
        let target_bytes = fs::read(&target_path).map_err(|e| {
            CaptureError::io(
                format!("cannot read compare_to file {}", target_path.display()),
                e,
            )
        })?;
        let gen_digest = normalized_lean_digest(gen_bytes, Path::new(filename), Some(&rewrite))?;
        let target_digest = normalized_lean_digest(&target_bytes, &target_path, None)?;
        if gen_digest != target_digest {
            return Err(CaptureError::CheckFailed {
                capture: spec.name.clone(),
                detail: format!(
                    "{filename} does not match compare_to target `{}` at {}",
                    target.name,
                    target_path.display()
                ),
            });
        }
    }
    Ok(())
}

struct RewritePlan<'a> {
    src_namespace: &'a str,
    dst_namespace: &'a str,
    src_import: String,
    dst_import: String,
    src_crate_hdr: String,
    dst_crate_hdr: String,
    src_rust_doc: String,
    dst_rust_doc: String,
    src_lean_mod: String,
    dst_lean_mod: String,
}

/// Computes a comment-preserving, indentation-layout-preserving SHA-256 digest
/// of Lean 4 source bytes.
pub(super) fn lean_layout_digest(bytes: &[u8], label: &Path) -> Result<[u8; 32], CaptureError> {
    normalized_lean_digest(bytes, label, None)
}

fn normalized_lean_digest(
    bytes: &[u8],
    label: &Path,
    rewrite: Option<&RewritePlan<'_>>,
) -> Result<[u8; 32], CaptureError> {
    let text = std::str::from_utf8(bytes).map_err(|e| {
        CaptureError::io(
            format!("Lean artifact {} is not valid UTF-8", label.display()),
            io::Error::new(io::ErrorKind::InvalidData, e),
        )
    })?;
    let mut hasher = Sha256::new();
    let mut rewrite_next_ns = false;
    let mut rewrite_next_import = false;
    stream_lean_layout_tokens(text, label, MAX_LEAN_LAYOUT_TOKENS, |tok| {
        let Some(plan) = rewrite else {
            hash_lean_layout_token(&mut hasher, tok);
            return;
        };
        let cur_ns = rewrite_next_ns;
        let cur_import = rewrite_next_import;
        rewrite_next_ns = false;
        rewrite_next_import = false;
        match tok {
            LeanLayoutToken::LineComment(s) => {
                if let Some(rest) = s.strip_prefix(&plan.src_crate_hdr) {
                    let rewritten_len = plan.dst_crate_hdr.len() + rest.len();
                    hasher.update([1u8]);
                    hasher.update((rewritten_len as u64).to_le_bytes());
                    hasher.update(plan.dst_crate_hdr.as_bytes());
                    hasher.update(rest.as_bytes());
                } else {
                    hash_lean_layout_token(&mut hasher, LeanLayoutToken::LineComment(s));
                }
            }
            LeanLayoutToken::BlockComment(s) => {
                if !plan.src_rust_doc.is_empty() && s.contains(&plan.src_rust_doc) {
                    let replaced = s.replace(&plan.src_rust_doc, &plan.dst_rust_doc);
                    hash_lean_layout_token(&mut hasher, LeanLayoutToken::BlockComment(&replaced));
                } else {
                    hash_lean_layout_token(&mut hasher, LeanLayoutToken::BlockComment(s));
                }
            }
            LeanLayoutToken::Code(word) => {
                let effective = if cur_ns && word == plan.src_namespace {
                    plan.dst_namespace
                } else if cur_import && word == plan.src_import {
                    plan.dst_import.as_str()
                } else {
                    word
                };
                let rewritten =
                    rewrite_lean_module_prefix(effective, &plan.src_lean_mod, &plan.dst_lean_mod);
                if rewritten == "namespace" || rewritten == "end" {
                    rewrite_next_ns = true;
                } else if rewritten == "import" {
                    rewrite_next_import = true;
                }
                hash_lean_layout_token(&mut hasher, LeanLayoutToken::Code(&rewritten));
            }
            other => hash_lean_layout_token(&mut hasher, other),
        }
    })?;
    Ok(hasher.finalize().into())
}

fn hash_lean_layout_token(hasher: &mut Sha256, tok: LeanLayoutToken<'_>) {
    match tok {
        LeanLayoutToken::LineComment(s) => {
            hasher.update([1u8]);
            hasher.update((s.len() as u64).to_le_bytes());
            hasher.update(s.as_bytes());
        }
        LeanLayoutToken::BlockComment(s) => {
            hasher.update([2u8]);
            hasher.update((s.len() as u64).to_le_bytes());
            hasher.update(s.as_bytes());
        }
        LeanLayoutToken::Literal(s) => {
            hasher.update([3u8]);
            hasher.update((s.len() as u64).to_le_bytes());
            hasher.update(s.as_bytes());
        }
        LeanLayoutToken::Code(s) => {
            hasher.update([4u8]);
            hasher.update((s.len() as u64).to_le_bytes());
            hasher.update(s.as_bytes());
        }
        LeanLayoutToken::BlockStart => hasher.update([5u8]),
        LeanLayoutToken::StmtSep => hasher.update([6u8]),
        LeanLayoutToken::BlockEnd => hasher.update([7u8]),
        LeanLayoutToken::TopSep => hasher.update([8u8]),
    }
}

struct LeanLayoutEmitter<'a, F> {
    label: &'a Path,
    max_tokens: usize,
    token_count: usize,
    last_was_top_sep: bool,
    recent_attr_open: [bool; 6],
    recent_attr_cursor: usize,
    emit_cb: F,
}

impl<'a, F: FnMut(LeanLayoutToken<'_>)> LeanLayoutEmitter<'a, F> {
    fn new(label: &'a Path, max_tokens: usize, emit_cb: F) -> Self {
        Self {
            label,
            max_tokens,
            token_count: 0,
            last_was_top_sep: false,
            recent_attr_open: [false; 6],
            recent_attr_cursor: 0,
            emit_cb,
        }
    }

    fn push(&mut self, tok: LeanLayoutToken<'_>) -> Result<(), CaptureError> {
        if self.token_count >= self.max_tokens {
            return Err(CaptureError::io(
                format!(
                    "Lean artifact {} exceeded maximum token cap of {}",
                    self.label.display(),
                    self.max_tokens
                ),
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Lean artifact exceeded maximum token cap",
                ),
            ));
        }
        self.token_count += 1;
        self.last_was_top_sep = matches!(tok, LeanLayoutToken::TopSep);
        self.recent_attr_open[self.recent_attr_cursor] =
            matches!(tok, LeanLayoutToken::Code(w) if w.starts_with("@["));
        self.recent_attr_cursor = (self.recent_attr_cursor + 1) % self.recent_attr_open.len();
        (self.emit_cb)(tok);
        Ok(())
    }

    fn close_blocks_to(
        &mut self,
        c: usize,
        stack: &mut Vec<usize>,
        after_attr: &mut bool,
    ) -> Result<(), CaptureError> {
        while stack.len() > 1 && c < *stack.last().unwrap_or(&0) {
            stack.pop();
            self.push(LeanLayoutToken::BlockEnd)?;
        }
        if stack.len() > 1 && c == *stack.last().unwrap_or(&0) {
            self.push(LeanLayoutToken::StmtSep)?;
        } else if c == 0
            && stack.len() == 1
            && self.token_count > 0
            && !self.last_was_top_sep
            && !*after_attr
        {
            self.push(LeanLayoutToken::TopSep)?;
        }
        *after_attr = false;
        Ok(())
    }

    fn has_recent_attr_open(&self) -> bool {
        self.recent_attr_open.iter().any(|&b| b)
    }
}

fn stream_lean_layout_tokens<F>(
    src: &str,
    label: &Path,
    max_tokens: usize,
    emit_cb: F,
) -> Result<(), CaptureError>
where
    F: FnMut(LeanLayoutToken<'_>),
{
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut col = 0usize;
    let mut line_start = true;
    let mut stack: Vec<usize> = vec![0];
    let mut delim_stack: Vec<DelimFrame> = Vec::new();
    enum PendingBlock {
        Branch,
        Sequence,
    }
    let mut pending = None;
    let mut after_attr = false;
    let mut emitter = LeanLayoutEmitter::new(label, max_tokens, emit_cb);
    let mut block_comment_buf = String::new();

    while i < n {
        let ch = src[i..].chars().next().expect("valid UTF-8 slice");
        let ch_len = ch.len_utf8();
        if ch == '\n' {
            i += 1;
            col = 0;
            line_start = true;
            continue;
        }
        if ch == ' ' || ch == '\t' || ch == '\r' {
            i += 1;
            col += 1;
            continue;
        }
        if ch.is_whitespace() || ch.is_control() {
            return Err(CaptureError::io(
                format!(
                    "disallowed non-ASCII whitespace or control character U+{:04X} in {}",
                    ch as u32,
                    label.display()
                ),
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "disallowed whitespace or control character in Lean source",
                ),
            ));
        }
        if ch == '-' && i + 1 < n && bytes[i + 1] == b'-' {
            let start = i;
            while i < n && bytes[i] != b'\n' {
                let c = src[i..].chars().next().expect("utf8");
                i += c.len_utf8();
            }
            emitter.push(LeanLayoutToken::LineComment(src[start..i].trim()))?;
            continue;
        }
        if ch == '/' && i + 1 < n && bytes[i + 1] == b'-' {
            let start = i;
            let mut depth = 1usize;
            i += 2;
            col += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if bytes[i] == b'-' && i + 1 < n && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else if bytes[i] == b'\n' {
                    i += 1;
                    col = 0;
                } else {
                    let c = src[i..].chars().next().expect("utf8");
                    i += c.len_utf8();
                    col += 1;
                }
            }
            if depth != 0 {
                return Err(CaptureError::io(
                    format!("unclosed Lean block comment in {}", label.display()),
                    io::Error::new(io::ErrorKind::InvalidData, "unclosed block comment"),
                ));
            }
            if i - start > MAX_LEAN_BLOCK_COMMENT_BYTES {
                return Err(CaptureError::io(
                    format!(
                        "Lean block comment in {} exceeded cap of {MAX_LEAN_BLOCK_COMMENT_BYTES} bytes",
                        label.display()
                    ),
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Lean block comment exceeded size cap",
                    ),
                ));
            }
            block_comment_buf.clear();
            for (idx, part) in src[start..i].split_whitespace().enumerate() {
                if idx > 0 {
                    block_comment_buf.push(' ');
                }
                block_comment_buf.push_str(part);
            }
            emitter.push(LeanLayoutToken::BlockComment(block_comment_buf.as_str()))?;
            line_start = false;
            continue;
        }

        let tok_col = col;
        let layout_active = delim_stack.last().is_none_or(|f| f.in_do);
        if layout_active {
            let min_stack_len = delim_stack.last().map_or(1, |f| f.base_indent_len);
            // In "then do", rewriting the condition can move "do" across
            // the action column. Only the first action sets the sequence
            // column. An ordinary inline branch body sets its own column.
            let opens_block = match pending.take() {
                Some(PendingBlock::Branch) if !line_start => !standalone_do(&src[i..]),
                Some(_) => true,
                None => false,
            };
            if opens_block {
                while stack.len() > min_stack_len && tok_col < *stack.last().unwrap_or(&0) {
                    stack.pop();
                    emitter.push(LeanLayoutToken::BlockEnd)?;
                }
                if tok_col > *stack.last().unwrap_or(&0) {
                    if stack.len() >= MAX_LEAN_LAYOUT_DEPTH {
                        return Err(CaptureError::io(
                            format!(
                                "Lean indentation depth in {} exceeded cap of {MAX_LEAN_LAYOUT_DEPTH}",
                                label.display()
                            ),
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                "Lean indentation depth exceeded cap",
                            ),
                        ));
                    }
                    stack.push(tok_col);
                    emitter.push(LeanLayoutToken::BlockStart)?;
                } else if stack.len() > min_stack_len && tok_col == *stack.last().unwrap_or(&0) {
                    emitter.push(LeanLayoutToken::StmtSep)?;
                } else if delim_stack.is_empty() {
                    emitter.close_blocks_to(tok_col, &mut stack, &mut after_attr)?;
                }
            } else if line_start {
                if delim_stack.is_empty() {
                    emitter.close_blocks_to(tok_col, &mut stack, &mut after_attr)?;
                } else {
                    while stack.len() > min_stack_len && tok_col < *stack.last().unwrap_or(&0) {
                        stack.pop();
                        emitter.push(LeanLayoutToken::BlockEnd)?;
                    }
                    if stack.len() > min_stack_len && tok_col == *stack.last().unwrap_or(&0) {
                        emitter.push(LeanLayoutToken::StmtSep)?;
                    }
                }
            }
        }
        line_start = false;
        after_attr = false;

        if let Some(hashes) = raw_opener(&src[i..]) {
            let start = i;
            i += 2 + hashes.len();
            let end = format!("\"{hashes}");
            let Some((_, rest)) = src[i..].split_once(&end) else {
                return Err(CaptureError::io(
                    format!("unterminated Lean raw string in {}", label.display()),
                    io::Error::new(io::ErrorKind::InvalidData, "missing raw string terminator"),
                ));
            };
            i = n - rest.len();
            let literal = &src[start..i];
            col = match literal.rsplit_once('\n') {
                Some((_, tail)) => tail.chars().count(),
                None => col + literal.chars().count(),
            };
            emitter.push(LeanLayoutToken::Literal(literal))?;
            continue;
        }
        if ch == '«' {
            let start = i;
            let (_, rest) = src[i..].split_once('»').ok_or_else(|| {
                CaptureError::io(
                    format!(
                        "unterminated escaped Lean identifier in {}",
                        label.display()
                    ),
                    io::Error::new(io::ErrorKind::InvalidData, "missing closing guillemet"),
                )
            })?;
            i = n - rest.len();
            let name = &src[start..i];
            if name.contains(['\n', '\r']) {
                return Err(CaptureError::io(
                    format!("multiline identifier in {}", label.display()),
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        "unsupported multiline identifier",
                    ),
                ));
            }
            col += name.chars().count();
            emitter.push(LeanLayoutToken::Literal(name))?;
            continue;
        }
        if ch == '"' || ch == '\'' {
            let quote = ch;
            let start = i;
            i += ch_len;
            col += 1;
            let mut closed = false;
            while i < n {
                let c = src[i..].chars().next().expect("utf8");
                let cl = c.len_utf8();
                if c == '\\' && i + cl < n {
                    i += cl;
                    col += 1;
                    let esc = src[i..].chars().next().expect("utf8");
                    i += esc.len_utf8();
                    col += 1;
                } else if c == quote {
                    i += cl;
                    col += 1;
                    closed = true;
                    break;
                } else {
                    i += cl;
                    if c == '\n' {
                        col = 0;
                    } else {
                        col += 1;
                    }
                }
            }
            if !closed {
                return Err(CaptureError::io(
                    format!("unterminated Lean literal in {}", label.display()),
                    io::Error::new(io::ErrorKind::InvalidData, "unterminated literal"),
                ));
            }
            emitter.push(LeanLayoutToken::Literal(&src[start..i]))?;
            continue;
        }

        let start = i;
        let mut prev_is_ident = false;
        while i < n {
            let c = src[i..].chars().next().expect("utf8");
            if c == 'r' && !prev_is_ident && raw_opener(&src[i..]).is_some() {
                break;
            }
            if c.is_whitespace() || c.is_control() || matches!(c, '"' | '«') {
                break;
            }
            if c == '\'' && !prev_is_ident {
                break;
            }
            if c == '-' && i + 1 < n && bytes[i + 1] == b'-' {
                break;
            }
            if c == '/' && i + 1 < n && bytes[i + 1] == b'-' {
                break;
            }
            prev_is_ident = c.is_alphanumeric() || c == '_' || c == '\'';
            i += c.len_utf8();
            col += 1;
        }
        if i == start {
            return Err(CaptureError::io(
                format!(
                    "unexpected Lean tokenizer boundary at byte {start} in {}",
                    label.display()
                ),
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "unexpected tokenizer boundary in Lean source",
                ),
            ));
        }
        let word = &src[start..i];
        emitter.push(LeanLayoutToken::Code(word))?;

        let mut word_offset = 0usize;
        for c in word.chars() {
            if matches!(c, ')' | ']' | '}') {
                word_offset += c.len_utf8();
                if let Some(frame) = delim_stack.pop() {
                    while stack.len() > frame.base_indent_len {
                        stack.pop();
                        emitter.push(LeanLayoutToken::BlockEnd)?;
                    }
                    pending = None;
                }
            } else {
                break;
            }
        }
        for c in word[word_offset..].chars() {
            if matches!(c, '(' | '[' | '{') {
                word_offset += c.len_utf8();
                if delim_stack.len() >= MAX_LEAN_LAYOUT_DEPTH {
                    return Err(CaptureError::io(
                        format!(
                            "Lean delimiter depth in {} exceeded cap of {MAX_LEAN_LAYOUT_DEPTH}",
                            label.display()
                        ),
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Lean delimiter depth exceeded cap",
                        ),
                    ));
                }
                delim_stack.push(DelimFrame {
                    base_indent_len: stack.len(),
                    in_do: false,
                });
            } else {
                break;
            }
        }

        let core_and_rest = &word[word_offset..];
        let trailing_delim_pos = core_and_rest
            .find(['(', ')', '[', ']', '{', '}'])
            .unwrap_or(core_and_rest.len());
        let core = &core_and_rest[..trailing_delim_pos];
        let rest = &core_and_rest[trailing_delim_pos..];
        let closes_after_core = rest.chars().any(|c| matches!(c, ')' | ']' | '}'));

        if core == "do" && !closes_after_core {
            if let Some(frame) = delim_stack.last_mut() {
                frame.in_do = true;
            }
            pending = Some(PendingBlock::Sequence);
        } else if delim_stack.last().is_none_or(|f| f.in_do)
            && !closes_after_core
            && matches!(core, "then" | "else" | "=>" | "where")
        {
            pending = Some(PendingBlock::Branch);
        }

        for c in rest.chars() {
            match c {
                '(' | '[' | '{' => {
                    if delim_stack.len() >= MAX_LEAN_LAYOUT_DEPTH {
                        return Err(CaptureError::io(
                            format!(
                                "Lean delimiter depth in {} exceeded cap of {MAX_LEAN_LAYOUT_DEPTH}",
                                label.display()
                            ),
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                "Lean delimiter depth exceeded cap",
                            ),
                        ));
                    }
                    delim_stack.push(DelimFrame {
                        base_indent_len: stack.len(),
                        in_do: false,
                    });
                }
                ')' | ']' | '}' => {
                    if let Some(frame) = delim_stack.pop() {
                        while stack.len() > frame.base_indent_len {
                            stack.pop();
                            emitter.push(LeanLayoutToken::BlockEnd)?;
                        }
                        pending = None;
                    }
                }
                _ => {}
            }
        }

        if delim_stack.is_empty()
            && stack.len() == 1
            && word.ends_with(']')
            && emitter.has_recent_attr_open()
        {
            after_attr = true;
        }
    }

    while stack.len() > 1 {
        stack.pop();
        emitter.push(LeanLayoutToken::BlockEnd)?;
    }
    Ok(())
}

// Delimiters stay in the code token. An attached action such as
// do(f) therefore needs the ordinary branch column.
fn standalone_do(src: &str) -> bool {
    src.strip_prefix("do").is_some_and(|rest| {
        rest.is_empty()
            || rest.starts_with(char::is_whitespace)
            || rest.starts_with("--")
            || rest.starts_with("/-")
    })
}

fn is_lean_path_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '.' || c == '\''
}

fn rewrite_lean_module_prefix<'a>(word: &'a str, src_mod: &str, dst_mod: &str) -> Cow<'a, str> {
    if src_mod.is_empty() || !word.contains(src_mod) {
        return Cow::Borrowed(word);
    }
    let mut out: Option<String> = None;
    let mut last_copied = 0usize;
    let mut search_from = 0usize;
    while let Some(rel_pos) = word[search_from..].find(src_mod) {
        let pos = search_from + rel_pos;
        let prev_char = word[..pos].chars().next_back();
        if prev_char.is_none_or(|c| !is_lean_path_ident_char(c)) {
            let buf = out.get_or_insert_with(|| String::with_capacity(word.len()));
            buf.push_str(&word[last_copied..pos]);
            buf.push_str(dst_mod);
            last_copied = pos + src_mod.len();
            search_from = last_copied;
        } else {
            search_from = pos + 1;
            while search_from < word.len() && !word.is_char_boundary(search_from) {
                search_from += 1;
            }
        }
    }
    match out {
        Some(mut buf) => {
            buf.push_str(&word[last_copied..]);
            Cow::Owned(buf)
        }
        None => Cow::Borrowed(word),
    }
}

fn common_start_module_prefix(start_from: &[String]) -> Vec<&str> {
    let mut modules: Vec<Vec<&str>> = start_from
        .iter()
        .map(|path| {
            let parts: Vec<&str> = path.split("::").collect();
            let trimmed = match parts.first().copied() {
                Some("crate") => &parts[1..],
                _ => &parts[..],
            };
            if trimmed.len() > 1 {
                trimmed[..trimmed.len() - 1].to_vec()
            } else {
                Vec::new()
            }
        })
        .collect();
    let Some(first) = modules.pop() else {
        return Vec::new();
    };
    let mut prefix = first;
    for other in modules {
        let common = prefix
            .iter()
            .zip(other.iter())
            .take_while(|(a, b)| a == b)
            .count();
        prefix.truncate(common);
    }
    prefix
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_plan() -> RewritePlan<'static> {
        RewritePlan {
            src_namespace: "NavierArithDirect",
            dst_namespace: "NavierUnitSignCapture",
            src_import: "Navier.ArithDirect.Types".into(),
            dst_import: "Navier.UnitSignCapture.Types".into(),
            src_crate_hdr: "-- [navier_arith]:".into(),
            dst_crate_hdr: "-- [navier]:".into(),
            src_rust_doc: "[navier_arith::unit_sign::kernel::".into(),
            dst_rust_doc: "[navier::kernel::".into(),
            src_lean_mod: "unit_sign.kernel.".into(),
            dst_lean_mod: "kernel.".into(),
        }
    }

    #[test]
    fn raw_string_interior_is_literal_even_next_to_punctuation() {
        let digest = |s: &str| lean_layout_digest(s.as_bytes(), Path::new("Raw.lean"));
        for prefix in ["", "def x := ", "foo("] {
            let raw = format!(r###"{prefix}r#"a "b  c" d"#"###);
            assert_ne!(
                digest(&raw).unwrap(),
                digest(&raw.replace("  ", " ")).unwrap()
            );
        }
        assert!(digest(r###"r##"unterminated"#"###).is_err());
    }

    #[test]
    fn escaped_identifiers_preserve_every_space() {
        let digest =
            |name: &str| normalized_lean_digest(name.as_bytes(), Path::new("T.lean"), None);
        assert_ne!(
            digest("def A.«a b» := 0").unwrap(),
            digest("def A.«a  b» := 0").unwrap()
        );
        assert!(digest("def «unterminated").is_err());
    }

    #[test]
    fn line_wrapped_constructor_matches_single_line_target() {
        let direct = b"-- [navier_arith]: type definitions\nimport Navier.ArithDirect.Types\nnamespace NavierArithDirect\n/-- [navier_arith::unit_sign::kernel::Refusal] -/\ninductive unit_sign.kernel.Refusal where\n| ClaimShape :\n  unit_sign.kernel.Shape ->\n  unit_sign.kernel.Refusal\nend NavierArithDirect\n";
        let leaf = b"-- [navier]: type definitions\nimport Navier.UnitSignCapture.Types\nnamespace NavierUnitSignCapture\n/-- [navier::kernel::Refusal] -/\ninductive kernel.Refusal where\n| ClaimShape : kernel.Shape -> kernel.Refusal\nend NavierUnitSignCapture\n";

        let plan = test_plan();
        let d1 = normalized_lean_digest(direct, Path::new("Types.lean"), Some(&plan)).unwrap();
        let d2 = normalized_lean_digest(leaf, Path::new("Types.lean"), None).unwrap();
        assert_eq!(d1, d2);
    }

    #[test]
    fn unrelated_module_prefix_is_not_rewritten() {
        assert_eq!(
            rewrite_lean_module_prefix(
                "other_unit_sign.kernel.Foo",
                "unit_sign.kernel.",
                "kernel."
            ),
            "other_unit_sign.kernel.Foo"
        );
        assert_eq!(
            rewrite_lean_module_prefix("foo.unit_sign.kernel.Foo", "unit_sign.kernel.", "kernel."),
            "foo.unit_sign.kernel.Foo"
        );
        assert_eq!(
            rewrite_lean_module_prefix("(unit_sign.kernel.Foo)", "unit_sign.kernel.", "kernel."),
            "(kernel.Foo)"
        );
    }

    #[test]
    fn inline_do_is_independent_of_rewritten_condition_width() {
        let path = Path::new("Funs.lean");
        let plan = test_plan();
        for col in 4..=40 {
            let spaces = " ".repeat(col);
            let direct =
                format!("def demo := do\n  if unit_sign.kernel.c then do\n{spaces}f\n{spaces}x\n");
            let leaf = direct.replace("unit_sign.kernel.", "kernel.");
            let normalized = normalized_lean_digest(direct.as_bytes(), path, Some(&plan)).unwrap();
            assert_eq!(
                normalized,
                lean_layout_digest(leaf.as_bytes(), path).unwrap(),
                "column {col}"
            );
            let application = leaf.replace(&format!("f\n{spaces}x"), "f x");
            assert_ne!(
                normalized,
                lean_layout_digest(application.as_bytes(), path).unwrap(),
                "column {col}"
            );
        }
    }

    #[test]
    fn inline_branch_columns_distinguish_sequences_from_application() {
        let digest = |s: &str| lean_layout_digest(s.as_bytes(), Path::new("Funs.lean")).unwrap();
        for head in [
            "if c then",
            "if c then g else",
            "if c then do",
            "if c then g else do",
        ] {
            let start = format!("  {head} ");
            let aligned = " ".repeat(start.len());
            let sequence = format!("def demo := do\n{start}f\n{aligned}x\n");
            let application = format!("def demo := do\n{start}f x\n");
            assert_ne!(digest(&sequence), digest(&application), "{head}");
        }
    }

    #[test]
    fn attached_do_action_keeps_the_inline_branch_column() {
        let digest = |s: &str| lean_layout_digest(s.as_bytes(), Path::new("Funs.lean")).unwrap();
        for head in ["  if c then ", "  if c then g else "] {
            let aligned = " ".repeat(head.len());
            let sequence = format!("def demo := do\n{head}do(f)\n{aligned}x\n");
            let application = format!("def demo := do\n{head}do(f) x\n");
            assert_ne!(digest(&sequence), digest(&application), "{head}");
        }
    }

    #[test]
    fn nested_do_sequences_keep_statement_boundaries() {
        let digest = |s: &str| lean_layout_digest(s.as_bytes(), Path::new("Funs.lean")).unwrap();
        for head in [
            "if c then do",
            "if c then g else do",
            "if c then g else if d then do",
            "match c with | true => do",
        ] {
            let statements = format!("def f := do\n  {head}\n    f\n    x\n");
            let application = statements.replace("f\n    x", "f x");
            assert_ne!(digest(&statements), digest(&application), "{head}");
        }
    }

    #[test]
    fn do_block_indentation_change_changes_digest() {
        let a = b"def f := do\n  let x <- g\n  if x then\n    h1\n    h2\n  else\n    h3\n";
        let b = b"def f := do\n  let x <- g\n  if x then\n    h1\n  h2\n  else\n    h3\n";
        let da = normalized_lean_digest(a, Path::new("Funs.lean"), None).unwrap();
        let db = normalized_lean_digest(b, Path::new("Funs.lean"), None).unwrap();
        assert_ne!(da, db);
    }
}
