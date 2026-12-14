//! Untrusted text made safe to print: file names, spellings from a header,
//! keys and values from a Lake file or a policy.
//!
//! A quoted text shows a character raw only if it is ASCII graphic or a
//! space, or a non-ASCII letter or digit an identifier admits that is known
//! to print visibly ([`super::name`] keeps that set beside the identifier
//! classes, so the two cannot drift); every other character, and `\` and
//! `` ` `` themselves, is written `\u{...}` in hexadecimal. So a quoted text
//! is one line of visible characters that can neither break a diagnostic's
//! line, reach a terminal as a control sequence, hide a character, nor end a
//! `` ` ``-quoted spelling early; different texts quote differently; and it
//! is cut, so a diagnostic never copies a whole untrusted input.

use std::{fmt::Write as _, path::Path};

use super::name;

/// Longest spelling a refusal copies from untrusted text, in bytes.
pub const SPELLING: usize = 64;

/// Longest detail (a path, a parser message) a diagnostic copies, in bytes.
pub const DETAIL: usize = 1024;

/// Whether a quoted text shows `c` raw: ASCII graphic but `\` and `` ` ``,
/// a space, or [`name::visible`].
pub(super) fn raw(c: char) -> bool {
    (c.is_ascii_graphic() && c != '\\' && c != '`') || c == ' ' || name::visible(c)
}

/// At most `limit` bytes of `text`, as the module documentation renders it.
///
/// The text is cut at a character boundary and marked `…`, the one raw
/// character a quoted text holds outside that rendering: a `…` of the text
/// is escaped like any other. Texts of at most `limit` bytes quote
/// differently whenever they differ.
#[must_use]
pub fn quote(text: &str, limit: usize) -> String {
    let mut end = text.len().min(limit);
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    let mut quoted = String::with_capacity(end + 2);
    for c in text[..end].chars() {
        if raw(c) {
            quoted.push(c);
        } else {
            let _ = write!(quoted, "\\u{{{:x}}}", u32::from(c));
        }
    }
    if end < text.len() {
        quoted.push('…');
    }
    quoted
}

/// A path, quoted as [`quote`] does with the [`DETAIL`] limit. Only the
/// bytes that limit can keep are decoded, however long the path.
#[must_use]
pub fn path(path: &Path) -> String {
    let bytes = path.as_os_str().as_encoded_bytes();
    // A character is at most four bytes: past them, `quote` cuts and marks.
    let kept = &bytes[..bytes.len().min(DETAIL + 4)];
    quote(&String::from_utf8_lossy(kept), DETAIL)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    /// The text a quotation of at most its limit renders, or `None` when the
    /// rendering is not one: a raw character outside [`raw`], or an escape
    /// that is not `\u{hex}` of a scalar.
    fn unquote(quoted: &str) -> Option<String> {
        let mut text = String::new();
        let mut chars = quoted.chars();
        while let Some(c) = chars.next() {
            if c != '\\' {
                if !raw(c) {
                    return None;
                }
                text.push(c);
                continue;
            }
            if (chars.next(), chars.next()) != (Some('u'), Some('{')) {
                return None;
            }
            let hex: String = chars.by_ref().take_while(|&c| c != '}').collect();
            text.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
        }
        Some(text)
    }

    #[test]
    fn only_visible_characters_are_shown_raw() {
        assert_eq!(
            quote("a\\b`c\n\u{1b}[2J\u{202e} \u{e0001}", 64),
            "a\\u{5c}b\\u{60}c\\u{a}\\u{1b}[2J\\u{202e} \\u{e0001}"
        );
        // Letters an identifier admits and that are known visible stay raw;
        // λ, which no identifier holds, and a run holding an unassigned code
        // point do not.
        assert_eq!(quote("plain αé₁ λ Ρ", 64), "plain αé₁ \\u{3bb} \\u{3a1}");
        assert_eq!(quote("…", 64), "\\u{2026}");
        let cut = quote(&"\u{1b}".repeat(SPELLING + 1), SPELLING);
        assert_eq!(cut, format!("{}…", "\\u{1b}".repeat(SPELLING)));
        // A cut never splits a character.
        assert_eq!(quote("αβ", 3), "α…");
    }

    #[test]
    fn a_path_is_decoded_only_as_far_as_it_is_kept() {
        assert_eq!(path(Path::new("a/b\n")), "a/b\\u{a}");
        let long = "a/".repeat(1 << 19);
        let quoted = path(Path::new(&long));
        assert_eq!(quoted, quote(&long, DETAIL));
        assert!(quoted.len() <= DETAIL + '…'.len_utf8());
    }

    /// Any character, with the ones a quotation treats specially often.
    fn text() -> impl Strategy<Value = String> {
        let special = prop::sample::select(vec![
            '\\',
            '`',
            '\n',
            '\u{e0001}',
            '\u{202e}',
            '\u{200b}',
            '\u{3a2}',
            'α',
            'λ',
            '…',
            ' ',
        ]);
        prop::collection::vec(prop_oneof![any::<char>(), special], 0..24)
            .prop_map(|chars| chars.into_iter().collect())
    }

    proptest! {
        #[test]
        fn a_quotation_shows_only_raw_characters_and_reads_back(text in text()) {
            // 24 characters of at most 4 bytes: never cut.
            let quoted = quote(&text, 96);
            prop_assert_eq!(unquote(&quoted), Some(text));
        }

        #[test]
        fn different_texts_quote_differently(left in text(), right in text()) {
            prop_assume!(left != right);
            prop_assert_ne!(quote(&left, 96), quote(&right, 96));
        }
    }
}
