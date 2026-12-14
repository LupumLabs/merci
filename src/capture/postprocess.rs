//! Deterministic Lean 4 post-processing transforms for declarative captures.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use super::CaptureError;
use super::compare::lean_layout_digest;
use super::manifest::SharedProviderSpec;

/// Removes exactly `expected` `@[discriminant isize]` attribute lines and fails
/// closed if any other line mentions `discriminant` or the count disagrees.
pub(super) fn omit_discriminants(
    capture: &str,
    bytes: &[u8],
    expected: usize,
) -> Result<Vec<u8>, CaptureError> {
    let text = std::str::from_utf8(bytes).map_err(|_| CaptureError::CheckFailed {
        capture: capture.to_owned(),
        detail: "generated Lean is not valid UTF-8".into(),
    })?;
    let mut out = String::with_capacity(text.len());
    let mut omitted = 0usize;
    for segment in text.split_inclusive('\n') {
        let line = segment.strip_suffix('\n').unwrap_or(segment);
        if line == "@[discriminant isize]" {
            omitted += 1;
            continue;
        }
        if line.contains("discriminant") {
            return Err(CaptureError::CheckFailed {
                capture: capture.to_owned(),
                detail: format!("unexpected discriminant line in generated Lean: `{line}`"),
            });
        }
        out.push_str(segment);
    }
    if omitted != expected {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!(
                "expected to omit {expected} @[discriminant isize] line(s), found {omitted}"
            ),
        });
    }
    Ok(out.into_bytes())
}

/// Replaces `@[discriminant isize]` on a single fieldless `inductive <type_name>`
/// inside `namespace <namespace>` with explicit `read_discriminant` and
/// `instDiscriminant` declarations scoped to that namespace.
pub(super) fn expand_discriminant(
    capture: &str,
    namespace: &str,
    type_name: &str,
    bytes: &[u8],
) -> Result<Vec<u8>, CaptureError> {
    let text = std::str::from_utf8(bytes).map_err(|_| CaptureError::CheckFailed {
        capture: capture.to_owned(),
        detail: "generated Lean is not valid UTF-8".into(),
    })?;
    let ns_header = format!("\nnamespace {namespace}\n");
    let ns_footer = format!("\nend {namespace}\n");
    if text.matches(&ns_header).count() != 1 || !text.ends_with(&ns_footer) {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("unexpected namespace `{namespace}` in Aeneas output"),
        });
    }
    if text.matches("@[discriminant ").count() != 1 {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("expected exactly one @[discriminant ...] attribute for `{type_name}`"),
        });
    }

    let marker = format!("@[discriminant isize]\ninductive {type_name} where\n");
    let Some(pos) = text.find(&marker) else {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("missing `@[discriminant isize]` inductive `{type_name}`"),
        });
    };
    let after_header = &text[pos + marker.len()..];
    let mut constructors = Vec::new();
    let mut consumed = 0usize;
    let suffix = format!(" : {type_name}");
    for segment in after_header.split_inclusive('\n') {
        let line = segment.strip_suffix('\n').unwrap_or(segment);
        if let Some(rest) = line.strip_prefix("| ")
            && let Some(ctor) = rest.strip_suffix(&suffix)
            && !ctor.is_empty()
            && ctor.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            constructors.push(ctor.to_owned());
            consumed += segment.len();
            continue;
        }
        break;
    }
    if constructors.is_empty() {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("inductive `{type_name}` has no fieldless constructors"),
        });
    }
    let tail = &after_header[consumed..];
    if !tail.starts_with('\n') {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("unexpected trailing line inside inductive `{type_name}`"),
        });
    }

    let mut replacement = format!("inductive {type_name} where\n");
    for ctor in &constructors {
        replacement.push_str(&format!("| {ctor} : {type_name}\n"));
    }
    replacement.push('\n');
    replacement.push_str(&format!(
        "def {type_name}.read_discriminant (value : {type_name}) : Std.Isize :=\n  match value with\n"
    ));
    for (idx, ctor) in constructors.iter().enumerate() {
        replacement.push_str(&format!("  | .{ctor} => {idx}#isize\n"));
    }
    replacement.push('\n');
    replacement.push_str(&format!(
        "instance {type_name}.instDiscriminant : Std.Discriminant {type_name} Std.Isize where\n  read_discriminant := {type_name}.read_discriminant\n"
    ));

    let mut out = String::with_capacity(text.len() + replacement.len());
    out.push_str(&text[..pos]);
    out.push_str(&replacement);
    out.push_str(tail);
    Ok(out.into_bytes())
}

/// Deduplicates generated declarations matching `provider.prefixes` against an
/// existing checked-in provider Lean file, verifying layout-preserving equality
/// before replacing `import Aeneas` with `import <provider.import>` and opening
/// `<provider.namespace>`.
pub(super) fn dedup_shared_provider(
    repo_root: &Path,
    capture: &str,
    namespace: &str,
    provider: &SharedProviderSpec,
    bytes: &[u8],
) -> Result<Vec<u8>, CaptureError> {
    let provider_path = repo_root.join(&provider.lean_file);
    let provider_bytes = fs::read(&provider_path).map_err(|e| {
        CaptureError::io(
            format!("cannot read shared provider {}", provider_path.display()),
            e,
        )
    })?;
    let provider_text =
        std::str::from_utf8(&provider_bytes).map_err(|_| CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!(
                "shared provider {} is not valid UTF-8",
                provider_path.display()
            ),
        })?;
    let generated_text = std::str::from_utf8(bytes).map_err(|_| CaptureError::CheckFailed {
        capture: capture.to_owned(),
        detail: "generated Lean is not valid UTF-8".into(),
    })?;

    let (_, shared_decls) = parse_lean_declarations(
        capture,
        &provider.lean_file,
        &provider.namespace,
        provider_text,
    )?;
    let shared_map: BTreeMap<String, String> = shared_decls.into_iter().collect();

    let (preamble, gen_decls) =
        parse_lean_declarations(capture, "generated", namespace, generated_text)?;

    let mut own_blocks = Vec::new();
    let mut own_map = BTreeMap::new();
    let mut matched_shared = 0usize;
    for (name, block) in gen_decls {
        if provider.prefixes.iter().any(|p| name.starts_with(p)) {
            let Some(expected) = shared_map.get(&name) else {
                return Err(CaptureError::CheckFailed {
                    capture: capture.to_owned(),
                    detail: format!(
                        "shared provider {} is missing declaration `{name}`",
                        provider.lean_file
                    ),
                });
            };
            let gen_digest = lean_layout_digest(block.as_bytes(), Path::new(&name))?;
            let shared_digest = lean_layout_digest(expected.as_bytes(), Path::new(&name))?;
            if gen_digest != shared_digest {
                return Err(CaptureError::CheckFailed {
                    capture: capture.to_owned(),
                    detail: format!(
                        "shared provider {} disagrees on declaration `{name}`",
                        provider.lean_file
                    ),
                });
            }
            matched_shared += 1;
        } else {
            own_map.insert(name, block.clone());
            own_blocks.push(block);
        }
    }
    if !provider.order.is_empty() {
        if own_map.len() != provider.order.len() {
            return Err(CaptureError::CheckFailed {
                capture: capture.to_owned(),
                detail: format!(
                    "expected {} local declaration(s) matching shared_provider.order, found {}",
                    provider.order.len(),
                    own_map.len()
                ),
            });
        }
        own_blocks.clear();
        for name in &provider.order {
            let Some(block) = own_map.remove(name) else {
                return Err(CaptureError::CheckFailed {
                    capture: capture.to_owned(),
                    detail: format!(
                        "shared_provider.order references missing declaration `{name}`"
                    ),
                });
            };
            own_blocks.push(block);
        }
    }
    if matched_shared == 0 {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!(
                "shared provider {} matched zero declarations",
                provider.lean_file
            ),
        });
    }
    if own_blocks.is_empty() {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: "shared provider deduplication left zero local declarations".into(),
        });
    }
    if preamble.matches("import Aeneas\n").count() != 1 {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: "expected exactly one `import Aeneas` line in generated Lean".into(),
        });
    }
    let rewritten_preamble =
        preamble.replace("import Aeneas\n", &format!("import {}\n", provider.import));
    let mut out = format!(
        "{rewritten_preamble}\nnamespace {namespace}\n\nopen {}\n\n",
        provider.namespace
    );
    out.push_str(&own_blocks.join("\n\n"));
    out.push_str(&format!("\n\nend {namespace}\n"));
    Ok(out.into_bytes())
}

fn parse_lean_declarations(
    capture: &str,
    label: &str,
    namespace: &str,
    raw: &str,
) -> Result<(String, Vec<(String, String)>), CaptureError> {
    let source = String::from_utf8(strip_trailing_blanks(raw.as_bytes())).expect("valid UTF-8");
    let header = format!("\nnamespace {namespace}\n\n");
    let footer = format!("\nend {namespace}\n");
    let unexpected = || CaptureError::CheckFailed {
        capture: capture.to_owned(),
        detail: format!("{label}: unexpected namespace `{namespace}`"),
    };
    let (preamble, rest) = source.split_once(&header).ok_or_else(unexpected)?;
    let body = rest.strip_suffix(&footer).ok_or_else(unexpected)?;
    if body.trim().is_empty() || rest.contains(&header) {
        return Err(unexpected());
    }

    let mut blocks = Vec::new();
    let mut current = String::new();
    for segment in body.split_inclusive('\n') {
        if is_decl_doc_start(segment) && !current.is_empty() {
            blocks.push(std::mem::take(&mut current));
        }
        current.push_str(segment);
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    if blocks.is_empty() || !is_decl_doc_start(&blocks[0]) {
        return Err(CaptureError::CheckFailed {
            capture: capture.to_owned(),
            detail: format!("{label}: unexpected declarations inside `{namespace}`"),
        });
    }

    let mut decls = Vec::with_capacity(blocks.len());
    let mut seen = BTreeMap::new();
    for block in blocks {
        let trimmed = block.trim_end().to_owned();
        let mut names = Vec::new();
        for line in trimmed.lines() {
            for kw in ["abbrev ", "def ", "structure ", "inductive "] {
                if let Some(rest) = line.strip_prefix(kw) {
                    let ident: String = rest
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.')
                        .collect();
                    if !ident.is_empty() {
                        names.push(ident);
                    }
                }
            }
        }
        if names.len() != 1 {
            return Err(CaptureError::CheckFailed {
                capture: capture.to_owned(),
                detail: format!(
                    "{label}: expected 1 declaration name in block starting with `{}`",
                    trimmed.lines().next().unwrap_or("")
                ),
            });
        }
        let name = names.remove(0);
        if seen.insert(name.clone(), ()).is_some() {
            return Err(CaptureError::CheckFailed {
                capture: capture.to_owned(),
                detail: format!("{label}: duplicate declaration `{name}`"),
            });
        }
        decls.push((name, trimmed));
    }
    Ok((preamble.to_owned(), decls))
}

fn is_decl_doc_start(line: &str) -> bool {
    line.starts_with("/-- [")
        || line.starts_with("/-- Trait declaration: [")
        || line.starts_with("/-- Trait implementation: [")
}

/// Strips trailing spaces and tabs from every line while preserving newlines.
pub(super) fn strip_trailing_blanks(bytes: &[u8]) -> Vec<u8> {
    let text = String::from_utf8_lossy(bytes);
    let mut out = String::with_capacity(text.len());
    for segment in text.split_inclusive('\n') {
        if let Some(body) = segment.strip_suffix('\n') {
            out.push_str(body.trim_end_matches([' ', '\t']));
            out.push('\n');
        } else {
            out.push_str(segment.trim_end_matches([' ', '\t']));
        }
    }
    out.into_bytes()
}

#[cfg(test)]
mod tests {
    #[test]
    fn refuses_empty_or_overlapping_namespace() {
        for blanks in ["\n", "\n\n", "\n\n\n"] {
            let text = format!("\nnamespace A\n{blanks}end A\n");
            assert!(matches!(
                super::parse_lean_declarations("x", "provider", "A", &text),
                Err(super::CaptureError::CheckFailed { .. })
            ));
        }
    }

    use super::*;

    #[test]
    fn strips_trailing_blanks_per_line() {
        assert_eq!(
            strip_trailing_blanks(b"def x := 1   \n  let y := 2\t \n"),
            b"def x := 1\n  let y := 2\n"
        );
        assert_eq!(strip_trailing_blanks(b"def x := 1  "), b"def x := 1");
    }

    #[test]
    fn omits_exact_discriminant_count_and_rejects_mismatch() {
        let src =
            b"@[discriminant isize]\ninductive A where\n@[discriminant isize]\ninductive B where\n";
        let stripped = omit_discriminants("demo", src, 2).unwrap();
        assert_eq!(stripped, b"inductive A where\ninductive B where\n");
        assert!(omit_discriminants("demo", src, 1).is_err());
        let bad = b"@[discriminant usize]\ninductive A where\n";
        assert!(omit_discriminants("demo", bad, 1).is_err());
    }

    #[test]
    fn expands_named_verdict_discriminant() {
        let src = b"import Aeneas\n\nnamespace DemoNs\n\n@[discriminant isize]\ninductive Verdict where\n| Good : Verdict\n| Bad : Verdict\n\nend DemoNs\n";
        let out = expand_discriminant("demo", "DemoNs", "Verdict", src).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(!text.contains("@[discriminant"));
        assert!(text.contains("def Verdict.read_discriminant (value : Verdict) : Std.Isize :="));
        assert!(text.contains("  | .Good => 0#isize\n  | .Bad => 1#isize\n"));
        assert!(text.contains(
            "instance Verdict.instDiscriminant : Std.Discriminant Verdict Std.Isize where"
        ));
    }
}
