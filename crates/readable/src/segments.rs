//! Spacing rules, applied only to code outside comments and literals.

use std::ops::Range;

use crate::anchors::AnchorLines;
use crate::icu::line_breaks;

/// Runs `transform` over the stretches of `code` between protected ranges and keeps the
/// protected text as it is. `transform` receives the line its segment starts on.
pub(crate) fn map_code_segments(
    code: &str,
    protected: &[Range<usize>],
    lines: &mut AnchorLines,
    mut transform: impl FnMut(&str, usize, &mut AnchorLines) -> String,
) -> String {
    let mut result = String::with_capacity(code.len() + code.len() / 16);
    let tracks_lines = !lines.is_empty();
    let mut line = 1;
    let mut cursor = 0;
    for range in protected {
        let formatted = transform(&code[cursor..range.start], line, lines);
        let preserved = &code[range.clone()];
        result.push_str(&formatted);
        result.push_str(preserved);
        if tracks_lines {
            line += line_breaks(&formatted) + line_breaks(preserved);
        }
        cursor = range.end;
    }
    result.push_str(&transform(&code[cursor..], line, lines));
    result
}

/// `,(?=\S)` becomes `", "`.
fn space_commas(code: &str) -> String {
    let mut result = String::with_capacity(code.len() + code.len() / 8);
    let mut rest = code;
    while let Some(comma) = rest.find(',') {
        let (head, tail) = rest.split_at(comma + 1);
        result.push_str(head);
        if tail.chars().next().is_some_and(|next| !next.is_whitespace()) {
            result.push(' ');
        }
        rest = tail;
    }
    result.push_str(rest);
    result
}

/// Removes `[ \t]+(?=\r?\n)`.
fn strip_trailing_spaces(code: &str) -> String {
    let bytes = code.as_bytes();
    let mut result = String::with_capacity(code.len());
    let mut copied = 0;
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] != b' ' && bytes[index] != b'\t' {
            index += 1;
            continue;
        }
        let start = index;
        while index < bytes.len() && (bytes[index] == b' ' || bytes[index] == b'\t') {
            index += 1;
        }
        let rest = &bytes[index..];
        if rest.starts_with(b"\n") || rest.starts_with(b"\r\n") {
            result.push_str(&code[copied..start]);
            copied = index;
        }
    }
    result.push_str(&code[copied..]);
    result
}

/// The Swift `format`: comma spacing, no trailing blanks, and no blank line between a
/// signature and its body. `line` is the line `code` starts on.
pub(crate) fn format(code: &str, line: usize, lines: &mut AnchorLines) -> String {
    const BLANK_BEFORE_BODY: &str = ")\n\n{";
    let formatted = strip_trailing_spaces(&space_commas(code));
    if !formatted.contains(BLANK_BEFORE_BODY) {
        return formatted;
    }
    if !lines.is_empty() {
        let found: Vec<usize> = formatted.match_indices(BLANK_BEFORE_BODY).map(|(at, _)| at).collect();
        for at in found.into_iter().rev() {
            lines.replace_at(line + line_breaks(&formatted[..at]) + 1, 1, 0);
        }
    }
    formatted.replace(BLANK_BEFORE_BODY, ")\n{")
}
