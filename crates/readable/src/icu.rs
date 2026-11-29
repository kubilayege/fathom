//! Scalar-level equivalents of the ICU regex and Foundation string behaviour the Swift
//! formatter depends on. Offsets are UTF-8 bytes and always sit on `char` boundaries.
//!
//! Each helper was checked against `NSRegularExpression` / `NSString` on macOS. Where the
//! two engines agree (`\s` and `\w` are the same Unicode sets, both are leftmost-first)
//! a plain Rust regex is used; the helpers here cover the places where they do not.

use std::ops::Range;
use std::sync::LazyLock;

use fancy_regex::Regex;

pub(crate) fn regex(pattern: &str) -> Regex {
    Regex::new(pattern).expect("static pattern compiles")
}

/// ICU line terminators, the characters `$` and multiline `^` look at.
pub(crate) fn is_line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\u{0B}' | '\u{0C}' | '\r' | '\u{85}' | '\u{2028}' | '\u{2029}')
}

/// `CharacterSet.whitespacesAndNewlines`: Unicode White_Space plus U+200B.
fn is_foundation_whitespace(c: char) -> bool {
    c.is_whitespace() || c == '\u{200B}'
}

/// `trimmingCharacters(in: .whitespacesAndNewlines)`.
pub(crate) fn trim(text: &str) -> &str {
    text.trim_matches(is_foundation_whitespace)
}

/// Drops the one line terminator ICU's non-multiline `$` may stand before.
fn without_final_terminator(text: &str) -> &str {
    if let Some(rest) = text.strip_suffix("\r\n") {
        return rest;
    }
    match text.chars().next_back() {
        Some(c) if is_line_terminator(c) => &text[..text.len() - c.len_utf8()],
        _ => text,
    }
}

/// `[A-Za-z_][A-Za-z_0-9]*` over the whole text.
pub(crate) fn is_plain_identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    matches!(bytes.next(), Some(b) if b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

/// `^[A-Za-z_][A-Za-z_0-9]*$` as ICU evaluates it: `$` also matches before a final line
/// terminator, so `"name\n"` counts as an identifier in the Swift original.
pub(crate) fn is_identifier(text: &str) -> bool {
    is_plain_identifier(without_final_terminator(text))
}

static WORD: LazyLock<Regex> = LazyLock::new(|| regex(r"\A\w\z"));
static SKIPPED: LazyLock<Regex> = LazyLock::new(|| regex(r"\A[\p{Grapheme_Extend}\p{Cf}]\z"));

fn in_class(class: &Regex, c: char) -> bool {
    class.is_match(c.encode_utf8(&mut [0; 4])).unwrap_or(false)
}

/// ICU `\w`: `[\p{Alphabetic}\p{M}\p{Nd}\p{Pc}‌‍]`, the same set as Rust's `\w`.
fn is_word(c: char) -> bool {
    if c.is_ascii() { c == '_' || c.is_ascii_alphanumeric() } else { in_class(&WORD, c) }
}

/// Characters ICU's `\b` looks through: combining marks and format characters.
fn is_skipped(c: char) -> bool {
    !c.is_ascii() && in_class(&SKIPPED, c)
}

/// ICU's default `\b`. Unlike Rust's, it is never true before a combining or format
/// character, and it skips those backwards to find the preceding base character.
pub(crate) fn is_word_boundary(text: &str, position: usize) -> bool {
    let next_is_word = match text[position..].chars().next() {
        Some(c) if is_skipped(c) => return false,
        Some(c) => is_word(c),
        None => false,
    };
    let previous_is_word = text[..position].chars().rev().find(|c| !is_skipped(*c)).is_some_and(is_word);
    next_is_word != previous_is_word
}

/// Start offsets of the non-overlapping matches of `\bword\b`, left to right.
pub(crate) fn token_starts(text: &str, word: &str) -> Vec<usize> {
    let mut starts = Vec::new();
    if word.is_empty() {
        return starts;
    }
    let mut from = 0;
    while let Some(found) = text[from..].find(word) {
        let start = from + found;
        let end = start + word.len();
        if is_word_boundary(text, start) && is_word_boundary(text, end) {
            starts.push(start);
            from = end;
        } else {
            from = start + text[start..].chars().next().map_or(1, char::len_utf8);
        }
    }
    starts
}

/// `text.range(of: #"\bword\b"#, options: .regularExpression) != nil`.
pub(crate) fn has_token(text: &str, word: &str) -> bool {
    !token_starts(text, word).is_empty()
}

/// Replaces every `\bword\b` match with `replacement`, taken literally. `None` when
/// there is nothing to replace.
pub(crate) fn replace_tokens(text: &str, word: &str, replacement: &str) -> Option<String> {
    let starts = token_starts(text, word);
    if starts.is_empty() {
        return None;
    }
    let mut result = String::with_capacity(text.len() + starts.len() * replacement.len());
    let mut cursor = 0;
    for start in starts {
        result.push_str(&text[cursor..start]);
        result.push_str(replacement);
        cursor = start + word.len();
    }
    result.push_str(&text[cursor..]);
    Some(result)
}

/// Whether `name` is assigned, stepped or has its address taken anywhere in `code`:
///
/// ```text
/// \bname\b\s*(?:=(?!=)|[+*/%&|^\-]=|<<=|>>=|\+\+|--)|(?:\+\+|--|(?<!&)&(?!&))\s*\bname\b
/// ```
///
/// Only existence matters, so every token occurrence is tested on both sides. No operator
/// starts or ends with whitespace, which pins `\s*` to the whole run next to the token.
pub(crate) fn is_modified(name: &str, code: &str) -> bool {
    token_starts(code, name).into_iter().any(|start| {
        let after = code[start + name.len()..].trim_start().as_bytes();
        let assigned = match after {
            [b'=', rest @ ..] => rest.first() != Some(&b'='),
            [b'+' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'-', b'=', ..] => true,
            _ => false,
        };
        if assigned || [&b"<<="[..], b">>=", b"++", b"--"].iter().any(|op| after.starts_with(op)) {
            return true;
        }
        // `(?!&)` after the lone `&` always holds: what follows is whitespace or the name.
        let before = code[..start].trim_end().as_bytes();
        before.ends_with(b"++")
            || before.ends_with(b"--")
            || (before.ends_with(b"&") && !before.ends_with(b"&&"))
    })
}

/// Comments, string literals and character literals. The Swift pattern ends the block
/// comment alternative with `(?:\*/|$)`; the `$` is rewritten as `\z` and corrected below.
static PROTECTED: LazyLock<Regex> = LazyLock::new(|| {
    regex(r#"//[^\r\n]*|/\*(?s:.)*?(?:\*/|\z)|"(?:\\(?s:.)|[^"\\])*"|'(?:\\(?s:.)|[^'\\])*'"#)
});

/// Match ranges of the Swift `protectedText` pattern.
pub(crate) fn protected_ranges(text: &str) -> Vec<Range<usize>> {
    let mut ranges = Vec::new();
    for found in PROTECTED.find_iter(text) {
        let Ok(found) = found else { break };
        let matched = found.as_str();
        let terminated = matched.len() >= 4 && matched.ends_with("*/");
        let end = if matched.starts_with("/*") && !terminated {
            // An unterminated block comment runs to ICU's `$`, which stands before a final
            // line terminator rather than after it.
            found.start() + without_final_terminator(matched).len()
        } else {
            found.end()
        };
        ranges.push(found.start()..end);
    }
    ranges
}

/// The start of the line holding `location` as `NSString.lineRange(for:)` reports it.
/// NSString breaks lines at LF, CR, NEL, LS and PS, but not at VT or FF.
pub(crate) fn line_start(text: &str, location: usize) -> usize {
    text[..location]
        .char_indices()
        .rev()
        .find(|(_, c)| matches!(c, '\n' | '\r' | '\u{85}' | '\u{2028}' | '\u{2029}'))
        .map_or(0, |(index, c)| index + c.len_utf8())
}

/// Number of line feeds, the unit code anchors count lines in.
pub(crate) fn line_breaks(text: &str) -> usize {
    text.bytes().filter(|byte| *byte == b'\n').count()
}
