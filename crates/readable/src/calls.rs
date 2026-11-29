//! Names proven interface calls: a comment above the native call, or the managed call
//! itself when the printed arguments agree with the native evidence.

use std::collections::HashMap;
use std::ops::Range;
use std::sync::LazyLock;

use fancy_regex::{Regex, RegexBuilder};

use crate::ResolvedCall;
use crate::anchors::AnchorLines;
use crate::icu::{
    is_identifier, is_line_terminator, is_plain_identifier, is_word_boundary, line_breaks, line_start, protected_ranges,
    regex, trim,
};

/// `\(\s*\*\s*\(\s*code\b`; the caller applies ICU's `\b` at the match end.
static INDIRECT_CALL: LazyLock<Regex> = LazyLock::new(|| regex(r"\(\s*\*\s*\(\s*code"));
static POINTER_CALL: LazyLock<Regex> =
    LazyLock::new(|| regex(r"\A\(\s*\*\s*\(\s*code\s*\*\s*\)\s*\*?\s*[A-Za-z_][A-Za-z_0-9]*\s*\)\s*\("));
static BLOCK_ENTRY_PREFIX: LazyLock<Regex> = LazyLock::new(|| {
    regex(r"\A[ \t\r\n]*(?:(?:return[ \t]+)|(?:[A-Za-z_][A-Za-z_0-9]*[ \t]*=[ \t]*))?\z")
});
/// `(*(code *)*entry)(receiver, arguments..., entry[1])` followed by `;`.
static MANAGED_CALL: LazyLock<Regex> = LazyLock::new(|| {
    let identifier = "[A-Za-z_][A-Za-z_0-9]*";
    let pattern = format!(
        r"\A\(\s*\*\s*\(\s*code\s*\*\s*\)\s*\*\s*({identifier})\s*\)\s*\(\s*({identifier})\s*,\s*((?:{identifier}\s*,\s*){{0,4}})\1\s*\[\s*1\s*\]\s*\)(?=[ \t]*;)"
    );
    RegexBuilder::new(&pattern).backtrack_limit(usize::MAX).build().expect("static pattern compiles")
});

/// A code address as the engine prints it: `0x`-prefixed, non-zero and instruction aligned.
pub(crate) fn code_address(text: &str) -> Option<u64> {
    if text.len() > 18 {
        return None;
    }
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))?;
    u64::from_str_radix(digits, 16).ok().filter(|address| *address > 0 && address % 4 == 0)
}

pub(crate) fn valid_interface_name(name: &str) -> bool {
    name.len() <= 512 && !name.is_empty() && name.split('.').all(is_identifier)
}

/// A line that holds nothing but `name:`, as `(?m)^[ \t]*(identifier):[ \t]*$` matches it.
struct Label {
    start: usize,
    end: usize,
    address: Option<u64>,
}

fn block_labels(visible: &str) -> Vec<Label> {
    let mut labels = Vec::new();
    let mut consider = |start: usize, end: usize| {
        let name = visible[start..end].trim_matches([' ', '\t']).strip_suffix(':');
        if let Some(name) = name.filter(|name| is_plain_identifier(name)) {
            let address = name.strip_prefix("code_r").and_then(code_address);
            labels.push(Label { start, end, address });
        }
    };
    // ICU ends a line at any of its line terminators, not only at a line feed.
    let mut start = 0;
    for (index, c) in visible.char_indices() {
        if is_line_terminator(c) {
            consider(start, index);
            start = index + c.len_utf8();
        }
    }
    consider(start, visible.len());
    labels
}

/// `code` with comments and literals blanked out. Offsets and line breaks stay where they
/// are, so matches found here can be applied to the unmasked text.
fn mask(code: &str, protected: &[Range<usize>]) -> String {
    let mut bytes = code.as_bytes().to_vec();
    for range in protected {
        for byte in &mut bytes[range.clone()] {
            if *byte != b'\n' && *byte != b'\r' {
                *byte = b' ';
            }
        }
    }
    String::from_utf8(bytes).expect("masking whole characters with spaces keeps UTF-8 valid")
}

/// Applies an edit computed on the original text to `result`. Edits run back to front, so
/// the offsets still hold; an offset that no longer does is left alone rather than trusted.
fn edit(result: &mut String, range: Range<usize>, replacement: &str) {
    if result.is_char_boundary(range.start) && result.is_char_boundary(range.end) && range.end <= result.len() {
        result.replace_range(range, replacement);
    }
}

pub(crate) fn annotate_calls(code: &str, calls: &[ResolvedCall], lines: &mut AnchorLines) -> String {
    if calls.is_empty() {
        return code.to_owned();
    }
    let masked = mask(code, &protected_ranges(code));
    let labels = block_labels(&masked);
    let mut label_counts: HashMap<u64, usize> = HashMap::new();
    for address in labels.iter().filter_map(|label| label.address) {
        *label_counts.entry(address).or_default() += 1;
    }
    let mut calls_by_block: HashMap<u64, Vec<&ResolvedCall>> = HashMap::new();
    for call in calls {
        if let Some(block) = code_address(&call.block_address) {
            calls_by_block.entry(block).or_default().push(call);
        }
    }

    let mut result = code.to_owned();
    for index in (0..labels.len()).rev() {
        let Some(label_address) = labels[index].address else { continue };
        if label_counts.get(&label_address) != Some(&1) {
            continue;
        }
        let Some([call]) = calls_by_block.get(&label_address).map(Vec::as_slice) else { continue };
        let follows_label = code_address(&call.address).is_some_and(|address| address >= label_address);
        if !follows_label || !valid_interface_name(&call.interface_name) || !is_identifier(&call.method_name) {
            continue;
        }

        let start = labels[index].end;
        let end = labels.get(index + 1).map_or(masked.len(), |next| next.start);
        let block = &masked[start..end];
        let mut candidates = INDIRECT_CALL
            .find_iter(block)
            .map_while(Result::ok)
            .filter(|candidate| is_word_boundary(block, candidate.end()));
        let (Some(candidate), None) = (candidates.next(), candidates.next()) else { continue };
        let location = start + candidate.start();
        let expression = &masked[location..end];
        if !POINTER_CALL.is_match(expression).unwrap_or(false) {
            continue;
        }

        // A matching label can also precede higher-level statements reconstructed by the
        // printer. Only annotate a standalone call, assignment, or return at block entry.
        if !BLOCK_ENTRY_PREFIX.is_match(&masked[start..location]).unwrap_or(false) {
            continue;
        }
        // Drop the hidden metadata argument only when it comes from the same entry as
        // the call target and the native argument count agrees with the printed call.
        if let Some(count) = call.direct_argument_count
            && let Ok(Some(found)) = MANAGED_CALL.captures(expression)
            && let (Some(whole), Some(receiver)) = (found.get(0), found.get(2))
        {
            let range = location..location + whole.end();
            if code[range.clone()] == masked[range.clone()] {
                let arguments: Vec<&str> = found
                    .get(3)
                    .map_or("", |arguments| arguments.as_str())
                    .split(',')
                    .map(trim)
                    .filter(|argument| !argument.is_empty())
                    .collect();
                if usize::from(count) == arguments.len() {
                    let replacement = format!("{}.{}({})", receiver.as_str(), call.method_name, arguments.join(", "));
                    lines.replace_in(code, range.clone(), &replacement, 1);
                    edit(&mut result, range, &replacement);
                    continue;
                }
            }
        }
        let line = line_start(&masked, location);
        let Some(text) = result.get(line..) else { continue };
        let indentation = &text[..text.len() - text.trim_start_matches([' ', '\t']).len()];
        let comment = format!("{indentation}/* {}.{} */\n", call.interface_name, call.method_name);
        if !lines.is_empty() {
            lines.replace_at(1 + line_breaks(&code[..line]), 0, 1);
        }
        result.insert_str(line, &comment);
    }
    result
}
