//! Readable pseudocode formatting. See [`render`].
//!
//! This is a port of the workbench's Swift `ReadablePseudocode.renderWithAnchors` and is
//! meant to produce the same bytes. The Swift original matches with ICU regular expressions
//! over UTF-16; this crate works on UTF-8 byte offsets and reproduces ICU's behaviour where
//! it differs from Rust's (`$` before a final line terminator, the line terminator set, and
//! `\b` next to combining marks), see the `icu` module.
//!
//! Known differences, none of which ASCII input can reach:
//!
//! - Swift splits and searches strings by extended grapheme cluster. A delimiter followed
//!   by a combining mark (`"(\u{301}"`) is not that delimiter there, and whitespace followed
//!   by one is dropped from a signature as a single separator. This port works on scalars.
//! - Swift compares strings by canonical equivalence, so the Kelvin sign equals `K` when
//!   it checks that a managed name is unique. This port compares bytes.
//! - `\w` and combining marks come from the regex crate's Unicode tables, which can trail
//!   the ICU that ships with macOS by a Unicode version.

mod anchors;
mod calls;
mod fields;
mod icu;
mod segments;
mod switch;
#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet};
use std::sync::LazyLock;

use fancy_regex::Regex;
use serde::{Deserialize, Serialize};

use crate::anchors::AnchorLines;

/// An instance field the method map knows at a byte offset of the object.
#[derive(Clone, Debug, Default)]
pub struct Field {
    pub name: String,
    pub ty: String,
    pub byte_width: usize,
    pub enum_values: BTreeMap<i64, String>,
}

/// A virtual or interface call the engine resolved to a managed method.
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ResolvedCall {
    pub block_address: String,
    pub address: String,
    pub interface_name: String,
    pub method_name: String,
    pub slot: u16,
    pub direct_argument_count: Option<u16>,
}

/// One arm of a proven state dispatch.
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SwitchCase {
    pub value: u32,
    pub assigned_value: u32,
    pub call_address: String,
    pub return_field_offset: Option<u64>,
}

/// A whole method proven to be a two-way dispatch on a state field.
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ResolvedSwitch {
    pub field_offset: u64,
    pub null_handler: String,
    pub cases: Vec<SwitchCase>,
}

/// Instruction addresses that belong to a one-based line of the listing.
#[derive(Clone, Serialize, Deserialize, PartialEq, Debug)]
pub struct CodeAnchor {
    pub line: usize,
    pub addresses: Vec<String>,
}

/// Everything known about one method. Maps are keyed by register (`x0`, `w1`, `s0`) or by
/// field offset; `anchors` refer to lines of `raw`.
pub struct Input<'a> {
    pub raw: &'a str,
    pub signature: Option<&'a str>,
    pub integer_parameters: &'a BTreeMap<String, String>,
    pub float_parameters: &'a BTreeMap<String, String>,
    pub fields: &'a BTreeMap<u64, Field>,
    pub argument_names: &'a BTreeMap<String, String>,
    pub resolved_calls: &'a [ResolvedCall],
    pub resolved_switch: Option<&'a ResolvedSwitch>,
    pub anchors: &'a [CodeAnchor],
}

/// The readable listing, the anchors moved onto its lines, and whether the listing is the
/// compact switch form rather than the rewritten pseudocode.
#[derive(Clone, Debug, PartialEq)]
pub struct Rendered {
    pub code: String,
    pub anchors: Vec<CodeAnchor>,
    pub structured_switch: bool,
}

/// One parameter of the printed C signature.
struct Declaration<'a> {
    name: &'a str,
    ty: &'a str,
    is_pointer: bool,
}

/// `type name`, `type *name` or `multi word type name`. The Swift pattern ends in `\s*$`;
/// ICU's `\s` covers every line terminator `$` could stand before, so `\z` is equivalent.
static PARAMETER: LazyLock<Regex> = LazyLock::new(|| {
    icu::regex(
        r"\A\s*([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*?)([ \t]*\*+[ \t]*|\s+)([A-Za-z_][A-Za-z_0-9]*)\s*\z",
    )
});

fn declaration(text: &str) -> Option<Declaration<'_>> {
    let found = PARAMETER.captures(text).ok().flatten()?;
    Some(Declaration {
        name: found.get(3)?.as_str(),
        ty: found.get(1)?.as_str(),
        is_pointer: found.get(2)?.as_str().contains('*'),
    })
}

/// Turns raw pseudocode into the Readable listing.
///
/// Parameters are renamed to their managed names, field accesses through `this` are named,
/// proven interface calls are annotated or rewritten, and a proven state dispatch becomes a
/// compact `switch`. Every rewrite needs explicit evidence and is otherwise left out.
/// The function keeps no state between calls and may run on many threads at once.
pub fn render(input: &Input<'_>) -> Rendered {
    let code = icu::trim(input.raw);
    let managed = input.signature.map(|signature| signature.split_whitespace().collect::<Vec<_>>().join(" "));
    let managed = managed.unwrap_or_default();
    let note = if managed.is_empty() { String::new() } else { format!("// {managed}\n\n") };
    let mut lines = AnchorLines { anchors: input.anchors.to_vec() };
    let (integers, floats) = (input.integer_parameters, input.float_parameters);
    let protected = icu::protected_ranges(code);
    if integers.is_empty() && floats.is_empty() {
        let formatted = segments::map_code_segments(code, &protected, &mut lines, segments::format);
        let named = calls::annotate_calls(&formatted, input.resolved_calls, &mut lines);
        return with_note(note, named, lines);
    }

    let mut uncommented = String::with_capacity(code.len());
    let mut cursor = 0;
    for range in &protected {
        uncommented.push_str(&code[cursor..range.start]);
        uncommented.push(' ');
        cursor = range.end;
    }
    uncommented.push_str(&code[cursor..]);

    let shape = uncommented.find('(').and_then(|open| {
        let close = open + uncommented[open..].find(')')?;
        let body_start = close + uncommented[close..].find('{')?;
        Some((open, close, body_start))
    });
    let Some((open, close, body_start)) = shape else {
        let named = calls::annotate_calls(code, input.resolved_calls, &mut lines);
        return with_note(note, named, lines);
    };
    let declarations: Vec<Declaration<'_>> = uncommented[open + 1..close].split(',').filter_map(declaration).collect();
    let body = &uncommented[body_start..];
    let mut qualifiers = managed.split('(').next().unwrap_or("").split(' ');
    let instance = qualifiers.clone().any(|word| matches!(word, "public" | "private" | "protected" | "internal"))
        && !qualifiers.any(|word| word == "static");
    let mut requested_names: BTreeMap<&str, &str> =
        input.argument_names.iter().map(|(register, name)| (register.as_str(), name.as_str())).collect();
    if instance {
        requested_names.insert("x0", "this");
    }

    // Integer registers win where both maps name the same register.
    let parameter = |register: &str| integers.get(register).or_else(|| floats.get(register));
    let bound_registers = |original: &str| {
        let float_only = floats.iter().filter(|(register, _)| !integers.contains_key(*register));
        integers.values().chain(float_only.map(|(_, name)| name)).filter(|name| *name == original).count()
    };
    // Only rename input variables that are still the original argument throughout the body.
    // Keyed by the original name. Swift applies these in dictionary order, which only
    // matters for a managed name that ends in a line terminator and so hides from `has_token`.
    let mut aliases: BTreeMap<&str, &str> = BTreeMap::new();
    let mut used_originals: HashSet<&str> = HashSet::new();
    for (register, name) in &requested_names {
        let wide = || integers.get(&format!("x{}", register.strip_prefix('w')?));
        let Some(original) = parameter(register).or_else(wide).map(String::as_str) else { continue };
        if used_originals.insert(original)
            && declarations.iter().any(|declared| declared.name == original)
            && requested_names.values().filter(|other| *other == name).count() == 1
            && bound_registers(original) == 1
            && (instance || *name != "this")
            && icu::is_identifier(name)
            && !icu::has_token(&uncommented, name)
            && !icu::is_modified(original, body)
        {
            aliases.insert(original, name);
        }
    }

    let alias_of = |register: &str| integers.get(register).and_then(|original| Some((original, *aliases.get(original.as_str())?)));
    let field_instance = alias_of("x0")
        .filter(|(_, name)| instance && *name == "this" && !input.fields.is_empty())
        .filter(|(original, _)| {
            declarations
                .iter()
                .find(|declared| declared.name == original.as_str())
                .is_some_and(|declared| !declared.is_pointer && fields::is_byte_address_type(declared.ty))
        })
        .map(|(original, _)| original.as_str());

    let readable = segments::map_code_segments(code, &protected, &mut lines, |segment, line, lines| {
        let mut result = Cow::Borrowed(segment);
        if let Some(instance) = field_instance {
            result = Cow::Owned(fields::replace_fields(&result, instance, input.fields, line, lines));
        }
        for (original, name) in &aliases {
            if let Some(renamed) = icu::replace_tokens(&result, original, name) {
                result = Cow::Owned(renamed);
            }
        }
        segments::format(&result, line, lines)
    });
    let named = calls::annotate_calls(&readable, input.resolved_calls, &mut lines);
    if let Some(flow) = input.resolved_switch
        && field_instance.is_some()
        && let Some(receiver) = input.argument_names.get("x1")
        && alias_of("x1").is_some_and(|(_, name)| name == receiver)
        && let Some(statement) =
            switch::render_switch(flow, &managed, receiver, input.fields, input.resolved_calls, &named)
    {
        return statement;
    }
    with_note(note, named, lines)
}

fn with_note(note: String, body: String, mut lines: AnchorLines) -> Rendered {
    lines.replace_at(1, 0, icu::line_breaks(&note));
    Rendered { code: note + &body, anchors: lines.anchors, structured_switch: false }
}
