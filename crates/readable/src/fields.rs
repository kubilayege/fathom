//! Rewrites `*(type *)(instance + offset)` into `this->Field` when the width and type agree.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use fancy_regex::Regex;

use crate::Field;
use crate::anchors::AnchorLines;
use crate::icu::{is_identifier, regex};

/// The dereference itself. Swift compiles this per method with the instance name spelled
/// out; here group 2 captures whichever identifier is there and the caller compares it.
/// Both find the same matches: the name must be followed by `\s*\+`, so it is always the
/// whole identifier, and no match can start inside another one.
static ACCESS: LazyLock<Regex> = LazyLock::new(|| {
    regex(
        r"\*\(\s*([A-Za-z_0-9]+)\s*\*\s*\)\s*\(\s*([A-Za-z_][A-Za-z_0-9]*)\s*\+\s*(0[xX][A-Fa-f0-9]+|[0-9]+)\s*\)",
    )
});

/// The optional comparison or assignment of a literal that follows the dereference. It is
/// the tail of the same Swift pattern, tried once where the dereference ends.
static LITERAL_USE: LazyLock<Regex> = LazyLock::new(|| {
    regex(
        r"\A([ \t]*(?:==|!=|=(?!=))[ \t]*)(-?(?:0[xX][A-Fa-f0-9]+|[0-9]+))(?=[ \t]*(?:[;)]|&&|\|\|))",
    )
});

const FLOAT_TYPES: [&str; 3] = ["float", "Single", "System.Single"];

pub(crate) fn is_float_type(name: &str) -> bool {
    FLOAT_TYPES.contains(&name)
}

/// Pseudocode types that can hold an object address.
pub(crate) fn is_byte_address_type(name: &str) -> bool {
    matches!(name, "int8" | "uint8" | "xunknown8" | "undefined8" | "long" | "ulong")
}

fn known_type(name: &str) -> Option<&'static str> {
    Some(match name {
        "sbyte" | "SByte" => "int1",
        "byte" | "Byte" => "uint1",
        "bool" | "Boolean" => "bool",
        "short" | "Int16" => "int2",
        "ushort" | "UInt16" | "char" | "Char" => "uint2",
        "int" | "Int32" => "int4",
        "uint" | "UInt32" => "uint4",
        "float" | "Single" => "float4",
        "long" | "Int64" => "int8",
        "ulong" | "UInt64" => "uint8",
        "double" | "Double" => "float8",
        _ => return None,
    })
}

/// The last non-empty dotted component, as Swift's `split(separator: ".").last`.
pub(crate) fn last_component(name: &str) -> Option<&str> {
    name.split('.').rfind(|part| !part.is_empty())
}

pub(crate) fn replace_fields(
    code: &str,
    instance: &str,
    fields: &BTreeMap<u64, Field>,
    starting_at: usize,
    lines: &mut AnchorLines,
) -> String {
    let mut edits = Vec::new();
    for found in ACCESS.captures_iter(code) {
        let Ok(found) = found else { break };
        let (Some(whole), Some(accessed_as), Some(name), Some(spelling)) =
            (found.get(0), found.get(1), found.get(2), found.get(3))
        else {
            continue;
        };
        if name.as_str() != instance {
            continue;
        }
        let Some(field) = integer(spelling.as_str()).and_then(|offset| fields.get(&u64::try_from(offset).ok()?)) else {
            continue;
        };
        if !is_identifier(&field.name) || !can_name(field, accessed_as.as_str()) {
            continue;
        }
        let literal_use = LITERAL_USE.captures(&code[whole.end()..]).ok().flatten();
        let end = whole.end() + literal_use.as_ref().and_then(|tail| tail.get(0)).map_or(0, |tail| tail.end());

        let mut replacement = format!("this->{}", field.name);
        if let Some((operation, literal)) = literal_use.as_ref().and_then(|tail| Some((tail.get(1)?, tail.get(2)?))) {
            let (operation, literal) = (operation.as_str(), literal.as_str());
            let enum_type = last_component(&field.ty).unwrap_or("");
            let label = integer(literal).and_then(|value| field.enum_values.get(&value));
            replacement.push_str(operation);
            match label {
                Some(label) if is_identifier(enum_type) && is_identifier(label) => {
                    replacement.push_str(enum_type);
                    replacement.push('.');
                    replacement.push_str(label);
                }
                _ => match decode_float_hex_literal(literal) {
                    Some(float) if field.byte_width == 4 && is_float_type(&field.ty) => replacement.push_str(&float),
                    _ => replacement.push_str(literal),
                },
            }
        }
        edits.push((whole.start()..end, replacement));
    }

    let mut result = code.to_owned();
    for (range, replacement) in edits.into_iter().rev() {
        lines.replace_in(code, range.clone(), &replacement, starting_at);
        result.replace_range(range, &replacement);
    }
    result
}

fn can_name(field: &Field, accessed_as: &str) -> bool {
    if ![1, 2, 4, 8].contains(&field.byte_width) {
        return false;
    }
    let width = field.byte_width.to_string();
    let is_sized = |prefix: &str| accessed_as.strip_prefix(prefix) == Some(width.as_str());
    if is_sized("xunknown") || is_sized("undefined") {
        return true;
    }
    let name = field.ty.strip_prefix("System.").unwrap_or(&field.ty);
    if let Some(expected) = known_type(name) {
        let width_agrees = if accessed_as == "bool" { field.byte_width == 1 } else { accessed_as.ends_with(&width) };
        return expected == accessed_as && width_agrees;
    }
    !field.enum_values.is_empty() && is_sized("int")
}

fn integer(spelling: &str) -> Option<i64> {
    if let Some(hex) = spelling.strip_prefix("0x").or_else(|| spelling.strip_prefix("0X")) {
        return i64::from_str_radix(hex, 16).ok();
    }
    if let Some(hex) = spelling.strip_prefix("-0x").or_else(|| spelling.strip_prefix("-0X")) {
        return i64::from_str_radix(&format!("-{hex}"), 16).ok();
    }
    spelling.parse().ok()
}

/// Formats a 32-bit IEEE-754 pattern stored into a float field, e.g. `0x3ec28f5c` as `0.38f`.
pub(crate) fn decode_float_hex_literal(literal: &str) -> Option<String> {
    let digits = literal.strip_prefix("0x").or_else(|| literal.strip_prefix("0X"))?;
    let bits = u32::from_str_radix(digits, 16).ok().filter(|bits| *bits != 0)?;
    // Only format normal finite floats in a sensible magnitude range (~1e-4 .. 1e9)
    // that round-trip losslessly to the exact same IEEE-754 bit pattern.
    if !(0x38d1_b717..=0x4e6e_6b28).contains(&(bits & 0x7fff_ffff)) {
        return None;
    }
    // Swift's `Float.description` switches to exponent notation above 2^24, which the
    // original rejects.
    if f32::from_bits(bits).abs() > 16_777_216.0 {
        return None;
    }
    let text = swift_description(bits);
    if text.contains(['e', 'E']) || text.parse::<f32>().ok()?.to_bits() != bits {
        return None;
    }
    Some(format!("{text}f"))
}

/// `Float.description` for a normal float that prints without an exponent.
///
/// Both languages print the shortest digits that read back as the same float, and of
/// those the closest to the exact value. They differ when two candidates are exactly as
/// close: Rust takes the larger magnitude (`3.4570313` for 3.45703125), Swift the one
/// whose last digit is even (`3.4570312`).
fn swift_description(bits: u32) -> String {
    let text = format!("{:?}", f32::from_bits(bits));
    let (sign, magnitude) = text.strip_prefix('-').map_or(("", text.as_str()), |rest| ("-", rest));
    let Some((whole, fraction)) = magnitude.split_once('.') else { return text };
    // The exact value is `mantissa / 2^halvings`, which has `halvings` decimal places.
    let mut mantissa = u128::from(bits & 0x007f_ffff | 0x0080_0000);
    let mut halvings = 150 - i64::from(bits >> 23 & 0xff);
    while halvings > 0 && mantissa % 2 == 0 {
        mantissa /= 2;
        halvings -= 1;
    }
    // A tie drops exactly one final 5; 5^38 times a 24-bit mantissa still fits 128 bits.
    let places = fraction.len();
    if usize::try_from(halvings).ok().filter(|halvings| *halvings <= 38) != Some(places + 1) {
        return text;
    }
    let Ok(printed) = format!("{whole}{fraction}").parse::<u128>() else { return text };
    let exact = mantissa * 5u128.pow(places as u32 + 1);
    if printed % 2 == 0 || (printed * 10).abs_diff(exact) != 5 {
        return text;
    }
    let even = if printed * 10 > exact { printed - 1 } else { printed + 1 };
    let digits = format!("{even:0width$}", width = places + 1);
    let (whole, fraction) = digits.split_at(digits.len() - places);
    let adjusted = format!("{sign}{whole}.{fraction}");
    if adjusted.parse::<f32>().is_ok_and(|value| value.to_bits() == bits) { adjusted } else { text }
}
