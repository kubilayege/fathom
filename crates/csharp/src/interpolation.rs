//! Interpolated strings: `$"a{b}c"` for `string.Concat("a", b, "c")` and
//! `string.Format("a{0}c", b)`.
//!
//! Roslyn compiles an interpolated string whose holes are all strings,
//! without alignment or format, to `string.Concat` over those strings, and
//! one with other holes to `string.Format` with the holes boxed (against a
//! base library without `DefaultInterpolatedStringHandler`, as Unity's
//! netstandard 2.1 is). The holes are evaluated left to right, as the
//! arguments are, so a `Format` whose items name each argument once, in
//! order, is the interpolated string; a reordered or repeated item is not.
//!
//! The body writer wraps each argument of such a call in [`PART`]; the last
//! pass ([`crate::usings::shorten`]) writes the interpolated string from
//! the final text of its parts, and every other output keeps the call
//! ([`strip`]). A hole holds no string or character literal, so passes that
//! skip literals read the result as one.

/// The end of the string or character literal starting at `at`.
fn literal_end(bytes: &[u8], at: usize) -> usize {
    let quote = bytes[at];
    let mut i = at + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b if b == quote => return i + 1,
            _ => i += 1,
        }
    }
    bytes.len()
}

/// The text between the quotes of a regular string literal.
pub fn literal_content(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    (bytes.first() == Some(&b'"') && literal_end(bytes, 0) == bytes.len() && bytes.len() >= 2)
        .then(|| &text[1..text.len() - 1])
}

/// A hole for `expression`: parenthesized when a `:` (a format), a `,` (an
/// alignment) or `?` could end it early; `None` for braces and literals,
/// which a hole cannot hold safely, and for writer markers.
fn hole(expression: &str) -> Option<String> {
    let bytes = expression.as_bytes();
    let mut wrap = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'{' | b'}' | b'\n' | b'\r' | b'"' | b'\'' => return None,
            b if b < 0x20 => return None,
            b':' | b',' | b'?' => wrap = true,
            _ => {}
        }
        i += 1;
    }
    if expression.is_empty() || expression.contains("__ext") {
        return None;
    }
    Some(if wrap {
        format!("{{({expression})}}")
    } else {
        format!("{{{expression}}}")
    })
}

/// `$"..."` for `string.Concat` of `parts` (string expressions, at least
/// one a literal and one not).
pub fn concat(parts: &[String]) -> Option<String> {
    let literals = parts
        .iter()
        .filter(|p| literal_content(p).is_some())
        .count();
    if literals == 0 || literals == parts.len() {
        return None;
    }
    // Roslyn merges adjacent literals and drops empty ones, which would be
    // another `Concat` call.
    let literal = |p: &String| literal_content(p).is_some();
    if parts.windows(2).any(|w| literal(&w[0]) && literal(&w[1]))
        || parts.iter().any(|p| literal_content(p) == Some(""))
    {
        return None;
    }
    let mut out = String::from("$\"");
    for part in parts {
        match literal_content(part) {
            Some(content) => out.push_str(&content.replace('{', "{{").replace('}', "}}")),
            None => out.push_str(&hole(part)?),
        }
    }
    out.push('"');
    Some(out)
}

/// The length of the holes (`{...}`, not `{{`) of interpolated string
/// text `$"...`.
fn holes_text_len(out: &str) -> usize {
    let bytes = out.as_bytes();
    let mut total = 0;
    let mut i = 2;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'{' if bytes.get(i + 1) == Some(&b'{') => i += 2,
            b'}' if bytes.get(i + 1) == Some(&b'}') => i += 2,
            b'{' => {
                let end = out[i..].find('}').map_or(bytes.len(), |e| i + e + 1);
                total += end - i;
                i = end;
            }
            _ => i += 1,
        }
    }
    total
}

/// `$"..."` for `string.Format(format, holes...)`, `format` a regular
/// string literal whose items name each hole once, in order.
pub fn format(format: &str, holes: &[String]) -> Option<String> {
    let content = literal_content(format)?;
    let bytes = content.as_bytes();
    let mut out = String::from("$\"");
    let mut next = 0usize;
    let mut i = 0;
    let mut text_start = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'{' if bytes.get(i + 1) == Some(&b'{') => i += 2,
            b'}' if bytes.get(i + 1) == Some(&b'}') => i += 2,
            b'}' => return None,
            b'{' => {
                out.push_str(&content[text_start..i]);
                let close = i + content[i..].find('}')?;
                let item = &content[i + 1..close];
                let (index, rest) = match item.find([',', ':']) {
                    Some(at) => (&item[..at], &item[at..]),
                    None => (item, ""),
                };
                if index.is_empty()
                    || !index.bytes().all(|b| b.is_ascii_digit())
                    || index.parse::<usize>().ok()? != next
                    || rest.contains(['{', '\\', '"'])
                {
                    return None;
                }
                // Alignment: `,` and an integer, before any format.
                let (alignment, spec) = match rest.find(':') {
                    Some(at) => (&rest[..at], &rest[at..]),
                    None => (rest, ""),
                };
                if let Some(width) = alignment.strip_prefix(',') {
                    let width = width.trim();
                    let digits = width.strip_prefix('-').unwrap_or(width);
                    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                        return None;
                    }
                } else if !alignment.is_empty() {
                    return None;
                }
                let expression = hole(holes.get(next)?)?;
                // `{expression,alignment:format}`.
                out.push_str(&expression[..expression.len() - 1]);
                out.push_str(alignment);
                out.push_str(spec);
                out.push('}');
                next += 1;
                i = close + 1;
                text_start = i;
            }
            _ => i += 1,
        }
    }
    out.push_str(&content[text_start..]);
    // A format of holes only may lower to another call.
    if next != holes.len() || out.len() == 2 + holes_text_len(&out) {
        return None;
    }
    out.push('"');
    Some(out)
}

/// Wraps each argument of a call to write as an interpolated string.
pub const PART: &str = "__interp__";

/// The offset of the bracket closing the one at `open`.
fn closing(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// `E` for `(object)(E)` or `(object)E`: a hole converts to object itself.
fn without_object_cast(text: &str) -> &str {
    let Some(rest) = text.strip_prefix("(object)") else {
        return text;
    };
    if rest.starts_with('(') && closing(rest, 0) == Some(rest.len() - 1) {
        return &rest[1..rest.len() - 1];
    }
    if rest
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'@')
    {
        return rest;
    }
    text
}

/// Writes the calls of `line` whose arguments are wrapped in [`PART`] as
/// interpolated strings where they can be, and as the calls elsewhere.
pub fn rewrite(line: &str) -> String {
    let marker = format!("({PART}(");
    let mut line = line.to_string();
    // The innermost (last) first.
    while let Some(at) = line.rfind(&marker) {
        let call = at;
        let mut parts = Vec::new();
        let mut pos = at + 1;
        let mut end = None;
        loop {
            let open = pos + PART.len();
            if !line[pos..].starts_with(PART) || line.as_bytes().get(open) != Some(&b'(') {
                break;
            }
            let Some(close) = closing(&line, open) else {
                break;
            };
            parts.push(line[open + 1..close].to_string());
            if line[close + 1..].starts_with(", ") {
                pos = close + 3;
            } else if line[close + 1..].starts_with(')') {
                end = Some(close + 1);
                break;
            } else {
                break;
            }
        }
        let head = &line[..call];
        let written = end.and_then(|_| {
            if head.ends_with("string.Concat") {
                concat(&parts)
            } else if head.ends_with("string.Format") {
                let holes: Vec<String> = parts[1..]
                    .iter()
                    .map(|p| without_object_cast(p).to_string())
                    .collect();
                format(&parts[0], &holes)
            } else {
                None
            }
        });
        line = match (written, end) {
            (Some(text), Some(end)) => {
                let name = if head.ends_with("string.Concat") {
                    "string.Concat"
                } else {
                    "string.Format"
                };
                let before = &line[..call - name.len()];
                // A value alone is no statement: the call's result dropped.
                let text = if before.trim().is_empty() && line[end + 1..].trim() == ";" {
                    format!("_ = {text}")
                } else {
                    text
                };
                format!("{before}{text}{}", &line[end + 1..])
            }
            _ => {
                // The call as it is. The wrappers of this call, or (when
                // they do not parse) of the whole line, dropped.
                match strip_call(&line, call) {
                    Some(plain) => plain,
                    None => return line.replace(PART, ""),
                }
            }
        };
    }
    line
}

/// `line` with the wrappers of the call whose argument list opens at
/// `call` dropped.
fn strip_call(line: &str, call: usize) -> Option<String> {
    let mut plain = line[..call + 1].to_string();
    let mut rest = &line[call + 1..];
    loop {
        let open = PART.len();
        if !rest.starts_with(PART) || rest.as_bytes().get(open) != Some(&b'(') {
            return None;
        }
        let close = closing(rest, open)?;
        plain.push_str(&rest[open + 1..close]);
        rest = &rest[close + 1..];
        if let Some(next) = rest.strip_prefix(", ") {
            plain.push_str(", ");
            rest = next;
        } else if rest.starts_with(')') {
            plain.push_str(rest);
            return Some(plain);
        } else {
            return None;
        }
    }
}

/// The calls of `line` without the [`PART`] wrappers.
pub fn strip(line: &str) -> String {
    if !line.contains(PART) {
        return line.to_string();
    }
    // Fallback: no call qualifies once its parts cannot be holes.
    let mut line = line.to_string();
    while let Some(found) = line.find(&format!("{PART}(")) {
        let open = found + PART.len();
        let Some(close) = closing(&line, open) else {
            return line.replace(PART, "");
        };
        line = format!(
            "{}{}{}",
            &line[..found],
            &line[open + 1..close],
            &line[close + 1..]
        );
    }
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strings(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn concat_parts() {
        assert_eq!(
            concat(&strings(&["\"sum: \"", "Text(x)", "\" {a}\""])).as_deref(),
            Some("$\"sum: {Text(x)} {{a}}\"")
        );
        assert_eq!(
            concat(&strings(&["\"a\"", "b ? c : d"])).as_deref(),
            Some("$\"a{(b ? c : d)}\"")
        );
        assert_eq!(concat(&strings(&["a", "b"])), None);
        assert_eq!(concat(&strings(&["\"a\"", "\"b\""])), None);
        assert_eq!(concat(&strings(&["\"a\"", "new T { X = 1 }"])), None);
        assert_eq!(concat(&strings(&["\"a\"", "\": \"", "t"])), None);
        assert_eq!(concat(&strings(&["\"\"", "t", "\"b\""])), None);
    }

    #[test]
    fn marked_calls() {
        let line = "Log(string.Format(__interp__(\"x {0} {1}\"), __interp__((object)(a)), __interp__((object)b)));";
        assert_eq!(rewrite(line), "Log($\"x {a} {b}\");");
        assert_eq!(
            strip(line),
            "Log(string.Format(\"x {0} {1}\", (object)(a), (object)b));"
        );
        let nested = "s = string.Concat(__interp__(\"a\"), __interp__(string.Concat(__interp__(b), __interp__(\"c\"))));";
        // A hole holds no literal, so the outer call stays.
        assert_eq!(rewrite(nested), "s = string.Concat(\"a\", $\"{b}c\");");
        let kept = "s = string.Format(__interp__(\"{1}{0}\"), __interp__(a), __interp__(b));";
        assert_eq!(rewrite(kept), "s = string.Format(\"{1}{0}\", a, b);");
        let statement = "    string.Concat(__interp__(\"a \"), __interp__(b));";
        assert_eq!(rewrite(statement), "    _ = $\"a {b}\";");
    }

    #[test]
    fn format_items() {
        assert_eq!(
            format(
                "\"C# init {0} with userId {1}\"",
                &strings(&["apiKey", "userId"])
            )
            .as_deref(),
            Some("$\"C# init {apiKey} with userId {userId}\"")
        );
        assert_eq!(
            format("\"{0,-5:F2}|{{x}}|{1:X8}\"", &strings(&["a", "b"])).as_deref(),
            Some("$\"{a,-5:F2}|{{x}}|{b:X8}\"")
        );
        assert_eq!(format("\"{1} {0}\"", &strings(&["a", "b"])), None);
        assert_eq!(format("\"{0} {0}\"", &strings(&["a"])), None);
        assert_eq!(format("\"{0}\"", &strings(&["a", "b"])), None);
        assert_eq!(format("\"{0}{1}\"", &strings(&["a", "b"])), None);
        assert_eq!(format("\"a}b {0}\"", &strings(&["a"])), None);
        assert_eq!(
            format("\"\\\"{0}\\\"\"", &strings(&["A.B"])).as_deref(),
            Some("$\"\\\"{A.B}\\\"\"")
        );
        assert_eq!(format("\"{0}\"", &strings(&["M(\"x\")"])), None);
    }
}
