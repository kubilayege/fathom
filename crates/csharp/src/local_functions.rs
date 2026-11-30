//! Local functions.
//!
//! C# compiles a local function into a method of the enclosing type
//! (`<Outer>g__Name|1_0`): a static one when it captures nothing or only
//! locals, which then come in a struct closure passed by `ref` as the last
//! arguments, an instance one when it uses `this`, or a method of the
//! closure class when a lambda also captures its variables. This module
//! finds where the enclosing method's text refers to such a method, so the
//! writer can put the function back inside the method and call it by name.

/// A mention of a method as `receiver.name`, with its argument list when it
/// is called.
#[derive(Debug, Clone, PartialEq)]
pub struct Site {
    /// Where the receiver starts.
    pub start: usize,
    /// Just past the name and any type arguments.
    pub name_end: usize,
    /// The receiver: `this`, a type, or the variable a cast receiver
    /// (`((T)(x))`) is of.
    pub receiver: String,
    /// The text inside the call's parentheses, and where the call ends.
    pub call: Option<(String, usize)>,
}

fn is_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'@'
}

/// The mentions of method `name` in `text`.
pub fn sites(text: &str, name: &str) -> Vec<Site> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for (at, _) in text.match_indices(name) {
        let end = at + name.len();
        if at == 0 || bytes[at - 1] != b'.' || bytes.get(end).is_some_and(|&c| is_word(c)) {
            continue;
        }
        let Some((start, receiver)) = receiver_before(text, at - 1) else {
            continue;
        };
        // Type arguments.
        let mut name_end = end;
        if bytes.get(name_end) == Some(&b'<') {
            let mut depth = 0;
            let mut i = name_end;
            while i < bytes.len() {
                match bytes[i] {
                    b'<' => depth += 1,
                    b'>' => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
            if i >= bytes.len() {
                continue;
            }
            name_end = i + 1;
        }
        let call = (bytes.get(name_end) == Some(&b'('))
            .then(|| closing(text, name_end))
            .flatten()
            .map(|close| (text[name_end + 1..close].to_string(), close + 1));
        found.push(Site {
            start,
            name_end,
            receiver,
            call,
        });
    }
    found
}

/// The receiver ending just before the `.` at `dot`: where it starts and
/// what it is.
fn receiver_before(text: &str, dot: usize) -> Option<(usize, String)> {
    let bytes = text.as_bytes();
    if dot == 0 {
        return None;
    }
    if bytes[dot - 1] == b')' {
        // `((T)(x))`: the variable in the last parentheses.
        let open = opening(text, dot - 1)?;
        let inner = &text[open + 1..dot - 1];
        let last_open = inner.rfind('(')?;
        let variable = inner[last_open + 1..].strip_suffix(')')?;
        if !variable.bytes().all(is_word) || variable.is_empty() {
            return None;
        }
        return Some((open, variable.to_string()));
    }
    // A name, path or generic type, scanning back.
    let mut i = dot;
    let mut depth = 0i32;
    while i > 0 {
        let c = bytes[i - 1];
        match c {
            b'>' => depth += 1,
            b'<' if depth > 0 => depth -= 1,
            b' ' | b',' if depth > 0 => {}
            b'.' | b':' => {}
            c if is_word(c) => {}
            _ => break,
        }
        i -= 1;
    }
    (i < dot).then(|| (i, text[i..dot].to_string()))
}

/// The `)` matching the `(` at `open`.
pub(crate) fn closing(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0;
    let mut i = open;
    let mut quoted: Option<u8> = None;
    while i < bytes.len() {
        let c = bytes[i];
        if let Some(q) = quoted {
            if c == b'\\' {
                i += 1;
            } else if c == q {
                quoted = None;
            }
        } else {
            match c {
                b'"' | b'\'' => quoted = Some(c),
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(i);
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

/// The `(` matching the `)` at `close`.
fn opening(text: &str, close: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0;
    let mut i = close + 1;
    while i > 0 {
        i -= 1;
        match bytes[i] {
            b')' => depth += 1,
            b'(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// The arguments of a call, split at top-level commas.
pub fn split_args(args: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = args;
    while let Some(at) = crate::ctor::top_level_comma(rest) {
        out.push(rest[..at].trim().to_string());
        rest = &rest[at + 1..];
    }
    if !rest.trim().is_empty() {
        out.push(rest.trim().to_string());
    }
    out
}

/// `text` with each whole identifier `from` (not a member name) replaced.
pub fn replace_identifier(text: &str, from: &str, to: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    crate::lambda::identifiers(text, |at, word| {
        if word == from {
            out.push_str(&text[last..at]);
            out.push_str(to);
            last = at + word.len();
        }
    });
    out.push_str(&text[last..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_calls_and_receivers() {
        let text = "return global::A<int, T>.M_1(x, ref c) + this.N(y) + f(((global::A.D)(d)).K);";
        let m = sites(text, "M_1");
        assert_eq!(m.len(), 1);
        assert_eq!(m[0].receiver, "global::A<int, T>");
        assert_eq!(m[0].call.as_ref().unwrap().0, "x, ref c");
        let n = sites(text, "N");
        assert_eq!(n[0].receiver, "this");
        let k = sites(text, "K");
        assert_eq!(k[0].receiver, "d");
        assert!(k[0].call.is_none());
        assert_eq!(split_args("a, f(b, c), ref d"), ["a", "f(b, c)", "ref d"]);
    }
}
