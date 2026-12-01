//! Lambdas.
//!
//! C# compilers turn a lambda into a method (`<Main>b__0_0`) on a closure
//! class or the declaring type, and the lambda expression into a delegate
//! creation over that method. The body writer marks such creations with
//! `marker`; the declaration writer then translates the method and puts it
//! back as a lambda, or leaves the method group when it cannot.
//!
//! The lambda's body refers to the closure as `this`; inside the enclosing
//! method that closure is the delegate's receiver (`l0`, a display class
//! instance), so `this` becomes the receiver and captured variables read as
//! the closure's fields. Names the body writer made up (`l0`, `v3`, labels)
//! get a prefix per nesting level so they do not meet the enclosing
//! method's.

const START: char = '\u{2}';
const SEPARATOR: char = '\u{1f}';
const END: char = '\u{3}';

/// The text standing for `new D(receiver.method)` until it is replaced.
pub fn marker(method: u32, receiver: &str, delegate: &str, fallback: &str) -> String {
    format!("{START}{method:x}{SEPARATOR}{delegate}{SEPARATOR}{receiver}{SEPARATOR}{fallback}{END}")
}

pub struct Marker {
    pub start: usize,
    pub end: usize,
    pub method: u32,
    pub delegate: String,
    pub receiver: String,
    pub fallback: String,
}

/// The outermost markers of `text`, in order.
pub fn find(text: &str) -> Vec<Marker> {
    let mut found = Vec::new();
    let mut search = 0;
    while let Some(offset) = text[search..].find(START) {
        let start = search + offset;
        // Markers do not nest: inner lambdas are expanded before an outer
        // body is written.
        let Some(length) = text[start..].find(END) else {
            break;
        };
        let end = start + length + END.len_utf8();
        let inner = &text[start + START.len_utf8()..end - END.len_utf8()];
        let parts: Vec<&str> = inner.splitn(4, SEPARATOR).collect();
        if let [method, delegate, receiver, fallback] = parts.as_slice()
            && let Ok(method) = u32::from_str_radix(method, 16)
        {
            found.push(Marker {
                start,
                end,
                method,
                delegate: delegate.to_string(),
                receiver: receiver.to_string(),
                fallback: fallback.to_string(),
            });
        }
        search = end;
    }
    found
}

/// Whether the body writer made up `word`: locals, temporaries, stack
/// slots, catch variables, labels and helpers, or one already prefixed.
pub(crate) fn is_generated(word: &str) -> bool {
    // A foreach variable named after its enumerator.
    let word = word.strip_suffix("_current").unwrap_or(word);
    let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
    if word.starts_with("L_")
        || word.starts_with("__filter")
        || word.starts_with("__pin")
        || word.starts_with("__constrained")
        || word.starts_with("__bind")
    {
        return true;
    }
    if let Some(rest) = word.strip_prefix('f')
        && let Some((depth, _)) = rest.split_once('_')
        && digits(depth)
    {
        return true;
    }
    if let Some(rest) = word.strip_prefix('s')
        && let Some((offset, index)) = rest.split_once('_')
    {
        return !offset.is_empty()
            && offset.chars().all(|c| c.is_ascii_hexdigit())
            && digits(index);
    }
    match word.split_at_checked(1) {
        Some(("l" | "v" | "e" | "t" | "f", rest)) => digits(rest),
        _ => false,
    }
}

/// Calls `visit` with each identifier of `text` outside literals that is not
/// a member name (after `.`), with its byte offset.
pub(crate) fn identifiers(text: &str, mut visit: impl FnMut(usize, &str)) {
    let bytes = text.as_bytes();
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'@';
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let quote = bytes[i];
                // A verbatim string doubles its quotes instead of escaping.
                let verbatim = i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == quote {
                        if verbatim && bytes.get(i + 1) == Some(&quote) {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    if bytes[i] == b'\\' && !verbatim {
                        i += 1;
                    }
                    i += 1;
                }
                i += 1;
            }
            b if word(b) => {
                let start = i;
                while i < bytes.len() && word(bytes[i]) {
                    i += 1;
                }
                let member = start > 0 && bytes[start - 1] == b'.';
                let number = bytes[start].is_ascii_digit();
                if !member && !number {
                    visit(start, &text[start..i]);
                }
            }
            _ => i += 1,
        }
    }
}

/// `text` with every made-up name prefixed.
pub fn rename(text: &str, prefix: &str) -> String {
    let mut out = String::with_capacity(text.len() + 64);
    let mut last = 0;
    identifiers(text, |at, word| {
        if is_generated(word) {
            out.push_str(&text[last..at]);
            out.push_str(prefix);
            out.push_str(word);
            last = at + word.len();
        }
    });
    out.push_str(&text[last..]);
    out
}

/// `text` with `this` read as `receiver`.
/// Whether `text` has the identifier `name` outside strings.
pub fn mentions(text: &str, name: &str) -> bool {
    let mut found = false;
    identifiers(text, |_, word| found |= word == name);
    found
}

pub fn substitute_this(text: &str, receiver: &str) -> String {
    let simple = receiver
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '.');
    let replacement = if simple {
        receiver.to_string()
    } else {
        format!("({receiver})")
    };
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    identifiers(text, |at, word| {
        if word == "this" {
            out.push_str(&text[last..at]);
            out.push_str(&replacement);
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
    fn renames_only_made_up_names() {
        let text = "int l0 = v3 + x.l0 + s1e_0; goto L_0010; \"l0\"";
        assert_eq!(
            rename(text, "f1_"),
            "int f1_l0 = f1_v3 + x.l0 + f1_s1e_0; goto f1_L_0010; \"l0\""
        );
    }

    #[test]
    fn markers_round_trip() {
        let text = format!(
            "a = {};",
            marker(0x1f, "l0", "global::F", "new global::F(l0.M)")
        );
        let found = find(&text);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].method, 0x1f);
        assert_eq!(found[0].receiver, "l0");
        assert_eq!(&text[found[0].end..], ";");
    }
}
