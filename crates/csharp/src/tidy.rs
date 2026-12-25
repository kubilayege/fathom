//! Object and collection initializers, and copies made for one use.
//!
//! The body writer keeps a value the IL duplicates on the stack in a
//! temporary: `new T()` followed by member stores through `dup` (an object
//! initializer) becomes `T v1 = new T(); v1.A = x; ... use(v1);`, and a copy
//! made for one compound assignment becomes `T v9 = l0; v9.P += 3;`. These
//! passes put such temporaries back into the one place that uses them.
//!
//! A temporary moves into its use only when nothing in that statement runs
//! before it would have: the text before it holds no call other than ones
//! it is the first argument of, so the order the IL ran things in stays.

use crate::ctor::occurrences;
use crate::structure::{self, Stmt};
use fathom_cil::det::HashSet;

/// Type and provenance facts from the SSA IR that enable provably
/// semantics-preserving single-use local folding.
#[derive(Default)]
pub struct FoldInfo {
    /// Locals (`l0`, ...) whose declared type is a reference type and whose
    /// every `StLoc` stores a value of that exact static type (with no `LdLocA`).
    pub exact_ref_locals: HashSet<String>,
    /// Locals (`l0`, ...) initialized once by a non-volatile `LdFld` directly
    /// on `this` (with no `LdLocA`, in a non-explicit-layout type).
    pub this_field_locals: HashSet<String>,
    /// Created types that are no `IEnumerable`: their `Add` calls cannot be
    /// a collection initializer.
    pub not_collections: HashSet<String>,
}

/// Whether `name` is one the body writer made up for a temporary or a
/// stack slot (`v12`, `s3a_0`).
pub(crate) fn is_temporary(name: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if let Some(rest) = name.strip_prefix('v') {
        return digits(rest);
    }
    if let Some(rest) = name.strip_prefix('s')
        && let Some((offset, index)) = rest.split_once('_')
    {
        return !offset.is_empty()
            && offset.bytes().all(|b| b.is_ascii_hexdigit())
            && digits(index);
    }
    false
}

/// Whether `name` is a local's name before naming (`l3`).
fn is_local(name: &str) -> bool {
    name.strip_prefix('l')
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn is_ident(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
}

/// `a = new T[N]; a[0] = x0; ...; a[N - 1] = xN-1;` as `a = new T[] {
/// x0, ..., xN-1 };`, and
/// into the one statement using it when it has one. The elements are
/// computed and stored in the same order; nothing else mentions the array
/// before the last store, so nothing sees it partly filled.
fn array_initializers(stmts: &mut Vec<Stmt>, whole: &str, is_type: &dyn Fn(&str) -> bool) {
    let mut index = 0;
    while index < stmts.len() {
        let Some((head, name, element, length)) =
            stmts.get(index).and_then(line).and_then(new_array)
        else {
            index += 1;
            continue;
        };
        let (head, name, element) = (head.to_string(), name.to_string(), element.to_string());
        if !(is_temporary(&name) || is_local(&name)) {
            index += 1;
            continue;
        }
        let mut items = Vec::new();
        let mut next = index + 1;
        while items.len() < length
            && let Some(text) = stmts.get(next).and_then(line)
            && let Some(value) = text
                .strip_prefix(&format!("{name}[{}] = ", items.len()))
                .and_then(|v| v.strip_suffix(';'))
            && occurrences(value, &name).is_empty()
        {
            items.push(structure::strip_parens(value).to_string());
            next += 1;
        }
        // An element that throws would leave the array half filled in
        // the variable; only this method's handlers could see that.
        let handled = whole.lines().any(|l| {
            let l = l.trim();
            l == "finally" || l == "catch" || l.starts_with("catch (")
        });
        // A local, a literal: no member read (a null receiver, a getter),
        // no operator, no call.
        let cannot_throw = |item: &String| {
            let number = item.trim_start_matches('-');
            is_ident(item) && !item.starts_with(|c: char| c.is_ascii_digit())
                || item == "null"
                || number.starts_with(|c: char| c.is_ascii_digit())
                    && number
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'.')
                || string_literal(item)
        };
        if length == 0 || items.len() != length || (handled && !items.iter().all(cannot_throw)) {
            index += 1;
            continue;
        }
        let value = format!("new {element}[] {{ {} }}", items.join(", "));
        let stored = next - index - 1;
        let mentions = occurrences(whole, &name).len();
        // Into its one use, as an object initializer goes.
        if mentions == stored + 2
            && let Some(use_text) = stmts.get(next).and_then(line)
            && let Some(replaced) = substitute(use_text, &name, &value, is_type)
        {
            stmts.splice(index..=next, [Stmt::Line(replaced)]);
            index += 1;
            continue;
        }
        stmts.splice(index..next, [Stmt::Line(format!("{head}{value};"))]);
        index += 1;
    }
}

/// One string literal (`"a\"b"` or `@"a""b"`), not an expression between two.
fn string_literal(text: &str) -> bool {
    if let Some(inner) = text.strip_prefix("@\"").and_then(|t| t.strip_suffix('"')) {
        let bytes = inner.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'"' {
                if bytes.get(i + 1) == Some(&b'"') {
                    i += 2;
                    continue;
                }
                return false;
            }
            i += 1;
        }
        return true;
    }
    let Some(inner) = text.strip_prefix('"').and_then(|t| t.strip_suffix('"')) else {
        return false;
    };
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return false,
            _ => i += 1,
        }
    }
    i == bytes.len()
}

/// One character literal (`'a'`, `'\n'`, `'\''`).
fn char_literal(text: &str) -> bool {
    let Some(inner) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) else {
        return false;
    };
    let bytes = inner.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'\'' => return false,
            _ => i += 1,
        }
    }
    i == bytes.len()
}

/// `[T[] ]a = new T[N];` (N an integer literal, maybe `L`): the text
/// before the creation, the array's name, its element type and length.
fn new_array(text: &str) -> Option<(&str, &str, &str, usize)> {
    let (left, value) = crate::ctor::assignment(text)?;
    let name = left.rsplit(' ').next()?;
    if !is_ident(name) || left.starts_with("ref ") {
        return None;
    }
    let inner = value.strip_prefix("new ")?.strip_suffix(']')?;
    let (element, length) = inner.rsplit_once('[')?;
    if element.is_empty()
        || element.contains(['[', '('])
        || (element.contains(' ') && !element.contains('<'))
    {
        return None;
    }
    let length = length.strip_suffix('L').unwrap_or(length);
    let length: usize = length.parse().ok()?;
    if length > 4096 {
        return None;
    }
    let head_end = text.find(value)?;
    Some((&text[..head_end], name, element, length))
}

/// `T name = value;` split into name and value.
fn declaration(line: &str) -> Option<(&str, &str)> {
    let (left, value) = crate::ctor::assignment(line)?;
    let (ty, name) = left.rsplit_once(' ')?;
    (!ty.is_empty() && !ty.starts_with("ref ") && is_ident(name)).then_some((name, value))
}

/// `text` (a statement's start) without the markers the last pass
/// resolves: an extension call's (`crate::extensions`), an interpolated
/// string's parts (`crate::interpolation`) and a delegate slot's
/// (`usings::method_group`). Each is a call to nothing: what it wraps is
/// where it is, so folding decides as it would without it.
fn without_markers(text: &str) -> String {
    let mut text = text.replace(crate::extensions::CALL, "");
    for wrapper in [
        crate::extensions::RECEIVER,
        crate::interpolation::PART,
        crate::usings::GROUP_SLOT,
        crate::usings::METHOD_GROUP,
    ] {
        let opener = format!("{wrapper}(");
        while let Some(at) = text.find(&opener) {
            let open = at + wrapper.len();
            // The matching parenthesis, if this prefix holds it.
            let mut depth = 0usize;
            let mut close = None;
            let bytes = text.as_bytes();
            let mut i = open;
            while i < bytes.len() {
                match bytes[i] {
                    b'"' | b'\'' => {
                        let quote = bytes[i];
                        i += 1;
                        while i < bytes.len() && bytes[i] != quote {
                            i += if bytes[i] == b'\\' { 2 } else { 1 };
                        }
                    }
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
            text = match close {
                Some(close) => format!(
                    "{}{}{}",
                    &text[..at],
                    &text[open + 1..close],
                    &text[close + 1..]
                ),
                None => format!("{}{}", &text[..at], &text[open + 1..]),
            };
        }
    }
    text
}

/// Whether `value`, moved into a statement in place of a variable that
/// held it, still runs in the IL's order: `before` is the statement's text
/// before the variable.
///
/// The IL computed the value first and ran the statement afterwards, so
/// whatever `before` evaluates now runs ahead of the value. That reads the
/// same only when it runs nothing and reads nothing the value can change:
///
/// - an assignment or declaration prefix of a local, `return` and `yield
///   return`;
/// - `a[i] = ` for a local array and a local or literal index, and `x.F =
///   ` for `this`, a local or a type `x` (C# reads them before the value,
///   IL after; a bad index or a null `x` throws at the store either way);
/// - the heads of calls and creations the value is an argument of, after
///   arguments that are locals or literals, with a receiver that is
///   `this`, `base`, a local or a type (`is_type` says whether a dotted name
///   is one: static members are called and stored after the arguments);
/// - the locals among these only when the value neither assigns them nor
///   passes anything by reference, the ways a value changes a local.
///
/// Anything else read before it (`this.a.F = `, `this.a.M(`, `M(this.P,
/// N(`) reads a field or runs a getter ahead of the value, which then has
/// to be [`inert`].
/// Splits `text` on `sep` outside string and character literals.
fn split_outside_quotes(text: &str, sep: u8) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                let verbatim = q == b'"' && i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == q {
                        if verbatim && bytes.get(i + 1) == Some(&b'"') {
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
            }
            b if b == sep => {
                parts.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&text[start..]);
    parts
}

/// Position of the first `" = "` outside quotes and before any `(`.
fn first_top_level_assign(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                let verbatim = q == b'"' && i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == q {
                        if verbatim && bytes.get(i + 1) == Some(&b'"') {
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
            }
            b'(' => return None,
            b' ' if text[i..].starts_with(" = ") => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Whether `text` is a numeric literal (possibly negative or parenthesized like `(-1)`).
fn numeric_literal(text: &str) -> bool {
    let text = structure::strip_parens(text);
    let digits = text.strip_prefix('-').unwrap_or(text);
    digits.starts_with(|c: char| c.is_ascii_digit())
        && digits
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.')
}

pub(crate) fn runs_nothing_before(
    before: &str,
    value: &str,
    is_type: &dyn Fn(&str) -> bool,
) -> bool {
    let before = without_markers(before);
    let mut rest = before.trim_start();
    // Locals read ahead of the value, and whether anything else is.
    let mut locals: Vec<String> = Vec::new();
    let mut members = false;
    let mut read = |text: &str| -> bool {
        let text = text.trim();
        if matches!(text, "this" | "base" | "null" | "true" | "false")
            || is_keyword_type(text)
            || is_type(text)
            || string_literal(text)
            || char_literal(text)
            || string_literal(structure::strip_parens(text))
            || numeric_literal(text)
        {
            return true;
        }
        if is_ident(text) {
            locals.push(text.to_string());
            return true;
        }
        if is_dotted(text) {
            members = true;
            return true;
        }
        false
    };
    if let Some(r) = rest.strip_prefix("return ") {
        rest = r;
    } else if let Some(r) = rest.strip_prefix("yield return ") {
        rest = r;
    } else if let Some(r) = rest.strip_prefix("throw ") {
        rest = r;
    } else if let Some(at) = first_top_level_assign(rest) {
        let left = &rest[..at];
        if let Some((array, index)) = left.strip_suffix(']').and_then(|l| l.split_once('[')) {
            // `a[i] = `.
            if !(is_local(array) || is_temporary(array))
                || !(is_ident(index) || index.bytes().all(|b| b.is_ascii_digit()))
                || !read(array)
                || !read(index)
            {
                return false;
            }
        } else if left.contains(['(', '[']) {
            return false;
        } else if !left.contains(' ')
            && let Some((receiver, member)) = left.rsplit_once('.')
            && (!is_ident(member) || !read(receiver))
        {
            // `x.F = `.
            return false;
        }
        rest = &rest[at + 3..];
    }
    // `await` applies to what follows, evaluated first.
    let rest = rest.strip_prefix("await ").unwrap_or(rest);
    // `M(`, `x.M(`, `new T(`, `M(a, 1, N<A, B>(`: before each opening
    // bracket, the arguments evaluated before it, then what it calls.
    let mut segments: Vec<&str> = split_outside_quotes(rest, b'(');
    // What follows the last `(` is either empty (first argument) or earlier
    // arguments separated by commas ending with `,` (e.g. `M("a", x, `).
    let Some(tail) = segments.pop() else {
        return false;
    };
    let tail = tail.trim();
    if !tail.is_empty() {
        if segments.is_empty() {
            return false;
        }
        let Some(prev_args) = tail.strip_suffix(',') else {
            return false;
        };
        if !top_level_pieces(prev_args).iter().all(|arg| read(arg)) {
            return false;
        }
    }
    for segment in segments {
        let pieces = top_level_pieces(segment);
        let Some((callee, arguments)) = pieces.split_last() else {
            return false;
        };
        if !arguments.iter().all(|argument| read(argument)) {
            return false;
        }
        let callee = callee.trim();
        if let Some(created) = callee.strip_prefix("new ") {
            if !is_type_name(created) {
                return false;
            }
            continue;
        }
        if !is_type_name(callee) {
            // Allow `("literal").Method(` where receiver is a parenthesized
            // string literal (e.g. `(" \t").IndexOf(`).
            if let Some(dot) = last_top_level_dot(callee)
                && is_ident(&callee[dot + 1..])
                && string_literal(structure::strip_parens(&callee[..dot]))
            {
                continue;
            }
            return false;
        }
        if let Some(dot) = last_top_level_dot(callee)
            && !read(&callee[..dot])
        {
            return false;
        }
    }
    if members && !inert(value) {
        return false;
    }
    locals.is_empty() || !passes_by_reference(value) && !locals.iter().any(|l| assigns(value, l))
}

/// Like [`runs_nothing_before`], for the prefix of an `if (...)` condition
/// before a variable: also allows leading `!`, `(`, and type casts `(T)` that
/// apply after the variable is evaluated.
fn runs_nothing_before_cond(before: &str, value: &str, is_type: &dyn Fn(&str) -> bool) -> bool {
    let mut rest = before.trim_start();
    loop {
        if let Some(r) = rest.strip_prefix('!') {
            rest = r.trim_start();
            continue;
        }
        if let Some(after_open) = rest.strip_prefix('(') {
            // Check for a type cast `(T)` (e.g. `(bool)`, `(global::UnityEngine.Object)`).
            if let Some(close) = after_open.find(')') {
                let candidate = after_open[..close].trim();
                if (is_keyword_type(candidate) || is_type_name(candidate))
                    && !after_open[close + 1..].trim_start().is_empty()
                {
                    rest = after_open[close + 1..].trim_start();
                    continue;
                }
            }
            rest = after_open.trim_start();
            continue;
        }
        break;
    }
    if rest.is_empty() {
        return true;
    }
    runs_nothing_before(rest, value, is_type)
}

/// Whether `text` assigns the local `name` (`name = `, `name += `,
/// `name++`, `--name`).
fn assigns(text: &str, name: &str) -> bool {
    occurrences(text, name).into_iter().any(|at| {
        let after = text[at + name.len()..].trim_start();
        let before = text[..at].trim_end();
        after.starts_with('=') && !after.starts_with("==")
            || [
                "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "??=", "++", "--",
            ]
            .iter()
            .any(|op| after.starts_with(op))
            || before.ends_with("++")
            || before.ends_with("--")
    })
}

/// The C# keywords that name types: `string.Concat`, `int.Parse`.
fn is_keyword_type(text: &str) -> bool {
    matches!(
        text,
        "bool"
            | "byte"
            | "sbyte"
            | "char"
            | "decimal"
            | "double"
            | "float"
            | "int"
            | "uint"
            | "long"
            | "ulong"
            | "short"
            | "ushort"
            | "object"
            | "string"
            | "nint"
            | "nuint"
    )
}

/// `a.b.c` or `global::A.B`: names joined by dots.
fn is_dotted(text: &str) -> bool {
    let text = text.strip_prefix("global::").unwrap_or(text);
    !text.is_empty() && text.split('.').all(|part| is_ident(part))
}

/// A name with type arguments (`global::A.B<C, D<E>>.F`, `M<T>`): dotted
/// names, with balanced type argument lists of such names.
fn is_type_name(text: &str) -> bool {
    let mut depth = 0i32;
    let mut previous = ' ';
    for c in text.chars() {
        match c {
            '<' if previous.is_alphanumeric() || previous == '_' => depth += 1,
            '>' if depth > 0 => depth -= 1,
            ',' | ' ' if depth > 0 => {}
            c if c.is_alphanumeric() || matches!(c, '_' | '@' | '.' | ':') => {}
            _ => return false,
        }
        previous = c;
    }
    depth == 0 && text.starts_with(|c: char| c.is_alphabetic() || c == '_' || c == '@')
}

/// Where the last dot outside type argument lists is in `text`.
fn last_top_level_dot(text: &str) -> Option<usize> {
    let mut depth = 0i32;
    let mut previous = ' ';
    let mut dot = None;
    for (i, c) in text.char_indices() {
        match c {
            '<' if previous.is_alphanumeric() || previous == '_' => depth += 1,
            '>' if depth > 0 => depth -= 1,
            '.' if depth == 0 => dot = Some(i),
            _ => {}
        }
        previous = c;
    }
    dot
}

/// `text` split at the commas outside type argument lists and literals.
fn top_level_pieces(text: &str) -> Vec<&str> {
    let mut pieces = Vec::new();
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                let verbatim = q == b'"' && i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == q {
                        if verbatim && bytes.get(i + 1) == Some(&b'"') {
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
            }
            b'<' if i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') => {
                depth += 1;
            }
            b'>' if depth > 0 => depth -= 1,
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' if depth > 0 => depth -= 1,
            b',' if depth == 0 => {
                pieces.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    pieces.push(&text[start..]);
    pieces
}

/// Whether `text` passes something by reference (`ref x`, `out x`, `&x`),
/// so that evaluating it may change a local it does not name.
pub(crate) fn passes_by_reference(text: &str) -> bool {
    // `&x` takes an address; `a & b` and `a && b` have spaces around.
    let bytes = text.as_bytes();
    let address = (0..bytes.len()).any(|i| {
        bytes[i] == b'&'
            && bytes
                .get(i + 1)
                .is_some_and(|&b| b != b' ' && b != b'&' && b != b'=')
            && (i == 0 || bytes[i - 1] != b'&')
    });
    address || !occurrences(text, "ref").is_empty() || !occurrences(text, "out").is_empty()
}

/// Whether evaluating `text` can neither run code, nor change or read
/// anything but locals, nor throw: locals, literals and the operators that
/// cannot throw (no division), grouped by parentheses. No call, creation,
/// cast, member or element access, assignment or increment.
pub(crate) fn inert(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    // The last token was an operand (a name, a literal or a closing
    // parenthesis): a `(` after one is a call, an operand after a `)` ends
    // a cast.
    let mut operand = false;
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b if !b.is_ascii() => return false,
            b' ' => i += 1,
            b'"' | b'\'' => {
                if operand {
                    return false;
                }
                let quote = b;
                i += 1;
                while i < bytes.len() && bytes[i] != quote {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                if i >= bytes.len() {
                    return false;
                }
                i += 1;
                operand = true;
            }
            b'0'..=b'9' => {
                if operand {
                    return false;
                }
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.') {
                    i += 1;
                }
                operand = true;
            }
            b if b.is_ascii_alphabetic() || b == b'_' || b == b'@' => {
                if operand {
                    return false;
                }
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'@'))
                {
                    i += 1;
                }
                // `default(T)` is a value too.
                if &text[start..i] == "default" && bytes.get(i) == Some(&b'(') {
                    let close = text[i..].find(')').map(|at| i + at);
                    match close {
                        Some(close) if is_type_name(&text[i + 1..close]) => {
                            i = close + 1;
                            operand = true;
                            continue;
                        }
                        _ => return false,
                    }
                }
                if matches!(
                    &text[start..i],
                    "new"
                        | "await"
                        | "checked"
                        | "typeof"
                        | "sizeof"
                        | "stackalloc"
                        | "ref"
                        | "out"
                        | "in"
                        | "throw"
                        | "is"
                        | "as"
                        | "delegate"
                ) || bytes.get(i) == Some(&b'.')
                {
                    return false;
                }
                operand = true;
            }
            b'(' => {
                if operand {
                    return false;
                }
                i += 1;
            }
            b')' => {
                i += 1;
                operand = true;
            }
            _ => {
                // An operator: two characters at most, none an assignment,
                // an increment, a division, an access or a lambda.
                let next = bytes.get(i + 1).copied().unwrap_or(b' ');
                let length = match [b, next] {
                    [b'=', b'='] | [b'!' | b'<' | b'>', b'='] | [b'&', b'&'] | [b'|', b'|'] => 2,
                    [b'<', b'<'] | [b'>', b'>'] | [b'?', b'?'] => 2,
                    [b'+' | b'-', n] if n == b => return false,
                    _ => 1,
                };
                if length == 1 && !b"+-*&|^~!<>?:,".contains(&b)
                    || bytes.get(i + length) == Some(&b'=')
                {
                    return false;
                }
                i += length;
                operand = false;
            }
        }
    }
    true
}

/// Puts temporaries back into their one use, in `stmts` and the blocks in
/// them. `whole` is the method's printed text, to count mentions.
pub fn fold_temporaries(stmts: &mut Vec<Stmt>, whole: &str, is_type: &dyn Fn(&str) -> bool) {
    fold_temporaries_with(stmts, whole, &FoldInfo::default(), is_type);
}

/// Like [`fold_temporaries`], with SSA type and field-load provenance facts
/// from [`FoldInfo`].
pub fn fold_temporaries_with(
    stmts: &mut Vec<Stmt>,
    whole: &str,
    info: &FoldInfo,
    is_type: &dyn Fn(&str) -> bool,
) {
    for _ in 0..4 {
        let before = stmts.clone();
        initializers(stmts, whole, info, is_type);
        array_initializers(stmts, whole, is_type);
        fold_byte_not(stmts, whole, is_type);
        copies(stmts, whole, info, is_type);
        forward_hoisted(stmts, whole, info, is_type);
        if *stmts == before {
            break;
        }
    }
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                fold_temporaries_with(then, whole, info, is_type);
                fold_temporaries_with(otherwise, whole, info, is_type);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                fold_temporaries_with(body, whole, info, is_type)
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    fold_temporaries_with(body, whole, info, is_type);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                fold_temporaries_with(body, whole, info, is_type);
                for (_, body) in handlers {
                    fold_temporaries_with(body, whole, info, is_type);
                }
            }
            _ => {}
        }
    }
}

/// The `UnityEngine.Mathf` methods the loaded modules have, for
/// [`math_calls`].
#[derive(Clone, Copy, Default)]
pub struct Mathf {
    pub clamp: bool,
    pub clamp01: bool,
    pub min: bool,
    pub max: bool,
}

/// A name or a numeric literal: what reads the same each time and runs
/// nothing.
fn plain_operand(text: &str) -> bool {
    is_ident(text)
        || (text
            .bytes()
            .all(|b| b.is_ascii_digit() || b".-fLuUE+".contains(&b))
            && text.bytes().any(|b| b.is_ascii_digit()))
        || text
            .strip_prefix("(-")
            .and_then(|t| t.strip_suffix(')'))
            .is_some_and(|t| t.bytes().all(|b| b.is_ascii_digit() || b".f".contains(&b)))
}

/// `Mathf.Clamp(v, min, max)` where the code inlined it, Unity's body
/// exactly (`if (value < min) value = min; else if (value > max) value =
/// max;`, a NaN falling through both):
///
/// ```text
/// float a = max; if (!(v > max)) { a = v; }
/// float b = min; if (!(min > v)) { b = a; }
/// ```
///
/// is `float b = Mathf.Clamp(v, min, max);` (`Clamp01(v)` for 0 and 1),
/// when `a` is used nowhere else and `v`, `min` and `max` are variables or
/// literals, so reading them once reads the same.
pub fn math_calls(stmts: &mut Vec<Stmt>, whole: &str, mathf: Mathf) {
    let mut index = 0;
    while index + 3 < stmts.len() {
        if let Some(call) = clamp_at(&stmts[index..index + 4], whole, mathf) {
            stmts.splice(index..index + 4, [Stmt::Line(call)]);
        }
        index += 1;
    }
    let mut index = 0;
    while index + 1 < stmts.len() {
        if let Some(call) = min_max_at(&stmts[index..index + 2], mathf) {
            stmts.splice(index..index + 2, [Stmt::Line(call)]);
        }
        index += 1;
    }
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                math_calls(then, whole, mathf);
                math_calls(otherwise, whole, mathf);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => math_calls(body, whole, mathf),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    math_calls(body, whole, mathf);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                math_calls(body, whole, mathf);
                for (_, body) in handlers {
                    math_calls(body, whole, mathf);
                }
            }
            _ => {}
        }
    }
}

/// `Mathf.Min` and `Mathf.Max` where the code inlined them, Unity's bodies
/// exactly (`a < b ? a : b`, `a > b ? a : b`, a NaN `b` coming through):
/// `x = b; if (!(a > b)) { x = a; }` is `x = Mathf.Min(b, a);` and
/// `x = b; if (!(b > a)) { x = a; }` is `x = Mathf.Max(b, a);`, for
/// variables and literals `a`, `b` of type float or int.
fn min_max_at(stmts: &[Stmt], mathf: Mathf) -> Option<String> {
    let [first, test] = stmts else {
        return None;
    };
    let (left, b) = line(first)?.strip_suffix(';')?.split_once(" = ")?;
    let x = match left.split_once(' ') {
        Some((ty, x)) if matches!(ty, "float" | "int") => x,
        Some(_) => return None,
        None => left,
    };
    if !is_ident(x) || !plain_operand(b) || b == x {
        return None;
    }
    let Stmt::If {
        cond,
        then,
        otherwise,
    } = test
    else {
        return None;
    };
    let [assign] = then.as_slice() else {
        return None;
    };
    let a = line(assign)?
        .strip_prefix(x)?
        .strip_prefix(" = ")?
        .strip_suffix(';')?;
    if !otherwise.is_empty() || !plain_operand(a) || a == x || a == b {
        return None;
    }
    let call = if *cond == format!("!({a} > {b})") && mathf.min {
        "Min"
    } else if *cond == format!("!({b} > {a})") && mathf.max {
        "Max"
    } else {
        return None;
    };
    // The type must be one Unity's overloads take: a declared local says
    // it; an assigned one keeps the original.
    if !left.contains(' ') {
        return None;
    }
    Some(format!(
        "{left} = global::UnityEngine.Mathf.{call}({b}, {a});"
    ))
}

fn clamp_at(stmts: &[Stmt], whole: &str, mathf: Mathf) -> Option<String> {
    let [first, upper, second, lower] = stmts else {
        return None;
    };
    // `T a = max;`
    let (left, max) = line(first)?.strip_suffix(';')?.split_once(" = ")?;
    let (ty, a) = left.split_once(' ')?;
    if !matches!(ty, "float" | "int") || !is_ident(a) || !plain_operand(max) {
        return None;
    }
    // `if (!(v > max)) { a = v; }`
    let Stmt::If {
        cond,
        then,
        otherwise,
    } = upper
    else {
        return None;
    };
    let v = cond
        .strip_prefix("!(")?
        .strip_suffix(&format!(" > {max})"))?;
    if !otherwise.is_empty() || !is_ident(v) || v == a {
        return None;
    }
    let [assign] = then.as_slice() else {
        return None;
    };
    if line(assign)? != format!("{a} = {v};") {
        return None;
    }
    // `T b = min;` (or `b = min;` for a declared `b`)
    let (left2, min) = line(second)?.strip_suffix(';')?.split_once(" = ")?;
    let b = match left2.split_once(' ') {
        Some((ty2, b)) if ty2 == ty => b,
        Some(_) => return None,
        None => left2,
    };
    if !is_ident(b) || b == a || b == v || !plain_operand(min) {
        return None;
    }
    // `if (!(min > v)) { b = a; }`
    let Stmt::If {
        cond,
        then,
        otherwise,
    } = lower
    else {
        return None;
    };
    if *cond != format!("!({min} > {v})") || !otherwise.is_empty() {
        return None;
    }
    let [assign] = then.as_slice() else {
        return None;
    };
    if line(assign)? != format!("{b} = {a};") || occurrences(whole, a).len() != 3 {
        return None;
    }
    let call = if ty == "float" && min == "0.0f" && max == "1.0f" && mathf.clamp01 {
        format!("global::UnityEngine.Mathf.Clamp01({v})")
    } else if mathf.clamp {
        format!("global::UnityEngine.Mathf.Clamp({v}, {min}, {max})")
    } else {
        return None;
    };
    Some(format!("{left2} = {call};"))
}

/// Assignments to a local of a value cast to object (boxing or a reference
/// conversion, the only casts to object C# has) or of a typed null, after
/// folding: an assignment converts implicitly, so the cast says nothing.
/// The body writer keeps these casts until here, as a local folded into
/// its use carries its value there and the value must keep the local's
/// type (`M(l0)` with `object l0 = f();` is not `M(f())`).
pub fn implicit_local_casts(stmts: &mut [Stmt]) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Line(text) => {
                if let Some(plain) = without_implicit_cast(text) {
                    *text = plain;
                }
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                implicit_local_casts(then);
                implicit_local_casts(otherwise);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => implicit_local_casts(body),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    implicit_local_casts(body);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                implicit_local_casts(body);
                for (_, body) in handlers {
                    implicit_local_casts(body);
                }
            }
            _ => {}
        }
    }
}

/// `x = (object)(e);` as `x = e;`, `x = (T)null;` as `x = null;`, and
/// `return (T)null;` / `yield return (T)null;` as `return null;` /
/// `yield return null;`.
fn without_implicit_cast(line: &str) -> Option<String> {
    let indent = &line[..line.len() - line.trim_start().len()];
    let statement = line.trim().strip_suffix(';')?;
    for keyword in ["return ", "yield return "] {
        if let Some(value) = statement.strip_prefix(keyword) {
            if let Some(ty) = value
                .strip_prefix('(')
                .and_then(|v| v.strip_suffix(")null"))
                && !ty.contains(['(', ')'])
                && !ty.ends_with('*')
            {
                return Some(format!("{indent}{keyword}null;"));
            }
            return None;
        }
    }
    let (left, value) = statement.split_once(" = ")?;
    let name = left.rsplit(' ').next()?;
    if !is_ident(name) || left.contains(['.', '[', '(']) || value.contains('"') {
        return None;
    }
    let plain = if let Some(inner) = value.strip_prefix("(object)")
        && structure::wrapped(inner)
    {
        &inner[1..inner.len() - 1]
    } else if let Some(ty) = value
        .strip_prefix('(')
        .and_then(|v| v.strip_suffix(")null"))
        && !ty.contains(['(', ')'])
        && !ty.ends_with('*')
    {
        "null"
    } else {
        return None;
    };
    Some(format!("{indent}{left} = {plain};"))
}

fn line(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::Line(text) => Some(text.trim()),
        _ => None,
    }
}

/// Replaces the one mention of `name` in `text` with `value`, if the text
/// before it runs nothing.
fn substitute(
    text: &str,
    name: &str,
    value: &str,
    is_type: &dyn Fn(&str) -> bool,
) -> Option<String> {
    // As printed: `v.P = v.P + 3;` is `v.P += 3;`, one mention.
    let text = &structure::tidy(text);
    let at = occurrences(text, name);
    let [at] = at.as_slice() else {
        return None;
    };
    if !runs_nothing_before(&text[..*at], value, is_type) {
        return None;
    }
    Some(format!(
        "{}{value}{}",
        &text[..*at],
        &text[at + name.len()..]
    ))
}

/// Whether all of `text` creates an object (`new T(…)`), with nothing read
/// from the new object (`new T(…).F()`).
fn is_creation(text: &str) -> bool {
    let Some(rest) = text.strip_prefix("new ") else {
        return false;
    };
    // The arguments' parenthesis: not one inside the type's own arguments
    // (`List<(int, int)>`).
    let mut angles = 0u32;
    let open = rest.char_indices().find(|&(_, c)| {
        match c {
            '<' => angles += 1,
            '>' => angles = angles.saturating_sub(1),
            _ => {}
        }
        c == '(' && angles == 0
    });
    open.is_some_and(|(at, _)| {
        crate::ctor::matching_close(&rest[at..], b'(', b')') == Some(rest.len() - at - 1)
    })
}

/// `T v = new T(...); v.A = x; v.B = y; use(v);` as
/// `use(new T(...) { A = x, B = y });`, and the same with `v.Add(x)` as a
/// collection initializer.
fn initializers(
    stmts: &mut Vec<Stmt>,
    whole: &str,
    info: &FoldInfo,
    is_type: &dyn Fn(&str) -> bool,
) {
    let mut index = 0;
    while index < stmts.len() {
        // A temporary's declaration, or a local's (declared or assigned:
        // a local declared at the top of the body).
        let Some((name, creation)) = stmts.get(index).and_then(line).and_then(|text| {
            declaration(text).or_else(|| crate::ctor::assignment(text).filter(|(n, _)| is_local(n)))
        }) else {
            index += 1;
            continue;
        };
        let (name, creation) = (name.to_string(), creation.to_string());
        // Closures stay variables: they become the variables they hold.
        let closure = creation
            .strip_prefix("new ")
            .and_then(|c| c.strip_suffix("()"))
            .is_some_and(crate::closures::is_closure_class);
        if !(is_temporary(&name) || is_local(&name)) || !is_creation(&creation) || closure {
            index += 1;
            continue;
        }
        let collection = !creation
            .strip_prefix("new ")
            .and_then(|c| c.split_once('('))
            .is_some_and(|(ty, _)| info.not_collections.contains(ty));
        let mut members = Vec::new();
        let mut adds = Vec::new();
        let mut next = index + 1;
        while let Some(text) = stmts.get(next).and_then(line) {
            let Some(rest) = text.strip_prefix(&format!("{name}.")) else {
                break;
            };
            if let Some(args) = rest.strip_prefix("Add(").and_then(|r| r.strip_suffix(");")) {
                if !collection || !occurrences(args, &name).is_empty() || !members.is_empty() {
                    break;
                }
                adds.push(if crate::ctor::top_level_comma(args).is_some() {
                    format!("{{ {args} }}")
                } else {
                    args.to_string()
                });
            } else if let Some((member, value)) = crate::ctor::assignment(rest)
                && is_ident(member)
                // An auto-property's backing field reads as the property
                // only through a member access (`v.F`), which the class
                // writer rewrites.
                && !member.ends_with("k__BackingField")
                && occurrences(value, &name).is_empty()
                && adds.is_empty()
            {
                members.push(format!("{member} = {}", structure::strip_parens(value)));
            } else {
                break;
            }
            next += 1;
        }
        let count = next - index - 1;
        // The temporary appears in these statements and in its one use.
        let Some(use_text) = stmts.get(next).and_then(line) else {
            index += 1;
            continue;
        };
        if count == 0 || occurrences(whole, &name).len() != count + 2 {
            index += 1;
            continue;
        }
        let items = if members.is_empty() { adds } else { members };
        let value = format!("{creation} {{ {} }}", items.join(", "));
        match substitute(use_text, &name, &value, is_type) {
            Some(replaced) => {
                stmts.splice(index..=next, [Stmt::Line(replaced)]);
            }
            None => index += 1,
        }
    }
}

/// Whether a variable sitting between `before` (trimmed right) and `after`
/// (trimmed left) occupies a whole argument, index, parenthesized slot, or
/// statement-level RHS/return/throw where outer parentheses around any
/// replacement expression are redundant in C#.
fn is_isolated_position(before: &str, after: &str) -> bool {
    if (before.ends_with('(') || before.ends_with(','))
        && (after.starts_with(')') || after.starts_with(','))
    {
        return true;
    }
    if before.ends_with('[') && after.starts_with(']') {
        return true;
    }
    if after == ";"
        && (before == "return"
            || before == "throw"
            || before == "yield return"
            || (before.ends_with('=')
                && !before.ends_with("==")
                && !before.ends_with("!=")
                && !before.ends_with("<=")
                && !before.ends_with(">=")))
    {
        return true;
    }
    false
}

/// Shared eligibility + substitution check for inlining `T name = value;`
/// into a single use in `use_text` (either a statement line or an `if`
/// condition, controlled by `is_cond`).
fn try_inline_copy(
    name: &str,
    value: &str,
    use_text: &str,
    whole: &str,
    info: &FoldInfo,
    is_type: &dyn Fn(&str) -> bool,
    is_cond: bool,
) -> Option<String> {
    let generated = is_temporary(name) || is_local(name);
    if !generated || occurrences(whole, name).len() != 2 {
        return None;
    }
    let tidy_buf;
    let use_text = if is_cond {
        use_text
    } else {
        tidy_buf = structure::tidy(use_text);
        tidy_buf.as_str()
    };
    let at_list = occurrences(use_text, name);
    let [at] = at_list.as_slice() else {
        return None;
    };
    let simple = value == "this" || is_ident(value);
    // A primary expression (a name, member access, call, object creation)
    // binds tighter than anything around it; a cast or an operator does not.
    let primary = value.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '@')
        && !value.contains(' ')
        || value.starts_with("new ")
            && value.ends_with(')')
            && value
                .split_once('(')
                .is_some_and(|(head, _)| is_type_name(&head[4..]));
    let tight = simple || structure::wrapped(value) || primary;
    let writes = occurrences(use_text, value).into_iter().any(|pos| {
        let after = use_text[pos + value.len()..].trim_start();
        let before = use_text[..pos].trim_end();
        (after.starts_with('=') && !after.starts_with("=="))
            || after.starts_with("++")
            || after.starts_with("--")
            || before.ends_with("ref")
            || before.ends_with("out")
    });
    if writes {
        return None;
    }
    let exact_ref = info.exact_ref_locals.contains(name);
    let before_raw = &use_text[..*at];
    let after_raw = &use_text[at + name.len()..];
    let before = before_raw.trim_end();
    let after = after_raw.trim_start();
    let direct_assign = (after.starts_with('=') && !after.starts_with("=="))
        || after.starts_with("++")
        || after.starts_with("--")
        || matches!(
            after.as_bytes(),
            [
                b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^',
                b'=',
                ..
            ] | [b'<' | b'>', b'<' | b'>', b'=', ..]
        );
    let target = !is_temporary(name) && !exact_ref && assigned_through(after_raw);
    let by_reference = before.ends_with("ref")
        || before.ends_with("out")
        || before.ends_with(" in")
        || before.ends_with('&')
        || direct_assign
        || target;
    if by_reference {
        return None;
    }
    let receiver = after_raw.starts_with(['.', '[', '?']) || after_raw.starts_with("->");
    let pure_struct_field_read =
        crate::structs::pure_struct_constant_type(value).is_some_and(|ty| {
            let Some(rest) = after_raw.strip_prefix('.') else {
                return false;
            };
            let field_len = rest
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count();
            let field = &rest[..field_len];
            let after_field = &rest[field_len..];
            crate::structs::constructor_fields(ty).is_some_and(|fs| fs.contains(&field))
                && !after_field.starts_with(['(', '[', '.'])
        });
    let receiver_blocked = receiver && !exact_ref && !pure_struct_field_read;
    let target_typed = value == "default"
        || value == "null"
        || value.contains(" ? ")
        || (value.contains("=>") && !value.starts_with("new "));
    if !is_temporary(name)
        && (simple || !value.ends_with(')'))
        && (receiver_blocked || target_typed)
    {
        return None;
    }
    let ordered = if is_cond {
        runs_nothing_before_cond(before_raw, value, is_type)
    } else {
        runs_nothing_before(before_raw, value, is_type)
    };
    if !ordered {
        return None;
    }
    let isolated =
        (is_cond && before.is_empty() && after.is_empty()) || is_isolated_position(before, after);
    let replacement = if tight || isolated {
        value.to_string()
    } else {
        format!("({value})")
    };
    Some(format!("{before_raw}{replacement}{after_raw}"))
}

/// Whether `text` is a postfix expression (name, member access, call, index)
/// binding tighter than prefix `!`.
fn is_postfix_expr(text: &str) -> bool {
    if !text.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '@') {
        return false;
    }
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                let verbatim = q == b'"' && i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == q {
                        if verbatim && bytes.get(i + 1) == Some(&b'"') {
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
            }
            b'(' | b'[' | b'<' => depth += 1,
            b')' | b']' | b'>' => depth -= 1,
            b' ' if depth == 0 => return false,
            _ => {}
        }
        i += 1;
    }
    depth == 0
}

/// Folds the Clang/ARM64 `mvn` + `and #1` boolean negation sequence:
/// `byte l = (byte)((((cond) ? 1 : 0) ^ 255));`
/// followed by a single use of `((byte)((((int)(l)) & 1))) != 0`
/// into `!cond` (for any bool `cond`, `((cond ? 1 : 0) ^ 255) & 1 == !cond`).
fn fold_byte_not(stmts: &mut Vec<Stmt>, whole: &str, is_type: &dyn Fn(&str) -> bool) {
    let mut index = 0;
    while index + 1 < stmts.len() {
        let folded = (|| -> Option<String> {
            let decl_line = line(&stmts[index])?;
            let (left, rhs) = crate::ctor::assignment(decl_line)?;
            let name = left.strip_prefix("byte ")?;
            if !(is_temporary(name) || is_local(name)) || occurrences(whole, name).len() != 2 {
                return None;
            }
            let inner = rhs.strip_prefix("(byte)")?;
            let xor = structure::strip_parens(inner).strip_suffix(" ^ 255")?;
            let cond = structure::strip_parens(xor).strip_suffix(" ? 1 : 0")?;
            let cond = structure::strip_parens(cond);
            if cond.is_empty() {
                return None;
            }
            let use_raw = match &stmts[index + 1] {
                Stmt::Line(t) => t,
                _ => return None,
            };
            let indent = &use_raw[..use_raw.len() - use_raw.trim_start().len()];
            let use_text = structure::tidy(use_raw.trim());
            let needle = format!("((byte)((((int)({name})) & 1))) != 0");
            let at = use_text.find(&needle)?;
            if occurrences(&use_text, name).len() != 1 {
                return None;
            }
            if !runs_nothing_before(&use_text[..at], cond, is_type) {
                return None;
            }
            let negated = if is_postfix_expr(cond) || structure::wrapped(cond) {
                format!("!{cond}")
            } else {
                format!("!({cond})")
            };
            Some(format!(
                "{indent}{}{negated}{}",
                &use_text[..at],
                &use_text[at + needle.len()..]
            ))
        })();
        if let Some(replaced) = folded {
            stmts.splice(index..=index + 1, [Stmt::Line(replaced)]);
            continue;
        }
        index += 1;
    }
}

/// `T v = e; use(v);` as `use(e);`: a variable set right before its only
/// use (in a statement or an `if` condition), where nothing in the using
/// statement runs before it would have and it is not passed by reference.
/// `e` keeps parentheses where an operator around it would bind it otherwise.
fn copies(stmts: &mut Vec<Stmt>, whole: &str, info: &FoldInfo, is_type: &dyn Fn(&str) -> bool) {
    let mut index = 0;
    while index + 1 < stmts.len() {
        let Some((name, value)) = line(&stmts[index]).and_then(declaration) else {
            index += 1;
            continue;
        };
        let (name, value) = (name.to_string(), value.to_string());
        match &stmts[index + 1] {
            Stmt::Line(next_text) => {
                if let Some(replaced) =
                    try_inline_copy(&name, &value, next_text.trim(), whole, info, is_type, false)
                {
                    stmts.splice(index..=index + 1, [Stmt::Line(replaced)]);
                    index = index.saturating_sub(1);
                    continue;
                }
            }
            Stmt::If { cond, .. } => {
                if let Some(replaced) =
                    try_inline_copy(&name, &value, cond, whole, info, is_type, true)
                {
                    if let Stmt::If { cond, .. } = &mut stmts[index + 1] {
                        *cond = replaced;
                    }
                    stmts.remove(index);
                    index = index.saturating_sub(1);
                    continue;
                }
            }
            _ => {}
        }
        index += 1;
    }
}

/// Whether `stmt` is a pure statement line that cannot observe, throw before,
/// or mutate `this.<field>`.
fn non_interfering_with_this_field(stmt: &Stmt, field: &str) -> bool {
    let Some(text) = line(stmt) else {
        return false;
    };
    let Some((left, right)) = crate::ctor::assignment(text) else {
        return false;
    };
    let right_pure = inert(right)
        || right == "default"
        || right.starts_with("default(") && right.ends_with(')')
        || right == "null"
        || (right.starts_with('(')
            && right.ends_with(")null")
            && !right[1..right.len() - 5].contains(['(', ')']))
        || crate::structs::pure_struct_constant_type(right).is_some()
        || crate::structs::pure_struct_constant_lane(right).is_some();
    if !right_pure {
        return false;
    }
    // Local declaration or plain local assignment (`T x = pure;` or `x = pure;`).
    if let Some((ty, var)) = left.rsplit_once(' ') {
        return !ty.starts_with("ref ") && is_ident(var);
    }
    if is_ident(left) {
        return true;
    }
    // Store to a distinct instance field on `this` (`this.other = pure;`).
    if let Some(other) = left.strip_prefix("this.") {
        return is_ident(other) && other != field;
    }
    false
}

/// Forward-inlines single-use hoisted locals across non-interfering statements
/// in the same block:
/// 1. Pure Unity struct constant lane reads (`float l1 = Vector3.one.x;`)
///    across any intervening `Stmt::Line`s.
/// 2. Non-volatile `this.<field>` loads (`T l0 = this.field;`) across
///    provably non-interfering pure local/distinct-field statements.
fn forward_hoisted(
    stmts: &mut Vec<Stmt>,
    whole: &str,
    info: &FoldInfo,
    is_type: &dyn Fn(&str) -> bool,
) {
    let mut index = 0;
    while index + 2 <= stmts.len() {
        let Some((name, value)) = line(&stmts[index]).and_then(declaration) else {
            index += 1;
            continue;
        };
        let (name, value) = (name.to_string(), value.to_string());
        if !(is_temporary(&name) || is_local(&name)) || occurrences(whole, &name).len() != 2 {
            index += 1;
            continue;
        }
        let pure_lane = crate::structs::pure_struct_constant_lane(&value).is_some();
        let this_field = (!pure_lane && info.this_field_locals.contains(&name))
            .then(|| value.strip_prefix("this.").filter(|f| is_ident(f)))
            .flatten()
            .map(str::to_string);
        if !pure_lane && this_field.is_none() {
            index += 1;
            continue;
        }
        let mut target_idx = None;
        for j in index + 1..stmts.len() {
            let mentions_here = match &stmts[j] {
                Stmt::Line(t) => !occurrences(t, &name).is_empty(),
                Stmt::If { cond, .. } => !occurrences(cond, &name).is_empty(),
                _ => false,
            };
            if mentions_here {
                target_idx = Some(j);
                break;
            }
            if pure_lane {
                if !matches!(stmts[j], Stmt::Line(_)) {
                    break;
                }
            } else if let Some(ref field) = this_field
                && !non_interfering_with_this_field(&stmts[j], field)
            {
                break;
            }
        }
        let Some(use_idx) = target_idx else {
            index += 1;
            continue;
        };
        if use_idx == index + 1 && !pure_lane {
            // Adjacent non-constant case is handled by `copies`.
            index += 1;
            continue;
        }
        let replaced = match &stmts[use_idx] {
            Stmt::Line(t) => {
                if pure_lane {
                    // A pure constant lane read can replace its single use at
                    // any read position in the statement (even after earlier
                    // arguments or subexpressions).
                    let tidy_t = structure::tidy(t.trim());
                    let at_list = occurrences(&tidy_t, &name);
                    if let [at] = at_list.as_slice() {
                        let before_raw = &tidy_t[..*at];
                        let after_raw = &tidy_t[at + name.len()..];
                        let before = before_raw.trim_end();
                        let after = after_raw.trim_start();
                        let by_ref = before.ends_with("ref")
                            || before.ends_with("out")
                            || before.ends_with(" in")
                            || before.ends_with('&')
                            || (after.starts_with('=') && !after.starts_with("=="))
                            || after.starts_with("++")
                            || after.starts_with("--");
                        if !by_ref {
                            Some(format!("{before_raw}{value}{after_raw}"))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    try_inline_copy(&name, &value, t.trim(), whole, info, is_type, false)
                }
            }
            Stmt::If { cond, .. } => {
                try_inline_copy(&name, &value, cond, whole, info, is_type, true)
            }
            _ => None,
        };
        if let Some(new_text) = replaced {
            match &mut stmts[use_idx] {
                Stmt::Line(t) => *t = new_text,
                Stmt::If { cond, .. } => *cond = new_text,
                _ => {}
            }
            stmts.remove(index);
            continue;
        }
        index += 1;
    }
}

/// Whether `after` (the text after a variable) assigns to a member or an
/// element of it: `.F = x`, `.F += x`, `[i]++`.
fn assigned_through(after: &str) -> bool {
    let bytes = after.as_bytes();
    let mut i = 0;
    let mut accessed = false;
    loop {
        match bytes.get(i) {
            Some(b'.') => {
                i += 1;
                while bytes
                    .get(i)
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'@')
                {
                    i += 1;
                }
                accessed = true;
            }
            Some(b'[') => {
                let mut depth = 0;
                while let Some(&b) = bytes.get(i) {
                    match b {
                        b'[' => depth += 1,
                        b']' => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                accessed = true;
            }
            _ => break,
        }
    }
    let rest = after[i..].trim_start();
    accessed
        && ((rest.starts_with('=') && !rest.starts_with("=="))
            || [
                "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "??=", "++", "--",
            ]
            .iter()
            .any(|op| rest.starts_with(op)))
}

/// Reflection round trips through handles, without the handle:
/// `Type.GetTypeFromHandle(typeof(T).TypeHandle)` is `typeof(T)`, and a
/// member found by reflection need not go through its handle and back.
pub fn handles(text: &str) -> String {
    const CALLS: [(&str, &str); 3] = [
        ("global::System.Type.GetTypeFromHandle(", ".TypeHandle"),
        (
            "global::System.Reflection.FieldInfo.GetFieldFromHandle(",
            ".FieldHandle",
        ),
        (
            "global::System.Reflection.MethodBase.GetMethodFromHandle(",
            ".MethodHandle",
        ),
    ];
    let mut text = text.to_string();
    for (call, handle) in CALLS {
        let mut from = 0;
        while let Some(found) = text[from..].find(call) {
            let at = from + found;
            let open = at + call.len() - 1;
            let Some(close) = crate::local_functions::closing(&text, open) else {
                break;
            };
            let args = &text[open + 1..close];
            // The handle, and for a member of a generic type its type's
            // handle, which the reflection lookup already has.
            let first = crate::ctor::top_level_comma(args).map_or(args, |c| &args[..c]);
            let Some(inner) = first.trim().strip_suffix(handle) else {
                from = close;
                continue;
            };
            let replacement = inner.to_string();
            text.replace_range(at..=close, &replacement);
            from = at + replacement.len();
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_casts_on_local_assignments() {
        assert_eq!(
            without_implicit_cast("    object l0 = (object)(A());").as_deref(),
            Some("    object l0 = A();")
        );
        assert_eq!(
            without_implicit_cast("l1 = (global::Foo)null;").as_deref(),
            Some("l1 = null;")
        );
        assert_eq!(without_implicit_cast("this.f = (object)(x);"), None);
        assert_eq!(without_implicit_cast("l2 = (object)(a) + b;"), None);
        assert_eq!(without_implicit_cast("int* p = (int*)null;"), None);
    }

    /// The types of these tests.
    fn is_type(text: &str) -> bool {
        matches!(
            text,
            "global::E" | "global::UnityEngine.Debug" | "global::T<int>"
        )
    }

    fn lines(text: &[&str]) -> Vec<Stmt> {
        text.iter().map(|t| Stmt::Line(t.to_string())).collect()
    }

    fn printed(stmts: &[Stmt]) -> String {
        let mut out = Vec::new();
        structure::print(stmts, 0, &mut out);
        out.join("\n")
    }

    #[test]
    fn object_initializer() {
        let mut stmts = lines(&[
            "P v1 = new P(1);",
            "v1.A = 2;",
            "v1.B = (x + 1);",
            "P l0 = v1;",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "P l0 = new P(1) { A = 2, B = x + 1 };");
    }

    #[test]
    fn no_object_initializer_after_a_call_on_the_new_object() {
        let kept = [
            "S l0 = new G(\")\").GetComponent<S>();",
            "l0.A = 2;",
            "return l0;",
        ];
        let mut stmts = lines(&kept);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), kept.join("\n"));
        assert!(is_creation("new L<(int, int)>(F(1), \"(\")"));
    }

    #[test]
    fn locals_and_arrays_initialized_in_place() {
        // A local filled for one use, its element value computed between.
        let mut stmts = lines(&[
            "l0 = new object[3L];",
            "l0[0] = a;",
            "string v2 = F(b);",
            "l0[1] = v2;",
            "l0[2] = (c + 1);",
            "Log(l0);",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "Log(new object[] { a, F(b), c + 1 });");
        // A local kept, set by an object initializer.
        let mut stmts = lines(&["l3 = new P();", "l3.A = G();", "return l3;"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "return new P() { A = G() };");
        // A missing element, or an element reading the array: kept.
        let kept = [
            "l0 = new int[2L];",
            "l0[0] = 1;",
            "l0[1] = l0.Length;",
            "Use(l0);",
        ];
        let mut stmts = lines(&kept);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), kept.join("\n"));
        // An array read later stays a variable, initialized where it was
        // made; under a handler only with elements that cannot throw.
        let mut stmts = lines(&[
            "l0 = new int[2L];",
            "l0[0] = 1;",
            "l0[1] = n;",
            "Use(l0);",
            "Use(l0);",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(
            printed(&stmts),
            "l0 = new int[] { 1, n };\nUse(l0);\nUse(l0);"
        );
    }

    #[test]
    fn collection_initializer_in_a_call() {
        let mut stmts = lines(&[
            "L v2 = new L();",
            "v2.Add(1);",
            "v2.Add(2, 3);",
            "M(v2, F());",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "M(new L() { 1, { 2, 3 } }, F());");
    }

    #[test]
    fn order_is_kept() {
        let mut stmts = lines(&["P v1 = new P();", "v1.A = 2;", "M(F(), v1);"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(stmts.len(), 3);
    }

    #[test]
    fn inlined_clamps() {
        let mathf = Mathf {
            clamp: true,
            clamp01: true,
            min: true,
            max: true,
        };
        let text = "float num2 = 1.0f;\nif (!(num > 1.0f))\n{\nnum2 = num;\n}\nfloat num3 = 0.0f;\nif (!(0.0f > num))\n{\nnum3 = num2;\n}\nm = num3;";
        let mut stmts = vec![
            Stmt::Line("float num2 = 1.0f;".into()),
            Stmt::If {
                cond: "!(num > 1.0f)".into(),
                then: vec![Stmt::Line("num2 = num;".into())],
                otherwise: vec![],
            },
            Stmt::Line("float num3 = 0.0f;".into()),
            Stmt::If {
                cond: "!(0.0f > num)".into(),
                then: vec![Stmt::Line("num3 = num2;".into())],
                otherwise: vec![],
            },
            Stmt::Line("m = num3;".into()),
        ];
        math_calls(&mut stmts, text, mathf);
        assert_eq!(
            printed(&stmts),
            "float num3 = global::UnityEngine.Mathf.Clamp01(num);\nm = num3;"
        );
        // The other order is not Unity's: with min > max it picks max.
        let mut stmts = vec![
            Stmt::Line("int a = lo;".into()),
            Stmt::If {
                cond: "!(lo > v)".into(),
                then: vec![Stmt::Line("a = v;".into())],
                otherwise: vec![],
            },
            Stmt::Line("int b = hi;".into()),
            Stmt::If {
                cond: "!(v > hi)".into(),
                then: vec![Stmt::Line("b = a;".into())],
                otherwise: vec![],
            },
        ];
        math_calls(&mut stmts, "int a = lo; a = v; b = a;", mathf);
        // (The second pair is a Min on its own.)
        assert_eq!(stmts.len(), 3);
        let mut stmts = vec![
            Stmt::Line("float num = limit;".into()),
            Stmt::If {
                cond: "!(speed > limit)".into(),
                then: vec![Stmt::Line("num = speed;".into())],
                otherwise: vec![],
            },
        ];
        math_calls(&mut stmts, "", mathf);
        assert_eq!(
            printed(&stmts),
            "float num = global::UnityEngine.Mathf.Min(limit, speed);"
        );
    }

    #[test]
    fn delegate_slots_keep_the_order() {
        // `F()` runs before the slot: the creation does not move past it.
        assert!(!runs_nothing_before("M(F(), __mgslot__(", "v", &is_type));
        assert!(runs_nothing_before("M(a, __mgslot__(", "v", &is_type));
        assert!(!runs_nothing_before(
            "M(a, __mgslot__(",
            "F(ref a)",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "M(this.F, __mgslot__(",
            "new Action(this.M)",
            &is_type
        ));
        assert!(runs_nothing_before("x.M(__mgslot__(", "v", &is_type));
        // Markers the last pass resolves change nothing here.
        assert!(runs_nothing_before(
            "_ = global::E.__extcall__Join(__extrecv__(s2), global::E.__extcall__SetEase<T>(__extrecv__(",
            "v",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "string.Concat(__interp__(F()), __interp__(",
            "v",
            &is_type
        ));
    }

    #[test]
    fn what_runs_before_the_value_keeps_its_place() {
        // `a[i] = `: C# reads the array and the index before the value,
        // which must not change them.
        assert!(runs_nothing_before("l0[l1] = ", "F(l2)", &is_type));
        assert!(!runs_nothing_before("l0[l1] = ", "Next(ref l1)", &is_type));
        assert!(!runs_nothing_before(
            "l0[l1] = ",
            "Resize(ref l0, 4)",
            &is_type
        ));
        assert!(!runs_nothing_before("l0[l1] = ", "F(ref l5)", &is_type));
        assert!(!runs_nothing_before("l0[l1] = ", "l1++", &is_type));
        // A member read before the value: only an inert value moves past
        // it.
        assert!(!runs_nothing_before(
            "this.target.position = ",
            "MutateTarget()",
            &is_type
        ));
        assert!(runs_nothing_before(
            "this.target.position = ",
            "l3 + 1",
            &is_type
        ));
        assert!(runs_nothing_before(
            "this.position = ",
            "MutateTarget()",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "this.target.Prop.M(",
            "SideEffect()",
            &is_type
        ));
        assert!(runs_nothing_before("this.M(", "SideEffect()", &is_type));
        assert!(runs_nothing_before("l0.M(", "SideEffect()", &is_type));
        assert!(!runs_nothing_before(
            "l0.M(",
            "SideEffect(out l0)",
            &is_type
        ));
        assert!(!runs_nothing_before("l0.M(", "SideEffect(&l5)", &is_type));
        // Reading a local in the value is not changing it.
        assert!(runs_nothing_before("l0.M(", "F(l0, l1 & 1)", &is_type));
        // A static member of a type reads nothing first.
        assert!(runs_nothing_before(
            "global::UnityEngine.Debug.Log(",
            "F()",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "global::UnityEngine.Debug.Instance.Log(",
            "F()",
            &is_type
        ));
        assert!(runs_nothing_before(
            "global::T<int>.M<global::A, int>(",
            "F()",
            &is_type
        ));
        assert!(runs_nothing_before("string.Concat(", "F()", &is_type));
        // Commas only inside type arguments.
        assert!(!runs_nothing_before(
            "M(this.Prop, N(",
            "SideEffect()",
            &is_type
        ));
        assert!(runs_nothing_before("M(this.Prop, N(", "l2", &is_type));
        assert!(runs_nothing_before(
            "M(l2, 1, N<A, B>(",
            "SideEffect()",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "M(l2, N(",
            "SideEffect(ref l2)",
            &is_type
        ));
        assert!(!runs_nothing_before(
            "M(l2 < l3, N(",
            "SideEffect()",
            &is_type
        ));
    }

    #[test]
    fn inert_values() {
        for text in [
            "l3 + 1",
            "(l3 - l4) * 2.5f",
            "\"a\"",
            "-l3",
            "l3 == 0 ? 1 : l4",
            "a, b",
            "default",
            "default(global::UnityEngine.Color)",
            "l2 & 1L",
        ] {
            assert!(inert(text), "{text}");
        }
        for text in [
            "l3 / l4",
            "l3 % 2",
            "l3.x",
            "F()",
            "(global::T)l3",
            "l3++",
            "l3 = 2",
            "l3 += 2",
            "new global::P()",
            "l3[0]",
            "x => x",
            "l3?.x",
        ] {
            assert!(!inert(text), "{text}");
        }
    }

    #[test]
    fn values_move_only_past_what_they_cannot_change() {
        // A local the value changes by reference is read after it.
        let mut stmts = lines(&["int l3 = Next(ref l1);", "l0[l1] = l3;"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(stmts.len(), 2);
        // A field read after the call that may change it.
        let mut stmts = lines(&["int l3 = F();", "this.t.M(l3);"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(stmts.len(), 2);
        let mut stmts = lines(&["int l3 = F();", "l0.M(l3);"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "l0.M(F());");
    }

    #[test]
    fn array_elements_that_may_throw_in_a_try_stay_stores() {
        let body = ["l0 = new string[2];", "l0[0] = \"ok\";"];
        for last in ["l0[1] = l1.Name;", "l0[1] = \"a\" + F() + \"b\";"] {
            let whole = format!(
                "try\n{{\n{}\n{last}\n}}\nfinally\n{{\nM(l0);\n}}",
                body.join("\n")
            );
            let mut stmts = lines(&[body[0], body[1], last]);
            array_initializers(&mut stmts, &whole, &is_type);
            assert_eq!(stmts.len(), 3, "{last}");
        }
        let last = "l0[1] = l1;";
        let whole = format!(
            "try\n{{\n{}\n{last}\n}}\nfinally\n{{\nM(l0);\n}}",
            body.join("\n")
        );
        let mut stmts = lines(&[body[0], body[1], last]);
        array_initializers(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "l0 = new string[] { \"ok\", l1 };");
    }

    #[test]
    fn locals_fold_into_value_uses() {
        let mut stmts = lines(&["int l0 = 30;", "return l0;"]);
        fold_temporaries(&mut stmts, "int l0 = 30;\nreturn l0;", &is_type);
        assert_eq!(printed(&stmts), "return 30;");
        let mut stmts = lines(&["Foo l1 = this;", "M(l1);"]);
        fold_temporaries(&mut stmts, "Foo l1 = this;\nM(l1);", &is_type);
        assert_eq!(printed(&stmts), "M(this);");
        // A struct copy whose method may change it stays a copy.
        let mut stmts = lines(&["S l2 = this.s;", "l2.Move();"]);
        fold_temporaries(&mut stmts, "S l2 = this.s;\nl2.Move();", &is_type);
        assert_eq!(printed(&stmts), "S l2 = this.s;\nl2.Move();");
    }

    #[test]
    fn copies_for_one_use() {
        let mut stmts = lines(&["P v9 = l0;", "v9.Visits += 3;"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "l0.Visits += 3;");
    }

    #[test]
    fn does_not_inline_into_assignment_lhs() {
        let mut stmts = lines(&["object l0 = (object)(A());", "l0 = (object)(B());"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(stmts.len(), 2);
    }

    #[test]
    fn folds_throw_multi_arg_refs_if_cond_and_byte_not() {
        // `throw` temporary folds cleanly.
        let mut stmts = lines(&[
            "global::System.NotSupportedException l0 = new global::System.NotSupportedException();",
            "throw l0;",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(
            printed(&stmts),
            "throw new global::System.NotSupportedException();"
        );

        // Multi-argument call with string literal + exact-ref receiver folds in one pass.
        let mut info = FoldInfo::default();
        info.exact_ref_locals.insert("l0".into());
        let mut stmts = lines(&[
            "global::AndroidJavaClass l0 = this.pluginClass;",
            "object[] l1 = new object[1L];",
            "l1[0] = this.instanceName;",
            "return l0.CallStatic<long>(\"getSessionId\", l1);",
        ]);
        let whole = printed(&stmts);
        fold_temporaries_with(&mut stmts, &whole, &info, &is_type);
        assert_eq!(
            printed(&stmts),
            "return this.pluginClass.CallStatic<long>(\"getSessionId\", new object[] { this.instanceName });"
        );

        // Hoisted `this.field` folds forward across distinct field store into `if` cond,
        // but NOT across a write to the same field.
        let mut info = FoldInfo::default();
        info.this_field_locals.insert("l0".into());
        let mut stmts = vec![
            Stmt::Line("global::Fx l0 = this.deathFX;".into()),
            Stmt::Line("this.dead = false;".into()),
            Stmt::If {
                cond: "(bool)((global::UnityEngine.Object)(l0))".into(),
                then: vec![Stmt::Line("this.deathFX.Revive();".into())],
                otherwise: vec![],
            },
        ];
        let whole = printed(&stmts);
        fold_temporaries_with(&mut stmts, &whole, &info, &is_type);
        assert_eq!(stmts.len(), 2);
        assert!(matches!(
            &stmts[1],
            Stmt::If { cond, .. } if cond == "(bool)((global::UnityEngine.Object)(this.deathFX))"
        ));

        let mut stmts_conflict = vec![
            Stmt::Line("global::Fx l0 = this.deathFX;".into()),
            Stmt::Line("this.deathFX = null;".into()),
            Stmt::If {
                cond: "l0 != null".into(),
                then: vec![Stmt::Line("Run();".into())],
                otherwise: vec![],
            },
        ];
        let whole = printed(&stmts_conflict);
        fold_temporaries_with(&mut stmts_conflict, &whole, &info, &is_type);
        assert_eq!(stmts_conflict.len(), 3);

        // `return (T)null;` simplifies to `return null;`, pointer stays typed.
        assert_eq!(
            without_implicit_cast("    return (string)null;").as_deref(),
            Some("    return null;")
        );
        assert_eq!(without_implicit_cast("    return (int*)null;"), None);

        // Clang ARM64 `byte ^ 255` + `& 1` boolean negation folds to `!cond`.
        let mut stmts = lines(&[
            "byte l0 = (byte)((((string.IsNullOrEmpty(this.id)) ? 1 : 0) ^ 255));",
            "return ((byte)((((int)(l0)) & 1))) != 0;",
        ]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole, &is_type);
        assert_eq!(printed(&stmts), "return !string.IsNullOrEmpty(this.id);");
    }
}
