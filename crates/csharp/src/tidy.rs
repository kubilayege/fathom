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

/// Whether `name` is one the body writer made up for a temporary or a
/// stack slot (`v12`, `s3a_0`).
fn is_temporary(name: &str) -> bool {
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

fn is_ident(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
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

/// Whether the text of a statement before a temporary runs nothing first:
/// an assignment or declaration prefix, `return`, and the heads of calls
/// the temporary is the first argument of.
fn runs_nothing_before(before: &str) -> bool {
    let before = without_markers(before);
    let mut rest = before.trim_start();
    if let Some(r) = rest.strip_prefix("return ") {
        rest = r;
    } else if let Some(r) = rest.strip_prefix("yield return ") {
        rest = r;
    } else if let Some(at) = rest.find(" = ") {
        let left = &rest[..at];
        if left.contains('(') || left.contains('[') {
            return false;
        }
        rest = &rest[at + 3..];
    }
    // `await` applies to what follows, evaluated first.
    let rest = rest.strip_prefix("await ").unwrap_or(rest);
    // `M(`, `x.M(`, `new T(`: each opening bracket right after a name.
    let mut word = String::new();
    for c in rest.chars() {
        if c.is_alphanumeric() || matches!(c, '_' | '.' | ':' | '@' | '<' | '>' | ',' | ' ') {
            word.push(c);
            continue;
        }
        if c == '(' && !word.trim().is_empty() && !word.trim().ends_with(',') {
            word.clear();
            continue;
        }
        return false;
    }
    word.trim().is_empty()
}

/// Puts temporaries back into their one use, in `stmts` and the blocks in
/// them. `whole` is the method's printed text, to count mentions.
pub fn fold_temporaries(stmts: &mut Vec<Stmt>, whole: &str) {
    initializers(stmts, whole);
    copies(stmts, whole);
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                fold_temporaries(then, whole);
                fold_temporaries(otherwise, whole);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => fold_temporaries(body, whole),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    fold_temporaries(body, whole);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                fold_temporaries(body, whole);
                for (_, body) in handlers {
                    fold_temporaries(body, whole);
                }
            }
            _ => {}
        }
    }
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

/// `x = (object)(e);` as `x = e;` and `x = (T)null;` as `x = null;`, with
/// or without a declaration, for a local `x` (a name, not a member).
fn without_implicit_cast(line: &str) -> Option<String> {
    let indent = &line[..line.len() - line.trim_start().len()];
    let statement = line.trim().strip_suffix(';')?;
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
fn substitute(text: &str, name: &str, value: &str) -> Option<String> {
    // As printed: `v.P = v.P + 3;` is `v.P += 3;`, one mention.
    let text = &structure::tidy(text);
    let at = occurrences(text, name);
    let [at] = at.as_slice() else {
        return None;
    };
    if !runs_nothing_before(&text[..*at]) {
        return None;
    }
    Some(format!(
        "{}{value}{}",
        &text[..*at],
        &text[at + name.len()..]
    ))
}

/// `T v = new T(...); v.A = x; v.B = y; use(v);` as
/// `use(new T(...) { A = x, B = y });`, and the same with `v.Add(x)` as a
/// collection initializer.
fn initializers(stmts: &mut Vec<Stmt>, whole: &str) {
    let mut index = 0;
    while index < stmts.len() {
        let Some((name, creation)) = stmts.get(index).and_then(line).and_then(declaration) else {
            index += 1;
            continue;
        };
        let (name, creation) = (name.to_string(), creation.to_string());
        // Closures stay variables: they become the variables they hold.
        let closure = creation
            .strip_prefix("new ")
            .and_then(|c| c.strip_suffix("()"))
            .is_some_and(crate::closures::is_closure_class);
        if !is_temporary(&name)
            || !creation.starts_with("new ")
            || !creation.ends_with(')')
            || closure
        {
            index += 1;
            continue;
        }
        let mut members = Vec::new();
        let mut adds = Vec::new();
        let mut next = index + 1;
        while let Some(text) = stmts.get(next).and_then(line) {
            let Some(rest) = text.strip_prefix(&format!("{name}.")) else {
                break;
            };
            if let Some(args) = rest.strip_prefix("Add(").and_then(|r| r.strip_suffix(");")) {
                if !occurrences(args, &name).is_empty() || !members.is_empty() {
                    break;
                }
                adds.push(if crate::ctor::top_level_comma(args).is_some() {
                    format!("{{ {args} }}")
                } else {
                    args.to_string()
                });
            } else if let Some((member, value)) = crate::ctor::assignment(rest)
                && is_ident(member)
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
        match substitute(use_text, &name, &value) {
            Some(replaced) => {
                stmts.splice(index..=next, [Stmt::Line(replaced)]);
            }
            None => index += 1,
        }
    }
}

/// `T v = e; use(v);` as `use(e);`: a variable set right before its only
/// use, where nothing in the using statement runs before it would have and
/// it is not passed by reference. `e` keeps parentheses where an operator
/// around it would bind it otherwise.
fn copies(stmts: &mut Vec<Stmt>, whole: &str) {
    let mut index = 0;
    while index + 1 < stmts.len() {
        let Some((name, value)) = line(&stmts[index]).and_then(declaration) else {
            index += 1;
            continue;
        };
        let (name, value) = (name.to_string(), value.to_string());
        let simple = value == "this" || is_ident(&value);
        // A primary expression (a name, member access, call, creation)
        // binds tighter than anything around it; a cast or an operator
        // does not.
        let primary = value.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '@')
            && !value.contains(' ')
            || value.starts_with("new ") && value.ends_with(')') && {
                let head = value.split('(').next().unwrap_or(&value);
                !head[4..].contains(' ')
            };
        let tight = simple || structure::wrapped(&value) || primary;
        let Some(use_text) = line(&stmts[index + 1]).map(structure::tidy) else {
            index += 1;
            continue;
        };
        let use_text = use_text.as_str();
        // The copy is read once, right after, while the variable keeps its
        // value.
        let writes = |text: &str| {
            occurrences(text, &value).into_iter().any(|at| {
                let after = text[at + value.len()..].trim_start();
                let before = text[..at].trim_end();
                (after.starts_with('=') && !after.starts_with("=="))
                    || after.starts_with("++")
                    || after.starts_with("--")
                    || before.ends_with("ref")
                    || before.ends_with("out")
            })
        };
        let generated = is_temporary(&name)
            || name
                .strip_prefix('l')
                .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        // Passed by reference, or written through (`v.F = x` on a struct
        // copy): the variable itself is needed. A temporary written through
        // holds a reference (IL stores into a struct only by address).
        let by_reference = occurrences(use_text, &name).first().is_some_and(|&at| {
            let before = use_text[..at].trim_end();
            let after = use_text[at + name.len()..].trim_start();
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
            let target = !is_temporary(&name) && assigned_through(&use_text[at + name.len()..]);
            before.ends_with("ref")
                || before.ends_with("out")
                || before.ends_with(" in")
                || before.ends_with('&')
                || direct_assign
                || target
        });
        // A local is a copy (of a struct, maybe) its use could change in
        // place: one whose value is not a call goes only where the use
        // reads it as a value, not as the receiver of a member or element.
        let receiver = occurrences(use_text, &name).first().is_some_and(|&at| {
            let after = &use_text[at + name.len()..];
            after.starts_with(['.', '[', '?']) || after.starts_with("->")
        });
        // A value whose type comes from where it goes (`default`, `null`, a
        // conditional, a lambda) would bind another way in the use.
        let target_typed = value == "default"
            || value == "null"
            || value.contains(" ? ")
            || (value.contains("=>") && !value.starts_with("new "));
        if !generated
            || (!is_temporary(&name)
                && (simple || !value.ends_with(')'))
                && (receiver || target_typed))
            || occurrences(whole, &name).len() != 2
            || writes(use_text)
            || by_reference
        {
            index += 1;
            continue;
        }
        let value = if tight { value } else { format!("({value})") };
        match substitute(use_text, &name, &value) {
            Some(replaced) => {
                stmts.splice(index..=index + 1, [Stmt::Line(replaced)]);
            }
            None => index += 1,
        }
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
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(printed(&stmts), "P l0 = new P(1) { A = 2, B = x + 1 };");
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
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(printed(&stmts), "M(new L() { 1, { 2, 3 } }, F());");
    }

    #[test]
    fn order_is_kept() {
        let mut stmts = lines(&["P v1 = new P();", "v1.A = 2;", "M(F(), v1);"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(stmts.len(), 3);
    }

    #[test]
    fn delegate_slots_keep_the_order() {
        // `F()` runs before the slot: the creation does not move past it.
        assert!(!runs_nothing_before("M(F(), __mgslot__("));
        assert!(!runs_nothing_before("M(a, __mgslot__("));
        assert!(runs_nothing_before("x.M(__mgslot__("));
        // Markers the last pass resolves change nothing here.
        assert!(runs_nothing_before(
            "_ = global::E.__extcall__Join(__extrecv__(s2), global::E.__extcall__SetEase<T>(__extrecv__("
        ));
        assert!(!runs_nothing_before(
            "string.Concat(__interp__(F()), __interp__("
        ));
    }

    #[test]
    fn locals_fold_into_value_uses() {
        let mut stmts = lines(&["int l0 = 30;", "return l0;"]);
        fold_temporaries(&mut stmts, "int l0 = 30;\nreturn l0;");
        assert_eq!(printed(&stmts), "return 30;");
        let mut stmts = lines(&["Foo l1 = this;", "M(l1);"]);
        fold_temporaries(&mut stmts, "Foo l1 = this;\nM(l1);");
        assert_eq!(printed(&stmts), "M(this);");
        // A struct copy whose method may change it stays a copy.
        let mut stmts = lines(&["S l2 = this.s;", "l2.Move();"]);
        fold_temporaries(&mut stmts, "S l2 = this.s;\nl2.Move();");
        assert_eq!(printed(&stmts), "S l2 = this.s;\nl2.Move();");
    }

    #[test]
    fn copies_for_one_use() {
        let mut stmts = lines(&["P v9 = l0;", "v9.Visits += 3;"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(printed(&stmts), "l0.Visits += 3;");
    }

    #[test]
    fn does_not_inline_into_assignment_lhs() {
        let mut stmts = lines(&["object l0 = (object)(A());", "l0 = (object)(B());"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(stmts.len(), 2);
    }
}
