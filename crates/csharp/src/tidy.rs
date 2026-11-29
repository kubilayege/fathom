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

/// Whether the text of a statement before a temporary runs nothing first:
/// an assignment or declaration prefix, `return`, and the heads of calls
/// the temporary is the first argument of.
fn runs_nothing_before(before: &str) -> bool {
    let mut rest = before.trim_start();
    if let Some(r) = rest.strip_prefix("return ") {
        rest = r;
    } else if let Some(at) = rest.find(" = ") {
        let left = &rest[..at];
        if left.contains('(') || left.contains('[') {
            return false;
        }
        rest = &rest[at + 3..];
    }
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
        if !is_temporary(&name) || !creation.starts_with("new ") || !creation.ends_with(')') {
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

/// `T v = x; use(v);` with `x` a variable, as `use(x);`.
fn copies(stmts: &mut Vec<Stmt>, whole: &str) {
    let mut index = 0;
    while index + 1 < stmts.len() {
        let Some((name, value)) = line(&stmts[index]).and_then(declaration) else {
            index += 1;
            continue;
        };
        let (name, value) = (name.to_string(), value.to_string());
        let simple = value == "this" || is_ident(&value);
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
        if !is_temporary(&name)
            || !simple
            || occurrences(whole, &name).len() != 2
            || writes(use_text)
        {
            index += 1;
            continue;
        }
        match substitute(use_text, &name, &value) {
            Some(replaced) => {
                stmts.splice(index..=index + 1, [Stmt::Line(replaced)]);
            }
            None => index += 1,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn copies_for_one_use() {
        let mut stmts = lines(&["P v9 = l0;", "v9.Visits += 3;"]);
        let whole = printed(&stmts);
        fold_temporaries(&mut stmts, &whole);
        assert_eq!(printed(&stmts), "l0.Visits += 3;");
    }
}
