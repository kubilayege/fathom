//! `foreach`, `using` and `lock` statements.
//!
//! C# compiles each of them to a try/finally with a fixed shape: a
//! `GetEnumerator()` call and a `while (e.MoveNext())` loop, a resource and
//! a `Dispose()` call, or `Monitor.Enter` with a flag and `Monitor.Exit`.
//! These passes find those shapes in the structured statements and write
//! the statements back. A shape is only taken when the variables the
//! compiler made for it are used nowhere else, so nothing else can observe
//! the difference.

use crate::ctor::occurrences;
use crate::structure::{self, Stmt};

/// What the passes need from the method.
pub struct Context<'a> {
    /// Declared type of each local, by name.
    pub local_types: &'a std::collections::HashMap<String, String>,
}

/// Rewrites the statements in place; returns the locals now declared by a
/// statement (`foreach (T x in ...)`), whose own declarations must go.
pub fn recover(stmts: &mut Vec<Stmt>, cx: &Context) -> Vec<String> {
    let mut declared = Vec::new();
    let mut whole = Vec::new();
    structure::print(stmts, 0, &mut whole);
    let whole = whole.join("\n");
    walk(stmts, cx, &whole, &mut declared);
    declared
}

fn walk(stmts: &mut Vec<Stmt>, cx: &Context, whole: &str, declared: &mut Vec<String>) {
    let mut index = 0;
    while index < stmts.len() {
        if let Some((replacement, consumed, names)) = foreach(&stmts[index..], cx, whole)
            .or_else(|| lock(&stmts[index..], whole))
            .or_else(|| using(&stmts[index..], whole))
        {
            stmts.splice(index..index + consumed, [replacement]);
            declared.extend(names);
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                walk(then, cx, whole, declared);
                walk(otherwise, cx, whole, declared);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => walk(body, cx, whole, declared),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    walk(body, cx, whole, declared);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                walk(body, cx, whole, declared);
                for (_, body) in handlers {
                    walk(body, cx, whole, declared);
                }
            }
            _ => {}
        }
        index += 1;
    }
}

/// `text` without parentheses around all of it.
fn unparen(mut text: &str) -> &str {
    loop {
        text = text.trim();
        let Some(inner) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
            return text;
        };
        let mut depth = 0;
        for c in inner.chars() {
            match c {
                '(' => depth += 1,
                ')' if depth == 0 => return text,
                ')' => depth -= 1,
                _ => {}
            }
        }
        text = inner;
    }
}

fn line(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::Line(text) => Some(text.trim()),
        _ => None,
    }
}

/// `name = value;`
fn assignment_to(stmt: &Stmt) -> Option<(&str, &str)> {
    let text = line(stmt)?.strip_suffix(';')?;
    let (left, right) = text.split_once(" = ")?;
    let simple = left.chars().all(|c| c.is_alphanumeric() || c == '_');
    simple.then_some((left, right))
}

fn printed(stmts: &[Stmt]) -> String {
    let mut out = Vec::new();
    structure::print(stmts, 0, &mut out);
    out.join("\n")
}

/// Whether `stmts` assign `name` (as `name = ...`, `ref name` or `out name`).
fn assigns(stmts: &[Stmt], name: &str) -> bool {
    let text = printed(stmts);
    occurrences(&text, name).into_iter().any(|at| {
        let after = text[at + name.len()..].trim_start();
        let before = text[..at].trim_end();
        (after.starts_with('=') && !after.starts_with("=="))
            || after.starts_with("++")
            || after.starts_with("--")
            || before.ends_with("ref")
            || before.ends_with("out")
            || before.ends_with("++")
            || before.ends_with("--")
    })
}

#[derive(PartialEq)]
enum Dispose {
    No,
    /// `name.Dispose();`: a struct, disposed in place.
    Direct,
    /// Under a null test: a reference.
    Checked,
    /// Through `as IDisposable` into the named variable: a reference that
    /// may not be disposable.
    Cast(String),
}

/// How a finally block disposes `name`: `name.Dispose();`, through
/// IDisposable, under a null test, or through `as IDisposable`.
fn disposes(handler: &[Stmt], name: &str) -> Dispose {
    let direct = |stmt: &Stmt, target: &str| {
        line(stmt).is_some_and(|l| {
            l == format!("{target}.Dispose();")
                || l == format!("((global::System.IDisposable)({target})).Dispose();")
                // A struct implementing Dispose explicitly, called in place.
                || l.strip_prefix("__constrained").is_some_and(|rest| {
                    rest.split_once('(').is_some_and(|(n, args)| {
                        n.bytes().all(|b| b.is_ascii_digit()) && args == format!("ref {target});")
                    })
                })
        })
    };
    let null_test = |cond: &str, target: &str| {
        let cond = unparen(cond);
        cond == format!("(object)({target}) != null") || cond == format!("{target} != null")
    };
    let guarded = |stmt: &Stmt, target: &str| match stmt {
        Stmt::If {
            cond,
            then,
            otherwise,
        } => {
            null_test(cond, target)
                && otherwise.is_empty()
                && matches!(then.as_slice(), [one] if direct(one, target))
        }
        _ => false,
    };
    let body: Vec<&Stmt> = handler
        .iter()
        .filter(|s| !matches!(s, Stmt::Label(_)))
        .collect();
    match body.as_slice() {
        [one] if direct(one, name) => Dispose::Direct,
        [one] if guarded(one, name) => Dispose::Checked,
        [cast, test] => {
            // `d = (name as IDisposable); if (d != null) d.Dispose();`
            let Some((d, value)) = assignment_to(cast) else {
                return Dispose::No;
            };
            let value = value.trim_start_matches('(').trim_end_matches(')');
            if value == format!("{name} as global::System.IDisposable") && guarded(test, d) {
                Dispose::Cast(d.to_string())
            } else {
                Dispose::No
            }
        }
        _ => Dispose::No,
    }
}

/// The try/finally after a statement: its body and finally block.
fn try_finally(stmt: &Stmt) -> Option<(&[Stmt], &[Stmt])> {
    match stmt {
        Stmt::Try {
            head,
            body,
            handlers,
        } if head == "try" => match handlers.as_slice() {
            [(kind, handler)] if kind == "finally" => Some((body, handler)),
            _ => None,
        },
        _ => None,
    }
}

/// How many times `name` appears in `stmts`.
fn count(stmts: &[Stmt], name: &str) -> usize {
    occurrences(&printed(stmts), name).len()
}

type Found = (Stmt, usize, Vec<String>);

/// `e = X.GetEnumerator(); try { while (e.MoveNext()) { v = e.Current; ... } }
/// finally { dispose e }`
fn foreach(stmts: &[Stmt], cx: &Context, whole: &str) -> Option<Found> {
    let [start, protected, ..] = stmts else {
        return None;
    };
    let (enumerator, call) = assignment_to(start)?;
    let collection = call.strip_suffix(".GetEnumerator()")?;
    let (body, handler) = try_finally(protected)?;
    let [
        Stmt::Loop {
            cond,
            body: loop_body,
        },
    ] = body
    else {
        return None;
    };
    let cond = unparen(cond);
    if cond != format!("{enumerator}.MoveNext()")
        && cond != format!("((global::System.Collections.IEnumerator)({enumerator})).MoveNext()")
    {
        return None;
    }
    match disposes(handler, enumerator) {
        Dispose::No => return None,
        Dispose::Cast(d) if occurrences(whole, &d).len() != count(handler, &d) => return None,
        _ => {}
    }
    // The enumerator appears only in these statements, and in the loop
    // only to read Current.
    let mentions = occurrences(whole, enumerator).len();
    if mentions != count(&stmts[..2], enumerator) {
        return None;
    }
    let current = format!("{enumerator}.Current");
    let loop_text = printed(loop_body);
    if occurrences(&loop_text, enumerator).len() != loop_text.matches(&current).count() {
        return None;
    }
    let mut body = loop_body.clone();
    // `v = e.Current;` (or a cast of it) first names the variable.
    if let Some(first) = loop_body.first()
        && let Some((variable, value)) = assignment_to(first)
        && let Some(ty) = cx.local_types.get(variable)
        && (value == current
            || value
                .strip_suffix(&format!("({current})"))
                .is_some_and(|cast| cast == format!("({ty})")))
        && occurrences(whole, variable).len() == count(&body, variable)
        && !assigns(&body[1..], variable)
        && occurrences(&loop_text, enumerator).len() == 1
    {
        body.remove(0);
        let head = format!("foreach ({ty} {variable} in {collection})");
        return Some((
            Stmt::Try {
                head,
                body,
                handlers: Vec::new(),
            },
            2,
            vec![variable.to_string(), enumerator.to_string()],
        ));
    }
    // Otherwise each `e.Current` reads the iteration variable.
    let item = format!("{enumerator}_current");
    replace_all(&mut body, &current, &item);
    let head = format!("foreach (var {item} in {collection})");
    Some((
        Stmt::Try {
            head,
            body,
            handlers: Vec::new(),
        },
        2,
        vec![enumerator.to_string()],
    ))
}

fn replace_all(stmts: &mut [Stmt], from: &str, to: &str) {
    for stmt in stmts {
        match stmt {
            Stmt::Line(text) => *text = text.replace(from, to),
            Stmt::Raw(lines) => lines.iter_mut().for_each(|l| *l = l.replace(from, to)),
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                *cond = cond.replace(from, to);
                replace_all(then, from, to);
                replace_all(otherwise, from, to);
            }
            Stmt::Loop { cond, body } | Stmt::DoWhile { body, cond } => {
                *cond = cond.replace(from, to);
                replace_all(body, from, to);
            }
            Stmt::Switch { value, cases } => {
                *value = value.replace(from, to);
                for (_, body) in cases {
                    replace_all(body, from, to);
                }
            }
            Stmt::Try {
                head,
                body,
                handlers,
            } => {
                *head = head.replace(from, to);
                replace_all(body, from, to);
                for (_, body) in handlers {
                    replace_all(body, from, to);
                }
            }
            _ => {}
        }
    }
}

/// `r = X; try { ... } finally { dispose r }` → `using (r = X) { ... }`.
fn using(stmts: &[Stmt], whole: &str) -> Option<Found> {
    let [start, protected, ..] = stmts else {
        return None;
    };
    let (resource, value) = assignment_to(start)?;
    let (body, handler) = try_finally(protected)?;
    // A struct resource is disposed in place by the IL but as a copy by
    // `using`; only references are taken.
    let head = match disposes(handler, resource) {
        Dispose::Checked => format!("using ({resource} = {value})"),
        Dispose::Cast(d) if occurrences(whole, &d).len() == count(handler, &d) => {
            format!("using (({resource} = {value}) as global::System.IDisposable)")
        }
        _ => return None,
    };
    if assigns(body, resource) {
        return None;
    }
    Some((
        Stmt::Try {
            head,
            body: body.to_vec(),
            handlers: Vec::new(),
        },
        2,
        Vec::new(),
    ))
}

/// `o = X; taken = false; try { Monitor.Enter(o, ref taken); ... } finally
/// { if (taken) Monitor.Exit(o); }` → `lock (X) { ... }`.
fn lock(stmts: &[Stmt], whole: &str) -> Option<Found> {
    let [start, flag, protected, ..] = stmts else {
        return None;
    };
    let (object, value) = assignment_to(start)?;
    let (taken, initial) = assignment_to(flag)?;
    if initial != "false" {
        return None;
    }
    let (body, handler) = try_finally(protected)?;
    let (enter, rest) = body.split_first()?;
    if line(enter)? != format!("global::System.Threading.Monitor.Enter({object}, ref {taken});") {
        return None;
    }
    let exit = format!("global::System.Threading.Monitor.Exit({object});");
    let handler: Vec<&Stmt> = handler
        .iter()
        .filter(|s| !matches!(s, Stmt::Label(_)))
        .collect();
    let [
        Stmt::If {
            cond,
            then,
            otherwise,
        },
    ] = handler.as_slice()
    else {
        return None;
    };
    if unparen(cond) != taken
        || !otherwise.is_empty()
        || !matches!(then.as_slice(), [one] if line(one) == Some(exit.as_str()))
    {
        return None;
    }
    // The lock object and flag are the compiler's own.
    if occurrences(whole, object).len() != count(&stmts[..3], object)
        || occurrences(whole, taken).len() != count(&stmts[..3], taken)
    {
        return None;
    }
    Some((
        Stmt::Try {
            head: format!("lock ({value})"),
            body: rest.to_vec(),
            handlers: Vec::new(),
        },
        3,
        Vec::new(),
    ))
}
