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
    pub local_types: &'a fathom_cil::det::HashMap<String, String>,
}

/// Rewrites the statements in place; returns the locals now declared by a
/// statement (`foreach (T x in ...)`), whose own declarations must go.
pub fn recover(stmts: &mut Vec<Stmt>, cx: &Context) -> Vec<String> {
    let mut declared = Vec::new();
    let whole = printed(stmts);
    // Mentions are counted again on the normalized statements.
    normalize(stmts, &whole);
    let whole = printed(stmts);
    let merged = increments(stmts, &whole);
    let whole = if merged { printed(stmts) } else { whole };
    walk(stmts, cx, &whole, &mut declared);
    for name in &declared {
        remove_default_stores(stmts, name);
    }
    declared
}

/// How many lines of `whole` store `name`'s default value: `name =
/// default;` or `name = default(T);`.
fn default_stores(whole: &str, name: &str) -> usize {
    whole
        .lines()
        .filter(|l| is_default_store(l.trim(), name))
        .count()
}

fn is_default_store(line: &str, name: &str) -> bool {
    line.strip_prefix(name)
        .and_then(|r| r.strip_prefix(" = default"))
        .is_some_and(|r| r == ";" || (r.starts_with('(') && r.ends_with(");")))
}

/// Removes the lines storing `name`'s default value from `stmts`.
fn remove_default_stores(stmts: &mut Vec<Stmt>, name: &str) {
    stmts.retain(|s| !matches!(s, Stmt::Line(l) if is_default_store(l.trim(), name)));
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                remove_default_stores(then, name);
                remove_default_stores(otherwise, name);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                remove_default_stores(body, name)
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    remove_default_stores(body, name);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                remove_default_stores(body, name);
                for (_, body) in handlers {
                    remove_default_stores(body, name);
                }
            }
            _ => {}
        }
    }
}

fn walk(stmts: &mut Vec<Stmt>, cx: &Context, whole: &str, declared: &mut Vec<String>) {
    let mut index = 0;
    while index < stmts.len() {
        if let Some((replacement, consumed, names)) = foreach(&stmts[index..], cx, whole)
            .or_else(|| lock(&stmts[index..], whole))
            .or_else(|| using(&stmts[index..], whole))
            .or_else(|| foreach_indexed(&stmts[index..], cx, whole))
            .or_else(|| for_loop(&stmts[index..], cx, whole))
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

/// Puts code native compilers rewrote back in the shapes C# compiles
/// `foreach`, `using` and `lock` to, where the two mean the same:
///
/// - `try { B } catch (Exception e) { F; throw; } F` (Clang's copy of a
///   finally block on each way out) as `try { B } finally { F }`, when `B`
///   leaves only by falling off its end or by an exception (no `return`,
///   `goto`, `yield`, label, or `break`/`continue` out of it), so `F` ran
///   on exactly the paths a finally block runs it;
/// - `while (true) { bool f = X; if (!f) break; ... }` as
///   `while (X) { ... }`, when nothing else reads `f`.
///
/// Returns whether anything changed.
fn normalize(stmts: &mut Vec<Stmt>, whole: &str) -> bool {
    let mut changed = false;
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                changed |= normalize(then, whole);
                changed |= normalize(otherwise, whole);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                changed |= normalize(body, whole)
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    changed |= normalize(body, whole);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                changed |= normalize(body, whole);
                for (_, body) in handlers {
                    changed |= normalize(body, whole);
                }
            }
            _ => {}
        }
    }
    let mut index = 0;
    while index < stmts.len() {
        if let Some(copied) = finally_copies(&stmts[index..], whole) {
            let Stmt::Try { handlers, .. } = &mut stmts[index] else {
                unreachable!()
            };
            let (_, handler) = &mut handlers[0];
            let finally = handler[handler.len() - 1 - copied..handler.len() - 1].to_vec();
            handlers[0] = ("finally".to_string(), finally);
            stmts.drain(index + 1..index + 1 + copied);
            changed = true;
        }
        if let Stmt::Loop { cond, body } = &mut stmts[index]
            && cond == "true"
            && let Some(test) = loop_test(body, whole)
        {
            *cond = test;
            body.drain(0..2);
            changed = true;
        }
        index += 1;
    }
    changed
}

/// For `stmts` starting with a `try` whose one handler catches every
/// exception, copies the statements before its `throw;` and rethrows, and
/// is followed by the same statements: how many those are.
fn finally_copies(stmts: &[Stmt], whole: &str) -> Option<usize> {
    let Stmt::Try {
        head,
        body,
        handlers,
    } = stmts.first()?
    else {
        return None;
    };
    let [(catch, handler)] = handlers.as_slice() else {
        return None;
    };
    if head != "try" {
        return None;
    }
    let exception = match catch.as_str() {
        "catch" => None,
        _ => {
            let inner = catch
                .strip_prefix("catch (global::System.Exception")
                .or_else(|| catch.strip_prefix("catch (System.Exception"))
                .or_else(|| catch.strip_prefix("catch (Exception"))?
                .strip_suffix(')')?
                .trim();
            (!inner.is_empty()).then(|| inner.to_string())
        }
    };
    let [rest @ .., Stmt::Line(last)] = handler.as_slice() else {
        return None;
    };
    if last.trim() != "throw;" {
        return None;
    }
    // Copies of the exception into variables read only by the next copy
    // may lead: `s = e; l = s;`.
    let mut copy = rest;
    let mut source = exception.clone();
    while let (Some(name), Some(first)) = (&source, copy.first()) {
        let Some((variable, value)) = line(first)
            .and_then(|l| l.strip_suffix(';'))
            .and_then(|l| l.split_once(" = "))
        else {
            break;
        };
        let variable = variable.rsplit(' ').next().unwrap_or(variable);
        let next_reads = copy
            .get(1)
            .and_then(line)
            .is_some_and(|l| l.ends_with(&format!(" = {variable};")));
        let mentions = occurrences(whole, variable).len();
        if value != name || !(mentions == 1 || (mentions == 2 && next_reads)) {
            break;
        }
        source = Some(variable.to_string());
        copy = &copy[1..];
    }
    if copy.is_empty() {
        return None;
    }
    // The exception is named only by the catch and its first copy.
    if let Some(name) = &exception
        && occurrences(whole, name).len() != 1 + usize::from(copy.len() != rest.len())
    {
        return None;
    }
    let after = stmts.get(1..1 + copy.len())?;
    if printed(after) != printed(copy) || !stays_inside(body, false) {
        return None;
    }
    Some(copy.len())
}

/// Whether `stmts` leave only by falling off their end or by throwing:
/// no `return`, `goto`, `yield` or label anywhere, and `break` and
/// `continue` only inside loops (and `break` inside switches) within them.
fn stays_inside(stmts: &[Stmt], in_loop: bool) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Line(text) => {
            let text = text.trim();
            !(text.starts_with("return") || text.starts_with("goto ") || text.starts_with("yield "))
        }
        Stmt::Raw(_) | Stmt::Label(_) | Stmt::Goto(_) => false,
        Stmt::Break | Stmt::Continue => in_loop,
        Stmt::If {
            then, otherwise, ..
        } => stays_inside(then, in_loop) && stays_inside(otherwise, in_loop),
        Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => stays_inside(body, true),
        Stmt::Switch { cases, .. } => cases.iter().all(|(_, body)| {
            // A switch's break stays in it; its continue does not.
            stays_inside_switch(body, in_loop)
        }),
        Stmt::Try { body, handlers, .. } => {
            stays_inside(body, in_loop) && handlers.iter().all(|(_, h)| stays_inside(h, in_loop))
        }
    })
}

fn stays_inside_switch(stmts: &[Stmt], in_loop: bool) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Break => true,
        Stmt::Continue => in_loop,
        Stmt::If {
            then, otherwise, ..
        } => stays_inside_switch(then, in_loop) && stays_inside_switch(otherwise, in_loop),
        other => stays_inside(std::slice::from_ref(other), in_loop),
    })
}

/// For an endless loop's body starting `bool f = X; if (!f) break;` with
/// `f` read nowhere else (or `if (!X) break;`), the condition `X`.
fn loop_test(body: &[Stmt], whole: &str) -> Option<String> {
    let [
        Stmt::Line(first),
        Stmt::If {
            cond,
            then,
            otherwise,
        },
        ..,
    ] = body
    else {
        return None;
    };
    if !matches!(then.as_slice(), [Stmt::Break]) || !otherwise.is_empty() {
        return None;
    }
    let (left, value) = first.trim().strip_suffix(';')?.split_once(" = ")?;
    let flag = left.strip_prefix("bool ").unwrap_or(left);
    if !flag.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return None;
    }
    let negated = structure::unwrap_negation(cond)?;
    if negated != flag || occurrences(whole, flag).len() != 2 {
        return None;
    }
    Some(value.to_string())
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
            || [
                "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "??=",
            ]
            .iter()
            .any(|op| after.starts_with(op))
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
    // The enumerator appears only in these statements (and in stores of
    // its default value, which are dead: each read follows the store of
    // GetEnumerator()), and in the loop only to read Current.
    let mentions = occurrences(whole, enumerator).len() - default_stores(whole, enumerator);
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

/// `t = x; x = t + 1;` (how `x++` reads a value it also stores) as
/// `x = x + 1;`, when nothing else reads `t`. Returns whether any changed.
fn increments(stmts: &mut Vec<Stmt>, whole: &str) -> bool {
    let mut changed = false;
    let mut index = 0;
    while index + 1 < stmts.len() {
        if let (Some((copy, value)), Some((target, step))) = (
            assignment_to(&stmts[index]),
            assignment_to(&stmts[index + 1]),
        ) && copy != value
            && target == value
            && occurrences(whole, copy).len() == 2
        {
            let step = structure::strip_parens(step);
            let rest = step.strip_prefix(copy).filter(|r| {
                r.strip_prefix(" + ")
                    .or_else(|| r.strip_prefix(" - "))
                    .is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()))
            });
            if let Some(rest) = rest {
                let line = format!("{target} = {target}{rest};");
                stmts.splice(index..index + 2, [Stmt::Line(line)]);
                changed = true;
                continue;
            }
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                changed |= increments(then, whole);
                changed |= increments(otherwise, whole);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                changed |= increments(body, whole)
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    changed |= increments(body, whole);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                changed |= increments(body, whole);
                for (_, body) in handlers {
                    changed |= increments(body, whole);
                }
            }
            _ => {}
        }
        index += 1;
    }
    if let Some(last) = stmts.last_mut() {
        match last {
            Stmt::If {
                then, otherwise, ..
            } => {
                changed |= increments(then, whole);
                changed |= increments(otherwise, whole);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                changed |= increments(body, whole)
            }
            _ => {}
        }
    }
    changed
}

/// Whether `stmts` hold a `continue` of their own loop (not of a loop
/// nested in them).
fn continues(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Continue => true,
        Stmt::If {
            then, otherwise, ..
        } => continues(then) || continues(otherwise),
        Stmt::Switch { cases, .. } => cases.iter().any(|(_, b)| continues(b)),
        Stmt::Try {
            head,
            body,
            handlers,
        } if !head.starts_with("for ") && !head.starts_with("foreach ") => {
            continues(body) || handlers.iter().any(|(_, b)| continues(b))
        }
        Stmt::Raw(lines) => lines.iter().any(|l| l.trim() == "continue;"),
        _ => false,
    })
}

/// Prepares a `for`/`foreach` body prefix (`middle`, before the loop step):
/// rejects pre-existing `continue;` (which skipped the step in `while` form),
/// and rewrites `goto L;` targeting trailing label(s) right before the step
/// into `continue;` when all jumps to `L` in the method are own-depth jumps
/// inside `middle`.
fn extract_step_continues(middle: &[Stmt], whole: &str) -> Option<Vec<Stmt>> {
    fn rewrite_gotos(stmts: &mut [Stmt], label: &str) -> usize {
        let mut count = 0;
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Goto(target) if target == label => {
                    *stmt = Stmt::Continue;
                    count += 1;
                }
                Stmt::If {
                    then, otherwise, ..
                } => {
                    count += rewrite_gotos(then, label);
                    count += rewrite_gotos(otherwise, label);
                }
                Stmt::Switch { cases, .. } => {
                    for (_, b) in cases {
                        count += rewrite_gotos(b, label);
                    }
                }
                Stmt::Try {
                    head,
                    body,
                    handlers,
                } if !head.starts_with("for ") && !head.starts_with("foreach ") => {
                    count += rewrite_gotos(body, label);
                    for (header, b) in handlers {
                        if header != "finally" {
                            count += rewrite_gotos(b, label);
                        }
                    }
                }
                _ => {}
            }
        }
        count
    }

    if continues(middle) {
        return None;
    }
    let trail_start = middle
        .iter()
        .rposition(|s| !matches!(s, Stmt::Label(_)))
        .map_or(0, |i| i + 1);
    if trail_start == middle.len() {
        return Some(middle.to_vec());
    }
    let mut core = middle[..trail_start].to_vec();
    for stmt in &middle[trail_start..] {
        if let Stmt::Label(label) = stmt {
            let total = whole.matches(&format!("goto {label};")).count();
            let replaced = rewrite_gotos(&mut core, label);
            if replaced != total {
                return None;
            }
        }
    }
    Some(core)
}

/// The increment a loop body ends with, as a for statement writes it
/// (`i++`, `i += 2`), when it only changes `counter`.
fn increment(stmt: &Stmt, counter: &str) -> Option<String> {
    let text = structure::tidy(line(stmt)?);
    let text = text.strip_suffix(';')?;
    let rest = text.strip_prefix(counter)?;
    let changes = rest == "++"
        || rest == "--"
        || [" += ", " -= ", " = "]
            .iter()
            .any(|op| rest.starts_with(op));
    (changes && !text.contains(';')).then(|| text.to_string())
}

/// `a = X; i = 0; while (i < a.Length) { v = a[i]; ...; i++; }`: an array
/// or a string walked in order, as `foreach (T v in X) { ... }` compiles.
fn foreach_indexed(stmts: &[Stmt], cx: &Context, whole: &str) -> Option<Found> {
    let [hold, start, Stmt::Loop { cond, body }, ..] = stmts else {
        return None;
    };
    let (array, collection) = assignment_to(hold)?;
    let (counter, zero) = assignment_to(start)?;
    if zero != "0" || array == counter {
        return None;
    }
    if structure::strip_parens(cond) != format!("{counter} < {array}.Length") {
        return None;
    }
    let [first, middle @ .., last] = body.as_slice() else {
        return None;
    };
    if increment(last, counter).as_deref() != Some(&format!("{counter}++")) {
        return None;
    }
    let (variable, value) = assignment_to(first)?;
    let ty = cx.local_types.get(variable)?;
    if structure::strip_parens(value) != format!("{array}[{counter}]") {
        return None;
    }
    // The compiler's array and counter appear nowhere else, and the
    // variable only in the loop, never set again.
    if occurrences(whole, array).len() != count(&stmts[..3], array)
        || occurrences(whole, counter).len() != count(&stmts[..3], counter)
        || count(middle, array) != 0
        || count(middle, counter) != 0
        || occurrences(whole, variable).len() != count(body, variable)
        || assigns(middle, variable)
    {
        return None;
    }
    let core = extract_step_continues(middle, whole)?;
    Some((
        Stmt::Try {
            head: format!("foreach ({ty} {variable} in {collection})"),
            body: core,
            handlers: Vec::new(),
        },
        3,
        vec![variable.to_string(), array.to_string(), counter.to_string()],
    ))
}

/// `i = X; while (c) { ...; i++; }` as `for (int i = X; c; i++) { ... }`,
/// when the body has no `continue` of its own (which would skip the
/// increment in the while form).
fn for_loop(stmts: &[Stmt], cx: &Context, whole: &str) -> Option<Found> {
    let [start, Stmt::Loop { cond, body }, ..] = stmts else {
        return None;
    };
    if cond == "true" {
        return None;
    }
    let (counter, value) = assignment_to(start)?;
    if occurrences(cond, counter).is_empty() || !occurrences(value, counter).is_empty() {
        return None;
    }
    let [middle @ .., last] = body.as_slice() else {
        return None;
    };
    let step = increment(last, counter)?;
    let core = extract_step_continues(middle, whole)?;
    let own = occurrences(whole, counter).len() == count(&stmts[..2], counter);
    let (init, declared) = match cx.local_types.get(counter) {
        Some(ty) if own => (
            format!("{ty} {counter} = {value}"),
            vec![counter.to_string()],
        ),
        _ => (format!("{counter} = {value}"), Vec::new()),
    };
    Some((
        Stmt::Try {
            head: format!("for ({init}; {}; {step})", structure::strip_parens(cond)),
            body: core,
            handlers: Vec::new(),
        },
        2,
        declared,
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

#[cfg(test)]
mod lifted_shapes {
    use super::*;

    fn lines(text: &[&str]) -> Vec<Stmt> {
        text.iter().map(|l| Stmt::Line(l.to_string())).collect()
    }

    #[test]
    fn clang_finally_copies_and_loop_tests() {
        let mut stmts = vec![
            Stmt::Line("l0 = this.items.GetEnumerator();".into()),
            Stmt::Try {
                head: "try".into(),
                body: vec![Stmt::Loop {
                    cond: "true".into(),
                    body: vec![
                        Stmt::Line("bool flag = l0.MoveNext();".into()),
                        Stmt::If {
                            cond: "!flag".into(),
                            then: vec![Stmt::Break],
                            otherwise: Vec::new(),
                        },
                        Stmt::Line("Use(l0.Current);".into()),
                    ],
                }],
                handlers: vec![(
                    "catch (global::System.Exception ex)".into(),
                    lines(&["object obj = ex;", "l0.Dispose();", "throw;"]),
                )],
            },
            Stmt::Line("l0.Dispose();".into()),
            Stmt::Line("After();".into()),
        ];
        let whole = printed(&stmts);
        assert!(normalize(&mut stmts, &whole));
        assert_eq!(
            printed(&stmts),
            "l0 = this.items.GetEnumerator();\ntry\n{\n    while (l0.MoveNext())\n    {\n        Use(l0.Current);\n    }\n}\nfinally\n{\n    l0.Dispose();\n}\nAfter();"
        );
        // A return out of the try would skip the copy after it.
        let mut stmts = vec![
            Stmt::Try {
                head: "try".into(),
                body: lines(&["return;"]),
                handlers: vec![("catch".into(), lines(&["l0.Dispose();", "throw;"]))],
            },
            Stmt::Line("l0.Dispose();".into()),
        ];
        let whole = printed(&stmts);
        assert!(!normalize(&mut stmts, &whole));
    }
}
