//! Struct constructions written field by field.
//!
//! Native code fills a struct's fields one by one where the source wrote
//! `new Vector3(x, y, z)`, so the lifted body reads
//!
//! ```text
//! l4.x = a; l4.y = b; l4.z = c;
//! t.position = l4;
//! ```
//!
//! This pass writes such a block as `t.position = new Vector3(a, b, c);`
//! for the Unity structs whose constructor does exactly those stores, in
//! that order (`Vector2`, `Vector3`, `Vector4`, `Quaternion`, `Color`): the
//! same values land in the same place, computed in the same order.
//!
//! It does so only where nothing can tell the difference: every mention of
//! the local in the method is one such block, so no read sees the fields
//! the block no longer leaves in it; the use takes the local by value (an
//! argument, the right of an assignment, a return), not by reference or as
//! a receiver; and nothing in the using statement runs before the local
//! is read, so the field values are still computed last.

use crate::ctor::occurrences;
use crate::structure::Stmt;
use fathom_cil::det::HashMap;

/// The fields a Unity struct's constructor stores, in order, by the type
/// as the body writer spells it.
pub(crate) fn constructor_fields(ty: &str) -> Option<&'static [&'static str]> {
    Some(match ty {
        "global::UnityEngine.Vector2" => &["x", "y"],
        "global::UnityEngine.Vector3" => &["x", "y", "z"],
        "global::UnityEngine.Vector4" | "global::UnityEngine.Quaternion" => &["x", "y", "z", "w"],
        "global::UnityEngine.Color" => &["r", "g", "b", "a"],
        _ => return None,
    })
}

/// Whether `expr` is a pure static constant property of the Unity struct `ty`
/// (e.g. `global::UnityEngine.Vector3.zero`, `global::UnityEngine.Quaternion.identity`).
pub(crate) fn is_pure_struct_constant(ty: &str, expr: &str) -> bool {
    let Some(member) = expr
        .strip_prefix(ty)
        .and_then(|rest| rest.strip_prefix('.'))
    else {
        return false;
    };
    match ty {
        "global::UnityEngine.Vector2" => matches!(
            member,
            "zero"
                | "one"
                | "up"
                | "down"
                | "left"
                | "right"
                | "positiveInfinity"
                | "negativeInfinity"
        ),
        "global::UnityEngine.Vector3" => matches!(
            member,
            "zero"
                | "one"
                | "up"
                | "down"
                | "left"
                | "right"
                | "forward"
                | "back"
                | "positiveInfinity"
                | "negativeInfinity"
        ),
        "global::UnityEngine.Vector4" => matches!(
            member,
            "zero" | "one" | "positiveInfinity" | "negativeInfinity"
        ),
        "global::UnityEngine.Quaternion" => member == "identity",
        "global::UnityEngine.Color" => matches!(
            member,
            "red"
                | "green"
                | "blue"
                | "white"
                | "black"
                | "yellow"
                | "cyan"
                | "magenta"
                | "gray"
                | "grey"
                | "clear"
        ),
        _ => false,
    }
}

/// If `expr` is a pure Unity struct constant (`global::UnityEngine.Vector3.zero`),
/// returns its struct type (`"global::UnityEngine.Vector3"`).
pub(crate) fn pure_struct_constant_type(expr: &str) -> Option<&'static str> {
    let (ty, _) = expr.rsplit_once('.')?;
    let canonical = match ty {
        "global::UnityEngine.Vector2" => "global::UnityEngine.Vector2",
        "global::UnityEngine.Vector3" => "global::UnityEngine.Vector3",
        "global::UnityEngine.Vector4" => "global::UnityEngine.Vector4",
        "global::UnityEngine.Quaternion" => "global::UnityEngine.Quaternion",
        "global::UnityEngine.Color" => "global::UnityEngine.Color",
        _ => return None,
    };
    is_pure_struct_constant(canonical, expr).then_some(canonical)
}

/// If `expr` is a pure lane read of a Unity struct constant
/// (`global::UnityEngine.Vector3.one.x`), returns `(ty, constant, field)`.
pub(crate) fn pure_struct_constant_lane(expr: &str) -> Option<(&'static str, &str, &str)> {
    let expr = crate::structure::strip_parens(expr);
    let (base, field) = expr.rsplit_once('.')?;
    let base = crate::structure::strip_parens(base);
    let ty = pure_struct_constant_type(base)?;
    constructor_fields(ty)?
        .contains(&field)
        .then_some((ty, base, field))
}

/// If `values` (matching `constructor_fields(ty)` in order) all read the
/// corresponding fields of the same pure Unity struct constant (`Vector3.one`)
/// or the same local of exact type `ty` (`l0`), returns that source expression.
fn collapse_struct_copy(
    ty: &str,
    values: &[String],
    local_types: &HashMap<String, String>,
) -> Option<String> {
    let fields = constructor_fields(ty)?;
    if values.len() != fields.len() {
        return None;
    }
    let mut common: Option<&str> = None;
    for (field, val) in fields.iter().zip(values.iter()) {
        let val = crate::structure::strip_parens(val);
        let src = val.strip_suffix(&format!(".{field}"))?;
        let src = crate::structure::strip_parens(src);
        match common {
            None => common = Some(src),
            Some(prev) if prev == src => {}
            Some(_) => return None,
        }
    }
    let src = common?;
    if is_pure_struct_constant(ty, src) || local_types.get(src).map(String::as_str) == Some(ty) {
        Some(src.to_string())
    } else {
        None
    }
}

fn line(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::Line(text) => Some(text.trim()),
        _ => None,
    }
}

/// The value of `local.field = value;`.
fn field_store<'s>(text: &'s str, local: &str, field: &str) -> Option<&'s str> {
    text.strip_prefix(local)?
        .strip_prefix('.')?
        .strip_prefix(field)?
        .strip_prefix(" = ")?
        .strip_suffix(';')
}

/// Whether `value` (a field's value) reads `local` or is not one
/// expression the pass can move as it is.
fn movable(value: &str, local: &str) -> bool {
    occurrences(value, local).is_empty() && !value.contains('\u{2}') && !value.contains('\n')
}

/// A block at `stmts[at..]` for `local` of type `ty`: its length and the
/// use with the construction in place of the local.
fn block_at(
    stmts: &[Stmt],
    at: usize,
    local: &str,
    ty: &str,
    types: &HashMap<String, String>,
    is_type: &dyn Fn(&str) -> bool,
) -> Option<(usize, String)> {
    let fields = constructor_fields(ty)?;
    let mut values = Vec::new();
    for (i, field) in fields.iter().enumerate() {
        let value = field_store(line(stmts.get(at + i)?)?, local, field)?;
        if !movable(value, local) {
            return None;
        }
        values.push(value.to_string());
    }
    let use_stmt = stmts.get(at + fields.len())?;
    let Stmt::Line(use_text) = use_stmt else {
        return None;
    };
    let indent = &use_text[..use_text.len() - use_text.trim_start().len()];
    let use_text = use_text.trim();
    let mentions = occurrences(use_text, local);
    let [mention] = mentions.as_slice() else {
        return None;
    };
    let before = use_text[..*mention].trim_end();
    let after = &use_text[mention + local.len()..];
    // By value: not `ref l`, `out l`, `in l`, `&l`, `l.F` or `l[i]`, nor
    // assigned to.
    if before.ends_with("ref")
        || before.ends_with("out")
        || before.ends_with(" in")
        || before.ends_with('&')
        || after.starts_with(['.', '[', '?'])
        || after.trim_start().starts_with('=') && !after.trim_start().starts_with("==")
    {
        return None;
    }
    let construction = construction(ty, &values, types);
    // A pure Unity struct constant (`Vector2.zero`, `Quaternion.identity`, ...)
    // has no side effects and cannot throw, so it may move into any assignment
    // or call regardless of what precedes it in the statement.
    let pure_const = is_pure_struct_constant(ty, &construction);
    if !pure_const
        && !crate::tidy::runs_nothing_before(&use_text[..*mention], &values.join(", "), is_type)
    {
        return None;
    }
    Some((
        fields.len() + 1,
        format!(
            "{indent}{}{construction}{}",
            &use_text[..*mention],
            &use_text[mention + local.len()..]
        ),
    ))
}

/// `new T(values)`, or a pure constant / full copy, or `T.zero` for zeros of a vector.
fn construction(ty: &str, values: &[String], types: &HashMap<String, String>) -> String {
    if let Some(copy) = collapse_struct_copy(ty, values, types) {
        return copy;
    }
    if values
        .iter()
        .all(|v| matches!(v.as_str(), "0.0f" | "0f" | "0.0" | "0"))
        && ty != "global::UnityEngine.Color"
        && ty != "global::UnityEngine.Quaternion"
    {
        format!("{ty}.zero")
    } else {
        format!("new {ty}({})", values.join(", "))
    }
}

/// The blocks of `stmts` (and nested statements) for `local`, as
/// (statement list, index) paths are hard to keep: counts them, and with
/// `rewrite` replaces them.
fn blocks(
    stmts: &mut Vec<Stmt>,
    local: &str,
    ty: &str,
    rewrite: bool,
    types: &HashMap<String, String>,
    is_type: &dyn Fn(&str) -> bool,
) -> usize {
    let mut found = 0;
    let mut index = 0;
    while index < stmts.len() {
        if let Some((len, written)) = block_at(stmts, index, local, ty, types, is_type) {
            found += 1;
            if rewrite {
                stmts.splice(index..index + len, [Stmt::Line(written)]);
                index += 1;
            } else {
                index += len;
            }
            continue;
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                found += blocks(then, local, ty, rewrite, types, is_type);
                found += blocks(otherwise, local, ty, rewrite, types, is_type);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                found += blocks(body, local, ty, rewrite, types, is_type);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    found += blocks(body, local, ty, rewrite, types, is_type);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                found += blocks(body, local, ty, rewrite, types, is_type);
                for (_, body) in handlers {
                    found += blocks(body, local, ty, rewrite, types, is_type);
                }
            }
            _ => {}
        }
        index += 1;
    }
    found
}

/// Writes the field-by-field constructions of the locals in `types` (the
/// body writer's locals by name, with their types) whose every mention in
/// `whole` (the printed method) is one, and returns those locals.
pub fn constructions(
    stmts: &mut Vec<Stmt>,
    whole: &str,
    types: &HashMap<String, String>,
    is_type: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    let mut done = Vec::new();
    let mut locals: Vec<(&String, &String)> = types
        .iter()
        .filter(|(_, ty)| constructor_fields(ty).is_some())
        .collect();
    locals.sort();
    loop {
        let before = done.len();
        for &(local, ty) in &locals {
            if done.contains(local) {
                continue;
            }
            let fields = constructor_fields(ty).expect("filtered");
            let mentions = occurrences(whole, local).len();
            if mentions == 0 {
                continue;
            }
            let count = blocks(stmts, local, ty, false, types, is_type);
            // Every mention a block's (fields, use), and at most the one
            // declaration besides.
            let in_blocks = count * (fields.len() + 1);
            if count == 0 || !(mentions == in_blocks || mentions == in_blocks + 1) {
                continue;
            }
            if mentions == in_blocks + 1 && !declared_default(whole, local, ty) {
                continue;
            }
            blocks(stmts, local, ty, true, types, is_type);
            done.push(local.clone());
        }
        if done.len() == before {
            break;
        }
    }
    let remaining: HashMap<String, String> = types
        .iter()
        .filter(|(local, ty)| constructor_fields(ty).is_some() && !done.contains(local))
        .map(|(l, t)| (l.clone(), t.clone()))
        .collect();
    done.extend(chains(stmts, whole, &remaining, types, is_type));
    fold_inline_constructions(stmts, types);
    ref_constructions(stmts, whole, types);
    done
}

/// Rewrites `new T(C.x, C.y, ...)` (for a pure Unity struct constant `C` or a
/// local of exact type `T`) directly to `C` / the local inside statements.
fn fold_inline_constructions(stmts: &mut [Stmt], types: &HashMap<String, String>) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Line(text) => {
                *text = fold_inline_in_text(text, types);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                *cond = fold_inline_in_text(cond, types);
                fold_inline_constructions(then, types);
                fold_inline_constructions(otherwise, types);
            }
            Stmt::Loop { cond, body } => {
                *cond = fold_inline_in_text(cond, types);
                fold_inline_constructions(body, types);
            }
            Stmt::DoWhile { body, cond } => {
                *cond = fold_inline_in_text(cond, types);
                fold_inline_constructions(body, types);
            }
            Stmt::Switch { value, cases } => {
                *value = fold_inline_in_text(value, types);
                for (_, body) in cases {
                    fold_inline_constructions(body, types);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                fold_inline_constructions(body, types);
                for (_, body) in handlers {
                    fold_inline_constructions(body, types);
                }
            }
            _ => {}
        }
    }
}

fn fold_inline_in_text(text: &str, types: &HashMap<String, String>) -> String {
    const UNITY_TYPES: [&str; 5] = [
        "global::UnityEngine.Vector2",
        "global::UnityEngine.Vector3",
        "global::UnityEngine.Vector4",
        "global::UnityEngine.Quaternion",
        "global::UnityEngine.Color",
    ];
    let mut out = text.to_string();
    for ty in UNITY_TYPES {
        let needle = format!("new {ty}(");
        let mut from = 0;
        while let Some(rel) = out[from..].find(&needle) {
            let start = from + rel;
            let open = start + needle.len() - 1;
            let Some(close) = crate::local_functions::closing(&out, open) else {
                break;
            };
            let args_text = &out[open + 1..close];
            let values: Vec<String> = split_top_level_args(args_text)
                .into_iter()
                .map(|s| s.trim().to_string())
                .collect();
            if let Some(copy) = collapse_struct_copy(ty, &values, types) {
                out.replace_range(start..=close, &copy);
                from = start + copy.len();
            } else {
                from = start + needle.len();
            }
        }
    }
    out
}

fn split_top_level_args(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                i += 1;
                while i < bytes.len() && bytes[i] != q {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                out.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&text[start..]);
    out
}

/// Parses `ref <Ty> <alias> = ref <target>;` followed by `<alias>.<field> = <val>;`.
fn ref_field_store<'a>(
    first: &'a str,
    second: &'a str,
    whole: &str,
) -> Option<(&'a str, &'a str, &'a str, &'a str)> {
    let rest = first.strip_prefix("ref ")?.strip_suffix(';')?;
    let (left, target) = rest.split_once(" = ref ")?;
    let (ty, alias) = left.rsplit_once(' ')?;
    if constructor_fields(ty).is_none()
        || !crate::tidy::is_temporary(alias)
        || occurrences(whole, alias).len() != 2
    {
        return None;
    }
    // `this.<ident>` is guaranteed non-null and side-effect-free.
    let field_name = target.strip_prefix("this.")?;
    if field_name.is_empty()
        || !field_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
    {
        return None;
    }
    let after_alias = second.strip_prefix(alias)?.strip_prefix('.')?;
    let (member, value) = after_alias.strip_suffix(';')?.split_once(" = ")?;
    Some((ty, target, member, value))
}

/// Collapses consecutive `ref T vK = ref this.F; vK.fK = src.fK;` covering all
/// fields of `T` into `this.F = src;` when `src` is a pure Unity struct
/// constant or a local of exact type `T`.
fn ref_constructions(stmts: &mut Vec<Stmt>, whole: &str, types: &HashMap<String, String>) {
    let mut index = 0;
    while index < stmts.len() {
        let collapsed = (|| -> Option<(usize, String)> {
            let first_raw = match stmts.get(index)? {
                Stmt::Line(t) => t,
                _ => return None,
            };
            let indent = &first_raw[..first_raw.len() - first_raw.trim_start().len()];
            let (ty, target, _, _) =
                ref_field_store(first_raw.trim(), line(stmts.get(index + 1)?)?, whole)?;
            let fields = constructor_fields(ty)?;
            let pair_count = fields.len();
            if index + pair_count * 2 > stmts.len() {
                return None;
            }
            let mut by_field: HashMap<&str, String> = HashMap::default();
            for k in 0..pair_count {
                let s0 = line(stmts.get(index + k * 2)?)?;
                let s1 = line(stmts.get(index + k * 2 + 1)?)?;
                let (k_ty, k_target, member, value) = ref_field_store(s0, s1, whole)?;
                if k_ty != ty || k_target != target || !fields.contains(&member) {
                    return None;
                }
                if by_field.insert(member, value.to_string()).is_some() {
                    return None;
                }
            }
            let ordered: Vec<String> = fields
                .iter()
                .map(|f| by_field.get(f).cloned())
                .collect::<Option<Vec<_>>>()?;
            let copy = collapse_struct_copy(ty, &ordered, types)?;
            Some((pair_count * 2, format!("{indent}{target} = {copy};")))
        })();
        if let Some((len, written)) = collapsed {
            stmts.splice(index..index + len, [Stmt::Line(written)]);
            index += 1;
            continue;
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                ref_constructions(then, whole, types);
                ref_constructions(otherwise, whole, types);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                ref_constructions(body, whole, types);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    ref_constructions(body, whole, types);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                ref_constructions(body, whole, types);
                for (_, body) in handlers {
                    ref_constructions(body, whole, types);
                }
            }
            _ => {}
        }
        index += 1;
    }
}

/// The field stores of one construction block of a local of `types` at
/// `stmts[at..]`: the local, its type and the values.
fn fields_at<'t>(
    stmts: &[Stmt],
    at: usize,
    types: &'t HashMap<String, String>,
) -> Option<(&'t String, &'t String, Vec<String>)> {
    let first = line(stmts.get(at)?)?;
    let (local, ty) = types.iter().find(|(local, ty)| {
        constructor_fields(ty).is_some_and(|fields| field_store(first, local, fields[0]).is_some())
    })?;
    let mut values = Vec::new();
    for (i, field) in constructor_fields(ty)?.iter().enumerate() {
        let value = field_store(line(stmts.get(at + i)?)?, local, field)?;
        if !movable(value, local) {
            return None;
        }
        values.push(value.to_string());
    }
    Some((local, ty, values))
}

/// Whether evaluating `text` (what a statement holds between two of the
/// locals it reads) ahead of `later` (the values of the constructions
/// after it, which the IL computed first) reads the same and throws
/// nothing: separators, operators that cannot throw (not `/` or `%`),
/// numeric literals and names of locals or parameters that `later`
/// neither mentions nor can change by reference. No call, member or
/// element access.
fn runs_nothing(text: &str, later: &str) -> bool {
    let mut names = Vec::new();
    let plain = text
        .split(|c: char| c.is_whitespace() || ",+-*".contains(c))
        .filter(|token| !token.is_empty())
        .all(|token| {
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            match token.chars().next() {
                // A local or parameter: the body writer spells members
                // with their receiver (`this.F`, `T.F`).
                Some(c) if c.is_alphabetic() || c == '_' => {
                    names.push(token);
                    token.chars().all(word)
                }
                // A numeric literal (`1.5f`).
                Some(c) if c.is_ascii_digit() => token.chars().all(|c| word(c) || c == '.'),
                _ => false,
            }
        });
    plain
        && (names.is_empty()
            || !crate::tidy::passes_by_reference(later)
                && names.iter().all(|name| occurrences(later, name).is_empty()))
}

/// Construction blocks of two or more locals one after the other, then
/// one statement reading each of them once, in the same order, by value:
/// `q.x = a; ...; q.w = d; v.x = e; ...; v.z = g; r = q * v;` as `r = new
/// Quaternion(a, b, c, d) * new Vector3(e, f, g);`. The values are computed
/// in the same order, and nothing runs before the first local is read or
/// between two of them. Only for locals that appear nowhere else (their
/// declaration aside).
fn chains(
    stmts: &mut Vec<Stmt>,
    whole: &str,
    types: &HashMap<String, String>,
    all_types: &HashMap<String, String>,
    is_type: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    let mut done = Vec::new();
    let mut index = 0;
    while index < stmts.len() {
        let mut found: Vec<(&String, &String, Vec<String>)> = Vec::new();
        let mut at = index;
        while let Some((local, ty, values)) = fields_at(stmts, at, types) {
            if found.iter().any(|(l, _, _)| *l == local) {
                break;
            }
            at += values.len();
            found.push((local, ty, values));
        }
        let rewritten = (found.len() >= 2)
            .then(|| chain_use(stmts.get(at)?, whole, &found, all_types, is_type))
            .flatten();
        if let Some(text) = rewritten {
            done.extend(found.iter().map(|(l, _, _)| (*l).clone()));
            stmts.splice(index..=at, [Stmt::Line(text)]);
            index += 1;
            continue;
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                done.extend(chains(then, whole, types, all_types, is_type));
                done.extend(chains(otherwise, whole, types, all_types, is_type));
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                done.extend(chains(body, whole, types, all_types, is_type));
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    done.extend(chains(body, whole, types, all_types, is_type));
                }
            }
            Stmt::Try { body, handlers, .. } => {
                done.extend(chains(body, whole, types, all_types, is_type));
                for (_, body) in handlers {
                    done.extend(chains(body, whole, types, all_types, is_type));
                }
            }
            _ => {}
        }
        index += 1;
    }
    done
}

/// The use of a chain's locals with their constructions in place.
fn chain_use(
    use_stmt: &Stmt,
    whole: &str,
    found: &[(&String, &String, Vec<String>)],
    all_types: &HashMap<String, String>,
    is_type: &dyn Fn(&str) -> bool,
) -> Option<String> {
    let Stmt::Line(use_text) = use_stmt else {
        return None;
    };
    let indent = &use_text[..use_text.len() - use_text.trim_start().len()];
    let use_text = use_text.trim();
    let mut out = String::new();
    let mut last = 0;
    for (i, (local, ty, values)) in found.iter().enumerate() {
        let fields = constructor_fields(ty)?.len();
        // This block and the use are all its mentions, its declaration
        // aside.
        let mentions = occurrences(whole, local).len();
        if !(mentions == fields + 1 || mentions == fields + 2 && declared_default(whole, local, ty))
        {
            return None;
        }
        let [mention] = occurrences(use_text, local)[..] else {
            return None;
        };
        if mention < last {
            return None;
        }
        let between = &use_text[last..mention];
        // The values of this construction and the ones after it, which
        // the IL computed before `between` ran.
        let later = found[i..]
            .iter()
            .flat_map(|(_, _, values)| values.iter().map(String::as_str))
            .collect::<Vec<_>>()
            .join(", ");
        let ordered = if i == 0 {
            crate::tidy::runs_nothing_before(between, &later, is_type)
        } else {
            runs_nothing(between, &later)
        };
        let before = between.trim_end();
        let after = &use_text[mention + local.len()..];
        if !ordered
            || before.ends_with("ref")
            || before.ends_with("out")
            || before.ends_with(" in")
            || before.ends_with('&')
            || after.starts_with(['.', '[', '?'])
            || after.trim_start().starts_with('=') && !after.trim_start().starts_with("==")
        {
            return None;
        }
        out.push_str(between);
        out.push_str(&construction(ty, values, all_types));
        last = mention + local.len();
    }
    out.push_str(&use_text[last..]);
    Some(format!("{indent}{out}"))
}

/// Whether `whole` declares `local` as `T local = default;` (or with
/// `default(T)`): the one mention outside the blocks is then the
/// declaration, which reads nothing.
fn declared_default(whole: &str, local: &str, ty: &str) -> bool {
    whole.contains(&format!("{ty} {local} = default;"))
        || whole.contains(&format!("{ty} {local} = default({ty});"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(texts: &[&str]) -> Vec<Stmt> {
        texts.iter().map(|t| Stmt::Line(t.to_string())).collect()
    }

    #[test]
    fn blocks_become_constructions() {
        let texts = [
            "l4.x = 0.0f;",
            "l4.y = num;",
            "t.anchoredPosition = l4;",
            "l4.x = a;",
            "l4.y = b + 1.0f;",
            "M(l4, 2);",
        ];
        let whole = format!(
            "global::UnityEngine.Vector2 l4 = default;\n{}",
            texts.join("\n")
        );
        let mut stmts = lines(&texts);
        let types =
            HashMap::from_iter([("l4".to_string(), "global::UnityEngine.Vector2".to_string())]);
        assert_eq!(
            constructions(&mut stmts, &whole, &types, &|_| false),
            vec!["l4".to_string()]
        );
        let out: Vec<&str> = stmts.iter().filter_map(line).collect();
        assert_eq!(
            out,
            [
                "t.anchoredPosition = new global::UnityEngine.Vector2(0.0f, num);",
                "M(new global::UnityEngine.Vector2(a, b + 1.0f), 2);"
            ]
        );
    }

    #[test]
    fn a_read_elsewhere_keeps_the_fields() {
        let texts = ["l4.x = a;", "l4.y = b;", "t.p = l4;", "float f = l4.x;"];
        let whole = texts.join("\n");
        let mut stmts = lines(&texts);
        let types =
            HashMap::from_iter([("l4".to_string(), "global::UnityEngine.Vector2".to_string())]);
        assert!(constructions(&mut stmts, &whole, &types, &|_| false).is_empty());
        // Something running before the local in its use keeps the order.
        let texts = ["l4.x = a;", "l4.y = b;", "M(F(), l4);"];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types, &|_| false).is_empty());
        // By reference.
        let texts = ["l4.x = a;", "l4.y = b;", "M(ref l4);"];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types, &|_| false).is_empty());
    }

    #[test]
    fn chains_of_blocks_read_in_order() {
        let types = HashMap::from_iter([
            (
                "l1".to_string(),
                "global::UnityEngine.Quaternion".to_string(),
            ),
            ("l2".to_string(), "global::UnityEngine.Vector2".to_string()),
        ]);
        let texts = [
            "l1.x = a;",
            "l1.y = b;",
            "l1.z = c;",
            "l1.w = d;",
            "l2.x = e;",
            "l2.y = this.F;",
            "r = M(l1, n, 1.5f, l2);",
        ];
        let mut stmts = lines(&texts);
        let mut done = constructions(&mut stmts, &texts.join("\n"), &types, &|_| false);
        done.sort();
        assert_eq!(done, ["l1", "l2"]);
        let out: Vec<&str> = stmts.iter().filter_map(line).collect();
        assert_eq!(
            out,
            [
                "r = M(new global::UnityEngine.Quaternion(a, b, c, d), n, 1.5f, new global::UnityEngine.Vector2(e, this.F));"
            ]
        );
        // A call between the two would run before the second's values.
        let texts = [
            "l1.x = a;",
            "l1.y = b;",
            "l1.z = c;",
            "l1.w = d;",
            "l2.x = e;",
            "l2.y = f;",
            "r = M(l1, G(), l2);",
        ];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types, &|_| false).is_empty());
        // Read in the other order.
        let texts = [
            "l1.x = a;",
            "l1.y = b;",
            "l1.z = c;",
            "l1.w = d;",
            "l2.x = e;",
            "l2.y = f;",
            "r = M(l2, l1);",
        ];
        // (l2's block is right before the use: it alone becomes one.)
        let mut stmts = lines(&texts);
        assert_eq!(
            constructions(&mut stmts, &texts.join("\n"), &types, &|_| false),
            ["l2"]
        );
        // A local between the two that the second's values change, and
        // a division that may throw before them.
        for (value, between) in [("Mutate(ref n)", "n"), ("F()", "x / y")] {
            let use_text = format!("r = M(l1, {between}, l2);");
            let texts = [
                "l1.x = a;",
                "l1.y = b;",
                "l1.z = c;",
                "l1.w = d;",
                &format!("l2.x = {value};"),
                "l2.y = f;",
                &use_text,
            ];
            let mut stmts = lines(&texts);
            assert!(constructions(&mut stmts, &texts.join("\n"), &types, &|_| false).is_empty());
        }
    }

    #[test]
    fn a_member_read_before_the_local_waits_for_its_values() {
        let types =
            HashMap::from_iter([("l4".to_string(), "global::UnityEngine.Vector2".to_string())]);
        // `this.target` may be another object once `F()` has run.
        let texts = ["l4.x = F();", "l4.y = 0.0f;", "this.target.position = l4;"];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types, &|_| false).is_empty());
        let texts = ["l4.x = a;", "l4.y = 0.0f;", "this.target.position = l4;"];
        let mut stmts = lines(&texts);
        assert_eq!(
            constructions(&mut stmts, &texts.join("\n"), &types, &|_| false),
            ["l4"]
        );
    }

    #[test]
    fn collapses_pure_struct_constants_and_ref_copies() {
        let types = HashMap::from_iter([
            ("l5".to_string(), "global::UnityEngine.Vector2".to_string()),
            ("l0".to_string(), "global::UnityEngine.Vector2".to_string()),
        ]);
        // Pure constant moves even past a cast/member assignment target.
        let texts = [
            "l5.x = global::UnityEngine.Vector2.zero.x;",
            "l5.y = global::UnityEngine.Vector2.zero.y;",
            "((global::UnityEngine.RectTransform)(l0)).anchoredPosition = l5;",
        ];
        let mut stmts = lines(&texts);
        assert_eq!(
            constructions(&mut stmts, &texts.join("\n"), &types, &|_| false),
            ["l5"]
        );
        assert_eq!(
            stmts.iter().filter_map(line).collect::<Vec<_>>(),
            [
                "((global::UnityEngine.RectTransform)(l0)).anchoredPosition = global::UnityEngine.Vector2.zero;"
            ]
        );

        // Inline `new Vector2(Vector2.zero.x, Vector2.zero.y)` collapses.
        let texts = [
            "this.Apply(new global::UnityEngine.Vector2(global::UnityEngine.Vector2.zero.x, global::UnityEngine.Vector2.zero.y));",
        ];
        let mut stmts = lines(&texts);
        constructions(&mut stmts, &texts.join("\n"), &types, &|_| false);
        assert_eq!(
            stmts.iter().filter_map(line).collect::<Vec<_>>(),
            ["this.Apply(global::UnityEngine.Vector2.zero);"]
        );

        // `ref` field stores to `this._size` collapse to `Vector2.zero` and local copy `l0`.
        let texts = [
            "ref global::UnityEngine.Vector2 v7 = ref this._size;",
            "v7.x = global::UnityEngine.Vector2.zero.x;",
            "ref global::UnityEngine.Vector2 v10 = ref this._size;",
            "v10.y = global::UnityEngine.Vector2.zero.y;",
            "ref global::UnityEngine.Vector2 v12 = ref this._last;",
            "v12.x = l0.x;",
            "ref global::UnityEngine.Vector2 v16 = ref this._last;",
            "v16.y = l0.y;",
        ];
        let mut stmts = lines(&texts);
        constructions(&mut stmts, &texts.join("\n"), &types, &|_| false);
        assert_eq!(
            stmts.iter().filter_map(line).collect::<Vec<_>>(),
            [
                "this._size = global::UnityEngine.Vector2.zero;",
                "this._last = l0;",
            ]
        );
    }
}
