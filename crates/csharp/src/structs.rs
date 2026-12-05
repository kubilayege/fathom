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
fn constructor_fields(ty: &str) -> Option<&'static [&'static str]> {
    Some(match ty {
        "global::UnityEngine.Vector2" => &["x", "y"],
        "global::UnityEngine.Vector3" => &["x", "y", "z"],
        "global::UnityEngine.Vector4" | "global::UnityEngine.Quaternion" => &["x", "y", "z", "w"],
        "global::UnityEngine.Color" => &["r", "g", "b", "a"],
        _ => return None,
    })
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
    if !crate::tidy::runs_nothing_before(&use_text[..*mention], &values.join(", "), is_type) {
        return None;
    }
    let construction = construction(ty, &values);
    Some((
        fields.len() + 1,
        format!(
            "{indent}{}{construction}{}",
            &use_text[..*mention],
            &use_text[mention + local.len()..]
        ),
    ))
}

/// `new T(values)`, or `T.zero` for zeros of a vector.
fn construction(ty: &str, values: &[String]) -> String {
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
    is_type: &dyn Fn(&str) -> bool,
) -> usize {
    let mut found = 0;
    let mut index = 0;
    while index < stmts.len() {
        if let Some((len, written)) = block_at(stmts, index, local, ty, is_type) {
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
                found += blocks(then, local, ty, rewrite, is_type);
                found += blocks(otherwise, local, ty, rewrite, is_type);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                found += blocks(body, local, ty, rewrite, is_type);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    found += blocks(body, local, ty, rewrite, is_type);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                found += blocks(body, local, ty, rewrite, is_type);
                for (_, body) in handlers {
                    found += blocks(body, local, ty, rewrite, is_type);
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
    for (local, ty) in locals {
        let fields = constructor_fields(ty).expect("filtered");
        let mentions = occurrences(whole, local).len();
        if mentions == 0 {
            continue;
        }
        let count = blocks(stmts, local, ty, false, is_type);
        // Every mention a block's (fields, use), and at most the one
        // declaration besides.
        let in_blocks = count * (fields.len() + 1);
        if count == 0 || !(mentions == in_blocks || mentions == in_blocks + 1) {
            continue;
        }
        if mentions == in_blocks + 1 && !declared_default(whole, local, ty) {
            continue;
        }
        blocks(stmts, local, ty, true, is_type);
        done.push(local.clone());
    }
    let remaining: HashMap<String, String> = types
        .iter()
        .filter(|(local, ty)| constructor_fields(ty).is_some() && !done.contains(local))
        .map(|(l, t)| (l.clone(), t.clone()))
        .collect();
    done.extend(chains(stmts, whole, &remaining, is_type));
    done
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
            .then(|| chain_use(stmts.get(at)?, whole, &found, is_type))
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
                done.extend(chains(then, whole, types, is_type));
                done.extend(chains(otherwise, whole, types, is_type));
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                done.extend(chains(body, whole, types, is_type));
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    done.extend(chains(body, whole, types, is_type));
                }
            }
            Stmt::Try { body, handlers, .. } => {
                done.extend(chains(body, whole, types, is_type));
                for (_, body) in handlers {
                    done.extend(chains(body, whole, types, is_type));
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
        out.push_str(&construction(ty, values));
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
}
