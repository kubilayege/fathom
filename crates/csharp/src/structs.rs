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
fn block_at(stmts: &[Stmt], at: usize, local: &str, ty: &str) -> Option<(usize, String)> {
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
    if !crate::tidy::runs_nothing_before(&use_text[..*mention]) {
        return None;
    }
    let construction = if values
        .iter()
        .all(|v| matches!(v.as_str(), "0.0f" | "0f" | "0.0" | "0"))
        && ty != "global::UnityEngine.Color"
        && ty != "global::UnityEngine.Quaternion"
    {
        format!("{ty}.zero")
    } else {
        format!("new {ty}({})", values.join(", "))
    };
    Some((
        fields.len() + 1,
        format!(
            "{indent}{}{construction}{}",
            &use_text[..*mention],
            &use_text[mention + local.len()..]
        ),
    ))
}

/// The blocks of `stmts` (and nested statements) for `local`, as
/// (statement list, index) paths are hard to keep: counts them, and with
/// `rewrite` replaces them.
fn blocks(stmts: &mut Vec<Stmt>, local: &str, ty: &str, rewrite: bool) -> usize {
    let mut found = 0;
    let mut index = 0;
    while index < stmts.len() {
        if let Some((len, written)) = block_at(stmts, index, local, ty) {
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
                found += blocks(then, local, ty, rewrite);
                found += blocks(otherwise, local, ty, rewrite);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                found += blocks(body, local, ty, rewrite);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    found += blocks(body, local, ty, rewrite);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                found += blocks(body, local, ty, rewrite);
                for (_, body) in handlers {
                    found += blocks(body, local, ty, rewrite);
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
        let count = blocks(stmts, local, ty, false);
        // Every mention a block's (fields, use), and at most the one
        // declaration besides.
        let in_blocks = count * (fields.len() + 1);
        if count == 0 || !(mentions == in_blocks || mentions == in_blocks + 1) {
            continue;
        }
        if mentions == in_blocks + 1 && !declared_default(whole, local, ty) {
            continue;
        }
        blocks(stmts, local, ty, true);
        done.push(local.clone());
    }
    done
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
            constructions(&mut stmts, &whole, &types),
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
        assert!(constructions(&mut stmts, &whole, &types).is_empty());
        // Something running before the local in its use keeps the order.
        let texts = ["l4.x = a;", "l4.y = b;", "M(F(), l4);"];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types).is_empty());
        // By reference.
        let texts = ["l4.x = a;", "l4.y = b;", "M(ref l4);"];
        let mut stmts = lines(&texts);
        assert!(constructions(&mut stmts, &texts.join("\n"), &types).is_empty());
    }
}
