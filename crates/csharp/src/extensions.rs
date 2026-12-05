//! Extension method call syntax: `x.M(a)` for `Owner.M(x, a)`.
//!
//! The body writer spells a call of an extension method that C# would bind
//! the same way from either form as
//! `global::Ns.Owner.__extcall__M(__extrecv__(x), a)`. The pass that writes
//! `using` directives ([`crate::usings::shorten`]) turns it into `x.M(a)`
//! when it may import `Ns` (and then does), and every other output keeps
//! the static call ([`strip`]). The extension syntax compiles to the same
//! `call` either way.
//!
//! The body writer checks that the extension call binds to the same method:
//! no class of any loaded module but the owner declares an extension method
//! of that name that might apply to the receiver, so importing namespaces
//! adds no candidate; the receiver's
//! type declares no member of that name, so member lookup finds nothing
//! before the extension methods; and the receiver converts to the first
//! parameter as written (an extension receiver takes only identity,
//! reference and boxing conversions, so its argument text keeps every cast
//! a static call would).

use fathom_cil::det::HashMap;
use fathom_cil::sig::TypeSig;
use fathom_cil::tables::*;
use fathom_cil::universe::{ModuleId, TypeDefId};
use fathom_cil::{TableId, Token, Universe};
use std::cell::RefCell;
use std::rc::Rc;

/// Marks the method name of a call to write with extension syntax.
pub const CALL: &str = "__extcall__";
/// Wraps the receiver of a call marked with [`CALL`].
pub const RECEIVER: &str = "__extrecv__";

/// Whether the custom attributes of `parent` include one of class `name`.
pub fn has_attribute(universe: &Universe, module: ModuleId, parent: Token, name: &str) -> bool {
    let loaded = universe.module(module);
    let tables = &loaded.metadata().tables;
    let Some(rows) = loaded.relations.custom_attributes.get(&parent) else {
        return false;
    };
    rows.iter().any(|&rid| {
        let Ok(row) = CustomAttributeRow::read(tables, rid) else {
            return false;
        };
        let owner = match row.constructor.table_id() {
            Some(TableId::MemberRef) => MemberRefRow::read(tables, row.constructor.rid())
                .ok()
                .map(|r| r.class),
            Some(TableId::MethodDef) => loaded
                .relations
                .method_owner
                .get(&row.constructor.rid())
                .map(|&o| Token::new(TableId::TypeDef, o)),
            _ => None,
        };
        owner
            .and_then(|owner| universe.full_name(module, owner))
            .is_some_and(|(_, names)| names.last() == Some(&name.as_bytes()))
    })
}

/// An extension method: its class, and its first parameter's type in
/// the class's module.
#[derive(Clone, Debug)]
pub struct Extension {
    pub class: TypeDefId,
    pub first: Option<TypeSig>,
}

/// Every extension method of the loaded modules, by name.
pub type Index = HashMap<String, Vec<Extension>>;

thread_local! {
    /// [`methods_by_name`] of the last universe asked about, by its
    /// address and module count.
    static INDEX: RefCell<Option<(usize, usize, Rc<Index>)>> = const { RefCell::new(None) };
}

/// The extension methods of all loaded modules, by name.
pub fn methods_by_name(universe: &Universe) -> Rc<Index> {
    let key = (
        universe as *const Universe as usize,
        universe.modules().count(),
    );
    if let Some(index) = INDEX.with(|i| {
        i.borrow()
            .as_ref()
            .filter(|(a, n, _)| (*a, *n) == key)
            .map(|(_, _, index)| index.clone())
    }) {
        return index;
    }
    let mut index: Index = HashMap::default();
    for (id, module) in universe.modules() {
        let metadata = module.metadata();
        let tables = &metadata.tables;
        let types = tables.row_count(TableId::TypeDef);
        for rid in 1..=types {
            let token = Token::new(TableId::TypeDef, rid);
            if !module.relations.custom_attributes.contains_key(&token)
                || !has_attribute(universe, id, token, "ExtensionAttribute")
            {
                continue;
            }
            for m in metadata.type_methods(rid).unwrap_or_default() {
                if !has_attribute(
                    universe,
                    id,
                    Token::new(TableId::MethodDef, m),
                    "ExtensionAttribute",
                ) {
                    continue;
                }
                let Ok(row) = MethodDefRow::read(tables, m) else {
                    continue;
                };
                let Ok(name) = metadata.strings.get(row.name.0) else {
                    continue;
                };
                let first = metadata
                    .blobs
                    .get(row.signature.0)
                    .ok()
                    .and_then(|blob| fathom_cil::sig::method(blob).ok())
                    .and_then(|sig| sig.params.first().cloned());
                index.entry(name.to_string()).or_default().push(Extension {
                    class: TypeDefId { module: id, rid },
                    first,
                });
            }
        }
    }
    let index = Rc::new(index);
    INDEX.with(|i| *i.borrow_mut() = Some((key.0, key.1, index.clone())));
    index
}

/// The end of the string or character literal starting at `at`.
fn literal_end(bytes: &[u8], at: usize) -> usize {
    let quote = bytes[at];
    let mut i = at + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b if b == quote => return i + 1,
            _ => i += 1,
        }
    }
    bytes.len()
}

/// The offset of the bracket closing the one at `open`.
fn closing(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Whether `text` can stand before `.M(...)` as it is: names, member
/// accesses, calls, element accesses and string literals, which bind
/// tighter than member access.
fn is_primary(text: &str) -> bool {
    let bytes = text.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first == b'_' || first == b'"' || first == b'@' || first.is_ascii_alphabetic()) {
        return false;
    }
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => i = literal_end(bytes, i),
            b'(' | b'[' => match closing(text, i) {
                Some(end) => i = end + 1,
                None => return false,
            },
            b'<' => {
                // Type arguments of a generic method call: `M<T>(`.
                let Some(end) = text[i..].find('>') else {
                    return false;
                };
                let inner = &text[i + 1..i + end];
                if !inner
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_.:, <>[]".contains(&b))
                    || !text[i + end + 1..].starts_with('(')
                {
                    return false;
                }
                i += end + 1;
            }
            b if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'@' => i += 1,
            b if b >= 0x80 => i += 1,
            _ => return false,
        }
    }
    true
}

/// Writes the calls of `line` marked with [`CALL`] with extension syntax
/// where `import` accepts the owner's namespace (`""` for the global one),
/// and as the static calls they are elsewhere.
pub fn rewrite(line: &str, mut import: impl FnMut(&str) -> bool) -> String {
    let mut line = line.to_string();
    // The innermost (last) first, so receivers are final when used.
    while let Some(at) = line.rfind(CALL) {
        let Some(done) = rewrite_at(&line, at, &mut import) else {
            // Not the shape the writer makes: drop the markers.
            return line.replace(CALL, "").replace(RECEIVER, "");
        };
        line = done;
    }
    line
}

/// [`rewrite`] with nothing imported: the static calls.
pub fn strip(line: &str) -> String {
    if line.contains(CALL) {
        rewrite(line, |_| false)
    } else {
        line.to_string()
    }
}

fn rewrite_at(line: &str, at: usize, import: &mut impl FnMut(&str) -> bool) -> Option<String> {
    let bytes = line.as_bytes();
    // `global::Ns.Owner.` before the marker.
    let dot = at.checked_sub(1).filter(|&d| bytes[d] == b'.')?;
    let mut start = dot;
    while start > 0 {
        let b = bytes[start - 1];
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'@' || b >= 0x80 {
            start -= 1;
        } else {
            break;
        }
    }
    let owner = &line[start..dot];
    let global = start.checked_sub("global::".len())?;
    if &line[global..start] != "global::" {
        return None;
    }
    let namespace = owner.rsplit_once('.').map_or("", |(n, _)| n);
    // The method name and its type arguments.
    let name_start = at + CALL.len();
    let name_len = line[name_start..]
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '@'))
        .unwrap_or(line.len() - name_start);
    let mut pos = name_start + name_len;
    if line[pos..].starts_with('<') {
        let mut depth = 0usize;
        let mut end = None;
        for (i, b) in line[pos..].bytes().enumerate() {
            match b {
                b'<' => depth += 1,
                b'>' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(pos + i + 1);
                        break;
                    }
                }
                b'(' | b')' | b';' | b'"' => return None,
                _ => {}
            }
        }
        pos = end?;
    }
    let method = &line[name_start..pos];
    let opener = format!("({RECEIVER}(");
    if !line[pos..].starts_with(&opener) {
        return None;
    }
    let receiver_open = pos + 1 + RECEIVER.len();
    let receiver_close = closing(line, receiver_open)?;
    let receiver = &line[receiver_open + 1..receiver_close];
    let after = receiver_close + 1;
    let (rest, more) = if line[after..].starts_with(", ") {
        (after + 2, true)
    } else if line[after..].starts_with(')') {
        (after, false)
    } else {
        return None;
    };
    if import(namespace) {
        let receiver = if is_primary(receiver) {
            receiver.to_string()
        } else {
            format!("({receiver})")
        };
        let _ = more;
        Some(format!(
            "{}{receiver}.{method}({}",
            &line[..global],
            &line[rest..]
        ))
    } else {
        Some(format!(
            "{}{method}({receiver}{}",
            &line[..at],
            &line[after..]
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extension_syntax_and_static_calls() {
        let line = "int n = global::System.Linq.Enumerable.__extcall__Count<int>(__extrecv__(global::System.Linq.Enumerable.__extcall__Where<int>(__extrecv__(list), f)));";
        assert_eq!(
            rewrite(line, |_| true),
            "int n = list.Where<int>(f).Count<int>();"
        );
        assert_eq!(
            strip(line),
            "int n = global::System.Linq.Enumerable.Count<int>(global::System.Linq.Enumerable.Where<int>(list, f));"
        );
        let cast = "x = global::A.B.__extcall__M(__extrecv__((global::I)(y)), \"a, (b\");";
        assert_eq!(
            rewrite(cast, |n| n == "A"),
            "x = ((global::I)(y)).M(\"a, (b\");"
        );
        let literal = "global::E.__extcall__Twice(__extrecv__(1 + 2));";
        assert_eq!(rewrite(literal, |n| n.is_empty()), "(1 + 2).Twice();");
    }

    #[test]
    fn primary_receivers() {
        assert!(is_primary("a.b[1].c(d, e)"));
        assert!(is_primary("\"text\""));
        assert!(is_primary("M<int>(x)"));
        assert!(!is_primary("(T)(x)"));
        assert!(!is_primary("a + b"));
        assert!(!is_primary("new T()"));
        assert!(!is_primary("1"));
        assert!(!is_primary("a ? b : c"));
        assert!(!is_primary("x as T"));
    }
}
