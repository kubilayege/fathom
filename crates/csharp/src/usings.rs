//! Short type names and `using` directives.
//!
//! The writer spells every type `global::Namespace.Type`, which nothing in
//! scope can rebind, and the passes that read its output match those
//! spellings. This last pass shortens a name only where C# binds the shorter
//! name to the same type or member, by the lookup rules of the C# spec
//! (simple names, §12.8.4; namespace and type names, §7.6):
//!
//! - `Type`, with `using Namespace;` at the top of the file, when no local,
//!   parameter, member of an enclosing type or its bases, type parameter,
//!   type or namespace of an enclosing namespace, or type of another imported
//!   namespace has that name;
//! - else `Namespace.Type`, when the namespace's first part binds to the
//!   global namespace's;
//! - `Member` for `Type.Member`, a static member or nested type of an
//!   enclosing type, when nothing nearer has that name and every member of
//!   that name is static;
//! - `T?` for `System.Nullable<T>`.
//!
//! Anything the check is unsure of (a base type that does not resolve, a
//! name both a namespace and a type use) keeps the longer spelling.

use crate::decl::{field_name, method_name};
use crate::names::{ident, split_arity};
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::opcodes::{Operand, decode};
use fathom_cil::sig::{self, TypeSig};
use fathom_cil::tables::*;
use fathom_cil::universe::{ModuleId, TypeDefId};
use fathom_cil::{TableId, Token, Universe};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The public top-level types of netstandard 2.1 and Unity 6000.0's engine
/// assemblies, by namespace.
const FRAMEWORK_TYPES: &str = crate::framework::TYPES;

/// The bit of a line's scope that marks a namespace's block (see `shorten`).
pub const NAMESPACE_SCOPE: u32 = 0x8000_0000;

/// The line a method that does not lift keeps; tools look for it verbatim.
const STUB: &str = "throw (global::System.Exception)(null);";

/// What a name stands for among a type's members.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// Static members only (fields, methods, properties).
    Static,
    /// A nested type.
    Nested,
    /// Instance members, type parameters, events, or a mix.
    Other,
}

/// The names member lookup finds in a type: its members and those of its
/// base types, and its type parameters.
#[derive(Default)]
struct Level {
    names: HashMap<String, Kind>,
    /// A base type did not resolve: any name may be a member.
    unknown: bool,
}

impl Level {
    fn add(&mut self, name: String, kind: Kind) {
        self.names
            .entry(name)
            .and_modify(|k| {
                if *k != kind {
                    *k = Kind::Other;
                }
            })
            .or_insert(kind);
    }

    fn has(&self, name: &str) -> bool {
        self.unknown || self.names.contains_key(name)
    }
}

/// Where a line is: its namespace, its enclosing types (innermost first)
/// and the names its type declares as locals, parameters or labels.
struct Scope {
    namespace: Vec<String>,
    chain: Vec<TypeDefId>,
    bare: HashSet<String>,
}

/// How a short name binds to its type.
enum Binding {
    /// Through the enclosing namespaces.
    Walk,
    /// Through a `using` directive for this namespace.
    Import(String),
}

struct Shortener<'u, 'a> {
    universe: &'u Universe<'a>,
    /// (namespace, name, arity) of every top-level type, as written.
    types: HashSet<(String, String, usize)>,
    /// (namespace, name) of every top-level type, any arity.
    any_arity: HashSet<(String, String)>,
    /// (name, arity) to the namespaces with such a type.
    by_name: HashMap<(String, usize), BTreeSet<String>>,
    /// Every namespace, as written, with its enclosing ones.
    namespaces: HashSet<String>,
    /// Namespaces `using` directives may import.
    imports: BTreeSet<String>,
    /// Namespaces a short name needs imported.
    used: RefCell<BTreeSet<String>>,
    levels: RefCell<HashMap<TypeDefId, Rc<Level>>>,
    nested: RefCell<HashMap<ModuleId, Rc<HashMap<u32, Vec<u32>>>>>,
}

fn written_namespace(raw: &str) -> Vec<String> {
    raw.split('.')
        .filter(|part| !part.is_empty())
        .map(ident)
        .collect()
}

fn is_ident_start(c: char) -> bool {
    c == '_' || c == '@' || c.is_alphabetic()
}

fn is_ident_char(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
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

/// The identifier starting at `at`, if one does.
fn ident_at(line: &str, at: usize) -> Option<&str> {
    let rest = &line[at..];
    let mut chars = rest.char_indices();
    let (_, first) = chars.next()?;
    if !is_ident_start(first) {
        return None;
    }
    let end = chars
        .find(|&(_, c)| !is_ident_char(c))
        .map_or(rest.len(), |(i, _)| i);
    Some(&rest[..end])
}

/// The words of `line` outside literals and comments, with what precedes
/// each (the last non-space character before it, or `None` at the start).
fn words(line: &str) -> Vec<(usize, &str)> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            i = literal_end(bytes, i);
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            break;
        }
        let c = line[i..].chars().next().unwrap_or(' ');
        if is_ident_start(c) || c.is_numeric() {
            let rest = &line[i..];
            let len = rest
                .char_indices()
                .skip(1)
                .find(|&(_, c)| !is_ident_char(c))
                .map_or(rest.len(), |(at, _)| at);
            if !c.is_numeric() {
                out.push((i, &rest[..len]));
            }
            i += len;
            continue;
        }
        i += c.len_utf8();
    }
    out
}

const MODIFIERS: &[&str] = &[
    "public",
    "private",
    "protected",
    "internal",
    "static",
    "unsafe",
    "extern",
];

/// The identifiers of `lines` (a type's members) that may name a local, a
/// parameter, a label, a type parameter or an unqualified member: words not
/// after `.` or `::`, leaving out type names after `class`, `struct`,
/// `interface`, `enum`, the names of constructor and finalizer declarations
/// of `own`, and on the lines that declare members (the least indented),
/// the type's own `members` outside parentheses.
fn bare_names<'l>(
    lines: impl Iterator<Item = &'l str> + Clone,
    own: &str,
    members: &HashSet<String>,
) -> HashSet<String> {
    let indent = |line: &str| line.len() - line.trim_start().len();
    let member_indent = lines
        .clone()
        .filter(|line| !line.trim().is_empty())
        .map(indent)
        .min()
        .unwrap_or(0);
    let mut bare = HashSet::default();
    for line in lines {
        let found = words(line);
        let declares = indent(line) == member_indent;
        // Parentheses open before each word, counted as the words go.
        let (mut depth, mut counted) = (0usize, 0usize);
        for (index, &(at, word)) in found.iter().enumerate() {
            if declares {
                depth = paren_depth(&line[counted..at], depth);
                counted = at;
            }
            let before = line[..at].trim_end();
            if before.ends_with('.') || before.ends_with("::") {
                continue;
            }
            // A member an object initializer sets (`new T() { A = x, B = y
            // }`) is looked up in the created type, not in scope.
            let after = &line[at + word.len()..];
            if (before.ends_with('{') || before.ends_with(','))
                && before.contains("new ")
                && after.starts_with(" = ")
            {
                continue;
            }
            if declares && members.contains(word) && depth == 0 {
                continue;
            }
            let previous = index
                .checked_sub(1)
                .map(|p| found[p])
                .filter(|&(p_at, p_word)| line[p_at + p_word.len()..at].trim().is_empty());
            let previous_word = previous.map(|(_, w)| w);
            if matches!(
                previous_word,
                Some("class" | "struct" | "interface" | "enum" | "record")
            ) {
                continue;
            }
            if word == own
                && line[at + word.len()..].trim_start().starts_with('(')
                && (before.is_empty()
                    || before.ends_with('~')
                    || previous_word.is_some_and(|w| MODIFIERS.contains(&w)))
            {
                continue;
            }
            bare.insert(word.to_string());
        }
    }
    bare
}

/// How many parentheses are open at the end of `text`, outside literals,
/// with `depth` open before it.
fn paren_depth(text: &str, mut depth: usize) -> usize {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    depth
}

/// Byte offsets of the attribute names in `line`: right after the `[` of
/// an attribute section, its `target:` or a `,` between its attributes.
fn attribute_names(line: &str) -> HashSet<usize> {
    let bytes = line.as_bytes();
    let mut names = HashSet::default();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            i = literal_end(bytes, i);
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            break;
        }
        let before = line[..i].trim_end();
        if b == b'[' && (before.is_empty() || before.ends_with('(') || before.ends_with(',')) {
            // An attribute section: names follow `[`, `target:` and `,` at
            // its own depth.
            let mut depth = 0usize;
            let mut j = i + 1;
            let mut expect_name = true;
            while j < bytes.len() {
                let c = bytes[j];
                match c {
                    b'"' | b'\'' => {
                        j = literal_end(bytes, j);
                        expect_name = false;
                        continue;
                    }
                    b' ' => {}
                    b'(' | b'[' | b'{' => {
                        depth += 1;
                        expect_name = false;
                    }
                    b')' | b'}' => {
                        depth = depth.saturating_sub(1);
                    }
                    b']' => {
                        if depth == 0 {
                            break;
                        }
                        depth -= 1;
                    }
                    b',' if depth == 0 => expect_name = true,
                    b':' if depth == 0 && bytes.get(j + 1) != Some(&b':') => expect_name = true,
                    _ => {
                        if expect_name && depth == 0 {
                            let word_end = line[j..]
                                .char_indices()
                                .find(|&(_, c)| !is_ident_char(c))
                                .map_or(line.len(), |(at, _)| j + at);
                            let after = &line[word_end..];
                            // A target (`field:`) is followed by one `:`.
                            if !(after.starts_with(':') && !after.starts_with("::")) {
                                names.insert(j);
                                expect_name = false;
                            }
                            j = word_end.max(j + 1);
                            continue;
                        }
                    }
                }
                j += 1;
            }
            i = j + 1;
            continue;
        }
        i += line[i..].chars().next().map_or(1, char::len_utf8);
    }
    names
}

/// The `<...>` starting at `at` (which holds `<`): its end (after `>`) and
/// how many type arguments it has.
fn type_arguments(line: &str, at: usize) -> Option<(usize, usize)> {
    let bytes = line.as_bytes();
    let mut depth = 0usize;
    let mut parens = 0usize;
    let mut count = 1;
    for (i, &b) in bytes.iter().enumerate().skip(at) {
        match b {
            b'<' => depth += 1,
            b'>' => {
                depth -= 1;
                if depth == 0 {
                    return Some((i + 1, count));
                }
            }
            b'(' => parens += 1,
            b')' => parens = parens.checked_sub(1)?,
            b',' if depth == 1 && parens == 0 => count += 1,
            b';' | b'{' | b'}' | b'=' | b'"' | b'\'' => return None,
            _ => {}
        }
    }
    None
}

impl<'u, 'a> Shortener<'u, 'a> {
    fn new(universe: &'u Universe<'a>) -> Self {
        let mut this = Self {
            universe,
            types: HashSet::default(),
            any_arity: HashSet::default(),
            by_name: HashMap::default(),
            namespaces: HashSet::default(),
            imports: BTreeSet::new(),
            used: RefCell::new(BTreeSet::new()),
            levels: RefCell::new(HashMap::default()),
            nested: RefCell::new(HashMap::default()),
        };
        // IL2CPP strips the types a game does not use from its metadata,
        // and the code compiles against the full assemblies: their types
        // count too.
        for line in FRAMEWORK_TYPES.lines() {
            let (namespace, names) = line.split_once('\t').unwrap_or(("", line));
            for name in names.split(' ').filter(|name| !name.is_empty()) {
                this.add_type(namespace, name);
            }
        }
        for (_, module) in universe.modules() {
            let metadata = module.metadata();
            let tables = &metadata.tables;
            let text = |index: StringIndex| {
                String::from_utf8_lossy(metadata.strings.bytes(index.0).unwrap_or_default())
                    .into_owned()
            };
            for rid in 1..=tables.row_count(TableId::TypeDef) {
                if module.relations.enclosing_type.contains_key(&rid) {
                    continue;
                }
                if let Ok(row) = TypeDefRow::read(tables, rid) {
                    this.add_type(&text(row.namespace), &text(row.name));
                }
            }
            for rid in 1..=tables.row_count(TableId::ExportedType) {
                if let Ok(row) = ExportedTypeRow::read(tables, rid)
                    && row.implementation.table_id() != Some(TableId::ExportedType)
                {
                    this.add_type(&text(row.namespace), &text(row.name));
                }
            }
        }
        this
    }

    fn add_type(&mut self, namespace: &str, name: &str) {
        let parts = written_namespace(namespace);
        let (name, arity) = split_arity(name);
        let name = ident(name);
        let namespace = parts.join(".");
        self.types.insert((namespace.clone(), name.clone(), arity));
        self.any_arity.insert((namespace.clone(), name.clone()));
        self.by_name
            .entry((name, arity))
            .or_default()
            .insert(namespace);
        for end in 1..=parts.len() {
            self.namespaces.insert(parts[..end].join("."));
        }
    }

    fn nested_of(&self, module: ModuleId) -> Rc<HashMap<u32, Vec<u32>>> {
        self.nested
            .borrow_mut()
            .entry(module)
            .or_insert_with(|| {
                let mut map: HashMap<u32, Vec<u32>> = HashMap::default();
                for (&inner, &outer) in &self.universe.module(module).relations.enclosing_type {
                    map.entry(outer).or_default().push(inner);
                }
                Rc::new(map)
            })
            .clone()
    }

    fn level(&self, id: TypeDefId) -> Rc<Level> {
        if let Some(level) = self.levels.borrow().get(&id) {
            return level.clone();
        }
        let mut level = Level::default();
        let module = self.universe.module(id.module);
        for &rid in module
            .relations
            .generic_params
            .get(&Token::new(TableId::TypeDef, id.rid))
            .map_or(&[][..], Vec::as_slice)
        {
            if let Ok(row) = GenericParamRow::read(&module.metadata().tables, rid) {
                let raw = module
                    .metadata()
                    .strings
                    .get(row.name.0)
                    .unwrap_or_default();
                level.add(ident(&raw), Kind::Other);
            }
        }
        let interface = TypeDefRow::read(&module.metadata().tables, id.rid)
            .is_ok_and(|row| row.flags & 0x20 != 0);
        // The type and its base classes; an interface's base interfaces
        // and object's members.
        let mut pending = vec![id];
        let mut seen: HashSet<TypeDefId> = HashSet::default();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) || seen.len() > 256 {
                continue;
            }
            self.members(current, &mut level);
            match self.universe.base_type(current) {
                Ok(Some(base)) => pending.push(base),
                Ok(None) => {}
                Err(_) => level.unknown = true,
            }
            if interface {
                let owner = self.universe.module(current.module);
                for &row_id in owner
                    .relations
                    .interface_impls
                    .get(&current.rid)
                    .map_or(&[][..], Vec::as_slice)
                {
                    let base = InterfaceImplRow::read(&owner.metadata().tables, row_id)
                        .ok()
                        .and_then(|row| {
                            self.universe
                                .resolve_type_token(current.module, row.interface)
                                .ok()
                        });
                    match base {
                        Some(base) => pending.push(base),
                        None => level.unknown = true,
                    }
                }
            }
        }
        if interface {
            for name in [
                "Equals",
                "GetHashCode",
                "GetType",
                "ToString",
                "ReferenceEquals",
                "MemberwiseClone",
                "Finalize",
            ] {
                level.add(name.into(), Kind::Other);
            }
        }
        let level = Rc::new(level);
        self.levels.borrow_mut().insert(id, level.clone());
        level
    }

    /// Adds the members `id` declares to `level`.
    fn members(&self, id: TypeDefId, level: &mut Level) {
        let module = self.universe.module(id.module);
        let metadata = module.metadata();
        let tables = &metadata.tables;
        let text = |index: StringIndex| metadata.strings.get(index.0).unwrap_or_default();
        let kind_of = |flags: u32| {
            if flags & 0x10 != 0 {
                Kind::Static
            } else {
                Kind::Other
            }
        };
        for field in metadata.type_fields(id.rid).unwrap_or_default() {
            if let Ok(row) = FieldRow::read(tables, field) {
                let kind = kind_of(row.flags as u32);
                level.add(ident(&text(row.name)), kind);
                level.add(field_name(self.universe, id.module, field), kind);
            }
        }
        for method in metadata.type_methods(id.rid).unwrap_or_default() {
            if let Ok(row) = MethodDefRow::read(tables, method) {
                let raw = text(row.name);
                if raw == ".ctor" || raw == ".cctor" {
                    continue;
                }
                let kind = kind_of(row.flags as u32);
                level.add(ident(&raw), kind);
                level.add(method_name(self.universe, id.module, method), kind);
            }
        }
        for property in metadata.type_properties(id.rid).unwrap_or_default() {
            if let Ok(row) = PropertyRow::read(tables, property) {
                // The signature's HASTHIS bit says whether it is static.
                let instance = metadata
                    .blobs
                    .get(row.signature.0)
                    .ok()
                    .and_then(|blob| blob.first().copied())
                    .is_none_or(|header| header & 0x20 != 0);
                let kind = if instance { Kind::Other } else { Kind::Static };
                level.add(ident(&text(row.name)), kind);
            }
        }
        for event in metadata.type_events(id.rid).unwrap_or_default() {
            if let Ok(row) = EventRow::read(tables, event) {
                level.add(ident(&text(row.name)), Kind::Other);
            }
        }
        for &inner in self
            .nested_of(id.module)
            .get(&id.rid)
            .map_or(&[][..], Vec::as_slice)
        {
            if let Ok(row) = TypeDefRow::read(tables, inner) {
                level.add(ident(split_arity(&text(row.name)).0), Kind::Nested);
            }
        }
    }

    /// The written namespace and names (outermost first) of a type.
    fn path(&self, id: TypeDefId) -> (String, Vec<String>) {
        let module = self.universe.module(id.module);
        let tables = &module.metadata().tables;
        let text = |index: StringIndex| module.metadata().strings.get(index.0).unwrap_or_default();
        let mut names = Vec::new();
        let mut rid = id.rid;
        loop {
            let Ok(row) = TypeDefRow::read(tables, rid) else {
                return (String::new(), Vec::new());
            };
            names.push(ident(split_arity(&text(row.name)).0));
            match module.relations.enclosing_type.get(&rid) {
                Some(&outer) => rid = outer,
                None => {
                    names.reverse();
                    return (written_namespace(&text(row.namespace)).join("."), names);
                }
            }
        }
    }

    /// Whether `name` is a local, parameter or member name where `scope`
    /// is, which hides types and namespaces of that name.
    fn hidden(&self, scope: &Scope, name: &str) -> bool {
        scope.bare.contains(name) || scope.chain.iter().any(|&t| self.level(t).has(name))
    }

    /// How `name` with `arity` type arguments binds to the top-level type
    /// `name` of `target` where `scope` is, if it does.
    fn bind_type(&self, scope: &Scope, name: &str, arity: usize, target: &str) -> Option<Binding> {
        if self.hidden(scope, name) {
            return None;
        }
        for depth in (0..=scope.namespace.len()).rev() {
            let namespace = scope.namespace[..depth].join(".");
            let child = if namespace.is_empty() {
                name.to_string()
            } else {
                format!("{namespace}.{name}")
            };
            if self.namespaces.contains(&child) {
                return None;
            }
            if self
                .types
                .contains(&(namespace.clone(), name.to_string(), arity))
            {
                return (namespace == target).then_some(Binding::Walk);
            }
        }
        let candidates = self.by_name.get(&(name.to_string(), arity))?;
        let mut imported = candidates
            .iter()
            .filter(|namespace| self.imports.contains(*namespace));
        match (imported.next(), imported.next()) {
            (Some(only), None) if only == target => Some(Binding::Import(target.to_string())),
            _ => None,
        }
    }

    /// Whether `name` binds to nothing where `scope` is.
    fn unbound(&self, scope: &Scope, name: &str) -> bool {
        if self.hidden(scope, name) {
            return false;
        }
        for depth in (0..=scope.namespace.len()).rev() {
            let namespace = scope.namespace[..depth].join(".");
            let child = if namespace.is_empty() {
                name.to_string()
            } else {
                format!("{namespace}.{name}")
            };
            if self.namespaces.contains(&child)
                || self.any_arity.contains(&(namespace, name.to_string()))
            {
                return false;
            }
        }
        !self.imports.iter().any(|namespace| {
            self.any_arity
                .contains(&(namespace.clone(), name.to_string()))
        })
    }

    /// Whether `first` binds to the global namespace's namespace `first`.
    fn binds_root_namespace(&self, scope: &Scope, first: &str) -> bool {
        if self.hidden(scope, first) || !self.namespaces.contains(first) {
            return false;
        }
        for depth in (1..=scope.namespace.len()).rev() {
            let namespace = scope.namespace[..depth].join(".");
            if self.namespaces.contains(&format!("{namespace}.{first}"))
                || self.any_arity.contains(&(namespace, first.to_string()))
            {
                return false;
            }
        }
        !self.any_arity.contains(&(String::new(), first.to_string()))
    }

    /// The qualified name starting at `at` (after `global::`): its dotted
    /// parts, where they end and, if a `<` follows, the type arguments'
    /// end and count.
    fn qualified<'l>(line: &'l str, at: usize) -> (Vec<(usize, &'l str)>, usize) {
        let mut parts = Vec::new();
        let mut i = at;
        while let Some(word) = ident_at(line, i) {
            parts.push((i, word));
            i += word.len();
            if line[i..].starts_with('.')
                && line[i + 1..].chars().next().is_some_and(is_ident_start)
            {
                i += 1;
            } else {
                break;
            }
        }
        (parts, i)
    }

    /// Where among `parts` the top-level type is: its index, namespace and
    /// arity.
    fn split(&self, parts: &[(usize, &str)], arity: usize) -> Option<(usize, String, usize)> {
        for index in (0..parts.len()).rev() {
            let namespace: Vec<&str> = parts[..index].iter().map(|&(_, p)| p).collect();
            let namespace = namespace.join(".");
            let name = parts[index].1;
            let arity = if index + 1 == parts.len() { arity } else { 0 };
            if self
                .types
                .contains(&(namespace.clone(), name.to_string(), arity))
            {
                // A namespace of the same full name would make it ambiguous.
                let full = if namespace.is_empty() {
                    name.to_string()
                } else {
                    format!("{namespace}.{name}")
                };
                if self.namespaces.contains(&full) {
                    return None;
                }
                return Some((index, namespace, arity));
            }
        }
        None
    }

    /// Rewrites the names in `line` where `scope` is. `attributes` holds
    /// the offsets of attribute names.
    fn rewrite(
        &self,
        line: &str,
        scope: &Scope,
        member: &HashSet<String>,
        attributes: &HashSet<usize>,
    ) -> String {
        const GLOBAL: &str = "global::";
        let bytes = line.as_bytes();
        let mut out = String::with_capacity(line.len());
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'"' || b == b'\'' {
                let end = literal_end(bytes, i);
                out.push_str(&line[i..end]);
                i = end;
                continue;
            }
            if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
                out.push_str(&line[i..]);
                break;
            }
            let preceded_by_word = line[..i].chars().next_back().is_some_and(is_ident_char);
            // `this.Member` is `Member` where nothing nearer has the name.
            if line[i..].starts_with("this.")
                && !preceded_by_word
                // `@this` is a variable named this.
                && !line[..i].ends_with(['.', '@'])
                && let Some(name) = ident_at(line, i + "this.".len())
                && self.this_member(scope, member, name)
            {
                i += "this.".len();
                continue;
            }
            if !line[i..].starts_with(GLOBAL) || preceded_by_word {
                let c = line[i..].chars().next().unwrap_or(' ');
                out.push(c);
                i += c.len_utf8();
                continue;
            }
            let start = i + GLOBAL.len();
            let (parts, end) = Self::qualified(line, start);
            if parts.is_empty() {
                out.push_str(GLOBAL);
                i = start;
                continue;
            }
            let arguments = if line[end..].starts_with('<') {
                type_arguments(line, end)
            } else {
                None
            };
            let arity = arguments.map_or(0, |(_, count)| count);
            // `[Ns.Header]` names `Ns.HeaderAttribute`.
            if attributes.contains(&i) && arguments.is_none() && self.split(&parts, 0).is_none() {
                let short = parts[parts.len() - 1].1;
                let long = format!("{short}Attribute");
                let mut long_parts = parts.clone();
                long_parts.last_mut().unwrap().1 = &long;
                if let Some((index, namespace, 0)) = self.split(&long_parts, 0)
                    && index + 1 == parts.len()
                {
                    out.push_str(&self.attribute_name(scope, &namespace, short, &long));
                    i = end;
                    continue;
                }
            }
            let Some((index, namespace, arity)) = self.split(&parts, arity) else {
                out.push_str(&line[i..end]);
                i = end;
                continue;
            };
            let name = parts[index].1;
            let type_end = parts[index].0 + name.len();
            // `System.Nullable<T>` is `T?`, except where `?` would read
            // as something else.
            if namespace == "System"
                && name == "Nullable"
                && index + 1 == parts.len()
                && let Some((args_end, 1)) = arguments
                && !line[end + 1..args_end - 1].trim().is_empty()
                && !line[args_end..].starts_with(['.', '*', '?'])
                && !line[..i].trim_end().ends_with(" is")
                && !line[..i].trim_end().ends_with(" as")
            {
                let inner = self.rewrite(
                    &line[end + 1..args_end - 1],
                    scope,
                    member,
                    &HashSet::default(),
                );
                out.push_str(&inner);
                out.push('?');
                i = args_end;
                continue;
            }
            // A static member or nested type of an enclosing type.
            if let Some(skip) = self.enclosing_member(scope, &namespace, &parts[index..]) {
                i = parts[index + skip].0;
                continue;
            }
            let attribute = attributes.contains(&i);
            out.push_str(&self.type_name(
                scope,
                &namespace,
                name,
                arity,
                attribute,
                index + 1 == parts.len(),
            ));
            i = type_end;
        }
        out
    }

    /// Whether `this.member` may be written `member` where `scope` is: the
    /// innermost type (whose instance `this` is) has a member of that name,
    /// which simple name lookup finds first, as no local, parameter or
    /// label of the member the line is in (`names`) has it.
    fn this_member(&self, scope: &Scope, names: &HashSet<String>, member: &str) -> bool {
        let Some(&innermost) = scope.chain.first() else {
            return false;
        };
        let level = self.level(innermost);
        // In accessors `field` is the property's own backing field and
        // `value` the new value.
        !matches!(member, "field" | "value")
            && !level.unknown
            && matches!(level.names.get(member), Some(Kind::Static | Kind::Other))
            && !names.contains(member)
    }

    /// How to write the attribute `short` that names the top-level type
    /// `namespace.long` (`long` is `short` and `Attribute`).
    fn attribute_name(&self, scope: &Scope, namespace: &str, short: &str, long: &str) -> String {
        if self.unbound(scope, short)
            && let Some(binding) = self.bind_type(scope, long, 0, namespace)
        {
            if let Binding::Import(namespace) = binding {
                self.used.borrow_mut().insert(namespace);
            }
            return short.to_string();
        }
        let first = namespace.split('.').next().unwrap_or_default();
        if namespace.is_empty() {
            format!("global::{short}")
        } else if self.binds_root_namespace(scope, first) {
            format!("{namespace}.{short}")
        } else {
            format!("global::{namespace}.{short}")
        }
    }

    /// How to write the top-level type `namespace.name` where `scope` is.
    fn type_name(
        &self,
        scope: &Scope,
        namespace: &str,
        name: &str,
        arity: usize,
        attribute: bool,
        last: bool,
    ) -> String {
        let qualified = |prefix: &str| {
            if namespace.is_empty() {
                format!("{prefix}{name}")
            } else {
                format!("{prefix}{namespace}.{name}")
            }
        };
        // An attribute name `A` also finds `AAttribute`.
        let attribute_ok = !attribute || (last && self.unbound(scope, &format!("{name}Attribute")));
        if attribute_ok && let Some(binding) = self.bind_type(scope, name, arity, namespace) {
            if let Binding::Import(namespace) = binding {
                self.used.borrow_mut().insert(namespace);
            }
            if attribute
                && let Some(short) = name.strip_suffix("Attribute")
                && !short.is_empty()
                && self.unbound(scope, short)
            {
                return short.to_string();
            }
            return name.to_string();
        }
        let first = namespace.split('.').next().unwrap_or_default();
        if !namespace.is_empty() && self.binds_root_namespace(scope, first) {
            return qualified("");
        }
        qualified("global::")
    }

    /// For `path` (a top-level type of `namespace`, then nested type and
    /// member names) naming a static member or nested type of a type
    /// enclosing `scope`, how many leading parts may go.
    fn enclosing_member(
        &self,
        scope: &Scope,
        namespace: &str,
        path: &[(usize, &str)],
    ) -> Option<usize> {
        for (depth, &t) in scope.chain.iter().enumerate() {
            // `path` has no `<...>` type arguments on any segment, so it names
            // a non-generic type — never a generic enclosing type like `Foo<T>`.
            if self
                .universe
                .module(t.module)
                .relations
                .generic_params
                .get(&Token::new(TableId::TypeDef, t.rid))
                .is_some_and(|params| !params.is_empty())
            {
                continue;
            }
            let (t_namespace, t_names) = self.path(t);
            if t_namespace != namespace
                || path.len() <= t_names.len()
                || path[..t_names.len()]
                    .iter()
                    .map(|&(_, p)| p)
                    .ne(t_names.iter().map(String::as_str))
            {
                continue;
            }
            let member = path[t_names.len()].1;
            if scope.bare.contains(member)
                || scope.chain[..depth]
                    .iter()
                    .any(|&inner| self.level(inner).has(member))
            {
                return None;
            }
            let level = self.level(t);
            return match (level.unknown, level.names.get(member)) {
                (false, Some(Kind::Static | Kind::Nested)) => Some(t_names.len()),
                _ => None,
            };
        }
        None
    }
}

/// `lines` with short type names where they bind the same, and the `using`
/// directives they need after the `#pragma` line. `scopes` holds each
/// line's type row of `module`, 0 outside types and namespaces, or
/// `NAMESPACE_SCOPE` and an index into `namespaces` (raw names) in a
/// namespace's block.
pub fn shorten(
    universe: &Universe,
    module: ModuleId,
    lines: Vec<String>,
    scopes: &[u32],
    namespaces: &[String],
) -> Vec<String> {
    shorten_with(&mut Names::new(universe), module, lines, scopes, namespaces)
}

/// The type names of a universe, read once for any number of
/// [`shorten_with`] calls (one per file of a module, say).
pub struct Names<'u, 'a>(Shortener<'u, 'a>);

impl<'u, 'a> Names<'u, 'a> {
    pub fn new(universe: &'u Universe<'a>) -> Self {
        Self(Shortener::new(universe))
    }
}

/// [`shorten`], with the universe's names read already.
pub fn shorten_with(
    names: &mut Names,
    module: ModuleId,
    lines: Vec<String>,
    scopes: &[u32],
    namespaces: &[String],
) -> Vec<String> {
    let shortener = &mut names.0;
    let universe = shortener.universe;
    // What one file imports and uses is its own.
    shortener.imports = BTreeSet::new();
    shortener.used = RefCell::new(BTreeSet::new());
    // Namespaces the output names types of may be imported.
    let mut imports = BTreeSet::new();
    for line in &lines {
        let mut from = 0;
        while let Some(found) = line[from..].find("global::") {
            let start = from + found + "global::".len();
            let (parts, end) = Shortener::qualified(line, start);
            let arity = if line[end..].starts_with('<') {
                type_arguments(line, end).map_or(0, |(_, count)| count)
            } else {
                0
            };
            let mut split = shortener.split(&parts, arity);
            if split.is_none()
                && let Some(&(at, last)) = parts.last()
            {
                // An attribute's name without its `Attribute`.
                let long = format!("{last}Attribute");
                let mut long_parts = parts.clone();
                *long_parts.last_mut().unwrap() = (at, &long);
                split = shortener.split(&long_parts, arity);
            }
            if let Some((_, namespace, _)) = split
                && !namespace.is_empty()
            {
                imports.insert(namespace);
            }
            from = end.max(start);
        }
    }
    shortener.imports = imports;
    // Extension method calls the body writer marked: `x.M()` where the
    // owner's namespace may be imported (see `crate::extensions`).
    let lines: Vec<String> = lines
        .into_iter()
        .map(|line| {
            if !line.contains(crate::extensions::CALL) {
                return line;
            }
            crate::extensions::rewrite(&line, |namespace| {
                if namespace.is_empty() {
                    return true;
                }
                if !shortener.imports.contains(namespace) {
                    return false;
                }
                shortener.used.borrow_mut().insert(namespace.to_string());
                true
            })
        })
        .collect();

    let mut by_scope: HashMap<u32, Vec<usize>> = HashMap::default();
    for (index, &scope) in scopes.iter().enumerate() {
        by_scope.entry(scope).or_default().push(index);
    }
    let mut contexts: HashMap<u32, Scope> = HashMap::default();
    let mut member_names: Vec<Option<Rc<HashSet<String>>>> = vec![None; lines.len()];
    for (&rid, indices) in &by_scope {
        let (namespace, chain, own) = if rid == 0 {
            (Vec::new(), Vec::new(), String::new())
        } else if rid & NAMESPACE_SCOPE != 0 {
            let raw = namespaces
                .get((rid & !NAMESPACE_SCOPE) as usize)
                .map_or("", String::as_str);
            (written_namespace(raw), Vec::new(), String::new())
        } else {
            let id = TypeDefId { module, rid };
            let (namespace, names) = shortener.path(id);
            let mut chain = vec![id];
            let relations = &universe.module(module).relations;
            let mut current = rid;
            while let Some(&outer) = relations.enclosing_type.get(&current) {
                chain.push(TypeDefId { module, rid: outer });
                current = outer;
            }
            (
                written_namespace(&namespace),
                chain,
                names.last().cloned().unwrap_or_default(),
            )
        };
        let members = match chain.first() {
            Some(&id) => {
                let mut level = Level::default();
                shortener.members(id, &mut level);
                level.names.into_keys().collect()
            }
            None => HashSet::default(),
        };
        let bare = bare_names(indices.iter().map(|&i| lines[i].as_str()), &own, &members);
        // Each member's lines: a member starts at a least indented line
        // (its attributes or declaration) after the end of the last one.
        let indent = |line: &str| line.len() - line.trim_start().len();
        let member_indent = indices
            .iter()
            .filter(|&&i| !lines[i].trim().is_empty())
            .map(|&i| indent(&lines[i]))
            .min()
            .unwrap_or(0);
        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut open = false;
        for &i in indices {
            let text = lines[i].trim();
            if text.is_empty() {
                continue;
            }
            if indent(&lines[i]) == member_indent {
                if groups.is_empty() || (!open && text != "{" && text != "}") {
                    groups.push(Vec::new());
                }
                open = !(text == "}" || text.ends_with(';'));
            }
            if let Some(group) = groups.last_mut() {
                group.push(i);
            }
        }
        for group in groups {
            let names = Rc::new(bare_names(
                group.iter().map(|&i| lines[i].as_str()),
                &own,
                &members,
            ));
            for i in group {
                member_names[i] = Some(names.clone());
            }
        }
        contexts.insert(
            rid,
            Scope {
                namespace,
                chain,
                bare,
            },
        );
    }

    let empty = Scope {
        namespace: Vec::new(),
        chain: Vec::new(),
        bare: HashSet::default(),
    };
    let mut out: Vec<String> = lines
        .iter()
        .zip(scopes)
        .enumerate()
        .map(|(index, (line, scope))| {
            let trimmed = line.trim_start();
            if !(line.contains("global::") || line.contains("this."))
                || trimmed == STUB
                || trimmed.starts_with('#')
            {
                return line.clone();
            }
            let scope = contexts.get(scope).unwrap_or(&empty);
            // A line outside members checks the whole type's names.
            let names = member_names[index].as_deref().unwrap_or(&scope.bare);
            shortener.rewrite(line, scope, names, &attribute_names(line))
        })
        .map(|line| {
            // A constructor calls the parameterless base constructor
            // without saying so.
            match line.strip_suffix(" : base()") {
                Some(declaration) if declaration.ends_with(')') => declaration.to_string(),
                _ => line,
            }
        })
        .map(|line| without_discard(&line).unwrap_or(line))
        .collect();
    safe_types(universe, module, &mut out, scopes, &by_scope);
    // `D d = new D(M);` and `e += new D(M);` as `D d = M;` and `e += M;`;
    // other delegate creations keep the creation.
    for line in &mut out {
        if line.contains(GROUP_SLOT) {
            *line = group_slots(line);
        }
        if line.contains(METHOD_GROUP) {
            *line = method_group(line).unwrap_or_else(|| strip_method_groups(line));
        }
    }
    // Interpolated strings, from the parts' final text.
    for line in &mut out {
        if line.contains(crate::interpolation::PART) {
            *line = crate::interpolation::rewrite(line);
        }
    }
    // A call whose parts spread over lines keeps the calls (and parentheses).
    for line in &mut out {
        if line.contains(crate::interpolation::PART) {
            *line = line.replace(crate::interpolation::PART, "");
        }
    }

    let used = shortener.used.take();
    if !used.is_empty() {
        let mut directives: Vec<&String> = used.iter().collect();
        directives.sort_by_key(|namespace| {
            let system = *namespace == "System" || namespace.starts_with("System.");
            (!system, namespace.to_string())
        });
        let at = out
            .iter()
            .position(|line| line == "#pragma warning disable")
            .map_or(0, |at| at + 1);
        let mut block = vec![String::new()];
        block.extend(
            directives
                .into_iter()
                .map(|namespace| format!("using {namespace};")),
        );
        out.splice(at..at, block);
    }
    out
}

/// Wraps the method group of a delegate creation the body writer makes.
pub const METHOD_GROUP: &str = "__mg__";
/// Wraps a value whose target is of its own delegate type (see
/// `method_group`).
pub const GROUP_SLOT: &str = "__mgslot__";

/// The offset of the parenthesis closing the one at `open`.
fn closing_paren(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'(' => depth += 1,
            b')' => {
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

/// `text` with every [`GROUP_SLOT`] holding a delegate creation over a
/// marked group (`new D(__mg__(g))`) written as the group, and other slots
/// as what they hold.
fn group_slots(text: &str) -> String {
    let marker = format!("{GROUP_SLOT}(");
    let mut text = text.to_string();
    // The last (innermost) first.
    while let Some(at) = text.rfind(&marker) {
        let open = at + GROUP_SLOT.len();
        let Some(close) = closing_paren(&text, open) else {
            return text.replace(GROUP_SLOT, "");
        };
        let inner = &text[open + 1..close];
        let group = inner
            .strip_prefix("new ")
            .and_then(|rest| {
                let paren = rest.find('(')?;
                let args = &rest[paren..];
                (closing_paren(args, 0) == Some(args.len() - 1)).then(|| &args[1..args.len() - 1])
            })
            .and_then(|args| {
                let g = args.strip_prefix(METHOD_GROUP)?;
                (g.starts_with('(') && closing_paren(g, 0) == Some(g.len() - 1))
                    .then(|| &g[1..g.len() - 1])
            })
            .filter(|g| !g.contains(METHOD_GROUP));
        let written = group.unwrap_or(inner).to_string();
        text = format!("{}{written}{}", &text[..at], &text[close + 1..]);
    }
    text
}

/// `text` with every [`METHOD_GROUP`] and [`GROUP_SLOT`] wrapper dropped.
pub fn strip_method_groups(text: &str) -> String {
    let mut text = text.to_string();
    for wrapper in [GROUP_SLOT, METHOD_GROUP] {
        text = strip_wrapper(&text, wrapper);
    }
    text
}

/// `text` with every `wrapper(x)` written `x`.
fn strip_wrapper(text: &str, wrapper: &str) -> String {
    let marker = format!("{wrapper}(");
    let mut text = text.to_string();
    while let Some(at) = text.find(&marker) {
        let open = at + wrapper.len();
        let Some(close) = closing_paren(&text, open) else {
            return text.replace(wrapper, "");
        };
        text = format!(
            "{}{}{}",
            &text[..at],
            &text[open + 1..close],
            &text[close + 1..]
        );
    }
    text
}

/// A delegate creation over a method group (`new D(this.M)`, `new D(x.M)`,
/// `new D(T.M)`, the group marked with [`METHOD_GROUP`]) written as the
/// group where its target gives the delegate type: a local declared with
/// that type (`D d = new D(M);`), or an event or delegate added to or
/// removed from (`e += new D(M);`, which exists only for that type). C#
/// converts the group to the same delegate with the same method, as the
/// creation does.
fn method_group(line: &str) -> Option<String> {
    let indent = &line[..line.len() - line.trim_start().len()];
    let text = line.trim_start().strip_suffix(';')?;
    let (left, operator, right) = if let Some(at) = text.find(" += new ") {
        (&text[..at], "+=", &text[at + 4..])
    } else if let Some(at) = text.find(" -= new ") {
        (&text[..at], "-=", &text[at + 4..])
    } else {
        let at = text.find(" = new ")?;
        (&text[..at], "=", &text[at + 3..])
    };
    let rest = right.strip_prefix("new ")?;
    let open = rest.find('(')?;
    let delegate = &rest[..open];
    let inner = rest[open + 1..].strip_suffix(')')?;
    let group_open = METHOD_GROUP.len();
    if !inner.starts_with(METHOD_GROUP)
        || inner.as_bytes().get(group_open) != Some(&b'(')
        || closing_paren(inner, group_open) != Some(inner.len() - 1)
    {
        return None;
    }
    let group = &inner[group_open + 1..inner.len() - 1];
    if group.contains(METHOD_GROUP) || left.contains(METHOD_GROUP) {
        return None;
    }
    if operator == "=" {
        // `D name`: a declaration of a local of the creation's type.
        let (ty, name) = left.rsplit_once(' ')?;
        if ty != delegate
            || name.is_empty()
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
        {
            return None;
        }
    }
    Some(format!("{indent}{left} {operator} {group};"))
}

/// `_ = f(x);` as `f(x);`: a method or delegate invocation is a statement
/// of its own, its result dropped either way. A cast (`_ = (T)x;`, a
/// check), an object creation, a property read, `?.` or an operator stays.
fn without_discard(line: &str) -> Option<String> {
    let indent = &line[..line.len() - line.trim_start().len()];
    let call = line.trim().strip_prefix("_ = ")?.strip_suffix(';')?;
    if !call.ends_with(')')
        || call.starts_with('(')
        || call.starts_with("new ")
        || call.contains("?.")
        || ["checked(", "unchecked(", "default(", "typeof(", "sizeof("]
            .iter()
            .any(|word| call.starts_with(word))
        || !call.starts_with(is_ident_start)
    {
        return None;
    }
    // Nothing outside brackets but names, dots and type arguments, and the
    // last parentheses are the arguments of what comes before them.
    let bytes = call.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    let mut last_open = None;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'(' | b'[' | b'{' | b'<' => {
                if depth == 0 && bytes[i] == b'(' {
                    last_open = Some(i);
                }
                depth += 1;
            }
            b')' | b']' | b'}' | b'>' => depth = depth.checked_sub(1)?,
            b' ' if depth == 0 => return None,
            _ => {}
        }
        i += 1;
    }
    let open = last_open?;
    let callee_end = call[..open].chars().next_back()?;
    if depth != 0 || !(is_ident_char(callee_end) || callee_end == '>') {
        return None;
    }
    // The invocation is the whole expression: its `(` closes at the end.
    let mut depth = 0usize;
    let mut at = open;
    while at < bytes.len() {
        match bytes[at] {
            b'"' | b'\'' => {
                at = literal_end(bytes, at);
                continue;
            }
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 && at + 1 != call.len() {
                    return None;
                }
            }
            _ => {}
        }
        at += 1;
    }
    Some(format!("{indent}{call};"))
}

/// Whether `line` needs an unsafe context: pointer syntax outside literals
/// and comments (a `*` or `&` that is not a binary operator, which stand
/// between spaces here, `->`, `fixed`, `stackalloc`, `sizeof`), or a ref
/// local, ref return or `scoped` variable, whose escape errors an unsafe
/// context turns into warnings (`ref` other than an argument's).
fn uses_pointers(line: &str) -> bool {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = literal_end(bytes, i);
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => return false,
            b'*' => {
                let spaced =
                    i > 0 && bytes[i - 1] == b' ' && matches!(bytes.get(i + 1), Some(b' ' | b'='));
                if !spaced {
                    return true;
                }
            }
            b'&' => {
                let next = bytes.get(i + 1).copied();
                if next == Some(b'&') {
                    i += 2;
                    continue;
                }
                let spaced = i > 0 && bytes[i - 1] == b' ' && matches!(next, Some(b' ' | b'='));
                if !spaced {
                    return true;
                }
            }
            b'-' if bytes.get(i + 1) == Some(&b'>') => return true,
            _ => {}
        }
        i += 1;
    }
    words(line).iter().any(|&(at, word)| match word {
        "fixed" | "stackalloc" | "sizeof" | "scoped" => true,
        "ref" => {
            let before = line[..at].trim_end();
            !(before.ends_with('(') || before.ends_with(','))
        }
        _ => false,
    })
}

fn sig_uses_pointers(ty: &TypeSig) -> bool {
    match ty {
        TypeSig::Ptr(_) | TypeSig::FnPtr(_) => true,
        TypeSig::GenericInst(base, args) => {
            sig_uses_pointers(base) || args.iter().any(sig_uses_pointers)
        }
        TypeSig::ByRef(inner)
        | TypeSig::SzArray(inner)
        | TypeSig::Array(inner, _)
        | TypeSig::Pinned(inner) => sig_uses_pointers(inner),
        TypeSig::Modified { ty, .. } => sig_uses_pointers(ty),
        _ => false,
    }
}

fn token_sig_uses_pointers(universe: &Universe, module: ModuleId, token: Token) -> bool {
    let metadata = universe.module(module).metadata();
    let tables = &metadata.tables;
    match token.table_id() {
        Some(TableId::Field) => FieldRow::read(tables, token.rid())
            .ok()
            .and_then(|r| metadata.blobs.get(r.signature.0).ok())
            .and_then(|b| sig::field(b).ok())
            .is_some_and(|t| sig_uses_pointers(&t)),
        Some(TableId::MethodDef) => MethodDefRow::read(tables, token.rid())
            .ok()
            .and_then(|r| metadata.blobs.get(r.signature.0).ok())
            .and_then(|b| sig::method(b).ok())
            .is_some_and(|m| sig_uses_pointers(&m.ret) || m.params.iter().any(sig_uses_pointers)),
        Some(TableId::MemberRef) => MemberRefRow::read(tables, token.rid())
            .ok()
            .and_then(|r| metadata.blobs.get(r.signature.0).ok())
            .is_some_and(|b| {
                if b.first().copied() == Some(sig::header::FIELD) {
                    sig::field(b).ok().is_some_and(|t| sig_uses_pointers(&t))
                } else {
                    sig::method(b).ok().is_some_and(|m| {
                        sig_uses_pointers(&m.ret) || m.params.iter().any(sig_uses_pointers)
                    })
                }
            }),
        Some(TableId::MethodSpec) => {
            MethodSpecRow::read(tables, token.rid())
                .ok()
                .is_some_and(|r| {
                    metadata
                        .blobs
                        .get(r.instantiation.0)
                        .ok()
                        .and_then(|b| sig::method_spec(b).ok())
                        .is_some_and(|args| args.iter().any(sig_uses_pointers))
                        || token_sig_uses_pointers(universe, module, r.method)
                })
        }
        Some(TableId::TypeSpec) => TypeSpecRow::read(tables, token.rid())
            .ok()
            .and_then(|r| metadata.blobs.get(r.signature.0).ok())
            .and_then(|b| sig::type_spec(b).ok())
            .is_some_and(|t| sig_uses_pointers(&t)),
        _ => false,
    }
}

/// Whether any method body of `type_rid` accesses a pointer-typed field,
/// method, or type in IL (such as `a.ptr = b.ptr` where C# text contains no
/// `*` token).
fn type_il_uses_pointers(universe: &Universe, module: ModuleId, type_rid: u32) -> bool {
    let loaded = universe.module(module);
    let metadata = loaded.metadata();
    let tables = &metadata.tables;
    let Ok(methods) = metadata.type_methods(type_rid) else {
        return false;
    };
    for method_rid in methods {
        let Ok(row) = MethodDefRow::read(tables, method_rid) else {
            continue;
        };
        if row.rva == 0 {
            continue;
        }
        let Ok(body) = loaded.assembly.method_body(row.rva) else {
            continue;
        };
        let Ok(ops) = decode(body.code) else {
            continue;
        };
        for inst in ops {
            if let Operand::Token(token) = inst.operand
                && token_sig_uses_pointers(universe, module, token)
            {
                return true;
            }
        }
    }
    false
}

/// Leaves out `unsafe` from the declaration of each type none of whose
/// code (its nested types' included) uses pointers, and from its members'
/// declarations.
fn safe_types(
    universe: &Universe,
    module: ModuleId,
    out: &mut [String],
    scopes: &[u32],
    by_scope: &HashMap<u32, Vec<usize>>,
) {
    let relations = &universe.module(module).relations;
    let mut unsafe_code: HashSet<u32> = HashSet::default();
    // Native pseudocode stands in block comments, with pointers of its own.
    let mut inside = false;
    let comment: Vec<bool> = out
        .iter()
        .map(|line| {
            let line = line.trim();
            inside |= line.starts_with("/*");
            let is_comment = inside;
            inside &= !line.ends_with("*/");
            is_comment
        })
        .collect();
    for (&rid, indices) in by_scope {
        if rid == 0 || rid & NAMESPACE_SCOPE != 0 {
            continue;
        }
        if indices
            .iter()
            .any(|&i| !comment[i] && uses_pointers(&out[i]))
            || type_il_uses_pointers(universe, module, rid)
        {
            // Its enclosing types contain its code too.
            let mut current = rid;
            unsafe_code.insert(current);
            while let Some(&outer) = relations.enclosing_type.get(&current) {
                unsafe_code.insert(outer);
                current = outer;
            }
        }
    }
    let drop_unsafe = |line: &mut String| {
        let text = std::mem::take(line);
        *line = match text.find("unsafe ") {
            Some(at)
                if words(&text)
                    .iter()
                    .any(|&(w_at, w)| w_at == at && w == "unsafe") =>
            {
                format!("{}{}", &text[..at], &text[at + "unsafe ".len()..])
            }
            _ => text,
        };
    };
    for (&rid, indices) in by_scope {
        if rid == 0 || rid & NAMESPACE_SCOPE != 0 || unsafe_code.contains(&rid) {
            continue;
        }
        let Some(&first) = indices.first() else {
            continue;
        };
        // Its declaration: before its `{` and any constraint lines.
        let mut at = first;
        let mut header = None;
        while at > 0 {
            at -= 1;
            let text = out[at].trim();
            if text == "{" || text.starts_with("where ") {
                continue;
            }
            if scopes[at] != rid
                && words(text).iter().any(|&(_, w)| {
                    matches!(w, "class" | "struct" | "interface" | "enum" | "record")
                })
            {
                header = Some(at);
            }
            break;
        }
        let Some(header) = header else {
            continue;
        };
        drop_unsafe(&mut out[header]);
        // Member declarations: the type's least indented lines.
        let indent = |line: &str| line.len() - line.trim_start().len();
        let member_indent = indices
            .iter()
            .filter(|&&i| !out[i].trim().is_empty())
            .map(|&i| indent(&out[i]))
            .min()
            .unwrap_or(0);
        for &i in indices {
            if indent(&out[i]) == member_indent {
                drop_unsafe(&mut out[i]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bare_names_leave_out_qualified_and_declared_names() {
        let lines = [
            "public class Foo : global::Ns.Base",
            "    public Foo(int count) : base()",
            "    global::Ns.Bar local = this.field.Baz(\"Quoted\");",
            "public int Count(int field)",
        ];
        let members = ["field".to_string(), "Count".to_string()]
            .into_iter()
            .collect();
        let bare = bare_names(lines.into_iter(), "Foo", &members);
        assert!(bare.contains("count"));
        assert!(bare.contains("local"));
        assert!(!bare.contains("Foo"));
        assert!(!bare.contains("Ns"));
        assert!(!bare.contains("Bar"));
        assert!(!bare.contains("Baz"));
        assert!(!bare.contains("Quoted"));
        // A member's own name where it is declared is not a local; a
        // parameter of that name is.
        assert!(!bare.contains("Count"));
        assert!(bare.contains("field"));
    }

    #[test]
    fn attribute_name_offsets() {
        let line = "[global::A.B, field: global::C.D(\"x, y\", typeof(global::E.F))]";
        let names = attribute_names(line);
        assert!(names.contains(&1));
        assert!(names.contains(&line.find("global::C").unwrap()));
        assert!(!names.contains(&line.find("global::E").unwrap()));
        let parameter = "void M([global::A.B] int x, int[] y)";
        assert!(attribute_names(parameter).contains(&parameter.find("global::").unwrap()));
        assert!(attribute_names("x = a[global::A.B.C];").is_empty());
    }

    #[test]
    fn this_prefix_of_an_escaped_name_stays() {
        let universe = Universe::new(&[]);
        let shortener = Shortener::new(&universe);
        let scope = Scope {
            namespace: Vec::new(),
            chain: Vec::new(),
            bare: HashSet::default(),
        };
        let line = "@this.Stop(); x.this.y;";
        assert_eq!(
            shortener.rewrite(line, &scope, &HashSet::default(), &HashSet::default()),
            line
        );
    }

    #[test]
    fn method_groups() {
        assert_eq!(
            method_group("        Action action = new Action(__mg__(this.OnClick));").as_deref(),
            Some("        Action action = this.OnClick;")
        );
        assert_eq!(
            method_group("    button.onClick += new UnityAction(__mg__(((Base)(x)).Run));")
                .as_deref(),
            Some("    button.onClick += ((Base)(x)).Run;")
        );
        assert_eq!(
            method_group("    Func<int, bool> f = new Func<int, bool>(__mg__(Check));").as_deref(),
            Some("    Func<int, bool> f = Check;")
        );
        assert_eq!(method_group("    Other a = new Action(__mg__(M));"), None);
        assert_eq!(method_group("    this.a = new Action(__mg__(M));"), None);
        assert_eq!(method_group("    Texture2D t = new Texture2D(1, 1);"), None);
        assert_eq!(
            strip_method_groups("    F(new Action(__mg__(M)), new Action(__mg__(N)));"),
            "    F(new Action(M), new Action(N));"
        );
        assert_eq!(
            group_slots("    e.AddListener(__mgslot__(new UnityAction(__mg__(OnClick))));"),
            "    e.AddListener(OnClick);"
        );
        assert_eq!(group_slots("    f = __mgslot__(l2);"), "    f = l2;");
        assert_eq!(
            group_slots("    return __mgslot__(new Func<int, bool>(__mg__(this.Check)));"),
            "    return this.Check;"
        );
    }

    #[test]
    fn discards() {
        assert_eq!(
            without_discard("    _ = builder.Append(',');").as_deref(),
            Some("    builder.Append(',');")
        );
        assert_eq!(
            without_discard("_ = M<int, string>(a, (b));").as_deref(),
            Some("M<int, string>(a, (b));")
        );
        assert_eq!(without_discard("_ = (T)x;"), None);
        assert_eq!(without_discard("_ = x.Count;"), None);
        assert_eq!(without_discard("_ = new T();"), None);
        assert_eq!(without_discard("_ = a?.M();"), None);
        assert_eq!(without_discard("_ = a.M() + b.N();"), None);
        assert_eq!(without_discard("_ = M()[0];"), None);
        assert_eq!(
            without_discard("_ = M(\") x (\");").as_deref(),
            Some("M(\") x (\");")
        );
    }

    #[test]
    fn pointer_syntax() {
        assert!(uses_pointers("int* p = &x;"));
        assert!(uses_pointers("*(int*)(ptr) = 1;"));
        assert!(uses_pointers("p->x = 1;"));
        assert!(uses_pointers("fixed (byte* b = a)"));
        assert!(uses_pointers("ref object o = ref x;"));
        assert!(uses_pointers("o2 = ref o3;"));
        assert!(uses_pointers("public ref int Get()"));
        assert!(uses_pointers("scoped Span<int> s = default;"));
        assert!(!uses_pointers("M(ref x, ref y);"));
        assert!(!uses_pointers("a = b * c & d;"));
        assert!(!uses_pointers("a *= 2; b &= c && d;"));
        assert!(!uses_pointers("s = \"*&->\"; // x*y"));
    }

    #[test]
    fn type_argument_counts() {
        assert_eq!(type_arguments("<int, (a, b)>", 0), Some((13, 2)));
        assert_eq!(type_arguments("<,>", 0), Some((3, 2)));
        assert_eq!(type_arguments("<A<B, C>>.D", 0), Some((9, 1)));
    }
}
