//! Lists what C# overload resolution and conversions can see of the
//! assemblies Unity code compiles against, that IL2CPP strips from a
//! game's metadata: one line per public type, `Namespace\tName\tflags\t
//! methods`, a nested type's name after its outer type's and a `/`.
//!
//!   frameworkmembers ASSEMBLY_OR_FOLDER... > LIST
//!
//! The flags: `=` the type declares `operator ==` or `!=`, `i` an
//! implicit conversion, then after a `:` what its implicit conversions
//! from itself convert to (a primitive's IL name, `*` for any other type).
//! The methods (the public and protected ones, accessors and constructors
//! left out) are one `name/min/max` per overload: how many arguments it
//! takes, `max` `*` with a `params` array. They are listed for the classes
//! a game's class can derive from (not sealed): the names a call on such
//! a class may find there besides its own; and the constructors of every
//! type, as `.ctor`. Types with nothing to list are
//! left out.
//!
//! `src/framework_members.txt` is this list for netstandard 2.1 and the
//! UnityEngine modules of Unity 6000.0, as `src/framework_types.txt` is
//! for type names (`examples/typenames.rs`).

use fathom_cil::sig::{self, TypeSig};
use fathom_cil::tables::{MethodDefRow, ParamRow, TypeDefRow};
use fathom_cil::universe::TypeDefId;
use fathom_cil::{LoadedFile, TableId, Universe};
use fathom_cil::{TableId as Table, Token};
use std::collections::{BTreeMap, BTreeSet};

fn main() {
    let mut files = Vec::new();
    for arg in std::env::args().skip(1) {
        let path = std::path::PathBuf::from(&arg);
        let paths: Vec<_> = if path.is_dir() {
            let mut entries: Vec<_> = std::fs::read_dir(&path)
                .expect("read folder")
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("dll")))
                .collect();
            entries.sort();
            entries
        } else {
            vec![path]
        };
        for path in paths {
            if let Ok(file) = LoadedFile::read(&path) {
                files.push(file);
            }
        }
    }
    let universe = Universe::new(&files);
    // Public, nested public, protected, protected internal.
    let visible = |flags: u32| matches!(flags & 7, 1 | 2 | 4 | 7);
    type Line = (BTreeSet<char>, Vec<String>, BTreeSet<String>);
    let mut lines: BTreeMap<(String, String), Line> = BTreeMap::new();
    for (module_id, module) in universe.modules() {
        let metadata = module.metadata();
        let tables = &metadata.tables;
        let text = |index: fathom_cil::tables::StringIndex| {
            metadata.strings.get(index.0).unwrap_or_default()
        };
        'types: for rid in 2..=tables.row_count(TableId::TypeDef) {
            let Ok(row) = TypeDefRow::read(tables, rid) else {
                continue;
            };
            if !visible(row.flags) {
                continue;
            }
            let mut names = vec![text(row.name)];
            let mut namespace = text(row.namespace);
            let mut inner = rid;
            while let Some(&outer) = module.relations.enclosing_type.get(&inner) {
                let Ok(outer_row) = TypeDefRow::read(tables, outer) else {
                    continue 'types;
                };
                if !visible(outer_row.flags) {
                    continue 'types;
                }
                names.push(text(outer_row.name));
                namespace = text(outer_row.namespace);
                inner = outer;
            }
            names.reverse();
            let id = TypeDefId {
                module: module_id,
                rid,
            };
            let interface = row.flags & 0x20 != 0;
            let sealed = row.flags & 0x100 != 0;
            let class = !interface && !universe.is_value_type(id).unwrap_or(true);
            let mut flags = BTreeSet::new();
            let mut targets = BTreeSet::new();
            let mut methods = Vec::new();
            for m in metadata.type_methods(rid).unwrap_or_default() {
                let Ok(method) = MethodDefRow::read(tables, m) else {
                    continue;
                };
                // Family, family or assembly, public.
                if !matches!(method.flags & 7, 4 | 5 | 6) {
                    continue;
                }
                let name = text(method.name);
                match name.as_str() {
                    "op_Equality" | "op_Inequality" => {
                        flags.insert('=');
                    }
                    "op_Implicit" => {
                        flags.insert('i');
                        let Some(signature) = metadata
                            .blobs
                            .get(method.signature.0)
                            .ok()
                            .and_then(|blob| sig::method(blob).ok())
                        else {
                            targets.insert("*".to_string());
                            continue;
                        };
                        let from_itself = signature.params.first().is_some_and(|p| {
                            let p = match p {
                                TypeSig::GenericInst(generic, _) => generic.as_ref(),
                                other => other,
                            };
                            match p {
                                TypeSig::Type(_, token) => {
                                    universe.resolve_type_token(module_id, *token).ok() == Some(id)
                                }
                                // `string` is System.String.
                                TypeSig::Primitive(sig::Primitive::String) => {
                                    namespace == "System" && names == ["String"]
                                }
                                _ => false,
                            }
                        });
                        if from_itself {
                            targets.insert(match &signature.ret {
                                TypeSig::Primitive(p) => p.name().to_string(),
                                _ => "*".to_string(),
                            });
                        }
                    }
                    _ => {}
                }
                let accessor = ["get_", "set_", "add_", "remove_", "."]
                    .iter()
                    .any(|prefix| name.starts_with(prefix));
                if (class && !sealed && !accessor) || (name == ".ctor" && !interface) {
                    let count = metadata
                        .blobs
                        .get(method.signature.0)
                        .ok()
                        .and_then(|blob| sig::method(blob).ok())
                        .map_or(0, |s| s.params.len());
                    // Optional parameters end the list; a `params` array
                    // is the last.
                    let params: Vec<(u16, u16, u32)> = metadata
                        .method_params(m)
                        .unwrap_or_default()
                        .into_iter()
                        .filter_map(|rid| {
                            let p = ParamRow::read(tables, rid).ok()?;
                            Some((p.sequence, p.flags, rid))
                        })
                        .collect();
                    let param = |index: usize| {
                        params
                            .iter()
                            .find(|(sequence, _, _)| usize::from(*sequence) == index + 1)
                    };
                    let array = count > 0
                        && param(count - 1).is_some_and(|&(_, _, rid)| {
                            fathom_csharp::extensions::has_attribute(
                                &universe,
                                module_id,
                                Token::new(Table::Param, rid),
                                "ParamArrayAttribute",
                            )
                        });
                    let fixed = if array { count - 1 } else { count };
                    let min = (0..fixed)
                        .rev()
                        .find(|&i| {
                            param(i).is_none_or(|&(_, flags, _)| flags & (0x1000 | 0x10) == 0)
                        })
                        .map_or(0, |i| i + 1);
                    let max = if array {
                        "*".to_string()
                    } else {
                        count.to_string()
                    };
                    methods.push(format!("{name}/{min}/{max}"));
                }
            }
            if flags.is_empty() && methods.is_empty() {
                continue;
            }
            let entry = lines.entry((namespace, names.join("/"))).or_default();
            entry.0.extend(flags);
            entry.1.extend(methods);
            entry.2.extend(targets);
        }
    }
    for ((namespace, name), (flags, methods, targets)) in lines {
        let mut methods = methods;
        methods.sort();
        let mut flags = flags.into_iter().collect::<String>();
        if !targets.is_empty() {
            flags.push(':');
            flags.push_str(&targets.into_iter().collect::<Vec<_>>().join(","));
        }
        println!(
            "{namespace}\t{name}\t{flags}\t{}",
            methods.into_iter().collect::<Vec<_>>().join(" ")
        );
    }
}
