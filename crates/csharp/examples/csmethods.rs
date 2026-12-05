//! Decompiles every method with an IL body in one assembly via `BodyWriter::translate`
//! (without collapsing async/iterator state machines, closures, or auto-properties)
//! and writes one JSON object per method to OUT.jsonl.
//!
//!   csmethods ASSEMBLY OUT.jsonl [REFERENCE_FOLDER...]
//!
//! Every .dll in the reference folders (except any sharing the input's file name)
//! joins the universe so references resolve.

use fathom_cil::sig::{self, TypeKind, TypeSig};
use fathom_cil::tables::*;
use fathom_cil::universe::{MethodDefId, ModuleId, TypeDefId};
use fathom_cil::{Importer, LoadedFile, TableId, Token, Universe};
use fathom_csharp::body::{BodyWriter, MethodContext};
use fathom_csharp::decl::param_modes;
use fathom_csharp::names::{Generics, TypeNamer, ident};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;

fn unmodified(sig: &TypeSig) -> &TypeSig {
    match sig {
        TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => unmodified(ty),
        other => other,
    }
}

fn get_string(universe: &Universe, module: ModuleId, index: StringIndex) -> String {
    universe
        .module(module)
        .metadata()
        .strings
        .get(index.0)
        .unwrap_or_default()
}

fn generic_names(universe: &Universe, module: ModuleId, owner: Token) -> Vec<String> {
    let m = universe.module(module);
    let tables = &m.metadata().tables;
    let mut names = Vec::new();
    for (index, &rid) in m
        .relations
        .generic_params
        .get(&owner)
        .map_or(&[][..], Vec::as_slice)
        .iter()
        .enumerate()
    {
        let raw = GenericParamRow::read(tables, rid)
            .map(|r| get_string(universe, module, r.name))
            .unwrap_or_default();
        let mut name = ident(&raw);
        if raw.is_empty() || names.contains(&name) {
            name = format!("T{index}");
        }
        names.push(name);
    }
    names
}

fn type_sig(universe: &Universe, module: ModuleId, rid: u32) -> TypeSig {
    let token = Token::new(TableId::TypeDef, rid);
    let value = universe
        .is_value_type(TypeDefId { module, rid })
        .unwrap_or(false);
    let base = TypeSig::Type(
        if value {
            TypeKind::ValueType
        } else {
            TypeKind::Class
        },
        token,
    );
    let count = universe
        .module(module)
        .relations
        .generic_params
        .get(&token)
        .map_or(0, Vec::len);
    if count > 0 {
        TypeSig::GenericInst(
            Box::new(base),
            (0..count as u32).map(TypeSig::Var).collect(),
        )
    } else {
        base
    }
}

fn full_type_name(universe: &Universe, module: ModuleId, rid: u32) -> String {
    let token = Token::new(TableId::TypeDef, rid);
    if let Some((ns, names)) = universe.full_name(module, token) {
        let ns_s = String::from_utf8_lossy(ns);
        let nested: Vec<String> = names
            .iter()
            .map(|n| String::from_utf8_lossy(n).into_owned())
            .collect();
        let joined = nested.join("/");
        if ns_s.is_empty() {
            joined
        } else {
            format!("{ns_s}.{joined}")
        }
    } else {
        format!("TypeDef#{rid}")
    }
}

fn strip_lambda_markers(text: &str) -> String {
    let markers = fathom_csharp::lambda::find(text);
    if markers.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut pos = 0;
    for m in markers {
        out.push_str(&text[pos..m.start]);
        out.push_str(&m.fallback);
        pos = m.end;
    }
    out.push_str(&text[pos..]);
    out
}

fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [input, output, references @ ..] = args.as_slice() else {
        eprintln!("usage: csmethods ASSEMBLY OUT.jsonl [REFERENCE_FOLDER...]");
        std::process::exit(2);
    };
    let input_path = Path::new(input);
    let input_name = input_path
        .file_name()
        .map(|n| n.to_string_lossy().to_ascii_lowercase());
    let mut files = vec![LoadedFile::read(input).expect("read assembly")];
    for folder in references {
        let mut entries: Vec<_> = std::fs::read_dir(folder)
            .expect("read folder")
            .flatten()
            .map(|e| e.path())
            .collect();
        entries.sort();
        for path in entries {
            if !path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("dll"))
            {
                continue;
            }
            if let (Some(in_name), Some(p_name)) = (
                &input_name,
                path.file_name()
                    .map(|n| n.to_string_lossy().to_ascii_lowercase()),
            ) && *in_name == p_name
            {
                continue;
            }
            if let Ok(file) = LoadedFile::read(&path) {
                files.push(file);
            }
        }
    }
    let universe = Universe::new(&files);
    let module_id = universe
        .modules()
        .find(|(_, m)| m.path == input_path)
        .map(|(id, _)| id)
        .expect("the input is a managed assembly");

    let module = universe.module(module_id);
    let metadata = module.metadata();
    let namer = TypeNamer {
        universe: &universe,
        module: module_id,
    };
    let importer = Importer::in_universe(&universe, module_id);

    let type_count = metadata
        .tables
        .row_count(TableId::TypeDef)
        .saturating_sub(1);
    let method_count = metadata.tables.row_count(TableId::MethodDef);

    let mut out = String::new();
    let mut body_methods = 0usize;
    let mut stubs = 0usize;
    let mut unsupported = 0usize;

    for rid in 1..=method_count {
        let Ok(row) = MethodDefRow::read(&metadata.tables, rid) else {
            continue;
        };
        if row.rva == 0 {
            continue;
        }
        let owner = module
            .relations
            .method_owner
            .get(&rid)
            .copied()
            .unwrap_or(0);
        if owner <= 1 {
            // Skip <Module>
            continue;
        }
        body_methods += 1;

        let is_stub = module.assembly.method_body(row.rva).is_ok_and(|b| {
            b.code == [0x14, 0x7a] && b.clauses.is_empty() && b.local_signature.is_null()
        });
        if is_stub {
            stubs += 1;
        }

        let declaring_type = full_type_name(&universe, module_id, owner);
        let raw_name = get_string(&universe, module_id, row.name);
        let token = Token::new(TableId::MethodDef, rid);
        let owner_token = Token::new(TableId::TypeDef, owner);
        let type_params = generic_names(&universe, module_id, owner_token);
        let method_params = generic_names(&universe, module_id, token);
        let generic_arity = method_params.len();
        let generics = Generics {
            type_params,
            method_params,
        };

        let Ok(sig_blob) = metadata.blobs.get(row.signature.0) else {
            continue;
        };
        let Ok(signature) = sig::method(sig_blob) else {
            continue;
        };

        let id = MethodDefId {
            module: module_id,
            rid,
        };
        let modes = param_modes(&universe, id, &signature);

        let mut pnames: HashMap<u16, String> = HashMap::new();
        for p_rid in metadata.method_params(rid).unwrap_or_default() {
            if let Ok(pr) = ParamRow::read(&metadata.tables, p_rid) {
                pnames.insert(pr.sequence, get_string(&universe, module_id, pr.name));
            }
        }

        let has_this = row.flags & 0x10 == 0;
        let owner_value = universe
            .is_value_type(TypeDefId {
                module: module_id,
                rid: owner,
            })
            .unwrap_or(false);

        let mut arg_names = Vec::new();
        let mut arg_sigs = Vec::new();
        let mut arg_modes = Vec::new();
        if has_this {
            arg_names.push("this".to_string());
            let this = type_sig(&universe, module_id, owner);
            arg_sigs.push(if owner_value {
                TypeSig::ByRef(Box::new(this))
            } else {
                this
            });
            arg_modes.push("");
        }

        let mut used = HashSet::new();
        let mut param_types = Vec::new();
        for (index, param) in signature.params.iter().enumerate() {
            let raw = pnames.get(&(index as u16 + 1)).cloned().unwrap_or_default();
            let mut name = if raw.is_empty() {
                format!("p{index}")
            } else {
                ident(&raw)
            };
            let generated = name.len() > 1
                && matches!(name.as_bytes()[0], b'l' | b'v' | b's' | b't' | b'f' | b'e')
                && name[1..].chars().next().is_some_and(|c| c.is_ascii_digit());
            if generated || !used.insert(name.clone()) || name == "this" || name == "_" {
                name = format!("{name}_{index}");
                used.insert(name.clone());
            }
            let mode = modes[index];
            let ptype = match unmodified(param) {
                TypeSig::ByRef(inner) => format!(
                    "{} {}",
                    if mode.is_empty() { "ref" } else { mode },
                    namer.ty(inner, &generics).unwrap_or_else(|_| "?".into())
                ),
                other => namer.ty(other, &generics).unwrap_or_else(|_| "?".into()),
            };
            param_types.push(ptype);
            arg_names.push(name);
            arg_sigs.push(unmodified(param).clone());
            arg_modes.push(mode);
        }

        let ret_type = match unmodified(&signature.ret) {
            TypeSig::ByRef(inner) => {
                format!(
                    "ref {}",
                    namer.ty(inner, &generics).unwrap_or_else(|_| "?".into())
                )
            }
            other => namer.ty(other, &generics).unwrap_or_else(|_| "?".into()),
        };

        let context = MethodContext {
            universe_module: module_id,
            method: id,
            declaring: TypeDefId {
                module: module_id,
                rid: owner,
            },
            arg_names,
            arg_sigs,
            arg_modes,
            ret: unmodified(&signature.ret).clone(),
            generics,
            is_instance_ctor: raw_name == ".ctor",
            is_value_type: owner_value,
            yield_type: None,
            async_result: None,
        };

        let translated = importer
            .import(rid)
            .map_err(|e| format!("import: {e}"))
            .and_then(|function| BodyWriter::translate(&universe, &context, &function));

        let (body, initializer, field_inits, err) = match translated {
            Ok(mut t) => {
                t.text = strip_lambda_markers(&t.text);
                // Static calls, as before extension syntax: both sides of a
                // comparison spell them the same.
                t.text = fathom_csharp::usings::strip_method_groups(
                    &fathom_csharp::interpolation::strip(&fathom_csharp::extensions::strip(
                        &t.text,
                    )),
                );
                if t.text.contains("FromHandle(") {
                    t.text = fathom_csharp::tidy::handles(&t.text);
                }
                let init = t.initializer.map(|s| {
                    fathom_csharp::usings::strip_method_groups(
                        &fathom_csharp::interpolation::strip(&fathom_csharp::extensions::strip(
                            &strip_lambda_markers(&s),
                        )),
                    )
                });
                let finits: Vec<(String, String)> = t
                    .field_initializers
                    .into_iter()
                    .map(|(f, v)| {
                        (
                            f,
                            fathom_csharp::usings::strip_method_groups(
                                &fathom_csharp::interpolation::strip(
                                    &fathom_csharp::extensions::strip(&strip_lambda_markers(&v)),
                                ),
                            ),
                        )
                    })
                    .collect();
                (t.text, init, finits, None)
            }
            Err(e) => {
                unsupported += 1;
                (String::new(), None, Vec::new(), Some(e))
            }
        };

        // Write JSON line
        out.push('{');
        out.push_str("\"declaring_type\":");
        json_escape(&declaring_type, &mut out);
        out.push_str(",\"name\":");
        json_escape(&raw_name, &mut out);
        let _ = write!(out, ",\"generic_arity\":{generic_arity},\"params\":[");
        for (i, pt) in param_types.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(pt, &mut out);
        }
        out.push_str("],\"ret\":");
        json_escape(&ret_type, &mut out);
        let _ = write!(out, ",\"is_stub\":{is_stub},\"unsupported\":");
        match err {
            Some(ref e) => json_escape(e, &mut out),
            None => out.push_str("null"),
        }
        out.push_str(",\"initializer\":");
        match initializer {
            Some(ref init) => json_escape(init, &mut out),
            None => out.push_str("null"),
        }
        out.push_str(",\"field_initializers\":[");
        for (i, (f, v)) in field_inits.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push('[');
            json_escape(f, &mut out);
            out.push(',');
            json_escape(v, &mut out);
            out.push(']');
        }
        out.push_str("],\"body\":");
        json_escape(&body, &mut out);
        out.push_str("}\n");
    }

    std::fs::write(output, out).expect("write output");
    eprintln!(
        "types {type_count}  methods {body_methods}  stubs {stubs}  unsupported {unsupported}"
    );
}
