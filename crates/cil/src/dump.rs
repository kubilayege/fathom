//! A canonical text form of everything this crate reads from an assembly.
//!
//! `oracle/` prints the same form with System.Reflection.Metadata, so the two
//! can be compared line by line; see `oracle/README.md`.

use crate::opcodes::{self, Operand};
use crate::sig::{self, SigKind};
use crate::sig::{Primitive, TypeSig};
use crate::tables::*;
use crate::universe::{MemberDef, MemberTarget, ModuleId, TypeDefId};
use crate::{Assembly, Metadata, PeFile, Relations, Result, Universe};
use std::fmt::Write as _;

/// Dumps the assembly in `data`. The first line is `notpe`, `notmanaged` or
/// `ERR` when the file is not a readable managed PE image.
pub fn dump(data: &[u8]) -> String {
    let mut out = String::new();
    let Ok(pe) = PeFile::parse(data) else {
        return "notpe\n".into();
    };
    if pe.directory(crate::pe::CLI_HEADER_DIRECTORY).rva == 0 {
        return "notmanaged\n".into();
    }
    match Assembly::parse(data) {
        Ok(assembly) => {
            if let Err(error) = dump_assembly(&assembly, &mut out) {
                let _ = writeln!(out, "ERR {error}");
            }
        }
        Err(_) => out.push_str("ERR\n"),
    }
    out
}

fn token(token: Token) -> String {
    if token.is_null() {
        "0".into()
    } else {
        format!("{:#010x}", token.0)
    }
}

fn type_def_token(rid: Option<u32>) -> String {
    rid.map_or("0".into(), |rid| token(Token::new(TableId::TypeDef, rid)))
}

fn escape(text: &str) -> String {
    let mut out = String::new();
    for unit in text.encode_utf16() {
        push_unit(&mut out, unit);
    }
    out
}

fn push_unit(out: &mut String, unit: u16) {
    if (0x20..0x7f).contains(&unit) && unit != u16::from(b'\\') && unit != u16::from(b'"') {
        out.push(unit as u8 as char);
    } else {
        let _ = write!(out, "\\u{unit:04x}");
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn rids(list: &[u32]) -> String {
    list.iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn or_err<T>(value: Result<T>, show: impl FnOnce(T) -> String) -> String {
    value.map_or_else(|_| "ERR".into(), show)
}

struct Context<'m, 'a> {
    metadata: &'m Metadata<'a>,
}

impl Context<'_, '_> {
    fn string(&self, index: StringIndex) -> String {
        or_err(self.metadata.strings.get(index.0), |s| escape(&s))
    }

    fn blob(&self, index: BlobIndex) -> Result<&[u8]> {
        self.metadata.blobs.get(index.0)
    }

    fn blob_hex(&self, index: BlobIndex) -> String {
        or_err(self.blob(index), hex)
    }

    fn guid(&self, index: GuidIndex) -> String {
        match self.metadata.guids.get(index.0) {
            Ok(Some(guid)) => hex(&guid),
            Ok(None) => "-".into(),
            Err(_) => "ERR".into(),
        }
    }

    fn method_sig(&self, index: BlobIndex) -> String {
        or_err(self.blob(index).and_then(sig::method), |s| s.to_string())
    }
}

fn dump_assembly(assembly: &Assembly, out: &mut String) -> Result<()> {
    let metadata = &assembly.metadata;
    let tables = &metadata.tables;
    let cx = Context { metadata };
    let relations = Relations::build(metadata);
    let rows = |table| 1..=tables.row_count(table);

    writeln!(out, "version {}", escape(&metadata.version)).ok();
    let mut line = String::from("tables");
    for &table in TableId::ALL {
        if tables.row_count(table) > 0 {
            let offset =
                metadata.table_stream_offset() as usize + tables.offset(table).unwrap_or(0);
            write!(
                line,
                " {:02x}:{}:{}:{}",
                table as u8,
                tables.row_count(table),
                tables.row_size(table),
                offset
            )
            .ok();
        }
    }
    writeln!(out, "{line}").ok();

    for rid in rows(TableId::Module) {
        let row = ModuleRow::read(tables, rid)?;
        writeln!(
            out,
            "module gen={} name={} mvid={} encid={} encbase={}",
            row.generation,
            cx.string(row.name),
            cx.guid(row.mvid),
            cx.guid(row.enc_id),
            cx.guid(row.enc_base_id)
        )
        .ok();
    }
    for rid in rows(TableId::TypeRef) {
        let row = TypeRefRow::read(tables, rid)?;
        writeln!(
            out,
            "typeref {rid} scope={} name={} ns={}",
            token(row.resolution_scope),
            cx.string(row.name),
            cx.string(row.namespace)
        )
        .ok();
    }
    for rid in rows(TableId::TypeDef) {
        let row = TypeDefRow::read(tables, rid)?;
        let layout = relations
            .class_layout
            .get(&rid)
            .map(|&layout| ClassLayoutRow::read(tables, layout))
            .transpose()?
            .map_or((0, 0), |layout| (layout.packing_size, layout.class_size));
        let self_token = Token::new(TableId::TypeDef, rid);
        writeln!(
            out,
            "typedef {rid} flags={:#x} name={} ns={} extends={} decl={} layout={},{} fields={} methods={} props={} events={} gps={} ifaces={} mimpls={}",
            row.flags,
            cx.string(row.name),
            cx.string(row.namespace),
            token(row.extends),
            type_def_token(relations.enclosing_type.get(&rid).copied()),
            layout.0,
            layout.1,
            or_err(metadata.type_fields(rid), |l| rids(&l)),
            or_err(metadata.type_methods(rid), |l| rids(&l)),
            or_err(metadata.type_properties(rid), |l| rids(&l)),
            or_err(metadata.type_events(rid), |l| rids(&l)),
            rids(relations.generic_params.get(&self_token).map_or(&[], Vec::as_slice)),
            rids(relations.interface_impls.get(&rid).map_or(&[], Vec::as_slice)),
            rids(relations.method_impls.get(&rid).map_or(&[], Vec::as_slice)),
        )
        .ok();
    }
    let constant = |parent: Token| {
        relations
            .constant
            .get(&parent)
            .map_or("0".into(), |&rid| token(Token::new(TableId::Constant, rid)))
    };
    let marshal = |parent: Token| -> String {
        match relations.field_marshal.get(&parent) {
            None => "-".into(),
            Some(&rid) => or_err(FieldMarshalRow::read(tables, rid), |row| {
                cx.blob_hex(row.native_type)
            }),
        }
    };
    for rid in rows(TableId::Field) {
        let row = FieldRow::read(tables, rid)?;
        let this = Token::new(TableId::Field, rid);
        let offset = match relations.field_layout.get(&rid) {
            Some(&layout) => i64::from(FieldLayoutRow::read(tables, layout)?.offset as i32),
            None => -1,
        };
        let rva = match relations.field_rva.get(&rid) {
            Some(&row) => FieldRvaRow::read(tables, row)?.rva,
            None => 0,
        };
        writeln!(
            out,
            "field {rid} owner={} flags={:#x} name={} sig={} offset={offset} rva={rva} const={} marshal={}",
            type_def_token(relations.field_owner.get(&rid).copied()),
            row.flags,
            cx.string(row.name),
            or_err(cx.blob(row.signature).and_then(sig::field), |s| s.to_string()),
            constant(this),
            marshal(this),
        )
        .ok();
    }
    for rid in rows(TableId::MethodDef) {
        let row = MethodDefRow::read(tables, rid)?;
        let this = Token::new(TableId::MethodDef, rid);
        let import = match relations.impl_map.get(&this) {
            None => "-".into(),
            Some(&map) => {
                let map = ImplMapRow::read(tables, map)?;
                format!(
                    "{:#x},{},{}",
                    map.flags,
                    cx.string(map.import_name),
                    token(Token::new(TableId::ModuleRef, map.import_scope))
                )
            }
        };
        writeln!(
            out,
            "method {rid} owner={} rva={:#x} impl={:#x} flags={:#x} name={} sig={} params={} gps={} import={import}",
            type_def_token(relations.method_owner.get(&rid).copied()),
            row.rva,
            row.impl_flags,
            row.flags,
            cx.string(row.name),
            cx.method_sig(row.signature),
            or_err(metadata.method_params(rid), |l| rids(&l)),
            rids(relations.generic_params.get(&this).map_or(&[], Vec::as_slice)),
        )
        .ok();
        if row.rva != 0 && row.impl_flags & 3 == 0 {
            dump_body(assembly, row.rva, out);
        }
    }
    for rid in rows(TableId::Param) {
        let row = ParamRow::read(tables, rid)?;
        let this = Token::new(TableId::Param, rid);
        writeln!(
            out,
            "param {rid} flags={:#x} seq={} name={} const={} marshal={}",
            row.flags,
            row.sequence,
            cx.string(row.name),
            constant(this),
            marshal(this)
        )
        .ok();
    }
    for rid in rows(TableId::InterfaceImpl) {
        let row = InterfaceImplRow::read(tables, rid)?;
        writeln!(out, "iface {rid} type={}", token(row.interface)).ok();
    }
    for rid in rows(TableId::MemberRef) {
        let row = MemberRefRow::read(tables, rid)?;
        let signature = match cx.blob(row.signature).and_then(SigKind::of_blob) {
            Ok(SigKind::Method) => cx.method_sig(row.signature),
            Ok(SigKind::Field) => or_err(cx.blob(row.signature).and_then(sig::field), |s| {
                format!("field {s}")
            }),
            _ => "ERR".into(),
        };
        writeln!(
            out,
            "memberref {rid} parent={} name={} sig={signature}",
            token(row.class),
            cx.string(row.name)
        )
        .ok();
    }
    for rid in rows(TableId::Constant) {
        let row = ConstantRow::read(tables, rid)?;
        writeln!(
            out,
            "const {rid} type={} parent={} value={}",
            row.kind,
            token(row.parent),
            cx.blob_hex(row.value)
        )
        .ok();
    }
    for rid in rows(TableId::CustomAttribute) {
        let row = CustomAttributeRow::read(tables, rid)?;
        writeln!(
            out,
            "attr {rid} parent={} ctor={} value={}",
            token(row.parent),
            token(row.constructor),
            cx.blob_hex(row.value)
        )
        .ok();
    }
    for rid in rows(TableId::DeclSecurity) {
        let row = DeclSecurityRow::read(tables, rid)?;
        writeln!(
            out,
            "security {rid} action={} parent={} value={}",
            row.action,
            token(row.parent),
            cx.blob_hex(row.permission_set)
        )
        .ok();
    }
    for rid in rows(TableId::StandAloneSig) {
        let row = StandAloneSigRow::read(tables, rid)?;
        let signature = match cx.blob(row.signature).and_then(SigKind::of_blob) {
            Ok(SigKind::Method) => cx.method_sig(row.signature),
            Ok(SigKind::LocalVariables) => {
                or_err(cx.blob(row.signature).and_then(sig::locals), |locals| {
                    format!(
                        "locals({})",
                        locals
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(",")
                    )
                })
            }
            _ => "ERR".into(),
        };
        writeln!(out, "standalone {rid} sig={signature}").ok();
    }
    let accessors = |association: Token| -> Result<(Token, Token, Token, Vec<u32>)> {
        let mut found = (Token(0), Token(0), Token(0), Vec::new());
        for &rid in relations
            .semantics
            .get(&association)
            .map_or(&[][..], Vec::as_slice)
        {
            let row = MethodSemanticsRow::read(tables, rid)?;
            let method = Token::new(TableId::MethodDef, row.method);
            match row.semantics {
                0x02 | 0x08 => found.0 = method,
                0x01 | 0x10 => found.1 = method,
                0x20 => found.2 = method,
                0x04 => found.3.push(row.method),
                _ => {}
            }
        }
        Ok(found)
    };
    for rid in rows(TableId::Event) {
        let row = EventRow::read(tables, rid)?;
        let (add, remove, raise, other) = accessors(Token::new(TableId::Event, rid))?;
        writeln!(
            out,
            "event {rid} flags={:#x} name={} type={} add={} remove={} raise={} other={}",
            row.flags,
            cx.string(row.name),
            token(row.event_type),
            token(add),
            token(remove),
            token(raise),
            rids(&other)
        )
        .ok();
    }
    for rid in rows(TableId::Property) {
        let row = PropertyRow::read(tables, rid)?;
        let this = Token::new(TableId::Property, rid);
        let (get, set, _, other) = accessors(this)?;
        writeln!(
            out,
            "property {rid} flags={:#x} name={} sig={} get={} set={} other={} const={}",
            row.flags,
            cx.string(row.name),
            or_err(cx.blob(row.signature).and_then(sig::property), |s| s
                .to_string()),
            token(get),
            token(set),
            rids(&other),
            constant(this)
        )
        .ok();
    }
    for rid in rows(TableId::MethodImpl) {
        let row = MethodImplRow::read(tables, rid)?;
        writeln!(
            out,
            "methodimpl {rid} type={} body={} decl={}",
            token(Token::new(TableId::TypeDef, row.class)),
            token(row.body),
            token(row.declaration)
        )
        .ok();
    }
    for rid in rows(TableId::ModuleRef) {
        let row = ModuleRefRow::read(tables, rid)?;
        writeln!(out, "moduleref {rid} name={}", cx.string(row.name)).ok();
    }
    for rid in rows(TableId::TypeSpec) {
        let row = TypeSpecRow::read(tables, rid)?;
        writeln!(
            out,
            "typespec {rid} sig={}",
            or_err(cx.blob(row.signature).and_then(sig::type_spec), |s| s
                .to_string())
        )
        .ok();
    }
    for rid in rows(TableId::Assembly) {
        let row = AssemblyRow::read(tables, rid)?;
        writeln!(
            out,
            "assembly name={} ver={}.{}.{}.{} flags={:#x} hash={:#x} key={} culture={}",
            cx.string(row.name),
            row.major,
            row.minor,
            row.build,
            row.revision,
            row.flags,
            row.hash_algorithm,
            cx.blob_hex(row.public_key),
            cx.string(row.culture)
        )
        .ok();
    }
    for rid in rows(TableId::AssemblyRef) {
        let row = AssemblyRefRow::read(tables, rid)?;
        writeln!(
            out,
            "assemblyref {rid} name={} ver={}.{}.{}.{} flags={:#x} key={} culture={} hash={}",
            cx.string(row.name),
            row.major,
            row.minor,
            row.build,
            row.revision,
            row.flags,
            cx.blob_hex(row.public_key_or_token),
            cx.string(row.culture),
            cx.blob_hex(row.hash_value)
        )
        .ok();
    }
    for rid in rows(TableId::File) {
        let row = FileRow::read(tables, rid)?;
        writeln!(
            out,
            "file {rid} meta={} name={} hash={}",
            u8::from(row.flags & 1 == 0),
            cx.string(row.name),
            cx.blob_hex(row.hash_value)
        )
        .ok();
    }
    for rid in rows(TableId::ExportedType) {
        let row = ExportedTypeRow::read(tables, rid)?;
        writeln!(
            out,
            "exported {rid} flags={:#x} typedef={:#x} name={} ns={} impl={}",
            row.flags,
            row.type_def_id,
            cx.string(row.name),
            cx.string(row.namespace),
            token(row.implementation)
        )
        .ok();
    }
    for rid in rows(TableId::ManifestResource) {
        let row = ManifestResourceRow::read(tables, rid)?;
        writeln!(
            out,
            "resource {rid} offset={} flags={:#x} name={} impl={}",
            row.offset,
            row.flags,
            cx.string(row.name),
            token(row.implementation)
        )
        .ok();
    }
    for rid in rows(TableId::GenericParam) {
        let row = GenericParamRow::read(tables, rid)?;
        writeln!(
            out,
            "gparam {rid} owner={} index={} flags={:#x} name={} constraints={}",
            token(row.owner),
            row.number,
            row.flags,
            cx.string(row.name),
            rids(
                relations
                    .generic_param_constraints
                    .get(&rid)
                    .map_or(&[], Vec::as_slice)
            )
        )
        .ok();
    }
    for rid in rows(TableId::GenericParamConstraint) {
        let row = GenericParamConstraintRow::read(tables, rid)?;
        writeln!(
            out,
            "gpconstraint {rid} owner={} type={}",
            token(Token::new(TableId::GenericParam, row.owner)),
            token(row.constraint)
        )
        .ok();
    }
    for rid in rows(TableId::MethodSpec) {
        let row = MethodSpecRow::read(tables, rid)?;
        let instantiation = or_err(
            cx.blob(row.instantiation).and_then(sig::method_spec),
            |types| {
                types
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            },
        );
        writeln!(
            out,
            "methodspec {rid} method={} inst={instantiation}",
            token(row.method)
        )
        .ok();
    }
    for offset in metadata.user_strings.offsets() {
        let text = or_err(metadata.user_strings.get(offset), |units| {
            let mut text = String::new();
            for unit in units {
                push_unit(&mut text, unit);
            }
            text
        });
        writeln!(out, "us {offset} \"{text}\"").ok();
    }
    Ok(())
}

fn dump_body(assembly: &Assembly, rva: u32, out: &mut String) {
    let body = match assembly.method_body(rva) {
        Ok(body) => body,
        Err(_) => {
            out.push_str("  body ERR\n");
            return;
        }
    };
    writeln!(
        out,
        "  body maxstack={} locals={} init={} code={}",
        body.max_stack,
        token(body.local_signature),
        u8::from(body.init_locals),
        body.code.len()
    )
    .ok();
    for clause in &body.clauses {
        let extra = match clause.flags {
            0 => token(Token(clause.class_token_or_filter)),
            1 => clause.class_token_or_filter.to_string(),
            _ => "-".into(),
        };
        writeln!(
            out,
            "  eh kind={} try={}+{} handler={}+{} extra={extra}",
            clause.flags,
            clause.try_offset,
            clause.try_length,
            clause.handler_offset,
            clause.handler_length
        )
        .ok();
    }
    let mut cursor = crate::Cursor::new(body.code);
    while !cursor.is_empty() {
        let instruction = match opcodes::Instruction::read(&mut cursor) {
            Ok(instruction) => instruction,
            Err(_) => {
                out.push_str("  IL ERR\n");
                return;
            }
        };
        write!(
            out,
            "  IL_{:04x} {}",
            instruction.offset, instruction.opcode.name
        )
        .ok();
        match instruction.operand {
            Operand::None => {}
            Operand::Target(target) => write!(out, " {target}").unwrap(),
            Operand::Targets(targets) => {
                let list = targets
                    .iter()
                    .map(i64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                write!(out, " ({list})").unwrap();
            }
            Operand::I(value) => write!(out, " {value}").unwrap(),
            Operand::I8(value) => write!(out, " {value}").unwrap(),
            Operand::R4(bits) => write!(out, " {bits:#010x}").unwrap(),
            Operand::R8(bits) => write!(out, " {bits:#018x}").unwrap(),
            Operand::Var(index) => write!(out, " {index}").unwrap(),
            Operand::Token(t) => write!(out, " {:#010x}", t.0).unwrap(),
        }
        out.push('\n');
    }
}

fn type_text(universe: &Universe, id: TypeDefId) -> String {
    format!(
        "{}:{:#010x}",
        universe.module(id.module).name,
        0x0200_0000 | id.rid
    )
}

fn underlying_text(universe: &Universe, module: ModuleId, sig: &TypeSig) -> String {
    let name = match sig {
        TypeSig::Primitive(primitive) => match primitive {
            Primitive::Bool => "System.Boolean",
            Primitive::Char => "System.Char",
            Primitive::I1 => "System.SByte",
            Primitive::U1 => "System.Byte",
            Primitive::I2 => "System.Int16",
            Primitive::U2 => "System.UInt16",
            Primitive::I4 => "System.Int32",
            Primitive::U4 => "System.UInt32",
            Primitive::I8 => "System.Int64",
            Primitive::U8 => "System.UInt64",
            Primitive::R4 => "System.Single",
            Primitive::R8 => "System.Double",
            Primitive::IntPtr => "System.IntPtr",
            Primitive::UIntPtr => "System.UIntPtr",
            _ => "?",
        },
        TypeSig::Type(_, token) => {
            return universe
                .resolve_type_token(module, *token)
                .map_or("ERR".into(), |id| universe.type_name(id).replace('+', "."));
        }
        _ => "?",
    };
    name.into()
}

/// What every TypeRef and MemberRef of `module` resolves to, and the value
/// type, enum and base type of every TypeDef, in the form `oracle/ilspy`
/// prints with ILSpy's type system.
pub fn resolved(universe: &Universe, module: ModuleId) -> String {
    let mut out = String::new();
    let tables = &universe.module(module).metadata().tables;
    for rid in 1..=tables.row_count(TableId::TypeRef) {
        let token = crate::Token::new(TableId::TypeRef, rid);
        let result = universe
            .resolve_type_token(module, token)
            .map_or("ERR".into(), |id| type_text(universe, id));
        writeln!(out, "typeref {rid} {result}").ok();
    }
    for rid in 1..=tables.row_count(TableId::MemberRef) {
        let result = match universe.resolve_member_ref(module, rid) {
            Ok(MemberTarget::ArrayMethod) => "array".into(),
            Ok(MemberTarget::Member(MemberDef::Method(method))) => format!(
                "method {}:{:#010x}",
                universe.module(method.module).name,
                0x0600_0000 | method.rid
            ),
            Ok(MemberTarget::Member(MemberDef::Field(field))) => format!(
                "field {}:{:#010x}",
                universe.module(field.module).name,
                0x0400_0000 | field.rid
            ),
            Err(_) => "ERR".into(),
        };
        writeln!(out, "memberref {rid} {result}").ok();
    }
    for rid in 1..=tables.row_count(TableId::TypeDef) {
        let id = TypeDefId { module, rid };
        let value = universe
            .is_value_type(id)
            .map_or("ERR".into(), |v| u8::from(v).to_string());
        let underlying = match universe.enum_underlying(id) {
            Ok(Some(sig)) => underlying_text(universe, module, &sig),
            Ok(None) => "-".into(),
            Err(_) => "ERR".into(),
        };
        let base = match universe.base_type(id) {
            Ok(Some(base)) => type_text(universe, base),
            Ok(None) => "-".into(),
            Err(_) => "ERR".into(),
        };
        writeln!(
            out,
            "typedef {rid} value={value} enum={underlying} base={base}"
        )
        .ok();
    }
    out
}
