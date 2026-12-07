//! Custom attributes.
//!
//! - Metadata v29+: IL2CPP stores constructors, fixed arguments, and named
//!   field/property values directly in `attributeData` / `attributeDataRange`.
//! - Pre-v29 (`v24.0–v27.2`): `global-metadata.dat` stores each target's
//!   attribute types in `attributesInfo` + `attributeTypes`, while
//!   `libil2cpp.so` holds ARM64 `CustomAttributesCacheGenerator` callbacks
//!   that invoke each attribute's `.ctor` and store fields/properties.
//!
//! Both paths write standard ECMA-335 `CustomAttribute` blobs (II.23.3).

use crate::Result;
use crate::assemblies::Emitter;
use crate::metadata::{Image as MetaImage, NONE};
use crate::registration::{Ty, kind};
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::write::compressed_u32 as put_compressed;
use fathom_cil::{TableId, Token};

/// An emitted metadata row that may own custom attributes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Owner {
    pub original_token: u32,
    /// `v24.0` direct index into `attributesInfo` (`NONE` on `v24.1+`).
    pub custom_attribute_index: u32,
    pub parent: Token,
}

const ENUM: u8 = 0x55;
const TYPE_INDEX: u8 = 0xff;

/// A decoded attribute value.
#[derive(Clone, Debug)]
enum Value {
    /// Little-endian bytes of a number, a bool or a char.
    Raw(Vec<u8>),
    String(Option<String>),
    Type(Option<Ty>),
    Array(Option<Vec<Typed>>, Box<ValueType>),
    Null,
}

/// What a value is: an element kind, an enum, or `System.Type`.
#[derive(Clone, Debug)]
enum ValueType {
    Kind(u8),
    Enum(Ty, u8),
    Type,
    Array(Box<ValueType>),
}

#[derive(Clone, Debug)]
struct Typed {
    ty: ValueType,
    value: Value,
}

struct Reader<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn byte(&mut self) -> Option<u8> {
        let b = *self.data.get(self.at)?;
        self.at += 1;
        Some(b)
    }

    fn bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        let out = self.data.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(out)
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?))
    }

    fn compressed(&mut self) -> Option<u32> {
        let first = self.byte()?;
        Some(match first {
            0x00..=0x7f => u32::from(first),
            0x80..=0xbf => (u32::from(first & 0x3f) << 8) | u32::from(self.byte()?),
            0xc0..=0xdf => {
                let rest = self.bytes(3)?;
                (u32::from(first & 0x1f) << 24)
                    | (u32::from(rest[0]) << 16)
                    | (u32::from(rest[1]) << 8)
                    | u32::from(rest[2])
            }
            0xf0 => self.u32()?,
            0xfe => u32::MAX - 1,
            0xff => u32::MAX,
            _ => return None,
        })
    }

    fn signed(&mut self) -> Option<i32> {
        let raw = self.compressed()?;
        if raw == u32::MAX {
            return Some(i32::MIN);
        }
        Some(if raw & 1 != 0 {
            -((raw >> 1) as i32) - 1
        } else {
            (raw >> 1) as i32
        })
    }
}

impl Emitter<'_> {
    fn value_type(&self, r: &mut Reader) -> Option<ValueType> {
        let k = r.byte()?;
        Some(match k {
            ENUM => {
                let index = r.signed()?;
                let enum_ty = self.registration.ty(index as u32);
                let underlying = match &enum_ty {
                    Ty::Def { def, .. } => {
                        let d = self.metadata.type_def(*def)?;
                        match self.registration.ty(d.element_type) {
                            Ty::Primitive(u) => u,
                            _ => kind::I4,
                        }
                    }
                    _ => kind::I4,
                };
                ValueType::Enum(enum_ty, underlying)
            }
            TYPE_INDEX => ValueType::Type,
            kind::SZARRAY => ValueType::Array(Box::new(ValueType::Kind(kind::OBJECT))),
            other => ValueType::Kind(other),
        })
    }

    fn value(&self, r: &mut Reader, ty: &ValueType) -> Option<Value> {
        let k = match ty {
            ValueType::Enum(_, underlying) => *underlying,
            ValueType::Type => {
                let index = r.signed()?;
                return Some(Value::Type(
                    (index >= 0).then(|| self.registration.ty(index as u32)),
                ));
            }
            ValueType::Array(_) => kind::SZARRAY,
            ValueType::Kind(k) => *k,
        };
        Some(match k {
            kind::BOOLEAN | kind::I1 | kind::U1 => Value::Raw(r.bytes(1)?.to_vec()),
            kind::CHAR | kind::I2 | kind::U2 => Value::Raw(r.bytes(2)?.to_vec()),
            kind::I4 => Value::Raw(r.signed()?.to_le_bytes().to_vec()),
            kind::U4 => Value::Raw(r.compressed()?.to_le_bytes().to_vec()),
            kind::I8 | kind::U8 | kind::R8 => Value::Raw(r.bytes(8)?.to_vec()),
            kind::R4 => Value::Raw(r.bytes(4)?.to_vec()),
            kind::STRING => {
                let length = r.signed()?;
                if length < 0 {
                    Value::String(None)
                } else {
                    Value::String(Some(
                        String::from_utf8_lossy(r.bytes(length as usize)?).into_owned(),
                    ))
                }
            }
            kind::SZARRAY => {
                let length = r.signed()?;
                if length < 0 {
                    return Some(Value::Array(None, Box::new(ValueType::Kind(kind::OBJECT))));
                }
                let element = self.value_type(r)?;
                let different = r.byte()? == 1;
                let mut items = Vec::with_capacity(length as usize);
                for _ in 0..length {
                    let ty = if different {
                        self.value_type(r)?
                    } else {
                        element.clone()
                    };
                    let value = self.value(r, &ty)?;
                    items.push(Typed { ty, value });
                }
                Value::Array(Some(items), Box::new(element))
            }
            _ => Value::Null,
        })
    }

    fn typed(&self, r: &mut Reader) -> Option<Typed> {
        let ty = self.value_type(r)?;
        let value = self.value(r, &ty)?;
        Some(Typed { ty, value })
    }

    /// `Ns.Outer+Inner`1[[Arg, Asm]], Asm`: a type as reflection names it.
    fn reflection_name(&self, ty: &Ty, qualify: bool) -> String {
        let (def, args) = match ty {
            Ty::Def { def, .. } => (*def, &[][..]),
            Ty::GenericInst { def, args, .. } => (*def, args.as_slice()),
            Ty::SzArray(inner) => {
                let name = self.reflection_name(inner, false);
                return self.qualified(format!("{name}[]"), inner, qualify);
            }
            Ty::Primitive(k) => {
                let name = match *k {
                    kind::BOOLEAN => "Boolean",
                    kind::CHAR => "Char",
                    kind::I1 => "SByte",
                    kind::U1 => "Byte",
                    kind::I2 => "Int16",
                    kind::U2 => "UInt16",
                    kind::I4 => "Int32",
                    kind::U4 => "UInt32",
                    kind::I8 => "Int64",
                    kind::U8 => "UInt64",
                    kind::R4 => "Single",
                    kind::R8 => "Double",
                    kind::STRING => "String",
                    kind::I => "IntPtr",
                    kind::U => "UIntPtr",
                    kind::VOID => "Void",
                    _ => "Object",
                };
                return format!("System.{name}");
            }
            _ => return "System.Object".to_string(),
        };
        let mut name = String::new();
        let mut chain = vec![def];
        while let Some(&outer) = self.layout.enclosing.get(*chain.last().unwrap() as usize) {
            if outer == NONE {
                break;
            }
            chain.push(outer);
        }
        for (i, &t) in chain.iter().rev().enumerate() {
            let d = self.metadata.type_def(t).expect("type");
            if i == 0 {
                if !d.namespace.is_empty() {
                    name.push_str(d.namespace);
                    name.push('.');
                }
            } else {
                name.push('+');
            }
            name.push_str(d.name);
        }
        if !args.is_empty() {
            let args: Vec<String> = args
                .iter()
                .map(|a| format!("[{}]", self.reflection_name(a, true)))
                .collect();
            name = format!("{name}[{}]", args.join(","));
        }
        self.qualified(name, ty, qualify)
    }

    fn qualified(&self, name: String, ty: &Ty, qualify: bool) -> String {
        let def = match ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
            _ => return name,
        };
        let (image, _) = self.layout.types[def as usize];
        if !qualify && image == self.image {
            return name;
        }
        match self
            .metadata
            .image(image)
            .and_then(|i| self.metadata.assembly(i.assembly))
        {
            Some(a) => format!("{name}, {}", a.name),
            None => name,
        }
    }

    /// FieldOrPropType (II.23.3) of a value's type.
    fn field_or_prop_type(&self, ty: &ValueType, out: &mut Vec<u8>) {
        match ty {
            ValueType::Kind(kind::OBJECT) => out.push(0x51),
            ValueType::Kind(k) => out.push(*k),
            ValueType::Type => out.push(0x50),
            ValueType::Enum(enum_ty, _) => {
                out.push(0x55);
                ser_string(Some(&self.reflection_name(enum_ty, true)), out);
            }
            ValueType::Array(element) => {
                out.push(0x1d);
                self.field_or_prop_type(element, out);
            }
        }
    }

    /// The value of a parameter, field or property of type `declared`.
    fn encode(&self, declared: &Ty, typed: &Typed, out: &mut Vec<u8>) {
        let boxed = matches!(declared, Ty::Primitive(kind::OBJECT));
        if boxed {
            // A boxed value says its type first; a null is a null string.
            match (&typed.value, &typed.ty) {
                (Value::Null, _) => {
                    out.push(kind::STRING);
                    out.push(0xff);
                    return;
                }
                (Value::Array(_, element), _) => {
                    out.push(0x1d);
                    self.field_or_prop_type(element, out);
                }
                (_, ty) => self.field_or_prop_type(ty, out),
            }
        }
        match &typed.value {
            Value::Raw(bytes) => out.extend_from_slice(bytes),
            Value::String(text) => ser_string(text.as_deref(), out),
            Value::Type(ty) => {
                let name = ty.as_ref().map(|t| self.reflection_name(t, true));
                ser_string(name.as_deref(), out)
            }
            Value::Null => ser_string(None, out),
            Value::Array(items, _) => match items {
                None => out.extend_from_slice(&u32::MAX.to_le_bytes()),
                Some(items) => {
                    out.extend_from_slice(&(items.len() as u32).to_le_bytes());
                    let element = match declared {
                        Ty::SzArray(inner) => (**inner).clone(),
                        _ => Ty::Primitive(kind::OBJECT),
                    };
                    for item in items {
                        self.encode(&element, item, out);
                    }
                }
            },
        }
    }
}

fn ser_string(text: Option<&str>, out: &mut Vec<u8>) {
    match text {
        None => out.push(0xff),
        Some(text) => {
            put_compressed(text.len() as u32, out);
            out.extend_from_slice(text.as_bytes());
        }
    }
}

/// Adds the CustomAttribute rows of image `e.image`.
pub(crate) fn write(e: &mut Emitter, owners: &[Owner]) -> Result<()> {
    let image = e.metadata.image(e.image).ok_or("image index")?;
    let mut sorted: Vec<Owner> = owners.to_vec();
    sorted.sort_unstable_by_key(|o| (o.original_token, o.custom_attribute_index, o.parent.0));
    if e.metadata.version < 29 {
        return write_pre_v29(e, &image, &sorted);
    }
    let mut seen = HashSet::default();
    for owner in sorted {
        if !seen.insert(owner.original_token) {
            continue;
        }
        let Some(blob) = e.metadata.attribute_blob(&image, owner.original_token) else {
            continue;
        };
        let parent = owner.parent;
        let mut r = Reader { data: blob, at: 0 };
        let Some(count) = r.compressed() else {
            continue;
        };
        let mut ctors = Vec::with_capacity(count as usize);
        for _ in 0..count {
            match r.u32() {
                Some(c) => ctors.push(c),
                None => break,
            }
        }
        for ctor in ctors {
            let Some(blob) = attribute_blob(e, &mut r, ctor) else {
                break;
            };
            let ctor_token = e.method_ref(ctor, None);
            let value = e.builder.blob(&blob);
            e.builder
                .add(TableId::CustomAttribute, &[parent.0, ctor_token.0, value]);
        }
    }
    Ok(())
}

fn attribute_blob(e: &mut Emitter, r: &mut Reader, ctor: u32) -> Option<Vec<u8>> {
    let method = e.metadata.method(ctor)?;
    let owner = e.layout.method_owner[ctor as usize];
    let arguments = r.compressed()?;
    let fields = r.compressed()?;
    let properties = r.compressed()?;
    let mut out = vec![0x01, 0x00];
    for p in 0..arguments {
        let typed = e.typed(r)?;
        let declared = match (p < u32::from(method.parameter_count))
            .then(|| e.metadata.parameter(method.parameter_start + p))
            .flatten()
        {
            Some(param) => e.registration.ty(param.type_index),
            None => Ty::Primitive(kind::OBJECT),
        };
        e.encode(&declared, &typed, &mut out);
    }
    out.extend_from_slice(&((fields + properties) as u16).to_le_bytes());
    for (count, is_field) in [(fields, true), (properties, false)] {
        for _ in 0..count {
            let typed = e.typed(r)?;
            let mut index = r.signed()?;
            let mut declaring = owner;
            if index < 0 {
                index = -(index + 1);
                declaring = r.compressed()?;
            }
            let d = e.metadata.type_def(declaring)?;
            let (name, declared) = if is_field {
                let f = e.metadata.field(d.field_start + index as u32)?;
                (f.name, e.registration.ty(f.type_index))
            } else {
                let p = e.metadata.property(d.property_start + index as u32)?;
                let declared = if p.get != NONE {
                    let getter = e.metadata.method(d.method_start + p.get)?;
                    e.registration.ty(getter.return_type)
                } else {
                    let setter = e.metadata.method(d.method_start + p.set)?;
                    let last = e.metadata.parameter(
                        setter.parameter_start + u32::from(setter.parameter_count) - 1,
                    )?;
                    e.registration.ty(last.type_index)
                };
                (p.name, declared)
            };
            out.push(if is_field { 0x53 } else { 0x54 });
            let declared_type = declared_value_type(e, &declared, &typed.ty);
            e.field_or_prop_type(&declared_type, &mut out);
            ser_string(Some(name), &mut out);
            e.encode(&declared, &typed, &mut out);
        }
    }
    Some(out)
}

/// The FieldOrPropType of a named argument's declared type.
fn declared_value_type(e: &Emitter, declared: &Ty, actual: &ValueType) -> ValueType {
    match declared {
        Ty::Primitive(k) => ValueType::Kind(*k),
        Ty::SzArray(inner) => ValueType::Array(Box::new(declared_value_type(
            e,
            inner,
            &ValueType::Kind(kind::OBJECT),
        ))),
        Ty::Def {
            def,
            value_type: true,
        } => {
            let is_enum = e.metadata.type_def(*def).is_some_and(|d| d.is_enum());
            if is_enum {
                let underlying = match e
                    .metadata
                    .type_def(*def)
                    .map(|d| e.registration.ty(d.element_type))
                {
                    Some(Ty::Primitive(u)) => u,
                    _ => kind::I4,
                };
                ValueType::Enum(declared.clone(), underlying)
            } else {
                actual.clone()
            }
        }
        Ty::Def { def, .. } => {
            let d = e.metadata.type_def(*def);
            if d.is_some_and(|d| d.namespace == "System" && d.name == "Type") {
                ValueType::Type
            } else {
                actual.clone()
            }
        }
        _ => actual.clone(),
    }
}

/// Metadata & registration info cached per attribute `TypeDef` for pre-v29 recovery.
struct AttrTypeInfo {
    parameterless_ctor: Option<u32>,
    /// Native VA -> `Some(method_idx)` when unique on this type, `None` when
    /// multiple `.ctor` overloads on this type folded to the same VA.
    ctors_by_va: HashMap<u64, Option<u32>>,
    /// Native VA -> `Some((prop_name, prop_ty))` for public non-static 1-arg
    /// property setters on this attribute type or its base classes.
    prop_setters_by_va: HashMap<u64, Option<(String, Ty)>>,
    /// Object byte offset -> `(field_name, field_ty)` for public writable
    /// non-static instance fields on this attribute type or its base classes.
    fields_by_offset: HashMap<i32, (String, Ty)>,
}

struct PreV29Context {
    get_type_from_handle_va: Option<u64>,
    attr_cache: HashMap<u32, AttrTypeInfo>,
}

impl PreV29Context {
    fn new(e: &Emitter) -> Self {
        let get_type_from_handle_va = e
            .layout
            .by_name
            .get(&("System".to_string(), "Type".to_string()))
            .and_then(|&type_def| {
                let (img_idx, _) = e.layout.types[type_def as usize];
                let img = e.metadata.image(img_idx)?;
                let td = e.metadata.type_def(type_def)?;
                for m in 0..u32::from(td.method_count) {
                    let method = e.metadata.method(td.method_start + m)?;
                    if method.name == "GetTypeFromHandle"
                        && method.flags & 0x10 != 0
                        && method.parameter_count == 1
                        && let Some(va) = e.registration.method_pointer(img.name, method.token)
                    {
                        return Some(va);
                    }
                }
                None
            });
        Self {
            get_type_from_handle_va,
            attr_cache: HashMap::default(),
        }
    }

    fn ensure_attr(&mut self, e: &Emitter, attr_def: u32) {
        if self.attr_cache.contains_key(&attr_def) {
            return;
        }
        let mut parameterless_ctor: Option<(u32, bool)> = None;
        let mut ctors_by_va: HashMap<u64, Option<u32>> = HashMap::default();
        let mut prop_setters_by_va: HashMap<u64, Option<(String, Ty)>> = HashMap::default();
        let mut fields_by_offset: HashMap<i32, (String, Ty)> = HashMap::default();

        if let Some(td) = e.metadata.type_def(attr_def) {
            let attr_img_name = e
                .layout
                .types
                .get(attr_def as usize)
                .and_then(|&(img, _)| e.metadata.image(img))
                .map(|im| im.name);
            for m in 0..u32::from(td.method_count) {
                let method_idx = td.method_start + m;
                let Some(method) = e.metadata.method(method_idx) else {
                    continue;
                };
                if method.name != ".ctor" || method.flags & 0x10 != 0 {
                    continue;
                }
                let is_public = method.flags & 7 == 6;
                if method.parameter_count == 0
                    && parameterless_ctor.is_none_or(|(_, pub_cur)| !pub_cur && is_public)
                {
                    parameterless_ctor = Some((method_idx, is_public));
                }
                if let Some(img_name) = attr_img_name
                    && let Some(va) = e.registration.method_pointer(img_name, method.token)
                {
                    ctors_by_va
                        .entry(va)
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some(method_idx));
                }
            }
        }

        // Walk inheritance chain for public writable instance fields & property setters.
        let mut cur = Some(attr_def);
        let mut visited = HashSet::default();
        for _ in 0..16 {
            let Some(td_idx) = cur else {
                break;
            };
            if !visited.insert(td_idx) {
                break;
            }
            let Some(td) = e.metadata.type_def(td_idx) else {
                break;
            };
            if td.namespace == "System" && matches!(td.name, "Attribute" | "Object") {
                break;
            }
            let img_name = e
                .layout
                .types
                .get(td_idx as usize)
                .and_then(|&(img, _)| e.metadata.image(img))
                .map(|im| im.name);
            for f in 0..u32::from(td.field_count) {
                let Some(field) = e.metadata.field(td.field_start + f) else {
                    continue;
                };
                let type_use = e.registration.type_use(field.type_index);
                // Public (6), non-static (0x10), non-initonly (0x20), non-literal (0x40).
                if type_use.attrs & 7 == 6
                    && type_use.attrs & 0x70 == 0
                    && let Some(off) = e.registration.field_offset(td_idx, f)
                {
                    fields_by_offset
                        .entry(off)
                        .or_insert_with(|| (field.name.to_string(), type_use.ty));
                }
            }
            if let Some(img_name) = img_name {
                for p in 0..u32::from(td.property_count) {
                    let Some(prop) = e.metadata.property(td.property_start + p) else {
                        continue;
                    };
                    if prop.set == NONE || prop.set >= u32::from(td.method_count) {
                        continue;
                    }
                    let setter_idx = td.method_start + prop.set;
                    let Some(setter) = e.metadata.method(setter_idx) else {
                        continue;
                    };
                    if setter.flags & 7 != 6
                        || setter.flags & 0x10 != 0
                        || setter.parameter_count != 1
                    {
                        continue;
                    }
                    let Some(param) = e.metadata.parameter(setter.parameter_start) else {
                        continue;
                    };
                    let prop_ty = e.registration.ty(param.type_index);
                    if let Some(va) = e.registration.method_pointer(img_name, setter.token) {
                        let name = prop.name.to_string();
                        prop_setters_by_va
                            .entry(va)
                            .and_modify(|slot| {
                                if slot.as_ref().is_some_and(|(n, _)| n != &name) {
                                    *slot = None;
                                }
                            })
                            .or_insert(Some((name, prop_ty)));
                    }
                }
            }
            cur = if td.parent != NONE {
                match e.registration.ty(td.parent) {
                    Ty::Def { def, .. } => Some(def),
                    _ => None,
                }
            } else {
                None
            };
        }

        self.attr_cache.insert(
            attr_def,
            AttrTypeInfo {
                parameterless_ctor: parameterless_ctor.map(|(m, _)| m),
                ctors_by_va,
                prop_setters_by_va,
                fields_by_offset,
            },
        );
    }
}

fn write_pre_v29(e: &mut Emitter, image: &MetaImage, owners: &[Owner]) -> Result<()> {
    let mut ctx = PreV29Context::new(e);
    let mut seen_parents = HashSet::default();
    // Generator decoding assumes AArch64 instructions; on 32-bit ARM fall back
    // cleanly to parameterless constructors from `attributesInfo`/`attributeTypes`.
    let decode_generators = !e.registration.image.is_32bit();
    for owner in owners {
        if !seen_parents.insert(owner.parent) {
            continue;
        }
        let Some((gen_index, type_indices)) =
            e.metadata
                .attribute_types(image, owner.original_token, owner.custom_attribute_index)
        else {
            continue;
        };
        let attr_defs: Vec<Option<u32>> = type_indices
            .iter()
            .map(|&ti| match e.registration.ty(ti) {
                Ty::Def { def, .. } => {
                    ctx.ensure_attr(e, def);
                    Some(def)
                }
                _ => None,
            })
            .collect();
        let decoded = decode_generators
            .then(|| {
                e.registration
                    .custom_attribute_generator(image.name, gen_index)
                    .map(|gen_va| decode_generator(e, &ctx, gen_va, &attr_defs))
            })
            .flatten();

        for (i, attr_def) in attr_defs.iter().enumerate() {
            let Some(def) = *attr_def else {
                continue;
            };
            let Some(info) = ctx.attr_cache.get(&def) else {
                continue;
            };
            let resolved = decoded.as_ref().and_then(|list| list.get(i));
            let emitted = match resolved {
                Some(DecodedAttr {
                    ctor: Some((ctor, fixed_args)),
                    ctor_failed: false,
                    named_fields,
                    named_props,
                    ..
                }) => build_pre_v29_blob(e, *ctor, fixed_args, named_fields, named_props)
                    .map(|blob| (*ctor, blob)),
                Some(DecodedAttr {
                    ctor: None,
                    ctor_failed: false,
                    saw_non_public_store: false,
                    named_fields,
                    named_props,
                }) if (!named_fields.is_empty() || !named_props.is_empty()) => {
                    info.parameterless_ctor.and_then(|ctor| {
                        build_pre_v29_blob(e, ctor, &[], named_fields, named_props)
                            .map(|blob| (ctor, blob))
                    })
                }
                _ => None,
            };
            let (ctor, blob) = match emitted {
                Some(pair) => pair,
                None => {
                    // Fallback: emit parameterless `.ctor()` cleanly if available;
                    // never invent arguments for a parameterized constructor.
                    let Some(ctor) = info.parameterless_ctor else {
                        continue;
                    };
                    (ctor, vec![0x01, 0x00, 0x00, 0x00])
                }
            };
            let ctor_token = e.method_ref(ctor, None);
            let value = e.builder.blob(&blob);
            e.builder.add(
                TableId::CustomAttribute,
                &[owner.parent.0, ctor_token.0, value],
            );
        }
    }
    Ok(())
}

fn build_pre_v29_blob(
    e: &Emitter,
    ctor: u32,
    fixed_args: &[Typed],
    named_fields: &[(String, Ty, Typed)],
    named_props: &[(String, Ty, Typed)],
) -> Option<Vec<u8>> {
    let method = e.metadata.method(ctor)?;
    if fixed_args.len() != usize::from(method.parameter_count) {
        return None;
    }
    let mut out = vec![0x01, 0x00];
    for (p, typed) in fixed_args.iter().enumerate() {
        let param = e.metadata.parameter(method.parameter_start + p as u32)?;
        let declared = e.registration.ty(param.type_index);
        e.encode(&declared, typed, &mut out);
    }
    let named_count = u16::try_from(named_fields.len() + named_props.len()).ok()?;
    out.extend_from_slice(&named_count.to_le_bytes());
    for (name, declared, typed) in named_fields {
        out.push(0x53);
        let declared_type = declared_value_type(e, declared, &typed.ty);
        e.field_or_prop_type(&declared_type, &mut out);
        ser_string(Some(name), &mut out);
        e.encode(declared, typed, &mut out);
    }
    for (name, declared, typed) in named_props {
        out.push(0x54);
        let declared_type = declared_value_type(e, declared, &typed.ty);
        e.field_or_prop_type(&declared_type, &mut out);
        ser_string(Some(name), &mut out);
        e.encode(declared, typed, &mut out);
    }
    Some(out)
}

#[derive(Default)]
struct DecodedAttr {
    ctor: Option<(u32, Vec<Typed>)>,
    ctor_failed: bool,
    saw_non_public_store: bool,
    named_fields: Vec<(String, Ty, Typed)>,
    named_props: Vec<(String, Ty, Typed)>,
}

#[derive(Clone, Debug, PartialEq)]
enum RegVal {
    Unknown,
    Imm(u64),
    CachePtr,
    AttrArrayPtr(i64),
    AttrObj(usize, i32),
    Alloc(usize, i32),
    StackPtr(i64),
    Addr(u64),
    Usage(u8, u32),
    TypeObj(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    AttrObj(usize),
    Alloc(usize),
}

enum GenEvent {
    MemberCall {
        target: Target,
        callee: u64,
        int_args: Box<[RegVal; 7]>,
        fp_args: Box<[RegVal; 8]>,
    },
    FieldStore {
        target: Target,
        offset: i32,
        size: u32,
        val: RegVal,
    },
}

fn usage_at_slot(e: &Emitter, global: u64) -> Option<(u8, u32)> {
    if e.metadata.version < 27 {
        e.registration.usage_at(global)
    } else {
        let raw = e.registration.image.u64_at(global)?;
        if raw & 1 == 0 || raw >> 32 != 0 {
            return None;
        }
        Some((((raw >> 29) & 7) as u8, ((raw & 0x1fff_fffe) >> 1) as u32))
    }
}

fn declared_storage_size(e: &Emitter, declared: &Ty) -> Option<u32> {
    match declared {
        Ty::Primitive(k) => match *k {
            kind::BOOLEAN | kind::I1 | kind::U1 => Some(1),
            kind::CHAR | kind::I2 | kind::U2 => Some(2),
            kind::I4 | kind::U4 | kind::R4 => Some(4),
            kind::I8 | kind::U8 | kind::R8 | kind::STRING | kind::OBJECT => Some(8),
            _ => None,
        },
        Ty::Def {
            def,
            value_type: true,
        } => {
            let d = e.metadata.type_def(*def)?;
            if !d.is_enum() {
                return None;
            }
            declared_storage_size(e, &e.registration.ty(d.element_type))
        }
        Ty::Def {
            def,
            value_type: false,
        } => {
            let d = e.metadata.type_def(*def)?;
            (d.namespace == "System" && d.name == "Type").then_some(8)
        }
        Ty::SzArray(_) => Some(8),
        _ => None,
    }
}

fn reg_to_typed(e: &Emitter, declared: &Ty, val: &RegVal) -> Option<Typed> {
    match declared {
        Ty::Primitive(k) => match *k {
            kind::BOOLEAN => match *val {
                RegVal::Imm(v) => Some(Typed {
                    ty: ValueType::Kind(kind::BOOLEAN),
                    value: Value::Raw(vec![u8::from((v & 0xff) != 0)]),
                }),
                _ => None,
            },
            kind::I1 | kind::U1 => match *val {
                RegVal::Imm(v) => Some(Typed {
                    ty: ValueType::Kind(*k),
                    value: Value::Raw(vec![v as u8]),
                }),
                _ => None,
            },
            kind::CHAR | kind::I2 | kind::U2 => match *val {
                RegVal::Imm(v) => Some(Typed {
                    ty: ValueType::Kind(*k),
                    value: Value::Raw((v as u16).to_le_bytes().to_vec()),
                }),
                _ => None,
            },
            kind::I4 | kind::U4 | kind::R4 => match *val {
                RegVal::Imm(v) => Some(Typed {
                    ty: ValueType::Kind(*k),
                    value: Value::Raw((v as u32).to_le_bytes().to_vec()),
                }),
                _ => None,
            },
            kind::I8 | kind::U8 | kind::R8 => match *val {
                RegVal::Imm(v) => Some(Typed {
                    ty: ValueType::Kind(*k),
                    value: Value::Raw(v.to_le_bytes().to_vec()),
                }),
                _ => None,
            },
            kind::STRING => match val {
                RegVal::Imm(0) => Some(Typed {
                    ty: ValueType::Kind(kind::STRING),
                    value: Value::String(None),
                }),
                RegVal::Usage(5, idx) => {
                    let s = e.metadata.string_literal(*idx)?;
                    Some(Typed {
                        ty: ValueType::Kind(kind::STRING),
                        value: Value::String(Some(s.to_string())),
                    })
                }
                _ => None,
            },
            kind::OBJECT => match val {
                RegVal::Imm(0) => Some(Typed {
                    ty: ValueType::Kind(kind::OBJECT),
                    value: Value::Null,
                }),
                RegVal::Usage(5, idx) => {
                    let s = e.metadata.string_literal(*idx)?;
                    Some(Typed {
                        ty: ValueType::Kind(kind::STRING),
                        value: Value::String(Some(s.to_string())),
                    })
                }
                RegVal::TypeObj(ty_idx) => Some(Typed {
                    ty: ValueType::Type,
                    value: Value::Type(Some(e.registration.ty(*ty_idx))),
                }),
                _ => None,
            },
            _ => None,
        },
        Ty::Def {
            def,
            value_type: true,
        } => {
            let d = e.metadata.type_def(*def)?;
            if !d.is_enum() {
                return None;
            }
            let Ty::Primitive(u) = e.registration.ty(d.element_type) else {
                return None;
            };
            let RegVal::Imm(v) = *val else {
                return None;
            };
            let bytes = match u {
                kind::I1 | kind::U1 => vec![v as u8],
                kind::I2 | kind::U2 => (v as u16).to_le_bytes().to_vec(),
                kind::I4 | kind::U4 => (v as u32).to_le_bytes().to_vec(),
                kind::I8 | kind::U8 => v.to_le_bytes().to_vec(),
                _ => return None,
            };
            Some(Typed {
                ty: ValueType::Enum(declared.clone(), u),
                value: Value::Raw(bytes),
            })
        }
        Ty::Def {
            def,
            value_type: false,
        } => {
            let d = e.metadata.type_def(*def)?;
            if d.namespace != "System" || d.name != "Type" {
                return None;
            }
            match val {
                RegVal::Imm(0) => Some(Typed {
                    ty: ValueType::Type,
                    value: Value::Type(None),
                }),
                RegVal::TypeObj(ty_idx) => Some(Typed {
                    ty: ValueType::Type,
                    value: Value::Type(Some(e.registration.ty(*ty_idx))),
                }),
                _ => None,
            }
        }
        Ty::SzArray(inner) => match val {
            RegVal::Imm(0) => {
                let elem = declared_value_type(e, inner, &ValueType::Kind(kind::OBJECT));
                Some(Typed {
                    ty: ValueType::Array(Box::new(elem.clone())),
                    value: Value::Array(None, Box::new(elem)),
                })
            }
            _ => None,
        },
        _ => None,
    }
}

fn decode_bitmask(sf: u32, n: u32, imms: u32, immr: u32) -> Option<u64> {
    if sf == 0 && n != 0 {
        return None;
    }
    let len = 31 - ((n << 6) | (!imms & 0x3f)).leading_zeros();
    if len < 1 {
        return None;
    }
    let levels = (1u32 << len) - 1;
    let s = imms & levels;
    if s == levels {
        return None;
    }
    let r = immr & levels;
    let esize = 1u32 << len;
    let welem = if s + 1 == 64 {
        u64::MAX
    } else {
        (1u64 << (s + 1)) - 1
    };
    let rot = if r == 0 {
        welem
    } else {
        let mask = if esize == 64 {
            u64::MAX
        } else {
            (1u64 << esize) - 1
        };
        ((welem >> r) | (welem << (esize - r))) & mask
    };
    let mut val = rot;
    let mut width = esize;
    while width < 64 {
        val |= val << width;
        width *= 2;
    }
    if sf == 0 {
        val &= u64::from(u32::MAX);
    }
    Some(val)
}

fn expand_fp_imm32(imm8: u8) -> u64 {
    let sign = u32::from((imm8 >> 7) & 1);
    let b6 = (imm8 >> 6) & 1;
    let exp_low = u32::from((imm8 >> 4) & 3);
    let frac = u32::from(imm8 & 0xf);
    let exp = (u32::from(b6 ^ 1) << 7) | (if b6 != 0 { 0x1f << 2 } else { 0 }) | exp_low;
    u64::from((sign << 31) | (exp << 23) | (frac << 19))
}

fn expand_fp_imm64(imm8: u8) -> u64 {
    let sign = u64::from((imm8 >> 7) & 1);
    let b6 = (imm8 >> 6) & 1;
    let exp_low = u64::from((imm8 >> 4) & 3);
    let frac = u64::from(imm8 & 0xf);
    let exp = (u64::from(b6 ^ 1) << 10) | (if b6 != 0 { 0xff << 2 } else { 0 }) | exp_low;
    (sign << 63) | (exp << 52) | (frac << 48)
}

fn decode_generator(
    e: &Emitter,
    ctx: &PreV29Context,
    gen_va: u64,
    attr_defs: &[Option<u32>],
) -> Vec<DecodedAttr> {
    let mut out: Vec<DecodedAttr> = (0..attr_defs.len())
        .map(|_| DecodedAttr::default())
        .collect();
    let img = e.registration.image;
    let Some(code_end) = img.code_end(gen_va) else {
        return out;
    };

    // All candidate .ctor and property setter VAs for attributes on this target.
    let mut known_member_vas = HashSet::default();
    for def in attr_defs.iter().flatten() {
        if let Some(info) = ctx.attr_cache.get(def) {
            known_member_vas.extend(info.ctors_by_va.keys().copied());
            known_member_vas.extend(info.prop_setters_by_va.keys().copied());
        }
    }

    let mut x: [RegVal; 31] = std::array::from_fn(|_| RegVal::Unknown);
    let mut v: [RegVal; 32] = std::array::from_fn(|_| RegVal::Unknown);
    x[0] = RegVal::CachePtr;
    let mut sp_offset: i64 = 0;
    let mut stack: HashMap<i64, RegVal> = HashMap::default();
    let mut next_alloc: usize = 0;
    let mut alloc_to_attr: HashMap<usize, usize> = HashMap::default();
    let mut events: Vec<GenEvent> = Vec::new();

    let clobber_caller_saved = |x: &mut [RegVal; 31], v: &mut [RegVal; 32]| {
        for r in x.iter_mut().take(19) {
            *r = RegVal::Unknown;
        }
        for r in v.iter_mut().take(8) {
            *r = RegVal::Unknown;
        }
        for r in v.iter_mut().skip(16) {
            *r = RegVal::Unknown;
        }
    };
    let read_gpr = |x: &[RegVal; 31], r: usize| -> RegVal {
        if r == 31 {
            RegVal::Imm(0)
        } else {
            x[r].clone()
        }
    };
    let write_gpr = |x: &mut [RegVal; 31], r: usize, val: RegVal| {
        if r < 31 {
            x[r] = val;
        }
    };
    let has_member_call_in = |start: u64, end: u64| -> bool {
        let mut p = start;
        while p < end && p + 4 <= code_end {
            if let Some(w) = img.u32_at(p)
                && w & 0xfc00_0000 == 0x9400_0000
            {
                let imm26 = ((w & 0x03ff_ffff) as i32) << 6 >> 6;
                let t = p.wrapping_add((i64::from(imm26) * 4) as u64);
                if known_member_vas.contains(&t) {
                    return true;
                }
            }
            p += 4;
        }
        false
    };

    let record_call =
        |events: &mut Vec<GenEvent>, x: &[RegVal; 31], v: &[RegVal; 32], callee: u64| {
            let target = match x[0] {
                RegVal::AttrObj(idx, 0) => Some(Target::AttrObj(idx)),
                RegVal::Alloc(id, 0) => Some(Target::Alloc(id)),
                _ => None,
            };
            if let Some(target) = target {
                events.push(GenEvent::MemberCall {
                    target,
                    callee,
                    int_args: Box::new(std::array::from_fn(|i| x[i + 1].clone())),
                    fp_args: Box::new(std::array::from_fn(|i| v[i].clone())),
                });
            }
        };

    let record_store = |events: &mut Vec<GenEvent>,
                        alloc_to_attr: &mut HashMap<usize, usize>,
                        stack: &mut HashMap<i64, RegVal>,
                        base: &RegVal,
                        off: i64,
                        size: u32,
                        val: RegVal| {
        match *base {
            RegVal::StackPtr(sp_off) => {
                stack.insert(sp_off + off, val);
            }
            RegVal::AttrArrayPtr(arr_off) => {
                let total = arr_off + off;
                if size == 8
                    && total >= 0
                    && total % 8 == 0
                    && let RegVal::Alloc(id, 0) = val
                {
                    alloc_to_attr.insert(id, (total / 8) as usize);
                }
            }
            RegVal::AttrObj(idx, obj_off) => {
                if let Ok(field_off) = i32::try_from(i64::from(obj_off) + off) {
                    events.push(GenEvent::FieldStore {
                        target: Target::AttrObj(idx),
                        offset: field_off,
                        size,
                        val,
                    });
                }
            }
            RegVal::Alloc(id, obj_off) => {
                if let Ok(field_off) = i32::try_from(i64::from(obj_off) + off) {
                    events.push(GenEvent::FieldStore {
                        target: Target::Alloc(id),
                        offset: field_off,
                        size,
                        val,
                    });
                }
            }
            _ => {}
        }
    };

    let resolve_load =
        |stack: &HashMap<i64, RegVal>, base: &RegVal, off: i64, size: u32| -> RegVal {
            match *base {
                RegVal::StackPtr(sp_off) => stack
                    .get(&(sp_off + off))
                    .cloned()
                    .unwrap_or(RegVal::Unknown),
                RegVal::CachePtr if size == 8 && off == 8 => RegVal::AttrArrayPtr(0),
                RegVal::AttrArrayPtr(arr_off) => {
                    let total = arr_off + off;
                    if size == 8 && total >= 0 && total % 8 == 0 {
                        RegVal::AttrObj((total / 8) as usize, 0)
                    } else {
                        RegVal::Unknown
                    }
                }
                RegVal::Addr(va) => {
                    let slot = va.wrapping_add(off as u64);
                    if size == 8
                        && let Some((k, idx)) = usage_at_slot(e, slot)
                    {
                        return RegVal::Usage(k, idx);
                    }
                    if img.is_readonly(slot, u64::from(size)) {
                        match size {
                            4 => img
                                .u32_at(slot)
                                .map_or(RegVal::Unknown, |w| RegVal::Imm(u64::from(w))),
                            8 => img.u64_at(slot).map_or(RegVal::Unknown, RegVal::Imm),
                            _ => RegVal::Unknown,
                        }
                    } else {
                        RegVal::Unknown
                    }
                }
                _ => RegVal::Unknown,
            }
        };

    let mut pc = gen_va;
    for _ in 0..256 {
        if pc < gen_va || pc + 4 > code_end {
            break;
        }
        let Some(w) = img.u32_at(pc) else {
            break;
        };
        let next_pc = pc + 4;

        // RET / BR
        if w & 0xffff_fc1f == 0xd65f_0000 || w & 0xffff_fc1f == 0xd61f_0000 {
            break;
        }
        // BLR
        if w & 0xffff_fc1f == 0xd63f_0000 {
            clobber_caller_saved(&mut x, &mut v);
            pc = next_pc;
            continue;
        }
        // BL imm26
        if w & 0xfc00_0000 == 0x9400_0000 {
            let imm26 = ((w & 0x03ff_ffff) as i32) << 6 >> 6;
            let callee = pc.wrapping_add((i64::from(imm26) * 4) as u64);
            let is_known_member = known_member_vas.contains(&callee);
            if is_known_member {
                record_call(&mut events, &x, &v, callee);
                clobber_caller_saved(&mut x, &mut v);
            } else {
                let x0 = x[0].clone();
                clobber_caller_saved(&mut x, &mut v);
                if Some(callee) == ctx.get_type_from_handle_va {
                    if let RegVal::Usage(1 | 2, ty_idx) = x0 {
                        x[0] = RegVal::TypeObj(ty_idx);
                    }
                } else if let RegVal::Usage(2, ty_idx) = x0 {
                    // `Il2CppType*` (usage kind 2) passed to `il2cpp_codegen_type_get_object`
                    // or a wrapper around `Type::GetTypeFromHandle`.
                    x[0] = RegVal::TypeObj(ty_idx);
                } else if let RegVal::Addr(slot) = x0
                    && let Some((k, idx)) = usage_at_slot(e, slot)
                {
                    // `il2cpp_codegen_initialize_runtime_metadata_inline(&slot)`.
                    x[0] = RegVal::Usage(k, idx);
                } else if let RegVal::Usage(1, _) = x0 {
                    // `il2cpp_codegen_object_new(klass)`.
                    let id = next_alloc;
                    next_alloc += 1;
                    x[0] = RegVal::Alloc(id, 0);
                }
            }
            pc = next_pc;
            continue;
        }
        // B imm26
        if w & 0xfc00_0000 == 0x1400_0000 {
            let imm26 = ((w & 0x03ff_ffff) as i32) << 6 >> 6;
            let target = pc.wrapping_add((i64::from(imm26) * 4) as u64);
            if known_member_vas.contains(&target) {
                record_call(&mut events, &x, &v, target);
                break;
            }
            if target > pc && target - pc <= 128 {
                pc = target;
                continue;
            }
            break;
        }
        // CBZ / CBNZ
        if w & 0x7e00_0000 == 0x3400_0000 {
            let is_nz = (w >> 24) & 1 != 0;
            let imm19 = (((w >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            let target = pc.wrapping_add((i64::from(imm19) * 4) as u64);
            if target <= pc {
                break;
            }
            if is_nz && target - pc <= 128 && !has_member_call_in(next_pc, target) {
                pc = target;
            } else {
                pc = next_pc;
            }
            continue;
        }
        // TBZ / TBNZ
        if w & 0x7e00_0000 == 0x3600_0000 {
            let is_nz = (w >> 24) & 1 != 0;
            let imm14 = (((w >> 5) & 0x3fff) as i32) << 18 >> 18;
            let target = pc.wrapping_add((i64::from(imm14) * 4) as u64);
            if target <= pc {
                break;
            }
            if is_nz && target - pc <= 128 && !has_member_call_in(next_pc, target) {
                pc = target;
            } else {
                pc = next_pc;
            }
            continue;
        }
        // B.cond
        if w & 0xff00_0010 == 0x5400_0000 {
            let cond = w & 0xf;
            let imm19 = (((w >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            let target = pc.wrapping_add((i64::from(imm19) * 4) as u64);
            if target <= pc {
                break;
            }
            if cond == 1 && target - pc <= 128 && !has_member_call_in(next_pc, target) {
                pc = target;
            } else if cond == 0 || cond == 1 {
                pc = next_pc;
            } else {
                break;
            }
            continue;
        }

        let rd = (w & 0x1f) as usize;
        let rn = ((w >> 5) & 0x1f) as usize;

        // ADRP / ADR
        if w & 0x9f00_0000 == 0x9000_0000 || w & 0x9f00_0000 == 0x1000_0000 {
            let is_adrp = w & 0x8000_0000 != 0;
            let immlo = (w >> 29) & 3;
            let immhi = (w >> 5) & 0x7_ffff;
            let imm21 = (((immhi << 2) | immlo) as i32) << 11 >> 11;
            let addr = if is_adrp {
                (pc & !0xfff).wrapping_add((i64::from(imm21) << 12) as u64)
            } else {
                pc.wrapping_add(i64::from(imm21) as u64)
            };
            write_gpr(&mut x, rd, RegVal::Addr(addr));
            pc = next_pc;
            continue;
        }
        // MOVZ / MOVN / MOVK
        if w & 0x1f80_0000 == 0x1280_0000 {
            let sf = (w >> 31) & 1;
            let opc = (w >> 29) & 3;
            let hw = (w >> 21) & 3;
            if sf == 0 && hw >= 2 {
                write_gpr(&mut x, rd, RegVal::Unknown);
            } else {
                let shift = hw * 16;
                let imm16 = u64::from((w >> 5) & 0xffff);
                let mask = if sf == 1 {
                    u64::MAX
                } else {
                    u64::from(u32::MAX)
                };
                let val = match opc {
                    2 => RegVal::Imm((imm16 << shift) & mask),  // MOVZ
                    0 => RegVal::Imm(!(imm16 << shift) & mask), // MOVN
                    3 => match read_gpr(&x, rd) {
                        RegVal::Imm(cur) => {
                            let cleared = cur & !(0xffffu64 << shift);
                            RegVal::Imm((cleared | (imm16 << shift)) & mask)
                        }
                        _ => RegVal::Unknown,
                    }, // MOVK
                    _ => RegVal::Unknown,
                };
                write_gpr(&mut x, rd, val);
            }
            pc = next_pc;
            continue;
        }
        // ORR (immediate) — includes `mov wd/xd, #bitmask_imm`
        if w & 0x7f80_0000 == 0x3200_0000 {
            let sf = (w >> 31) & 1;
            let n = (w >> 22) & 1;
            let immr = (w >> 16) & 0x3f;
            let imms = (w >> 10) & 0x3f;
            if let Some(imm) = decode_bitmask(sf, n, imms, immr) {
                let res = if rn == 31 {
                    RegVal::Imm(imm)
                } else if let RegVal::Imm(cur) = x[rn] {
                    let mask = if sf == 1 {
                        u64::MAX
                    } else {
                        u64::from(u32::MAX)
                    };
                    RegVal::Imm((cur | imm) & mask)
                } else {
                    RegVal::Unknown
                };
                write_gpr(&mut x, rd, res);
            } else {
                write_gpr(&mut x, rd, RegVal::Unknown);
            }
            pc = next_pc;
            continue;
        }
        // ORR (shifted register) with shift=0, N=0, imm6=0, rn=31 -> MOV rd, rm
        if w & 0x7fe0_fc00 == 0x2a00_0000 && rn == 31 {
            let sf = (w >> 31) & 1;
            let rm = ((w >> 16) & 0x1f) as usize;
            let src = read_gpr(&x, rm);
            let res = if sf == 0 {
                match src {
                    RegVal::Imm(v) => RegVal::Imm(v & u64::from(u32::MAX)),
                    _ => RegVal::Unknown,
                }
            } else {
                src
            };
            write_gpr(&mut x, rd, res);
            pc = next_pc;
            continue;
        }
        // ADD / SUB (immediate), non-flag-setting (S = 0)
        if w & 0x3f80_0000 == 0x1100_0000 {
            let sf = (w >> 31) & 1;
            let is_sub = (w >> 30) & 1 != 0;
            let shift = (w >> 22) & 1;
            let imm = u64::from((w >> 10) & 0xfff) << (shift * 12);
            let delta = if is_sub { -(imm as i64) } else { imm as i64 };
            if rd == 31 && rn == 31 {
                sp_offset += delta;
            } else if rd < 31 {
                let base = if rn == 31 {
                    RegVal::StackPtr(sp_offset)
                } else {
                    x[rn].clone()
                };
                let res = match base {
                    RegVal::StackPtr(s) => RegVal::StackPtr(s + delta),
                    RegVal::Addr(a) => RegVal::Addr(a.wrapping_add(delta as u64)),
                    RegVal::AttrArrayPtr(o) => RegVal::AttrArrayPtr(o + delta),
                    RegVal::AttrObj(idx, o) => i32::try_from(i64::from(o) + delta)
                        .map_or(RegVal::Unknown, |no| RegVal::AttrObj(idx, no)),
                    RegVal::Alloc(id, o) => i32::try_from(i64::from(o) + delta)
                        .map_or(RegVal::Unknown, |no| RegVal::Alloc(id, no)),
                    RegVal::Imm(v) => {
                        let out_v = v.wrapping_add(delta as u64);
                        RegVal::Imm(if sf == 1 {
                            out_v
                        } else {
                            out_v & u64::from(u32::MAX)
                        })
                    }
                    other if delta == 0 && sf == 1 => other,
                    _ => RegVal::Unknown,
                };
                x[rd] = res;
            }
            pc = next_pc;
            continue;
        }
        // FMOV Sd/Dd, #imm8
        if w & 0xffe0_1fe0 == 0x1e20_1000 {
            let imm8 = ((w >> 13) & 0xff) as u8;
            v[rd] = RegVal::Imm(expand_fp_imm32(imm8));
            pc = next_pc;
            continue;
        }
        if w & 0xffe0_1fe0 == 0x1e60_1000 {
            let imm8 = ((w >> 13) & 0xff) as u8;
            v[rd] = RegVal::Imm(expand_fp_imm64(imm8));
            pc = next_pc;
            continue;
        }
        // FMOV Sd, Wn / Dd, Xn
        if w & 0xffff_fc00 == 0x1e27_0000 || w & 0xffff_fc00 == 0x9e67_0000 {
            let is_64 = w & 0x8000_0000 != 0;
            v[rd] = match read_gpr(&x, rn) {
                RegVal::Imm(val) => RegVal::Imm(if is_64 {
                    val
                } else {
                    val & u64::from(u32::MAX)
                }),
                _ => RegVal::Unknown,
            };
            pc = next_pc;
            continue;
        }
        // FMOV Sd, Sn / Dd, Dn
        if w & 0xffbf_fc00 == 0x1e20_4000 {
            v[rd] = v[rn].clone();
            pc = next_pc;
            continue;
        }
        // MOVI Dd/Vd, #0 or EOR Vd, Vn, Vn
        if w & 0xbfff_ffe0 == 0x2f00_e400
            || (w & 0xbfe0_fc00 == 0x2e20_1c00 && rn == ((w >> 16) & 0x1f) as usize)
        {
            v[rd] = RegVal::Imm(0);
            pc = next_pc;
            continue;
        }
        // LDR literal (Wt, Xt, St, Dt)
        if matches!(
            w & 0xff00_0000,
            0x1800_0000 | 0x5800_0000 | 0x1c00_0000 | 0x5c00_0000
        ) {
            let imm19 = (((w >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            let addr = pc.wrapping_add((i64::from(imm19) * 4) as u64);
            let is_fp = (w >> 26) & 1 != 0;
            let is_64 = (w >> 30) & 1 != 0;
            let val = if !is_fp && is_64 {
                if let Some((k, idx)) = usage_at_slot(e, addr) {
                    RegVal::Usage(k, idx)
                } else {
                    img.u64_at(addr).map_or(RegVal::Unknown, RegVal::Imm)
                }
            } else if is_64 {
                img.u64_at(addr).map_or(RegVal::Unknown, RegVal::Imm)
            } else {
                img.u32_at(addr)
                    .map_or(RegVal::Unknown, |u| RegVal::Imm(u64::from(u)))
            };
            if is_fp {
                v[rd] = val;
            } else {
                write_gpr(&mut x, rd, val);
            }
            pc = next_pc;
            continue;
        }
        // LDR (unsigned offset): GPR 64/32/16/8 & FP 64/32
        if let Some((is_fp, size)) = match w & 0xffc0_0000 {
            0xf940_0000 => Some((false, 8u32)),
            0xb940_0000 => Some((false, 4)),
            0x7940_0000 => Some((false, 2)),
            0x3940_0000 => Some((false, 1)),
            0xfd40_0000 => Some((true, 8)),
            0xbd40_0000 => Some((true, 4)),
            _ => None,
        } {
            let off = i64::from((w >> 10) & 0xfff) * i64::from(size);
            let base = if rn == 31 {
                RegVal::StackPtr(sp_offset)
            } else {
                x[rn].clone()
            };
            let val = resolve_load(&stack, &base, off, size);
            if is_fp {
                v[rd] = val;
            } else {
                write_gpr(&mut x, rd, val);
            }
            pc = next_pc;
            continue;
        }
        // STR (unsigned offset): GPR 64/32/16/8 & FP 64/32
        if let Some((is_fp, size)) = match w & 0xffc0_0000 {
            0xf900_0000 => Some((false, 8u32)),
            0xb900_0000 => Some((false, 4)),
            0x7900_0000 => Some((false, 2)),
            0x3900_0000 => Some((false, 1)),
            0xfd00_0000 => Some((true, 8)),
            0xbd00_0000 => Some((true, 4)),
            _ => None,
        } {
            let off = i64::from((w >> 10) & 0xfff) * i64::from(size);
            let base = if rn == 31 {
                RegVal::StackPtr(sp_offset)
            } else {
                x[rn].clone()
            };
            let val = if is_fp {
                v[rd].clone()
            } else {
                read_gpr(&x, rd)
            };
            record_store(
                &mut events,
                &mut alloc_to_attr,
                &mut stack,
                &base,
                off,
                size,
                val,
            );
            pc = next_pc;
            continue;
        }
        // LDUR / STUR (unscaled 9-bit signed offset)
        if w & 0x0020_0c00 == 0
            && let Some((is_load, is_fp, size)) = match w & 0xffc0_0000 {
                0xf840_0000 => Some((true, false, 8u32)),
                0xb840_0000 => Some((true, false, 4)),
                0xfc40_0000 => Some((true, true, 8)),
                0xbc40_0000 => Some((true, true, 4)),
                0xf800_0000 => Some((false, false, 8)),
                0xb800_0000 => Some((false, false, 4)),
                0x7800_0000 => Some((false, false, 2)),
                0x3800_0000 => Some((false, false, 1)),
                0xfc00_0000 => Some((false, true, 8)),
                0xbc00_0000 => Some((false, true, 4)),
                _ => None,
            }
        {
            let simm9 = i64::from((((w >> 12) & 0x1ff) as i32) << 23 >> 23);
            let base = if rn == 31 {
                RegVal::StackPtr(sp_offset)
            } else {
                x[rn].clone()
            };
            if is_load {
                let val = resolve_load(&stack, &base, simm9, size);
                if is_fp {
                    v[rd] = val;
                } else {
                    write_gpr(&mut x, rd, val);
                }
            } else {
                let val = if is_fp {
                    v[rd].clone()
                } else {
                    read_gpr(&x, rd)
                };
                record_store(
                    &mut events,
                    &mut alloc_to_attr,
                    &mut stack,
                    &base,
                    simm9,
                    size,
                    val,
                );
            }
            pc = next_pc;
            continue;
        }
        // STP / LDP (signed offset, pre-index, post-index)
        if let Some((is_load, is_fp, size, mode)) = match w & 0xffc0_0000 {
            0xa900_0000 => Some((false, false, 8u32, 0u8)), // STP X offset
            0xa980_0000 => Some((false, false, 8, 1)),      // STP X pre
            0xa880_0000 => Some((false, false, 8, 2)),      // STP X post
            0xa940_0000 => Some((true, false, 8, 0)),       // LDP X offset
            0xa9c0_0000 => Some((true, false, 8, 1)),       // LDP X pre
            0xa8c0_0000 => Some((true, false, 8, 2)),       // LDP X post
            0x2900_0000 => Some((false, false, 4, 0)),      // STP W offset
            0x6d00_0000 => Some((false, true, 8, 0)),       // STP D offset
            0x2d00_0000 => Some((false, true, 4, 0)),       // STP S offset
            _ => None,
        } {
            let rt2 = ((w >> 10) & 0x1f) as usize;
            let simm7 = i64::from((((w >> 15) & 0x7f) as i32) << 25 >> 25) * i64::from(size);
            if mode == 1 && rn == 31 {
                sp_offset += simm7;
            }
            let base = if rn == 31 {
                RegVal::StackPtr(sp_offset)
            } else {
                x[rn].clone()
            };
            let eff_off = if mode == 0 { simm7 } else { 0 };
            if is_load {
                let v1 = resolve_load(&stack, &base, eff_off, size);
                let v2 = resolve_load(&stack, &base, eff_off + i64::from(size), size);
                if is_fp {
                    v[rd] = v1;
                    v[rt2] = v2;
                } else {
                    write_gpr(&mut x, rd, v1);
                    write_gpr(&mut x, rt2, v2);
                }
            } else {
                let (v1, v2) = if is_fp {
                    (v[rd].clone(), v[rt2].clone())
                } else {
                    (read_gpr(&x, rd), read_gpr(&x, rt2))
                };
                record_store(
                    &mut events,
                    &mut alloc_to_attr,
                    &mut stack,
                    &base,
                    eff_off,
                    size,
                    v1,
                );
                record_store(
                    &mut events,
                    &mut alloc_to_attr,
                    &mut stack,
                    &base,
                    eff_off + i64::from(size),
                    size,
                    v2,
                );
            }
            if mode == 2 && rn == 31 {
                sp_offset += simm7;
            }
            pc = next_pc;
            continue;
        }
        // NOP / hints / barriers / flag-only comparisons (CMP/CMN/TST with rd == 31)
        if w & 0xffff_f01f == 0xd503_201f || w & 0xffff_f000 == 0xd503_3000 || rd == 31 {
            pc = next_pc;
            continue;
        }

        // Unrecognized instruction: conservatively invalidate destination register.
        if (w >> 26) & 1 != 0 && (w >> 28) & 1 != 0 {
            v[rd] = RegVal::Unknown;
        } else {
            write_gpr(&mut x, rd, RegVal::Unknown);
        }
        pc = next_pc;
    }

    // Resolve recorded events against each attribute's metadata.
    for event in events {
        let attr_idx = match &event {
            GenEvent::MemberCall { target, .. } | GenEvent::FieldStore { target, .. } => {
                match *target {
                    Target::AttrObj(idx) => Some(idx),
                    Target::Alloc(id) => alloc_to_attr.get(&id).copied(),
                }
            }
        };
        let Some(idx) = attr_idx else {
            continue;
        };
        let Some(Some(attr_def)) = attr_defs.get(idx).copied() else {
            continue;
        };
        let Some(info) = ctx.attr_cache.get(&attr_def) else {
            continue;
        };
        let slot = &mut out[idx];
        match event {
            GenEvent::MemberCall {
                callee,
                int_args,
                fp_args,
                ..
            } => {
                if let Some(ctor_opt) = info.ctors_by_va.get(&callee) {
                    let Some(ctor) = *ctor_opt else {
                        slot.ctor_failed = true;
                        continue;
                    };
                    if let Some(args) = extract_ctor_args(e, ctor, &int_args, &fp_args) {
                        slot.ctor = Some((ctor, args));
                        slot.ctor_failed = false;
                    } else {
                        slot.ctor_failed = true;
                    }
                } else if let Some(Some((prop_name, prop_ty))) =
                    info.prop_setters_by_va.get(&callee)
                {
                    let raw = if matches!(prop_ty, Ty::Primitive(kind::R4 | kind::R8)) {
                        &fp_args[0]
                    } else {
                        &int_args[0]
                    };
                    if let Some(typed) = reg_to_typed(e, prop_ty, raw) {
                        if let Some(existing) =
                            slot.named_props.iter_mut().find(|(n, _, _)| n == prop_name)
                        {
                            *existing = (prop_name.clone(), prop_ty.clone(), typed);
                        } else {
                            slot.named_props
                                .push((prop_name.clone(), prop_ty.clone(), typed));
                        }
                    }
                }
            }
            GenEvent::FieldStore {
                offset, size, val, ..
            } => {
                if let Some((field_name, field_ty)) = info.fields_by_offset.get(&offset) {
                    if declared_storage_size(e, field_ty) == Some(size)
                        && let Some(typed) = reg_to_typed(e, field_ty, &val)
                    {
                        if let Some(existing) = slot
                            .named_fields
                            .iter_mut()
                            .find(|(n, _, _)| n == field_name)
                        {
                            *existing = (field_name.clone(), field_ty.clone(), typed);
                        } else {
                            slot.named_fields
                                .push((field_name.clone(), field_ty.clone(), typed));
                        }
                    }
                } else {
                    slot.saw_non_public_store = true;
                }
            }
        }
    }

    out
}

fn extract_ctor_args(
    e: &Emitter,
    ctor: u32,
    int_args: &[RegVal; 7],
    fp_args: &[RegVal; 8],
) -> Option<Vec<Typed>> {
    let method = e.metadata.method(ctor)?;
    let mut int_i = 0usize;
    let mut fp_i = 0usize;
    let mut out = Vec::with_capacity(usize::from(method.parameter_count));
    for p in 0..u32::from(method.parameter_count) {
        let param = e.metadata.parameter(method.parameter_start + p)?;
        let declared = e.registration.ty(param.type_index);
        let raw = if matches!(declared, Ty::Primitive(kind::R4 | kind::R8)) {
            let r = fp_args.get(fp_i)?;
            fp_i += 1;
            r
        } else {
            let r = int_args.get(int_i)?;
            int_i += 1;
            r
        };
        out.push(reg_to_typed(e, &declared, raw)?);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::metadata::Layout as MetaLayout;

    const MAGIC: u32 = 0xfab1_1baf;
    const TEXT_VA: u64 = 0x10000;
    const TEXT_OFF: u64 = 0x1000;
    const DATA_VA: u64 = 0x20000;
    const DATA_OFF: u64 = 0x2000;

    fn push16(buf: &mut Vec<u8>, v: u16) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    fn push32(buf: &mut Vec<u8>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    // Minimal AArch64 instruction encoders for generator tests.
    fn insn_ret() -> u32 {
        0xd65f_03c0
    }
    fn insn_movz_w(rd: u32, imm16: u16) -> u32 {
        0x5280_0000 | (u32::from(imm16) << 5) | rd
    }
    fn insn_movn_w(rd: u32, imm16: u16) -> u32 {
        0x1280_0000 | (u32::from(imm16) << 5) | rd
    }
    fn insn_orr_w_imm(rd: u32, rn: u32, immr: u32, imms: u32) -> u32 {
        0x3200_0000 | (immr << 16) | (imms << 10) | (rn << 5) | rd
    }
    fn insn_mov_x(rd: u32, rm: u32) -> u32 {
        0xaa00_03e0 | (rm << 16) | rd
    }
    fn insn_fmov_s_imm(rd: u32, imm8: u8) -> u32 {
        0x1e20_1000 | (u32::from(imm8) << 13) | rd
    }
    fn insn_ldr_x(rt: u32, rn: u32, off: u32) -> u32 {
        assert_eq!(off % 8, 0);
        0xf940_0000 | ((off / 8) << 10) | (rn << 5) | rt
    }
    fn insn_str_x(rt: u32, rn: u32, off: u32) -> u32 {
        assert_eq!(off % 8, 0);
        0xf900_0000 | ((off / 8) << 10) | (rn << 5) | rt
    }
    fn insn_str_w(rt: u32, rn: u32, off: u32) -> u32 {
        assert_eq!(off % 4, 0);
        0xb900_0000 | ((off / 4) << 10) | (rn << 5) | rt
    }
    fn insn_stp_x_pre(rt1: u32, rt2: u32, rn: u32, off: i32) -> u32 {
        assert_eq!(off % 8, 0);
        let imm7 = ((off / 8) as u32) & 0x7f;
        0xa980_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1
    }
    fn insn_ldp_x_post(rt1: u32, rt2: u32, rn: u32, off: i32) -> u32 {
        assert_eq!(off % 8, 0);
        let imm7 = ((off / 8) as u32) & 0x7f;
        0xa8c0_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1
    }
    fn insn_adrp(rd: u32, pc: u64, target: u64) -> u32 {
        let delta_pages = ((target & !0xfff) as i64 - (pc & !0xfff) as i64) >> 12;
        let imm21 = (delta_pages as u32) & 0x1f_ffff;
        let immlo = imm21 & 3;
        let immhi = (imm21 >> 2) & 0x7_ffff;
        0x9000_0000 | (immlo << 29) | (immhi << 5) | rd
    }
    fn insn_add_x_imm(rd: u32, rn: u32, imm12: u32) -> u32 {
        0x9100_0000 | ((imm12 & 0xfff) << 10) | (rn << 5) | rd
    }
    fn insn_bl(pc: u64, target: u64) -> u32 {
        let imm26 = (((target as i64 - pc as i64) / 4) as u32) & 0x03ff_ffff;
        0x9400_0000 | imm26
    }
    fn insn_b(pc: u64, target: u64) -> u32 {
        let imm26 = (((target as i64 - pc as i64) / 4) as u32) & 0x03ff_ffff;
        0x1400_0000 | imm26
    }
    fn insn_cbnz_w(rt: u32, delta_insns: i32) -> u32 {
        0x3500_0000 | (((delta_insns as u32) & 0x7_ffff) << 5) | rt
    }

    struct MiniElf {
        text: Vec<u8>,
        data: Vec<u8>,
    }

    impl MiniElf {
        fn new() -> Self {
            Self {
                text: Vec::new(),
                data: Vec::new(),
            }
        }

        fn emit_func(&mut self, insns: &[u32]) -> u64 {
            let va = TEXT_VA + self.text.len() as u64;
            for &w in insns {
                self.text.extend_from_slice(&w.to_le_bytes());
            }
            va
        }

        fn next_text_va(&self) -> u64 {
            TEXT_VA + self.text.len() as u64
        }

        fn align_data(&mut self, align: usize) {
            let rem = self.data.len() % align;
            if rem != 0 {
                self.data.resize(self.data.len() + (align - rem), 0);
            }
        }

        fn alloc_cstr(&mut self, s: &str) -> u64 {
            let va = DATA_VA + self.data.len() as u64;
            self.data.extend_from_slice(s.as_bytes());
            self.data.push(0);
            va
        }

        fn alloc_u32s(&mut self, vals: &[u32]) -> u64 {
            self.align_data(4);
            let va = DATA_VA + self.data.len() as u64;
            for &v in vals {
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn alloc_u64s(&mut self, vals: &[u64]) -> u64 {
            self.align_data(8);
            let va = DATA_VA + self.data.len() as u64;
            for &v in vals {
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn finish(self) -> Vec<u8> {
            let text_len = self.text.len().max(0x100) as u64;
            let data_len = self.data.len().max(0x100) as u64;
            let total = DATA_OFF as usize + data_len as usize;
            let mut out = vec![0u8; total];

            out[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
            out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
            out[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
            out[20..24].copy_from_slice(&1u32.to_le_bytes());
            out[0x20..0x28].copy_from_slice(&0x40u64.to_le_bytes());
            out[0x34..0x36].copy_from_slice(&64u16.to_le_bytes());
            out[0x36..0x38].copy_from_slice(&56u16.to_le_bytes());
            out[0x38..0x3a].copy_from_slice(&2u16.to_le_bytes());

            for (i, &(flags, off, va, sz)) in [
                (5u32, TEXT_OFF, TEXT_VA, text_len),
                (6u32, DATA_OFF, DATA_VA, data_len),
            ]
            .iter()
            .enumerate()
            {
                let at = 0x40 + i * 56;
                out[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
                out[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
                out[at + 8..at + 16].copy_from_slice(&off.to_le_bytes());
                out[at + 16..at + 24].copy_from_slice(&va.to_le_bytes());
                out[at + 24..at + 32].copy_from_slice(&va.to_le_bytes());
                out[at + 32..at + 40].copy_from_slice(&sz.to_le_bytes());
                out[at + 40..at + 48].copy_from_slice(&sz.to_le_bytes());
                out[at + 48..at + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }
            out[TEXT_OFF as usize..TEXT_OFF as usize + self.text.len()].copy_from_slice(&self.text);
            out[DATA_OFF as usize..DATA_OFF as usize + self.data.len()].copy_from_slice(&self.data);
            out
        }
    }

    #[test]
    fn arm64_immediate_decoders_match_architecture() {
        // `orr w1, wzr, #1` -> sf=0, n=0, immr=0, imms=0
        assert_eq!(decode_bitmask(0, 0, 0, 0), Some(1));
        // `orr w1, wzr, #0x10` -> sf=0, n=0, immr=28, imms=0
        assert_eq!(decode_bitmask(0, 0, 0, 28), Some(0x10));
        // `orr x1, xzr, #3` -> sf=1, n=1, immr=0, imms=1
        assert_eq!(decode_bitmask(1, 1, 1, 0), Some(3));
        // `fmov s0, #1.5` -> imm8 = 0x78 (sign=0, b6=1, exp_low=3, frac=8 -> 1.5f)
        assert_eq!(f32::from_bits(expand_fp_imm32(0x78) as u32), 1.5f32);
        // `fmov s0, #-2.0` -> imm8 = 0x80
        assert_eq!(f32::from_bits(expand_fp_imm32(0x80) as u32), -2.0f32);
        // `fmov d0, #1.0` -> imm8 = 0x70
        assert_eq!(f64::from_bits(expand_fp_imm64(0x70)), 1.0f64);
    }

    #[derive(Clone, Copy)]
    struct VersionProfile {
        name: &'static str,
        version: u32,
        layout: MetaLayout,
        code_reg_back: Option<u64>,
        has_adjustor_thunks: bool,
        is_v27_2: bool,
    }

    #[test]
    fn recovers_pre_v29_custom_attributes_across_v24_and_v27() {
        let profiles = [
            VersionProfile {
                name: "v24.0",
                version: 24,
                layout: MetaLayout::V24_0,
                code_reg_back: None,
                has_adjustor_thunks: false,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v24.1",
                version: 24,
                layout: MetaLayout::V24_1,
                code_reg_back: None,
                has_adjustor_thunks: false,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v24.2",
                version: 24,
                layout: MetaLayout::V24_2,
                code_reg_back: Some(96),
                has_adjustor_thunks: false,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v24.5",
                version: 24,
                layout: MetaLayout::V24_2,
                code_reg_back: Some(120),
                has_adjustor_thunks: true,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v27.0",
                version: 27,
                layout: MetaLayout::V27,
                code_reg_back: Some(96),
                has_adjustor_thunks: false,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v27.1",
                version: 27,
                layout: MetaLayout::V27,
                code_reg_back: Some(104),
                has_adjustor_thunks: true,
                is_v27_2: false,
            },
            VersionProfile {
                name: "v27.2",
                version: 27,
                layout: MetaLayout::V27,
                code_reg_back: Some(104),
                has_adjustor_thunks: true,
                is_v27_2: true,
            },
        ];

        for profile in profiles {
            let (elf, meta) = build_attr_fixture(profile);
            let written = crate::write_assemblies(&elf, &meta)
                .unwrap_or_else(|e| panic!("{}: write_assemblies failed: {e}", profile.name));
            assert_eq!(written.len(), 1, "{}", profile.name);

            let files = vec![fathom_cil::LoadedFile {
                path: std::path::PathBuf::from(&written[0].name),
                bytes: written[0].bytes.clone(),
            }];
            let universe = fathom_cil::Universe::new(&files);
            let mid = fathom_cil::universe::ModuleId(0);
            let module = universe.module(mid);

            // 1. Assembly attribute [assembly: Marker] (inlined parameterless .ctor)
            let asm_attrs = module
                .relations
                .custom_attributes
                .get(&Token::new(TableId::Assembly, 1));
            assert_eq!(
                asm_attrs.map(Vec::len),
                Some(1),
                "{}: expected 1 assembly CustomAttribute row",
                profile.name
            );

            let (src, _stats) = fathom_csharp::decompile_module(&universe, mid);

            // 2. RichAttribute on Player: fixed args (42, -7, true, (1.5f), "hello", typeof(Player))
            //    + public writable field Extra = 99 + public read-write property Label = "lbl"
            //    (private field _hidden MUST NOT appear!)
            assert!(
                src.contains(
                    "[Rich(42, -7, true, (1.5f), \"hello\", typeof(Player), Extra = 99, Label = \"lbl\")]"
                ),
                "{}: missing decoded Rich attribute args/named members in:\n{src}",
                profile.name
            );
            assert!(
                !src.contains("_hidden ="),
                "{}: private field _hidden must not be emitted as named arg in:\n{src}",
                profile.name
            );
            // 3. Multiple TagAttribute instances on field `hp`: [Tag(10)] and [Tag(20)]
            assert!(
                src.contains("[Tag(10)]") && src.contains("[Tag(20)]"),
                "{}: missing multiple Tag attributes in:\n{src}",
                profile.name
            );
            // 4. Marker on method `Jump` and parameterless fallback [Dual] on parameter `speed`
            assert!(
                src.contains("[Marker]\n        public void Jump([Dual] int speed)"),
                "{}: missing Marker/Dual attributes on Jump/speed in:\n{src}",
                profile.name
            );
            // 5. StrictOnlyAttribute (no parameterless .ctor, unknown arg) MUST be skipped cleanly
            assert!(
                !src.contains("[global::Game.StrictOnly") && !src.contains("[StrictOnly"),
                "{}: StrictOnly with unprovable args must be skipped in:\n{src}",
                profile.name
            );
            // 6. AmbiguousAttribute (two .ctors ICF-folded to same VA, no parameterless .ctor) MUST be skipped
            assert!(
                !src.contains("[global::Game.Ambiguous") && !src.contains("[Ambiguous"),
                "{}: Ambiguous ICF-folded attribute must be skipped in:\n{src}",
                profile.name
            );
        }
    }

    fn build_attr_fixture(profile: VersionProfile) -> (Vec<u8>, Vec<u8>) {
        // Types in single assembly `Assembly-CSharp.dll`:
        //  0: <Module>
        //  1: System.Object
        //  2: System.Attribute : System.Object
        //  3: System.Type : System.Object
        //  4: Game.MarkerAttribute : System.Attribute  (parameterless .ctor())
        //  5: Game.RichAttribute : System.Attribute    (.ctor(int,int,bool,float,string,Type); public int Extra @0x10; private int _hidden @0x18; public string Label { set; })
        //  6: Game.TagAttribute : System.Attribute     (.ctor(int))
        //  7: Game.DualAttribute : System.Attribute    (.ctor(), .ctor(int))
        //  8: Game.StrictOnlyAttribute : System.Attribute (.ctor(int))
        //  9: Game.AmbiguousAttribute : System.Attribute  (.ctor(int), .ctor(uint) ICF-folded!)
        // 10: Game.Player : System.Object
        //      - type attrs: [Rich(42, -7, true, 1.5f, "hello", typeof(Player), Extra = 99, Label = "lbl")]
        //      - field `hp`: [Tag(10), Tag(20)]  (uses alloc+store for #0 and tail-call for #1!)
        //      - method `Jump(int speed)`: [Marker], [StrictOnly(?)] (skipped), [Ambiguous(?)] (skipped)
        //      - param `speed`: [Dual(?)] (falls back to [Dual])
        //  Assembly: [Marker]
        let has_rgctx = matches!(profile.layout, MetaLayout::V24_0 | MetaLayout::V24_1);
        let shift = usize::from(has_rgctx);
        let sections = match profile.layout {
            MetaLayout::V24_0 | MetaLayout::V24_1 => 33,
            MetaLayout::V24_2 => 32,
            _ => 31,
        };
        let header_size = 8 + sections * 8;
        let images_sec = 20 + shift;
        let assemblies_sec = 21 + shift;
        let (attr_info_sec, attr_types_sec) = if profile.version < 27 {
            (26 + shift, 27 + shift)
        } else {
            (24, 25)
        };

        let strings = concat!(
            "\0<Module>\0System\0Object\0Attribute\0Type\0GetTypeFromHandle\0handle\0",
            "Game\0MarkerAttribute\0RichAttribute\0TagAttribute\0DualAttribute\0",
            "StrictOnlyAttribute\0AmbiguousAttribute\0Player\0",
            ".ctor\0a\0b\0flag\0f\0s\0t\0Extra\0_hidden\0Label\0get_Label\0set_Label\0value\0",
            "v\0hp\0Jump\0speed\0Assembly-CSharp.dll\0Assembly-CSharp\0"
        )
        .as_bytes();
        let off = |needle: &[u8]| -> u32 {
            let mut pat = Vec::with_capacity(needle.len() + 2);
            pat.push(0);
            pat.extend_from_slice(needle);
            pat.push(0);
            strings
                .windows(pat.len())
                .position(|w| w == pat.as_slice())
                .unwrap_or_else(|| panic!("missing string {:?}", std::str::from_utf8(needle)))
                as u32
                + 1
        };

        let mut secs: Vec<Vec<u8>> = vec![Vec::new(); sections];
        secs[2] = strings.to_vec();

        // String literals (sec 0 + sec 1):
        //  0: "hello"
        //  1: "lbl"
        {
            let mut lit_data = Vec::new();
            for s in ["hello", "lbl"] {
                let start = lit_data.len() as u32;
                lit_data.extend_from_slice(s.as_bytes());
                push32(&mut secs[0], s.len() as u32);
                push32(&mut secs[0], start);
            }
            secs[1] = lit_data;
        }

        // Il2CppType table indices:
        //  0: VOID
        //  1: I4
        //  2: U4
        //  3: BOOLEAN
        //  4: R4
        //  5: STRING
        //  6: OBJECT (primitive)
        //  7: CLASS(1) System.Object
        //  8: CLASS(2) System.Attribute
        //  9: CLASS(3) System.Type
        // 10: CLASS(4) Game.MarkerAttribute
        // 11: CLASS(5) Game.RichAttribute
        // 12: CLASS(6) Game.TagAttribute
        // 13: CLASS(7) Game.DualAttribute
        // 14: CLASS(8) Game.StrictOnlyAttribute
        // 15: CLASS(9) Game.AmbiguousAttribute
        // 16: CLASS(10) Game.Player
        // 17: I4 with FieldAttributes::Public (0x0006)
        // 18: I4 with FieldAttributes::Private (0x0001)
        // 19: CLASS(0) <Module>

        let mut elf = MiniElf::new();
        let stub_ret_va = elf.emit_func(&[insn_ret()]);
        let get_type_from_handle_va = elf.emit_func(&[insn_ret()]);
        let init_helper_va = elf.emit_func(&[insn_ret()]);
        let object_new_va = elf.emit_func(&[insn_ret()]);
        let marker_ctor_va = elf.emit_func(&[insn_ret()]);
        let rich_ctor_va = elf.emit_func(&[insn_ret()]);
        let rich_get_label_va = elf.emit_func(&[insn_ret()]);
        let rich_set_label_va = elf.emit_func(&[insn_ret()]);
        let tag_ctor_va = elf.emit_func(&[insn_ret()]);
        let dual_ctor0_va = elf.emit_func(&[insn_ret()]);
        let dual_ctor1_va = elf.emit_func(&[insn_ret()]);
        let strict_ctor_va = elf.emit_func(&[insn_ret()]);
        let ambig_ctor_shared_va = elf.emit_func(&[insn_ret()]); // ICF-folded for both overloads!
        let jump_va = elf.emit_func(&[insn_ret()]);

        // Usage slots in .data:
        //  slot_str_hello -> kind 5 (StringLiteral), index 0 ("hello")
        //  slot_str_lbl   -> kind 5 (StringLiteral), index 1 ("lbl")
        //  slot_ty_player -> kind 2 (Il2CppType),    index 16 (Game.Player)
        //  slot_cls_tag   -> kind 1 (TypeInfo),      index 12 (Game.TagAttribute)
        let enc_v27 = |k: u64, idx: u64| -> u64 { (k << 29) | (idx << 1) | 1 };
        let slot_str_hello = elf.alloc_u64s(&[if profile.version >= 27 {
            enc_v27(5, 0)
        } else {
            0
        }]);
        let slot_str_lbl = elf.alloc_u64s(&[if profile.version >= 27 {
            enc_v27(5, 1)
        } else {
            0
        }]);
        let slot_ty_player = elf.alloc_u64s(&[if profile.version >= 27 {
            enc_v27(2, 16)
        } else {
            0
        }]);
        let slot_cls_tag = elf.alloc_u64s(&[if profile.version >= 27 {
            enc_v27(1, 12)
        } else {
            0
        }]);
        let init_flag_va = elf.alloc_u64s(&[0]);

        // Generator 0 (Assembly -> [Marker]): completely inlined `ret`!
        let gen0_asm = elf.emit_func(&[insn_ret()]);

        // Generator 1 (Player -> [Rich(42, -7, true, 1.5f, "hello", typeof(Player), Extra=99, Label="lbl")]):
        // Includes metadata-init `cbnz` guard, `adrp+add+ldr` (v24) or `adrp+add+bl init_inline` (v27),
        // `bl System.Type::GetTypeFromHandle`, `bl RichAttribute..ctor`, public field store `Extra=99`,
        // private field store `_hidden=777` (must be ignored), and tail-call `b RichAttribute::set_Label("lbl")`.
        let gen1_player = {
            let mut pc = elf.next_text_va();
            let mut code = Vec::new();
            let push = |code: &mut Vec<u32>, pc: &mut u64, w: u32| {
                code.push(w);
                *pc += 4;
            };
            push(&mut code, &mut pc, insn_stp_x_pre(29, 30, 31, -32));
            push(&mut code, &mut pc, insn_stp_x_pre(19, 20, 31, -16));
            push(&mut code, &mut pc, insn_mov_x(19, 0)); // x19 = cache
            // Simulate cold metadata-init guard: `cbnz w8, +3` skipping `mov w0, #1; bl init_helper`.
            let adrp_flag = insn_adrp(8, pc, init_flag_va);
            push(&mut code, &mut pc, adrp_flag);
            push(
                &mut code,
                &mut pc,
                insn_ldr_x(8, 8, (init_flag_va & 0xfff) as u32),
            );
            push(&mut code, &mut pc, insn_cbnz_w(8, 3));
            push(&mut code, &mut pc, insn_movz_w(0, 1));
            let bl_init = insn_bl(pc, init_helper_va);
            push(&mut code, &mut pc, bl_init);
            // Resolve typeof(Player): x0 = Usage(2, 16) -> bl GetTypeFromHandle -> x20
            let adrp_ty = insn_adrp(0, pc, slot_ty_player);
            push(&mut code, &mut pc, adrp_ty);
            if profile.version >= 27 {
                // Exercise v27 `il2cpp_codegen_initialize_runtime_metadata_inline(&slot)`.
                push(
                    &mut code,
                    &mut pc,
                    insn_add_x_imm(0, 0, (slot_ty_player & 0xfff) as u32),
                );
                let bl_inline = insn_bl(pc, init_helper_va);
                push(&mut code, &mut pc, bl_inline);
            } else {
                push(
                    &mut code,
                    &mut pc,
                    insn_ldr_x(0, 0, (slot_ty_player & 0xfff) as u32),
                );
            }
            let bl_gtfh = insn_bl(pc, get_type_from_handle_va);
            push(&mut code, &mut pc, bl_gtfh);
            push(&mut code, &mut pc, insn_mov_x(20, 0)); // x20 = typeof(Player)

            // Load cache->attributes[0] into x0
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 0));
            // Args: x1=42, x2=-7 (MOVN #6), x3=true (ORR #1), s0=1.5f (FMOV #0x78), x4="hello", x5=typeof(Player)
            push(&mut code, &mut pc, insn_movz_w(1, 42));
            push(&mut code, &mut pc, insn_movn_w(2, 6)); // !6 = -7
            push(&mut code, &mut pc, insn_orr_w_imm(3, 31, 0, 0)); // 1
            push(&mut code, &mut pc, insn_fmov_s_imm(0, 0x78)); // 1.5f
            let adrp_s = insn_adrp(4, pc, slot_str_hello);
            push(&mut code, &mut pc, adrp_s);
            push(
                &mut code,
                &mut pc,
                insn_ldr_x(4, 4, (slot_str_hello & 0xfff) as u32),
            );
            push(&mut code, &mut pc, insn_mov_x(5, 20));
            let bl_ctor = insn_bl(pc, rich_ctor_va);
            push(&mut code, &mut pc, bl_ctor);

            // Public field store `Extra = 99` at [tmp + 0x10] and private `_hidden = 777` at [tmp + 0x18]
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 0));
            push(&mut code, &mut pc, insn_movz_w(9, 99));
            push(&mut code, &mut pc, insn_str_w(9, 0, 0x10));
            push(&mut code, &mut pc, insn_movz_w(10, 777));
            push(&mut code, &mut pc, insn_str_w(10, 0, 0x18));

            // Property setter `Label = "lbl"` via tail-call `b set_Label`
            let adrp_lbl = insn_adrp(1, pc, slot_str_lbl);
            push(&mut code, &mut pc, adrp_lbl);
            push(
                &mut code,
                &mut pc,
                insn_ldr_x(1, 1, (slot_str_lbl & 0xfff) as u32),
            );
            push(&mut code, &mut pc, insn_ldp_x_post(19, 20, 31, 16));
            push(&mut code, &mut pc, insn_ldp_x_post(29, 30, 31, 32));
            let b_setter = insn_b(pc, rich_set_label_va);
            push(&mut code, &mut pc, b_setter);
            elf.emit_func(&code)
        };

        // Generator 2 (Field `hp` -> [Tag(10), Tag(20)]):
        // Attr #0 uses `object_new` + `.ctor` + store into `cache->attributes[0]`;
        // Attr #1 loads `cache->attributes[1]` and tail-calls `Tag..ctor(20)`.
        let gen2_hp = {
            let mut pc = elf.next_text_va();
            let mut code = Vec::new();
            let push = |code: &mut Vec<u32>, pc: &mut u64, w: u32| {
                code.push(w);
                *pc += 4;
            };
            push(&mut code, &mut pc, insn_stp_x_pre(19, 20, 31, -16));
            push(&mut code, &mut pc, insn_mov_x(19, 0)); // cache
            // object_new(TagAttribute)
            let adrp_cls = insn_adrp(0, pc, slot_cls_tag);
            push(&mut code, &mut pc, adrp_cls);
            push(
                &mut code,
                &mut pc,
                insn_ldr_x(0, 0, (slot_cls_tag & 0xfff) as u32),
            );
            let bl_new = insn_bl(pc, object_new_va);
            push(&mut code, &mut pc, bl_new);
            push(&mut code, &mut pc, insn_mov_x(20, 0));
            push(&mut code, &mut pc, insn_movz_w(1, 10));
            let bl_t0 = insn_bl(pc, tag_ctor_va);
            push(&mut code, &mut pc, bl_t0);
            // store into cache->attributes[0]
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_str_x(20, 8, 0));
            // cache->attributes[1] -> tail call Tag..ctor(20)
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 8));
            push(&mut code, &mut pc, insn_movz_w(1, 20));
            push(&mut code, &mut pc, insn_ldp_x_post(19, 20, 31, 16));
            let b_t1 = insn_b(pc, tag_ctor_va);
            push(&mut code, &mut pc, b_t1);
            elf.emit_func(&code)
        };

        // Generator 3 (Method `Jump` -> [Marker, StrictOnly(?), Ambiguous(?)]):
        // Calls Marker..ctor(), calls StrictOnly..ctor(unknown x1), calls Ambiguous..ctor(123) (ICF-ambiguous).
        let gen3_jump = {
            let mut pc = elf.next_text_va();
            let mut code = Vec::new();
            let push = |code: &mut Vec<u32>, pc: &mut u64, w: u32| {
                code.push(w);
                *pc += 4;
            };
            push(&mut code, &mut pc, insn_mov_x(19, 0));
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 0));
            let bl_m = insn_bl(pc, marker_ctor_va);
            push(&mut code, &mut pc, bl_m);
            // Attr #1: StrictOnly..ctor with unknown x1 (from uninitialized x21)
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 8));
            push(&mut code, &mut pc, insn_mov_x(1, 21));
            let bl_s = insn_bl(pc, strict_ctor_va);
            push(&mut code, &mut pc, bl_s);
            // Attr #2: Ambiguous..ctor(123) whose VA is shared by two overloads -> must skip
            push(&mut code, &mut pc, insn_ldr_x(8, 19, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 16));
            push(&mut code, &mut pc, insn_movz_w(1, 123));
            let bl_a = insn_bl(pc, ambig_ctor_shared_va);
            push(&mut code, &mut pc, bl_a);
            push(&mut code, &mut pc, insn_ret());
            elf.emit_func(&code)
        };

        // Generator 4 (Param `speed` -> [Dual(?)]):
        // Calls Dual..ctor(int) with unknown x1 -> falls back cleanly to parameterless Dual..ctor()!
        let gen4_speed = {
            let mut pc = elf.next_text_va();
            let mut code = Vec::new();
            let push = |code: &mut Vec<u32>, pc: &mut u64, w: u32| {
                code.push(w);
                *pc += 4;
            };
            push(&mut code, &mut pc, insn_ldr_x(8, 0, 8));
            push(&mut code, &mut pc, insn_ldr_x(0, 8, 0));
            push(&mut code, &mut pc, insn_mov_x(1, 22)); // unknown
            let b_d = insn_b(pc, dual_ctor1_va);
            push(&mut code, &mut pc, b_d);
            elf.emit_func(&code)
        };

        // Methods (13 methods, RIDs 1..=13, flat indices 0..13):
        //  0: System.Type.GetTypeFromHandle(object handle)
        //  1: MarkerAttribute..ctor()
        //  2: RichAttribute..ctor(int a, int b, bool flag, float f, string s, Type t)
        //  3: RichAttribute.set_Label(string value)
        //  4: TagAttribute..ctor(int v)
        //  5: DualAttribute..ctor()
        //  6: DualAttribute..ctor(int v)
        //  7: StrictOnlyAttribute..ctor(int v)
        //  8: AmbiguousAttribute..ctor(int v)
        //  9: AmbiguousAttribute..ctor(uint v)
        // 10: Player.Jump(int speed)
        let method_vas = [
            get_type_from_handle_va,
            marker_ctor_va,
            rich_ctor_va,
            rich_get_label_va,
            rich_set_label_va,
            tag_ctor_va,
            dual_ctor0_va,
            dual_ctor1_va,
            strict_ctor_va,
            ambig_ctor_shared_va,
            ambig_ctor_shared_va,
            jump_va,
        ];

        // Parameters (12 total):
        //  0: handle (Type.GetTypeFromHandle) -> OBJECT (6)
        //  1..=6: RichAttribute..ctor (a:I4=1, b:I4=1, flag:BOOL=3, f:R4=4, s:STR=5, t:Type=9)
        //  7: value (RichAttribute.set_Label) -> STRING (5)
        //  8: v (TagAttribute..ctor) -> I4 (1)
        //  9: v (DualAttribute..ctor(int)) -> I4 (1)
        // 10: v (StrictOnlyAttribute..ctor(int)) -> I4 (1)
        // 11: v (AmbiguousAttribute..ctor(int)) -> I4 (1)
        // 12: v (AmbiguousAttribute..ctor(uint)) -> U4 (2)
        // 13: speed (Player.Jump) -> I4 (1), customAttributeIndex = 4 on v24.0, token 0x0800_000e
        let params: &[(&[u8], u32, u32, u32)] = &[
            (b"handle", 0x0800_0001, NONE, 6),
            (b"a", 0x0800_0002, NONE, 1),
            (b"b", 0x0800_0003, NONE, 1),
            (b"flag", 0x0800_0004, NONE, 3),
            (b"f", 0x0800_0005, NONE, 4),
            (b"s", 0x0800_0006, NONE, 5),
            (b"t", 0x0800_0007, NONE, 9),
            (b"value", 0x0800_0008, NONE, 5),
            (b"v", 0x0800_0009, NONE, 1),
            (b"v", 0x0800_000a, NONE, 1),
            (b"v", 0x0800_000b, NONE, 1),
            (b"v", 0x0800_000c, NONE, 1),
            (b"v", 0x0800_000d, NONE, 2),
            (b"speed", 0x0800_000e, 4, 1),
        ];
        for &(name, tok, ca_idx, ty_idx) in params {
            push32(&mut secs[10], off(name));
            push32(&mut secs[10], tok);
            if profile.layout == MetaLayout::V24_0 {
                push32(&mut secs[10], ca_idx);
            }
            push32(&mut secs[10], ty_idx);
        }

        // Methods (sec 5)
        let methods: &[(&[u8], u32, u32, u32, u16, u16, u32, u32)] = &[
            (b"GetTypeFromHandle", 3, 9, 0, 1, 0x0016, 0x0600_0001, NONE), // public static
            (b".ctor", 4, 0, 1, 0, 0x1886, 0x0600_0002, NONE),
            (b".ctor", 5, 0, 1, 6, 0x1886, 0x0600_0003, NONE),
            (b"get_Label", 5, 5, 7, 0, 0x0806, 0x0600_0004, NONE), // public specialname
            (b"set_Label", 5, 0, 7, 1, 0x0806, 0x0600_0005, NONE), // public specialname
            (b".ctor", 6, 0, 8, 1, 0x1886, 0x0600_0006, NONE),
            (b".ctor", 7, 0, 9, 0, 0x1886, 0x0600_0007, NONE),
            (b".ctor", 7, 0, 9, 1, 0x1886, 0x0600_0008, NONE),
            (b".ctor", 8, 0, 10, 1, 0x1886, 0x0600_0009, NONE),
            (b".ctor", 9, 0, 11, 1, 0x1886, 0x0600_000a, NONE),
            (b".ctor", 9, 0, 12, 1, 0x1886, 0x0600_000b, NONE),
            (b"Jump", 10, 0, 13, 1, 0x0006, 0x0600_000c, 3),
        ];
        for (i, &(name, decl, ret, pstart, pcnt, flags, tok, ca_idx)) in methods.iter().enumerate()
        {
            let m = &mut secs[5];
            push32(m, off(name));
            push32(m, decl);
            push32(m, ret);
            push32(m, pstart);
            if profile.layout == MetaLayout::V24_0 {
                push32(m, ca_idx);
            }
            push32(m, NONE);
            if has_rgctx {
                push32(m, i as u32); // methodIndex
                push32(m, 0);
                push32(m, NONE);
                push32(m, NONE);
                push32(m, 0);
            }
            push32(m, tok);
            push16(m, flags);
            push16(m, 0);
            push16(m, 0xffff);
            push16(m, pcnt);
        }

        // Properties (sec 4): RichAttribute.Label (get = rel 1, set = rel 2)
        {
            let pr = &mut secs[4];
            push32(pr, off(b"Label"));
            push32(pr, 1); // get (get_Label is method 3, RichAttribute method_start=2 -> rel 1)
            push32(pr, 2); // set (set_Label is method 4, RichAttribute method_start=2 -> rel 2)
            push32(pr, 0);
            if profile.layout == MetaLayout::V24_0 {
                push32(pr, NONE);
            }
            push32(pr, 0x1700_0001);
        }

        // Fields (sec 11):
        //  0: RichAttribute.Extra (public int, ty 17)
        //  1: RichAttribute._hidden (private int, ty 18)
        //  2: Player.hp (public int, ty 17, ca_idx = 2)
        for &(name, ty_idx, ca_idx, tok) in &[
            (&b"Extra"[..], 17u32, NONE, 0x0400_0001u32),
            (&b"_hidden"[..], 18, NONE, 0x0400_0002),
            (&b"hp"[..], 17, 2, 0x0400_0003),
        ] {
            push32(&mut secs[11], off(name));
            push32(&mut secs[11], ty_idx);
            if profile.layout == MetaLayout::V24_0 {
                push32(&mut secs[11], ca_idx);
            }
            push32(&mut secs[11], tok);
        }

        // TypeDefs (sec 19)
        #[allow(clippy::type_complexity)]
        let types: &[(
            &[u8],
            &[u8],
            u32,
            u32,
            u32,
            u32,
            u16,
            u32,
            u16,
            u32,
            u16,
            u32,
        )] = &[
            // (name, ns, ca_idx, byval, parent, fstart, fcnt, mstart, mcnt, pstart, pcnt, token)
            (
                b"<Module>",
                b"",
                NONE,
                19,
                NONE,
                0,
                0,
                0,
                0,
                0,
                0,
                0x0200_0001,
            ),
            (
                b"Object",
                b"System",
                NONE,
                7,
                NONE,
                0,
                0,
                0,
                0,
                0,
                0,
                0x0200_0002,
            ),
            (
                b"Attribute",
                b"System",
                NONE,
                8,
                7,
                0,
                0,
                0,
                0,
                0,
                0,
                0x0200_0003,
            ),
            (
                b"Type",
                b"System",
                NONE,
                9,
                7,
                0,
                0,
                0,
                1,
                0,
                0,
                0x0200_0004,
            ),
            (
                b"MarkerAttribute",
                b"Game",
                NONE,
                10,
                8,
                0,
                0,
                1,
                1,
                0,
                0,
                0x0200_0005,
            ),
            (
                b"RichAttribute",
                b"Game",
                NONE,
                11,
                8,
                0,
                2,
                2,
                3,
                0,
                1,
                0x0200_0006,
            ),
            (
                b"TagAttribute",
                b"Game",
                NONE,
                12,
                8,
                0,
                0,
                5,
                1,
                0,
                0,
                0x0200_0007,
            ),
            (
                b"DualAttribute",
                b"Game",
                NONE,
                13,
                8,
                0,
                0,
                6,
                2,
                0,
                0,
                0x0200_0008,
            ),
            (
                b"StrictOnlyAttribute",
                b"Game",
                NONE,
                14,
                8,
                0,
                0,
                8,
                1,
                0,
                0,
                0x0200_0009,
            ),
            (
                b"AmbiguousAttribute",
                b"Game",
                NONE,
                15,
                8,
                0,
                0,
                9,
                2,
                0,
                0,
                0x0200_000a,
            ),
            (b"Player", b"Game", 1, 16, 7, 2, 1, 11, 1, 0, 0, 0x0200_000b),
        ];
        for &(name, ns, ca_idx, byval, parent, fstart, fcnt, mstart, mcnt, pstart, pcnt, tok) in
            types
        {
            let t = &mut secs[19];
            push32(t, off(name));
            push32(t, if ns.is_empty() { 0 } else { off(ns) });
            if profile.layout == MetaLayout::V24_0 {
                push32(t, ca_idx);
            }
            push32(t, byval);
            if profile.version == 24 {
                push32(t, byval);
            }
            push32(t, NONE); // declaring
            push32(t, parent);
            push32(t, byval); // element
            if has_rgctx {
                push32(t, NONE);
                push32(t, 0);
            }
            push32(t, NONE);
            push32(t, 0x0010_0001); // public class
            push32(t, fstart);
            push32(t, mstart);
            push32(t, 0); // event_start
            push32(t, pstart);
            for _ in 0..4 {
                push32(t, 0);
            }
            push16(t, mcnt);
            push16(t, pcnt);
            push16(t, fcnt);
            for _ in 0..5 {
                push16(t, 0);
            }
            push32(t, 0); // bits
            push32(t, tok);
        }

        // ImageDef
        {
            let img = &mut secs[images_sec];
            push32(img, off(b"Assembly-CSharp.dll"));
            push32(img, 0);
            push32(img, 0);
            push32(img, types.len() as u32);
            push32(img, 0);
            push32(img, 0);
            push32(img, NONE);
            push32(img, 1);
            if profile.layout != MetaLayout::V24_0 {
                push32(img, 0); // attribute_start
                push32(img, 5); // attribute_count
            }
        }

        // AssemblyDef
        {
            let asm = &mut secs[assemblies_sec];
            push32(asm, 0);
            push32(
                asm,
                if profile.layout == MetaLayout::V24_0 {
                    0 // customAttributeIndex = 0
                } else {
                    0x2000_0001
                },
            );
            push32(asm, 0);
            push32(asm, 0);
            push32(asm, off(b"Assembly-CSharp"));
            push32(asm, 0);
            if profile.version == 24 {
                push32(asm, 0); // hashValueIndex
            }
            push32(asm, 0);
            push32(asm, 0x8004);
            push32(asm, 0);
            push32(asm, 0);
            for v in [1u32, 0, 0, 0] {
                push32(asm, v);
            }
            asm.extend_from_slice(&[0u8; 8]);
        }

        // Pre-v27 metadataUsageLists & metadataUsagePairs
        if profile.version < 27 {
            let lists_sec = 22 + shift;
            let pairs_sec = 23 + shift;
            push32(&mut secs[lists_sec], 0);
            push32(&mut secs[lists_sec], 4);
            for &(dest, encoded) in &[
                (0u32, (5u32 << 29) | 0), // "hello"
                (1, (5 << 29) | 1),       // "lbl"
                (2, (2 << 29) | 16),      // Il2CppType(Player)
                (3, (1 << 29) | 12),      // TypeInfo(TagAttribute)
            ] {
                push32(&mut secs[pairs_sec], dest);
                push32(&mut secs[pairs_sec], encoded);
            }
        }

        // attributeTypes:
        //  0: MarkerAttribute (10)            -> range 0 (Assembly)
        //  1: RichAttribute (11)              -> range 1 (Player)
        //  2,3: TagAttribute (12), Tag (12)   -> range 2 (hp)
        //  4,5,6: Marker(10), Strict(14), Ambig(15) -> range 3 (Jump)
        //  7: DualAttribute (13)              -> range 4 (speed)
        for &ty_idx in &[10u32, 11, 12, 12, 10, 14, 15, 13] {
            push32(&mut secs[attr_types_sec], ty_idx);
        }

        // attributesInfo (5 ranges, matching generator indices 0..5).
        // Keep tokens sorted for binary search on v24.1+; on v24.0 direct indices are:
        //  0=Assembly, 1=Player, 2=hp, 3=Jump, 4=speed.
        let ranges_and_gens: &[(u32, u32, u32, u64)] = if profile.layout == MetaLayout::V24_0 {
            &[
                (0, 0, 1, gen0_asm),
                (0, 1, 1, gen1_player),
                (0, 2, 2, gen2_hp),
                (0, 4, 3, gen3_jump),
                (0, 7, 1, gen4_speed),
            ]
        } else {
            // Sorted by ECMA-335 token: 0x02 < 0x04 < 0x06 < 0x08 < 0x20.
            &[
                (0x0200_000b, 1, 1, gen1_player),
                (0x0400_0003, 2, 2, gen2_hp),
                (0x0600_000c, 4, 3, gen3_jump),
                (0x0800_000e, 7, 1, gen4_speed),
                (0x2000_0001, 0, 1, gen0_asm),
            ]
        };
        let mut gen_vas = Vec::new();
        for &(tok, start, count, gva) in ranges_and_gens {
            if profile.layout != MetaLayout::V24_0 {
                push32(&mut secs[attr_info_sec], tok);
            }
            push32(&mut secs[attr_info_sec], start);
            push32(&mut secs[attr_info_sec], count);
            gen_vas.push(gva);
        }

        // Assemble global-metadata.dat
        let mut meta = vec![0u8; header_size];
        meta[0..4].copy_from_slice(&MAGIC.to_le_bytes());
        meta[4..8].copy_from_slice(&profile.version.to_le_bytes());
        for (i, sec) in secs.iter().enumerate() {
            let offset = meta.len() as u32;
            let len = sec.len() as u32;
            meta[8 + i * 8..12 + i * 8].copy_from_slice(&offset.to_le_bytes());
            meta[12 + i * 8..16 + i * 8].copy_from_slice(&len.to_le_bytes());
            meta.extend_from_slice(sec);
        }

        // Build ELF Il2CppType table (20 entries)
        let alloc_ty = |elf: &mut MiniElf, data: u64, k: u8, attrs: u16| -> u64 {
            let va = elf.alloc_u64s(&[data]);
            let bits = u32::from(attrs) | (u32::from(k) << 16);
            elf.alloc_u32s(&[bits, 0]);
            va
        };
        let type_ptrs = vec![
            alloc_ty(&mut elf, 0, kind::VOID, 0),
            alloc_ty(&mut elf, 0, kind::I4, 0),
            alloc_ty(&mut elf, 0, kind::U4, 0),
            alloc_ty(&mut elf, 0, kind::BOOLEAN, 0),
            alloc_ty(&mut elf, 0, kind::R4, 0),
            alloc_ty(&mut elf, 0, kind::STRING, 0),
            alloc_ty(&mut elf, 0, kind::OBJECT, 0),
            alloc_ty(&mut elf, 1, kind::CLASS, 0),
            alloc_ty(&mut elf, 2, kind::CLASS, 0),
            alloc_ty(&mut elf, 3, kind::CLASS, 0),
            alloc_ty(&mut elf, 4, kind::CLASS, 0),
            alloc_ty(&mut elf, 5, kind::CLASS, 0),
            alloc_ty(&mut elf, 6, kind::CLASS, 0),
            alloc_ty(&mut elf, 7, kind::CLASS, 0),
            alloc_ty(&mut elf, 8, kind::CLASS, 0),
            alloc_ty(&mut elf, 9, kind::CLASS, 0),
            alloc_ty(&mut elf, 10, kind::CLASS, 0),
            alloc_ty(&mut elf, 0, kind::I4, 0x0006), // Public
            alloc_ty(&mut elf, 0, kind::I4, 0x0001), // Private
            alloc_ty(&mut elf, 0, kind::CLASS, 0),   // <Module>
        ];
        let types_arr = elf.alloc_u64s(&type_ptrs);

        // Field offsets & type sizes for all 11 types
        let fo_rich = elf.alloc_u32s(&[0x10, 0x18]); // Extra @ 0x10, _hidden @ 0x18
        let fo_player = elf.alloc_u32s(&[0x10]); // hp @ 0x10
        let mut fo_ptrs = vec![0u64; types.len()];
        fo_ptrs[5] = fo_rich;
        fo_ptrs[10] = fo_player;
        let field_offsets_arr = elf.alloc_u64s(&fo_ptrs);

        let ts_default = elf.alloc_u32s(&[32, (-1i32) as u32, 0, 0]);
        let type_sizes_arr = elf.alloc_u64s(&vec![ts_default; types.len()]);

        // Dummy 1-entry generic method table so Registration::find validates stride
        let method_specs_arr = elf.alloc_u32s(&[0, NONE, NONE]);
        let mut gmt = vec![0u32, 0, 0];
        if profile.has_adjustor_thunks {
            gmt.push(NONE);
        }
        let gmt_arr = elf.alloc_u32s(&gmt);
        let gen_method_ptrs_arr = elf.alloc_u64s(&[stub_ret_va]);
        let invoker_ptrs_arr = elf.alloc_u64s(&[stub_ret_va]);
        let adjustor_thunks_arr = elf.alloc_u64s(&[stub_ret_va]);

        let metadata_usages_arr =
            elf.alloc_u64s(&[slot_str_hello, slot_str_lbl, slot_ty_player, slot_cls_tag]);

        // Il2CppMetadataRegistration
        elf.alloc_u64s(&[
            0,
            0, // genericClasses
            0,
            0, // genericInsts
            1,
            gmt_arr, // genericMethodTable
            type_ptrs.len() as u64,
            types_arr, // types
            1,
            method_specs_arr, // methodSpecs
            types.len() as u64,
            field_offsets_arr, // fieldOffsets
            types.len() as u64,
            type_sizes_arr, // typeDefinitionsSizes
            4,
            metadata_usages_arr, // metadataUsages
        ]);

        let ca_gens_arr = elf.alloc_u64s(&gen_vas);

        // Il2CppCodeRegistration
        if let Some(back) = profile.code_reg_back {
            let mod_name = elf.alloc_cstr("Assembly-CSharp.dll");
            let mod_methods = elf.alloc_u64s(&method_vas);
            let mod_invokers = elf.alloc_u32s(&vec![0u32; method_vas.len()]);
            let rgctx_ranges = if profile.is_v27_2 {
                elf.alloc_u32s(&[0x0600_0001, 0, 1])
            } else {
                0
            };
            let rgctx_entries = if profile.is_v27_2 {
                let d0 = elf.alloc_u32s(&[1]);
                elf.align_data(8);
                let va = elf.alloc_u32s(&[1, 0]);
                elf.alloc_u64s(&[d0]);
                va
            } else {
                0
            };
            let rgctx_cnt = u64::from(profile.is_v27_2);
            let v27_ca = if profile.version == 27 {
                ca_gens_arr
            } else {
                0
            };
            let module = if profile.has_adjustor_thunks {
                elf.alloc_u64s(&[
                    mod_name,
                    method_vas.len() as u64,
                    mod_methods,
                    0,
                    0,
                    mod_invokers,
                    0,
                    0,
                    rgctx_cnt,
                    rgctx_ranges,
                    rgctx_cnt,
                    rgctx_entries,
                    0,      // debuggerMetadata
                    v27_ca, // customAttributeCacheGenerator (+104)
                ])
            } else {
                elf.alloc_u64s(&[
                    mod_name,
                    method_vas.len() as u64,
                    mod_methods,
                    mod_invokers,
                    0,
                    0,
                    rgctx_cnt,
                    rgctx_ranges,
                    rgctx_cnt,
                    rgctx_entries,
                    0,      // debuggerMetadata
                    v27_ca, // customAttributeCacheGenerator (+88)
                ])
            };
            let modules_arr = elf.alloc_u64s(&[module]);
            elf.alloc_u64s(&[0xdead_beef_cafe_babe; 4]);
            let start = elf.alloc_u64s(&[0, 0, 1, gen_method_ptrs_arr]);
            if profile.has_adjustor_thunks {
                elf.alloc_u64s(&[adjustor_thunks_arr, 1, invoker_ptrs_arr]);
            } else {
                elf.alloc_u64s(&[1, invoker_ptrs_arr]);
            }
            if profile.version < 27 {
                elf.alloc_u64s(&[gen_vas.len() as u64, ca_gens_arr]);
            }
            let written = (DATA_VA + elf.data.len() as u64) - start;
            let pad_words = ((back - written) / 8) as usize;
            elf.alloc_u64s(&vec![0u64; pad_words]);
            elf.alloc_u64s(&[1, modules_arr]);
        } else {
            let flat_methods = elf.alloc_u64s(&method_vas);
            elf.alloc_u64s(&[
                method_vas.len() as u64,
                flat_methods,
                0,
                0,
                1,
                gen_method_ptrs_arr,
                1,
                invoker_ptrs_arr,
                gen_vas.len() as u64,
                ca_gens_arr,
            ]);
        }

        (elf.finish(), meta)
    }
}
