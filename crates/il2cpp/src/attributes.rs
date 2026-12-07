//! Custom attributes. IL2CPP keeps them per original token in its own
//! encoding (metadata version 29 and later): the constructors as method
//! indices, then each attribute's arguments, field and property values
//! with their types. They are written back as ECMA-335 attribute blobs
//! (II.23.3).

use crate::Result;
use crate::assemblies::Emitter;
use crate::metadata::NONE;
use crate::registration::{Ty, kind};
use fathom_cil::write::compressed_u32 as put_compressed;
use fathom_cil::{TableId, Token};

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

/// Adds the CustomAttribute rows of image `e.image`. `owners` maps original
/// tokens to the tokens of the rows written for them.
pub fn write(e: &mut Emitter, owners: &fathom_cil::det::HashMap<u32, Token>) -> Result<()> {
    if e.metadata.version < 29 {
        return Ok(());
    }
    let image = e.metadata.image(e.image).ok_or("image index")?;
    let mut tokens: Vec<u32> = owners.keys().copied().collect();
    tokens.sort_unstable();
    for original in tokens {
        let Some(blob) = e.metadata.attribute_blob(&image, original) else {
            continue;
        };
        let parent = owners[&original];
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
