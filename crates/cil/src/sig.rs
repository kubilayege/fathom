//! Signature blobs (ECMA-335 II.23.2).

use crate::error::{Result, bail};
use crate::reader::Cursor;
use crate::tables::{TableId, Token};
use std::fmt;

pub mod element {
    pub const VOID: u32 = 0x01;
    pub const BOOLEAN: u32 = 0x02;
    pub const CHAR: u32 = 0x03;
    pub const I1: u32 = 0x04;
    pub const U1: u32 = 0x05;
    pub const I2: u32 = 0x06;
    pub const U2: u32 = 0x07;
    pub const I4: u32 = 0x08;
    pub const U4: u32 = 0x09;
    pub const I8: u32 = 0x0a;
    pub const U8: u32 = 0x0b;
    pub const R4: u32 = 0x0c;
    pub const R8: u32 = 0x0d;
    pub const STRING: u32 = 0x0e;
    pub const PTR: u32 = 0x0f;
    pub const BYREF: u32 = 0x10;
    pub const VALUETYPE: u32 = 0x11;
    pub const CLASS: u32 = 0x12;
    pub const VAR: u32 = 0x13;
    pub const ARRAY: u32 = 0x14;
    pub const GENERICINST: u32 = 0x15;
    pub const TYPEDBYREF: u32 = 0x16;
    pub const I: u32 = 0x18;
    pub const U: u32 = 0x19;
    pub const FNPTR: u32 = 0x1b;
    pub const OBJECT: u32 = 0x1c;
    pub const SZARRAY: u32 = 0x1d;
    pub const MVAR: u32 = 0x1e;
    pub const CMOD_REQD: u32 = 0x1f;
    pub const CMOD_OPT: u32 = 0x20;
    pub const SENTINEL: u32 = 0x41;
    pub const PINNED: u32 = 0x45;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    Void,
    Bool,
    Char,
    I1,
    U1,
    I2,
    U2,
    I4,
    U4,
    I8,
    U8,
    R4,
    R8,
    String,
    Object,
    IntPtr,
    UIntPtr,
    TypedReference,
}

impl Primitive {
    pub fn name(self) -> &'static str {
        match self {
            Self::Void => "void",
            Self::Bool => "bool",
            Self::Char => "char",
            Self::I1 => "i1",
            Self::U1 => "u1",
            Self::I2 => "i2",
            Self::U2 => "u2",
            Self::I4 => "i4",
            Self::U4 => "u4",
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::R4 => "r4",
            Self::R8 => "r8",
            Self::String => "string",
            Self::Object => "object",
            Self::IntPtr => "i",
            Self::UIntPtr => "u",
            Self::TypedReference => "typedref",
        }
    }
}

/// How a type reference was introduced in a signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypeKind {
    /// `ELEMENT_TYPE_CLASS`.
    Class,
    /// `ELEMENT_TYPE_VALUETYPE`.
    ValueType,
    /// A bare `TypeDefOrRefOrSpecEncoded`, as in a custom modifier.
    Unspecified,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ArrayShape {
    pub rank: u32,
    pub sizes: Vec<u32>,
    pub lower_bounds: Vec<i32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeSig {
    Primitive(Primitive),
    /// A TypeDef, TypeRef or TypeSpec token.
    Type(TypeKind, Token),
    GenericInst(Box<TypeSig>, Vec<TypeSig>),
    /// `!n`, a type's generic parameter.
    Var(u32),
    /// `!!n`, a method's generic parameter.
    MVar(u32),
    Ptr(Box<TypeSig>),
    ByRef(Box<TypeSig>),
    SzArray(Box<TypeSig>),
    Array(Box<TypeSig>, ArrayShape),
    FnPtr(Box<MethodSig>),
    Modified {
        required: bool,
        modifier: Box<TypeSig>,
        ty: Box<TypeSig>,
    },
    Pinned(Box<TypeSig>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MethodSig {
    /// The calling convention byte, including `HASTHIS`, `EXPLICITTHIS` and `GENERIC`.
    pub header: u8,
    pub generic_param_count: u32,
    pub ret: TypeSig,
    pub params: Vec<TypeSig>,
    /// Parameters before a vararg `SENTINEL`; equal to `params.len()` without one.
    pub required_param_count: usize,
}

pub mod header {
    pub const KIND_MASK: u8 = 0x0f;
    pub const FIELD: u8 = 0x06;
    pub const LOCAL_SIG: u8 = 0x07;
    pub const PROPERTY: u8 = 0x08;
    pub const METHOD_SPEC: u8 = 0x0a;
    pub const VARARG: u8 = 0x05;
    pub const UNMANAGED: u8 = 0x09;
    pub const GENERIC: u8 = 0x10;
    pub const HAS_THIS: u8 = 0x20;
    pub const EXPLICIT_THIS: u8 = 0x40;
}

/// What a signature blob describes, judged from its first byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigKind {
    Method,
    Field,
    LocalVariables,
    Property,
    MethodSpec,
    Other(u8),
}

impl SigKind {
    pub fn of(header: u8) -> Self {
        match header & header::KIND_MASK {
            0..=header::VARARG | header::UNMANAGED => Self::Method,
            header::FIELD => Self::Field,
            header::LOCAL_SIG => Self::LocalVariables,
            header::PROPERTY => Self::Property,
            header::METHOD_SPEC => Self::MethodSpec,
            other => Self::Other(other),
        }
    }

    pub fn of_blob(blob: &[u8]) -> Result<Self> {
        match blob.first() {
            Some(&header) => Ok(Self::of(header)),
            None => bail!("empty signature blob"),
        }
    }
}

const MAX_DEPTH: u32 = 128;

struct Decoder<'a> {
    cursor: Cursor<'a>,
    depth: u32,
}

impl<'a> Decoder<'a> {
    fn new(blob: &'a [u8]) -> Self {
        Self {
            cursor: Cursor::new(blob),
            depth: 0,
        }
    }

    fn header(&mut self, expected: SigKind) -> Result<u8> {
        let header = self.cursor.u8()?;
        let kind = SigKind::of(header);
        if kind != expected {
            bail!("expected a {expected:?} signature, found header {header:#04x}");
        }
        Ok(header)
    }

    fn type_handle(&mut self, kind: TypeKind, allow_spec: bool) -> Result<TypeSig> {
        let encoded = self.cursor.compressed_u32()?;
        let table = match encoded & 3 {
            0 => TableId::TypeDef,
            1 => TableId::TypeRef,
            2 if allow_spec => TableId::TypeSpec,
            2 => bail!("a TypeSpec is not allowed here"),
            _ => bail!("invalid TypeDefOrRefOrSpecEncoded tag in {encoded:#x}"),
        };
        Ok(TypeSig::Type(kind, Token::new(table, encoded >> 2)))
    }

    fn ty(&mut self) -> Result<TypeSig> {
        let code = self.cursor.compressed_u32()?;
        self.ty_with(code)
    }

    fn ty_with(&mut self, code: u32) -> Result<TypeSig> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            bail!("signature nests deeper than {MAX_DEPTH} levels");
        }
        let result = self.ty_inner(code);
        self.depth -= 1;
        result
    }

    fn ty_inner(&mut self, code: u32) -> Result<TypeSig> {
        use element::*;
        let primitive = |p| Ok(TypeSig::Primitive(p));
        match code {
            VOID => primitive(Primitive::Void),
            BOOLEAN => primitive(Primitive::Bool),
            CHAR => primitive(Primitive::Char),
            I1 => primitive(Primitive::I1),
            U1 => primitive(Primitive::U1),
            I2 => primitive(Primitive::I2),
            U2 => primitive(Primitive::U2),
            I4 => primitive(Primitive::I4),
            U4 => primitive(Primitive::U4),
            I8 => primitive(Primitive::I8),
            U8 => primitive(Primitive::U8),
            R4 => primitive(Primitive::R4),
            R8 => primitive(Primitive::R8),
            STRING => primitive(Primitive::String),
            OBJECT => primitive(Primitive::Object),
            I => primitive(Primitive::IntPtr),
            U => primitive(Primitive::UIntPtr),
            TYPEDBYREF => primitive(Primitive::TypedReference),
            PTR => Ok(TypeSig::Ptr(Box::new(self.ty()?))),
            BYREF => Ok(TypeSig::ByRef(Box::new(self.ty()?))),
            PINNED => Ok(TypeSig::Pinned(Box::new(self.ty()?))),
            SZARRAY => Ok(TypeSig::SzArray(Box::new(self.ty()?))),
            FNPTR => Ok(TypeSig::FnPtr(Box::new(self.method_body(None)?))),
            ARRAY => {
                let element = self.ty()?;
                let rank = self.cursor.compressed_u32()?;
                let size_count = self.cursor.compressed_u32()?;
                let sizes = (0..size_count)
                    .map(|_| self.cursor.compressed_u32())
                    .collect::<Result<_>>()?;
                let bound_count = self.cursor.compressed_u32()?;
                let lower_bounds = (0..bound_count)
                    .map(|_| self.cursor.compressed_i32())
                    .collect::<Result<_>>()?;
                Ok(TypeSig::Array(
                    Box::new(element),
                    ArrayShape {
                        rank,
                        sizes,
                        lower_bounds,
                    },
                ))
            }
            CMOD_REQD | CMOD_OPT => {
                let modifier = self.type_handle(TypeKind::Unspecified, true)?;
                let ty = self.ty()?;
                Ok(TypeSig::Modified {
                    required: code == CMOD_REQD,
                    modifier: Box::new(modifier),
                    ty: Box::new(ty),
                })
            }
            GENERICINST => {
                let generic = self.ty()?;
                let args = self.type_sequence()?;
                Ok(TypeSig::GenericInst(Box::new(generic), args))
            }
            VAR => Ok(TypeSig::Var(self.cursor.compressed_u32()?)),
            MVAR => Ok(TypeSig::MVar(self.cursor.compressed_u32()?)),
            CLASS => self.type_handle(TypeKind::Class, false),
            VALUETYPE => self.type_handle(TypeKind::ValueType, false),
            _ => bail!("unexpected element type {code:#x} in signature"),
        }
    }

    fn type_sequence(&mut self) -> Result<Vec<TypeSig>> {
        let count = self.cursor.compressed_u32()?;
        if count == 0 {
            bail!("a type sequence must have at least one element");
        }
        (0..count).map(|_| self.ty()).collect()
    }

    /// A method or property signature. `expected` checks the header kind; a
    /// function pointer accepts either.
    fn method_body(&mut self, expected: Option<SigKind>) -> Result<MethodSig> {
        let header = self.cursor.u8()?;
        let kind = SigKind::of(header);
        match expected {
            Some(expected) if kind != expected => {
                bail!("expected a {expected:?} signature, found header {header:#04x}")
            }
            None if kind != SigKind::Method && kind != SigKind::Property => {
                bail!("expected a method signature, found header {header:#04x}")
            }
            _ => {}
        }
        let generic_param_count = if header & header::GENERIC != 0 {
            self.cursor.compressed_u32()?
        } else {
            0
        };
        let count = self.cursor.compressed_u32()?;
        let ret = self.ty()?;
        let mut params = Vec::with_capacity(count.min(1024) as usize);
        let mut required = None;
        for index in 0..count as usize {
            let mut code = self.cursor.compressed_u32()?;
            if code == element::SENTINEL {
                if required.is_some() {
                    bail!("a method signature has two sentinels");
                }
                required = Some(index);
                code = self.cursor.compressed_u32()?;
            }
            params.push(self.ty_with(code)?);
        }
        let required_param_count = required.unwrap_or(params.len());
        Ok(MethodSig {
            header,
            generic_param_count,
            ret,
            params,
            required_param_count,
        })
    }
}

/// Decodes a method signature (MethodDef, MemberRef, StandAloneSig for `calli`).
/// Like System.Reflection.Metadata, this accepts a property header too.
pub fn method(blob: &[u8]) -> Result<MethodSig> {
    Decoder::new(blob).method_body(None)
}

/// Decodes a property signature. Like System.Reflection.Metadata, this accepts
/// a method header too.
pub fn property(blob: &[u8]) -> Result<MethodSig> {
    Decoder::new(blob).method_body(None)
}

pub fn field(blob: &[u8]) -> Result<TypeSig> {
    let mut decoder = Decoder::new(blob);
    decoder.header(SigKind::Field)?;
    decoder.ty()
}

pub fn locals(blob: &[u8]) -> Result<Vec<TypeSig>> {
    let mut decoder = Decoder::new(blob);
    decoder.header(SigKind::LocalVariables)?;
    let count = decoder.cursor.compressed_u32()?;
    (0..count).map(|_| decoder.ty()).collect()
}

pub fn method_spec(blob: &[u8]) -> Result<Vec<TypeSig>> {
    let mut decoder = Decoder::new(blob);
    decoder.header(SigKind::MethodSpec)?;
    decoder.type_sequence()
}

/// A TypeSpec blob: one type, with no header byte.
pub fn type_spec(blob: &[u8]) -> Result<TypeSig> {
    Decoder::new(blob).ty()
}

impl fmt::Display for TypeSig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Primitive(p) => f.write_str(p.name()),
            Self::Type(kind, token) => {
                let prefix = match (kind, token.table_id()) {
                    (_, Some(TableId::TypeSpec)) => "spec ",
                    (TypeKind::Class, _) => "class ",
                    (TypeKind::ValueType, _) => "valuetype ",
                    (TypeKind::Unspecified, _) => "",
                };
                write!(f, "{prefix}{:#010x}", token.0)
            }
            Self::GenericInst(generic, args) => {
                write!(f, "{generic}<")?;
                write_list(f, args.iter())?;
                f.write_str(">")
            }
            Self::Var(n) => write!(f, "!{n}"),
            Self::MVar(n) => write!(f, "!!{n}"),
            Self::Ptr(t) => write!(f, "{t}*"),
            Self::ByRef(t) => write!(f, "{t}&"),
            Self::SzArray(t) => write!(f, "{t}[]"),
            Self::Array(t, shape) => {
                write!(f, "{t}[rank={};sizes=", shape.rank)?;
                write_list(f, shape.sizes.iter())?;
                f.write_str(";lb=")?;
                write_list(f, shape.lower_bounds.iter())?;
                f.write_str("]")
            }
            Self::FnPtr(sig) => write!(f, "fnptr({sig})"),
            Self::Modified {
                required,
                modifier,
                ty,
            } => {
                let kind = if *required { "modreq" } else { "modopt" };
                write!(f, "{kind}({modifier}) {ty}")
            }
            Self::Pinned(t) => write!(f, "pinned {t}"),
        }
    }
}

impl fmt::Display for MethodSig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{:#04x} g{}] {}(",
            self.header, self.generic_param_count, self.ret
        )?;
        for (index, param) in self.params.iter().enumerate() {
            if index > 0 {
                f.write_str(",")?;
            }
            if index == self.required_param_count {
                f.write_str("...,")?;
            }
            write!(f, "{param}")?;
        }
        f.write_str(")")
    }
}

fn write_list<T: fmt::Display>(
    f: &mut fmt::Formatter<'_>,
    items: impl Iterator<Item = T>,
) -> fmt::Result {
    for (index, item) in items.enumerate() {
        if index > 0 {
            f.write_str(",")?;
        }
        write!(f, "{item}")?;
    }
    Ok(())
}
