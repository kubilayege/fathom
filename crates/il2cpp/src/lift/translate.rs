//! Ghidra's analysed p-code of one IL2CPP method, as IL.
//!
//! Ghidra has already turned the ARM64 code into SSA and merged its
//! values into high variables, so every high variable becomes an IL local
//! (or the argument it starts as) and MULTIEQUAL and INDIRECT need no
//! code. What remains is to read IL2CPP's code generation back:
//!
//! - addresses off an object of a known class are its fields, off a
//!   class's `static_fields` its static fields, off an array its length
//!   and elements;
//! - a call to a managed method's code is a call of that method, and an
//!   indirect call through `obj->klass->vtable[slot]` a virtual call;
//! - metadata usage variables are string literals and classes;
//! - `il2cpp_codegen_object_new` followed by a constructor call is `new`;
//! - the checks C# implies (null, bounds, class initialisation, method
//!   metadata initialisation) are dropped with the branches that lead to
//!   them.
//!
//! Anything else fails the method, which then keeps a `throw null` body.

use super::ghidra::Slot;
use super::il::Asm;
use super::runtime::{Helper, Runtime, Usage};
use crate::assemblies::{Emitter, throw_null};
use crate::metadata::NONE;
use crate::registration::{Ty, TypeUse, kind};
use fathom_cil::sig::TypeSig;
use fathom_cil::write::{self, Body};
use fathom_cil::{TableId, Token};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::block::BlockId;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::{OpId, PcodeOp};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;
use std::collections::{HashMap, HashSet};

type R<T> = Result<T, String>;

macro_rules! fail {
    ($($t:tt)*) => { return Err(format!($($t)*)) };
}

/// Where `Il2CppClass` keeps what compiled code reads.
#[derive(Clone, Copy, Debug)]
pub struct ClassLayout {
    pub static_fields: i64,
    pub vtable: i64,
}

/// One parameter of the method being lifted, `this` included.
#[derive(Clone, Debug)]
pub struct Param {
    pub ty: TypeUse,
    pub slot: Slot,
}

pub struct Signature {
    pub params: Vec<Param>,
    pub ret: TypeUse,
    pub is_static: bool,
}

/// What a p-code value stands for.
#[derive(Clone, Debug, PartialEq)]
enum Sem {
    /// A value C# has: a local, an argument or a constant.
    Value,
    /// A metadata usage variable's value.
    Usage(Usage),
    /// A global that is not a usage variable (a method's initialised flag).
    Global(u64),
    /// The address of a metadata usage variable, read from the GOT.
    UsageAddr(u64),
    /// `obj->klass`.
    Klass(VarnodeId),
    /// `obj->klass->vtable[slot].methodPtr` (or `.method`).
    VSlot {
        object: VarnodeId,
        slot: i64,
        method: bool,
    },
    /// The static fields of a class (Il2CppType index).
    Statics(u32),
    /// An address within something.
    Addr(Addr),
    /// A new object before its constructor ran (Il2CppType index).
    Uninit(u32),
    /// The hidden `MethodInfo*` argument.
    MethodInfo,
    /// A value nothing in C# corresponds to (a class-initialised flag).
    Ignore,
}

#[derive(Clone, Debug, PartialEq)]
enum Base {
    Object(VarnodeId),
    /// A stack slot, by its offset from the incoming stack pointer.
    Stack(u64),
    Statics(u32),
    Klass(VarnodeId),
    Class(u32),
}

#[derive(Clone, Debug, PartialEq)]
struct Addr {
    base: Base,
    offset: i64,
    /// (index value, scale)
    index: Option<(VarnodeId, i64)>,
}

/// What an address resolves to.
enum Place {
    /// A local variable kept on the stack.
    Stack(u64),
    Field {
        owner: u32,
        field: u32,
        owner_ty: Ty,
        ty: Ty,
        object: VarnodeId,
    },
    Static {
        owner: u32,
        field: u32,
        owner_ty: Ty,
        ty: Ty,
    },
    Length(VarnodeId),
    Element {
        array: VarnodeId,
        index: Option<VarnodeId>,
        constant: i64,
        element: Ty,
    },
}

pub struct Translator<'x, 'e, 'a, 'r> {
    f: &'x Funcdata,
    arch: &'x Architecture,
    e: &'e mut Emitter<'a>,
    rt: &'x Runtime<'r>,
    sig: &'x Signature,
    layout: ClassLayout,
    asm: Asm,
    labels: HashMap<i32, usize>,
    locals: Vec<TypeSig>,
    local_of: HashMap<u32, u16>,
    arg_of_high: HashMap<u32, u16>,
    arg_of_input: HashMap<VarnodeId, Option<u16>>,
    sem_memo: HashMap<VarnodeId, Sem>,
    ty_memo: HashMap<VarnodeId, Option<Ty>>,
    in_progress: HashSet<VarnodeId>,
    /// Written varnodes per high variable.
    members: HashMap<u32, Vec<VarnodeId>>,
    /// High variables something written reads.
    needed: HashSet<u32>,
}

fn high_key(f: &Funcdata, v: VarnodeId) -> Option<u32> {
    f.vn(v).get_high_option().map(|h| {
        let text = format!("{h:?}");
        text.chars()
            .filter(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .unwrap_or(u32::MAX)
    })
}

fn int_ty(size: i32) -> Ty {
    Ty::Primitive(match size {
        1 => kind::U1,
        2 => kind::I2,
        8 => kind::I8,
        _ => kind::I4,
    })
}

fn is_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Primitive(k) => matches!(*k, kind::STRING | kind::OBJECT),
        Ty::Def { value_type, .. } | Ty::GenericInst { value_type, .. } => !value_type,
        Ty::SzArray(_) | Ty::Array(..) => true,
        _ => false,
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub fn new(
        f: &'x Funcdata,
        arch: &'x Architecture,
        e: &'e mut Emitter<'a>,
        rt: &'x Runtime<'r>,
        sig: &'x Signature,
        layout: ClassLayout,
    ) -> Self {
        Self {
            f,
            arch,
            e,
            rt,
            sig,
            layout,
            asm: Asm::default(),
            labels: HashMap::new(),
            locals: Vec::new(),
            local_of: HashMap::new(),
            arg_of_high: HashMap::new(),
            arg_of_input: HashMap::new(),
            sem_memo: HashMap::new(),
            ty_memo: HashMap::new(),
            in_progress: HashSet::new(),
            members: HashMap::new(),
            needed: HashSet::new(),
        }
    }

    fn op(&self, id: OpId) -> &'x PcodeOp {
        self.f.op(id)
    }

    fn def(&self, v: VarnodeId) -> Option<&'x PcodeOp> {
        self.f.vn(v).get_def().map(|d| self.f.op(d))
    }

    /// The address a direct call calls.
    fn target(&self, op: &PcodeOp) -> u64 {
        let v = self.f.vn(op.get_in(0));
        if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
            let id = ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
            return self.f.call_spec(id).get_entry_address().get_offset();
        }
        v.get_offset()
    }

    fn constant(&self, v: VarnodeId) -> Option<u64> {
        let n = self.f.vn(v);
        n.is_constant().then(|| n.get_offset())
    }

    fn register(&self, v: VarnodeId) -> Option<String> {
        let n = self.f.vn(v);
        let space = n.get_space()?;
        if space.get_name() != "register" {
            return None;
        }
        Some(
            self.arch
                .translate
                .as_ref()?
                .get_register_name(space, n.get_offset(), n.get_size()),
        )
    }

    fn space(&self, v: VarnodeId) -> String {
        self.f
            .vn(v)
            .get_space()
            .map_or(String::new(), |s| s.get_name().to_string())
    }

    /// The IL argument an input varnode is, or None for the hidden
    /// `MethodInfo*`.
    fn input_arg(&mut self, v: VarnodeId) -> R<Option<u16>> {
        if let Some(&known) = self.arg_of_input.get(&v) {
            return Ok(known);
        }
        let name = self.register(v).ok_or("an input that is not a register")?;
        let (float, number) = match name.as_bytes().first() {
            Some(b'x' | b'w') => (
                false,
                name[1..]
                    .parse::<u32>()
                    .map_err(|_| format!("input {name}"))?,
            ),
            Some(b's' | b'd' | b'q' | b'v' | b'h') => (
                true,
                name[1..]
                    .parse::<u32>()
                    .map_err(|_| format!("input {name}"))?,
            ),
            _ => fail!("input register {name}"),
        };
        let (mut ints, mut floats) = (0u32, 0u32);
        let mut found = None;
        for (i, p) in self.sig.params.iter().enumerate() {
            match p.slot {
                Slot::Float(_) => {
                    if float && floats == number {
                        found = Some(Some(i as u16));
                    }
                    floats += 1;
                }
                Slot::Struct(..) => fail!("a struct parameter"),
                _ => {
                    if !float && ints == number {
                        found = Some(Some(i as u16));
                    }
                    ints += 1;
                }
            }
        }
        // The hidden MethodInfo, or a register a tail call leaves as it
        // was: nothing C# reads.
        if !float && number >= ints {
            found = Some(None);
        }
        let found = found.ok_or_else(|| format!("input {name} is no parameter"))?;
        self.arg_of_input.insert(v, found);
        Ok(found)
    }

    // ---- semantics -------------------------------------------------------

    fn sem(&mut self, v: VarnodeId) -> R<Sem> {
        if let Some(s) = self.sem_memo.get(&v) {
            return Ok(s.clone());
        }
        if !self.in_progress.insert(v) {
            return Ok(Sem::Value);
        }
        let result = self.compute_sem(v);
        self.in_progress.remove(&v);
        let s = result?;
        self.sem_memo.insert(v, s.clone());
        Ok(s)
    }

    fn compute_sem(&mut self, v: VarnodeId) -> R<Sem> {
        let n = self.f.vn(v);
        if n.is_constant() {
            return Ok(Sem::Value);
        }
        if self.space(v) == "ram" {
            let address = n.get_offset();
            if let Some(u) = self.rt.usage(address) {
                return Ok(Sem::Usage(u));
            }
            // A GOT slot holding a usage variable's address.
            if n.get_size() == 8
                && let Some(target) = self.rt.image.pointer(address)
                && self.rt.usage(target).is_some()
            {
                return Ok(Sem::UsageAddr(target));
            }
            return Ok(Sem::Global(address));
        }
        if n.is_input() {
            return Ok(match self.input_arg(v)? {
                Some(_) => Sem::Value,
                None => Sem::MethodInfo,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(Sem::Value);
        };
        let input = |i: i32| op.get_in(i);
        Ok(match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => match self.sem(input(0))? {
                Sem::Value => Sem::Value,
                other => other,
            },
            OpCode::Multiequal => {
                let mut first = None;
                for i in 0..op.num_input() {
                    let s = self.sem(input(i))?;
                    if s != Sem::Value {
                        first.get_or_insert(s);
                    }
                }
                first.unwrap_or(Sem::Value)
            }
            OpCode::IntAdd | OpCode::Ptradd | OpCode::Ptrsub => match self.address(v)? {
                Some(a) => Sem::Addr(a),
                None => Sem::Value,
            },
            OpCode::Load => {
                let ptr = input(1);
                if let Some(c) = self.constant(ptr)
                    && let Some(u) = self.rt.usage(c)
                {
                    return Ok(Sem::Usage(u));
                }
                match self.sem(ptr)? {
                    Sem::UsageAddr(at) => Sem::Usage(self.rt.usage(at).ok_or("usage")?),
                    Sem::Value if self.is_object(ptr)? => Sem::Klass(ptr),
                    Sem::Addr(a) => match (&a.base, a.index) {
                        (Base::Object(o), None) if a.offset == 0 => Sem::Klass(*o),
                        (Base::Klass(o), None) if a.offset >= self.layout.vtable => {
                            let delta = a.offset - self.layout.vtable;
                            Sem::VSlot {
                                object: *o,
                                slot: delta / 16,
                                method: delta % 16 == 8,
                            }
                        }
                        (Base::Class(t), None) if a.offset == self.layout.static_fields => {
                            Sem::Statics(*t)
                        }
                        (Base::Class(_), _) => Sem::Ignore,
                        _ => Sem::Value,
                    },
                    Sem::Usage(Usage::Class(t)) => {
                        let _ = t;
                        Sem::Ignore
                    }
                    _ => Sem::Value,
                }
            }
            OpCode::Call => {
                let target = self.f.vn(input(0)).get_offset();
                match self.rt.helper(target) {
                    Some(Helper::ObjectNew) => match self.sem(input(1))? {
                        Sem::Usage(Usage::Class(t)) => Sem::Uninit(t),
                        _ => fail!("object_new of an unknown class"),
                    },
                    _ => Sem::Value,
                }
            }
            _ => Sem::Value,
        })
    }

    /// Whether `v` is an object reference.
    fn is_object(&mut self, v: VarnodeId) -> R<bool> {
        Ok(self.ty(v)?.is_some_and(|t| is_ref(&t)))
    }

    /// The address `v` computes, when its base is an object, a class or
    /// a class's statics.
    fn address(&mut self, v: VarnodeId) -> R<Option<Addr>> {
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        let (base, mut offset, mut index) = match op.code() {
            OpCode::Ptrsub if self.register(op.get_in(0)).as_deref() == Some("sp") => {
                return Ok(self.constant(op.get_in(1)).map(|c| Addr {
                    base: Base::Stack(c),
                    offset: 0,
                    index: None,
                }));
            }
            OpCode::Ptrsub => match self.constant(op.get_in(1)) {
                Some(c) => (op.get_in(0), c as i64, None),
                None => return Ok(None),
            },
            OpCode::Ptradd => {
                let scale = self.constant(op.get_in(2)).unwrap_or(1) as i64;
                match self.constant(op.get_in(1)) {
                    Some(c) => (op.get_in(0), c as i64 * scale, None),
                    None => {
                        let (index, offset) = self.linear(op.get_in(1));
                        (
                            op.get_in(0),
                            offset * scale,
                            index.map(|(i, s)| (i, s * scale)),
                        )
                    }
                }
            }
            OpCode::IntAdd => {
                let (a, b) = (op.get_in(0), op.get_in(1));
                match (self.constant(a), self.constant(b)) {
                    (_, Some(c)) => (a, c as i64, None),
                    (Some(c), _) => (b, c as i64, None),
                    _ => {
                        // base + index * scale + offset
                        let (base, scaled) = if self.base_of(a)?.is_some() {
                            (a, b)
                        } else {
                            (b, a)
                        };
                        let (index, offset) = self.linear(scaled);
                        (base, offset, index)
                    }
                }
            }
            OpCode::Copy | OpCode::Cast => {
                return match self.sem(op.get_in(0))? {
                    Sem::Addr(a) => Ok(Some(a)),
                    _ => Ok(None),
                };
            }
            _ => return Ok(None),
        };
        // Nested address arithmetic.
        if let Sem::Addr(inner) = self.sem(base)? {
            offset += inner.offset;
            if inner.index.is_some() {
                if index.is_some() {
                    return Ok(None);
                }
                index = inner.index;
            }
            return Ok(Some(Addr {
                base: inner.base,
                offset,
                index,
            }));
        }
        let Some(base) = self.base_of(base)? else {
            return Ok(None);
        };
        Ok(Some(Addr {
            base,
            offset,
            index,
        }))
    }

    fn base_of(&mut self, v: VarnodeId) -> R<Option<Base>> {
        Ok(match self.sem(v)? {
            Sem::Value | Sem::Uninit(_) if self.is_object(v)? => Some(Base::Object(v)),
            Sem::Statics(t) => Some(Base::Statics(t)),
            Sem::Klass(o) => Some(Base::Klass(o)),
            Sem::Usage(Usage::Class(t)) => Some(Base::Class(t)),
            _ => None,
        })
    }

    /// `i * s + c` (or with `i << k`) as ((i, s), c).
    fn linear(&self, v: VarnodeId) -> (Option<(VarnodeId, i64)>, i64) {
        if let Some(op) = self.def(v)
            && op.code() == OpCode::IntAdd
        {
            if let Some(c) = self.constant(op.get_in(1)) {
                let (index, offset) = self.linear(op.get_in(0));
                return (index, offset + c as i64);
            }
            if let Some(c) = self.constant(op.get_in(0)) {
                let (index, offset) = self.linear(op.get_in(1));
                return (index, offset + c as i64);
            }
        }
        if let Some(c) = self.constant(v) {
            return (None, c as i64);
        }
        (Some(self.scaled(v)), 0)
    }

    /// `i * s` or `i << k` as (i, s).
    fn scaled(&self, v: VarnodeId) -> (VarnodeId, i64) {
        if let Some(op) = self.def(v) {
            match op.code() {
                OpCode::IntMult => {
                    if let Some(c) = self.constant(op.get_in(1)) {
                        return (op.get_in(0), c as i64);
                    }
                }
                OpCode::IntLeft => {
                    if let Some(c) = self.constant(op.get_in(1)) {
                        return (op.get_in(0), 1 << c);
                    }
                }
                OpCode::IntSext | OpCode::IntZext | OpCode::Cast => {
                    return self.scaled(op.get_in(0));
                }
                _ => {}
            }
        }
        (v, 1)
    }

    // ---- types -----------------------------------------------------------

    fn ty(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        if let Some(t) = self.ty_memo.get(&v) {
            return Ok(t.clone());
        }
        if !self.in_progress.insert(v) {
            return Ok(None);
        }
        let result = self.compute_ty(v);
        self.in_progress.remove(&v);
        let mut t = result?;
        // A merged variable takes the type its other members have.
        if t.is_none()
            && let Some(h) = high_key(self.f, v)
            && let Some(members) = self.members.get(&h).cloned()
        {
            for m in members {
                if m != v && !self.in_progress.contains(&m) {
                    self.in_progress.insert(v);
                    let other = self.compute_ty(m);
                    self.in_progress.remove(&v);
                    if let Ok(Some(found)) = other {
                        t = Some(found);
                        break;
                    }
                }
            }
        }
        self.ty_memo.insert(v, t.clone());
        Ok(t)
    }

    fn compute_ty(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        let n = self.f.vn(v);
        let size = n.get_size();
        if n.is_constant() {
            return Ok(None);
        }
        if n.is_input() && self.space(v) != "ram" {
            return Ok(match self.input_arg(v)? {
                Some(i) => Some(self.sig.params[i as usize].ty.ty.clone()),
                None => None,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        let float = |s: i32| Some(Ty::Primitive(if s == 4 { kind::R4 } else { kind::R8 }));
        Ok(match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => self.ty(op.get_in(0))?,
            OpCode::Multiequal => {
                let mut found = None;
                for i in 0..op.num_input() {
                    if let Some(t) = self.ty(op.get_in(i))? {
                        found = Some(t);
                        break;
                    }
                }
                found
            }
            OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::IntLess
            | OpCode::IntLessequal
            | OpCode::IntSless
            | OpCode::IntSlessequal
            | OpCode::FloatEqual
            | OpCode::FloatNotequal
            | OpCode::FloatLess
            | OpCode::FloatLessequal
            | OpCode::FloatNan
            | OpCode::BoolNegate
            | OpCode::BoolAnd
            | OpCode::BoolOr
            | OpCode::BoolXor => Some(Ty::Primitive(kind::BOOLEAN)),
            OpCode::FloatAdd
            | OpCode::FloatSub
            | OpCode::FloatMult
            | OpCode::FloatDiv
            | OpCode::FloatNeg
            | OpCode::FloatAbs
            | OpCode::FloatSqrt
            | OpCode::FloatInt2float
            | OpCode::FloatFloat2float => float(size),
            OpCode::Load => match self.place_of(op.get_in(1))? {
                Some(
                    Place::Field { ty, .. }
                    | Place::Static { ty, .. }
                    | Place::Element { element: ty, .. },
                ) => Some(ty),
                Some(Place::Length(_)) => Some(Ty::Primitive(kind::I4)),
                Some(Place::Stack(_)) | None => None,
            },
            OpCode::Call => {
                let target = self.target(op);
                match self.callee(op)? {
                    Some(c) => Some(c.ret.clone()),
                    None => match self.rt.helper(target) {
                        Some(Helper::Box) => Some(Ty::Primitive(kind::OBJECT)),
                        Some(Helper::ObjectNew | Helper::NewArray) => {
                            match self.sem(op.get_in(1))? {
                                Sem::Usage(Usage::Class(t)) => Some(self.rt.registration.ty(t)),
                                _ => None,
                            }
                        }
                        _ => None,
                    },
                }
            }
            OpCode::Callind => match self.sem(op.get_in(0))? {
                Sem::VSlot { object, slot, .. } => self
                    .virtual_method(object, slot)?
                    .map(|(m, owner)| self.return_type(m, &owner)),
                _ => None,
            },
            OpCode::IntZext | OpCode::IntSext | OpCode::Subpiece | OpCode::FloatTrunc => {
                Some(int_ty(size))
            }
            _ if size <= 8 => Some(int_ty(size)),
            _ => None,
        })
    }

    // ---- members ---------------------------------------------------------

    /// The instance field of `ty` (or a base) at `offset`.
    fn instance_field(&self, ty: &Ty, offset: i64) -> Option<(u32, u32, Ty, Ty)> {
        let mut current = ty.clone();
        for _ in 0..32 {
            let (def, args) = match &current {
                Ty::Def { def, .. } => (*def, Vec::new()),
                Ty::GenericInst { def, args, .. } => (*def, args.clone()),
                Ty::Primitive(kind::STRING) => {
                    (*self.e.layout.primitives.get(&kind::STRING)?, Vec::new())
                }
                _ => return None,
            };
            let d = self.rt.metadata.type_def(def)?;
            for i in 0..u32::from(d.field_count) {
                let field = self.rt.metadata.field(d.field_start + i)?;
                let use_ = self.rt.registration.type_use(field.type_index);
                if use_.attrs & 0x10 != 0 || !args.is_empty() {
                    continue;
                }
                if self.rt.registration.field_offset(def, i) == Some(offset as i32) {
                    return Some((def, i, current.clone(), use_.ty));
                }
            }
            if d.parent == NONE {
                return None;
            }
            current = self.rt.registration.ty(d.parent);
        }
        None
    }

    fn static_field(&self, t: u32, offset: i64) -> Option<(u32, u32, Ty, Ty)> {
        let ty = self.rt.registration.ty(t);
        let def = match &ty {
            Ty::Def { def, .. } => *def,
            _ => return None,
        };
        let d = self.rt.metadata.type_def(def)?;
        for i in 0..u32::from(d.field_count) {
            let field = self.rt.metadata.field(d.field_start + i)?;
            let use_ = self.rt.registration.type_use(field.type_index);
            if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 {
                continue;
            }
            if self.rt.registration.field_offset(def, i) == Some(offset as i32) {
                return Some((def, i, ty.clone(), use_.ty));
            }
        }
        None
    }

    fn place_of(&mut self, ptr: VarnodeId) -> R<Option<Place>> {
        let addr = match self.sem(ptr)? {
            Sem::Addr(a) => a,
            Sem::Statics(t) => Addr {
                base: Base::Statics(t),
                offset: 0,
                index: None,
            },
            Sem::Value if self.is_object(ptr)? => Addr {
                base: Base::Object(ptr),
                offset: 0,
                index: None,
            },
            _ => return Ok(None),
        };
        Ok(match &addr.base {
            Base::Stack(slot) if addr.index.is_none() => {
                Some(Place::Stack(slot.wrapping_add(addr.offset as u64)))
            }
            Base::Object(o) => {
                let Some(ty) = self.ty(*o)? else {
                    return Ok(None);
                };
                match &ty {
                    Ty::SzArray(element) => {
                        if addr.offset == 0x18 && addr.index.is_none() {
                            Some(Place::Length(*o))
                        } else if addr.offset >= 0x20 {
                            let size = self.element_size(element);
                            let (index, scale) = match addr.index {
                                Some((i, s)) => (Some(i), s),
                                None => (None, size),
                            };
                            if scale != size {
                                return Ok(None);
                            }
                            Some(Place::Element {
                                array: *o,
                                index,
                                constant: (addr.offset - 0x20) / size,
                                element: (**element).clone(),
                            })
                        } else {
                            None
                        }
                    }
                    _ if addr.index.is_none() => {
                        self.instance_field(&ty, addr.offset)
                            .map(|(owner, field, owner_ty, ty)| Place::Field {
                                owner,
                                field,
                                owner_ty,
                                ty,
                                object: *o,
                            })
                    }
                    _ => None,
                }
            }
            Base::Statics(t) if addr.index.is_none() => {
                self.static_field(*t, addr.offset)
                    .map(|(owner, field, owner_ty, ty)| Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ty,
                    })
            }
            _ => None,
        })
    }

    fn element_size(&self, element: &Ty) -> i64 {
        match element {
            Ty::Primitive(kind::BOOLEAN | kind::I1 | kind::U1) => 1,
            Ty::Primitive(kind::CHAR | kind::I2 | kind::U2) => 2,
            Ty::Primitive(kind::I4 | kind::U4 | kind::R4) => 4,
            Ty::Def {
                def,
                value_type: true,
            } => {
                if self.rt.metadata.type_def(*def).is_some_and(|d| d.is_enum()) {
                    4
                } else {
                    self.rt
                        .registration
                        .type_size(*def)
                        .map_or(8, |s| i64::from(s.0) - 16)
                }
            }
            _ => 8,
        }
    }

    fn field_token(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> Token {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let parent = match owner_ty {
            Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(owner_ty)),
            _ => None,
        };
        self.e.field_ref(owner, index, parent)
    }

    // ---- calls -----------------------------------------------------------

    fn return_type(&self, m: u32, _owner: &Ty) -> Ty {
        self.rt.metadata.method(m).map_or(Ty::Unknown, |method| {
            self.rt.registration.ty(method.return_type)
        })
    }

    /// The managed method a direct call calls.
    fn callee(&mut self, op: &PcodeOp) -> R<Option<Callee>> {
        let target = self.target(op);
        let candidates = self.rt.methods.get(&target).cloned().unwrap_or_default();
        let specs = self.rt.specs.get(&target).cloned().unwrap_or_default();
        if candidates.is_empty() && specs.is_empty() {
            return Ok(None);
        }
        // The hidden MethodInfo argument names the method when given.
        let last = op.get_in(op.num_input() - 1);
        let hint = if op.num_input() > 1 {
            self.sem(last)?
        } else {
            Sem::Value
        };
        let (method, spec) = match hint {
            Sem::Usage(Usage::Method(m)) => (m, None),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec))
            }
            _ => match candidates.first() {
                Some(&m) => (m, None),
                None => {
                    let spec = self
                        .rt
                        .registration
                        .method_spec(specs[0])
                        .ok_or("a method spec")?;
                    (spec.method, Some(spec))
                }
            },
        };
        let m = self.rt.metadata.method(method).ok_or("callee method")?;
        let ret = self.rt.registration.ty(m.return_type);
        Ok(Some(Callee {
            method,
            spec,
            ret,
            is_static: m.flags & 0x10 != 0,
        }))
    }

    /// The method in `slot` of the vtable of `object`'s static type.
    fn virtual_method(&mut self, object: VarnodeId, slot: i64) -> R<Option<(u32, Ty)>> {
        let Some(ty) = self.ty(object)? else {
            return Ok(None);
        };
        let (def, owner) = match &ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => (*def, ty.clone()),
            Ty::Primitive(kind::STRING) => match self.e.layout.primitives.get(&kind::STRING) {
                Some(&d) => (d, ty.clone()),
                None => return Ok(None),
            },
            Ty::Primitive(kind::OBJECT) => match self.e.layout.primitives.get(&kind::OBJECT) {
                Some(&d) => (d, ty.clone()),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let d = self.rt.metadata.type_def(def).ok_or("type")?;
        if slot < 0 || slot >= i64::from(d.vtable_count) {
            return Ok(None);
        }
        let encoded = self
            .rt
            .metadata
            .vtable_method(d.vtable_start + slot as u32)
            .ok_or("vtable")?;
        if encoded >> 29 != 3 {
            return Ok(None);
        }
        let method = (encoded & 0x1fff_fffe) >> 1;
        // Call the slot's first declaration, as C# does: walk up to the
        // newslot method it overrides.
        let mut found = method;
        let mut current = ty.clone();
        for _ in 0..32 {
            let (cdef, _) = match &current {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => (*def, ()),
                _ => break,
            };
            let cd = self.rt.metadata.type_def(cdef).ok_or("type")?;
            for i in 0..u32::from(cd.method_count) {
                let mi = cd.method_start + i;
                if let Some(mm) = self.rt.metadata.method(mi)
                    && i64::from(mm.slot) == slot
                    && mm.flags & 0x40 != 0
                {
                    found = mi;
                }
            }
            if cd.parent == NONE {
                break;
            }
            current = self.rt.registration.ty(cd.parent);
        }
        Ok(Some((found, owner)))
    }

    fn method_token(
        &mut self,
        method: u32,
        spec: Option<&crate::registration::MethodSpec>,
    ) -> Token {
        match spec {
            None => self.e.method_ref(method, None),
            Some(spec) => {
                let owner = self.e.layout.method_owner[method as usize];
                let parent = if spec.class_args.is_empty() {
                    None
                } else {
                    let value_type = self
                        .rt
                        .metadata
                        .type_def(owner)
                        .is_some_and(|d| d.is_value_type());
                    let ty = Ty::GenericInst {
                        def: owner,
                        value_type,
                        args: spec.class_args.clone(),
                    };
                    Some(self.e.type_def_or_ref(&ty))
                };
                let base = self.e.method_ref(method, parent);
                if spec.method_args.is_empty() {
                    base
                } else {
                    self.e.method_spec(base, &spec.method_args)
                }
            }
        }
    }

    // ---- locals and loads -----------------------------------------------

    fn sig_of(&mut self, ty: &Ty) -> TypeSig {
        self.e.sig(ty)
    }

    /// The local or argument holding the value of high variable `h`.
    fn slot_of(&mut self, v: VarnodeId) -> R<Holder> {
        let h = high_key(self.f, v).ok_or("a value without a high variable")?;
        if let Some(&a) = self.arg_of_high.get(&h) {
            return Ok(Holder::Arg(a));
        }
        if let Some(&l) = self.local_of.get(&h) {
            return Ok(Holder::Local(l));
        }
        let ty = match self.ty(v)? {
            Some(t) => t,
            None => int_ty(self.f.vn(v).get_size()),
        };
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(h, l);
        Ok(Holder::Local(l))
    }

    /// Pushes the value of `v`, as type `want` when known.
    fn load(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        let n = self.f.vn(v);
        if n.is_constant() {
            let value = n.get_offset();
            let size = n.get_size();
            match want {
                Some(t) if is_ref(t) => {
                    if value != 0 {
                        fail!("a non-null constant reference");
                    }
                    self.asm.ldnull();
                }
                Some(Ty::Primitive(kind::R4)) => self.asm.ldc_r4(f32::from_bits(value as u32)),
                Some(Ty::Primitive(kind::R8)) => self.asm.ldc_r8(f64::from_bits(value)),
                Some(Ty::Primitive(kind::I8 | kind::U8)) => self.asm.ldc_i8(value as i64),
                _ if size == 8 => self.asm.ldc_i8(value as i64),
                _ => self.asm.ldc_i4(value as i32),
            }
            return Ok(());
        }
        match self.sem(v)? {
            Sem::Value => {}
            // A new object, once its constructor ran.
            Sem::Uninit(_) => {}
            // The address of a field or element: a managed pointer.
            Sem::Addr(_) | Sem::Statics(_) => {
                return match self.place_of(v)? {
                    Some(Place::Stack(slot)) => {
                        let local = self.stack_local(slot, want)?;
                        self.asm.ldloca(local);
                        Ok(())
                    }
                    Some(Place::Field {
                        owner,
                        field,
                        owner_ty,
                        object,
                        ..
                    }) => {
                        self.load(object, None)?;
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.ldflda(token);
                        Ok(())
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ..
                    }) => {
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.ldsflda(token);
                        Ok(())
                    }
                    Some(Place::Element {
                        array,
                        index,
                        constant,
                        element,
                    }) => {
                        self.load(array, None)?;
                        self.element_index(index, constant)?;
                        let token = self.e.type_def_or_ref(&element);
                        self.asm.ldelema(token);
                        Ok(())
                    }
                    _ => fail!("an address not understood used as a value"),
                };
            }
            // A field handle: `ldtoken` of the field.
            Sem::Usage(Usage::Field(type_index, field)) => {
                let owner = match self.rt.registration.ty(type_index) {
                    Ty::Def { def, .. } => def,
                    _ => fail!("a field handle of a generic type"),
                };
                let index = self.rt.metadata.type_def(owner).ok_or("type")?.field_start + field;
                let token = self.e.field_ref(owner, index, None);
                self.asm.ldtoken(token);
                return Ok(());
            }
            Sem::Usage(Usage::String(index)) => {
                let text = self
                    .rt
                    .metadata
                    .string_literal(index)
                    .ok_or("string literal")?
                    .to_string();
                let token = self.e.builder.user_string(&text);
                self.asm.ldstr(token);
                return Ok(());
            }
            other => fail!("a value standing for {other:?} used as a value"),
        }
        if n.is_input() {
            match self.input_arg(v)? {
                Some(a) => {
                    self.asm.ldarg(a);
                    return Ok(());
                }
                None => fail!("the MethodInfo argument used as a value"),
            }
        }
        match self.slot_of(v)? {
            Holder::Arg(a) => self.asm.ldarg(a),
            Holder::Local(l) => self.asm.ldloc(l),
        }
        Ok(())
    }

    /// The local a stack slot lives in: the high variable Ghidra made of
    /// it, or a new local of the type the use wants.
    fn stack_local(&mut self, slot: u64, want: Option<&Ty>) -> R<u16> {
        let found = self
            .members
            .values()
            .flatten()
            .copied()
            .find(|&m| self.space(m) == "stack" && self.f.vn(m).get_offset() == slot);
        if let Some(m) = found
            && let Holder::Local(l) = self.slot_of(m)?
        {
            return Ok(l);
        }
        let key = u32::MAX - (slot as u32 & 0xffff);
        if let Some(&l) = self.local_of.get(&key) {
            return Ok(l);
        }
        let ty = want.cloned().ok_or("a stack slot of unknown type")?;
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(key, l);
        Ok(l)
    }

    /// Pops into the holder of `v`.
    fn store(&mut self, v: VarnodeId) -> R<()> {
        match self.slot_of(v)? {
            Holder::Arg(a) => self.asm.starg(a),
            Holder::Local(l) => self.asm.stloc(l),
        }
        Ok(())
    }

    // ---- blocks ----------------------------------------------------------

    fn block_index(&self, b: BlockId) -> i32 {
        self.f.block(b).get_index()
    }

    /// Whether a block does nothing C# shows: metadata initialisation,
    /// class initialisation, flag updates.
    fn skippable(&mut self, ops: &[OpId]) -> R<bool> {
        for &o in ops {
            let op = self.op(o);
            match op.code() {
                OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                OpCode::Copy if op.get_out().is_some_and(|out| self.space(out) == "ram") => {}
                // Register moves around the calls.
                OpCode::Copy | OpCode::Cast if !self.f.vn(op.get_in(0)).is_constant() => {}
                OpCode::Call => {
                    let target = self.target(op);
                    if !(self.is_metadata_init(op)?
                        || self.rt.helper(target) == Some(Helper::ClassInit))
                    {
                        return Ok(false);
                    }
                }
                _ => {
                    if let Some(out) = op.get_out()
                        && self.sem(out)? != Sem::Value
                    {
                        continue;
                    }
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Whether a block only raises one of the runtime's exceptions.
    fn raises(&mut self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(self.rt.helper(self.target(op)), Some(Helper::RaiseNamed(_)))
        })
    }

    /// A call that initialises metadata usage variables.
    fn is_metadata_init(&mut self, op: &PcodeOp) -> R<bool> {
        if op.num_input() != 2
            || op
                .get_out()
                .is_some_and(|o| !self.f.vn(o).descend().is_empty())
        {
            return Ok(false);
        }
        let arg = op.get_in(1);
        if let Sem::UsageAddr(_) = self.sem(arg)? {
            return Ok(true);
        }
        if !self.f.vn(arg).is_constant() {
            return Ok(false);
        }
        Ok(self.rt.usage(self.f.vn(arg).get_offset()).is_some())
    }

    pub fn run(mut self) -> R<Body> {
        let f = self.f;
        let by_block = super::dump::ops_by_block(f);
        // Written varnodes per high variable, for merged types.
        for ops in by_block.values() {
            for &o in ops {
                if let Some(out) = f.op(o).get_out()
                    && let Some(h) = high_key(f, out)
                {
                    self.members.entry(h).or_default().push(out);
                }
            }
        }
        // Parameters reassigned in the body keep their argument.
        let mut inputs = Vec::new();
        let mut id = f.begin_op_alive();
        while let Some(o) = id {
            let op = f.op(o);
            for i in 0..op.num_input() {
                let v = op.get_in(i);
                if f.vn(v).is_input() && self.space(v) == "register" {
                    inputs.push(v);
                }
            }
            id = f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
        }
        for v in inputs {
            if let Some(Some(a)) = self.input_arg(v).ok()
                && let Some(h) = high_key(f, v)
            {
                self.arg_of_high.insert(h, a);
            }
        }
        let graph = f.block(f.get_basic_blocks());
        let blocks: Vec<BlockId> = (0..graph.get_size()).map(|i| graph.get_block(i)).collect();
        let by_index: HashMap<i32, BlockId> =
            blocks.iter().map(|&b| (self.block_index(b), b)).collect();
        // Successors after dropping implied checks.
        let mut successors: HashMap<i32, Vec<i32>> = HashMap::new();
        let mut forced: HashMap<i32, i32> = HashMap::new();
        for &b in &blocks {
            let index = self.block_index(b);
            let fb = f.block(b);
            let outs: Vec<i32> = (0..fb.size_out())
                .map(|i| self.block_index(fb.get_out(i)))
                .collect();
            if outs.len() == 2 {
                let empty = Vec::new();
                for (keep, drop) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let dropped = by_block.get(&drop).unwrap_or(&empty).clone();
                    let skip_to_keep = self.skippable(&dropped)?
                        && f.block(by_index[&drop]).size_out() == 1
                        && self.block_index(f.block(by_index[&drop]).get_out(0)) == keep;
                    if self.raises(&dropped) || skip_to_keep {
                        forced.insert(index, keep);
                        break;
                    }
                }
            }
            successors.insert(
                index,
                match forced.get(&index) {
                    Some(&k) => vec![k],
                    None => outs,
                },
            );
        }
        // Blocks reached from the entry.
        let entry = self.block_index(blocks[0]);
        let mut reached = HashSet::new();
        let mut work = vec![entry];
        while let Some(b) = work.pop() {
            if reached.insert(b) {
                work.extend(successors.get(&b).cloned().unwrap_or_default());
            }
        }
        let mut order: Vec<i32> = blocks
            .iter()
            .map(|&b| self.block_index(b))
            .filter(|b| reached.contains(b))
            .collect();
        order.sort_unstable();
        if order.first() != Some(&entry) {
            order.retain(|&b| b != entry);
            order.insert(0, entry);
        }
        for &b in &order {
            let label = self.asm.label();
            self.labels.insert(b, label);
        }
        // What the kept effects read, transitively.
        let mut work: Vec<VarnodeId> = Vec::new();
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                match op.code() {
                    OpCode::Store | OpCode::Return | OpCode::Callind | OpCode::Branchind => {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    OpCode::Call => work.extend((1..op.num_input()).map(|i| op.get_in(i))),
                    OpCode::Cbranch if !forced.contains_key(&b) => work.push(op.get_in(1)),
                    _ => {}
                }
            }
        }
        while let Some(v) = work.pop() {
            let Some(h) = high_key(f, v) else { continue };
            if f.vn(v).is_constant() || !self.needed.insert(h) {
                continue;
            }
            let mut members = self.members.get(&h).cloned().unwrap_or_default();
            members.push(v);
            for m in members {
                if let Some(op) = self.def(m)
                    && !matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Indirect)
                {
                    work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                }
            }
        }
        let empty = Vec::new();
        for &b in &order {
            self.asm.place(self.labels[&b]);
            let ops = by_block.get(&b).unwrap_or(&empty).clone();
            let mut ended = false;
            for &o in &ops {
                ended = self
                    .emit(o, b, &successors, forced.contains_key(&b))
                    .map_err(|e| {
                        if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                            let op = f.op(o);
                            format!("{e} (at {:#x} {:?})", op.get_addr().get_offset(), op.code())
                        } else {
                            e
                        }
                    })?;
            }
            if !ended {
                // Falls through to its single successor.
                match successors.get(&b).map(Vec::as_slice) {
                    Some([next]) => {
                        let label = self.labels[next];
                        self.asm.br(label);
                    }
                    _ => fail!("block {b} ends without a branch"),
                }
            }
        }
        let max_stack = self.asm.max_depth;
        let (code, _) = std::mem::take(&mut self.asm).finish()?;
        let locals = if self.locals.is_empty() {
            0
        } else {
            let blob = write::locals_blob(&self.locals);
            let at = self.e.builder.blob(&blob);
            self.e.builder.add(TableId::StandAloneSig, &[at]).0
        };
        Ok(Body {
            code,
            max_stack: (max_stack + 2).clamp(8, 0xffff) as u16,
            locals,
            init_locals: true,
            clauses: Vec::new(),
        })
    }

    /// Emits one op; true when it ended the block.
    fn emit(
        &mut self,
        o: OpId,
        block: i32,
        successors: &HashMap<i32, Vec<i32>>,
        forced: bool,
    ) -> R<bool> {
        let op = self.op(o);
        let out = op.get_out();
        let code = op.code();
        // Values of skipped computations, and ones nothing reads, need no
        // code.
        if let Some(v) = out
            && !matches!(code, OpCode::Call | OpCode::Callind | OpCode::Store)
        {
            if self.space(v) == "ram" {
                return Ok(false);
            }
            if high_key(self.f, v).is_none_or(|h| !self.needed.contains(&h)) {
                return Ok(false);
            }
            if self.sem(v)? != Sem::Value {
                return Ok(false);
            }
        }
        match code {
            OpCode::Indirect | OpCode::Multiequal => {}
            OpCode::Copy | OpCode::Cast => {
                let v = out.unwrap();
                let src = op.get_in(0);
                if !self.f.vn(src).is_constant()
                    && high_key(self.f, src) == high_key(self.f, v)
                    && !self.f.vn(src).is_input()
                {
                    return Ok(false);
                }
                let want = self.ty(v)?;
                self.load(src, want.as_ref())?;
                self.store(v)?;
            }
            OpCode::Load => {
                let v = out.unwrap();
                match self.place_of(op.get_in(1))? {
                    Some(Place::Field {
                        owner,
                        field,
                        owner_ty,
                        object,
                        ..
                    }) => {
                        self.load(object, None)?;
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.ldfld(token);
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ..
                    }) => {
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.ldsfld(token);
                    }
                    Some(Place::Length(array)) => {
                        self.load(array, None)?;
                        self.asm.ldlen();
                        self.asm.unary(0x69); // conv.i4
                    }
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(v)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.asm.ldloc(local);
                    }
                    Some(Place::Element {
                        array,
                        index,
                        constant,
                        element,
                    }) => {
                        self.load(array, None)?;
                        self.element_index(index, constant)?;
                        let token = self.e.type_def_or_ref(&element);
                        self.asm.ldelem(token);
                    }
                    None => fail!("a load from an address not understood"),
                }
                self.store(v)?;
            }
            OpCode::Store => {
                let value = op.get_in(2);
                match self.place_of(op.get_in(1))? {
                    Some(Place::Field {
                        owner,
                        field,
                        owner_ty,
                        object,
                        ty,
                    }) => {
                        self.load(object, None)?;
                        self.load(value, Some(&ty))?;
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.stfld(token);
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ty,
                    }) => {
                        self.load(value, Some(&ty))?;
                        let token = self.field_token(owner, field, &owner_ty);
                        self.asm.stsfld(token);
                    }
                    Some(Place::Element {
                        array,
                        index,
                        constant,
                        element,
                    }) => {
                        self.load(array, None)?;
                        self.element_index(index, constant)?;
                        self.load(value, Some(&element))?;
                        let token = self.e.type_def_or_ref(&element);
                        self.asm.stelem(token);
                    }
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(value)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.load(value, want.as_ref())?;
                        self.asm.stloc(local);
                    }
                    _ => fail!("a store to an address not understood"),
                }
            }
            OpCode::Call => return self.call(op).map(|_| false),
            OpCode::Callind => return self.call_indirect(op).map(|_| false),
            OpCode::Branch => {
                let next = successors
                    .get(&block)
                    .and_then(|s| s.first())
                    .ok_or("branch")?;
                let label = self.labels[next];
                self.asm.br(label);
                return Ok(true);
            }
            OpCode::Cbranch => {
                let outs = successors.get(&block).cloned().unwrap_or_default();
                if forced || outs.len() == 1 {
                    let label = self.labels[&outs[0]];
                    self.asm.br(label);
                    return Ok(true);
                }
                let (false_out, true_out) = (outs[0], outs[1]);
                self.condition(op.get_in(1))?;
                let (t, fl) = (self.labels[&true_out], self.labels[&false_out]);
                if op.is_boolean_flip() {
                    self.asm.brfalse(t);
                } else {
                    self.asm.brtrue(t);
                }
                self.asm.br(fl);
                return Ok(true);
            }
            OpCode::Return => {
                if op.num_input() > 1 {
                    let ret = self.sig.ret.ty.clone();
                    self.load(op.get_in(1), Some(&ret))?;
                    self.asm.ret(true);
                } else {
                    self.asm.ret(false);
                }
                return Ok(true);
            }
            _ => self.arithmetic(op)?,
        }
        Ok(false)
    }

    fn element_index(&mut self, index: Option<VarnodeId>, constant: i64) -> R<()> {
        match index {
            Some(i) => {
                self.load(i, Some(&Ty::Primitive(kind::I4)))?;
                if self.f.vn(i).get_size() == 8 {
                    self.asm.unary(0x69);
                }
                if constant != 0 {
                    self.asm.ldc_i4(constant as i32);
                    self.asm.binary(0x58);
                }
            }
            None => self.asm.ldc_i4(constant as i32),
        }
        Ok(())
    }

    /// Pushes a branch condition as 0 or 1.
    fn condition(&mut self, v: VarnodeId) -> R<()> {
        self.load(v, Some(&Ty::Primitive(kind::BOOLEAN)))
    }

    fn arithmetic(&mut self, op: &PcodeOp) -> R<()> {
        let Some(v) = op.get_out() else {
            fail!("{:?} without an output", op.code())
        };
        let size = self.f.vn(v).get_size();
        let a = op.get_in(0);
        let in_size = self.f.vn(a).get_size();
        // Operand type: what the inputs are, so `x == null` loads null.
        let operand = |t: &mut Self| -> R<Option<Ty>> {
            for i in 0..op.num_input() {
                if let Some(ty) = t.ty(op.get_in(i))? {
                    return Ok(Some(ty));
                }
            }
            Ok(None)
        };
        let binary = |t: &mut Self, il: u8| -> R<()> {
            let ty = operand(t)?;
            t.load(op.get_in(0), ty.as_ref())?;
            t.load(op.get_in(1), ty.as_ref())?;
            t.asm.binary(il);
            Ok(())
        };
        let compare = |t: &mut Self, il: u8, negate: bool, swap: bool| -> R<()> {
            let ty = operand(t)?;
            let (x, y) = if swap {
                (op.get_in(1), op.get_in(0))
            } else {
                (op.get_in(0), op.get_in(1))
            };
            t.load(x, ty.as_ref())?;
            t.load(y, ty.as_ref())?;
            t.asm.compare(il);
            if negate {
                t.asm.ldc_i4(0);
                t.asm.compare(1);
            }
            Ok(())
        };
        match op.code() {
            OpCode::IntAdd | OpCode::FloatAdd => binary(self, 0x58)?,
            OpCode::IntSub | OpCode::FloatSub => binary(self, 0x59)?,
            OpCode::IntMult | OpCode::FloatMult => binary(self, 0x5a)?,
            OpCode::IntSdiv | OpCode::FloatDiv => binary(self, 0x5b)?,
            OpCode::IntDiv => binary(self, 0x5c)?,
            OpCode::IntSrem => binary(self, 0x5d)?,
            OpCode::IntRem => binary(self, 0x5e)?,
            OpCode::IntAnd | OpCode::BoolAnd => binary(self, 0x5f)?,
            OpCode::IntOr | OpCode::BoolOr => binary(self, 0x60)?,
            OpCode::IntXor | OpCode::BoolXor => binary(self, 0x61)?,
            OpCode::IntLeft | OpCode::IntRight | OpCode::IntSright => {
                self.load(op.get_in(0), None)?;
                self.load(op.get_in(1), Some(&Ty::Primitive(kind::I4)))?;
                if self.f.vn(op.get_in(1)).get_size() == 8 {
                    self.asm.unary(0x69);
                }
                self.asm.binary(match op.code() {
                    OpCode::IntLeft => 0x62,
                    OpCode::IntSright => 0x63,
                    _ => 0x64,
                });
            }
            OpCode::Int2comp | OpCode::FloatNeg => {
                self.load(a, None)?;
                self.asm.unary(0x65);
            }
            OpCode::IntNegate => {
                self.load(a, None)?;
                self.asm.unary(0x66);
            }
            OpCode::BoolNegate => {
                self.load(a, None)?;
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntEqual | OpCode::FloatEqual => compare(self, 1, false, false)?,
            OpCode::IntNotequal | OpCode::FloatNotequal => compare(self, 1, true, false)?,
            OpCode::IntSless => compare(self, 4, false, false)?,
            OpCode::IntLess => compare(self, 5, false, false)?,
            OpCode::FloatLess => compare(self, 4, false, false)?,
            OpCode::IntSlessequal => compare(self, 2, true, false)?,
            OpCode::IntLessequal => compare(self, 3, true, false)?,
            OpCode::FloatLessequal => compare(self, 3, true, false)?,
            OpCode::FloatNan => {
                self.load(a, None)?;
                self.load(a, None)?;
                self.asm.compare(1);
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntZext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0xd2, // conv.u1
                    (2, _) if size <= 4 => 0xd1, // conv.u2
                    (_, 8) => 0x6e,              // conv.u8
                    _ => 0x6d,                   // conv.u4
                });
            }
            OpCode::IntSext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0x67, // conv.i1
                    (2, _) if size <= 4 => 0x68, // conv.i2
                    (_, 8) => 0x6a,              // conv.i8
                    _ => 0x69,                   // conv.i4
                });
            }
            OpCode::Subpiece => {
                let shift = self.constant(op.get_in(1)).unwrap_or(0);
                self.load(a, None)?;
                if shift != 0 {
                    self.asm.ldc_i4((shift * 8) as i32);
                    self.asm.binary(0x64);
                }
                self.asm.unary(match size {
                    1 => 0xd2,
                    2 => 0xd1,
                    4 => 0x69,
                    _ => 0x6a,
                });
            }
            OpCode::FloatInt2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatFloat2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatTrunc => {
                self.load(a, None)?;
                self.asm.unary(if size == 8 { 0x6a } else { 0x69 });
            }
            other => fail!("p-code {other:?}"),
        }
        // Narrow results keep their width.
        if matches!(
            op.code(),
            OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::Int2comp
                | OpCode::IntNegate
        ) {
            match size {
                1 => self.asm.unary(0xd2),
                2 => self.asm.unary(0xd1),
                _ => {}
            }
        }
        self.store(v)
    }

    fn call(&mut self, op: &PcodeOp) -> R<()> {
        let target = self.target(op);
        if self.is_metadata_init(op)? {
            return Ok(());
        }
        if let Some(helper) = self.rt.helper(target) {
            return match helper {
                Helper::ClassInit | Helper::ObjectNew | Helper::WriteBarrier => Ok(()),
                Helper::Raise => {
                    self.load(op.get_in(1), Some(&Ty::Primitive(kind::OBJECT)))?;
                    self.asm.throw();
                    Ok(())
                }
                Helper::NewArray => {
                    let element = match self.sem(op.get_in(1))? {
                        Sem::Usage(Usage::Class(t)) => match self.rt.registration.ty(t) {
                            Ty::SzArray(element) => *element,
                            _ => fail!("newarr of a class that is not an array"),
                        },
                        _ => fail!("newarr of an unknown class"),
                    };
                    self.load(op.get_in(2), Some(&Ty::Primitive(kind::I4)))?;
                    let token = self.e.type_def_or_ref(&element);
                    self.asm.newarr(token);
                    match op.get_out() {
                        Some(v) if self.is_needed(v) => self.store(v)?,
                        _ => self.asm.pop(),
                    }
                    Ok(())
                }
                Helper::Box => {
                    let ty = match self.sem(op.get_in(1))? {
                        Sem::Usage(Usage::Class(t)) => self.rt.registration.ty(t),
                        _ => fail!("box of an unknown class"),
                    };
                    let _ = ty;
                    fail!("box")
                }
                other => fail!("helper {other:?}"),
            };
        }
        let Some(callee) = self.callee(op)? else {
            fail!("a call to unknown code at {target:#x}")
        };
        let m = self.rt.metadata.method(callee.method).ok_or("method")?;
        let mut args: Vec<VarnodeId> = (1..op.num_input()).map(|i| op.get_in(i)).collect();
        // The hidden MethodInfo argument.
        if !args.is_empty() {
            args.pop();
        }
        let expected = usize::from(m.parameter_count) + usize::from(!callee.is_static);
        if args.len() != expected {
            fail!(
                "call of {} with {} arguments, {} expected",
                m.name,
                args.len(),
                expected
            );
        }
        let mut param_types = Vec::new();
        if !callee.is_static {
            param_types.push(None);
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            param_types.push(Some(self.rt.registration.ty(param.type_index)));
        }
        let token = self.method_token(callee.method, callee.spec.as_ref());
        let returns = callee.ret != Ty::Primitive(kind::VOID);
        // `new`: the constructor call on a freshly allocated object.
        if m.name == ".ctor"
            && let Sem::Uninit(_) = self.sem(args[0])?
        {
            for (k, &arg) in args.iter().enumerate().skip(1) {
                let want = param_types[k].clone();
                self.load(arg, want.as_ref())?;
            }
            self.asm.newobj(token, args.len() as i32 - 1);
            // The object lives in the allocation's variable.
            let object = self.uninit_holder(args[0])?;
            self.store(object)?;
            return Ok(());
        }
        for (k, &arg) in args.iter().enumerate() {
            let want = param_types[k].clone();
            self.load(arg, want.as_ref())?;
        }
        self.asm.call(token, false, args.len() as i32, returns);
        if returns {
            match op.get_out() {
                Some(v) if self.is_needed(v) => self.store(v)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }

    fn is_needed(&self, v: VarnodeId) -> bool {
        self.space(v) != "ram" && high_key(self.f, v).is_some_and(|h| self.needed.contains(&h))
    }

    /// The varnode a new object is kept in: the allocation's output.
    fn uninit_holder(&mut self, v: VarnodeId) -> R<VarnodeId> {
        let mut current = v;
        for _ in 0..8 {
            let Some(op) = self.def(current) else { break };
            match op.code() {
                OpCode::Call => return Ok(current),
                OpCode::Copy | OpCode::Cast => current = op.get_in(0),
                _ => break,
            }
        }
        // Store into the variable the constructor receiver belongs to.
        Ok(v)
    }

    fn call_indirect(&mut self, op: &PcodeOp) -> R<()> {
        let Sem::VSlot {
            object,
            slot,
            method: false,
        } = self.sem(op.get_in(0))?
        else {
            fail!("an indirect call not through a vtable");
        };
        let Some((m, _owner)) = self.virtual_method(object, slot)? else {
            fail!("vtable slot {slot}")
        };
        let method = self.rt.metadata.method(m).ok_or("method")?;
        let mut args: Vec<VarnodeId> = (1..op.num_input()).map(|i| op.get_in(i)).collect();
        if !args.is_empty() {
            args.pop();
        }
        if args.len() != usize::from(method.parameter_count) + 1 {
            fail!(
                "virtual call of {} with {} arguments",
                method.name,
                args.len()
            );
        }
        self.load(args[0], None)?;
        for p in 0..u32::from(method.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(method.parameter_start + p)
                .ok_or("parameter")?;
            let ty = self.rt.registration.ty(param.type_index);
            self.load(args[p as usize + 1], Some(&ty))?;
        }
        let token = self.e.method_ref(m, None);
        let returns = self.rt.registration.ty(method.return_type) != Ty::Primitive(kind::VOID);
        self.asm.call(token, true, args.len() as i32, returns);
        if returns {
            match op.get_out() {
                Some(v) if self.is_needed(v) => self.store(v)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }
}

enum Holder {
    Arg(u16),
    Local(u16),
}

struct Callee {
    method: u32,
    spec: Option<crate::registration::MethodSpec>,
    ret: Ty,
    is_static: bool,
}

/// A body for a method the lifter cannot handle.
pub fn fallback() -> Body {
    throw_null()
}
