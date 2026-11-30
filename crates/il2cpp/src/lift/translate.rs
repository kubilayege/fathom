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

use super::ctors::{Source, Template};
use super::ghidra::{CallRegisters, Slot};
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

/// `ty` with a class's type parameters (`!n`) and a method's (`!!n`)
/// replaced by the arguments given; ones without an argument stay.
fn subst(ty: &Ty, class: &[Ty], method: &[Ty]) -> Ty {
    match ty {
        Ty::Var(n) => class
            .get(usize::from(*n))
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        Ty::MVar(n) => method
            .get(usize::from(*n))
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        Ty::GenericInst {
            def,
            value_type,
            args,
        } => Ty::GenericInst {
            def: *def,
            value_type: *value_type,
            args: args.iter().map(|a| subst(a, class, method)).collect(),
        },
        Ty::SzArray(inner) => Ty::SzArray(Box::new(subst(inner, class, method))),
        Ty::Array(inner, rank) => Ty::Array(Box::new(subst(inner, class, method)), *rank),
        Ty::Ptr(inner) => Ty::Ptr(Box::new(subst(inner, class, method))),
        other => other.clone(),
    }
}

/// Whether `ty` still names a type parameter.
fn has_generic(ty: &Ty) -> bool {
    match ty {
        Ty::Var(_) | Ty::MVar(_) => true,
        Ty::GenericInst { args, .. } => args.iter().any(has_generic),
        Ty::SzArray(inner) | Ty::Array(inner, _) | Ty::Ptr(inner) => has_generic(inner),
        _ => false,
    }
}

/// How many of a call's IL arguments are parameters (not `this`).
fn op_params(t: &mut Translator, op: &PcodeOp) -> R<usize> {
    let method = match op.code() {
        OpCode::Call => t.callee(op)?.map(|c| c.method),
        _ => t.call_params(op)?.map(|(m, _)| m),
    };
    Ok(method
        .and_then(|m| t.rt.metadata.method(m))
        .map_or(usize::MAX, |m| usize::from(m.parameter_count)))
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
    /// One load of several adjacent fields, which `Subpiece` takes apart.
    Wide(Addr),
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

/// What an address is indexed by.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Index {
    Value(VarnodeId),
    /// The counter of a pointer that steps through an array in a loop,
    /// by the pointer's high variable.
    Counter(u32),
}

/// A pointer the compiler steps through an array instead of indexing it:
/// `p = merge(base + offset, p + step)`.
#[derive(Clone, Debug)]
struct Induction {
    base: Base,
    offset: i64,
    step: i64,
}

#[derive(Clone, Debug, PartialEq)]
struct Addr {
    base: Base,
    offset: i64,
    /// (index value, scale)
    index: Option<(Index, i64)>,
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
        index: Option<Index>,
        constant: i64,
        element: Ty,
    },
}

/// The IL argument an input register holds under the AAPCS64 assignment of
/// `sig`'s parameters, or None for the hidden `MethodInfo*` and registers
/// past the parameters.
/// Whether a type definition is one of the base library's numbers.
fn is_primitive_def(d: &crate::metadata::TypeDef) -> bool {
    d.namespace == "System"
        && matches!(
            d.name,
            "Boolean"
                | "Char"
                | "SByte"
                | "Byte"
                | "Int16"
                | "UInt16"
                | "Int32"
                | "UInt32"
                | "Int64"
                | "UInt64"
                | "Single"
                | "Double"
                | "IntPtr"
                | "UIntPtr"
        )
}

pub fn param_of_register(sig: &Signature, name: &str) -> R<Option<u16>> {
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
    for (i, p) in sig.params.iter().enumerate() {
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
    found.ok_or_else(|| format!("input {name} is no parameter"))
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
    /// The type each local of a variable was given.
    local_types: HashMap<u16, Ty>,
    local_of: HashMap<u32, u16>,
    arg_of_high: HashMap<u32, u16>,
    arg_of_input: HashMap<VarnodeId, Option<u16>>,
    sem_memo: HashMap<VarnodeId, Sem>,
    ty_memo: HashMap<VarnodeId, Option<Ty>>,
    in_progress: HashSet<VarnodeId>,
    ty_progress: HashSet<VarnodeId>,
    /// Written varnodes per high variable.
    members: HashMap<u32, Vec<VarnodeId>>,
    /// The variable each varnode belongs to: varnodes a merge or an
    /// indirect effect joins share one, as do the uses of one stack slot.
    classes: HashMap<VarnodeId, u32>,
    /// The type of each stack slot whose address a call takes for a `ref`
    /// or `out` parameter.
    stack_types: HashMap<u64, Ty>,
    /// Values the code checks for null (in block order): receivers of the
    /// calls that follow.
    null_checked: Vec<(i32, VarnodeId)>,
    /// The receiver a call's null check names, for a call whose receiver
    /// register the caller left unset.
    receivers: HashMap<OpId, VarnodeId>,
    /// The op being written.
    current: Option<OpId>,
    /// Call arguments (op, input slot) the caller left unset because the
    /// callee never reads them: registers holding something else.
    dead_args: HashSet<(OpId, i32)>,
    /// High variables something written reads.
    needed: HashSet<u32>,
    /// Pointers stepping through arrays, by high variable.
    inductions: HashMap<u32, Induction>,
    /// Varnodes that start (`counter = 0`) or step (`counter++`) one.
    induction_start: HashMap<VarnodeId, u32>,
    induction_step: HashMap<VarnodeId, u32>,
    counters: HashMap<u32, u16>,
    /// Constructor templates, by method (None: not one that fits).
    templates: &'x HashMap<u32, Option<Template>>,
    /// The registers each indirect call passes its arguments in.
    calls: &'x CallRegisters,
    /// The type definition the method belongs to.
    owner: u32,
    /// Inlined constructors: the base constructor call to write as `new`.
    plans: HashMap<OpId, (u32, Vec<VarnodeId>)>,
    /// Ops a `new` takes the place of.
    dropped: HashSet<OpId>,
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
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        f: &'x Funcdata,
        arch: &'x Architecture,
        e: &'e mut Emitter<'a>,
        rt: &'x Runtime<'r>,
        sig: &'x Signature,
        layout: ClassLayout,
        templates: &'x HashMap<u32, Option<Template>>,
        owner: u32,
        calls: &'x CallRegisters,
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
            local_types: HashMap::new(),
            local_of: HashMap::new(),
            arg_of_high: HashMap::new(),
            arg_of_input: HashMap::new(),
            sem_memo: HashMap::new(),
            ty_memo: HashMap::new(),
            in_progress: HashSet::new(),
            ty_progress: HashSet::new(),
            members: HashMap::new(),
            needed: HashSet::new(),
            dead_args: HashSet::new(),
            current: None,
            null_checked: Vec::new(),
            receivers: HashMap::new(),
            stack_types: HashMap::new(),
            classes: HashMap::new(),
            inductions: HashMap::new(),
            induction_start: HashMap::new(),
            induction_step: HashMap::new(),
            counters: HashMap::new(),
            templates,
            calls,
            owner,
            plans: HashMap::new(),
            dropped: HashSet::new(),
        }
    }

    /// The variable `v` belongs to.
    fn key(&self, v: VarnodeId) -> Option<u32> {
        self.classes.get(&v).copied()
    }

    /// Groups varnodes into variables: SSA webs joined by MULTIEQUAL and
    /// INDIRECT, and each stack slot as one variable (its address may be
    /// taken). Ghidra's own high variables also merge unrelated values
    /// that share a register, which would give one local several types.
    fn build_classes(&mut self) {
        let f = self.f;
        let mut index: HashMap<VarnodeId, usize> = HashMap::new();
        let mut parent: Vec<usize> = Vec::new();
        fn find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        let mut id = |v: VarnodeId, parent: &mut Vec<usize>| -> usize {
            *index.entry(v).or_insert_with(|| {
                parent.push(parent.len());
                parent.len() - 1
            })
        };
        let mut unions: Vec<(VarnodeId, VarnodeId)> = Vec::new();
        let mut slots: HashMap<(u64, i32), VarnodeId> = HashMap::new();
        let mut all = Vec::new();
        let mut o = f.begin_op_alive();
        while let Some(op_id) = o {
            let op = f.op(op_id);
            let mut vns: Vec<VarnodeId> = (0..op.num_input()).map(|i| op.get_in(i)).collect();
            vns.extend(op.get_out());
            for v in vns {
                if f.vn(v).is_constant() {
                    continue;
                }
                all.push(v);
                let n = f.vn(v);
                if n.get_space().is_some_and(|s| s.get_name() == "stack") {
                    let first = *slots.entry((n.get_offset(), n.get_size())).or_insert(v);
                    unions.push((first, v));
                }
            }
            // A merge nothing reads (a register reused for something else on
            // another path) joins nothing.
            let live = |v: VarnodeId| !f.vn(v).descend().is_empty();
            match op.code() {
                OpCode::Multiequal => {
                    if let Some(out) = op.get_out()
                        && live(out)
                    {
                        for i in 0..op.num_input() {
                            unions.push((out, op.get_in(i)));
                        }
                    }
                }
                OpCode::Indirect => {
                    if let Some(out) = op.get_out()
                        && live(out)
                    {
                        unions.push((out, op.get_in(0)));
                    }
                }
                _ => {}
            }
            o = f.obank.next_in_list(op_id, PcodeOp::INSERT_LIST);
        }
        for v in &all {
            id(*v, &mut parent);
        }
        for (a, b) in unions {
            if f.vn(a).is_constant() || f.vn(b).is_constant() {
                continue;
            }
            let (x, y) = (id(a, &mut parent), id(b, &mut parent));
            let (rx, ry) = (find(&mut parent, x), find(&mut parent, y));
            if rx != ry {
                parent[rx] = ry;
            }
        }
        let entries: Vec<(VarnodeId, usize)> = index.iter().map(|(v, i)| (*v, *i)).collect();
        for (v, i) in entries {
            let root = find(&mut parent, i);
            self.classes.insert(v, root as u32);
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
        let found = param_of_register(self.sig, &name)?;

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
        if n.is_input() && self.space(v) == "register" {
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
            // A register a call clobbers holds nothing.
            OpCode::Indirect if self.f.vn(input(0)).is_constant() => Sem::Ignore,
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => match self.sem(input(0))? {
                Sem::Value => Sem::Value,
                other => other,
            },
            OpCode::Multiequal => {
                let h = self.key(v);
                if let Some(ind) = h.and_then(|h| self.inductions.get(&h).cloned()) {
                    return Ok(Sem::Addr(Addr {
                        base: ind.base,
                        offset: ind.offset,
                        index: Some((Index::Counter(h.unwrap()), ind.step)),
                    }));
                }
                // Every path must bring the same kind of thing; a loop may
                // only carry it along unchanged.
                let mut kind: Option<Sem> = None;
                let mut plain = Vec::new();
                for i in 0..op.num_input() {
                    let x = input(i);
                    match self.sem(x)? {
                        Sem::Value => plain.push(x),
                        s => match &kind {
                            None => kind = Some(s),
                            Some(k) if *k == s => {}
                            // Registers holding nothing C# reads, whatever
                            // they held, merge into nothing.
                            Some(Sem::MethodInfo | Sem::Ignore | Sem::Global(_))
                                if matches!(s, Sem::MethodInfo | Sem::Ignore | Sem::Global(_)) =>
                            {
                                kind = Some(Sem::Ignore)
                            }
                            Some(_) => fail!("a merge of different addresses or classes"),
                        },
                    }
                }
                match kind {
                    None => Sem::Value,
                    // Never read as values: a use as one fails on its own.
                    Some(k @ (Sem::MethodInfo | Sem::Ignore | Sem::Global(_))) => k,
                    Some(k) => {
                        for x in plain {
                            if !self.copies_of(x, h) {
                                fail!("a merge of a value with {k:?}");
                            }
                        }
                        k
                    }
                }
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
                    Sem::Value | Sem::Uninit(_) if self.is_object(ptr)? => Sem::Klass(ptr),
                    Sem::Addr(a) if self.wider_than_field(&a, n.get_size())? => Sem::Wide(a),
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
                let target = self.target(op);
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

    /// Whether `ty` is a struct (a value type that is neither a primitive
    /// nor an enum), which moves through memory and registers in ways the
    /// lifter does not follow yet.
    fn is_struct(&self, ty: &Ty) -> bool {
        match ty {
            // Handles come from `ldtoken` whole.
            Ty::Def {
                def,
                value_type: true,
            } if self.rt.metadata.type_def(*def).is_some_and(|d| {
                d.namespace == "System"
                    && matches!(
                        d.name,
                        "RuntimeFieldHandle" | "RuntimeTypeHandle" | "RuntimeMethodHandle"
                    )
            }) =>
            {
                false
            }
            Ty::Def {
                def,
                value_type: true,
            } => self
                .rt
                .metadata
                .type_def(*def)
                .is_some_and(|d| !d.is_enum()),
            Ty::GenericInst {
                value_type: true, ..
            } => true,
            _ => false,
        }
    }

    /// Whether a load of `size` bytes at `a` reads more than the field
    /// there.
    fn wider_than_field(&mut self, a: &Addr, size: i32) -> R<bool> {
        Ok(match self.place_at(a.clone())? {
            Some(Place::Field { ty, .. } | Place::Static { ty, .. }) => {
                self.size_of(&ty) < i64::from(size)
            }
            _ => false,
        })
    }

    fn size_of(&self, ty: &Ty) -> i64 {
        match ty {
            Ty::Primitive(kind::BOOLEAN | kind::I1 | kind::U1) => 1,
            Ty::Primitive(kind::CHAR | kind::I2 | kind::U2) => 2,
            Ty::Primitive(kind::I4 | kind::U4 | kind::R4) => 4,
            Ty::Def {
                value_type: true, ..
            }
            | Ty::GenericInst {
                value_type: true, ..
            } => self.element_size(ty),
            _ => 8,
        }
    }

    /// Whether `x` is only a copy of high variable `h` (a loop carrying a
    /// value along).
    fn copies_of(&self, mut x: VarnodeId, h: Option<u32>) -> bool {
        for _ in 0..16 {
            if h.is_some()
                && self.key(x) == h
                && self.def(x).is_none_or(|d| d.code() == OpCode::Multiequal)
            {
                return true;
            }
            match self.def(x) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    x = op.get_in(0)
                }
                _ => return false,
            }
        }
        false
    }

    /// Follows copies back to the varnode a value is computed in.
    fn root(&self, mut x: VarnodeId) -> VarnodeId {
        for _ in 0..16 {
            match self.def(x) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => x = op.get_in(0),
                _ => break,
            }
        }
        x
    }

    /// Finds pointers stepped through arrays: a merge of an address with
    /// itself plus a constant.
    fn find_inductions(&mut self, merges: &[OpId]) -> R<()> {
        for &o in merges {
            let op = self.op(o);
            let Some(m) = op.get_out() else { continue };
            let Some(h) = self.key(m) else { continue };
            let mut steps = Vec::new();
            let mut starts = Vec::new();
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                let r = self.root(x);
                let from_self = |v: VarnodeId| self.key(v) == Some(h);
                let step = self.def(r).and_then(|d| match d.code() {
                    OpCode::Ptradd if from_self(d.get_in(0)) => Some(
                        self.constant(d.get_in(1))? as i64 * self.constant(d.get_in(2))? as i64,
                    ),
                    OpCode::IntAdd if from_self(d.get_in(0)) => {
                        self.constant(d.get_in(1)).map(|c| c as i64)
                    }
                    OpCode::IntAdd if from_self(d.get_in(1)) => {
                        self.constant(d.get_in(0)).map(|c| c as i64)
                    }
                    _ => None,
                });
                match step {
                    Some(s) => steps.push((x, s)),
                    None => starts.push(x),
                }
            }
            if steps.is_empty()
                || starts.is_empty()
                || steps.iter().any(|&(_, s)| s != steps[0].1 || s <= 0)
            {
                continue;
            }
            let mut start: Option<Addr> = None;
            let mut ok = true;
            for &x in &starts {
                if self.f.vn(x).get_def().is_none() {
                    ok = false;
                    break;
                }
                match self.sem(x)? {
                    Sem::Addr(a) if a.index.is_none() && start.as_ref().is_none_or(|s| *s == a) => {
                        start = Some(a)
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            let (true, Some(start)) = (ok, start) else {
                continue;
            };
            self.inductions.insert(
                h,
                Induction {
                    base: start.base,
                    offset: start.offset,
                    step: steps[0].1,
                },
            );
            for &x in &starts {
                self.induction_start.insert(x, h);
            }
            for &(x, _) in &steps {
                self.induction_step.insert(x, h);
            }
        }
        Ok(())
    }

    /// Finds base constructor calls on new objects of a derived class (an
    /// inlined constructor) and works out which constructor ran.
    fn plan_constructors(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        for &b in order {
            let ops = by_block.get(&b).cloned().unwrap_or_default();
            for (pos, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if op.code() != OpCode::Call || op.num_input() < 2 {
                    continue;
                }
                let Some(callee) = self.callee(op)? else {
                    continue;
                };
                let name = self
                    .rt
                    .metadata
                    .method(callee.method)
                    .map_or("", |m| m.name);
                if name != ".ctor" {
                    continue;
                }
                let object = op.get_in(1);
                let Sem::Uninit(t) = self.sem(object)? else {
                    continue;
                };
                let class = self.rt.registration.ty(t);
                let Ty::Def { def: k, .. } = class else {
                    continue;
                };
                if self.e.layout.method_owner[callee.method as usize] == k {
                    continue;
                }
                let object_high = self.key(object);
                // Stores into the new object's fields in this block.
                let mut before = Vec::new();
                let mut after = Vec::new();
                for (q, &so) in ops.iter().enumerate() {
                    let store = self.op(so);
                    if store.code() != OpCode::Store {
                        continue;
                    }
                    if let Some(Place::Field {
                        object: target,
                        owner,
                        field,
                        ..
                    }) = self.place_of(store.get_in(1))?
                        && self.key(target) == object_high
                    {
                        let entry = (so, (owner, field), store.get_in(2));
                        if q < pos {
                            before.push(entry);
                        } else {
                            after.push(entry);
                        }
                    }
                }
                let kd = self.rt.metadata.type_def(k).ok_or("type")?;
                let mut found = Vec::new();
                for mi in kd.method_start..kd.method_start + u32::from(kd.method_count) {
                    let Some(m) = self.rt.metadata.method(mi) else {
                        continue;
                    };
                    if m.name != ".ctor" || m.flags & 0x10 != 0 {
                        continue;
                    }
                    let template = match self.templates.get(&mi) {
                        None => fail!("NEEDCTOR:{k}"),
                        Some(None) => continue,
                        Some(Some(t)) => t.clone(),
                    };
                    if let Some(args) = self.match_template(
                        &template,
                        &callee,
                        op,
                        &class,
                        &before,
                        &after,
                        m.parameter_count,
                    )? {
                        found.push((mi, args, template.after.len()));
                    }
                }
                if std::env::var_os("FATHOM_LIFT_TRACE").is_some() {
                    eprintln!(
                        "  inlined constructor of {}: {} before, {} after, {} matches, templates {:?}",
                        kd.name,
                        before.len(),
                        after.len(),
                        found.len(),
                        (kd.method_start..kd.method_start + u32::from(kd.method_count))
                            .map(|mi| self.templates.get(&mi).map(|t| t.is_some()))
                            .collect::<Vec<_>>()
                    );
                }
                if found.len() != 1 {
                    fail!(
                        "an inlined constructor of {} that {} of its constructors match",
                        kd.name,
                        found.len()
                    );
                }
                let (ctor, args, after_count) = found.pop().unwrap();
                self.plans.insert(o, (ctor, args));
                self.dropped.extend(before.iter().map(|e| e.0));
                self.dropped
                    .extend(after.iter().take(after_count).map(|e| e.0));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn match_template(
        &self,
        template: &Template,
        callee: &Callee,
        call: &PcodeOp,
        class: &Ty,
        before: &[(OpId, (u32, u32), VarnodeId)],
        after: &[(OpId, (u32, u32), VarnodeId)],
        parameters: u16,
    ) -> R<Option<Vec<VarnodeId>>> {
        if template.base.0 != callee.method
            || template.before.len() != before.len()
            || after.len() < template.after.len()
        {
            return Ok(None);
        }
        let mut bound: Vec<Option<VarnodeId>> = vec![None; usize::from(parameters) + 1];
        let f = self.f;
        let mut bind = |source: &Source, actual: VarnodeId| -> bool {
            match source {
                Source::Param(0) => false,
                Source::Param(i) => match bound.get(*i as usize) {
                    Some(None) => {
                        bound[*i as usize] = Some(actual);
                        true
                    }
                    Some(Some(earlier)) => {
                        *earlier == actual
                            || (f.vn(*earlier).is_constant()
                                && f.vn(actual).is_constant()
                                && f.vn(*earlier).get_offset() == f.vn(actual).get_offset())
                    }
                    None => false,
                },
                Source::Const(c, size) => {
                    let n = f.vn(actual);
                    let mask = if *size >= 8 {
                        u64::MAX
                    } else {
                        (1u64 << (size * 8)) - 1
                    };
                    n.is_constant() && n.get_offset() & mask == c & mask
                }
            }
        };
        if call.num_input() < 2 + template.base.1.len() as i32 {
            return Ok(None);
        }
        for (i, source) in template.base.1.iter().enumerate() {
            if !bind(source, call.get_in(2 + i as i32)) {
                return Ok(None);
            }
        }
        for (stores, wanted) in [
            (before, &template.before),
            (&after[..template.after.len()], &template.after),
        ] {
            for ((_, field, value), (offset, source)) in stores.iter().zip(wanted.iter()) {
                let expected = self
                    .instance_field(class, *offset)
                    .map(|(o, fi, ..)| (o, fi));
                if expected != Some(*field) || !bind(source, *value) {
                    return Ok(None);
                }
            }
        }
        Ok(bound[1..].iter().copied().collect::<Option<Vec<_>>>())
    }

    /// Types stack slots by the `ref`/`out` parameters their addresses go
    /// to.
    fn find_stack_types(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                if op.code() != OpCode::Call {
                    continue;
                }
                let Ok(Some(callee)) = self.callee(op) else {
                    continue;
                };
                let Some(m) = self.rt.metadata.method(callee.method) else {
                    continue;
                };
                let first = 1 + usize::from(m.flags & 0x10 == 0);
                for p in 0..u32::from(m.parameter_count) {
                    let at = first + p as usize;
                    if at as i32 >= op.num_input() {
                        break;
                    }
                    let Some(param) = self.rt.metadata.parameter(m.parameter_start + p) else {
                        continue;
                    };
                    let ty = self.rt.registration.type_use(param.type_index);
                    if !ty.by_ref {
                        continue;
                    }
                    if let Ok(Sem::Addr(Addr {
                        base: Base::Stack(slot),
                        offset: 0,
                        index: None,
                    })) = self.sem(op.get_in(at as i32))
                    {
                        self.stack_types.insert(slot, ty.ty);
                    }
                }
            }
        }
        Ok(())
    }

    /// The declared types of a call's arguments, `this` first, with the
    /// managed method it calls.
    fn call_params(&mut self, op: &PcodeOp) -> R<Option<(u32, Vec<Ty>)>> {
        let (method, class, generic) = match op.code() {
            OpCode::Call => match self.callee(op) {
                Ok(Some(c)) => {
                    let (class, generic) = c.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
                        (s.class_args.clone(), s.method_args.clone())
                    });
                    (c.method, class, generic)
                }
                _ => return Ok(None),
            },
            OpCode::Callind => match self.sem(op.get_in(0))? {
                Sem::VSlot {
                    object,
                    slot,
                    method: false,
                } => match self.virtual_method(object, slot)? {
                    Some((m, receiver)) => {
                        let owner = self.e.layout.method_owner[m as usize];
                        (
                            m,
                            self.class_args(&receiver, owner).unwrap_or_default(),
                            Vec::new(),
                        )
                    }
                    None => return Ok(None),
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let m = self.rt.metadata.method(method).ok_or("method")?;
        let mut types = Vec::new();
        if m.flags & 0x10 == 0 {
            let owner = self.e.layout.method_owner[method as usize];
            let this =
                self.rt
                    .registration
                    .ty(self.rt.metadata.type_def(owner).ok_or("type")?.byval_type);
            types.push(subst(&this, &class, &generic));
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            let ty = self.rt.registration.type_use(param.type_index);
            let t = subst(&ty.ty, &class, &generic);
            types.push(if ty.by_ref { Ty::Ptr(Box::new(t)) } else { t });
        }
        Ok(Some((method, types)))
    }

    /// The input slot of each IL argument (`this` first) of a call: in
    /// order for a direct call, whose prototype is fixed; by AAPCS64
    /// register for an indirect one, whose inputs Ghidra orders itself.
    fn arg_slots(&mut self, o: OpId, types: &[Ty]) -> R<Vec<i32>> {
        let op = self.op(o);
        if op.code() != OpCode::Callind {
            return Ok((1..=types.len() as i32).collect());
        }
        // The registers the call's prototype assigns its inputs; the
        // inputs' own storage only says where the values came from.
        let assigned = self
            .calls
            .get(&o)
            .filter(|r| r.len() + 1 == op.num_input() as usize);
        let mut registers: Vec<(bool, u32, i32)> = Vec::new();
        for i in 1..op.num_input() {
            let name = match assigned {
                Some(r) => Some(r[i as usize - 1].clone()).filter(|n| !n.is_empty()),
                None => self.register(op.get_in(i)),
            };
            if let Some(name) = name {
                let float = matches!(
                    name.as_bytes().first(),
                    Some(b's' | b'd' | b'q' | b'v' | b'h')
                );
                if let Ok(number) = name[1..].parse::<u32>() {
                    registers.push((float, number, i));
                }
            } else if self.f.vn(op.get_in(i)).is_constant() {
                // A constant argument keeps its place among the integers.
                registers.push((false, u32::MAX, i));
            }
        }
        let (mut ints, mut floats) = (0u32, 0u32);
        let mut slots = Vec::new();
        for t in types {
            let float = matches!(t, Ty::Primitive(kind::R4 | kind::R8));
            let number = if float { floats } else { ints };
            if float {
                floats += 1;
            } else {
                ints += 1;
            }
            match registers
                .iter()
                .find(|(f, n, _)| *f == float && *n == number)
            {
                Some(&(_, _, slot)) => slots.push(slot),
                None => fail!("an argument register a virtual call does not pass"),
            }
        }
        Ok(slots)
    }

    /// Whether a value of type `arg` can be what a parameter of type
    /// `param` receives.
    fn fits(&self, arg: &Ty, param: &Ty) -> bool {
        if matches!(param, Ty::Ptr(_))
            || matches!(arg, Ty::Ptr(_))
            || has_generic(param)
            || has_generic(arg)
        {
            return true;
        }
        if is_ref(param) != is_ref(arg) {
            return false;
        }
        if !is_ref(param) {
            let float = |t: &Ty| matches!(t, Ty::Primitive(kind::R4 | kind::R8));
            return float(param) == float(arg);
        }
        let (Ty::Def { def: want, .. } | Ty::GenericInst { def: want, .. }) = param else {
            return true;
        };
        if self
            .rt
            .metadata
            .type_def(*want)
            .is_some_and(|d| d.flags & 0x20 != 0)
        {
            return true;
        }
        // string, object and arrays reach only System.Object, System.String
        // or System.Array (interfaces fit above).
        let wanted = self.rt.metadata.type_def(*want);
        let named = |name: &str| wanted.is_some_and(|d| d.namespace == "System" && d.name == name);
        match arg {
            Ty::Primitive(kind::STRING) => return named("String") || named("Object"),
            Ty::Primitive(_) => return named("Object"),
            Ty::SzArray(_) | Ty::Array(..) => return named("Array") || named("Object"),
            _ => {}
        }
        let mut current = arg.clone();
        for _ in 0..64 {
            let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = &current else {
                // System.Object (a primitive here) ends the chain.
                return !matches!(current, Ty::Primitive(_));
            };
            if def == want {
                return true;
            }
            let Some(d) = self.rt.metadata.type_def(*def) else {
                return true;
            };
            if d.parent == NONE {
                return false;
            }
            current = self.rt.registration.ty(d.parent);
        }
        true
    }

    /// Finds call arguments the caller never set: the register still holds
    /// a value of a type the parameter cannot take.
    fn find_dead_args(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                if !matches!(op.code(), OpCode::Call | OpCode::Callind)
                    || self.plans.contains_key(&o)
                {
                    continue;
                }
                let Some((_, types)) = self.call_params(op)? else {
                    continue;
                };
                let Ok(slots) = self.arg_slots(o, &types) else {
                    continue;
                };
                for (k, param) in types.iter().enumerate() {
                    let slot = slots[k];
                    if slot >= op.num_input() {
                        break;
                    }
                    let arg = op.get_in(slot);
                    if self.f.vn(arg).is_constant() {
                        continue;
                    }
                    let actual = match self.sem(arg)? {
                        Sem::Value | Sem::Uninit(_) => self.ty(arg)?,
                        _ => continue,
                    };
                    if let Some(actual) = actual
                        && !self.fits(&actual, param)
                    {
                        self.dead_args.insert((o, slot));
                        // The receiver the code null-checked last before
                        // the call, when one fits.
                        if k == 0 && types.len() > op_params(self, op)? {
                            let mut found = None;
                            for (block, v) in self.null_checked.clone() {
                                if block <= b
                                    && let Ok(Some(t)) = self.ty(v)
                                    && self.fits(&t, param)
                                {
                                    found = Some(v);
                                }
                            }
                            if let Some(v) = found {
                                self.receivers.insert(o, v);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Pushes the receiver of a call whose receiver register was left
    /// unset: the null-checked value, else this method's own `this`.
    fn unset_receiver(&mut self, param: &Ty) -> R<()> {
        if let Some(v) = self.current.and_then(|c| self.receivers.get(&c).copied()) {
            return self.load(v, Some(param));
        }
        self.unset_arg(param, true)
    }

    /// Pushes what a call passes for an argument the caller left unset:
    /// `this` for a receiver when this method's `this` fits, the default
    /// value for any other parameter.
    fn unset_arg(&mut self, param: &Ty, receiver: bool) -> R<()> {
        if receiver {
            // Only this method's own `this`, when its class is or derives
            // from the callee's.
            let callee_owner = match param {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
                _ => fail!("a call whose receiver the caller did not set"),
            };
            if self.sig.is_static
                || !(self.owner == callee_owner || self.derives_from(callee_owner))
            {
                fail!("a call whose receiver the caller did not set");
            }
            self.asm.ldarg(0);
            return Ok(());
        }
        match param {
            t if is_ref(t) => self.asm.ldnull(),
            Ty::Primitive(kind::R4) => self.asm.ldc_r4(0.0),
            Ty::Primitive(kind::R8) => self.asm.ldc_r8(0.0),
            Ty::Primitive(kind::I8 | kind::U8) => self.asm.ldc_i8(0),
            Ty::Ptr(_) => fail!("an unset by-reference argument"),
            _ => self.asm.ldc_i4(0),
        }
        Ok(())
    }

    /// The IL local counting a stepping pointer's steps.
    fn counter(&mut self, h: u32) -> u16 {
        if let Some(&c) = self.counters.get(&h) {
            return c;
        }
        self.locals
            .push(TypeSig::Primitive(fathom_cil::sig::Primitive::I4));
        let c = (self.locals.len() - 1) as u16;
        self.counters.insert(h, c);
        c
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
                            index.map(|(i, s)| (Index::Value(i), s * scale)),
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
                        (base, offset, index.map(|(i, s)| (Index::Value(i), s)))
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
        if !self.ty_progress.insert(v) {
            return Ok(None);
        }
        let result = self.compute_ty(v);
        self.ty_progress.remove(&v);
        let mut t = result?;
        // A merged variable takes the type its other members have.
        if t.is_none()
            && let Some(h) = self.key(v)
            && let Some(members) = self.members.get(&h).cloned()
        {
            for m in members {
                if m != v && !self.ty_progress.contains(&m) {
                    self.ty_progress.insert(v);
                    let other = self.compute_ty(m);
                    self.ty_progress.remove(&v);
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
        if self.space(v) == "stack"
            && let Some(t) = self.stack_types.get(&n.get_offset())
        {
            return Ok(Some(t.clone()));
        }
        let size = n.get_size();
        if n.is_constant() {
            return Ok(None);
        }
        if n.is_input() && self.space(v) == "register" {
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
                let mut found: Option<Ty> = None;
                for i in 0..op.num_input() {
                    let Some(t) = self.ty(op.get_in(i))? else {
                        continue;
                    };
                    match &found {
                        None => found = Some(t),
                        // The variable would need the type both derive
                        // from, and the code before the merge may use
                        // each as what it is.
                        Some(f) if is_ref(f) && is_ref(&t) && *f != t => {
                            fail!("a merge of values of different classes")
                        }
                        Some(_) => {}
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
        self.place_at(addr)
    }

    /// What address `addr` is; a struct-typed field or element is not
    /// followed yet.
    fn place_at(&mut self, addr: Addr) -> R<Option<Place>> {
        let place = self.place_at_any(addr)?;
        if let Some(
            Place::Field { ty, .. } | Place::Static { ty, .. } | Place::Element { element: ty, .. },
        ) = &place
            && self.is_struct(ty)
        {
            fail!("a struct field or element");
        }
        Ok(place)
    }

    fn place_at_any(&mut self, addr: Addr) -> R<Option<Place>> {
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

    /// Whether code of the method's type may use a member of `owner` with
    /// access `access` (the low three bits of its flags).
    fn accessible(&self, owner: u32, access: u32) -> bool {
        let mut current = self.owner;
        for _ in 0..16 {
            if current == owner {
                return true;
            }
            match self.e.layout.enclosing.get(current as usize) {
                Some(&outer) if outer != NONE => current = outer,
                _ => break,
            }
        }
        let same_image = self.e.layout.types[owner as usize].0 == self.e.image;
        match access {
            6 => true,
            3 | 5 => same_image || access == 5 && self.derives_from(owner),
            4 => self.derives_from(owner),
            _ => false,
        }
    }

    fn derives_from(&self, owner: u32) -> bool {
        let mut current = self.owner;
        for _ in 0..64 {
            let Some(d) = self.rt.metadata.type_def(current) else {
                return false;
            };
            if d.parent == NONE {
                return false;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => {
                    if def == owner {
                        return true;
                    }
                    current = def;
                }
                _ => return false,
            }
        }
        false
    }

    /// Makes a member of this assembly that inlined code uses visible to
    /// the code it was inlined into: `private` becomes `internal`,
    /// `protected` becomes `protected internal`. Nothing runs differently.
    fn widen(&mut self, token: Token, column: usize) {
        if token.rid() > self.e.builder.row_count(TableId::Field)
            && token.table_id() == Some(TableId::Field)
        {
            // The field's row comes later; it is widened when written.
            self.e.widen_fields.insert(token.rid());
            return;
        }
        let flags = self.e.builder.get(token, column);
        let wider = match flags & 7 {
            1 | 2 => 3,
            4 => 5,
            other => other,
        };
        self.e.builder.set(token, column, (flags & !7) | wider);
    }

    fn field_token(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> R<Token> {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let access = self.rt.metadata.field(index).map_or(6, |f| {
            u32::from(self.rt.registration.type_use(f.type_index).attrs) & 7
        });
        if !self.accessible(owner, access) {
            let (image, rid) = self.e.layout.fields[index as usize];
            if image != self.e.image {
                fail!("inlined code uses a private field of another assembly");
            }
            self.widen(Token::new(TableId::Field, rid), 0);
            // The field's type must be as visible as the field now is.
            if let Some(field_ty) = self
                .rt
                .metadata
                .field(index)
                .map(|f| self.rt.registration.ty(f.type_index))
            {
                self.widen_type(&field_ty);
            }
            // An auto-property's backing field: its accessors too, which
            // code naming the property uses once the field is folded away.
            if let Some(name) = self.rt.metadata.field(index).map(|f| f.name)
                && let Some(property) = name
                    .strip_prefix('<')
                    .and_then(|n| n.strip_suffix(">k__BackingField"))
                && let Some(d) = self.rt.metadata.type_def(owner)
            {
                for m in d.method_start..d.method_start + u32::from(d.method_count) {
                    let accessor = self.rt.metadata.method(m).is_some_and(|mm| {
                        mm.name
                            .strip_prefix("get_")
                            .or_else(|| mm.name.strip_prefix("set_"))
                            == Some(property)
                    });
                    if accessor {
                        self.widen_method(m)?;
                    }
                }
            }
        }
        let parent = match owner_ty {
            Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(owner_ty)),
            _ => None,
        };
        Ok(self.e.field_ref(owner, index, parent))
    }

    // ---- calls -----------------------------------------------------------

    fn return_type(&self, m: u32, receiver: &Ty) -> Ty {
        let ret = self.rt.metadata.method(m).map_or(Ty::Unknown, |method| {
            self.rt.registration.ty(method.return_type)
        });
        let owner = self.e.layout.method_owner[m as usize];
        let class = self.class_args(receiver, owner).unwrap_or_default();
        subst(&ret, &class, &[])
    }

    /// The type arguments generic class `owner` has as seen from a value
    /// of type `receiver` (the class itself, or one deriving from it).
    fn class_args(&self, receiver: &Ty, owner: u32) -> Option<Vec<Ty>> {
        let mut current = receiver.clone();
        for _ in 0..64 {
            match &current {
                Ty::GenericInst { def, args, .. } if *def == owner => return Some(args.clone()),
                Ty::Def { def, .. } if *def == owner => return Some(Vec::new()),
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => {
                    let args = match &current {
                        Ty::GenericInst { args, .. } => args.clone(),
                        _ => Vec::new(),
                    };
                    let d = self.rt.metadata.type_def(*def)?;
                    if d.parent == NONE {
                        return None;
                    }
                    current = subst(&self.rt.registration.ty(d.parent), &args, &[]);
                }
                _ => return None,
            }
        }
        None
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
            _ if candidates.len() + specs.len() == 1 => match candidates.first() {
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
            _ => {
                // Code several methods share (identical code folded into
                // one): the one whose shape fits the call, when only one
                // does.
                let args = op.num_input() as usize - 2;
                let mut fits: Vec<(u32, Option<crate::registration::MethodSpec>)> = Vec::new();
                for &m in &candidates {
                    fits.push((m, None));
                }
                for &sp in &specs {
                    if let Some(spec) = self.rt.registration.method_spec(sp) {
                        fits.push((spec.method, Some(spec)));
                    }
                }
                fits.retain(|(m, _)| {
                    self.rt.metadata.method(*m).is_some_and(|mm| {
                        usize::from(mm.parameter_count) + usize::from(mm.flags & 0x10 == 0) == args
                    })
                });
                if fits.len() > 1 && op.num_input() > 1 {
                    let this_ty = self.ty(op.get_in(1))?;
                    if let Some(Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = this_ty {
                        let narrowed: Vec<_> = fits
                            .iter()
                            .filter(|(m, _)| self.e.layout.method_owner[*m as usize] == def)
                            .cloned()
                            .collect();
                        if narrowed.len() == 1 {
                            fits = narrowed;
                        }
                    }
                }
                let distinct: std::collections::HashSet<u32> =
                    fits.iter().map(|(m, _)| *m).collect();
                match (distinct.len(), fits.into_iter().next()) {
                    (1, Some(fit)) if candidates.len() + specs.len() == 1 || specs.is_empty() => {
                        fit
                    }
                    (1, Some((m, None))) => (m, None),
                    _ => fail!(
                        "a call to code {} methods share",
                        candidates.len() + specs.len()
                    ),
                }
            }
        };
        let m = self.rt.metadata.method(method).ok_or("callee method")?;
        let (class, generic) = spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
            (s.class_args.clone(), s.method_args.clone())
        });
        let ret = subst(&self.rt.registration.ty(m.return_type), &class, &generic);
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

    /// Makes a private nested type of this assembly (and the type arguments
    /// and elements in `ty`) internal.
    fn widen_type(&mut self, ty: &Ty) {
        match ty {
            Ty::Def { def, .. } => {
                let (image, type_rid) = self.e.layout.types[*def as usize];
                if image == self.e.image {
                    let token = Token::new(TableId::TypeDef, type_rid);
                    let flags = self.e.builder.get(token, 0);
                    // NestedPrivate and NestedFamANDAssem become NestedAssembly.
                    if matches!(flags & 7, 3 | 6) {
                        self.e.builder.set(token, 0, (flags & !7) | 5);
                        // What its visible fields hold must now be visible too.
                        if let Some(d) = self.rt.metadata.type_def(*def) {
                            for f in 0..u32::from(d.field_count) {
                                let Some(field) = self.rt.metadata.field(d.field_start + f) else {
                                    continue;
                                };
                                let use_ = self.rt.registration.type_use(field.type_index);
                                if matches!(use_.attrs & 7, 3 | 5 | 6) {
                                    self.widen_type(&use_.ty);
                                }
                            }
                        }
                    }
                }
            }
            Ty::GenericInst { def, args, .. } => {
                self.widen_type(&Ty::Def {
                    def: *def,
                    value_type: false,
                });
                for a in args {
                    self.widen_type(a);
                }
            }
            Ty::SzArray(inner) | Ty::Array(inner, _) | Ty::Ptr(inner) => self.widen_type(inner),
            _ => {}
        }
    }

    /// Makes a method of this assembly that inlined code calls visible to
    /// the code it was inlined into.
    fn widen_method(&mut self, method: u32) -> R<()> {
        let owner = self.e.layout.method_owner[method as usize];
        let flags = self
            .rt
            .metadata
            .method(method)
            .map_or(6, |m| u32::from(m.flags) & 7);
        if self.accessible(owner, flags) {
            return Ok(());
        }
        let (image, rid) = self.e.layout.methods[method as usize];
        if image != self.e.image {
            fail!("inlined code calls a private method of another assembly");
        }
        // Its return and parameter types must be as visible as it now is.
        if let Some(m) = self.rt.metadata.method(method) {
            let mut types = vec![m.return_type];
            types.extend((0..u32::from(m.parameter_count)).filter_map(|p| {
                self.rt
                    .metadata
                    .parameter(m.parameter_start + p)
                    .map(|p| p.type_index)
            }));
            for t in types {
                let ty = self.rt.registration.ty(t);
                self.widen_type(&ty);
            }
        }
        let token = Token::new(TableId::MethodDef, rid);
        if rid <= self.e.builder.row_count(TableId::MethodDef) {
            let flags = self.e.builder.get(token, 2);
            let wider = match flags & 7 {
                1 | 2 => 3,
                4 => 5,
                other => other,
            };
            self.e.builder.set(token, 2, (flags & !7) | wider);
        } else {
            self.e.widen_methods.insert(rid);
        }
        Ok(())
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
        let h = self.key(v).ok_or("a value without a high variable")?;
        if let Some(&a) = self.arg_of_high.get(&h) {
            return Ok(Holder::Arg(a));
        }
        if let Some(&l) = self.local_of.get(&h) {
            return Ok(Holder::Local(l));
        }
        let ty = match self.ty(v)? {
            Some(t) => t,
            // A variable only constants flow into takes its type from
            // where it goes: `return null` must not be a long.
            None => match self.use_type(v, 0)? {
                Some(t) => t,
                None => int_ty(self.f.vn(v).get_size()),
            },
        };
        if self.is_struct(&ty) {
            fail!("a struct value in a variable");
        }
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(h, l);
        self.local_types.insert(l, ty);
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
            // A new object, once its constructor ran: in the variable the
            // constructor call stored it in.
            Sem::Uninit(_) => {
                let holder = self.uninit_holder(v)?;
                if holder != v {
                    match self.slot_of(holder)? {
                        Holder::Arg(a) => self.asm.ldarg(a),
                        Holder::Local(l) => self.asm.ldloc(l),
                    }
                    return Ok(());
                }
            }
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
                        let token = self.field_token(owner, field, &owner_ty)?;
                        self.asm.ldflda(token);
                        Ok(())
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ..
                    }) => {
                        let token = self.field_token(owner, field, &owner_ty)?;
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
        if n.is_input() && self.space(v) == "register" {
            match self.input_arg(v)? {
                Some(a) => {
                    self.asm.ldarg(a);
                    return Ok(());
                }
                None => fail!("the MethodInfo argument used as a value"),
            }
        }
        // A stack slot read before anything wrote it: an incoming stack
        // argument above the frame, or a local the code reads unset (its
        // IL local starts zeroed).
        if n.is_input() && self.space(v) == "stack" && (n.get_offset() as i64) >= 0 {
            fail!("a parameter passed on the stack");
        }
        match self.slot_of(v)? {
            Holder::Arg(a) => self.asm.ldarg(a),
            Holder::Local(l) => {
                if want.is_some_and(is_ref)
                    && self
                        .local_types
                        .get(&l)
                        .is_some_and(|t| !is_ref(t) && !matches!(t, Ty::Ptr(_)))
                {
                    fail!("a number used as a reference");
                }
                self.asm.ldloc(l)
            }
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
        let ty = self
            .stack_types
            .get(&slot)
            .cloned()
            .or_else(|| want.cloned())
            .ok_or("a stack slot of unknown type")?;
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(key, l);
        Ok(l)
    }

    /// The type a variable's uses want: what it is returned as, passed
    /// as, or stored into.
    fn use_type(&mut self, v: VarnodeId, depth: u32) -> R<Option<Ty>> {
        if depth > 3 {
            return Ok(None);
        }
        let mut members = self
            .key(v)
            .and_then(|h| self.members.get(&h).cloned())
            .unwrap_or_default();
        members.push(v);
        for m in members {
            for &use_op in self.f.vn(m).descend() {
                let op = self.op(use_op);
                match op.code() {
                    OpCode::Return if op.num_input() > 1 && op.get_in(1) == m => {
                        return Ok(Some(self.sig.ret.ty.clone()));
                    }
                    OpCode::Call | OpCode::Callind => {
                        if let Some((_, types)) = self.call_params(op)?
                            && let Ok(slots) = self.arg_slots(use_op, &types)
                        {
                            for (k, t) in types.iter().enumerate() {
                                if slots[k] < op.num_input()
                                    && op.get_in(slots[k]) == m
                                    && !matches!(t, Ty::Ptr(_))
                                {
                                    return Ok(Some(t.clone()));
                                }
                            }
                        }
                    }
                    OpCode::Store if op.get_in(2) == m => {
                        if let Ok(Some(
                            Place::Field { ty, .. }
                            | Place::Static { ty, .. }
                            | Place::Element { element: ty, .. },
                        )) = self.place_of(op.get_in(1))
                        {
                            return Ok(Some(ty));
                        }
                    }
                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal => {
                        if let Some(out) = op.get_out()
                            && self.key(out) != self.key(m)
                        {
                            if let Some(t) = self.ty(out)? {
                                return Ok(Some(t));
                            }
                            if let Some(t) = self.use_type(out, depth + 1)? {
                                return Ok(Some(t));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(None)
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
        self.build_classes();
        // Written varnodes per high variable, for merged types.
        for ops in by_block.values() {
            for &o in ops {
                if let Some(out) = f.op(o).get_out()
                    && let Some(h) = self.key(out)
                {
                    self.members.entry(h).or_default().push(out);
                }
            }
        }
        let merges: Vec<OpId> = by_block
            .values()
            .flatten()
            .copied()
            .filter(|&o| {
                f.op(o).code() == OpCode::Multiequal
                    && f.op(o).get_out().is_some_and(|v| self.space(v) != "ram")
            })
            .collect();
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
                && let Some(h) = self.key(v)
            {
                // C# cannot assign `this` of a class: a variable it shares
                // with values computed in the body is not it.
                if a == 0 && !self.sig.is_static {
                    for &m in self.members.get(&h).map(Vec::as_slice).unwrap_or(&[]) {
                        if self.def(m).is_some_and(|d| {
                            !matches!(
                                d.code(),
                                OpCode::Multiequal | OpCode::Copy | OpCode::Cast | OpCode::Indirect
                            )
                        }) {
                            fail!("a merge of this with another value");
                        }
                    }
                }
                self.arg_of_high.insert(h, a);
            }
        }
        self.find_inductions(&merges)?;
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
                        // A null check: the value is about to be a call's
                        // receiver.
                        if let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            for (x, y) in [
                                (cond.get_in(0), cond.get_in(1)),
                                (cond.get_in(1), cond.get_in(0)),
                            ] {
                                if self.f.vn(y).is_constant()
                                    && self.f.vn(y).get_offset() == 0
                                    && !self.f.vn(x).is_constant()
                                {
                                    self.null_checked.push((index, x));
                                }
                            }
                        }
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
        self.plan_constructors(&order, &by_block)?;
        self.find_stack_types(&order, &by_block)?;
        self.find_dead_args(&order, &by_block)?;
        // What the kept effects read, transitively.
        let mut work: Vec<VarnodeId> = Vec::new();
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if self.dropped.contains(&o) {
                    continue;
                }
                if let Some((_, args)) = self.plans.get(&o) {
                    work.extend(args.iter().copied());
                    continue;
                }
                if let Some(&receiver) = self.receivers.get(&o) {
                    work.push(receiver);
                }
                match op.code() {
                    OpCode::Store | OpCode::Return | OpCode::Branchind => {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Callind {
                            work.push(op.get_in(0));
                        }
                        work.extend(
                            (1..op.num_input())
                                .filter(|&i| !self.dead_args.contains(&(o, i)))
                                .map(|i| op.get_in(i)),
                        )
                    }
                    OpCode::Cbranch if !forced.contains_key(&b) => work.push(op.get_in(1)),
                    _ => {}
                }
            }
        }
        while let Some(v) = work.pop() {
            let Some(h) = self.key(v) else { continue };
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
        self.current = Some(o);
        let out = op.get_out();
        let code = op.code();
        if self.dropped.contains(&o) {
            return Ok(false);
        }
        if let Some((ctor, args)) = self.plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            let token = self.e.method_ref(ctor, None);
            self.asm.newobj(token, args.len() as i32);
            let object = self.uninit_holder(op.get_in(1))?;
            self.store(object)?;
            return Ok(false);
        }
        // A stepping pointer starts or steps: its counter does.
        if let Some(v) = out {
            if let Some(&h) = self.induction_start.get(&v) {
                let c = self.counter(h);
                self.asm.ldc_i4(0);
                self.asm.stloc(c);
                return Ok(false);
            }
            if let Some(&h) = self.induction_step.get(&v) {
                let c = self.counter(h);
                self.asm.ldloc(c);
                self.asm.ldc_i4(1);
                self.asm.binary(0x58);
                self.asm.stloc(c);
                return Ok(false);
            }
        }
        // Values of skipped computations, and ones nothing reads, need no
        // code.
        if let Some(v) = out
            && !matches!(code, OpCode::Call | OpCode::Callind | OpCode::Store)
        {
            if self.space(v) == "ram" {
                return Ok(false);
            }
            // A stack slot may be read through its address, which the
            // varnodes do not show: its writes stay. Otherwise a value no
            // op reads, or whose variable nothing needs, is dead.
            if self.space(v) != "stack"
                && (self.f.vn(v).descend().is_empty()
                    || self.key(v).is_none_or(|h| !self.needed.contains(&h)))
            {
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
                    && self.key(src) == self.key(v)
                    && !self.f.vn(src).is_input()
                {
                    return Ok(false);
                }
                let want = match self.ty(v)? {
                    Some(t) => Some(t),
                    None => self.use_type(v, 0)?,
                };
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
                        let token = self.field_token(owner, field, &owner_ty)?;
                        self.asm.ldfld(token);
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ..
                    }) => {
                        let token = self.field_token(owner, field, &owner_ty)?;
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
                if let Some(Place::Field { ty, .. } | Place::Static { ty, .. }) =
                    self.place_of(op.get_in(1))?
                    && i64::from(self.f.vn(value).get_size()) > self.size_of(&ty)
                {
                    fail!("a store of several fields at once");
                }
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
                        let token = self.field_token(owner, field, &owner_ty)?;
                        self.asm.stfld(token);
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ty,
                    }) => {
                        self.load(value, Some(&ty))?;
                        let token = self.field_token(owner, field, &owner_ty)?;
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

    fn element_index(&mut self, index: Option<Index>, constant: i64) -> R<()> {
        match index {
            Some(Index::Counter(h)) => {
                let counter = self.counter(h);
                self.asm.ldloc(counter);
                if constant != 0 {
                    self.asm.ldc_i4(constant as i32);
                    self.asm.binary(0x58);
                }
            }
            Some(Index::Value(i)) => {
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
        // Only comparisons may take an object reference (with null or
        // another reference).
        if !matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
            for i in 0..op.num_input() {
                if self.ty(op.get_in(i))?.is_some_and(|t| is_ref(&t)) {
                    fail!("arithmetic on an object reference");
                }
            }
        }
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
                // One field of a load of several.
                if let Sem::Wide(wide) = self.sem(a)? {
                    let part = Addr {
                        offset: wide.offset + shift as i64,
                        ..wide
                    };
                    match self.place_at(part)? {
                        Some(Place::Field {
                            owner,
                            field,
                            owner_ty,
                            object,
                            ..
                        }) => {
                            self.load(object, None)?;
                            let token = self.field_token(owner, field, &owner_ty)?;
                            self.asm.ldfld(token);
                        }
                        Some(Place::Static {
                            owner,
                            field,
                            owner_ty,
                            ..
                        }) => {
                            let token = self.field_token(owner, field, &owner_ty)?;
                            self.asm.ldsfld(token);
                        }
                        _ => fail!("a part of a wide load that is no field"),
                    }
                    return self.store(v);
                }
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
            let (class, generic) = callee.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
                (s.class_args.clone(), s.method_args.clone())
            });
            param_types.push(Some(subst(
                &self.rt.registration.ty(param.type_index),
                &class,
                &generic,
            )));
        }
        if self.is_struct(&callee.ret) || param_types.iter().flatten().any(|t| self.is_struct(t)) {
            fail!("a call that passes or returns a struct");
        }
        // An instance method of a struct takes `this` by reference: the
        // address of a struct the code keeps somewhere. Numbers live in
        // locals of their own type.
        if !callee.is_static
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type() && !d.is_enum() && !is_primitive_def(&d))
        {
            fail!("a call of a struct method");
        }
        self.widen_method(callee.method)?;
        let token = self.method_token(callee.method, callee.spec.as_ref());
        let returns = callee.ret != Ty::Primitive(kind::VOID);
        if std::env::var_os("FATHOM_LIFT_TRACE").is_some() && m.name == ".ctor" {
            let object = args[0];
            eprintln!(
                "  ctor call: object sem {:?} def {:?}",
                self.sem(object),
                self.def(object).map(|d| d.code())
            );
        }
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
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        for (k, &arg) in args.iter().enumerate() {
            let want = param_types[k].clone();
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, k as i32 + 1)))
            {
                let param = declared.get(k).cloned().ok_or("parameter")?;
                if k == 0 && !callee.is_static {
                    self.unset_receiver(&param)?;
                } else {
                    self.unset_arg(&param, false)?;
                }
                continue;
            }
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
        self.space(v) != "ram" && self.key(v).is_some_and(|h| self.needed.contains(&h))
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
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        if declared.len() != usize::from(method.parameter_count) + 1 {
            fail!(
                "virtual call of {} with an unexpected signature",
                method.name
            );
        }
        let slots = self.arg_slots(self.current.ok_or("no current op")?, &declared)?;
        let args: Vec<VarnodeId> = slots.iter().map(|&s| op.get_in(s)).collect();
        if self
            .current
            .is_some_and(|c| self.dead_args.contains(&(c, slots[0])))
        {
            self.unset_receiver(declared.first().ok_or("receiver")?)?;
        } else {
            self.load(args[0], None)?;
        }
        for p in 0..u32::from(method.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(method.parameter_start + p)
                .ok_or("parameter")?;
            let class = self
                .class_args(&_owner, self.e.layout.method_owner[m as usize])
                .unwrap_or_default();
            let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
            if self.is_struct(&ty) {
                fail!("a virtual call that passes a struct");
            }
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, slots[p as usize + 1])))
            {
                self.unset_arg(&ty, false)?;
                continue;
            }
            self.load(args[p as usize + 1], Some(&ty))?;
        }
        self.widen_method(m)?;
        let token = self.e.method_ref(m, None);
        let ret_ty = self.return_type(m, &_owner);
        if self.is_struct(&ret_ty) {
            fail!("a virtual call that returns a struct");
        }
        let returns = ret_ty != Ty::Primitive(kind::VOID);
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
