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

use super::abi;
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

mod dispatch;
mod parts;

/// Where `Il2CppClass` keeps what compiled code reads.
#[derive(Clone, Copy, Debug)]
pub struct ClassLayout {
    pub static_fields: i64,
    pub vtable: i64,
}

/// `ty` with a class's type parameters (`!n`) and a method's (`!!n`)
/// replaced by the arguments given; ones without an argument stay.
/// A field of a struct: (number in its definition, offset in a value,
/// type).
type StructField = (u32, i64, Ty);

/// Whether a value of type `ty` holds a value of one of its type
/// parameters bound to a value type (not behind a reference).
fn value_parameter(ty: &Ty, class: &[Ty], method: &[Ty]) -> bool {
    match ty {
        Ty::Var(n) => class.get(usize::from(*n)).is_none_or(|t| !is_ref(t)),
        Ty::MVar(n) => method.get(usize::from(*n)).is_none_or(|t| !is_ref(t)),
        Ty::GenericInst {
            value_type: true,
            args,
            ..
        } => args.iter().any(|a| value_parameter(a, class, method)),
        _ => false,
    }
}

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
    /// An instance constructor.
    pub constructor: bool,
    /// A static constructor.
    pub class_constructor: bool,
}

/// Where `MethodInfo` keeps `rgctx_data`: after the method pointers, the
/// invoker, the name, the class, the return type and the parameters.
const METHOD_RGCTX: i64 = 0x38;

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
    /// `obj->klass->vtable[slot].methodPtr` (or `.method`); for an
    /// interface's slot, the interface (Il2CppType index).
    VSlot {
        object: VarnodeId,
        slot: i64,
        method: bool,
        interface: Option<u32>,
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
    /// Bytes of several fields together, not one C# value: see
    /// [`parts`].
    Packed,
    /// A value nothing in C# corresponds to (a class-initialised flag).
    Ignore,
    /// A field of an `Il2CppClass` (neither the vtable nor the static
    /// fields): the class of an object, or a class the code names.
    ClassField { of: ClassOf, offset: i64 },
    /// `MethodInfo->rgctx_data`: this method's runtime generic context.
    Rgctx,
    /// `obj->klass->typeHierarchy[K->typeHierarchyDepth - 1]`: the
    /// ancestor of the object's class at the depth of class `K` (an
    /// Il2CppType index), which is `K` when the object is a `K`.
    Ancestor { object: VarnodeId, class: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum ClassOf {
    Object(VarnodeId),
    Type(u32),
}

#[derive(Clone, Debug, PartialEq)]
enum Base {
    Object(VarnodeId),
    /// A stack slot, by its offset from the incoming stack pointer.
    Stack(u64),
    Statics(u32),
    Klass(VarnodeId),
    Class(u32),
    /// A table an object's class points to, at this offset in the class
    /// (its type hierarchy).
    ClassTable(VarnodeId, i64),
    /// What the `ref` or `out` parameter with this IL argument number
    /// points to.
    ArgPointee(u16),
    /// `il2cpp_defaults`.
    Defaults,
    /// The hidden MethodInfo argument.
    MethodInfo,
    /// The runtime generic context.
    Rgctx,
    /// The memory a struct result goes to, which the caller passes in
    /// `x8`.
    Result,
    /// The `VirtualInvokeData` of slot `slot` of interface `interface`
    /// (Il2CppType index) in `object`'s class.
    Interface {
        object: VarnodeId,
        interface: u32,
        slot: i64,
    },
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
#[derive(Clone, Debug, PartialEq)]
enum Place {
    /// A local variable kept on the stack.
    Stack(u64),
    /// A struct kept on the stack at this offset, in a local.
    Slot {
        start: u64,
        ty: Ty,
    },
    /// A struct a varnode's variable holds (a parameter or a result
    /// passed in registers).
    Value {
        v: VarnodeId,
        ty: Ty,
    },
    /// A local the lifter made.
    Local {
        local: u16,
        ty: Ty,
    },
    /// The struct this method returns through `x8`.
    Result {
        ty: Ty,
    },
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
    /// What a `ref` or `out` parameter points to.
    Pointee {
        arg: u16,
        ty: Ty,
    },
    /// A field of a struct kept at `outer`.
    Inner {
        outer: Box<Place>,
        owner: u32,
        field: u32,
        owner_ty: Ty,
        ty: Ty,
    },
    Element {
        array: VarnodeId,
        index: Option<Index>,
        constant: i64,
        element: Ty,
    },
}

/// `p` with `from`, a place it lies within, replaced by `to`.
fn replace_outer(p: &Place, from: &Place, to: &Place) -> Place {
    if p == from {
        return to.clone();
    }
    match p {
        Place::Inner {
            outer,
            owner,
            field,
            owner_ty,
            ty,
        } => Place::Inner {
            outer: Box::new(replace_outer(outer, from, to)),
            owner: *owner,
            field: *field,
            owner_ty: owner_ty.clone(),
            ty: ty.clone(),
        },
        other => other.clone(),
    }
}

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

/// The IL argument an input register holds under the AAPCS64 assignment of
/// `sig`'s parameters, or None for the hidden `MethodInfo*` and registers
/// past the parameters.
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
    let slots: Vec<Slot> = sig.params.iter().map(|p| p.slot.clone()).collect();
    let mut ints = 0;
    for (i, (first, p)) in abi::assign(&slots).into_iter().zip(&slots).enumerate() {
        let Some((is_float, at)) = first else {
            continue;
        };
        let count = match abi::pass(p) {
            abi::Pass::Floats(n) | abi::Pass::Ints(n) => n,
            _ => 1,
        };
        if !is_float {
            ints = ints.max(at + count);
        }
        if is_float == float && (at..at + count).contains(&number) {
            if number != at {
                fail!("input {name}, a later register of a struct parameter");
            }
            return Ok(Some(i as u16));
        }
    }
    // The hidden MethodInfo, or a register a tail call leaves as it
    // was: nothing C# reads.
    if !float && number >= ints {
        return Ok(None);
    }
    fail!("input {name} is no parameter")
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
    /// What values are that their own ops do not say (interface dispatch).
    sem_overrides: HashMap<VarnodeId, Sem>,
    /// Values left on the IL stack for their one use, oldest first: see
    /// [`Self::store`].
    pending: Vec<Pending>,
    /// Values ops took from the stack, with where they were pushed: no
    /// variable holds them unless [`Self::keep_copy`] puts one there.
    inlined: Vec<Pending>,
    /// Every value an op took from the stack.
    taken: HashSet<VarnodeId>,
    /// Where the code of the op being emitted starts.
    op_start: usize,
    /// How many values were left on the stack so far.
    pushes: usize,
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
    /// `IsInst` calls whose null result raises: casts.
    castclass: HashSet<OpId>,
    /// The classes (Il2CppType indices) each variable is tested for.
    tests: HashMap<u32, Vec<u32>>,
    /// Call arguments (op, input slot) the caller left unset because the
    /// callee never reads them: registers holding something else.
    dead_args: HashSet<(OpId, i32)>,
    /// High variables something written reads.
    needed: HashSet<u32>,
    /// Indirect calls given the prototype of the method they call.
    fixed_calls: &'x HashSet<u64>,
    /// Copies of scalars packed values read, taken where the packed
    /// value was made, for variables that change before it is read.
    snaps: HashMap<VarnodeId, u16>,
    /// The fields a load of several copied out, by (load, offset).
    wide_temps: HashMap<(VarnodeId, i64), u16>,
    /// Structs kept on the stack, by their start.
    struct_slots: std::collections::BTreeMap<u64, Ty>,
    /// The local of the struct returned through `x8`.
    result_local: Option<u16>,
    /// Writes that together zero a whole struct kept on the stack: the
    /// first sets it to `default` (Some, with the struct's start), the
    /// others do nothing.
    zeroings: HashMap<OpId, Option<u64>>,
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
    /// Shared generic code Ghidra has a prototype for.
    shared: &'x HashSet<u64>,
    /// This method's runtime generic context entries (kind, index).
    rgctx: &'x [(i32, u32)],
    /// The type definition the method belongs to.
    owner: u32,
    /// Inlined constructors: the base constructor call to write as `new`.
    plans: HashMap<OpId, (u32, Vec<VarnodeId>)>,
    /// Base constructor calls on `this` that stand for an inlined
    /// constructor of the direct base class: (constructor, arguments).
    base_plans: HashMap<OpId, (u32, Vec<VarnodeId>)>,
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
        shared: &'x HashSet<u64>,
        rgctx: &'x [(i32, u32)],
        fixed_calls: &'x HashSet<u64>,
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
            sem_overrides: HashMap::new(),
            pending: Vec::new(),
            inlined: Vec::new(),
            taken: HashSet::new(),
            op_start: 0,
            pushes: 0,
            ty_memo: HashMap::new(),
            in_progress: HashSet::new(),
            ty_progress: HashSet::new(),
            members: HashMap::new(),
            needed: HashSet::new(),
            snaps: HashMap::new(),
            fixed_calls,
            wide_temps: HashMap::new(),
            struct_slots: Default::default(),
            result_local: None,
            zeroings: HashMap::new(),
            dead_args: HashSet::new(),
            current: None,
            castclass: HashSet::new(),
            tests: HashMap::new(),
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
            shared,
            rgctx,
            owner,
            plans: HashMap::new(),
            base_plans: HashMap::new(),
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
        // A value in several registers (a struct): its first, which holds
        // the least significant piece and comes last.
        if space.get_name() == "join" {
            let record = space.find_join(n.get_offset()).ok()??;
            let low = record.get_pieces().last()?;
            let piece_space = low.space.as_ref()?;
            if piece_space.get_name() != "register" {
                return None;
            }
            return Some(self.arch.translate.as_ref()?.get_register_name(
                piece_space,
                low.offset,
                low.size as i32,
            ));
        }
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

    /// The name of the user-defined op a `CALLOTHER` runs (a SIMD
    /// instruction, say).
    fn userop(&self, op: &PcodeOp) -> String {
        self.constant(op.get_in(0))
            .and_then(|i| self.arch.userops.get_op(i as u32))
            .map_or_else(String::new, |u| u.get_name().to_string())
    }

    /// Whether `v` is an input in registers (one, or several joined).
    fn is_reg_input(&self, v: VarnodeId) -> bool {
        self.f.vn(v).is_input() && matches!(self.space(v).as_str(), "register" | "join")
    }

    /// Whether this method returns a struct through memory its caller
    /// passes in `x8`.
    fn returns_indirect(&self) -> bool {
        let ret = super::slot(&self.rt.layouts, &self.sig.ret);
        abi::pass(&ret) == abi::Pass::Indirect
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
        if let Some(s) = self.sem_overrides.get(&v) {
            return Ok(s.clone());
        }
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
        if self.space(v) == "stack" && self.struct_slot_at(n.get_offset()).is_some() {
            return Ok(Sem::Packed);
        }
        if self.is_reg_input(v) {
            // The memory for a struct result, which the caller passes.
            if self.register(v).as_deref() == Some("x8") && self.returns_indirect() {
                return Ok(Sem::Addr(Addr {
                    base: Base::Result,
                    offset: 0,
                    index: None,
                }));
            }
            return Ok(match self.input_arg(v)? {
                // A struct too big for registers: the address of the
                // caller's copy.
                Some(a)
                    if !self.sig.params[usize::from(a)].ty.by_ref
                        && abi::pass(&self.sig.params[usize::from(a)].slot)
                            == abi::Pass::Indirect =>
                {
                    Sem::Addr(Addr {
                        base: Base::ArgPointee(a),
                        offset: 0,
                        index: None,
                    })
                }
                Some(_) => Sem::Value,
                None => Sem::MethodInfo,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(Sem::Value);
        };
        let input = |i: i32| op.get_in(i);
        // Bytes of a struct moved, shifted or put together in registers
        // (a variable in memory keeps what it is given).
        let in_register = matches!(self.space(v).as_str(), "register" | "unique" | "join");
        match op.code() {
            _ if !in_register => {}
            OpCode::Piece => return Ok(Sem::Packed),
            // A vector of one value in every lane.
            OpCode::Callother if matches!(self.userop(op).as_str(), "NEON_fmov" | "NEON_dup") => {
                return Ok(Sem::Packed);
            }
            OpCode::Copy
            | OpCode::Cast
            | OpCode::Subpiece
            | OpCode::IntZext
            | OpCode::IntRight
            | OpCode::IntLeft
            | OpCode::IntOr
            | OpCode::IntXor
            | OpCode::IntAnd
            | OpCode::Indirect => {
                // Wider than any number, or in several registers: a
                // struct's bytes.
                if op.code() != OpCode::Indirect && (n.get_size() > 8 || self.space(v) == "join") {
                    return Ok(Sem::Packed);
                }
                for i in 0..op.num_input() {
                    if op.code() == OpCode::Indirect && i > 0 {
                        break;
                    }
                    if self.structy(input(i))? {
                        return Ok(Sem::Packed);
                    }
                }
            }
            _ => {}
        }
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
                            Some(
                                Sem::MethodInfo
                                | Sem::Ignore
                                | Sem::Global(_)
                                | Sem::ClassField {
                                    of: ClassOf::Type(_),
                                    ..
                                },
                            ) if matches!(
                                s,
                                Sem::MethodInfo
                                    | Sem::Ignore
                                    | Sem::Global(_)
                                    | Sem::ClassField {
                                        of: ClassOf::Type(_),
                                        ..
                                    }
                            ) =>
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
            OpCode::IntOr if self.address(v)?.is_some() => Sem::Addr(self.address(v)?.unwrap()),
            OpCode::IntAdd | OpCode::Ptradd | OpCode::Ptrsub => match self.address(v)? {
                Some(a) => Sem::Addr(a),
                None if op.code() == OpCode::IntAdd
                    && (self.structy(input(0))? || self.structy(input(1))?) =>
                {
                    Sem::Packed
                }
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
                    Sem::Rgctx => self.rgctx_entry(0)?,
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
                                interface: None,
                            }
                        }
                        // The invoke data the object's class has for an
                        // interface method.
                        (
                            Base::Interface {
                                object,
                                interface,
                                slot,
                            },
                            None,
                        ) if a.offset == 0 || a.offset == 8 => Sem::VSlot {
                            object: *object,
                            slot: *slot,
                            method: a.offset == 8,
                            interface: Some(*interface),
                        },
                        (Base::Klass(o), None) => Sem::ClassField {
                            of: ClassOf::Object(*o),
                            offset: a.offset,
                        },
                        (Base::Class(t), None) if a.offset == self.layout.static_fields => {
                            Sem::Statics(*t)
                        }
                        (Base::Class(t), None) => Sem::ClassField {
                            of: ClassOf::Type(*t),
                            offset: a.offset,
                        },
                        (Base::Class(_), _) => Sem::Ignore,
                        (Base::MethodInfo, None) if a.offset == METHOD_RGCTX => Sem::Rgctx,
                        // An entry of the runtime generic context: what
                        // the generic definition's code names by type
                        // parameter.
                        (Base::Rgctx, None) if a.offset % 8 == 0 && a.offset >= 0 => {
                            self.rgctx_entry((a.offset / 8) as usize)?
                        }
                        // A base library class the runtime keeps.
                        (Base::Defaults, None) => {
                            match Runtime::default_class(a.offset)
                                .and_then(|k| self.e.layout.primitives.get(&k))
                                .and_then(|&d| self.rt.metadata.type_def(d))
                            {
                                Some(d) => Sem::Usage(Usage::Class(d.byval_type)),
                                None => Sem::Ignore,
                            }
                        }
                        (Base::ClassTable(o, _), Some((Index::Value(x), 8))) if a.offset == -8 => {
                            match self.sem(x)? {
                                Sem::ClassField {
                                    of: ClassOf::Type(t),
                                    ..
                                } => Sem::Ancestor {
                                    object: *o,
                                    class: t,
                                },
                                _ => Sem::Value,
                            }
                        }
                        _ => Sem::Value,
                    },
                    Sem::Usage(Usage::Class(t)) => {
                        let _ = t;
                        Sem::Ignore
                    }
                    _ => Sem::Value,
                }
            }
            // A class's byte field widened for indexing.
            OpCode::IntZext => match self.sem(input(0))? {
                s @ Sem::ClassField { .. } => s,
                _ => Sem::Value,
            },
            OpCode::Call if matches!(self.upkeep(op)?, Some(Some(_))) => {
                let Some(Some(t)) = self.upkeep(op)? else {
                    unreachable!()
                };
                Sem::Usage(Usage::Class(t))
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
            Some(
                Place::Field { ty, .. }
                | Place::Static { ty, .. }
                | Place::Pointee { ty, .. }
                | Place::Inner { ty, .. },
            ) => self.size_of(&ty) < i64::from(size),
            _ => false,
        })
    }

    fn size_of(&self, ty: &Ty) -> i64 {
        self.rt
            .layouts
            .size_align(ty)
            .map_or(8, |(size, _)| i64::from(size))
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
                // `new` of a class whose constructor was inlined, or this
                // constructor's base call when the base class's
                // constructor was inlined into it.
                let (class, on_this) = match self.sem(object)? {
                    Sem::Uninit(t) => (self.rt.registration.ty(t), false),
                    _ if self.sig.constructor && self.is_this(object)? => {
                        let own = self.rt.metadata.type_def(self.owner).ok_or("type")?;
                        if own.parent == NONE {
                            continue;
                        }
                        (self.rt.registration.ty(own.parent), true)
                    }
                    _ => continue,
                };
                let callee_owner = self.e.layout.method_owner[callee.method as usize];
                if on_this && callee_owner == self.owner {
                    continue;
                }
                let k = match class {
                    Ty::Def { def, .. } => def,
                    Ty::GenericInst { def, .. } if on_this && callee_owner != def => {
                        fail!("a base constructor of a generic class inlined")
                    }
                    _ => continue,
                };
                if callee_owner == k {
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
                        // This class's own fields are not the base
                        // constructor's to set.
                        && !(on_this && owner == self.owner)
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
                if on_this {
                    self.base_plans.insert(o, (ctor, args));
                } else {
                    self.plans.insert(o, (ctor, args));
                }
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
        let stack_at = |t: &mut Self, v: VarnodeId| match t.sem(v) {
            Ok(Sem::Addr(Addr {
                base: Base::Stack(slot),
                offset,
                index: None,
            })) => Some(slot.wrapping_add(offset as u64)),
            _ => None,
        };
        let mut built: Vec<(VarnodeId, Ty)> = Vec::new();
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                // A struct value's bytes kept on the stack: a struct kept
                // there.
                if matches!(
                    op.code(),
                    OpCode::Copy | OpCode::Indirect | OpCode::Subpiece
                ) && let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                    && let Some((at, ty)) = self.struct_source(op)?
                {
                    let start = self.f.vn(out).get_offset().wrapping_sub(at as u64);
                    self.struct_slots.entry(start).or_insert(ty);
                }
                if op.code() == OpCode::Return
                    && op.num_input() > 1
                    && self.is_struct(&self.sig.ret.ty)
                    && !self.returns_indirect()
                {
                    built.push((op.get_in(1), self.sig.ret.ty.clone()));
                }
                // A direct call, or a virtual one given its method's
                // prototype.
                let (method, ret) = match op.code() {
                    OpCode::Call => match self.callee(op) {
                        Ok(Some(c)) => (c.method, c.ret),
                        _ => continue,
                    },
                    OpCode::Callind => {
                        let Ok(Sem::VSlot {
                            object,
                            slot,
                            interface,
                            ..
                        }) = self.sem(op.get_in(0))
                        else {
                            continue;
                        };
                        match self.virtual_method(object, slot, interface) {
                            Ok(Some((m, owner))) => (m, self.return_type(m, &owner)),
                            _ => continue,
                        }
                    }
                    _ => continue,
                };
                let Some(m) = self.rt.metadata.method(method) else {
                    continue;
                };
                // The memory a struct result goes to.
                let hidden = self.passes(&ret) == abi::Pass::Indirect;
                if hidden
                    && op.num_input() > 1
                    && let Some(slot) = stack_at(self, op.get_in(1))
                {
                    self.struct_slots.insert(slot, ret.clone());
                }
                let Ok(Some((_, types))) = self.call_params(op) else {
                    continue;
                };
                let first = 1 + i32::from(hidden);
                // Where each argument is among the inputs: in order, but
                // by register for a call Ghidra guessed the inputs of.
                let positions: Vec<i32> = if op.code() == OpCode::Callind
                    && !self.fixed_calls.contains(&op.get_addr().get_offset())
                {
                    match self.arg_slots(o, &types) {
                        Ok(p) => p,
                        Err(_) => continue,
                    }
                } else {
                    (first..first + types.len() as i32).collect()
                };
                for (k, ty) in types.iter().enumerate() {
                    let Some(&at) = positions.get(k) else { break };
                    if at < 1 || at >= op.num_input() {
                        continue;
                    }
                    let arg = op.get_in(at);
                    let instance = m.flags & 0x10 == 0;
                    // A value type's method takes the value by reference.
                    let ty = if k == 0 && instance {
                        match self.rt.metadata.type_def(m.declaring_type) {
                            Some(d) if d.is_value_type() => {
                                if is_primitive_def(&d) || d.is_enum() {
                                    if let Some(slot) = stack_at(self, arg) {
                                        self.stack_types
                                            .insert(slot, self.rt.registration.ty(d.byval_type));
                                    }
                                    continue;
                                }
                                Ty::Ptr(Box::new(ty.clone()))
                            }
                            _ => continue,
                        }
                    } else {
                        ty.clone()
                    };
                    match &ty {
                        Ty::Ptr(inner) => {
                            if let Some(slot) = stack_at(self, arg) {
                                if self.is_struct(inner) {
                                    if self.passes(inner) != abi::Pass::None {
                                        self.struct_slots.insert(slot, (**inner).clone());
                                    }
                                } else {
                                    self.stack_types.insert(slot, (**inner).clone());
                                }
                            }
                        }
                        t if self.is_struct(t) => match self.passes(t) {
                            abi::Pass::Indirect => {
                                if let Some(slot) = stack_at(self, arg) {
                                    self.struct_slots.insert(slot, t.clone());
                                }
                            }
                            _ => built.push((arg, t.clone())),
                        },
                        _ => {}
                    }
                }
            }
        }
        // A struct put together from stack slots: a struct kept there.
        for (v, ty) in built {
            let mut pieces = Vec::new();
            self.stack_pieces(v, 0, &mut pieces);
            let starts: HashSet<u64> = pieces
                .iter()
                .map(|&(at, slot)| slot.wrapping_sub(at as u64))
                .collect();
            if starts.len() == 1 {
                let start = *starts.iter().next().unwrap();
                self.struct_slots.entry(start).or_insert(ty);
            }
        }
        // What stack varnodes are depends on the structs found.
        if !self.struct_slots.is_empty() {
            self.sem_memo.clear();
            self.ty_memo.clear();
        }
        Ok(())
    }

    /// The struct value whose bytes `op` copies, with the offset in it
    /// they start at.
    fn struct_source(&mut self, op: &PcodeOp) -> R<Option<(i64, Ty)>> {
        let (mut v, mut at) = match op.code() {
            OpCode::Copy | OpCode::Indirect => (op.get_in(0), 0),
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => (op.get_in(0), c as i64),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        for _ in 0..8 {
            if self.f.vn(v).is_constant() {
                return Ok(None);
            }
            if let Some(t) = self.struct_value(v)? {
                return Ok(Some((at, t)));
            }
            // A load of several fields of a struct in memory.
            if let Sem::Wide(a) = self.sem(v)?
                && let Some(leaf) = self.place_at(a)?
                && let Some((outer, ty, offset)) = self.outermost_struct(&leaf)
            {
                let _ = outer;
                return Ok(Some((at + offset, ty)));
            }
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                Some(d) if d.code() == OpCode::Subpiece => {
                    at += self.constant(d.get_in(1)).ok_or("subpiece")? as i64;
                    v = d.get_in(0);
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// The stack varnodes a value is put together from, with where each
    /// goes in it: (offset in the value, stack offset).
    fn stack_pieces(&self, v: VarnodeId, at: i64, out: &mut Vec<(i64, u64)>) {
        if self.space(v) == "stack" {
            out.push((at, self.f.vn(v).get_offset()));
            return;
        }
        let Some(op) = self.def(v) else { return };
        match op.code() {
            OpCode::Copy | OpCode::Cast => self.stack_pieces(op.get_in(0), at, out),
            OpCode::Piece => {
                let low = op.get_in(1);
                self.stack_pieces(low, at, out);
                let width = i64::from(self.f.vn(low).get_size());
                self.stack_pieces(op.get_in(0), at + width, out);
            }
            _ => {}
        }
    }

    /// How a value of type `ty` travels in a call.
    fn passes(&self, ty: &Ty) -> abi::Pass {
        let slot = super::slot(
            &self.rt.layouts,
            &TypeUse {
                ty: ty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        if matches!(slot, Slot::Struct(..)) && super::slot_size(&slot).is_none() {
            return abi::Pass::None;
        }
        abi::pass(&slot)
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
                    interface,
                } => match self.virtual_method(object, slot, interface)? {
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
            types.push(self.owner_ty(owner, &class).ok_or("type")?);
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

    /// Whether no value can be of both reference types `a` and `b`: two
    /// classes (not interfaces) neither derives from, or an array and a
    /// class other than its bases.
    fn unrelated(&self, a: &Ty, b: &Ty) -> bool {
        let class = |t: &Ty| match t {
            Ty::Def {
                def,
                value_type: false,
            }
            | Ty::GenericInst {
                def,
                value_type: false,
                ..
            } => self
                .rt
                .metadata
                .type_def(*def)
                .filter(|d| d.flags & 0x20 == 0)
                .map(|_| *def),
            _ => None,
        };
        let array_base = |def: u32| {
            self.rt
                .metadata
                .type_def(def)
                .is_some_and(|d| d.namespace == "System" && matches!(d.name, "Array" | "Object"))
        };
        match (a, b) {
            (Ty::SzArray(_) | Ty::Array(..), other) | (other, Ty::SzArray(_) | Ty::Array(..)) => {
                class(other).is_some_and(|d| !array_base(d))
            }
            _ => match (class(a), class(b)) {
                (Some(x), Some(y)) => !self.derives(x, y) && !self.derives(y, x),
                _ => false,
            },
        }
    }

    /// Type definition `def` as the type a member belongs to: an instance
    /// with type arguments `class` when it is generic.
    fn owner_ty(&self, def: u32, class: &[Ty]) -> Option<Ty> {
        let d = self.rt.metadata.type_def(def)?;
        if d.generic_container != NONE && !class.is_empty() {
            return Some(Ty::GenericInst {
                def,
                value_type: d.is_value_type(),
                args: class.to_vec(),
            });
        }
        Some(self.rt.registration.ty(d.byval_type))
    }

    /// The input slot of each IL argument (`this` first) of a call: in
    /// order for a direct call, whose prototype is fixed; by AAPCS64
    /// register for an indirect one, whose inputs Ghidra orders itself.
    fn arg_slots(&mut self, o: OpId, types: &[Ty]) -> R<Vec<i32>> {
        let op = self.op(o);
        let fixed = self.fixed_calls.contains(&op.get_addr().get_offset());
        if op.code() != OpCode::Callind || fixed {
            let hidden = if fixed {
                match self.call_params(op)? {
                    Some((m, _)) => {
                        let owner = match self.sem(op.get_in(0))? {
                            Sem::VSlot {
                                object,
                                slot,
                                interface,
                                ..
                            } => self
                                .virtual_method(object, slot, interface)?
                                .map(|(_, o)| o),
                            _ => None,
                        };
                        let ret = match owner {
                            Some(o) => self.return_type(m, &o),
                            None => Ty::Primitive(kind::VOID),
                        };
                        self.passes(&ret) == abi::Pass::Indirect
                    }
                    None => false,
                }
            } else {
                match self.callee(op) {
                    Ok(Some(c)) => self.passes(&c.ret) == abi::Pass::Indirect,
                    _ => false,
                }
            };
            let first = 1 + i32::from(hidden);
            return Ok((first..first + types.len() as i32).collect());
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
                    || self.base_plans.contains_key(&o)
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
                    // A struct's bytes come in pieces of other types.
                    if self.is_struct(param) {
                        continue;
                    }
                    let arg = op.get_in(slot);
                    if self.f.vn(arg).is_constant() {
                        continue;
                    }
                    let actual = match self.sem(arg)? {
                        Sem::Value | Sem::Uninit(_) => self.ty(arg)?,
                        _ => continue,
                    };
                    let tested = self.tested(arg);
                    if let Some(actual) = actual
                        && !self.fits(&actual, param)
                        && !tested
                            .iter()
                            .any(|&k| self.fits(&self.rt.registration.ty(k), param))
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
            // A struct's default: a local nothing writes.
            t if self.is_struct(t) => {
                let l = self.temp(t);
                self.asm.ldloc(l);
            }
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
            // An or into an address's low bits, which the stack's 16-byte
            // alignment keeps zero: an add.
            OpCode::IntOr => {
                let Some(c) = self.constant(op.get_in(1)) else {
                    return Ok(None);
                };
                return Ok(match self.sem(op.get_in(0))? {
                    Sem::Addr(Addr {
                        base: Base::Stack(slot),
                        offset,
                        index: None,
                    }) if c < 16 && (slot.wrapping_add(offset as u64) & c) == 0 => Some(Addr {
                        base: Base::Stack(slot),
                        offset: offset + c as i64,
                        index: None,
                    }),
                    _ => None,
                });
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

    /// The `ref` or `out` parameter `v` is, through copies and casts.
    fn byref_arg(&mut self, v: VarnodeId) -> R<Option<u16>> {
        let r = self.root(v);
        if self.is_reg_input(r)
            && let Some(a) = self.input_arg(r)?
            && self.sig.params[a as usize].ty.by_ref
        {
            return Ok(Some(a));
        }
        Ok(None)
    }

    fn base_of(&mut self, v: VarnodeId) -> R<Option<Base>> {
        if let Some(a) = self.byref_arg(v)? {
            return Ok(Some(Base::ArgPointee(a)));
        }
        Ok(match self.sem(v)? {
            // A reference among a struct's bytes (a field of a struct kept
            // on the stack, say) is read as that field.
            Sem::Value | Sem::Uninit(_) | Sem::Packed if self.is_object(v)? => {
                Some(Base::Object(v))
            }
            Sem::Statics(t) => Some(Base::Statics(t)),
            Sem::Klass(o) => Some(Base::Klass(o)),
            Sem::Usage(Usage::Class(t)) => Some(Base::Class(t)),
            Sem::Global(g)
                if self.rt.defaults.is_some() && self.rt.image.pointer(g) == self.rt.defaults =>
            {
                Some(Base::Defaults)
            }
            Sem::MethodInfo => Some(Base::MethodInfo),
            Sem::Rgctx => Some(Base::Rgctx),
            Sem::ClassField {
                of: ClassOf::Object(o),
                offset,
            } => Some(Base::ClassTable(o, offset)),
            _ => None,
        })
    }

    /// A type test `object is K` the code makes by comparing (as
    /// `IsInstClass` inlines it) the ancestor of the object's class at
    /// `K`'s depth with `K`, or, for a sealed `K`, the object's class
    /// itself: (object, Il2CppType index of `K`).
    fn type_test(&mut self, op: &PcodeOp) -> R<Option<(VarnodeId, u32)>> {
        if !matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
            return Ok(None);
        }
        for (x, y) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            let Sem::Usage(Usage::Class(k)) = self.sem(y)? else {
                continue;
            };
            match self.sem(x)? {
                Sem::Ancestor { object, class } if class == k => {
                    return Ok(Some((self.root(object), k)));
                }
                Sem::Klass(object) => {
                    let sealed_class = match self.rt.registration.ty(k) {
                        Ty::Primitive(kind::STRING) => true,
                        Ty::Def {
                            def,
                            value_type: false,
                        } => self
                            .rt
                            .metadata
                            .type_def(def)
                            .is_some_and(|d| d.flags & 0x100 != 0 && d.flags & 0x20 == 0),
                        _ => false,
                    };
                    if sealed_class {
                        return Ok(Some((self.root(object), k)));
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// Whether a branch only compares the depth of an object's class in
    /// the type hierarchy with a class's, the guard of a type test:
    /// (object, class field offset).
    fn depth_check(&mut self, cond: VarnodeId) -> R<Option<(VarnodeId, u32)>> {
        let Some(op) = self.def(cond) else {
            return Ok(None);
        };
        if !matches!(
            op.code(),
            OpCode::IntLess | OpCode::IntLessequal | OpCode::IntSless | OpCode::IntSlessequal
        ) {
            return Ok(None);
        }
        let (a, b) = (self.sem(op.get_in(0))?, self.sem(op.get_in(1))?);
        Ok(match (a, b) {
            (
                Sem::ClassField {
                    of: ClassOf::Object(o),
                    offset: d1,
                },
                Sem::ClassField {
                    of: ClassOf::Type(k),
                    offset: d2,
                },
            )
            | (
                Sem::ClassField {
                    of: ClassOf::Type(k),
                    offset: d2,
                },
                Sem::ClassField {
                    of: ClassOf::Object(o),
                    offset: d1,
                },
            ) if d1 == d2 => Some((o, k)),
            _ => None,
        })
    }

    /// The classes the code tests the variable of `v` for.
    fn tested(&self, v: VarnodeId) -> Vec<u32> {
        self.key(self.root(v))
            .and_then(|h| self.tests.get(&h).cloned())
            .unwrap_or_default()
    }

    /// Whether class `want` is `have` or derives from it.
    fn derives(&self, want: u32, have: u32) -> bool {
        let mut current = want;
        for _ in 0..64 {
            if current == have {
                return true;
            }
            let Some(d) = self.rt.metadata.type_def(current) else {
                return false;
            };
            if d.parent == NONE {
                return false;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => current = def,
                _ => return false,
            }
        }
        false
    }

    /// After pushing `v`, casts it down to `want` when `want` is a class
    /// deriving from the type `v` has: the code reached here only with
    /// such an object (it read a field or called a method of `want`
    /// through it), so the cast never fails.
    fn downcast(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        if let Some(want @ Ty::Primitive(kind::STRING)) = want {
            if self.ty(v)? == Some(Ty::Primitive(kind::OBJECT)) {
                let token = self.e.type_def_or_ref(want);
                self.asm.castclass(token);
            }
            return Ok(());
        }
        let Some(
            want @ (Ty::Def {
                def: w,
                value_type: false,
            }
            | Ty::GenericInst {
                def: w,
                value_type: false,
                ..
            }),
        ) = want
        else {
            return Ok(());
        };
        let Some(have) = self.ty(v)? else {
            return Ok(());
        };
        if have == *want {
            return Ok(());
        }
        let below = match &have {
            Ty::Primitive(kind::OBJECT) => true,
            Ty::Def {
                def,
                value_type: false,
            } => *def != *w && self.derives(*w, *def),
            _ => false,
        };
        if below {
            let token = self.e.type_def_or_ref(want);
            self.asm.castclass(token);
        }
        Ok(())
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
        if !n.is_constant() && matches!(self.sem(v)?, Sem::Packed | Sem::Wide(_)) {
            let size = i64::from(n.get_size());
            return Ok(match self.part(v, 0, size)? {
                Some(p) => self.part_ty(&p)?,
                None => None,
            });
        }
        if self.space(v) == "stack"
            && let Some(t) = self.stack_types.get(&n.get_offset())
        {
            return Ok(Some(t.clone()));
        }
        let size = n.get_size();
        if n.is_constant() {
            return Ok(None);
        }
        if self.is_reg_input(v) {
            return Ok(match self.input_arg(v)? {
                Some(i) => {
                    let p = &self.sig.params[i as usize].ty;
                    Some(if p.by_ref {
                        Ty::Ptr(Box::new(p.ty.clone()))
                    } else {
                        p.ty.clone()
                    })
                }
                None => None,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        let float = |s: i32| Some(Ty::Primitive(if s == 4 { kind::R4 } else { kind::R8 }));
        // A constant put in a floating-point register is a float.
        if op.code() == OpCode::Copy
            && self.f.vn(op.get_in(0)).is_constant()
            && matches!(size, 4 | 8)
            && self
                .register(v)
                .is_some_and(|r| matches!(r.as_bytes().first(), Some(b's' | b'd')))
        {
            return Ok(float(size));
        }
        // `b & 1` of a bool (as code keeps a bool's low bit): the bool.
        if op.code() == OpCode::IntAnd && self.masked_bool(op)?.is_some() {
            return Ok(Some(Ty::Primitive(kind::BOOLEAN)));
        }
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
                Some(Place::Length(_)) => Some(Ty::Primitive(kind::I4)),
                Some(p) => self.place_ty(&p),
                None => None,
            },
            OpCode::Call => {
                let target = self.target(op);
                match self.callee(op)? {
                    Some(c) => Some(c.ret.clone()),
                    None => match self.rt.helper(target) {
                        Some(Helper::Box) => Some(Ty::Primitive(kind::OBJECT)),
                        Some(Helper::IsInst) => match self.sem(op.get_in(2))? {
                            Sem::Usage(Usage::Class(t)) => Some(self.rt.registration.ty(t)),
                            _ => None,
                        },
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
                Sem::VSlot {
                    object,
                    slot,
                    interface,
                    ..
                } => self
                    .virtual_method(object, slot, interface)?
                    .map(|(m, owner)| self.return_type(m, &owner)),
                _ => match self.f.vn(v).get_def() {
                    Some(d) => match self.delegate_invoke(d).ok().flatten() {
                        Some((_, invoke, dty, _)) => {
                            let class = match &dty {
                                Ty::GenericInst { args, .. } => args.clone(),
                                _ => Vec::new(),
                            };
                            self.rt.metadata.method(invoke).map(|m| {
                                subst(&self.rt.registration.ty(m.return_type), &class, &[])
                            })
                        }
                        None => None,
                    },
                    None => None,
                },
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
        let mut current = match ty {
            Ty::Def { .. } | Ty::GenericInst { .. } | Ty::Primitive(kind::STRING) => ty.clone(),
            _ => return None,
        };
        for _ in 0..32 {
            let def = self.rt.layouts.def_of(&current)?;
            let l = self.rt.layouts.of(&current)?;
            if let Some((i, _, fty)) = l.fields.iter().find(|f| i64::from(f.1) == offset) {
                return Some((def, *i, current.clone(), fty.clone()));
            }
            current = self.rt.layouts.parent(&current)?;
        }
        None
    }

    /// The struct-typed instance field of `ty` whose value covers
    /// `offset` past its start: (owner, field, owner type, field type,
    /// field offset).
    fn containing_field(&self, ty: &Ty, offset: i64) -> Option<(u32, u32, Ty, Ty, i64)> {
        let mut current = match ty {
            Ty::Def { .. } | Ty::GenericInst { .. } => ty.clone(),
            _ => return None,
        };
        for _ in 0..32 {
            let def = self.rt.layouts.def_of(&current)?;
            let l = self.rt.layouts.of(&current)?;
            for (i, start, fty) in &l.fields {
                let start = i64::from(*start);
                if self.is_struct(fty) && start < offset && offset < start + self.size_of(fty) {
                    return Some((def, *i, current.clone(), fty.clone(), start));
                }
            }
            current = self.rt.layouts.parent(&current)?;
        }
        None
    }

    /// The instance fields of value type `st`: (definition, field number,
    /// offset in a value, type).
    pub(super) fn struct_fields(&self, st: &Ty) -> Option<(u32, Vec<StructField>)> {
        if !self.is_struct(st) {
            return None;
        }
        let def = self.rt.layouts.def_of(st)?;
        let l = self.rt.layouts.of(st)?;
        // Offsets of a value type's fields count the object header the
        // boxed value has.
        let fields = l
            .fields
            .iter()
            .map(|(i, offset, ty)| (*i, i64::from(*offset) - 0x10, ty.clone()))
            .collect();
        Some((def, fields))
    }

    /// The scalar field `offset` bytes into a struct of type `st` kept at
    /// `outer`, through nested structs.
    fn inside(&self, outer: Place, st: &Ty, offset: i64) -> Option<Place> {
        let (def, fields) = self.struct_fields(st)?;
        for (i, start, fty) in fields {
            let here = Place::Inner {
                outer: Box::new(outer.clone()),
                owner: def,
                field: i,
                owner_ty: st.clone(),
                ty: fty.clone(),
            };
            if self.is_struct(&fty) {
                if start <= offset && offset < start + self.size_of(&fty) {
                    return self.inside(here, &fty, offset - start);
                }
            } else if start == offset {
                return Some(here);
            }
        }
        None
    }

    /// Where a value-type receiver lives, when it is a `ref` parameter or
    /// an address within an object, a static or an array (a stack slot is
    /// loaded as before).
    fn receiver_place(&mut self, v: VarnodeId) -> R<Option<Place>> {
        if let Some(a) = self.byref_arg(v)? {
            let ty = self.sig.params[usize::from(a)].ty.ty.clone();
            return Ok(Some(Place::Pointee { arg: a, ty }));
        }
        Ok(match self.sem(v)? {
            Sem::Addr(a) => match self.place_at_any(a)? {
                Some(Place::Stack(_)) => None,
                p => p,
            },
            _ => None,
        })
    }

    /// `p`, or the field at its start (through nested structs), whose type
    /// is `want`.
    fn place_of_type(&self, p: Place, want: &Ty) -> Option<Place> {
        let mut p = p;
        for _ in 0..8 {
            let ty = self.place_ty(&p)?;
            if ty == *want {
                return Some(p);
            }
            let (def, fields) = self.struct_fields(&ty)?;
            let (first, _, fty) = fields.into_iter().find(|f| f.1 == 0)?;
            p = Place::Inner {
                outer: Box::new(p),
                owner: def,
                field: first,
                owner_ty: ty.clone(),
                ty: fty,
            };
        }
        None
    }

    fn place_ty(&self, p: &Place) -> Option<Ty> {
        match p {
            Place::Field { ty, .. }
            | Place::Static { ty, .. }
            | Place::Pointee { ty, .. }
            | Place::Inner { ty, .. }
            | Place::Slot { ty, .. }
            | Place::Value { ty, .. }
            | Place::Local { ty, .. }
            | Place::Result { ty }
            | Place::Element { element: ty, .. } => Some(ty.clone()),
            _ => None,
        }
    }

    /// Pushes the address of the struct kept at `p` to read from it: of a
    /// copy its getter returns when this assembly cannot name the field.
    fn read_address(&mut self, p: &Place) -> R<()> {
        let (owner, field, owner_ty, ty) = match p {
            Place::Field {
                owner,
                field,
                owner_ty,
                ty,
                ..
            }
            | Place::Inner {
                owner,
                field,
                owner_ty,
                ty,
                ..
            } => (*owner, *field, owner_ty.clone(), ty.clone()),
            _ => return self.place_address(p),
        };
        if self.field_visible(owner, field)
            || self.trivial_getter(owner, field, &owner_ty).is_none()
        {
            return self.place_address(p);
        }
        match p {
            Place::Field { object, .. } => self.load(*object, Some(&owner_ty))?,
            Place::Inner { outer, .. } => self.read_address(outer)?,
            _ => unreachable!(),
        }
        self.getter_call(owner, field, &owner_ty);
        let copy = self.temp(&ty);
        self.asm.stloc(copy);
        self.asm.ldloca(copy);
        Ok(())
    }

    /// Pushes the address of a struct kept at `p`.
    fn place_address(&mut self, p: &Place) -> R<()> {
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                self.load(object, Some(&owner_ty))?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldflda(token);
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldsflda(token);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load(array, None)?;
                self.element_index(index, constant)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.ldelema(token);
            }
            // A struct passed by value lives in the argument itself.
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                self.asm.ldarga(arg)
            }
            Place::Pointee { arg, .. } => self.asm.ldarg(arg),
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.place_address(&outer)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldflda(token);
            }
            Place::Slot { start, ty } => {
                let l = self.struct_slot_local(start, &ty);
                self.asm.ldloca(l);
            }
            Place::Local { local, .. } => self.asm.ldloca(local),
            Place::Result { ty } => {
                let l = self.result_local(&ty);
                self.asm.ldloca(l);
            }
            Place::Value { v, .. } => match self.snaps.get(&v) {
                Some(&l) => self.asm.ldloca(l),
                None => match self.slot_of(v)? {
                    Holder::Arg(a) => self.asm.ldarga(a),
                    Holder::Local(l) => self.asm.ldloca(l),
                },
            },
            _ => fail!("the address of a struct not understood"),
        }
        Ok(())
    }

    /// The struct-typed field of a property (its backing field) that `p`
    /// lies within, below `p` itself.
    fn backing_outer(&self, p: &Place) -> Option<Place> {
        let Place::Inner { outer, .. } = p else {
            return None;
        };
        let mut current: &Place = outer;
        loop {
            let (owner, field) = match current {
                Place::Field { owner, field, .. } | Place::Static { owner, field, .. } => {
                    (*owner, *field)
                }
                Place::Inner { owner, field, .. } => (*owner, *field),
                _ => return None,
            };
            if self.is_backing_field(owner, field) {
                return Some(current.clone());
            }
            match current {
                Place::Inner { outer, .. } => current = outer,
                _ => return None,
            }
        }
    }

    fn is_backing_field(&self, owner: u32, field: u32) -> bool {
        self.rt
            .metadata
            .type_def(owner)
            .and_then(|d| self.rt.metadata.field(d.field_start + field))
            .is_some_and(|f| f.name.starts_with('<') && f.name.ends_with(">k__BackingField"))
    }

    /// Lets code write the fields `p` goes through: a read-only one
    /// written outside its type's constructors loses `initonly` (C# would
    /// not take the write; IL does, and makes no copy).
    fn writable(&mut self, p: &Place) -> R<()> {
        let mut current = p;
        loop {
            let (owner, field, is_static) = match current {
                Place::Field { owner, field, .. } => (*owner, *field, false),
                Place::Static { owner, field, .. } => (*owner, *field, true),
                Place::Inner {
                    owner,
                    field,
                    outer,
                    ..
                } => {
                    self.writable_field(*owner, *field, false)?;
                    current = outer;
                    continue;
                }
                _ => return Ok(()),
            };
            return self.writable_field(owner, field, is_static);
        }
    }

    fn writable_field(&mut self, owner: u32, field: u32, is_static: bool) -> R<()> {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let attrs = self
            .rt
            .metadata
            .field(index)
            .map_or(0, |f| self.rt.registration.type_use(f.type_index).attrs);
        if attrs & 0x20 == 0 {
            return Ok(());
        }
        let own_constructor = self.owner == owner
            && if is_static {
                self.sig.class_constructor
            } else {
                self.sig.constructor
            };
        if own_constructor {
            return Ok(());
        }
        let (image, rid) = self.e.layout.fields[index as usize];
        if image != self.e.image {
            fail!("a write to a read-only field of another assembly");
        }
        if rid <= self.e.builder.row_count(TableId::Field) {
            let token = Token::new(TableId::Field, rid);
            let flags = self.e.builder.get(token, 0);
            self.e.builder.set(token, 0, flags & !0x20);
        } else {
            self.e.writable_fields.insert(rid);
        }
        Ok(())
    }

    /// Pushes the value kept at `p`.
    fn load_place(&mut self, p: &Place) -> R<()> {
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                self.load(object, Some(&owner_ty))?;
                if !self.getter_call(owner, field, &owner_ty) {
                    let token = self.field_token(owner, field, &owner_ty)?;
                    self.asm.ldfld(token);
                }
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldsfld(token);
            }
            Place::Length(array) => {
                self.load(array, None)?;
                self.asm.ldlen();
                self.asm.unary(0x69); // conv.i4
            }
            Place::Stack(slot) => {
                let local = self.stack_local(slot, None)?;
                self.asm.ldloc(local);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load(array, None)?;
                self.element_index(index, constant)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.ldelem(token);
            }
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                self.asm.ldarg(arg)
            }
            Place::Pointee { arg, ty } => {
                self.asm.ldarg(arg);
                let token = self.e.type_def_or_ref(&ty);
                self.asm.ldobj(token);
            }
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.read_address(&outer)?;
                if !self.getter_call(owner, field, &owner_ty) {
                    let token = self.field_token(owner, field, &owner_ty)?;
                    self.asm.ldfld(token);
                }
            }
            p @ (Place::Slot { .. }
            | Place::Local { .. }
            | Place::Result { .. }
            | Place::Value { .. }) => {
                let ty = self.place_ty(&p).ok_or("a struct")?;
                self.load_struct(&p, &ty)?;
            }
        }
        Ok(())
    }

    /// Stores what `value` pushes at `p`.
    fn store_place(&mut self, p: &Place, value: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let mut value = Some(value);
        self.store_place_dyn(p, &mut |t| match value.take() {
            Some(f) => f(t),
            None => Err("a value pushed twice".into()),
        })
    }

    fn store_place_dyn(&mut self, p: &Place, value: &mut dyn FnMut(&mut Self) -> R<()>) -> R<()> {
        // Through a property's backing field, which C# names only as the
        // property: a copy changed and written back.
        if let Some(backing) = self.backing_outer(p) {
            let ty = self.place_ty(&backing).ok_or("a backing field")?;
            let tmp = self.temp(&ty);
            self.load_struct(&backing, &ty)?;
            self.asm.stloc(tmp);
            let inner = replace_outer(
                p,
                &backing,
                &Place::Local {
                    local: tmp,
                    ty: ty.clone(),
                },
            );
            self.store_place_dyn(&inner, value)?;
            return self.store_place_dyn(&backing, &mut |t| {
                t.asm.ldloc(tmp);
                Ok(())
            });
        }
        self.writable(p)?;
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                self.load(object, Some(&owner_ty))?;
                value(self)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.stfld(token);
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                value(self)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.stsfld(token);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load(array, None)?;
                self.element_index(index, constant)?;
                value(self)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.stelem(token);
            }
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                value(self)?;
                self.asm.starg(arg);
            }
            Place::Pointee { arg, ty } => {
                self.asm.ldarg(arg);
                value(self)?;
                let token = self.e.type_def_or_ref(&ty);
                self.asm.stobj(token);
            }
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.place_address(&outer)?;
                value(self)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.stfld(token);
            }
            Place::Slot { start, ty } => {
                let l = self.struct_slot_local(start, &ty);
                value(self)?;
                self.asm.stloc(l);
            }
            Place::Local { local, .. } => {
                value(self)?;
                self.asm.stloc(local);
            }
            Place::Result { ty } => {
                let l = self.result_local(&ty);
                value(self)?;
                self.asm.stloc(l);
            }
            Place::Value { .. } | Place::Length(_) | Place::Stack(_) => {
                fail!("a store to a place not understood")
            }
        }
        Ok(())
    }

    /// The struct-typed static field of class `t` (Il2CppType index) whose
    /// value covers `offset` past its start: (owner, field, owner type,
    /// field type, field offset).
    fn containing_static(&self, t: u32, offset: i64) -> Option<(u32, u32, Ty, Ty, i64)> {
        let ty = self.rt.registration.ty(t);
        let Ty::Def { def, .. } = ty else {
            return None;
        };
        let d = self.rt.metadata.type_def(def)?;
        if d.generic_container != NONE {
            return None;
        }
        for i in 0..u32::from(d.field_count) {
            let field = self.rt.metadata.field(d.field_start + i)?;
            let use_ = self.rt.registration.type_use(field.type_index);
            if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 || !self.is_struct(&use_.ty) {
                continue;
            }
            let start = i64::from(self.rt.registration.field_offset(def, i)?);
            if start < offset && offset < start + self.size_of(&use_.ty) {
                return Some((def, i, ty.clone(), use_.ty, start));
            }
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
        // The registration has no offsets for a generic type's statics.
        if d.generic_container != NONE {
            return None;
        }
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
        match self.addr_of(ptr)? {
            Some(a) => self.place_at(a),
            None => Ok(None),
        }
    }

    /// The address a pointer value is.
    fn addr_of(&mut self, ptr: VarnodeId) -> R<Option<Addr>> {
        let addr = match self.sem(ptr)? {
            Sem::Addr(a) => a,
            Sem::Statics(t) => Addr {
                base: Base::Statics(t),
                offset: 0,
                index: None,
            },
            Sem::Value => match self.base_of(ptr)? {
                Some(base @ (Base::Object(_) | Base::ArgPointee(_))) => Addr {
                    base,
                    offset: 0,
                    index: None,
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(addr))
    }

    /// What address `addr` is; a struct-typed field or element is not
    /// followed yet.
    fn place_at(&mut self, addr: Addr) -> R<Option<Place>> {
        let place = self.place_at_any(addr)?;
        // A struct's first field shares the struct's address.
        let place = match place {
            Some(
                p @ (Place::Field { .. }
                | Place::Static { .. }
                | Place::Element { .. }
                | Place::Slot { .. }
                | Place::Result { .. }
                | Place::Local { .. }
                | Place::Pointee { .. }
                | Place::Value { .. }),
            ) if self.place_ty(&p).is_some_and(|t| self.is_struct(&t)) => {
                let t = self.place_ty(&p).unwrap();
                self.inside(p, &t, 0)
            }
            other => other,
        };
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
                let at = slot.wrapping_add(addr.offset as u64);
                match self.struct_slot_at(at) {
                    Some((start, ty)) if start == at => Some(Place::Slot { start, ty }),
                    Some((start, ty)) => self.inside(
                        Place::Slot {
                            start,
                            ty: ty.clone(),
                        },
                        &ty,
                        at.wrapping_sub(start) as i64,
                    ),
                    None => Some(Place::Stack(at)),
                }
            }
            Base::Result if addr.index.is_none() => {
                let ty = self.sig.ret.ty.clone();
                let at = Place::Result { ty: ty.clone() };
                if addr.offset == 0 {
                    Some(at)
                } else {
                    self.inside(at, &ty, addr.offset)
                }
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
                            let element = (**element).clone();
                            let at = Place::Element {
                                array: *o,
                                index,
                                constant: (addr.offset - 0x20) / size,
                                element: element.clone(),
                            };
                            let rest = (addr.offset - 0x20) % size;
                            if rest == 0 {
                                Some(at)
                            } else if self.is_struct(&element) {
                                self.inside(at, &element, rest)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ if addr.index.is_none()
                        && let Some((owner, field, owner_ty, fty, start)) =
                            self.containing_field(&ty, addr.offset) =>
                    {
                        let at = Place::Field {
                            owner,
                            field,
                            owner_ty,
                            ty: fty.clone(),
                            object: *o,
                        };
                        self.inside(at, &fty, addr.offset - start)
                    }
                    _ if addr.index.is_none() => {
                        let mut found = self.instance_field(&ty, addr.offset);
                        // A field of a class the code tested the object
                        // for: the same field whichever it is.
                        if found.is_none() && is_ref(&ty) {
                            let mut seen = None;
                            for k in self.tested(*o) {
                                let f =
                                    self.instance_field(&self.rt.registration.ty(k), addr.offset);
                                match (&seen, f) {
                                    (_, None) => {
                                        seen = None;
                                        break;
                                    }
                                    (None, Some(f)) => seen = Some(f),
                                    (Some(s), Some(f)) if (s.0, s.1) == (f.0, f.1) => {}
                                    (Some(_), Some(_)) => {
                                        seen = None;
                                        break;
                                    }
                                }
                            }
                            found = seen;
                        }
                        found.map(|(owner, field, owner_ty, ty)| Place::Field {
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
            Base::ArgPointee(a) if addr.index.is_none() => {
                let ty = self.sig.params[usize::from(*a)].ty.ty.clone();
                let at = Place::Pointee {
                    arg: *a,
                    ty: ty.clone(),
                };
                if self.is_struct(&ty) && addr.offset == 0 {
                    Some(at)
                } else if self.is_struct(&ty) {
                    // A struct method's `this`, or a struct passed by
                    // reference: its fields.
                    self.inside(at, &ty, addr.offset)
                } else {
                    (addr.offset == 0).then_some(at)
                }
            }
            Base::Statics(t) if addr.index.is_none() => {
                match self.static_field(*t, addr.offset) {
                    Some((owner, field, owner_ty, ty)) => Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ty,
                    }),
                    // Inside a static struct.
                    None => self.containing_static(*t, addr.offset).and_then(
                        |(owner, field, owner_ty, ty, start)| {
                            let at = Place::Static {
                                owner,
                                field,
                                owner_ty,
                                ty: ty.clone(),
                            };
                            self.inside(at, &ty, addr.offset - start)
                        },
                    ),
                }
            }
            _ => None,
        })
    }

    fn element_size(&self, element: &Ty) -> i64 {
        self.size_of(element)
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

    /// Reads instance field `field` of `owner` through the getter that
    /// returns it, when this assembly cannot name the field (the object or
    /// the struct's address pushed): whether it did.
    fn getter_call(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> bool {
        if self.field_visible(owner, field) {
            return false;
        }
        let Some(getter) = self.trivial_getter(owner, field, owner_ty) else {
            return false;
        };
        let spec = match owner_ty {
            Ty::GenericInst { args, .. } => Some(crate::registration::MethodSpec {
                method: getter,
                class_args: args.clone(),
                method_args: Vec::new(),
            }),
            _ => None,
        };
        let token = self.method_token(getter, spec.as_ref());
        self.asm.call(token, false, 1, true);
        true
    }

    /// A getter of `owner` whose whole code returns instance field
    /// `field`, to read a field this assembly cannot name through: the
    /// code had the getter inlined. Only one no virtual call can replace.
    fn trivial_getter(&self, owner: u32, field: u32, owner_ty: &Ty) -> Option<u32> {
        let d = self.rt.metadata.type_def(owner)?;
        // A generic class's instance as itself when given as its definition.
        let instance = match owner_ty {
            Ty::GenericInst { def, .. } if *def == owner => owner_ty.clone(),
            _ => Ty::Def {
                def: owner,
                value_type: d.is_value_type(),
            },
        };
        let class = match &instance {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        let (_, mut offset, field_ty) = self
            .rt
            .layouts
            .of(&instance)?
            .fields
            .iter()
            .find(|f| f.0 == field)
            .map(|(i, o, t)| (*i, i64::from(*o), t.clone()))?;
        // A struct's method gets the address of the value, which has no
        // object header.
        if d.is_value_type() {
            offset -= 0x10;
        }
        let declared =
            self.rt
                .registration
                .ty(self.rt.metadata.field(d.field_start + field)?.type_index);
        // The loads that return the field: its value's registers.
        let size = self.size_of(&field_ty);
        let mut expected: Vec<(bool, u32, i64, i32)> = match self.passes(&field_ty) {
            abi::Pass::Int => vec![(false, 0, offset, size as i32)],
            abi::Pass::Float => vec![(true, 0, offset, size as i32)],
            abi::Pass::Floats(n) => {
                let member = size / i64::from(n);
                (0..n)
                    .map(|k| (true, k, offset + i64::from(k) * member, member as i32))
                    .collect()
            }
            abi::Pass::Ints(n) => (0..n)
                .map(|k| {
                    let at = i64::from(k) * 8;
                    (false, k, offset + at, (size - at).min(8) as i32)
                })
                .collect(),
            abi::Pass::Indirect | abi::Pass::None => return None,
        };
        expected.sort_unstable();
        let mut found = None;
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            let m = self.rt.metadata.method(mi)?;
            if m.flags & 0x10 != 0
                || m.parameter_count != 0
                || (m.flags & 0x40 != 0 && m.flags & 0x20 == 0)
                || m.flags & 7 != 6
                || self.rt.registration.ty(m.return_type) != declared
            {
                continue;
            }
            // The getter's code for this instance (a generic class's has
            // code per instance, references sharing one).
            let address = if class.is_empty() {
                self.rt.method_addresses.get(&mi)
            } else {
                // Reference type arguments share the code of `object`'s.
                let canonical: Vec<Ty> = class
                    .iter()
                    .map(|t| {
                        if is_ref(t) {
                            Ty::Primitive(kind::OBJECT)
                        } else {
                            t.clone()
                        }
                    })
                    .collect();
                self.rt
                    .instance_code
                    .get(&(mi, class.clone()))
                    .or_else(|| self.rt.instance_code.get(&(mi, canonical)))
                    .or_else(|| {
                        class
                            .iter()
                            .all(is_ref)
                            .then(|| self.rt.class_method_code.get(&mi))
                            .flatten()
                    })
            };
            let Some(&address) = address else {
                continue;
            };
            if self.rt.getter_loads(address).as_ref() == Some(&expected) {
                if found.is_some() {
                    return None;
                }
                found = Some(mi);
            }
        }
        found
    }

    /// Whether this assembly can name instance field `field` of `owner`.
    fn field_visible(&self, owner: u32, field: u32) -> bool {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let access = self.rt.metadata.field(index).map_or(6, |f| {
            u32::from(self.rt.registration.type_use(f.type_index).attrs) & 7
        });
        self.accessible(owner, access) || self.e.layout.fields[index as usize].0 == self.e.image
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
                if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                    let d = self.rt.metadata.type_def(owner);
                    let field = self.rt.metadata.field(index).map_or("?", |f| f.name);
                    fail!(
                        "inlined code uses a private field of another assembly: {}.{field}",
                        d.map_or("?", |d| d.name)
                    );
                }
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
            // A field-like event's field: C# names it as the event, so the
            // event's accessors widen too.
            if let Some(name) = self.rt.metadata.field(index).map(|f| f.name)
                && let Some(d) = self.rt.metadata.type_def(owner)
            {
                for e in d.event_start..d.event_start + u32::from(d.event_count) {
                    if let Some(event) = self.rt.metadata.event(e)
                        && event.name == name
                    {
                        for accessor in [event.add, event.remove] {
                            if accessor < u32::from(d.method_count) {
                                self.widen_method(d.method_start + accessor)?;
                            }
                        }
                    }
                }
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
        // The hidden MethodInfo argument names the method when given.
        let last = op.get_in(op.num_input() - 1);
        let hint = if op.num_input() > 1 {
            self.sem(last)?
        } else {
            Sem::Value
        };
        if candidates.is_empty() && specs.is_empty() && !self.shared_generic_call(op, &hint)? {
            return Ok(None);
        }
        // A MethodInfo the code there may take: one of the methods compiled
        // there, or an instance of one. The register may also still hold
        // the MethodInfo of an earlier call when the callee never reads it.
        let unnamed = candidates.is_empty() && specs.is_empty();
        let hint = match hint {
            Sem::Usage(Usage::Method(m)) if unnamed || candidates.contains(&m) => hint,
            Sem::Usage(Usage::MethodSpec(s)) => {
                let method = self.rt.registration.method_spec(s).map(|x| x.method);
                let fits = unnamed
                    || specs.contains(&s)
                    || method.is_some_and(|m| {
                        candidates.contains(&m)
                            || specs.iter().any(|&x| {
                                self.rt.registration.method_spec(x).map(|y| y.method) == Some(m)
                            })
                    });
                if fits { hint } else { Sem::Value }
            }
            _ => Sem::Value,
        };
        let named = matches!(hint, Sem::Usage(Usage::MethodSpec(_)));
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
        // Code a generic class's reference-type instances share calls the
        // code of `object`'s instance where the class's own type arguments
        // go: only the runtime generic context says which instance.
        if !named
            && self
                .rt
                .metadata
                .type_def(self.owner)
                .is_some_and(|d| d.generic_container != NONE)
            && spec.as_ref().is_some_and(|s| {
                s.class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| *t == Ty::Primitive(kind::OBJECT))
            })
        {
            fail!("a call shared generic code makes for its type arguments");
        }
        let m = self.rt.metadata.method(method).ok_or("callee method")?;
        // Fully shared code takes values of its type parameters by
        // address: a call that passes or gets one as a value type differs.
        if self.rt.fully_shared.contains(&target)
            && let Some(s) = spec.as_ref()
        {
            let types = (0..u32::from(m.parameter_count))
                .filter_map(|p| self.rt.metadata.parameter(m.parameter_start + p))
                .map(|p| self.rt.registration.ty(p.type_index))
                .chain([self.rt.registration.ty(m.return_type)]);
            for t in types {
                if value_parameter(&t, &s.class_args, &s.method_args) {
                    fail!("a call of fully shared generic code at {target:#x}");
                }
            }
        }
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

    /// Whether a call of code no table names is a generic method's code
    /// shared by its reference-type instances: the caller passes the
    /// instance's MethodInfo, and the code reads its type arguments from
    /// it. Only instances whose type arguments are all references share
    /// code this way (value types get code of their own or fully shared
    /// code that takes them by address). Ghidra guessed the call's inputs
    /// first, so it is given the method's prototype and the call must then
    /// have its shape.
    fn shared_generic_call(&mut self, op: &PcodeOp, hint: &Sem) -> R<bool> {
        let Sem::Usage(Usage::MethodSpec(s)) = *hint else {
            return Ok(false);
        };
        let Some(spec) = self.rt.registration.method_spec(s) else {
            return Ok(false);
        };
        if spec.class_args.is_empty() && spec.method_args.is_empty()
            || !spec.class_args.iter().chain(&spec.method_args).all(is_ref)
        {
            return Ok(false);
        }
        let Some(m) = self.rt.metadata.method(spec.method) else {
            return Ok(false);
        };
        let ret = subst(
            &self.rt.registration.ty(m.return_type),
            &spec.class_args,
            &spec.method_args,
        );
        // Structs of unknown layout: where they travel is not known.
        let unknown = |t: &Ty| self.is_struct(t) && self.passes(t) == abi::Pass::None;
        if unknown(&ret) {
            return Ok(false);
        }
        let known = (0..u32::from(m.parameter_count)).all(|p| {
            self.rt
                .metadata
                .parameter(m.parameter_start + p)
                .is_some_and(|param| {
                    let t = subst(
                        &self.rt.registration.ty(param.type_index),
                        &spec.class_args,
                        &spec.method_args,
                    );
                    !unknown(&t)
                })
        });
        if !known {
            return Ok(false);
        }
        let target = self.target(op);
        if !self.shared.contains(&target) {
            fail!("NEEDPROTO:{target}:{}", spec.method);
        }
        let instance = m.flags & 0x10 == 0;
        let hidden = self.passes(&ret) == abi::Pass::Indirect;
        Ok(op.num_input() as usize
            == usize::from(m.parameter_count) + usize::from(instance) + usize::from(hidden) + 2)
    }

    /// The method in `slot` of the vtable of `object`'s static type.
    fn virtual_method(
        &mut self,
        object: VarnodeId,
        slot: i64,
        interface: Option<u32>,
    ) -> R<Option<(u32, Ty)>> {
        // An interface's slot: its method declared there.
        if let Some(t) = interface {
            let ty = self.rt.registration.ty(t);
            let Some(def) = self.rt.layouts.def_of(&ty) else {
                return Ok(None);
            };
            let d = self.rt.metadata.type_def(def).ok_or("type")?;
            if d.flags & 0x20 == 0 {
                return Ok(None);
            }
            let found: Vec<u32> = (d.method_start..d.method_start + u32::from(d.method_count))
                .filter(|&mi| {
                    self.rt
                        .metadata
                        .method(mi)
                        .is_some_and(|m| i64::from(m.slot) == slot && m.flags & 0x40 != 0)
                })
                .collect();
            return Ok(match found.as_slice() {
                [m] => Some((*m, ty)),
                _ => None,
            });
        }
        let Some(mut ty) = self.ty(object)? else {
            return Ok(None);
        };
        // A slot past the static type's vtable: the class the code
        // tested the object for has it. The least derived of them names
        // the slot's method; tested classes off one line of descent do
        // not say which.
        let static_count = match &ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => self
                .rt
                .metadata
                .type_def(*def)
                .map_or(0, |d| d.vtable_count),
            Ty::Primitive(k) => self
                .e
                .layout
                .primitives
                .get(k)
                .and_then(|&d| self.rt.metadata.type_def(d))
                .map_or(0, |d| d.vtable_count),
            _ => 0,
        };
        if slot >= i64::from(static_count) {
            let defs: Vec<(u32, u32)> = self
                .tested(object)
                .into_iter()
                .filter_map(|k| match self.rt.registration.ty(k) {
                    Ty::Def { def, .. } => Some((k, def)),
                    _ => None,
                })
                .filter(|&(_, d)| {
                    self.rt
                        .metadata
                        .type_def(d)
                        .is_some_and(|t| slot < i64::from(t.vtable_count))
                })
                .collect();
            let base = defs
                .iter()
                .find(|&&(_, d)| defs.iter().all(|&(_, other)| self.derives(other, d)));
            if let Some(&(k, _)) = base {
                ty = self.rt.registration.ty(k);
            }
        }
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
    fn widen_method_row(&mut self, rid: u32) {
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
    }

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
        self.widen_method_row(rid);
        // A virtual method's overrides must have its access (and it
        // theirs): widen the slot's methods up and down the hierarchy in
        // this assembly too.
        if let Some(m) = self.rt.metadata.method(method)
            && m.flags & 0x40 != 0
        {
            let (name, slot) = (m.name, m.slot);
            let image_types = self.e.layout.types.clone();
            for (t, &(image, _)) in image_types.iter().enumerate() {
                let t = t as u32;
                if image != self.e.image || t == owner {
                    continue;
                }
                if !self.derives(t, owner) && !self.derives(owner, t) {
                    continue;
                }
                let Some(d) = self.rt.metadata.type_def(t) else {
                    continue;
                };
                for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                    if self
                        .rt
                        .metadata
                        .method(mi)
                        .is_some_and(|x| x.flags & 0x40 != 0 && x.slot == slot && x.name == name)
                    {
                        let (img, r) = self.e.layout.methods[mi as usize];
                        if img == self.e.image {
                            self.widen_method_row(r);
                        }
                    }
                }
            }
        }
        // An event's accessors share its visibility, which C# reads from
        // the adder: widen them together.
        if let Some(d) = self.rt.metadata.type_def(owner) {
            let relative = method - d.method_start;
            for e in d.event_start..d.event_start + u32::from(d.event_count) {
                let Some(event) = self.rt.metadata.event(e) else {
                    continue;
                };
                if event.add != relative && event.remove != relative {
                    continue;
                }
                for sibling in [event.add, event.remove] {
                    if sibling < u32::from(d.method_count) && sibling != relative {
                        let (image, rid) =
                            self.e.layout.methods[(d.method_start + sibling) as usize];
                        if image == self.e.image {
                            self.widen_method_row(rid);
                        }
                    }
                }
            }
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

    /// The local or argument holding `v`, for code that reads or takes the
    /// address of the variable itself.
    fn slot_of(&mut self, v: VarnodeId) -> R<Holder> {
        if !self.keep_copy(v)? && self.taken.contains(&v) {
            fail!("a value taken from the stack read again");
        }
        if let Some(i) = self.pending.iter().position(|p| p.v == v) {
            self.spill_some(&[i]);
        }
        self.holder_of(v)
    }

    /// The local or argument holding the value of high variable `h`.
    fn holder_of(&mut self, v: VarnodeId) -> R<Holder> {
        let h = self.key(v).ok_or("a value without a high variable")?;
        if let Some(&a) = self.arg_of_high.get(&h) {
            return Ok(Holder::Arg(a));
        }
        if let Some(&l) = self.local_of.get(&h) {
            return Ok(Holder::Local(l));
        }
        // A variable kept in a struct on the stack (a value the decompiler
        // merged with the struct's bytes there): the struct's local, which
        // the code also reads through the address.
        let slot = self.members.get(&h).and_then(|ms| {
            ms.iter().find_map(|&m| {
                let n = self.f.vn(m);
                (self.space(m) == "stack")
                    .then(|| self.struct_slot_at(n.get_offset()))
                    .flatten()
                    .filter(|(start, ty)| {
                        *start == n.get_offset() && self.size_of(ty) == i64::from(n.get_size())
                    })
            })
        });
        if let Some((start, ty)) = slot {
            let l = self.struct_slot_local(start, &ty);
            self.local_of.insert(h, l);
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
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(h, l);
        self.local_types.insert(l, ty);
        Ok(Holder::Local(l))
    }

    /// Pushes the value of `v`, as type `want` when known.
    fn load(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        if !self.f.vn(v).is_input()
            && let Some(a) = self.byref_arg(v)?
        {
            self.asm.ldarg(a);
            return Ok(());
        }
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
                // Code shared by reference-type instances: zero is null.
                Some(t @ (Ty::Var(_) | Ty::MVar(_))) => {
                    if value != 0 {
                        fail!("a non-null constant of a type parameter");
                    }
                    self.asm.ldnull();
                    let token = self.e.type_def_or_ref(t);
                    self.asm.unbox_any(token);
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
            // A whole struct where one is wanted.
            Sem::Packed | Sem::Wide(_)
                if want.is_some_and(|w| {
                    self.is_struct(w) && self.size_of(w) == i64::from(n.get_size())
                }) =>
            {
                return self.build_struct(v, want.expect("checked"));
            }
            // One field of a struct's bytes.
            Sem::Packed | Sem::Wide(_) => {
                let size = i64::from(n.get_size());
                let part = self
                    .part(v, 0, size)?
                    .ok_or("a struct's bytes used as one value")?;
                return self.emit_part(&part, want);
            }
            // A struct of one field used as that field.
            Sem::Value
                if want.is_none_or(|w| !self.is_struct(w) && !has_generic(w))
                    && self.struct_value(v)?.is_some() =>
            {
                let size = i64::from(n.get_size());
                let part = self.part(v, 0, size)?.ok_or("a struct used as a number")?;
                return self.emit_part(&part, want);
            }
            // A struct's only field read where the struct is wanted (a
            // struct of one field kept as that field): the struct.
            Sem::Value
                if let Some(w) = want
                    && self.is_struct(w)
                    && self.size_of(w) == i64::from(n.get_size())
                    && self
                        .ty(v)?
                        .is_some_and(|t| !self.is_struct(&t) && !is_ref(&t)) =>
            {
                return self.build_struct(v, w);
            }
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
            // The address of a struct, as the type a `ref` wants.
            s @ (Sem::Addr(_) | Sem::Statics(_))
                if let Some(Ty::Ptr(inner)) = want
                    && self.is_struct(inner) =>
            {
                let a = match s {
                    Sem::Addr(a) => a,
                    Sem::Statics(t) => Addr {
                        base: Base::Statics(t),
                        offset: 0,
                        index: None,
                    },
                    _ => unreachable!(),
                };
                let place = self
                    .place_at_any(a)?
                    .and_then(|p| self.place_of_type(p, inner))
                    .ok_or("the address of a struct of another type")?;
                return self.place_address(&place);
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
                        self.load(object, Some(&owner_ty))?;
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
                    Some(
                        p @ (Place::Inner { .. }
                        | Place::Slot { .. }
                        | Place::Local { .. }
                        | Place::Result { .. }
                        | Place::Value { .. }),
                    ) => self.place_address(&p),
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
        if self.is_reg_input(v) {
            match self.input_arg(v)? {
                Some(a) => {
                    self.asm.ldarg(a);
                    return self.downcast(v, want);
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
        if self.take(v) {
            if want.is_some_and(is_ref) && self.ty(v)?.is_some_and(|t| !is_ref(&t)) {
                fail!("a number used as a reference");
            }
            return self.downcast(v, want);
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
        self.downcast(v, want)
    }

    /// The local a stack slot lives in: the high variable Ghidra made of
    /// it, or a new local of the type the use wants.
    fn stack_local(&mut self, slot: u64, want: Option<&Ty>) -> R<u16> {
        // The first written varnode there (several variables may share the
        // slot: the choice must not depend on hashing).
        let found = self
            .members
            .values()
            .flatten()
            .copied()
            .filter(|&m| self.space(m) == "stack" && self.f.vn(m).get_offset() == slot)
            .min_by_key(|&m| m.0);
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
                            | Place::Pointee { ty, .. }
                            | Place::Inner { ty, .. }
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
    /// Stores the value on the stack in `v`'s variable; or, for a value
    /// its op computes for one later op in the same block, leaves it on
    /// the stack. If that op takes it first thing, with nothing emitted
    /// since, the two make one expression, as compiled C# does; otherwise
    /// the store goes in after all ([`Self::spill`]), so evaluation order
    /// never changes.
    fn store(&mut self, v: VarnodeId) -> R<()> {
        let holder = self.holder_of(v)?;
        // One register reused for references of unrelated classes: one C#
        // variable cannot hold both.
        let declared = match holder {
            Holder::Arg(a) => {
                let p = &self.sig.params[usize::from(a)];
                (!p.ty.by_ref).then(|| p.ty.ty.clone())
            }
            Holder::Local(l) => self.local_types.get(&l).cloned(),
        };
        if let (Some(d), Some(t)) = (declared, self.ty(v)?)
            && self.unrelated(&d, &t)
        {
            fail!("one variable for references of unrelated classes");
        }
        if let Some(user) = self.inlinable(v)? {
            self.pushes += 1;
            self.pending.push(Pending {
                v,
                def: self.current.ok_or("no current op")?,
                user,
                seq: self.pushes,
                end: self.asm.position(),
                holder,
                taken: false,
            });
            return Ok(());
        }
        match holder {
            Holder::Arg(a) => self.asm.starg(a),
            Holder::Local(l) => self.asm.stloc(l),
        }
        Ok(())
    }

    /// The op that reads `v`, when `v` may stay on the stack for it: a
    /// register value that the op being emitted computes, read once, later
    /// in the same block, by something other than a merge. Narrow integers
    /// are left out (a store truncates them).
    fn inlinable(&mut self, v: VarnodeId) -> R<Option<OpId>> {
        let n = self.f.vn(v);
        if n.is_input() || !matches!(self.space(v).as_str(), "register" | "unique" | "join") {
            return Ok(None);
        }
        let (Some(def), [user]) = (n.get_def(), n.descend()) else {
            return Ok(None);
        };
        let user = *user;
        if self.current != Some(def)
            || self.f.op(user).get_parent() != self.f.op(def).get_parent()
            || matches!(
                self.f.op(user).code(),
                OpCode::Multiequal | OpCode::Indirect
            )
            || self.snaps.contains_key(&v)
        {
            return Ok(None);
        }
        // Other instances of the variable need not see this one: the
        // decompiler merges only instances whose lives do not overlap, so
        // nothing reads the variable for this value but its one use.
        let Some(h) = self.key(v) else {
            return Ok(None);
        };
        if self.arg_of_high.contains_key(&h) {
            return Ok(None);
        }
        if self.sem(v)? != Sem::Value {
            return Ok(None);
        }
        let narrow = |t: &Ty| {
            matches!(
                t,
                Ty::Primitive(kind::I1 | kind::U1 | kind::I2 | kind::U2 | kind::CHAR)
            )
        };
        Ok(match self.ty(v)? {
            Some(t) if !narrow(&t) && !self.is_struct(&t) => Some(user),
            _ => None,
        })
    }

    /// Puts a store of `p`'s value where its code ended (keeping it on the
    /// stack with `keep`), moving the recorded positions after it.
    fn insert_store(&mut self, p: &Pending, keep: bool) {
        let before = self.asm.position();
        match p.holder {
            Holder::Arg(a) => self.asm.insert_store(p.end, a, true, keep),
            Holder::Local(l) => self.asm.insert_store(p.end, l, false, keep),
        }
        let moved = self.asm.position() - before;
        for q in self.pending.iter_mut().chain(self.inlined.iter_mut()) {
            if q.end > p.end || q.end == p.end && q.seq > p.seq {
                q.end += moved;
            }
        }
    }

    /// Stores every value still waiting on the stack where its code
    /// ended, and forgets the ones taken.
    fn spill(&mut self) {
        let all: Vec<usize> = (0..self.pending.len()).collect();
        self.spill_some(&all);
        self.pending.clear();
    }

    /// Stores the untaken values at `indices` of the waiting ones, which
    /// leave the stack.
    fn spill_some(&mut self, indices: &[usize]) {
        let mut chosen: Vec<Pending> = Vec::new();
        let mut keep = Vec::new();
        for (i, p) in std::mem::take(&mut self.pending).into_iter().enumerate() {
            if indices.contains(&i) && !p.taken {
                chosen.push(p);
            } else {
                keep.push(p);
            }
        }
        self.pending = keep;
        // Latest first: a store only moves what comes after it.
        chosen.sort_by_key(|p| std::cmp::Reverse((p.end, p.seq)));
        for p in &chosen {
            self.insert_store(p, false);
        }
    }

    /// Keeps a copy of `v`, which an op already took from the stack, in its
    /// variable from where it was computed: something reads it again.
    fn keep_copy(&mut self, v: VarnodeId) -> R<bool> {
        let Some(i) = self.inlined.iter().position(|p| p.v == v) else {
            return Ok(false);
        };
        let p = self.inlined.remove(i);
        self.insert_store(&p, true);
        // Its variable holds it from now on.
        self.taken.remove(&v);
        Ok(true)
    }

    /// Takes `v` from the stack for the op being emitted, as its next
    /// operand: the op must not have emitted code yet, and must take its
    /// operands in the order they were pushed. Values waiting between its
    /// operands are not its operands and are stored; ones under its first
    /// operand stay for their own ops. Otherwise `v` is stored, and is read
    /// from its variable. Whether it took it.
    fn take(&mut self, v: VarnodeId) -> bool {
        let Some(i) = self.pending.iter().position(|p| p.v == v) else {
            return false;
        };
        let ready = self.current == Some(self.pending[i].user)
            && self.asm.position() == self.op_start
            && self.pending[i + 1..].iter().all(|p| !p.taken);
        if !ready {
            self.spill_some(&[i]);
            return false;
        }
        if let Some(first) = self.pending.iter().position(|p| p.taken) {
            let between: Vec<usize> = (first + 1..i).collect();
            self.spill_some(&between);
        }
        let i = self
            .pending
            .iter()
            .position(|p| p.v == v)
            .expect("still waiting");
        self.pending[i].taken = true;
        self.taken.insert(v);
        let p = &self.pending[i];
        self.inlined.push(Pending {
            v: p.v,
            def: p.def,
            user: p.user,
            seq: p.seq,
            end: p.end,
            holder: p.holder,
            taken: true,
        });
        true
    }

    /// After op `o` is emitted: what it was to take and did not, what sat
    /// above its operands, and what waits under code it emitted, is
    /// stored.
    fn settle(&mut self, o: OpId, start: usize) {
        // Code that only computes a value left waiting itself (the next
        // operand of the same expression) leaves the older ones in place.
        let pushed = self
            .pending
            .last()
            .is_some_and(|p| p.def == o && !p.taken && p.end == self.asm.position());
        let emitted = self.asm.position() != start && !pushed;
        let top_taken = self.pending.iter().rposition(|p| p.taken);
        let stale: Vec<usize> = self
            .pending
            .iter()
            .enumerate()
            .filter(|&(i, p)| {
                !p.taken
                    && p.def != o
                    && (p.user == o
                        || top_taken.is_some_and(|t| i > t)
                        // A statement leaves nothing waiting under it.
                        || (p.end <= start && emitted))
            })
            .map(|(i, _)| i)
            .collect();
        self.spill_some(&stale);
        self.pending.retain(|p| !p.taken);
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
                        || self.upkeep(op)?.is_some()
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

    fn raises_named(&mut self, ops: &[OpId], name: &str) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(self.rt.helper(self.target(op)), Some(Helper::RaiseNamed(n)) if n == name)
        })
    }

    /// The `IsInst` call whose result `v` is, through copies and casts.
    fn isinst_call(&self, mut v: VarnodeId) -> Option<OpId> {
        for _ in 0..8 {
            let d = self.f.vn(v).get_def()?;
            let op = self.f.op(d);
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::Call if self.rt.helper(self.target(op)) == Some(Helper::IsInst) => {
                    return Some(d);
                }
                _ => return None,
            }
        }
        None
    }

    /// Writes `new D(target, method)` for the construction of a delegate
    /// (an object of a class deriving from `System.MulticastDelegate`,
    /// fresh from `object_new`), which IL2CPP compiles to a call of the
    /// runtime's delegate constructor with the target object and the
    /// method's MethodInfo. A MethodInfo from a usage variable is the
    /// method itself: `ldftn`, not a virtual lookup.
    fn delegate_ctor(&mut self, op: &PcodeOp) -> R<bool> {
        // (object, target, method), and the constructor's own MethodInfo
        // when the tables name the code.
        if !matches!(op.num_input(), 4 | 5) {
            return Ok(false);
        }
        // Code the tables name must be a constructor.
        let target = self.target(op);
        let mut named: Vec<u32> = self.rt.methods.get(&target).cloned().unwrap_or_default();
        for &s in self.rt.specs.get(&target).map(Vec::as_slice).unwrap_or(&[]) {
            if let Some(spec) = self.rt.registration.method_spec(s) {
                named.push(spec.method);
            }
        }
        if !named.is_empty()
            && !named.iter().any(|&m| {
                self.rt
                    .metadata
                    .method(m)
                    .is_some_and(|m| m.name == ".ctor")
            })
        {
            return Ok(false);
        }
        let Sem::Uninit(t) = self.sem(op.get_in(1))? else {
            return Ok(false);
        };
        let class = self.rt.registration.ty(t);
        let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = class else {
            return Ok(false);
        };
        let mut current = def;
        let mut delegate = false;
        for _ in 0..8 {
            let Some(d) = self.rt.metadata.type_def(current) else {
                break;
            };
            if d.namespace == "System" && d.name == "MulticastDelegate" {
                delegate = true;
                break;
            }
            if d.parent == NONE {
                break;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => current = def,
                _ => break,
            }
        }
        if !delegate || current == def {
            return Ok(false);
        }
        let (method, spec) = match self.sem(op.get_in(3))? {
            Sem::Usage(Usage::Method(m)) => (m, None),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec))
            }
            _ => fail!("a delegate of a method not named"),
        };
        let m = self.rt.metadata.method(method).ok_or("method")?;
        let is_static = m.flags & 0x10 != 0;
        let d = self.rt.metadata.type_def(def).ok_or("type")?;
        let ctor = (d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.rt
                    .metadata
                    .method(mi)
                    .is_some_and(|x| x.name == ".ctor" && x.parameter_count == 2)
            })
            .ok_or("delegate constructor")?;
        // The target: null for a static method.
        let target = op.get_in(2);
        if is_static {
            if !self.f.vn(target).is_constant() || self.f.vn(target).get_offset() != 0 {
                fail!("a static method's delegate with a target");
            }
            self.asm.ldnull();
        } else {
            let owner = self.e.layout.method_owner[method as usize];
            let owner_ty = self
                .rt
                .metadata
                .type_def(owner)
                .map(|d| self.rt.registration.ty(d.byval_type))
                .ok_or("owner")?;
            if !is_ref(&owner_ty) {
                fail!("a delegate of a struct's method");
            }
            self.load(target, Some(&owner_ty))?;
        }
        self.widen_method(method)?;
        let token = self.method_token(method, spec.as_ref());
        self.asm.ldftn(token);
        let parent = match &class {
            Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(&class)),
            _ => None,
        };
        let ctor_token = self.e.method_ref(ctor, parent);
        self.asm.newobj(ctor_token, 2);
        let object = self.uninit_holder(op.get_in(1))?;
        self.store(object)?;
        Ok(true)
    }

    /// What entry `i` of this method's runtime generic context holds.
    fn rgctx_entry(&self, i: usize) -> R<Sem> {
        Ok(match self.rgctx.get(i) {
            Some(&(2, t)) => Sem::Usage(Usage::Class(t)),
            Some(&(1, t)) => Sem::Usage(Usage::Type(t)),
            Some(&(3, s)) => Sem::Usage(Usage::MethodSpec(s)),
            _ => fail!("a runtime generic context entry not understood"),
        })
    }

    /// Runtime upkeep of generic code no table names: a call of unnamed
    /// code with the MethodInfo alone whose result nothing reads (it fills
    /// the runtime generic context), or with a class alone whose result
    /// only merges back with that class (it initialises the class and
    /// returns it). Gives the class for the latter.
    fn upkeep(&mut self, op: &PcodeOp) -> R<Option<Option<u32>>> {
        if op.code() != OpCode::Call || op.num_input() != 2 {
            return Ok(None);
        }
        let target = self.target(op);
        if self.rt.methods.contains_key(&target)
            || self.rt.specs.contains_key(&target)
            || self.rt.helper(target).is_some()
        {
            return Ok(None);
        }
        let out = op.get_out();
        match self.sem(op.get_in(1))? {
            Sem::MethodInfo if out.is_none_or(|o| self.f.vn(o).descend().is_empty()) => {
                Ok(Some(None))
            }
            Sem::Usage(Usage::Class(t)) => {
                let Some(o) = out else {
                    return Ok(Some(Some(t)));
                };
                // Through copies and casts to merges with the class read
                // from the context.
                let mut work = vec![o];
                let mut seen = 0;
                while let Some(x) = work.pop() {
                    seen += 1;
                    if seen > 16 {
                        return Ok(None);
                    }
                    for &u in self.f.vn(x).descend() {
                        let user = self.op(u);
                        match user.code() {
                            OpCode::Copy | OpCode::Cast => {
                                if let Some(next) = user.get_out() {
                                    work.push(next);
                                }
                            }
                            OpCode::Multiequal => {
                                let others = (0..user.num_input())
                                    .map(|i| user.get_in(i))
                                    .filter(|&y| y != x)
                                    .all(|y| {
                                        matches!(
                                            self.def(self.root(y)).map(|d| d.code()),
                                            Some(OpCode::Load | OpCode::Multiequal)
                                        )
                                    });
                                if !others {
                                    return Ok(None);
                                }
                            }
                            _ => return Ok(None),
                        }
                    }
                }
                Ok(Some(Some(t)))
            }
            _ => Ok(None),
        }
    }

    /// Whether an indirect effect on a stack slot carries a value stored
    /// into the slot (not the slot's own earlier value).
    fn folded_stack_store(&self, op: &PcodeOp) -> bool {
        let (Some(out), value) = (op.get_out(), op.get_in(0)) else {
            return false;
        };
        self.space(out) == "stack"
            && !self.f.vn(value).is_constant()
            && (self.space(value) != "stack"
                || self.f.vn(value).get_offset() != self.f.vn(out).get_offset())
    }

    /// Whether `v` is this method's `this`, through copies and casts.
    fn is_this(&mut self, mut v: VarnodeId) -> R<bool> {
        if self.sig.is_static {
            return Ok(false);
        }
        for _ in 0..8 {
            if self.is_reg_input(v) {
                return Ok(self.input_arg(v)? == Some(0));
            }
            match self.def(v) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => v = op.get_in(0),
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    /// Whether nothing reads `v` but calls, as their hidden MethodInfo
    /// argument: a register a call left and the next call passes on in
    /// the MethodInfo's place without reading it.
    fn only_method_info(&self, v: VarnodeId) -> bool {
        let mut work = vec![v];
        let mut seen = HashSet::new();
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            for &o in self.f.vn(x).descend() {
                let op = self.f.op(o);
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal | OpCode::Indirect => {
                        if let Some(out) = op.get_out() {
                            work.push(out);
                        }
                    }
                    OpCode::Call | OpCode::Callind
                        if op.num_input() > 1 && op.get_in(op.num_input() - 1) == x =>
                    {
                        let mut i = 0;
                        while i < op.num_input() - 1 {
                            if op.get_in(i) == x {
                                return false;
                            }
                            i += 1;
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// A call that initialises metadata usage variables.
    fn is_metadata_init(&mut self, op: &PcodeOp) -> R<bool> {
        if op.num_input() != 2 || op.get_out().is_some_and(|o| !self.only_method_info(o)) {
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
                if self.is_reg_input(v) {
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
        let mut forced: HashMap<i32, i32> = self.find_dispatches(&blocks, &by_block)?;
        for &b in &blocks {
            let index = self.block_index(b);
            let fb = f.block(b);
            let outs: Vec<i32> = (0..fb.size_out())
                .map(|i| self.block_index(fb.get_out(i)))
                .collect();
            // The depth guard of a type test goes on to the test, which
            // fails where the guard would have.
            if outs.len() == 2
                && !forced.contains_key(&index)
                && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                && f.op(last).code() == OpCode::Cbranch
                && let Some((object, class)) = self.depth_check(f.op(last).get_in(1))?
            {
                let mut keep = None;
                for (k, d) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let Some(&test_last) = by_block.get(&k).and_then(|ops| ops.last()) else {
                        continue;
                    };
                    let test_branch = f.op(test_last);
                    if test_branch.code() != OpCode::Cbranch {
                        continue;
                    }
                    let Some(cond) = self.def(test_branch.get_in(1)) else {
                        continue;
                    };
                    let tb = f.block(by_index[&k]);
                    let test_outs: Vec<i32> = (0..tb.size_out())
                        .map(|i| self.block_index(tb.get_out(i)))
                        .collect();
                    if let Some((o, c)) = self.type_test(cond)?
                        && c == class
                        && self.key(o) == self.key(self.root(object))
                        && test_outs.contains(&d)
                    {
                        keep = Some(k);
                    }
                }
                let Some(keep) = keep else {
                    fail!("a class hierarchy check not understood");
                };
                forced.insert(index, keep);
            }
            if outs.len() == 2 && !forced.contains_key(&index) {
                let empty = Vec::new();
                for (keep, drop) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let dropped = by_block.get(&drop).unwrap_or(&empty).clone();
                    let skip_to_keep = self.skippable(&dropped)?
                        && f.block(by_index[&drop]).size_out() == 1
                        && self.block_index(f.block(by_index[&drop]).get_out(0)) == keep;
                    if self.raises(&dropped) || skip_to_keep {
                        forced.insert(index, keep);
                        // A cast: an `isinst` whose null result raises
                        // InvalidCastException.
                        if self.raises_named(&dropped, "InvalidCastException")
                            && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            for i in 0..2 {
                                if let Some(call) = self.isinst_call(cond.get_in(i)) {
                                    self.castclass.insert(call);
                                }
                            }
                        }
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
        self.find_zeroings(&order, &by_block);
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                if let Some((object, class)) = self.type_test(op)?
                    && let Some(h) = self.key(object)
                {
                    let tests = self.tests.entry(h).or_default();
                    if !tests.contains(&class) {
                        tests.push(class);
                    }
                }
            }
        }
        self.find_dead_args(&order, &by_block)?;
        // Variables kept on the stack, which code may read through their
        // address: every value given them is kept.
        let stack_highs: HashSet<u32> = self
            .members
            .iter()
            .filter(|(_, ms)| ms.iter().any(|&m| self.space(m) == "stack"))
            .map(|(&h, _)| h)
            .collect();
        // What the kept effects read, transitively.
        let mut work: Vec<VarnodeId> = Vec::new();
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if self.dropped.contains(&o) {
                    continue;
                }
                if let Some((_, args)) = self.plans.get(&o).or(self.base_plans.get(&o)) {
                    work.extend(args.iter().copied());
                    continue;
                }
                if let Some(&receiver) = self.receivers.get(&o) {
                    work.push(receiver);
                }
                if let Some(out) = op.get_out()
                    && op.code() != OpCode::Indirect
                    && self.key(out).is_some_and(|h| stack_highs.contains(&h))
                {
                    work.push(out);
                }
                match op.code() {
                    OpCode::Store | OpCode::Return | OpCode::Branchind => {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    // A stack slot may be read through its address: what
                    // it is given is kept.
                    OpCode::Copy | OpCode::Subpiece | OpCode::Piece | OpCode::Cast
                        if op.get_out().is_some_and(|v| self.space(v) == "stack") =>
                    {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    OpCode::Callind if matches!(self.delegate_invoke(o), Ok(Some(_))) => {
                        if let Ok(Some((d, _, _, args))) = self.delegate_invoke(o) {
                            work.push(d);
                            work.extend(args);
                        }
                    }
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Callind {
                            work.push(op.get_in(0));
                        }
                        // A managed method's last input is its MethodInfo,
                        // which the IL call does not pass: whatever the
                        // register held then is not read.
                        let end = if op.code() == OpCode::Call
                            && op.num_input() > 1
                            && matches!(self.callee(op), Ok(Some(_)))
                        {
                            op.num_input() - 1
                        } else {
                            op.num_input()
                        };
                        work.extend(
                            (1..end)
                                .filter(|&i| !self.dead_args.contains(&(o, i)))
                                .map(|i| op.get_in(i)),
                        )
                    }
                    OpCode::Cbranch if !forced.contains_key(&b) => work.push(op.get_in(1)),
                    // A store into a stack slot right before a call, which
                    // Ghidra folds into the call's effect on the slot: the
                    // slot may be read through its address.
                    OpCode::Indirect if self.folded_stack_store(op) => work.push(op.get_in(0)),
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
                    // A type test reads only the object.
                    if let Ok(Some((object, _))) = self.type_test(op) {
                        work.push(object);
                        continue;
                    }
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
                let start = self.asm.position();
                self.op_start = start;
                let result = self.emit(o, b, &successors, forced.contains_key(&b));
                self.settle(o, start);
                ended = result.map_err(|e| {
                    if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                        let op = f.op(o);
                        format!("{e} (at {:#x} {:?})", op.get_addr().get_offset(), op.code())
                    } else {
                        e
                    }
                })?;
            }
            self.spill();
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
        if let Some((ctor, args)) = self.base_plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            self.asm.ldarg(0);
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            self.widen_method(ctor)?;
            let token = self.e.method_ref(ctor, None);
            self.asm.call(token, false, args.len() as i32 + 1, false);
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
            // The bytes of a struct kept on the stack: its fields.
            if self.space(v) == "stack" && self.struct_slot_at(self.f.vn(v).get_offset()).is_some()
            {
                if let Some(&zeroing) = self.current.and_then(|c| self.zeroings.get(&c)) {
                    if let Some(start) = zeroing {
                        self.zero_slot(start)?;
                    }
                    return Ok(false);
                }
                match code {
                    OpCode::Indirect if self.folded_stack_store(op) => {
                        self.store_slot_fields(v, op)?
                    }
                    OpCode::Indirect | OpCode::Multiequal => {}
                    _ => self.store_slot_fields(v, op)?,
                }
                return Ok(false);
            }
            match self.sem(v)? {
                Sem::Value => {}
                // Read field by field where used; what it is made of is
                // kept as it is now.
                Sem::Packed => {
                    if self.is_needed(v) {
                        self.snapshot_inputs(op)?;
                        // A struct variable (a parameter, say) given new
                        // bytes.
                        if let Some(t) = self.struct_variable(v)? {
                            self.build_struct(v, &t)?;
                            self.store(v)?;
                        }
                    }
                    return Ok(false);
                }
                Sem::Wide(a) => {
                    if self.is_needed(v) {
                        self.copy_wide(v, &a)?;
                    }
                    return Ok(false);
                }
                _ => return Ok(false),
            }
        }
        match code {
            OpCode::Indirect if self.folded_stack_store(op) => {
                let v = out.unwrap();
                let value = op.get_in(0);
                if self.key(value) != self.key(v) {
                    let slot = self.f.vn(v).get_offset();
                    let want = self.ty(value)?;
                    let local = self.stack_local(slot, want.as_ref())?;
                    self.load(value, want.as_ref())?;
                    self.asm.stloc(local);
                }
            }
            OpCode::Indirect | OpCode::Multiequal => {}
            OpCode::Copy | OpCode::Cast => {
                let v = out.unwrap();
                let src = op.get_in(0);
                // A `ref` parameter is read where it is used.
                if self.byref_arg(src)?.is_some() {
                    return Ok(false);
                }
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
                match want {
                    // A struct variable given the bytes of a struct.
                    Some(t)
                        if self.is_struct(&t) && self.struct_value(src)?.as_ref() != Some(&t) =>
                    {
                        self.build_struct(src, &t)?
                    }
                    _ => self.load(src, want.as_ref())?,
                }
                self.store(v)?;
            }
            OpCode::Load => {
                let v = out.unwrap();
                match self.place_of(op.get_in(1))? {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(v)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.asm.ldloc(local);
                    }
                    Some(p) => {
                        // The first field of a struct, loaded into the
                        // variable of that struct (one field the size of the
                        // struct): the struct.
                        let wanted = match self.holder_of(v)? {
                            Holder::Local(l) => self.local_types.get(&l).cloned(),
                            Holder::Arg(_) => None,
                        };
                        let whole = wanted.filter(|w| self.is_struct(w)).and_then(|w| {
                            let (outer, ty, at) = self.outermost_struct(&p)?;
                            (ty == w
                                && at == 0
                                && self.size_of(&w) == i64::from(self.f.vn(v).get_size()))
                            .then_some((outer, ty))
                        });
                        match whole {
                            Some((outer, ty)) => self.load_struct(&outer, &ty)?,
                            None => self.load_place(&p)?,
                        }
                    }
                    None => fail!("a load from an address not understood"),
                }
                self.store(v)?;
            }
            OpCode::Store => {
                let value = op.get_in(2);
                let place = self.place_of(op.get_in(1))?;
                // Several fields at once, or a struct's bytes.
                let wide = match &place {
                    Some(Place::Stack(_)) | None => false,
                    Some(p) => self
                        .place_ty(p)
                        .is_some_and(|t| i64::from(self.f.vn(value).get_size()) > self.size_of(&t)),
                };
                if wide || (place.is_some() && self.structy(value)?) {
                    let a = self
                        .addr_of(op.get_in(1))?
                        .ok_or("a store of several fields")?;
                    return self.store_fields(&a, value).map(|_| false);
                }
                match place {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(value)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.load(value, want.as_ref())?;
                        self.asm.stloc(local);
                    }
                    Some(p) => {
                        let ty = self.place_ty(&p);
                        self.store_place(&p, |t| t.load(value, ty.as_ref()))?;
                    }
                    None => fail!("a store to an address not understood"),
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
                let ret = self.sig.ret.ty.clone();
                if self.returns_indirect() {
                    let l = self.result_local(&ret);
                    self.asm.ldloc(l);
                    self.asm.ret(true);
                } else if op.num_input() > 1 && self.is_struct(&ret) {
                    self.build_struct(op.get_in(1), &ret)?;
                    self.asm.ret(true);
                } else if op.num_input() > 1 {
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

    /// The bool that `op`, an and with 1, keeps the low bit of (widened
    /// first or not): a value C# has as that bool. Only a bool whose
    /// variable keeps it (one assignment) is taken past the widening.
    fn masked_bool(&mut self, op: &PcodeOp) -> R<Option<VarnodeId>> {
        if op.code() != OpCode::IntAnd {
            return Ok(None);
        }
        let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
        for (x, mask) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            if self.constant(mask) != Some(1) {
                continue;
            }
            if self.ty(x)? == bool_ty {
                return Ok(Some(x));
            }
            let mut inner = x;
            for _ in 0..4 {
                match self.def(inner) {
                    Some(d)
                        if matches!(d.code(), OpCode::IntZext | OpCode::Cast | OpCode::Copy) =>
                    {
                        inner = d.get_in(0)
                    }
                    _ => break,
                }
            }
            let single = self.f.vn(inner).is_input()
                || self
                    .key(inner)
                    .is_some_and(|h| self.members.get(&h).is_none_or(|m| m.len() == 1));
            if inner != x && single && self.ty(inner)? == bool_ty && self.sem(inner)? == Sem::Value
            {
                return Ok(Some(inner));
            }
        }
        Ok(None)
    }

    fn arithmetic(&mut self, op: &PcodeOp) -> R<()> {
        let Some(v) = op.get_out() else {
            fail!("{:?} without an output", op.code())
        };
        if let Some(b) = self.masked_bool(op)? {
            self.load(b, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            return self.store(v);
        }
        if let Some((object, class)) = self.type_test(op)? {
            let ty = self.rt.registration.ty(class);
            self.load(object, Some(&Ty::Primitive(kind::OBJECT)))?;
            let token = self.e.type_def_or_ref(&ty);
            self.asm.isinst(token);
            self.asm.ldnull();
            // cgt.un: not null; ceq: null.
            self.asm
                .compare(if op.code() == OpCode::IntEqual { 3 } else { 1 });
            return self.store(v);
        }
        // Integer operations on a float's bits (a sign flip by xor, an
        // absolute value by and) have no C# form without reinterpreting.
        if matches!(
            op.code(),
            OpCode::IntAnd
                | OpCode::IntOr
                | OpCode::IntXor
                | OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::IntRight
                | OpCode::IntSright
                | OpCode::IntNegate
                | OpCode::Int2comp
        ) {
            for i in 0..op.num_input() {
                if self
                    .ty(op.get_in(i))?
                    .is_some_and(|t| matches!(t, Ty::Primitive(kind::R4 | kind::R8)))
                {
                    fail!("integer arithmetic on a float's bits");
                }
            }
        }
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
                // A struct of one field takes part as its field.
                if let Some(ty) = t.ty(op.get_in(i))?
                    && !t.is_struct(&ty)
                {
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
                // Bytes of a stack variable that are a variable of their own
                // (an `out` argument's, say): that variable.
                if self.space(a) == "stack" {
                    let start = self.f.vn(a).get_offset();
                    let inner: Vec<u64> = self
                        .stack_types
                        .keys()
                        .copied()
                        .filter(|&k| {
                            k != start
                                && k.wrapping_sub(start) < u64::from(self.f.vn(a).get_size() as u32)
                        })
                        .collect();
                    if !inner.is_empty() {
                        let at = start.wrapping_add(shift);
                        let fits = self
                            .stack_types
                            .get(&at)
                            .is_some_and(|t| self.size_of(t) == i64::from(size));
                        if !fits {
                            fail!("part of a stack variable that holds several");
                        }
                        let ty = self.stack_types.get(&at).cloned();
                        let local = self.stack_local(at, ty.as_ref())?;
                        // Already in the variable the result goes to.
                        if matches!(self.holder_of(v)?, Holder::Local(l) if l == local) {
                            return Ok(());
                        }
                        self.asm.ldloc(local);
                        return self.store(v);
                    }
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
            OpCode::Callother => fail!("p-code Callother {}", self.userop(op)),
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
        if self.is_metadata_init(op)? || self.upkeep(op)?.is_some() {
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
                Helper::IsInst => {
                    let ty = match self.sem(op.get_in(2))? {
                        Sem::Usage(Usage::Class(t)) => self.rt.registration.ty(t),
                        // An array store's check of the value against the
                        // array's element class, which `stelem` makes
                        // itself: only the dropped raise reads it.
                        Sem::ClassField {
                            of: ClassOf::Object(array),
                            ..
                        } if matches!(self.ty(array)?, Some(Ty::SzArray(_)))
                            && op.get_out().is_none_or(|v| !self.is_needed(v)) =>
                        {
                            return Ok(());
                        }
                        _ => fail!("isinst of an unknown class"),
                    };
                    let generic = matches!(ty, Ty::Var(_) | Ty::MVar(_));
                    if !is_ref(&ty) && !generic {
                        fail!("isinst of a value type");
                    }
                    self.load(op.get_in(1), Some(&Ty::Primitive(kind::OBJECT)))?;
                    let token = self.e.type_def_or_ref(&ty);
                    let current = self.current.ok_or("no current op")?;
                    if self.castclass.contains(&current) {
                        self.asm.castclass(token);
                    } else {
                        self.asm.isinst(token);
                    }
                    // To the type parameter itself (what C# writes for
                    // `(T)x` and `x as T`), the same for a reference type.
                    if generic {
                        self.asm.unbox_any(token);
                    }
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
        if self.delegate_ctor(op)? {
            return Ok(());
        }
        let Some(callee) = self.callee(op)? else {
            if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() && op.num_input() > 1 {
                let hint = self.sem(op.get_in(op.num_input() - 1))?;
                if let Sem::Usage(Usage::MethodSpec(s)) = hint
                    && let Some(spec) = self.rt.registration.method_spec(s)
                {
                    let name = self.rt.metadata.method(spec.method).map_or("?", |m| m.name);
                    fail!(
                        "a call to unknown code at {target:#x}: {name} {:?} {:?}",
                        spec.class_args,
                        spec.method_args
                    )
                }
            }
            fail!("a call to unknown code at {target:#x}")
        };
        let m = self.rt.metadata.method(callee.method).ok_or("method")?;
        // A struct result too big for registers goes to memory the first
        // argument points to.
        let hidden = self.passes(&callee.ret) == abi::Pass::Indirect;
        let first = 1 + i32::from(hidden);
        let mut args: Vec<VarnodeId> = (first..op.num_input()).map(|i| op.get_in(i)).collect();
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
        // Which arguments go by reference.
        let mut by_ref = Vec::new();
        if !callee.is_static {
            param_types.push(None);
            by_ref.push(true);
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            by_ref.push(self.rt.registration.type_use(param.type_index).by_ref);
            let (class, generic) = callee.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
                (s.class_args.clone(), s.method_args.clone())
            });
            param_types.push(Some(subst(
                &self.rt.registration.ty(param.type_index),
                &class,
                &generic,
            )));
        }
        for (k, t) in param_types.iter().enumerate() {
            if let Some(t) = t
                && !by_ref[k]
                && self.is_struct(t)
                && self.passes(t) == abi::Pass::None
            {
                fail!("a call that passes a struct of unknown layout");
            }
        }
        for t in [&callee.ret] {
            if self.is_struct(t) && self.passes(t) == abi::Pass::None {
                fail!("a call that passes or returns a struct of unknown layout");
            }
        }
        // An instance method of a struct takes `this` by reference: the
        // address of a struct the code keeps somewhere. A field, element
        // or `ref` parameter is one; a struct the code keeps on the stack
        // is not followed yet. Numbers live in locals of their own type.
        let value_receiver = !callee.is_static
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type());
        if !callee.is_static
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type() && !d.is_enum() && !is_primitive_def(&d))
        {
            let receiver = args.first().copied().ok_or("receiver")?;
            let addressable = self.byref_arg(receiver)?.is_some()
                || match self.sem(receiver)? {
                    Sem::Addr(a) => !matches!(
                        self.place_at_any(a)?,
                        None | Some(Place::Stack(_) | Place::Length(_))
                    ),
                    _ => false,
                };
            if !addressable {
                fail!("a call of a struct method");
            }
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
            // Structs put together field by field first, as below.
            let mut filled: HashMap<usize, u16> = HashMap::new();
            for (k, &arg) in args.iter().enumerate().skip(1) {
                if let Some(t) = param_types[k].clone()
                    && !by_ref[k]
                    && self.is_struct(&t)
                    && self.passes(&t) != abi::Pass::Indirect
                    && let parts::StructOf::Fields(parts) = self.struct_of(arg, &t)?
                {
                    let local = self.fill(&t, &parts)?;
                    filled.insert(k, local);
                }
            }
            for (k, &arg) in args.iter().enumerate().skip(1) {
                let want = param_types[k].clone();
                match want {
                    _ if filled.contains_key(&k) => self.asm.ldloc(filled[&k]),
                    Some(t) if by_ref[k] && self.is_struct(&t) => {
                        self.load(arg, Some(&Ty::Ptr(Box::new(t))))?
                    }
                    Some(t) if self.is_struct(&t) => {
                        if self.passes(&t) == abi::Pass::Indirect {
                            self.struct_at(arg, &t)?;
                        } else {
                            self.build_struct(arg, &t)?;
                        }
                    }
                    want => self.load(arg, want.as_ref())?,
                }
            }
            self.asm.newobj(token, args.len() as i32 - 1);
            // The object lives in the allocation's variable.
            let object = self.uninit_holder(args[0])?;
            self.store(object)?;
            return Ok(());
        }
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        // Structs put together field by field, before any argument is
        // pushed (as the code computes them before the call).
        let mut filled: HashMap<usize, u16> = HashMap::new();
        for (k, &arg) in args.iter().enumerate() {
            if let Some(t) = param_types[k].clone()
                && !by_ref[k]
                && self.is_struct(&t)
                && self.passes(&t) != abi::Pass::Indirect
                && let parts::StructOf::Fields(parts) = self.struct_of(arg, &t)?
            {
                let local = self.fill(&t, &parts)?;
                filled.insert(k, local);
            }
        }
        for (k, &arg) in args.iter().enumerate() {
            let want = param_types[k].clone();
            if let Some(&local) = filled.get(&k) {
                self.asm.ldloc(local);
                continue;
            }
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, k as i32 + first)))
            {
                let param = declared.get(k).cloned().ok_or("parameter")?;
                if k == 0 && !callee.is_static {
                    self.unset_receiver(&param)?;
                } else {
                    self.unset_arg(&param, false)?;
                }
                continue;
            }
            // A value's own address: a struct and its first field (a
            // number, say) share one, and the callee's type says which.
            if k == 0
                && value_receiver
                && let Some(place) = self.receiver_place(arg)?
            {
                let class = callee.spec.as_ref().map_or(&[][..], |s| &s.class_args);
                let owner = self.owner_ty(m.declaring_type, class).ok_or("owner")?;
                let place = self
                    .place_of_type(place, &owner)
                    .ok_or("a value receiver of another type")?;
                if self.is_struct(&owner) {
                    self.writable(&place)?;
                }
                self.place_address(&place)?;
                continue;
            }
            // The address of a struct, which a field of it shares.
            if let Some(t) = want.as_ref()
                && by_ref[k]
                && self.is_struct(t)
            {
                self.load(arg, Some(&Ty::Ptr(Box::new(t.clone()))))?;
                continue;
            }
            // A struct: in registers, or the address of a copy.
            if let Some(t) = want.as_ref()
                && !by_ref[k]
                && self.is_struct(t)
            {
                if self.passes(t) == abi::Pass::Indirect {
                    self.struct_at(arg, t)?;
                } else {
                    self.build_struct(arg, t)?;
                }
                continue;
            }
            self.load(arg, want.as_ref())?;
        }
        self.asm.call(token, false, args.len() as i32, returns);
        if hidden {
            let ret = callee.ret.clone();
            let place = match self.addr_of(op.get_in(1))? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, &ret))
            .ok_or("where a struct result goes")?;
            return self.store_struct(&place, &ret);
        }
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

    /// The delegate and field of `System.Delegate` a value was loaded
    /// from.
    fn delegate_field(&mut self, v: VarnodeId) -> R<Option<(VarnodeId, &'r str)>> {
        let r = self.root(v);
        let Some(load) = self.def(r) else {
            return Ok(None);
        };
        if load.code() != OpCode::Load {
            return Ok(None);
        }
        let Some(Place::Field {
            owner,
            field,
            object,
            ..
        }) = self.place_of(load.get_in(1))?
        else {
            return Ok(None);
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return Ok(None);
        };
        if d.namespace != "System" || d.name != "Delegate" {
            return Ok(None);
        }
        Ok(self
            .rt
            .metadata
            .field(d.field_start + field)
            .map(|f| (self.root(object), f.name)))
    }

    /// A delegate's invocation, inlined: `invoke_impl(method_code, args...,
    /// method)` with all three read from the delegate. Gives the delegate,
    /// its `Invoke` method, the class arguments and the argument values.
    #[allow(clippy::type_complexity)]
    fn delegate_invoke(&mut self, o: OpId) -> R<Option<(VarnodeId, u32, Ty, Vec<VarnodeId>)>> {
        let op = self.op(o);
        if op.code() != OpCode::Callind {
            return Ok(None);
        }
        let Some((d, "invoke_impl")) = self.delegate_field(op.get_in(0))? else {
            return Ok(None);
        };
        // The delegate's type, or the one the code tested it for (after
        // `Delegate.Combine`, say).
        let mut candidates: Vec<Ty> = self.ty(d)?.into_iter().collect();
        candidates.extend(
            self.tested(d)
                .into_iter()
                .map(|k| self.rt.registration.ty(k)),
        );
        let mut found = None;
        for t in candidates {
            let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = &t else {
                continue;
            };
            let Some(td) = self.rt.metadata.type_def(*def) else {
                continue;
            };
            if let Some(mi) =
                (td.method_start..td.method_start + u32::from(td.method_count)).find(|&mi| {
                    self.rt
                        .metadata
                        .method(mi)
                        .is_some_and(|m| m.name == "Invoke")
                })
            {
                found = Some((t.clone(), mi));
                break;
            }
        }
        let Some((dty, invoke)) = found else {
            fail!("a delegate of an unknown type invoked");
        };
        let m = self.rt.metadata.method(invoke).ok_or("method")?;
        let class = match &dty {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        let pointer = Ty::Primitive(kind::I);
        let mut types = vec![pointer.clone()];
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
            if self.is_struct(&ty) {
                fail!("a delegate invoked with a struct");
            }
            types.push(ty);
        }
        types.push(pointer);
        let slots = self.arg_slots(o, &types)?;
        let first = self.delegate_field(op.get_in(slots[0]))?;
        let last = self.delegate_field(op.get_in(*slots.last().ok_or("slots")?))?;
        if first != Some((d, "method_code")) || last != Some((d, "method")) {
            fail!("a delegate invocation not understood");
        }
        let args = slots[1..slots.len() - 1]
            .iter()
            .map(|&s| op.get_in(s))
            .collect();
        Ok(Some((d, invoke, dty, args)))
    }

    fn call_indirect(&mut self, op: &PcodeOp) -> R<()> {
        let current = self.current.ok_or("no current op")?;
        if let Some((d, invoke, dty, args)) = self.delegate_invoke(current)? {
            let m = self.rt.metadata.method(invoke).ok_or("method")?;
            let class = match &dty {
                Ty::GenericInst { args, .. } => args.clone(),
                _ => Vec::new(),
            };
            self.load(d, Some(&dty))?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
                self.load(arg, Some(&ty))?;
            }
            let ret = subst(&self.rt.registration.ty(m.return_type), &class, &[]);
            if self.is_struct(&ret) {
                fail!("a delegate that returns a struct");
            }
            let parent = match &dty {
                Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(&dty)),
                _ => None,
            };
            let token = self.e.method_ref(invoke, parent);
            let returns = ret != Ty::Primitive(kind::VOID);
            self.asm.call(token, true, args.len() as i32 + 1, returns);
            if returns {
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            return Ok(());
        }
        let Sem::VSlot {
            object,
            slot,
            method: false,
            interface,
        } = self.sem(op.get_in(0))?
        else {
            fail!("an indirect call not through a vtable");
        };
        let Some((m, _owner)) = self.virtual_method(object, slot, interface)? else {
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
        // Structs pass in ways only the method's prototype tells: the
        // call is analysed again with it.
        let ret_ty = self.return_type(m, &_owner);
        let callpoint = op.get_addr().get_offset();
        let fixed = self.fixed_calls.contains(&callpoint);
        if !fixed
            && declared
                .iter()
                .skip(1)
                .chain([&ret_ty])
                .any(|t| self.is_struct(t))
        {
            let owner = self.e.layout.method_owner[m as usize];
            if self
                .rt
                .metadata
                .type_def(owner)
                .is_some_and(|d| d.generic_container != NONE)
            {
                fail!("a virtual call of a generic class's method that passes a struct");
            }
            fail!("NEEDCALLPROTO:{callpoint}:{m}");
        }
        let hidden = fixed && self.passes(&ret_ty) == abi::Pass::Indirect;
        let slots = self.arg_slots(self.current.ok_or("no current op")?, &declared)?;
        if slots.iter().any(|&s| s >= op.num_input()) {
            fail!("a virtual call with fewer inputs than parameters");
        }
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
            let by_ref = self.rt.registration.type_use(param.type_index).by_ref;
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, slots[p as usize + 1])))
            {
                self.unset_arg(&ty, false)?;
                continue;
            }
            let arg = args[p as usize + 1];
            if self.is_struct(&ty) {
                if by_ref {
                    self.load(arg, Some(&Ty::Ptr(Box::new(ty.clone()))))?;
                } else if self.passes(&ty) == abi::Pass::Indirect {
                    self.struct_at(arg, &ty)?;
                } else if self.passes(&ty) == abi::Pass::None {
                    fail!("a virtual call that passes a struct of unknown layout");
                } else {
                    self.build_struct(arg, &ty)?;
                }
                continue;
            }
            self.load(arg, Some(&ty))?;
        }
        self.widen_method(m)?;
        // A generic class's method as a member of the instance.
        let class = self
            .class_args(&_owner, self.e.layout.method_owner[m as usize])
            .unwrap_or_default();
        let token = if class.is_empty() {
            self.e.method_ref(m, None)
        } else {
            let spec = crate::registration::MethodSpec {
                method: m,
                class_args: class,
                method_args: Vec::new(),
            };
            self.method_token(m, Some(&spec))
        };
        if self.is_struct(&ret_ty) && self.passes(&ret_ty) == abi::Pass::None {
            fail!("a virtual call that returns a struct of unknown layout");
        }
        let returns = ret_ty != Ty::Primitive(kind::VOID);
        self.asm.call(token, true, args.len() as i32, returns);
        if hidden {
            let place = match self.addr_of(op.get_in(1))? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, &ret_ty))
            .ok_or("where a struct result goes")?;
            return self.store_struct(&place, &ret_ty);
        }
        if returns {
            match op.get_out() {
                Some(v) if self.is_needed(v) => self.store(v)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Holder {
    Arg(u16),
    Local(u16),
}

/// A value its op left on the IL stack instead of storing it.
struct Pending {
    v: VarnodeId,
    /// The op that computed it.
    def: OpId,
    /// The op that reads it.
    user: OpId,
    /// Where the code that pushed it ends (where a store would go).
    end: usize,
    /// When it was pushed: values pushed by no code (copies) end where an
    /// older one does, and come after it.
    seq: usize,
    holder: Holder,
    /// Whether its use took it.
    taken: bool,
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
