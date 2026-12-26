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
use super::arch::{
    Arch, CtorSource, FloatCondInstr, FloatOp, FloatRoundKind, arm64_float_half_nan,
    arm64_float_order_nan,
};
use super::ctors::{Source, Template};
use super::ext_templates::ExtTemplate;
use super::ghidra::{CallRegisters, Slot};
use super::il::Asm;
use super::runtime::{Helper, MathFn, Runtime, Usage};
use crate::assemblies::{Emitter, throw_null};
use crate::metadata::NONE;
use crate::registration::{Ty, TypeUse, kind};
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::sig::TypeSig;
use fathom_cil::write::Body;
use fathom_cil::{TableId, Token};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::block::BlockId;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::{OpId, PcodeOp};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;

type R<T> = Result<T, String>;

/// How many ops one translation may look at. What a value is follows from
/// the ops behind it, and a query that asks again on every path takes longer
/// than anyone waits: such a body is not lifted. Counted in ops, not time,
/// so that every run lifts the same methods. The most any body of 18 games
/// took is 149 million. `FATHOM_LIFT_MAX_STEPS` sets another limit.
const MAX_STEPS: u64 = 400_000_000;

macro_rules! fail {
    ($($t:tt)*) => { return Err(format!($($t)*)) };
}

mod analysis;
mod arith;
mod builtins;
mod calls;
mod checks;
mod coalesce;
mod collections;
mod dispatch;
mod eh;
mod eh_emit;
mod eh_parse;
mod emit;
mod flow;
mod handler_values;
mod inductions;
mod inline;
mod inlined_ext;
mod list_clear;
mod merged_places;
mod parts;
mod places;
mod same_code;
mod shared_dispatch;
mod stack;
mod stack_cleanup;
mod tables;
mod values;

/// Where `Il2CppClass`, `Il2CppObject`, `Il2CppArray`, and `MethodInfo` keep
/// what compiled code reads (parameterized for 64-bit vs 32-bit targets).
#[derive(Clone, Copy, Debug)]
pub struct ClassLayout {
    pub ptr_size: i64,
    pub object_header: i64,
    pub array_length: i64,
    pub array_elements: i64,
    pub vtable_entry: i64,
    pub static_fields: i64,
    pub vtable: i64,
    pub method_klass: i64,
    pub method_rgctx: i64,
    pub method_slot: i64,
    pub has_virtual_method_pointer: bool,
}

impl ClassLayout {
    /// `Il2CppClass->fields`; events, properties, methods, nested types,
    /// interfaces and interface offsets come between it and the statics.
    fn class_fields(&self) -> i64 {
        self.static_fields - 7 * self.ptr_size
    }

    /// `Il2CppClass->stack_slot_size` (64-bit, from Unity 2022 on).
    fn stack_slot_size(&self) -> i64 {
        self.static_fields + 0x44
    }
}

/// Request from the translator to re-analyse an indirect call at `callpoint`
/// with a substituted prototype: `(callpoint, method, class_args, method_args)`.
#[derive(Clone, Debug)]
pub struct CallProtoRequest {
    /// The address of the call.
    pub callpoint: u64,
    pub method: u32,
    pub class_args: Vec<Ty>,
    pub method_args: Vec<Ty>,
    /// The method spec called, whose prototype is asked for instead.
    pub spec: Option<u32>,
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

/// How an interface dispatch names its interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InterfaceRef {
    /// An `Il2CppType` index (regular interface dispatch).
    Type(u32),
    /// A `MethodSpec` index whose declaring interface is being dispatched
    /// (generic virtual/interface call).
    Spec(u32),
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
    /// A merge of string-literal usage addresses (`cond ? &s1 : &s2`),
    /// whose variable holds the selected string directly so the following
    /// `Load` reads it.
    StringAddr,
    /// A merge of compatible place addresses (`cond ? &a : &b`) read only by
    /// `Load`, whose dedicated local holds the loaded value (loaded on each
    /// incoming edge of the merge) so the following `Load` reads it.
    PlaceAddr(Ty),
    /// `obj->klass`.
    Klass(VarnodeId),
    /// `obj->klass->vtable[slot].methodPtr` (or `.method`); for an
    /// interface's slot, the interface reference.
    VSlot {
        object: VarnodeId,
        slot: i64,
        method: bool,
        interface: Option<InterfaceRef>,
    },
    /// Inflated `MethodInfo*` (`method: true`) or its virtual method pointer
    /// (`method: false`) from `Runtime::GetGenericVirtualMethod(slot, spec)`.
    GenericVirtual {
        object: VarnodeId,
        spec: u32,
        method: bool,
    },
    /// `MethodSpec->klass`: the declaring class/interface of a generic method spec.
    MethodClass(u32),
    /// `MethodSpec->slot`: the virtual/interface slot of a generic method spec.
    MethodSlot(u32),
    /// `MethodInfo->klass`: this method's declaring `Il2CppClass*`.
    MethodOwnerClass,
    /// A substituted `Il2CppClass*` from a `MethodSpec`'s RGCTX.
    ClassTy(Ty),
    /// A substituted `Il2CppType*` from a `MethodSpec` or class RGCTX.
    TypeTy(Ty),
    /// The static fields of a class.
    Statics(Ty),
    /// An address within something.
    Addr(Addr),
    /// A new object before its constructor ran.
    Uninit(Ty),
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
    /// `Il2CppClass->fields`: what the runtime keeps of a class's fields.
    ClassFields(Ty),
    /// `Il2CppClass->stack_slot_size`: how many bytes a value of the type
    /// takes, which fully shared code copies.
    TypeSize(Ty),
    /// `MethodInfo->rgctx_data`: this method's runtime generic context.
    Rgctx,
    /// `MethodSpec(s)->rgctx_data`: a called generic method spec's runtime generic context.
    SpecRgctx(u32),
    /// `Il2CppClass->rgctx_data`: this method's declaring class's runtime generic context.
    ClassRgctx,
    /// `Il2CppClass->rgctx_data` of a closed generic class `Ty::GenericInst`.
    SpecClassRgctx(Ty),
    /// A substituted `MethodInfo*` loaded from a `SpecClassRgctx` or `SpecRgctx` entry.
    RgctxMethod(crate::registration::MethodSpec),
    /// Function pointer (`methodPointer`/`virtualMethodPointer`) loaded from `Base::RgctxMethod`.
    RgctxFn(crate::registration::MethodSpec),
    /// `obj->klass->typeHierarchy[K->typeHierarchyDepth - 1]`: the
    /// ancestor of the object's class at the depth of class `K` (an
    /// Il2CppType index), which is `K` when the object is a `K`.
    Ancestor { object: VarnodeId, class: u32 },
    /// A merge of incompatible meanings: fails only if actually used,
    /// so dead or clobbered registers merged across branches do not
    /// reject the method.
    Mixed(String),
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
    Statics(Ty),
    Klass(VarnodeId),
    Class(u32),
    /// A substituted `Il2CppClass*` from a `MethodSpec`'s RGCTX.
    ClassTy(Ty),
    /// A table an object's class points to, at this offset in the class
    /// (its type hierarchy).
    ClassTable(VarnodeId, i64),
    /// What the `ref` or `out` parameter with this IL argument number
    /// points to.
    ArgPointee(u16),
    /// A class's `FieldInfo`s.
    ClassFields(Ty),
    /// `il2cpp_defaults`.
    Defaults,
    /// The hidden MethodInfo argument.
    MethodInfo,
    /// `MethodInfo->klass`: this method's declaring `Il2CppClass*`.
    MethodOwnerClass,
    /// A `MethodInfo*` from a metadata usage `Usage::MethodSpec`.
    MethodSpec(u32),
    /// `MethodSpec(s)->klass`: the declaring class of a generic method spec.
    MethodClass(u32),
    /// A `MethodInfo*` from a metadata usage `Usage::Method`.
    MethodDef(u32),
    /// The inflated `MethodInfo*` returned by `Runtime::GetGenericVirtualMethod`.
    GenericVirtual {
        object: VarnodeId,
        spec: u32,
    },
    /// This method's runtime generic context (`MethodInfo->rgctx_data`).
    Rgctx,
    /// A `MethodSpec`'s runtime generic context (`MethodSpec(s)->rgctx_data`).
    SpecRgctx(u32),
    /// This class's runtime generic context (`Il2CppClass->rgctx_data`).
    ClassRgctx,
    /// A closed generic class's runtime generic context (`Il2CppClass->rgctx_data`).
    SpecClassRgctx(Ty),
    /// A substituted `MethodInfo*` loaded from an RGCTX table.
    RgctxMethod(crate::registration::MethodSpec),
    /// The memory a struct result goes to, which the caller passes in
    /// `x8`.
    Result,
    /// The `VirtualInvokeData` of slot `slot` of interface `interface`
    /// in `object`'s class.
    Interface {
        object: VarnodeId,
        interface: InterfaceRef,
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
/// A pointer stepped through an array (`p = base + off; p += step`).
#[derive(Clone, Debug)]
struct Induction {
    base: Base,
    offset: i64,
    step: i64,
}

/// A scaled integer byte-offset induction (`off = start; off += step`) added
/// to an array base to step through struct/element arrays.
#[derive(Clone, Debug)]
pub(super) struct IntInduction {
    pub merge: VarnodeId,
    pub start: i64,
    pub step: i64,
    pub starts: Vec<VarnodeId>,
    pub steps: Vec<VarnodeId>,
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

/// Builds the calling-convention slot list for `sig`, prepending a synthetic
/// `Slot::Pointer` when `sret` is true and the target passes the indirect
/// return buffer in argument register 0 (`r0` on AAPCS32).
fn abi_slots(target: &dyn Arch, sig: &Signature, sret: bool) -> (Vec<Slot>, usize) {
    let shift = usize::from(sret && target.sret_in_arg0());
    let mut slots = Vec::with_capacity(sig.params.len() + shift);
    if shift == 1 {
        slots.push(Slot::Pointer);
    }
    slots.extend(sig.params.iter().map(|p| p.slot.clone()));
    (slots, shift)
}

/// The IL argument an input register holds under the target's assignment
/// of `sig`'s parameters, or None for the hidden `MethodInfo*` and
/// registers past the parameters.
pub fn param_of_register(
    target: &dyn Arch,
    sig: &Signature,
    name: &str,
    sret: bool,
) -> R<Option<u16>> {
    let Some((float, number)) = target.argument_register(name) else {
        fail!("input register {name}")
    };
    let (slots, shift) = abi_slots(target, sig, sret);
    let mut ints = 0;
    for (i, (first, p)) in target.assign(&slots).into_iter().zip(&slots).enumerate() {
        let Some((is_float, at)) = first else {
            continue;
        };
        let count = match target.pass(p) {
            abi::Pass::Floats(n) | abi::Pass::Ints(n) => n,
            _ => 1,
        };
        if !is_float {
            ints = ints.max(at + count);
        }
        if is_float == float && (at..at + count).contains(&number) {
            if i < shift {
                fail!("input {name} is the indirect return buffer");
            }
            if number != at {
                fail!("input {name}, a later register of a struct parameter");
            }
            return Ok(Some((i - shift) as u16));
        }
    }
    // The hidden MethodInfo, or a register a tail call leaves as it
    // was: nothing C# reads.
    if !float && number >= ints {
        return Ok(None);
    }
    fail!("input {name} is no parameter")
}

/// What an incoming stack slot (`offset >= 0`) corresponds to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackParam {
    /// Whole parameter `arg`.
    Whole(u16),
    /// Byte slice at `rel` inside a by-value struct parameter `arg`.
    Part { arg: u16, rel: u64 },
    /// Hidden `MethodInfo*` passed on the stack.
    MethodInfo,
}

/// The IL argument an incoming stack varnode (`offset >= 0`, `size` bytes)
/// holds under the target's calling convention.
pub fn param_of_stack(
    target: &dyn Arch,
    sig: &Signature,
    offset: u64,
    size: u32,
    sret: bool,
) -> R<StackParam> {
    let (slots, shift) = abi_slots(target, sig, sret);
    let (parts, nsaa) = target.stack_parts(&slots);
    for (i, loc) in parts.into_iter().enumerate() {
        if i < shift {
            continue;
        }
        let Some((at, stack_size, rel_base)) = loc else {
            continue;
        };
        let p = &sig.params[i - shift];
        let arg = (i - shift) as u16;
        let struct_by_val = !p.ty.by_ref
            && matches!(
                target.pass(&p.slot),
                abi::Pass::Floats(_) | abi::Pass::Ints(_)
            );
        if struct_by_val || rel_base > 0 {
            if rel_base == 0 && offset == at && size == stack_size {
                return Ok(StackParam::Whole(arg));
            }
            if offset >= at && offset + u64::from(size) <= at + u64::from(stack_size) {
                return Ok(StackParam::Part {
                    arg,
                    rel: rel_base + (offset - at),
                });
            }
        } else if offset == at && size <= 8 {
            return Ok(StackParam::Whole(arg));
        }
    }
    if offset >= nsaa {
        return Ok(StackParam::MethodInfo);
    }
    fail!("a parameter passed on the stack")
}

pub struct Translator<'x, 'e, 'a, 'r> {
    f: &'x Funcdata,
    /// Ops looked at so far, see [`MAX_STEPS`].
    steps: std::cell::Cell<u64>,
    max_steps: u64,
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
    ty_high_progress: HashSet<u32>,
    /// Struct types currently being constructed by [`Self::fill`], preventing
    /// copy-constructor or mutual-constructor recursion.
    fill_stack: Vec<Ty>,
    /// Written varnodes per high variable.
    members: HashMap<u32, Vec<VarnodeId>>,
    /// The variable each varnode belongs to: varnodes a merge or an
    /// indirect effect joins share one, as do the uses of one stack slot.
    classes: HashMap<VarnodeId, u32>,
    /// The type of each stack slot whose address a call takes for a `ref`
    /// or `out` parameter.
    stack_types: HashMap<u64, Ty>,
    /// Values the code checks for null: `(block, check_op, value)`, where
    /// `check_op` is `None` for an end-of-block dropped `Cbranch` null check
    /// and `Some(op)` for an in-block `Helper::NullCheck` call.
    null_checked: Vec<(i32, Option<OpId>, VarnodeId)>,
    /// The receiver a call's null check names, for a call whose receiver
    /// register the caller left unset.
    receivers: HashMap<OpId, VarnodeId>,
    /// Stack-allocated `Il2CppFakeBox<T>` receivers passed to `System.Enum` /
    /// `System.ValueType` / `System.Object` instance calls:
    /// `call_op -> (boxed value type T, payload value varnode, receiver input slot)`.
    fake_boxes: HashMap<OpId, (Ty, VarnodeId, i32)>,
    /// The op being written.
    current: Option<OpId>,
    /// `IsInst` calls whose null result raises: casts.
    castclass: HashSet<OpId>,
    /// Variables tested to be of a class, by the variable, where failing the
    /// test raises NullReferenceException: the code used `x as K` unchecked.
    as_casts: HashMap<u32, u32>,
    /// Blocks ending in an inlined type test whose failure raises
    /// InvalidCastException: (object, Il2CppType index of the class). The
    /// cast is written where the test is, before what follows it runs.
    cast_checks: HashMap<i32, (VarnodeId, u32)>,
    /// Null checks no dereference covers, kept: at the end of these
    /// blocks, and at these outlined `NullCheck` calls.
    null_checks: HashMap<i32, VarnodeId>,
    /// The landing pads that raises of checks folded into a block's end go to.
    raise_pads: HashMap<i32, i32>,
    /// Checks of a block before the `try` they raise in, made where that
    /// starts: that block, by the one whose check it is.
    checks_after: HashMap<i32, i32>,
    null_check_ops: HashMap<OpId, VarnodeId>,
    /// Bounds checks whose raiser was dropped: (block, array, index).
    bounds_checked: Vec<(i32, VarnodeId, VarnodeId, i64)>,
    /// The same for the checks of [`Self::rewritten_bounds_test`], which only
    /// count where nothing after them uses an element of the array.
    rewritten_bounds: Vec<(i32, VarnodeId, VarnodeId, i64)>,
    /// Bounds checks no element access covers, kept at the end of these
    /// blocks: (array, index).
    bounds_checks: HashMap<i32, (VarnodeId, VarnodeId, i64)>,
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
    /// Whole non-settable structs a wide load copied out, by load varnode.
    wide_structs: HashMap<VarnodeId, (u16, Ty)>,
    /// Structs kept on the stack, by their start (uncontested slots).
    struct_slots: std::collections::BTreeMap<u64, Ty>,
    /// Contested stack byte intervals `[start, end)` (signed frame offsets)
    /// where incompatible struct types share stack space across lifetimes.
    contested_ranges: Vec<(i64, i64)>,
    /// Per-op active struct slots for contested stack byte ranges.
    op_struct_slots: HashMap<OpId, std::collections::BTreeMap<u64, Ty>>,
    /// Per-varnode active struct slot for stack varnodes in contested ranges.
    vn_struct_slots: HashMap<VarnodeId, (u64, Ty)>,
    /// The function's alive ops by block, their positions and the blocks'
    /// predecessors, made when first asked for ([`Self::block_ops`]).
    block_ops: std::cell::OnceCell<std::rc::Rc<parts::BlockOps>>,
    /// Contested-range stack varnodes proven to be pure scalar register spills
    /// (never feeding an overlapping struct-slot call or pointer read).
    contested_spills: HashSet<VarnodeId>,
    /// Parts of the record of a `finally`, in contested stack slots, that
    /// nothing left in the method reads.
    unread_records: HashSet<VarnodeId>,
    /// Local index for each `(start, Ty)` struct kept on the stack.
    struct_slot_locals: HashMap<(u64, Ty), u16>,
    /// The local of the struct returned through `x8`.
    result_local: Option<u16>,
    /// Writes that together zero a whole struct kept on the stack: the
    /// first sets it to `default` (Some, with the struct's start and type),
    /// the others do nothing.
    zeroings: HashMap<OpId, Option<(u64, Ty)>>,
    /// Coalesced multi-op writes to non-settable structs (zeroing,
    /// whole-struct copy, or leaf-constructor construction): the last op in
    /// the run emits `Some(...)`, earlier ops in the run emit nothing (`None`).
    struct_writes: HashMap<OpId, Option<coalesce::CoalescedWrite>>,
    /// Stack values to copy where they are made.
    kept_slots: HashSet<VarnodeId>,
    /// The copies made so far of [`Self::kept_slots`].
    kept_slot_locals: HashMap<VarnodeId, u16>,
    /// Values that are what a recovered call returned, and where it is.
    ext_results: HashMap<VarnodeId, u16>,
    /// Of those the ones a merge takes, which are set where the code read
    /// them, with the type the call returns.
    merged_results: HashMap<VarnodeId, Ty>,
    /// The inputs of merges on ways recovered calls closed.
    dead_ways: HashSet<(OpId, i32)>,
    /// Stack values read once their slot may hold others, and the local
    /// nothing sets that is read instead: a body that still reads one is not
    /// used, and the next attempt keeps the value.
    late_slot_locals: HashMap<VarnodeId, u16>,
    /// The op each coalesced write's ops are written at (its last op).
    struct_write_at: HashMap<OpId, OpId>,
    /// While [`Self::find_struct_writes`] runs: the ops of the runs still
    /// open, whose writes are made at their run's last op if it completes.
    open_run_ops: HashSet<OpId>,
    /// Reads of a stack struct taken as unchanged because the only writes
    /// before them were ops of open runs: (that op, the reading op). Each
    /// such run must complete, and be written after the read.
    open_run_reads: Vec<(OpId, OpId)>,
    /// Non-stack varnodes whose only uses were consumed by `struct_writes`
    /// and are no longer read by the coalesced replacement.
    coalesced_dead: HashSet<VarnodeId>,
    /// `Sem::Packed` scalar varnodes that feed a `Sem::Value` `Multiequal` of
    /// the same high variable and must be stored directly into that variable
    /// at their defining op: maps packed varnode -> merged `Multiequal` output.
    packed_merge_stores: HashMap<VarnodeId, VarnodeId>,
    /// Pointers stepping through arrays, by high variable.
    inductions: HashMap<u32, Induction>,
    /// Scaled integer byte-offset inductions (`off = c; off += step`), by high variable.
    int_inductions: HashMap<u32, IntInduction>,
    /// Step varnodes of `int_inductions`, excluded from direct `Addr` substitution.
    int_induction_step_vns: HashSet<VarnodeId>,
    /// Active `int_inductions` that also have non-address integer reads (so
    /// their integer local must still be emitted alongside `counter(h)`).
    int_induction_keep_value: HashSet<u32>,
    /// Scaled induction counters whose `counter++` is deferred to block exit
    /// because an address-consuming op in the same block runs after the step.
    block_end_counter_steps: HashMap<i32, Vec<u32>>,
    /// Varnodes that start (`counter = 0`) or step (`counter++`) one.
    induction_start: HashMap<VarnodeId, u32>,
    induction_step: HashMap<VarnodeId, u32>,
    counters: HashMap<u32, u16>,
    /// Constructor templates, by method (None: not one that fits).
    templates: &'x HashMap<u32, Option<Template>>,
    /// External method templates, by declaring TypeDef.
    ext_templates: &'x HashMap<u32, Vec<ExtTemplate>>,
    /// The registers each indirect call passes its arguments in.
    calls: &'x CallRegisters,
    /// Shared generic code Ghidra has a prototype for.
    shared: &'x HashSet<u64>,
    /// This method's runtime generic context entries (kind, index).
    rgctx: &'x [(i32, u32)],
    /// This method's declaring class's runtime generic context entries (kind, index).
    class_rgctx: &'x [(i32, u32)],
    /// Single-predecessor CFG parent and optional `(cbranch_op, went_true)`
    /// guard for each basic block, used to bound `.rodata` switch tables.
    block_guard: HashMap<BlockId, (BlockId, Option<(OpId, bool)>)>,
    /// The type definition the method belongs to.
    owner: u32,
    /// The method definition being lifted.
    method: u32,
    /// Inlined constructors: the base constructor call to write as `new`.
    plans: HashMap<OpId, (u32, Vec<VarnodeId>)>,
    /// Base constructor calls on `this` that stand for an inlined
    /// constructor of the direct base class: (constructor, arguments).
    base_plans: HashMap<OpId, (u32, Vec<VarnodeId>)>,
    /// Ops a `new` takes the place of.
    dropped: HashSet<OpId>,
    /// Allocation varnodes whose `newobj` has already been emitted.
    constructed: HashSet<VarnodeId>,
    /// `Sem::Uninit` varnodes whose variable has received the constructed object.
    written_uninits: HashSet<VarnodeId>,
    /// ELF `.eh_frame` call sites for this method (empty when no EH handlers).
    eh_sites: &'x [crate::image::EhSite],
    /// Call-site ranges with no landing pad ([`crate::image::EhInfo::unwind_only`]).
    eh_unwind_only: &'x [(u64, u64)],
    /// The code put in place of calls of outlined `finally` blocks.
    splices: Option<&'x super::splice::Splices>,
    /// Validated exception handling plan when `eh_sites` is non-empty.
    eh: Option<eh::EhPlan>,
    /// SSA copy-propagation map: copied varnode -> canonical source varnode.
    copy_alias: HashMap<VarnodeId, VarnodeId>,
    /// Ops skipped at their original block position (copy-propagated or deferred).
    inline_skip: HashSet<OpId>,
    /// Single-use ops deferred for on-demand emission inside their user.
    deferred_ops: HashSet<OpId>,
    /// Merged place-address loads scheduled on CFG edges `(src_block, dst_block)`.
    edge_place_loads: HashMap<(i32, i32), Vec<merged_places::EdgePlaceLoad>>,
    /// Folded stack stores carried on `Multiequal` inputs along `(src_block, dst_block)`.
    edge_stack_stores: HashMap<(i32, i32), Vec<(VarnodeId, VarnodeId)>>,
    /// Edge stack-store `(src, dst, out, val)` entries already materialized inside `src`
    /// by `coalesce_edge_struct_loads` (so `plan_edge_stack_stores` skips them).
    coalesced_edge_stack_stores: HashSet<(i32, i32, VarnodeId, VarnodeId)>,
    /// Canonical `PlaceAddr` `Multiequal` owner for chain-shared locals.
    place_addr_share: HashMap<VarnodeId, VarnodeId>,
    /// Allocated IL local for each canonical `PlaceAddr` `Multiequal`.
    place_addr_locals: HashMap<VarnodeId, u16>,
    /// Output varnode -> deferred op producing it.
    deferred_vn: HashMap<VarnodeId, OpId>,
    /// Deferred ops already emitted (guards against duplicate emission).
    deferred_emitted: HashSet<OpId>,
    /// How many sets of handler values are written (`handler_values.rs`).
    handler_sets_done: usize,
    /// Stack of varnodes currently being emitted inline (leave value on stack).
    inline_targets: Vec<VarnodeId>,
    /// Pre-clobber snapshots for address/index varnodes (`(consumer_op, vn) -> temp local`).
    addr_snaps: HashMap<(OpId, VarnodeId), u16>,
    /// Snapshot copies `(vn, temp_local)` emitted at address-building ops before clobbers.
    addr_snap_ops: HashMap<OpId, Vec<(VarnodeId, u16)>>,
    /// Varnodes captured in `addr_snaps` (pinned against inlining / copy aliasing).
    addr_snap_vns: HashSet<VarnodeId>,
    /// Direct call overrides `(addr, seq_time) -> (replacement_callee, abi_method)`
    /// for recovered inlined calls (e.g. `List<T>.AddWithResize` -> `List<T>.Add`).
    callee_overrides: HashMap<(u64, u32), (Callee, u32)>,
    /// Synthetic zero-argument void instance calls replacing a rewritten op
    /// (e.g. `List<T>.Clear()` replacing the final `_size = 0` / `_version++` store).
    synthetic_calls: HashMap<OpId, (Callee, VarnodeId)>,
    /// Rewritten inlined external API calls (`WrapperCall`, `ThrowGuard`, `GuardedIface`).
    ext_calls: HashMap<OpId, inlined_ext::ExtCall>,
    /// Emitted NaN truth value for each non-deferred float comparison varnode
    /// (`FloatLess`/`FloatLessequal`/`FloatEqual`/`FloatNotequal`), so a later
    /// `Cbranch` whose ARM64 condition disagrees on NaN can re-emit the exact
    /// ordered/unordered comparison instead of reusing the mismatched local.
    float_cmp_nan: HashMap<VarnodeId, bool>,
    /// Optional substituted prototype request for an indirect call re-analysis.
    call_proto_req: &'e mut Vec<CallProtoRequest>,
    /// Classes whose templates a pass had no answer for: asked for together.
    wanted_templates: Vec<u32>,
}

/// Unique key for a `PcodeOp` within a `Funcdata`.
fn op_key(op: &PcodeOp) -> (u64, u32) {
    (op.get_addr().get_offset(), op.get_seq_num().get_time())
}

fn int_ty(size: i32) -> Ty {
    Ty::Primitive(match size {
        1 => kind::U1,
        2 => kind::I2,
        8 => kind::I8,
        _ => kind::I4,
    })
}

pub(super) fn is_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Primitive(k) => matches!(*k, kind::STRING | kind::OBJECT),
        Ty::Def { value_type, .. } | Ty::GenericInst { value_type, .. } => !value_type,
        Ty::SzArray(_) | Ty::Array(..) => true,
        _ => false,
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Stack values an earlier attempt found read after their slot was
    /// written again: each is copied where it is made. By the block and the
    /// place in it of the op that makes them.
    pub fn with_kept_slots(mut self, slots: &HashSet<(i32, usize)>) -> Self {
        if !slots.is_empty() {
            let by_block = super::dump::ops_by_block(self.f);
            self.kept_slots = slots
                .iter()
                .filter_map(|&(b, at)| self.f.op(*by_block.get(&b)?.get(at)?).get_out())
                .collect();
        }
        self
    }

    pub fn with_splices(mut self, splices: &'x super::splice::Splices) -> Self {
        self.splices = Some(splices);
        self
    }

    /// Where the instruction the analysis shows at `address` is.
    fn code_address(&self, address: u64) -> u64 {
        self.splices.map_or(address, |s| s.origin(address))
    }

    /// The call-site ranges with no landing pad of the method.
    pub fn with_unwind_only(mut self, ranges: &'x [(u64, u64)]) -> Self {
        self.eh_unwind_only = ranges;
        self
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new(
        f: &'x Funcdata,
        arch: &'x Architecture,
        e: &'e mut Emitter<'a>,
        rt: &'x Runtime<'r>,
        sig: &'x Signature,
        layout: ClassLayout,
        templates: &'x HashMap<u32, Option<Template>>,
        ext_templates: &'x HashMap<u32, Vec<ExtTemplate>>,
        owner: u32,
        method: u32,
        calls: &'x CallRegisters,
        shared: &'x HashSet<u64>,
        rgctx: &'x [(i32, u32)],
        class_rgctx: &'x [(i32, u32)],
        fixed_calls: &'x HashSet<u64>,
        eh_sites: &'x [crate::image::EhSite],
        call_proto_req: &'e mut Vec<CallProtoRequest>,
    ) -> Self {
        Self {
            f,
            steps: std::cell::Cell::new(0),
            max_steps: std::env::var("FATHOM_LIFT_MAX_STEPS")
                .ok()
                .and_then(|steps| steps.parse().ok())
                .unwrap_or(MAX_STEPS),
            arch,
            e,
            rt,
            sig,
            layout,
            asm: Asm::default(),
            labels: HashMap::default(),
            locals: Vec::new(),
            local_types: HashMap::default(),
            local_of: HashMap::default(),
            arg_of_high: HashMap::default(),
            arg_of_input: HashMap::default(),
            sem_memo: HashMap::default(),
            sem_overrides: HashMap::default(),
            pending: Vec::new(),
            inlined: Vec::new(),
            taken: HashSet::default(),
            op_start: 0,
            pushes: 0,
            ty_memo: HashMap::default(),
            in_progress: HashSet::default(),
            ty_progress: HashSet::default(),
            ty_high_progress: HashSet::default(),
            members: HashMap::default(),
            needed: HashSet::default(),
            snaps: HashMap::default(),
            fixed_calls,
            wide_temps: HashMap::default(),
            wide_structs: HashMap::default(),
            struct_slots: Default::default(),
            contested_ranges: Vec::new(),
            op_struct_slots: HashMap::default(),
            vn_struct_slots: HashMap::default(),
            block_ops: std::cell::OnceCell::new(),
            contested_spills: HashSet::default(),
            unread_records: HashSet::default(),
            struct_slot_locals: HashMap::default(),
            result_local: None,
            zeroings: HashMap::default(),
            struct_writes: HashMap::default(),
            struct_write_at: HashMap::default(),
            kept_slots: HashSet::default(),
            kept_slot_locals: HashMap::default(),
            ext_results: HashMap::default(),
            merged_results: HashMap::default(),
            dead_ways: HashSet::default(),
            late_slot_locals: HashMap::default(),
            open_run_ops: HashSet::default(),
            open_run_reads: Vec::new(),
            coalesced_dead: HashSet::default(),
            packed_merge_stores: HashMap::default(),
            dead_args: HashSet::default(),
            block_guard: HashMap::default(),
            current: None,
            castclass: HashSet::default(),
            as_casts: HashMap::default(),
            cast_checks: HashMap::default(),
            null_checks: HashMap::default(),
            raise_pads: HashMap::default(),
            checks_after: HashMap::default(),
            null_check_ops: HashMap::default(),
            bounds_checked: Vec::new(),
            rewritten_bounds: Vec::new(),
            bounds_checks: HashMap::default(),
            tests: HashMap::default(),
            null_checked: Vec::new(),
            receivers: HashMap::default(),
            fake_boxes: HashMap::default(),
            stack_types: HashMap::default(),
            classes: HashMap::default(),
            inductions: HashMap::default(),
            int_inductions: HashMap::default(),
            int_induction_step_vns: HashSet::default(),
            int_induction_keep_value: HashSet::default(),
            block_end_counter_steps: HashMap::default(),
            induction_start: HashMap::default(),
            induction_step: HashMap::default(),
            counters: HashMap::default(),
            templates,
            ext_templates,
            calls,
            shared,
            rgctx,
            class_rgctx,
            owner,
            method,
            plans: HashMap::default(),
            base_plans: HashMap::default(),
            dropped: HashSet::default(),
            constructed: HashSet::default(),
            written_uninits: HashSet::default(),
            eh_sites,
            eh_unwind_only: &[],
            splices: None,
            eh: None,
            copy_alias: HashMap::default(),
            inline_skip: HashSet::default(),
            deferred_ops: HashSet::default(),
            edge_place_loads: HashMap::default(),
            edge_stack_stores: HashMap::default(),
            coalesced_edge_stack_stores: HashSet::default(),
            place_addr_share: HashMap::default(),
            place_addr_locals: HashMap::default(),
            deferred_vn: HashMap::default(),
            deferred_emitted: HashSet::default(),
            handler_sets_done: 0,
            inline_targets: Vec::new(),
            addr_snaps: HashMap::default(),
            addr_snap_ops: HashMap::default(),
            addr_snap_vns: HashSet::default(),
            callee_overrides: HashMap::default(),
            synthetic_calls: HashMap::default(),
            ext_calls: HashMap::default(),
            fill_stack: Vec::new(),
            float_cmp_nan: HashMap::default(),
            call_proto_req,
            wanted_templates: Vec::new(),
        }
    }

    /// The variable `v` belongs to.
    fn key(&self, v: VarnodeId) -> Option<u32> {
        self.classes.get(&v).copied()
    }

    /// Groups varnodes into variables: SSA webs joined by MULTIEQUAL and
    /// INDIRECT, and each stack slot whose address may be taken as one
    /// variable (another slot only holds what registers had no room for, and
    /// unrelated values at that, some of them alive together). Ghidra's own high variables also merge unrelated values
    /// that share a register, which would give one local several types.
    fn build_classes(&mut self) {
        let f = self.f;
        let mut index: HashMap<VarnodeId, usize> = HashMap::default();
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
        let mut slots: HashMap<(u64, i32), VarnodeId> = HashMap::default();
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
                if n.is_addr_tied() && n.get_space().is_some_and(|s| s.get_name() == "stack") {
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
        self.steps.set(self.steps.get() + 1);
        self.f.op(id)
    }

    /// Fails once the translation has looked at [`MAX_STEPS`] ops.
    fn within_budget(&self) -> R<()> {
        if self.steps.get() > self.max_steps {
            fail!("its values take too long to work out");
        }
        Ok(())
    }

    fn def(&self, v: VarnodeId) -> Option<&'x PcodeOp> {
        self.f.vn(v).get_def().map(|d| self.op(d))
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

    /// Whether `v` is an incoming parameter passed on the stack (`offset >= 0`).
    fn is_stack_input(&self, v: VarnodeId) -> bool {
        let n = self.f.vn(v);
        n.is_input() && self.space(v) == "stack" && (n.get_offset() as i64) >= 0
    }

    /// The incoming stack parameter `v` represents, if `v` is a stack input.
    fn stack_param_of(&self, v: VarnodeId) -> R<Option<StackParam>> {
        if !self.is_stack_input(v) {
            return Ok(None);
        }
        let n = self.f.vn(v);
        Ok(Some(param_of_stack(
            self.rt.arch,
            self.sig,
            n.get_offset(),
            n.get_size() as u32,
            self.returns_indirect(),
        )?))
    }

    /// The stack parameter covering incoming stack byte offset `at`, as
    /// `(arg, rel_offset)`.
    fn stack_param_at(&self, at: u64) -> Option<(u16, u64)> {
        if (at as i64) < 0 {
            return None;
        }
        let (slots, shift) = abi_slots(self.rt.arch, self.sig, self.returns_indirect());
        let (parts, _) = self.rt.arch.stack_parts(&slots);
        for (i, loc) in parts.into_iter().enumerate() {
            if i < shift {
                continue;
            }
            let Some((start, size, rel_base)) = loc else {
                continue;
            };
            if at >= start && at < start + u64::from(size.max(1)) {
                return Some(((i - shift) as u16, rel_base + (at - start)));
            }
        }
        None
    }

    /// Whether this method returns a struct through memory its caller
    /// passes in `x8` (AAPCS64) or `r0` (AAPCS32).
    fn returns_indirect(&self) -> bool {
        let ret = super::slot(&self.rt.layouts, &self.sig.ret);
        self.rt.arch.return_pass(&ret) == abi::Pass::Indirect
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
        let sret = self.returns_indirect();
        let found = if self.is_stack_input(v) {
            let n = self.f.vn(v);
            match param_of_stack(
                self.rt.arch,
                self.sig,
                n.get_offset(),
                n.get_size() as u32,
                sret,
            )? {
                StackParam::Whole(a) => Some(a),
                StackParam::MethodInfo => None,
                StackParam::Part { .. } => fail!("a parameter passed on the stack"),
            }
        } else {
            let name = self.register(v).ok_or("an input that is not a register")?;
            match param_of_register(self.rt.arch, self.sig, &name, sret) {
                Ok(found) => found,
                // A float register no parameter is in: first fix the
                // prototypes of indirect calls, whose struct results
                // Ghidra may have cut short.
                Err(e) if self.rt.arch.is_float_register(&name) => {
                    self.request_unfixed_call_proto()?;
                    return Err(e);
                }
                Err(e) => return Err(e),
            }
        };

        self.arg_of_input.insert(v, found);
        Ok(found)
    }

    // ---- semantics -------------------------------------------------------

    // ---- types -----------------------------------------------------------

    // ---- members ---------------------------------------------------------

    // ---- calls -----------------------------------------------------------

    // ---- locals and loads -----------------------------------------------

    // ---- blocks ----------------------------------------------------------
}

#[derive(Clone, Copy, PartialEq, Eq)]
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

#[derive(Clone)]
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
