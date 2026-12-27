//! What the lifter needs to know about the target processor: how calls
//! pass values (the calling convention), what registers are called, and
//! the few machine code shapes it reads directly (call targets, thin
//! wrappers, small getters, runtime helpers). Everything else goes through
//! Ghidra's p-code. [`Arm64`] is the only target so far.

use super::abi::{self, Pass};
use super::ghidra::Slot;
use crate::image::Image;
use fathom_cil::det::HashMap;

/// A target processor.
pub trait Arch: Sync {
    /// Pointer width in bytes (8 for ARM64, 4 for ARM32).
    fn pointer_size(&self) -> u32 {
        8
    }

    /// How a parameter value of slot `s` travels in a call.
    fn pass(&self, s: &Slot) -> Pass;

    /// How a return value of slot `s` travels in a call.
    fn return_pass(&self, s: &Slot) -> Pass {
        self.pass(s)
    }

    /// Whether an indirect struct return address consumes the first argument
    /// register (`r0` on AAPCS32, shifting parameters), as opposed to using a
    /// dedicated register (`x8` on AAPCS64).
    fn sret_in_arg0(&self) -> bool {
        false
    }

    /// The first register of each parameter, as (float, number), or None
    /// for one passed on the stack.
    fn assign(&self, params: &[Slot]) -> Vec<Option<(bool, u32)>>;

    /// The incoming stack `(offset, byte_size)` of each stack-passed
    /// parameter, plus the next stack offset (`NSAA`).
    fn stack_offsets(&self, params: &[Slot]) -> (Vec<Option<(u64, u32)>>, u64);

    /// Incoming stack slices `(stack_offset, stack_bytes, rel_offset_in_param)`
    /// for each parameter that has bytes on the stack (including composites
    /// split across registers and stack on AAPCS32), plus `NSAA`.
    fn stack_parts(&self, params: &[Slot]) -> (Vec<Option<(u64, u32, u64)>>, u64) {
        let (offs, nsaa) = self.stack_offsets(params);
        (
            offs.into_iter()
                .map(|o| o.map(|(at, sz)| (at, sz, 0)))
                .collect(),
            nsaa,
        )
    }

    /// An argument register Ghidra names `name`: (float, number), or None.
    fn argument_register(&self, name: &str) -> Option<(bool, u32)>;

    /// Any register's (float or vector, number) by its name's shape, or
    /// None when the name has no number.
    fn register_class(&self, name: &str) -> Option<(bool, u32)>;

    /// Whether a register holds a scalar float (single or double).
    fn is_float_register(&self, name: &str) -> bool;

    /// The stack pointer's name.
    fn stack_pointer(&self) -> &'static str;

    /// The register a caller passes the memory for a struct result in.
    fn result_address_register(&self) -> &'static str;

    /// First scalar argument register name (`x0` / `r0`).
    fn first_arg_register(&self) -> &'static str {
        "x0"
    }

    /// Second scalar argument register name (`x1` / `r1`).
    fn second_arg_register(&self) -> &'static str {
        "x1"
    }

    /// The call targets in the code from `address` to `end`, with tail
    /// branches out of it: (targets, tail branch sites).
    fn calls(&self, image: &Image, address: u64, end: u64) -> (Vec<u64>, Vec<u64>);

    /// Like [`Self::calls`], with explicit Thumb mode for ARM32 targets.
    fn calls_in_mode(
        &self,
        image: &Image,
        address: u64,
        end: u64,
        _thumb: bool,
    ) -> (Vec<u64>, Vec<u64>) {
        self.calls(image, address, end)
    }

    /// The direct calls in the code from `address` to `end`: (where, target).
    fn call_sites(&self, _image: &Image, _address: u64, _end: u64) -> Vec<(u64, u64)> {
        Vec::new()
    }

    /// Whether the code from `address` to `end` reads the first word of what
    /// its first argument points at and tests it against zero right away.
    fn tests_first_word_of_argument(&self, _image: &Image, _address: u64, _end: u64) -> bool {
        false
    }

    /// The code of the function at `address` that puts the stack pointer and
    /// every register it saved back and returns, `None` when it is not one
    /// run of instructions.
    fn epilogue(&self, _image: &Image, _address: u64, _end: u64) -> Option<(u64, u64)> {
        None
    }

    /// Where a thin wrapper (a jump, or a frame around one call) leads.
    fn unwrap(&self, image: &Image, address: u64) -> u64;

    /// The write barrier behind `il2cpp_gc_wbarrier_set_field`, which may
    /// store the value itself and jump to it.
    fn barrier(&self, image: &Image, export: u64) -> u64 {
        self.unwrap(image, export)
    }

    /// The global a function returns the first word of.
    fn global_read(&self, image: &Image, address: u64) -> Option<u64>;

    /// Whether the code at `address` is `Object::IsInst`, given the
    /// address of `Class::IsAssignableFrom`.
    fn is_isinst(&self, image: &Image, address: u64, assignable: u64) -> bool;

    /// Whether the code at `address` is `MetadataCache::InitializeRuntimeMetadata`
    /// (v27+) or `MetadataCache::InitializeMethodMetadata` (`pre_v27`).
    fn is_metadata_init(&self, image: &Image, address: u64, pre_v27: bool) -> bool;

    /// Whether `address` is the void `il2cpp_codegen_initialize_runtime_metadata`
    /// wrapper (`str x30; bl ...; dmb ish; ldr x30; ret`), as opposed to the
    /// inline variant that tail-branches and returns the resolved pointer in `x0`.
    fn is_void_metadata_init_wrapper(&self, image: &Image, address: u64) -> bool;

    /// Whether the code at `address` is `il2cpp_codegen_initialize_method_rgctx`
    /// or `InitMethodRgctx` (loads `[x0, #0x38]` or `[x0, #0x30]`, `dmb`, `cbnz`).
    fn is_method_rgctx_init(&self, image: &Image, address: u64) -> bool;

    /// Whether the code at `address` is `il2cpp_codegen_class_init(Il2CppClass*) -> Il2CppClass*`
    /// (saves `x0`, calls class init, raises via `raise` on init exception, returns `x0`).
    fn is_class_init_return(&self, image: &Image, address: u64, raise: u64) -> bool;

    /// Whether the code at `address` is an outlined null check: returns
    /// immediately when `x0 != 0` and branches to a raiser satisfying
    /// `is_raiser` when `x0 == 0`.
    fn is_null_check(&self, image: &Image, address: u64, is_raiser: &dyn Fn(u64) -> bool) -> bool;

    /// Whether the code at `address` is `il2cpp_codegen_memory_barrier()` (`dmb ...; ret`).
    fn is_memory_barrier(&self, _image: &Image, _address: u64) -> bool {
        false
    }

    /// Whether the code at `address` is
    /// `il2cpp_codegen_get_instance_field_data_pointer(void* instance, FieldInfo* field)`:
    /// the instance plus the field's offset, less the object header when the
    /// field's class is a value type.
    fn is_field_address(&self, _image: &Image, _address: u64) -> bool {
        false
    }

    /// Whether the code at `address` is `il2cpp_codegen_array_element_type_check(arr, val)`:
    /// returns immediately when `val == null`, loads `arr->klass->element_class`,
    /// calls `IsInst(val, element_class)`, and raises `ArrayTypeMismatchException` on null.
    fn is_array_element_type_check(
        &self,
        _image: &Image,
        _address: u64,
        _is_isinst: &dyn Fn(u64) -> bool,
        _is_mismatch: &dyn Fn(u64) -> bool,
    ) -> bool {
        false
    }

    /// Whether the code at `address` is an outlined `Array::SetAt(arr, idx, val)`:
    /// unsigned bounds-check against `[x0, #0x18]` raising `IndexOutOfRangeException`,
    /// stores `x2` to `[x0 + x1*8 + #0x20]`, and tail-branches/calls `WriteBarrier`.
    fn is_array_set_at(
        &self,
        _image: &Image,
        _address: u64,
        _is_write_barrier: &dyn Fn(u64) -> bool,
        _is_oob: &dyn Fn(u64) -> bool,
    ) -> bool {
        false
    }

    /// Whether the code at `address` is a statically-linked `_Unwind_Resume`:
    /// never returns, references the `"_Unwind_Resume"` diagnostic string, and
    /// ends by calling `abort`.
    fn is_unwind_resume(
        &self,
        _image: &Image,
        _address: u64,
        _is_abort: &dyn Fn(u64) -> bool,
    ) -> bool {
        false
    }

    /// Whether the code at `address` is a pure identity pass-through returning
    /// its first scalar argument unchanged (e.g. `LayerMask.op_Implicit(int)`
    /// compiled to a single `ret`).
    fn is_identity_ret(&self, _image: &Image, _address: u64) -> bool {
        false
    }

    /// The target of the call instruction at `address`, if it is one.
    fn call_at(&self, image: &Image, address: u64) -> Option<u64>;

    /// Every call or branch instruction in `[start, end)` whose target is
    /// `target`.
    fn branches_to(&self, image: &Image, start: u64, end: u64, target: u64) -> Vec<u64>;

    /// Whether the code at `address` is Clang's `__clang_call_terminate`
    /// stub (a short sequence calling `__cxa_begin_catch` then `std::terminate`).
    fn is_clang_terminate(
        &self,
        image: &Image,
        address: u64,
        is_begin_catch: &dyn Fn(u64) -> bool,
        is_terminate: &dyn Fn(u64) -> bool,
    ) -> bool;

    /// What a leaf struct constructor stores into `*x0`: `(offset, size, source)`
    /// sorted by offset, when every store comes from an argument register (or
    /// bytes loaded from a `by_ref`/`in` parameter pointer) or a compile-time
    /// constant. Allows GC write-barrier calls/tail-branches recognised by
    /// `is_write_barrier`.
    fn struct_ctor_stores(
        &self,
        image: &Image,
        address: u64,
        is_write_barrier: &dyn Fn(u64) -> bool,
    ) -> Option<Vec<(i64, i32, CtorSource)>>;

    /// The `Runtime::GetGenericVirtualMethod` target that
    /// `Object::GetVirtualMethod` (at `start`) tail-branches to.
    fn generic_virtual_method(&self, image: &Image, start: u64) -> Option<u64>;

    /// The `GetInterfaceInvokeDataFromVTableSlowPath` target called inside
    /// `Object::GetVirtualMethod` (at `start`).
    fn interface_slow_path(&self, image: &Image, start: u64) -> Option<u64>;

    /// The first direct call target (`bl`) near the start of `address`.
    fn first_call(&self, image: &Image, address: u64) -> Option<u64>;

    /// Whether the code at `address` is a 64-bit atomic compare-exchange
    /// helper `(location, value, comparand) -> prev`, given the outline
    /// `__aarch64_cas8_acq_rel` helper address if known.
    fn is_compare_exchange64(&self, image: &Image, address: u64, cas8: Option<u64>) -> bool;

    /// What a getter whose whole code reads its result from the object or
    /// struct its first argument points to leaves in the argument
    /// registers: (float register, register number, offset, size), sorted.
    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>>;

    /// The part of the object or struct its first argument points to that a
    /// getter whose whole code copies it to the caller's memory returns:
    /// (offset, size).
    fn getter_copies(
        &self,
        _image: &Image,
        _address: u64,
        _is_memcpy: &dyn Fn(u64) -> bool,
    ) -> Option<(i64, i64)> {
        None
    }

    /// What a setter whose whole code stores its value arguments into the
    /// object or struct the first argument points to stores: (float
    /// register, register number, offset, size) for each, sorted. Allows GC
    /// write-barrier calls/tail-branches recognised by `is_write_barrier`.
    fn setter_stores(
        &self,
        image: &Image,
        address: u64,
        is_write_barrier: &dyn Fn(u64) -> bool,
    ) -> Option<Vec<(bool, u32, i64, i32)>>;

    /// A static getter: code that may first initialise its metadata and
    /// its class, then reads its result from a class's static fields
    /// (`statics` into `Il2CppClass`). `follow` gives the usage variable a
    /// global points to, when it is a pointer to one.
    fn static_getter(
        &self,
        image: &Image,
        address: u64,
        statics: i64,
        follow: &dyn Fn(u64) -> Option<u64>,
    ) -> Option<StaticGetter>;

    /// The strings a short function loads the addresses of, and the
    /// functions it calls or jumps to (a raiser's call chain).
    fn raiser_scan<'i>(&self, image: &Image<'i>, address: u64) -> (Vec<&'i str>, Vec<u64>);

    /// The vtable offset `il2cpp_object_get_virtual_method` (at `start`)
    /// indexes `Il2CppClass` with.
    fn vtable_offset(&self, image: &Image, start: u64) -> Option<i64>;

    /// The static fields offset `il2cpp_class_get_static_field_data` (at
    /// `address`) reads.
    fn static_fields_offset(&self, image: &Image, address: u64) -> Option<i64>;

    /// Whether `[start, end)` can be code: not when it has an instruction no
    /// build of the runtime uses (PairIP encrypts parts of the library).
    fn readable(&self, _image: &Image, _start: u64, _end: u64) -> bool {
        true
    }

    /// Whether code from `target` to `end` can leave other than by its
    /// last call: a return, or a jump or indirect jump out.
    fn leaves(&self, image: &Image, target: u64, end: u64) -> bool;

    /// The function the last instruction before `end` calls, if it is a
    /// call.
    fn last_call(&self, image: &Image, end: u64) -> Option<u64>;

    /// Restores single-instruction linker erratum veneers (such as
    /// Cortex-A53 erratum 843419) back into `bytes` so bounded analysis
    /// stays inside each function.
    fn unpatch_veneers(&self, _image: &Image, _bytes: &mut [u8]) {}

    /// Rewrites instructions of `bytes` that Ghidra's processor description
    /// gets wrong as equal ones it gets right.
    fn respell_instructions(&self, _image: &Image, _bytes: &mut [u8]) {}

    /// Whether the code at `address` is an outlined `ClassInit` guard:
    /// loads a 32-bit flag from `x0`, returns when non-zero, and calls/tail-branches
    /// to `is_class_init` when zero.
    fn is_class_init_guard(
        &self,
        _image: &Image,
        _address: u64,
        _is_class_init: &dyn Fn(u64) -> bool,
    ) -> bool {
        false
    }

    /// Decodes a float-rounding or float-to-int instruction at `address`.
    /// Ghidra's AArch64 SLEIGH lowers every `frint*` and `fcvt*` to
    /// `OpCode::FloatTrunc`; reading the instruction word recovers the
    /// rounding mode and whether the result stays floating-point or converts
    /// to an integer.
    fn float_op(&self, _image: &Image, _address: u64) -> Option<FloatOp> {
        None
    }

    /// Decodes an instruction at `address` that tests or produces a
    /// floating-point comparison (`B.cond`, `CSET`/`CSETM`, `FCSEL`/`CSEL`/
    /// `CSINC`/`CSINV`/`CSNEG`, `FCMP`/`FCMPE`, `FMAX*`/`FMIN*`, `FCCMP*`),
    /// preserving the exact NaN (unordered) behavior of the machine condition.
    fn float_cond_instr(&self, _image: &Image, _address: u64) -> Option<FloatCondInstr> {
        None
    }

    /// Starting after an `FCMP`/`FCMPE` at `fcmp_addr`, finds the unique
    /// `CSET`/`CSETM` instruction that consumes its NZCV flags before any
    /// branch, call, return, or flag-modifying instruction. Returns
    /// `(cset_addr, nan_true)`.
    fn next_cset_after_fcmp(&self, _image: &Image, _fcmp_addr: u64) -> Option<(u64, bool)> {
        None
    }

    /// The condition codes that may be what a float comparison Ghidra has at
    /// `address` stands for: the instruction's own, and those of the
    /// instructions after a compare that read its flags.
    fn float_flag_conds(&self, _image: &Image, _address: u64) -> Vec<u8> {
        Vec::new()
    }

    /// What `below < above` (`<=` when not `strict`) is for NaNs when Ghidra
    /// has it at `address`, after the compare it comes from: the compare
    /// before `address` of these float registers whose flags are read so.
    /// A side that is not in a register is `None`.
    fn moved_float_order_nan(
        &self,
        _image: &Image,
        _address: u64,
        _below: Option<u32>,
        _above: Option<u32>,
        _strict: bool,
    ) -> Option<bool> {
        None
    }
}

/// Where one stored field of a leaf struct constructor comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CtorSource {
    /// Parameter register (`float`, register index `0..8`).
    Param(bool, u32),
    /// Bytes loaded from `[xR + offset]` of a `by_ref` (`in`) parameter pointer.
    ParamDeref(u32, i64),
    /// Compile-time constant bit pattern.
    Const(u64),
}

/// Rounding mode of a float-to-float or float-to-int rounding instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatRoundKind {
    /// Round toward +infinity (`Math.Ceiling`).
    Ceil,
    /// Round toward -infinity (`Math.Floor`).
    Floor,
    /// Round toward zero (`Math.Truncate` / `(int)x`).
    Trunc,
    /// Round to nearest, ties to even (`Math.Round(double)`).
    NearestEven,
    /// Round to nearest, ties away from zero (`Math.Round(double, MidpointRounding.AwayFromZero)`).
    NearestAway,
}

/// Decoded float rounding / float-to-int conversion instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatOp {
    /// Float-to-float rounding (`frint*`): `single` selects `float` vs `double`.
    FloatToFloat { kind: FloatRoundKind, single: bool },
    /// Float-to-int conversion (`fcvt*`): `unsigned` selects unsigned vs signed,
    /// `wide` selects 64-bit vs 32-bit integer.
    FloatToInt {
        kind: FloatRoundKind,
        unsigned: bool,
        wide: bool,
    },
}

/// Decoded machine instruction that tests or produces a floating-point
/// comparison, with the exact NaN (unordered) truth value of its condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatCondInstr {
    /// Conditional branch (`B.cond target`): jumps to `target` when its
    /// condition holds (`nan_true` on NaN), otherwise falls through to `addr + 4`.
    Branch { target: u64, nan_true: bool },
    /// `CSET`/`CSETM` (`CSINC`/`CSINV Rd, wzr/xzr, wzr/xzr, invert(cond)`):
    /// produces a nonzero result iff the aliased condition holds (`nan_true`
    /// on NaN).
    Cset { nan_true: bool },
    /// Conditional select (`FCSEL` or `CSEL`/`CSINC`/`CSINV`/`CSNEG`): selects
    /// `Rn` when its condition holds (`nan_true` on NaN) and `Rm` otherwise.
    Select { nan_true: bool },
    /// `FCMP` / `FCMPE`: sets NZCV flags consumed by a later conditional op.
    Compare,
    /// `FMAX`/`FMIN`/`FMAXNM`/`FMINNM`: `is_nm` is true for the number-preferring
    /// variants (`FMAXNM`/`FMINNM`), which return the non-NaN operand when one
    /// operand is NaN.
    MinMax { is_max: bool, is_nm: bool },
    /// `FCCMP` / `FCCMPE`: conditional floating-point compare.
    CondCompare { nan_true: bool, nzcv: u8 },
}

/// What [`Arch::static_getter`] finds.
#[derive(Debug)]
pub struct StaticGetter {
    /// The usage variable of the class whose static fields it reads.
    pub class: u64,
    /// What it leaves in the argument registers: (float register,
    /// register number, offset into the static fields, size), sorted.
    pub loads: Vec<(bool, u32, i64, i32)>,
    /// What it copies to the caller's memory instead: (offset into the
    /// static fields, size).
    pub copied: Option<(i64, i64)>,
    /// The functions it calls on the way, each with the usage variable
    /// its first argument is about and whether that argument is the
    /// class (else the variable's address).
    pub calls: Vec<(u64, u64, bool)>,
}

/// A value [`Arch::static_getter`] follows through registers.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Symbol {
    /// An address in the image.
    Const(u64),
    /// The address of a usage variable.
    Variable(u64),
    /// The class a usage variable holds once initialised.
    Class(u64),
    /// That class's static fields.
    Statics(u64),
    /// What was read from them: (variable, offset, size).
    Field(u64, i64, i32),
    /// The address the caller wants the result at.
    Result,
}

/// The one range of memory `parts` copies to the start of the result, each
/// (offset in the result, offset copied from, size): (offset, size).
fn whole_copy(mut parts: Vec<(i64, i64, i64)>) -> Option<(i64, i64)> {
    parts.sort_unstable();
    let from = parts.first()?.1;
    let mut end = 0;
    for (to, at, size) in parts {
        if to != end || at != from + to {
            return None;
        }
        end += size;
    }
    Some((from, end))
}

/// A load or store of one or two registers at a constant offset, without
/// write-back: (load, float register, registers, offset, size of each).
fn plain_access(word: u32) -> Option<(bool, bool, Vec<u32>, i64, i32)> {
    let float = (word >> 26) & 1 == 1;
    let rt = word & 0x1f;
    // ldp and stp, signed offset.
    if word & 0x3b80_0000 == 0x2900_0000 {
        let size = match (word >> 30, float) {
            (2, false) | (1, true) => 8,
            (0, _) => 4,
            (2, true) => 16,
            _ => return None,
        };
        let offset = i64::from((((word >> 15) & 0x7f) as i32) << 25 >> 25);
        let rt2 = (word >> 10) & 0x1f;
        let load = (word >> 22) & 1 == 1;
        return Some((load, float, vec![rt, rt2], offset * i64::from(size), size));
    }
    // ldr, ldur, str and stur; a load that extends its sign is not plain.
    let unsigned = word & 0x3b00_0000 == 0x3900_0000;
    let unscaled = word & 0x3b20_0c00 == 0x3800_0000;
    if !unsigned && !unscaled {
        return None;
    }
    let size = match (word >> 30, float, (word >> 23) & 1) {
        (0, true, 1) => 16,
        (scale, _, 0) => 1i32 << scale,
        _ => return None,
    };
    let offset = if unsigned {
        i64::from((word >> 10) & 0xfff) * i64::from(size)
    } else {
        i64::from((((word >> 12) & 0x1ff) as i32) << 23 >> 23)
    };
    Some(((word >> 22) & 1 == 1, float, vec![rt], offset, size))
}

/// Whether an ARM64 instruction writes memory.
fn is_store(w: u32) -> bool {
    w & 0x0a40_0000 == 0x0800_0000
}

/// The word at `address` when it is code.
fn code_word(image: &Image, address: u64) -> Option<u32> {
    image
        .is_code(address)
        .then(|| image.u32_at(address))
        .flatten()
}

/// The first run of instructions of a function that puts back every register
/// it saved, and the stack pointer, and returns.
fn epilogue_of(words: &[u32]) -> Option<(usize, usize)> {
    const RET: u32 = 0xd65f_03c0;
    // What a load or store of one or two 64-bit registers through `sp`
    // moves: bit n for `xN`, bit 32 + n for `dN`.
    let moved = |w: u32, load: bool| -> Option<u64> {
        if w >> 5 & 0x1f != 31 || (w & 1 << 22 != 0) != load {
            return None;
        }
        let vector = if w & 1 << 26 != 0 { 32 } else { 0 };
        let first = 1u64 << ((w & 0x1f) + vector);
        let second = 1u64 << ((w >> 10 & 0x1f) + vector);
        // `ldp`/`stp`: at an offset, or writing `sp` back.
        if matches!(w >> 22 & 0x3f9, 0x2a0 | 0x2a1 | 0x1b0 | 0x1b1) {
            return Some(first | second);
        }
        // `ldr`/`str`, the same.
        let one = match w >> 22 & 0x3ef {
            0x3e4 | 0x3e5 => true,
            0x3e0 | 0x3e1 => w >> 21 & 1 == 0 && w >> 10 & 1 == 1,
            _ => false,
        };
        one.then_some(first)
    };
    let adds_to_sp = |w: u32| w & 0xff80_03ff == 0x9100_03ff;
    // What a function has to put back: x19-x30 and d8-d15.
    let kept = 0x7ff8_0000u64 | 0xff00 << 32;
    let saved = words
        .iter()
        .take_while(|&&w| !is_bl(w))
        .filter_map(|&w| moved(w, false))
        .fold(0, |a, b| a | b)
        & kept;
    words.iter().enumerate().find_map(|(ret, &w)| {
        if w != RET {
            return None;
        }
        let (mut start, mut restored) = (ret, 0u64);
        while start > 0 {
            let w = words[start - 1];
            match moved(w, true) {
                Some(registers) => restored |= registers,
                None if adds_to_sp(w) => {}
                None => break,
            }
            start -= 1;
        }
        (saved & !restored == 0).then_some((start, ret + 1))
    })
}

/// `bti` landing pads and the return address signing `-mbranch-protection`
/// adds (`paciasp` / `autiasp`, or the B key's). They compute nothing the
/// code around them reads.
fn is_protection_hint(word: u32) -> bool {
    matches!(
        word,
        0xd503_241f
            | 0xd503_245f
            | 0xd503_249f
            | 0xd503_24df
            | 0xd503_233f
            | 0xd503_237f
            | 0xd503_23bf
            | 0xd503_23ff
    )
}

/// The first address from `address` on that is not a branch protection hint.
fn skip_hints(image: &Image, mut address: u64) -> u64 {
    while code_word(image, address).is_some_and(is_protection_hint) {
        address += 4;
    }
    address
}

/// The target of `b imm26` or `bl imm26`.
fn branch_target(word: u32, at: u64) -> u64 {
    let offset = ((word & 0x03ff_ffff) as i64) << 38 >> 36;
    at.wrapping_add_signed(offset)
}

fn is_b(word: u32) -> bool {
    word & 0xfc00_0000 == 0x1400_0000
}

fn is_bl(word: u32) -> bool {
    word & 0xfc00_0000 == 0x9400_0000
}

/// AArch64 under AAPCS64 (Android, iOS and macOS on Apple silicon).
pub struct Arm64;

impl Arch for Arm64 {
    fn pass(&self, s: &Slot) -> Pass {
        abi::pass(s)
    }

    fn assign(&self, params: &[Slot]) -> Vec<Option<(bool, u32)>> {
        abi::assign(params)
    }

    fn stack_offsets(&self, params: &[Slot]) -> (Vec<Option<(u64, u32)>>, u64) {
        abi::stack_offsets(params)
    }

    fn argument_register(&self, name: &str) -> Option<(bool, u32)> {
        let float = match name.as_bytes().first() {
            Some(b'x' | b'w') => false,
            Some(b's' | b'd' | b'q' | b'v' | b'h') => true,
            _ => return None,
        };
        Some((float, name[1..].parse().ok()?))
    }

    fn register_class(&self, name: &str) -> Option<(bool, u32)> {
        let float = matches!(
            name.as_bytes().first(),
            Some(b's' | b'd' | b'q' | b'v' | b'h')
        );
        Some((float, name.get(1..)?.parse().ok()?))
    }

    fn is_float_register(&self, name: &str) -> bool {
        matches!(name.as_bytes().first(), Some(b's' | b'd'))
    }

    fn stack_pointer(&self) -> &'static str {
        "sp"
    }

    fn result_address_register(&self) -> &'static str {
        "x8"
    }

    /// The call targets in the code from `address` to `end`, with tail
    /// branches out of it: (targets, tail branch sites).
    fn calls(&self, image: &Image, address: u64, end: u64) -> (Vec<u64>, Vec<u64>) {
        let mut targets = Vec::new();
        let mut tails = Vec::new();
        let mut at = address;
        while at < end {
            if let Some(word) = code_word(image, at) {
                if is_bl(word) {
                    targets.push(branch_target(word, at));
                } else if is_b(word) {
                    let target = branch_target(word, at);
                    if !(address..end).contains(&target) {
                        // A Cortex-A53 erratum 843419 veneer runs one
                        // instruction and branches straight back to `at + 4`.
                        let veneer = code_word(image, target + 4)
                            .is_some_and(|w| is_b(w) && branch_target(w, target + 4) == at + 4);
                        if !veneer {
                            targets.push(target);
                            tails.push(at);
                        }
                    }
                } else if word & 0xffff_fc1f == 0xd61f_0000 && at > address {
                    // `br xN` after the frame is torn down: an indirect tail call.
                    let previous = code_word(image, at - 4).unwrap_or(0);
                    if previous & 0xffc0_0000 == 0xa8c0_0000 || previous == 0xf841_07fe {
                        tails.push(at);
                    }
                }
            }
            at += 4;
        }
        (targets, tails)
    }

    fn call_sites(&self, image: &Image, address: u64, end: u64) -> Vec<(u64, u64)> {
        (address..end)
            .step_by(4)
            .filter_map(|at| {
                let word = code_word(image, at)?;
                is_bl(word).then(|| (at, branch_target(word, at)))
            })
            .collect()
    }

    fn tests_first_word_of_argument(&self, image: &Image, address: u64, end: u64) -> bool {
        // The registers that hold the argument.
        let mut holds = vec![0u32];
        for at in (address..end).step_by(4) {
            let Some(word) = code_word(image, at) else {
                return false;
            };
            // `mov xD, x0`
            if word & 0xffff_ffe0 == 0xaa00_03e0 && at < address + 0x40 {
                holds.push(word & 0x1f);
            }
            // `ldr xT, [xN]`, then `cbz`/`cbnz xT`
            if word & 0xffff_fc00 == 0xf940_0000 && holds.contains(&(word >> 5 & 0x1f)) {
                let read = word & 0x1f;
                let tested = (1..=3).any(|k| {
                    code_word(image, at + 4 * k)
                        .is_some_and(|w| w & 0xfe00_0000 == 0xb400_0000 && w & 0x1f == read)
                });
                if tested {
                    return true;
                }
            }
        }
        false
    }

    fn epilogue(&self, image: &Image, address: u64, end: u64) -> Option<(u64, u64)> {
        let words: Vec<u32> = (address..end)
            .step_by(4)
            .map(|at| code_word(image, at))
            .collect::<Option<_>>()?;
        let (start, end) = epilogue_of(&words)?;
        Some((address + 4 * start as u64, address + 4 * end as u64))
    }

    /// Follows thin wrappers: `b X`, or `str x30, [sp, #-16]!` with at
    /// most two plain instructions (argument setup) before `bl X`.
    fn barrier(&self, image: &Image, export: u64) -> u64 {
        let mut inner = self.unwrap(image, export);
        for k in 0..2 {
            let at = inner + 4 * k;
            match code_word(image, at) {
                Some(w) if is_store(w) && w != 0xf81f_0ffe => {
                    if code_word(image, at + 4).is_some_and(is_b) {
                        inner = self.unwrap(image, at + 4);
                    }
                    break;
                }
                _ => {}
            }
        }
        inner
    }

    fn unwrap(&self, image: &Image, mut address: u64) -> u64 {
        'outer: for _ in 0..4 {
            let entry = skip_hints(image, address);
            let Some(first) = code_word(image, entry) else {
                break;
            };
            if is_b(first) {
                address = branch_target(first, entry);
                continue;
            }
            // `mov w1, w1; b X` and the like: argument fixes, then a jump.
            for k in 1..=2u64 {
                let Some(word) = code_word(image, entry + 4 * k) else {
                    break;
                };
                if is_b(word) {
                    let plain = (0..k).all(|j| {
                        code_word(image, entry + 4 * j).is_some_and(|w| {
                            w & 0x7c00_0000 != 0x1400_0000
                                && w & 0xfe00_0000 != 0xd600_0000
                                && w != 0xf81f_0ffe
                                // A store is work of the function's own.
                                && !is_store(w)
                        })
                    });
                    if plain {
                        address = branch_target(word, entry + 4 * k);
                        continue 'outer;
                    }
                    break;
                }
            }
            if first == 0xf81f_0ffe {
                for k in 1..=3u64 {
                    let at = entry + 4 * k;
                    let Some(word) = code_word(image, at) else {
                        break 'outer;
                    };
                    if is_bl(word) {
                        // A second call right after (such as `__clang_call_terminate`
                        // calling `__cxa_begin_catch` then `std::terminate`) is not a
                        // thin wrapper around the first call.
                        if code_word(image, at + 4).is_some_and(is_bl) {
                            break 'outer;
                        }
                        address = branch_target(word, at);
                        continue 'outer;
                    }
                    // Any branch or return ends the wrapper shape.
                    if word & 0x7c00_0000 == 0x1400_0000 || word & 0xfe00_0000 == 0xd600_0000 {
                        break 'outer;
                    }
                }
            }
            // Frame-pointer wrapper (older NDK/Clang builds):
            // `stp x29, x30, [sp, #-16]!; [mov x29, sp]; [arg setup]; bl X`
            // followed immediately by `[dmb]; ldp x29, x30, [sp], #16; ret`, or
            // ending at `bl X` for a noreturn wrapper (`il2cpp_raise_exception`
            // / `il2cpp_codegen_raise_exception`).
            if first == 0xa9bf_7bfd {
                for k in 1..=3u64 {
                    let at = entry + 4 * k;
                    let Some(word) = code_word(image, at) else {
                        break 'outer;
                    };
                    if is_bl(word) {
                        let next = code_word(image, at + 4);
                        let returns_at =
                            |at: u64| code_word(image, skip_hints(image, at)) == Some(0xd65f_03c0);
                        let returns = next == Some(0xa8c1_7bfd) && returns_at(at + 8);
                        let barrier_returns = next.is_some_and(|w| w & 0xffff_f0ff == 0xd503_30bf)
                            && code_word(image, at + 8) == Some(0xa8c1_7bfd)
                            && returns_at(at + 12);
                        let noreturn_end = !next.is_some_and(is_bl)
                            && (next.is_some_and(is_b)
                                || image
                                    .eh_info(address)
                                    .is_some_and(|e| e.pc_begin == address && e.pc_end == at + 4));
                        if returns || barrier_returns || noreturn_end {
                            address = branch_target(word, at);
                            continue 'outer;
                        }
                        break 'outer;
                    }
                    if word & 0x7c00_0000 == 0x1400_0000 || word & 0xfe00_0000 == 0xd600_0000 {
                        break 'outer;
                    }
                }
            }
            break;
        }
        address
    }

    /// The global a function returns the first word of: `adrp xN, page;
    /// add xN, xN, #lo; ldr x0, [xN]` or `adrp xN, page; ldr x0, [xN, #lo]`.
    fn global_read(&self, image: &Image, address: u64) -> Option<u64> {
        let address = skip_hints(image, address);
        let adrp = code_word(image, address)?;
        if adrp & 0x9f00_0000 != 0x9000_0000 {
            return None;
        }
        let register = adrp & 0x1f;
        let imm = (((adrp >> 5) & 0x7_ffff) << 2) | ((adrp >> 29) & 3);
        let imm = ((imm << 11) as i32 >> 11) as i64;
        let page = (address & !0xfff).wrapping_add((imm << 12) as u64);
        let next = code_word(image, address + 4)?;
        let from = |w: u32| (w >> 5) & 0x1f;
        if next & 0xffc0_0000 == 0x9100_0000 && from(next) == register {
            let base = page + u64::from((next >> 10) & 0xfff);
            let load = code_word(image, address + 8)?;
            return (load & 0xffff_fc1f == 0xf940_0000 && from(load) == register).then_some(base);
        }
        if next & 0xffc0_001f == 0xf940_0000 && from(next) == register {
            return Some(page + u64::from((next >> 10) & 0xfff) * 8);
        }
        None
    }

    /// Whether the code at `address` is `Object::IsInst`: it returns a
    /// null object at once, reads the object's class, and asks
    /// `Class::IsAssignableFrom` (the function the exported
    /// `il2cpp_class_is_assignable_from` wraps) about it, near its start.
    fn is_isinst(&self, image: &Image, address: u64, assignable: u64) -> bool {
        let address = skip_hints(image, address);
        let (mut null_return, mut class_load, mut asks) = (false, false, false);
        for i in 0..12u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            // cbz x0, ...
            if word & 0xff00_001f == 0xb400_0000 {
                null_return = true;
            }
            // ldr xN, [x0] / [x19] (the object kept in a callee-saved register)
            if word & 0xffff_fc00 == 0xf940_0000 && matches!((word >> 5) & 0x1f, 0 | 19 | 20 | 21) {
                class_load = true;
            }
            if word & 0xfc00_0000 == 0x9400_0000 {
                let offset = (((word & 0x03ff_ffff) << 6) as i32 >> 6) as i64 * 4;
                if at.wrapping_add(offset as u64) == assignable {
                    asks = true;
                    break;
                }
            }
            if word == 0xd65f_03c0 {
                // ret before asking
                break;
            }
        }
        null_return && class_load && asks
    }

    /// Whether the code at `address` is `MetadataCache::InitializeRuntimeMetadata`
    /// (v27+: 3-bit kind at bit 29 and 28-bit index at bit 1) or pre-v27
    /// `MetadataCache::InitializeMethodMetadata` (3-bit kind at bit 29 and
    /// 29-bit index via `& 0x1fff_ffff` / `ubfx #0, #29`, directly or through
    /// its first call `InitializeMethodMetadataRange`).
    fn is_metadata_init(&self, image: &Image, address: u64, pre_v27: bool) -> bool {
        let address = skip_hints(image, address);
        let scan = |addr: u64, limit: u64| -> bool {
            let (mut kind_extract, mut index_extract) = (false, false);
            for i in 0..limit {
                let Some(word) = code_word(image, addr + 4 * i) else {
                    break;
                };
                // ubfx xD/wD, xN/wN, #29, #3 (or lsr xD, xN, #29)
                if matches!(word & 0xffff_fc00, 0xd35d_7c00 | 0x531d_7c00 | 0xd35d_fc00) {
                    kind_extract = true;
                }
                if pre_v27 {
                    // and wD/xD, wN/xN, #0x1fffffff or ubfx wD/xD, wN/xN, #0, #29
                    if matches!(
                        word & 0xffff_fc00,
                        0x1200_7000 | 0x9240_7000 | 0x5300_7000 | 0xd340_7000
                    ) {
                        index_extract = true;
                    }
                } else {
                    // ubfx xD/wD, xN/wN, #1, #28
                    if matches!(word & 0xffff_fc00, 0xd341_7000 | 0x5301_7000) {
                        index_extract = true;
                    }
                }
                if kind_extract && index_extract {
                    return true;
                }
                if word == 0xd65f_03c0 {
                    break;
                }
            }
            false
        };
        if scan(address, if pre_v27 { 64 } else { 24 }) {
            return true;
        }
        // Pre-v27 `MetadataCache::InitializeMethodMetadata(uint32_t index)`
        // indexes `metadataUsageLists[index]` (`uxtw #3` / `ldp w0, w1, [xN]`)
        // and calls `InitializeMethodMetadataRange(start, count, ...)` where
        // the kind/index extraction loop lives.
        if pre_v27 {
            let mut saw_list_index = false;
            for i in 0..24u64 {
                let at = address + 4 * i;
                let Some(word) = code_word(image, at) else {
                    break;
                };
                if word == 0xd65f_03c0 {
                    break;
                }
                // `ldp w0, w1, [xN]` or `add xD, xN, w0, uxtw #3`
                if word & 0xffff_fc1f == 0x2940_0400 || word & 0xffff_fc00 == 0x8b20_4c00 {
                    saw_list_index = true;
                }
                if is_bl(word) {
                    return saw_list_index && scan(branch_target(word, at), 64);
                }
            }
        }
        false
    }

    fn is_void_metadata_init_wrapper(&self, image: &Image, address: u64) -> bool {
        let address = skip_hints(image, address);
        // `str x30, [sp, #-16]!; bl target; dmb ish; ldr x30, [sp], #16; ret`
        // or frame-pointer form `stp x29, x30, [sp, #-16]!; mov x29, sp; bl target; dmb ish; ...`
        (code_word(image, address) == Some(0xf81f_0ffe)
            && code_word(image, address + 4).is_some_and(is_bl)
            && code_word(image, address + 8).is_some_and(|w| w & 0xffff_f0ff == 0xd503_30bf))
            || (code_word(image, address) == Some(0xa9bf_7bfd)
                && code_word(image, address + 4) == Some(0x9100_03fd)
                && code_word(image, address + 8).is_some_and(is_bl)
                && code_word(image, address + 12).is_some_and(|w| w & 0xffff_f0ff == 0xd503_30bf))
    }

    fn is_method_rgctx_init(&self, image: &Image, address: u64) -> bool {
        let address = skip_hints(image, address);
        let check_body = |addr: u64| -> bool {
            let mut loaded_reg: Option<u32> = None;
            let mut saw_dmb = false;
            for i in 0..8u64 {
                let Some(word) = code_word(image, addr + 4 * i) else {
                    break;
                };
                // ldr xD, [x0, #0x38] (v29+) or [x0, #0x30] (pre-v29)
                if word & 0xffff_ffe0 == 0xf940_1c00 || word & 0xffff_ffe0 == 0xf940_1800 {
                    loaded_reg = Some(word & 0x1f);
                } else if loaded_reg.is_some() && word & 0xffff_f0ff == 0xd503_30bf {
                    saw_dmb = true;
                } else if let Some(rd) = loaded_reg
                    && saw_dmb
                    && word & 0xff00_001f == 0xb500_0000 | rd
                {
                    return true;
                } else if word == 0xd65f_03c0 {
                    break;
                }
            }
            false
        };
        if check_body(address) {
            return true;
        }
        // Wrapper: saves x0 in a callee-saved register, calls InitMethodRgctx(x0),
        // restores x0 and returns it.
        let mut saved_reg: Option<u32> = None;
        let mut called_target: Option<u64> = None;
        let mut restored = false;
        for i in 0..10u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if word == 0xd65f_03c0 {
                return restored && called_target.is_some_and(check_body);
            }
            // mov xD, xS (orr xD, xzr, xS)
            if word & 0xffe0_ffe0 == 0xaa00_03e0 {
                let rd = word & 0x1f;
                let rm = (word >> 16) & 0x1f;
                if called_target.is_none() && rm == 0 && rd >= 19 && rd <= 28 {
                    saved_reg = Some(rd);
                } else if called_target.is_some() && rd == 0 && saved_reg == Some(rm) {
                    restored = true;
                }
            } else if is_bl(word) && called_target.is_none() {
                called_target = Some(branch_target(word, at));
            } else if is_b(word) {
                return false;
            }
        }
        false
    }

    fn is_class_init_return(&self, image: &Image, address: u64, raise: u64) -> bool {
        let address = skip_hints(image, address);
        let mut saved_reg: Option<u32> = None;
        let mut saw_call = false;
        let mut exc_reg: Option<u32> = None;
        let mut raise_block: Option<u64> = None;
        let mut restored = false;
        for i in 0..14u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if word == 0xd65f_03c0 {
                let Some(rb) = raise_block else {
                    return false;
                };
                if !restored {
                    return false;
                }
                for j in 0..6u64 {
                    let rat = rb + 4 * j;
                    let Some(rw) = code_word(image, rat) else {
                        break;
                    };
                    if (is_bl(rw) || is_b(rw))
                        && self.unwrap(image, branch_target(rw, rat)) == raise
                    {
                        return true;
                    }
                    if rw == 0xd65f_03c0 {
                        break;
                    }
                }
                return false;
            }
            if word & 0xffe0_ffe0 == 0xaa00_03e0 {
                let rd = word & 0x1f;
                let rm = (word >> 16) & 0x1f;
                if !saw_call && rm == 0 && (19..=28).contains(&rd) {
                    saved_reg = Some(rd);
                } else if saw_call && rd == 0 && saved_reg == Some(rm) {
                    restored = true;
                }
            } else if is_bl(word) && !saw_call && saved_reg.is_some() {
                saw_call = true;
            } else if let Some(sr) = saved_reg
                && saw_call
                && exc_reg.is_none()
                && matches!(word & 0xffc0_03e0, w if w == (0xf940_0000 | (sr << 5))
                    || w == (0xb940_0000 | (sr << 5))
                    || w == (0x3940_0000 | (sr << 5)))
            {
                exc_reg = Some(word & 0x1f);
            } else if let Some(er) = exc_reg
                && raise_block.is_none()
            {
                if word & 0x7f00_001f == (0x3500_0000 | er) {
                    // cbnz wR/xR, target
                    let imm19 = (i64::from((word >> 5) & 0x7_ffff) << 45) >> 45;
                    raise_block = at.checked_add_signed(imm19 * 4);
                } else if word & 0x7f00_001f == (0x3700_0000 | er) {
                    // tbnz wR/xR, #bit, target
                    let imm14 = (i64::from((word >> 5) & 0x3fff) << 50) >> 50;
                    raise_block = at.checked_add_signed(imm14 * 4);
                }
            }
        }
        false
    }

    fn generic_virtual_method(&self, image: &Image, start: u64) -> Option<u64> {
        let mut found = None;
        for i in 0..96u64 {
            let at = start + 4 * i;
            let word = code_word(image, at)?;
            if word == 0xd65f_03c0 {
                break;
            }
            if is_b(word) {
                let target = branch_target(word, at);
                if !(start..start + 0x200).contains(&target) {
                    if found.is_some() && found != Some(target) {
                        return None;
                    }
                    found = Some(target);
                }
            }
        }
        found
    }

    fn interface_slow_path(&self, image: &Image, start: u64) -> Option<u64> {
        for i in 0..96u64 {
            let at = start + 4 * i;
            let word = code_word(image, at)?;
            if word == 0xd65f_03c0 {
                break;
            }
            // cbz xR, target (forward, inside Object::GetVirtualMethod)
            if word & 0xff00_0000 == 0xb400_0000 {
                let imm19 = (i64::from((word >> 5) & 0x7_ffff) << 45) >> 45;
                let Some(target) = at.checked_add_signed(imm19 * 4) else {
                    continue;
                };
                if target <= at || target >= start + 0x180 {
                    continue;
                }
                for j in 0..4u64 {
                    let call_at = target + 4 * j;
                    let Some(w) = code_word(image, call_at) else {
                        break;
                    };
                    if is_bl(w) && code_word(image, call_at + 4).is_some_and(is_b) {
                        return Some(branch_target(w, call_at));
                    }
                    if w == 0xd65f_03c0 || is_b(w) {
                        break;
                    }
                }
            }
        }
        None
    }

    fn call_at(&self, image: &Image, address: u64) -> Option<u64> {
        let word = code_word(image, address)?;
        is_bl(word).then(|| branch_target(word, address))
    }

    fn branches_to(&self, image: &Image, start: u64, end: u64, target: u64) -> Vec<u64> {
        let mut sites = Vec::new();
        let mut at = start & !3;
        while at < end {
            if let Some(word) = image.u32_at(at)
                && (is_bl(word) || is_b(word))
                && branch_target(word, at) == target
            {
                sites.push(at);
            }
            at += 4;
        }
        sites
    }

    fn first_call(&self, image: &Image, address: u64) -> Option<u64> {
        for i in 0..16u64 {
            let at = address + 4 * i;
            let word = code_word(image, at)?;
            if is_bl(word) {
                return Some(branch_target(word, at));
            }
            if word == 0xd65f_03c0 || is_b(word) {
                break;
            }
        }
        None
    }

    fn is_compare_exchange64(&self, image: &Image, address: u64, cas8: Option<u64>) -> bool {
        let address = skip_hints(image, address);
        let mut src = [0u32; 32];
        for (i, slot) in src.iter_mut().enumerate() {
            *slot = i as u32;
        }
        let mut called_cas8 = false;
        let mut has_dmb = false;
        let mut ldaxr_reg: Option<u32> = None;
        let mut has_cmp = false;
        let mut has_stlxr = false;
        let mut has_casal = false;
        let mut has_ret = false;
        for i in 0..24u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if word == 0xd65f_03c0 {
                has_ret = true;
                break;
            }
            // Reject functions that dereference x1 or x2 (e.g. the 4-ref icall).
            if !called_cas8
                && ldaxr_reg.is_none()
                && !has_casal
                && word & 0xffc0_0000 == 0xf940_0000
                && matches!((word >> 5) & 0x1f, 1 | 2)
            {
                return false;
            }
            // Track register copies: mov xD, xS (orr xD, xzr, xS).
            if word & 0xffe0_ffe0 == 0xaa00_03e0 {
                let rd = (word & 0x1f) as usize;
                let rm = ((word >> 16) & 0x1f) as usize;
                if rd < 31 && rm < 31 {
                    src[rd] = src[rm];
                }
            }
            // Outline-atomics call: bl cas8 with (x0=comparand, x1=value, x2=location).
            if is_bl(word)
                && cas8 == Some(branch_target(word, at))
                && src[0] == 2
                && src[1] == 1
                && src[2] == 0
            {
                called_cas8 = true;
            }
            // dmb ish
            if word == 0xd503_3bbf {
                has_dmb = true;
            }
            // Inline LL/SC: ldaxr xD, [xBase]; cmp xD, xComp; stlxr wS, xVal, [xBase]
            // where xBase holds incoming x0, xVal holds incoming x1, xComp holds incoming x2.
            if word & 0xffff_fc00 == 0xc85f_fc00 {
                let rn = ((word >> 5) & 0x1f) as usize;
                if rn < 31 && src[rn] == 0 {
                    ldaxr_reg = Some(word & 0x1f);
                }
            }
            if let Some(d) = ldaxr_reg
                && word & 0xffe0_fc1f == 0xeb00_001f
            {
                let rn = ((word >> 5) & 0x1f) as usize;
                let rm = ((word >> 16) & 0x1f) as usize;
                if (rn == d as usize && rm < 31 && src[rm] == 2)
                    || (rm == d as usize && rn < 31 && src[rn] == 2)
                {
                    has_cmp = true;
                }
            }
            if ldaxr_reg.is_some() && word & 0xffe0_fc00 == 0xc800_fc00 {
                let rn = ((word >> 5) & 0x1f) as usize;
                let rt = (word & 0x1f) as usize;
                if rn < 31 && rt < 31 && src[rn] == 0 && src[rt] == 1 {
                    has_stlxr = true;
                }
            }
            // Inline LSE: casal xS, xVal, [xBase] where xBase holds incoming x0,
            // xS holds incoming x2, xVal holds incoming x1.
            if word & 0xffe0_fc00 == 0xc8e0_fc00 {
                let rs = ((word >> 16) & 0x1f) as usize;
                let rn = ((word >> 5) & 0x1f) as usize;
                let rt = (word & 0x1f) as usize;
                if rs < 31 && rn < 31 && rt < 31 && src[rs] == 2 && src[rn] == 0 && src[rt] == 1 {
                    has_casal = true;
                }
            }
        }
        has_ret
            && ((called_cas8 && has_dmb)
                || (ldaxr_reg.is_some() && has_cmp && has_stlxr)
                || has_casal)
    }

    fn is_null_check(&self, image: &Image, address: u64, is_raiser: &dyn Fn(u64) -> bool) -> bool {
        let address = skip_hints(image, address);
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        let raises_at = |at: u64| -> bool {
            let at = skip_hints(image, at);
            let Some(w) = code_word(image, at) else {
                return false;
            };
            let (call_at, call_w) = if w == 0xf81f_0ffe {
                // `str x30, [sp, #-16]!`
                let Some(next) = code_word(image, at + 4) else {
                    return false;
                };
                (at + 4, next)
            } else if w == 0xa9bf_7bfd && code_word(image, at + 4) == Some(0x9100_03fd) {
                // `stp x29, x30, [sp, #-16]!; mov x29, sp`
                let Some(next) = code_word(image, at + 8) else {
                    return false;
                };
                (at + 8, next)
            } else {
                (at, w)
            };
            (call_w & 0x7c00_0000 == 0x1400_0000) && is_raiser(branch_target(call_w, call_at))
        };
        // Form A: `cbz x0, +8; ret; [prologue]; b/bl raiser`
        if w0 & 0xff00_001f == 0xb400_0000 {
            let imm = (((w0 >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            if imm == 2 && code_word(image, address + 4) == Some(0xd65f_03c0) {
                return raises_at(address + 8);
            }
        }
        // Form B: `cbnz x0, +8/+12/+16; [prologue]; b/bl raiser; ret`
        if w0 & 0xff00_001f == 0xb500_0000 {
            let imm = (((w0 >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            if matches!(imm, 2 | 3 | 4)
                && code_word(image, address + (imm as u64) * 4) == Some(0xd65f_03c0)
            {
                return raises_at(address + 4);
            }
        }
        false
    }

    fn is_memory_barrier(&self, image: &Image, address: u64) -> bool {
        let address = skip_hints(image, address);
        code_word(image, address).is_some_and(|w| w & 0xffff_f0ff == 0xd503_30bf)
            && code_word(image, address + 4) == Some(0xd65f_03c0)
    }

    fn is_field_address(&self, image: &Image, address: u64) -> bool {
        /// What a register holds; sums are sets of their terms.
        #[derive(Clone, Copy, PartialEq)]
        enum Is {
            Field,
            Class,
            /// The bits after the class's type data, the top one of which
            /// tells a value type.
            Bits,
            Header,
            Sum(u8),
            Other,
        }
        const INSTANCE: u8 = 1;
        const OFFSET: u8 = 2;
        const ADJUST: u8 = 4;
        let address = skip_hints(image, address);
        let mut r = [Is::Other; 32];
        r[0] = Is::Sum(INSTANCE);
        r[1] = Is::Field;
        let mut compared = false;
        for i in 0..12 {
            let Some(w) = code_word(image, address + 4 * i) else {
                return false;
            };
            if w == 0xd65f_03c0 {
                return r[0] == Is::Sum(INSTANCE | OFFSET | ADJUST);
            }
            let (d, n, m) = (
                (w & 31) as usize,
                (w >> 5 & 31) as usize,
                (w >> 16 & 31) as usize,
            );
            let now = match w {
                // ldr xD, [xN, #0x10]: FieldInfo.parent
                _ if w & 0xffff_fc00 == 0xf940_0800 && r[n] == Is::Field => Is::Class,
                // ldrsw xD, [xN, #0x18]: FieldInfo.offset
                _ if w & 0xffff_fc00 == 0xb980_1800 && r[n] == Is::Field => Is::Sum(OFFSET),
                // ldr wD, [xN, #0x28]
                _ if w & 0xffff_fc00 == 0xb940_2800 && r[n] == Is::Class => Is::Bits,
                // mov xD, #-16
                _ if w & 0xffff_ffe0 == 0x9280_01e0 => Is::Header,
                // cmp wN, #0
                _ if w & 0xffff_fc1f == 0x7100_001f && r[n] == Is::Bits => {
                    compared = true;
                    continue;
                }
                // csel xD, xN, xzr, lt
                _ if w & 0xffff_fc00 == 0x9a9f_b000 && r[n] == Is::Header && compared => {
                    Is::Sum(ADJUST)
                }
                // add xD, xN, xM
                _ if w & 0xffe0_fc00 == 0x8b00_0000 => match (r[n], r[m]) {
                    (Is::Sum(a), Is::Sum(b)) if a & b == 0 => Is::Sum(a | b),
                    _ => return false,
                },
                _ => return false,
            };
            r[d] = now;
        }
        false
    }

    fn is_array_element_type_check(
        &self,
        image: &Image,
        address: u64,
        is_isinst: &dyn Fn(u64) -> bool,
        is_mismatch: &dyn Fn(u64) -> bool,
    ) -> bool {
        let address = skip_hints(image, address);
        let cb_target = |w: u32, pc: u64| -> u64 {
            let imm = (((w >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            pc.wrapping_add_signed(i64::from(imm) * 4)
        };
        let returns_quickly = |start: u64| -> bool {
            for j in 0..4u64 {
                let Some(w) = code_word(image, start + j * 4) else {
                    return false;
                };
                if w & 0xffff_fc1f == 0xd65f_0000 {
                    return true;
                }
                if is_b(w) || is_bl(w) {
                    return false;
                }
            }
            false
        };
        let mut saw_null_val_check = false;
        let mut klass_reg: Option<u32> = None;
        let mut saw_elem_klass = false;
        let mut saw_isinst = false;
        let mut fail_pc: Option<u64> = None;
        for i in 0..14u64 {
            let pc = address + i * 4;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if w & 0xffff_fc1f == 0xd65f_0000 {
                break;
            }
            // `cbz x1, ret_pc` (null value passes element type check).
            if !saw_isinst && w & 0xff00_001f == 0xb400_0001 {
                let t = cb_target(w, pc);
                if t > pc && t <= address + 64 && returns_quickly(t) {
                    saw_null_val_check = true;
                }
            } else if !saw_isinst && w & 0xffff_ffe0 == 0xf940_0000 {
                // `ldr xR, [x0]` (array->klass)
                klass_reg = Some(w & 0x1f);
            } else if !saw_isinst
                && let Some(kr) = klass_reg
                && w & 0xffc0_03e0 == (0xf940_0000 | (kr << 5))
            {
                let imm = ((w >> 10) & 0xfff) * 8;
                if (8..=0x80).contains(&imm) {
                    saw_elem_klass = true;
                }
            } else if is_bl(w) {
                if saw_isinst {
                    return false;
                }
                let t = branch_target(w, pc);
                if !is_isinst(t) {
                    return false;
                }
                saw_isinst = true;
            } else if saw_isinst && w & 0xff00_001f == 0xb400_0000 {
                // `cbz x0, fail_pc`
                fail_pc = Some(cb_target(w, pc));
                break;
            } else if saw_isinst && w & 0xff00_001f == 0xb500_0000 {
                // `cbnz x0, ret_pc` followed by fail path
                let t = cb_target(w, pc);
                if returns_quickly(t) {
                    fail_pc = Some(pc + 4);
                    break;
                }
            } else if is_b(w) {
                return false;
            }
        }
        if !(saw_null_val_check && saw_elem_klass && saw_isinst) {
            return false;
        }
        let Some(fail) = fail_pc else {
            return false;
        };
        for j in 0..4u64 {
            let pc = fail + j * 4;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if w & 0xffff_fc1f == 0xd65f_0000 {
                return false;
            }
            if (is_bl(w) || is_b(w)) && is_mismatch(branch_target(w, pc)) {
                return true;
            }
        }
        false
    }

    fn is_array_set_at(
        &self,
        image: &Image,
        address: u64,
        is_write_barrier: &dyn Fn(u64) -> bool,
        is_oob: &dyn Fn(u64) -> bool,
    ) -> bool {
        let address = skip_hints(image, address);
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        // `ldr wR, [x0, #0x18]` (Il2CppArray.max_length)
        if w0 & 0xffff_ffe0 != 0xb940_1800 {
            return false;
        }
        let len_reg = w0 & 0x1f;
        let Some(w1) = code_word(image, address + 4) else {
            return false;
        };
        let Some(w2) = code_word(image, address + 8) else {
            return false;
        };
        // `cmp w1, wR; b.hs fail` or `cmp wR, w1; b.ls fail`
        let cmp_fwd = w1 == (0x6b00_003f | (len_reg << 16)) && w2 & 0xff00_001f == 0x5400_0002;
        let cmp_rev = w1 == (0x6b01_001f | (len_reg << 5)) && w2 & 0xff00_001f == 0x5400_0009;
        if !cmp_fwd && !cmp_rev {
            return false;
        }
        let imm19 = (((w2 >> 5) & 0x7_ffff) as i32) << 13 >> 13;
        let fail_pc = (address + 8).wrapping_add_signed(i64::from(imm19) * 4);
        if fail_pc <= address + 12 || fail_pc > address + 48 {
            return false;
        }
        let mut saw_scale = false;
        let mut saw_store = false;
        let mut saw_wb = false;
        let mut pc = address + 12;
        while pc < fail_pc {
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            // `add xD, x0, x1, lsl #3` or `add xD, x0, w1, uxtw/sxtw #3`
            if w & 0xffff_ffe0 == 0x8b01_0c00 || w & 0xffef_ffe0 == 0x8b21_4c00 {
                saw_scale = true;
            }
            // 64-bit store of `x2` (`str x2, [xN, #0x20]!`, `str x2, [xN, #0x20]`,
            // `str x2, [xN]`, or `str x2, [xN, x1/w1, lsl #3]`).
            if w & 0xffff_fc1f == 0xf802_0c02
                || w & 0xffff_fc1f == 0xf900_1002
                || w & 0xffff_fc1f == 0xf900_0002
                || (w & 0xffe0_ec1f == 0xf820_6802 && ((w >> 16) & 0x1f) == 1)
            {
                saw_store = true;
                if w & 0xffe0_ec1f == 0xf820_6802 {
                    saw_scale = true;
                }
            }
            if is_b(w) {
                saw_wb = is_write_barrier(branch_target(w, pc));
                break;
            }
            if is_bl(w) {
                if !is_write_barrier(branch_target(w, pc)) {
                    return false;
                }
                saw_wb = true;
            }
            pc += 4;
        }
        if !(saw_scale && saw_store && saw_wb) {
            return false;
        }
        // Fail path: optional frame save, then `b`/`bl` to IndexOutOfRangeException raiser.
        for j in 0..4u64 {
            let fpc = fail_pc + j * 4;
            let Some(w) = code_word(image, fpc) else {
                return false;
            };
            if w & 0xffff_fc1f == 0xd65f_0000 {
                return false;
            }
            if (is_bl(w) || is_b(w)) && is_oob(branch_target(w, fpc)) {
                return true;
            }
        }
        false
    }

    fn is_unwind_resume(
        &self,
        image: &Image,
        address: u64,
        is_abort: &dyn Fn(u64) -> bool,
    ) -> bool {
        let mut pages = [None::<u64>; 32];
        let mut saw_unwind_str = false;
        for i in 0..48u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if word & 0xffff_fc1f == 0xd65f_0000 {
                return false;
            }
            if word & 0x9f00_0000 == 0x9000_0000 {
                let rd = (word & 31) as usize;
                let imm = i64::from((((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3));
                let page = (imm << 43) >> 43;
                pages[rd] = (at & !0xfff).checked_add_signed(page * 4096);
            } else if word & 0xffc0_0000 == 0x9100_0000 {
                let rn = ((word >> 5) & 31) as usize;
                let imm = u64::from((word >> 10) & 0xfff);
                if let Some(base) = pages[rn]
                    && let Some(text) = image.c_string(base + imm)
                    && (text == "_Unwind_Resume" || text.starts_with("_Unwind_Resume("))
                {
                    saw_unwind_str = true;
                }
            } else if (is_bl(word) || is_b(word)) && is_abort(branch_target(word, at)) {
                return saw_unwind_str;
            }
        }
        false
    }

    fn is_identity_ret(&self, image: &Image, address: u64) -> bool {
        let address = skip_hints(image, address);
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        if w0 == 0xd65f_03c0 {
            return true;
        }
        // Optional `bti c` (0xd503_245f) or `mov w0, w0` (0x2a00_03e0) or
        // `mov x0, x0` (0xaa00_03e0) or `fmov s0, s0` (0x1e20_4000) or
        // `fmov d0, d0` (0x1e60_4000) followed by `ret`.
        matches!(w0, 0x2a00_03e0 | 0xaa00_03e0 | 0x1e20_4000 | 0x1e60_4000)
            && code_word(image, address + 4) == Some(0xd65f_03c0)
    }

    fn is_clang_terminate(
        &self,
        image: &Image,
        address: u64,
        is_begin_catch: &dyn Fn(u64) -> bool,
        is_terminate: &dyn Fn(u64) -> bool,
    ) -> bool {
        let address = skip_hints(image, address);
        let mut saw_begin = false;
        for i in 0..8u64 {
            let pc = address + i * 4;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if w == 0xd65f_03c0 {
                return false;
            }
            if w & 0xfc00_0000 == 0x9400_0000 {
                let target = branch_target(w, pc);
                if !saw_begin && is_begin_catch(target) {
                    saw_begin = true;
                } else if saw_begin && is_terminate(target) {
                    return true;
                } else {
                    return false;
                }
            } else if w & 0xfc00_0000 == 0x1400_0000 {
                return saw_begin && is_terminate(branch_target(w, pc));
            }
        }
        false
    }

    fn is_class_init_guard(
        &self,
        image: &Image,
        address: u64,
        is_class_init: &dyn Fn(u64) -> bool,
    ) -> bool {
        let address = skip_hints(image, address);
        // `ldr wR, [x0, #imm]` (unsigned offset 32-bit load, Rn = x0).
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        if w0 & 0xffc0_03e0 != 0xb940_0000 {
            return false;
        }
        let rt = w0 & 0x1f;
        let Some(w1) = code_word(image, address + 4) else {
            return false;
        };
        let calls_init = |at: u64| -> bool {
            let Some(w) = code_word(image, at) else {
                return false;
            };
            is_b(w) && is_class_init(branch_target(w, at))
        };
        // Form A: `cbz wR, +8; ret; b class_init`
        if w1 & 0xff00_001f == (0x3400_0000 | rt) {
            let imm = (((w1 >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            if imm == 2 && code_word(image, address + 8) == Some(0xd65f_03c0) {
                return calls_init(address + 12);
            }
        }
        // Form B: `cbnz wR, +8; b class_init; ret`
        if w1 & 0xff00_001f == (0x3500_0000 | rt) {
            let imm = (((w1 >> 5) & 0x7_ffff) as i32) << 13 >> 13;
            if imm == 2 && code_word(image, address + 12) == Some(0xd65f_03c0) {
                return calls_init(address + 8);
            }
        }
        false
    }

    fn struct_ctor_stores(
        &self,
        image: &Image,
        address: u64,
        is_write_barrier: &dyn Fn(u64) -> bool,
    ) -> Option<Vec<(i64, i32, CtorSource)>> {
        #[derive(Clone, Copy)]
        enum Val {
            This(i64),
            ParamPtr(u32, i64),
            Src(CtorSource),
        }
        #[derive(Clone, Copy)]
        enum RegKind {
            Int,
            Float,
            Quad,
        }
        let mut iregs: HashMap<u32, Val> = HashMap::default();
        let mut fregs: HashMap<u32, CtorSource> = HashMap::default();
        let mut qregs: HashMap<u32, CtorSource> = HashMap::default();
        iregs.insert(0, Val::This(0));
        for r in 1..8u32 {
            iregs.insert(r, Val::Src(CtorSource::Param(false, r)));
        }
        for r in 0..8u32 {
            fregs.insert(r, CtorSource::Param(true, r));
        }
        let mut stores: Vec<(i64, i32, CtorSource)> = Vec::new();
        let finish =
            |mut stores: Vec<(i64, i32, CtorSource)>| -> Option<Vec<(i64, i32, CtorSource)>> {
                if stores.is_empty() {
                    return None;
                }
                stores.sort_by_key(|s| (s.0, s.1));
                for w in stores.windows(2) {
                    if w[0].0 + i64::from(w[0].1) > w[1].0 {
                        return None;
                    }
                }
                Some(stores)
            };
        let param_base = |v: Option<&Val>| -> Option<(u32, i64)> {
            match v? {
                Val::Src(CtorSource::Param(false, r)) => Some((*r, 0)),
                Val::ParamPtr(r, off) => Some((*r, *off)),
                _ => None,
            }
        };
        for i in 0..28u64 {
            let at = address + 4 * i;
            let word = code_word(image, at)?;
            if is_protection_hint(word) {
                continue;
            }
            if word == 0xd65f_03c0 {
                return finish(stores);
            }
            // Tail branch or call to a GC write barrier.
            if word & 0x7c00_0000 == 0x1400_0000 {
                let target = branch_target(word, at);
                if !is_write_barrier(target) {
                    return None;
                }
                let matched = match (iregs.get(&0), iregs.get(&1), iregs.get(&2)) {
                    (Some(&Val::This(off)), _, _)
                        if stores
                            .iter()
                            .any(|&(o, sz, _)| o <= off && off + 8 <= o + i64::from(sz)) =>
                    {
                        true
                    }
                    (Some(&Val::This(off)), Some(&Val::Src(src)), _) => {
                        stores.push((off, 8, src));
                        true
                    }
                    (Some(&Val::This(0)), Some(&Val::This(off)), Some(&Val::Src(src))) => {
                        if !stores
                            .iter()
                            .any(|&(o, sz, _)| o <= off && off + 8 <= o + i64::from(sz))
                        {
                            stores.push((off, 8, src));
                        }
                        true
                    }
                    _ => false,
                };
                if !matched {
                    return None;
                }
                // Tail branch `b write_barrier` finishes the constructor.
                if word & 0x8000_0000 == 0 {
                    return finish(stores);
                }
                // Caller-saved registers are clobbered by `bl`.
                for r in 0..19u32 {
                    iregs.remove(&r);
                    fregs.remove(&r);
                    qregs.remove(&r);
                }
                continue;
            }
            let rd = word & 0x1f;
            let rn = (word >> 5) & 0x1f;
            // Stack frame adjustment: `sub/add sp, sp, #imm`.
            if (word & 0xbf80_03ff) == 0x9100_03ff {
                continue;
            }
            // Callee-saved stack spills/reloads (`rn == 31`).
            if rn == 31
                && matches!(
                    word & 0x3b00_0000,
                    0x2900_0000 | 0x3900_0000 | 0x3800_0000 | 0x2800_0000
                )
            {
                continue;
            }
            // `mov xd, xm` / `mov wd, wm` (orr with zero register).
            if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
                let rm = (word >> 16) & 0x1f;
                if rm == 31 {
                    iregs.insert(rd, Val::Src(CtorSource::Const(0)));
                } else if let Some(&v) = iregs.get(&rm) {
                    iregs.insert(rd, v);
                } else {
                    iregs.remove(&rd);
                }
                continue;
            }
            // `movz wd/xd, #imm16, lsl #shift`.
            if word & 0x7f80_0000 == 0x5280_0000 {
                let hw = (word >> 21) & 3;
                let imm = u64::from((word >> 5) & 0xffff) << (hw * 16);
                iregs.insert(rd, Val::Src(CtorSource::Const(imm)));
                continue;
            }
            // `add xd, xn, #imm12` (pointer offset from `this` or a `by_ref` param).
            if word & 0x7f80_0000 == 0x1100_0000 {
                let shift = (word >> 22) & 1;
                let imm = i64::from((word >> 10) & 0xfff) << (shift * 12);
                match iregs.get(&rn).copied() {
                    Some(Val::This(base)) => {
                        iregs.insert(rd, Val::This(base + imm));
                    }
                    Some(Val::Src(CtorSource::Param(false, r))) => {
                        iregs.insert(rd, Val::ParamPtr(r, imm));
                    }
                    Some(Val::ParamPtr(r, base)) => {
                        iregs.insert(rd, Val::ParamPtr(r, base + imm));
                    }
                    _ => {
                        iregs.remove(&rd);
                    }
                }
                continue;
            }
            // `fmov sd, sn` / `fmov dd, dn`.
            if word & 0xffbf_fc00 == 0x1e20_4000 {
                if let Some(&v) = fregs.get(&rn) {
                    fregs.insert(rd, v);
                } else {
                    fregs.remove(&rd);
                }
                continue;
            }
            // `fmov sd, wzr` / `fmov dd, xzr`.
            if (word & 0xffbf_ffe0) == 0x1e27_03e0 || (word & 0xffff_ffe0) == 0x9e67_03e0 {
                fregs.insert(rd, CtorSource::Const(0));
                continue;
            }
            // `and wd, wn, #1` (normalizing bool parameter).
            if word & 0xffff_fc00 == 0x1200_0000 {
                if let Some(&v) = iregs.get(&rn) {
                    iregs.insert(rd, v);
                } else {
                    iregs.remove(&rd);
                }
                continue;
            }
            // Loads from a `by_ref` (`in`) parameter pointer.
            if let Some((pr, pbase)) = param_base(iregs.get(&rn)) {
                let single_ld = match word & 0xffc0_0000 {
                    0xf940_0000 => Some((RegKind::Int, 8)),
                    0xb940_0000 => Some((RegKind::Int, 4)),
                    0x7940_0000 => Some((RegKind::Int, 2)),
                    0x3940_0000 => Some((RegKind::Int, 1)),
                    0xfd40_0000 => Some((RegKind::Float, 8)),
                    0xbd40_0000 => Some((RegKind::Float, 4)),
                    0x3dc0_0000 => Some((RegKind::Quad, 16)),
                    _ => None,
                };
                if let Some((rk, size)) = single_ld {
                    let off = pbase + i64::from((word >> 10) & 0xfff) * i64::from(size);
                    let src = CtorSource::ParamDeref(pr, off);
                    match rk {
                        RegKind::Int => {
                            iregs.insert(rd, Val::Src(src));
                        }
                        RegKind::Float => {
                            fregs.insert(rd, src);
                        }
                        RegKind::Quad => {
                            qregs.insert(rd, src);
                        }
                    }
                    continue;
                }
                if word & 0x0020_0000 == 0 {
                    let kind = (word >> 10) & 3;
                    if matches!(kind, 0 | 1 | 3) {
                        let ld = match word & 0xffc0_0000 {
                            0xf840_0000 => Some((RegKind::Int, 8)),
                            0xb840_0000 => Some((RegKind::Int, 4)),
                            0x7840_0000 => Some((RegKind::Int, 2)),
                            0x3840_0000 => Some((RegKind::Int, 1)),
                            0xfc40_0000 => Some((RegKind::Float, 8)),
                            0xbc40_0000 => Some((RegKind::Float, 4)),
                            0x3cc0_0000 => Some((RegKind::Quad, 16)),
                            _ => None,
                        };
                        if let Some((rk, _)) = ld {
                            let simm9 = i64::from((((word >> 12) & 0x1ff) as i32) << 23 >> 23);
                            let off = if kind == 1 { pbase } else { pbase + simm9 };
                            if kind == 1 || kind == 3 {
                                iregs.insert(rn, Val::ParamPtr(pr, pbase + simm9));
                            }
                            let src = CtorSource::ParamDeref(pr, off);
                            match rk {
                                RegKind::Int => {
                                    iregs.insert(rd, Val::Src(src));
                                }
                                RegKind::Float => {
                                    fregs.insert(rd, src);
                                }
                                RegKind::Quad => {
                                    qregs.insert(rd, src);
                                }
                            }
                            continue;
                        }
                    }
                }
                let ldp = match word & 0xffc0_0000 {
                    0xa940_0000 => Some((RegKind::Int, 8)),
                    0x2940_0000 => Some((RegKind::Int, 4)),
                    0x6d40_0000 => Some((RegKind::Float, 8)),
                    0x2d40_0000 => Some((RegKind::Float, 4)),
                    0xad40_0000 => Some((RegKind::Quad, 16)),
                    _ => None,
                };
                if let Some((rk, size)) = ldp {
                    let off = pbase
                        + i64::from((((word >> 15) & 0x7f) as i32) << 25 >> 25) * i64::from(size);
                    let rt2 = (word >> 10) & 0x1f;
                    let s1 = CtorSource::ParamDeref(pr, off);
                    let s2 = CtorSource::ParamDeref(pr, off + i64::from(size));
                    match rk {
                        RegKind::Int => {
                            iregs.insert(rd, Val::Src(s1));
                            iregs.insert(rt2, Val::Src(s2));
                        }
                        RegKind::Float => {
                            fregs.insert(rd, s1);
                            fregs.insert(rt2, s2);
                        }
                        RegKind::Quad => {
                            qregs.insert(rd, s1);
                            qregs.insert(rt2, s2);
                        }
                    }
                    continue;
                }
            }
            // Stores to `[this, #offset]`.
            let Some(&Val::This(base)) = iregs.get(&rn) else {
                return None;
            };
            let src_of = |rk: RegKind, r: u32| -> Option<CtorSource> {
                match rk {
                    RegKind::Float => fregs.get(&r).copied(),
                    RegKind::Quad => qregs.get(&r).copied(),
                    RegKind::Int => {
                        if r == 31 {
                            Some(CtorSource::Const(0))
                        } else {
                            match iregs.get(&r)? {
                                Val::Src(s) => Some(*s),
                                Val::This(_) | Val::ParamPtr(..) => None,
                            }
                        }
                    }
                }
            };
            let single = match word & 0xffc0_0000 {
                0xf900_0000 => Some((RegKind::Int, 8)),
                0xb900_0000 => Some((RegKind::Int, 4)),
                0x7900_0000 => Some((RegKind::Int, 2)),
                0x3900_0000 => Some((RegKind::Int, 1)),
                0xfd00_0000 => Some((RegKind::Float, 8)),
                0xbd00_0000 => Some((RegKind::Float, 4)),
                0x3d80_0000 => Some((RegKind::Quad, 16)),
                _ => None,
            };
            if let Some((rk, size)) = single {
                let imm = i64::from((word >> 10) & 0xfff) * i64::from(size);
                stores.push((base + imm, size, src_of(rk, rd)?));
                continue;
            }
            // STUR / STR (pre-index / post-index), signed 9-bit offset.
            if word & 0x0020_0000 == 0 {
                let kind = (word >> 10) & 3;
                if matches!(kind, 0 | 1 | 3) {
                    let st = match word & 0xffc0_0000 {
                        0xf800_0000 => Some((RegKind::Int, 8)),
                        0xb800_0000 => Some((RegKind::Int, 4)),
                        0x7800_0000 => Some((RegKind::Int, 2)),
                        0x3800_0000 => Some((RegKind::Int, 1)),
                        0xfc00_0000 => Some((RegKind::Float, 8)),
                        0xbc00_0000 => Some((RegKind::Float, 4)),
                        0x3c80_0000 => Some((RegKind::Quad, 16)),
                        _ => None,
                    };
                    if let Some((rk, size)) = st {
                        let simm9 = i64::from((((word >> 12) & 0x1ff) as i32) << 23 >> 23);
                        let store_off = if kind == 1 { base } else { base + simm9 };
                        let src = src_of(rk, rd)?;
                        if kind == 1 || kind == 3 {
                            iregs.insert(rn, Val::This(base + simm9));
                        }
                        stores.push((store_off, size, src));
                        continue;
                    }
                }
            }
            // STP (signed offset): x, w, d, s, q pairs.
            let (rk, size) = match word & 0xffc0_0000 {
                0xa900_0000 => (RegKind::Int, 8),
                0x2900_0000 => (RegKind::Int, 4),
                0x6d00_0000 => (RegKind::Float, 8),
                0x2d00_0000 => (RegKind::Float, 4),
                0xad00_0000 => (RegKind::Quad, 16),
                _ => return None,
            };
            let offset = i64::from((((word >> 15) & 0x7f) as i32) << 25 >> 25) * i64::from(size);
            let rt2 = (word >> 10) & 0x1f;
            stores.push((base + offset, size, src_of(rk, rd)?));
            stores.push((base + offset + i64::from(size), size, src_of(rk, rt2)?));
        }
        None
    }

    /// What a getter whose whole code reads its result from the object or
    /// struct `x0` points to leaves in the argument registers: (float
    /// register, register number, offset, size) for each, sorted. It may
    /// `ldr` and `ldp` with an unsigned offset from `x0` (until `x0` is
    /// overwritten) and `mov` between integer registers, then `ret`.
    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        let mut regs: HashMap<(bool, u32), (i64, i32)> = HashMap::default();
        let mut base = true;
        for i in 0..6u64 {
            let word = code_word(image, address + 4 * i)?;
            if is_protection_hint(word) {
                continue;
            }
            if word == 0xd65f_03c0 {
                let mut out: Vec<(bool, u32, i64, i32)> = regs
                    .into_iter()
                    .filter(|&((_, r), _)| r < 8)
                    .map(|((f, r), (o, n))| (f, r, o, n))
                    .collect();
                out.sort_unstable();
                return (!out.is_empty()).then_some(out);
            }
            // mov xd, xm / mov wd, wm (orr with the zero register).
            if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
                let (d, m) = (word & 0x1f, (word >> 16) & 0x1f);
                let value = *regs.get(&(false, m))?;
                let wide = word >> 31 == 1;
                if !wide && value.1 > 4 {
                    return None;
                }
                regs.insert((false, d), value);
                if d == 0 {
                    base = false;
                }
                continue;
            }
            // `and wd, wn, #1` (normalizing a 1-byte bool load).
            if word & 0xffff_fc00 == 0x1200_0000 {
                let (d, n) = (word & 0x1f, (word >> 5) & 0x1f);
                let value = *regs.get(&(false, n))?;
                if value.1 != 1 {
                    return None;
                }
                regs.insert((false, d), value);
                if d == 0 {
                    base = false;
                }
                continue;
            }
            if (word >> 5) & 0x1f != 0 || !base {
                return None;
            }
            let rt = word & 0x1f;
            let imm = i64::from((word >> 10) & 0xfff);
            // LDR (immediate, unsigned offset), integer and SIMD&FP.
            let single = match word & 0xffc0_0000 {
                0xf940_0000 => Some((false, 8)),
                0xb940_0000 => Some((false, 4)),
                0x7940_0000 => Some((false, 2)),
                0x3940_0000 => Some((false, 1)),
                0xfd40_0000 => Some((true, 8)),
                0xbd40_0000 => Some((true, 4)),
                _ => None,
            };
            let loaded: Vec<(bool, u32, i64, i32)> = match single {
                Some((float, size)) => vec![(float, rt, imm * i64::from(size), size)],
                None => {
                    // LDP (signed offset): x, w, d and s pairs.
                    let (float, size) = match word & 0xffc0_0000 {
                        0xa940_0000 => (false, 8),
                        0x2940_0000 => (false, 4),
                        0x6d40_0000 => (true, 8),
                        0x2d40_0000 => (true, 4),
                        _ => return None,
                    };
                    let offset = (((word >> 15) & 0x7f) as i32) << 25 >> 25;
                    let offset = i64::from(offset) * i64::from(size);
                    let rt2 = (word >> 10) & 0x1f;
                    vec![
                        (float, rt, offset, size),
                        (float, rt2, offset + i64::from(size), size),
                    ]
                }
            };
            for (float, r, offset, size) in loaded {
                regs.insert((float, r), (offset, size));
                if !float && r == 0 {
                    base = false;
                }
            }
        }
        None
    }

    /// Either loads from `x0` and stores to `x8` alone, or a jump to
    /// `memcpy(x8, x0 + offset, size)`.
    fn getter_copies(
        &self,
        image: &Image,
        address: u64,
        is_memcpy: &dyn Fn(u64) -> bool,
    ) -> Option<(i64, i64)> {
        let mut regs: HashMap<(bool, u32), (i64, i32)> = HashMap::default();
        let mut parts = Vec::new();
        // The arguments of `memcpy` so far.
        let (mut to, mut from, mut length) = (false, None, None);
        for i in 0..24u64 {
            let at = address + 4 * i;
            let word = code_word(image, at)?;
            if is_protection_hint(word) {
                continue;
            }
            if word == 0xd65f_03c0 {
                return whole_copy(parts);
            }
            if is_b(word) {
                return (to && parts.is_empty() && is_memcpy(branch_target(word, at)))
                    .then_some((from?, length?));
            }
            // add x1, x0, #offset
            if word & 0xffc0_03ff == 0x9100_0001 && !to {
                from = Some(i64::from((word >> 10) & 0xfff));
                continue;
            }
            // mov x0, x8
            if word == 0xaa08_03e0 {
                to = true;
                continue;
            }
            // mov w2, #size
            if word & 0xffe0_001f == 0x5280_0002 {
                length = Some(i64::from((word >> 5) & 0xffff));
                continue;
            }
            let (load, float, targets, offset, size) = plain_access(word)?;
            let base = (word >> 5) & 0x1f;
            for (r, k) in targets.into_iter().zip(0i64..) {
                let offset = offset + k * i64::from(size);
                if load {
                    if base != 0 || to || (!float && (r == 0 || r == 8)) {
                        return None;
                    }
                    regs.insert((float, r), (offset, size));
                } else {
                    let &(from, n) = regs.get(&(float, r))?;
                    if base != 8 || n != size {
                        return None;
                    }
                    parts.push((offset, from, i64::from(size)));
                }
            }
        }
        None
    }

    fn setter_stores(
        &self,
        image: &Image,
        address: u64,
        is_write_barrier: &dyn Fn(u64) -> bool,
    ) -> Option<Vec<(bool, u32, i64, i32)>> {
        #[derive(Clone, Copy)]
        enum Val {
            This(i64),
            Param(u32),
        }
        let mut iregs: HashMap<u32, Val> = HashMap::default();
        let mut fregs: HashMap<u32, u32> = HashMap::default();
        iregs.insert(0, Val::This(0));
        for r in 1..8u32 {
            iregs.insert(r, Val::Param(r));
        }
        for r in 0..8u32 {
            fregs.insert(r, r);
        }
        let mut out: Vec<(bool, u32, i64, i32)> = Vec::new();
        let finish = |mut out: Vec<(bool, u32, i64, i32)>| -> Option<Vec<(bool, u32, i64, i32)>> {
            if out.is_empty() {
                return None;
            }
            out.sort_unstable();
            Some(out)
        };
        let push_store =
            |out: &mut Vec<(bool, u32, i64, i32)>, s: (bool, u32, i64, i32), dedup: bool| -> bool {
                if dedup && out.contains(&s) {
                    return true;
                }
                if out.iter().any(|o| (o.0, o.1) == (s.0, s.1)) {
                    return false;
                }
                out.push(s);
                true
            };
        for i in 0..16u64 {
            let at = address + 4 * i;
            let word = code_word(image, at)?;
            if is_protection_hint(word) {
                continue;
            }
            if word == 0xd65f_03c0 {
                return finish(out);
            }
            // Tail branch or call to a GC write barrier.
            if word & 0x7c00_0000 == 0x1400_0000 {
                let target = branch_target(word, at);
                if !is_write_barrier(target) {
                    return None;
                }
                let matched = match (iregs.get(&0), iregs.get(&1), iregs.get(&2)) {
                    (Some(&Val::This(off)), Some(&Val::Param(r)), _) => {
                        push_store(&mut out, (false, r, off, 8), true)
                    }
                    (Some(&Val::This(0)), Some(&Val::This(off)), Some(&Val::Param(r))) => {
                        push_store(&mut out, (false, r, off, 8), true)
                    }
                    (Some(&Val::This(off)), _, _) => {
                        out.iter().any(|&(f, _, o, sz)| !f && o == off && sz == 8)
                    }
                    _ => false,
                };
                if !matched {
                    return None;
                }
                if word & 0x8000_0000 == 0 {
                    return finish(out);
                }
                for r in 0..19u32 {
                    iregs.remove(&r);
                    fregs.remove(&r);
                }
                continue;
            }
            let rd = word & 0x1f;
            let rn = (word >> 5) & 0x1f;
            // Stack frame adjustment: `sub/add sp, sp, #imm`.
            if (word & 0xbf80_03ff) == 0x9100_03ff {
                continue;
            }
            // Callee-saved stack spills/reloads (`rn == 31`).
            if rn == 31
                && matches!(
                    word & 0x3b00_0000,
                    0x2900_0000 | 0x3900_0000 | 0x3800_0000 | 0x2800_0000
                )
            {
                continue;
            }
            // `mov xd, xm` / `mov wd, wm`.
            if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
                let rm = (word >> 16) & 0x1f;
                if let Some(&v) = iregs.get(&rm) {
                    iregs.insert(rd, v);
                } else {
                    iregs.remove(&rd);
                }
                continue;
            }
            // `add xd, xn, #imm12` (pointer offset from `this`).
            if word & 0x7f80_0000 == 0x1100_0000 {
                if let Some(&Val::This(base)) = iregs.get(&rn) {
                    let shift = (word >> 22) & 1;
                    let imm = i64::from((word >> 10) & 0xfff) << (shift * 12);
                    iregs.insert(rd, Val::This(base + imm));
                } else {
                    iregs.remove(&rd);
                }
                continue;
            }
            // `fmov sd, sn` / `fmov dd, dn`.
            if word & 0xffbf_fc00 == 0x1e20_4000 {
                if let Some(&v) = fregs.get(&rn) {
                    fregs.insert(rd, v);
                } else {
                    fregs.remove(&rd);
                }
                continue;
            }
            // `and wd, wn, #1` (normalizing a bool argument).
            if word & 0xffff_fc00 == 0x1200_0000 {
                if let Some(&v) = iregs.get(&rn) {
                    iregs.insert(rd, v);
                } else {
                    iregs.remove(&rd);
                }
                continue;
            }
            let Some(&Val::This(base)) = iregs.get(&rn) else {
                return None;
            };
            let rt = word & 0x1f;
            let imm = i64::from((word >> 10) & 0xfff);
            // STR (immediate, unsigned offset), integer and SIMD&FP.
            let single = match word & 0xffc0_0000 {
                0xf900_0000 => Some((false, 8)),
                0xb900_0000 => Some((false, 4)),
                0x7900_0000 => Some((false, 2)),
                0x3900_0000 => Some((false, 1)),
                0xfd00_0000 => Some((true, 8)),
                0xbd00_0000 => Some((true, 4)),
                _ => None,
            };
            // STUR / STR (immediate, pre-index / post-index), signed 9-bit offset.
            let unscaled_or_indexed = if single.is_none() && (word & 0x0020_0000 == 0) {
                let kind = (word >> 10) & 3; // 0 = STUR, 1 = post-index, 3 = pre-index
                if matches!(kind, 0 | 1 | 3) {
                    let ty = match word & 0xffc0_0000 {
                        0xf800_0000 => Some((false, 8)),
                        0xb800_0000 => Some((false, 4)),
                        0x7800_0000 => Some((false, 2)),
                        0x3800_0000 => Some((false, 1)),
                        0xfc00_0000 => Some((true, 8)),
                        0xbc00_0000 => Some((true, 4)),
                        _ => None,
                    };
                    ty.map(|(f, sz)| (f, sz, kind))
                } else {
                    None
                }
            } else {
                None
            };
            let stored: Vec<(bool, u32, i64, i32)> = if let Some((float, size)) = single {
                vec![(float, rt, base + imm * i64::from(size), size)]
            } else if let Some((float, size, kind)) = unscaled_or_indexed {
                let simm9 = i64::from((((word >> 12) & 0x1ff) as i32) << 23 >> 23);
                let store_off = if kind == 1 { base } else { base + simm9 };
                if kind == 1 || kind == 3 {
                    iregs.insert(rn, Val::This(base + simm9));
                }
                vec![(float, rt, store_off, size)]
            } else {
                // STP (signed offset): x, w, d and s pairs.
                let (float, size) = match word & 0xffc0_0000 {
                    0xa900_0000 => (false, 8),
                    0x2900_0000 => (false, 4),
                    0x6d00_0000 => (true, 8),
                    0x2d00_0000 => (true, 4),
                    _ => return None,
                };
                let offset = (((word >> 15) & 0x7f) as i32) << 25 >> 25;
                let offset = base + i64::from(offset) * i64::from(size);
                let rt2 = (word >> 10) & 0x1f;
                vec![
                    (float, rt, offset, size),
                    (float, rt2, offset + i64::from(size), size),
                ]
            };
            for (float, reg, offset, size) in stored {
                let param = if float {
                    *fregs.get(&reg)?
                } else {
                    match iregs.get(&reg) {
                        Some(&Val::Param(r)) => r,
                        _ => return None,
                    }
                };
                if !push_store(&mut out, (float, param, offset, size), false) {
                    return None;
                }
            }
        }
        None
    }

    fn static_getter(
        &self,
        image: &Image,
        address: u64,
        statics: i64,
        follow: &dyn Fn(u64) -> Option<u64>,
    ) -> Option<StaticGetter> {
        type Regs = HashMap<(bool, u32), Symbol>;
        // The registers on each way into an address: only forward
        // branches, so every way in is known when the address is reached.
        let mut incoming: HashMap<u64, Vec<Regs>> = HashMap::default();
        let mut current: Option<Regs> = Some(Regs::from_iter([((false, 8), Symbol::Result)]));
        let mut calls = Vec::new();
        let mut parts: Vec<(i64, i64, i64)> = Vec::new();
        let mut copied_from = None;
        let merge = |ways: Vec<Regs>| -> Regs {
            let mut ways = ways.into_iter();
            let mut first = ways.next().unwrap_or_default();
            for other in ways {
                first.retain(|k, v| other.get(k) == Some(v));
            }
            first
        };
        for i in 0..48u64 {
            let at = address + 4 * i;
            let mut ways: Vec<Regs> = incoming.remove(&at).unwrap_or_default();
            ways.extend(current.take());
            if ways.is_empty() {
                // Nothing reaches here.
                return None;
            }
            let mut regs = merge(ways);
            let word = code_word(image, at)?;
            if is_protection_hint(word) {
                current = Some(regs);
                continue;
            }
            let rd = word & 0x1f;
            let rn = (word >> 5) & 0x1f;
            if word == 0xd65f_03c0 {
                if !incoming.is_empty() {
                    return None;
                }
                let mut class = None;
                let mut loads = Vec::new();
                if let Some(class) = copied_from {
                    return Some(StaticGetter {
                        class,
                        loads,
                        copied: Some(whole_copy(parts)?),
                        calls,
                    });
                }
                for (&(float, r), &v) in &regs {
                    if let Symbol::Field(var, offset, size) = v
                        && r < 8
                    {
                        if class.is_some_and(|c| c != var) {
                            return None;
                        }
                        class = Some(var);
                        loads.push((float, r, offset, size));
                    }
                }
                loads.sort_unstable();
                return Some(StaticGetter {
                    class: class?,
                    loads,
                    copied: None,
                    calls,
                });
            }
            // adrp
            if word & 0x9f00_0000 == 0x9000_0000 {
                let imm = (((word >> 5) & 0x7_ffff) << 2) | ((word >> 29) & 3);
                let imm = ((imm << 11) as i32 >> 11) as i64;
                let page = (at & !0xfff).wrapping_add((imm << 12) as u64);
                regs.insert((false, rd), Symbol::Const(page));
                current = Some(regs);
                continue;
            }
            // add xd, xn, #imm
            if word & 0xff80_0000 == 0x9100_0000 {
                let imm = u64::from((word >> 10) & 0xfff) << (((word >> 22) & 1) * 12);
                match regs.get(&(false, rn)) {
                    Some(Symbol::Const(c)) => {
                        let c = *c;
                        regs.insert((false, rd), Symbol::Const(c + imm));
                    }
                    _ if rn == 31 => {}
                    _ => {
                        regs.remove(&(false, rd));
                    }
                }
                current = Some(regs);
                continue;
            }
            // mov xd, xm / mov wd, wm (orr with the zero register).
            if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
                let m = (word >> 16) & 0x1f;
                match regs.get(&(false, m)).copied() {
                    Some(v) if word >> 31 == 1 || matches!(v, Symbol::Field(_, _, n) if n <= 4) => {
                        regs.insert((false, rd), v);
                    }
                    _ => {
                        regs.remove(&(false, rd));
                    }
                }
                current = Some(regs);
                continue;
            }
            // movz / movn (a constant nothing here reads as an address).
            if word & 0x1f80_0000 == 0x1280_0000 {
                regs.remove(&(false, rd));
                current = Some(regs);
                continue;
            }
            // bl: the first argument says what it is about.
            if is_bl(word) {
                let about = match regs.get(&(false, 0)) {
                    Some(Symbol::Variable(v)) => (*v, false),
                    Some(Symbol::Class(v)) => (*v, true),
                    _ => return None,
                };
                calls.push((branch_target(word, at), about.0, about.1));
                // Caller-saved registers.
                regs.retain(|&(float, r), _| !float && (19..=28).contains(&r));
                current = Some(regs);
                continue;
            }
            // Forward branches: b, b.cond, cbz/cbnz, tbz/tbnz.
            let target = if is_b(word) {
                Some(branch_target(word, at))
            } else if word & 0xff00_0010 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
                let imm = (((word >> 5) & 0x7_ffff) as i32) << 13 >> 11;
                Some(at.wrapping_add_signed(i64::from(imm)))
            } else if word & 0x7e00_0000 == 0x3600_0000 {
                let imm = (((word >> 5) & 0x3fff) as i32) << 18 >> 16;
                Some(at.wrapping_add_signed(i64::from(imm)))
            } else {
                None
            };
            if let Some(target) = target {
                if target <= at || target > address + 4 * 48 {
                    return None;
                }
                incoming.entry(target).or_default().push(regs.clone());
                if !is_b(word) {
                    current = Some(regs);
                }
                continue;
            }
            // Loads and stores.
            if word & 0x0a00_0000 != 0x0800_0000 {
                return None;
            }
            let pair = word & 0x3800_0000 == 0x2800_0000;
            let float = (word >> 26) & 1 == 1;
            let load = (word >> 22) & 1 == 1 || (!pair && (word >> 23) & 1 == 1 && !float);
            let rt2 = (word >> 10) & 0x1f;
            if rn == 31 {
                // The stack: saved registers.
                if load {
                    regs.remove(&(float, rd));
                    if pair {
                        regs.remove(&(float, rt2));
                    }
                }
                current = Some(regs);
                continue;
            }
            let base = regs.get(&(false, rn)).copied();
            if !load && base == Some(Symbol::Result) {
                // Only where every way passes.
                if !incoming.is_empty() {
                    return None;
                }
                let (_, _, sources, to, size) = plain_access(word)?;
                for (r, k) in sources.into_iter().zip(0i64..) {
                    let Some(&Symbol::Field(var, from, n)) = regs.get(&(float, r)) else {
                        return None;
                    };
                    if n != size || copied_from.is_some_and(|c| c != var) {
                        return None;
                    }
                    copied_from = Some(var);
                    parts.push((to + k * i64::from(size), from, i64::from(size)));
                }
                current = Some(regs);
                continue;
            }
            if !load {
                // Only the method's own initialised flag.
                if !matches!(base, Some(Symbol::Const(_))) {
                    return None;
                }
                current = Some(regs);
                continue;
            }
            // Unsigned offset forms only past the base.
            let (offsets, size): (Vec<i64>, i32) = if pair {
                if word & 0x0180_0000 != 0x0100_0000 {
                    return None;
                }
                let size = match (word >> 30, float) {
                    (2, false) => 8,
                    (0, false) | (0, true) => 4,
                    (1, true) => 8,
                    (2, true) => 16,
                    _ => return None,
                };
                let offset =
                    i64::from((((word >> 15) & 0x7f) as i32) << 25 >> 25) * i64::from(size);
                (vec![offset, offset + i64::from(size)], size)
            } else {
                if word & 0x3b00_0000 != 0x3900_0000 {
                    return None;
                }
                let mut scale = word >> 30;
                if float && (word >> 23) & 1 == 1 {
                    scale = 4;
                }
                let size = 1i32 << scale;
                (
                    vec![i64::from((word >> 10) & 0xfff) * i64::from(size)],
                    size,
                )
            };
            let targets: Vec<u32> = if pair { vec![rd, rt2] } else { vec![rd] };
            for (r, offset) in targets.into_iter().zip(offsets) {
                let value = match base {
                    Some(Symbol::Const(c)) if size == 8 && !float => {
                        follow(c.wrapping_add(offset as u64)).map(Symbol::Variable)
                    }
                    Some(Symbol::Variable(v)) if offset == 0 && size == 8 && !float => {
                        Some(Symbol::Class(v))
                    }
                    Some(Symbol::Class(v)) if offset == statics && size == 8 && !float => {
                        Some(Symbol::Statics(v))
                    }
                    Some(Symbol::Statics(v)) => Some(Symbol::Field(v, offset, size)),
                    _ => None,
                };
                match value {
                    Some(v) => {
                        regs.insert((float, r), v);
                    }
                    None => {
                        regs.remove(&(float, r));
                    }
                }
            }
            current = Some(regs);
        }
        None
    }

    fn raiser_scan<'i>(&self, image: &Image<'i>, address: u64) -> (Vec<&'i str>, Vec<u64>) {
        let mut pages = [None::<u64>; 32];
        let mut strings: Vec<&'i str> = Vec::new();
        let mut callees = Vec::new();
        for i in 0..16u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if word & 0x9f00_0000 == 0x9000_0000 {
                let rd = (word & 31) as usize;
                let imm = i64::from((((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3));
                let page = (imm << 43) >> 43;
                pages[rd] = (at & !0xfff).checked_add_signed(page * 4096);
            } else if word & 0xffc0_0000 == 0x9100_0000 {
                let rn = ((word >> 5) & 31) as usize;
                let imm = u64::from((word >> 10) & 0xfff);
                if let Some(base) = pages[rn]
                    && let Some(text) = image.c_string(base + imm)
                {
                    strings.push(text);
                }
            } else if is_bl(word) {
                callees.push(branch_target(word, at));
            } else if is_b(word) {
                callees.push(branch_target(word, at));
                break;
            } else if word & 0xffff_fc1f == 0xd65f_0000 {
                break;
            }
        }
        (strings, callees)
    }

    fn vtable_offset(&self, image: &Image, start: u64) -> Option<i64> {
        let mut previous = 0u32;
        let mut shifted = None;
        for i in 0..96u64 {
            let word = code_word(image, start + 4 * i)?;
            let extended = previous & 0xffe0_0000 == 0x8b20_0000 && (previous >> 10) & 7 == 4;
            let plain = previous & 0xff20_0000 == 0x8b00_0000 && (previous >> 10) & 0x3f == 4;
            // add xd, xn, #imm after an index scaled by 16.
            if word & 0xffc0_0000 == 0x9100_0000 {
                let imm = i64::from((word >> 10) & 0xfff);
                if extended {
                    return Some(imm);
                }
                if plain && shifted.is_none() {
                    // That one reads `.method`, 8 bytes in.
                    shifted = Some(imm - 8);
                }
            } else if word & 0xffc0_0000 == 0xf940_0000 && (extended || plain) && shifted.is_none()
            {
                // Folded `ldr xD, [xN, #(vtable + 8)]` reading `.method` directly (v24).
                let imm = i64::from((word >> 10) & 0xfff) * 8;
                if imm >= 8 {
                    shifted = Some(imm - 8);
                }
            }
            previous = word;
        }
        shifted
    }

    fn static_fields_offset(&self, image: &Image, address: u64) -> Option<i64> {
        let address = skip_hints(image, address);
        // `ldr x0, [x0, #static_fields]`.
        image
            .u32_at(address)
            .filter(|w| w & 0xffc0_03ff == 0xf940_0000)
            .map(|w| i64::from((w >> 10) & 0xfff) * 8)
    }

    fn readable(&self, image: &Image, start: u64, end: u64) -> bool {
        // Bits 25 to 28 name the instruction's group: 0 to 3 are reserved or
        // vector extensions the runtime is not built for; zeros fill gaps.
        (start..end).step_by(4).all(|a| {
            image
                .bytes(a, 4)
                .and_then(|b| b.try_into().ok())
                .map(u32::from_le_bytes)
                .is_some_and(|i| i == 0 || i >> 25 & 0xf > 3)
        })
    }

    fn leaves(&self, image: &Image, target: u64, end: u64) -> bool {
        let mut at = target;
        while at < end {
            if let Some(w) = code_word(image, at)
                && (w & 0xffff_fc1f == 0xd65f_0000
                    || w & 0xffff_fc1f == 0xd61f_0000
                    || (is_b(w) && !(target..end).contains(&branch_target(w, at))))
            {
                return true;
            }
            at += 4;
        }
        false
    }

    fn last_call(&self, image: &Image, end: u64) -> Option<u64> {
        let w = code_word(image, end.checked_sub(4)?)?;
        is_bl(w).then(|| branch_target(w, end - 4))
    }

    /// Undoes Cortex-A53 erratum 843419 veneers (`b veneer` -> `<inst>; b next`)
    /// by restoring the non-PC-relative instruction in place.
    fn unpatch_veneers(&self, image: &Image, bytes: &mut [u8]) {
        let is_pc_relative = |w: u32| {
            // adr/adrp, branches, ldr (literal)
            w & 0x1f00_0000 == 0x1000_0000
                || w & 0x1c00_0000 == 0x1400_0000
                || w & 0x3b00_0000 == 0x1800_0000
        };
        for (base, offset, size) in image.executable_segments() {
            let mut delta = 0u64;
            while delta + 4 <= size {
                let at = base + delta;
                if let Some(word) = code_word(image, at)
                    && is_b(word)
                {
                    let target = branch_target(word, at);
                    if let (Some(orig), Some(back)) =
                        (code_word(image, target), code_word(image, target + 4))
                        && is_b(back)
                        && branch_target(back, target + 4) == at + 4
                        && !is_pc_relative(orig)
                    {
                        let pos = (offset + delta) as usize;
                        if let Some(slot) = bytes.get_mut(pos..pos + 4) {
                            slot.copy_from_slice(&orig.to_le_bytes());
                        }
                    }
                }
                delta += 4;
            }
        }
    }

    fn respell_instructions(&self, image: &Image, bytes: &mut [u8]) {
        for (_, offset, size) in image.executable_segments() {
            let range = offset as usize..offset.saturating_add(size) as usize;
            let Some(code) = bytes.get_mut(range) else {
                continue;
            };
            for slot in code.chunks_exact_mut(4) {
                let word = u32::from_le_bytes([slot[0], slot[1], slot[2], slot[3]]);
                slot.copy_from_slice(&respell_min_max(word).to_le_bytes());
            }
        }
    }

    fn float_op(&self, image: &Image, address: u64) -> Option<FloatOp> {
        decode_float_op(code_word(image, address)?)
    }

    fn float_cond_instr(&self, image: &Image, address: u64) -> Option<FloatCondInstr> {
        decode_float_cond_instr(code_word(image, address)?, address)
    }

    fn next_cset_after_fcmp(&self, image: &Image, fcmp_addr: u64) -> Option<(u64, bool)> {
        for step in 1..=16u64 {
            let addr = fcmp_addr.wrapping_add(step * 4);
            let word = code_word(image, addr)?;
            if let Some(instr) = decode_float_cond_instr(word, addr) {
                return match instr {
                    FloatCondInstr::Cset { nan_true } => Some((addr, nan_true)),
                    _ => None,
                };
            }
            if is_arm64_nzcv_or_control(word) {
                return None;
            }
        }
        None
    }

    fn float_flag_conds(&self, image: &Image, address: u64) -> Vec<u8> {
        let mut found = Vec::new();
        let Some(word) = code_word(image, address) else {
            return found;
        };
        found.extend(arm64_flag_cond(word));
        if !matches!(
            decode_float_cond_instr(word, address),
            Some(FloatCondInstr::Compare | FloatCondInstr::CondCompare { .. })
        ) {
            return found;
        }
        for step in 1..=16u64 {
            let Some(word) = code_word(image, address.wrapping_add(step * 4)) else {
                break;
            };
            found.extend(arm64_flag_cond(word));
            if is_arm64_nzcv_or_control(word)
                || matches!(
                    decode_float_cond_instr(word, 0),
                    Some(FloatCondInstr::Compare | FloatCondInstr::CondCompare { .. })
                )
            {
                break;
            }
        }
        found
    }

    fn moved_float_order_nan(
        &self,
        image: &Image,
        address: u64,
        below: Option<u32>,
        above: Option<u32>,
        strict: bool,
    ) -> Option<bool> {
        if below.is_none() && above.is_none() {
            return None;
        }
        for step in 1..=16u64 {
            let at = address.wrapping_sub(step * 4);
            let word = code_word(image, at)?;
            if word & 0x1c00_0000 == 0x1400_0000 {
                return None;
            }
            let mut found = self
                .float_flag_conds(image, at)
                .into_iter()
                .filter(|&c| arm64_compares_so(word, c, below, above, strict))
                .filter_map(|c| arm64_float_order_nan(c, strict));
            if let Some(nan) = found.next() {
                return found.all(|n| n == nan).then_some(nan);
            }
        }
        None
    }
}

/// The condition code an AArch64 instruction reads the flags with.
fn arm64_flag_cond(word: u32) -> Option<u8> {
    // B.cond
    if word & 0xff00_0010 == 0x5400_0000 {
        return Some((word & 0xf) as u8);
    }
    // FCSEL, FCCMP; CSEL and its kin; CCMP, CCMN
    (matches!(word & 0xff20_0c00, 0x1e20_0c00 | 0x1e20_0400)
        || word & 0x3fe0_0800 == 0x1a80_0000
        || word & 0x3fe0_0410 == 0x3a40_0000)
        .then_some((word >> 12 & 0xf) as u8)
}

/// What a float comparison is for NaNs that is, for numbers, the condition
/// `cond` or its opposite. `strict` when it is `<`, not `<=`.
pub fn arm64_float_order_nan(cond: u8, strict: bool) -> Option<bool> {
    let strict_cond = match cond {
        // CC(3), MI(4), HI(8), LT(11), GT(12)
        3 | 4 | 8 | 11 | 12 => true,
        // CS(2), PL(5), LS(9), GE(10), LE(13)
        2 | 5 | 9 | 10 | 13 => false,
        _ => return None,
    };
    Some(arm64_float_cond_nan_true(cond)? ^ (strict != strict_cond))
}

/// Whether the compare `word` read with `cond` is `below < above`, or `<=`
/// when not `strict`. A side in no float register is `None`.
fn arm64_compares_so(
    word: u32,
    cond: u8,
    below: Option<u32>,
    above: Option<u32>,
    strict: bool,
) -> bool {
    // FCMP, FCMPE
    if word & 0xff20_fc07 != 0x1e20_2000 {
        return false;
    }
    let first = Some(word >> 5 & 31);
    let second = (word & 8 == 0).then_some(word >> 16 & 31);
    // HI(8), LS(9), GT(12), LE(13) ask whether the first is above
    let (low, high) = if matches!(cond, 8 | 9 | 12 | 13) == strict {
        (second, first)
    } else {
        (first, second)
    };
    (below.is_none() || below == low) && (above.is_none() || above == high)
}

/// What the order in a condition of two halves is for NaNs: `x >= y` when
/// not `strict`, else `x < y`, beside the `x == y` that is false for them.
pub fn arm64_float_half_nan(cond: u8, strict: bool) -> Option<bool> {
    match cond {
        // HI(8), LS(9) read C, which NaNs set
        8 | 9 => Some(!strict),
        // GT(12), LE(13) read N == V, which NaNs make false
        12 | 13 => Some(strict),
        _ => None,
    }
}

/// `fmax s4, s3, s4` as `fmax s4, s4, s3`, and the same for `fmin`, `fmaxnm`
/// and `fminnm`. Ghidra copies the first operand to the destination before it
/// compares, which loses the second one when it is the destination.
fn respell_min_max(word: u32) -> u32 {
    let (to, first, second) = (word & 31, word >> 5 & 31, word >> 16 & 31);
    if word & 0xff20_cc00 != 0x1e20_4800 || to != second {
        return word;
    }
    word & !(31 << 5 | 31 << 16) | second << 5 | first << 16
}

/// Truth value of an AArch64 condition code (`0..=13`) when `FCMP`/`FCMPE`
/// compared an unordered (NaN) pair, which sets `NZCV = 0011` (`N=0, Z=0, C=1, V=1`).
pub fn arm64_float_cond_nan_true(cond: u8) -> Option<bool> {
    match cond {
        // NE(1), CS/HS(2), PL(5), VS(6), HI(8), LT(11), LE(13) -> true
        1 | 2 | 5 | 6 | 8 | 11 | 13 => Some(true),
        // EQ(0), CC/LO(3), MI(4), VC(7), LS(9), GE(10), GT(12) -> false
        0 | 3 | 4 | 7 | 9 | 10 | 12 => Some(false),
        _ => None,
    }
}

/// Decodes AArch64 instructions that test or produce floating-point comparisons.
fn decode_float_cond_instr(word: u32, addr: u64) -> Option<FloatCondInstr> {
    // B.cond: 0101_0100 | imm19[23:5] | 0 | cond[3:0]
    if word & 0xff00_0010 == 0x5400_0000 {
        let cond = (word & 0xf) as u8;
        let nan_true = arm64_float_cond_nan_true(cond)?;
        let offset = (((word >> 5) & 0x7_ffff) as i64) << 45 >> 43;
        return Some(FloatCondInstr::Branch {
            target: addr.wrapping_add_signed(offset),
            nan_true,
        });
    }
    // FCSEL: 0001_1110 | ftype[23:22] | 1 | Rm[20:16] | cond[15:12] | 11 | Rn[9:5] | Rd[4:0]
    if word & 0xff20_0c00 == 0x1e20_0c00 {
        let ftype = (word >> 22) & 3;
        if ftype > 1 {
            return None;
        }
        let cond = ((word >> 12) & 0xf) as u8;
        return Some(FloatCondInstr::Select {
            nan_true: arm64_float_cond_nan_true(cond)?,
        });
    }
    // CSEL / CSINC / CSINV / CSNEG (including CSET / CSETM aliases):
    // sf[31] | op[30] | 0 | 1101_0100 | Rm[20:16] | cond[15:12] | 0 | o2[10] | Rn[9:5] | Rd[4:0]
    if word & 0x3fe0_0800 == 0x1a80_0000 {
        let cond = ((word >> 12) & 0xf) as u8;
        let nan_true = arm64_float_cond_nan_true(cond)?;
        let op = (word >> 30) & 1;
        let o2 = (word >> 10) & 1;
        let rm = (word >> 16) & 0x1f;
        let rn = (word >> 5) & 0x1f;
        if rn == 31 && rm == 31 {
            // CSET: CSINC Rd, wzr/xzr, wzr/xzr, invert(cond) (op=0, o2=1)
            // CSETM: CSINV Rd, wzr/xzr, wzr/xzr, invert(cond) (op=1, o2=0)
            // Both write 0 when the encoded `cond` is true and 1/-1 when false.
            if (op == 0 && o2 == 1) || (op == 1 && o2 == 0) {
                return Some(FloatCondInstr::Cset {
                    nan_true: !nan_true,
                });
            }
            return None;
        }
        return Some(FloatCondInstr::Select { nan_true });
    }
    // FCMP / FCMPE: 0001_1110 | ftype[23:22] | 1 | Rm[20:16] | 001000 | Rn[9:5] | opc[4:3] | 000
    if word & 0xff20_fc07 == 0x1e20_2000 {
        let ftype = (word >> 22) & 3;
        if ftype <= 1 {
            return Some(FloatCondInstr::Compare);
        }
        return None;
    }
    // FMAX / FMIN / FMAXNM / FMINNM (scalar floating-point 2-source):
    // 0001_1110 | ftype[23:22] | 1 | Rm[20:16] | opcode[15:12] | 10 | Rn[9:5] | Rd[4:0]
    if word & 0xff20_0c00 == 0x1e20_0800 {
        let ftype = (word >> 22) & 3;
        if ftype > 1 {
            return None;
        }
        return match (word >> 12) & 0xf {
            4 => Some(FloatCondInstr::MinMax {
                is_max: true,
                is_nm: false,
            }),
            5 => Some(FloatCondInstr::MinMax {
                is_max: false,
                is_nm: false,
            }),
            6 => Some(FloatCondInstr::MinMax {
                is_max: true,
                is_nm: true,
            }),
            7 => Some(FloatCondInstr::MinMax {
                is_max: false,
                is_nm: true,
            }),
            _ => None,
        };
    }
    // FCCMP / FCCMPE: 0001_1110 | ftype[23:22] | 1 | Rm[20:16] | cond[15:12] | 01 | Rn[9:5] | op[4] | nzcv[3:0]
    if word & 0xff20_0c00 == 0x1e20_0400 {
        let ftype = (word >> 22) & 3;
        if ftype > 1 {
            return None;
        }
        let cond = ((word >> 12) & 0xf) as u8;
        return Some(FloatCondInstr::CondCompare {
            nan_true: arm64_float_cond_nan_true(cond)?,
            nzcv: (word & 0xf) as u8,
        });
    }
    None
}

/// Conservative check for AArch64 instructions that modify NZCV flags or transfer
/// control (branches, calls, returns, traps).
fn is_arm64_nzcv_or_control(word: u32) -> bool {
    // Branches, exception generation, system instructions (includes B/BL, B.cond,
    // CBZ/CBNZ, TBZ/TBNZ, BR/BLR/RET, SVC/BRK/HLT, MSR NZCV).
    if word & 0x1c00_0000 == 0x1400_0000 {
        return true;
    }
    // ADDS/SUBS (immediate): sf | op | S=1 | 10001 ...
    if word & 0x3f00_0000 == 0x3100_0000 {
        return true;
    }
    // ADDS/SUBS (shifted/extended reg): sf | op | S=1 | 01011 ...
    if word & 0x3f00_0000 == 0x2b00_0000 {
        return true;
    }
    // ANDS (immediate): sf | 11 | 100100 ...
    if word & 0x7f80_0000 == 0x7200_0000 {
        return true;
    }
    // ANDS/BICS (shifted register): sf | 11 | 01010 ...
    if word & 0x7f00_0000 == 0x6a00_0000 {
        return true;
    }
    // ADCS/SBCS: sf | op | S=1 | 11010000 ...
    if word & 0x3fe0_fc00 == 0x3a00_0000 {
        return true;
    }
    // CCMP/CCMN (register/immediate): sf | op | 1 | 11010010 ...
    if word & 0x3fe0_0400 == 0x3a40_0000 {
        return true;
    }
    // RMIF / SETF8 / SETF16: 0011_1010_0000_0000 ...
    if word & 0x7fe0_0000 == 0x3a00_0000 {
        return true;
    }
    false
}

/// Decodes AArch64 `FRINT*` (float-to-float rounding) and `FCVT{N,P,M,Z,A}{S,U}`
/// (float-to-integer conversion) instruction words.
fn decode_float_op(word: u32) -> Option<FloatOp> {
    // FRINT*: 0001_1110 | ftype[23:22] | 1 | opcode[20:15] | 10000 | Rn | Rd
    if word & 0xff20_7c00 == 0x1e20_4000 {
        let single = match (word >> 22) & 3 {
            0 => true,
            1 => false,
            _ => return None,
        };
        let kind = match (word >> 15) & 0x3f {
            0x08 => FloatRoundKind::NearestEven, // frintn
            0x09 => FloatRoundKind::Ceil,        // frintp
            0x0a => FloatRoundKind::Floor,       // frintm
            0x0b => FloatRoundKind::Trunc,       // frintz
            0x0c => FloatRoundKind::NearestAway, // frinta
            _ => return None,
        };
        return Some(FloatOp::FloatToFloat { kind, single });
    }
    // FCVT{N,P,M,Z,A}{S,U}: sf[31] | 00 | 11110 | ftype[23:22] | 1 | rmode[20:19] | opc[18:16] | 000000 | Rn | Rd
    if word & 0x7f20_fc00 == 0x1e20_0000 {
        let ftype = (word >> 22) & 3;
        if ftype > 1 {
            return None;
        }
        let wide = (word >> 31) != 0;
        let rmode = (word >> 19) & 3;
        let opcode = (word >> 16) & 7;
        let (kind, unsigned) = match (rmode, opcode) {
            (0, 0) => (FloatRoundKind::NearestEven, false), // fcvtns
            (0, 1) => (FloatRoundKind::NearestEven, true),  // fcvtnu
            (1, 0) => (FloatRoundKind::Ceil, false),        // fcvtps
            (1, 1) => (FloatRoundKind::Ceil, true),         // fcvtpu
            (2, 0) => (FloatRoundKind::Floor, false),       // fcvtms
            (2, 1) => (FloatRoundKind::Floor, true),        // fcvtmu
            (3, 0) => (FloatRoundKind::Trunc, false),       // fcvtzs
            (3, 1) => (FloatRoundKind::Trunc, true),        // fcvtzu
            (0, 4) => (FloatRoundKind::NearestAway, false), // fcvtas
            (0, 5) => (FloatRoundKind::NearestAway, true),  // fcvtau
            _ => return None,
        };
        return Some(FloatOp::FloatToInt {
            kind,
            unsigned,
            wide,
        });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_condition_of_an_instruction_on_the_flags() {
        assert_eq!(arm64_flag_cond(0x5400_00ed), Some(13)); // b.le
        assert_eq!(arm64_flag_cond(0x1a80_c020), Some(12)); // csel w0, w1, w0, gt
        assert_eq!(arm64_flag_cond(0x9a81_1000), Some(1)); // csel x0, x0, x1, ne
        assert_eq!(arm64_flag_cond(0x1e21_4c00), Some(4)); // fcsel s0, s0, s1, mi
        assert_eq!(arm64_flag_cond(0x1e21_c400), Some(12)); // fccmp s0, s1, #0, gt
        assert_eq!(arm64_flag_cond(0x7a41_b000), Some(11)); // ccmp w0, w1, #0, lt
        assert_eq!(arm64_flag_cond(0x1e21_2000), None); // fcmp s0, s1
        assert_eq!(arm64_flag_cond(0x0b01_0000), None); // add w0, w0, w1
    }

    #[test]
    fn half_of_a_float_condition_gives_the_condition_for_nan() {
        // `gt` is `!(x == y || x < y)`, `ls` is `x == y || !(x >= y)`.
        for (cond, strict) in [(12, true), (13, true), (8, true), (9, true)] {
            let below = arm64_float_half_nan(cond, strict).unwrap();
            assert_eq!(arm64_float_half_nan(cond, !strict), Some(!below));
            let holds = below ^ matches!(cond, 8 | 12);
            assert_eq!(arm64_float_cond_nan_true(cond), Some(holds));
        }
        assert_eq!(arm64_float_half_nan(4, true), None);
    }

    #[test]
    fn knows_the_order_a_float_compare_is_read_for() {
        // fcmp s14, s0: `hi` is s0 < s14, `ls` is s14 <= s0, `mi` is s14 < s0
        let compare = 0x1e20_21c0;
        assert!(arm64_compares_so(compare, 8, Some(0), Some(14), true));
        assert!(!arm64_compares_so(compare, 8, Some(14), Some(0), true));
        assert!(arm64_compares_so(compare, 9, Some(14), Some(0), false));
        assert!(arm64_compares_so(compare, 4, Some(14), Some(0), true));
        assert!(arm64_compares_so(compare, 8, None, Some(14), true));
        assert!(!arm64_compares_so(compare, 8, None, Some(3), true));
        // fcmp s14, #0.0 has no second register
        assert!(!arm64_compares_so(0x1e20_21c8, 8, Some(0), Some(14), true));
        assert!(arm64_compares_so(0x1e20_21c8, 8, None, Some(14), true));
        // fcsel is no compare
        assert!(!arm64_compares_so(0x1e22_cc00, 12, None, Some(0), true));
    }

    #[test]
    fn a_float_order_keeps_what_its_condition_does_with_nan() {
        // `b.le` after `fcmp x, limit` jumps for NaN: `limit < x`, which
        // stays, does not hold.
        assert_eq!(arm64_float_order_nan(13, true), Some(false));
        assert_eq!(arm64_float_order_nan(13, false), Some(true));
        // `b.gt` does not jump: `x <= limit`, its opposite, holds.
        assert_eq!(arm64_float_order_nan(12, true), Some(false));
        assert_eq!(arm64_float_order_nan(12, false), Some(true));
        // `b.pl` jumps where `b.ge` does not.
        assert_eq!(arm64_float_order_nan(5, false), Some(true));
        assert_eq!(arm64_float_order_nan(10, false), Some(false));
        // Equality is no order.
        assert_eq!(arm64_float_order_nan(0, true), None);
    }

    #[test]
    fn finds_the_epilogue_that_puts_back_what_was_saved() {
        let code = [
            0xa9be_4ff4, // stp x20, x19, [sp, #-32]!
            0xf900_0bfe, // str x30, [sp, #16]
            0xaa00_03f3, // mov x19, x0
            0x9400_0010, // bl
            0xf940_0bfe, // ldr x30, [sp, #16]
            0xa8c2_4ff4, // ldp x20, x19, [sp], #32
            0xd65f_03c0, // ret
            0xaa13_03e0, // mov x0, x19
        ];
        assert_eq!(epilogue_of(&code), Some((4, 7)));
        // Without the load of x30 it is not whole.
        let mut part = code;
        part[4] = 0xd503_201f;
        assert_eq!(epilogue_of(&part), None);
        // Nothing saved: the return alone.
        assert_eq!(epilogue_of(&[0xaa13_03e0, 0xd65f_03c0]), Some((1, 2)));
    }

    #[test]
    fn an_epilogue_puts_back_floating_point_registers() {
        let code = [
            0xd100_83ff, // sub sp, sp, #32
            0x6d01_23e9, // stp d9, d8, [sp, #16]
            0xf900_03fe, // str x30, [sp]
            0x9400_0010, // bl
            0x6d41_23e9, // ldp d9, d8, [sp, #16]
            0xf940_03fe, // ldr x30, [sp]
            0x9100_83ff, // add sp, sp, #32
            0xd65f_03c0, // ret
        ];
        assert_eq!(epilogue_of(&code), Some((4, 8)));
        let mut part = code;
        part[4] = 0xd503_201f;
        assert_eq!(epilogue_of(&part), None);
    }

    #[test]
    fn decodes_arm64_float_rounding_instructions() {
        // frintm d0, d11
        assert_eq!(
            decode_float_op(0x1e65_4160),
            Some(FloatOp::FloatToFloat {
                kind: FloatRoundKind::Floor,
                single: false,
            })
        );
        // frintp d0, d11
        assert_eq!(
            decode_float_op(0x1e64_c160),
            Some(FloatOp::FloatToFloat {
                kind: FloatRoundKind::Ceil,
                single: false,
            })
        );
        // frintp s0, s8
        assert_eq!(
            decode_float_op(0x1e24_c100),
            Some(FloatOp::FloatToFloat {
                kind: FloatRoundKind::Ceil,
                single: true,
            })
        );
        // frintm s0, s8
        assert_eq!(
            decode_float_op(0x1e25_4100),
            Some(FloatOp::FloatToFloat {
                kind: FloatRoundKind::Floor,
                single: true,
            })
        );
        // fcvtzs x8, d0
        assert_eq!(
            decode_float_op(0x9e78_0008),
            Some(FloatOp::FloatToInt {
                kind: FloatRoundKind::Trunc,
                unsigned: false,
                wide: true,
            })
        );
        // fcvtps w9, s8
        assert_eq!(
            decode_float_op(0x1e28_0109),
            Some(FloatOp::FloatToInt {
                kind: FloatRoundKind::Ceil,
                unsigned: false,
                wide: false,
            })
        );
        // fcvtms w9, s8
        assert_eq!(
            decode_float_op(0x1e30_0109),
            Some(FloatOp::FloatToInt {
                kind: FloatRoundKind::Floor,
                unsigned: false,
                wide: false,
            })
        );
        // fcvtzu x0, d0 (0x9e79_0000)
        assert_eq!(
            decode_float_op(0x9e79_0000),
            Some(FloatOp::FloatToInt {
                kind: FloatRoundKind::Trunc,
                unsigned: true,
                wide: true,
            })
        );
    }

    #[test]
    fn decodes_arm64_float_condition_instructions() {
        // Verify all 14 ARM64 condition codes on unordered NZCV = 0011.
        let expected = [
            (0, false),  // EQ
            (1, true),   // NE
            (2, true),   // CS/HS
            (3, false),  // CC/LO
            (4, false),  // MI
            (5, true),   // PL
            (6, true),   // VS
            (7, false),  // VC
            (8, true),   // HI
            (9, false),  // LS
            (10, false), // GE
            (11, true),  // LT
            (12, false), // GT
            (13, true),  // LE
        ];
        for (cond, nan_true) in expected {
            assert_eq!(arm64_float_cond_nan_true(cond), Some(nan_true));
        }
        assert_eq!(arm64_float_cond_nan_true(14), None);
        assert_eq!(arm64_float_cond_nan_true(15), None);

        // b.ls 0x2ca5f5c at 0x2ca5df4 (PlayLaunchScale)
        assert_eq!(
            decode_float_cond_instr(0x5400_0b49, 0x2ca5_df4),
            Some(FloatCondInstr::Branch {
                target: 0x2ca5_f5c,
                nan_true: false,
            })
        );
        // b.mi 0x2ca5f5c at 0x2ca5e5c (PlayLaunchScale)
        assert_eq!(
            decode_float_cond_instr(0x5400_0804, 0x2ca5_e5c),
            Some(FloatCondInstr::Branch {
                target: 0x2ca5_f5c,
                nan_true: false,
            })
        );
        // b.pl 0x2cc8714 at 0x2cc86e4 (AssignReturnLane)
        assert_eq!(
            decode_float_cond_instr(0x5400_0185, 0x2cc8_6e4),
            Some(FloatCondInstr::Branch {
                target: 0x2cc8_714,
                nan_true: true,
            })
        );
        // b.ge 0x2b995e8 at 0x2b995c8 (GetFPSColor)
        assert_eq!(
            decode_float_cond_instr(0x5400_010a, 0x2b99_5c8),
            Some(FloatCondInstr::Branch {
                target: 0x2b99_5e8,
                nan_true: false,
            })
        );
        // Negative offset b.hi -8 at 0x1000
        assert_eq!(
            decode_float_cond_instr(0x54ff_ffc8, 0x1000),
            Some(FloatCondInstr::Branch {
                target: 0x0ff8,
                nan_true: true,
            })
        );
        // fcsel s0, s0, s2, gt (PlayLaunchScale)
        assert_eq!(
            decode_float_cond_instr(0x1e22_cc00, 0x2ca5_e54),
            Some(FloatCondInstr::Select { nan_true: false })
        );
        // csel x10, x11, x10, mi (AssignReturnLane)
        assert_eq!(
            decode_float_cond_instr(0x9a8a_416a, 0x2cc8_6c4),
            Some(FloatCondInstr::Select { nan_true: false })
        );
        // cset w0, mi == csinc w0, wzr, wzr, pl (Program.Near)
        assert_eq!(
            decode_float_cond_instr(0x1a9f_57e0, 0x4ace_74),
            Some(FloatCondInstr::Cset { nan_true: false })
        );
        // cset w0, hi == csinc w0, wzr, wzr, ls (0x1a9f_97e0)
        assert_eq!(
            decode_float_cond_instr(0x1a9f_97e0, 0x1000),
            Some(FloatCondInstr::Cset { nan_true: true })
        );
        // fcmp s8, #0.0 / fcmp s0, s2
        assert_eq!(
            decode_float_cond_instr(0x1e20_2108, 0x2ca5_de8),
            Some(FloatCondInstr::Compare)
        );
        assert_eq!(
            decode_float_cond_instr(0x1e22_2000, 0x2ca5_e50),
            Some(FloatCondInstr::Compare)
        );
        // fmaxnm s0, s0, s1 (PlayLaunchScale)
        assert_eq!(
            decode_float_cond_instr(0x1e21_6800, 0x2ca5_e38),
            Some(FloatCondInstr::MinMax {
                is_max: true,
                is_nm: true,
            })
        );
    }

    fn elf_with_code(words: &[u32]) -> Vec<u8> {
        // Minimal 64-bit AArch64 ELF with one PT_LOAD (PF_R | PF_X) covering [0, size).
        // Code starts at vaddr 0x100.
        let code_off = 0x100usize;
        let size = code_off + words.len() * 4;
        let mut data = vec![0u8; size];
        data[..16].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let put64 = |buf: &mut [u8], off: usize, vals: &[u64]| {
            for (i, &v) in vals.iter().enumerate() {
                buf[off + i * 8..off + (i + 1) * 8].copy_from_slice(&v.to_le_bytes());
            }
        };
        // e_type = ET_DYN (3), e_machine = EM_AARCH64 (183)
        put64(&mut data, 0x10, &[3 | (183u64 << 16)]);
        put64(&mut data, 0x20, &[0x40]); // e_phoff
        data[0x36..0x3a].copy_from_slice(&[56, 0, 1, 0]); // e_phentsize=56, e_phnum=1
        // PT_LOAD (1), PF_R|PF_X (5)
        put64(
            &mut data,
            0x40,
            &[1 | (5u64 << 32), 0, 0, 0, size as u64, size as u64],
        );
        for (i, &w) in words.iter().enumerate() {
            let off = code_off + i * 4;
            data[off..off + 4].copy_from_slice(&w.to_le_bytes());
        }
        data
    }

    #[test]
    fn reads_through_branch_protection_hints() {
        let bl = |from: u64, to: u64| {
            0x9400_0000 | (((to as i64 - from as i64) >> 2) as u32 & 0x03ff_ffff)
        };
        let b = |from: u64, to: u64| {
            0x1400_0000 | (((to as i64 - from as i64) >> 2) as u32 & 0x03ff_ffff)
        };
        let mut words = vec![0xd503_201f_u32; 0x20]; // nop padding from 0x100
        let mut put = |addr: u64, seq: &[u32]| {
            let idx = ((addr - 0x100) / 4) as usize;
            words[idx..idx + seq.len()].copy_from_slice(seq);
        };
        // An export that passes its last two arguments on:
        // `bti c; mov x0, x1; mov x1, x2; b 0x160`.
        put(
            0x100,
            &[0xd503_245f, 0xaa01_03e0, 0xaa02_03e1, b(0x10c, 0x160)],
        );
        // `paciasp; str x30, [sp, #-16]!; bl 0x160; ldr x30, [sp], #16; autiasp; ret`.
        put(
            0x110,
            &[
                0xd503_233f,
                0xf81f_0ffe,
                bl(0x118, 0x160),
                0xf841_07fe,
                0xd503_23bf,
                0xd65f_03c0,
            ],
        );
        // `bti c; cbz x0, +8; ret; paciasp; str x30, [sp, #-16]!; bl 0x160`.
        put(
            0x130,
            &[
                0xd503_245f,
                0xb400_0040,
                0xd65f_03c0,
                0xd503_233f,
                0xf81f_0ffe,
                bl(0x144, 0x160),
            ],
        );
        // `bti c; ldr x0, [x0, #0x10]; ret`: a property's getter.
        put(0x150, &[0xd503_245f, 0xf940_0800, 0xd65f_03c0]);
        put(0x160, &[0xd65f_03c0]);
        let data = elf_with_code(&words);
        let image = Image::parse(&data).expect("ELF parses");
        assert_eq!(Arm64.unwrap(&image, 0x100), 0x160);
        assert_eq!(Arm64.unwrap(&image, 0x110), 0x160);
        assert!(Arm64.is_null_check(&image, 0x130, &|callee| callee == 0x160));
        assert_eq!(
            Arm64.getter_loads(&image, 0x150),
            Some(vec![(false, 0, 0x10, 8)])
        );
    }

    #[test]
    fn recognizes_v24_v27_arm64_runtime_helpers() {
        let bl = |from: u64, to: u64| -> u32 {
            let imm = ((to as i64 - from as i64) >> 2) as u32 & 0x03ff_ffff;
            0x9400_0000 | imm
        };
        let b = |from: u64, to: u64| -> u32 {
            let imm = ((to as i64 - from as i64) >> 2) as u32 & 0x03ff_ffff;
            0x1400_0000 | imm
        };

        // Layout inside code section starting at 0x100:
        // 0x100: returning frame-pointer wrapper (like il2cpp_object_new) -> bl 0x140
        // 0x114: noreturn frame-pointer wrapper (like il2cpp_raise_exception) -> bl 0x144, next is `b`
        // 0x124: next stub (`b 0x140`)
        // 0x128: non-wrapper (`stp; mov; bl 0x140; mvn w8, w0; and w0, w8, #1; ldp; ret`)
        // 0x144: dummy raise target (`ret`)
        // 0x148: v24 InitializeMethodMetadata -> bl 0x160
        // 0x160: v24 InitializeMethodMetadataRange (`ubfx x8, x0, #29, #3; and x8, x0, #0x1fffffff; ret`)
        // 0x170: v27 ClassInitReturn (`mov x19, x0; bl 0x140; ldrb w8, [x19, #0x133]; tbnz w8, #4, 0x188; mov x0, x19; ret; bl 0x144`)
        // 0x190: CompareExchange64 with `mov x8, x0`
        // 0x1b8: frame-pointer NullCheck (`cbz x0, +8; ret; stp; mov; bl 0x144`)
        // 0x1cc: MemoryBarrier (`dmb ish; ret`)
        let mut words = vec![0xd503_201f_u32; 0x38]; // nop padding (0x100..0x1e0)
        let mut put = |addr: u64, seq: &[u32]| {
            let idx = ((addr - 0x100) / 4) as usize;
            words[idx..idx + seq.len()].copy_from_slice(seq);
        };

        // 0x100: il2cpp_object_new wrapper
        put(
            0x100,
            &[
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0x9100_03fd, // mov x29, sp
                bl(0x108, 0x140),
                0xa8c1_7bfd, // ldp x29, x30, [sp], #16
                0xd65f_03c0, // ret
            ],
        );
        // 0x114: noreturn il2cpp_raise_exception wrapper, immediately followed by `b`
        put(
            0x114,
            &[
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0x9100_03fd, // mov x29, sp
                0xaa1f_03e1, // mov x1, xzr
                bl(0x120, 0x144),
                b(0x124, 0x140),
            ],
        );
        // 0x128: non-wrapper mutating return value
        put(
            0x128,
            &[
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0x9100_03fd, // mov x29, sp
                bl(0x130, 0x140),
                0x2a20_03e8, // mvn w8, w0
                0x1200_0100, // and w0, w8, #1
                0xa8c1_7bfd, // ldp x29, x30, [sp], #16
                0xd65f_03c0, // ret
            ],
        );
        put(0x144, &[0xd65f_03c0]); // ret
        // 0x148: v24 InitializeMethodMetadata
        put(
            0x148,
            &[
                0x8b20_4d08, // add x8, x8, w0, uxtw #3
                0x2940_0500, // ldp w0, w1, [x8]
                bl(0x150, 0x160),
                0xd65f_03c0, // ret
            ],
        );
        // 0x160: v24 InitializeMethodMetadataRange
        put(
            0x160,
            &[
                0xd35d_7c08, // ubfx x8, x0, #29, #3
                0x9240_7008, // and x8, x0, #0x1fffffff
                0xd65f_03c0, // ret
            ],
        );
        // 0x170: v27 ClassInitReturn
        put(
            0x170,
            &[
                0xaa00_03f3, // mov x19, x0
                bl(0x174, 0x140),
                0x3944_ce68, // ldrb w8, [x19, #0x133]
                0x3720_0068, // tbnz w8, #4, 0x188 (+3 instrs)
                0xaa13_03e0, // mov x0, x19
                0xd65f_03c0, // ret
                bl(0x188, 0x144),
            ],
        );
        // 0x190: CompareExchange64 with `mov x8, x0`
        put(
            0x190,
            &[
                0xaa00_03e8, // mov x8, x0
                0xc85f_fd00, // ldaxr x0, [x8]
                0xeb02_001f, // cmp x0, x2
                0x5400_0081, // b.ne +4
                0xc809_fd01, // stlxr w9, x1, [x8]
                0x35ff_ff89, // cbnz w9, -4
                0x1400_0002, // b +2
                0xd503_3f5f, // clrex
                0xd503_3bbf, // dmb ish
                0xd65f_03c0, // ret
            ],
        );
        // 0x1b8: frame-pointer NullCheck
        put(
            0x1b8,
            &[
                0xb400_0040, // cbz x0, +2 (0x1c0)
                0xd65f_03c0, // ret
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0x9100_03fd, // mov x29, sp
                bl(0x1c8, 0x144),
            ],
        );
        // 0x1cc: MemoryBarrier
        put(0x1cc, &[0xd503_3bbf, 0xd65f_03c0]);

        let bytes = elf_with_code(&words);
        let image = Image::parse(&bytes).unwrap();

        assert_eq!(Arm64.unwrap(&image, 0x100), 0x140);
        assert_eq!(Arm64.unwrap(&image, 0x114), 0x144);
        assert_eq!(Arm64.unwrap(&image, 0x128), 0x128);
        assert!(Arm64.is_metadata_init(&image, 0x148, true));
        assert!(!Arm64.is_metadata_init(&image, 0x148, false));
        assert!(Arm64.is_class_init_return(&image, 0x170, 0x144));
        assert!(Arm64.is_compare_exchange64(&image, 0x190, None));
        assert!(Arm64.is_null_check(&image, 0x1b8, &|t| t == 0x144));
        assert!(Arm64.is_memory_barrier(&image, 0x1cc));
        assert!(!Arm64.is_memory_barrier(&image, 0x144));
    }

    #[test]
    fn the_runtime_function_that_finds_a_field_is_recognised() {
        // ldr x9, [x1, #16]; ldrsw x10, [x1, #24]; mov x8, #-16;
        // ldr w9, [x9, #40]; cmp w9, #0; add x9, x0, x10;
        // csel x8, x8, xzr, lt; add x0, x9, x8; ret
        let code = [
            0xf940_0829u32,
            0xb980_182a,
            0x9280_01e8,
            0xb940_2929,
            0x7100_013f,
            0x8b0a_0009,
            0x9a9f_b108,
            0x8b08_0120,
            0xd65f_03c0,
        ];
        let at = crate::lift::ghidra::tests::AT as u64;
        let is = |code: &[u32]| {
            let elf = crate::lift::ghidra::tests::elf_of(code);
            Arm64.is_field_address(&Image::parse(&elf).unwrap(), at)
        };
        assert!(is(&code));
        // Without the header of a value type's fields taken off.
        assert!(!is(&[code[1], 0x8b0a_0000, code[8]]));
        // csel ..., ge
        let mut other = code;
        other[6] = 0x9a9f_a108;
        assert!(!is(&other));
    }

    #[test]
    fn a_constructor_stores_a_zero_made_by_fmov() {
        // fmov d0, xzr; str d0, [x0, #8]; ret, then with fmov s0, wzr.
        for (code, size) in [
            ([0x9e67_03e0u32, 0xfd00_0400, 0xd65f_03c0], 8),
            ([0x1e27_03e0, 0xbd00_0800, 0xd65f_03c0], 4),
        ] {
            let elf = crate::lift::ghidra::tests::elf_of(&code);
            let image = Image::parse(&elf).unwrap();
            let at = crate::lift::ghidra::tests::AT as u64;
            assert_eq!(
                Arm64.struct_ctor_stores(&image, at, &|_| false),
                Some(vec![(8, size, CtorSource::Const(0))])
            );
        }
    }
}
