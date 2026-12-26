//! Constructors the C++ compiler inlined into their callers.
//!
//! `new Derived(x)` compiles to an allocation and a call of `Derived`'s
//! constructor, but when that constructor is small Clang inlines it: what
//! remains is the allocation, the stores the constructor makes and a call
//! of the *base* constructor, which C# cannot write. Each constructor of
//! the allocated class is read once into a template (the fields it sets
//! and the base constructor call it makes, from which parameters or
//! constants), and the inlined sequence is matched against the templates
//! to recover which constructor ran with which arguments.

use super::arch::Arch;
use super::dump::ops_by_block;
use super::runtime::{Helper, Runtime};
use super::translate::{Signature, StackParam, param_of_register, param_of_stack};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;

/// Where a value a constructor stores or passes on comes from.
#[derive(Clone, Debug, PartialEq)]
pub enum Source {
    /// IL argument (0 is `this`).
    Param(u16),
    /// A constant and its size in bytes.
    Const(u64, i32),
    /// What the static method without parameters at this address returns.
    /// Only for a store after the base constructor call: an iterator
    /// keeps `Environment.CurrentManagedThreadId`.
    Call(u64),
}

#[derive(Clone, Debug)]
pub struct Template {
    /// Field stores before the base constructor call: (offset, value).
    pub before: Vec<(i64, Source)>,
    /// The base constructor's method index and its arguments after `this`.
    pub base: (u32, Vec<Source>),
    /// Field stores after it.
    pub after: Vec<(i64, Source)>,
}

fn register_name(f: &Funcdata, arch: &Architecture, v: VarnodeId) -> Option<String> {
    let n = f.vn(v);
    let space = n.get_space()?;
    if space.get_name() != "register" {
        return None;
    }
    Some(
        arch.translate
            .as_ref()?
            .get_register_name(space, n.get_offset(), n.get_size()),
    )
}

/// Follows copies and casts back.
fn root(f: &Funcdata, mut v: VarnodeId) -> VarnodeId {
    for _ in 0..16 {
        match f.vn(v).get_def().map(|d| f.op(d)) {
            Some(op)
                if matches!(
                    op.code(),
                    OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext
                ) =>
            {
                v = op.get_in(0)
            }
            _ => break,
        }
    }
    v
}

fn source(
    f: &Funcdata,
    arch: &Architecture,
    machine: &dyn Arch,
    sig: &Signature,
    v: VarnodeId,
) -> Option<Source> {
    let r = root(f, v);
    let n = f.vn(r);
    if n.is_constant() {
        return Some(Source::Const(n.get_offset(), f.vn(v).get_size()));
    }
    if n.is_input() {
        if n.get_space().is_some_and(|s| s.get_name() == "stack") && (n.get_offset() as i64) >= 0 {
            return match param_of_stack(machine, sig, n.get_offset(), n.get_size() as u32, false)
                .ok()?
            {
                StackParam::Whole(a) => Some(Source::Param(a)),
                _ => None,
            };
        }
        let name = register_name(f, arch, r)?;
        return param_of_register(machine, sig, &name, false)
            .ok()
            .flatten()
            .map(Source::Param);
    }
    None
}

/// The field offset a store to `ptr` writes, when `ptr` is `this + offset`.
fn this_offset(
    f: &Funcdata,
    arch: &Architecture,
    machine: &dyn Arch,
    sig: &Signature,
    ptr: VarnodeId,
) -> Option<i64> {
    let r = root(f, ptr);
    if source(f, arch, machine, sig, r) == Some(Source::Param(0)) {
        return Some(0);
    }
    let op = f.op(f.vn(r).get_def()?);
    let (base, offset) = match op.code() {
        OpCode::Ptradd => {
            let c = f.vn(op.get_in(1));
            let s = f.vn(op.get_in(2));
            (
                op.get_in(0),
                (c.is_constant() && s.is_constant())
                    .then(|| (c.get_offset() * s.get_offset()) as i64)?,
            )
        }
        OpCode::Ptrsub | OpCode::IntAdd => {
            let c = f.vn(op.get_in(1));
            (
                op.get_in(0),
                c.is_constant().then(|| c.get_offset() as i64)?,
            )
        }
        _ => return None,
    };
    (source(f, arch, machine, sig, base) == Some(Source::Param(0))).then_some(offset)
}

/// The template of the constructor analysed in `f`, when it only stores
/// parameters and constants into its fields and calls a base constructor
/// with them, along one path.
pub fn extract(
    f: &Funcdata,
    arch: &Architecture,
    sig: &Signature,
    rt: &Runtime,
) -> Option<Template> {
    let machine = rt.arch;
    let mut before = Vec::new();
    let mut after = Vec::new();
    let mut base = None;
    let mut blocks_with_effects = 0;
    // The result of a static call the next store has to keep.
    let mut returned: Option<(VarnodeId, u64)> = None;
    for ops in ops_by_block(f).values() {
        let mut effects = false;
        for &o in ops {
            let op = f.op(o);
            match op.code() {
                OpCode::Store => {
                    let ptr = op.get_in(1);
                    if f.vn(ptr).get_space().is_some_and(|s| s.get_name() == "ram") {
                        continue;
                    }
                    let offset = this_offset(f, arch, machine, sig, ptr)?;
                    let value = match returned.take() {
                        Some((v, target)) if root(f, op.get_in(2)) == v => Source::Call(target),
                        Some(_) => return None,
                        None => source(f, arch, machine, sig, op.get_in(2))?,
                    };
                    effects = true;
                    if base.is_none() {
                        before.push((offset, value));
                    } else {
                        after.push((offset, value));
                    }
                }
                OpCode::Call => {
                    let v = f.vn(op.get_in(0));
                    let target = if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
                        let id = ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(
                            v.get_addr(),
                        );
                        f.call_spec(id).get_entry_address().get_offset()
                    } else {
                        v.get_offset()
                    };
                    if let Some(methods) = rt.methods.get(&target) {
                        let m = *methods.first()?;
                        let method = rt.metadata.method(m)?;
                        if method.flags & 0x10 != 0
                            && method.name != ".cctor"
                            && method.parameter_count == 0
                            && base.is_some()
                            && returned.is_none()
                        {
                            returned = Some((op.get_out()?, target));
                            effects = true;
                            continue;
                        }
                        if method.name != ".ctor" || base.is_some() || op.num_input() < 2 {
                            return None;
                        }
                        if source(f, arch, machine, sig, op.get_in(1)) != Some(Source::Param(0)) {
                            return None;
                        }
                        let count = usize::from(method.parameter_count);
                        let mut args = Vec::new();
                        for i in 0..count {
                            args.push(source(f, arch, machine, sig, op.get_in(2 + i as i32))?);
                        }
                        base = Some((m, args));
                        effects = true;
                    } else if rt.specs.contains_key(&target) {
                        return None;
                    } else {
                        match rt.helper(target) {
                            Some(
                                Helper::ClassInit
                                | Helper::MetadataInit
                                | Helper::MetadataInitInline
                                | Helper::NullCheck
                                | Helper::MemoryBarrier
                                | Helper::WriteBarrier
                                | Helper::RaiseNamed(_),
                            ) => {}
                            Some(_) => return None,
                            // Metadata initialisation and other runtime upkeep.
                            None => {}
                        }
                    }
                }
                OpCode::Callind | OpCode::Branchind => return None,
                _ => {}
            }
        }
        if effects {
            blocks_with_effects += 1;
        }
    }
    if blocks_with_effects > 1 || returned.is_some() {
        return None;
    }
    Some(Template {
        before,
        base: base?,
        after,
    })
}
