//! Whether ARM64 code reads an argument register it is called with. A
//! caller leaves an argument out (whatever is in the register stays there)
//! when it knows the callee does not look at it; the same register holding a
//! value of a surprising type is a real argument when the callee does.

use super::abi;
use super::runtime::{Helper, MathFn, Runtime};
use super::slot;
use crate::registration::TypeUse;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// No path reads the register before giving it another value.
    Ignored,
    /// Some path reads it.
    Read,
    /// Not decided: code that is not followed, or not decoded.
    Unknown,
}

enum Step {
    /// The register is read.
    Reads,
    /// It is given another value first.
    Writes,
    Neither,
    /// An instruction not decoded here.
    Unknown,
}

/// Registers an instruction reads and writes, as far as `r` is concerned.
fn step(i: u32, r: u32) -> Step {
    let (d, n, a, m) = (i & 31, i >> 5 & 31, i >> 10 & 31, i >> 16 & 31);
    let reads = |yes: bool, writes: bool| {
        if yes {
            Step::Reads
        } else if writes {
            Step::Writes
        } else {
            Step::Neither
        }
    };
    match i >> 25 & 15 {
        8 | 9 => match i >> 23 & 7 {
            0 | 1 => reads(false, d == r),
            5 => reads(i >> 29 & 3 == 3 && d == r, d == r),
            6 => reads(n == r || (i >> 29 & 3 == 1 && d == r), d == r),
            7 => reads(n == r || m == r, d == r),
            _ => reads(n == r, d == r),
        },
        10 | 11 => {
            if i >> 25 & 0x3f == 0x1a || i >> 25 & 0x3f == 0x1b {
                reads(d == r, false)
            } else if i >> 25 == 0x6b {
                reads(n == r, false)
            } else {
                Step::Neither
            }
        }
        4 | 6 | 12 | 14 => {
            let float = i >> 26 & 1 == 1;
            if float && i >> 28 & 3 < 2 {
                return reads(n == r || m == r, false);
            }
            match i >> 27 & 7 {
                // Load literal.
                3 => reads(false, !float && d == r),
                // Pairs.
                5 => {
                    let load = i >> 22 & 1 == 1;
                    let value = !float && (d == r || a == r);
                    reads(n == r || (value && !load), value && load)
                }
                7 => {
                    let load = i >> 22 & 3 != 0;
                    let by_register = i >> 24 & 1 == 0 && i >> 21 & 1 == 1;
                    let value = !float && d == r;
                    reads(
                        n == r || (by_register && m == r) || (value && !load),
                        value && load,
                    )
                }
                _ => reads(d == r || n == r || a == r || m == r, false),
            }
        }
        5 | 13 => {
            let four = i >> 24 & 31 == 0x1b;
            reads(n == r || m == r || (four && a == r), d == r)
        }
        7 | 15 => {
            let moves = i >> 24 & 0x7f == 0x1e && i >> 21 & 1 == 1 && a & 63 == 0;
            reads(n == r && moves, false)
        }
        _ => Step::Unknown,
    }
}

/// How deep calls the register is still set at are followed.
const DEPTH: u32 = 12;

/// Whether the code at `function` reads integer register `r` as it was on
/// entry.
pub fn argument_use(rt: &Runtime, function: u64, r: u32) -> Use {
    follow(rt, function, r, DEPTH, &mut HashMap::new())
}

/// The integer registers `method`'s arguments take, its `MethodInfo`
/// included, where its signature alone says so.
fn registers(rt: &Runtime, method: u32) -> Option<u32> {
    let m = rt.metadata.method(method)?;
    if m.generic_container != crate::metadata::NONE {
        return None;
    }
    let mut slots = Vec::new();
    if m.flags & 0x10 == 0 {
        slots.push(super::ghidra::Slot::Pointer);
    }
    for i in 0..u32::from(m.parameter_count) {
        let p = rt.metadata.parameter(m.parameter_start + i)?;
        let u: TypeUse = rt.registration.type_use(p.type_index);
        slots.push(slot(&rt.layouts, &u));
    }
    slots.push(super::ghidra::Slot::Pointer);
    match abi::assign(&slots).last()? {
        Some((false, r)) => Some(r + 1),
        _ => None,
    }
}

/// The integer registers a runtime helper takes.
fn helper_registers(h: Helper) -> u32 {
    match h {
        Helper::MemoryBarrier
        | Helper::RaiseNamed(_)
        | Helper::CxaEndCatch
        | Helper::CxaRethrow
        | Helper::Terminate
        | Helper::Abort => 0,
        Helper::ObjectNew
        | Helper::ClassInit
        | Helper::ClassInitReturn
        | Helper::MetadataInit
        | Helper::MetadataInitInline
        | Helper::MethodRgctxInit
        | Helper::NullCheck
        | Helper::CxaBeginCatch
        | Helper::CxaAllocateException
        | Helper::UnwindResume => 1,
        Helper::Box
        | Helper::Unbox
        | Helper::NewArray
        | Helper::Raise
        | Helper::WriteBarrier
        | Helper::IsInst
        | Helper::FieldAddress
        | Helper::GetGenericVirtualMethod
        | Helper::IsAssignableFrom
        | Helper::ArrayElementTypeCheck
        | Helper::Libm(MathFn::Modf { .. } | MathFn::Sincos { .. }) => 2,
        Helper::Libm(_) => 0,
        _ => 3,
    }
}

/// What a call of `target` makes of register `r`.
fn call(rt: &Runtime, target: u64, r: u32, depth: u32, seen: &mut HashMap<(u64, u32), Use>) -> Use {
    if let Some(h) = rt.helper(target) {
        return if r < helper_registers(h) {
            Use::Read
        } else {
            Use::Ignored
        };
    }
    if let Some(methods) = rt.methods.get(&target)
        && !rt.specs.contains_key(&target)
        && methods
            .iter()
            .all(|&m| registers(rt, m).is_some_and(|n| r >= n))
    {
        return Use::Ignored;
    }
    if depth == 0 {
        return Use::Unknown;
    }
    follow(rt, target, r, depth - 1, seen)
}

fn follow(
    rt: &Runtime,
    function: u64,
    r: u32,
    depth: u32,
    seen: &mut HashMap<(u64, u32), Use>,
) -> Use {
    if let Some(&u) = seen.get(&(function, r)) {
        return u;
    }
    // A call of itself reads it when the rest does.
    seen.insert((function, r), Use::Ignored);
    let u = walk(rt, function, r, depth, seen);
    seen.insert((function, r), u);
    u
}

fn walk(
    rt: &Runtime,
    function: u64,
    r: u32,
    depth: u32,
    seen: &mut HashMap<(u64, u32), Use>,
) -> Use {
    let end = match rt.image.eh_info(function) {
        Some(e) if e.pc_begin <= function && function < e.pc_end => e.pc_end,
        _ => rt.next_start(function).unwrap_or(function + 4),
    };
    let mut visited = std::collections::HashSet::new();
    let mut todo = vec![function];
    let mut result = Use::Ignored;
    while let Some(mut pc) = todo.pop() {
        while visited.insert(pc) {
            if pc < function || pc >= end {
                match call(rt, pc, r, depth, seen) {
                    Use::Read => return Use::Read,
                    Use::Unknown => result = Use::Unknown,
                    Use::Ignored => {}
                }
                break;
            }
            let Some(i) = rt
                .image
                .bytes(pc, 4)
                .and_then(|b| Some(u32::from_le_bytes(b.try_into().ok()?)))
            else {
                result = Use::Unknown;
                break;
            };
            match step(i, r) {
                Step::Reads => return Use::Read,
                Step::Writes => break,
                Step::Unknown => {
                    result = Use::Unknown;
                    break;
                }
                Step::Neither => {}
            }
            let to = |bits: u32, at: u32| {
                let v = ((i >> at) << (32 - bits)) as i32 >> (32 - bits);
                pc.wrapping_add_signed(i64::from(v) * 4)
            };
            if i >> 26 == 5 {
                pc = to(26, 0);
                continue;
            }
            if i >> 26 == 0x25 {
                match call(rt, to(26, 0), r, depth, seen) {
                    Use::Read => return Use::Read,
                    Use::Unknown => result = Use::Unknown,
                    Use::Ignored => {}
                }
                // The call may change it.
                break;
            }
            if i >> 25 == 0x6b {
                // `ret`; `br` and `blr` may pass it on.
                if i >> 21 & 15 != 2 && !(i >> 21 & 15 == 0 && untouched(rt, function, end, r)) {
                    result = Use::Unknown;
                }
                break;
            }
            if i >> 24 == 0x54 || i >> 25 & 0x3f == 0x1a {
                todo.push(to(19, 5));
            } else if i >> 25 & 0x3f == 0x1b {
                todo.push(to(14, 5));
            }
            pc += 4;
        }
    }
    result
}

/// Whether nothing between `from` and `to` has to do with register `r`, not
/// even a call: where a jump table goes does not matter then.
fn untouched(rt: &Runtime, from: u64, to: u64, r: u32) -> bool {
    let Some(code) = rt.image.bytes(from, to - from) else {
        return false;
    };
    code.chunks_exact(4).enumerate().all(|(k, w)| {
        let i = u32::from_le_bytes(w.try_into().expect("four bytes"));
        if i >> 26 == 5 {
            let v = (i << 6) as i32 >> 6;
            let at = (from + 4 * k as u64).wrapping_add_signed(i64::from(v) * 4);
            return (from..to).contains(&at);
        }
        if i >> 26 == 0x25 {
            return false;
        }
        if i >> 25 == 0x6b {
            // `ret`, or a jump through a table: `add x, x, w, lsl #2; br x`.
            let add = k
                .checked_sub(1)
                .and_then(|p| code.get(4 * p..4 * k))
                .map_or(0, |b| u32::from_le_bytes(b.try_into().expect("four bytes")));
            return match i >> 21 & 15 {
                2 => true,
                0 => add >> 21 == 0x458 && add & 31 == i >> 5 & 31,
                _ => false,
            };
        }
        matches!(step(i, r), Step::Neither)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps() {
        // mov x19, x1; mov x1, xzr; ldr x0, [x1, #8]; str x1, [x0]; ldr x1, [x0]
        assert!(matches!(step(0xaa01_03f3, 1), Step::Reads));
        assert!(matches!(step(0xaa1f_03e1, 1), Step::Writes));
        assert!(matches!(step(0xf940_0420, 1), Step::Reads));
        assert!(matches!(step(0xf900_0001, 1), Step::Reads));
        assert!(matches!(step(0xf940_0001, 1), Step::Writes));
        // cbz w1, fmov s0, w1; stp x30, x19, [sp, #-0x10]!
        assert!(matches!(step(0x3400_0041, 1), Step::Reads));
        assert!(matches!(step(0x1e27_0020, 1), Step::Reads));
        assert!(matches!(step(0xa9bf_4ffe, 1), Step::Neither));
    }
}
