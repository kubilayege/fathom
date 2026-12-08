//! Where AAPCS64 puts parameters and results: integers and pointers in
//! `x0`–`x7`, floats in `v0`–`v7`, a struct of up to four floats of one
//! size (a homogeneous float aggregate) in consecutive float registers,
//! any other struct of up to 16 bytes in one or two integer registers, and
//! a bigger struct in memory the caller owns: its address goes where an
//! integer would for a parameter, and in `x8` for a result.

use super::ghidra::Slot;

/// How a value travels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    /// Nothing (a void result).
    None,
    /// One integer register.
    Int,
    /// One float register.
    Float,
    /// Consecutive float registers, one per member.
    Floats(u32),
    /// Consecutive integer registers.
    Ints(u32),
    /// By address: a copy the caller makes (a parameter), or memory the
    /// caller gives in `x8` (a result).
    Indirect,
}

/// The float members of a homogeneous float aggregate, or None.
fn float_members(s: &Slot, size: &mut Option<u8>, count: &mut u32) -> bool {
    match s {
        Slot::Float(n) => {
            if size.is_some_and(|m| m != *n) {
                return false;
            }
            *size = Some(*n);
            *count += 1;
            *count <= 4
        }
        Slot::Struct(_, fields, _) => fields.iter().all(|(_, f)| float_members(f, size, count)),
        _ => false,
    }
}

pub fn pass(s: &Slot) -> Pass {
    match s {
        Slot::Void => Pass::None,
        Slot::Int(_) | Slot::Pointer => Pass::Int,
        Slot::Float(_) => Pass::Float,
        Slot::Struct(_, fields, size) => {
            let (mut member, mut count) = (None, 0);
            if !fields.is_empty() && float_members(s, &mut member, &mut count) {
                // Padding would make it no aggregate of its members.
                if member.is_some_and(|m| u32::from(m) * count == *size) {
                    return Pass::Floats(count);
                }
            }
            if *size > 16 {
                Pass::Indirect
            } else {
                Pass::Ints(size.div_ceil(8))
            }
        }
    }
}

/// The first register of each parameter, as (float, number), or None for
/// one passed on the stack.
pub fn assign(params: &[Slot]) -> Vec<Option<(bool, u32)>> {
    let (mut ints, mut floats) = (0u32, 0u32);
    params
        .iter()
        .map(|p| match pass(p) {
            Pass::Float | Pass::Floats(_) => {
                let n = match pass(p) {
                    Pass::Floats(n) => n,
                    _ => 1,
                };
                if floats + n <= 8 {
                    floats += n;
                    Some((true, floats - n))
                } else {
                    floats = 8;
                    None
                }
            }
            Pass::Int | Pass::Indirect | Pass::Ints(_) => {
                let n = match pass(p) {
                    Pass::Ints(n) => n,
                    _ => 1,
                };
                if ints + n <= 8 {
                    ints += n;
                    Some((false, ints - n))
                } else {
                    ints = 8;
                    None
                }
            }
            Pass::None => None,
        })
        .collect()
}

/// Natural alignment of `s` under AAPCS64 (capped at 16).
fn natural_align(s: &Slot) -> u64 {
    match s {
        Slot::Void => 1,
        Slot::Int(n) | Slot::Float(n) => u64::from(*n).clamp(1, 16),
        Slot::Pointer => 8,
        Slot::Struct(_, fields, _) => fields
            .iter()
            .map(|(_, f)| natural_align(f))
            .max()
            .unwrap_or(1)
            .min(16),
    }
}

/// The incoming stack `(offset, byte_size)` of each parameter that does not
/// fit in registers, plus the next stack offset (`NSAA`, where the hidden
/// `MethodInfo*` lands when integer registers are full).
pub fn stack_offsets(params: &[Slot]) -> (Vec<Option<(u64, u32)>>, u64) {
    let regs = assign(params);
    let mut nsaa = 0u64;
    let offsets = regs
        .into_iter()
        .zip(params)
        .map(|(reg, p)| {
            if reg.is_some() {
                return None;
            }
            let (align, size) = match pass(p) {
                Pass::None => return None,
                Pass::Indirect => (8, 8),
                Pass::Int | Pass::Float => match p {
                    Slot::Int(n) | Slot::Float(n) => (8, u32::from(*n)),
                    Slot::Pointer => (8, 8),
                    _ => (8, 8),
                },
                Pass::Floats(_) | Pass::Ints(_) => match p {
                    Slot::Struct(_, _, size) => (natural_align(p).max(8), *size),
                    _ => (8, 8),
                },
            };
            let at = (nsaa + align - 1) & !(align - 1);
            let step = (u64::from(size.max(1)) + 7) & !7;
            nsaa = at + step;
            Some((at, size))
        })
        .collect();
    (offsets, nsaa)
}

/// Natural alignment of `s` under AAPCS32 (capped at 8).
fn arm32_natural_align(s: &Slot) -> u64 {
    match s {
        Slot::Void => 1,
        Slot::Int(n) | Slot::Float(n) => u64::from(*n).clamp(1, 8),
        Slot::Pointer => 4,
        Slot::Struct(_, fields, _) => fields
            .iter()
            .map(|(_, f)| arm32_natural_align(f))
            .max()
            .unwrap_or(1)
            .min(8),
    }
}

/// Byte size of `s` under AAPCS32 (4-byte pointers).
fn arm32_slot_bytes(s: &Slot) -> u32 {
    match s {
        Slot::Void => 0,
        Slot::Int(n) | Slot::Float(n) => u32::from(*n),
        Slot::Pointer => 4,
        Slot::Struct(_, _, size) => *size,
    }
}

/// How a parameter travels under AAPCS32 softfp (`r0`–`r3` and stack).
///
/// Composite types (structs) are passed by value in consecutive core
/// registers (spilling onto the stack past `r3`), never by caller pointer.
pub fn arm32_pass(s: &Slot) -> Pass {
    match s {
        Slot::Void => Pass::None,
        Slot::Int(n) | Slot::Float(n) if *n > 4 => Pass::Ints(u32::from(*n).div_ceil(4)),
        Slot::Int(_) | Slot::Float(_) | Slot::Pointer => Pass::Int,
        Slot::Struct(_, fields, size) => {
            if fields.is_empty() && *size == 0 {
                Pass::None
            } else {
                let words = size.div_ceil(4).max(1);
                if words == 1 {
                    Pass::Int
                } else {
                    Pass::Ints(words)
                }
            }
        }
    }
}

/// How a return value travels under AAPCS32 softfp: 32-bit scalars, pointers,
/// `float`, and structs up to 4 bytes return in `r0`; 64-bit scalars (`i64`,
/// `u64`, `double`) return in `r0:r1`; structs larger than 4 bytes return via
/// a hidden sret pointer passed by the caller in `r0`.
pub fn arm32_return_pass(s: &Slot) -> Pass {
    match s {
        Slot::Void => Pass::None,
        Slot::Int(n) | Slot::Float(n) if *n > 4 => Pass::Ints(u32::from(*n).div_ceil(4)),
        Slot::Int(_) | Slot::Float(_) | Slot::Pointer => Pass::Int,
        Slot::Struct(_, fields, size) => {
            if fields.is_empty() && *size == 0 {
                Pass::None
            } else if *size <= 4 {
                Pass::Int
            } else {
                Pass::Indirect
            }
        }
    }
}

/// Assigns AAPCS32 softfp core registers (`r0`–`r3`) and incoming stack
/// locations `(stack_offset, stack_bytes, rel_offset_in_param)` for `params`,
/// plus the next stack offset (`NSAA`).
fn arm32_layout(params: &[Slot]) -> (Vec<Option<(bool, u32)>>, Vec<Option<(u64, u32, u64)>>, u64) {
    let mut ncrn = 0u32;
    let mut nsaa = 0u64;
    let mut regs = Vec::with_capacity(params.len());
    let mut stacks = Vec::with_capacity(params.len());
    for p in params {
        if matches!(arm32_pass(p), Pass::None) {
            regs.push(None);
            stacks.push(None);
            continue;
        }
        let size = arm32_slot_bytes(p);
        let align = arm32_natural_align(p);
        let words = size.div_ceil(4).max(1);
        // Double-word aligned arguments align NCRN to an even register.
        if align >= 8 && ncrn < 4 {
            ncrn = (ncrn + 1) & !1;
        }
        if ncrn < 4 && nsaa == 0 {
            let start_reg = ncrn;
            if ncrn + words <= 4 {
                ncrn += words;
                regs.push(Some((false, start_reg)));
                stacks.push(None);
            } else {
                // Composite split across remaining core registers and stack[0..].
                let in_regs = 4 - ncrn;
                let reg_bytes = u64::from(in_regs) * 4;
                let spill_words = words - in_regs;
                let spill_bytes = size.saturating_sub(in_regs * 4);
                let stack_at = nsaa;
                nsaa += u64::from(spill_words) * 4;
                ncrn = 4;
                regs.push(Some((false, start_reg)));
                stacks.push(Some((stack_at, spill_bytes.max(1), reg_bytes)));
            }
        } else {
            ncrn = 4;
            let stack_align = align.max(4);
            let at = (nsaa + stack_align - 1) & !(stack_align - 1);
            let step = u64::from(words) * 4;
            nsaa = at + step;
            regs.push(None);
            stacks.push(Some((at, size, 0)));
        }
    }
    (regs, stacks, nsaa)
}

pub fn arm32_assign(params: &[Slot]) -> Vec<Option<(bool, u32)>> {
    arm32_layout(params).0
}

pub fn arm32_stack_parts(params: &[Slot]) -> (Vec<Option<(u64, u32, u64)>>, u64) {
    let (_, stacks, nsaa) = arm32_layout(params);
    (stacks, nsaa)
}

pub fn arm32_stack_offsets(params: &[Slot]) -> (Vec<Option<(u64, u32)>>, u64) {
    let (regs, stacks, nsaa) = arm32_layout(params);
    let offs = regs
        .into_iter()
        .zip(stacks)
        .map(|(r, s)| {
            if r.is_some() {
                None
            } else {
                s.map(|(a, sz, _)| (a, sz))
            }
        })
        .collect();
    (offs, nsaa)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn st(fields: Vec<(u32, Slot)>, size: u32) -> Slot {
        Slot::Struct("s".into(), fields, size)
    }

    #[test]
    fn classes() {
        let vec3 = st(
            vec![
                (0, Slot::Float(4)),
                (4, Slot::Float(4)),
                (8, Slot::Float(4)),
            ],
            12,
        );
        assert_eq!(pass(&vec3), Pass::Floats(3));
        let point = st(vec![(0, Slot::Int(4)), (4, Slot::Int(4))], 8);
        assert_eq!(pass(&point), Pass::Ints(1));
        let mixed = st(vec![(0, Slot::Int(4)), (4, Slot::Float(4))], 8);
        assert_eq!(pass(&mixed), Pass::Ints(1));
        let line = st(vec![(0, vec3.clone()), (12, vec3.clone())], 24);
        assert_eq!(pass(&line), Pass::Indirect);
        let big = st(
            vec![(0, Slot::Int(8)), (8, Slot::Int(8)), (16, Slot::Int(8))],
            24,
        );
        assert_eq!(pass(&big), Pass::Indirect);
        let named = st(vec![(0, Slot::Pointer), (8, Slot::Int(4))], 16);
        assert_eq!(pass(&named), Pass::Ints(2));
    }

    #[test]
    fn registers() {
        let vec3 = st(
            vec![
                (0, Slot::Float(4)),
                (4, Slot::Float(4)),
                (8, Slot::Float(4)),
            ],
            12,
        );
        let pair = st(vec![(0, Slot::Int(8)), (8, Slot::Int(8))], 16);
        let got = assign(&[
            Slot::Pointer,
            vec3.clone(),
            Slot::Float(4),
            pair,
            vec3.clone(),
            vec3,
        ]);
        assert_eq!(
            got,
            vec![
                Some((false, 0)),
                Some((true, 0)),
                Some((true, 3)),
                Some((false, 1)),
                Some((true, 4)),
                // Three more floats do not fit in v7 alone.
                None,
            ]
        );
    }

    #[test]
    fn stack_params() {
        let vec3 = st(
            vec![
                (0, Slot::Float(4)),
                (4, Slot::Float(4)),
                (8, Slot::Float(4)),
            ],
            12,
        );
        let vec4 = st(
            vec![
                (0, Slot::Float(4)),
                (4, Slot::Float(4)),
                (8, Slot::Float(4)),
                (12, Slot::Float(4)),
            ],
            16,
        );
        // 5 Vector3s after `this`: first two in v0-v2 and v3-v5, last three on stack at 0, 16, 32.
        let (offs, nsaa) = stack_offsets(&[
            Slot::Pointer,
            vec3.clone(),
            vec3.clone(),
            vec3.clone(),
            vec3.clone(),
            vec3,
        ]);
        assert_eq!(
            offs,
            vec![
                None,
                None,
                None,
                Some((0, 12)),
                Some((16, 12)),
                Some((32, 12))
            ]
        );
        assert_eq!(nsaa, 48);

        // Two Vector4s fill v0-v7, trailing float lands at stack[0].
        let (offs, nsaa) = stack_offsets(&[
            Slot::Pointer,
            Slot::Pointer,
            vec4.clone(),
            vec4,
            Slot::Float(4),
        ]);
        assert_eq!(offs, vec![None, None, None, None, Some((0, 4))]);
        assert_eq!(nsaa, 8);

        // 9 integer/pointer args: 9th lands at stack[0], MethodInfo* at nsaa = 8.
        let (offs, nsaa) = stack_offsets(&vec![Slot::Int(4); 9]);
        assert_eq!(offs[8], Some((0, 4)));
        assert!(offs[..8].iter().all(Option::is_none));
        assert_eq!(nsaa, 8);
    }

    #[test]
    fn arm32_softfp_classes_and_registers() {
        let vec2 = st(vec![(0, Slot::Float(4)), (4, Slot::Float(4))], 8);
        let vec3 = st(
            vec![
                (0, Slot::Float(4)),
                (4, Slot::Float(4)),
                (8, Slot::Float(4)),
            ],
            12,
        );
        let small = st(vec![(0, Slot::Int(4))], 4);
        assert_eq!(arm32_pass(&Slot::Float(4)), Pass::Int);
        assert_eq!(arm32_pass(&Slot::Float(8)), Pass::Ints(2));
        assert_eq!(arm32_pass(&Slot::Int(8)), Pass::Ints(2));
        assert_eq!(arm32_pass(&small), Pass::Int);
        assert_eq!(arm32_pass(&vec2), Pass::Ints(2));
        assert_eq!(arm32_pass(&vec3), Pass::Ints(3));

        // Return values: <= 4B structs in r0, > 4B structs indirect via r0, 64-bit scalars in r0:r1.
        assert_eq!(arm32_return_pass(&small), Pass::Int);
        assert_eq!(arm32_return_pass(&vec2), Pass::Indirect);
        assert_eq!(arm32_return_pass(&vec3), Pass::Indirect);
        assert_eq!(arm32_return_pass(&Slot::Float(4)), Pass::Int);
        assert_eq!(arm32_return_pass(&Slot::Float(8)), Pass::Ints(2));
        assert_eq!(arm32_return_pass(&Slot::Int(8)), Pass::Ints(2));

        // (this: ptr, d: double, x: int) -> this=r0, skips r1, d=(r2,r3), x=stack[0]
        let (regs, stacks, nsaa) = arm32_layout(&[Slot::Pointer, Slot::Float(8), Slot::Int(4)]);
        assert_eq!(regs, vec![Some((false, 0)), Some((false, 2)), None]);
        assert_eq!(stacks, vec![None, None, Some((0, 4, 0))]);
        assert_eq!(nsaa, 4);

        // (this: ptr, a: int, v: Vector3) -> this=r0, a=r1, v=(r2, r3, stack[0..4])
        let (regs, stacks, nsaa) = arm32_layout(&[Slot::Pointer, Slot::Int(4), vec3.clone()]);
        assert_eq!(
            regs,
            vec![Some((false, 0)), Some((false, 1)), Some((false, 2))]
        );
        assert_eq!(stacks, vec![None, None, Some((0, 4, 8))]);
        assert_eq!(nsaa, 4);

        // 8-byte aligned stack arg after 4-byte stack arg aligns to +8.
        let (regs, stacks, nsaa) = arm32_layout(&[
            Slot::Pointer,
            Slot::Int(4),
            Slot::Int(4),
            Slot::Int(4),
            Slot::Int(4),
            Slot::Int(8),
        ]);
        assert_eq!(regs[4], None);
        assert_eq!(regs[5], None);
        assert_eq!(stacks[4], Some((0, 4, 0)));
        assert_eq!(stacks[5], Some((8, 8, 0)));
        assert_eq!(nsaa, 16);

        // Double-word aligned arg when ncrn == 3 spills completely to stack[0..8],
        // and subsequent 4-byte arg does NOT backfill r3 (AAPCS32 Rule C.6).
        let (regs, stacks, nsaa) = arm32_layout(&[
            Slot::Pointer,
            Slot::Int(4),
            Slot::Int(4),
            Slot::Float(8),
            Slot::Int(4),
        ]);
        assert_eq!(
            regs,
            vec![
                Some((false, 0)),
                Some((false, 1)),
                Some((false, 2)),
                None,
                None,
            ]
        );
        assert_eq!(
            stacks,
            vec![None, None, None, Some((0, 8, 0)), Some((8, 4, 0))]
        );
        assert_eq!(nsaa, 12);

        // 8-byte aligned 16-byte struct after `this` skips r1, splits across r2:r3 and stack[0..8].
        let dpair = st(vec![(0, Slot::Float(8)), (8, Slot::Float(8))], 16);
        let (regs, stacks, nsaa) = arm32_layout(&[Slot::Pointer, dpair, Slot::Int(4)]);
        assert_eq!(regs, vec![Some((false, 0)), Some((false, 2)), None]);
        assert_eq!(stacks, vec![None, Some((0, 8, 8)), Some((8, 4, 0))]);
        assert_eq!(nsaa, 12);

        // 5-byte composite at r3 spills 1 byte onto stack[0], advancing nsaa by 4.
        let five = st(vec![(0, Slot::Int(4)), (4, Slot::Int(1))], 5);
        let (regs, stacks, nsaa) = arm32_layout(&[
            Slot::Pointer,
            Slot::Int(4),
            Slot::Int(4),
            five,
            Slot::Int(4),
        ]);
        assert_eq!(regs[3], Some((false, 3)));
        assert_eq!(stacks[3], Some((0, 1, 4)));
        assert_eq!(stacks[4], Some((4, 4, 0)));
        assert_eq!(nsaa, 8);

        // 1-byte empty C# struct travels in 1 register and returns in r0;
        // 0-byte unknown struct is Pass::None.
        let empty_cs = st(vec![], 1);
        let unknown = st(vec![], 0);
        assert_eq!(arm32_pass(&empty_cs), Pass::Int);
        assert_eq!(arm32_return_pass(&empty_cs), Pass::Int);
        assert_eq!(arm32_pass(&unknown), Pass::None);
        assert_eq!(arm32_return_pass(&unknown), Pass::None);
    }
}
