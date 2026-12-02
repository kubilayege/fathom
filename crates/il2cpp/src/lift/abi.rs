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
}
