//! What the lifter needs to know about the target processor: how calls
//! pass values (the calling convention), what registers are called, and
//! the few machine code shapes it reads directly (call targets, thin
//! wrappers, small getters, runtime helpers). Everything else goes through
//! Ghidra's p-code. [`Arm64`] is the only target so far.

use super::abi::{self, Pass};
use super::ghidra::Slot;
use crate::image::Image;
use std::collections::HashMap;

/// A target processor.
pub trait Arch: Sync {
    /// How a value of slot `s` travels in a call.
    fn pass(&self, s: &Slot) -> Pass;

    /// The first register of each parameter, as (float, number), or None
    /// for one passed on the stack.
    fn assign(&self, params: &[Slot]) -> Vec<Option<(bool, u32)>>;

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

    /// The call targets in the code from `address` to `end`, with tail
    /// branches out of it: (targets, tail branch sites).
    fn calls(&self, image: &Image, address: u64, end: u64) -> (Vec<u64>, Vec<u64>);

    /// Where a thin wrapper (a jump, or a frame around one call) leads.
    fn unwrap(&self, image: &Image, address: u64) -> u64;

    /// The global a function returns the first word of.
    fn global_read(&self, image: &Image, address: u64) -> Option<u64>;

    /// Whether the code at `address` is `Object::IsInst`, given the
    /// address of `Class::IsAssignableFrom`.
    fn is_isinst(&self, image: &Image, address: u64, assignable: u64) -> bool;

    /// What a getter whose whole code reads its result from the object or
    /// struct its first argument points to leaves in the argument
    /// registers: (float register, register number, offset, size), sorted.
    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>>;

    /// The strings a short function loads the addresses of, and the
    /// functions it calls or jumps to (a raiser's call chain).
    fn raiser_scan<'i>(&self, image: &Image<'i>, address: u64) -> (Vec<&'i str>, Vec<u64>);

    /// The vtable offset `il2cpp_object_get_virtual_method` (at `start`)
    /// indexes `Il2CppClass` with.
    fn vtable_offset(&self, image: &Image, start: u64) -> Option<i64>;

    /// The static fields offset `il2cpp_class_get_static_field_data` (at
    /// `address`) reads.
    fn static_fields_offset(&self, image: &Image, address: u64) -> Option<i64>;

    /// Whether code from `target` to `end` can leave other than by its
    /// last call: a return, or a jump or indirect jump out.
    fn leaves(&self, image: &Image, target: u64, end: u64) -> bool;

    /// The function the last instruction before `end` calls, if it is a
    /// call.
    fn last_call(&self, image: &Image, end: u64) -> Option<u64>;
}

/// The word at `address` when it is code.
fn code_word(image: &Image, address: u64) -> Option<u32> {
    image
        .is_code(address)
        .then(|| image.u32_at(address))
        .flatten()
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
                        targets.push(target);
                        tails.push(at);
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

    /// Follows thin wrappers: `b X`, or `str x30, [sp, #-16]!` with at
    /// most two plain instructions (argument setup) before `bl X`.
    fn unwrap(&self, image: &Image, mut address: u64) -> u64 {
        'outer: for _ in 0..4 {
            let Some(first) = code_word(image, address) else {
                break;
            };
            if is_b(first) {
                address = branch_target(first, address);
                continue;
            }
            // `mov w1, w1; b X` and the like: argument fixes, then a jump.
            for k in 1..=2u64 {
                let Some(word) = code_word(image, address + 4 * k) else {
                    break;
                };
                if is_b(word) {
                    let plain = (0..k).all(|j| {
                        code_word(image, address + 4 * j).is_some_and(|w| {
                            w & 0x7c00_0000 != 0x1400_0000
                                && w & 0xfe00_0000 != 0xd600_0000
                                && w != 0xf81f_0ffe
                        })
                    });
                    if plain {
                        address = branch_target(word, address + 4 * k);
                        continue 'outer;
                    }
                    break;
                }
            }
            if first == 0xf81f_0ffe {
                for k in 1..=3u64 {
                    let at = address + 4 * k;
                    let Some(word) = code_word(image, at) else {
                        break 'outer;
                    };
                    if is_bl(word) {
                        address = branch_target(word, at);
                        continue 'outer;
                    }
                    // Any branch or return ends the wrapper shape.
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

    /// What a getter whose whole code reads its result from the object or
    /// struct `x0` points to leaves in the argument registers: (float
    /// register, register number, offset, size) for each, sorted. It may
    /// `ldr` and `ldp` with an unsigned offset from `x0` (until `x0` is
    /// overwritten) and `mov` between integer registers, then `ret`.
    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        let mut regs: HashMap<(bool, u32), (i64, i32)> = HashMap::new();
        let mut base = true;
        for i in 0..6u64 {
            let word = code_word(image, address + 4 * i)?;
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
            // add xd, xn, #imm after an index scaled by 16.
            if word & 0xffc0_0000 == 0x9100_0000 {
                let imm = i64::from((word >> 10) & 0xfff);
                let extended = previous & 0xffe0_0000 == 0x8b20_0000 && (previous >> 10) & 7 == 4;
                let plain = previous & 0xff20_0000 == 0x8b00_0000 && (previous >> 10) & 0x3f == 4;
                if extended {
                    return Some(imm);
                }
                if plain && shifted.is_none() {
                    // That one reads `.method`, 8 bytes in.
                    shifted = Some(imm - 8);
                }
            }
            previous = word;
        }
        shifted
    }

    fn static_fields_offset(&self, image: &Image, address: u64) -> Option<i64> {
        // `ldr x0, [x0, #static_fields]`.
        image
            .u32_at(address)
            .filter(|w| w & 0xffc0_03ff == 0xf940_0000)
            .map(|w| i64::from((w >> 10) & 0xfff) * 8)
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
}
