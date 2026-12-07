//! ARM32 / Thumb-2 (`armeabi-v7a`, AAPCS32 softfp) processor backend for
//! the IL2CPP lifter.

use super::abi::{self, Pass};
use super::arch::{Arch, CtorSource, StaticGetter};
use super::ghidra::Slot;
use crate::image::Image;
use fathom_cil::det::HashSet;

pub struct Arm32;

fn code_word(image: &Image, address: u64) -> Option<u32> {
    let addr = address & !1;
    image.is_code(addr).then(|| image.u32_at(addr)).flatten()
}

fn u16_code(image: &Image, address: u64) -> Option<u16> {
    let bytes = image.bytes(address, 2)?;
    Some(u16::from_le_bytes([bytes[0], bytes[1]]))
}

fn sign_extend_24(word: u32) -> i64 {
    i64::from(((word & 0x00ff_ffff) as i32) << 8 >> 8)
}

/// ARM32 `B` / `BL` branch target (`pc = at + 8`).
fn arm_branch_target(word: u32, at: u64) -> u64 {
    at.wrapping_add_signed(8 + sign_extend_24(word) * 4)
}

/// ARM32 `BLX <label>` target (always targets Thumb; returns normalized even address).
fn arm_blx_imm_target(word: u32, at: u64) -> u64 {
    let h = i64::from((word >> 24) & 1) * 2;
    at.wrapping_add_signed(8 + sign_extend_24(word) * 4 + h)
}

/// Unconditional ARM32 `B` (`cond == 0xe`).
fn is_arm_b(word: u32) -> bool {
    word & 0xff00_0000 == 0xea00_0000
}

/// Conditional ARM32 `B<cc>` (`cond < 0xe`).
fn is_arm_b_cond(word: u32) -> bool {
    word & 0x0f00_0000 == 0x0a00_0000 && (word >> 28) < 0xe
}

/// ARM32 `BL` (any condition `< 0xf`) or `BLX <label>` (`0xfa..`/`0xfb..`).
fn is_arm_call(word: u32) -> bool {
    (word & 0x0f00_0000 == 0x0b00_0000 && (word >> 28) != 0xf)
        || (word & 0xfe00_0000 == 0xfa00_0000)
}

fn arm_call_target(word: u32, at: u64) -> Option<u64> {
    if word & 0x0f00_0000 == 0x0b00_0000 && (word >> 28) != 0xf {
        Some(arm_branch_target(word, at))
    } else if word & 0xfe00_0000 == 0xfa00_0000 {
        Some(arm_blx_imm_target(word, at))
    } else {
        None
    }
}

/// Unconditional ARM32 return: `bx lr`, `pop {..., pc}`, or `ldr pc, [sp], #imm`.
fn is_arm_ret(word: u32) -> bool {
    word == 0xe12f_ff1e
        || (word & 0xffff_8000 == 0xe8bd_8000)
        || (word & 0xffff_f000 == 0xe49d_f000)
}

/// Any (conditional or unconditional) ARM32 return.
fn is_arm_any_ret(word: u32) -> bool {
    (word & 0x0fff_ffff == 0x012f_ff1e && (word >> 28) != 0xf)
        || (word & 0x0fff_8000 == 0x08bd_8000 && (word >> 28) != 0xf)
        || (word & 0x0fff_f000 == 0x049d_f000 && (word >> 28) != 0xf)
}

/// Unconditional `push {..., lr}` (`stmdb sp!, {..., lr}`) or `str lr, [sp, #-imm]!`.
fn is_arm_push_lr(word: u32) -> bool {
    (word & 0xffff_4000 == 0xe92d_4000) || (word & 0xffff_f000 == 0xe52d_e000)
}

/// `dmb <option>` (`0xf57ff050..=0xf57ff05f`).
fn is_arm_dmb(word: u32) -> bool {
    word & 0xffff_fff0 == 0xf57f_f050
}

/// Unconditional `ldr rD, [pc, #±imm12]` -> `(rd, pool_address)`.
fn decode_arm_ldr_pc_imm(word: u32, at: u64) -> Option<(usize, u64)> {
    if word & 0xff7f_0000 != 0xe51f_0000 {
        return None;
    }
    let rd = ((word >> 12) & 0xf) as usize;
    let imm = i64::from(word & 0xfff);
    let signed = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((rd, at.wrapping_add_signed(8 + signed)))
}

/// Unconditional `ldr rD, [pc, rM]` (`0xe79f_0000`) -> `(rd, rm)`.
fn decode_arm_ldr_pc_reg(word: u32) -> Option<(usize, usize)> {
    if word & 0xffff_0ff0 == 0xe79f_0000 {
        Some((((word >> 12) & 0xf) as usize, (word & 0xf) as usize))
    } else {
        None
    }
}

/// Unconditional `add rD, pc, rM` or `add rD, rN, pc` -> `(rd, other_reg)`.
fn decode_arm_add_pc_reg(word: u32) -> Option<(usize, usize)> {
    if word & 0xffef_0ff0 == 0xe08f_0000 {
        Some((((word >> 12) & 0xf) as usize, (word & 0xf) as usize))
    } else if word & 0xffe0_0fff == 0xe080_000f {
        Some((((word >> 12) & 0xf) as usize, ((word >> 16) & 0xf) as usize))
    } else {
        None
    }
}

/// Decodes ARM32 modified immediate (12-bit rotated imm8).
fn decode_arm_imm12(word: u32) -> u32 {
    let imm8 = word & 0xff;
    let rot = ((word >> 8) & 0xf) * 2;
    imm8.rotate_right(rot)
}

/// Unconditional `ldr rD, [rN, #±imm12]` (pre-indexed, no writeback, `rN != pc`).
fn decode_arm_ldr_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xff70_0000 != 0xe510_0000 {
        return None;
    }
    let rn = ((word >> 16) & 0xf) as usize;
    if rn == 15 {
        return None;
    }
    let rd = ((word >> 12) & 0xf) as usize;
    let imm = i64::from(word & 0xfff);
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((rd, rn, off))
}

/// Unconditional `str rD, [rN, #±imm12]` (pre-indexed, no writeback).
fn decode_arm_str_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xff70_0000 != 0xe500_0000 {
        return None;
    }
    let rn = ((word >> 16) & 0xf) as usize;
    let rd = ((word >> 12) & 0xf) as usize;
    let imm = i64::from(word & 0xfff);
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((rd, rn, off))
}

/// Unconditional `mov rD, rM` (unshifted register move).
fn decode_arm_mov_reg(word: u32) -> Option<(usize, usize)> {
    if word & 0xffef_0ff0 == 0xe1a0_0000 {
        Some((((word >> 12) & 0xf) as usize, (word & 0xf) as usize))
    } else {
        None
    }
}

/// Decodes Thumb-2 32-bit `BL` / `BLX` / `B.W` target at `at`.
/// Returns `(is_call, target)`.
fn decode_thumb32_branch(hw1: u16, hw2: u16, at: u64) -> Option<(bool, u64)> {
    if hw1 & 0xf800 != 0xf000 {
        return None;
    }
    let is_bl = hw2 & 0xd000 == 0xd000;
    let is_blx = hw2 & 0xd001 == 0xc000;
    let is_bw = hw2 & 0xd000 == 0x9000;
    if !is_bl && !is_blx && !is_bw {
        return None;
    }
    let s = u32::from((hw1 >> 10) & 1);
    let j1 = u32::from((hw2 >> 13) & 1);
    let j2 = u32::from((hw2 >> 11) & 1);
    let i1 = (!(j1 ^ s)) & 1;
    let i2 = (!(j2 ^ s)) & 1;
    let imm10 = u32::from(hw1 & 0x3ff);
    let imm11 = u32::from(hw2 & 0x7ff);
    let raw = (s << 24) | (i1 << 23) | (i2 << 22) | (imm10 << 12) | (imm11 << 1);
    let signed = i64::from((raw as i32) << 7 >> 7);
    let base = if is_blx { (at + 4) & !3 } else { at + 4 };
    let target = base.wrapping_add_signed(if is_blx { signed & !3 } else { signed });
    Some((is_bl || is_blx, target))
}

/// Collects literal pool addresses inside `[address, end)` referenced by
/// `ldr rD, [pc, #±imm12]` so we do not scan constant-pool data words as code.
fn collect_arm_literal_pools(image: &Image, address: u64, end: u64) -> HashSet<u64> {
    let mut pools = HashSet::default();
    let mut at = address;
    while at < end {
        if let Some(word) = code_word(image, at) {
            // Match both conditional and unconditional `ldr rD, [pc, #±imm12]`
            // and `vldr sD/dD, [pc, #±imm8*4]`.
            if word & 0x0f7f_0000 == 0x051f_0000 && (word >> 28) != 0xf {
                let imm = i64::from(word & 0xfff);
                let signed = if (word >> 23) & 1 != 0 { imm } else { -imm };
                let pool = at.wrapping_add_signed(8 + signed);
                if (address..end).contains(&pool) {
                    pools.insert(pool);
                }
            } else if word & 0x0f3f_0e00 == 0x0d1f_0a00 && (word >> 28) != 0xf {
                // `vldr.32`/`.64` `[pc, #±imm8*4]`
                let imm = i64::from(word & 0xff) * 4;
                let signed = if (word >> 23) & 1 != 0 { imm } else { -imm };
                let pool = at.wrapping_add_signed(8 + signed);
                if (address..end).contains(&pool) {
                    pools.insert(pool);
                    if (word >> 8) & 1 != 0 && pool + 4 < end {
                        pools.insert(pool + 4);
                    }
                }
            }
        }
        at += 4;
    }
    pools
}

/// Follows a PIC ARM32 long-branch linker veneer (`ldr ip, [pc, #0/4];
/// add ip, pc, ip; bx ip` or `ldr pc, [pc, #-4]; <addr>`), returning its
/// normalized target if `address` is such a veneer.
fn decode_arm_veneer(image: &Image, address: u64) -> Option<u64> {
    let w0 = code_word(image, address)?;
    // `ldr pc, [pc, #-4]; .word target` (rare non-PIC stub)
    if w0 == 0xe51f_f004 {
        return image.pointer(address + 4).map(|p| p & !1);
    }
    // `ldr r12, [pc, #imm]; add r12, pc, r12; bx r12`
    if let Some((12, pool)) = decode_arm_ldr_pc_imm(w0, address) {
        let w1 = code_word(image, address + 4)?;
        let w2 = code_word(image, address + 8)?;
        if matches!(decode_arm_add_pc_reg(w1), Some((12, 12))) && w2 == 0xe12f_ff1c {
            let disp = image.u32_at(pool)? as i32;
            return Some((address + 4).wrapping_add_signed(8 + i64::from(disp)) & !1);
        }
    }
    None
}

impl Arch for Arm32 {
    fn pointer_size(&self) -> u32 {
        4
    }

    fn pass(&self, s: &Slot) -> Pass {
        abi::arm32_pass(s)
    }

    fn return_pass(&self, s: &Slot) -> Pass {
        abi::arm32_return_pass(s)
    }

    fn sret_in_arg0(&self) -> bool {
        true
    }

    fn assign(&self, params: &[Slot]) -> Vec<Option<(bool, u32)>> {
        abi::arm32_assign(params)
    }

    fn stack_offsets(&self, params: &[Slot]) -> (Vec<Option<(u64, u32)>>, u64) {
        abi::arm32_stack_offsets(params)
    }

    fn stack_parts(&self, params: &[Slot]) -> (Vec<Option<(u64, u32, u64)>>, u64) {
        abi::arm32_stack_parts(params)
    }

    fn argument_register(&self, name: &str) -> Option<(bool, u32)> {
        let n: u32 = name.strip_prefix('r')?.parse().ok()?;
        (n < 4).then_some((false, n))
    }

    fn register_class(&self, name: &str) -> Option<(bool, u32)> {
        let (first, rest) = name.split_at_checked(1)?;
        let n: u32 = rest.parse().ok()?;
        match first {
            "r" if n <= 12 => Some((false, n)),
            "s" | "d" | "q" => Some((true, n)),
            _ => None,
        }
    }

    fn is_float_register(&self, name: &str) -> bool {
        let Some((first, rest)) = name.split_at_checked(1) else {
            return false;
        };
        matches!(first, "s" | "d" | "q")
            && !rest.is_empty()
            && rest.bytes().all(|b| b.is_ascii_digit())
    }

    fn stack_pointer(&self) -> &'static str {
        "sp"
    }

    fn result_address_register(&self) -> &'static str {
        "r0"
    }

    fn first_arg_register(&self) -> &'static str {
        "r0"
    }

    fn second_arg_register(&self) -> &'static str {
        "r1"
    }

    fn calls(&self, image: &Image, address: u64, end: u64) -> (Vec<u64>, Vec<u64>) {
        self.calls_in_mode(image, address, end, false)
    }

    fn calls_in_mode(
        &self,
        image: &Image,
        address: u64,
        end: u64,
        thumb: bool,
    ) -> (Vec<u64>, Vec<u64>) {
        let mut targets = Vec::new();
        let mut tails = Vec::new();
        if thumb {
            let mut at = address;
            while at + 2 <= end {
                let Some(hw1) = u16_code(image, at) else {
                    break;
                };
                if matches!(hw1 & 0xf800, 0xe800 | 0xf000 | 0xf800) && at + 4 <= end {
                    if let Some(hw2) = u16_code(image, at + 2)
                        && let Some((is_call, target)) = decode_thumb32_branch(hw1, hw2, at)
                    {
                        if is_call {
                            if image.is_code(target) {
                                targets.push(target);
                            }
                        } else if !(address..end).contains(&target) && image.is_code(target) {
                            targets.push(target);
                            tails.push(at);
                        }
                    }
                    at += 4;
                } else {
                    at += 2;
                }
            }
            return (targets, tails);
        }
        let pools = collect_arm_literal_pools(image, address, end);
        let mut at = address;
        while at < end {
            if !pools.contains(&at)
                && let Some(word) = code_word(image, at)
            {
                if let Some(target) = arm_call_target(word, at) {
                    if image.is_code(target) {
                        targets.push(target);
                    }
                } else if is_arm_b(word) {
                    let target = arm_branch_target(word, at);
                    if !(address..end).contains(&target) && image.is_code(target) {
                        targets.push(target);
                        tails.push(at);
                    }
                } else if word & 0xffff_fff0 == 0xe12f_ff10 && (word & 0xf) != 14 && at > address {
                    // `bx rN` (`rN != lr`) right after frame teardown: indirect tail call.
                    let prev = code_word(image, at - 4).unwrap_or(0);
                    let tore_down = (prev & 0xffff_0000 == 0xe8bd_0000)
                        || (prev & 0xffff_f000 == 0xe49d_e000)
                        || (prev & 0xffff_f000 == 0xe28d_d000);
                    if tore_down {
                        tails.push(at);
                    }
                }
            }
            at += 4;
        }
        (targets, tails)
    }

    fn unwrap(&self, image: &Image, mut address: u64) -> u64 {
        'outer: for _ in 0..4 {
            if let Some(target) = decode_arm_veneer(image, address) {
                address = target;
                continue;
            }
            let Some(first) = code_word(image, address) else {
                break;
            };
            if is_arm_b(first) {
                let target = arm_branch_target(first, address);
                if image.is_code(target) {
                    address = target;
                    continue;
                }
                break;
            }
            // Up to 3 plain arg-setup / field-zeroing instructions followed by `b X`
            // (e.g. `il2cpp_raise_exception`, `il2cpp_gc_wbarrier_set_field`,
            // `il2cpp_codegen_raise_exception`, `InitializeRuntimeMetadata`).
            for k in 1..=3u64 {
                let Some(word) = code_word(image, address + 4 * k) else {
                    break;
                };
                if is_arm_b(word) {
                    let plain = (0..k).all(|j| {
                        code_word(image, address + 4 * j).is_some_and(|w| {
                            !is_arm_b(w)
                                && !is_arm_b_cond(w)
                                && !is_arm_call(w)
                                && !is_arm_any_ret(w)
                                && !is_arm_push_lr(w)
                        })
                    });
                    if plain {
                        let target = arm_branch_target(word, address + 4 * k);
                        if image.is_code(target) {
                            address = target;
                            continue 'outer;
                        }
                    }
                    break;
                }
            }
            // Frame wrapper: `push {r11, lr}; [mov r11, sp]; [arg setup]; bl X; [dmb]; pop {r11, pc}`
            if is_arm_push_lr(first) {
                for k in 1..=3u64 {
                    let at = address + 4 * k;
                    let Some(word) = code_word(image, at) else {
                        break 'outer;
                    };
                    if let Some(target) = arm_call_target(word, at) {
                        let next = code_word(image, at + 4);
                        let returns = next.is_some_and(is_arm_ret);
                        let barrier_returns = next.is_some_and(is_arm_dmb)
                            && code_word(image, at + 8).is_some_and(is_arm_ret);
                        if (returns || barrier_returns) && image.is_code(target) {
                            address = target;
                            continue 'outer;
                        }
                        break 'outer;
                    }
                    if is_arm_b(word) || is_arm_b_cond(word) || is_arm_any_ret(word) {
                        break 'outer;
                    }
                }
            }
            break;
        }
        address
    }

    fn global_read(&self, image: &Image, address: u64) -> Option<u64> {
        let w0 = code_word(image, address)?;
        let w1 = code_word(image, address + 4)?;
        let w2 = code_word(image, address + 8)?;
        let (rd, pool) = decode_arm_ldr_pc_imm(w0, address)?;
        let disp = image.u32_at(pool)? as i32;
        let target = (address + 4).wrapping_add_signed(8 + i64::from(disp));
        // Form A (v24/v27 direct): `ldr r0, [pc, #imm]; ldr r0, [pc, r0]; bx lr`
        if decode_arm_ldr_pc_reg(w1) == Some((0, rd)) && is_arm_ret(w2) {
            return Some(target);
        }
        // Form B (v29 GOT indirect): `ldr r0, [pc, #imm]; ldr r0, [pc, r0]; ldr r0, [r0]; bx lr`
        if decode_arm_ldr_pc_reg(w1) == Some((rd, rd))
            && decode_arm_ldr_imm(w2) == Some((0, rd, 0))
            && code_word(image, address + 12).is_some_and(is_arm_ret)
        {
            return image.pointer(target);
        }
        // Form C (PIC direct): `ldr rD, [pc, #imm]; add rD, pc, rD; ldr r0, [rD]; bx lr`
        if decode_arm_add_pc_reg(w1) == Some((rd, rd))
            && decode_arm_ldr_imm(w2) == Some((0, rd, 0))
            && code_word(image, address + 12).is_some_and(is_arm_ret)
        {
            return Some(target);
        }
        // Form D (PIC GOT): `ldr rD, [pc, #imm]; add rD, pc, rD; ldr rD, [rD]; ldr r0, [rD]; bx lr`
        if decode_arm_add_pc_reg(w1) == Some((rd, rd))
            && decode_arm_ldr_imm(w2) == Some((rd, rd, 0))
            && code_word(image, address + 12).and_then(decode_arm_ldr_imm) == Some((0, rd, 0))
            && code_word(image, address + 16).is_some_and(is_arm_ret)
        {
            return image.pointer(target);
        }
        None
    }

    fn is_isinst(&self, image: &Image, address: u64, assignable: u64) -> bool {
        let (mut null_check, mut class_load, mut asks) = (false, false, false);
        let mut obj_reg = 0usize;
        for i in 0..16u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
                break;
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(word)
                && rm == obj_reg
                && (4..=10).contains(&rd)
            {
                obj_reg = rd;
            }
            // `cmp r0, #0` (or `cmp obj_reg, #0`)
            if word & 0xfff0_ffff == 0xe350_0000 {
                let rn = ((word >> 16) & 0xf) as usize;
                if rn == 0 || rn == obj_reg {
                    null_check = true;
                }
            }
            // `ldr rD, [r0]` or `ldr rD, [obj_reg]`
            if let Some((_, rn, 0)) = decode_arm_ldr_imm(word)
                && (rn == 0 || rn == obj_reg)
            {
                class_load = true;
            }
            if let Some(target) = arm_call_target(word, at)
                && target == assignable
            {
                asks = true;
                break;
            }
        }
        null_check && class_load && asks
    }

    fn is_metadata_init(&self, image: &Image, address: u64, pre_v27: bool) -> bool {
        let scan = |addr: u64, limit: u64| -> bool {
            let (mut kind_extract, mut index_extract) = (false, false);
            for i in 0..limit {
                let Some(word) = code_word(image, addr + 4 * i) else {
                    break;
                };
                // `lsr #29` in any shifted-register ALU op (e.g. `lsr r1, r0, #29`
                // or `add r2, r2, r0, lsr #29`) or `ubfx rD, rN, #29, #3`.
                let is_lsr29 = word & 0x0e00_0ff0 == 0x0000_0ea0 && (word >> 28) != 0xf;
                let is_ubfx_29_3 = word & 0x0fff_0ff0 == 0x07e2_0ed0 && (word >> 28) != 0xf;
                if is_lsr29 || is_ubfx_29_3 {
                    kind_extract = true;
                }
                if pre_v27 {
                    // `bic rD, rN, #0xe0000000` (rot=2, imm8=0x0e -> 0x20e) or
                    // `ubfx rD, rN, #0, #29` (widthm1=28=0x1c, lsb=0).
                    let is_bic_top3 = word & 0x0fe0_0fff == 0x03c0_020e && (word >> 28) != 0xf;
                    let is_ubfx_0_29 = word & 0x0fff_0ff0 == 0x07fc_0050 && (word >> 28) != 0xf;
                    if is_bic_top3 || is_ubfx_0_29 {
                        index_extract = true;
                    }
                } else {
                    // `ubfx rD, rN, #1, #28` (widthm1=27=0x1b, lsb=1 -> 0x07fb_00d0)
                    let is_ubfx_1_28 = word & 0x0fff_0ff0 == 0x07fb_00d0 && (word >> 28) != 0xf;
                    if is_ubfx_1_28 {
                        index_extract = true;
                    }
                }
                if kind_extract && index_extract {
                    return true;
                }
                if is_arm_ret(word) {
                    break;
                }
            }
            false
        };
        if scan(address, if pre_v27 { 64 } else { 32 }) {
            return true;
        }
        // Pre-v27 `MetadataCache::InitializeMethodMetadata(uint32_t index)`:
        // indexes `metadataUsageLists[index]` with `lsl #3` and calls
        // `InitializeMethodMetadataRange`.
        if pre_v27 {
            let mut saw_list_index = false;
            for i in 0..24u64 {
                let at = address + 4 * i;
                let Some(word) = code_word(image, at) else {
                    break;
                };
                if is_arm_ret(word) {
                    break;
                }
                // `ldr rD, [rN, rM, lsl #3][!]` or `add rD, rN, rM, lsl #3`
                if word & 0x0f50_0ff0 == 0x0710_0180 || word & 0x0fe0_0ff0 == 0x0080_0180 {
                    saw_list_index = true;
                }
                if let Some(target) = arm_call_target(word, at) {
                    return saw_list_index && scan(target, 64);
                }
            }
        }
        false
    }

    fn is_void_metadata_init_wrapper(&self, image: &Image, address: u64) -> bool {
        // `push {..., lr}; [mov r11, sp]; bl target; dmb ish; pop {..., pc}`
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        if !is_arm_push_lr(w0) {
            return false;
        }
        let check = |call_at: u64| {
            code_word(image, call_at).is_some_and(is_arm_call)
                && code_word(image, call_at + 4).is_some_and(is_arm_dmb)
                && code_word(image, call_at + 8).is_some_and(is_arm_ret)
        };
        check(address + 4)
            || (code_word(image, address + 4) == Some(0xe1a0_b00d) && check(address + 8))
    }

    fn is_method_rgctx_init(&self, image: &Image, address: u64) -> bool {
        let check_body = |addr: u64| -> bool {
            let mut loaded_reg: Option<usize> = None;
            let mut saw_dmb = false;
            for i in 0..10u64 {
                let Some(word) = code_word(image, addr + 4 * i) else {
                    break;
                };
                // `ldr rD, [r0, #0x1c]` (v29+) or `ldr rD, [r0, #0x18]` (pre-v29)
                if let Some((rd, 0, off)) = decode_arm_ldr_imm(word)
                    && matches!(off, 0x18 | 0x1c)
                {
                    loaded_reg = Some(rd);
                } else if loaded_reg.is_some() && is_arm_dmb(word) {
                    saw_dmb = true;
                } else if let Some(rd) = loaded_reg
                    && saw_dmb
                    && word & 0xfff0_ffff == 0xe350_0000
                    && ((word >> 16) & 0xf) as usize == rd
                {
                    return true;
                } else if is_arm_ret(word) {
                    break;
                }
            }
            false
        };
        if check_body(address) {
            return true;
        }
        let mut saved_reg: Option<usize> = None;
        let mut called_target: Option<u64> = None;
        let mut restored = false;
        for i in 0..12u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
                return restored && called_target.is_some_and(check_body);
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(word) {
                if called_target.is_none() && rm == 0 && (4..=10).contains(&rd) {
                    saved_reg = Some(rd);
                } else if called_target.is_some() && rd == 0 && saved_reg == Some(rm) {
                    restored = true;
                }
            } else if let Some(target) = arm_call_target(word, at)
                && called_target.is_none()
            {
                called_target = Some(target);
            } else if is_arm_b(word) {
                return false;
            }
        }
        false
    }

    fn is_class_init_return(&self, image: &Image, address: u64, raise: u64) -> bool {
        let mut saved_reg: Option<usize> = None;
        let mut saw_call = false;
        let mut exc_reg: Option<usize> = None;
        let mut cmp_exc = false;
        let mut raise_block: Option<u64> = None;
        let mut restored = false;
        for i in 0..16u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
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
                    if let Some(target) = arm_call_target(rw, rat)
                        && self.unwrap(image, target) == raise
                    {
                        return true;
                    }
                    if is_arm_b(rw) && self.unwrap(image, arm_branch_target(rw, rat)) == raise {
                        return true;
                    }
                    if is_arm_ret(rw) {
                        break;
                    }
                }
                return false;
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(word) {
                if !saw_call && rm == 0 && (4..=10).contains(&rd) {
                    saved_reg = Some(rd);
                } else if saw_call && rd == 0 && saved_reg == Some(rm) {
                    restored = true;
                }
            } else if arm_call_target(word, at).is_some() && !saw_call && saved_reg.is_some() {
                saw_call = true;
            } else if let Some(sr) = saved_reg
                && saw_call
                && exc_reg.is_none()
                && ((word & 0xff70_0000 == 0xe510_0000 || word & 0xff70_0000 == 0xe550_0000)
                    && ((word >> 16) & 0xf) as usize == sr)
            {
                exc_reg = Some(((word >> 12) & 0xf) as usize);
            } else if let Some(er) = exc_reg
                && !cmp_exc
                && ((word & 0xfff0_ffff == 0xe350_0000 && ((word >> 16) & 0xf) as usize == er)
                    || (word & 0xfff0_f000 == 0xe310_0000 && ((word >> 16) & 0xf) as usize == er))
            {
                cmp_exc = true;
            } else if cmp_exc && raise_block.is_none() && (word & 0xff00_0000 == 0x1a00_0000) {
                // `bne raise_block`
                raise_block = Some(arm_branch_target(word, at));
            }
        }
        false
    }

    fn is_null_check(&self, image: &Image, address: u64, is_raiser: &dyn Fn(u64) -> bool) -> bool {
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        // `cmp r0, #0`
        if w0 != 0xe350_0000 {
            return false;
        }
        let raises_at = |at: u64| -> bool {
            for j in 0..3u64 {
                let pc = at + 4 * j;
                let Some(w) = code_word(image, pc) else {
                    return false;
                };
                if let Some(target) = arm_call_target(w, pc) {
                    return is_raiser(target);
                }
                if is_arm_b(w) {
                    return is_raiser(arm_branch_target(w, pc));
                }
                if !is_arm_push_lr(w) && w != 0xe1a0_b00d {
                    return false;
                }
            }
            false
        };
        let Some(w1) = code_word(image, address + 4) else {
            return false;
        };
        // Form A: `cmp r0, #0; bxne lr; [push]; b/bl raiser`
        if w1 == 0x112f_ff1e {
            return raises_at(address + 8);
        }
        // Form B: `cmp r0, #0; bne ret; [push]; b/bl raiser; ret: bx lr`
        if w1 & 0xff00_0000 == 0x1a00_0000 {
            let target = arm_branch_target(w1, address + 4);
            if target > address + 8
                && target <= address + 24
                && code_word(image, target).is_some_and(is_arm_ret)
            {
                return raises_at(address + 8);
            }
        }
        // Form C: `cmp r0, #0; beq fail; bx lr; fail: [push]; b/bl raiser`
        if w1 & 0xff00_0000 == 0x0a00_0000 && code_word(image, address + 8).is_some_and(is_arm_ret)
        {
            let fail = arm_branch_target(w1, address + 4);
            if fail >= address + 12 && fail <= address + 24 {
                return raises_at(fail);
            }
        }
        false
    }

    fn is_memory_barrier(&self, image: &Image, address: u64) -> bool {
        code_word(image, address).is_some_and(is_arm_dmb)
            && code_word(image, address + 4).is_some_and(is_arm_ret)
    }

    fn is_array_element_type_check(
        &self,
        image: &Image,
        address: u64,
        is_isinst: &dyn Fn(u64) -> bool,
        is_mismatch: &dyn Fn(u64) -> bool,
    ) -> bool {
        let returns_quickly = |start: u64| -> bool {
            for j in 0..4u64 {
                let Some(w) = code_word(image, start + 4 * j) else {
                    return false;
                };
                if is_arm_ret(w) {
                    return true;
                }
                if is_arm_b(w) || is_arm_call(w) {
                    return false;
                }
            }
            false
        };
        let mut saw_null_val_check = false;
        let mut klass_reg: Option<usize> = None;
        let mut saw_elem_klass = false;
        let mut saw_isinst = false;
        let mut cmp_res = false;
        let mut fail_pc: Option<u64> = None;
        for i in 0..16u64 {
            let pc = address + 4 * i;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if is_arm_ret(w) {
                break;
            }
            if !saw_isinst && w == 0xe351_0000 {
                // `cmp r1, #0`
                if let Some(w1) = code_word(image, pc + 4) {
                    if w1 == 0x012f_ff1e {
                        saw_null_val_check = true;
                    } else if w1 & 0xff00_0000 == 0x0a00_0000 {
                        let t = arm_branch_target(w1, pc + 4);
                        if t > pc && t <= address + 80 && returns_quickly(t) {
                            saw_null_val_check = true;
                        }
                    }
                }
            } else if !saw_isinst && let Some((rd, 0, 0)) = decode_arm_ldr_imm(w) {
                klass_reg = Some(rd);
            } else if !saw_isinst
                && let Some(kr) = klass_reg
                && let Some((_, rn, off)) = decode_arm_ldr_imm(w)
                && rn == kr
                && (4..=0x60).contains(&off)
            {
                saw_elem_klass = true;
            } else if let Some(target) = arm_call_target(w, pc) {
                if saw_isinst || !is_isinst(target) {
                    return false;
                }
                saw_isinst = true;
            } else if saw_isinst && w == 0xe350_0000 {
                cmp_res = true;
            } else if saw_isinst && cmp_res && w & 0xff00_0000 == 0x0a00_0000 {
                fail_pc = Some(arm_branch_target(w, pc));
                break;
            } else if saw_isinst && cmp_res && w & 0xff00_0000 == 0x1a00_0000 {
                let t = arm_branch_target(w, pc);
                if returns_quickly(t) {
                    fail_pc = Some(pc + 4);
                    break;
                }
            } else if is_arm_b(w) {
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
            let pc = fail + 4 * j;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if is_arm_ret(w) {
                return false;
            }
            if let Some(target) = arm_call_target(w, pc)
                && is_mismatch(target)
            {
                return true;
            }
            if is_arm_b(w) && is_mismatch(arm_branch_target(w, pc)) {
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
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        // `ldr rR, [r0, #0xc]` (`Il2CppArray.max_length`)
        let Some((len_reg, 0, 0xc)) = decode_arm_ldr_imm(w0) else {
            return false;
        };
        let Some(w1) = code_word(image, address + 4) else {
            return false;
        };
        let Some(w2) = code_word(image, address + 8) else {
            return false;
        };
        // `cmp r1, rLen; bhs fail` (cond 2 = hs) or `cmp rLen, r1; bls fail` (cond 9 = ls)
        let cmp_fwd = w1 == (0xe151_0000 | len_reg as u32) && (w2 & 0xff00_0000 == 0x2a00_0000);
        let cmp_rev =
            w1 == (0xe150_0001 | ((len_reg as u32) << 16)) && (w2 & 0xff00_0000 == 0x9a00_0000);
        if !cmp_fwd && !cmp_rev {
            return false;
        }
        let fail_pc = arm_branch_target(w2, address + 8);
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
            // `add rD, r0, r1, lsl #2` (`0xe080_?101`)
            if w & 0xffff_0fff == 0xe080_0101 {
                saw_scale = true;
            }
            // `str r2, [rN, #0x10]` / `str r2, [rN, #0x10]!` / `str r2, [rN]`
            if w & 0xffd0_ffff == 0xe580_2010 || w & 0xfff0_ffff == 0xe580_2000 {
                saw_store = true;
            }
            if is_arm_b(w) {
                saw_wb = is_write_barrier(arm_branch_target(w, pc));
                break;
            }
            if let Some(target) = arm_call_target(w, pc) {
                if !is_write_barrier(target) {
                    return false;
                }
                saw_wb = true;
            }
            pc += 4;
        }
        if !(saw_scale && saw_store && saw_wb) {
            return false;
        }
        for j in 0..4u64 {
            let fpc = fail_pc + 4 * j;
            let Some(w) = code_word(image, fpc) else {
                return false;
            };
            if is_arm_ret(w) {
                return false;
            }
            if let Some(target) = arm_call_target(w, fpc)
                && is_oob(target)
            {
                return true;
            }
            if is_arm_b(w) && is_oob(arm_branch_target(w, fpc)) {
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
        let mut lits = [None::<u32>; 16];
        let mut saw_unwind_str = false;
        for i in 0..48u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
                return false;
            }
            if let Some((rd, pool)) = decode_arm_ldr_pc_imm(word, at) {
                lits[rd] = image.u32_at(pool);
            } else if word & 0x0ff0_0000 == 0x0300_0000 {
                let rd = ((word >> 12) & 0xf) as usize;
                let imm16 = ((word >> 4) & 0xf000) | (word & 0xfff);
                lits[rd] = Some(imm16);
            } else if word & 0x0ff0_0000 == 0x0340_0000 {
                let rd = ((word >> 12) & 0xf) as usize;
                let imm16 = ((word >> 4) & 0xf000) | (word & 0xfff);
                if let Some(lo) = lits[rd] {
                    lits[rd] = Some((imm16 << 16) | (lo & 0xffff));
                }
            } else if let Some((_, rm)) = decode_arm_add_pc_reg(word) {
                if let Some(disp) = lits[rm] {
                    let ptr = at.wrapping_add_signed(8 + i64::from(disp as i32));
                    if let Some(text) = image.c_string(ptr)
                        && (text == "_Unwind_Resume" || text.starts_with("_Unwind_Resume("))
                    {
                        saw_unwind_str = true;
                    }
                }
            } else if let Some(target) = arm_call_target(word, at)
                && is_abort(target)
            {
                return saw_unwind_str;
            } else if is_arm_b(word) && is_abort(arm_branch_target(word, at)) {
                return saw_unwind_str;
            }
        }
        false
    }

    fn is_identity_ret(&self, image: &Image, address: u64) -> bool {
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        if w0 == 0xe12f_ff1e {
            return true;
        }
        w0 == 0xe1a0_0000 && code_word(image, address + 4) == Some(0xe12f_ff1e)
    }

    fn call_at(&self, image: &Image, address: u64) -> Option<u64> {
        let word = code_word(image, address)?;
        arm_call_target(word, address)
    }

    fn branches_to(&self, image: &Image, start: u64, end: u64, target: u64) -> Vec<u64> {
        let mut sites = Vec::new();
        let mut at = start & !3;
        while at < end {
            if let Some(word) = image.u32_at(at) {
                if arm_call_target(word, at) == Some(target)
                    || (is_arm_b(word) && arm_branch_target(word, at) == target)
                {
                    sites.push(at);
                }
            }
            at += 4;
        }
        sites
    }

    fn is_clang_terminate(
        &self,
        image: &Image,
        address: u64,
        is_begin_catch: &dyn Fn(u64) -> bool,
        is_terminate: &dyn Fn(u64) -> bool,
    ) -> bool {
        let mut saw_begin = false;
        for i in 0..8u64 {
            let pc = address + 4 * i;
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if is_arm_ret(w) {
                return false;
            }
            if let Some(target) = arm_call_target(w, pc) {
                if !saw_begin && is_begin_catch(target) {
                    saw_begin = true;
                } else if saw_begin && is_terminate(target) {
                    return true;
                } else {
                    return false;
                }
            } else if is_arm_b(w) {
                return saw_begin && is_terminate(arm_branch_target(w, pc));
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
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        // `ldr` or `ldrb` from `[r0, #imm]`
        let loaded = if w0 & 0xff7f_0000 == 0xe510_0000 || w0 & 0xff7f_0000 == 0xe550_0000 {
            Some(((w0 >> 12) & 0xf) as usize)
        } else {
            None
        };
        let Some(rt) = loaded else {
            return false;
        };
        let Some(w1) = code_word(image, address + 4) else {
            return false;
        };
        if w1 != (0xe350_0000 | ((rt as u32) << 16)) {
            return false;
        }
        let Some(w2) = code_word(image, address + 8) else {
            return false;
        };
        // `bxne lr; b class_init`
        if w2 == 0x112f_ff1e {
            return code_word(image, address + 12)
                .is_some_and(|w| is_arm_b(w) && is_class_init(arm_branch_target(w, address + 12)));
        }
        // `bne ret; b class_init; ret: bx lr`
        if w2 & 0xff00_0000 == 0x1a00_0000 {
            let ret_pc = arm_branch_target(w2, address + 8);
            if ret_pc == address + 16
                && code_word(image, ret_pc).is_some_and(is_arm_ret)
                && code_word(image, address + 12).is_some_and(|w| {
                    is_arm_b(w) && is_class_init(arm_branch_target(w, address + 12))
                })
            {
                return true;
            }
        }
        // `beq init; bx lr; init: b class_init`
        if w2 & 0xff00_0000 == 0x0a00_0000 && code_word(image, address + 12).is_some_and(is_arm_ret)
        {
            let init_pc = arm_branch_target(w2, address + 8);
            if init_pc == address + 16
                && code_word(image, init_pc)
                    .is_some_and(|w| is_arm_b(w) && is_class_init(arm_branch_target(w, init_pc)))
            {
                return true;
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
            Src(CtorSource),
        }
        let mut regs: [Option<Val>; 16] = [None; 16];
        regs[0] = Some(Val::This(0));
        for r in 1..4 {
            regs[r] = Some(Val::Src(CtorSource::Param(false, r as u32)));
        }
        let mut stores: Vec<(i64, i32, CtorSource)> = Vec::new();
        for i in 0..16u64 {
            let at = address + 4 * i;
            let w = code_word(image, at)?;
            if is_arm_ret(w) {
                if stores.is_empty() {
                    return None;
                }
                stores.sort_by_key(|&(off, _, _)| off);
                return Some(stores);
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                regs[rd] = regs[rm];
            } else if w & 0xfff0_f000 == 0xe3a0_0000 {
                // `mov rD, #imm`
                let rd = ((w >> 12) & 0xf) as usize;
                regs[rd] = Some(Val::Src(CtorSource::Const(u64::from(decode_arm_imm12(w)))));
            } else if w & 0x0ff0_0000 == 0xe300_0000 {
                // `movw rD, #imm16`
                let rd = ((w >> 12) & 0xf) as usize;
                let imm16 = ((w >> 4) & 0xf000) | (w & 0xfff);
                regs[rd] = Some(Val::Src(CtorSource::Const(u64::from(imm16))));
            } else if let Some((rt, rn, off)) = decode_arm_str_imm(w) {
                let Some(Val::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(Val::Src(src)) = regs[rt] else {
                    return None;
                };
                stores.push((base + off, 4, src));
            } else if is_arm_b(w) {
                let target = arm_branch_target(w, at);
                if is_write_barrier(target) && !stores.is_empty() {
                    stores.sort_by_key(|&(off, _, _)| off);
                    return Some(stores);
                }
                return None;
            } else {
                return None;
            }
        }
        None
    }

    fn generic_virtual_method(&self, image: &Image, start: u64) -> Option<u64> {
        let mut found = None;
        for i in 0..96u64 {
            let at = start + 4 * i;
            let word = code_word(image, at)?;
            if is_arm_ret(word) {
                break;
            }
            if is_arm_b(word) {
                let target = arm_branch_target(word, at);
                if !(start..start + 0x200).contains(&target) && image.is_code(target) {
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
            if is_arm_ret(word) {
                break;
            }
            // `beq target` forward inside `Object::GetVirtualMethod`, where
            // `target` immediately does `bl slow_path; b ...`.
            if word & 0xff00_0000 == 0x0a00_0000 {
                let target = arm_branch_target(word, at);
                if target <= at || target >= start + 0x180 {
                    continue;
                }
                for j in 0..4u64 {
                    let call_at = target + 4 * j;
                    let Some(w) = code_word(image, call_at) else {
                        break;
                    };
                    if let Some(callee) = arm_call_target(w, call_at)
                        && code_word(image, call_at + 4).is_some_and(is_arm_b)
                    {
                        return Some(callee);
                    }
                    if is_arm_ret(w) || is_arm_b(w) {
                        break;
                    }
                }
            }
        }
        None
    }

    fn first_call(&self, image: &Image, address: u64) -> Option<u64> {
        for i in 0..16u64 {
            let at = address + 4 * i;
            let word = code_word(image, at)?;
            if let Some(target) = arm_call_target(word, at) {
                return Some(target);
            }
            if is_arm_ret(word) || is_arm_b(word) {
                break;
            }
        }
        None
    }

    fn is_compare_exchange64(&self, _image: &Image, _address: u64, _cas8: Option<u64>) -> bool {
        // ARM32 `Interlocked.CompareExchange` uses `ldrex`/`strex` (or `ldrexd`/`strexd`).
        // Fail closed for now; can be recognized structurally if needed.
        false
    }

    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        // Simple leaf getter: `ldr[b|h] r0, [r0, #off]; bx lr` (or 64-bit pair in r0, r1).
        let mut out: Vec<(bool, u32, i64, i32)> = Vec::new();
        let mut r0_live = true;
        for i in 0..6u64 {
            let w = code_word(image, address + 4 * i)?;
            if is_arm_ret(w) {
                if out.is_empty() {
                    return None;
                }
                out.sort_by_key(|&(_, r, off, _)| (r, off));
                return Some(out);
            }
            if !r0_live {
                return None;
            }
            if let Some((rd, 0, off)) = decode_arm_ldr_imm(w)
                && rd < 2
            {
                out.push((false, rd as u32, off, 4));
                if rd == 0 {
                    r0_live = false;
                }
            } else if w & 0xff7f_0000 == 0xe550_0000 && ((w >> 12) & 0xf) == 0 {
                // `ldrb r0, [r0, #imm]`
                let imm = i64::from(w & 0xfff);
                let off = if (w >> 23) & 1 != 0 { imm } else { -imm };
                out.push((false, 0, off, 1));
                r0_live = false;
            } else if w & 0xff7f_00f0 == 0xe1d0_00b0 && ((w >> 12) & 0xf) == 0 {
                // `ldrh r0, [r0, #imm8]`
                let imm = i64::from(((w >> 4) & 0xf0) | (w & 0xf));
                let off = if (w >> 23) & 1 != 0 { imm } else { -imm };
                out.push((false, 0, off, 2));
                r0_live = false;
            } else {
                return None;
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
        let mut out: Vec<(bool, u32, i64, i32)> = Vec::new();
        for i in 0..6u64 {
            let at = address + 4 * i;
            let w = code_word(image, at)?;
            if is_arm_ret(w) {
                if out.is_empty() {
                    return None;
                }
                out.sort_by_key(|&(_, r, off, _)| (r, off));
                return Some(out);
            }
            if let Some((rt, 0, off)) = decode_arm_str_imm(w)
                && (1..4).contains(&rt)
            {
                out.push((false, rt as u32, off, 4));
            } else if w & 0xff7f_0000 == 0xe540_0000 && (1..4).contains(&((w >> 12) & 0xf)) {
                let rt = (w >> 12) & 0xf;
                let imm = i64::from(w & 0xfff);
                let off = if (w >> 23) & 1 != 0 { imm } else { -imm };
                out.push((false, rt, off, 1));
            } else if is_arm_b(w) {
                if is_write_barrier(arm_branch_target(w, at)) && !out.is_empty() {
                    out.sort_by_key(|&(_, r, off, _)| (r, off));
                    return Some(out);
                }
                return None;
            } else {
                return None;
            }
        }
        None
    }

    fn static_getter(
        &self,
        _image: &Image,
        _address: u64,
        _statics: i64,
        _follow: &dyn Fn(u64) -> Option<u64>,
    ) -> Option<StaticGetter> {
        None
    }

    fn raiser_scan<'i>(&self, image: &Image<'i>, address: u64) -> (Vec<&'i str>, Vec<u64>) {
        let mut lits = [None::<u32>; 16];
        let mut strings: Vec<&'i str> = Vec::new();
        let mut callees = Vec::new();
        for i in 0..20u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
                break;
            }
            if let Some((rd, pool)) = decode_arm_ldr_pc_imm(word, at) {
                lits[rd] = image.u32_at(pool);
            } else if word & 0x0ff0_0000 == 0x0300_0000 {
                // `movw rD, #imm16`
                let rd = ((word >> 12) & 0xf) as usize;
                let imm16 = ((word >> 4) & 0xf000) | (word & 0xfff);
                lits[rd] = Some(imm16);
            } else if word & 0x0ff0_0000 == 0x0340_0000 {
                // `movt rD, #imm16`
                let rd = ((word >> 12) & 0xf) as usize;
                let imm16 = ((word >> 4) & 0xf000) | (word & 0xfff);
                if let Some(lo) = lits[rd] {
                    lits[rd] = Some((imm16 << 16) | (lo & 0xffff));
                }
            } else if let Some((_, rm)) = decode_arm_add_pc_reg(word) {
                if let Some(disp) = lits[rm] {
                    let ptr = at.wrapping_add_signed(8 + i64::from(disp as i32));
                    if let Some(text) = image.c_string(ptr) {
                        strings.push(text);
                    }
                }
            } else if let Some(target) = arm_call_target(word, at) {
                if image.is_code(target) {
                    callees.push(target);
                }
            } else if is_arm_b(word) {
                let target = arm_branch_target(word, at);
                if image.is_code(target) {
                    callees.push(target);
                }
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
            // `add rD, rN, rM, lsl #3` (vtable entry stride = 8 bytes on 32-bit).
            let scaled = previous & 0x0fe0_0ff0 == 0x0080_0180;
            if scaled {
                // `add rD, rN, #imm12`
                if word & 0x0fe0_0000 == 0x0280_0000 {
                    let imm = i64::from(decode_arm_imm12(word));
                    // Check if next instruction adds +4 or loads `[rD, #4]` (then `imm`
                    // is the vtable start; otherwise `imm` already points to `.method`).
                    let next = code_word(image, start + 4 * (i + 1)).unwrap_or(0);
                    let next2 = code_word(image, start + 4 * (i + 2)).unwrap_or(0);
                    let adds4_or_loads4 = (next & 0x0fe0_0fff == 0x0280_0004)
                        || (next & 0x0f70_0fff == 0x0590_0004)
                        || (next2 & 0x0f70_0fff == 0x0590_0004);
                    if adds4_or_loads4 {
                        return Some(imm);
                    }
                    if shifted.is_none() && imm >= 4 {
                        shifted = Some(imm - 4);
                    }
                } else if let Some((_, _, imm)) = decode_arm_ldr_imm(word)
                    && shifted.is_none()
                    && imm >= 4
                {
                    // Folded `ldr rD, [rN, #(vtable + 4)]` reading `.method` directly.
                    shifted = Some(imm - 4);
                }
            }
            previous = word;
        }
        shifted
    }

    fn static_fields_offset(&self, image: &Image, address: u64) -> Option<i64> {
        // `ldr r0, [r0, #static_fields]`
        code_word(image, address)
            .and_then(decode_arm_ldr_imm)
            .filter(|&(rd, rn, off)| rd == 0 && rn == 0 && off >= 0)
            .map(|(_, _, off)| off)
    }

    fn leaves(&self, image: &Image, target: u64, end: u64) -> bool {
        let pools = collect_arm_literal_pools(image, target, end);
        let mut at = target;
        while at < end {
            if !pools.contains(&at)
                && let Some(w) = code_word(image, at)
                && (is_arm_any_ret(w)
                    || (w & 0x0fff_fff0 == 0x012f_ff10 && (w >> 28) != 0xf)
                    || (is_arm_b(w) && !(target..end).contains(&arm_branch_target(w, at))))
            {
                return true;
            }
            at += 4;
        }
        false
    }

    fn last_call(&self, image: &Image, end: u64) -> Option<u64> {
        // ARM32 functions often have a small literal pool right after the last `bl`.
        for back in 1..=6u64 {
            let at = end.checked_sub(back * 4)?;
            let w = code_word(image, at)?;
            if let Some(target) = arm_call_target(w, at)
                && image.is_code(target)
            {
                return Some(target);
            }
            if is_arm_any_ret(w) || is_arm_b(w) {
                return None;
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arm32_register_classification() {
        assert_eq!(Arm32.argument_register("r0"), Some((false, 0)));
        assert_eq!(Arm32.argument_register("r3"), Some((false, 3)));
        assert_eq!(Arm32.argument_register("r4"), None);
        assert_eq!(Arm32.argument_register("s0"), None);
        assert_eq!(Arm32.register_class("r11"), Some((false, 11)));
        assert_eq!(Arm32.register_class("s16"), Some((true, 16)));
        assert_eq!(Arm32.register_class("d8"), Some((true, 8)));
        assert!(Arm32.is_float_register("s0"));
        assert!(Arm32.is_float_register("d15"));
        assert!(Arm32.is_float_register("q4"));
        assert!(!Arm32.is_float_register("r0"));
        assert!(!Arm32.is_float_register("sp"));
        assert_eq!(Arm32.stack_pointer(), "sp");
        assert_eq!(Arm32.result_address_register(), "r0");
        assert!(Arm32.sret_in_arg0());
        assert_eq!(Arm32.pointer_size(), 4);
    }

    #[test]
    fn arm32_branch_and_thumb_decoders() {
        // `b 0x2b6ef4` at `0x28a4a8`: 0xea00b291
        assert!(is_arm_b(0xea00_b291));
        assert_eq!(arm_branch_target(0xea00_b291, 0x28a4a8), 0x2b6ef4);
        // `bl 0x2b6048` at `0x28ae2c`: 0xeb00ac85
        assert_eq!(arm_call_target(0xeb00_ac85, 0x28ae2c), Some(0x2b6048));
        // `ldr r0, [r0, #0x5c]`: 0xe590005c
        assert_eq!(decode_arm_ldr_imm(0xe590_005c), Some((0, 0, 0x5c)));
        // `ldr r0, [pc, #4]` at `0x2b6ef4`: 0xe59f0004 -> pool at 0x2b6f00
        assert_eq!(
            decode_arm_ldr_pc_imm(0xe59f_0004, 0x2b6ef4),
            Some((0, 0x2b6f00))
        );
        // `dmb ish`: 0xf57ff05b
        assert!(is_arm_dmb(0xf57f_f05b));
        // Thumb-2 `bl +0x10` at 0x1000: S=0, imm10=0, J1=1, J2=1, imm11=6 -> 0x1004 + 12 = 0x1010
        assert_eq!(
            decode_thumb32_branch(0xf000, 0xf806, 0x1000),
            Some((true, 0x1010))
        );
        // Thumb-2 `b.w +0x10` at 0x1000
        assert_eq!(
            decode_thumb32_branch(0xf000, 0xb806, 0x1000),
            Some((false, 0x1010))
        );
    }
}
