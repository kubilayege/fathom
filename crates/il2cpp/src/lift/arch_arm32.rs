//! ARM32 / Thumb-2 (`armeabi-v7a`, AAPCS32 softfp) processor backend for
//! the IL2CPP lifter.

use super::abi::{self, Pass};
use super::arch::{
    Arch, CtorSource, FloatCondInstr, FloatOp, FloatRoundKind, StaticGetter,
    arm64_float_cond_nan_true,
};
use super::ghidra::Slot;
use crate::image::Image;
use fathom_cil::det::{HashMap, HashSet};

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

/// Unconditional `ldrb rD, [rN, #±imm12]` (`rN != pc`).
fn decode_arm_ldrb_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xff70_0000 != 0xe550_0000 {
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

/// Unconditional `strb rD, [rN, #±imm12]` (`rN != pc`).
fn decode_arm_strb_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xff70_0000 != 0xe540_0000 {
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

/// Unconditional `ldrh` / `ldrsb` / `ldrsh` `[rN, #±imm8]` (`rN != pc`) -> `(rd, rn, off, size)`.
fn decode_arm_ldr_extra_imm(word: u32) -> Option<(usize, usize, i64, i32)> {
    let size = match word & 0xff70_00f0 {
        0xe150_00b0 | 0xe150_00f0 => 2, // ldrh / ldrsh
        0xe150_00d0 => 1,               // ldrsb
        _ => return None,
    };
    let rn = ((word >> 16) & 0xf) as usize;
    if rn == 15 {
        return None;
    }
    let rd = ((word >> 12) & 0xf) as usize;
    let imm = i64::from(((word >> 4) & 0xf0) | (word & 0xf));
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((rd, rn, off, size))
}

/// Unconditional `strh rD, [rN, #±imm8]` (`rN != pc`).
fn decode_arm_strh_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xff70_00f0 != 0xe140_00b0 {
        return None;
    }
    let rn = ((word >> 16) & 0xf) as usize;
    if rn == 15 {
        return None;
    }
    let rd = ((word >> 12) & 0xf) as usize;
    let imm = i64::from(((word >> 4) & 0xf0) | (word & 0xf));
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((rd, rn, off))
}

/// Unconditional `ldrd` / `strd` `rD, rD+1, [rN, #±imm8]` (`rN != pc`, `rD` even).
/// Returns `(is_load, rd, rn, off)`.
fn decode_arm_ldrd_strd_imm(word: u32) -> Option<(bool, usize, usize, i64)> {
    let is_load = match word & 0xff70_00f0 {
        0xe140_00d0 => true,
        0xe140_00f0 => false,
        _ => return None,
    };
    let rn = ((word >> 16) & 0xf) as usize;
    let rd = ((word >> 12) & 0xf) as usize;
    if rn == 15 || rd & 1 != 0 || rd >= 14 {
        return None;
    }
    let imm = i64::from(((word >> 4) & 0xf0) | (word & 0xf));
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((is_load, rd, rn, off))
}

/// Unconditional `add rD, rN, #imm12` (`rN != pc`, `rD != pc`).
fn decode_arm_add_imm(word: u32) -> Option<(usize, usize, i64)> {
    if word & 0xffe0_0000 != 0xe280_0000 {
        return None;
    }
    let rn = ((word >> 16) & 0xf) as usize;
    let rd = ((word >> 12) & 0xf) as usize;
    if rn == 15 || rd == 15 {
        return None;
    }
    Some((rd, rn, i64::from(decode_arm_imm12(word))))
}

/// Unconditional `vldr.32`/`.64` or `vstr.32`/`.64` `[rN, #±imm8*4]`.
/// Returns `(is_load, is_double, vreg, rn, off)`.
fn decode_arm_vldr_vstr(word: u32) -> Option<(bool, bool, usize, usize, i64)> {
    let (is_load, is_double) = match word & 0xff30_0f00 {
        0xed10_0a00 => (true, false),
        0xed10_0b00 => (true, true),
        0xed00_0a00 => (false, false),
        0xed00_0b00 => (false, true),
        _ => return None,
    };
    let rn = ((word >> 16) & 0xf) as usize;
    let d = ((word >> 22) & 1) as usize;
    let vd = ((word >> 12) & 0xf) as usize;
    let vreg = if is_double {
        (d << 4) | vd
    } else {
        (vd << 1) | d
    };
    let imm = i64::from(word & 0xff) * 4;
    let off = if (word >> 23) & 1 != 0 { imm } else { -imm };
    Some((is_load, is_double, vreg, rn, off))
}

/// Unconditional `vmov rT, sN` (`to_gpr = true`) or `vmov sN, rT` (`to_gpr = false`).
/// Returns `(to_gpr, rt, sn)`.
fn decode_arm_vmov_s_gpr(word: u32) -> Option<(bool, usize, usize)> {
    let to_gpr = match word & 0xfff0_0f7f {
        0xee10_0a10 => true,
        0xee00_0a10 => false,
        _ => return None,
    };
    let sn = ((((word >> 16) & 0xf) << 1) | ((word >> 7) & 1)) as usize;
    let rt = ((word >> 12) & 0xf) as usize;
    Some((to_gpr, rt, sn))
}

/// Unconditional `vmov rT, rT2, dM` (`to_gprs = true`) or `vmov dM, rT, rT2` (`to_gprs = false`).
/// Returns `(to_gprs, rt, rt2, dm)`.
fn decode_arm_vmov_d_gprs(word: u32) -> Option<(bool, usize, usize, usize)> {
    let to_gprs = match word & 0xfff0_0fd0 {
        0xec50_0b10 => true,
        0xec40_0b10 => false,
        _ => return None,
    };
    let dm = ((((word >> 5) & 1) << 4) | (word & 0xf)) as usize;
    let rt = ((word >> 12) & 0xf) as usize;
    let rt2 = ((word >> 16) & 0xf) as usize;
    Some((to_gprs, rt, rt2, dm))
}

/// Expands VFP 8-bit immediate to IEEE 754 single-precision bits.
fn expand_vfp_imm32(imm8: u8) -> u32 {
    let sign = u32::from((imm8 >> 7) & 1);
    let b6 = (imm8 >> 6) & 1;
    let exp_low = u32::from((imm8 >> 4) & 3);
    let frac = u32::from(imm8 & 0xf);
    let exp = (u32::from(b6 ^ 1) << 7) | (if b6 != 0 { 0x1f << 2 } else { 0 }) | exp_low;
    (sign << 31) | (exp << 23) | (frac << 19)
}

/// Expands VFP 8-bit immediate to IEEE 754 double-precision bits.
fn expand_vfp_imm64(imm8: u8) -> u64 {
    let sign = u64::from((imm8 >> 7) & 1);
    let b6 = (imm8 >> 6) & 1;
    let exp_low = u64::from((imm8 >> 4) & 3);
    let frac = u64::from(imm8 & 0xf);
    let exp = (u64::from(b6 ^ 1) << 10) | (if b6 != 0 { 0xff << 2 } else { 0 }) | exp_low;
    (sign << 63) | (exp << 52) | (frac << 48)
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

/// Collects literal pool byte addresses inside `[address, end)` referenced by
/// Thumb-2 `ldr rD, [pc, #imm8*4]`, `ldr.w rD, [pc, #±imm12]`, or `vldr`.
fn collect_thumb_literal_pools(image: &Image, address: u64, end: u64) -> HashSet<u64> {
    let mut pools = HashSet::default();
    let mut at = address;
    while at + 2 <= end {
        let Some(hw1) = u16_code(image, at) else {
            break;
        };
        if matches!(hw1 & 0xf800, 0xe800 | 0xf000 | 0xf800) && at + 4 <= end {
            if let Some(hw2) = u16_code(image, at + 2) {
                // `ldr.w rT, [pc, #±imm12]`: `1111 1000 U 101 1111 | Rt imm12`
                if hw1 & 0xff7f == 0xf85f {
                    let imm = i64::from(hw2 & 0xfff);
                    let signed = if (hw1 >> 7) & 1 != 0 { imm } else { -imm };
                    let pool = ((at + 4) & !3).wrapping_add_signed(signed);
                    if (address..end).contains(&pool) {
                        pools.insert(pool);
                        pools.insert(pool + 2);
                    }
                } else if hw1 & 0xff3f == 0xed1f && hw2 & 0x0e00 == 0x0a00 {
                    // `vldr.32`/`.64` `[pc, #±imm8*4]`
                    let imm = i64::from(hw2 & 0xff) * 4;
                    let signed = if (hw1 >> 7) & 1 != 0 { imm } else { -imm };
                    let pool = ((at + 4) & !3).wrapping_add_signed(signed);
                    if (address..end).contains(&pool) {
                        pools.insert(pool);
                        pools.insert(pool + 2);
                        if (hw2 >> 8) & 1 != 0 && pool + 6 < end {
                            pools.insert(pool + 4);
                            pools.insert(pool + 6);
                        }
                    }
                }
            }
            at += 4;
        } else {
            // 16-bit `ldr rT, [pc, #imm8*4]`: `0100 1 Rt imm8`
            if hw1 & 0xf800 == 0x4800 {
                let imm = u64::from(hw1 & 0xff) * 4;
                let pool = ((at + 4) & !3).wrapping_add(imm);
                if (address..end).contains(&pool) {
                    pools.insert(pool);
                    pools.insert(pool + 2);
                }
            }
            at += 2;
        }
    }
    pools
}

/// Decodes ARM32 VFP/ARMv8 float rounding or float-to-int instruction.
fn decode_arm32_float_op(word: u32) -> Option<FloatOp> {
    let cond = word >> 28;
    // `vcvt.{s32,u32}.{f32,f64}` with `op = 1` (round toward zero, `opc2` = signed):
    // `cond 1110 1 D 11 110 opc2 Vd 101 sz 1 1 M 0 Vm`
    if cond != 0xf && word & 0x0fbe_0ed0 == 0x0ebc_0ac0 {
        let unsigned = (word >> 16) & 1 == 0;
        return Some(FloatOp::FloatToInt {
            kind: FloatRoundKind::Trunc,
            unsigned,
            wide: false,
        });
    }
    // ARMv8-A32 `vrintz.{f32,f64}`: `cond 1110 1 D 11 0110 Vd 101 sz 1 1 M 0 Vm`
    if cond != 0xf && word & 0x0fbf_0ed0 == 0x0eb6_0ac0 {
        let single = (word >> 8) & 1 == 0;
        return Some(FloatOp::FloatToFloat {
            kind: FloatRoundKind::Trunc,
            single,
        });
    }
    // ARMv8-A32 `vrint{a,n,p,m}.{f32,f64}`: `1111 1110 1 D 11 10 rm Vd 101 sz 0 1 M 0 Vm`
    if word & 0xffbc_0ed0 == 0xfeb8_0a40 {
        let kind = match (word >> 16) & 3 {
            0 => FloatRoundKind::NearestAway,
            1 => FloatRoundKind::NearestEven,
            2 => FloatRoundKind::Ceil,
            3 => FloatRoundKind::Floor,
            _ => return None,
        };
        let single = (word >> 8) & 1 == 0;
        return Some(FloatOp::FloatToFloat { kind, single });
    }
    // ARMv8-A32 `vcvt{a,n,p,m}.{s32,u32}.{f32,f64}`: `1111 1110 1 D 11 11 rm Vd 101 sz op 1 M 0 Vm`
    if word & 0xffbc_0e50 == 0xfebc_0a40 {
        let kind = match (word >> 16) & 3 {
            0 => FloatRoundKind::NearestAway,
            1 => FloatRoundKind::NearestEven,
            2 => FloatRoundKind::Ceil,
            3 => FloatRoundKind::Floor,
            _ => return None,
        };
        let unsigned = (word >> 7) & 1 == 0;
        return Some(FloatOp::FloatToInt {
            kind,
            unsigned,
            wide: false,
        });
    }
    None
}

/// Checks if a Thumb-2 instruction at `at` is `dmb` (`0xf3bf_8f5x`).
fn is_thumb_dmb(image: &Image, at: u64) -> bool {
    u16_code(image, at) == Some(0xf3bf)
        && u16_code(image, at + 2).is_some_and(|hw2| hw2 & 0xfff0 == 0x8f50)
}

/// Checks if a Thumb-2 instruction at `at` is a return (`bx lr`, `pop {..., pc}`,
/// `pop.w {..., pc}`, or `ldr.w pc, [sp], #imm`).
fn is_thumb_ret(image: &Image, at: u64) -> bool {
    let Some(hw1) = u16_code(image, at) else {
        return false;
    };
    if hw1 == 0x4770 || hw1 & 0xff00 == 0xbd00 {
        return true;
    }
    if hw1 == 0xe8bd && u16_code(image, at + 2).is_some_and(|hw2| hw2 & 0x8000 != 0) {
        return true;
    }
    hw1 == 0xf85d && u16_code(image, at + 2).is_some_and(|hw2| hw2 & 0xfb00 == 0xfb00)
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

/// Decodes ARM32 instructions that test or produce floating-point comparisons.
fn decode_arm32_float_cond_instr(word: u32, addr: u64) -> Option<FloatCondInstr> {
    let cond = (word >> 28) as u8;
    // `b.<cond> target` (cond 0..14)
    if cond < 14 && word & 0x0f00_0000 == 0x0a00_0000 {
        let nan_true = arm64_float_cond_nan_true(cond)?;
        let target = arm_branch_target(word, addr);
        return Some(FloatCondInstr::Branch { target, nan_true });
    }
    // `vcmp`/`vcmpe` (`.f32` or `.f64`, register or `#0.0`):
    // `cond 1110 1 D 11 010 x Vd 101 sz E 1 M 0 Vm`
    if cond != 15 && word & 0x0fbe_0e50 == 0x0eb4_0a40 {
        return Some(FloatCondInstr::Compare);
    }
    // ARMv8-A32 `vsel{eq,vs,ge,gt}.{f32,f64}`: `1111 1110 0 D cc Vn Vd 101 sz N 0 M 0 Vm`
    if word & 0xff80_0e50 == 0xfe00_0a00 {
        let nan_true = match (word >> 20) & 3 {
            0 => false, // eq
            1 => true,  // vs (unordered)
            2 => false, // ge
            3 => false, // gt
            _ => return None,
        };
        return Some(FloatCondInstr::Select { nan_true });
    }
    // ARMv8-A32 `vmaxnm`/`vminnm.{f32,f64}`: `1111 1110 1 D 00 Vn Vd 101 sz N op M 0 Vm`
    if word & 0xffb0_0e50 == 0xfe80_0a00 {
        let is_max = (word >> 6) & 1 == 0;
        return Some(FloatCondInstr::MinMax {
            is_max,
            is_nm: true,
        });
    }
    // Predicated `mov<cond> rD, #imm` (materializing 0/1 from NZCV flags).
    if cond < 14 && word & 0x0fff_0000 == 0x03a0_0000 {
        let imm = decode_arm_imm12(word);
        if imm == 1 || imm == 0 {
            let nan_true = arm64_float_cond_nan_true(cond)?;
            return Some(FloatCondInstr::Cset {
                nan_true: if imm == 1 { nan_true } else { !nan_true },
            });
        }
    }
    None
}

/// Whether an ARM32 instruction modifies NZCV flags or transfers control
/// (excluding `vmrs APSR_nzcv, fpscr` which copies VFP flags into APSR).
fn is_arm_nzcv_or_control(word: u32) -> bool {
    if word == 0xeef1_fa10 {
        // `vmrs APSR_nzcv, fpscr`: expected right after `vcmp`/`vcmpe`.
        return false;
    }
    if is_arm_b(word) || is_arm_b_cond(word) || is_arm_call(word) || is_arm_any_ret(word) {
        return true;
    }
    let cond = word >> 28;
    if cond == 15 {
        return false;
    }
    // Data-processing with S=1 (bit 20) in classes `000`/`001` (excluding `movw`/`movt`).
    if matches!(word & 0x0c00_0000, 0x0000_0000) && (word >> 20) & 1 != 0 {
        let is_mul = (word & 0x0e00_0090) == 0x0000_0090;
        let is_misc = (word & 0x0f90_0000) == 0x0100_0000 || (word & 0x0fb0_0000) == 0x0300_0000;
        if !is_mul && !is_misc {
            return true;
        }
    }
    false
}

/// Attempts one step of Thumb-2 wrapper unwrapping (when `address` is known Thumb).
fn unwrap_thumb_once(image: &Image, address: u64) -> Option<u64> {
    let hw1 = u16_code(image, address)?;
    // 32-bit `b.w target`
    if matches!(hw1 & 0xf800, 0xf000)
        && let Some(hw2) = u16_code(image, address + 2)
        && let Some((false, target)) = decode_thumb32_branch(hw1, hw2, address)
        && image.is_code(target)
    {
        return Some(target);
    }
    // 16-bit unconditional `b.n target` (`11100 imm11`)
    if hw1 & 0xf800 == 0xe000 {
        let imm = i64::from(((hw1 & 0x7ff) as i16) << 5 >> 4);
        let target = address.wrapping_add_signed(4 + imm);
        if image.is_code(target) {
            return Some(target);
        }
    }
    // Thumb frame wrapper: `push {..., lr}; bl target; [dmb]; pop {..., pc}`
    let is_push16 = hw1 & 0xff00 == 0xb500;
    let is_push32 = hw1 == 0xe92d && u16_code(image, address + 2).is_some_and(|h| h & 0x4000 != 0);
    if is_push16 || is_push32 {
        let mut at = address + if is_push32 { 4 } else { 2 };
        for _ in 0..4 {
            let h1 = u16_code(image, at)?;
            if matches!(h1 & 0xf800, 0xe800 | 0xf000 | 0xf800) {
                let h2 = u16_code(image, at + 2)?;
                if let Some((true, target)) = decode_thumb32_branch(h1, h2, at) {
                    let after = at + 4;
                    let returns = is_thumb_ret(image, after)
                        || (is_thumb_dmb(image, after) && is_thumb_ret(image, after + 4));
                    if returns && image.is_code(target) {
                        return Some(target);
                    }
                    return None;
                }
                if h1 == 0xf3bf {
                    at += 4;
                    continue;
                }
                return None;
            }
            // Allow 16-bit `mov` / `add sp` / `sub sp` / `movs`
            if h1 & 0xff00 == 0x4600 || h1 & 0xff00 == 0xb000 || h1 & 0xf800 == 0x2000 {
                at += 2;
                continue;
            }
            return None;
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
            let pools = collect_thumb_literal_pools(image, address, end);
            let mut at = address;
            let mut prev_teardown = false;
            while at + 2 <= end {
                if pools.contains(&at) {
                    at += 2;
                    prev_teardown = false;
                    continue;
                }
                let Some(hw1) = u16_code(image, at) else {
                    break;
                };
                if matches!(hw1 & 0xf800, 0xe800 | 0xf000 | 0xf800) && at + 4 <= end {
                    if let Some(hw2) = u16_code(image, at + 2) {
                        if let Some((is_call, target)) = decode_thumb32_branch(hw1, hw2, at) {
                            if is_call {
                                if image.is_code(target) {
                                    targets.push(target);
                                }
                            } else if !(address..end).contains(&target) && image.is_code(target) {
                                targets.push(target);
                                tails.push(at);
                            }
                        }
                        prev_teardown = (hw1 == 0xe8bd && hw2 & 0x8000 == 0)
                            || (hw1 == 0xf85d && hw2 & 0x0f00 == 0x0b00);
                    } else {
                        prev_teardown = false;
                    }
                    at += 4;
                } else {
                    // 16-bit `bx rN` (`rN != lr`) after frame teardown: indirect tail call.
                    if prev_teardown && hw1 & 0xff87 == 0x4700 && ((hw1 >> 3) & 0xf) != 14 {
                        tails.push(at);
                    }
                    // 16-bit `pop {regs}` (without pc) or `add sp, #imm`
                    prev_teardown = (hw1 & 0xff00 == 0xbc00) || (hw1 & 0xff80 == 0xb000);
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
                        || (prev & 0xffff_f000 == 0xe28d_d000)
                        || (prev & 0xffff_f000 == 0xe24b_d000);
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
            if address & 2 != 0 {
                if let Some(target) = unwrap_thumb_once(image, address) {
                    address = target;
                    continue;
                }
                break;
            }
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
            // Frame wrapper: `push {..., lr}; [fp/sp setup]; [arg setup]; bl X; [dmb]; [sp restore]; pop {..., pc}`
            if is_arm_push_lr(first) {
                let is_sp_restore = |w: u32| {
                    w & 0xffff_f000 == 0xe28d_d000
                        || w & 0xffff_f000 == 0xe24b_d000
                        || w == 0xe1a0_d00b
                };
                for k in 1..=5u64 {
                    let at = address + 4 * k;
                    let Some(word) = code_word(image, at) else {
                        break 'outer;
                    };
                    if let Some(target) = arm_call_target(word, at) {
                        let mut after = at + 4;
                        if code_word(image, after).is_some_and(is_arm_dmb) {
                            after += 4;
                        }
                        if code_word(image, after).is_some_and(is_sp_restore) {
                            after += 4;
                        }
                        if code_word(image, after).is_some_and(is_arm_ret) && image.is_code(target)
                        {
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
        // `push {..., lr}; [fp/sp setup]; bl target; dmb ish; [sp restore]; pop {..., pc}`
        let Some(w0) = code_word(image, address) else {
            return false;
        };
        if !is_arm_push_lr(w0) {
            return false;
        }
        let is_sp_restore = |w: u32| {
            w & 0xffff_f000 == 0xe28d_d000 || w & 0xffff_f000 == 0xe24b_d000 || w == 0xe1a0_d00b
        };
        let mut at = address + 4;
        for _ in 0..2 {
            let Some(w) = code_word(image, at) else {
                return false;
            };
            if w == 0xe1a0_b00d || w & 0xffff_f000 == 0xe28d_b000 || w & 0xffff_f000 == 0xe24d_d000
            {
                at += 4;
            } else {
                break;
            }
        }
        if !code_word(image, at).is_some_and(is_arm_call)
            || !code_word(image, at + 4).is_some_and(is_arm_dmb)
        {
            return false;
        }
        let mut ret_at = at + 8;
        if code_word(image, ret_at).is_some_and(is_sp_restore) {
            ret_at += 4;
        }
        code_word(image, ret_at).is_some_and(is_arm_ret)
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
        let raises_within = |start: u64, limit: u64| -> bool {
            let mut at = start;
            let end = start + limit * 4;
            while at < end {
                let Some(rw) = code_word(image, at) else {
                    break;
                };
                if let Some(target) = arm_call_target(rw, at)
                    && self.unwrap(image, target) == raise
                {
                    return true;
                }
                if is_arm_b(rw) && self.unwrap(image, arm_branch_target(rw, at)) == raise {
                    return true;
                }
                if is_arm_ret(rw) {
                    break;
                }
                at += 4;
            }
            false
        };
        for i in 0..16u64 {
            let at = address + 4 * i;
            let Some(word) = code_word(image, at) else {
                break;
            };
            if is_arm_ret(word) {
                let Some(rb) = raise_block else {
                    return false;
                };
                return restored && raises_within(rb, 6);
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
                // Out-of-line: `bne raise_block; ...; mov r0, rSaved; pop {..., pc}`
                raise_block = Some(arm_branch_target(word, at));
            } else if cmp_exc && raise_block.is_none() && (word & 0xff00_0000 == 0x0a00_0000) {
                // Inline raise (v29): `beq ret_block; ...; bl raise; ret_block: mov r0, rSaved; pop {..., pc}`
                let ret_block = arm_branch_target(word, at);
                if ret_block > at + 4 && ret_block <= at + 36 {
                    let inline_insns = (ret_block - (at + 4)) / 4;
                    if raises_within(at + 4, inline_insns) {
                        let mut ok_restore = restored;
                        for j in 0..4u64 {
                            let Some(rw) = code_word(image, ret_block + 4 * j) else {
                                break;
                            };
                            if let Some((rd, rm)) = decode_arm_mov_reg(rw)
                                && rd == 0
                                && saved_reg == Some(rm)
                            {
                                ok_restore = true;
                            } else if is_arm_ret(rw) {
                                return ok_restore;
                            }
                        }
                    }
                }
                return false;
            }
        }
        false
    }

    fn is_null_check(&self, image: &Image, address: u64, is_raiser: &dyn Fn(u64) -> bool) -> bool {
        let mut check_at = address;
        let Some(mut w0) = code_word(image, check_at) else {
            return false;
        };
        // Allow optional frame prologue before `cmp r0, #0`.
        if is_arm_push_lr(w0) {
            check_at += 4;
            if code_word(image, check_at)
                .is_some_and(|w| w == 0xe1a0_b00d || w & 0xffff_f000 == 0xe28d_b000)
            {
                check_at += 4;
            }
            let Some(next) = code_word(image, check_at) else {
                return false;
            };
            w0 = next;
        }
        // `cmp r0, #0` or `tst r0, r0`
        if w0 != 0xe350_0000 && w0 != 0xe110_0000 {
            return false;
        }
        let raises_at = |at: u64| -> bool {
            for j in 0..4u64 {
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
                if !is_arm_push_lr(w)
                    && w != 0xe1a0_b00d
                    && w & 0xffff_f000 != 0xe28d_b000
                    && w & 0xffff_f000 != 0xe24d_d000
                {
                    return false;
                }
            }
            false
        };
        let Some(w1) = code_word(image, check_at + 4) else {
            return false;
        };
        // Form A: `cmp r0, #0; bxne lr; [push]; b/bl raiser`
        if w1 == 0x112f_ff1e {
            return raises_at(check_at + 8);
        }
        // Form B: `cmp r0, #0; bne ret; [push]; b/bl raiser; ret: bx lr / pop {..., pc}`
        if w1 & 0xff00_0000 == 0x1a00_0000 {
            let target = arm_branch_target(w1, check_at + 4);
            if target > check_at + 8
                && target <= check_at + 32
                && code_word(image, target).is_some_and(is_arm_ret)
            {
                return raises_at(check_at + 8);
            }
        }
        // Form C: `cmp r0, #0; beq fail; bx lr / pop; fail: [push]; b/bl raiser`
        if w1 & 0xff00_0000 == 0x0a00_0000 && code_word(image, check_at + 8).is_some_and(is_arm_ret)
        {
            let fail = arm_branch_target(w1, check_at + 4);
            if fail >= check_at + 12 && fail <= check_at + 32 {
                return raises_at(fail);
            }
            // Direct conditional tail branch to raiser (`beq raiser; bx lr`).
            if is_raiser(fail) {
                return true;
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
        let mut at = address;
        let Some(mut w0) = code_word(image, at) else {
            return false;
        };
        let mut framed = false;
        if is_arm_push_lr(w0) {
            framed = true;
            at += 4;
            if code_word(image, at)
                .is_some_and(|w| w == 0xe1a0_b00d || w & 0xffff_f000 == 0xe28d_b000)
            {
                at += 4;
            }
            let Some(next) = code_word(image, at) else {
                return false;
            };
            w0 = next;
        }
        // `ldr` or `ldrb` from `[r0, #imm]`
        let loaded = if w0 & 0xff7f_0000 == 0xe510_0000 || w0 & 0xff7f_0000 == 0xe550_0000 {
            Some(((w0 >> 12) & 0xf) as usize)
        } else {
            None
        };
        let Some(rt) = loaded else {
            return false;
        };
        let Some(w1) = code_word(image, at + 4) else {
            return false;
        };
        if w1 != (0xe350_0000 | ((rt as u32) << 16)) {
            return false;
        }
        let Some(w2) = code_word(image, at + 8) else {
            return false;
        };
        let invokes_init = |pc: u64| -> bool {
            let Some(w) = code_word(image, pc) else {
                return false;
            };
            if is_arm_b(w) && is_class_init(arm_branch_target(w, pc)) {
                return true;
            }
            if let Some(target) = arm_call_target(w, pc)
                && is_class_init(target)
                && code_word(image, pc + 4).is_some_and(is_arm_ret)
            {
                return true;
            }
            false
        };
        // `bxne lr; b/bl class_init`
        if !framed && w2 == 0x112f_ff1e {
            return invokes_init(at + 12);
        }
        // `bne ret; b/bl class_init; ret: bx lr / pop {..., pc}`
        if w2 & 0xff00_0000 == 0x1a00_0000 {
            let ret_pc = arm_branch_target(w2, at + 8);
            if ret_pc == at + 16
                && code_word(image, ret_pc).is_some_and(is_arm_ret)
                && invokes_init(at + 12)
            {
                return true;
            }
        }
        // `beq init; bx lr / pop; init: b/bl class_init` (or direct `beq class_init; bx lr`)
        if w2 & 0xff00_0000 == 0x0a00_0000 && code_word(image, at + 12).is_some_and(is_arm_ret) {
            let init_pc = arm_branch_target(w2, at + 8);
            if init_pc == at + 16 && invokes_init(init_pc) {
                return true;
            }
            if !framed && is_class_init(init_pc) {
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
            ParamPtr(u32, i64),
            Src(CtorSource),
        }
        #[derive(Clone, Copy)]
        enum DVal {
            Const64(u64),
            Pair(CtorSource, CtorSource),
        }
        let param_base = |v: Option<Val>| -> Option<(u32, i64)> {
            match v? {
                Val::Src(CtorSource::Param(false, r)) => Some((r, 0)),
                Val::ParamPtr(r, off) => Some((r, off)),
                _ => None,
            }
        };
        let mut regs: [Option<Val>; 16] = [None; 16];
        let mut sregs: [Option<CtorSource>; 32] = [None; 32];
        let mut dregs: [Option<DVal>; 32] = [None; 32];
        regs[0] = Some(Val::This(0));
        for r in 1..4 {
            regs[r] = Some(Val::Src(CtorSource::Param(false, r as u32)));
        }
        let mut stores: Vec<(i64, i32, CtorSource)> = Vec::new();
        let finish = |mut stores: Vec<(i64, i32, CtorSource)>| {
            if stores.is_empty() {
                return None;
            }
            stores.sort_by_key(|&(off, _, _)| off);
            Some(stores)
        };
        for i in 0..32u64 {
            let at = address + 4 * i;
            let w = code_word(image, at)?;
            if is_arm_ret(w) {
                return finish(stores);
            }
            // Write barrier tail-branch or call.
            if let Some(target) =
                arm_call_target(w, at).or_else(|| is_arm_b(w).then(|| arm_branch_target(w, at)))
            {
                if !is_write_barrier(target) {
                    return None;
                }
                let wb_store = match (regs[0], regs[1], regs[2]) {
                    (Some(Val::This(off)), Some(Val::Src(src)), _) => Some((off, 4, src)),
                    (Some(Val::This(0)), Some(Val::This(off)), Some(Val::Src(src))) => {
                        Some((off, 4, src))
                    }
                    _ => None,
                };
                if let Some(s) = wb_store {
                    if !stores.contains(&s) {
                        stores.push(s);
                    }
                } else if !matches!(regs[0], Some(Val::This(off)) if stores.iter().any(|&(o, sz, _)| o == off && sz == 4))
                {
                    return None;
                }
                if is_arm_b(w) {
                    return finish(stores);
                }
                for r in [0usize, 1, 2, 3, 12] {
                    regs[r] = None;
                }
                for s in 0..16 {
                    sregs[s] = None;
                }
                for d in 0..8 {
                    dregs[d] = None;
                }
                continue;
            }
            // Stack frame bookkeeping (`push`/`pop` without PC, `sp`/`r11` adjustments, stack spills).
            if is_arm_push_lr(w)
                || w & 0xffff_0000 == 0xe92d_0000
                || (w & 0xffff_0000 == 0xe8bd_0000 && w & 0x8000 == 0)
                || w & 0xffff_f000 == 0xe24d_d000
                || w & 0xffff_f000 == 0xe28d_d000
                || w == 0xe1a0_b00d
                || w & 0xffff_f000 == 0xe28d_b000
                || w & 0xffff_f000 == 0xe24b_d000
                || w == 0xe1a0_d00b
            {
                continue;
            }
            if let Some((_, 13, _)) = decode_arm_str_imm(w) {
                continue;
            }
            if let Some((rd, 13, _)) = decode_arm_ldr_imm(w) {
                regs[rd] = None;
                continue;
            }
            // `mov rD, rM`
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                regs[rd] = regs[rm];
                continue;
            }
            // `and rD, rN, #1` / `uxtb rD, rM` (bool normalization)
            if w & 0xfff0_0fff == 0xe200_0001 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rn = ((w >> 16) & 0xf) as usize;
                regs[rd] = regs[rn];
                continue;
            }
            if w & 0xffff_0ff0 == 0xe6ef_0070 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rm = (w & 0xf) as usize;
                regs[rd] = regs[rm];
                continue;
            }
            // `mov rD, #imm12`
            if w & 0xffff_0000 == 0xe3a0_0000 {
                let rd = ((w >> 12) & 0xf) as usize;
                regs[rd] = Some(Val::Src(CtorSource::Const(u64::from(decode_arm_imm12(w)))));
                continue;
            }
            // `mvn rD, #imm12`
            if w & 0xffff_0000 == 0xe3e0_0000 {
                let rd = ((w >> 12) & 0xf) as usize;
                regs[rd] = Some(Val::Src(CtorSource::Const(u64::from(!decode_arm_imm12(w)))));
                continue;
            }
            // `movw rD, #imm16`
            if w & 0xfff0_0000 == 0xe300_0000 {
                let rd = ((w >> 12) & 0xf) as usize;
                let imm16 = ((w >> 4) & 0xf000) | (w & 0xfff);
                regs[rd] = Some(Val::Src(CtorSource::Const(u64::from(imm16))));
                continue;
            }
            // `movt rD, #imm16`
            if w & 0xfff0_0000 == 0xe340_0000 {
                let rd = ((w >> 12) & 0xf) as usize;
                let imm16 = ((w >> 4) & 0xf000) | (w & 0xfff);
                if let Some(Val::Src(CtorSource::Const(lo))) = regs[rd] {
                    regs[rd] = Some(Val::Src(CtorSource::Const(
                        (u64::from(imm16) << 16) | (lo & 0xffff),
                    )));
                } else {
                    regs[rd] = None;
                }
                continue;
            }
            // `ldr rD, [pc, #imm]` literal pool constant
            if let Some((rd, pool)) = decode_arm_ldr_pc_imm(w, at) {
                regs[rd] = image
                    .u32_at(pool)
                    .map(|v| Val::Src(CtorSource::Const(u64::from(v))));
                continue;
            }
            // `add rD, rN, #imm12`
            if let Some((rd, rn, imm)) = decode_arm_add_imm(w) {
                let imm = i64::from(imm);
                regs[rd] = match regs[rn] {
                    Some(Val::This(base)) => Some(Val::This(base + imm)),
                    Some(Val::Src(CtorSource::Param(false, r))) => Some(Val::ParamPtr(r, imm)),
                    Some(Val::ParamPtr(r, base)) => Some(Val::ParamPtr(r, base + imm)),
                    _ => None,
                };
                continue;
            }
            // `vmov.f32 sD, #imm`
            if w & 0xffb0_0ff0 == 0xeeb0_0a00 {
                let d = ((w >> 22) & 1) as usize;
                let vd = ((w >> 12) & 0xf) as usize;
                let sd = (vd << 1) | d;
                let imm8 = ((((w >> 16) & 0xf) << 4) | (w & 0xf)) as u8;
                sregs[sd] = Some(CtorSource::Const(u64::from(expand_vfp_imm32(imm8))));
                continue;
            }
            // `vmov.f64 dD, #imm`
            if w & 0xffb0_0ff0 == 0xeeb0_0b00 {
                let d = ((w >> 22) & 1) as usize;
                let vd = ((w >> 12) & 0xf) as usize;
                let dd = (d << 4) | vd;
                let imm8 = ((((w >> 16) & 0xf) << 4) | (w & 0xf)) as u8;
                dregs[dd] = Some(DVal::Const64(expand_vfp_imm64(imm8)));
                continue;
            }
            // `vmov.f32 sD, sM`
            if w & 0xffbf_0fd0 == 0xeeb0_0a40 {
                let sd = ((((w >> 12) & 0xf) << 1) | ((w >> 22) & 1)) as usize;
                let sm = (((w & 0xf) << 1) | ((w >> 5) & 1)) as usize;
                sregs[sd] = sregs[sm];
                continue;
            }
            // `vmov.f64 dD, dM`
            if w & 0xffbf_0fd0 == 0xeeb0_0b40 {
                let dd = ((((w >> 22) & 1) << 4) | ((w >> 12) & 0xf)) as usize;
                let dm = ((((w >> 5) & 1) << 4) | (w & 0xf)) as usize;
                dregs[dd] = dregs[dm];
                continue;
            }
            // `vmov sN, rT` / `vmov rT, sN`
            if let Some((to_gpr, rt, sn)) = decode_arm_vmov_s_gpr(w) {
                if to_gpr {
                    regs[rt] = sregs[sn].map(Val::Src);
                } else {
                    sregs[sn] = match regs[rt] {
                        Some(Val::Src(s)) => Some(s),
                        _ => None,
                    };
                }
                continue;
            }
            // `vmov dM, rT, rT2` / `vmov rT, rT2, dM`
            if let Some((to_gprs, rt, rt2, dm)) = decode_arm_vmov_d_gprs(w) {
                if to_gprs {
                    match dregs[dm] {
                        Some(DVal::Const64(bits)) => {
                            regs[rt] = Some(Val::Src(CtorSource::Const(bits & 0xffff_ffff)));
                            regs[rt2] = Some(Val::Src(CtorSource::Const(bits >> 32)));
                        }
                        Some(DVal::Pair(lo, hi)) => {
                            regs[rt] = Some(Val::Src(lo));
                            regs[rt2] = Some(Val::Src(hi));
                        }
                        None => {
                            regs[rt] = None;
                            regs[rt2] = None;
                        }
                    }
                } else {
                    dregs[dm] = match (regs[rt], regs[rt2]) {
                        (
                            Some(Val::Src(CtorSource::Const(lo))),
                            Some(Val::Src(CtorSource::Const(hi))),
                        ) => Some(DVal::Const64(
                            (lo & 0xffff_ffff) | ((hi & 0xffff_ffff) << 32),
                        )),
                        (Some(Val::Src(lo)), Some(Val::Src(hi))) => Some(DVal::Pair(lo, hi)),
                        _ => None,
                    };
                }
                continue;
            }
            // `vldr` / `vstr`
            if let Some((is_load, is_double, reg, rn, off)) = decode_arm_vldr_vstr(w) {
                if is_load {
                    if rn == 15 {
                        let pool = at.wrapping_add_signed(8 + off);
                        if is_double {
                            dregs[reg] = image.u64_at(pool).map(DVal::Const64);
                        } else {
                            sregs[reg] =
                                image.u32_at(pool).map(|v| CtorSource::Const(u64::from(v)));
                        }
                        continue;
                    }
                    if let Some((pr, pbase)) = param_base(regs[rn]) {
                        if is_double {
                            dregs[reg] = Some(DVal::Pair(
                                CtorSource::ParamDeref(pr, pbase + off),
                                CtorSource::ParamDeref(pr, pbase + off + 4),
                            ));
                        } else {
                            sregs[reg] = Some(CtorSource::ParamDeref(pr, pbase + off));
                        }
                        continue;
                    }
                    return None;
                } else {
                    let Some(Val::This(base)) = regs[rn] else {
                        return None;
                    };
                    if is_double {
                        match dregs[reg]? {
                            DVal::Const64(bits) => {
                                stores.push((base + off, 8, CtorSource::Const(bits)));
                            }
                            DVal::Pair(lo, hi) => {
                                stores.push((base + off, 4, lo));
                                stores.push((base + off + 4, 4, hi));
                            }
                        }
                    } else {
                        stores.push((base + off, 4, sregs[reg]?));
                    }
                    continue;
                }
            }
            // Loads from `by_ref`/`in` parameter pointer (`ldr`, `ldrb`, `ldrh`, `ldrd`).
            if let Some((rd, rn, off)) = decode_arm_ldr_imm(w)
                && let Some((pr, pbase)) = param_base(regs[rn])
            {
                regs[rd] = Some(Val::Src(CtorSource::ParamDeref(pr, pbase + off)));
                continue;
            }
            if let Some((rd, rn, off)) = decode_arm_ldrb_imm(w)
                && let Some((pr, pbase)) = param_base(regs[rn])
            {
                regs[rd] = Some(Val::Src(CtorSource::ParamDeref(pr, pbase + off)));
                continue;
            }
            if let Some((rd, rn, off, _)) = decode_arm_ldr_extra_imm(w)
                && let Some((pr, pbase)) = param_base(regs[rn])
            {
                regs[rd] = Some(Val::Src(CtorSource::ParamDeref(pr, pbase + off)));
                continue;
            }
            if let Some((true, rt, rn, off)) = decode_arm_ldrd_strd_imm(w)
                && let Some((pr, pbase)) = param_base(regs[rn])
            {
                regs[rt] = Some(Val::Src(CtorSource::ParamDeref(pr, pbase + off)));
                if rt + 1 < 16 {
                    regs[rt + 1] = Some(Val::Src(CtorSource::ParamDeref(pr, pbase + off + 4)));
                }
                continue;
            }
            // Stores to `[this, #off]` (`str`, `strb`, `strh`, `strd`, `stmia`).
            if let Some((rt, rn, off)) = decode_arm_str_imm(w) {
                let Some(Val::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(Val::Src(src)) = regs[rt] else {
                    return None;
                };
                stores.push((base + off, 4, src));
                continue;
            }
            if let Some((rt, rn, off)) = decode_arm_strb_imm(w) {
                let Some(Val::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(Val::Src(src)) = regs[rt] else {
                    return None;
                };
                stores.push((base + off, 1, src));
                continue;
            }
            if let Some((rt, rn, off)) = decode_arm_strh_imm(w) {
                let Some(Val::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(Val::Src(src)) = regs[rt] else {
                    return None;
                };
                stores.push((base + off, 2, src));
                continue;
            }
            if let Some((false, rt, rn, off)) = decode_arm_ldrd_strd_imm(w) {
                let Some(Val::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(Val::Src(s0)) = regs[rt] else {
                    return None;
                };
                let Some(Val::Src(s1)) = regs.get(rt + 1).copied().flatten() else {
                    return None;
                };
                stores.push((base + off, 4, s0));
                stores.push((base + off + 4, 4, s1));
                continue;
            }
            if w & 0xffd0_0000 == 0xe880_0000 {
                // `stmia rN[!], {reglist}`
                let rn = ((w >> 16) & 0xf) as usize;
                let writeback = (w >> 21) & 1 != 0;
                let Some(Val::This(mut cur)) = regs[rn] else {
                    return None;
                };
                let list = w & 0xffff;
                for r in 0..16usize {
                    if (list >> r) & 1 != 0 {
                        let Some(Val::Src(src)) = regs[r] else {
                            return None;
                        };
                        stores.push((cur, 4, src));
                        cur += 4;
                    }
                }
                if writeback {
                    regs[rn] = Some(Val::This(cur));
                }
                continue;
            }
            return None;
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

    fn is_compare_exchange64(&self, image: &Image, address: u64, _cas8: Option<u64>) -> bool {
        // ARM32 pointer-width `Interlocked.CompareExchange(location=r0, value=r1, comparand=r2)`:
        // LL/SC loop using 32-bit `ldrex`/`cmp`/`strex` + `dmb`/`clrex`, optionally followed by
        // a single GC write-barrier call (`v29` form). Rejects 64-bit `ldrexd`/`strexd`.
        let mut src: [Option<usize>; 16] = [None; 16];
        for (i, slot) in src.iter_mut().enumerate() {
            *slot = Some(i);
        }
        let mut ldrex_mask: u16 = 0;
        let mut has_cmp = false;
        let mut has_strex = false;
        let mut has_barrier = false;
        let mut calls = 0u32;
        for i in 0..36u64 {
            let at = address + 4 * i;
            let Some(w) = code_word(image, at) else {
                break;
            };
            // Reject 64-bit `ldrexd` / `strexd` (different ABI width).
            if (w & 0x0ff0_0fff == 0x01b0_0f9f || w & 0x0ff0_0ff0 == 0x01a0_0f90)
                && (w >> 28) != 0xf
            {
                return false;
            }
            if is_arm_ret(w) {
                return ldrex_mask != 0 && has_cmp && has_strex && has_barrier;
            }
            if is_arm_dmb(w) || w == 0xf57f_f01f {
                has_barrier = true;
                continue;
            }
            // 32-bit `ldrex rT, [rN]`
            if w & 0x0ff0_0fff == 0x0190_0f9f && (w >> 28) != 0xf {
                let rn = ((w >> 16) & 0xf) as usize;
                let rt = ((w >> 12) & 0xf) as usize;
                if src[rn] == Some(0) {
                    ldrex_mask |= 1u16 << rt;
                    src[rt] = None;
                }
                continue;
            }
            // 32-bit `strex rD, rT, [rN]`
            if w & 0x0ff0_0ff0 == 0x0180_0f90 && (w >> 28) != 0xf {
                let rn = ((w >> 16) & 0xf) as usize;
                let rd = ((w >> 12) & 0xf) as usize;
                let rt = (w & 0xf) as usize;
                if src[rn] == Some(0) && src[rt] == Some(1) {
                    has_strex = true;
                }
                src[rd] = None;
                ldrex_mask &= !(1u16 << rd);
                continue;
            }
            // `cmp rN, rM`
            if w & 0x0ff0_fff0 == 0x0150_0000 && (w >> 28) != 0xf {
                let rn = ((w >> 16) & 0xf) as usize;
                let rm = (w & 0xf) as usize;
                if ((ldrex_mask >> rn) & 1 != 0 && src[rm] == Some(2))
                    || ((ldrex_mask >> rm) & 1 != 0 && src[rn] == Some(2))
                {
                    has_cmp = true;
                }
                continue;
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                src[rd] = src[rm];
                if (ldrex_mask >> rm) & 1 != 0 {
                    ldrex_mask |= 1u16 << rd;
                } else {
                    ldrex_mask &= !(1u16 << rd);
                }
                continue;
            }
            if arm_call_target(w, at).is_some() {
                calls += 1;
                if calls > 1 {
                    return false;
                }
                for r in [0usize, 1, 2, 3, 12] {
                    src[r] = None;
                    ldrex_mask &= !(1u16 << r);
                }
                continue;
            }
        }
        false
    }

    fn getter_loads(&self, image: &Image, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        #[derive(Clone, Copy)]
        enum GVal {
            Base(i64),
            Load(i64, i32),
        }
        let mut regs: [Option<GVal>; 16] = [None; 16];
        let mut sregs: [Option<(i64, i32)>; 32] = [None; 32];
        let mut dregs: [Option<(i64, i32)>; 32] = [None; 32];
        regs[0] = Some(GVal::Base(0));
        for i in 0..12u64 {
            let w = code_word(image, address + 4 * i)?;
            if is_arm_ret(w) {
                let mut out: Vec<(bool, u32, i64, i32)> = Vec::new();
                for r in 0..4usize {
                    if let Some(GVal::Load(off, sz)) = regs[r] {
                        out.push((false, r as u32, off, sz));
                    }
                }
                if out.is_empty() {
                    return None;
                }
                out.sort_unstable();
                return Some(out);
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                regs[rd] = regs[rm];
                continue;
            }
            if let Some((rd, rn, imm)) = decode_arm_add_imm(w) {
                if let Some(GVal::Base(base)) = regs[rn] {
                    regs[rd] = Some(GVal::Base(base + i64::from(imm)));
                } else {
                    return None;
                }
                continue;
            }
            // Bool normalization: `and rD, rN, #1` / `uxtb rD, rM`
            if w & 0xfff0_0fff == 0xe200_0001 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rn = ((w >> 16) & 0xf) as usize;
                if let Some(GVal::Load(off, 1)) = regs[rn] {
                    regs[rd] = Some(GVal::Load(off, 1));
                    continue;
                }
                return None;
            }
            if w & 0xffff_0ff0 == 0xe6ef_0070 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rm = (w & 0xf) as usize;
                if let Some(GVal::Load(off, 1)) = regs[rm] {
                    regs[rd] = Some(GVal::Load(off, 1));
                    continue;
                }
                return None;
            }
            // `ldr`, `ldrb`, `ldrh`/`ldrsb`/`ldrsh`, `ldrd`
            if let Some((rd, rn, off)) = decode_arm_ldr_imm(w) {
                let Some(GVal::Base(base)) = regs[rn] else {
                    return None;
                };
                regs[rd] = Some(GVal::Load(base + off, 4));
                continue;
            }
            if let Some((rd, rn, off)) = decode_arm_ldrb_imm(w) {
                let Some(GVal::Base(base)) = regs[rn] else {
                    return None;
                };
                regs[rd] = Some(GVal::Load(base + off, 1));
                continue;
            }
            if let Some((rd, rn, off, sz)) = decode_arm_ldr_extra_imm(w) {
                let Some(GVal::Base(base)) = regs[rn] else {
                    return None;
                };
                regs[rd] = Some(GVal::Load(base + off, sz));
                continue;
            }
            if let Some((true, rt, rn, off)) = decode_arm_ldrd_strd_imm(w) {
                let Some(GVal::Base(base)) = regs[rn] else {
                    return None;
                };
                regs[rt] = Some(GVal::Load(base + off, 4));
                if rt + 1 < 16 {
                    regs[rt + 1] = Some(GVal::Load(base + off + 4, 4));
                }
                continue;
            }
            // `vldr` + `vmov` back to softfp GPRs (`r0` or `r0, r1`).
            if let Some((true, is_double, reg, rn, off)) = decode_arm_vldr_vstr(w) {
                let Some(GVal::Base(base)) = regs[rn] else {
                    return None;
                };
                if is_double {
                    dregs[reg] = Some((base + off, 8));
                } else {
                    sregs[reg] = Some((base + off, 4));
                }
                continue;
            }
            if let Some((true, rt, sn)) = decode_arm_vmov_s_gpr(w) {
                let (off, sz) = sregs[sn]?;
                regs[rt] = Some(GVal::Load(off, sz));
                continue;
            }
            if let Some((true, rt, rt2, dm)) = decode_arm_vmov_d_gprs(w) {
                let (off, 8) = dregs[dm]? else {
                    return None;
                };
                regs[rt] = Some(GVal::Load(off, 4));
                regs[rt2] = Some(GVal::Load(off + 4, 4));
                continue;
            }
            return None;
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
        enum SVal {
            This(i64),
            Param(u32),
        }
        let mut regs: [Option<SVal>; 16] = [None; 16];
        let mut sregs: [Option<u32>; 32] = [None; 32];
        let mut dregs: [Option<(u32, u32)>; 32] = [None; 32];
        regs[0] = Some(SVal::This(0));
        for r in 1..4usize {
            regs[r] = Some(SVal::Param(r as u32));
        }
        let mut out: Vec<(bool, u32, i64, i32)> = Vec::new();
        let finish = |mut out: Vec<(bool, u32, i64, i32)>| {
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
            let w = code_word(image, at)?;
            if is_arm_ret(w) {
                return finish(out);
            }
            // Write barrier tail-branch or call.
            if let Some(target) =
                arm_call_target(w, at).or_else(|| is_arm_b(w).then(|| arm_branch_target(w, at)))
            {
                if !is_write_barrier(target) {
                    return None;
                }
                let matched = match (regs[0], regs[1], regs[2]) {
                    (Some(SVal::This(off)), Some(SVal::Param(r)), _) => {
                        push_store(&mut out, (false, r, off, 4), true)
                    }
                    (Some(SVal::This(0)), Some(SVal::This(off)), Some(SVal::Param(r))) => {
                        push_store(&mut out, (false, r, off, 4), true)
                    }
                    (Some(SVal::This(off)), _, _) => {
                        out.iter().any(|&(f, _, o, sz)| !f && o == off && sz == 4)
                    }
                    _ => false,
                };
                if !matched {
                    return None;
                }
                if is_arm_b(w) {
                    return finish(out);
                }
                for r in [0usize, 1, 2, 3, 12] {
                    regs[r] = None;
                }
                for s in 0..16 {
                    sregs[s] = None;
                }
                for d in 0..8 {
                    dregs[d] = None;
                }
                continue;
            }
            // Stack frame bookkeeping.
            if is_arm_push_lr(w)
                || w & 0xffff_0000 == 0xe92d_0000
                || (w & 0xffff_0000 == 0xe8bd_0000 && w & 0x8000 == 0)
                || w & 0xffff_f000 == 0xe24d_d000
                || w & 0xffff_f000 == 0xe28d_d000
                || w == 0xe1a0_b00d
                || w & 0xffff_f000 == 0xe28d_b000
                || w & 0xffff_f000 == 0xe24b_d000
                || w == 0xe1a0_d00b
            {
                continue;
            }
            if let Some((_, 13, _)) = decode_arm_str_imm(w) {
                continue;
            }
            if let Some((rd, 13, _)) = decode_arm_ldr_imm(w) {
                regs[rd] = None;
                continue;
            }
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                regs[rd] = regs[rm];
                continue;
            }
            if let Some((rd, rn, imm)) = decode_arm_add_imm(w) {
                regs[rd] = match regs[rn] {
                    Some(SVal::This(base)) => Some(SVal::This(base + i64::from(imm))),
                    _ => None,
                };
                continue;
            }
            // Bool normalization: `and rD, rN, #1` / `uxtb rD, rM`
            if w & 0xfff0_0fff == 0xe200_0001 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rn = ((w >> 16) & 0xf) as usize;
                regs[rd] = regs[rn];
                continue;
            }
            if w & 0xffff_0ff0 == 0xe6ef_0070 {
                let rd = ((w >> 12) & 0xf) as usize;
                let rm = (w & 0xf) as usize;
                regs[rd] = regs[rm];
                continue;
            }
            // `vmov sN, rT` / `vmov dM, rT, rT2`
            if let Some((false, rt, sn)) = decode_arm_vmov_s_gpr(w) {
                sregs[sn] = match regs[rt] {
                    Some(SVal::Param(r)) => Some(r),
                    _ => None,
                };
                continue;
            }
            if let Some((false, rt, rt2, dm)) = decode_arm_vmov_d_gprs(w) {
                dregs[dm] = match (regs[rt], regs[rt2]) {
                    (Some(SVal::Param(r0)), Some(SVal::Param(r1))) => Some((r0, r1)),
                    _ => None,
                };
                continue;
            }
            // `vstr`
            if let Some((false, is_double, reg, rn, off)) = decode_arm_vldr_vstr(w) {
                let Some(SVal::This(base)) = regs[rn] else {
                    return None;
                };
                if is_double {
                    let (r0, r1) = dregs[reg]?;
                    if !push_store(&mut out, (false, r0, base + off, 4), false)
                        || !push_store(&mut out, (false, r1, base + off + 4, 4), false)
                    {
                        return None;
                    }
                } else {
                    let r0 = sregs[reg]?;
                    if !push_store(&mut out, (false, r0, base + off, 4), false) {
                        return None;
                    }
                }
                continue;
            }
            // `str`, `strb`, `strh`, `strd`, `stmia`
            if let Some((rt, rn, off)) = decode_arm_str_imm(w) {
                let Some(SVal::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(SVal::Param(r)) = regs[rt] else {
                    return None;
                };
                if !push_store(&mut out, (false, r, base + off, 4), false) {
                    return None;
                }
                continue;
            }
            if let Some((rt, rn, off)) = decode_arm_strb_imm(w) {
                let Some(SVal::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(SVal::Param(r)) = regs[rt] else {
                    return None;
                };
                if !push_store(&mut out, (false, r, base + off, 1), false) {
                    return None;
                }
                continue;
            }
            if let Some((rt, rn, off)) = decode_arm_strh_imm(w) {
                let Some(SVal::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(SVal::Param(r)) = regs[rt] else {
                    return None;
                };
                if !push_store(&mut out, (false, r, base + off, 2), false) {
                    return None;
                }
                continue;
            }
            if let Some((false, rt, rn, off)) = decode_arm_ldrd_strd_imm(w) {
                let Some(SVal::This(base)) = regs[rn] else {
                    return None;
                };
                let Some(SVal::Param(r0)) = regs[rt] else {
                    return None;
                };
                let Some(SVal::Param(r1)) = regs.get(rt + 1).copied().flatten() else {
                    return None;
                };
                if !push_store(&mut out, (false, r0, base + off, 4), false)
                    || !push_store(&mut out, (false, r1, base + off + 4, 4), false)
                {
                    return None;
                }
                continue;
            }
            if w & 0xffd0_0000 == 0xe880_0000 {
                let rn = ((w >> 16) & 0xf) as usize;
                let writeback = (w >> 21) & 1 != 0;
                let Some(SVal::This(mut cur)) = regs[rn] else {
                    return None;
                };
                let list = w & 0xffff;
                for r in 0..16usize {
                    if (list >> r) & 1 != 0 {
                        let Some(SVal::Param(pr)) = regs[r] else {
                            return None;
                        };
                        if !push_store(&mut out, (false, pr, cur, 4), false) {
                            return None;
                        }
                        cur += 4;
                    }
                }
                if writeback {
                    regs[rn] = Some(SVal::This(cur));
                }
                continue;
            }
            return None;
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
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Sym {
            /// Raw 32-bit immediate / PC-relative displacement loaded from a literal pool or movw/movt.
            Imm(u32),
            /// Resolved address in the image (init flag or GOT slot).
            Const(u64),
            /// Address of a metadata usage variable.
            Variable(u64),
            /// `Il2CppClass*` loaded from a usage variable.
            Class(u64),
            /// `klass->static_fields` (+ optional byte offset).
            Statics(u64, i64),
            /// Field bytes loaded from `static_fields`: `(variable, offset, size)`.
            Field(u64, i64, i32),
        }
        type Regs = HashMap<(u8, u32), Sym>; // kind: 0=GPR, 1=S-reg, 2=D-reg(lo), 3=D-reg(hi)

        let mut incoming: HashMap<u64, Vec<Regs>> = HashMap::default();
        let mut current: Option<Regs> = Some(Regs::default());
        let mut calls: Vec<(u64, u64, bool)> = Vec::new();
        let merge = |ways: Vec<Regs>| -> Regs {
            let mut ways = ways.into_iter();
            let mut first = ways.next().unwrap_or_default();
            for other in ways {
                first.retain(|k, v| other.get(k) == Some(v));
            }
            first
        };

        for i in 0..64u64 {
            let at = address + 4 * i;
            let mut ways = incoming.remove(&at).unwrap_or_default();
            ways.extend(current.take());
            if ways.is_empty() {
                return None;
            }
            let mut regs = merge(ways);
            let w = code_word(image, at)?;

            if is_arm_ret(w) {
                if !incoming.is_empty() {
                    return None;
                }
                let mut class = None;
                let mut loads = Vec::new();
                for (&(kind, r), &v) in &regs {
                    if kind == 0
                        && r < 4
                        && let Sym::Field(var, offset, size) = v
                    {
                        if class.is_some_and(|c| c != var) {
                            return None;
                        }
                        class = Some(var);
                        loads.push((false, r, offset, size));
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

            // Stack frame bookkeeping / barrier / comparisons.
            if is_arm_push_lr(w)
                || w & 0xffff_0000 == 0xe92d_0000
                || (w & 0xffff_0000 == 0xe8bd_0000 && w & 0x8000 == 0)
                || w & 0xffff_f000 == 0xe24d_d000
                || w & 0xffff_f000 == 0xe28d_d000
                || w == 0xe1a0_b00d
                || w & 0xffff_f000 == 0xe28d_b000
                || w & 0xffff_f000 == 0xe24b_d000
                || w == 0xe1a0_d00b
                || is_arm_dmb(w)
                || w & 0xfff0_f000 == 0xe350_0000
                || w & 0xfff0_f000 == 0xe310_0000
                || w & 0xfff0_fff0 == 0xe150_0000
                || w & 0xfff0_fff0 == 0xe110_0000
            {
                current = Some(regs);
                continue;
            }
            if let Some((_, 13, _)) = decode_arm_str_imm(w) {
                current = Some(regs);
                continue;
            }
            if let Some((rd, 13, _)) = decode_arm_ldr_imm(w) {
                regs.remove(&(0, rd as u32));
                current = Some(regs);
                continue;
            }

            // `bl target`: first argument `r0` says whether it is MetadataInit or ClassInit.
            if let Some(target) = arm_call_target(w, at) {
                let about = match regs.get(&(0, 0)) {
                    Some(&Sym::Variable(v)) => (v, false),
                    Some(&Sym::Class(v)) => (v, true),
                    _ => return None,
                };
                calls.push((target, about.0, about.1));
                regs.retain(|&(kind, r), _| kind == 0 && (4..=11).contains(&r));
                current = Some(regs);
                continue;
            }

            // Forward unconditional or conditional branch (`b` / `b.<cond>`).
            if is_arm_b(w) || is_arm_b_cond(w) {
                let target = arm_branch_target(w, at);
                if target <= at || target > address + 4 * 64 {
                    return None;
                }
                incoming.entry(target).or_default().push(regs.clone());
                if !is_arm_b(w) {
                    current = Some(regs);
                }
                continue;
            }

            // Literal pool load: `ldr rD, [pc, #imm]`
            if let Some((rd, pool)) = decode_arm_ldr_pc_imm(w, at) {
                if let Some(val) = image.u32_at(pool) {
                    regs.insert((0, rd as u32), Sym::Imm(val));
                } else {
                    regs.remove(&(0, rd as u32));
                }
                current = Some(regs);
                continue;
            }

            // `ldr rD, [pc, rM]` (GOT-indirect load: `*(pc + 8 + disp)`)
            if let Some((rd, rm)) = decode_arm_ldr_pc_reg(w) {
                if let Some(&Sym::Imm(disp)) = regs.get(&(0, rm as u32)) {
                    let slot = at.wrapping_add_signed(8 + i64::from(disp as i32));
                    if let Some(var) = follow(slot) {
                        regs.insert((0, rd as u32), Sym::Variable(var));
                    } else if let Some(ptr) = image.pointer(slot) {
                        regs.insert((0, rd as u32), Sym::Const(ptr));
                    } else {
                        regs.remove(&(0, rd as u32));
                    }
                } else {
                    regs.remove(&(0, rd as u32));
                }
                current = Some(regs);
                continue;
            }

            // `add rD, pc, rM` (PIC address computation: `pc + 8 + disp`)
            if let Some((rd, rm)) = decode_arm_add_pc_reg(w) {
                if let Some(&Sym::Imm(disp)) = regs.get(&(0, rm as u32)) {
                    let addr = at.wrapping_add_signed(8 + i64::from(disp as i32));
                    regs.insert((0, rd as u32), Sym::Const(addr));
                } else {
                    regs.remove(&(0, rd as u32));
                }
                current = Some(regs);
                continue;
            }

            // `movw` / `movt`
            if w & 0xfff0_0000 == 0xe300_0000 {
                let rd = (w >> 12) & 0xf;
                let imm16 = ((w >> 4) & 0xf000) | (w & 0xfff);
                regs.insert((0, rd), Sym::Imm(imm16));
                current = Some(regs);
                continue;
            }
            if w & 0xfff0_0000 == 0xe340_0000 {
                let rd = (w >> 12) & 0xf;
                let imm16 = ((w >> 4) & 0xf000) | (w & 0xfff);
                if let Some(&Sym::Imm(lo)) = regs.get(&(0, rd)) {
                    regs.insert((0, rd), Sym::Imm((imm16 << 16) | (lo & 0xffff)));
                } else {
                    regs.remove(&(0, rd));
                }
                current = Some(regs);
                continue;
            }

            // `mov rD, #imm12` / `mvn rD, #imm12` (e.g. `mov r0, #1` for init flag)
            if w & 0xffff_0000 == 0xe3a0_0000 || w & 0xffff_0000 == 0xe3e0_0000 {
                let rd = (w >> 12) & 0xf;
                regs.remove(&(0, rd));
                current = Some(regs);
                continue;
            }

            // `mov rD, rM`
            if let Some((rd, rm)) = decode_arm_mov_reg(w) {
                if let Some(&v) = regs.get(&(0, rm as u32)) {
                    regs.insert((0, rd as u32), v);
                } else {
                    regs.remove(&(0, rd as u32));
                }
                current = Some(regs);
                continue;
            }

            // `add rD, rN, #imm12`
            if let Some((rd, rn, imm)) = decode_arm_add_imm(w) {
                let next = match regs.get(&(0, rn as u32)).copied() {
                    Some(Sym::Const(c)) => Some(Sym::Const(c.wrapping_add_signed(imm))),
                    Some(Sym::Statics(v, off)) => Some(Sym::Statics(v, off + imm)),
                    _ => None,
                };
                if let Some(v) = next {
                    regs.insert((0, rd as u32), v);
                } else {
                    regs.remove(&(0, rd as u32));
                }
                current = Some(regs);
                continue;
            }

            // Bool normalization: `and rD, rN, #1` / `uxtb rD, rM`
            if w & 0xfff0_0fff == 0xe200_0001 {
                let rd = (w >> 12) & 0xf;
                let rn = (w >> 16) & 0xf;
                if let Some(&Sym::Field(v, off, 1)) = regs.get(&(0, rn)) {
                    regs.insert((0, rd), Sym::Field(v, off, 1));
                } else {
                    regs.remove(&(0, rd));
                }
                current = Some(regs);
                continue;
            }
            if w & 0xffff_0ff0 == 0xe6ef_0070 {
                let rd = (w >> 12) & 0xf;
                let rm = w & 0xf;
                if let Some(&Sym::Field(v, off, 1)) = regs.get(&(0, rm)) {
                    regs.insert((0, rd), Sym::Field(v, off, 1));
                } else {
                    regs.remove(&(0, rd));
                }
                current = Some(regs);
                continue;
            }

            // Stores: only the method's own initialized flag (`Sym::Const`).
            if let Some((_, rn, _)) = decode_arm_str_imm(w)
                .or_else(|| decode_arm_strb_imm(w))
                .or_else(|| decode_arm_strh_imm(w))
            {
                if !matches!(regs.get(&(0, rn as u32)), Some(Sym::Const(_))) {
                    return None;
                }
                current = Some(regs);
                continue;
            }

            // `vmov rT, sN` / `vmov rT, rT2, dM`
            if let Some((true, rt, sn)) = decode_arm_vmov_s_gpr(w) {
                if let Some(&v) = regs.get(&(1, sn as u32)) {
                    regs.insert((0, rt as u32), v);
                } else {
                    regs.remove(&(0, rt as u32));
                }
                current = Some(regs);
                continue;
            }
            if let Some((true, rt, rt2, dm)) = decode_arm_vmov_d_gprs(w) {
                if let Some(&lo) = regs.get(&(2, dm as u32)) {
                    regs.insert((0, rt as u32), lo);
                } else {
                    regs.remove(&(0, rt as u32));
                }
                if let Some(&hi) = regs.get(&(3, dm as u32)) {
                    regs.insert((0, rt2 as u32), hi);
                } else {
                    regs.remove(&(0, rt2 as u32));
                }
                current = Some(regs);
                continue;
            }

            // `vldr` from `Statics`
            if let Some((true, is_double, reg, rn, off)) = decode_arm_vldr_vstr(w) {
                if let Some(&Sym::Statics(v, base)) = regs.get(&(0, rn as u32)) {
                    if is_double {
                        regs.insert((2, reg as u32), Sym::Field(v, base + off, 4));
                        regs.insert((3, reg as u32), Sym::Field(v, base + off + 4, 4));
                    } else {
                        regs.insert((1, reg as u32), Sym::Field(v, base + off, 4));
                    }
                } else if is_double {
                    regs.remove(&(2, reg as u32));
                    regs.remove(&(3, reg as u32));
                } else {
                    regs.remove(&(1, reg as u32));
                }
                current = Some(regs);
                continue;
            }

            // GPR loads (`ldr`, `ldrb`, `ldrh`/`ldrsb`/`ldrsh`, `ldrd`).
            let gpr_load = decode_arm_ldr_imm(w)
                .map(|(rd, rn, off)| (rd, rn, off, 4, false))
                .or_else(|| decode_arm_ldrb_imm(w).map(|(rd, rn, off)| (rd, rn, off, 1, false)))
                .or_else(|| {
                    decode_arm_ldr_extra_imm(w).map(|(rd, rn, off, sz)| (rd, rn, off, sz, false))
                })
                .or_else(|| {
                    decode_arm_ldrd_strd_imm(w)
                        .filter(|&(is_load, _, _, _)| is_load)
                        .map(|(_, rt, rn, off)| (rt, rn, off, 4, true))
                });
            if let Some((rd, rn, off, size, is_pair)) = gpr_load {
                let base = regs.get(&(0, rn as u32)).copied();
                let step_load = |offset: i64| -> Option<Sym> {
                    match base {
                        Some(Sym::Const(c)) if size == 4 => {
                            follow(c.wrapping_add_signed(offset)).map(Sym::Variable)
                        }
                        Some(Sym::Variable(v)) if offset == 0 && size == 4 => Some(Sym::Class(v)),
                        Some(Sym::Class(v)) if offset == statics && size == 4 => {
                            Some(Sym::Statics(v, 0))
                        }
                        Some(Sym::Statics(v, sbase)) => Some(Sym::Field(v, sbase + offset, size)),
                        _ => None,
                    }
                };
                if let Some(v) = step_load(off) {
                    regs.insert((0, rd as u32), v);
                } else {
                    regs.remove(&(0, rd as u32));
                }
                if is_pair && rd + 1 < 16 {
                    if let Some(v) = step_load(off + 4) {
                        regs.insert((0, (rd + 1) as u32), v);
                    } else {
                        regs.remove(&(0, (rd + 1) as u32));
                    }
                }
                current = Some(regs);
                continue;
            }

            return None;
        }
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
                        || (next & 0x0ff0_0fff == 0x0590_0004)
                        || (next2 & 0x0ff0_0fff == 0x0590_0004);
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

    fn float_op(&self, image: &Image, address: u64) -> Option<FloatOp> {
        decode_arm32_float_op(code_word(image, address)?)
    }

    fn float_cond_instr(&self, image: &Image, address: u64) -> Option<FloatCondInstr> {
        decode_arm32_float_cond_instr(code_word(image, address)?, address)
    }

    fn next_cset_after_fcmp(&self, image: &Image, fcmp_addr: u64) -> Option<(u64, bool)> {
        for step in 1..=16u64 {
            let addr = fcmp_addr.wrapping_add(step * 4);
            let word = code_word(image, addr)?;
            if let Some(instr) = decode_arm32_float_cond_instr(word, addr) {
                return match instr {
                    FloatCondInstr::Cset { nan_true } => Some((addr, nan_true)),
                    _ => None,
                };
            }
            if is_arm_nzcv_or_control(word) {
                return None;
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Builds a minimal 32-bit little-endian ARM ELF containing one `PT_LOAD`
    /// segment (R|X) mapped at `0x1000` (code) and an optional R|W data region
    /// at `0x2000`.
    fn elf32_with_code_and_data(words: &[u32], data_words: &[u32]) -> Vec<u8> {
        let code_off = 0x100usize;
        let code_len = words.len() * 4;
        let data_off = 0x1000usize;
        let data_len = data_words.len() * 4;
        let total = (data_off + data_len).max(code_off + code_len).max(0x1100);
        let mut buf = vec![0u8; total];

        // ELF32 header (52 bytes)
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 1; // ELFCLASS32
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        buf[18..20].copy_from_slice(&40u16.to_le_bytes()); // EM_ARM
        buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        buf[28..32].copy_from_slice(&52u32.to_le_bytes()); // e_phoff
        buf[40..42].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
        buf[42..44].copy_from_slice(&32u16.to_le_bytes()); // e_phentsize
        buf[44..46].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

        // Program header 0: PT_LOAD R|X at vaddr 0x1000, offset 0x100
        let ph0 = 52;
        buf[ph0..ph0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[ph0 + 4..ph0 + 8].copy_from_slice(&(code_off as u32).to_le_bytes());
        buf[ph0 + 8..ph0 + 12].copy_from_slice(&0x1000u32.to_le_bytes());
        buf[ph0 + 12..ph0 + 16].copy_from_slice(&0x1000u32.to_le_bytes());
        buf[ph0 + 16..ph0 + 20].copy_from_slice(&(code_len as u32).to_le_bytes());
        buf[ph0 + 20..ph0 + 24].copy_from_slice(&(code_len as u32).to_le_bytes());
        buf[ph0 + 24..ph0 + 28].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        buf[ph0 + 28..ph0 + 32].copy_from_slice(&0x1000u32.to_le_bytes());

        // Program header 1: PT_LOAD R|W at vaddr 0x2000, offset 0x1000
        let ph1 = 52 + 32;
        buf[ph1..ph1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[ph1 + 4..ph1 + 8].copy_from_slice(&(data_off as u32).to_le_bytes());
        buf[ph1 + 8..ph1 + 12].copy_from_slice(&0x2000u32.to_le_bytes());
        buf[ph1 + 12..ph1 + 16].copy_from_slice(&0x2000u32.to_le_bytes());
        buf[ph1 + 16..ph1 + 20].copy_from_slice(&(data_len as u32).to_le_bytes());
        buf[ph1 + 20..ph1 + 24].copy_from_slice(&(data_len as u32).to_le_bytes());
        buf[ph1 + 24..ph1 + 28].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W
        buf[ph1 + 28..ph1 + 32].copy_from_slice(&0x1000u32.to_le_bytes());

        for (i, w) in words.iter().enumerate() {
            buf[code_off + i * 4..code_off + i * 4 + 4].copy_from_slice(&w.to_le_bytes());
        }
        for (i, w) in data_words.iter().enumerate() {
            buf[data_off + i * 4..data_off + i * 4 + 4].copy_from_slice(&w.to_le_bytes());
        }
        buf
    }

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

    #[test]
    fn arm32_vtable_offset_next2_ldr4() {
        // Real v24/v27 `Object::GetVirtualMethod` pattern:
        // `add r0, r5, r0, lsl #3; add r0, r0, #188; ldrb r1, [r8, #0x2b]; ldr r0, [r0, #4]`
        let words = [
            0xe085_0180, // add r0, r5, r0, lsl #3
            0xe280_00bc, // add r0, r0, #188 (0xbc)
            0xe5d8_102b, // ldrb r1, [r8, #0x2b]
            0xe590_0004, // ldr r0, [r0, #4]
            0xe12f_ff1e, // bx lr
        ];
        let bytes = elf32_with_code_and_data(&words, &[]);
        let image = Image::parse(&bytes).unwrap();
        assert_eq!(Arm32.vtable_offset(&image, 0x1000), Some(0xbc));
    }

    #[test]
    fn arm32_compare_exchange_leaf_and_framed() {
        let mut words = Vec::new();
        // 0x1000: leaf CAS (`v24`/`v27` shape)
        words.extend_from_slice(&[
            0xe1a0_c000, // mov r12, r0
            0xe190_0f9f, // ldrex r0, [r0]
            0xe150_0002, // cmp r0, r2
            0x1a00_0004, // bne +16
            0xf57f_f05b, // dmb ish
            0xe18c_3f91, // strex r3, r1, [r12]
            0xe353_0000, // cmp r3, #0
            0x0a00_0001, // beq +4
            0xf57f_f01f, // clrex
            0xf57f_f05b, // dmb ish
            0xe12f_ff1e, // bx lr
        ]);
        // 0x102c: framed CAS with single write-barrier call (`v29` shape)
        let framed_off = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[
            0xe92d_4070, // push {r4, r5, r6, lr}
            0xe190_5f9f, // ldrex r5, [r0]
            0xe1a0_4002, // mov r4, r2
            0xe155_0002, // cmp r5, r2
            0xf57f_f05b, // dmb ish
            0xe180_2f91, // strex r2, r1, [r0]
            0xf57f_f01f, // clrex
            0xeb00_0003, // bl write_barrier
            0xe1a0_0005, // mov r0, r5
            0xe8bd_8070, // pop {r4, r5, r6, pc}
        ]);
        // 64-bit `ldrexd`/`strexd` MUST be rejected
        let cas64_off = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[
            0xe1b0_2f9f, // ldrexd r2, r3, [r0]
            0xf57f_f05b, // dmb ish
            0xe1a0_cf92, // strexd r12, r2, r3, [r0]
            0xe12f_ff1e, // bx lr
        ]);
        let bytes = elf32_with_code_and_data(&words, &[]);
        let image = Image::parse(&bytes).unwrap();
        assert!(Arm32.is_compare_exchange64(&image, 0x1000, None));
        assert!(Arm32.is_compare_exchange64(&image, framed_off, None));
        assert!(!Arm32.is_compare_exchange64(&image, cas64_off, None));
    }

    #[test]
    fn arm32_class_init_return_inline_raise() {
        // 0x1000: `il2cpp_codegen_class_init` (`v29` inline-raise shape)
        // 0x102c: `raise` target
        let words = [
            0xe92d_4010, // 0x1000: push {r4, lr}
            0xe1a0_4000, // 0x1004: mov r4, r0
            0xeb00_000a, // 0x1008: bl 0x1038 (init)
            0xe594_006c, // 0x100c: ldr r0, [r4, #0x6c]
            0xe350_0000, // 0x1010: cmp r0, #0
            0x0a00_0002, // 0x1014: beq 0x1024 (ret_block)
            0xeb00_0006, // 0x1018: bl 0x1038
            0xe3a0_1000, // 0x101c: mov r1, #0
            0xeb00_0001, // 0x1020: bl 0x102c (raise)
            0xe1a0_0004, // 0x1024: mov r0, r4
            0xe8bd_8010, // 0x1028: pop {r4, pc}
            0xe12f_ff1e, // 0x102c: raise stub
            0xe12f_ff1e, // 0x1030: pad
            0xe12f_ff1e, // 0x1034: pad
            0xe12f_ff1e, // 0x1038: init stub
        ];
        let bytes = elf32_with_code_and_data(&words, &[]);
        let image = Image::parse(&bytes).unwrap();
        assert!(Arm32.is_class_init_return(&image, 0x1000, 0x102c));
        assert!(!Arm32.is_class_init_return(&image, 0x1000, 0x1034));
    }

    #[test]
    fn arm32_getter_setter_ctor_and_static_getter() {
        let mut words = Vec::new();
        // 0x1000: `ldrh r0, [r0, #0x14]; bx lr` (tests fixed bitmask!)
        words.extend_from_slice(&[0xe1d0_01b4, 0xe12f_ff1e]);
        // 0x1008: `ldrd r0, r1, [r0, #0x10]; bx lr`
        let getter64 = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[0xe1c0_01d0, 0xe12f_ff1e]);
        // 0x1010: `vldr s0, [r0, #0xc]; vmov r0, s0; bx lr`
        let getter_f32 = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[0xed90_0a03, 0xee10_0a10, 0xe12f_ff1e]);
        // 0x101c: struct ctor with `movw`/`movt`, `strh`, `str`
        let ctor_addr = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[
            0xe301_3234, // movw r3, #0x1234
            0xe345_3678, // movt r3, #0x5678
            0xe1c0_10b0, // strh r1, [r0, #0]
            0xe580_3004, // str r3, [r0, #4]
            0xe12f_ff1e, // bx lr
        ]);
        // setter with `strh` and `str`
        let setter_addr = 0x1000 + (words.len() as u64) * 4;
        words.extend_from_slice(&[
            0xe1c0_10b8, // strh r1, [r0, #8]
            0xe12f_ff1e, // bx lr
        ]);
        // static getter using GOT (`ldr r4, [pc, #imm]; ldr r4, [pc, r4]`) + ClassInit + load
        let sg_addr = 0x1000 + (words.len() as u64) * 4;
        let bl_target = sg_addr + 40; // dummy ClassInit at sg_addr + 40
        // pool entry at sg_addr + 36 holds displacement from `(sg_addr + 8) + 8` to `0x2000` (GOT slot)
        let disp_to_got = (0x2000i64 - (sg_addr as i64 + 16)) as u32;
        words.extend_from_slice(&[
            0xe92d_4010, // +0:  push {r4, lr}
            0xe59f_4018, // +4:  ldr r4, [pc, #24] -> sg_addr + 4 + 8 + 24 = sg_addr + 36
            0xe79f_4004, // +8:  ldr r4, [pc, r4]  -> *(sg_addr + 8 + 8 + disp) = *(0x2000)
            0xe594_0000, // +12: ldr r0, [r4]      -> Class
            0xe590_1074, // +16: ldr r1, [r0, #0x74]
            0xe351_0000, // +20: cmp r1, #0
            0x1a00_0000, // +24: bne +0 -> +32
            0xeb00_0001, // +28: bl sg_addr + 40
            0xe594_0000, // +32: ldr r0, [r4]      -> Class
            0xe590_005c, // +36: ldr r0, [r0, #0x5c] -> Statics (wait: pool is right after pop!)
            0xe590_0018, // +40: ldr r0, [r0, #0x18] -> Field(0x18, 4)
            0xe8bd_8010, // +44: pop {r4, pc}
            disp_to_got, // +48: literal pool!
            0xe12f_ff1e, // +52: ClassInit stub
        ]);
        // Fix pool offset in +4 (`sg_addr + 4 + 8 + 36 = sg_addr + 48`) and `bl` target (`sg_addr + 52`)
        let sg_idx = ((sg_addr - 0x1000) / 4) as usize;
        words[sg_idx + 1] = 0xe59f_4024; // ldr r4, [pc, #36] -> sg_addr + 48
        words[sg_idx + 7] = 0xeb00_0004; // bl (sg_addr + 28 + 8 + 16 = sg_addr + 52)
        let _ = bl_target;

        // Data at 0x2000: GOT entry pointing to usage variable `0x2010`
        let data_words = [0x2010u32, 0, 0, 0, 0];
        let bytes = elf32_with_code_and_data(&words, &data_words);
        let image = Image::parse(&bytes).unwrap();

        assert_eq!(
            Arm32.getter_loads(&image, 0x1000),
            Some(vec![(false, 0, 0x14, 2)])
        );
        assert_eq!(
            Arm32.getter_loads(&image, getter64),
            Some(vec![(false, 0, 0x10, 4), (false, 1, 0x14, 4)])
        );
        assert_eq!(
            Arm32.getter_loads(&image, getter_f32),
            Some(vec![(false, 0, 0xc, 4)])
        );
        assert_eq!(
            Arm32.struct_ctor_stores(&image, ctor_addr, &|_| false),
            Some(vec![
                (0, 2, CtorSource::Param(false, 1)),
                (4, 4, CtorSource::Const(0x5678_1234)),
            ])
        );
        assert_eq!(
            Arm32.setter_stores(&image, setter_addr, &|_| false),
            Some(vec![(false, 1, 8, 2)])
        );
        let sg = Arm32
            .static_getter(&image, sg_addr, 0x5c, &|slot| {
                (slot == 0x2000).then_some(0x2010)
            })
            .expect("static_getter should match");
        assert_eq!(sg.class, 0x2010);
        assert_eq!(sg.loads, vec![(false, 0, 0x18, 4)]);
        assert_eq!(sg.calls, vec![(sg_addr + 52, 0x2010, true)]);
    }

    #[test]
    fn arm32_float_op_and_cond_decoders() {
        // `vcvt.s32.f32 s0, s0`: 0xeebd0ac0
        assert_eq!(
            decode_arm32_float_op(0xeebd_0ac0),
            Some(FloatOp::FloatToInt {
                kind: FloatRoundKind::Trunc,
                unsigned: false,
                wide: false,
            })
        );
        // `vrintp.f64 d0, d0`: 0xfeba0b40 (Ceil, double)
        assert_eq!(
            decode_arm32_float_op(0xfeba_0b40),
            Some(FloatOp::FloatToFloat {
                kind: FloatRoundKind::Ceil,
                single: false,
            })
        );
        // `vcmpe.f32 s0, s1`: 0xeeb40ac0
        assert_eq!(
            decode_arm32_float_cond_instr(0xeeb4_0ac0, 0x1000),
            Some(FloatCondInstr::Compare)
        );
        // `bgt +8` at 0x1000: cond=12 (GT -> nan_true=false), 0xca000000
        assert_eq!(
            decode_arm32_float_cond_instr(0xca00_0000, 0x1000),
            Some(FloatCondInstr::Branch {
                target: 0x1008,
                nan_true: false,
            })
        );
    }
}
