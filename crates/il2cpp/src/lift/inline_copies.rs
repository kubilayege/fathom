//! Matches outlined `IL2CPP_MANAGED_FORCE_INLINE` (`_inline`) copies of managed
//! methods back to their canonical `MethodDef` / `MethodSpec` entry.
//!
//! When a C# method is marked `[MethodImpl(AggressiveInlining)]` (or inlined
//! into a header by IL2CPP), each C++ translation unit receives a `static
//! inline` copy. If Clang decides not to inline it at a call site, it emits a
//! private machine-code copy inside that translation unit's code range that is
//! absent from `Il2CppCodeGenModule::methodPointers` and `genericMethodPointers`.
//! Comparing a normalized AArch64 instruction stream (canonicalizing PC-relative
//! metadata/GOT loads via `Runtime::usage`, per-TU `s_Il2CppMethodInitialized`
//! flags, and absolute call targets) recovers the canonical method with exact
//! structural matching.

use fathom_cil::det::{HashMap, HashSet};

use super::runtime::{Runtime, Usage};

/// Maximum instructions scanned for an outlined inline copy.
const MAX_INSNS: usize = 256;
/// Minimum instructions required before attempting structural matching.
const MIN_INSNS: usize = 8;

/// Normalized AArch64 instruction token for comparing two copies of a function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Tok {
    /// Exact 32-bit instruction word (ALU, field loads/stores, internal branches).
    Raw(u32),
    /// `adrp Xd, page` (page address stripped).
    Adrp(u8),
    /// Resolved IL2CPP metadata usage materialized by `adrp + add` or GOT `adrp + ldr`.
    Usage(u8, Usage),
    /// Non-usage global address materialized by `adrp + add` or GOT `adrp + ldr`.
    Global(u8, u64),
    /// Static bool init-flag byte load/store (`ldrb`/`strb` with page-local
    /// offset stripped).
    InitFlag(u32),
    /// Init-flag skip branch (`cbnz Wt, rel` or `tbnz Wt, #0, rel`).
    InitSkip(u8, i32),
    /// Direct `bl target` with resolved absolute target address.
    Call(u64),
    /// Tail `b target` outside the function with resolved absolute target.
    TailCall(u64),
}

/// A matched canonical entry for an outlined inline copy.
#[derive(Clone, Debug)]
pub struct InlineMatch {
    /// Canonical address in `methods` or `specs`.
    pub canon: u64,
    /// Canonical `MethodDef` indices registered at `canon`.
    pub methods: Vec<u32>,
    /// Canonical `MethodSpec` indices registered at `canon`.
    pub specs: Vec<u32>,
}

/// Lazily-built index from normalized function fingerprint to canonical code
/// addresses.
pub struct InlineCopyIndex {
    by_fp: HashMap<Vec<Tok>, Vec<u64>>,
    /// Canonical addresses by the set of code they call and metadata they
    /// use (see [`anchors`]), for the Tier-2 semantic match in
    /// `outlined.rs`.
    by_anchors: HashMap<u64, Vec<u64>>,
}

impl InlineCopyIndex {
    /// Builds the index over all canonical `methods` and `specs` addresses.
    pub fn build(rt: &Runtime) -> Self {
        let mut by_fp: HashMap<Vec<Tok>, Vec<u64>> = HashMap::default();
        let mut by_anchors: HashMap<u64, Vec<u64>> = HashMap::default();
        if rt.image.is_32bit() {
            return Self { by_fp, by_anchors };
        }
        let mut seen_addr = HashSet::with_capacity_and_hasher(
            rt.methods.len() + rt.specs.len(),
            Default::default(),
        );
        for &addr in rt.methods.keys().chain(rt.specs.keys()) {
            if !seen_addr.insert(addr) {
                continue;
            }
            if let Some(fp) = fingerprint(rt, addr) {
                if let Some(key) = anchors(&fp) {
                    by_anchors.entry(key).or_default().push(addr);
                }
                by_fp.entry(fp).or_default().push(addr);
            }
        }
        for addrs in by_anchors.values_mut() {
            addrs.sort_unstable();
        }
        Self { by_fp, by_anchors }
    }

    /// Canonical addresses that call the same code and use the same
    /// metadata as the code at `target`: candidates for a copy that the
    /// exact fingerprint missed (other registers, scheduling or GOT use).
    pub fn candidates(&self, rt: &Runtime, target: u64) -> Vec<u64> {
        if rt.image.is_32bit() || !rt.image.is_code(target) {
            return Vec::new();
        }
        fingerprint(rt, target)
            .and_then(|fp| anchors(&fp))
            .and_then(|key| self.by_anchors.get(&key))
            .cloned()
            .unwrap_or_default()
    }

    /// Looks up an unknown call target against indexed canonical functions.
    pub fn lookup(&self, rt: &Runtime, target: u64) -> Option<InlineMatch> {
        if rt.image.is_32bit() || !rt.image.is_code(target) {
            return None;
        }
        let fp = fingerprint(rt, target)?;
        matched(rt, self.by_fp.get(&fp)?)
    }
}

/// The methods and method instances registered at `canons`.
pub fn matched(rt: &Runtime, canons: &[u64]) -> Option<InlineMatch> {
    let mut out_methods = Vec::new();
    let mut out_specs = Vec::new();
    for &c in canons {
        if let Some(ms) = rt.methods.get(&c) {
            for &m in ms {
                if !out_methods.contains(&m) {
                    out_methods.push(m);
                }
            }
        }
        if let Some(ss) = rt.specs.get(&c) {
            for &s in ss {
                if !out_specs.contains(&s) {
                    out_specs.push(s);
                }
            }
        }
    }
    if out_methods.is_empty() && out_specs.is_empty() {
        return None;
    }
    Some(InlineMatch {
        canon: canons[0],
        methods: out_methods,
        specs: out_specs,
    })
}

/// A key for the set of call targets and metadata usages in a fingerprint,
/// independent of order, registers and how often each occurs. `None` when
/// the code calls nothing or uses no metadata (too little to go on).
fn anchors(fp: &[Tok]) -> Option<u64> {
    use std::hash::{Hash, Hasher};
    let mut calls: Vec<u64> = Vec::new();
    let mut usages: Vec<u64> = Vec::new();
    for t in fp {
        match *t {
            Tok::Call(a) | Tok::TailCall(a) => calls.push(a),
            Tok::Usage(_, u) => {
                let mut s = std::collections::hash_map::DefaultHasher::new();
                u.hash(&mut s);
                usages.push(s.finish());
            }
            _ => {}
        }
    }
    if calls.is_empty() || usages.is_empty() {
        return None;
    }
    calls.sort_unstable();
    calls.dedup();
    usages.sort_unstable();
    usages.dedup();
    let mut s = std::collections::hash_map::DefaultHasher::new();
    (calls, usages).hash(&mut s);
    Some(s.finish())
}

fn next_start_after(starts: &[u64], addr: u64) -> Option<u64> {
    let idx = starts.partition_point(|&s| s <= addr);
    starts.get(idx).copied()
}

fn sign_extend(val: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((val << shift) as i64) >> shift
}

/// Finds the end address of the AArch64 function starting at `start`.
/// Prefers the exact `.eh_frame` FDE range when present (stripping trailing
/// `nop` alignment padding), because functions with stack canaries or cold
/// exception tails end with a noreturn `bl` (`__stack_chk_fail` / raiser) past
/// `ret`. Falls back to tracking internal branch targets until an
/// unconditional exit (`ret`, `br`, tail `b`, or noreturn `bl` past
/// `max_target`).
/// The end of the function at `start` (an outlined copy), when it can be
/// told and holds at most `MAX_INSNS` instructions.
pub fn code_end(rt: &Runtime, start: u64) -> Option<u64> {
    exact_func_end(rt, start)
}

fn exact_func_end(rt: &Runtime, start: u64) -> Option<u64> {
    let image = rt.image;
    let max_cap = start + (MAX_INSNS as u64) * 4;
    if let Some(e) = image.eh_info(start)
        && e.pc_begin == start
        && e.pc_end > start
    {
        if e.pc_end > max_cap {
            return None;
        }
        let mut end = e.pc_end;
        while end > start + 4 && image.u32_at(end - 4) == Some(0xd503_201f) {
            end -= 4;
        }
        return Some(end);
    }
    let max_end = next_start_after(&rt.starts, start)
        .map(|n| n.min(max_cap))
        .unwrap_or(max_cap);
    func_end(rt, start, max_end)
}

fn func_end(rt: &Runtime, start: u64, max_end: u64) -> Option<u64> {
    let image = rt.image;
    let mut pc = start;
    let mut max_target = start;
    while pc < max_end {
        let w = image.u32_at(pc)?;
        let next = pc + 4;
        // B.cond: 01010100 imm19 0 cond
        if (w & 0xff00_0010) == 0x5400_0000 {
            let rel = sign_extend(u64::from((w >> 5) & 0x7ffff), 19) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if dst >= start && dst < max_end && dst > max_target {
                max_target = dst;
            }
        }
        // CBZ / CBNZ: sf 011010 op imm19 rt
        else if (w & 0x7e00_0000) == 0x3400_0000 {
            let rel = sign_extend(u64::from((w >> 5) & 0x7ffff), 19) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if dst >= start && dst < max_end && dst > max_target {
                max_target = dst;
            }
        }
        // TBZ / TBNZ: b5 011011 op b40 imm14 rt
        else if (w & 0x7e00_0000) == 0x3600_0000 {
            let rel = sign_extend(u64::from((w >> 5) & 0x3fff), 14) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if dst >= start && dst < max_end && dst > max_target {
                max_target = dst;
            }
        }
        // Unconditional B: 000101 imm26
        else if (w & 0xfc00_0000) == 0x1400_0000 {
            let rel = sign_extend(u64::from(w & 0x03ff_ffff), 26) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if dst > pc && dst < max_end && dst > max_target {
                max_target = dst;
            } else if pc >= max_target {
                return Some(next);
            }
        }
        // Noreturn BL past all internal branch targets (e.g. `__stack_chk_fail`
        // or a cold exception raiser).
        else if (w & 0xfc00_0000) == 0x9400_0000 && pc >= max_target {
            let rel = sign_extend(u64::from(w & 0x03ff_ffff), 26) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if rt.is_noreturn(dst) {
                return Some(next);
            }
        }
        // RET (0xd65f03c0..=0xd65f03ff) or BR Xn (0xd61f0000..=0xd61f03ff)
        else if ((w & 0xffff_fc1f) == 0xd65f_0000 || (w & 0xffff_fc1f) == 0xd61f_0000)
            && pc >= max_target
        {
            return Some(next);
        }
        pc = next;
    }
    None
}

/// Computes a normalized fingerprint for the AArch64 function at `start`.
/// Returns `None` if the function is too short, exceeds `MAX_INSNS`, or has no
/// semantic anchor (metadata usage or direct call).
fn fingerprint(rt: &Runtime, start: u64) -> Option<Vec<Tok>> {
    let image = rt.image;
    let end = exact_func_end(rt, start)?;
    let count = ((end - start) / 4) as usize;
    if !(MIN_INSNS..=MAX_INSNS).contains(&count) {
        return None;
    }
    let mut toks = Vec::with_capacity(count);
    let mut pages: [Option<u64>; 31] = [None; 31];
    let mut anchored = false;
    let mut last_was_init_load = false;

    for i in 0..count {
        let pc = start + (i as u64) * 4;
        let w = image.u32_at(pc)?;
        let prev_init_load = last_was_init_load;
        last_was_init_load = false;

        // ADRP Xd, page: 1 immlo 10000 immhi Rd
        if (w & 0x9f00_0000) == 0x9000_0000 {
            let rd = (w & 31) as usize;
            let immlo = u64::from((w >> 29) & 3);
            let immhi = u64::from((w >> 5) & 0x7ffff);
            let imm = sign_extend((immhi << 2) | immlo, 21) << 12;
            let page = (pc & !0xfff).wrapping_add(imm as u64);
            if rd < 31 {
                pages[rd] = Some(page);
            }
            toks.push(Tok::Adrp(rd as u8));
            continue;
        }

        // ADD Xd, Xn, #imm12 (64-bit, sh=0): 1001000100 imm12 Rn Rd
        if (w & 0xffc0_0000) == 0x9100_0000 {
            let rd = (w & 31) as usize;
            let rn = ((w >> 5) & 31) as usize;
            let imm12 = u64::from((w >> 10) & 0xfff);
            if rn < 31
                && let Some(p) = pages[rn]
            {
                let addr = p.wrapping_add(imm12);
                if rd < 31 {
                    pages[rd] = None;
                }
                if let Some(usage) = rt.usage(addr) {
                    anchored = true;
                    toks.push(Tok::Usage(rd as u8, usage));
                } else {
                    toks.push(Tok::Global(rd as u8, addr));
                }
                continue;
            }
            if rd < 31 {
                pages[rd] = None;
            }
            toks.push(Tok::Raw(w));
            continue;
        }

        // LDR Xt, [Xn, #pimm] (64-bit unsigned offset): 1111100101 imm12 Rn Rt
        if (w & 0xffc0_0000) == 0xf940_0000 {
            let rt_reg = (w & 31) as usize;
            let rn = ((w >> 5) & 31) as usize;
            let off = u64::from((w >> 10) & 0xfff) * 8;
            if rn < 31
                && let Some(p) = pages[rn]
            {
                let slot = p.wrapping_add(off);
                if rt_reg < 31 {
                    pages[rt_reg] = None;
                }
                if let Some(target) = image.pointer(slot) {
                    if let Some(usage) = rt.usage(target) {
                        anchored = true;
                        toks.push(Tok::Usage(rt_reg as u8, usage));
                    } else {
                        toks.push(Tok::Global(rt_reg as u8, target));
                    }
                    continue;
                }
                if let Some(usage) = rt.usage(slot) {
                    anchored = true;
                    toks.push(Tok::Usage(rt_reg as u8, usage));
                    continue;
                }
            }
            if rt_reg < 31 {
                pages[rt_reg] = None;
            }
            toks.push(Tok::Raw(w));
            continue;
        }

        // LDRB Wt, [Xn, #imm12] (0x3940_0000) or STRB Wt, [Xn, #imm12] (0x3900_0000)
        // on an ADRP base: static `s_Il2CppMethodInitialized` byte flag.
        if (w & 0xffc0_0000) == 0x3940_0000 || (w & 0xffc0_0000) == 0x3900_0000 {
            let rt_reg = (w & 31) as usize;
            let rn = ((w >> 5) & 31) as usize;
            let is_load = (w & 0x0040_0000) != 0;
            if rn < 31 && pages[rn].is_some() {
                if is_load && rt_reg < 31 {
                    pages[rt_reg] = None;
                }
                last_was_init_load = is_load;
                toks.push(Tok::InitFlag(w & !0x003f_fc00));
                continue;
            }
            if is_load && rt_reg < 31 {
                pages[rt_reg] = None;
            }
            toks.push(Tok::Raw(w));
            continue;
        }

        // Init-flag skip: `cbnz Wt, rel` vs `tbnz Wt, #0, rel` right after LDRB.
        if prev_init_load {
            if (w & 0xff00_0000) == 0x3500_0000 {
                let rt_reg = (w & 31) as u8;
                let rel = sign_extend(u64::from((w >> 5) & 0x7ffff), 19) as i32;
                toks.push(Tok::InitSkip(rt_reg, rel));
                continue;
            }
            if (w & 0xfff8_0000) == 0x3700_0000 {
                let rt_reg = (w & 31) as u8;
                let rel = sign_extend(u64::from((w >> 5) & 0x3fff), 14) as i32;
                toks.push(Tok::InitSkip(rt_reg, rel));
                continue;
            }
        }

        // BL target: 100101 imm26
        if (w & 0xfc00_0000) == 0x9400_0000 {
            let rel = sign_extend(u64::from(w & 0x03ff_ffff), 26) * 4;
            let dst = pc.wrapping_add(rel as u64);
            for slot in &mut pages[..19] {
                *slot = None;
            }
            anchored = true;
            toks.push(Tok::Call(dst));
            continue;
        }

        // B target: 000101 imm26
        if (w & 0xfc00_0000) == 0x1400_0000 {
            let rel = sign_extend(u64::from(w & 0x03ff_ffff), 26) * 4;
            let dst = pc.wrapping_add(rel as u64);
            if dst < start || dst >= end {
                anchored = true;
                toks.push(Tok::TailCall(dst));
            } else {
                toks.push(Tok::Raw(w));
            }
            continue;
        }

        // BLR Xn: clear caller-saved pages.
        if (w & 0xffff_fc1f) == 0xd63f_0000 {
            for slot in &mut pages[..19] {
                *slot = None;
            }
            toks.push(Tok::Raw(w));
            continue;
        }

        // Any other instruction that does not look like a branch/store may
        // overwrite register `w & 31`.
        let top = (w >> 25) & 0xf;
        let is_branch = top == 0xa || top == 0xb;
        let is_store = (w & 0x0a00_0000) == 0x0800_0000 && (w & 0x0040_0000) == 0;
        if !is_branch && !is_store {
            let rd = (w & 31) as usize;
            if rd < 31 {
                pages[rd] = None;
            }
        }
        toks.push(Tok::Raw(w));
    }

    anchored.then_some(toks)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anchors_ignore_registers_order_and_repeats() {
        let u1 = Usage::Class(7);
        let u2 = Usage::Method(9);
        let copy = [
            Tok::Usage(0, u1),
            Tok::Call(0x100),
            Tok::Raw(0xaa0103f3),
            Tok::Usage(8, u2),
            Tok::Call(0x100),
            Tok::TailCall(0x200),
        ];
        let canonical = [
            Tok::Usage(22, u2),
            Tok::Raw(0xaa0003f4),
            Tok::Call(0x100),
            Tok::Usage(10, u1),
            Tok::TailCall(0x200),
        ];
        assert_eq!(anchors(&copy), anchors(&canonical));
        assert!(anchors(&copy).is_some());
        // Another callee or another usage is another key.
        let other_call = [
            Tok::Usage(0, u1),
            Tok::Usage(8, u2),
            Tok::Call(0x104),
            Tok::TailCall(0x200),
        ];
        assert_ne!(anchors(&copy), anchors(&other_call));
        let other_usage = [Tok::Usage(0, u1), Tok::Call(0x100), Tok::TailCall(0x200)];
        assert_ne!(anchors(&copy), anchors(&other_usage));
        // Too little to go on.
        assert_eq!(anchors(&[Tok::Call(0x100)]), None);
        assert_eq!(anchors(&[Tok::Usage(0, u1)]), None);
    }

    #[test]
    fn sign_extend_handles_aarch64_branch_immediates() {
        assert_eq!(sign_extend(0, 19), 0);
        assert_eq!(sign_extend(5, 19), 5);
        assert_eq!(sign_extend((1 << 19) - 1, 19), -1);
        assert_eq!(sign_extend(1 << 25, 26), -(1 << 25));
        assert_eq!(sign_extend((1 << 21) - 2, 21), -2);
    }
}
