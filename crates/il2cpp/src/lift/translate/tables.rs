//! Lookup tables, merged string addresses, conditional field offsets,
//! combined scalar stack `Piece` splits, and recovered jump-table switches
//! (`OpCode::Branchind`).

use super::*;

/// A constant lookup table read from an immutable section (`.rodata` /
/// `PT_GNU_RELRO`), bounded by a dominating unsigned range check.
#[derive(Clone, Debug)]
pub(super) enum RodataTable {
    /// Table of pointers to `Usage::String` slots (e.g. switch returning strings).
    Strings {
        index: VarnodeId,
        literals: Vec<u32>,
    },
    /// Table of scalar constants (1, 2, 4, or 8 bytes per entry).
    Scalars {
        index: VarnodeId,
        size: i32,
        values: Vec<u64>,
    },
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Collects the small set of constant integer offsets a `Multiequal`
    /// selects between (e.g. Clang's `csel` over field offsets for
    /// `cond ? obj.a : obj.b`).
    fn const_offsets(&self, v: VarnodeId, depth: usize, out: &mut Vec<i64>) -> bool {
        if depth > 4 || out.len() > 8 {
            return false;
        }
        if let Some(c) = self.constant(v) {
            let val = c as i64;
            if !out.contains(&val) {
                out.push(val);
            }
            return out.len() <= 8;
        }
        let Some(op) = self.def(v) else {
            return false;
        };
        match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext => {
                self.const_offsets(op.get_in(0), depth + 1, out)
            }
            OpCode::Multiequal if op.num_input() >= 2 => {
                (0..op.num_input()).all(|i| self.const_offsets(op.get_in(i), depth + 1, out))
                    && out.len() <= 8
            }
            _ => false,
        }
    }

    /// Resolves `base + offset_var * scale` when `offset_var` merges a small
    /// set of constant field offsets on a single object/struct/statics base
    /// that all name compatible places of `size` bytes: a struct when only
    /// the struct is that long, not its first field.
    pub(super) fn conditional_places(
        &mut self,
        addr_vn: VarnodeId,
        size: i32,
    ) -> R<Option<(VarnodeId, Vec<(i64, Place)>, Ty)>> {
        let Some(Addr {
            base,
            offset,
            index: Some((Index::Value(idx), scale)),
        }) = self.addr_of(addr_vn)?
        else {
            return Ok(None);
        };
        if !matches!(
            base,
            Base::Object(_) | Base::Statics(_) | Base::Stack(_) | Base::ArgPointee(_)
        ) {
            return Ok(None);
        }
        let mut offs = Vec::new();
        if !self.const_offsets(idx, 0, &mut offs) || offs.len() < 2 {
            return Ok(None);
        }
        let mut cases = Vec::with_capacity(offs.len());
        let mut common: Option<Ty> = None;
        for c in offs {
            let addr = Addr {
                base: base.clone(),
                offset: offset.wrapping_add(c.wrapping_mul(scale)),
                index: None,
            };
            let whole = self.place_at_any(addr.clone())?.filter(|p| {
                self.place_ty(p)
                    .is_some_and(|t| self.is_struct(&t) && self.size_of(&t) == i64::from(size))
            });
            let first = self.place_at(addr);
            let p = match (first, whole) {
                (Ok(Some(p)), whole) => {
                    let fits = self
                        .place_ty(&p)
                        .is_some_and(|t| self.size_of(&t) == i64::from(size));
                    match whole {
                        Some(w) if !fits => w,
                        _ if fits => p,
                        _ => return Ok(None),
                    }
                }
                (_, Some(w)) => w,
                (first, None) => {
                    first?;
                    return Ok(None);
                }
            };
            let Some(ty) = self.place_ty(&p) else {
                return Ok(None);
            };
            common = match common {
                None => Some(ty),
                Some(prev) if prev == ty => Some(prev),
                Some(prev) if is_ref(&prev) && is_ref(&ty) => Some(Ty::Primitive(kind::OBJECT)),
                _ => return Ok(None),
            };
            cases.push((c, p));
        }
        Ok(common.map(|ty| (idx, cases, ty)))
    }

    /// Extracts `(table_base, index, scale)` from a pointer into a constant
    /// address table (`Ptradd(const, idx, scale)` or `IntAdd(const, idx << s)`).
    fn table_index_addr(&self, mut ptr: VarnodeId) -> Option<(u64, VarnodeId, i64)> {
        for _ in 0..4 {
            let op = self.def(ptr)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast => ptr = op.get_in(0),
                OpCode::Ptradd => {
                    let base = self.constant(op.get_in(0))?;
                    let scale = self.constant(op.get_in(2))? as i64;
                    return Some((base, op.get_in(1), scale));
                }
                OpCode::IntAdd => {
                    let (a, b) = (op.get_in(0), op.get_in(1));
                    let (base, var) = if let Some(c) = self.constant(a) {
                        (c, b)
                    } else if let Some(c) = self.constant(b) {
                        (c, a)
                    } else {
                        return None;
                    };
                    let (idx, scale) = self.scaled_index(var);
                    return Some((base, idx, scale));
                }
                _ => return None,
            }
        }
        None
    }

    fn scaled_index(&self, mut v: VarnodeId) -> (VarnodeId, i64) {
        for _ in 0..4 {
            let Some(op) = self.def(v) else { break };
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::IntLeft => {
                    if let Some(s) = self.constant(op.get_in(1))
                        && s <= 3
                    {
                        return (op.get_in(0), 1i64 << s);
                    }
                    break;
                }
                OpCode::IntMult => {
                    if let Some(s) = self.constant(op.get_in(1))
                        && matches!(s, 1 | 2 | 4 | 8)
                    {
                        return (op.get_in(0), s as i64);
                    }
                    break;
                }
                _ => break,
            }
        }
        (v, 1)
    }

    fn unwrap_index(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..4 {
            let Some(op) = self.def(v) else { break };
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext => {
                    v = op.get_in(0);
                }
                _ => break,
            }
        }
        v
    }

    /// Finds an unsigned upper bound `len` (`2 <= len <= 64`) on `idx`
    /// established by a dominating `Cbranch` above `block`.
    fn dominating_upper_bound(&self, block: BlockId, idx: VarnodeId) -> Option<u64> {
        let same_var = |a: VarnodeId, b: VarnodeId| -> bool {
            let (ua, ub) = (self.unwrap_index(a), self.unwrap_index(b));
            ua == ub
                || self.root(ua) == self.root(ub)
                || (self.key(ua).is_some() && self.key(ua) == self.key(ub))
        };
        let mut cur = block;
        for _ in 0..4 {
            let &(parent, guard) = self.block_guard.get(&cur)?;
            if let Some((cbranch_id, went_true)) = guard {
                let cbranch = self.op(cbranch_id);
                let mut eff_true = if cbranch.is_boolean_flip() {
                    !went_true
                } else {
                    went_true
                };
                let mut cond_vn = cbranch.get_in(1);
                for _ in 0..3 {
                    if let Some(dop) = self.def(cond_vn) {
                        match dop.code() {
                            OpCode::Copy | OpCode::Cast => cond_vn = dop.get_in(0),
                            OpCode::BoolNegate => {
                                eff_true = !eff_true;
                                cond_vn = dop.get_in(0);
                            }
                            _ => break,
                        }
                    } else {
                        break;
                    }
                }
                if let Some(cond) = self.def(cond_vn) {
                    let bound = match cond.code() {
                        OpCode::IntLess => {
                            let (a, b) = (cond.get_in(0), cond.get_in(1));
                            if eff_true && same_var(a, idx) {
                                self.constant(b)
                            } else if !eff_true && same_var(b, idx) {
                                self.constant(a).and_then(|c| c.checked_add(1))
                            } else {
                                None
                            }
                        }
                        OpCode::IntLessequal => {
                            let (a, b) = (cond.get_in(0), cond.get_in(1));
                            if eff_true && same_var(a, idx) {
                                self.constant(b).and_then(|c| c.checked_add(1))
                            } else if !eff_true && same_var(b, idx) {
                                self.constant(a)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(len) = bound
                        && (2..=64).contains(&len)
                    {
                        return Some(len);
                    }
                }
            }
            cur = parent;
        }
        None
    }

    /// Whether a dominating `Cbranch` above `block` proves `idx != excluded`.
    pub(super) fn dominating_excludes(
        &self,
        block: BlockId,
        idx: VarnodeId,
        excluded: u64,
    ) -> bool {
        let mut cur = block;
        for _ in 0..4 {
            let Some(&(parent, guard)) = self.block_guard.get(&cur) else {
                break;
            };
            if let Some((cbranch, went_true)) = guard
                && self.branch_excludes(cbranch, went_true, idx, excluded)
            {
                return true;
            }
            cur = parent;
        }
        false
    }

    /// Whether the way out of `Cbranch` `cbranch_id` proves `idx != excluded`.
    pub(super) fn branch_excludes(
        &self,
        cbranch_id: OpId,
        went_true: bool,
        idx: VarnodeId,
        excluded: u64,
    ) -> bool {
        let same_var = |a: VarnodeId, b: VarnodeId| -> bool {
            let (ua, ub) = (self.unwrap_index(a), self.unwrap_index(b));
            ua == ub
                || self.root(ua) == self.root(ub)
                || (self.key(ua).is_some() && self.key(ua) == self.key(ub))
        };
        let cbranch = self.op(cbranch_id);
        let mut eff_true = went_true ^ cbranch.is_boolean_flip();
        let mut cond_vn = cbranch.get_in(1);
        for _ in 0..3 {
            match self.def(cond_vn) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => {
                    cond_vn = op.get_in(0);
                }
                Some(op) if op.code() == OpCode::BoolNegate => {
                    eff_true = !eff_true;
                    cond_vn = op.get_in(0);
                }
                _ => break,
            }
        }
        let Some(cond) = self.def(cond_vn) else {
            return false;
        };
        let excludes = match cond.code() {
            OpCode::IntEqual => !eff_true,
            OpCode::IntNotequal => eff_true,
            _ => false,
        };
        let (a, b) = (cond.get_in(0), cond.get_in(1));
        excludes
            && ((same_var(a, idx) && self.constant(b) == Some(excluded))
                || (same_var(b, idx) && self.constant(a) == Some(excluded)))
    }

    /// Finds an intrinsic unsigned upper bound `len` (`2 <= len <= 64`) on
    /// `idx` from its own defining expression (boolean ops -> 2, `bool`
    /// parameters -> 2, small bitmasks `x & m` -> `m + 1`, unsigned remainder
    /// `x % k` -> `k`, unsigned right shift leaving <= 6 bits, or a
    /// `Multiequal` of small non-negative constants).
    fn intrinsic_upper_bound(&self, idx: VarnodeId) -> Option<u64> {
        let v = self.unwrap_index(idx);
        let mut offs = Vec::new();
        if self.const_offsets(v, 0, &mut offs)
            && !offs.is_empty()
            && let (Some(&min), Some(&max)) = (offs.iter().min(), offs.iter().max())
            && min >= 0
            && max >= 1
            && max < 64
        {
            return Some((max as u64) + 1);
        }
        if let Some(&Some(a)) = self.arg_of_input.get(&v)
            && let Some(p) = self.sig.params.get(usize::from(a))
            && !p.ty.by_ref
            && p.ty.ty == Ty::Primitive(kind::BOOLEAN)
        {
            return Some(2);
        }
        let op = self.def(v)?;
        match op.code() {
            OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::IntLess
            | OpCode::IntLessequal
            | OpCode::IntSless
            | OpCode::IntSlessequal
            | OpCode::FloatEqual
            | OpCode::FloatNotequal
            | OpCode::FloatLess
            | OpCode::FloatLessequal
            | OpCode::FloatNan
            | OpCode::BoolNegate
            | OpCode::BoolAnd
            | OpCode::BoolOr
            | OpCode::BoolXor => Some(2),
            OpCode::IntAnd => {
                let mask = self
                    .constant(op.get_in(1))
                    .or_else(|| self.constant(op.get_in(0)))?;
                (1..64).contains(&mask).then_some(mask + 1)
            }
            OpCode::IntRem => {
                let k = self.constant(op.get_in(1))?;
                (2..=64).contains(&k).then_some(k)
            }
            OpCode::IntRight => {
                let shift = self.constant(op.get_in(1))?;
                let bits = u64::from(self.f.vn(op.get_in(0)).get_size() as u32) * 8;
                if shift < bits && bits - shift <= 6 {
                    let len = 1u64 << (bits - shift);
                    (len >= 2).then_some(len)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Recognises a `Load` from an immutable `.rodata` / `PT_GNU_RELRO`
    /// constant table bounded by a dominating range check or intrinsic index
    /// bound.
    pub(super) fn rodata_table(&self, op: &PcodeOp) -> Option<RodataTable> {
        if op.code() != OpCode::Load {
            return None;
        }
        let out = op.get_out()?;
        let load_size = self.f.vn(out).get_size();
        if !matches!(load_size, 1 | 2 | 4 | 8) {
            return None;
        }
        let (base, raw_idx, scale) = self.table_index_addr(op.get_in(1))?;
        if scale != i64::from(load_size) {
            return None;
        }
        let idx = self.unwrap_index(raw_idx);
        let mut len = self
            .dominating_upper_bound(op.get_parent()?, idx)
            .or_else(|| self.intrinsic_upper_bound(idx))?;
        while len > 2 && self.dominating_excludes(op.get_parent()?, idx, len - 1) {
            len -= 1;
        }
        let total = len.checked_mul(load_size as u64)?;
        if !self.rt.image.is_readonly(base, total) {
            return None;
        }
        // Check for a pointer table of `Usage::String` addresses first.
        if load_size == 8 {
            let mut literals = Vec::with_capacity(len as usize);
            let mut all_strings = true;
            for i in 0..len {
                let entry_addr = base + i * 8;
                let Some(slot) = self.rt.image.pointer(entry_addr) else {
                    all_strings = false;
                    break;
                };
                if let Some(Usage::String(str_idx)) = self.rt.usage(slot) {
                    literals.push(str_idx);
                } else {
                    all_strings = false;
                    break;
                }
            }
            if all_strings {
                return Some(RodataTable::Strings {
                    index: idx,
                    literals,
                });
            }
        }
        // Otherwise: a table of non-relocated scalar constants.
        let mut values = Vec::with_capacity(len as usize);
        for i in 0..len {
            let entry_addr = base + i * (load_size as u64);
            if self.rt.image.is_relocated(entry_addr) {
                return None;
            }
            let bytes = self.rt.image.bytes(entry_addr, load_size as u64)?;
            let val = match load_size {
                1 => u64::from(bytes[0]),
                2 => u64::from(u16::from_le_bytes(bytes.try_into().ok()?)),
                4 => u64::from(u32::from_le_bytes(bytes.try_into().ok()?)),
                8 => u64::from_le_bytes(bytes.try_into().ok()?),
                _ => return None,
            };
            values.push(val);
        }
        Some(RodataTable::Scalars {
            index: idx,
            size: load_size,
            values,
        })
    }

    /// Emits `ldstr` into `v`'s variable when `v` (a string literal usage)
    /// feeds a `Multiequal` merge of the same high variable.
    pub(super) fn emit_merged_string(&mut self, v: VarnodeId, index: u32) -> R<()> {
        let h = self.key(v);
        let mut feeds_merge = false;
        let descends: Vec<OpId> = self.f.vn(v).descend().to_vec();
        for d in descends {
            let dop = self.f.op(d);
            if dop.code() == OpCode::Multiequal
                && let Some(m) = dop.get_out()
                && self.key(m) == h
                && self.sem(m)? == Sem::Value
            {
                feeds_merge = true;
                break;
            }
        }
        if feeds_merge {
            let text = self
                .rt
                .metadata
                .string_literal(index)
                .ok_or("string literal")?
                .to_string();
            let token = self.e.user_string(&text);
            self.asm.ldstr(token);
            self.store_direct(v)?;
        }
        Ok(())
    }

    pub(super) fn feeds_string_addr(&mut self, v: VarnodeId) -> R<bool> {
        let h = self.key(v);
        let descends: Vec<OpId> = self.f.vn(v).descend().to_vec();
        for d in descends {
            let dop = self.f.op(d);
            if dop.code() == OpCode::Multiequal
                && let Some(m) = dop.get_out()
                && self.key(m) == h
                && self.sem(m)? == Sem::StringAddr
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn emit_rodata_strings(
        &mut self,
        v: VarnodeId,
        index: VarnodeId,
        literals: &[u32],
    ) -> R<()> {
        let is_bool_idx = self.f.vn(index).get_size() == 1
            || self.ty(index)? == Some(Ty::Primitive(kind::BOOLEAN));
        if literals.len() == 2 && is_bool_idx {
            let else_lbl = self.asm.label();
            let end = self.asm.label();
            self.load(index, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            self.asm.brfalse(else_lbl);
            let t1 = self
                .rt
                .metadata
                .string_literal(literals[1])
                .ok_or("string literal")?
                .to_string();
            let tok1 = self.e.user_string(&t1);
            self.asm.ldstr(tok1);
            self.store_direct(v)?;
            self.asm.br(end);
            self.asm.place(else_lbl);
            let t0 = self
                .rt
                .metadata
                .string_literal(literals[0])
                .ok_or("string literal")?
                .to_string();
            let tok0 = self.e.user_string(&t0);
            self.asm.ldstr(tok0);
            self.store_direct(v)?;
            self.asm.place(end);
            return Ok(());
        }
        let labels: Vec<usize> = (0..literals.len()).map(|_| self.asm.label()).collect();
        let end = self.asm.label();
        self.load(index, Some(&Ty::Primitive(kind::I4)))?;
        if self.f.vn(index).get_size() == 8 {
            self.asm.unary(0x69); // conv.i4
        }
        self.asm.switch(&labels);
        self.asm.ldnull();
        self.store_direct(v)?;
        self.asm.br(end);
        for (label, &str_idx) in labels.into_iter().zip(literals) {
            self.asm.place(label);
            let text = self
                .rt
                .metadata
                .string_literal(str_idx)
                .ok_or("string literal")?
                .to_string();
            let token = self.e.user_string(&text);
            self.asm.ldstr(token);
            self.store_direct(v)?;
            self.asm.br(end);
        }
        self.asm.place(end);
        Ok(())
    }

    pub(super) fn emit_rodata_scalars(
        &mut self,
        v: VarnodeId,
        index: VarnodeId,
        size: i32,
        values: &[u64],
    ) -> R<()> {
        let ty = self
            .ty(v)?
            .or_else(|| self.use_type(v, 0).ok().flatten())
            .unwrap_or_else(|| int_ty(size));
        let tmp = self.temp(&ty);
        let is_bool_idx = self.f.vn(index).get_size() == 1
            || self.ty(index)? == Some(Ty::Primitive(kind::BOOLEAN));
        if values.len() == 2 && is_bool_idx {
            let else_lbl = self.asm.label();
            let end = self.asm.label();
            self.load(index, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            self.asm.brfalse(else_lbl);
            self.push_scalar_const(values[1], size, &ty);
            self.asm.stloc(tmp);
            self.asm.br(end);
            self.asm.place(else_lbl);
            self.push_scalar_const(values[0], size, &ty);
            self.asm.stloc(tmp);
            self.asm.place(end);
            self.asm.ldloc(tmp);
            return Ok(());
        }
        let labels: Vec<usize> = (0..values.len()).map(|_| self.asm.label()).collect();
        let end = self.asm.label();
        self.load(index, Some(&Ty::Primitive(kind::I4)))?;
        if self.f.vn(index).get_size() == 8 {
            self.asm.unary(0x69); // conv.i4
        }
        self.asm.switch(&labels);
        self.push_scalar_const(0, size, &ty);
        self.asm.stloc(tmp);
        self.asm.br(end);
        for (label, &val) in labels.into_iter().zip(values) {
            self.asm.place(label);
            self.push_scalar_const(val, size, &ty);
            self.asm.stloc(tmp);
            self.asm.br(end);
        }
        self.asm.place(end);
        self.asm.ldloc(tmp);
        Ok(())
    }

    fn push_scalar_const(&mut self, val: u64, size: i32, ty: &Ty) {
        match ty {
            Ty::Primitive(kind::R4) => self.asm.ldc_r4(f32::from_bits(val as u32)),
            Ty::Primitive(kind::R8) => self.asm.ldc_r8(f64::from_bits(val)),
            Ty::Primitive(kind::I8 | kind::U8) => self.asm.ldc_i8(val as i64),
            Ty::Primitive(kind::I1) => self.asm.ldc_i4(val as i8 as i32),
            Ty::Primitive(kind::I2) => self.asm.ldc_i4(val as i16 as i32),
            _ if size == 8 => self.asm.ldc_i8(val as i64),
            _ => self.asm.ldc_i4(val as i32),
        }
    }

    pub(super) fn emit_conditional_load(
        &mut self,
        idx: VarnodeId,
        cases: &[(i64, Place)],
        ty: &Ty,
    ) -> R<()> {
        let tmp = self.temp(ty);
        let end = self.asm.label();
        let wide = self.f.vn(idx).get_size() == 8;
        for (i, (off, place)) in cases.iter().enumerate() {
            if i + 1 < cases.len() {
                let next = self.asm.label();
                self.load(idx, None)?;
                if wide {
                    self.asm.ldc_i8(*off);
                } else {
                    self.asm.ldc_i4(*off as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brfalse(next);
                self.load_whole(place, ty)?;
                self.asm.stloc(tmp);
                self.asm.br(end);
                self.asm.place(next);
            } else {
                self.load_whole(place, ty)?;
                self.asm.stloc(tmp);
            }
        }
        self.asm.place(end);
        self.asm.ldloc(tmp);
        Ok(())
    }

    /// Pushes the value of type `ty` kept at `place`, a struct too.
    fn load_whole(&mut self, place: &Place, ty: &Ty) -> R<()> {
        if self.is_struct(ty) {
            self.load_struct(place, ty)
        } else {
            self.load_place(place)
        }
    }

    pub(super) fn emit_conditional_store(
        &mut self,
        idx: VarnodeId,
        cases: &[(i64, Place)],
        value: VarnodeId,
    ) -> R<()> {
        let end = self.asm.label();
        let wide = self.f.vn(idx).get_size() == 8;
        for (i, (off, place)) in cases.iter().enumerate() {
            let pty = self.place_ty(place);
            if i + 1 < cases.len() {
                let next = self.asm.label();
                self.load(idx, None)?;
                if wide {
                    self.asm.ldc_i8(*off);
                } else {
                    self.asm.ldc_i4(*off as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brfalse(next);
                self.store_place(place, |t| t.load(value, pty.as_ref()))?;
                self.asm.br(end);
                self.asm.place(next);
            } else {
                self.store_place(place, |t| t.load(value, pty.as_ref()))?;
            }
        }
        self.asm.place(end);
        Ok(())
    }

    /// Handles `OpCode::Piece` writing to a combined stack varnode whose byte
    /// sub-ranges correspond to individual scalar `stack_types` locals (e.g.
    /// two adjacent `int` locals merged by Ghidra into one 8-byte stack slot).
    /// Returns `Ok(true)` if handled cleanly.
    pub(super) fn emit_stack_piece(&mut self, out: VarnodeId, op: &PcodeOp) -> R<bool> {
        let start = self.f.vn(out).get_offset();
        let mut pieces: Vec<(u64, i32, Option<Lane>)> = Vec::new();
        let mut stack = vec![(start, op)];
        while let Some((base, pop)) = stack.pop() {
            let high = pop.get_in(0);
            let low = pop.get_in(1);
            let low_size = self.f.vn(low).get_size();
            let high_size = self.f.vn(high).get_size();
            let high_off = base.wrapping_add(low_size as u64);
            for (off, vn, sz) in [(base, low, low_size), (high_off, high, high_size)] {
                if let Some(dop) = self.def(vn)
                    && dop.code() == OpCode::Piece
                {
                    stack.push((off, dop));
                } else {
                    pieces.push((off, sz, Some(Lane::Value(vn))));
                }
            }
        }
        self.emit_stack_lanes(out, pieces)
    }

    /// Handles `IntLeft(IntZext(hi), 8 * k)` written to a stack varnode: the
    /// same bytes as `Piece(hi, 0:k)`, how Ghidra writes the upper of two
    /// adjacent `int` locals (Gift Sort `InitProgressLoss` keeps
    /// `Progress` in the upper half of an 8-byte slot and passes its
    /// address to `Int32.ToString`).
    pub(super) fn emit_stack_shifted(&mut self, out: VarnodeId, op: &PcodeOp) -> R<bool> {
        let total = self.f.vn(out).get_size();
        let Some(shift) = self.constant(op.get_in(1)) else {
            return Ok(false);
        };
        let Some(ext) = self.def(op.get_in(0)) else {
            return Ok(false);
        };
        if ext.code() != OpCode::IntZext || shift % 8 != 0 {
            return Ok(false);
        }
        let hi = ext.get_in(0);
        let low_size = (shift / 8) as i32;
        let hi_size = self.f.vn(hi).get_size();
        if low_size <= 0 || low_size + hi_size != total {
            return Ok(false);
        }
        let start = self.f.vn(out).get_offset();
        let pieces = vec![
            (start, low_size, None),
            (
                start.wrapping_add(low_size as u64),
                hi_size,
                Some(Lane::Value(hi)),
            ),
        ];
        self.emit_stack_lanes(out, pieces)
    }

    /// Handles a constant written to a stack varnode that covers several
    /// scalar stack locals (Clang zeroes, or sets, two adjacent `int`
    /// locals with one 8-byte store): each local gets its bytes.
    pub(super) fn emit_stack_zero(&mut self, out: VarnodeId, op: &PcodeOp) -> R<bool> {
        let Some(value) = self.constant(op.get_in(0)) else {
            return Ok(false);
        };
        let start = self.f.vn(out).get_offset();
        let total = u64::from(self.f.vn(out).get_size() as u32);
        let mut lanes: Vec<(u64, i64)> = self
            .stack_types
            .iter()
            .filter(|&(&k, _)| k.wrapping_sub(start) < total)
            .map(|(&k, t)| (k, self.size_of(t)))
            .collect();
        lanes.sort_unstable();
        if lanes.len() < 2 {
            return Ok(false);
        }
        if lanes
            .iter()
            .any(|&(k, sz)| sz <= 0 || k.wrapping_sub(start) + sz as u64 > total)
        {
            return Ok(false);
        }
        // Bytes outside every local must be zero (padding).
        let mut covered = 0u64;
        let mut pieces = Vec::new();
        for (k, sz) in lanes {
            let rel = k.wrapping_sub(start);
            if rel >= 8 || sz > 8 {
                return Ok(false);
            }
            let bits = sz as u64 * 8;
            let mask = if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            covered |= mask << (rel * 8);
            let lane = (value >> (rel * 8)) & mask;
            pieces.push((k, sz as i32, (lane != 0).then_some(Lane::Const(lane))));
        }
        if value & !covered != 0 {
            return Ok(false);
        }
        self.emit_stack_lanes(out, pieces)
    }

    /// Handles `slot & mask` written back to the same stack varnode, where
    /// the mask keeps or clears whole scalar locals (Clang clears the upper
    /// of two adjacent `int` locals with `and x, #0xffffffff`): each cleared
    /// local gets zero, each kept one stays.
    pub(super) fn emit_stack_mask(&mut self, out: VarnodeId, op: &PcodeOp) -> R<bool> {
        let start = self.f.vn(out).get_offset();
        let total = u64::from(self.f.vn(out).get_size() as u32);
        let (value, mask) = match (self.constant(op.get_in(0)), self.constant(op.get_in(1))) {
            (None, Some(m)) => (op.get_in(0), m),
            (Some(m), None) => (op.get_in(1), m),
            _ => return Ok(false),
        };
        let v = self.f.vn(value);
        if self.space(value) != "stack"
            || v.get_offset() != start
            || u64::from(v.get_size() as u32) != total
        {
            return Ok(false);
        }
        let mut lanes: Vec<(u64, i64)> = self
            .stack_types
            .iter()
            .filter(|&(&k, _)| k.wrapping_sub(start) < total)
            .map(|(&k, t)| (k, self.size_of(t)))
            .collect();
        lanes.sort_unstable();
        let mut pieces = Vec::new();
        let mut covered = 0u64;
        for (k, sz) in lanes {
            let rel = k.wrapping_sub(start);
            if sz <= 0 || rel + sz as u64 > total || rel >= 8 {
                return Ok(false);
            }
            let bits = (sz as u64 * 8).min(64);
            let lane = if bits == 64 {
                mask
            } else {
                (mask >> (rel * 8)) & ((1u64 << bits) - 1)
            };
            let full = if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            if lane == 0 {
                pieces.push((k, sz as i32, None));
            } else if lane != full {
                return Ok(false);
            }
            covered |= full << (rel * 8);
        }
        // Bytes outside every local must be cleared (padding) or kept.
        if pieces.is_empty() || (mask & !covered) != 0 && (mask | covered) != u64::MAX {
            return Ok(false);
        }
        self.emit_stack_lanes(out, pieces)
    }

    /// Writes the byte lanes `pieces` (`None` is zero) of stack varnode
    /// `out` to the scalar stack locals they cover. Returns `Ok(false)`
    /// when a lane covers no scalar local exactly.
    fn emit_stack_lanes(
        &mut self,
        out: VarnodeId,
        pieces: Vec<(u64, i32, Option<Lane>)>,
    ) -> R<bool> {
        let start = self.f.vn(out).get_offset();
        let total = u64::from(self.f.vn(out).get_size() as u32);
        // Check that every non-self-copy piece matches a typed scalar stack slot
        // (or is a constant 0 writing padding between scalar slots).
        let is_self_copy = |t: &Self, off: u64, sz: i32, vn: VarnodeId| -> bool {
            let rel = off.wrapping_sub(start);
            if t.space(vn) == "stack"
                && t.f.vn(vn).get_offset() == off
                && t.f.vn(vn).get_size() == sz
            {
                return true;
            }
            if let Some(dop) = t.def(vn)
                && dop.code() == OpCode::Subpiece
                && t.space(dop.get_in(0)) == "stack"
                && t.f.vn(dop.get_in(0)).get_offset() == start
                && t.constant(dop.get_in(1)) == Some(rel)
            {
                return true;
            }
            false
        };
        let mut writes: Vec<(u64, Ty, Option<Lane>)> = Vec::new();
        for (off, sz, vn) in pieces {
            if let Some(Lane::Value(vn)) = vn
                && is_self_copy(self, off, sz, vn)
            {
                continue;
            }
            if let Some(ty) = self.stack_types.get(&off).cloned()
                && self.size_of(&ty) == i64::from(sz)
            {
                writes.push((off, ty, vn));
            } else if match vn {
                None => true,
                Some(Lane::Value(vn)) => self.is_zero(vn),
                Some(Lane::Const(_)) => false,
            } && !self.stack_types.iter().any(|(&k, t)| {
                let ks = self.size_of(t) as u64;
                off < k.wrapping_add(ks) && k < off.wrapping_add(sz as u64)
            }) {
                // Zeroing padding bytes next to a narrow scalar local.
                continue;
            } else {
                return Ok(false);
            }
        }
        // Also ensure at least one known scalar slot lies within [start, start+total).
        let has_slot = self
            .stack_types
            .keys()
            .any(|&k| k.wrapping_sub(start) < total);
        if !has_slot {
            return Ok(false);
        }
        for (_, ty, vn) in &writes {
            // A constant lane is only written to a number.
            if !matches!(vn, Some(Lane::Value(_)))
                && !matches!(ty, Ty::Primitive(k) if (kind::BOOLEAN..=kind::R8).contains(k))
            {
                return Ok(false);
            }
        }
        for (off, ty, vn) in writes {
            let local = self.stack_local(off, Some(&ty))?;
            let c = match vn {
                Some(Lane::Value(vn)) => {
                    self.load(vn, Some(&ty))?;
                    None
                }
                Some(Lane::Const(c)) => Some(c),
                None => Some(0),
            };
            match c {
                Some(c) if ty == Ty::Primitive(kind::R4) => {
                    self.asm.ldc_r4(f32::from_bits(c as u32));
                }
                Some(c) if ty == Ty::Primitive(kind::R8) => self.asm.ldc_r8(f64::from_bits(c)),
                Some(c) if self.size_of(&ty) == 8 => self.asm.ldc_i8(c as i64),
                Some(c) => self.asm.ldc_i4(c as u32 as i32),
                None => {}
            }
            self.asm.stloc(local);
        }
        Ok(true)
    }

    fn is_signed_int(&self, ty: &Ty) -> bool {
        let prim = match ty {
            Ty::Primitive(k) => Some(*k),
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } => self
                .rt
                .metadata
                .type_def(*def)
                .filter(|d| d.is_enum())
                .and_then(|d| match self.rt.registration.ty(d.element_type) {
                    Ty::Primitive(k) => Some(k),
                    _ => None,
                }),
            _ => None,
        };
        !matches!(
            prim,
            Some(kind::BOOLEAN | kind::U1 | kind::CHAR | kind::U2 | kind::U4 | kind::U8 | kind::U)
        )
    }

    pub(super) fn emit_branchind(
        &mut self,
        o: OpId,
        block: i32,
        successors: &HashMap<i32, Vec<i32>>,
        forced: bool,
    ) -> R<()> {
        let outs = successors.get(&block).cloned().unwrap_or_default();
        if self.has_edge_place_loads(block)
            || self.has_edge_stack_stores(block)
            || self.block_end_counter_steps.contains_key(&block)
        {
            self.spill();
        }
        self.emit_block_end_counter_steps(block);
        if forced || outs.len() == 1 {
            let next = *outs.first().ok_or("indirect branch")?;
            self.emit_jump(block, next)?;
            return Ok(());
        }
        let op = self.op(o);
        let jt_id = self
            .f
            .find_jump_table(o)
            .ok_or("an indirect branch without a jump table")?;
        let jt = self.f.jump_table(jt_id);
        if !jt.is_recovered() || !jt.is_labelled() || jt.is_partial() {
            fail!("an incomplete jump table");
        }
        let parent = op.get_parent().ok_or("indirect branch block")?;
        let fb = self.f.block(parent);
        if fb.size_out() as usize != outs.len() {
            fail!("jump table edges do not match block successors");
        }
        let mut switch_var = op.get_in(0);
        let mut size = self.f.vn(switch_var).get_size();
        if !matches!(size, 1 | 2 | 4 | 8) {
            fail!("a jump table on an unsupported value size");
        }
        // Ghidra's sentinel for folded default guards (`jumptable::NO_LABEL`).
        const NO_LABEL: u64 = 0xBAD1ABE1BAD1ABE1;
        // Unwrap 8-byte zero/sign-extension of a 4-byte switch variable when
        // every case label fits in the 4-byte source range, so CIL `switch`
        // can dispatch directly on the 32-bit value.
        if size == 8 {
            let mut cur = switch_var;
            for _ in 0..4 {
                match self.def(cur) {
                    Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => {
                        cur = d.get_in(0);
                    }
                    Some(d)
                        if matches!(d.code(), OpCode::IntZext | OpCode::IntSext)
                            && self.f.vn(d.get_in(0)).get_size() == 4 =>
                    {
                        let zext = d.code() == OpCode::IntZext;
                        let fits = jt.block2addr.iter().all(|pair| {
                            let idx = pair.address_index;
                            if idx < 0 || (idx as usize) >= jt.label.len() {
                                return false;
                            }
                            let raw = jt.get_label_by_index(idx);
                            if raw == NO_LABEL {
                                return true;
                            }
                            if zext {
                                raw <= u64::from(u32::MAX)
                            } else {
                                (raw as i64) == i64::from(raw as i32)
                            }
                        });
                        if fits {
                            switch_var = d.get_in(0);
                            size = 4;
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        let var_ty = self.ty(switch_var)?;
        let want = var_ty
            .clone()
            .filter(|t| !is_ref(t) && !self.is_struct(t) && self.size_of(t) == i64::from(size))
            .unwrap_or_else(|| int_ty(size));
        let signed = self.is_signed_int(&want);
        let decode_label = |raw: u64| -> i64 {
            match size {
                1 => {
                    if signed {
                        raw as u8 as i8 as i64
                    } else {
                        raw as u8 as i64
                    }
                }
                2 => {
                    if signed {
                        raw as u16 as i16 as i64
                    } else {
                        raw as u16 as i64
                    }
                }
                4 => {
                    if signed {
                        raw as u32 as i32 as i64
                    } else {
                        raw as u32 as i64
                    }
                }
                _ => raw as i64,
            }
        };
        let mut default_block: Option<i32> = None;
        for pos in 0..fb.size_out() {
            if fb.is_default_branch(pos) {
                default_block = Some(outs[pos as usize]);
                break;
            }
        }
        if default_block.is_none() && jt.get_default_block() >= 0 {
            let d = jt.get_default_block() as usize;
            if d < outs.len() {
                default_block = Some(outs[d]);
            }
        }
        let mut cases: std::collections::BTreeMap<i64, i32> = std::collections::BTreeMap::new();
        let mut seen_pos: HashSet<i32> = HashSet::default();
        for pair in &jt.block2addr {
            let pos = pair.block_position;
            if pos < 0 || (pos as usize) >= outs.len() {
                fail!("jump table edge out of range");
            }
            seen_pos.insert(pos);
            let target = outs[pos as usize];
            let idx = pair.address_index;
            if idx < 0 || (idx as usize) >= jt.label.len() {
                fail!("jump table label out of range");
            }
            let raw = jt.get_label_by_index(idx);
            if raw == NO_LABEL {
                default_block.get_or_insert(target);
                continue;
            }
            let val = decode_label(raw);
            if let Some(&prev) = cases.get(&val)
                && prev != target
            {
                fail!("conflicting jump table case");
            }
            cases.insert(val, target);
        }
        if default_block.is_none() {
            let unlabelled: Vec<i32> = (0..fb.size_out())
                .filter(|p| !seen_pos.contains(p))
                .map(|p| outs[p as usize])
                .collect();
            if unlabelled.len() == 1 {
                default_block = Some(unlabelled[0]);
            } else if unlabelled.len() > 1 {
                fail!("a jump table with multiple unlabelled edges");
            }
        }
        if cases.is_empty() {
            let Some(def) = default_block else {
                fail!("an empty jump table");
            };
            self.emit_jump(block, def)?;
            return Ok(());
        }
        let default_target = default_block.unwrap_or_else(|| *cases.values().next().unwrap());
        let mut trampolines = Vec::new();
        let default_label = self.branch_label(block, default_target, &mut trampolines);
        let (&min_val, _) = cases.iter().next().unwrap();
        let (&max_val, _) = cases.iter().next_back().unwrap();
        let span = (max_val as i128 - min_val as i128) as u128;
        let max_dense = (cases.len() as u128)
            .saturating_mul(4)
            .saturating_add(16)
            .min(4096);
        if size <= 4 && min_val >= 0 && (max_val as u128) <= max_dense {
            let len = (max_val as usize) + 1;
            let mut table = vec![default_label; len];
            for (&val, &target) in &cases {
                table[val as usize] = self.branch_label(block, target, &mut trampolines);
            }
            self.load(switch_var, Some(&want))?;
            self.asm.switch(&table);
            self.emit_jump(block, default_target)?;
        } else if size <= 4 && span <= max_dense {
            let len = (span as usize) + 1;
            let mut table = vec![default_label; len];
            for (&val, &target) in &cases {
                table[(val - min_val) as usize] =
                    self.branch_label(block, target, &mut trampolines);
            }
            self.load(switch_var, Some(&want))?;
            if min_val != 0 {
                self.asm.ldc_i4(min_val as i32);
                self.asm.binary(0x59); // sub
            }
            self.asm.switch(&table);
            self.emit_jump(block, default_target)?;
        } else {
            let tmp = self.temp(&want);
            self.load(switch_var, Some(&want))?;
            self.asm.stloc(tmp);
            for (&val, &target) in &cases {
                if target == default_target {
                    continue;
                }
                let lbl = self.branch_label(block, target, &mut trampolines);
                self.asm.ldloc(tmp);
                if size == 8 {
                    self.asm.ldc_i8(val);
                } else {
                    self.asm.ldc_i4(val as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brtrue(lbl);
            }
            self.emit_jump(block, default_target)?;
        }
        self.emit_trampolines(&trampolines)?;
        Ok(())
    }
}

/// One lane of a packed stack write: a value, or a constant.
#[derive(Clone, Copy)]
pub(super) enum Lane {
    Value(VarnodeId),
    Const(u64),
}
