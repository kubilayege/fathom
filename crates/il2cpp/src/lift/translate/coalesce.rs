//! Non-settable / read-only struct helpers, layout padding elision, whole-struct
//! zeroing, and multi-op struct write coalescing.

use super::parts::Part;
use super::*;

/// A multi-op write to a non-settable struct coalesced into one whole-struct
/// assignment (`default`, copy, or constructor fill).
#[derive(Clone, Debug)]
pub(super) struct CoalescedWrite {
    pub(super) place: Place,
    pub(super) ty: Ty,
    pub(super) kind: CoalescedKind,
}

#[derive(Clone, Debug)]
pub(super) enum CoalescedKind {
    Default,
    Copy(Place),
    Fields(Vec<Part>),
}

/// `(src, dst, slot start)` to the struct's type and, for each merge in `dst`
/// into the slot, the merge, its output and the value from `src`.
type EdgeGroups =
    std::collections::BTreeMap<(i32, i32, u64), (Ty, Vec<(OpId, VarnodeId, VarnodeId)>)>;

impl Translator<'_, '_, '_, '_> {
    /// Whether `p` is `this` (`ldarg.0`) of type `ty` inside `ty`'s own
    /// instance constructor.
    pub(super) fn is_ctor_this(&self, p: &Place, ty: &Ty) -> bool {
        self.sig.constructor
            && matches!(p, Place::Pointee { arg: 0, .. })
            && self.rt.layouts.def_of(ty) == Some(self.owner)
    }

    /// The non-settable struct at address `a` whose size equals `size`,
    /// walking through first-field nested structs if needed.
    pub(super) fn nonsettable_struct_at(&mut self, a: &Addr, size: i64) -> R<Option<(Place, Ty)>> {
        self.nonsettable_struct_at_inner(a, size, false)
    }

    /// Like [`Self::nonsettable_struct_at`], but skips `this` inside its own
    /// constructor so writes descend to `this`'s fields rather than building a
    /// local struct copy.
    pub(super) fn nonsettable_struct_at_inner(
        &mut self,
        a: &Addr,
        size: i64,
        skip_ctor_this: bool,
    ) -> R<Option<(Place, Ty)>> {
        let Some(mut cur) = self.place_at_any(a.clone())? else {
            return Ok(None);
        };
        for _ in 0..8 {
            let Some(ty) = self.place_ty(&cur) else {
                return Ok(None);
            };
            if self.is_struct(&ty)
                && self.size_of(&ty) == size
                && !self.fields_settable(&ty)
                && !(skip_ctor_this && self.is_ctor_this(&cur, &ty))
            {
                return Ok(Some((cur, ty)));
            }
            let Some((def, fields)) = self.struct_fields(&ty) else {
                return Ok(None);
            };
            let Some((first, _, fty)) = fields.into_iter().find(|f| f.1 == 0) else {
                return Ok(None);
            };
            cur = Place::Inner {
                outer: Box::new(cur),
                owner: def,
                field: first,
                owner_ty: ty,
                ty: fty,
            };
        }
        Ok(None)
    }

    /// An enclosing non-settable struct that starts at `p` and has size
    /// `size` (a single-field read-only struct like `DateTime` or
    /// `CancellationToken`).
    pub(super) fn nonsettable_enclosing_struct(
        &self,
        p: &Place,
        size: i64,
        skip_ctor_this: bool,
    ) -> Option<(Place, Ty)> {
        let mut cur = p;
        let mut found = None;
        while let Place::Inner {
            outer,
            field,
            owner_ty,
            ..
        } = cur
        {
            let (_, fields) = self.struct_fields(owner_ty)?;
            let is_at_zero = fields.iter().any(|&(f, off, _)| f == *field && off == 0);
            if !is_at_zero {
                break;
            }
            if self.is_struct(owner_ty)
                && self.size_of(owner_ty) == size
                && !self.fields_settable(owner_ty)
                && !(skip_ctor_this && self.is_ctor_this(outer, owner_ty))
            {
                found = Some(((**outer).clone(), owner_ty.clone()));
            }
            cur = outer;
        }
        found
    }

    /// Stores `default(ty)` into `p` using `initobj`.
    pub(super) fn store_default(&mut self, p: &Place, ty: &Ty) -> R<()> {
        if let Place::Slot { start, .. } = p {
            return self.zero_slot(*start, ty);
        }
        self.store_place(p, |t| {
            t.load_default(ty);
            Ok(())
        })
    }

    /// Pushes `default(ty)`.
    pub(super) fn load_default(&mut self, ty: &Ty) {
        let l = self.temp(ty);
        self.asm.ldloca(l);
        let token = self.e.type_def_or_ref(ty);
        self.asm.initobj(token);
        self.asm.ldloc(l);
    }

    /// Whether this assembly can set every field of struct `ty`.
    pub(super) fn fields_settable(&self, ty: &Ty) -> bool {
        let probe = Place::Local {
            local: u16::MAX,
            ty: ty.clone(),
        };
        let Some(leaves) = self.leaves(probe, ty) else {
            return false;
        };
        leaves.iter().all(|(_, place, _)| {
            let mut current = place;
            while let Place::Inner {
                owner,
                field,
                outer,
                ..
            } = current
            {
                let index = self
                    .rt
                    .metadata
                    .type_def(*owner)
                    .map_or(0, |d| d.field_start)
                    + field;
                let read_only =
                    self.rt.metadata.field(index).is_none_or(|f| {
                        self.rt.registration.type_use(f.type_index).attrs & 0x20 != 0
                    });
                let own = self.e.layout.fields[index as usize].0 == self.e.image;
                if !self.field_visible(*owner, *field) || (read_only && !own) {
                    return false;
                }
                current = outer;
            }
            true
        })
    }

    fn struct_leaf_ranges(&self, ty: &Ty) -> Option<(i64, Vec<(i64, i64)>)> {
        if !self.is_struct(ty) || self.is_empty_struct(ty) {
            return None;
        }
        let probe = Place::Local {
            local: u16::MAX,
            ty: ty.clone(),
        };
        let leaves = self.leaves(probe, ty)?;
        let ranges = leaves
            .iter()
            .map(|(off, _, fty)| (*off, self.size_of(fty)))
            .collect();
        Some((self.size_of(ty), ranges))
    }

    /// Returns `(rel_offset, total_size, field_ranges)` for an address within
    /// a known struct or object layout, where every field occupies
    /// `[fstart, fstart + fsize)` inside `0..total_size`.
    fn layout_bounds_and_fields(&mut self, a: &Addr) -> R<Option<(i64, i64, Vec<(i64, i64)>)>> {
        match &a.base {
            Base::Object(obj) => {
                let Some(raw_ty) = self.ty(*obj)? else {
                    return Ok(None);
                };
                let ty = self.generic_param_constraint(&raw_ty).unwrap_or(raw_ty);
                if let Ty::SzArray(elem) = &ty {
                    let elem_size = self.element_size(elem);
                    if elem_size <= 0 || a.offset < self.layout.array_elements {
                        return Ok(None);
                    }
                    if let Some((_, scale)) = a.index
                        && scale != elem_size
                    {
                        return Ok(None);
                    }
                    let Some((total, ranges)) = self.struct_leaf_ranges(elem) else {
                        return Ok(None);
                    };
                    let rest = (a.offset - self.layout.array_elements) % elem_size;
                    return Ok(Some((rest, total, ranges)));
                }
                if a.index.is_some() || a.offset < self.layout.object_header {
                    return Ok(None);
                }
                // Inside a struct-typed field of the object: all internal and
                // tail padding of that struct belongs to the struct.
                if let Some((_, _, _, fty, start)) = self.containing_field(&ty, a.offset)
                    && let Some((total, ranges)) = self.struct_leaf_ranges(&fty)
                {
                    return Ok(Some((a.offset - start, total, ranges)));
                }
                let Some(def) = self.rt.layouts.def_of(&ty) else {
                    return Ok(None);
                };
                let Some(d) = self.rt.metadata.type_def(def) else {
                    return Ok(None);
                };
                // Interfaces and value-types-as-object do not have a fixed
                // class field layout.
                if d.flags & 0x20 != 0 || d.is_value_type() {
                    return Ok(None);
                }
                let Some(own_layout) = self.rt.layouts.of(&ty) else {
                    return Ok(None);
                };
                let mut ranges = Vec::new();
                let mut max_end = self.layout.object_header;
                let mut cur = Some(ty.clone());
                for _ in 0..32 {
                    let Some(cty) = cur else { break };
                    let Some(layout) = self.rt.layouts.of(&cty) else {
                        return Ok(None);
                    };
                    for &(_, off, ref fty) in &layout.fields {
                        let base_off = i64::from(off);
                        if self.is_struct(fty) {
                            let probe = Place::Local {
                                local: u16::MAX,
                                ty: fty.clone(),
                            };
                            let Some(leaves) = self.leaves(probe, fty) else {
                                return Ok(None);
                            };
                            for (loff, _, lty) in leaves {
                                let sz = self.size_of(&lty);
                                ranges.push((base_off + loff, sz));
                                max_end = max_end.max(base_off + loff + sz);
                            }
                            max_end = max_end.max(base_off + self.size_of(fty));
                        } else {
                            let sz = self.size_of(fty);
                            ranges.push((base_off, sz));
                            max_end = max_end.max(base_off + sz);
                        }
                    }
                    cur = self.rt.layouts.parent(&cty);
                }
                // A sealed class owns its tail padding; for a non-sealed class
                // only interior padding before the last field is guaranteed
                // not to hold a derived class's fields under C++ layout.
                let sealed = d.flags & 0x100 != 0;
                let total = if sealed {
                    i64::from(own_layout.size)
                } else {
                    max_end.min(i64::from(own_layout.size))
                };
                Ok(Some((a.offset, total, ranges)))
            }
            Base::Stack(slot) => {
                if a.index.is_some() {
                    return Ok(None);
                }
                let at = slot.wrapping_add(a.offset as u64);
                if (at as i64) >= 0 {
                    if let Some((arg, rel)) = self.stack_param_at(at) {
                        let p = &self.sig.params[usize::from(arg)];
                        if !p.ty.by_ref
                            && self.rt.arch.pass(&p.slot) != abi::Pass::Indirect
                            && let Some((total, ranges)) = self.struct_leaf_ranges(&p.ty.ty)
                        {
                            return Ok(Some((rel as i64, total, ranges)));
                        }
                    }
                    return Ok(None);
                }
                let Some((start, ty)) = self.struct_slot_at(at) else {
                    return Ok(None);
                };
                let Some((total, ranges)) = self.struct_leaf_ranges(&ty) else {
                    return Ok(None);
                };
                let rel = at.wrapping_sub(start) as i64;
                Ok(Some((rel, total, ranges)))
            }
            Base::ArgPointee(arg) => {
                if a.index.is_some() || a.offset < 0 {
                    return Ok(None);
                }
                let ty = self.sig.params[usize::from(*arg)].ty.ty.clone();
                let Some((total, ranges)) = self.struct_leaf_ranges(&ty) else {
                    return Ok(None);
                };
                Ok(Some((a.offset, total, ranges)))
            }
            Base::Result => {
                if a.index.is_some() || a.offset < 0 {
                    return Ok(None);
                }
                let ty = self.sig.ret.ty.clone();
                let Some((total, ranges)) = self.struct_leaf_ranges(&ty) else {
                    return Ok(None);
                };
                Ok(Some((a.offset, total, ranges)))
            }
            Base::Statics(ty) => {
                if a.index.is_some() || a.offset < 0 {
                    return Ok(None);
                }
                let Some((_, _, _, fty, start)) = self.containing_static(ty, a.offset) else {
                    return Ok(None);
                };
                let Some((total, ranges)) = self.struct_leaf_ranges(&fty) else {
                    return Ok(None);
                };
                Ok(Some((a.offset - start, total, ranges)))
            }
            _ => Ok(None),
        }
    }

    /// Whether `[a, a + size)` lies purely within padding bytes of an object
    /// or struct (inside its layout, overlapping no field).
    pub(super) fn is_padding(&mut self, a: &Addr, size: i64) -> R<bool> {
        if size <= 0 {
            return Ok(false);
        }
        let Some((rel, total_size, field_ranges)) = self.layout_bounds_and_fields(a)? else {
            return Ok(false);
        };
        if rel < 0 || rel + size > total_size {
            return Ok(false);
        }
        Ok(!field_ranges
            .iter()
            .any(|&(fstart, fsize)| rel < fstart + fsize && fstart < rel + size))
    }

    /// Whether `[a, a + size)` lies inside a known object/struct layout,
    /// contains at least one complete field, and does not partially straddle
    /// any field (e.g. a wide load/store starting in padding before a field).
    pub(super) fn has_field_inside(&mut self, a: &Addr, size: i64) -> R<bool> {
        if size <= 1 {
            return Ok(false);
        }
        let Some((rel, total_size, field_ranges)) = self.layout_bounds_and_fields(a)? else {
            return Ok(false);
        };
        if rel < 0 || rel + size > total_size {
            return Ok(false);
        }
        let mut any = false;
        for &(fstart, fsize) in &field_ranges {
            if rel < fstart + fsize && fstart < rel + size {
                if fstart < rel || fstart + fsize > rel + size {
                    return Ok(false);
                }
                any = true;
            }
        }
        Ok(any)
    }

    /// Whether `v` carries only zero or padding bytes (safe to discard when
    /// stored into layout padding during a struct copy).
    pub(super) fn is_padding_value(&mut self, v: VarnodeId) -> R<bool> {
        let size = i64::from(self.f.vn(v).get_size());
        self.is_padding_slice(v, 0, size, 0)
    }

    fn is_padding_slice(&mut self, v: VarnodeId, offset: i64, size: i64, depth: usize) -> R<bool> {
        if size <= 0 || offset < 0 || depth > 8 {
            return Ok(false);
        }
        let width = i64::from(self.f.vn(v).get_size());
        if offset + size > width {
            return Ok(false);
        }
        if self.is_zero(v) {
            return Ok(true);
        }
        if let Some(StackParam::Part { arg, rel }) = self.stack_param_of(v)? {
            let a = Addr {
                base: Base::ArgPointee(arg),
                offset: rel as i64 + offset,
                index: None,
            };
            if self.is_padding(&a, size)? {
                return Ok(true);
            }
        }
        if self.space(v) == "stack"
            && let Some((start, _)) = self.struct_slot_for_vn(v)
        {
            let rel = self.f.vn(v).get_offset().wrapping_sub(start) as i64 + offset;
            let a = Addr {
                base: Base::Stack(start),
                offset: rel,
                index: None,
            };
            if self.is_padding(&a, size)? {
                return Ok(true);
            }
        }
        match self.sem(v)? {
            Sem::Ignore => return Ok(true),
            Sem::Wide(a) => {
                let at = Addr {
                    offset: a.offset + offset,
                    ..a
                };
                return self.is_padding(&at, size);
            }
            Sem::Value => {
                if let Some(st) = self.struct_value(v)?
                    && let Some((total, ranges)) = self.struct_leaf_ranges(&st)
                    && offset + size <= total
                    && !ranges
                        .iter()
                        .any(|&(fs, fsz)| offset < fs + fsz && fs < offset + size)
                {
                    return Ok(true);
                }
            }
            _ => {}
        }
        let Some(op) = self.def(v) else {
            return Ok(false);
        };
        match op.code() {
            OpCode::Copy | OpCode::Cast => {
                self.is_padding_slice(op.get_in(0), offset, size, depth + 1)
            }
            OpCode::Indirect if !self.f.vn(op.get_in(0)).is_constant() => {
                self.is_padding_slice(op.get_in(0), offset, size, depth + 1)
            }
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => self.is_padding_slice(op.get_in(0), offset + c as i64, size, depth + 1),
                None => Ok(false),
            },
            OpCode::IntRight | OpCode::IntSright => match self.constant(op.get_in(1)) {
                Some(bits) if bits % 8 == 0 => {
                    let k = bits as i64 / 8;
                    let src = op.get_in(0);
                    let in_w = i64::from(self.f.vn(src).get_size());
                    if offset + k >= in_w {
                        Ok(op.code() == OpCode::IntRight)
                    } else if offset + k + size <= in_w {
                        self.is_padding_slice(src, offset + k, size, depth + 1)
                    } else if op.code() == OpCode::IntRight {
                        self.is_padding_slice(src, offset + k, in_w - (offset + k), depth + 1)
                    } else {
                        Ok(false)
                    }
                }
                _ => Ok(false),
            },
            OpCode::IntZext => {
                let src = op.get_in(0);
                let in_w = i64::from(self.f.vn(src).get_size());
                if offset >= in_w {
                    Ok(true)
                } else if offset + size <= in_w {
                    self.is_padding_slice(src, offset, size, depth + 1)
                } else {
                    self.is_padding_slice(src, offset, in_w - offset, depth + 1)
                }
            }
            OpCode::Piece => {
                let hi = op.get_in(0);
                let lo = op.get_in(1);
                let lo_w = i64::from(self.f.vn(lo).get_size());
                if offset + size <= lo_w {
                    self.is_padding_slice(lo, offset, size, depth + 1)
                } else if offset >= lo_w {
                    self.is_padding_slice(hi, offset - lo_w, size, depth + 1)
                } else {
                    Ok(self.is_padding_slice(lo, offset, lo_w - offset, depth + 1)?
                        && self.is_padding_slice(hi, 0, offset + size - lo_w, depth + 1)?)
                }
            }
            OpCode::Multiequal if op.num_input() > 0 => {
                for i in 0..op.num_input() {
                    if !self.is_padding_slice(op.get_in(i), offset, size, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Whether `v` is zero: a constant, or bytes put together from zeros.
    pub(super) fn is_zero(&self, v: VarnodeId) -> bool {
        let n = self.f.vn(v);
        if n.is_constant() {
            return n.get_offset() == 0;
        }
        match self.def(v) {
            Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::IntZext) => {
                self.is_zero(op.get_in(0))
            }
            Some(op) if op.code() == OpCode::Piece => {
                self.is_zero(op.get_in(0)) && self.is_zero(op.get_in(1))
            }
            _ => false,
        }
    }

    /// Finds runs of writes in one block that zero every field of a struct
    /// kept on the stack with nothing reading it or calling out between
    /// them (C# `x = default`), for [`Self::zeroings`].
    pub(super) fn find_zeroings(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) {
        let mut seen: HashSet<(u64, Ty)> = HashSet::default();
        let mut slots: Vec<(u64, Ty)> = Vec::new();
        for (&s, t) in &self.struct_slots {
            if seen.insert((s, t.clone())) {
                slots.push((s, t.clone()));
            }
        }
        for (s, t) in self.vn_struct_slots.values() {
            if seen.insert((*s, t.clone())) {
                slots.push((*s, t.clone()));
            }
        }
        for (start, ty) in slots {
            let probe = Place::Local {
                local: u16::MAX,
                ty: ty.clone(),
            };
            let Some(leaves) = self.leaves(probe, &ty) else {
                continue;
            };
            if leaves.is_empty() {
                continue;
            }
            let size = self.size_of(&ty) as u64;
            // Whether the stack bytes of `v` overlap the struct's.
            let inside = |t: &Self, v: VarnodeId| {
                let n = t.f.vn(v);
                let from = n.get_offset() as i64;
                let to = from.wrapping_add(i64::from(n.get_size()));
                let s = start as i64;
                let end = s.wrapping_add(size as i64);
                t.space(v) == "stack" && from < end && to > s
            };
            for &b in order {
                let mut run: Vec<OpId> = Vec::new();
                let mut covered = vec![false; size as usize];
                for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = self.op(o);
                    let writes_here = op.get_out().filter(|&v| {
                        inside(self, v)
                            && self
                                .struct_slot_for_vn(v)
                                .as_ref()
                                .is_some_and(|(s, t)| *s == start && *t == ty)
                    });
                    let zero = match (writes_here, op.code()) {
                        (Some(_), OpCode::Copy) => self.is_zero(op.get_in(0)),
                        (Some(_), OpCode::Piece) => {
                            self.is_zero(op.get_in(0)) && self.is_zero(op.get_in(1))
                        }
                        _ => false,
                    };
                    if let (Some(v), true) = (writes_here, zero) {
                        let n = self.f.vn(v);
                        let from = n.get_offset().wrapping_sub(start);
                        for k in 0..n.get_size() as u64 {
                            if let Some(c) = covered.get_mut((from + k) as usize) {
                                *c = true;
                            }
                        }
                        run.push(o);
                        let whole = leaves.iter().all(|(offset, _, t)| {
                            (0..self.size_of(t)).all(|k| covered[(offset + k) as usize])
                        });
                        if whole {
                            for (i, &r) in run.iter().enumerate() {
                                self.zeroings
                                    .insert(r, (i == 0).then(|| (start, ty.clone())));
                            }
                            run.clear();
                            covered.iter_mut().for_each(|c| *c = false);
                        }
                        continue;
                    }
                    // Anything that may read the struct ends a run.
                    let reads = (0..op.num_input()).any(|i| inside(self, op.get_in(i)));
                    let writes_overlap = op.get_out().is_some_and(|v| inside(self, v));
                    let touches = writes_overlap
                        || reads
                        || matches!(
                            op.code(),
                            OpCode::Call
                                | OpCode::Callind
                                | OpCode::Callother
                                | OpCode::Load
                                | OpCode::Store
                        );
                    if touches && !run.is_empty() {
                        run.clear();
                        covered.iter_mut().for_each(|c| *c = false);
                    }
                }
            }
        }
    }

    /// Whether `op` is a pure Ghidra SSA view slice or reassembly of the exact
    /// same stack bytes (`stack[a+c]:k = Subpiece stack[a]:n, #c` or
    /// `stack[a]:(n1+n2) = Piece stack[a+n2]:n1, stack[a]:n2`).
    pub(super) fn is_stack_self_view(&self, op: &PcodeOp) -> bool {
        let Some(out) = op.get_out() else {
            return false;
        };
        if self.space(out) != "stack" {
            return false;
        }
        let out_off = self.f.vn(out).get_offset();
        match op.code() {
            OpCode::Subpiece => {
                let src = op.get_in(0);
                self.space(src) == "stack"
                    && self
                        .constant(op.get_in(1))
                        .is_some_and(|c| out_off == self.f.vn(src).get_offset().wrapping_add(c))
            }
            OpCode::Piece => {
                let high = op.get_in(0);
                let low = op.get_in(1);
                self.space(high) == "stack"
                    && self.space(low) == "stack"
                    && self.f.vn(low).get_offset() == out_off
                    && self.f.vn(high).get_offset()
                        == out_off.wrapping_add(self.f.vn(low).get_size() as u64)
            }
            _ => false,
        }
    }

    /// Sets the struct of type `ty` kept on the stack at `start` to `default`.
    pub(super) fn zero_slot(&mut self, start: u64, ty: &Ty) -> R<()> {
        let l = self.struct_slot_local(start, ty);
        self.asm.ldloca(l);
        let token = self.e.type_def_or_ref(ty);
        self.asm.initobj(token);
        Ok(())
    }

    pub(super) fn same_vn(&self, a: VarnodeId, b: VarnodeId) -> bool {
        self.root(a) == self.root(b) || (self.key(a).is_some() && self.key(a) == self.key(b))
    }

    pub(super) fn same_place(&self, a: &Place, b: &Place) -> bool {
        match (a, b) {
            (Place::Stack(x), Place::Stack(y)) => x == y,
            (Place::Slot { start: s1, ty: t1 }, Place::Slot { start: s2, ty: t2 }) => {
                s1 == s2 && t1 == t2
            }
            (Place::Value { v: v1, ty: t1 }, Place::Value { v: v2, ty: t2 }) => {
                t1 == t2 && self.same_vn(*v1, *v2)
            }
            (Place::Local { local: l1, ty: t1 }, Place::Local { local: l2, ty: t2 }) => {
                l1 == l2 && t1 == t2
            }
            (Place::Result { ty: t1 }, Place::Result { ty: t2 }) => t1 == t2,
            (
                Place::Field {
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                    object: ob1,
                },
                Place::Field {
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                    object: ob2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2 && self.same_vn(*ob1, *ob2),
            (
                Place::Static {
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                },
                Place::Static {
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2,
            (Place::Pointee { arg: a1, ty: t1 }, Place::Pointee { arg: a2, ty: t2 }) => {
                a1 == a2 && t1 == t2
            }
            (
                Place::Inner {
                    outer: out1,
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                },
                Place::Inner {
                    outer: out2,
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2 && self.same_place(out1, out2),
            (
                Place::Element {
                    array: a1,
                    index: i1,
                    constant: c1,
                    element: e1,
                },
                Place::Element {
                    array: a2,
                    index: i2,
                    constant: c2,
                    element: e2,
                },
            ) => {
                c1 == c2
                    && e1 == e2
                    && self.same_vn(*a1, *a2)
                    && match (i1, i2) {
                        (None, None) => true,
                        (Some(Index::Counter(x)), Some(Index::Counter(y))) => x == y,
                        (Some(Index::Value(x)), Some(Index::Value(y))) => self.same_vn(*x, *y),
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    pub(super) fn place_stack_range(&self, p: &Place) -> Option<(i64, i64)> {
        let (root, off, size) = self.place_within(p)?;
        let Place::Slot { start, .. } = root else {
            return None;
        };
        let at = (*start as i64).wrapping_add(off);
        Some((at, at.wrapping_add(size)))
    }

    /// The struct or variable `p` is part of, where in it `p` starts, and
    /// how many bytes `p` has.
    fn place_within<'p>(&self, p: &'p Place) -> Option<(&'p Place, i64, i64)> {
        let mut off = 0i64;
        let mut leaf_ty: Option<&Ty> = None;
        let mut cur = p;
        while let Place::Inner {
            outer,
            field,
            owner_ty,
            ty,
            ..
        } = cur
        {
            leaf_ty.get_or_insert(ty);
            let (_, fields) = self.struct_fields(owner_ty)?;
            let (_, fo, _) = fields.into_iter().find(|(i, _, _)| i == field)?;
            off = off.wrapping_add(fo);
            cur = outer;
        }
        let ty = match (leaf_ty, cur) {
            (Some(ty), _) | (None, Place::Slot { ty, .. } | Place::Pointee { ty, .. }) => ty,
            _ => return None,
        };
        Some((cur, off, self.size_of(ty)))
    }

    /// Enclosing non-settable struct places covering `[addr, addr + size)`,
    /// ordered from outermost to innermost: `(place, struct_ty, rel_offset)`.
    fn nonsettable_struct_ancestors(&mut self, addr: &Addr, size: i64) -> R<Vec<(Place, Ty, i64)>> {
        if size <= 0 {
            return Ok(Vec::new());
        }
        let root: Option<(Place, Ty, i64)> = match &addr.base {
            Base::Stack(slot) if addr.index.is_none() => {
                let at = slot.wrapping_add(addr.offset as u64);
                if (at as i64) < 0 {
                    self.struct_slot_at(at).map(|(start, ty)| {
                        (
                            Place::Slot {
                                start,
                                ty: ty.clone(),
                            },
                            ty,
                            at.wrapping_sub(start) as i64,
                        )
                    })
                } else {
                    None
                }
            }
            Base::Result if addr.index.is_none() => {
                let ty = self.sig.ret.ty.clone();
                self.is_struct(&ty)
                    .then(|| (Place::Result { ty: ty.clone() }, ty, addr.offset))
            }
            Base::ArgPointee(a) if addr.index.is_none() => {
                let ty = self.sig.params[usize::from(*a)].ty.ty.clone();
                self.is_struct(&ty).then(|| {
                    (
                        Place::Pointee {
                            arg: *a,
                            ty: ty.clone(),
                        },
                        ty,
                        addr.offset,
                    )
                })
            }
            Base::Object(o) => {
                let Some(raw_ty) = self.ty(*o)? else {
                    return Ok(Vec::new());
                };
                let ty = self.generic_param_constraint(&raw_ty).unwrap_or(raw_ty);
                match &ty {
                    Ty::SzArray(element)
                        if addr.offset >= self.layout.array_elements
                            || matches!(addr.index, Some((Index::Counter(_), _))) =>
                    {
                        let arr_elems = self.layout.array_elements;
                        let elem_size = self.element_size(element);
                        let (index, scale) = match addr.index {
                            Some((i, s)) => (Some(i), s),
                            None => (None, elem_size),
                        };
                        if scale == elem_size && elem_size > 0 && self.is_struct(element) {
                            let rest = (addr.offset - arr_elems).rem_euclid(elem_size);
                            let element = (**element).clone();
                            Some((
                                Place::Element {
                                    array: *o,
                                    index,
                                    constant: (addr.offset - arr_elems).div_euclid(elem_size),
                                    element: element.clone(),
                                },
                                element,
                                rest,
                            ))
                        } else {
                            None
                        }
                    }
                    _ if addr.index.is_none() => {
                        let found = self.containing_field(&ty, addr.offset).or_else(|| {
                            self.instance_field(&ty, addr.offset)
                                .map(|(ow, f, oty, fty)| (ow, f, oty, fty, addr.offset))
                        });
                        found.filter(|(_, _, _, fty, _)| self.is_struct(fty)).map(
                            |(owner, field, owner_ty, fty, start)| {
                                (
                                    Place::Field {
                                        owner,
                                        field,
                                        owner_ty,
                                        ty: fty.clone(),
                                        object: *o,
                                    },
                                    fty,
                                    addr.offset - start,
                                )
                            },
                        )
                    }
                    _ => None,
                }
            }
            Base::Statics(ty) if addr.index.is_none() => {
                let found = self.containing_static(ty, addr.offset).or_else(|| {
                    self.static_field(ty, addr.offset)
                        .map(|(ow, f, oty, fty)| (ow, f, oty, fty, addr.offset))
                });
                found.filter(|(_, _, _, fty, _)| self.is_struct(fty)).map(
                    |(owner, field, owner_ty, fty, start)| {
                        (
                            Place::Static {
                                owner,
                                field,
                                owner_ty,
                                ty: fty.clone(),
                            },
                            fty,
                            addr.offset - start,
                        )
                    },
                )
            }
            _ => None,
        };
        let Some((mut cur_place, mut cur_ty, mut cur_rel)) = root else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for _ in 0..8 {
            if !self.is_struct(&cur_ty) {
                break;
            }
            let total = self.size_of(&cur_ty);
            if cur_rel < 0 || cur_rel + size > total {
                break;
            }
            if !self.fields_settable(&cur_ty) {
                out.push((cur_place.clone(), cur_ty.clone(), cur_rel));
            }
            let Some((def, fields)) = self.struct_fields(&cur_ty) else {
                break;
            };
            let next = fields.into_iter().find(|&(_, foff, ref fty)| {
                self.is_struct(fty) && foff <= cur_rel && cur_rel + size <= foff + self.size_of(fty)
            });
            let Some((field, foff, fty)) = next else {
                break;
            };
            cur_place = Place::Inner {
                outer: Box::new(cur_place),
                owner: def,
                field,
                owner_ty: cur_ty,
                ty: fty.clone(),
            };
            cur_ty = fty;
            cur_rel -= foff;
        }
        Ok(out)
    }

    /// Whether every direct field of struct `ty` can be set either directly
    /// (recursively settable / constructible) or via a verified trivial setter.
    pub(super) fn fields_settable_via_setters(&self, ty: &Ty) -> bool {
        let Some((def, fields)) = self.struct_fields(ty) else {
            return false;
        };
        if fields.is_empty() {
            return false;
        }
        let mut any_setter = false;
        for (fi, _, fty) in fields {
            let index = self.rt.metadata.type_def(def).map_or(0, |d| d.field_start) + fi;
            let read_only = self
                .rt
                .metadata
                .field(index)
                .is_none_or(|f| self.rt.registration.type_use(f.type_index).attrs & 0x20 != 0);
            let own = self.e.layout.fields[index as usize].0 == self.e.image;
            let visible = self.field_visible(def, fi);
            if !visible {
                if self.trivial_setter(def, fi, ty).is_none() {
                    return false;
                }
                if self.is_struct(&fty)
                    && !self.fields_settable(&fty)
                    && !self.has_accessible_ctor(&fty)
                {
                    return false;
                }
                any_setter = true;
            } else if read_only && !own {
                return false;
            } else if self.is_struct(&fty)
                && !self.fields_settable(&fty)
                && !self.has_accessible_ctor(&fty)
            {
                return false;
            }
        }
        any_setter
    }

    pub(super) fn has_accessible_ctor(&self, ty: &Ty) -> bool {
        let owner = match ty {
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } => *def,
            _ => return false,
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return false;
        };
        if d.namespace == "System" && d.name == "Nullable`1" {
            return true;
        }
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            if mi != self.method
                && let Some(m) = self.rt.metadata.method(mi)
                && m.name == ".ctor"
                && m.flags & 0x10 == 0
                && m.parameter_count > 0
                && self.accessible(owner, u32::from(m.flags & 7))
            {
                return true;
            }
        }
        false
    }

    /// Byte range `(root_object_vn, start_offset, end_offset)` when `p` is an
    /// instance field (or inner struct inside one) of a heap object.
    fn place_object_range(&mut self, p: &Place) -> R<Option<(VarnodeId, i64, i64)>> {
        let mut cur = p;
        while let Place::Inner { outer, .. } = cur {
            cur = outer;
        }
        let Place::Field {
            owner,
            field,
            owner_ty,
            ty,
            object,
        } = cur
        else {
            return Ok(None);
        };
        let Some(l) = self.rt.layouts.of(owner_ty) else {
            return Ok(None);
        };
        let Some((_, off, _)) = l.fields.iter().find(|(f, _, _)| f == field) else {
            return Ok(None);
        };
        let _ = owner;
        let s = i64::from(*off);
        Ok(Some((*object, s, s + self.size_of(ty))))
    }

    /// Whether a store of `size` bytes at `at` writes a class's field that
    /// cannot be part of `root`: a field of another name, or for what a `ref`
    /// parameter points to, one that neither is such a struct nor holds one.
    fn stores_other_field(&mut self, root: &Place, at: &Addr, size: i64) -> R<bool> {
        if !matches!(at.base, Base::Object(_)) || at.index.is_some() {
            return Ok(false);
        }
        let Some(stored) = self.place_at(at.clone())? else {
            return Ok(false);
        };
        let ty = match &stored {
            Place::Field { ty, .. } | Place::Inner { ty, .. } => ty.clone(),
            _ => return Ok(false),
        };
        let one_value = is_ref(&ty) || matches!(ty, Ty::Primitive(_));
        if !one_value || size > self.size_of(&ty) {
            return Ok(false);
        }
        let pointee = match root {
            Place::Pointee { ty, .. } => {
                let def =
                    self.rt.layouts.def_of(ty).filter(|&d| {
                        (self.rt.metadata.type_def(d)).is_some_and(|d| d.is_value_type())
                    });
                if def.is_none() {
                    return Ok(false);
                }
                def
            }
            Place::Field { .. } => None,
            _ => return Ok(false),
        };
        let mut cur = &stored;
        while let Place::Inner { outer, owner, .. } = cur {
            if pointee == Some(*owner) {
                return Ok(false);
            }
            cur = outer;
        }
        Ok(match (cur, root) {
            (Place::Field { .. }, Place::Pointee { .. }) => true,
            (
                Place::Field { owner, field, .. },
                Place::Field {
                    owner: o, field: f, ..
                },
            ) => (owner, field) != (o, f),
            _ => false,
        })
    }

    /// Conservative alias test between a struct `Place` and a `Store` to
    /// `(store_addr, store_size)`. Returns `false` only when the two are
    /// provably disjoint (distinct memory regions, or non-overlapping fields
    /// of the exact same object).
    pub(super) fn place_may_alias_store(
        &mut self,
        p: &Place,
        store_addr: Option<&Addr>,
        store_size: i64,
    ) -> R<bool> {
        let Some(sa) = store_addr else {
            return Ok(true);
        };
        if let Some((ps, pe)) = self.place_stack_range(p) {
            return Ok(match &sa.base {
                Base::Stack(slot) if sa.index.is_none() => {
                    let s = slot.wrapping_add(sa.offset as u64) as i64;
                    let e = s.wrapping_add(store_size);
                    s < pe && ps < e
                }
                Base::Object(_) | Base::Statics(_) => false,
                _ => true,
            });
        }
        let mut root = p;
        while let Place::Inner { outer, .. } = root {
            root = outer;
        }
        if let Place::Pointee { arg, .. } = root
            && !self.sig.params[usize::from(*arg)].ty.by_ref
        {
            // By-value indirect struct parameter lives in the caller's stack
            // copy; heap objects, statics, and our own stack slots cannot alias it.
            return Ok(!matches!(
                sa.base,
                Base::Object(_) | Base::Statics(_) | Base::Stack(_)
            ));
        }
        if self.stores_other_field(root, sa, store_size)? {
            return Ok(false);
        }
        // Two parts of what one `ref` parameter points to.
        if let Place::Pointee { arg, .. } = root
            && let Base::ArgPointee(stored) = &sa.base
            && stored == arg
            && sa.index.is_none()
            && let Some((_, at, size)) = self.place_within(p)
        {
            return Ok(sa.offset < at + size && at < sa.offset + store_size);
        }
        if let Some((obj, ps, pe)) = self.place_object_range(p)? {
            return Ok(match &sa.base {
                Base::Stack(_) | Base::Statics(_) => false,
                Base::Object(sobj) if sa.index.is_none() && self.same_vn(obj, *sobj) => {
                    sa.offset < pe && ps < sa.offset + store_size
                }
                _ => true,
            });
        }
        if let Place::Static {
            owner: o1,
            field: f1,
            ..
        } = root
        {
            return Ok(match &sa.base {
                Base::Stack(_) | Base::Object(_) => false,
                Base::Statics(sty) if sa.index.is_none() => {
                    let same_field = self
                        .containing_static(sty, sa.offset)
                        .or_else(|| {
                            self.static_field(sty, sa.offset)
                                .map(|(ow, f, ot, ft)| (ow, f, ot, ft, sa.offset))
                        })
                        .is_none_or(|(o2, f2, ..)| o2 == *o1 && f2 == *f1);
                    same_field
                }
                _ => true,
            });
        }
        Ok(true)
    }

    /// Whether an op `mo` may overwrite `whole` (treating calls other than GC
    /// write barriers as clobbering, and checking alias for `Store` and stack
    /// writes).
    pub(super) fn op_may_clobber_place(&mut self, mo: OpId, whole: &Place) -> R<bool> {
        if self.dropped.contains(&mo) || self.zeroings.contains_key(&mo) {
            return Ok(false);
        }
        let op = self.op(mo);
        let code = op.code();
        if code == OpCode::Multiequal
            || (code == OpCode::Indirect && !self.folded_stack_store(op))
            || self.is_stack_self_view(op)
        {
            return Ok(false);
        }
        if code == OpCode::Call && self.upkeep(op)?.is_some() {
            return Ok(false);
        }
        if matches!(code, OpCode::Call | OpCode::Callind | OpCode::Callother) {
            return Ok(!self.call_spares_place(op, whole)?);
        }
        if code == OpCode::Store {
            let saved = self.current;
            self.current = Some(mo);
            let val = op.get_in(2);
            let wsize = i64::from(self.f.vn(val).get_size());
            let sa = self.addr_of(op.get_in(1))?;
            let res = self.place_may_alias_store(whole, sa.as_ref(), wsize);
            self.current = saved;
            return res;
        }
        if let Some(out) = op.get_out()
            && self.space(out) == "stack"
            && let Some((ps, pe)) = self.place_stack_range(whole)
        {
            let s = self.f.vn(out).get_offset() as i64;
            let e = s.wrapping_add(i64::from(self.f.vn(out).get_size()));
            return Ok(s < pe && ps < e);
        }
        Ok(false)
    }

    /// Whether the call `op` cannot write `whole`: part of a struct this method
    /// was passed by value, whose address the call is not given.
    fn call_spares_place(&mut self, op: &PcodeOp, whole: &Place) -> R<bool> {
        let mut root = whole;
        while let Place::Inner { outer, .. } = root {
            root = outer;
        }
        let Place::Pointee { arg, .. } = *root else {
            return Ok(false);
        };
        if self.sig.params[usize::from(arg)].ty.by_ref {
            return Ok(false);
        }
        let given: Vec<VarnodeId> = (0..op.num_input()).map(|i| op.get_in(i)).collect();
        let mut work = Vec::new();
        let index = self.block_ops();
        for &o in index.by_block.values().flatten() {
            let user = self.op(o);
            for v in (0..user.num_input()).map(|i| user.get_in(i)) {
                if self.f.vn(v).is_input()
                    && !work.contains(&v)
                    && matches!(self.input_arg(v), Ok(Some(a)) if a == arg)
                {
                    work.push(v);
                }
            }
        }
        if work.is_empty() {
            return Ok(false);
        }
        // Everywhere the address goes: not to the call, nor into memory.
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            if given.contains(&v) || matches!(self.space(v).as_str(), "stack" | "ram") {
                return Ok(false);
            }
            for &u in self.f.vn(v).descend() {
                let user = self.op(u);
                match user.code() {
                    OpCode::Load | OpCode::IntEqual | OpCode::IntNotequal => {}
                    OpCode::Store if user.get_in(2) != v => {}
                    // A callee cannot keep it.
                    OpCode::Call | OpCode::Callind => {}
                    OpCode::Copy
                    | OpCode::Cast
                    | OpCode::Multiequal
                    | OpCode::Indirect
                    | OpCode::Ptrsub
                    | OpCode::Ptradd
                    | OpCode::IntAdd
                    | OpCode::IntSub => work.extend(user.get_out()),
                    _ => return Ok(false),
                }
            }
        }
        Ok(true)
    }

    /// The blocks strictly between `def_b` and `cur_b`: every block on a CFG
    /// path that reaches `cur_b` without passing through `def_b`. Returns
    /// `None` when such a path reaches the entry (so `def_b` does not
    /// dominate `cur_b`), when `cur_b` has no predecessors, or when the set
    /// grows past 32 blocks.
    pub(super) fn blocks_between(
        def_b: i32,
        cur_b: i32,
        preds: &HashMap<i32, Vec<i32>>,
    ) -> Option<HashSet<i32>> {
        let mut intermediate: HashSet<i32> = HashSet::default();
        let mut work: Vec<i32> = Vec::new();
        let cur_preds = preds.get(&cur_b)?;
        if cur_preds.is_empty() {
            return None;
        }
        for &p in cur_preds {
            if p != def_b && intermediate.insert(p) {
                work.push(p);
            }
        }
        while let Some(b) = work.pop() {
            if intermediate.len() > 32 {
                return None;
            }
            let ps = preds.get(&b)?;
            if ps.is_empty() {
                // Reached entry without passing through `def_b`: does not dominate.
                return None;
            }
            for &p in ps {
                if p != def_b && intermediate.insert(p) {
                    work.push(p);
                }
            }
        }
        Some(intermediate)
    }

    /// Checks that a load at `(def_b, load_pos)` dominates `cur_b` and that no
    /// aliasing store, stack write, or call lies on any CFG path from
    /// `(def_b, load_pos)` to `cur_b`'s run.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn cross_block_load_unclobbered(
        &mut self,
        whole: &Place,
        def_b: i32,
        load_pos: usize,
        cur_b: i32,
        run_end_pos: usize,
        run_op_positions: &HashSet<usize>,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        preds: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let Some(intermediate) = Self::blocks_between(def_b, cur_b, preds) else {
            return Ok(false);
        };
        // Check ops after `load_pos` in `def_b`.
        if let Some(ops) = by_block.get(&def_b) {
            for &mo in &ops[load_pos + 1..] {
                if self.op_may_clobber_place(mo, whole)? {
                    return Ok(false);
                }
            }
        }
        // Check all ops in strictly intermediate blocks.
        for &mid in &intermediate {
            if let Some(ops) = by_block.get(&mid) {
                for &mo in ops {
                    if self.op_may_clobber_place(mo, whole)? {
                        return Ok(false);
                    }
                }
            }
        }
        // Check ops before `run_end_pos` in `cur_b` (excluding ops of this run).
        if let Some(ops) = by_block.get(&cur_b) {
            for (pos, &mo) in ops[..run_end_pos].iter().enumerate() {
                if !run_op_positions.contains(&pos) && self.op_may_clobber_place(mo, whole)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn whole_source_of_parts(
        &mut self,
        target: &Place,
        ty: &Ty,
        leaves: &[(i64, Place, Ty)],
        parts: &[Part],
        cur_b: i32,
        run_end_pos: usize,
        op_loc: &HashMap<OpId, (i32, usize)>,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        preds: &HashMap<i32, Vec<i32>>,
        mem_writes: &[(usize, Option<(Addr, i64)>)],
        run_op_positions: &HashSet<usize>,
    ) -> R<Option<Place>> {
        let mut src_places: Vec<(Place, Option<(i32, usize)>)> = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                Part::Place(p) => {
                    if let Place::Inner { outer, .. } = p
                        && let Place::Value { v, ty: vty } = outer.as_ref()
                        && let Some(def) = self.f.vn(*v).get_def()
                        && self.op(def).code() == OpCode::Load
                        && let Some(&loc) = op_loc.get(&def)
                        && let Some(lp) = self.place_of(self.op(def).get_in(1))?
                        && self.enclosing(&lp, vty).is_some()
                        && self.place_ty(&lp) == self.place_ty(p)
                    {
                        src_places.push((lp, Some(loc)));
                    } else {
                        src_places.push((p.clone(), None));
                    }
                }
                Part::Wide { load, place, .. } => {
                    let Some(def) = self.f.vn(*load).get_def() else {
                        return Ok(None);
                    };
                    let Some(&loc) = op_loc.get(&def) else {
                        return Ok(None);
                    };
                    src_places.push((place.clone(), Some(loc)));
                }
                Part::Value(v) => {
                    let Some(def) = self.f.vn(self.peel_copy_cast(*v)).get_def() else {
                        return Ok(None);
                    };
                    let dop = self.op(def);
                    if dop.code() != OpCode::Load {
                        return Ok(None);
                    }
                    let Some(&loc) = op_loc.get(&def) else {
                        return Ok(None);
                    };
                    let Some(p) = self.place_of(dop.get_in(1))? else {
                        return Ok(None);
                    };
                    src_places.push((p, Some(loc)));
                }
                Part::Const(..) | Part::Masked { .. } | Part::Slice { .. } => return Ok(None),
            }
        }
        let Some((first_p, _)) = src_places.first() else {
            return Ok(None);
        };
        let Some(whole) = self.enclosing(first_p, ty) else {
            return Ok(None);
        };
        let has_loads = src_places.iter().any(|(_, loc)| loc.is_some());
        if has_loads {
            if self.same_place(&whole, target) {
                return Ok(None);
            }
            let same_block_earliest = src_places
                .iter()
                .filter_map(|(_, loc)| loc.filter(|&(lb, _)| lb == cur_b).map(|(_, p)| p))
                .min();
            if let Some(load_pos) = same_block_earliest {
                for (wpos, winfo) in mem_writes {
                    if *wpos > load_pos && !run_op_positions.contains(wpos) {
                        let call = (by_block.get(&cur_b))
                            .and_then(|ops| ops.get(*wpos))
                            .map(|&o| self.op(o))
                            .filter(|op| {
                                matches!(
                                    op.code(),
                                    OpCode::Call | OpCode::Callind | OpCode::Callother
                                )
                            });
                        if let Some(call) = call
                            && self.call_spares_place(call, &whole)?
                        {
                            continue;
                        }
                        let (sa, sz) = match winfo {
                            Some((a, s)) => (Some(a), *s),
                            None => (None, 0),
                        };
                        if self.place_may_alias_store(&whole, sa, sz)? {
                            return Ok(None);
                        }
                    }
                }
            }
            // Verify each cross-block load dominates `cur_b` with no clobber on any path.
            let mut cross_earliest: HashMap<i32, usize> = HashMap::default();
            for &(_, loc) in &src_places {
                if let Some((lb, lpos)) = loc
                    && lb != cur_b
                {
                    cross_earliest
                        .entry(lb)
                        .and_modify(|e| *e = (*e).min(lpos))
                        .or_insert(lpos);
                }
            }
            for (lb, lpos) in cross_earliest {
                if !self.cross_block_load_unclobbered(
                    &whole,
                    lb,
                    lpos,
                    cur_b,
                    run_end_pos,
                    run_op_positions,
                    by_block,
                    preds,
                )? {
                    return Ok(None);
                }
            }
        }
        let same = leaves
            .iter()
            .zip(&src_places)
            .all(|((offset, _, leaf_ty), (at, _))| {
                self.inside(whole.clone(), ty, *offset)
                    .is_some_and(|expected| self.same_place(&expected, at))
                    && self.place_ty(at).as_ref() == Some(leaf_ty)
            });
        Ok(same.then_some(whole))
    }

    /// Finds runs of partial writes (`Store`, stack `Copy`/`Cast`/`Piece`/
    /// `Subpiece`, or folded `Indirect`) in one basic block that cover every
    /// leaf field of a non-settable struct and coalesces them into a single
    /// whole-struct `default`, copy, or leaf-constructor assignment.
    pub(super) fn find_struct_writes(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        struct Run {
            place: Place,
            ty: Ty,
            leaves: Vec<(i64, Place, Ty)>,
            ops: Vec<(OpId, i64, i64, VarnodeId, bool)>,
            covered: Vec<bool>,
            read_highs: HashSet<u32>,
            read_stack_ranges: Vec<(i64, i64)>,
            target_stack_range: Option<(i64, i64)>,
            pending: Option<CoalescedKind>,
        }

        let place_depth = |mut p: &Place| -> usize {
            let mut d = 0;
            while let Place::Inner { outer, .. } = p {
                d += 1;
                p = outer;
            }
            d
        };
        let is_outer_run = |a: &Run, b: &Run| -> bool {
            (a.covered.len() > b.covered.len()
                || (a.covered.len() == b.covered.len()
                    && place_depth(&a.place) < place_depth(&b.place)))
                && a.ops
                    .iter()
                    .any(|(aw, ..)| b.ops.iter().any(|(bw, ..)| bw == aw))
        };
        let commit_run = |run: Run,
                          struct_writes: &mut HashMap<OpId, Option<CoalescedWrite>>,
                          struct_write_at: &mut HashMap<OpId, OpId>,
                          kind: CoalescedKind| {
            let last = run.ops.last().unwrap().0;
            for &(wop, ..) in &run.ops[..run.ops.len() - 1] {
                struct_writes.insert(wop, None);
            }
            for &(wop, ..) in &run.ops {
                struct_write_at.insert(wop, last);
            }
            struct_writes.insert(
                last,
                Some(CoalescedWrite {
                    place: run.place,
                    ty: run.ty,
                    kind,
                }),
            );
        };
        let flush_pending =
            |dropped: Vec<Run>,
             alive: &[Run],
             deferred_pending: &mut Vec<Run>,
             struct_writes: &mut HashMap<OpId, Option<CoalescedWrite>>,
             struct_write_at: &mut HashMap<OpId, OpId>| {
                let mut ready: Vec<Run> = Vec::new();
                let mut still_waiting: Vec<Run> = Vec::new();
                for r in dropped.into_iter().chain(deferred_pending.drain(..)) {
                    if r.pending.is_none()
                        || r.ops
                            .iter()
                            .any(|(wop, ..)| struct_writes.contains_key(wop))
                    {
                        continue;
                    }
                    if alive.iter().any(|a| is_outer_run(a, &r)) {
                        still_waiting.push(r);
                    } else {
                        ready.push(r);
                    }
                }
                *deferred_pending = still_waiting;
                // Commit outermost completed runs first.
                ready.sort_by(|a, b| {
                    b.covered
                        .len()
                        .cmp(&a.covered.len())
                        .then_with(|| place_depth(&a.place).cmp(&place_depth(&b.place)))
                });
                for mut r in ready {
                    if r.ops
                        .iter()
                        .any(|(wop, ..)| struct_writes.contains_key(wop))
                    {
                        continue;
                    }
                    if let Some(kind) = r.pending.take() {
                        commit_run(r, struct_writes, struct_write_at, kind);
                    }
                }
            };

        let collect_vn_reads = |t: &Self,
                                v: VarnodeId,
                                highs: &mut HashSet<u32>,
                                stack_ranges: &mut Vec<(i64, i64)>| {
            let n = t.f.vn(v);
            if n.is_constant() {
                return;
            }
            if t.space(v) == "stack" {
                let s = n.get_offset() as i64;
                stack_ranges.push((s, s.wrapping_add(i64::from(n.get_size()))));
            } else if let Some(h) = t.key(v) {
                highs.insert(h);
            }
        };

        let in_order: HashSet<i32> = order.iter().copied().collect();
        let mut op_loc: HashMap<OpId, (i32, usize)> = HashMap::default();
        for &b in order {
            if let Some(ops) = by_block.get(&b) {
                for (i, &o) in ops.iter().enumerate() {
                    op_loc.insert(o, (b, i));
                }
            }
        }
        let mut preds: HashMap<i32, Vec<i32>> = order.iter().map(|&b| (b, Vec::new())).collect();
        let graph = self.f.block(self.f.get_basic_blocks());
        for idx in 0..graph.get_size() {
            let bid = graph.get_block(idx);
            let bi = self.block_index(bid);
            if !in_order.contains(&bi) {
                continue;
            }
            let fb = self.f.block(bid);
            for k in 0..fb.size_out() {
                let si = self.block_index(fb.get_out(k));
                if let Some(ps) = preds.get_mut(&si)
                    && !ps.contains(&bi)
                {
                    ps.push(bi);
                }
            }
        }

        for &b in order {
            let Some(ops) = by_block.get(&b) else {
                continue;
            };
            let op_pos: HashMap<OpId, usize> =
                ops.iter().enumerate().map(|(i, &o)| (o, i)).collect();
            let mut runs: Vec<Run> = Vec::new();
            let mut deferred_pending: Vec<Run> = Vec::new();
            let mut mem_writes: Vec<(usize, Option<(Addr, i64)>)> = Vec::new();

            for (pos, &o) in ops.iter().enumerate() {
                self.current = Some(o);
                let op = self.op(o);
                let code = op.code();
                if self.dropped.contains(&o)
                    || self.struct_writes.contains_key(&o)
                    || self.zeroings.contains_key(&o)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                {
                    if matches!(code, OpCode::Call | OpCode::Callind) && !self.dropped.contains(&o)
                    {
                        flush_pending(
                            std::mem::take(&mut runs),
                            &[],
                            &mut deferred_pending,
                            &mut self.struct_writes,
                            &mut self.struct_write_at,
                        );
                        mem_writes.push((pos, None));
                    }
                    continue;
                }
                if code == OpCode::Multiequal
                    || (code == OpCode::Indirect && !self.folded_stack_store(op))
                    || self.is_effective_stack_self_view(o, &mut super::parts::Views::default())?
                {
                    continue;
                }
                // GC write barriers do not mutate managed memory or registers.
                if code == OpCode::Call && self.upkeep(op)?.is_some() {
                    continue;
                }
                if matches!(code, OpCode::Call | OpCode::Callind | OpCode::Callother) {
                    flush_pending(
                        std::mem::take(&mut runs),
                        &[],
                        &mut deferred_pending,
                        &mut self.struct_writes,
                        &mut self.struct_write_at,
                    );
                    mem_writes.push((pos, None));
                    continue;
                }

                // Extract candidate partial write `(addr, wsize, val, use_op)`.
                let write_info: Option<(Addr, i64, VarnodeId, bool)> = if code == OpCode::Store {
                    let val = op.get_in(2);
                    let wsize = i64::from(self.f.vn(val).get_size());
                    self.addr_of(op.get_in(1))?
                        .map(|addr| (addr, wsize, val, false))
                } else if let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                    && (matches!(
                        code,
                        OpCode::Copy | OpCode::Cast | OpCode::Piece | OpCode::Subpiece
                    ) || (code == OpCode::Indirect && self.folded_stack_store(op)))
                {
                    let slot = self.f.vn(out).get_offset();
                    let wsize = i64::from(self.f.vn(out).get_size());
                    let use_op = matches!(code, OpCode::Piece | OpCode::Subpiece);
                    let val = if use_op { out } else { op.get_in(0) };
                    Some((
                        Addr {
                            base: Base::Stack(slot),
                            offset: 0,
                            index: None,
                        },
                        wsize,
                        val,
                        use_op,
                    ))
                } else {
                    None
                };

                let ancestors = match &write_info {
                    Some((addr, wsize, _, _)) => self.nonsettable_struct_ancestors(addr, *wsize)?,
                    None => Vec::new(),
                };

                // Invalidate runs disturbed by `o`.
                if !runs.is_empty() {
                    let out_vn = op.get_out();
                    let out_high = out_vn.and_then(|v| self.key(v));
                    let out_stack = out_vn.filter(|&v| self.space(v) == "stack").map(|v| {
                        let n = self.f.vn(v);
                        let s = n.get_offset() as i64;
                        (s, s.wrapping_add(i64::from(n.get_size())))
                    });
                    let mut load_stack = None;
                    if code == OpCode::Load
                        && let Some(la) = self.addr_of(op.get_in(1))?
                        && let Base::Stack(slot) = la.base
                    {
                        let s = slot.wrapping_add(la.offset as u64) as i64;
                        let sz = out_vn.map_or(8, |v| i64::from(self.f.vn(v).get_size()));
                        load_stack = Some((s, s.wrapping_add(sz)));
                    }
                    let store_pair = (code == OpCode::Store)
                        .then(|| write_info.as_ref().map(|(a, s, _, _)| (a, *s)));

                    let mut kept = Vec::with_capacity(runs.len());
                    let mut dropped = Vec::new();
                    for run in runs.drain(..) {
                        let targets_this = ancestors
                            .iter()
                            .any(|(p, t, _)| t == &run.ty && self.same_place(p, &run.place));
                        let mut alive = true;
                        // A memory Store to an address that may alias `run.place`
                        // ends the run; provably disjoint stores (e.g. another field
                        // of the same object) leave the run intact.
                        if let Some(sp) = store_pair
                            && !targets_this
                        {
                            let (sa, sz) = match sp {
                                Some((a, s)) => (Some(a), s),
                                None => (None, 0),
                            };
                            if self
                                .place_may_alias_store(&run.place, sa, sz)
                                .unwrap_or(true)
                            {
                                alive = false;
                            }
                        }
                        if alive && !targets_this {
                            if let Some(h) = out_high
                                && run.read_highs.contains(&h)
                            {
                                alive = false;
                            }
                            if alive && let Some((os, oe)) = out_stack {
                                if run
                                    .read_stack_ranges
                                    .iter()
                                    .any(|&(rs, re)| os < re && rs < oe)
                                {
                                    alive = false;
                                }
                                if alive
                                    && let Some((ts, te)) = run.target_stack_range
                                    && os < te
                                    && ts < oe
                                {
                                    alive = false;
                                }
                            }
                        }
                        // Reading bytes the run has written ends the run: the
                        // whole write is made at the run's last op, so before
                        // it those bytes still hold what they held. Bytes it
                        // has not written yet are read as they are either
                        // way (a copy finished from the struct after part of
                        // it was zeroed).
                        if alive {
                            if let Some((ts, te)) = run.target_stack_range {
                                let written = |s: i64, e: i64| {
                                    (s.max(ts)..e.min(te)).any(|b| {
                                        run.covered.get((b - ts) as usize).copied().unwrap_or(true)
                                    })
                                };
                                for i in 0..op.num_input() {
                                    let iv = op.get_in(i);
                                    if self.space(iv) == "stack" {
                                        let n = self.f.vn(iv);
                                        let is = n.get_offset() as i64;
                                        let ie = is.wrapping_add(i64::from(n.get_size()));
                                        if written(is, ie) {
                                            alive = false;
                                            break;
                                        }
                                    }
                                }
                                if alive
                                    && let Some((ls, le)) = load_stack
                                    && written(ls, le)
                                {
                                    alive = false;
                                }
                            } else if code == OpCode::Load && load_stack.is_none() {
                                if let Ok(Some(lp)) = self.place_of(op.get_in(1)) {
                                    if self.same_place(&lp, &run.place)
                                        || self
                                            .enclosing(&lp, &run.ty)
                                            .is_some_and(|e| self.same_place(&e, &run.place))
                                    {
                                        alive = false;
                                    }
                                } else {
                                    alive = false;
                                }
                            }
                        }
                        if alive {
                            kept.push(run);
                        } else {
                            dropped.push(run);
                        }
                    }
                    runs = kept;
                    if !dropped.is_empty() {
                        flush_pending(
                            dropped,
                            &runs,
                            &mut deferred_pending,
                            &mut self.struct_writes,
                            &mut self.struct_write_at,
                        );
                    }
                }

                if ancestors.is_empty() {
                    if code == OpCode::Store {
                        let info = write_info.map(|(a, s, _, _)| (a, s));
                        mem_writes.push((pos, info));
                    }
                    continue;
                }

                let Some((store_addr_opt, wsize, val, use_op)) = write_info else {
                    continue;
                };

                for (target_place, target_ty, rel_off) in &ancestors {
                    let existing = runs
                        .iter_mut()
                        .find(|r| r.ty == *target_ty && self.same_place(&r.place, target_place));
                    let run = match existing {
                        Some(r) => r,
                        None => {
                            let size = self.size_of(target_ty);
                            if size <= 0 {
                                continue;
                            }
                            let probe = Place::Local {
                                local: u16::MAX,
                                ty: target_ty.clone(),
                            };
                            let Some(leaves) = self.leaves(probe, target_ty) else {
                                continue;
                            };
                            let target_stack_range = self.place_stack_range(target_place);
                            runs.push(Run {
                                place: target_place.clone(),
                                ty: target_ty.clone(),
                                leaves,
                                ops: Vec::new(),
                                covered: vec![false; size as usize],
                                read_highs: HashSet::default(),
                                read_stack_ranges: Vec::new(),
                                target_stack_range,
                                pending: None,
                            });
                            runs.last_mut().unwrap()
                        }
                    };
                    for k in 0..wsize {
                        if let Some(c) = run.covered.get_mut((*rel_off + k) as usize) {
                            *c = true;
                        }
                    }
                    run.pending = None;
                    run.ops.push((o, *rel_off, wsize, val, use_op));
                    if use_op {
                        for i in 0..op.num_input() {
                            collect_vn_reads(
                                self,
                                op.get_in(i),
                                &mut run.read_highs,
                                &mut run.read_stack_ranges,
                            );
                        }
                    } else {
                        collect_vn_reads(
                            self,
                            val,
                            &mut run.read_highs,
                            &mut run.read_stack_ranges,
                        );
                    }
                    if code == OpCode::Store {
                        collect_vn_reads(
                            self,
                            op.get_in(1),
                            &mut run.read_highs,
                            &mut run.read_stack_ranges,
                        );
                    }
                }

                // Writes of open runs are made when the run completes, so a
                // part read before then may take their bytes as unwritten
                // (checked once every run is settled).
                self.open_run_ops = runs
                    .iter()
                    .chain(deferred_pending.iter())
                    .flat_map(|r| r.ops.iter().map(|&(wop, ..)| wop))
                    .collect();
                // Check completed runs, preferring the outermost non-settable struct.
                // Defer committing an inner run while an enclosing run sharing ops
                // with it is still live.
                let mut completed_idx: Option<(usize, CoalescedKind)> = None;
                let mut deferred: Vec<(usize, CoalescedKind)> = Vec::new();
                for (ri, run) in runs.iter().enumerate() {
                    if run.ops.len() < 2 || run.pending.is_some() {
                        continue;
                    }
                    let whole = run.leaves.iter().all(|(off, _, t)| {
                        (0..self.size_of(t)).all(|k| {
                            run.covered
                                .get((*off + k) as usize)
                                .copied()
                                .unwrap_or(false)
                        })
                    });
                    if !whole {
                        continue;
                    }
                    if run
                        .ops
                        .iter()
                        .any(|(wop, ..)| self.struct_writes.contains_key(wop))
                    {
                        continue;
                    }
                    let mut parts = Vec::with_capacity(run.leaves.len());
                    let mut ok = true;
                    for (leaf_off, _, leaf_ty) in &run.leaves {
                        let w = self.size_of(leaf_ty);
                        let writer = run.ops.iter().rev().find(|&&(_, ro, ws, _, _)| {
                            ro <= *leaf_off && *leaf_off + w <= ro + ws
                        });
                        let Some(&(wop, ro, _, wval, w_use_op)) = writer else {
                            ok = false;
                            break;
                        };
                        let part = if w_use_op {
                            self.part_of_op(self.op(wop), *leaf_off - ro, w)?
                        } else {
                            self.part(wval, *leaf_off - ro, w)?
                        };
                        match part {
                            Some(p) => parts.push(p),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let run_op_positions: HashSet<usize> = run
                        .ops
                        .iter()
                        .filter_map(|&(wop, ..)| op_pos.get(&wop).copied())
                        .collect();
                    let kind = if !parts.is_empty()
                        && parts.iter().all(|p| matches!(p, Part::Const(0, _)))
                    {
                        Some(CoalescedKind::Default)
                    } else if let Some(src) = self.whole_source_of_parts(
                        &run.place,
                        &run.ty,
                        &run.leaves,
                        &parts,
                        b,
                        pos,
                        &op_loc,
                        by_block,
                        &preds,
                        &mem_writes,
                        &run_op_positions,
                    )? {
                        Some(CoalescedKind::Copy(src))
                    } else if (self.has_accessible_ctor(&run.ty)
                        || self.fields_settable_via_setters(&run.ty))
                        && !(matches!(run.place, Place::Pointee { arg: 0, .. })
                            && self.rt.layouts.def_of(&run.ty) == Some(self.owner)
                            && self
                                .rt
                                .metadata
                                .method(self.method)
                                .is_some_and(|m| m.name == ".ctor"))
                    {
                        Some(CoalescedKind::Fields(parts))
                    } else {
                        None
                    };
                    if let Some(k) = kind {
                        let has_enclosing = runs
                            .iter()
                            .enumerate()
                            .any(|(oi, other)| oi != ri && is_outer_run(other, run));
                        if has_enclosing {
                            deferred.push((ri, k));
                        } else {
                            completed_idx = Some((ri, k));
                            break;
                        }
                    }
                }
                for (ri, k) in deferred {
                    runs[ri].pending = Some(k);
                }

                if let Some((ri, kind)) = completed_idx {
                    let run = runs.remove(ri);
                    let claimed: HashSet<OpId> = run.ops.iter().map(|&(wop, ..)| wop).collect();
                    commit_run(
                        run,
                        &mut self.struct_writes,
                        &mut self.struct_write_at,
                        kind,
                    );
                    runs.retain(|r| !r.ops.iter().any(|(wop, ..)| claimed.contains(wop)));
                }
                if code == OpCode::Store {
                    mem_writes.push((pos, Some((store_addr_opt, wsize))));
                }
            }
            flush_pending(
                runs,
                &[],
                &mut deferred_pending,
                &mut self.struct_writes,
                &mut self.struct_write_at,
            );
        }
        self.current = None;
        self.open_run_ops.clear();
        // A read that took an open run's bytes as unwritten is right only
        // if that run was written, at or after the read.
        let index = self.block_ops();
        for (w, r) in std::mem::take(&mut self.open_run_reads) {
            let ok =
                self.struct_write_at
                    .get(&w)
                    .is_some_and(|c| match (index.at(*c), index.at(r)) {
                        (Some((cb, cp)), Some((rb, rp))) => cb == rb && cp >= rp,
                        _ => false,
                    });
            if !ok {
                fail!("a struct read after a write that was not made where it was read");
            }
        }
        Ok(())
    }

    pub(super) fn coalesced_write_inputs(&self, w: &CoalescedWrite, work: &mut Vec<VarnodeId>) {
        fn push_place(p: &Place, work: &mut Vec<VarnodeId>) {
            match p {
                Place::Value { v, .. } | Place::Field { object: v, .. } | Place::Length(v) => {
                    work.push(*v);
                }
                Place::Element { array, index, .. } => {
                    work.push(*array);
                    if let Some(Index::Value(i)) = index {
                        work.push(*i);
                    }
                }
                Place::Inner { outer, .. } => push_place(outer, work),
                _ => {}
            }
        }
        fn push_part(part: &Part, work: &mut Vec<VarnodeId>) {
            match part {
                Part::Value(v) | Part::Slice { value: v, .. } => work.push(*v),
                Part::Place(p) => push_place(p, work),
                Part::Wide { load, place, .. } => {
                    work.push(*load);
                    push_place(place, work);
                }
                Part::Masked { inner, .. } => push_part(inner, work),
                Part::Const(..) => {}
            }
        }
        push_place(&w.place, work);
        match &w.kind {
            CoalescedKind::Default => {}
            CoalescedKind::Copy(src) => push_place(src, work),
            CoalescedKind::Fields(parts) => {
                for part in parts {
                    push_part(part, work);
                }
            }
        }
    }

    /// The values merges in `dst` give the slot of a non-settable struct on
    /// the way from `src`, which goes nowhere else.
    fn edge_struct_groups(
        &self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> EdgeGroups {
        let empty_ops: Vec<OpId> = Vec::new();
        let emitted: HashSet<i32> = order.iter().copied().collect();
        let mut groups = EdgeGroups::new();

        for &dst in order {
            let Some(&dst_bid) = by_index.get(&dst) else {
                continue;
            };
            let fb = self.f.block(dst_bid);
            for &o in by_block.get(&dst).unwrap_or(&empty_ops) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(out) = op.get_out() else { continue };
                if self.space(out) != "stack" || self.coalesced_dead.contains(&out) {
                    continue;
                }
                let Some((start, ty)) = self.struct_slot_for_vn(out) else {
                    continue;
                };
                if self.fields_settable(&ty) {
                    continue;
                }
                let out_slot = self.f.vn(out).get_offset();
                let n_in = op.num_input().min(fb.size_in());
                for k in 0..n_in {
                    let src = self.block_index(fb.get_in(k));
                    if !emitted.contains(&src)
                        || successors.get(&src).map(Vec::as_slice) != Some(&[dst])
                    {
                        continue;
                    }
                    let val = op.get_in(k);
                    if (self.space(val) == "stack" && self.f.vn(val).get_offset() == out_slot)
                        || self.same_stack_origin(val) == Some(out_slot)
                    {
                        continue;
                    }
                    let entry = groups
                        .entry((src, dst, start))
                        .or_insert_with(|| (ty.clone(), Vec::new()));
                    if entry.0 == ty {
                        entry.1.push((o, out, val));
                    }
                }
            }
        }
        groups
    }

    /// Writes a struct copied field by field as one copy where the merge after
    /// the copy takes some of the fields straight from the source, so that
    /// the block itself writes only the others (`e = list.GetEnumerator();`
    /// right before the loop).
    pub(super) fn coalesce_edge_struct_copies(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        for ((src, dst, start), (ty, group)) in
            self.edge_struct_groups(order, by_block, by_index, successors)
        {
            let Some(ops) = by_block.get(&src) else {
                continue;
            };
            // Only what comes after the block's last call.
            let mut begin = 0;
            for (i, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if matches!(op.code(), OpCode::Callind | OpCode::Callother)
                    || op.code() == OpCode::Call && self.upkeep(op)?.is_none()
                {
                    begin = i + 1;
                }
            }
            let target = (start as i64, start as i64 + self.size_of(&ty));
            let overlaps = |(a, e): (i64, i64), (b, f): (i64, i64)| a < f && b < e;
            let range = |t: &Self, v: VarnodeId| {
                let n = t.f.vn(v);
                let at = n.get_offset() as i64;
                (t.space(v) == "stack").then(|| (at, at + i64::from(n.get_size())))
            };
            // The writes to the slot, and to any other.
            let mut writers: Vec<(usize, OpId, (i64, i64), VarnodeId, bool)> = Vec::new();
            let mut others: Vec<(i64, i64)> = Vec::new();
            let mut stores: Vec<(usize, Option<(Addr, i64)>)> = Vec::new();
            let mut ok = true;
            for (i, &o) in ops.iter().enumerate().skip(begin) {
                self.current = Some(o);
                let op = self.op(o);
                if self.dropped.contains(&o)
                    || op.code() == OpCode::Multiequal
                    || op.code() == OpCode::Indirect && !self.folded_stack_store(op)
                    || self.is_effective_stack_self_view(o, &mut super::parts::Views::default())?
                {
                    continue;
                }
                let known = self.struct_writes.contains_key(&o)
                    || self.zeroings.contains_key(&o)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                    || self.ext_calls.contains_key(&o)
                    || self.synthetic_calls.contains_key(&o);
                let reads = (0..op.num_input())
                    .filter_map(|k| range(self, op.get_in(k)))
                    .any(|r| overlaps(r, target));
                ok &= !known && !reads;
                if op.code() == OpCode::Store {
                    let size = i64::from(self.f.vn(op.get_in(2)).get_size());
                    let at = self.addr_of(op.get_in(1))?;
                    ok &= !matches!(
                        &at,
                        None | Some(Addr {
                            base: Base::Stack(_),
                            ..
                        })
                    );
                    stores.push((i, at.map(|a| (a, size))));
                }
                if op.code() == OpCode::Load
                    && !matches!(self.addr_of(op.get_in(1))?, Some(a) if !matches!(a.base, Base::Stack(_)))
                {
                    ok = false;
                }
                let Some((out, at)) = op.get_out().and_then(|v| Some((v, range(self, v)?))) else {
                    continue;
                };
                if !overlaps(at, target) {
                    others.push(at);
                    continue;
                }
                let whole_op = matches!(op.code(), OpCode::Piece | OpCode::Subpiece);
                ok &= at.0 >= target.0
                    && at.1 <= target.1
                    && (whole_op || matches!(op.code(), OpCode::Copy | OpCode::Cast));
                let val = if whole_op { out } else { op.get_in(0) };
                writers.push((i, o, at, val, whole_op));
            }
            let position: HashMap<OpId, usize> =
                ops.iter().enumerate().map(|(i, &o)| (o, i)).collect();
            // What only computes a value for the merge: written after the last
            // call too, so that it reads the source as it is here.
            let mut only_for_edge: Vec<(usize, OpId)> = Vec::new();
            for &(phi, _, val) in &group {
                let mut work = vec![(val, phi)];
                while let Some((v, user)) = work.pop() {
                    let Some(def) = self.f.vn(v).get_def() else {
                        ok &= self.f.vn(v).is_constant();
                        continue;
                    };
                    let op = self.op(def);
                    if !matches!(
                        op.code(),
                        OpCode::Copy | OpCode::Cast | OpCode::Piece | OpCode::Subpiece
                    ) {
                        continue;
                    }
                    let Some(&at) = position.get(&def).filter(|&&at| at >= begin) else {
                        ok = false;
                        continue;
                    };
                    let alone = self.f.vn(v).descend().iter().all(|&u| u == user);
                    if alone && self.space(v) != "stack" {
                        only_for_edge.push((at, def));
                    }
                    for k in 0..op.num_input() {
                        if !self.f.vn(op.get_in(k)).is_constant() {
                            work.push((op.get_in(k), def));
                        }
                    }
                }
            }
            let anchor = writers
                .iter()
                .map(|&(i, o, ..)| (i, o))
                .max()
                .or(only_for_edge.iter().copied().max());
            let (true, Some((anchor_at, anchor))) = (ok, anchor) else {
                continue;
            };
            let place = Place::Slot {
                start,
                ty: ty.clone(),
            };
            let probe = Place::Local {
                local: u16::MAX,
                ty: ty.clone(),
            };
            let Some(leaves) = self.leaves(probe, &ty) else {
                continue;
            };
            self.current = Some(anchor);
            let mut parts = Vec::with_capacity(leaves.len());
            for (offset, _, leaf) in &leaves {
                let at = target.0 + offset;
                let size = self.size_of(leaf);
                let covers = |(a, e): (i64, i64)| a <= at && at + size <= e;
                let from_edge = group
                    .iter()
                    .filter_map(|&(_, out, val)| Some((range(self, out)?, val)))
                    .find(|&(r, _)| covers(r));
                let part = if let Some((r, val)) = from_edge {
                    self.part(val, at - r.0, size)?
                } else if let Some(&(_, o, r, val, whole_op)) =
                    writers.iter().rev().find(|w| covers(w.2))
                {
                    if whole_op {
                        self.part_of_op(self.op(o), at - r.0, size)?
                    } else {
                        self.part(val, at - r.0, size)?
                    }
                } else {
                    None
                };
                let Some(part) = part else { break };
                parts.push(part);
            }
            if parts.len() != leaves.len() || parts.is_empty() {
                continue;
            }
            let kind = if parts.iter().all(|p| matches!(p, Part::Const(0, _))) {
                CoalescedKind::Default
            } else {
                let mut op_loc: HashMap<OpId, (i32, usize)> = HashMap::default();
                for (i, &o) in ops.iter().enumerate().skip(begin) {
                    op_loc.insert(o, (src, i));
                }
                let own: HashSet<usize> = writers.iter().map(|w| w.0).collect();
                let Some(whole) = self.whole_source_of_parts(
                    &place,
                    &ty,
                    &leaves,
                    &parts,
                    src,
                    anchor_at,
                    &op_loc,
                    by_block,
                    &HashMap::default(),
                    &stores,
                    &own,
                )?
                else {
                    continue;
                };
                if self
                    .place_stack_range(&whole)
                    .is_some_and(|r| overlaps(r, target) || others.iter().any(|&w| overlaps(r, w)))
                {
                    continue;
                }
                CoalescedKind::Copy(whole)
            };
            for &(_, o, ..) in &writers {
                self.struct_writes.insert(o, None);
            }
            for &(_, o) in &only_for_edge {
                self.struct_writes.insert(o, None);
            }
            self.struct_writes
                .insert(anchor, Some(CoalescedWrite { place, ty, kind }));
            for &(_, out, val) in &group {
                self.coalesced_edge_stack_stores
                    .insert((src, dst, out, val));
            }
        }
        self.current = None;
        Ok(())
    }

    /// Coalesces split `Load`s in an unconditional predecessor `src` that feed
    /// `Multiequal` arms of a non-settable struct stack slot in `dst` directly
    /// into one whole-struct `CoalescedKind::Copy` emitted at the loads' site
    /// in `src` (before any subsequent zeroing/overwrite of the source field,
    /// e.g. `awaiter = this.<>u__1; this.<>u__1 = default;`).
    pub(super) fn coalesce_edge_struct_loads(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let active_blocks: HashSet<BlockId> = order
            .iter()
            .filter_map(|b| by_index.get(b).copied())
            .collect();

        let groups = self.edge_struct_groups(order, by_block, by_index, successors);

        for ((src, dst, start), (ty, group)) in groups {
            let struct_size = self.size_of(&ty);
            if struct_size <= 0 || group.is_empty() {
                continue;
            }
            let Some(src_ops) = by_block.get(&src) else {
                continue;
            };
            let Some(&src_bid) = by_index.get(&src) else {
                continue;
            };
            let op_pos: HashMap<OpId, usize> =
                src_ops.iter().enumerate().map(|(i, &o)| (o, i)).collect();

            let mut load_ops: Vec<(usize, OpId)> = Vec::new();
            let mut copy_ops: Vec<OpId> = Vec::new();
            let mut covered: Vec<(i64, i64)> = Vec::new();
            let mut src_place: Option<Place> = None;
            let mut ok = true;

            for &(phi_op, go, gv) in &group {
                let gn = self.f.vn(go);
                let rel = gn.get_offset().wrapping_sub(start) as i64;
                let sz = i64::from(gn.get_size());
                if rel < 0 || sz <= 0 || rel + sz > struct_size {
                    ok = false;
                    break;
                }
                // Peel single-use `Copy`/`Cast` ops in `src` back to `OpCode::Load`.
                let mut cur = gv;
                let mut expected_user = phi_op;
                let mut chain_copies = Vec::new();
                for _ in 0..4 {
                    let Some(def_id) = self.f.vn(cur).get_def() else {
                        break;
                    };
                    let dop = self.op(def_id);
                    if !matches!(dop.code(), OpCode::Copy | OpCode::Cast) {
                        break;
                    }
                    if dop.get_parent() != Some(src_bid)
                        || self.dropped.contains(&def_id)
                        || self.struct_writes.contains_key(&def_id)
                        || self.ext_calls.contains_key(&def_id)
                    {
                        break;
                    }
                    let sole_use = self.f.vn(cur).descend().iter().all(|&u| {
                        u == expected_user
                            || self.dropped.contains(&u)
                            || self
                                .op(u)
                                .get_parent()
                                .is_none_or(|p| !active_blocks.contains(&p))
                    });
                    if !sole_use {
                        break;
                    }
                    chain_copies.push(def_id);
                    expected_user = def_id;
                    cur = dop.get_in(0);
                }
                let Some(load_id) = self.f.vn(cur).get_def() else {
                    ok = false;
                    break;
                };
                let lop = self.op(load_id);
                if lop.code() != OpCode::Load
                    || lop.get_parent() != Some(src_bid)
                    || self.dropped.contains(&load_id)
                    || self.struct_writes.contains_key(&load_id)
                    || self.ext_calls.contains_key(&load_id)
                {
                    ok = false;
                    break;
                }
                let Some(&lpos) = op_pos.get(&load_id) else {
                    ok = false;
                    break;
                };
                let load_sole_use = self.f.vn(cur).descend().iter().all(|&u| {
                    u == expected_user
                        || self.dropped.contains(&u)
                        // A merge only what is gone reads.
                        || self.op(u).code() == OpCode::Multiequal
                            && self.op(u).get_out().is_some_and(|out| {
                                self.space(out) != "stack"
                                    && self.only_read_by_gone(out, |r| {
                                        (self.op(r).get_parent())
                                            .is_none_or(|p| !active_blocks.contains(&p))
                                    })
                            })
                        || self
                            .op(u)
                            .get_parent()
                            .is_none_or(|p| !active_blocks.contains(&p))
                });
                if !load_sole_use {
                    ok = false;
                    break;
                }
                let Ok(Some(laddr)) = self.addr_of(lop.get_in(1)) else {
                    ok = false;
                    break;
                };
                let base_addr = Addr {
                    base: laddr.base,
                    offset: laddr.offset - rel,
                    index: laddr.index,
                };
                let Ok(Some((cand_place, cand_ty))) =
                    self.nonsettable_struct_at(&base_addr, struct_size)
                else {
                    ok = false;
                    break;
                };
                if cand_ty != ty {
                    ok = false;
                    break;
                }
                match &src_place {
                    None => src_place = Some(cand_place),
                    Some(prev) if self.same_place(prev, &cand_place) => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                }
                load_ops.push((lpos, load_id));
                copy_ops.extend(chain_copies);
                covered.push((rel, rel + sz));
            }
            if !ok || load_ops.is_empty() {
                continue;
            }
            let Some(src_place) = src_place else {
                continue;
            };
            // Verify every field of `ty` is covered by the coalesced slices.
            covered.sort_unstable();
            let mut merged: Vec<(i64, i64)> = Vec::new();
            for (s, e) in covered {
                if let Some(last) = merged.last_mut()
                    && s <= last.1
                {
                    last.1 = last.1.max(e);
                } else {
                    merged.push((s, e));
                }
            }
            let covers_all_fields = self.struct_fields(&ty).is_some_and(|(_, fields)| {
                !fields.is_empty()
                    && fields.iter().all(|&(_, foff, ref fty)| {
                        let fend = foff + self.size_of(fty);
                        merged.iter().any(|&(s, e)| s <= foff && fend <= e)
                    })
            });
            if !covers_all_fields {
                continue;
            }
            load_ops.sort_unstable_by_key(|&(pos, _)| pos);
            load_ops.dedup_by_key(|x| x.1);
            let min_pos = load_ops.first().unwrap().0;
            let max_pos = load_ops.last().unwrap().0;
            // No intervening Store/Call/Callind/struct_writes between the first and last load.
            let between_clean = (min_pos..=max_pos).all(|idx| {
                let bo = src_ops[idx];
                if self.dropped.contains(&bo) || load_ops.iter().any(|&(_, lo)| lo == bo) {
                    return true;
                }
                if self.struct_writes.contains_key(&bo) || self.ext_calls.contains_key(&bo) {
                    return false;
                }
                !matches!(
                    self.op(bo).code(),
                    OpCode::Store | OpCode::Call | OpCode::Callind
                )
            });
            if !between_clean {
                continue;
            }
            // No op after `max_pos` in `src` may read, write, or take the address of
            // `Slot(start, ty)`.
            let slot_end = start.wrapping_add(struct_size as u64);
            let overlaps_slot = |off: u64, sz: i64| -> bool {
                let a = off as i64;
                let b = a + sz;
                let s = start as i64;
                let e = slot_end as i64;
                a < e && s < b
            };
            let after_clean = (max_pos + 1..src_ops.len()).all(|idx| {
                let bo = src_ops[idx];
                if self.dropped.contains(&bo) || copy_ops.contains(&bo) {
                    return true;
                }
                if let Some(Some(cw)) = self.struct_writes.get(&bo)
                    && let Place::Slot {
                        start: cs,
                        ty: ref cty,
                    } = cw.place
                    && overlaps_slot(cs, self.size_of(cty))
                {
                    return false;
                }
                if let Some(ec) = self.ext_calls.get(&bo)
                    && let Some((s, e)) = self.ext_call_receiver_stack_range(ec)
                    && overlaps_slot(s as u64, e - s)
                {
                    return false;
                }
                let bop = self.op(bo);
                if bop.code() == OpCode::Indirect && !self.folded_stack_store(bop) {
                    return true;
                }
                if let Some(out) = bop.get_out()
                    && self.space(out) == "stack"
                    && overlaps_slot(
                        self.f.vn(out).get_offset(),
                        i64::from(self.f.vn(out).get_size()),
                    )
                {
                    return false;
                }
                for i in 0..bop.num_input() {
                    let iv = bop.get_in(i);
                    if self.space(iv) == "stack"
                        && overlaps_slot(
                            self.f.vn(iv).get_offset(),
                            i64::from(self.f.vn(iv).get_size()),
                        )
                    {
                        return false;
                    }
                }
                match bop.code() {
                    OpCode::Call => {
                        if self.rt.helper(self.target(bop)) == Some(Helper::WriteBarrier)
                            && bop.num_input() >= 2
                        {
                            // WriteBarrier on a disjoint address (e.g. zeroing `this.<>u__1`)
                            // cannot touch `Slot(start, ty)`.
                            !matches!(
                                self.addr_of(bop.get_in(1)),
                                Ok(Some(Addr {
                                    base: Base::Stack(so),
                                    offset,
                                    ..
                                })) if overlaps_slot(so.wrapping_add(offset as u64), 8)
                            )
                        } else {
                            false
                        }
                    }
                    OpCode::Callind => false,
                    _ => true,
                }
            });
            if !after_clean {
                continue;
            }

            let last_load = load_ops.last().unwrap().1;
            let dst_place = Place::Slot {
                start,
                ty: ty.clone(),
            };
            self.struct_writes.insert(
                last_load,
                Some(CoalescedWrite {
                    place: dst_place,
                    ty: ty.clone(),
                    kind: CoalescedKind::Copy(src_place),
                }),
            );
            for &(_, lo) in &load_ops {
                if lo != last_load {
                    self.struct_writes.insert(lo, None);
                }
            }
            for co in copy_ops {
                self.struct_writes.insert(co, None);
            }
            for &(_, go, gv) in &group {
                self.coalesced_edge_stack_stores.insert((src, dst, go, gv));
            }
        }
        Ok(())
    }

    pub(super) fn emit_coalesced_struct_write(&mut self, w: CoalescedWrite) -> R<()> {
        match w.kind {
            CoalescedKind::Default => self.store_default(&w.place, &w.ty),
            CoalescedKind::Copy(src) => {
                if self.same_place(&src, &w.place) {
                    return Ok(());
                }
                self.store_place(&w.place, |t| t.load_struct(&src, &w.ty))
            }
            CoalescedKind::Fields(parts) => {
                let local = self.fill(&w.ty, &parts)?;
                self.store_place(&w.place, |t| {
                    t.asm.ldloc(local);
                    Ok(())
                })
            }
        }
    }
}
