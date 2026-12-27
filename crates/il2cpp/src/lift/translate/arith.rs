//! Scalar and floating-point arithmetic, including ARM64 float rounding
//! instructions (`frint*`, `fcvt*`).

use super::*;

/// Code that pushes one value.
type Push<T> = Box<dyn Fn(&mut T)>;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// The type both operands of a comparison are read as, `ty` being one's.
    /// Whether two references are the same object is asked of any two;
    /// reading one as the other's class would test its class too.
    pub(super) fn compared_as(&mut self, op: &PcodeOp, ty: Option<Ty>) -> R<Option<Ty>> {
        if let Some(want) = &ty
            && is_ref(want)
        {
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                if !self.f.vn(x).is_constant()
                    && self
                        .ty(x)?
                        .is_some_and(|h| is_ref(&h) && !self.assignable_ref(&h, want))
                {
                    return Ok(Some(Ty::Primitive(kind::OBJECT)));
                }
            }
        }
        Ok(ty)
    }

    /// The type `op` reads its input `x` as when `x` holds the other kind
    /// of number: an integer of its size when `op` is an integer operation
    /// and `x` a float, a float when `op` is a float operation and `x` an
    /// integer (a float loaded from an integer's place, say). Registers
    /// hold bits; only conversion instructions change them, so the input
    /// is reinterpreted ([`super::values::bit_cast`]), never converted.
    pub(super) fn bits_ty(&mut self, op: &PcodeOp, x: VarnodeId) -> R<Option<Ty>> {
        let size = self.f.vn(x).get_size();
        if !matches!(size, 4 | 8) || self.f.vn(x).is_constant() {
            return Ok(None);
        }
        let float_op = matches!(
            op.code(),
            OpCode::FloatAdd
                | OpCode::FloatSub
                | OpCode::FloatMult
                | OpCode::FloatDiv
                | OpCode::FloatNeg
                | OpCode::FloatAbs
                | OpCode::FloatSqrt
                | OpCode::FloatCeil
                | OpCode::FloatFloor
                | OpCode::FloatRound
                | OpCode::FloatTrunc
                | OpCode::FloatNan
                | OpCode::FloatFloat2float
                | OpCode::FloatEqual
                | OpCode::FloatNotequal
                | OpCode::FloatLess
                | OpCode::FloatLessequal
        ) || (op.code() == OpCode::Callother
            && matches!(self.userop(op).as_str(), "NEON_fminnm" | "NEON_fmaxnm"));
        let int_op = matches!(
            op.code(),
            OpCode::IntAnd
                | OpCode::IntOr
                | OpCode::IntXor
                | OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntDiv
                | OpCode::IntSdiv
                | OpCode::IntRem
                | OpCode::IntSrem
                | OpCode::IntLeft
                | OpCode::IntRight
                | OpCode::IntSright
                | OpCode::IntNegate
                | OpCode::Int2comp
                | OpCode::IntEqual
                | OpCode::IntNotequal
                | OpCode::IntLess
                | OpCode::IntLessequal
                | OpCode::IntSless
                | OpCode::IntSlessequal
                | OpCode::IntZext
                | OpCode::IntSext
                | OpCode::Subpiece
                | OpCode::FloatInt2float
        );
        let have = self.ty(x)?;
        let float = |k: u8| Ty::Primitive(k);
        let bits = match have {
            Some(Ty::Primitive(k @ (kind::R4 | kind::R8))) if int_op => (k, int_ty(size)),
            Some(Ty::Primitive(k @ (kind::I4 | kind::U4 | kind::I8 | kind::U8))) if float_op => {
                (k, float(if size == 4 { kind::R4 } else { kind::R8 }))
            }
            _ => return Ok(None),
        };
        // A value in a register wider or narrower than its type.
        if self.size_of(&Ty::Primitive(bits.0)) != i64::from(size) {
            fail!("a float's bits read as an integer of another size or the other way");
        }
        Ok(Some(bits.1))
    }

    /// Whether bytes `shift..` of stack slot value `v` are what the slot
    /// held when the method began (a frame slot below the stack pointer):
    /// `v` is that input, or comes from it through copies, merges, calls
    /// that cannot write those bytes (`Indirect`), and stores of fewer
    /// bytes into the slot that keep its upper ones (`Piece(Subpiece(slot,
    /// k), low)` with `low` the `k` bytes below `shift`).
    fn frame_leftover(&mut self, v: VarnodeId, shift: i64, seen: &mut HashSet<VarnodeId>) -> bool {
        if self.space(v) != "stack" || seen.len() > 1 << 14 {
            return false;
        }
        // Around a loop: the merge brings nothing new.
        if !seen.insert(v) {
            return true;
        }
        let n = self.f.vn(v);
        if n.is_input() {
            return (n.get_offset() as i64) < 0;
        }
        let (offset, size) = (n.get_offset(), n.get_size());
        let Some(op) = self.def(v) else {
            return false;
        };
        let code = op.code();
        let inputs: Vec<VarnodeId> = (0..op.num_input()).map(|i| op.get_in(i)).collect();
        let same_slot = |t: &Self, x: VarnodeId| {
            t.space(x) == "stack"
                && t.f.vn(x).get_offset() == offset
                && t.f.vn(x).get_size() == size
        };
        match code {
            OpCode::Copy => {
                same_slot(self, inputs[0]) && self.frame_leftover(inputs[0], shift, seen)
            }
            OpCode::Indirect => {
                same_slot(self, inputs[0])
                    && !self.may_write_slot(inputs[1], offset, i64::from(size), shift)
                    && self.frame_leftover(inputs[0], shift, seen)
            }
            OpCode::Multiequal => inputs
                .iter()
                .all(|&x| same_slot(self, x) && self.frame_leftover(x, shift, seen)),
            OpCode::Piece => {
                let (high, low) = (inputs[0], inputs[1]);
                let k = i64::from(self.f.vn(low).get_size());
                if k > shift {
                    return false;
                }
                // The high part kept in place: bytes `k..` of the slot before.
                let Some(def) = self.def(high) else {
                    return false;
                };
                let (subpiece, from, at) =
                    (def.code() == OpCode::Subpiece, def.get_in(0), def.get_in(1));
                subpiece
                    && self.constant(at) == Some(k as u64)
                    && same_slot(self, from)
                    && self.frame_leftover(from, shift, seen)
            }
            _ => false,
        }
    }

    /// Whether what an `Indirect` of a stack slot stands for (`cause`, its
    /// second input) may write bytes `shift..` of the slot at `slot`, `size`
    /// bytes long: a store through a pointer, or a call given an address in
    /// the slot whose `out` or `ref` value reaches those bytes (to the
    /// slot's end when its type is not known).
    fn may_write_slot(&mut self, cause: VarnodeId, slot: u64, size: i64, shift: i64) -> bool {
        if self.space(cause) != "iop" {
            return true;
        }
        let call = PcodeOp::get_op_from_const(self.f.vn(cause).get_addr());
        let op = self.op(call);
        if !matches!(op.code(), OpCode::Call | OpCode::Callind) {
            return true;
        }
        let args: Vec<VarnodeId> = (1..op.num_input()).map(|i| op.get_in(i)).collect();
        for arg in args {
            let Ok(Some(Addr {
                base: Base::Stack(base),
                offset,
                index: None,
            })) = self.address(arg)
            else {
                continue;
            };
            let at = base.wrapping_add(offset as u64);
            let start = at.wrapping_sub(slot) as i64;
            if start >= size {
                continue;
            }
            let reach = match self.stack_types.get(&at).cloned() {
                Some(t) => self.size_of(&t),
                None if start < 0 => return true,
                None => size - start,
            };
            if start + reach > shift {
                return true;
            }
        }
        false
    }

    pub(super) fn arithmetic(&mut self, op: &PcodeOp) -> R<()> {
        let Some(v) = op.get_out() else {
            fail!("{:?} without an output", op.code())
        };
        // The reference a wider value's low bytes are (`x0:x1`).
        if self.reference_part(op)?.is_some() {
            self.load(op.get_in(0), None)?;
            return self.store(v);
        }
        // 128-bit integers: only the high half of a full 64x64 product
        // (`smulh` / `umulh`, as in division by a constant) has a CIL form.
        if !matches!(op.code(), OpCode::Subpiece | OpCode::Piece | OpCode::Copy)
            && (self.f.vn(v).get_size() > 8
                || (0..op.num_input()).any(|i| self.f.vn(op.get_in(i)).get_size() > 8))
        {
            if self.wide_product_operand(v) {
                // Read by the product itself, from the 64-bit value.
                return Ok(());
            }
            if let Some((signed, x, y)) = self.wide_product(v) {
                self.multiply_high(signed, x, y)?;
                return self.store(v);
            }
            fail!("integer arithmetic wider than 64 bits");
        }
        if let Some(b) = self.masked_bool(op)? {
            self.load(b, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            return self.store(v);
        }
        if let Some((object, class)) = self.type_test(op)? {
            let ty = self.rt.registration.ty(class);
            self.load(object, Some(&Ty::Primitive(kind::OBJECT)))?;
            let token = self.e.type_def_or_ref(&ty);
            self.asm.isinst(token);
            self.asm.ldnull();
            // cgt.un: not null; ceq: null.
            self.asm
                .compare(if op.code() == OpCode::IntEqual { 3 } else { 1 });
            return self.store(v);
        }
        // Only comparisons may take an object reference (with null or
        // another reference).
        if !matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
            for i in 0..op.num_input() {
                if self.ty(op.get_in(i))?.is_some_and(|t| is_ref(&t)) {
                    fail!("arithmetic on an object reference");
                }
            }
        }
        let size = self.f.vn(v).get_size();
        let a = op.get_in(0);
        let in_size = self.f.vn(a).get_size();
        // Operand type: what the inputs are, so `x == null` loads null. An
        // integer operation on a float takes its bits (a sign flip by xor,
        // a sign test), and a float operation on an integer's place the
        // float those bits are ([`Self::bits_ty`]).
        let operand = |t: &mut Self| -> R<Option<Ty>> {
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                if let Some(bits) = t.bits_ty(op, x)? {
                    return Ok(Some(bits));
                }
            }
            for i in 0..op.num_input() {
                // A struct of one field takes part as its field.
                if let Some(ty) = t.ty(op.get_in(i))?
                    && !t.is_struct(&ty)
                {
                    return Ok(Some(ty));
                }
            }
            Ok(None)
        };
        let binary = |t: &mut Self, il: u8| -> R<()> {
            let ty = operand(t)?;
            t.load(op.get_in(0), ty.as_ref())?;
            t.load(op.get_in(1), ty.as_ref())?;
            t.asm.binary(il);
            Ok(())
        };
        let compare = |t: &mut Self, il: u8, negate: bool, swap: bool| -> R<()> {
            let mut ty = operand(t)?;
            ty = t.compared_as(op, ty)?;
            let (x, y) = if swap {
                (op.get_in(1), op.get_in(0))
            } else {
                (op.get_in(0), op.get_in(1))
            };
            // Comparing a type parameter against null (or another value of
            // the same type parameter): box to `object` so CIL `ceq` is valid
            // for both reference and value type instantiations (`(object)x == null`
            // is false for `int 0`, unlike comparing against `default(T)`).
            if matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal)
                && let Some(ref tp @ (Ty::Var(_) | Ty::MVar(_))) = ty
            {
                let token = t.e.type_def_or_ref(tp);
                for v in [x, y] {
                    if t.f.vn(v).is_constant() {
                        if t.f.vn(v).get_offset() != 0 {
                            fail!("a non-null constant of a type parameter");
                        }
                        t.asm.ldnull();
                    } else {
                        t.load(v, Some(tp))?;
                        t.asm.box_(token);
                    }
                }
            } else {
                t.load(x, ty.as_ref())?;
                t.load(y, ty.as_ref())?;
            }
            t.asm.compare(il);
            if negate {
                t.asm.ldc_i4(0);
                t.asm.compare(1);
            }
            Ok(())
        };
        match op.code() {
            OpCode::IntAdd | OpCode::FloatAdd => binary(self, 0x58)?,
            OpCode::IntSub | OpCode::FloatSub => binary(self, 0x59)?,
            OpCode::IntMult | OpCode::FloatMult => binary(self, 0x5a)?,
            OpCode::IntSdiv | OpCode::FloatDiv => binary(self, 0x5b)?,
            OpCode::IntDiv => binary(self, 0x5c)?,
            OpCode::IntSrem => binary(self, 0x5d)?,
            OpCode::IntRem => binary(self, 0x5e)?,
            OpCode::IntAnd | OpCode::BoolAnd => binary(self, 0x5f)?,
            OpCode::IntOr | OpCode::BoolOr => binary(self, 0x60)?,
            OpCode::IntXor | OpCode::BoolXor => binary(self, 0x61)?,
            OpCode::IntLeft | OpCode::IntRight | OpCode::IntSright => {
                let count = self.constant(op.get_in(1));
                // `slot >> 32` of an 8-byte stack slot holding two `int`
                // locals reads the upper one.
                if op.code() == OpCode::IntRight
                    && count == Some(32)
                    && self.space(op.get_in(0)) == "stack"
                    && self.f.vn(op.get_in(0)).get_size() == 8
                    && let Some(hi) = self
                        .stack_types
                        .get(&self.f.vn(op.get_in(0)).get_offset().wrapping_add(4))
                        .cloned()
                    && matches!(hi, Ty::Primitive(kind::I4 | kind::U4))
                {
                    let at = self.f.vn(op.get_in(0)).get_offset().wrapping_add(4);
                    let local = self.stack_local(at, Some(&hi))?;
                    self.asm.ldloc(local);
                    self.asm.unary(0x6e); // conv.u8
                    return self.store(v);
                }
                // A right shift of a struct of several fields kept whole in
                // a variable (a `Nullable<int>` merged with null): the field
                // whose bytes it moves down, widened as the shift does.
                // Any other shift of such bytes has no C# form.
                let x = op.get_in(0);
                if self.ty(x)?.is_some_and(|t| self.is_struct(&t))
                    && self.struct_var_part(x, 0, i64::from(in_size))?.is_none()
                {
                    let in_width = i64::from(in_size);
                    let k = count.filter(|c| c % 8 == 0).map(|c| c as i64 / 8);
                    if let Some(k) = k
                        && k > 0
                        && k < in_width
                        && op.code() != OpCode::IntLeft
                        && let Some(p) = self.struct_var_part(x, k, in_width - k)?
                    {
                        let s = in_width - k;
                        let pty = self.part_ty(&p)?;
                        // A float field: its bits, widened as the shift does.
                        let float_bits = match pty {
                            Some(Ty::Primitive(kind::R4)) if s == 4 => Some(kind::I4),
                            _ => None,
                        };
                        if let Some(bits) = float_bits {
                            self.emit_part(&p, Some(&Ty::Primitive(bits)))?;
                            if size == 8 {
                                self.asm.unary(if op.code() == OpCode::IntSright {
                                    0x6a // conv.i8
                                } else {
                                    0x6e // conv.u8
                                });
                            }
                            return self.store(v);
                        }
                        if op.code() == OpCode::IntSright && self.sign_extendable(&p, s)? {
                            self.emit_part(&p, None)?;
                            if size == 8 {
                                self.asm.unary(0x6a); // conv.i8
                            }
                            return self.store(v);
                        }
                        if op.code() == OpCode::IntRight && self.is_zero_extendable_scalar(&pty) {
                            self.emit_zero_extended_part(&p, s, false, i64::from(size), None)?;
                            return self.store(v);
                        }
                    }
                    fail!("a shift of a struct's bytes");
                }
                // A shift by 32 or more needs a 64-bit value: CIL (and C#)
                // shift a 32-bit one by the count's low 5 bits.
                if count.is_some_and(|c| c >= 32) {
                    let wide = match self.ty(op.get_in(0))? {
                        Some(t) => self.size_of(&t) >= 8,
                        None => self.f.vn(op.get_in(0)).get_size() >= 8,
                    };
                    let held_narrow = matches!(self.holder_of(op.get_in(0)), Ok(Holder::Local(l))
                        if self.local_types.get(&l).is_some_and(|t| self.size_of(t) < 8));
                    if !wide || held_narrow {
                        fail!("a shift by 32 or more of a 32-bit value");
                    }
                }
                let bits = self.bits_ty(op, op.get_in(0))?;
                self.load(op.get_in(0), bits.as_ref())?;
                self.load(op.get_in(1), Some(&Ty::Primitive(kind::I4)))?;
                if self.f.vn(op.get_in(1)).get_size() == 8 {
                    self.asm.unary(0x69);
                }
                self.asm.binary(match op.code() {
                    OpCode::IntLeft => 0x62,
                    OpCode::IntSright => 0x63,
                    _ => 0x64,
                });
            }
            OpCode::Int2comp | OpCode::FloatNeg => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(0x65);
            }
            OpCode::IntNegate => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(0x66);
            }
            OpCode::BoolNegate => {
                let src = self.resolve_alias(a);
                let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
                if let Some(&def) = self.deferred_vn.get(&src) {
                    let dop = self.op(def);
                    if dop.code() == OpCode::BoolNegate
                        && self.ty(dop.get_in(0))? == bool_ty
                        && self.deferred_emitted.insert(def)
                    {
                        self.load(dop.get_in(0), bool_ty.as_ref())?;
                        return self.store(v);
                    }
                    if dop.code() == OpCode::IntEqual && self.type_test(dop)?.is_none() {
                        let (x, y) = (dop.get_in(0), dop.get_in(1));
                        let inner = if self.constant(y) == Some(0) && self.ty(x)? == bool_ty {
                            Some(x)
                        } else if self.constant(x) == Some(0) && self.ty(y)? == bool_ty {
                            Some(y)
                        } else {
                            None
                        };
                        if let Some(inner) = inner
                            && self.deferred_emitted.insert(def)
                        {
                            self.load(inner, bool_ty.as_ref())?;
                            return self.store(v);
                        }
                    }
                }
                self.load(a, None)?;
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntEqual => {
                let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
                let (x, y) = (op.get_in(0), op.get_in(1));
                let bool_arg = if self.constant(y) == Some(0) && self.ty(x)? == bool_ty {
                    Some(x)
                } else if self.constant(x) == Some(0) && self.ty(y)? == bool_ty {
                    Some(y)
                } else {
                    None
                };
                if let Some(b) = bool_arg {
                    let sb = self.resolve_alias(b);
                    if let Some(&def) = self.deferred_vn.get(&sb) {
                        let dop = self.op(def);
                        if dop.code() == OpCode::BoolNegate
                            && self.ty(dop.get_in(0))? == bool_ty
                            && self.deferred_emitted.insert(def)
                        {
                            self.load(dop.get_in(0), bool_ty.as_ref())?;
                            return self.store(v);
                        }
                        if dop.code() == OpCode::IntEqual && self.type_test(dop)?.is_none() {
                            let (ix, iy) = (dop.get_in(0), dop.get_in(1));
                            let inner = if self.constant(iy) == Some(0) && self.ty(ix)? == bool_ty {
                                Some(ix)
                            } else if self.constant(ix) == Some(0) && self.ty(iy)? == bool_ty {
                                Some(iy)
                            } else {
                                None
                            };
                            if let Some(inner) = inner
                                && self.deferred_emitted.insert(def)
                            {
                                self.load(inner, bool_ty.as_ref())?;
                                return self.store(v);
                            }
                        }
                    }
                }
                compare(self, 1, false, false)?;
            }
            OpCode::FloatEqual
            | OpCode::FloatNotequal
            | OpCode::FloatLess
            | OpCode::FloatLessequal => {
                let want_nan = self.float_compare_want_nan(op);
                let (il, negate) = Self::float_compare_il(op.code(), false, want_nan);
                self.float_cmp_nan
                    .insert(v, Self::il_compare_nan_truth(il, negate));
                compare(self, il, negate, false)?;
            }
            OpCode::IntNotequal => {
                let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
                let (x, y) = (op.get_in(0), op.get_in(1));
                if self.constant(y) == Some(0) && self.ty(x)? == bool_ty {
                    self.load(x, bool_ty.as_ref())?;
                } else if self.constant(x) == Some(0) && self.ty(y)? == bool_ty {
                    self.load(y, bool_ty.as_ref())?;
                } else {
                    compare(self, 1, true, false)?;
                }
            }
            OpCode::IntSless => compare(self, 4, false, false)?,
            OpCode::IntLess => compare(self, 5, false, false)?,
            OpCode::IntSlessequal => compare(self, 2, true, false)?,
            OpCode::IntLessequal => compare(self, 3, true, false)?,
            OpCode::FloatNan => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.load(a, bits.as_ref())?;
                self.asm.compare(1);
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntZext => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0xd2, // conv.u1
                    (2, _) if size <= 4 => 0xd1, // conv.u2
                    (_, 8) => 0x6e,              // conv.u8
                    _ => 0x6d,                   // conv.u4
                });
            }
            OpCode::IntSext => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0x67, // conv.i1
                    (2, _) if size <= 4 => 0x68, // conv.i2
                    (_, 8) => 0x6a,              // conv.i8
                    _ => 0x69,                   // conv.i4
                });
            }
            OpCode::Subpiece => {
                let shift = self.constant(op.get_in(1)).unwrap_or(0);
                // The upper bytes of a frame slot as the method found it
                // (Ghidra keeps them in place when the code stores fewer
                // bytes into the slot): what an earlier call left there,
                // which nothing reads for a value. IL locals start zeroed,
                // and the slot's own variable does not have these bytes, so
                // they are 0, not that variable shifted (which CIL would
                // shift by the count's low bits).
                if shift >= 4
                    && self.space(a) == "stack"
                    && self.space(v) == "stack"
                    && self.f.vn(v).get_offset() == self.f.vn(a).get_offset().wrapping_add(shift)
                    && self.frame_leftover(a, shift as i64, &mut HashSet::default())
                {
                    if size == 8 {
                        self.asm.ldc_i8(0);
                    } else {
                        self.asm.ldc_i4(0);
                    }
                    return self.store(v);
                }
                // Bytes of a struct of several fields kept whole in a variable
                // (a merge of two `Vector2`s, say): the field they are, read
                // as the integer the bytes make.
                if self.ty(a)?.is_some_and(|t| self.is_struct(&t))
                    && self.struct_var_part(a, 0, i64::from(in_size))?.is_none()
                {
                    match self.struct_var_part(a, shift as i64, i64::from(size))? {
                        Some(p) => {
                            self.emit_part(&p, Some(&int_ty(size)))?;
                            return self.store(v);
                        }
                        None => fail!("bytes of a struct of several fields"),
                    }
                }
                // Bytes of a stack variable that are a variable of their own
                // (an `out` argument's, say): that variable.
                if self.space(a) == "stack" {
                    let start = self.f.vn(a).get_offset();
                    let inner: Vec<u64> = self
                        .stack_types
                        .keys()
                        .copied()
                        .filter(|&k| {
                            k != start
                                && k.wrapping_sub(start) < u64::from(self.f.vn(a).get_size() as u32)
                        })
                        .collect();
                    if !inner.is_empty() {
                        let at = start.wrapping_add(shift);
                        let fits = self
                            .stack_types
                            .get(&at)
                            .is_some_and(|t| self.size_of(t) == i64::from(size));
                        if !fits {
                            fail!("part of a stack variable that holds several");
                        }
                        let ty = self.stack_types.get(&at).cloned();
                        let local = self.stack_local(at, ty.as_ref())?;
                        // Already in the variable the result goes to.
                        if matches!(self.holder_of(v)?, Holder::Local(l) if l == local) {
                            return Ok(());
                        }
                        self.asm.ldloc(local);
                        return self.store(v);
                    }
                }
                // Bytes of the high half of a 128-bit product, which the
                // product's variable keeps (see `multiply_high`).
                if let Some((signed, _, _)) = self.wide_product(a) {
                    if shift < 8 || shift + u64::from(size as u32) > 16 {
                        fail!("low bytes of a 128-bit product");
                    }
                    let bits = self.bits_ty(op, a)?;
                    self.load(a, bits.as_ref())?;
                    if shift > 8 {
                        self.asm.ldc_i4(((shift - 8) * 8) as i32);
                        self.asm.binary(if signed { 0x63 } else { 0x64 });
                    }
                } else {
                    // A shift past the loaded value's width: CIL masks the
                    // count, so the bytes would come from the wrong place.
                    // Not checked for a stack slot's upper bytes kept in
                    // place (Ghidra's model of a narrower store into the
                    // slot, or of the frame at entry): the bytes are their
                    // own stack variable, which the slot's type leaves out.
                    let in_place = self.space(a) == "stack"
                        && self.space(v) == "stack"
                        && self.f.vn(v).get_offset()
                            == self.f.vn(a).get_offset().wrapping_add(shift);

                    // (Only a shift by 4 bytes or more can be past it, the
                    // IL stack holding at least 4.)
                    if shift >= 4 && !in_place {
                        let typed = match self.ty(a)? {
                            Some(t) if !self.is_struct(&t) && !is_ref(&t) => Some(self.size_of(&t)),
                            _ => None,
                        };
                        let held = self
                            .key(self.resolve_alias(a))
                            .and_then(|h| self.local_of.get(&h))
                            .and_then(|l| self.local_types.get(l))
                            .filter(|t| !self.is_struct(t) && !is_ref(t))
                            .map(|t| self.size_of(t));
                        let width = typed.into_iter().chain(held).min();
                        if width.is_some_and(|w| shift as i64 >= w) {
                            fail!("bytes past the width of the value they come from");
                        }
                    }
                    // Bytes past the width of the variable the value itself
                    // is kept in (a stack slot's upper bytes kept in place
                    // included): the variable does not have them.
                    if shift >= 4
                        && self
                            .key(a)
                            .and_then(|h| self.local_of.get(&h))
                            .and_then(|l| self.local_types.get(l))
                            .filter(|t| !self.is_struct(t) && !is_ref(t))
                            .is_some_and(|t| shift as i64 >= self.size_of(t))
                    {
                        fail!("bytes past the width of the variable the value is kept in");
                    }
                    let bits = self.bits_ty(op, a)?;
                    self.load(a, bits.as_ref())?;
                    if shift != 0 {
                        self.asm.ldc_i4((shift * 8) as i32);
                        self.asm.binary(0x64);
                    }
                }
                self.asm.unary(match size {
                    1 => 0xd2,
                    2 => 0xd1,
                    4 => 0x69,
                    _ => 0x6a,
                });
            }
            OpCode::FloatInt2float => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatFloat2float => {
                let bits = self.bits_ty(op, a)?;
                self.load(a, bits.as_ref())?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatTrunc => {
                match self
                    .rt
                    .arch
                    .float_op(self.rt.image, self.code_address(op.get_addr().get_offset()))
                {
                    Some(FloatOp::FloatToFloat { kind, single }) => {
                        self.emit_float_round(a, in_size, kind, single)?;
                    }
                    Some(FloatOp::FloatToInt {
                        kind,
                        unsigned,
                        wide,
                    }) => {
                        if kind == FloatRoundKind::Trunc {
                            let bits = self.bits_ty(op, a)?;
                            self.load(a, bits.as_ref())?;
                        } else {
                            self.emit_float_round(a, in_size, kind, false)?;
                        }
                        self.asm.unary(match (unsigned, wide) {
                            (false, false) => 0x69, // conv.i4
                            (false, true) => 0x6a,  // conv.i8
                            (true, false) => 0x6d,  // conv.u4
                            (true, true) => 0x6e,   // conv.u8
                        });
                    }
                    None => {
                        let bits = self.bits_ty(op, a)?;
                        self.load(a, bits.as_ref())?;
                        self.asm.unary(if size == 8 { 0x6a } else { 0x69 });
                    }
                }
            }
            // `Math.Abs`, which only clears the sign as the code does.
            OpCode::FloatAbs => {
                let ty = Ty::Primitive(if size == 4 { kind::R4 } else { kind::R8 });
                let abs = self
                    .rt
                    .library_method("Math", "Abs", std::slice::from_ref(&ty))
                    .ok_or("Math.Abs")?;
                self.load(a, Some(&ty))?;
                let token = self.method_token(abs, None);
                self.asm.call(token, false, 1, true);
            }
            // `Math.Sqrt`: a single's square root is the double's rounded,
            // the double having more than twice its precision.
            OpCode::FloatSqrt => {
                let double = Ty::Primitive(kind::R8);
                let sqrt = self
                    .rt
                    .library_method("Math", "Sqrt", std::slice::from_ref(&double))
                    .ok_or("Math.Sqrt")?;
                self.load(
                    a,
                    Some(&Ty::Primitive(if size == 4 { kind::R4 } else { kind::R8 })),
                )?;
                if size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                let token = self.method_token(sqrt, None);
                self.asm.call(token, false, 1, true);
                if size == 4 {
                    self.asm.unary(0x6b); // conv.r4
                }
            }
            OpCode::FloatCeil => {
                self.emit_float_round(a, in_size, FloatRoundKind::Ceil, size == 4)?;
            }
            OpCode::FloatFloor => {
                self.emit_float_round(a, in_size, FloatRoundKind::Floor, size == 4)?;
            }
            OpCode::FloatRound => {
                self.emit_float_round(a, in_size, FloatRoundKind::NearestEven, size == 4)?;
            }
            OpCode::Callother => {
                let name = self.userop(op);
                if matches!(name.as_str(), "NEON_fminnm" | "NEON_fmaxnm")
                    && op.num_input() == 3
                    && matches!(size, 4 | 8)
                {
                    let is_max = name == "NEON_fmaxnm";
                    let ty = Ty::Primitive(if size == 4 { kind::R4 } else { kind::R8 });
                    let x = op.get_in(1);
                    let y = op.get_in(2);
                    let tx = self.temp(&ty);
                    let ty_loc = self.temp(&ty);
                    let res = self.temp(&ty);
                    self.load(x, Some(&ty))?;
                    self.asm.stloc(tx);
                    self.load(y, Some(&ty))?;
                    self.asm.stloc(ty_loc);
                    // ARM64 `fminnm` / `fmaxnm` (IEEE-754 minNum/maxNum):
                    // return the non-NaN operand if one is NaN, else min/max.
                    let cmp_il = if is_max { 2 } else { 4 }; // cgt / clt
                    let x_finite = self.is_finite_float_const(x);
                    let y_finite = self.is_finite_float_const(y);
                    let take_a = self.asm.label();
                    let done = self.asm.label();
                    if y_finite {
                        // `y` is finite: if `x` is NaN, `cmp_il` is false and we pick `y`.
                        self.asm.ldloc(tx);
                        self.asm.ldloc(ty_loc);
                        self.asm.compare(cmp_il);
                        self.asm.brtrue(take_a);
                        self.asm.ldloc(ty_loc);
                        self.asm.stloc(res);
                        self.asm.br(done);
                        self.asm.place(take_a);
                        self.asm.ldloc(tx);
                        self.asm.stloc(res);
                        self.asm.place(done);
                    } else if x_finite {
                        // `x` is finite: if `y` is NaN, `cmp_il` is false and we pick `x`.
                        self.asm.ldloc(ty_loc);
                        self.asm.ldloc(tx);
                        self.asm.compare(cmp_il);
                        self.asm.brtrue(take_a);
                        self.asm.ldloc(tx);
                        self.asm.stloc(res);
                        self.asm.br(done);
                        self.asm.place(take_a);
                        self.asm.ldloc(ty_loc);
                        self.asm.stloc(res);
                        self.asm.place(done);
                    } else {
                        // Neither is known finite: take `x` if `x < y` (or `x > y`) or if `y` is NaN.
                        self.asm.ldloc(tx);
                        self.asm.ldloc(ty_loc);
                        self.asm.compare(cmp_il);
                        self.asm.brtrue(take_a);
                        self.asm.ldloc(ty_loc);
                        self.asm.ldloc(ty_loc);
                        self.asm.compare(1); // ceq: false iff `ty_loc` is NaN
                        self.asm.brfalse(take_a);
                        self.asm.ldloc(ty_loc);
                        self.asm.stloc(res);
                        self.asm.br(done);
                        self.asm.place(take_a);
                        self.asm.ldloc(tx);
                        self.asm.stloc(res);
                        self.asm.place(done);
                    }
                    self.asm.ldloc(res);
                } else {
                    fail!("p-code Callother {name}");
                }
            }
            other => fail!("p-code {other:?}"),
        }
        // Narrow results keep their width.
        if matches!(
            op.code(),
            OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::Int2comp
                | OpCode::IntNegate
        ) {
            match size {
                1 => self.asm.unary(0xd2),
                2 => self.asm.unary(0xd1),
                _ => {}
            }
        }
        self.store(v)
    }

    /// Emits a floating-point round-to-integral operation for `a` (`in_size`
    /// bytes, 4 or 8), leaving a `float` (when `out_single`) or `double` on
    /// the IL evaluation stack.
    fn emit_float_round(
        &mut self,
        a: VarnodeId,
        in_size: i32,
        kind: FloatRoundKind,
        out_single: bool,
    ) -> R<()> {
        let in_ty = Ty::Primitive(if in_size == 4 { kind::R4 } else { kind::R8 });
        let double = Ty::Primitive(kind::R8);
        match kind {
            FloatRoundKind::Ceil | FloatRoundKind::Floor | FloatRoundKind::NearestEven => {
                let name = match kind {
                    FloatRoundKind::Ceil => "Ceiling",
                    FloatRoundKind::Floor => "Floor",
                    FloatRoundKind::NearestEven => "Round",
                    _ => unreachable!(),
                };
                let m = self
                    .rt
                    .library_method("Math", name, std::slice::from_ref(&double))
                    .ok_or(name)?;
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 1, true);
            }
            FloatRoundKind::NearestAway => {
                let mid = self
                    .rt
                    .library_type("MidpointRounding")
                    .ok_or("MidpointRounding")?;
                let mid_ty = Ty::Def {
                    def: mid,
                    value_type: true,
                };
                let m = self
                    .rt
                    .library_method("Math", "Round", &[double, mid_ty])
                    .ok_or("Math.Round")?;
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                self.asm.ldc_i4(1); // MidpointRounding.AwayFromZero
                let token = self.method_token(m, None);
                self.asm.call(token, false, 2, true);
            }
            FloatRoundKind::Trunc => {
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                if let Some(m) =
                    self.rt
                        .library_method("Math", "Truncate", std::slice::from_ref(&double))
                {
                    let token = self.method_token(m, None);
                    self.asm.call(token, false, 1, true);
                } else {
                    let tmp = self.temp(&double);
                    self.asm.stloc(tmp);
                    self.asm.ldloc(tmp);
                    self.asm.ldloc(tmp);
                    self.asm.ldc_r8(1.0);
                    self.asm.binary(0x5d); // rem
                    self.asm.binary(0x59); // sub
                }
            }
        }
        if out_single {
            self.asm.unary(0x6b); // conv.r4
        }
        Ok(())
    }

    /// Truth value of a CIL compare opcode (`1=ceq`, `2=cgt`, `3=cgt.un`,
    /// `4=clt`, `5=clt.un`) with optional boolean negation on NaN inputs.
    pub(super) fn il_compare_nan_truth(il: u8, negate: bool) -> bool {
        matches!(il, 3 | 5) ^ negate
    }

    /// Whether operand `x` of a previously emitted float comparison can safely
    /// be re-loaded at a later `Cbranch` (i.e. it is a constant, an unmodified
    /// input parameter, or a single-definition local not taken from the stack).
    pub(super) fn can_reload_float_operand(&self, x: VarnodeId) -> bool {
        let x = self.resolve_alias(x);
        if self.f.vn(x).is_constant() {
            return true;
        }
        if self.deferred_vn.contains_key(&x) || self.taken.contains(&x) {
            return false;
        }
        if self.is_reg_input(x) {
            return self
                .key(x)
                .is_none_or(|h| self.members.get(&h).is_none_or(|m| m.len() == 1));
        }
        self.key(x)
            .is_some_and(|h| self.members.get(&h).is_some_and(|m| m.len() == 1))
    }

    /// Maps a Ghidra float comparison `code` with boolean inversion `flip` and
    /// desired NaN truth value `want_nan` to `(il_compare_opcode, negate)` for
    /// the original `(in0, in1)` operand order.
    ///
    /// CIL compare opcodes: `1 = ceq`, `2 = cgt`, `3 = cgt.un`, `4 = clt`,
    /// `5 = clt.un`. On NaN, `ceq`/`cgt`/`clt` push `0` and `cgt.un`/`clt.un`
    /// push `1`, giving an exact bijection for all ordered and unordered
    /// relations.
    pub(super) fn float_compare_il(code: OpCode, flip: bool, want_nan: Option<bool>) -> (u8, bool) {
        match (code, flip) {
            // Finite: a < b
            (OpCode::FloatLess, false) => match want_nan {
                Some(true) => (5, false),         // clt.un -> !(a >= b)
                Some(false) | None => (4, false), // clt -> a < b
            },
            // Finite: a >= b
            (OpCode::FloatLess, true) => match want_nan {
                Some(false) => (5, true),       // !clt.un -> a >= b
                Some(true) | None => (4, true), // !clt -> !(a < b)
            },
            // Finite: a <= b
            (OpCode::FloatLessequal, false) => match want_nan {
                Some(true) => (2, true),         // !cgt -> !(a > b)
                Some(false) | None => (3, true), // !cgt.un -> a <= b
            },
            // Finite: a > b
            (OpCode::FloatLessequal, true) => match want_nan {
                Some(false) => (2, false),       // cgt -> a > b
                Some(true) | None => (3, false), // cgt.un -> !(a <= b)
            },
            // Finite: a == b
            (OpCode::FloatEqual, false) | (OpCode::FloatNotequal, true) => (1, false),
            // Finite: a != b
            (OpCode::FloatEqual, true) | (OpCode::FloatNotequal, false) => (1, true),
            _ => unreachable!("non-float comparison opcode: {code:?}"),
        }
    }

    /// Whether `v` is a constant, or a copy of one, that is a number.
    fn is_finite_float_const(&self, mut v: VarnodeId) -> bool {
        for _ in 0..4 {
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                _ => break,
            }
        }
        let n = self.f.vn(v);
        if !n.is_constant() {
            return false;
        }
        let bits = n.get_offset();
        match n.get_size() {
            4 => !f32::from_bits(bits as u32).is_nan(),
            8 => !f64::from_bits(bits).is_nan(),
            _ => false,
        }
    }

    /// Whether the machine instruction at `cbranch_op` jumps to `Cbranch`'s
    /// true outgoing edge (`fb.get_out(1)`) when the float operands are NaN.
    pub(super) fn cbranch_float_jump_on_nan(
        &self,
        cbranch_op: &PcodeOp,
        cmp_op: &PcodeOp,
        flip: bool,
    ) -> Option<bool> {
        let parent = cbranch_op.get_parent()?;
        let fb = self.f.block(parent);
        if fb.size_out() != 2 {
            return None;
        }
        let false_blk = fb.get_out(0);
        let true_blk = fb.get_out(1);
        let addr = cbranch_op.get_addr().get_offset();
        let instr = self
            .rt
            .arch
            .float_cond_instr(self.rt.image, self.code_address(addr))?;
        match instr {
            FloatCondInstr::Branch { target, nan_true } => {
                let target = self.splices.map_or(target, |s| s.target(addr, target));
                let fb_true = self.f.block(true_blk);
                let fb_false = self.f.block(false_blk);
                let t_start =
                    (!fb_true.get_start().is_invalid()).then(|| fb_true.get_start().get_offset());
                let f_start =
                    (!fb_false.get_start().is_invalid()).then(|| fb_false.get_start().get_offset());
                if t_start == Some(target) && f_start != Some(target) {
                    Some(nan_true)
                } else if f_start == Some(target) && t_start != Some(target) {
                    Some(!nan_true)
                } else if f_start == Some(addr + 4) && t_start != Some(addr + 4) {
                    Some(nan_true)
                } else if t_start == Some(addr + 4) && f_start != Some(addr + 4) {
                    Some(!nan_true)
                } else {
                    // Ghidra moved the first instruction of both blocks away
                    // and may have swapped the ways, so the target it keeps
                    // says nothing.
                    None
                }
            }
            // The condition a `fccmp` compares under: its two ways are not
            // where the machine code jumps, so only the code says it.
            FloatCondInstr::CondCompare { .. } => self
                .float_order_nan_at(cmp_op, addr)
                .map(|holds| holds ^ flip),
            FloatCondInstr::Select { nan_true } => {
                // Ghidra puts selects on the same flags in one block, where
                // the edges may be those of another select. The condition
                // code says it for `<` and `<=`.
                if let Some(holds) = self.float_order_nan_at(cmp_op, addr) {
                    return Some(holds ^ flip);
                }
                let fb_false = self.f.block(false_blk);
                let fb_true = self.f.block(true_blk);
                let false_to_true = fb_false.size_out() == 1 && fb_false.get_out(0) == true_blk;
                let true_to_false = fb_true.size_out() == 1 && fb_true.get_out(0) == false_blk;
                if false_to_true && !true_to_false {
                    Some(nan_true)
                } else if true_to_false && !false_to_true {
                    Some(!nan_true)
                } else {
                    None
                }
            }
            FloatCondInstr::MinMax { is_nm, .. } => {
                let fb_false = self.f.block(false_blk);
                let fb_true = self.f.block(true_blk);
                let false_to_true = fb_false.size_out() == 1 && fb_false.get_out(0) == true_blk;
                let true_to_false = fb_true.size_out() == 1 && fb_true.get_out(0) == false_blk;
                if false_to_true == true_to_false {
                    return None;
                }
                let skip_is_true = false_to_true;
                let else_blk = if skip_is_true { false_blk } else { true_blk };
                let mut else_src = None;
                let mut cur = self.f.block(else_blk).get_op_list().front();
                while let Some(oid) = cur {
                    let eop = self.op(oid);
                    if matches!(eop.code(), OpCode::Copy | OpCode::Cast) {
                        else_src = Some(eop.get_in(0));
                        break;
                    }
                    cur = self.f.obank.next_in_list(oid, PcodeOp::BASIC_LIST);
                }
                let else_src = else_src?;
                let else_is_finite_const = self.is_finite_float_const(else_src);
                let (a, b) = (cmp_op.get_in(0), cmp_op.get_in(1));
                let a_const = self.is_finite_float_const(a);
                let b_const = self.is_finite_float_const(b);
                let other_is_finite_const = if else_is_finite_const {
                    a_const && b_const
                } else {
                    a_const || b_const
                };
                if is_nm {
                    if else_is_finite_const && !other_is_finite_const {
                        // Prefer the finite constant in `else_blk` when the variable is NaN.
                        Some(!skip_is_true)
                    } else if !else_is_finite_const && other_is_finite_const {
                        // Prefer the finite constant kept on the skip edge when the variable is NaN.
                        Some(skip_is_true)
                    } else {
                        None
                    }
                } else if else_is_finite_const && !other_is_finite_const {
                    // NaN-propagating FMAX/FMIN: keep the NaN variable on the skip edge.
                    Some(skip_is_true)
                } else if !else_is_finite_const && other_is_finite_const {
                    // NaN-propagating FMAX/FMIN: take `else_blk` holding the NaN variable.
                    Some(!skip_is_true)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// What `cmp_op` is for NaNs to the instruction at `addr`, which reads
    /// the flags of its compare.
    fn float_order_nan_at(&self, cmp_op: &PcodeOp, addr: u64) -> Option<bool> {
        let strict = strict_float_order(cmp_op)?;
        let address = self.code_address(addr);
        let conds = self.rt.arch.float_flag_conds(self.rt.image, address);
        arm64_float_order_nan(*conds.first()?, strict)
    }

    /// What `cmp_op` is for NaNs, from the conditions the machine code reads
    /// the flags of its compare with. Ghidra writes `!(a < b)` as `b <= a`,
    /// which only the condition code tells apart.
    pub(super) fn float_compare_flags_nan(&self, cmp_op: &PcodeOp) -> Option<bool> {
        let strict = strict_float_order(cmp_op)?;
        let address = self.code_address(cmp_op.get_addr().get_offset());
        let mut found = self
            .rt
            .arch
            .float_flag_conds(self.rt.image, address)
            .into_iter()
            .filter_map(|c| arm64_float_order_nan(c, strict));
        let Some(first) = found.next() else {
            let float_register = |v| {
                let name = self.register(v)?;
                name.strip_prefix(['s', 'd'])?.parse().ok()
            };
            return self.rt.arch.moved_float_order_nan(
                self.rt.image,
                address,
                float_register(cmp_op.get_in(0)),
                float_register(cmp_op.get_in(1)),
                strict,
            );
        };
        found.all(|x| x == first).then_some(first)
    }

    /// Recovers the NaN truth value of `cmp_op` when it produces a boolean via
    /// `CSET`/`CSETM` (either directly at `cset`'s address or at `fcmp`'s
    /// address immediately preceding `cset`).
    pub(super) fn float_compare_cset_nan(&self, cmp_op: &PcodeOp) -> Option<bool> {
        // Written to the flags themselves, for code several compares reach.
        let out = cmp_op.get_out()?;
        let flag = self.register(out);
        let merged = self.f.vn(out).descend().iter().any(|&o| {
            let user = self.f.op(o);
            user.code() == OpCode::Multiequal
                && user.get_out().is_some_and(|m| self.register(m) == flag)
        });
        if merged {
            match (cmp_op.code(), flag.as_deref()) {
                (OpCode::FloatLessequal, Some("CY")) => return Some(true),
                (OpCode::FloatLess, Some("NG")) => return Some(false),
                _ => {}
            }
        }
        let cmp_addr = self.code_address(cmp_op.get_addr().get_offset());
        let (cset_addr, cset_nan_true) =
            match self.rt.arch.float_cond_instr(self.rt.image, cmp_addr)? {
                FloatCondInstr::Cset { nan_true } => (cmp_addr, nan_true),
                FloatCondInstr::Compare => {
                    self.rt.arch.next_cset_after_fcmp(self.rt.image, cmp_addr)?
                }
                _ => return None,
            };
        // The `cset` may follow the compare for another reader of the flags.
        let of_cset = self.f.vn(out).descend().iter().any(|&o| {
            let at = self.code_address(self.op(o).get_addr().get_offset());
            at == cmp_addr || at == cset_addr
        });
        if !of_cset && let Some(nan) = self.float_compare_flags_nan(cmp_op) {
            return Some(nan);
        }
        // If SLEIGH/Ghidra placed a `BoolNegate` at `cmp_addr` or `cset_addr`
        // as part of the `cset` lowering itself, flip `cset_nan_true` so the
        // pre-negation compare produces the right final value after negation.
        let mut neg = false;
        let mut cur = cmp_op.get_out()?;
        for _ in 0..4 {
            let users = self.f.vn(cur).descend();
            if users.len() != 1 {
                break;
            }
            let uop = self.op(users[0]);
            let uaddr = self.code_address(uop.get_addr().get_offset());
            if uaddr != cmp_addr && uaddr != cset_addr {
                break;
            }
            match uop.code() {
                OpCode::BoolNegate => {
                    neg = !neg;
                    cur = uop.get_out()?;
                }
                OpCode::Copy | OpCode::Cast => {
                    cur = uop.get_out()?;
                }
                _ => break,
            }
        }
        Some(cset_nan_true ^ neg)
    }

    /// What `cmp_op` is for NaNs when it is one half of a condition, as
    /// `x < y` in the `x == y || x < y` of a `gt` or `ls`. A branch that reads
    /// the same compare alone may need the opposite, and compares again.
    fn float_compare_half_nan(&self, cmp_op: &PcodeOp) -> Option<bool> {
        let strict = strict_float_order(cmp_op)?;
        let mut found = None;
        let mut todo = vec![cmp_op.get_out()?];
        for _ in 0..8 {
            let Some(v) = todo.pop() else {
                break;
            };
            for &user in self.f.vn(v).descend() {
                let user = self.op(user);
                match user.code() {
                    OpCode::BoolNegate | OpCode::Copy => todo.extend(user.get_out()),
                    OpCode::BoolOr | OpCode::BoolAnd
                        if (0..2).any(|k| self.is_float_equality_of(user.get_in(k), cmp_op)) =>
                    {
                        let at = self.code_address(user.get_addr().get_offset());
                        for cond in self.rt.arch.float_flag_conds(self.rt.image, at) {
                            let Some(nan) = arm64_float_half_nan(cond, strict) else {
                                continue;
                            };
                            if *found.get_or_insert(nan) != nan {
                                return None;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        found
    }

    /// Whether `v` says if the operands of the compare `cmp_op` are equal.
    fn is_float_equality_of(&self, mut v: VarnodeId, cmp_op: &PcodeOp) -> bool {
        for _ in 0..4 {
            let Some(op) = self.def(v) else {
                return false;
            };
            match op.code() {
                OpCode::BoolNegate | OpCode::Copy => v = op.get_in(0),
                OpCode::FloatEqual | OpCode::FloatNotequal => {
                    let (a, b) = (cmp_op.get_in(0), cmp_op.get_in(1));
                    let same = |x: VarnodeId, y: VarnodeId| {
                        let constant = self.constant(x);
                        x == y || constant.is_some() && constant == self.constant(y)
                    };
                    let (x, y) = (op.get_in(0), op.get_in(1));
                    return same(x, a) && same(y, b) || same(x, b) && same(y, a);
                }
                _ => return false,
            }
        }
        false
    }

    /// Recovers the desired NaN truth value for a non-deferred float
    /// comparison emitted directly by [`Self::arithmetic`].
    fn float_compare_want_nan(&self, cmp_op: &PcodeOp) -> Option<bool> {
        let out = cmp_op.get_out()?;
        if let Some(half) = self.float_compare_half_nan(cmp_op) {
            return Some(half);
        }
        // First trace through copies/negations to consumer `Cbranch` ops (e.g.
        // when `fcmp` is separated from `b.cond` by `sdiv` or other ops).
        let mut stack: Vec<(VarnodeId, bool, u8)> = vec![(out, false, 0)];
        let mut seen: HashSet<(VarnodeId, bool)> = HashSet::default();
        let mut branch_want: Option<bool> = None;
        let mut saw_branch = false;
        let mut all_branches = true;
        while let Some((vn, neg, depth)) = stack.pop() {
            if !seen.insert((vn, neg)) {
                continue;
            }
            let users = self.f.vn(vn).descend();
            if users.is_empty() || depth >= 8 {
                all_branches = false;
                break;
            }
            for &uid in users {
                let uop = self.op(uid);
                match uop.code() {
                    OpCode::Cbranch if uop.get_in(1) == vn => {
                        let Some(jump_on_nan) = self.cbranch_float_jump_on_nan(
                            uop,
                            cmp_op,
                            uop.is_boolean_flip() ^ neg,
                        ) else {
                            all_branches = false;
                            break;
                        };
                        let val_on_nan = jump_on_nan ^ uop.is_boolean_flip() ^ neg;
                        match branch_want {
                            None => {
                                branch_want = Some(val_on_nan);
                                saw_branch = true;
                            }
                            Some(prev) if prev == val_on_nan => {}
                            Some(_) => {
                                all_branches = false;
                                break;
                            }
                        }
                    }
                    OpCode::Copy | OpCode::Cast => {
                        if let Some(o) = uop.get_out() {
                            stack.push((o, neg, depth + 1));
                        } else {
                            all_branches = false;
                            break;
                        }
                    }
                    OpCode::BoolNegate => {
                        if let Some(o) = uop.get_out() {
                            stack.push((o, !neg, depth + 1));
                        } else {
                            all_branches = false;
                            break;
                        }
                    }
                    OpCode::IntEqual | OpCode::IntNotequal => {
                        let other = if uop.get_in(0) == vn {
                            uop.get_in(1)
                        } else {
                            uop.get_in(0)
                        };
                        if self.constant(other) == Some(0)
                            && let Some(o) = uop.get_out()
                        {
                            let flip = uop.code() == OpCode::IntEqual;
                            stack.push((o, neg ^ flip, depth + 1));
                        } else {
                            all_branches = false;
                            break;
                        }
                    }
                    _ => {
                        all_branches = false;
                        break;
                    }
                }
            }
            if !all_branches {
                break;
            }
        }
        if all_branches && saw_branch {
            return branch_want;
        }
        self.float_compare_cset_nan(cmp_op)
            .or_else(|| self.float_compare_flags_nan(cmp_op))
    }

    /// `v` as the full 128-bit product of two 64-bit values, both sign- or
    /// both zero-extended: `(signed, x, y)`. Its variable keeps only the
    /// high half, so every reader must take bytes from that half.
    pub(super) fn wide_product(&self, v: VarnodeId) -> Option<(bool, VarnodeId, VarnodeId)> {
        let n = self.f.vn(v);
        if n.get_size() != 16 || n.is_constant() {
            return None;
        }
        let op = self.def(v)?;
        if op.code() != OpCode::IntMult {
            return None;
        }
        let mut signed = None;
        let mut halves = [v; 2];
        for (k, half) in halves.iter_mut().enumerate() {
            let ext = self.def(op.get_in(k as i32))?;
            let s = match ext.code() {
                OpCode::IntSext => true,
                OpCode::IntZext => false,
                _ => return None,
            };
            if *signed.get_or_insert(s) != s || self.f.vn(ext.get_in(0)).get_size() != 8 {
                return None;
            }
            *half = ext.get_in(0);
        }
        // Only the product reads the extensions, and only high bytes of
        // the product are read, by `Subpiece`s alone.
        let readers_ok = n.descend().iter().all(|&r| {
            let r = self.op(r);
            r.code() == OpCode::Subpiece
                && r.get_in(0) == v
                && self.constant(r.get_in(1)).is_some_and(|k| {
                    let size = r.get_out().map_or(0, |o| self.f.vn(o).get_size());
                    k >= 8 && k + u64::from(size as u32) <= 16
                })
        });
        let single = self
            .key(v)
            .and_then(|h| self.members.get(&h))
            .is_none_or(|ms| ms.iter().all(|&m| m == v));
        (readers_ok && single).then_some((signed?, halves[0], halves[1]))
    }

    /// `v` is a 64-to-128-bit extension read only by products that
    /// `wide_product` lowers.
    fn wide_product_operand(&self, v: VarnodeId) -> bool {
        let n = self.f.vn(v);
        let Some(op) = self.def(v) else {
            return false;
        };
        n.get_size() == 16
            && matches!(op.code(), OpCode::IntSext | OpCode::IntZext)
            && !n.descend().is_empty()
            && n.descend().iter().all(|&r| {
                self.op(r)
                    .get_out()
                    .is_some_and(|o| self.wide_product(o).is_some())
            })
    }

    /// Pushes the high 64 bits of the 128-bit product of `x` and `y`
    /// (Hacker's Delight `mulhs` / `mulhu` on 32-bit halves, exact in
    /// 64-bit arithmetic): with `xh`, `xl` the halves of `x` (`xh` shifted
    /// arithmetically when signed) and likewise for `y`,
    /// `t = xh*yl + (xl*yl >>> 32)`, `w = xl*yh + (uint)t`,
    /// `hi = xh*yh + (t >> 32) + (w >> 32)`.
    fn multiply_high(&mut self, signed: bool, x: VarnodeId, y: VarnodeId) -> R<()> {
        // A constant goes second, so its halves are constants.
        let (x, y) = if self.f.vn(x).is_constant() {
            (y, x)
        } else {
            (x, y)
        };
        let long = Ty::Primitive(if signed { kind::I8 } else { kind::U8 });
        let shr = if signed { 0x63 } else { 0x64 };
        let halves = |t: &mut Self, v: VarnodeId| -> R<[Push<Self>; 2]> {
            if let Some(c) = t.constant(v) {
                let hi = if signed {
                    ((c as i64) >> 32) as u64
                } else {
                    c >> 32
                };
                let lo = c & 0xffff_ffff;
                return Ok([
                    Box::new(move |t: &mut Self| t.asm.ldc_i8(hi as i64)),
                    Box::new(move |t: &mut Self| t.asm.ldc_i8(lo as i64)),
                ]);
            }
            let hi = t.temp(&long);
            let lo = t.temp(&long);
            t.load(v, Some(&long))?;
            t.asm.ldc_i4(32);
            t.asm.binary(shr);
            t.asm.stloc(hi);
            t.load(v, Some(&long))?;
            t.asm.unary(0x6d); // conv.u4
            t.asm.unary(0x6e); // conv.u8
            t.asm.stloc(lo);
            Ok([
                Box::new(move |t: &mut Self| t.asm.ldloc(hi)),
                Box::new(move |t: &mut Self| t.asm.ldloc(lo)),
            ])
        };
        let [xh, xl] = halves(self, x)?;
        let [yh, yl] = halves(self, y)?;
        // t = xh*yl + (xl*yl >>> 32)
        let t = self.temp(&long);
        xh(self);
        yl(self);
        self.asm.binary(0x5a);
        xl(self);
        yl(self);
        self.asm.binary(0x5a);
        self.asm.ldc_i4(32);
        self.asm.binary(0x64);
        self.asm.binary(0x58);
        self.asm.stloc(t);
        // w = xl*yh + (uint)t
        let w = self.temp(&long);
        xl(self);
        yh(self);
        self.asm.binary(0x5a);
        self.asm.ldloc(t);
        self.asm.unary(0x6d); // conv.u4
        self.asm.unary(0x6e); // conv.u8
        self.asm.binary(0x58);
        self.asm.stloc(w);
        // hi = xh*yh + (t >> 32) + (w >> 32)
        xh(self);
        yh(self);
        self.asm.binary(0x5a);
        self.asm.ldloc(t);
        self.asm.ldc_i4(32);
        self.asm.binary(shr);
        self.asm.binary(0x58);
        self.asm.ldloc(w);
        self.asm.ldc_i4(32);
        self.asm.binary(shr);
        self.asm.binary(0x58);
        Ok(())
    }
}

/// Whether `op` is `<` rather than `<=`, if it is either.
fn strict_float_order(op: &PcodeOp) -> Option<bool> {
    match op.code() {
        OpCode::FloatLess => Some(true),
        OpCode::FloatLessequal => Some(false),
        _ => None,
    }
}
