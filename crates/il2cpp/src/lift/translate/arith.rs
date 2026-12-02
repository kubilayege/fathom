//! Scalar and floating-point arithmetic, including ARM64 float rounding
//! instructions (`frint*`, `fcvt*`).

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn arithmetic(&mut self, op: &PcodeOp) -> R<()> {
        let Some(v) = op.get_out() else {
            fail!("{:?} without an output", op.code())
        };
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
        // Integer operations on a float's bits (a sign flip by xor, an
        // absolute value by and) have no C# form without reinterpreting.
        if matches!(
            op.code(),
            OpCode::IntAnd
                | OpCode::IntOr
                | OpCode::IntXor
                | OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::IntRight
                | OpCode::IntSright
                | OpCode::IntNegate
                | OpCode::Int2comp
        ) {
            for i in 0..op.num_input() {
                if self
                    .ty(op.get_in(i))?
                    .is_some_and(|t| matches!(t, Ty::Primitive(kind::R4 | kind::R8)))
                {
                    fail!("integer arithmetic on a float's bits");
                }
            }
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
        // Operand type: what the inputs are, so `x == null` loads null.
        let operand = |t: &mut Self| -> R<Option<Ty>> {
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
            let ty = operand(t)?;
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
                self.load(op.get_in(0), None)?;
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
                self.load(a, None)?;
                self.asm.unary(0x65);
            }
            OpCode::IntNegate => {
                self.load(a, None)?;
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
            OpCode::FloatEqual => compare(self, 1, false, false)?,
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
            OpCode::FloatNotequal => compare(self, 1, true, false)?,
            OpCode::IntSless => compare(self, 4, false, false)?,
            OpCode::IntLess => compare(self, 5, false, false)?,
            OpCode::FloatLess => compare(self, 4, false, false)?,
            OpCode::IntSlessequal => compare(self, 2, true, false)?,
            OpCode::IntLessequal => compare(self, 3, true, false)?,
            OpCode::FloatLessequal => compare(self, 3, true, false)?,
            OpCode::FloatNan => {
                self.load(a, None)?;
                self.load(a, None)?;
                self.asm.compare(1);
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntZext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0xd2, // conv.u1
                    (2, _) if size <= 4 => 0xd1, // conv.u2
                    (_, 8) => 0x6e,              // conv.u8
                    _ => 0x6d,                   // conv.u4
                });
            }
            OpCode::IntSext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0x67, // conv.i1
                    (2, _) if size <= 4 => 0x68, // conv.i2
                    (_, 8) => 0x6a,              // conv.i8
                    _ => 0x69,                   // conv.i4
                });
            }
            OpCode::Subpiece => {
                let shift = self.constant(op.get_in(1)).unwrap_or(0);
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
                self.load(a, None)?;
                if shift != 0 {
                    self.asm.ldc_i4((shift * 8) as i32);
                    self.asm.binary(0x64);
                }
                self.asm.unary(match size {
                    1 => 0xd2,
                    2 => 0xd1,
                    4 => 0x69,
                    _ => 0x6a,
                });
            }
            OpCode::FloatInt2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatFloat2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatTrunc => {
                match self
                    .rt
                    .arch
                    .float_op(self.rt.image, op.get_addr().get_offset())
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
                            self.load(a, None)?;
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
                        self.load(a, None)?;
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
            OpCode::Callother => fail!("p-code Callother {}", self.userop(op)),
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
}
