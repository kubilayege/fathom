//! Runtime and builtin call handlers: delegate construction and invocation,
//! runtime generic context (RGCTX) entries, runtime upkeep calls, and `libm`
//! math helpers.

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Writes `new D(target, method)` for the construction of a delegate
    /// (an object of a class deriving from `System.MulticastDelegate`,
    /// fresh from `object_new`), which IL2CPP compiles to a call of the
    /// runtime's delegate constructor with the target object and the
    /// method's MethodInfo. A MethodInfo from a usage variable is the
    /// method itself: `ldftn`, not a virtual lookup.
    pub(super) fn delegate_ctor(&mut self, op: &PcodeOp) -> R<bool> {
        // (object, target, method), and the constructor's own MethodInfo
        // when the tables name the code.
        if !matches!(op.num_input(), 4 | 5) {
            return Ok(false);
        }
        // Code the tables name must be a constructor.
        let target = self.target(op);
        let mut named: Vec<u32> = self.rt.methods.get(&target).cloned().unwrap_or_default();
        for &s in self.rt.specs.get(&target).map(Vec::as_slice).unwrap_or(&[]) {
            if let Some(spec) = self.rt.registration.method_spec(s) {
                named.push(spec.method);
            }
        }
        if !named.is_empty()
            && !named.iter().any(|&m| {
                self.rt
                    .metadata
                    .method(m)
                    .is_some_and(|m| m.name == ".ctor")
            })
        {
            return Ok(false);
        }
        let Sem::Uninit(class) = self.sem(op.get_in(1))? else {
            return Ok(false);
        };
        let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = class else {
            return Ok(false);
        };
        let mut current = def;
        let mut delegate = false;
        for _ in 0..8 {
            let Some(d) = self.rt.metadata.type_def(current) else {
                break;
            };
            if d.namespace == "System" && d.name == "MulticastDelegate" {
                delegate = true;
                break;
            }
            if d.parent == NONE {
                break;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => current = def,
                _ => break,
            }
        }
        if !delegate || current == def {
            return Ok(false);
        }
        let target = op.get_in(2);
        let (method, spec, is_virtual) = match self.sem(op.get_in(3))? {
            Sem::Usage(Usage::Method(m)) => (m, None, false),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec), false)
            }
            Sem::RgctxMethod(spec) => (spec.method, Some(spec), false),
            Sem::VSlot {
                object,
                slot,
                method: true,
                interface,
            } => {
                if self.root(object) != self.root(target)
                    && !(self.key(object).is_some() && self.key(object) == self.key(target))
                {
                    fail!("a virtual delegate whose target differs from the vtable receiver");
                }
                let Some((m, owner)) = self.virtual_method(object, slot, interface)? else {
                    fail!("vtable slot {slot}");
                };
                let class_args = self
                    .class_args(&owner, self.e.layout.method_owner[m as usize])
                    .unwrap_or_default();
                let spec = (!class_args.is_empty()).then_some(crate::registration::MethodSpec {
                    method: m,
                    class_args,
                    method_args: Vec::new(),
                });
                (m, spec, true)
            }
            Sem::GenericVirtual {
                object,
                spec: s,
                method: true,
            } => {
                if self.root(object) != self.root(target)
                    && !(self.key(object).is_some() && self.key(object) == self.key(target))
                {
                    fail!("a virtual delegate whose target differs from the vtable receiver");
                }
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec), true)
            }
            _ => fail!("a delegate of a method not named"),
        };
        let m = self.rt.metadata.method(method).ok_or("method")?;
        let is_static = m.flags & 0x10 != 0;
        if is_static && is_virtual {
            fail!("a virtual delegate of a static method");
        }
        let d = self.rt.metadata.type_def(def).ok_or("type")?;
        let ctor = (d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.rt
                    .metadata
                    .method(mi)
                    .is_some_and(|x| x.name == ".ctor" && x.parameter_count == 2)
            })
            .ok_or("delegate constructor")?;
        // The target: null for a static method.
        if is_static {
            if !self.f.vn(target).is_constant() || self.f.vn(target).get_offset() != 0 {
                fail!("a static method's delegate with a target");
            }
            self.asm.ldnull();
        } else {
            let owner = self.e.layout.method_owner[method as usize];
            let owner_ty = match &spec {
                Some(s) if !s.class_args.is_empty() => self.owner_ty(owner, &s.class_args),
                _ => self
                    .rt
                    .metadata
                    .type_def(owner)
                    .map(|d| self.rt.registration.ty(d.byval_type)),
            }
            .ok_or("owner")?;
            if !is_ref(&owner_ty) {
                fail!("a delegate of a struct's method");
            }
            self.load(target, Some(&owner_ty))?;
        }
        self.widen_method(method)?;
        let token = self.method_token(method, spec.as_ref());
        if is_virtual {
            self.asm.dup();
            self.asm.ldvirtftn(token);
        } else {
            self.asm.ldftn(token);
        }
        let parent = match &class {
            Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(&class)),
            _ => None,
        };
        let ctor_token = self.e.method_ref(ctor, parent);
        self.asm.newobj(ctor_token, 2);
        self.finish_newobj(op.get_in(1))?;
        Ok(true)
    }

    /// What entry `i` of this method's runtime generic context holds.
    pub(super) fn rgctx_entry(&self, i: usize) -> R<Sem> {
        Ok(match self.rgctx.get(i) {
            Some(&(2, t)) => Sem::Usage(Usage::Class(t)),
            Some(&(1, t)) => Sem::Usage(Usage::Type(t)),
            Some(&(3, s)) => Sem::Usage(Usage::MethodSpec(s)),
            _ => fail!("a runtime generic context entry not understood"),
        })
    }

    /// What entry `i` of this method's declaring class's runtime generic context holds.
    pub(super) fn class_rgctx_entry(&self, i: usize) -> R<Sem> {
        Ok(match self.class_rgctx.get(i) {
            Some(&(2, t)) => Sem::Usage(Usage::Class(t)),
            Some(&(1, t)) => Sem::Usage(Usage::Type(t)),
            Some(&(3, s)) => Sem::Usage(Usage::MethodSpec(s)),
            _ => fail!("a runtime generic context entry not understood"),
        })
    }

    /// What entry `i` of a called `MethodSpec`'s runtime generic context holds,
    /// with the spec's type arguments substituted.
    pub(super) fn spec_rgctx_entry(&self, spec_idx: u32, i: usize) -> R<Sem> {
        let Some(spec) = self.rt.registration.method_spec(spec_idx) else {
            fail!("a runtime generic context entry not understood");
        };
        let Some(m) = self.rt.metadata.method(spec.method) else {
            fail!("a runtime generic context entry not understood");
        };
        let Some(&owner) = self.e.layout.method_owner.get(spec.method as usize) else {
            fail!("a runtime generic context entry not understood");
        };
        let image = (0..self.rt.metadata.image_count())
            .filter_map(|idx| self.rt.metadata.image(idx))
            .find(|im| (im.type_start..im.type_start + im.type_count).contains(&owner))
            .ok_or("image")?;
        let entries = self.rt.registration.rgctx(image.name, m.token);
        Ok(match entries.get(i) {
            Some(&(2, t)) => Sem::ClassTy(subst(
                &self.rt.registration.ty(t),
                &spec.class_args,
                &spec.method_args,
            )),
            Some(&(1, t)) => {
                let raw = self.rt.registration.ty(t);
                let sub = subst(&raw, &spec.class_args, &spec.method_args);
                if sub == raw {
                    Sem::Usage(Usage::Type(t))
                } else {
                    Sem::TypeTy(sub)
                }
            }
            Some(&(3, s)) => {
                if let Some(raw) = self.rt.registration.method_spec(s) {
                    let sub_class: Vec<Ty> = raw
                        .class_args
                        .iter()
                        .map(|t| subst(t, &spec.class_args, &spec.method_args))
                        .collect();
                    let sub_method: Vec<Ty> = raw
                        .method_args
                        .iter()
                        .map(|t| subst(t, &spec.class_args, &spec.method_args))
                        .collect();
                    if sub_class != raw.class_args || sub_method != raw.method_args {
                        Sem::RgctxMethod(crate::registration::MethodSpec {
                            method: raw.method,
                            class_args: sub_class,
                            method_args: sub_method,
                        })
                    } else {
                        Sem::Usage(Usage::MethodSpec(s))
                    }
                } else {
                    Sem::Usage(Usage::MethodSpec(s))
                }
            }
            _ => fail!("a runtime generic context entry not understood"),
        })
    }

    /// What entry `i` of a closed generic class `owner_ty`'s runtime generic
    /// context holds, with `owner_ty`'s class type arguments substituted.
    pub(super) fn spec_class_rgctx_entry(&self, owner_ty: &Ty, i: usize) -> R<Sem> {
        let Ty::GenericInst {
            def,
            args: class_args,
            ..
        } = owner_ty
        else {
            fail!("a runtime generic context entry not understood");
        };
        let Some(d) = self.rt.metadata.type_def(*def) else {
            fail!("a runtime generic context entry not understood");
        };
        let image = (0..self.rt.metadata.image_count())
            .filter_map(|idx| self.rt.metadata.image(idx))
            .find(|im| (im.type_start..im.type_start + im.type_count).contains(def))
            .ok_or("image")?;
        let entries = self.rt.registration.rgctx(image.name, d.token);
        Ok(match entries.get(i) {
            Some(&(2, t)) => Sem::ClassTy(subst(&self.rt.registration.ty(t), class_args, &[])),
            Some(&(1, t)) => {
                let raw = self.rt.registration.ty(t);
                let sub = subst(&raw, class_args, &[]);
                if sub == raw {
                    Sem::Usage(Usage::Type(t))
                } else {
                    Sem::TypeTy(sub)
                }
            }
            Some(&(3, s)) => {
                let Some(raw) = self.rt.registration.method_spec(s) else {
                    fail!("a runtime generic context entry not understood");
                };
                let sub_class: Vec<Ty> = raw
                    .class_args
                    .iter()
                    .map(|t| subst(t, class_args, &[]))
                    .collect();
                let sub_method: Vec<Ty> = raw
                    .method_args
                    .iter()
                    .map(|t| subst(t, class_args, &[]))
                    .collect();
                Sem::RgctxMethod(crate::registration::MethodSpec {
                    method: raw.method,
                    class_args: sub_class,
                    method_args: sub_method,
                })
            }
            _ => fail!("a runtime generic context entry not understood"),
        })
    }

    /// Runtime upkeep of generic code no table names: a call of unnamed
    /// code with the MethodInfo alone whose result nothing reads (it fills
    /// the runtime generic context), or with a class alone whose result
    /// only merges back with that class (it initialises the class and
    /// returns it). Gives the class semantic for the latter.
    pub(super) fn upkeep(&mut self, op: &PcodeOp) -> R<Option<Option<Sem>>> {
        if op.code() != OpCode::Call || op.num_input() != 2 {
            return Ok(None);
        }
        let target = self.target(op);
        if self.rt.methods.contains_key(&target)
            || self.rt.specs.contains_key(&target)
            || self.rt.helper(target).is_some()
        {
            return Ok(None);
        }
        let out = op.get_out();
        match self.sem(op.get_in(1))? {
            Sem::MethodInfo if out.is_none_or(|o| self.f.vn(o).descend().is_empty()) => {
                Ok(Some(None))
            }
            cls @ (Sem::Usage(Usage::Class(_))
            | Sem::ClassTy(_)
            | Sem::MethodOwnerClass
            | Sem::MethodClass(_)) => {
                let Some(o) = out else {
                    return Ok(Some(Some(cls)));
                };
                // Through copies and casts to merges with the class read
                // from the context.
                let mut work = vec![o];
                let mut seen = 0;
                while let Some(x) = work.pop() {
                    seen += 1;
                    if seen > 16 {
                        return Ok(None);
                    }
                    for &u in self.f.vn(x).descend() {
                        let user = self.op(u);
                        match user.code() {
                            OpCode::Copy | OpCode::Cast => {
                                if let Some(next) = user.get_out() {
                                    work.push(next);
                                }
                            }
                            OpCode::Multiequal => {
                                let others = (0..user.num_input())
                                    .map(|i| user.get_in(i))
                                    .filter(|&y| y != x)
                                    .all(|y| {
                                        matches!(
                                            self.def(self.root(y)).map(|d| d.code()),
                                            Some(OpCode::Load | OpCode::Multiequal)
                                        )
                                    });
                                if !others {
                                    return Ok(None);
                                }
                            }
                            _ => return Ok(None),
                        }
                    }
                }
                Ok(Some(Some(cls)))
            }
            _ => Ok(None),
        }
    }

    fn store_out_place(
        &mut self,
        ptr: VarnodeId,
        ty: &Ty,
        push: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        match self.place_of(ptr)? {
            Some(Place::Stack(slot)) => {
                let local = self.stack_local(slot, Some(ty))?;
                push(self)?;
                self.asm.stloc(local);
                Ok(())
            }
            Some(place) => self.store_place(&place, push),
            None => fail!("a math out pointer not understood"),
        }
    }

    /// The base library method computing libm's `name` with `arity`
    /// arguments, and whether a float goes through it as a double.
    ///
    /// A double function is `System.Math.<name>`, and so is a float one
    /// that is correctly rounded (square root, floor, ceiling,
    /// truncation), whose double result rounds to the float one.
    ///
    /// Any other float function (`sinf`, `atan2f`, ...) is not the double
    /// one rounded: the two differ in the last bit for some inputs. Where
    /// the metadata has `System.MathF.<name>`, that is what the code
    /// called. Where it does not, the source cannot have called it
    /// (IL2CPP keeps the metadata of every method the IL calls, even one
    /// it inlines), so it called `Math.<name>` on a widened float (as
    /// `UnityEngine.Mathf` does) and Clang narrowed that to the float
    /// function under the build's float flags: `(float)Math.<name>((double)x)`
    /// is then the C# the native code was compiled from.
    fn math_method(&self, name: &str, single: bool, arity: usize) -> R<(u32, bool)> {
        let exact = matches!(name, "Sqrt" | "Floor" | "Ceiling" | "Truncate");
        if single
            && !exact
            && let Some(m) =
                self.rt
                    .library_method("MathF", name, &vec![Ty::Primitive(kind::R4); arity])
        {
            return Ok((m, false));
        }
        let double = Ty::Primitive(kind::R8);
        let m = self
            .rt
            .library_method("Math", name, &vec![double; arity])
            .ok_or_else(|| format!("System.Math.{name} is not in the metadata"))?;
        Ok((m, single))
    }

    pub(super) fn libm_call(&mut self, op: &PcodeOp, math: MathFn) -> R<()> {
        let double = Ty::Primitive(kind::R8);
        match math {
            MathFn::Rem { single } => {
                if op.num_input() < 3 {
                    fail!("fmod with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                self.load(op.get_in(1), Some(&ty))?;
                self.load(op.get_in(2), Some(&ty))?;
                self.asm.binary(0x5d);
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            MathFn::Abs { single } => {
                if op.num_input() < 2 {
                    fail!("fabs with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                let m = self
                    .rt
                    .library_method("Math", "Abs", std::slice::from_ref(&ty))
                    .ok_or("Math.Abs")?;
                self.load(op.get_in(1), Some(&ty))?;
                let token = self.method_token(m, None);
                self.asm.call(token, false, 1, true);
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            MathFn::Unary { name, single } => {
                if op.num_input() < 2 {
                    fail!("{name} with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                let (m, widen) = self.math_method(name, single, 1)?;
                self.load(op.get_in(1), Some(&ty))?;
                if widen {
                    self.asm.unary(0x6c);
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 1, true);
                if widen {
                    self.asm.unary(0x6b);
                }
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            MathFn::Binary { name, single } => {
                if op.num_input() < 3 {
                    fail!("{name} with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                let (m, widen) = self.math_method(name, single, 2)?;
                self.load(op.get_in(1), Some(&ty))?;
                if widen {
                    self.asm.unary(0x6c);
                }
                self.load(op.get_in(2), Some(&ty))?;
                if widen {
                    self.asm.unary(0x6c);
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 2, true);
                if widen {
                    self.asm.unary(0x6b);
                }
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            MathFn::Modf { single } => {
                if op.num_input() < 3 {
                    fail!("modf with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                let trunc =
                    self.rt
                        .library_method("Math", "Truncate", std::slice::from_ref(&double));
                let tx = self.temp(&ty);
                self.load(op.get_in(1), Some(&ty))?;
                self.asm.stloc(tx);
                self.store_out_place(op.get_in(2), &ty, |t| {
                    t.asm.ldloc(tx);
                    if let Some(trunc) = trunc {
                        if single {
                            t.asm.unary(0x6c);
                        }
                        let token = t.method_token(trunc, None);
                        t.asm.call(token, false, 1, true);
                        if single {
                            t.asm.unary(0x6b);
                        }
                    } else {
                        // Math.Truncate was stripped by the linker: x - (x % 1).
                        t.asm.ldloc(tx);
                        if single {
                            t.asm.ldc_r4(1.0);
                        } else {
                            t.asm.ldc_r8(1.0);
                        }
                        t.asm.binary(0x5d); // rem
                        t.asm.binary(0x59); // sub
                    }
                    Ok(())
                })?;
                if let Some(v) = op.get_out()
                    && self.is_needed(v)
                {
                    self.asm.ldloc(tx);
                    if single {
                        self.asm.ldc_r4(1.0);
                    } else {
                        self.asm.ldc_r8(1.0);
                    }
                    self.asm.binary(0x5d);
                    self.store(v)?;
                }
            }
            MathFn::Sincos { single } => {
                if op.num_input() < 4 {
                    fail!("sincos with too few arguments");
                }
                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                let sin = self.math_method("Sin", single, 1)?;
                let cos = self.math_method("Cos", single, 1)?;
                let tx = self.temp(&ty);
                self.load(op.get_in(1), Some(&ty))?;
                self.asm.stloc(tx);
                for (slot, m, widen) in sincos_calls(sin, cos) {
                    self.store_out_place(op.get_in(slot), &ty, |t| {
                        t.asm.ldloc(tx);
                        if widen {
                            t.asm.unary(0x6c);
                        }
                        let token = t.method_token(m, None);
                        t.asm.call(token, false, 1, true);
                        if widen {
                            t.asm.unary(0x6b);
                        }
                        Ok(())
                    })?;
                }
            }
        }
        Ok(())
    }

    /// The delegate and field of `System.Delegate` a value was loaded
    /// from.
    pub(super) fn delegate_field(&mut self, v: VarnodeId) -> R<Option<(VarnodeId, &'r str)>> {
        let r = self.root(v);
        let Some(load) = self.def(r) else {
            return Ok(None);
        };
        // Two ways to one call each read the field before they meet.
        if load.code() == OpCode::Multiequal && load.num_input() <= 4 {
            let ways: Vec<VarnodeId> = (0..load.num_input()).map(|i| load.get_in(i)).collect();
            let mut same = None;
            for way in ways {
                let way = self.root(way);
                if !self.def(way).is_some_and(|d| d.code() == OpCode::Load) {
                    return Ok(None);
                }
                let found = self.delegate_field(way)?;
                if found.is_none() || same.is_some_and(|s| s != found) {
                    return Ok(None);
                }
                same = Some(found);
            }
            return Ok(same.flatten());
        }
        if load.code() != OpCode::Load {
            return Ok(None);
        }
        let Some(Place::Field {
            owner,
            field,
            object,
            ..
        }) = self.place_of(load.get_in(1))?
        else {
            return Ok(None);
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return Ok(None);
        };
        if d.namespace != "System" || d.name != "Delegate" {
            return Ok(None);
        }
        Ok(self
            .rt
            .metadata
            .field(d.field_start + field)
            .map(|f| (self.root(object), f.name)))
    }

    /// A delegate's invocation, inlined: `invoke_impl(method_code, args...,
    /// method)` with all three read from the delegate. Gives the delegate,
    /// its `Invoke` method, the class arguments, the argument values and,
    /// when only code shared by every type is there to run, the address the
    /// result goes to.
    #[allow(clippy::type_complexity)]
    pub(super) fn delegate_invoke(
        &mut self,
        o: OpId,
    ) -> R<Option<(VarnodeId, u32, Ty, Vec<VarnodeId>, Option<VarnodeId>)>> {
        let op = self.op(o);
        if op.code() != OpCode::Callind {
            return Ok(None);
        }
        let Some((d, "invoke_impl")) = self.delegate_field(op.get_in(0))? else {
            return Ok(None);
        };
        // The delegate's type, or the one the code tested it for (after
        // `Delegate.Combine`, say).
        let mut candidates: Vec<Ty> = self.ty(d)?.into_iter().collect();
        candidates.extend(
            self.tested(d)
                .into_iter()
                .map(|k| self.rt.registration.ty(k)),
        );
        let mut found = None;
        for t in candidates {
            let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = &t else {
                continue;
            };
            let Some(td) = self.rt.metadata.type_def(*def) else {
                continue;
            };
            if let Some(mi) =
                (td.method_start..td.method_start + u32::from(td.method_count)).find(|&mi| {
                    self.rt
                        .metadata
                        .method(mi)
                        .is_some_and(|m| m.name == "Invoke")
                })
            {
                found = Some((t.clone(), mi));
                break;
            }
        }
        let Some((dty, invoke)) = found else {
            fail!("a delegate of an unknown type invoked");
        };
        let m = self.rt.metadata.method(invoke).ok_or("method")?;
        let class = match &dty {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        let callpoint = op.get_addr().get_offset();
        let fixed = self.fixed_calls.contains(&callpoint);
        let pointer = Ty::Primitive(kind::I);
        let mut types = vec![pointer.clone()];
        let mut has_struct = false;
        // Fully shared code takes and returns values by address. A type
        // parameter still open stands for a reference.
        let shared = if class.is_empty() || fixed || class.iter().any(has_generic) {
            None
        } else {
            self.code_of(invoke, &class)
                .or_else(|| self.rt.fully_shared_bodies.get(&invoke).copied())
                .filter(|a| self.rt.fully_shared.contains(a))
        };
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
            if self.is_struct(&ty) {
                has_struct = true;
            }
            let by_address = shared.is_some_and(|a| self.rt.fully_shared_param(a, invoke, p));
            types.push(if by_address && !is_ref(&ty) {
                pointer.clone()
            } else {
                ty
            });
        }
        let ret = subst(&self.rt.registration.ty(m.return_type), &class, &[]);
        if self.is_struct(&ret) {
            has_struct = true;
        }
        if !fixed && (has_struct || op.num_input() < types.len() as i32 + 2) {
            *self.call_proto_req = vec![CallProtoRequest {
                callpoint,
                method: invoke,
                class_args: class,
                method_args: Vec::new(),
                spec: None,
            }];
            fail!("NEEDCALLPROTO:{callpoint}:{invoke}");
        }
        let result = ret != Ty::Primitive(kind::VOID)
            && !is_ref(&ret)
            && shared.is_some_and(|a| self.rt.fully_shared_ret(a, invoke));
        if result {
            types.push(pointer.clone());
        }
        types.push(pointer);
        let slots = if fixed {
            let hidden = self.passes_ret(&ret) == abi::Pass::Indirect;
            let first = 1 + i32::from(hidden);
            let slots: Vec<i32> = (first..first + types.len() as i32).collect();
            if slots.last().is_some_and(|&s| s >= op.num_input()) {
                fail!("a delegate invocation with fewer inputs than parameters");
            }
            slots
        } else {
            self.arg_slots(o, &types)?
        };
        let first = self.delegate_field(op.get_in(slots[0]))?;
        let last = self.delegate_field(op.get_in(*slots.last().ok_or("slots")?))?;
        if first != Some((d, "method_code")) || last != Some((d, "method")) {
            fail!("a delegate invocation not understood");
        }
        let mut args: Vec<VarnodeId> = slots[1..slots.len() - 1]
            .iter()
            .map(|&s| op.get_in(s))
            .collect();
        let result = if result { args.pop() } else { None };
        Ok(Some((d, invoke, dty, args, result)))
    }

    /// Resolves `ptr` to a struct `Place` whose IL2CPP layout size equals `len`.
    fn struct_place_of_size(&mut self, ptr: VarnodeId, len: i64) -> R<Option<(Place, Ty)>> {
        let Some(addr) = self.addr_of(ptr)? else {
            return Ok(None);
        };
        let Some(mut p) = self.place_at_any(addr)? else {
            return Ok(None);
        };
        for _ in 0..8 {
            let Some(ty) = self.place_ty(&p) else {
                return Ok(None);
            };
            if !self.is_struct(&ty) {
                return Ok(None);
            }
            let sz = self.size_of(&ty);
            if sz == len {
                return Ok(Some((p, ty)));
            }
            if sz < len {
                return Ok(None);
            }
            let Some(inner) = self.inside_any(p, &ty, 0) else {
                return Ok(None);
            };
            p = inner;
        }
        Ok(None)
    }

    /// Lowers constant-size struct `memset(dst, 0, size)` to `initobj` and
    /// `memcpy(dst, src, size)` / `memmove(dst, src, size)` between matching
    /// structs to whole-struct copy (`ldobj` + `stobj`). Fails closed when the
    /// size, byte value, or struct types do not match.
    pub(super) fn mem_helper_call(&mut self, op: &PcodeOp, helper: Helper) -> R<()> {
        if op.num_input() < 4 {
            fail!("{helper:?} with too few arguments");
        }
        if let Some(out) = op.get_out()
            && self.is_needed(out)
        {
            fail!("{helper:?} return value used");
        }
        // A value of a type parameter, which fully shared code copies by the
        // size of the type argument.
        if matches!(helper, Helper::Memcpy | Helper::Memmove)
            && let Sem::TypeSize(ty) = self.sem(op.get_in(3))?
        {
            let from = match self.addr_of(op.get_in(2))? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, &ty))
            .ok_or("where a value of a type parameter is")?;
            if self.is_struct(&ty) {
                self.load_struct(&from, &ty)?;
            } else {
                self.load_place(&from)?;
            }
            return self.store_shared_result(op.get_in(1), &ty);
        }
        let Some(len) = self.constant(op.get_in(3)) else {
            fail!("{helper:?} with non-constant size");
        };
        if len == 0 || len > i64::MAX as u64 {
            fail!("{helper:?} with invalid size");
        }
        let len = len as i64;
        match helper {
            Helper::Memset => {
                if self.constant(op.get_in(2)) != Some(0) {
                    fail!("memset with non-zero byte");
                }
                let Some((dst_place, ty)) = self.struct_place_of_size(op.get_in(1), len)? else {
                    fail!("memset destination not a matching struct");
                };
                self.writable(&dst_place)?;
                self.store_default(&dst_place, &ty)
            }
            Helper::Memcpy | Helper::Memmove => {
                let Some((dst_place, dst_ty)) = self.struct_place_of_size(op.get_in(1), len)?
                else {
                    fail!("{helper:?} destination not a matching struct");
                };
                let Some((src_place, src_ty)) = self.struct_place_of_size(op.get_in(2), len)?
                else {
                    fail!("{helper:?} source not a matching struct");
                };
                if dst_ty != src_ty {
                    fail!("{helper:?} between different struct types");
                }
                self.writable(&dst_place)?;
                self.load_struct(&src_place, &src_ty)?;
                self.store_struct(&dst_place, &dst_ty)
            }
            _ => unreachable!(),
        }
    }

    /// Lowers outlined `Array::SetAt(arr, idx, val)` directly to `stelem`.
    pub(super) fn array_set_at(&mut self, op: &PcodeOp) -> R<()> {
        if op.num_input() < 4 {
            fail!("ArraySetAt with too few arguments");
        }
        let arr = op.get_in(1);
        let idx = op.get_in(2);
        let val = op.get_in(3);
        let element = match self.ty(arr)? {
            Some(Ty::SzArray(elem)) => *elem,
            _ => self
                .tested(arr)
                .into_iter()
                .find_map(|k| match self.rt.registration.ty(k) {
                    Ty::SzArray(elem) => Some(*elem),
                    _ => None,
                })
                .ok_or("ArraySetAt on non-array")?,
        };
        if !is_ref(&element) && !matches!(element, Ty::Var(_) | Ty::MVar(_)) {
            fail!("ArraySetAt on non-reference array");
        }
        let arr_ty = Ty::SzArray(Box::new(element.clone()));
        self.load(arr, Some(&arr_ty))?;
        self.load(idx, Some(&Ty::Primitive(kind::I4)))?;
        self.load(val, Some(&element))?;
        let token = self.e.type_def_or_ref(&element);
        self.asm.stelem(token);
        Ok(())
    }
}

/// The out arguments of `sincos`/`sincosf` (sin's, then cos's) with the
/// method that computes each and whether it widens: each its own, as the
/// linker may keep `MathF.Sin` and strip `MathF.Cos`.
fn sincos_calls(sin: (u32, bool), cos: (u32, bool)) -> [(i32, u32, bool); 2] {
    [(2, sin.0, sin.1), (3, cos.0, cos.1)]
}

#[cfg(test)]
mod tests {
    #[test]
    fn sin_and_cos_widen_each_as_its_method_needs() {
        // MathF.Sin kept, MathF.Cos stripped (Math.Cos on a widened float).
        assert_eq!(
            super::sincos_calls((7, false), (9, true)),
            [(2, 7, false), (3, 9, true)]
        );
        assert_eq!(
            super::sincos_calls((7, true), (9, false)),
            [(2, 7, true), (3, 9, false)]
        );
    }
}
