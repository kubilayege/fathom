//! Calls: which method code is (directly, through a vtable or interface
//! slot, or as shared generic code), its prototype and arguments, and the
//! IL that calls it.

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// How a value of type `ty` travels in a call.
    pub(super) fn passes(&self, ty: &Ty) -> abi::Pass {
        let slot = crate::lift::slot(
            &self.rt.layouts,
            &TypeUse {
                ty: ty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        if matches!(slot, Slot::Struct(..)) && crate::lift::slot_size(&slot).is_none() {
            return abi::Pass::None;
        }
        self.rt.arch.pass(&slot)
    }

    /// The declared types of a call's arguments, `this` first, with the
    /// managed method it calls.
    pub(super) fn call_params(&mut self, op: &PcodeOp) -> R<Option<(u32, Vec<Ty>)>> {
        let (method, class, generic) = match op.code() {
            OpCode::Call => match self.callee(op) {
                Ok(Some(c)) => {
                    let (class, generic) = c.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
                        (s.class_args.clone(), s.method_args.clone())
                    });
                    (c.method, class, generic)
                }
                _ => return Ok(None),
            },
            OpCode::Callind => match self.sem(op.get_in(0))? {
                Sem::VSlot {
                    object,
                    slot,
                    method: false,
                    interface,
                } => match self.virtual_method(object, slot, interface)? {
                    Some((m, receiver)) => {
                        let owner = self.e.layout.method_owner[m as usize];
                        (
                            m,
                            self.class_args(&receiver, owner).unwrap_or_default(),
                            Vec::new(),
                        )
                    }
                    None => return Ok(None),
                },
                Sem::GenericVirtual {
                    spec,
                    method: false,
                    ..
                } => match self.rt.registration.method_spec(spec) {
                    Some(s) => (s.method, s.class_args, s.method_args),
                    None => return Ok(None),
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let m = self.rt.metadata.method(method).ok_or("method")?;
        let mut types = Vec::new();
        if m.flags & 0x10 == 0 {
            let owner = self.e.layout.method_owner[method as usize];
            types.push(self.owner_ty(owner, &class).ok_or("type")?);
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            let ty = self.rt.registration.type_use(param.type_index);
            let t = subst(&ty.ty, &class, &generic);
            types.push(if ty.by_ref { Ty::Ptr(Box::new(t)) } else { t });
        }
        Ok(Some((method, types)))
    }

    /// Type definition `def` as the type a member belongs to: an instance
    /// with type arguments `class` when it is generic.
    pub(super) fn owner_ty(&self, def: u32, class: &[Ty]) -> Option<Ty> {
        let d = self.rt.metadata.type_def(def)?;
        if d.generic_container != NONE && !class.is_empty() {
            return Some(Ty::GenericInst {
                def,
                value_type: d.is_value_type(),
                args: class.to_vec(),
            });
        }
        Some(self.rt.registration.ty(d.byval_type))
    }

    /// The input slot of each IL argument (`this` first) of a call: in
    /// order for a direct call, whose prototype is fixed; by AAPCS64
    /// register for an indirect one, whose inputs Ghidra orders itself.
    pub(super) fn arg_slots(&mut self, o: OpId, types: &[Ty]) -> R<Vec<i32>> {
        let op = self.op(o);
        let fixed = self.fixed_calls.contains(&op.get_addr().get_offset());
        if op.code() != OpCode::Callind || fixed {
            let hidden = if fixed {
                match self.call_params(op)? {
                    Some((m, _)) => {
                        let ret = match self.sem(op.get_in(0))? {
                            Sem::VSlot {
                                object,
                                slot,
                                interface,
                                ..
                            } => self
                                .virtual_method(object, slot, interface)?
                                .map(|(_, o)| self.return_type(m, &o))
                                .unwrap_or(Ty::Primitive(kind::VOID)),
                            Sem::GenericVirtual {
                                spec,
                                method: false,
                                ..
                            } => self
                                .rt
                                .registration
                                .method_spec(spec)
                                .and_then(|s| {
                                    let md = self.rt.metadata.method(s.method)?;
                                    Some(subst(
                                        &self.rt.registration.ty(md.return_type),
                                        &s.class_args,
                                        &s.method_args,
                                    ))
                                })
                                .unwrap_or(Ty::Primitive(kind::VOID)),
                            _ => Ty::Primitive(kind::VOID),
                        };
                        self.passes(&ret) == abi::Pass::Indirect
                    }
                    None => false,
                }
            } else {
                match self.callee(op) {
                    Ok(Some(c)) => {
                        !self.rt.fully_shared_ret(self.target(op), c.method)
                            && self.passes(&c.ret) == abi::Pass::Indirect
                    }
                    _ => false,
                }
            };
            let first = 1 + i32::from(hidden);
            return Ok((first..first + types.len() as i32).collect());
        }
        // The registers the call's prototype assigns its inputs; the
        // inputs' own storage only says where the values came from.
        let assigned = self
            .calls
            .get(&o)
            .filter(|r| r.len() + 1 == op.num_input() as usize);
        let mut registers: Vec<(bool, u32, i32)> = Vec::new();
        for i in 1..op.num_input() {
            let name = match assigned {
                Some(r) => Some(r[i as usize - 1].clone()).filter(|n| !n.is_empty()),
                None => self.register(op.get_in(i)),
            };
            if let Some(name) = name {
                if let Some((float, number)) = self.rt.arch.register_class(&name) {
                    registers.push((float, number, i));
                }
            } else if self.f.vn(op.get_in(i)).is_constant() {
                // A constant argument keeps its place among the integers.
                registers.push((false, u32::MAX, i));
            }
        }
        let (mut ints, mut floats) = (0u32, 0u32);
        let mut slots = Vec::new();
        for t in types {
            let float = matches!(t, Ty::Primitive(kind::R4 | kind::R8));
            let number = if float { floats } else { ints };
            if float {
                floats += 1;
            } else {
                ints += 1;
            }
            match registers
                .iter()
                .find(|(f, n, _)| *f == float && *n == number)
            {
                Some(&(_, _, slot)) => slots.push(slot),
                None => fail!("an argument register a virtual call does not pass"),
            }
        }
        Ok(slots)
    }

    /// Whether a value of type `arg` can be what a parameter of type
    /// `param` receives.
    pub(super) fn fits(&self, arg: &Ty, param: &Ty) -> bool {
        if matches!(param, Ty::Ptr(_))
            || matches!(arg, Ty::Ptr(_))
            || has_generic(param)
            || has_generic(arg)
        {
            return true;
        }
        if is_ref(param) != is_ref(arg) {
            return false;
        }
        if !is_ref(param) {
            let float = |t: &Ty| matches!(t, Ty::Primitive(kind::R4 | kind::R8));
            return float(param) == float(arg);
        }
        let (Ty::Def { def: want, .. } | Ty::GenericInst { def: want, .. }) = param else {
            return true;
        };
        if self
            .rt
            .metadata
            .type_def(*want)
            .is_some_and(|d| d.flags & 0x20 != 0)
        {
            return true;
        }
        // string, object and arrays reach only System.Object, System.String
        // or System.Array (interfaces fit above).
        let wanted = self.rt.metadata.type_def(*want);
        let named = |name: &str| wanted.is_some_and(|d| d.namespace == "System" && d.name == name);
        match arg {
            Ty::Primitive(kind::STRING) => return named("String") || named("Object"),
            Ty::Primitive(_) => return named("Object"),
            Ty::SzArray(_) | Ty::Array(..) => return named("Array") || named("Object"),
            _ => {}
        }
        let mut current = arg.clone();
        for _ in 0..64 {
            let (Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = &current else {
                // System.Object (a primitive here) ends the chain.
                return !matches!(current, Ty::Primitive(_));
            };
            if def == want {
                return true;
            }
            let Some(d) = self.rt.metadata.type_def(*def) else {
                return true;
            };
            if d.parent == NONE {
                return false;
            }
            current = self.rt.registration.ty(d.parent);
        }
        true
    }

    pub(super) fn return_type(&self, m: u32, receiver: &Ty) -> Ty {
        let ret = self.rt.metadata.method(m).map_or(Ty::Unknown, |method| {
            self.rt.registration.ty(method.return_type)
        });
        let owner = self.e.layout.method_owner[m as usize];
        let class = self.class_args(receiver, owner).unwrap_or_default();
        subst(&ret, &class, &[])
    }

    /// The type arguments generic class `owner` has as seen from a value
    /// of type `receiver` (the class itself, or one deriving from it).
    pub(super) fn class_args(&self, receiver: &Ty, owner: u32) -> Option<Vec<Ty>> {
        let mut current = receiver.clone();
        for _ in 0..64 {
            match &current {
                Ty::GenericInst { def, args, .. } if *def == owner => return Some(args.clone()),
                Ty::Def { def, .. } if *def == owner => return Some(Vec::new()),
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => {
                    let args = match &current {
                        Ty::GenericInst { args, .. } => args.clone(),
                        _ => Vec::new(),
                    };
                    let d = self.rt.metadata.type_def(*def)?;
                    if d.parent == NONE {
                        return None;
                    }
                    current = subst(&self.rt.registration.ty(d.parent), &args, &[]);
                }
                _ => return None,
            }
        }
        None
    }

    /// The managed method a direct call calls.
    pub(super) fn callee(&mut self, op: &PcodeOp) -> R<Option<Callee>> {
        let target = self.target(op);
        if self.rt.helper(target).is_some() {
            return Ok(None);
        }
        let candidates = self.rt.methods.get(&target).cloned().unwrap_or_default();
        let specs = self.rt.specs.get(&target).cloned().unwrap_or_default();
        // The hidden MethodInfo argument names the method when given.
        let last = op.get_in(op.num_input() - 1);
        let hint = if op.num_input() > 1 {
            self.sem(last)?
        } else {
            Sem::Value
        };
        if candidates.is_empty() && specs.is_empty() && !self.shared_generic_call(op, &hint)? {
            return Ok(None);
        }
        // A MethodInfo the code there may take: one of the methods compiled
        // there, or an instance of one. The register may also still hold
        // the MethodInfo of an earlier call when the callee never reads it.
        let merged_hint = matches!(hint, Sem::Mixed(_))
            || (op.num_input() > 1
                && self.def(self.root(last)).is_some_and(|d| {
                    d.code() == OpCode::Load && matches!(self.sem(d.get_in(1)), Ok(Sem::Mixed(_)))
                }));
        let unnamed = candidates.is_empty() && specs.is_empty();
        let hint = match hint {
            Sem::Usage(Usage::Method(m)) if unnamed || candidates.contains(&m) => hint,
            Sem::Usage(Usage::MethodSpec(s)) => {
                let method = self.rt.registration.method_spec(s).map(|x| x.method);
                let fits = unnamed
                    || specs.contains(&s)
                    || method.is_some_and(|m| {
                        candidates.contains(&m)
                            || specs.iter().any(|&x| {
                                self.rt.registration.method_spec(x).map(|y| y.method) == Some(m)
                            })
                    });
                if fits { hint } else { Sem::Value }
            }
            _ => Sem::Value,
        };
        let named = matches!(hint, Sem::Usage(Usage::MethodSpec(_)));
        let (method, spec) = match hint {
            Sem::Usage(Usage::Method(m)) => (m, None),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec))
            }
            _ if candidates.len() + specs.len() == 1 => match candidates.first() {
                Some(&m) => (m, None),
                None => {
                    if merged_hint {
                        fail!("a call of a generic method with merged type arguments");
                    }
                    let spec = self
                        .rt
                        .registration
                        .method_spec(specs[0])
                        .ok_or("a method spec")?;
                    (spec.method, Some(spec))
                }
            },
            _ => {
                // Code several methods share (identical code folded into
                // one): the one whose shape fits the call, when only one
                // does.
                let args = op.num_input() as usize - 2;
                let mut fits: Vec<(u32, Option<crate::registration::MethodSpec>)> = Vec::new();
                for &m in &candidates {
                    fits.push((m, None));
                }
                for &sp in &specs {
                    if let Some(spec) = self.rt.registration.method_spec(sp) {
                        fits.push((spec.method, Some(spec)));
                    }
                }
                fits.retain(|(m, _)| {
                    self.rt.metadata.method(*m).is_some_and(|mm| {
                        usize::from(mm.parameter_count) + usize::from(mm.flags & 0x10 == 0) == args
                    })
                });
                if fits.len() > 1 && op.num_input() > 1 {
                    let this_ty = self.ty(op.get_in(1))?;
                    if let Some(Ty::Def { def, .. } | Ty::GenericInst { def, .. }) = this_ty {
                        let narrowed: Vec<_> = fits
                            .iter()
                            .filter(|(m, _)| self.e.layout.method_owner[*m as usize] == def)
                            .cloned()
                            .collect();
                        if narrowed.len() == 1 {
                            fits = narrowed;
                        }
                    }
                }
                let distinct: std::collections::HashSet<u32> =
                    fits.iter().map(|(m, _)| *m).collect();
                match (distinct.len(), fits.into_iter().next()) {
                    (1, Some(fit)) if candidates.len() + specs.len() == 1 || specs.is_empty() => {
                        fit
                    }
                    (1, Some((m, None))) => (m, None),
                    _ => fail!(
                        "a call to code {} methods share",
                        candidates.len() + specs.len()
                    ),
                }
            }
        };
        // Code a generic class's reference-type instances share calls the
        // code of `object`'s instance where the class's own type arguments
        // go: only the runtime generic context says which instance.
        if !named
            && self
                .rt
                .metadata
                .type_def(self.owner)
                .is_some_and(|d| d.generic_container != NONE)
            && spec.as_ref().is_some_and(|s| {
                s.class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| *t == Ty::Primitive(kind::OBJECT))
            })
        {
            fail!("a call shared generic code makes for its type arguments");
        }
        let m = self.rt.metadata.method(method).ok_or("callee method")?;
        // Fully shared code takes values of its type parameters by address:
        // make sure we have the placeholder spec describing its ABI.
        if self.rt.fully_shared.contains(&target)
            && !self.rt.fully_shared_specs.contains_key(&(target, method))
            && let Some(s) = spec.as_ref()
        {
            let types = (0..u32::from(m.parameter_count))
                .filter_map(|p| self.rt.metadata.parameter(m.parameter_start + p))
                .map(|p| self.rt.registration.ty(p.type_index))
                .chain([self.rt.registration.ty(m.return_type)]);
            for t in types {
                if value_parameter(&t, &s.class_args, &s.method_args) {
                    fail!("a call of fully shared generic code at {target:#x}");
                }
            }
        }
        let (class, generic) = spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
            (s.class_args.clone(), s.method_args.clone())
        });
        let ret = subst(&self.rt.registration.ty(m.return_type), &class, &generic);
        Ok(Some(Callee {
            method,
            spec,
            ret,
            is_static: m.flags & 0x10 != 0,
        }))
    }

    /// Whether a call of code no table names is a generic method's code
    /// shared by its reference-type instances: the caller passes the
    /// instance's MethodInfo, and the code reads its type arguments from
    /// it. Only instances whose type arguments are all references share
    /// code this way (value types get code of their own or fully shared
    /// code that takes them by address). Ghidra guessed the call's inputs
    /// first, so it is given the method's prototype and the call must then
    /// have its shape.
    pub(super) fn shared_generic_call(&mut self, op: &PcodeOp, hint: &Sem) -> R<bool> {
        let Sem::Usage(Usage::MethodSpec(s)) = *hint else {
            return Ok(false);
        };
        let Some(spec) = self.rt.registration.method_spec(s) else {
            return Ok(false);
        };
        if spec.class_args.is_empty() && spec.method_args.is_empty()
            || !spec.class_args.iter().chain(&spec.method_args).all(is_ref)
        {
            return Ok(false);
        }
        let Some(m) = self.rt.metadata.method(spec.method) else {
            return Ok(false);
        };
        let ret = subst(
            &self.rt.registration.ty(m.return_type),
            &spec.class_args,
            &spec.method_args,
        );
        // Structs of unknown layout: where they travel is not known.
        let unknown = |t: &Ty| self.is_struct(t) && self.passes(t) == abi::Pass::None;
        if unknown(&ret) {
            return Ok(false);
        }
        let known = (0..u32::from(m.parameter_count)).all(|p| {
            self.rt
                .metadata
                .parameter(m.parameter_start + p)
                .is_some_and(|param| {
                    let t = subst(
                        &self.rt.registration.ty(param.type_index),
                        &spec.class_args,
                        &spec.method_args,
                    );
                    !unknown(&t)
                })
        });
        if !known {
            return Ok(false);
        }
        let target = self.target(op);
        if !self.shared.contains(&target) {
            fail!("NEEDPROTO:{target}:{}", spec.method);
        }
        let instance = m.flags & 0x10 == 0;
        let hidden = self.passes(&ret) == abi::Pass::Indirect;
        Ok(op.num_input() as usize
            == usize::from(m.parameter_count) + usize::from(instance) + usize::from(hidden) + 2)
    }

    /// The method in `slot` of the vtable of `object`'s static type.
    pub(super) fn virtual_method(
        &mut self,
        object: VarnodeId,
        slot: i64,
        interface: Option<InterfaceRef>,
    ) -> R<Option<(u32, Ty)>> {
        // An interface's slot: its method declared there.
        if let Some(iface) = interface {
            return match iface {
                InterfaceRef::Type(t) => {
                    let ty = self.rt.registration.ty(t);
                    let Some(def) = self.rt.layouts.def_of(&ty) else {
                        return Ok(None);
                    };
                    let d = self.rt.metadata.type_def(def).ok_or("type")?;
                    if d.flags & 0x20 == 0 {
                        return Ok(None);
                    }
                    let found: Vec<u32> =
                        (d.method_start..d.method_start + u32::from(d.method_count))
                            .filter(|&mi| {
                                self.rt.metadata.method(mi).is_some_and(|m| {
                                    i64::from(m.slot) == slot && m.flags & 0x40 != 0
                                })
                            })
                            .collect();
                    Ok(match found.as_slice() {
                        [m] => Some((*m, ty)),
                        _ => None,
                    })
                }
                InterfaceRef::Spec(spec_idx) => {
                    let Some(spec) = self.rt.registration.method_spec(spec_idx) else {
                        return Ok(None);
                    };
                    let owner = self.e.layout.method_owner[spec.method as usize];
                    let Some(ty) = self.owner_ty(owner, &spec.class_args) else {
                        return Ok(None);
                    };
                    Ok(Some((spec.method, ty)))
                }
            };
        }
        let Some(mut ty) = self.ty(object)? else {
            return Ok(None);
        };
        if let Some(constraint) = self.generic_param_constraint(&ty) {
            ty = constraint;
        }
        // A slot past the static type's vtable: the class the code
        // tested the object for has it. The least derived of them names
        // the slot's method; tested classes off one line of descent do
        // not say which.
        let static_count = match &ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => self
                .rt
                .metadata
                .type_def(*def)
                .map_or(0, |d| d.vtable_count),
            Ty::Primitive(k) => self
                .e
                .layout
                .primitives
                .get(k)
                .and_then(|&d| self.rt.metadata.type_def(d))
                .map_or(0, |d| d.vtable_count),
            _ => 0,
        };
        if slot >= i64::from(static_count) {
            let defs: Vec<(u32, u32)> = self
                .tested(object)
                .into_iter()
                .filter_map(|k| match self.rt.registration.ty(k) {
                    Ty::Def { def, .. } => Some((k, def)),
                    _ => None,
                })
                .filter(|&(_, d)| {
                    self.rt
                        .metadata
                        .type_def(d)
                        .is_some_and(|t| slot < i64::from(t.vtable_count))
                })
                .collect();
            let base = defs
                .iter()
                .find(|&&(_, d)| defs.iter().all(|&(_, other)| self.derives(other, d)));
            if let Some(&(k, _)) = base {
                ty = self.rt.registration.ty(k);
            }
        }
        let (def, owner) = match &ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => (*def, ty.clone()),
            Ty::Primitive(kind::STRING) => match self.e.layout.primitives.get(&kind::STRING) {
                Some(&d) => (d, ty.clone()),
                None => return Ok(None),
            },
            Ty::Primitive(kind::OBJECT) => match self.e.layout.primitives.get(&kind::OBJECT) {
                Some(&d) => (d, ty.clone()),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let d = self.rt.metadata.type_def(def).ok_or("type")?;
        if slot < 0 || slot >= i64::from(d.vtable_count) {
            return Ok(None);
        }
        let encoded = self
            .rt
            .metadata
            .vtable_method(d.vtable_start + slot as u32)
            .ok_or("vtable")?;
        if encoded >> 29 != 3 {
            return Ok(None);
        }
        let method = (encoded & 0x1fff_fffe) >> 1;
        // Call the slot's first declaration, as C# does: walk up to the
        // newslot method it overrides.
        let mut found = method;
        let mut current = ty.clone();
        for _ in 0..32 {
            let (cdef, _) = match &current {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => (*def, ()),
                _ => break,
            };
            let cd = self.rt.metadata.type_def(cdef).ok_or("type")?;
            for i in 0..u32::from(cd.method_count) {
                let mi = cd.method_start + i;
                if let Some(mm) = self.rt.metadata.method(mi)
                    && i64::from(mm.slot) == slot
                    && mm.flags & 0x40 != 0
                {
                    found = mi;
                }
            }
            if cd.parent == NONE {
                break;
            }
            current = self.rt.registration.ty(cd.parent);
        }
        Ok(Some((found, owner)))
    }

    /// Makes a private nested type of this assembly (and the type arguments
    /// and elements in `ty`) internal.
    pub(super) fn widen_type(&mut self, ty: &Ty) {
        match ty {
            Ty::Def { def, .. } => {
                let (image, type_rid) = self.e.layout.types[*def as usize];
                if image == self.e.image {
                    let token = Token::new(TableId::TypeDef, type_rid);
                    let flags = self.e.builder.get(token, 0);
                    // NestedPrivate and NestedFamANDAssem become NestedAssembly.
                    if matches!(flags & 7, 3 | 6) {
                        self.e.builder.set(token, 0, (flags & !7) | 5);
                        // What its visible fields hold must now be visible too.
                        if let Some(d) = self.rt.metadata.type_def(*def) {
                            for f in 0..u32::from(d.field_count) {
                                let Some(field) = self.rt.metadata.field(d.field_start + f) else {
                                    continue;
                                };
                                let use_ = self.rt.registration.type_use(field.type_index);
                                if matches!(use_.attrs & 7, 3 | 5 | 6) {
                                    self.widen_type(&use_.ty);
                                }
                            }
                        }
                    }
                }
            }
            Ty::GenericInst { def, args, .. } => {
                self.widen_type(&Ty::Def {
                    def: *def,
                    value_type: false,
                });
                for a in args {
                    self.widen_type(a);
                }
            }
            Ty::SzArray(inner) | Ty::Array(inner, _) | Ty::Ptr(inner) => self.widen_type(inner),
            _ => {}
        }
    }

    /// Makes a method of this assembly that inlined code calls visible to
    /// the code it was inlined into.
    pub(super) fn widen_method_row(&mut self, rid: u32) {
        let token = Token::new(TableId::MethodDef, rid);
        if rid <= self.e.builder.row_count(TableId::MethodDef) {
            let flags = self.e.builder.get(token, 2);
            let wider = match flags & 7 {
                1 | 2 => 3,
                4 => 5,
                other => other,
            };
            self.e.builder.set(token, 2, (flags & !7) | wider);
        } else {
            self.e.widen_methods.insert(rid);
        }
    }

    pub(super) fn widen_method(&mut self, method: u32) -> R<()> {
        let owner = self.e.layout.method_owner[method as usize];
        let flags = self
            .rt
            .metadata
            .method(method)
            .map_or(6, |m| u32::from(m.flags) & 7);
        if self.accessible(owner, flags) {
            return Ok(());
        }
        let (image, rid) = self.e.layout.methods[method as usize];
        if image != self.e.image {
            fail!("inlined code calls a private method of another assembly");
        }
        // Its return and parameter types must be as visible as it now is.
        if let Some(m) = self.rt.metadata.method(method) {
            let mut types = vec![m.return_type];
            types.extend((0..u32::from(m.parameter_count)).filter_map(|p| {
                self.rt
                    .metadata
                    .parameter(m.parameter_start + p)
                    .map(|p| p.type_index)
            }));
            for t in types {
                let ty = self.rt.registration.ty(t);
                self.widen_type(&ty);
            }
        }
        self.widen_method_row(rid);
        // A virtual method's overrides must have its access (and it
        // theirs): widen the slot's methods up and down the hierarchy in
        // this assembly too.
        if let Some(m) = self.rt.metadata.method(method)
            && m.flags & 0x40 != 0
        {
            let (name, slot) = (m.name, m.slot);
            let image_types = self.e.layout.types.clone();
            for (t, &(image, _)) in image_types.iter().enumerate() {
                let t = t as u32;
                if image != self.e.image || t == owner {
                    continue;
                }
                if !self.derives(t, owner) && !self.derives(owner, t) {
                    continue;
                }
                let Some(d) = self.rt.metadata.type_def(t) else {
                    continue;
                };
                for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                    if self
                        .rt
                        .metadata
                        .method(mi)
                        .is_some_and(|x| x.flags & 0x40 != 0 && x.slot == slot && x.name == name)
                    {
                        let (img, r) = self.e.layout.methods[mi as usize];
                        if img == self.e.image {
                            self.widen_method_row(r);
                        }
                    }
                }
            }
        }
        // An event's accessors share its visibility, which C# reads from
        // the adder: widen them together.
        if let Some(d) = self.rt.metadata.type_def(owner) {
            let relative = method - d.method_start;
            for e in d.event_start..d.event_start + u32::from(d.event_count) {
                let Some(event) = self.rt.metadata.event(e) else {
                    continue;
                };
                if event.add != relative && event.remove != relative {
                    continue;
                }
                for sibling in [event.add, event.remove] {
                    if sibling < u32::from(d.method_count) && sibling != relative {
                        let (image, rid) =
                            self.e.layout.methods[(d.method_start + sibling) as usize];
                        if image == self.e.image {
                            self.widen_method_row(rid);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn method_token(
        &mut self,
        method: u32,
        spec: Option<&crate::registration::MethodSpec>,
    ) -> Token {
        match spec {
            None => self.e.method_ref(method, None),
            Some(spec) => {
                let owner = self.e.layout.method_owner[method as usize];
                let parent = if spec.class_args.is_empty() {
                    None
                } else {
                    let value_type = self
                        .rt
                        .metadata
                        .type_def(owner)
                        .is_some_and(|d| d.is_value_type());
                    let ty = Ty::GenericInst {
                        def: owner,
                        value_type,
                        args: spec.class_args.clone(),
                    };
                    Some(self.e.type_def_or_ref(&ty))
                };
                let base = self.e.method_ref(method, parent);
                if spec.method_args.is_empty() {
                    base
                } else {
                    self.e.method_spec(base, &spec.method_args)
                }
            }
        }
    }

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
        let (method, spec) = match self.sem(op.get_in(3))? {
            Sem::Usage(Usage::Method(m)) => (m, None),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec))
            }
            _ => fail!("a delegate of a method not named"),
        };
        let m = self.rt.metadata.method(method).ok_or("method")?;
        let is_static = m.flags & 0x10 != 0;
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
        let target = op.get_in(2);
        if is_static {
            if !self.f.vn(target).is_constant() || self.f.vn(target).get_offset() != 0 {
                fail!("a static method's delegate with a target");
            }
            self.asm.ldnull();
        } else {
            let owner = self.e.layout.method_owner[method as usize];
            let owner_ty = self
                .rt
                .metadata
                .type_def(owner)
                .map(|d| self.rt.registration.ty(d.byval_type))
                .ok_or("owner")?;
            if !is_ref(&owner_ty) {
                fail!("a delegate of a struct's method");
            }
            self.load(target, Some(&owner_ty))?;
        }
        self.widen_method(method)?;
        let token = self.method_token(method, spec.as_ref());
        self.asm.ldftn(token);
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
                    fail!("a substituted Type RGCTX entry not understood")
                }
            }
            Some(&(3, s)) => Sem::Usage(Usage::MethodSpec(s)),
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
            cls @ (Sem::Usage(Usage::Class(_)) | Sem::ClassTy(_) | Sem::MethodOwnerClass) => {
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

    fn libm_call(&mut self, op: &PcodeOp, math: MathFn) -> R<()> {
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
                let m = self
                    .rt
                    .library_method("Math", name, std::slice::from_ref(&double))
                    .ok_or(name)?;
                self.load(op.get_in(1), Some(&ty))?;
                if single {
                    self.asm.unary(0x6c);
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 1, true);
                if single {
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
                let m = self
                    .rt
                    .library_method("Math", name, &[double.clone(), double])
                    .ok_or(name)?;
                self.load(op.get_in(1), Some(&ty))?;
                if single {
                    self.asm.unary(0x6c);
                }
                self.load(op.get_in(2), Some(&ty))?;
                if single {
                    self.asm.unary(0x6c);
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 2, true);
                if single {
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
                let sin = self
                    .rt
                    .library_method("Math", "Sin", std::slice::from_ref(&double))
                    .ok_or("Math.Sin")?;
                let cos = self
                    .rt
                    .library_method("Math", "Cos", std::slice::from_ref(&double))
                    .ok_or("Math.Cos")?;
                let tx = self.temp(&ty);
                self.load(op.get_in(1), Some(&ty))?;
                self.asm.stloc(tx);
                for (slot, m) in [(2, sin), (3, cos)] {
                    self.store_out_place(op.get_in(slot), &ty, |t| {
                        t.asm.ldloc(tx);
                        if single {
                            t.asm.unary(0x6c);
                        }
                        let token = t.method_token(m, None);
                        t.asm.call(token, false, 1, true);
                        if single {
                            t.asm.unary(0x6b);
                        }
                        Ok(())
                    })?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn call(&mut self, op: &PcodeOp) -> R<()> {
        let target = self.target(op);
        if self.is_metadata_init(op)? {
            if let Some(v) = op.get_out()
                && let Sem::Usage(Usage::String(index)) = self.sem(v)?
            {
                self.emit_merged_string(v, index)?;
            }
            return Ok(());
        }
        if self.upkeep(op)?.is_some() {
            return Ok(());
        }
        if let Some(helper) = self.rt.helper(target) {
            return match helper {
                Helper::ClassInit
                | Helper::ObjectNew
                | Helper::WriteBarrier
                | Helper::NullCheck
                | Helper::MethodRgctxInit
                | Helper::ClassInitReturn
                | Helper::GetGenericVirtualMethod => Ok(()),
                Helper::Raise => {
                    self.load(op.get_in(1), Some(&Ty::Primitive(kind::OBJECT)))?;
                    self.asm.throw();
                    Ok(())
                }
                Helper::NewArray => {
                    let element = match self.class_ty_of(op.get_in(1))? {
                        Some(Ty::SzArray(element)) => *element,
                        Some(_) => fail!("newarr of a class that is not an array"),
                        None => fail!("newarr of an unknown class"),
                    };
                    self.load(op.get_in(2), Some(&Ty::Primitive(kind::I4)))?;
                    let token = self.e.type_def_or_ref(&element);
                    self.asm.newarr(token);
                    match op.get_out() {
                        Some(v) if self.is_needed(v) => self.store(v)?,
                        _ => self.asm.pop(),
                    }
                    Ok(())
                }
                Helper::IsInst => {
                    let ty = match self.sem(op.get_in(2))? {
                        Sem::Usage(Usage::Class(t)) => self.rt.registration.ty(t),
                        Sem::ClassTy(ty) => ty,
                        // An array store's check of the value against the
                        // array's element class, which `stelem` makes
                        // itself: only the dropped raise reads it.
                        Sem::ClassField {
                            of: ClassOf::Object(array),
                            ..
                        } if matches!(self.ty(array)?, Some(Ty::SzArray(_)))
                            && op.get_out().is_none_or(|v| !self.is_needed(v)) =>
                        {
                            return Ok(());
                        }
                        _ => fail!("isinst of an unknown class"),
                    };
                    let generic = matches!(ty, Ty::Var(_) | Ty::MVar(_));
                    if !is_ref(&ty) && !generic {
                        fail!("isinst of a value type");
                    }
                    self.load(op.get_in(1), Some(&Ty::Primitive(kind::OBJECT)))?;
                    let token = self.e.type_def_or_ref(&ty);
                    let current = self.current.ok_or("no current op")?;
                    if self.castclass.contains(&current) {
                        self.asm.castclass(token);
                    } else {
                        self.asm.isinst(token);
                    }
                    // To the type parameter itself (what C# writes for
                    // `(T)x` and `x as T`), the same for a reference type.
                    if generic {
                        self.asm.unbox_any(token);
                    }
                    match op.get_out() {
                        Some(v) if self.is_needed(v) => self.store(v)?,
                        _ => self.asm.pop(),
                    }
                    Ok(())
                }
                Helper::Box => {
                    let Some(ty) = self.class_ty_of(op.get_in(1))? else {
                        fail!("box of an unknown class");
                    };
                    if is_ref(&ty) || op.num_input() < 3 {
                        fail!("box of a reference type");
                    }
                    // The value at the address it is given.
                    let place = match self.addr_of(op.get_in(2))? {
                        Some(a) => self.place_at_any(a)?,
                        None => None,
                    };
                    let place = match place {
                        // A number kept on the stack: its variable.
                        Some(Place::Stack(slot)) if !self.is_struct(&ty) => Place::Local {
                            local: self.stack_local(slot, Some(&ty))?,
                            ty: ty.clone(),
                        },
                        p => p
                            .and_then(|p| self.place_of_type(p, &ty))
                            .ok_or("the value a box copies")?,
                    };
                    if self.is_struct(&ty) {
                        self.load_struct(&place, &ty)?;
                    } else {
                        self.load_place(&place)?;
                    }
                    let token = self.e.type_def_or_ref(&ty);
                    self.asm.box_(token);
                    match op.get_out() {
                        Some(v) if self.is_needed(v) => self.store(v)?,
                        _ => self.asm.pop(),
                    }
                    Ok(())
                }
                Helper::CompareExchange64 => {
                    if op.num_input() < 4 {
                        fail!("CompareExchange with too few arguments");
                    }
                    let (place, ty) = match self.place_of(op.get_in(1))? {
                        Some(Place::Stack(slot)) => {
                            let ty = self
                                .stack_types
                                .get(&slot)
                                .cloned()
                                .or_else(|| self.ty(op.get_in(2)).ok().flatten())
                                .or_else(|| self.ty(op.get_in(3)).ok().flatten())
                                .ok_or("CompareExchange stack slot type")?;
                            let local = self.stack_local(slot, Some(&ty))?;
                            (
                                Place::Local {
                                    local,
                                    ty: ty.clone(),
                                },
                                ty,
                            )
                        }
                        Some(p) => {
                            let ty = self.place_ty(&p).ok_or("CompareExchange place type")?;
                            (p, ty)
                        }
                        None => fail!("CompareExchange of an unknown place"),
                    };
                    let token = if is_ref(&ty) {
                        if ty == Ty::Primitive(kind::OBJECT) {
                            let m = self
                                .rt
                                .interlocked_compare_exchange(&ty)
                                .ok_or("Interlocked.CompareExchange(ref object)")?;
                            self.method_token(m, None)
                        } else {
                            let m = self
                                .rt
                                .interlocked_compare_exchange_generic()
                                .ok_or("Interlocked.CompareExchange<T>")?;
                            let spec = crate::registration::MethodSpec {
                                method: m,
                                class_args: Vec::new(),
                                method_args: vec![ty.clone()],
                            };
                            self.method_token(m, Some(&spec))
                        }
                    } else if matches!(ty, Ty::Primitive(kind::I8 | kind::R8 | kind::I)) {
                        let m = self
                            .rt
                            .interlocked_compare_exchange(&ty)
                            .ok_or("Interlocked.CompareExchange")?;
                        self.method_token(m, None)
                    } else {
                        fail!("CompareExchange of unsupported type");
                    };
                    self.writable(&place)?;
                    self.place_address(&place)?;
                    self.load(op.get_in(2), Some(&ty))?;
                    self.load(op.get_in(3), Some(&ty))?;
                    self.asm.call(token, false, 3, true);
                    match op.get_out() {
                        Some(v) if self.is_needed(v) => self.store(v)?,
                        _ => self.asm.pop(),
                    }
                    Ok(())
                }
                Helper::Libm(math) => self.libm_call(op, math),
                other => fail!("helper {other:?}"),
            };
        }
        if self.delegate_ctor(op)? {
            return Ok(());
        }
        let Some(callee) = self.callee(op)? else {
            if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() && op.num_input() > 1 {
                let hint = self.sem(op.get_in(op.num_input() - 1))?;
                if let Sem::Usage(Usage::MethodSpec(s)) = hint
                    && let Some(spec) = self.rt.registration.method_spec(s)
                {
                    let name = self.rt.metadata.method(spec.method).map_or("?", |m| m.name);
                    fail!(
                        "a call to unknown code at {target:#x}: {name} {:?} {:?}",
                        spec.class_args,
                        spec.method_args
                    )
                }
            }
            fail!("a call to unknown code at {target:#x}")
        };
        let m = self.rt.metadata.method(callee.method).ok_or("method")?;
        // Under full generic sharing, a return of a type parameter (or generic
        // struct containing one) travels via an extra `void*` output parameter
        // right before `MethodInfo*`, instead of in registers or `x8`.
        let shared_ret = self.rt.fully_shared_ret(target, callee.method);
        // A struct result too big for registers goes to memory the first
        // argument points to (`x8`).
        let hidden = !shared_ret && self.passes(&callee.ret) == abi::Pass::Indirect;
        let first = 1 + i32::from(hidden);
        let mut args: Vec<VarnodeId> = (first..op.num_input()).map(|i| op.get_in(i)).collect();
        // The hidden MethodInfo argument.
        if !args.is_empty() {
            args.pop();
        }
        let shared_ret_buf = if shared_ret { args.pop() } else { None };
        let expected = usize::from(m.parameter_count) + usize::from(!callee.is_static);
        if args.len() != expected {
            fail!(
                "call of {} with {} arguments, {} expected",
                m.name,
                args.len(),
                expected
            );
        }
        let mut param_types = Vec::new();
        // Which arguments go by reference.
        let mut by_ref = Vec::new();
        // Which arguments are passed by `void*` address under full generic sharing.
        let mut shared_param = Vec::new();
        if !callee.is_static {
            param_types.push(None);
            by_ref.push(true);
            shared_param.push(false);
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            by_ref.push(self.rt.registration.type_use(param.type_index).by_ref);
            shared_param.push(self.rt.fully_shared_param(target, callee.method, p));
            let (class, generic) = callee.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
                (s.class_args.clone(), s.method_args.clone())
            });
            param_types.push(Some(subst(
                &self.rt.registration.ty(param.type_index),
                &class,
                &generic,
            )));
        }
        for (k, t) in param_types.iter().enumerate() {
            if let Some(t) = t
                && !by_ref[k]
                && self.is_struct(t)
                && self.passes(t) == abi::Pass::None
            {
                fail!("a call that passes a struct of unknown layout");
            }
        }
        for t in [&callee.ret] {
            if self.is_struct(t) && self.passes(t) == abi::Pass::None {
                fail!("a call that passes or returns a struct of unknown layout");
            }
        }
        // An instance method of a struct takes `this` by reference: the
        // address of a struct the code keeps somewhere. A field, element
        // or `ref` parameter is one; a struct the code keeps on the stack
        // is not followed yet. Numbers live in locals of their own type.
        let value_receiver = !callee.is_static
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type());
        if !callee.is_static
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type() && !d.is_enum() && !is_primitive_def(&d))
        {
            let receiver = args.first().copied().ok_or("receiver")?;
            let addressable = self.byref_arg(receiver)?.is_some()
                || match self.sem(receiver)? {
                    Sem::Addr(a) => !matches!(
                        self.place_at_any(a)?,
                        None | Some(Place::Stack(_) | Place::Length(_))
                    ),
                    _ => false,
                };
            if !addressable {
                fail!("a call of a struct method");
            }
        }
        self.widen_method(callee.method)?;
        let token = self.method_token(callee.method, callee.spec.as_ref());
        let returns = callee.ret != Ty::Primitive(kind::VOID);
        if std::env::var_os("FATHOM_LIFT_TRACE").is_some() && m.name == ".ctor" {
            let object = args[0];
            eprintln!(
                "  ctor call: object sem {:?} def {:?}",
                self.sem(object),
                self.def(object).map(|d| d.code())
            );
        }
        // `new`: the constructor call on a freshly allocated object.
        if m.name == ".ctor"
            && let Sem::Uninit(_) = self.sem(args[0])?
        {
            // Structs put together field by field first, as below.
            let mut filled: HashMap<usize, u16> = HashMap::new();
            for (k, &arg) in args.iter().enumerate().skip(1) {
                if let Some(t) = param_types[k].clone()
                    && !by_ref[k]
                    && !shared_param[k]
                    && self.is_struct(&t)
                    && self.passes(&t) != abi::Pass::Indirect
                    && let parts::StructOf::Fields(parts) = self.struct_of(arg, &t)?
                {
                    let local = self.fill(&t, &parts)?;
                    filled.insert(k, local);
                }
            }
            for (k, &arg) in args.iter().enumerate().skip(1) {
                let want = param_types[k].clone();
                match want {
                    _ if filled.contains_key(&k) => self.asm.ldloc(filled[&k]),
                    Some(t) if shared_param[k] && !is_ref(&t) => {
                        if self.is_struct(&t) {
                            self.struct_at(arg, &t)?;
                        } else {
                            let place = self
                                .place_of(arg)?
                                .ok_or("a fully shared argument's value")?;
                            self.load_place(&place)?;
                        }
                    }
                    Some(t) if by_ref[k] && self.is_struct(&t) => {
                        self.load(arg, Some(&Ty::Ptr(Box::new(t))))?
                    }
                    Some(t) if self.is_struct(&t) => {
                        if self.passes(&t) == abi::Pass::Indirect {
                            self.struct_at(arg, &t)?;
                        } else {
                            self.build_struct(arg, &t)?;
                        }
                    }
                    want => self.load(arg, want.as_ref())?,
                }
            }
            self.asm.newobj(token, args.len() as i32 - 1);
            // The object lives in the allocation's variable.
            self.finish_newobj(args[0])?;
            return Ok(());
        }
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        // Structs put together field by field, before any argument is
        // pushed (as the code computes them before the call).
        let mut filled: HashMap<usize, u16> = HashMap::new();
        for (k, &arg) in args.iter().enumerate() {
            if let Some(t) = param_types[k].clone()
                && !by_ref[k]
                && !shared_param[k]
                && self.is_struct(&t)
                && self.passes(&t) != abi::Pass::Indirect
                && let parts::StructOf::Fields(parts) = self.struct_of(arg, &t)?
            {
                let local = self.fill(&t, &parts)?;
                filled.insert(k, local);
            }
        }
        for (k, &arg) in args.iter().enumerate() {
            let want = param_types[k].clone();
            if let Some(&local) = filled.get(&k) {
                self.asm.ldloc(local);
                continue;
            }
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, k as i32 + first)))
            {
                let param = declared.get(k).cloned().ok_or("parameter")?;
                if k == 0 && !callee.is_static {
                    self.unset_receiver(&param)?;
                } else {
                    self.unset_arg(&param, false)?;
                }
                continue;
            }
            // A value's own address: a struct and its first field (a
            // number, say) share one, and the callee's type says which.
            if k == 0
                && value_receiver
                && let Some(place) = self.receiver_place(arg)?
            {
                let class = callee.spec.as_ref().map_or(&[][..], |s| &s.class_args);
                let owner = self.owner_ty(m.declaring_type, class).ok_or("owner")?;
                let place = self
                    .place_of_type(place, &owner)
                    .ok_or("a value receiver of another type")?;
                if self.is_struct(&owner) {
                    self.writable(&place)?;
                }
                self.place_address(&place)?;
                continue;
            }
            // A value type passed by `void*` address under full generic sharing
            // (reference types are passed directly as `Il2CppObject*`).
            if let Some(t) = want.as_ref()
                && shared_param[k]
                && !is_ref(t)
            {
                if self.is_struct(t) {
                    self.struct_at(arg, t)?;
                } else {
                    let place = self
                        .place_of(arg)?
                        .ok_or("a fully shared argument's value")?;
                    self.load_place(&place)?;
                }
                continue;
            }
            // The address of a struct, which a field of it shares.
            if let Some(t) = want.as_ref()
                && by_ref[k]
                && self.is_struct(t)
            {
                self.load(arg, Some(&Ty::Ptr(Box::new(t.clone()))))?;
                continue;
            }
            // A struct: in registers, or the address of a copy.
            if let Some(t) = want.as_ref()
                && !by_ref[k]
                && self.is_struct(t)
            {
                if self.passes(t) == abi::Pass::Indirect {
                    self.struct_at(arg, t)?;
                } else {
                    self.build_struct(arg, t)?;
                }
                continue;
            }
            self.load(arg, want.as_ref())?;
        }
        self.asm.call(token, false, args.len() as i32, returns);
        if let Some(ret_buf) = shared_ret_buf {
            let ret = callee.ret.clone();
            if self.is_struct(&ret) {
                let place = match self.addr_of(ret_buf)? {
                    Some(a) => self.place_at_any(a)?,
                    None => None,
                }
                .and_then(|p| self.place_of_type(p, &ret))
                .ok_or("where a struct result goes")?;
                return self.store_struct(&place, &ret);
            }
            let place = self
                .place_of(ret_buf)?
                .ok_or("where a fully shared result goes")?;
            if let Place::Stack(slot) = place {
                let local = self.stack_local(slot, Some(&ret))?;
                if let Some(lt) = self.local_types.get(&local)
                    && *lt != ret
                    && !(is_ref(lt) && is_ref(&ret) && self.assignable_ref(&ret, lt))
                {
                    fail!("one stack slot reused for values of different types");
                }
                self.asm.stloc(local);
                return Ok(());
            }
            let tmp = self.temp(&ret);
            self.asm.stloc(tmp);
            return self.store_place(&place, |t| {
                t.asm.ldloc(tmp);
                Ok(())
            });
        }
        if hidden {
            let ret = callee.ret.clone();
            let place = match self.addr_of(op.get_in(1))? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, &ret))
            .ok_or("where a struct result goes")?;
            return self.store_struct(&place, &ret);
        }
        if returns {
            match op.get_out() {
                Some(v) if self.is_needed(v) => self.store(v)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }

    /// The varnode a new object is kept in: the allocation's output.
    pub(super) fn uninit_holder(&mut self, v: VarnodeId) -> R<VarnodeId> {
        let mut current = v;
        for _ in 0..8 {
            let Some(op) = self.def(current) else { break };
            match op.code() {
                OpCode::Call => return Ok(current),
                OpCode::Copy | OpCode::Cast | OpCode::Indirect => current = op.get_in(0),
                _ => break,
            }
        }
        // Store into the variable the constructor receiver belongs to.
        Ok(v)
    }

    /// The delegate and field of `System.Delegate` a value was loaded
    /// from.
    pub(super) fn delegate_field(&mut self, v: VarnodeId) -> R<Option<(VarnodeId, &'r str)>> {
        let r = self.root(v);
        let Some(load) = self.def(r) else {
            return Ok(None);
        };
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
    /// its `Invoke` method, the class arguments and the argument values.
    #[allow(clippy::type_complexity)]
    pub(super) fn delegate_invoke(
        &mut self,
        o: OpId,
    ) -> R<Option<(VarnodeId, u32, Ty, Vec<VarnodeId>)>> {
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
        let pointer = Ty::Primitive(kind::I);
        let mut types = vec![pointer.clone()];
        for p in 0..u32::from(m.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(m.parameter_start + p)
                .ok_or("parameter")?;
            let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
            if self.is_struct(&ty) {
                fail!("a delegate invoked with a struct");
            }
            types.push(ty);
        }
        types.push(pointer);
        let slots = self.arg_slots(o, &types)?;
        let first = self.delegate_field(op.get_in(slots[0]))?;
        let last = self.delegate_field(op.get_in(*slots.last().ok_or("slots")?))?;
        if first != Some((d, "method_code")) || last != Some((d, "method")) {
            fail!("a delegate invocation not understood");
        }
        let args = slots[1..slots.len() - 1]
            .iter()
            .map(|&s| op.get_in(s))
            .collect();
        Ok(Some((d, invoke, dty, args)))
    }

    pub(super) fn call_indirect(&mut self, op: &PcodeOp) -> R<()> {
        let current = self.current.ok_or("no current op")?;
        if let Some((d, invoke, dty, args)) = self.delegate_invoke(current)? {
            let m = self.rt.metadata.method(invoke).ok_or("method")?;
            let class = match &dty {
                Ty::GenericInst { args, .. } => args.clone(),
                _ => Vec::new(),
            };
            self.load(d, Some(&dty))?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = subst(&self.rt.registration.ty(param.type_index), &class, &[]);
                self.load(arg, Some(&ty))?;
            }
            let ret = subst(&self.rt.registration.ty(m.return_type), &class, &[]);
            if self.is_struct(&ret) {
                fail!("a delegate that returns a struct");
            }
            let parent = match &dty {
                Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(&dty)),
                _ => None,
            };
            let token = self.e.method_ref(invoke, parent);
            let returns = ret != Ty::Primitive(kind::VOID);
            self.asm.call(token, true, args.len() as i32 + 1, returns);
            if returns {
                match op.get_out() {
                    Some(v) if self.is_needed(v) => self.store(v)?,
                    _ => self.asm.pop(),
                }
            }
            return Ok(());
        }
        let (m, class_args, method_args, ret_ty, spec_id) = match self.sem(op.get_in(0))? {
            Sem::VSlot {
                object,
                slot,
                method: false,
                interface,
            } => {
                let Some((m, owner)) = self.virtual_method(object, slot, interface)? else {
                    fail!("vtable slot {slot}")
                };
                let class = self
                    .class_args(&owner, self.e.layout.method_owner[m as usize])
                    .unwrap_or_default();
                let ret_ty = self.return_type(m, &owner);
                (m, class, Vec::new(), ret_ty, None)
            }
            Sem::GenericVirtual {
                spec,
                method: false,
                ..
            } => {
                let s = self
                    .rt
                    .registration
                    .method_spec(spec)
                    .ok_or("method spec")?;
                let md = self.rt.metadata.method(s.method).ok_or("method")?;
                let ret_ty = subst(
                    &self.rt.registration.ty(md.return_type),
                    &s.class_args,
                    &s.method_args,
                );
                (s.method, s.class_args, s.method_args, ret_ty, Some(spec))
            }
            _ => fail!("an indirect call not through a vtable"),
        };
        let method = self.rt.metadata.method(m).ok_or("method")?;
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        if declared.len() != usize::from(method.parameter_count) + 1 {
            fail!(
                "virtual call of {} with an unexpected signature",
                method.name
            );
        }
        // Structs pass in ways only the method's prototype tells: the
        // call is analysed again with it.
        let callpoint = op.get_addr().get_offset();
        let fixed = self.fixed_calls.contains(&callpoint);
        if !fixed
            && declared
                .iter()
                .skip(1)
                .chain([&ret_ty])
                .any(|t| self.is_struct(t))
        {
            if let Some(spec) = spec_id {
                fail!("NEEDCALLSPEC:{callpoint}:{spec}");
            }
            let owner = self.e.layout.method_owner[m as usize];
            if self
                .rt
                .metadata
                .type_def(owner)
                .is_some_and(|d| d.generic_container != NONE)
            {
                fail!("a virtual call of a generic class's method that passes a struct");
            }
            fail!("NEEDCALLPROTO:{callpoint}:{m}");
        }
        let hidden = fixed && self.passes(&ret_ty) == abi::Pass::Indirect;
        let slots = self.arg_slots(self.current.ok_or("no current op")?, &declared)?;
        if slots.iter().any(|&s| s >= op.num_input()) {
            fail!("a virtual call with fewer inputs than parameters");
        }
        let args: Vec<VarnodeId> = slots.iter().map(|&s| op.get_in(s)).collect();
        if self
            .current
            .is_some_and(|c| self.dead_args.contains(&(c, slots[0])))
        {
            self.unset_receiver(declared.first().ok_or("receiver")?)?;
        } else {
            self.load(args[0], None)?;
        }
        for p in 0..u32::from(method.parameter_count) {
            let param = self
                .rt
                .metadata
                .parameter(method.parameter_start + p)
                .ok_or("parameter")?;
            let ty = subst(
                &self.rt.registration.ty(param.type_index),
                &class_args,
                &method_args,
            );
            let by_ref = self.rt.registration.type_use(param.type_index).by_ref;
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, slots[p as usize + 1])))
            {
                self.unset_arg(&ty, false)?;
                continue;
            }
            let arg = args[p as usize + 1];
            if self.is_struct(&ty) {
                if by_ref {
                    self.load(arg, Some(&Ty::Ptr(Box::new(ty.clone()))))?;
                } else if self.passes(&ty) == abi::Pass::Indirect {
                    self.struct_at(arg, &ty)?;
                } else if self.passes(&ty) == abi::Pass::None {
                    fail!("a virtual call that passes a struct of unknown layout");
                } else {
                    self.build_struct(arg, &ty)?;
                }
                continue;
            }
            self.load(arg, Some(&ty))?;
        }
        self.widen_method(m)?;
        let token = if class_args.is_empty() && method_args.is_empty() {
            self.e.method_ref(m, None)
        } else {
            let spec = crate::registration::MethodSpec {
                method: m,
                class_args,
                method_args,
            };
            self.method_token(m, Some(&spec))
        };
        if self.is_struct(&ret_ty) && self.passes(&ret_ty) == abi::Pass::None {
            fail!("a virtual call that returns a struct of unknown layout");
        }
        let returns = ret_ty != Ty::Primitive(kind::VOID);
        self.asm.call(token, true, args.len() as i32, returns);
        if hidden {
            let place = match self.addr_of(op.get_in(1))? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, &ret_ty))
            .ok_or("where a struct result goes")?;
            return self.store_struct(&place, &ret_ty);
        }
        if returns {
            match op.get_out() {
                Some(v) if self.is_needed(v) => self.store(v)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }
}
