//! Calls: which method code is (directly, through a vtable or interface
//! slot, or as shared generic code), its prototype and arguments, and the
//! IL that calls it.

use super::parts::Part;
use super::*;
use crate::lift::UNKNOWN_CODE;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// How a parameter of type `ty` travels in a call.
    pub(super) fn passes(&self, ty: &Ty) -> abi::Pass {
        let slot = crate::lift::slot(
            &self.rt.layouts,
            &TypeUse {
                ty: ty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        if matches!(slot, Slot::Struct(..))
            && crate::lift::slot_size(&slot, self.rt.layouts.ptr_size()).is_none()
        {
            return abi::Pass::None;
        }
        self.rt.arch.pass(&slot)
    }

    /// How a return value of type `ty` travels in a call.
    pub(super) fn passes_ret(&self, ty: &Ty) -> abi::Pass {
        let slot = crate::lift::slot(
            &self.rt.layouts,
            &TypeUse {
                ty: ty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        if matches!(slot, Slot::Struct(..))
            && crate::lift::slot_size(&slot, self.rt.layouts.ptr_size()).is_none()
        {
            return abi::Pass::None;
        }
        self.rt.arch.return_pass(&slot)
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
            OpCode::Callind => {
                if let Some((overridden, _)) = self.callee_overrides.get(&op_key(op)) {
                    let (class, generic) = overridden
                        .spec
                        .as_ref()
                        .map_or((Vec::new(), Vec::new()), |s| {
                            (s.class_args.clone(), s.method_args.clone())
                        });
                    (overridden.method, class, generic)
                } else {
                    match self.sem(op.get_in(0))? {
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
                        Sem::RgctxFn(spec) => (spec.method, spec.class_args, spec.method_args),
                        _ => return Ok(None),
                    }
                }
            }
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
                            Sem::RgctxFn(spec) => self
                                .rt
                                .metadata
                                .method(spec.method)
                                .map(|md| {
                                    subst(
                                        &self.rt.registration.ty(md.return_type),
                                        &spec.class_args,
                                        &spec.method_args,
                                    )
                                })
                                .unwrap_or(Ty::Primitive(kind::VOID)),
                            _ => self
                                .callee_overrides
                                .get(&op_key(op))
                                .map_or(Ty::Primitive(kind::VOID), |(c, _)| c.ret.clone()),
                        };
                        self.passes_ret(&ret) == abi::Pass::Indirect
                    }
                    None => false,
                }
            } else {
                match self.callee(op) {
                    Ok(Some(c)) => {
                        let abi_method = self
                            .callee_overrides
                            .get(&op_key(op))
                            .map_or(c.method, |(_, orig)| *orig);
                        !self.rt.fully_shared_ret(self.target(op), abi_method)
                            && self.passes_ret(&c.ret) == abi::Pass::Indirect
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
        let param_slots: Vec<Slot> = types
            .iter()
            .map(|t| {
                crate::lift::slot(
                    &self.rt.layouts,
                    &TypeUse {
                        ty: t.clone(),
                        by_ref: false,
                        attrs: 0,
                    },
                )
            })
            .collect();
        let assigned_regs = self.rt.arch.assign(&param_slots);
        let mut slots = Vec::new();
        for reg in assigned_regs {
            let Some((float, number)) = reg else {
                fail!("an indirect call with a parameter on the stack");
            };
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
        // An array or a string takes no object of a class, and arrays only
        // those whose elements are alike.
        let class = |t: &Ty| match t {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => {
                self.rt.metadata.type_def(*def).is_some_and(|d| {
                    d.flags & 0x20 == 0
                        && !(d.namespace == "System" && matches!(d.name, "Object" | "Array"))
                })
            }
            _ => false,
        };
        match (param, arg) {
            (Ty::SzArray(want), Ty::SzArray(have)) => {
                return match (is_ref(want), is_ref(have)) {
                    (true, true) => self.fits(have, want) || self.fits(want, have),
                    (false, false) => self.size_of(want) == self.size_of(have),
                    _ => false,
                };
            }
            (Ty::SzArray(_), Ty::Primitive(kind::STRING))
            | (Ty::Primitive(kind::STRING), Ty::SzArray(_)) => return false,
            (Ty::SzArray(_) | Ty::Primitive(kind::STRING), other) if class(other) => return false,
            _ => {}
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
        if let Some((overridden, _)) = self.callee_overrides.get(&op_key(op)) {
            return Ok(Some(overridden.clone()));
        }
        let target = self.target(op);
        if self.rt.helper(target).is_some() {
            return Ok(None);
        }
        let mut candidates = self.rt.methods.get(&target).cloned().unwrap_or_default();
        let mut specs = self.rt.specs.get(&target).cloned().unwrap_or_default();
        if candidates.is_empty()
            && specs.is_empty()
            && let Some(matched) = self.rt.inline_copy(target)
        {
            candidates = matched.methods;
            specs = matched.specs;
        }
        // The hidden MethodInfo argument names the method when given.
        // Skip inspecting it when a single non-generic method owns this address:
        // a recycled register in the MethodInfo slot cannot change the callee,
        // and tracing a loop-carried MethodInfo can recurse back into the return
        // value's own type.
        let unique_non_generic = candidates.len() == 1
            && specs.is_empty()
            && self.rt.metadata.method(candidates[0]).is_some_and(|mm| {
                mm.generic_container == NONE
                    && self
                        .rt
                        .metadata
                        .type_def(mm.declaring_type)
                        .is_some_and(|d| d.generic_container == NONE)
            });
        let last = op.get_in(op.num_input() - 1);
        let hint = if !unique_non_generic && op.num_input() > 1 {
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
        let merged_hint = !unique_non_generic
            && (matches!(hint, Sem::Mixed(_))
                || (op.num_input() > 1
                    && self.def(self.root(last)).is_some_and(|d| {
                        d.code() == OpCode::Load
                            && matches!(self.sem(d.get_in(1)), Ok(Sem::Mixed(_)))
                    })));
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
            Sem::RgctxMethod(ref spec) => {
                let fits = unnamed
                    || candidates.contains(&spec.method)
                    || specs.iter().any(|&x| {
                        self.rt.registration.method_spec(x).map(|y| y.method) == Some(spec.method)
                    });
                if fits { hint } else { Sem::Value }
            }
            _ => Sem::Value,
        };
        let named = matches!(hint, Sem::Usage(Usage::MethodSpec(_)) | Sem::RgctxMethod(_));
        let (method, spec) = match hint {
            Sem::Usage(Usage::Method(m)) => (m, None),
            Sem::Usage(Usage::MethodSpec(s)) => {
                let spec = self.rt.registration.method_spec(s).ok_or("a method spec")?;
                (spec.method, Some(spec))
            }
            Sem::RgctxMethod(spec) => (spec.method, Some(spec)),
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
                let distinct: fathom_cil::det::HashSet<u32> =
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
        // Code a generic class or method's reference-type instances share
        // calls the code of `object`'s instance where its own type arguments
        // go: only the runtime generic context (or an invariant `ref`
        // parameter) says which instance.
        let in_generic = self
            .rt
            .metadata
            .type_def(self.owner)
            .is_some_and(|d| d.generic_container != NONE)
            || self
                .rt
                .metadata
                .method(self.method)
                .is_some_and(|m| m.generic_container != NONE);
        let mut spec = spec;
        if !named
            && in_generic
            && spec.as_ref().is_some_and(|s| {
                s.class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| *t == Ty::Primitive(kind::OBJECT))
            })
        {
            let recovered = self.rt.metadata.method(method).and_then(|mm| {
                let s = spec.as_ref()?;
                if s.class_args
                    .iter()
                    .any(|t| *t == Ty::Primitive(kind::OBJECT))
                {
                    return None;
                }
                let mut method_args = s.method_args.clone();
                let is_static = mm.flags & 0x10 != 0;
                let base_in = if is_static { 1 } else { 2 };
                for p in 0..u32::from(mm.parameter_count) {
                    let param = self.rt.metadata.parameter(mm.parameter_start + p)?;
                    let tu = self.rt.registration.type_use(param.type_index);
                    if !tu.by_ref {
                        continue;
                    }
                    let Ty::MVar(idx) = tu.ty else {
                        continue;
                    };
                    let idx = usize::from(idx);
                    if method_args.get(idx) != Some(&Ty::Primitive(kind::OBJECT)) {
                        continue;
                    }
                    let arg_i = base_in + p as i32;
                    if arg_i >= op.num_input() {
                        continue;
                    }
                    let arg_vn = op.get_in(arg_i);
                    let arg_ty = self
                        .byref_arg(arg_vn)
                        .ok()
                        .flatten()
                        .map(|a| self.sig.params[usize::from(a)].ty.ty.clone());
                    if let Some(t) = arg_ty
                        && t != Ty::Primitive(kind::OBJECT)
                    {
                        method_args[idx] = t;
                    }
                }
                if method_args
                    .iter()
                    .any(|t| *t == Ty::Primitive(kind::OBJECT))
                {
                    None
                } else {
                    Some(crate::registration::MethodSpec {
                        method: s.method,
                        class_args: s.class_args.clone(),
                        method_args,
                    })
                }
            });
            if let Some(recovered) = recovered {
                spec = Some(recovered);
            } else {
                fail!("a call shared generic code makes for its type arguments");
            }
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
        let spec = match hint {
            Sem::Usage(Usage::MethodSpec(s)) => {
                let Some(spec) = self.rt.registration.method_spec(*s) else {
                    return Ok(false);
                };
                spec
            }
            Sem::RgctxMethod(spec) => spec.clone(),
            _ => return Ok(false),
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
        let hidden = self.passes_ret(&ret) == abi::Pass::Indirect;
        Ok(op.num_input() as usize
            == usize::from(m.parameter_count) + usize::from(instance) + usize::from(hidden) + 2)
    }

    /// The method in `slot` of the vtable of `object`'s static type.
    fn lookup_vtable_slot(&self, ty: &Ty, slot: i64) -> R<Option<(u32, Ty)>> {
        if slot < 0 {
            return Ok(None);
        }
        let (def, owner) = match ty {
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
        // Interfaces use their own per-interface slot numbers (handled via the
        // `interface = Some(..)` path), not class vtables.
        if d.flags & 0x20 != 0 {
            return Ok(None);
        }
        if slot >= i64::from(d.vtable_count) {
            return Ok(None);
        }
        let encoded = self
            .rt
            .metadata
            .vtable_method(d.vtable_start + slot as u32)
            .ok_or("vtable")?;
        // A concrete slot holds a MethodDef (tag 3) or a generic MethodSpec
        // (tag 6). An unimplemented abstract slot has tag 0 (kMetadataUsageInvalid,
        // encoded as 0 or 1); the ancestor walk below finds its virtual declaration.
        let (usage_kind, usage_idx) = self.rt.metadata.decode_encoded_index(encoded);
        let mut found = match usage_kind {
            3 => Some(usage_idx),
            6 => self
                .rt
                .registration
                .method_spec(usage_idx)
                .map(|s| s.method),
            0 => None,
            _ => return Ok(None),
        };
        // Call the slot's first declaration, as C# does: walk up to the
        // newslot method it overrides (and also locate abstract methods whose
        // vtable entry has tag 0).
        let mut current = ty.clone();
        for _ in 0..32 {
            let cdef = match &current {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
                _ => break,
            };
            let cd = self.rt.metadata.type_def(cdef).ok_or("type")?;
            for i in 0..u32::from(cd.method_count) {
                let mi = cd.method_start + i;
                if let Some(mm) = self.rt.metadata.method(mi)
                    && i64::from(mm.slot) == slot
                    && mm.flags & 0x40 != 0
                {
                    found = Some(mi);
                }
            }
            if cd.parent == NONE {
                break;
            }
            current = self.rt.registration.ty(cd.parent);
        }
        Ok(found.map(|m| (m, owner)))
    }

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
        if let Some(res) = self.lookup_vtable_slot(&ty, slot)? {
            return Ok(Some(res));
        }
        // A slot past the static type's vtable: the class the code
        // tested the object for has it. The least derived of them names
        // the slot's method; tested classes off one line of descent do
        // not say which.
        let mut defs: Vec<(u32, u32)> = Vec::new();
        for k in self.tested(object) {
            let kty = self.rt.registration.ty(k);
            let def = match &kty {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
                _ => continue,
            };
            if self.lookup_vtable_slot(&kty, slot)?.is_some() {
                defs.push((k, def));
            }
        }
        let base = defs
            .iter()
            .find(|&&(_, d)| defs.iter().all(|&(_, other)| self.derives(other, d)));
        if let Some(&(k, _)) = base {
            let kty = self.rt.registration.ty(k);
            return self.lookup_vtable_slot(&kty, slot);
        }
        Ok(None)
    }

    pub(super) fn widen_type(&mut self, ty: &Ty) {
        self.e.widen_type(ty);
    }

    pub(super) fn widen_method(&mut self, method: u32) -> R<()> {
        self.widen_called(method, None)
    }

    /// [`Self::widen_method`] of a method called on `receiver`, which C#
    /// asks about too when the method is `protected`.
    fn widen_called(&mut self, method: u32, receiver: Option<VarnodeId>) -> R<()> {
        let owner = self.e.layout.method_owner[method as usize];
        let flags = self
            .rt
            .metadata
            .method(method)
            .map_or(6, |m| u32::from(m.flags) & 7);
        let accessible = match receiver {
            Some(v) if !self.is_this(v)? => {
                let ty = self.ty(v)?;
                self.instance_accessible(owner, flags, ty.as_ref())
            }
            _ => self.accessible(owner, flags),
        };
        if accessible {
            return Ok(());
        }
        let (image, rid) = self.e.layout.methods[method as usize];
        if image != self.e.image {
            fail!("inlined code calls a private method of another assembly");
        }
        self.widen_type(&Ty::Def {
            def: owner,
            value_type: false,
        });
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
        self.e.widen_method(rid);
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
                            self.e.widen_method(r);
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
                            self.e.widen_method(rid);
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

    pub(super) fn call(&mut self, op: &PcodeOp) -> R<()> {
        let target = self.target(op);
        if self.is_metadata_init(op)? {
            if let Some(v) = op.get_out() {
                if let Sem::Usage(Usage::String(index)) = self.sem(v)? {
                    self.emit_merged_string(v, index)?;
                } else if op.num_input() >= 2 && self.sem(op.get_in(1))? == Sem::StringAddr {
                    match self.slot_of(op.get_in(1))? {
                        Holder::Arg(a) => self.asm.ldarg(a),
                        Holder::Local(l) => self.asm.ldloc(l),
                    }
                    self.store(v)?;
                }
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
                | Helper::ArrayElementTypeCheck
                | Helper::MemoryBarrier
                | Helper::MethodRgctxInit
                | Helper::ClassInitReturn
                | Helper::FieldAddress
                | Helper::GetGenericVirtualMethod => Ok(()),
                Helper::ArraySetAt => self.array_set_at(op),
                Helper::Memcpy | Helper::Memset | Helper::Memmove => {
                    self.mem_helper_call(op, helper)
                }
                Helper::Raise => {
                    // `ldnull; throw` is what the lifter writes after code
                    // that never returns, where nothing is thrown: a throw of
                    // null itself is not written the same way.
                    let thrown = op.get_in(1);
                    if self.f.vn(thrown).is_constant() && self.f.vn(thrown).get_offset() == 0 {
                        fail!("a throw of null");
                    }
                    self.load(thrown, Some(&Ty::Primitive(kind::OBJECT)))?;
                    self.asm.throw();
                    Ok(())
                }
                // One the C# does not throw by itself (`raise_implied`).
                Helper::RaiseNamed(name @ ("NullReferenceException" | "OverflowException")) => {
                    let ctor = self
                        .rt
                        .library_ctor(name)
                        .ok_or("an exception's constructor")?;
                    let token = self.e.method_ref(ctor, None);
                    self.asm.newobj(token, 0);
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
                // A handler's own test of what it caught: `e is T`.
                Helper::IsAssignableFrom => {
                    let Ok(ty) = self.resolve_catch_ty(op.get_in(1)) else {
                        if self.is_pairip_usage_value(op.get_in(1)) {
                            fail!("metadata usage encrypted by PairIP");
                        }
                        fail!("a type test against an unknown class");
                    };
                    let Sem::Klass(object) = self.sem(op.get_in(2))? else {
                        fail!("a type test of an unknown object's class");
                    };
                    self.load(object, Some(&Ty::Primitive(kind::OBJECT)))?;
                    let token = self.e.type_def_or_ref(&ty);
                    self.asm.isinst(token);
                    self.asm.ldnull();
                    self.asm.compare(3);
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
                    let mut bits = None;
                    let place = match place {
                        // A number kept on the stack: its variable.
                        Some(Place::Stack(slot)) if !self.is_struct(&ty) => {
                            let local = self.stack_local(slot, Some(&ty))?;
                            // A slot whose variable is narrower than the value
                            // boxed (two `int` locals in an 8-byte slot): the
                            // variable has only some of its bytes.
                            if self
                                .stack_local_ty(local, slot)
                                .is_some_and(|lt| self.size_of(&lt) < self.size_of(&ty))
                            {
                                fail!("a box of a value wider than its stack variable");
                            }
                            // A slot that also keeps the other kind of
                            // number: its bits.
                            bits = self
                                .local_types
                                .get(&local)
                                .and_then(|lt| super::values::bit_cast(lt, &ty));
                            Place::Local {
                                local,
                                ty: ty.clone(),
                            }
                        }
                        p => p
                            .and_then(|p| self.place_of_type(p, &ty))
                            .ok_or("the value a box copies")?,
                    };
                    if let (Some(bits), Place::Local { local, .. }) = (bits, &place) {
                        self.asm.ldloc(*local);
                        self.bit_cast(bits)?;
                    } else if self.is_struct(&ty) {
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
                        "{UNKNOWN_CODE}{target:#x}: {name} {:?} {:?}",
                        spec.class_args,
                        spec.method_args
                    )
                }
            }
            fail!("{UNKNOWN_CODE}{target:#x}")
        };
        let m = self.rt.metadata.method(callee.method).ok_or("method")?;
        let abi_method = self
            .callee_overrides
            .get(&op_key(op))
            .map_or(callee.method, |(_, orig)| *orig);
        // Under full generic sharing, a return of a type parameter (or generic
        // struct containing one) travels via an extra `void*` output parameter
        // right before `MethodInfo*`, instead of in registers or `x8`.
        let shared_ret = self.rt.fully_shared_ret(target, abi_method);
        // A struct result too big for registers goes to memory the first
        // argument points to (`x8`).
        let hidden = !shared_ret && self.passes_ret(&callee.ret) == abi::Pass::Indirect;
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
            shared_param.push(self.rt.fully_shared_param(target, abi_method, p));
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
            if self.is_struct(t) && self.passes_ret(t) == abi::Pass::None {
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
        // IL2CPP lowers `new string(...)` (`String..ctor`, internalcall) into
        // calls to private `System.String::CreateString(...)`. Rewrite back to
        // `newobj System.String..ctor(...)` with matching parameter signature.
        if m.name == "CreateString"
            && !shared_ret
            && callee.ret == Ty::Primitive(kind::STRING)
            && self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.namespace == "System" && d.name == "String")
        {
            let td = self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .ok_or("String")?;
            let want_params: Vec<Ty> = (0..u32::from(m.parameter_count))
                .filter_map(|p| {
                    self.rt
                        .metadata
                        .parameter(m.parameter_start + p)
                        .map(|pp| self.rt.registration.ty(pp.type_index))
                })
                .collect();
            let matching_ctor = (want_params.len() == usize::from(m.parameter_count))
                .then(|| {
                    (td.method_start..td.method_start + u32::from(td.method_count)).find(|&mi| {
                        let Some(cm) = self.rt.metadata.method(mi) else {
                            return false;
                        };
                        if cm.name != ".ctor"
                            || cm.flags & 0x10 != 0
                            || cm.parameter_count != m.parameter_count
                            || !self.accessible(m.declaring_type, u32::from(cm.flags & 7))
                        {
                            return false;
                        }
                        (0..u32::from(cm.parameter_count)).all(|p| {
                            self.rt
                                .metadata
                                .parameter(cm.parameter_start + p)
                                .is_some_and(|pp| {
                                    self.rt.registration.ty(pp.type_index)
                                        == want_params[p as usize]
                                })
                        })
                    })
                })
                .flatten();
            if let Some(ctor) = matching_ctor {
                let skip = usize::from(!callee.is_static);
                let mut filled: HashMap<usize, u16> = HashMap::default();
                for (k, &arg) in args.iter().enumerate().skip(skip) {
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
                for (k, &arg) in args.iter().enumerate().skip(skip) {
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
                        Some(t) if by_ref[k] => self.load(arg, Some(&Ty::Ptr(Box::new(t))))?,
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
                let ctor_tok = self.e.method_ref(ctor, None);
                self.asm.newobj(ctor_tok, (args.len() - skip) as i32);
                if let Some(out) = op.get_out() {
                    self.store(out)?;
                } else {
                    self.asm.pop();
                }
                return Ok(());
            }
        }
        if m.name == ".ctor"
            && let Sem::Uninit(alloc_ty) = self.sem(args[0])?
        {
            let ctor_owner = self.e.layout.method_owner[callee.method as usize];
            let alloc_def = self.rt.layouts.def_of(&alloc_ty);
            if alloc_def != Some(ctor_owner) {
                fail!("an inlined constructor calls a base constructor on an allocated subclass");
            }
        }
        let receiver = args.first().copied().filter(|_| !callee.is_static);
        self.widen_called(callee.method, receiver)?;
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
            let mut filled: HashMap<usize, u16> = HashMap::default();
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
                    Some(t) if by_ref[k] => self.load(arg, Some(&Ty::Ptr(Box::new(t))))?,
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
        let mut filled: HashMap<usize, u16> = HashMap::default();
        for (k, &arg) in args.iter().enumerate() {
            if let Some(t) = param_types[k].clone()
                && !by_ref[k]
                && !shared_param[k]
                && self.is_struct(&t)
                && self.passes(&t) != abi::Pass::Indirect
                && let parts::StructOf::Fields(parts) = self.struct_of(arg, &t)?
            {
                // The calls the arguments before it come from ran before a
                // read that can raise.
                let mut raises = false;
                for part in &parts {
                    raises |= self.part_may_raise(part)?;
                }
                if raises {
                    for (j, &before) in args.iter().enumerate().take(k) {
                        if !filled.contains_key(&j)
                            && !(j == 0 && value_receiver)
                            && !by_ref[j]
                            && !shared_param[j]
                            && let Some(local) = self.called_first(before)?
                        {
                            filled.insert(j, local);
                        }
                    }
                }
                let local = self.fill(&t, &parts)?;
                filled.insert(k, local);
            }
        }
        let mut constrained_ty: Option<Ty> = None;
        for (k, &arg) in args.iter().enumerate() {
            let want = param_types[k].clone();
            if let Some(&local) = filled.get(&k) {
                self.asm.ldloc(local);
                continue;
            }
            if k == 0
                && !callee.is_static
                && let Some((boxed_ty, val_vn, _)) =
                    self.current.and_then(|c| self.fake_boxes.get(&c)).cloned()
            {
                if m.flags & 0x40 != 0 {
                    let tmp = self.temp(&boxed_ty);
                    self.load(val_vn, Some(&boxed_ty))?;
                    self.asm.stloc(tmp);
                    self.asm.ldloca(tmp);
                    constrained_ty = Some(boxed_ty);
                } else {
                    self.load(val_vn, Some(&boxed_ty))?;
                    let box_tok = self.e.type_def_or_ref(&boxed_ty);
                    self.asm.box_(box_tok);
                }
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
                let has_private_field = {
                    let mut cur = &place;
                    let mut priv_found = false;
                    loop {
                        match cur {
                            Place::Field { owner, field, .. }
                            | Place::Static { owner, field, .. } => {
                                if !self.field_visible(*owner, *field) {
                                    priv_found = true;
                                }
                                break;
                            }
                            Place::Inner {
                                outer,
                                owner,
                                field,
                                ..
                            } => {
                                if !self.field_visible(*owner, *field) {
                                    priv_found = true;
                                    break;
                                }
                                cur = outer;
                            }
                            _ => break,
                        }
                    }
                    priv_found
                };
                let readonly_call = m.name.starts_with("get_")
                    || matches!(
                        m.name,
                        "ToString" | "GetHashCode" | "Equals" | "CompareTo" | "GetValueOrDefault"
                    );
                if has_private_field && readonly_call {
                    self.read_address(&place)?;
                } else {
                    if self.is_struct(&owner) {
                        self.writable(&place)?;
                    }
                    self.place_address(&place)?;
                }
                continue;
            }
            // Never emit a constant null or raw stack/managed address as the
            // receiver of an instance call on a reference type.
            if k == 0 && !callee.is_static && !value_receiver {
                if self.f.vn(arg).is_constant() {
                    fail!("a call whose receiver is null");
                }
                if matches!(self.sem(arg)?, Sem::Addr(_) | Sem::Statics(_)) {
                    fail!("a managed address used as an object reference");
                }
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
            // A `ref` / `out` argument: pass its pointer type so `load`
            // recognises the managed address as intentional.
            if let Some(t) = want.as_ref()
                && by_ref[k]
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
            if want.is_none() && k == 0 && !callee.is_static && !value_receiver {
                let class = callee.spec.as_ref().map_or(&[][..], |s| &s.class_args);
                let owner = self.owner_ty(m.declaring_type, class);
                self.load_receiver(arg, owner.as_ref())?;
                continue;
            }
            self.load(arg, want.as_ref())?;
        }
        if let Some(cty) = constrained_ty {
            let ctok = self.e.type_def_or_ref(&cty);
            self.asm.constrained(ctok);
            self.asm.call(token, true, args.len() as i32, returns);
        } else {
            self.asm.call(token, false, args.len() as i32, returns);
        }
        if let Some(ret_buf) = shared_ret_buf {
            return self.store_shared_result(ret_buf, &callee.ret);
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
                Some(v) if self.is_needed(v) => self.store_call_result(v, &callee.ret)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }

    /// Stores the result a call left on the stack where the build's call of
    /// fully shared code had it written, `buffer`.
    pub(super) fn store_shared_result(&mut self, buffer: VarnodeId, ret: &Ty) -> R<()> {
        if self.is_struct(ret) {
            let place = match self.addr_of(buffer)? {
                Some(a) => self.place_at_any(a)?,
                None => None,
            }
            .and_then(|p| self.place_of_type(p, ret))
            .ok_or("where a struct result goes")?;
            return self.store_struct(&place, ret);
        }
        let place = self
            .place_of(buffer)?
            .ok_or("where a fully shared result goes")?;
        if let Place::Stack(slot) = place {
            let local = self.stack_local(slot, Some(ret))?;
            if let Some(lt) = self.local_types.get(&local)
                && lt != ret
                && !(is_ref(lt) && is_ref(ret) && self.assignable_ref(ret, lt))
            {
                fail!("one stack slot reused for values of different types");
            }
            self.asm.stloc(local);
            return Ok(());
        }
        let tmp = self.temp(ret);
        self.asm.stloc(tmp);
        self.store_place(&place, |t| {
            t.asm.ldloc(tmp);
            Ok(())
        })
    }

    /// Converts a struct value of type `have` on the stack into a single-field
    /// wrapper struct `want` (same size, one field of type `have` at offset 0)
    /// via an accessible 1-argument constructor or field assignment; fails
    /// closed otherwise.
    fn wrap_single_field_struct(&mut self, have: &Ty, want: &Ty) -> R<()> {
        if self.size_of(have) != self.size_of(want) {
            fail!("a call returning a struct stored into a variable of another struct type");
        }
        let Some((owner, fields)) = self.struct_fields(want) else {
            fail!("a call returning a struct stored into a variable of another struct type");
        };
        if fields.len() != 1 || fields[0].1 != 0 || fields[0].2 != *have {
            fail!("a call returning a struct stored into a variable of another struct type");
        }
        let field_idx = fields[0].0;
        let class_args: Vec<Ty> = match want {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        if let Some(d) = self.rt.metadata.type_def(owner) {
            for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                let Some(m) = self.rt.metadata.method(mi) else {
                    continue;
                };
                if mi == self.method
                    || m.name != ".ctor"
                    || m.flags & 0x10 != 0
                    || m.parameter_count != 1
                    || !self.accessible(owner, u32::from(m.flags & 7))
                {
                    continue;
                }
                let Some(param) = self.rt.metadata.parameter(m.parameter_start) else {
                    continue;
                };
                if param.type_index == NONE {
                    continue;
                }
                let raw = self.rt.registration.type_use(param.type_index);
                if raw.by_ref && raw.attrs & 0x02 != 0 && raw.attrs & 0x01 == 0 {
                    continue;
                }
                if subst(&raw.ty, &class_args, &[]) != *have {
                    continue;
                }
                if raw.by_ref {
                    let tmp = self.temp(have);
                    self.asm.stloc(tmp);
                    self.asm.ldloca(tmp);
                }
                let spec = (!class_args.is_empty()).then(|| crate::registration::MethodSpec {
                    method: mi,
                    class_args: class_args.clone(),
                    method_args: Vec::new(),
                });
                let tok = self.method_token(mi, spec.as_ref());
                self.asm.newobj(tok, 1);
                return Ok(());
            }
        }
        if self.field_visible(owner, field_idx) {
            let f_idx = self
                .rt
                .metadata
                .type_def(owner)
                .map_or(0, |d| d.field_start)
                + field_idx;
            let read_only = self
                .rt
                .metadata
                .field(f_idx)
                .is_some_and(|f| self.rt.registration.type_use(f.type_index).attrs & 0x20 != 0);
            let same_image = self.e.layout.fields[f_idx as usize].0 == self.e.image;
            if !read_only || same_image {
                let val_tmp = self.temp(have);
                self.asm.stloc(val_tmp);
                let out_tmp = self.temp(want);
                let out_tok = self.e.type_def_or_ref(want);
                self.asm.ldloca(out_tmp);
                self.asm.initobj(out_tok);
                self.asm.ldloca(out_tmp);
                self.asm.ldloc(val_tmp);
                let field_tok = self.field_token(owner, field_idx, want)?;
                self.asm.stfld(field_tok);
                self.asm.ldloc(out_tmp);
                return Ok(());
            }
        }
        fail!("a call returning a struct stored into a variable of another struct type");
    }

    fn store_call_result(&mut self, v: VarnodeId, ret: &Ty) -> R<()> {
        if self.inline_targets.last() != Some(&v)
            && self.is_struct(ret)
            && let Ok(holder) = self.holder_of(v)
        {
            let declared = match holder {
                Holder::Local(l) => self.local_types.get(&l).cloned(),
                Holder::Arg(a) => {
                    let p = &self.sig.params[usize::from(a)].ty;
                    (!p.by_ref).then(|| p.ty.clone())
                }
            };
            if let Some(d) = declared
                && self.is_struct(&d)
                && d != *ret
            {
                self.wrap_single_field_struct(ret, &d)?;
            }
        }
        if let Some((_, conv)) = self.low_half(ret, self.f.vn(v).get_size()) {
            self.asm.unary(conv);
        }
        self.store(v)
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

    /// The method an indirect call (not a delegate's) calls: the method,
    /// its class and method type arguments, its return type, the
    /// `MethodSpec` when generic virtual, and whether through an RGCTX.
    #[allow(clippy::type_complexity)]
    pub(super) fn indirect_target(
        &mut self,
        op: &PcodeOp,
    ) -> R<(u32, Vec<Ty>, Vec<Ty>, Ty, Option<u32>, bool)> {
        Ok(
            if let Some((overridden, _)) = self.callee_overrides.get(&op_key(op)).cloned() {
                let (class, generic) = overridden
                    .spec
                    .as_ref()
                    .map_or((Vec::new(), Vec::new()), |s| {
                        (s.class_args.clone(), s.method_args.clone())
                    });
                (
                    overridden.method,
                    class,
                    generic,
                    overridden.ret,
                    None,
                    true,
                )
            } else {
                match self.sem(op.get_in(0))? {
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
                        (m, class, Vec::new(), ret_ty, None, false)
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
                        (
                            s.method,
                            s.class_args,
                            s.method_args,
                            ret_ty,
                            Some(spec),
                            false,
                        )
                    }
                    Sem::RgctxFn(spec) => {
                        let md = self.rt.metadata.method(spec.method).ok_or("method")?;
                        let ret_ty = subst(
                            &self.rt.registration.ty(md.return_type),
                            &spec.class_args,
                            &spec.method_args,
                        );
                        (
                            spec.method,
                            spec.class_args,
                            spec.method_args,
                            ret_ty,
                            None,
                            true,
                        )
                    }
                    _ => fail!("an indirect call not through a vtable"),
                }
            },
        )
    }

    /// Whether reading `part` can raise: it is in an object that is not
    /// `this`.
    fn part_may_raise(&mut self, part: &Part) -> R<bool> {
        let mut place = match part {
            Part::Place(place) | Part::Wide { place, .. } => place,
            Part::Masked { inner, .. } => return self.part_may_raise(inner),
            _ => return Ok(false),
        };
        while let Place::Inner { outer, .. } = place {
            place = outer;
        }
        Ok(match place {
            Place::Field { object, .. } => !self.is_this(*object)?,
            Place::Element { .. } | Place::Length(_) => true,
            _ => false,
        })
    }

    /// The local given the result of the call `v` comes from, made here, if
    /// that was left to where `v` is read and `v` is a reference.
    fn called_first(&mut self, v: VarnodeId) -> R<Option<u16>> {
        let v = self.resolve_alias(v);
        let Some(&def) = self.deferred_vn.get(&v) else {
            return Ok(None);
        };
        if !matches!(self.op(def).code(), OpCode::Call | OpCode::Callind) {
            return Ok(None);
        }
        let Some(ty) = self.ty(v)?.filter(is_ref) else {
            return Ok(None);
        };
        self.load(v, Some(&ty))?;
        let local = self.temp(&ty);
        self.asm.stloc(local);
        Ok(Some(local))
    }

    /// Whether `v` is, or is only cast into, a float register.
    fn in_float_register(&self, v: VarnodeId) -> bool {
        let float = |v: VarnodeId| {
            self.register(v)
                .is_some_and(|name| self.rt.arch.is_float_register(&name))
        };
        float(v)
            || self.f.vn(v).descend().iter().any(|&o| {
                let user = self.op(o);
                matches!(user.code(), OpCode::Cast | OpCode::Copy)
                    && user.get_out().is_some_and(float)
            })
    }

    /// Whether the call `op` of a method with these parameters and result has
    /// to be analysed with the method's prototype: structs pass in ways only
    /// that tells, and Ghidra may have dropped arguments of a call through
    /// the RGCTX.
    fn needs_exact_proto(
        &self,
        op: &PcodeOp,
        declared: &[Ty],
        ret_ty: &Ty,
        is_static: bool,
        is_rgctx_fn: bool,
    ) -> bool {
        // Ghidra took the result for an integer: the float register the code
        // reads it from is then nothing the call wrote.
        let float_result = matches!(ret_ty, Ty::Primitive(kind::R4 | kind::R8))
            && !op.get_out().is_some_and(|v| self.in_float_register(v));
        // It took a `float` for the whole `d` register.
        let wide_float = declared.contains(&Ty::Primitive(kind::R4))
            && (1..op.num_input()).any(|i| {
                let v = op.get_in(i);
                self.f.vn(v).get_size() == 8 && self.in_float_register(v)
            })
            && !declared.contains(&Ty::Primitive(kind::R8));
        let arm32 = self.rt.arch.pointer_size() == 4
            && (declared.len() > 3
                || declared.iter().chain([ret_ty]).any(|t| {
                    matches!(t, Ty::Primitive(kind::I8 | kind::U8 | kind::R4 | kind::R8))
                }));
        (is_rgctx_fn && op.num_input() < declared.len() as i32 + 2)
            || float_result
            || wide_float
            || arm32
            || declared
                .iter()
                .skip(usize::from(!is_static))
                .chain([ret_ty])
                .any(|t| self.is_struct(t))
    }

    /// After a call asked for its prototype: also asks for those of the other
    /// calls that will, so that the method is analysed again once and not
    /// once for each.
    pub(super) fn ask_for_other_call_protos(&mut self) {
        let mut all = std::mem::take(self.call_proto_req);
        let mut id = self.f.begin_op_alive();
        while let Some(o) = id {
            id = self.f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
            let op = self.op(o);
            let callpoint = op.get_addr().get_offset();
            if op.code() != OpCode::Callind
                || self.fixed_calls.contains(&callpoint)
                || all.iter().any(|r| r.callpoint == callpoint)
            {
                continue;
            }
            let saved = self.current.replace(o);
            match self.delegate_invoke(o) {
                Err(_) => all.append(self.call_proto_req),
                Ok(Some(_)) => {}
                Ok(None) => all.extend(self.missing_call_proto(op)),
            }
            self.current = saved;
        }
        *self.call_proto_req = all;
    }

    /// The prototype the virtual call `op` will ask for.
    fn missing_call_proto(&mut self, op: &PcodeOp) -> Option<CallProtoRequest> {
        let (method, class_args, method_args, ret_ty, spec, is_rgctx_fn) =
            self.indirect_target(op).ok()?;
        let m = self.rt.metadata.method(method)?;
        let is_static = m.flags & 0x10 != 0;
        let declared = self.call_params(op).ok()?.map(|(_, t)| t)?;
        (declared.len() == usize::from(m.parameter_count) + usize::from(!is_static)
            && self.needs_exact_proto(op, &declared, &ret_ty, is_static, is_rgctx_fn))
        .then(|| CallProtoRequest {
            callpoint: op.get_addr().get_offset(),
            method,
            class_args,
            method_args,
            spec,
        })
    }

    /// Asks for the prototype of the first indirect call whose prototype is
    /// not fixed yet: until then Ghidra guesses its registers, so a struct
    /// it returns in `s0`-`s3`, or float registers it guesses it takes,
    /// read as coming from the method's entry.
    pub(super) fn request_unfixed_call_proto(&mut self) -> R<()> {
        let mut callinds: Vec<OpId> = Vec::new();
        let mut id = self.f.begin_op_alive();
        while let Some(o) = id {
            if self.op(o).code() == OpCode::Callind {
                callinds.push(o);
            }
            id = self.f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
        }
        callinds.sort_by_key(|&o| self.op(o).get_addr().get_offset());
        for o in callinds {
            let op = self.op(o);
            let callpoint = op.get_addr().get_offset();
            if self.fixed_calls.contains(&callpoint)
                || self.delegate_invoke(o).ok().flatten().is_some()
            {
                continue;
            }
            let saved = self.current.replace(o);
            let target = self.indirect_target(op);
            self.current = saved;
            let Ok((m, class_args, method_args, _, spec_id, _)) = target else {
                continue;
            };
            if let Some(spec) = spec_id {
                fail!("NEEDCALLSPEC:{callpoint}:{spec}");
            }
            *self.call_proto_req = vec![CallProtoRequest {
                callpoint,
                method: m,
                class_args,
                method_args,
                spec: None,
            }];
            fail!("NEEDCALLPROTO:{callpoint}:{m}");
        }
        Ok(())
    }

    pub(super) fn call_indirect(&mut self, op: &PcodeOp) -> R<()> {
        let current = self.current.ok_or("no current op")?;
        if let Some((d, invoke, dty, args, result)) = self.delegate_invoke(current)? {
            let m = self.rt.metadata.method(invoke).ok_or("method")?;
            let class = match &dty {
                Ty::GenericInst { args, .. } => args.clone(),
                _ => Vec::new(),
            };
            let ret = subst(&self.rt.registration.ty(m.return_type), &class, &[]);
            if self.is_struct(&ret) && self.passes_ret(&ret) == abi::Pass::None {
                fail!("a delegate that returns a struct of unknown layout");
            }
            let callpoint = op.get_addr().get_offset();
            let fixed = self.fixed_calls.contains(&callpoint);
            let hidden = fixed && self.passes_ret(&ret) == abi::Pass::Indirect;
            self.load(d, Some(&dty))?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let raw_ty = self.rt.registration.ty(param.type_index);
                let ty = subst(&raw_ty, &class, &[]);
                let by_ref = self.rt.registration.type_use(param.type_index).by_ref;
                if by_ref {
                    self.load(arg, Some(&Ty::Ptr(Box::new(ty.clone()))))?;
                    continue;
                }
                // Under full generic sharing, generic delegate `Invoke` passes
                // value-type `Var`/`MVar` arguments by address (`&slot`); when
                // Ghidra fixed the call prototype to a 32-bit scalar, it wraps
                // the 8-byte stack pointer in `Subpiece(ptr, 0)`.
                let addr_arg = match self.def(arg) {
                    Some(d)
                        if d.code() == OpCode::Subpiece
                            && self.constant(d.get_in(1)) == Some(0) =>
                    {
                        d.get_in(0)
                    }
                    _ => arg,
                };
                if matches!(raw_ty, Ty::Var(_) | Ty::MVar(_))
                    && !is_ref(&ty)
                    && matches!(self.sem(addr_arg)?, Sem::Addr(_))
                {
                    if self.is_struct(&ty) {
                        self.struct_at(addr_arg, &ty)?;
                    } else {
                        let place = self
                            .place_of(addr_arg)?
                            .ok_or("a fully shared delegate argument's value")?;
                        match place {
                            Place::Stack(slot) => {
                                let local = self.stack_local(slot, Some(&ty))?;
                                self.asm.ldloc(local);
                            }
                            other => self.load_place(&other)?,
                        }
                    }
                    continue;
                }
                if self.is_struct(&ty) {
                    if self.passes(&ty) == abi::Pass::Indirect {
                        self.struct_at(arg, &ty)?;
                    } else if self.passes(&ty) == abi::Pass::None {
                        fail!("a delegate invoked with a struct of unknown layout");
                    } else {
                        self.build_struct(arg, &ty)?;
                    }
                    continue;
                }
                self.load(arg, Some(&ty))?;
            }
            let parent = match &dty {
                Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(&dty)),
                _ => None,
            };
            let token = self.e.method_ref(invoke, parent);
            let returns = ret != Ty::Primitive(kind::VOID);
            self.asm.call(token, true, args.len() as i32 + 1, returns);
            if let Some(buffer) = result {
                return self.store_shared_result(buffer, &ret);
            }
            if hidden {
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
                    Some(v) if self.is_needed(v) => self.store_call_result(v, &ret)?,
                    _ => self.asm.pop(),
                }
            }
            return Ok(());
        }
        let (m, class_args, method_args, ret_ty, spec_id, is_rgctx_fn) =
            self.indirect_target(op)?;
        let method = self.rt.metadata.method(m).ok_or("method")?;
        let is_static = method.flags & 0x10 != 0;
        let declared = self.call_params(op)?.map(|(_, t)| t).unwrap_or_default();
        if declared.len() != usize::from(method.parameter_count) + usize::from(!is_static) {
            fail!(
                "virtual call of {} with an unexpected signature",
                method.name
            );
        }
        let callpoint = op.get_addr().get_offset();
        let fixed = self.fixed_calls.contains(&callpoint);
        if !fixed && self.needs_exact_proto(op, &declared, &ret_ty, is_static, is_rgctx_fn) {
            if let Some(spec) = spec_id {
                fail!("NEEDCALLSPEC:{callpoint}:{spec}");
            }
            *self.call_proto_req = vec![CallProtoRequest {
                callpoint,
                method: m,
                class_args,
                method_args,
                spec: None,
            }];
            fail!("NEEDCALLPROTO:{callpoint}:{m}");
        }
        let hidden = fixed && self.passes_ret(&ret_ty) == abi::Pass::Indirect;
        let slots = self.arg_slots(self.current.ok_or("no current op")?, &declared)?;
        if slots.iter().any(|&s| s >= op.num_input()) {
            fail!("a virtual call with fewer inputs than parameters");
        }
        let args: Vec<VarnodeId> = slots.iter().map(|&s| op.get_in(s)).collect();
        if !is_static {
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, slots[0])))
            {
                self.unset_receiver(declared.first().ok_or("receiver")?)?;
            } else {
                if self.f.vn(args[0]).is_constant() {
                    fail!("a call whose receiver is null");
                }
                if declared.first().is_some_and(is_ref)
                    && matches!(self.sem(args[0])?, Sem::Addr(_) | Sem::Statics(_))
                {
                    fail!("a managed address used as an object reference");
                }
                let owner = self.owner_ty(method.declaring_type, &class_args);
                self.load_receiver(args[0], owner.as_ref())?;
            }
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
            let arg_idx = p as usize + usize::from(!is_static);
            if self
                .current
                .is_some_and(|c| self.dead_args.contains(&(c, slots[arg_idx])))
            {
                self.unset_arg(&ty, false)?;
                continue;
            }
            let arg = args[arg_idx];
            if by_ref {
                self.load(arg, Some(&Ty::Ptr(Box::new(ty.clone()))))?;
                continue;
            }
            if self.is_struct(&ty) {
                if self.passes(&ty) == abi::Pass::Indirect {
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
        if self.is_struct(&ret_ty) && self.passes_ret(&ret_ty) == abi::Pass::None {
            fail!("a virtual call that returns a struct of unknown layout");
        }
        let returns = ret_ty != Ty::Primitive(kind::VOID);
        let call_virtual = if is_rgctx_fn {
            !is_static && method.flags & 0x40 != 0
        } else {
            true
        };
        self.asm
            .call(token, call_virtual, args.len() as i32, returns);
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
                Some(v) if self.is_needed(v) => self.store_call_result(v, &ret_ty)?,
                _ => self.asm.pop(),
            }
        }
        Ok(())
    }
}
