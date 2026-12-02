//! Method bodies from ARM64 code: Ghidra analyses each method's code with
//! the prototypes the metadata gives it and its callees, and
//! [`translate`] reads the result back as IL.

pub mod abi;
pub mod arch;
pub mod ctors;
pub mod dump;
pub mod ghidra;
pub mod il;
pub mod inline_copies;
pub mod layout;
pub mod runtime;
pub mod translate;

use crate::assemblies::Emitter;
use crate::image::Image;
use crate::metadata::Metadata;
use crate::registration::{Registration, Ty, TypeUse, kind};
use fathom_cil::write::Body;
use ghidra::{Proto, Session, Slot};
use layout::Layouts;
use runtime::{Helper, MathFn, Runtime};
use std::collections::{BTreeMap, HashMap, HashSet};
use translate::{ClassLayout, Param, Signature, Translator};

/// The longest code (in bytes) whose body is lifted, unless
/// `FATHOM_LIFT_MAX_CODE` says otherwise.
pub const MAX_CODE: u64 = 24 * 1024;

#[derive(Debug, Default)]
pub struct Stats {
    pub lifted: usize,
    pub failed: usize,
    /// Why methods failed, with how many failed so.
    pub reasons: BTreeMap<String, usize>,
    /// Ghidra analyses run, by why: a method's body, an analysis again
    /// with a prototype it asked for, a constructor read as a template.
    pub analyses: BTreeMap<&'static str, (usize, std::time::Duration)>,
}

pub struct Lifter<'a> {
    session: Session,
    pub runtime: Runtime<'a>,
    defined: HashSet<u64>,
    layout: ClassLayout,
    pub stats: Stats,
    /// Constructor templates for inlined constructors, by method.
    templates: HashMap<u32, Option<ctors::Template>>,
    /// Shared generic code given the prototype of a method it is.
    shared: HashSet<u64>,
    /// Methods already known not to lift, with why.
    known_failures: HashMap<u32, String>,
}

/// The number a retry request's field starts with (debugging appends
/// where the request came from).
fn leading_number<T: std::str::FromStr>(text: &str) -> Option<T> {
    let digits: String = text.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

/// How a value of `t` travels in a call.
pub fn slot(layouts: &Layouts, t: &TypeUse) -> Slot {
    if t.by_ref {
        return Slot::Pointer;
    }
    match &t.ty {
        Ty::Primitive(kind::VOID) => Slot::Void,
        Ty::Primitive(kind::BOOLEAN | kind::I1 | kind::U1) => Slot::Int(1),
        Ty::Primitive(kind::CHAR | kind::I2 | kind::U2) => Slot::Int(2),
        Ty::Primitive(kind::I4 | kind::U4) => Slot::Int(4),
        Ty::Primitive(kind::I8 | kind::U8) => Slot::Int(8),
        Ty::Primitive(kind::R4) => Slot::Float(4),
        Ty::Primitive(kind::R8) => Slot::Float(8),
        Ty::Def {
            def,
            value_type: true,
        } => match layouts.metadata.type_def(*def) {
            Some(d) if d.is_enum() => {
                let underlying = TypeUse {
                    ty: layouts.registration.ty(d.element_type),
                    by_ref: false,
                    attrs: 0,
                };
                slot(layouts, &underlying)
            }
            _ => struct_slot(layouts, &t.ty, format!("t{def}")).unwrap_or(Slot::Struct(
                format!("t{def}"),
                Vec::new(),
                0,
            )),
        },
        Ty::GenericInst {
            value_type: true,
            def,
            ..
        } => {
            // Instances of one definition differ by their arguments.
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            t.ty.hash(&mut h);
            let name = format!("g{def}_{:x}", h.finish());
            struct_slot(layouts, &t.ty, name.clone()).unwrap_or(Slot::Struct(name, Vec::new(), 0))
        }
        _ => Slot::Pointer,
    }
}

/// A struct with its instance fields where the runtime puts them, or None
/// when they overlap or its layout is unknown.
fn struct_slot(layouts: &Layouts, ty: &Ty, name: String) -> Option<Slot> {
    let l = layouts.of(ty)?;
    let mut fields = Vec::new();
    for (_, offset, fty) in &l.fields {
        // Offsets of value types' fields count the boxed object's header.
        let offset = offset.checked_sub(0x10)?;
        let s = slot(
            layouts,
            &TypeUse {
                ty: fty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        let width = slot_size(&s)?;
        if offset + width > l.size {
            return None;
        }
        fields.push((offset, s));
    }
    fields.sort_by_key(|f| f.0);
    let mut end = 0;
    for (offset, s) in &fields {
        if *offset < end {
            return None;
        }
        end = offset + slot_size(s)?;
    }
    if fields.is_empty() {
        // C++ / IL2CPP gives an empty value type (such as `UniTaskVoid`,
        // `ValueTuple`, or an empty event struct) a 1-byte dummy member so it
        // passes and returns in a single 1-byte integer register under AAPCS64.
        return (l.size == 1).then(|| Slot::Struct(name, vec![(0, Slot::Int(1))], 1));
    }
    Some(Slot::Struct(name, fields, l.size))
}

/// The bytes a value of slot `s` takes.
pub fn slot_size(s: &Slot) -> Option<u32> {
    match s {
        Slot::Int(n) | Slot::Float(n) => Some(u32::from(*n)),
        Slot::Pointer => Some(8),
        Slot::Struct(_, fields, size) if !fields.is_empty() => Some(*size),
        _ => None,
    }
}

impl<'a> Lifter<'a> {
    pub fn new(
        library: &[u8],
        image: &'a Image<'a>,
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
    ) -> crate::Result<Self> {
        let runtime = Runtime::new(image, metadata, registration);
        // `il2cpp_class_get_static_field_data` reads the static fields.
        let static_fields = image
            .dynamic_symbols()
            .into_iter()
            .find(|(n, _)| *n == "il2cpp_class_get_static_field_data")
            .and_then(|(_, a)| runtime.arch.static_fields_offset(image, a))
            .unwrap_or(0xb8);
        let vtable = runtime.vtable_offset().unwrap_or(0x138);
        let mut patched = library.to_vec();
        runtime.arch.unpatch_veneers(image, &mut patched);
        Ok(Self {
            session: Session::new(patched)?,
            runtime,
            defined: HashSet::new(),
            layout: ClassLayout {
                static_fields,
                vtable,
            },
            stats: Stats::default(),
            templates: HashMap::new(),
            shared: HashSet::new(),
            known_failures: HashMap::new(),
        })
    }

    fn signature(&self, method: u32) -> Option<Signature> {
        let metadata = self.runtime.metadata;
        let registration = self.runtime.registration;
        let m = metadata.method(method)?;
        let mut params = Vec::new();
        let is_static = m.flags & 0x10 != 0;
        if !is_static {
            let owner = self.owner(method)?;
            let d = metadata.type_def(owner)?;
            // A generic class's own code sees `this` as the class over its
            // own type parameters.
            let ty = if d.generic_container == crate::metadata::NONE {
                registration.ty(d.byval_type)
            } else {
                let count = metadata
                    .generic_container(d.generic_container)
                    .map_or(0, |c| c.count);
                Ty::GenericInst {
                    def: owner,
                    value_type: d.is_value_type(),
                    args: (0..count).map(|n| Ty::Var(n as u16)).collect(),
                }
            };
            params.push(Param {
                ty: TypeUse {
                    ty,
                    by_ref: d.is_value_type(),
                    attrs: 0,
                },
                slot: Slot::Pointer,
            });
        }
        for p in 0..u32::from(m.parameter_count) {
            let param = metadata.parameter(m.parameter_start + p)?;
            let ty = registration.type_use(param.type_index);
            let s = slot(&self.runtime.layouts, &ty);
            params.push(Param { ty, slot: s });
        }
        Some(Signature {
            params,
            ret: registration.type_use(m.return_type),
            is_static,
            constructor: m.name == ".ctor" && !is_static,
            class_constructor: m.name == ".cctor",
        })
    }

    fn owner(&self, method: u32) -> Option<u32> {
        let metadata = self.runtime.metadata;
        (0..metadata.type_count()).find(|&t| {
            metadata.type_def(t).is_some_and(|d| {
                (d.method_start..d.method_start + u32::from(d.method_count)).contains(&method)
            })
        })
    }

    fn proto(&self, method: u32) -> Option<Proto> {
        let sig = self.signature(method)?;
        let mut params: Vec<Slot> = sig.params.iter().map(|p| p.slot.clone()).collect();
        params.push(Slot::Pointer);
        let ret = slot(&self.runtime.layouts, &sig.ret);
        Some(Proto { ret, params })
    }

    /// The prototype of `method` with `class_args` and `method_args`
    /// substituted into its parameter and return types.
    fn proto_with_args(&self, method: u32, class_args: &[Ty], method_args: &[Ty]) -> Option<Proto> {
        let sig = self.signature(method)?;
        let layouts = &self.runtime.layouts;
        let at = |t: &TypeUse| TypeUse {
            ty: layout::subst(&t.ty, class_args, method_args),
            by_ref: t.by_ref,
            attrs: t.attrs,
        };
        let mut params: Vec<Slot> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if i == 0 && !sig.is_static {
                    p.slot.clone()
                } else {
                    slot(layouts, &at(&p.ty))
                }
            })
            .collect();
        params.push(Slot::Pointer);
        Some(Proto {
            ret: slot(layouts, &at(&sig.ret)),
            params,
        })
    }

    /// The prototype of the code of generic method instance `spec`.
    fn spec_proto(&self, spec: u32) -> Option<Proto> {
        let s = self.runtime.registration.method_spec(spec)?;
        self.proto_with_args(s.method, &s.class_args, &s.method_args)
    }

    /// The prototype of a fully shared generic body at `target` for `method`.
    fn fully_shared_proto(&self, target: u64, method: u32) -> Option<Proto> {
        let bs = self.runtime.fully_shared_specs.get(&(target, method))?;
        let sig = self.signature(method)?;
        let layouts = &self.runtime.layouts;
        let at = |t: &TypeUse| TypeUse {
            ty: layout::subst(&t.ty, &bs.class_args, &bs.method_args),
            by_ref: t.by_ref,
            attrs: t.attrs,
        };
        let offset = usize::from(!sig.is_static);
        let mut params: Vec<Slot> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if i == 0 && !sig.is_static {
                    p.slot.clone()
                } else if self
                    .runtime
                    .fully_shared_param(target, method, (i - offset) as u32)
                {
                    Slot::Pointer
                } else {
                    slot(layouts, &at(&p.ty))
                }
            })
            .collect();
        let ret = if self.runtime.fully_shared_ret(target, method) {
            params.push(Slot::Pointer);
            Slot::Void
        } else {
            slot(layouts, &at(&sig.ret))
        };
        params.push(Slot::Pointer);
        Some(Proto { ret, params })
    }

    fn define_callees(&mut self, targets: Vec<u64>) -> crate::Result<()> {
        for target in targets {
            if !self.defined.insert(target) {
                continue;
            }
            let inline_match = if !self.runtime.methods.contains_key(&target)
                && !self.runtime.specs.contains_key(&target)
                && self.runtime.helper(target).is_none()
            {
                self.runtime.inline_copy(target)
            } else {
                None
            };
            let first = self
                .runtime
                .methods
                .get(&target)
                .and_then(|m| m.first().copied())
                .or_else(|| {
                    inline_match
                        .as_ref()
                        .and_then(|m| m.methods.first().copied())
                });
            let effective_addr = inline_match.as_ref().map_or(target, |m| m.canon);
            // Generic instances compiled there: the prototype with their
            // type arguments, when they agree (code of value-type
            // instances passes them as their types say). Fully shared code
            // takes every value of a type parameter by address, as the
            // definition's prototype has it.
            let shared = self.runtime.fully_shared.contains(&effective_addr);
            let spec_list = self
                .runtime
                .specs
                .get(&target)
                .map(Vec::as_slice)
                .or_else(|| {
                    inline_match
                        .as_ref()
                        .filter(|m| !m.specs.is_empty())
                        .map(|m| m.specs.as_slice())
                });
            let instances = first.is_none().then_some(spec_list).flatten().map(|specs| {
                let protos: HashSet<Option<Proto>> = specs
                    .iter()
                    .map(|&s| {
                        if shared {
                            let m = self.runtime.registration.method_spec(s)?.method;
                            self.fully_shared_proto(effective_addr, m)
                                .or_else(|| self.proto(m))
                        } else {
                            self.spec_proto(s)
                        }
                    })
                    .collect();
                if protos.len() == 1 {
                    protos.into_iter().next().flatten()
                } else {
                    None
                }
            });
            let proto = match (first, instances) {
                (Some(m), _) => self.proto(m),
                (None, Some(instance)) => instance,
                (None, None) => match self.runtime.helper(target) {
                    Some(
                        Helper::ObjectNew
                        | Helper::Unbox
                        | Helper::MetadataInitInline
                        | Helper::MethodRgctxInit
                        | Helper::ClassInitReturn,
                    ) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer],
                    }),
                    Some(Helper::Box | Helper::IsInst | Helper::GetGenericVirtualMethod) => {
                        Some(Proto {
                            ret: Slot::Pointer,
                            params: vec![Slot::Pointer, Slot::Pointer],
                        })
                    }
                    Some(Helper::InterfaceInvokeSlowPath) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Int(4)],
                    }),
                    Some(Helper::NewArray) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Int(8)],
                    }),
                    Some(Helper::ClassInit | Helper::MetadataInit | Helper::NullCheck) => {
                        Some(Proto {
                            ret: Slot::Void,
                            params: vec![Slot::Pointer],
                        })
                    }
                    Some(Helper::WriteBarrier) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::Raise) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::RaiseNamed(_)) => Some(Proto {
                        ret: Slot::Void,
                        params: Vec::new(),
                    }),
                    Some(Helper::CompareExchange64) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::IsAssignableFrom) => Some(Proto {
                        ret: Slot::Int(1),
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::CxaBeginCatch) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer],
                    }),
                    Some(
                        Helper::CxaEndCatch
                        | Helper::CxaRethrow
                        | Helper::Terminate
                        | Helper::Abort,
                    ) => Some(Proto {
                        ret: Slot::Void,
                        params: Vec::new(),
                    }),
                    Some(Helper::CxaAllocateException) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Int(8)],
                    }),
                    Some(Helper::CxaThrow) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::UnwindResume) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer],
                    }),
                    Some(Helper::Libm(m)) => Some(match m {
                        MathFn::Unary { single, .. } | MathFn::Abs { single } => {
                            let f = Slot::Float(if single { 4 } else { 8 });
                            Proto {
                                ret: f.clone(),
                                params: vec![f],
                            }
                        }
                        MathFn::Rem { single } | MathFn::Binary { single, .. } => {
                            let f = Slot::Float(if single { 4 } else { 8 });
                            Proto {
                                ret: f.clone(),
                                params: vec![f.clone(), f],
                            }
                        }
                        MathFn::Modf { single } => {
                            let f = Slot::Float(if single { 4 } else { 8 });
                            Proto {
                                ret: f.clone(),
                                params: vec![f, Slot::Pointer],
                            }
                        }
                        MathFn::Sincos { single } => {
                            let f = Slot::Float(if single { 4 } else { 8 });
                            Proto {
                                ret: Slot::Void,
                                params: vec![f, Slot::Pointer, Slot::Pointer],
                            }
                        }
                    }),
                    None => None,
                },
            };
            // A struct whose layout is unknown leaves the callee's
            // prototype to Ghidra.
            let known = |p: &Proto| {
                p.params
                    .iter()
                    .chain([&p.ret])
                    .all(|s| !matches!(s, Slot::Struct(..)) || slot_size(s).is_some())
            };
            let proto = proto.filter(known);
            self.session
                .define(target, &format!("f_{target:x}"), proto.as_ref())?;
            if self.runtime.is_noreturn(target) {
                self.session.set_no_return(target)?;
            }
        }
        Ok(())
    }

    fn try_body(&mut self, e: &mut Emitter, method: u32) -> Result<Body, String> {
        let metadata = self.runtime.metadata;
        let m = metadata.method(method).ok_or("method")?;
        let image = metadata.image(e.image).ok_or("image")?;
        // A generic method, or a method of a generic class, has code only
        // per instance; the code its reference-type instances share stands
        // for the definition, with its type arguments read from the runtime
        // generic context.
        let address = match self
            .runtime
            .registration
            .method_pointer(image.name, m.token)
        {
            Some(a) => a,
            None => *self
                .runtime
                .shared_bodies
                .get(&method)
                .or_else(|| self.runtime.class_method_code.get(&method))
                .ok_or("no code")?,
        };
        let eh_sites = self
            .runtime
            .image
            .eh_info(address)
            .map(|e| e.sites)
            .unwrap_or_default();
        // The decompiler's time grows faster than the code: past this, one
        // body can take minutes.
        let max = std::env::var("FATHOM_LIFT_MAX_CODE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(MAX_CODE);
        if self.runtime.extent(address) > max {
            return Err("code too long to analyse".into());
        }
        let rgctx = self.runtime.registration.rgctx(image.name, m.token);
        let owner = e.layout.method_owner[method as usize];
        let class_rgctx = metadata
            .type_def(owner)
            .map(|d| self.runtime.registration.rgctx(image.name, d.token))
            .unwrap_or_default();
        let sig = self.signature(method).ok_or("signature")?;
        if sig
            .params
            .iter()
            .any(|p| matches!(p.slot, Slot::Struct(..)) && slot_size(&p.slot).is_none())
        {
            return Err("a struct parameter of unknown layout".into());
        }
        let ret = slot(&self.runtime.layouts, &sig.ret);
        if matches!(ret, Slot::Struct(..)) && slot_size(&ret).is_none() {
            return Err("a struct return of unknown layout".into());
        }
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets)?;
        let proto = self.proto(method).ok_or("prototype")?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))?;
        self.defined.insert(address);
        let length = self.runtime.extent(address);
        for _ in 0..16 {
            let fixed = self.session.fixed_calls(address);
            let runtime = &self.runtime;
            let layout = self.layout;
            let templates = &self.templates;
            let shared = &self.shared;
            // FATHOM_LIFT_DUMP=Method, Type.Method or the method's number
            // prints the p-code.
            let dump = std::env::var("FATHOM_LIFT_DUMP").is_ok_and(|n| {
                n == m.name
                    || n == method.to_string()
                    || metadata
                        .type_def(owner)
                        .is_some_and(|d| n == format!("{}.{}", d.name, m.name))
            });
            let started = std::time::Instant::now();
            let mut call_proto_req: Option<translate::CallProtoRequest> = None;
            let result =
                self.session
                    .analyze(address, length, &tails, &eh_sites, |f, arch, calls| {
                        if dump {
                            eprintln!("== {} at {address:#x}\n{}", m.name, dump::function(f, arch));
                        }
                        Translator::new(
                            f,
                            arch,
                            e,
                            runtime,
                            &sig,
                            layout,
                            templates,
                            owner,
                            method,
                            calls,
                            shared,
                            &rgctx,
                            &class_rgctx,
                            &fixed,
                            &eh_sites,
                            &mut call_proto_req,
                        )
                        .run()
                    })?;
            let kind = match &result {
                Err(r) if r.starts_with("NEEDCTOR:") => "asked for constructor templates",
                Err(r) if r.starts_with("NEEDCALLPROTO:") || r.starts_with("NEEDCALLSPEC:") => {
                    "asked for a virtual call's prototype"
                }
                Err(r) if r.starts_with("NEEDPROTO:") => "asked for shared code's prototype",
                Ok(_) => "lifted",
                Err(_) => "failed",
            };
            let entry = self.stats.analyses.entry(kind).or_default();
            entry.0 += 1;
            entry.1 += started.elapsed();
            if std::env::var_os("FATHOM_LIFT_TIMES").is_some() {
                eprintln!(
                    "time {:.3} {method} {} {kind} {}",
                    started.elapsed().as_secs_f64(),
                    m.name,
                    self.runtime.extent(address)
                );
            }
            match result {
                Err(reason) if reason.starts_with("NEEDCTOR:") => {
                    let class: u32 = reason["NEEDCTOR:".len()..]
                        .parse()
                        .map_err(|_| "class index")?;
                    self.constructor_templates(class)?;
                }
                Err(reason) if reason.starts_with("NEEDCALLPROTO:") => {
                    let mut parts = reason["NEEDCALLPROTO:".len()..].split(':');
                    let callpoint: u64 = parts
                        .next()
                        .and_then(leading_number)
                        .ok_or("call address")?;
                    let callee: u32 = parts
                        .next()
                        .and_then(leading_number)
                        .ok_or("virtual method")?;
                    if fixed.contains(&callpoint) {
                        return Err("a virtual call's prototype did not settle".into());
                    }
                    let proto = match call_proto_req.take() {
                        Some((cp, m_id, ref class_args, ref method_args))
                            if cp == callpoint && m_id == callee =>
                        {
                            self.proto_with_args(callee, class_args, method_args)
                        }
                        _ => self.proto(callee),
                    }
                    .ok_or("prototype")?;
                    if proto
                        .params
                        .iter()
                        .chain([&proto.ret])
                        .any(|s| matches!(s, Slot::Struct(..)) && slot_size(s).is_none())
                    {
                        return Err("a virtual call that passes a struct of unknown layout".into());
                    }
                    if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                        eprintln!(
                            "  call {callpoint:#x} given the prototype of {callee}: {proto:?}"
                        );
                    }
                    self.session.call_proto(address, callpoint, &proto);
                }
                Err(reason) if reason.starts_with("NEEDCALLSPEC:") => {
                    let mut parts = reason["NEEDCALLSPEC:".len()..].split(':');
                    let callpoint: u64 = parts
                        .next()
                        .and_then(leading_number)
                        .ok_or("call address")?;
                    let spec: u32 = parts.next().and_then(leading_number).ok_or("method spec")?;
                    if fixed.contains(&callpoint) {
                        return Err("a virtual call's prototype did not settle".into());
                    }
                    let proto = self.spec_proto(spec).ok_or("prototype")?;
                    if proto
                        .params
                        .iter()
                        .chain([&proto.ret])
                        .any(|s| matches!(s, Slot::Struct(..)) && slot_size(s).is_none())
                    {
                        return Err("a virtual call that passes a struct of unknown layout".into());
                    }
                    self.session.call_proto(address, callpoint, &proto);
                }
                Err(reason) if reason.starts_with("NEEDPROTO:") => {
                    let mut parts = reason["NEEDPROTO:".len()..].split(':');
                    let target: u64 = parts
                        .next()
                        .and_then(leading_number)
                        .ok_or("shared code address")?;
                    let callee: u32 = parts
                        .next()
                        .and_then(leading_number)
                        .ok_or("shared code method")?;
                    let proto = self.proto(callee).ok_or("prototype")?;
                    self.session
                        .define(target, &format!("shared{target:x}"), Some(&proto))?;
                    self.shared.insert(target);
                }
                other => return other,
            }
        }
        Err("constructor templates did not settle".into())
    }

    /// Reads the constructors of type definition `class` into templates.
    fn constructor_templates(&mut self, class: u32) -> Result<(), String> {
        let metadata = self.runtime.metadata;
        let def = metadata.type_def(class).ok_or("type")?;
        for m in def.method_start..def.method_start + u32::from(def.method_count) {
            if self.templates.contains_key(&m) {
                continue;
            }
            let template = self.constructor_template(m).ok().flatten();
            self.templates.insert(m, template);
        }
        Ok(())
    }

    fn constructor_template(&mut self, method: u32) -> Result<Option<ctors::Template>, String> {
        let metadata = self.runtime.metadata;
        let m = metadata.method(method).ok_or("method")?;
        if m.name != ".ctor" || m.flags & 0x10 != 0 {
            return Ok(None);
        }
        let Some(&address) = self.runtime.method_addresses.get(&method) else {
            return Ok(None);
        };
        let sig = self.signature(method).ok_or("signature")?;
        if sig
            .params
            .iter()
            .any(|p| matches!(p.slot, Slot::Struct(..)))
            || sig.params.first().is_some_and(|p| p.ty.by_ref)
        {
            return Ok(None);
        }
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets)?;
        let proto = self.proto(method).ok_or("prototype")?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))?;
        self.defined.insert(address);
        let length = self.runtime.extent(address);
        let runtime = &self.runtime;
        let started = std::time::Instant::now();
        let template = self
            .session
            .analyze(address, length, &tails, &[], |f, arch, _| {
                ctors::extract(f, arch, &sig, runtime)
            });
        let entry = self
            .stats
            .analyses
            .entry("constructor templates")
            .or_default();
        entry.0 += 1;
        entry.1 += started.elapsed();
        template
    }

    /// The size of `method`'s code in bytes (0 when it has none): how long
    /// analysing it takes, roughly.
    pub fn code_size(&self, image: u32, method: u32) -> u64 {
        let metadata = self.runtime.metadata;
        let (Some(m), Some(info)) = (metadata.method(method), metadata.image(image)) else {
            return 0;
        };
        self.runtime
            .registration
            .method_pointer(info.name, m.token)
            .or_else(|| self.runtime.shared_bodies.get(&method).copied())
            .or_else(|| self.runtime.class_method_code.get(&method).copied())
            .map_or(0, |a| self.runtime.extent(a))
    }

    /// Whether `method`'s body lifts, or why not, without keeping it: for
    /// finding out ahead, in parallel, which bodies to lift.
    pub fn screen(&mut self, e: &mut Emitter, method: u32) -> Result<(), String> {
        self.try_body(e, method).map(|_| ())
    }

    /// Records that `method` failed to lift for `reason` (found by
    /// [`Self::screen`]), so [`Self::body`] does not analyse it again.
    pub fn known_failure(&mut self, method: u32, reason: String) {
        self.known_failures.insert(method, reason);
    }

    /// The lifted body of `method`, or None (and the reason counted).
    pub fn body(&mut self, e: &mut Emitter, method: u32) -> Option<Body> {
        let result = match self.known_failures.remove(&method) {
            Some(reason) => Err(reason),
            None => self.try_body(e, method),
        };
        match result {
            Ok(body) => {
                self.stats.lifted += 1;
                Some(body)
            }
            Err(reason) => {
                if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                    let name = self.runtime.metadata.method(method).map_or("?", |m| m.name);
                    eprintln!("lift {method} {name}: {reason}");
                }
                self.stats.failed += 1;
                let key: String = reason.chars().take(60).collect();
                *self.stats.reasons.entry(key).or_default() += 1;
                None
            }
        }
    }
}
