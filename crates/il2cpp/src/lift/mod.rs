//! Method bodies from ARM64 code: Ghidra analyses each method's code with
//! the prototypes the metadata gives it and its callees, and
//! [`translate`] reads the result back as IL.

pub mod dump;
pub mod ghidra;
pub mod il;
pub mod runtime;
pub mod translate;

use crate::assemblies::Emitter;
use crate::image::Image;
use crate::metadata::Metadata;
use crate::registration::{Registration, Ty, TypeUse, kind};
use fathom_cil::write::Body;
use ghidra::{Proto, Session, Slot};
use runtime::{Helper, Runtime};
use std::collections::{BTreeMap, HashSet};
use translate::{ClassLayout, Param, Signature, Translator};

#[derive(Debug, Default)]
pub struct Stats {
    pub lifted: usize,
    pub failed: usize,
    /// Why methods failed, with how many failed so.
    pub reasons: BTreeMap<String, usize>,
}

pub struct Lifter<'a> {
    session: Session,
    pub runtime: Runtime<'a>,
    defined: HashSet<u64>,
    layout: ClassLayout,
    pub stats: Stats,
}

/// How a value of `t` travels in a call.
pub fn slot(metadata: &Metadata, registration: &Registration, t: &TypeUse) -> Slot {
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
        } => match metadata.type_def(*def) {
            Some(d) if d.is_enum() => {
                let underlying = TypeUse {
                    ty: registration.ty(d.element_type),
                    by_ref: false,
                    attrs: 0,
                };
                slot(metadata, registration, &underlying)
            }
            _ => Slot::Struct(format!("t{def}"), Vec::new(), 0),
        },
        Ty::GenericInst {
            value_type: true,
            def,
            ..
        } => Slot::Struct(format!("g{def}"), Vec::new(), 0),
        _ => Slot::Pointer,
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
        // `il2cpp_class_get_static_field_data` is `ldr x0, [x0, #static_fields]`.
        let static_fields = image
            .dynamic_symbols()
            .into_iter()
            .find(|(n, _)| *n == "il2cpp_class_get_static_field_data")
            .and_then(|(_, a)| image.u32_at(a))
            .filter(|w| w & 0xffc0_03ff == 0xf940_0000)
            .map_or(0xb8, |w| i64::from((w >> 10) & 0xfff) * 8);
        Ok(Self {
            session: Session::new(library.to_vec())?,
            runtime,
            defined: HashSet::new(),
            layout: ClassLayout {
                static_fields,
                vtable: 0x158,
            },
            stats: Stats::default(),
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
            let ty = registration.ty(d.byval_type);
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
            let s = slot(metadata, registration, &ty);
            params.push(Param { ty, slot: s });
        }
        Some(Signature {
            params,
            ret: registration.type_use(m.return_type),
            is_static,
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
        let ret = slot(self.runtime.metadata, self.runtime.registration, &sig.ret);
        Some(Proto { ret, params })
    }

    fn define_callees(&mut self, targets: Vec<u64>) -> crate::Result<()> {
        for target in targets {
            if !self.defined.insert(target) {
                continue;
            }
            let first = self
                .runtime
                .methods
                .get(&target)
                .and_then(|m| m.first().copied())
                .or_else(|| {
                    let spec = *self.runtime.specs.get(&target)?.first()?;
                    Some(self.runtime.registration.method_spec(spec)?.method)
                });
            let proto = match first {
                Some(m) => self.proto(m),
                None => match self.runtime.helper(target) {
                    Some(Helper::ObjectNew | Helper::Unbox) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer],
                    }),
                    Some(Helper::Box) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::NewArray) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Int(8)],
                    }),
                    Some(Helper::ClassInit) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer],
                    }),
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
                    None => None,
                },
            };
            if proto.as_ref().is_some_and(|p| {
                p.params
                    .iter()
                    .chain([&p.ret])
                    .any(|s| matches!(s, Slot::Struct(..)))
            }) {
                self.session
                    .define(target, &format!("f_{target:x}"), None)?;
            } else {
                self.session
                    .define(target, &format!("f_{target:x}"), proto.as_ref())?;
            }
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
        let address = self
            .runtime
            .registration
            .method_pointer(image.name, m.token)
            .ok_or("no code")?;
        let sig = self.signature(method).ok_or("signature")?;
        if sig
            .params
            .iter()
            .any(|p| matches!(p.slot, Slot::Struct(..)))
        {
            return Err("a struct parameter".into());
        }
        if matches!(
            slot(metadata, self.runtime.registration, &sig.ret),
            Slot::Struct(..)
        ) {
            return Err("a struct return".into());
        }
        if sig.params.first().is_some_and(|p| p.ty.by_ref) && !sig.is_static {
            return Err("a struct method".into());
        }
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets)?;
        let proto = self.proto(method).ok_or("prototype")?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))?;
        self.defined.insert(address);
        let length = self.runtime.extent(address);
        let runtime = &self.runtime;
        let layout = self.layout;
        self.session.analyze(address, length, &tails, |f, arch| {
            Translator::new(f, arch, e, runtime, &sig, layout).run()
        })?
    }

    /// The lifted body of `method`, or None (and the reason counted).
    pub fn body(&mut self, e: &mut Emitter, method: u32) -> Option<Body> {
        match self.try_body(e, method) {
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
