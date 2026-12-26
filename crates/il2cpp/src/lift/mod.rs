//! Method bodies from ARM64 code: Ghidra analyses each method's code with
//! the prototypes the metadata gives it and its callees, and
//! [`translate`] reads the result back as IL.

pub mod abi;
pub mod arch;
pub mod arch_arm32;
pub mod ctors;
pub mod dead;
pub mod dump;
pub mod ext_templates;
pub mod ghidra;
pub mod il;
pub mod inline_copies;
pub mod layout;
pub mod outlined;
pub mod runtime;
pub mod splice;
pub mod translate;
mod unitask;

use crate::assemblies::Emitter;
use crate::image::Image;
use crate::metadata::Metadata;
use crate::registration::{Registration, Ty, TypeUse, kind};
use crate::replay::Recorded;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::write::Body;
use ghidra::{Proto, Session, Slot};
use layout::Layouts;
use runtime::{Helper, MathFn, Runtime};
use std::collections::BTreeMap;
use translate::{ClassLayout, Param, Signature, Translator};

/// The longest code (in bytes) whose body is lifted, unless
/// `FATHOM_LIFT_MAX_CODE` says otherwise.
pub const MAX_CODE: u64 = 24 * 1024;

/// One method whose body did not lift, with its metadata and full reason.
#[derive(Clone, Debug)]
pub struct Failure {
    pub assembly: String,
    pub type_name: String,
    pub method: String,
    pub signature: String,
    pub token: u32,
    pub address: Option<u64>,
    pub code_size: u64,
    pub reason: String,
}

/// Why a method has no body: the build compiled no code for it (a
/// generic definition never instantiated).
pub const NO_CODE: &str = "no code: the build never compiled this generic definition";

/// How the reason starts when a body calls code the lifter cannot name,
/// before the code's address.
const UNKNOWN_CODE: &str = "a call to unknown code at ";

/// The address of the code a body failed with `reason` for, when it is one
/// another body may name ([`Lifter::learn`]).
pub fn unknown_code(reason: &str) -> Option<u64> {
    let address = reason.strip_prefix(UNKNOWN_CODE)?.strip_prefix("0x")?;
    let end = address
        .find(|c: char| !c.is_ascii_hexdigit())
        .unwrap_or(address.len());
    u64::from_str_radix(&address[..end], 16).ok()
}

#[derive(Debug, Default)]
pub struct Stats {
    pub lifted: usize,
    pub failed: usize,
    /// Methods the build has no code for (see [`NO_CODE`]): not failures.
    pub uncompiled: Vec<Failure>,
    /// Why methods failed, with how many failed so.
    pub reasons: BTreeMap<String, usize>,
    /// Every method that failed to lift, with its full reason.
    pub failures: Vec<Failure>,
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
    /// External method templates for inlined external APIs, by declaring TypeDef.
    ext_templates: HashMap<u32, Vec<ext_templates::ExtTemplate>>,
    /// Shared generic code given the prototype of a method it is.
    shared: HashSet<u64>,
    /// The methods whose prototypes shared code got, by its address: what
    /// [`Self::learn`] tells another lifter.
    learned: BTreeMap<u64, u32>,
    /// Bodies lifted ahead, or why they do not lift.
    ahead: HashMap<u32, Result<Recorded, String>>,
    /// Semantic signatures of canonical code (Tier-2 outlined copies).
    outlined_sigs: HashMap<u64, Option<Vec<u64>>>,
    /// Whether a Tier-2 match is being made (no nested ones).
    outlined_busy: bool,
    /// Code a Tier-2 match was tried for.
    outlined_tried: HashSet<u64>,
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
            if let Some(d) = layouts.metadata.type_def(*def)
                && d.is_enum()
            {
                let underlying = TypeUse {
                    ty: layouts.registration.ty(d.element_type),
                    by_ref: false,
                    attrs: 0,
                };
                return slot(layouts, &underlying);
            }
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

/// Of fields given as (offset, size), some of which share bytes (`Color32`'s
/// `rgba` with its four channels), the smallest that together make up all of
/// them: their indexes, or None when none do.
pub fn separate_fields(fields: &[(u32, u32)]) -> Option<Vec<usize>> {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    order.sort_by_key(|&i| fields[i]);
    let mut kept: Vec<usize> = Vec::new();
    let mut end = 0;
    for &i in &order {
        if fields[i].0 >= end {
            kept.push(i);
            end = fields[i].0 + fields[i].1;
        }
    }
    let covered = |at: u32| {
        kept.iter()
            .any(|&k| fields[k].0 <= at && at < fields[k].0 + fields[k].1)
    };
    fields
        .iter()
        .all(|&(offset, size)| (offset..offset + size).all(covered))
        .then_some(kept)
}

/// A struct with its instance fields where the runtime puts them, or None
/// when its layout is unknown or fields overlap in a way not understood.
fn struct_slot(layouts: &Layouts, ty: &Ty, name: String) -> Option<Slot> {
    let l = layouts.of(ty)?;
    let header = layouts.header_size();
    let ptr_size = layouts.ptr_size();
    let mut fields = Vec::new();
    for (_, offset, fty) in &l.fields {
        // Offsets of value types' fields count the boxed object's header.
        let offset = offset.checked_sub(header)?;
        let s = slot(
            layouts,
            &TypeUse {
                ty: fty.clone(),
                by_ref: false,
                attrs: 0,
            },
        );
        let width = slot_size(&s, ptr_size)?;
        if offset + width > l.size {
            return None;
        }
        fields.push((offset, s));
    }
    let ranges: Vec<(u32, u32)> = fields
        .iter()
        .map(|(offset, s)| Some((*offset, slot_size(s, ptr_size)?)))
        .collect::<Option<_>>()?;
    let kept = separate_fields(&ranges)?;
    // How a union of floats travels depends on every member.
    if kept.len() < fields.len() && fields.iter().any(|(_, s)| !matches!(s, Slot::Int(_))) {
        return None;
    }
    let fields: Vec<(u32, Slot)> = kept.iter().map(|&k| fields[k].clone()).collect();
    if fields.is_empty() {
        // C++ / IL2CPP gives an empty value type (such as `UniTaskVoid`,
        // `ValueTuple`, or an empty event struct) a 1-byte dummy member so it
        // passes and returns in a single 1-byte integer register.
        return (l.size == 1).then(|| Slot::Struct(name, vec![(0, Slot::Int(1))], 1));
    }
    Some(Slot::Struct(name, fields, l.size))
}

/// The bytes a value of slot `s` takes for a target with pointer size `ptr_size`.
pub fn slot_size(s: &Slot, ptr_size: u32) -> Option<u32> {
    match s {
        Slot::Int(n) | Slot::Float(n) => Some(u32::from(*n)),
        Slot::Pointer => Some(ptr_size),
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
        let is_32bit = image.is_32bit();
        let ptr_size = image.pointer_size() as i64;
        let v29_plus = metadata.version >= 29;
        // `il2cpp_class_get_static_field_data` reads the static fields.
        let static_fields = image
            .dynamic_symbols()
            .into_iter()
            .find(|(n, _)| *n == "il2cpp_class_get_static_field_data")
            .and_then(|(_, a)| runtime.arch.static_fields_offset(image, runtime.unwrap(a)))
            .unwrap_or(if is_32bit {
                0x5c
            } else if matches!(
                metadata.layout,
                crate::metadata::Layout::V24_0 | crate::metadata::Layout::V24_1
            ) {
                0xa8
            } else {
                0xb8
            });
        let vtable = runtime.vtable_offset().unwrap_or(if is_32bit {
            if v29_plus { 0xc0 } else { 0xbc }
        } else {
            0x138
        });
        let session = Self::session(&runtime, library)?;
        Ok(Self {
            session,
            runtime,
            defined: HashSet::default(),
            layout: ClassLayout {
                ptr_size,
                object_header: 2 * ptr_size,
                array_length: 3 * ptr_size,
                array_elements: 4 * ptr_size,
                vtable_entry: 2 * ptr_size,
                static_fields,
                vtable,
                method_klass: if is_32bit {
                    if v29_plus { 0x10 } else { 0x0c }
                } else if v29_plus {
                    0x20
                } else {
                    0x18
                },
                method_rgctx: if is_32bit {
                    if v29_plus { 0x1c } else { 0x18 }
                } else if v29_plus {
                    0x38
                } else {
                    0x30
                },
                method_slot: if is_32bit {
                    if v29_plus || metadata.layout == crate::metadata::Layout::V24_0 {
                        0x2c
                    } else {
                        0x28
                    }
                } else if v29_plus {
                    0x50
                } else if metadata.layout == crate::metadata::Layout::V24_0 {
                    0x4c
                } else {
                    0x48
                },
                has_virtual_method_pointer: v29_plus,
            },
            stats: Stats::default(),
            templates: HashMap::default(),
            ext_templates: HashMap::default(),
            shared: HashSet::default(),
            learned: BTreeMap::new(),
            ahead: HashMap::default(),
            outlined_sigs: HashMap::default(),
            outlined_busy: false,
            outlined_tried: HashSet::default(),
        })
    }

    /// A decompiler session over `library`, its linker veneers undone.
    fn session(runtime: &Runtime<'a>, library: &[u8]) -> crate::Result<Session> {
        let mut patched = library.to_vec();
        runtime.arch.unpatch_veneers(runtime.image, &mut patched);
        runtime
            .arch
            .respell_instructions(runtime.image, &mut patched);
        Ok(Session::new(patched)?)
    }

    /// After a panic in a body: a new decompiler session, and none of the
    /// state a body in progress leaves for the next one. The panic may have
    /// come between a change to the session (a function defined with
    /// another prototype for a Tier-2 match, say) and its undoing, which
    /// later bodies would analyse with.
    fn discard_session(&mut self) {
        self.outlined_busy = false;
        if let Ok(session) = Self::session(&self.runtime, self.runtime.image.data()) {
            self.session = session;
            self.defined.clear();
            self.shared.clear();
        }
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

    /// The prototype of a delegate call when the code of that `Invoke` is
    /// fully shared: the call then passes values of the class's type
    /// parameters by address, in line as well.
    fn shared_invoke(
        &self,
        owner: u32,
        method: u32,
        class_args: &[Ty],
    ) -> Result<Option<Proto>, String> {
        let rt = &self.runtime;
        let delegate = rt
            .metadata
            .type_def(owner)
            .filter(|d| d.parent != crate::metadata::NONE)
            .and_then(|d| rt.layouts.def_of(&rt.registration.ty(d.parent)))
            .and_then(|p| rt.metadata.type_def(p))
            .is_some_and(|p| p.name == "MulticastDelegate");
        if class_args.is_empty() || !delegate {
            return Ok(None);
        }
        let own = rt.instance_method_code(method, class_args);
        let Some(code) = own.or_else(|| rt.fully_shared_bodies.get(&method).copied()) else {
            return Ok(None);
        };
        if !rt.fully_shared.contains(&code) {
            return Ok(None);
        }
        if rt.fully_shared_ret(code, method) {
            return Err("a delegate whose shared code returns through a pointer".into());
        }
        Ok(self.fully_shared_proto(code, method))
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
                match self.runtime.inline_copy(target) {
                    Some(m) => Some(m),
                    None => self.outlined_copy(target),
                }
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
            let ptr_bytes = self.runtime.image.pointer_size() as u8;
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
                    Some(
                        Helper::Box
                        | Helper::IsInst
                        | Helper::FieldAddress
                        | Helper::GetGenericVirtualMethod,
                    ) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::InterfaceInvokeSlowPath) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Int(4)],
                    }),
                    Some(Helper::NewArray) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Int(ptr_bytes)],
                    }),
                    Some(Helper::MetadataInit) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![if self.runtime.metadata.version < 27 {
                            Slot::Int(4)
                        } else {
                            Slot::Pointer
                        }],
                    }),
                    Some(Helper::ClassInit | Helper::NullCheck) => Some(Proto {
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
                        Helper::MemoryBarrier
                        | Helper::CxaEndCatch
                        | Helper::CxaRethrow
                        | Helper::Terminate
                        | Helper::Abort,
                    ) => Some(Proto {
                        ret: Slot::Void,
                        params: Vec::new(),
                    }),
                    Some(Helper::CxaAllocateException) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Int(ptr_bytes)],
                    }),
                    Some(Helper::CxaThrow) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::UnwindResume) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer],
                    }),
                    Some(Helper::Memcpy | Helper::Memmove) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Pointer, Slot::Int(ptr_bytes)],
                    }),
                    Some(Helper::Memset) => Some(Proto {
                        ret: Slot::Pointer,
                        params: vec![Slot::Pointer, Slot::Int(4), Slot::Int(ptr_bytes)],
                    }),
                    Some(Helper::ArrayElementTypeCheck) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Pointer],
                    }),
                    Some(Helper::ArraySetAt) => Some(Proto {
                        ret: Slot::Void,
                        params: vec![Slot::Pointer, Slot::Int(4), Slot::Pointer],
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
            let ptr_size = self.runtime.layouts.ptr_size();
            let known = |p: &Proto| {
                p.params
                    .iter()
                    .chain([&p.ret])
                    .all(|s| !matches!(s, Slot::Struct(..)) || slot_size(s, ptr_size).is_some())
            };
            let proto = proto.filter(known);
            self.session
                .define(target, &format!("f_{target:x}"), proto.as_ref())?;
            if self.runtime.is_noreturn(target) {
                self.session.set_no_return(target)?;
            }
            if matches!(
                self.runtime.helper(target),
                Some(Helper::CxaEndCatch | Helper::MetadataInit | Helper::MetadataInitInline)
            ) {
                self.session.set_no_throw(target);
            }
        }
        Ok(())
    }

    /// The prototype code at a canonical address is defined with, as
    /// `define_callees` gives it (`None` when there is no single one).
    fn canonical_proto(&self, found: &inline_copies::InlineMatch) -> Option<Proto> {
        if self.runtime.fully_shared.contains(&found.canon) {
            return None;
        }
        let proto = match found.methods.first() {
            Some(&m) => self.proto(m)?,
            None => {
                let protos: HashSet<Option<Proto>> =
                    found.specs.iter().map(|&s| self.spec_proto(s)).collect();
                if protos.len() != 1 {
                    return None;
                }
                protos.into_iter().next().flatten()?
            }
        };
        let ptr_size = self.runtime.layouts.ptr_size();
        let known = proto
            .params
            .iter()
            .chain([&proto.ret])
            .all(|s| !matches!(s, Slot::Struct(..)) || slot_size(s, ptr_size).is_some());
        known.then_some(proto)
    }

    /// The semantic signature of the code at `address`, which runs for
    /// `length` bytes, analysed with `proto`.
    fn outlined_signature(&mut self, address: u64, length: u64, proto: &Proto) -> Option<Vec<u64>> {
        if length == 0 || length > 2048 {
            return None;
        }
        let thumb = self.runtime.is_thumb(address);
        let (targets, tails) =
            self.runtime
                .arch
                .calls_in_mode(self.runtime.image, address, address + length, thumb);
        self.define_callees(targets).ok()?;
        self.session
            .define(address, &format!("f_{address:x}"), Some(proto))
            .ok()?;
        let runtime = &self.runtime;
        self.session
            .analyze(
                address,
                length,
                thumb,
                &tails,
                &[],
                &Default::default(),
                |f, _, _| outlined::signature(f, runtime),
            )
            .ok()
            .flatten()
    }

    /// Tier-2 match of unregistered code at `target` (an outlined copy the
    /// instruction fingerprint missed): a canonical method calling the same
    /// code and using the same metadata whose p-code has the same semantic
    /// signature under the same prototype (see `outlined.rs`). When nothing
    /// matches, `target` keeps the prototype it had.
    fn outlined_copy(&mut self, target: u64) -> Option<inline_copies::InlineMatch> {
        if self.outlined_busy || !self.outlined_tried.insert(target) {
            return None;
        }
        let candidates = self.runtime.inline_candidates(target);
        if candidates.is_empty() || candidates.len() > 4 {
            return None;
        }
        self.outlined_busy = true;
        let started = std::time::Instant::now();
        let found = self.outlined_match(target, &candidates);
        self.outlined_busy = false;
        let entry = self.stats.analyses.entry("outlined copies").or_default();
        entry.0 += 1;
        entry.1 += started.elapsed();
        if let Some(m) = &found {
            self.runtime.set_inline_copy(target, m.clone());
        }
        found
    }

    fn outlined_match(
        &mut self,
        target: u64,
        candidates: &[u64],
    ) -> Option<inline_copies::InlineMatch> {
        let length = inline_copies::code_end(&self.runtime, target)? - target;
        self.session
            .define(target, &format!("f_{target:x}"), None)
            .ok()?;
        let saved = self.session.proto_snapshot(target).ok()?;
        let mut found = None;
        for &canon in candidates {
            let Some(m) = inline_copies::matched(&self.runtime, &[canon]) else {
                continue;
            };
            let Some(proto) = self.canonical_proto(&m) else {
                continue;
            };
            let canonical = match self.outlined_sigs.get(&canon) {
                Some(sig) => sig.clone(),
                None => {
                    // Canonical code is defined with this same prototype
                    // wherever it is called or lifted.
                    let length = self.runtime.extent(canon);
                    let sig = self.outlined_signature(canon, length, &proto);
                    self.outlined_sigs.insert(canon, sig.clone());
                    sig
                }
            };
            let Some(canonical) = canonical else {
                continue;
            };
            let copy = self.outlined_signature(target, length, &proto);
            if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                eprintln!(
                    "  outlined copy {target:#x} vs {canon:#x}: {}",
                    if copy.as_ref() == Some(&canonical) {
                        "same"
                    } else {
                        "differs"
                    }
                );
            }
            if copy == Some(canonical) {
                found = Some(m);
                break;
            }
        }
        if found.is_none() {
            let _ = self.session.proto_restore(target, &saved);
        }
        found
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
            None => match self
                .runtime
                .shared_bodies
                .get(&method)
                .or_else(|| self.runtime.class_method_code.get(&method))
            {
                Some(&a) => a,
                // Only code shared by every instance, value types included:
                // it stands for the definition when the method's own
                // parameters and return do not go through the sharing ABI
                // (by address), so that it takes them as the definition
                // says.
                None => match self.runtime.fully_shared_bodies.get(&method) {
                    Some(&a) => {
                        let shared_abi = self.runtime.fully_shared_ret(a, method)
                            || (0..u32::from(m.parameter_count))
                                .any(|i| self.runtime.fully_shared_param(a, method, i));
                        if shared_abi {
                            return Err("only fully shared code, which takes a value of a type parameter by address".into());
                        }
                        a
                    }
                    None => return Err(NO_CODE.into()),
                },
            },
        };
        let (eh_sites, eh_unwind_only) = self
            .runtime
            .image
            .eh_info(address)
            .map(|e| (e.sites, e.unwind_only))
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
        let ptr_size = self.runtime.layouts.ptr_size();
        let sig = self.signature(method).ok_or("signature")?;
        if sig
            .params
            .iter()
            .any(|p| matches!(p.slot, Slot::Struct(..)) && slot_size(&p.slot, ptr_size).is_none())
        {
            return Err("a struct parameter of unknown layout".into());
        }
        let ret = slot(&self.runtime.layouts, &sig.ret);
        if matches!(ret, Slot::Struct(..)) && slot_size(&ret, ptr_size).is_none() {
            return Err("a struct return of unknown layout".into());
        }
        let thumb = self.runtime.is_thumb(address);
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets)?;
        let length = self.runtime.extent(address);
        let spliced = splice::plan(&self.runtime, address, length, &eh_sites, &eh_unwind_only);
        let (eh_sites, eh_unwind_only, splices) = match spliced {
            Some(plan) => {
                self.define_callees(plan.targets)?;
                (plan.sites, plan.unwind_only, plan.splices)
            }
            None => (eh_sites, eh_unwind_only, Default::default()),
        };
        let proto = self.proto(method).ok_or("prototype")?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))?;
        self.defined.insert(address);
        // By the op that makes each: its block, and its place there. The next
        // analysis numbers its values anew.
        let mut kept_slots: HashSet<(i32, usize)> = HashSet::default();
        for _ in 0..16 {
            let fixed = self.session.fixed_calls(address);
            let runtime = &self.runtime;
            let layout = self.layout;
            let templates = &self.templates;
            let ext_templates = &self.ext_templates;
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
            let mut call_proto_req: Vec<translate::CallProtoRequest> = Vec::new();
            let result = self.session.analyze(
                address,
                length,
                thumb,
                &tails,
                &eh_sites,
                &splices,
                |f, arch, calls| {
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
                        ext_templates,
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
                    .with_unwind_only(&eh_unwind_only)
                    .with_kept_slots(&kept_slots)
                    .with_splices(&splices)
                    .run()
                },
            )?;
            let kind = match &result {
                Err(r) if r.starts_with("NEEDCTOR:") => "asked for constructor templates",
                Err(r) if r.starts_with("NEEDEXT:") => "asked for external method templates",
                Err(r) if r.starts_with("NEEDCALLPROTO:") || r.starts_with("NEEDCALLSPEC:") => {
                    "asked for a virtual call's prototype"
                }
                Err(r) if r.starts_with("NEEDSLOT:") => "asked to keep stack values",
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
                    for class in reason["NEEDCTOR:".len()..].split(',') {
                        self.constructor_templates(class.parse().map_err(|_| "class index")?)?;
                    }
                }
                Err(reason) if reason.starts_with("NEEDEXT:") => {
                    for class in reason["NEEDEXT:".len()..].split(',') {
                        let class: u32 = leading_number(class).ok_or("ext class index")?;
                        let (img, _) = e.layout.types[class as usize];
                        self.load_ext_templates(class, img)?;
                    }
                }
                Err(reason)
                    if reason.starts_with("NEEDCALLPROTO:")
                        || reason.starts_with("NEEDCALLSPEC:") =>
                {
                    let mut parts = reason.split(':').skip(1);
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
                    let by_spec = reason.starts_with("NEEDCALLSPEC:");
                    let request = call_proto_req
                        .iter()
                        .find(|r| r.callpoint == callpoint && !by_spec && r.method == callee)
                        .cloned();
                    let proto = match request {
                        Some(request) => self.requested_proto(e, &request)?,
                        None if by_spec => {
                            self.known_layout(self.spec_proto(callee).ok_or("prototype")?)?
                        }
                        None => self.known_layout(self.proto(callee).ok_or("prototype")?)?,
                    };
                    if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                        eprintln!(
                            "  call {callpoint:#x} given the prototype of {callee}: {proto:?}"
                        );
                    }
                    self.session.call_proto(address, callpoint, &proto);
                    kept_slots.clear();
                    // The other calls that would ask next. What goes wrong
                    // with one is for the call to say when it does.
                    for request in &call_proto_req {
                        if request.callpoint != callpoint
                            && !fixed.contains(&request.callpoint)
                            && let Ok(proto) = self.requested_proto(e, request)
                        {
                            self.session.call_proto(address, request.callpoint, &proto);
                        }
                    }
                }
                Err(reason) if reason.starts_with("NEEDSLOT:") => {
                    for at in reason["NEEDSLOT:".len()..].split(',') {
                        let (block, op) = at.split_once('/').ok_or("stack value")?;
                        kept_slots.insert((
                            block.parse().map_err(|_| "stack value")?,
                            op.parse().map_err(|_| "stack value")?,
                        ));
                    }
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
                    self.learn(target, callee)?;
                    kept_slots.clear();
                }
                other => return other,
            }
        }
        Err("constructor templates did not settle".into())
    }

    /// Gives the shared code at `target` the prototype of `callee`, as a
    /// body that says which method it calls there asked for.
    pub fn learn(&mut self, target: u64, callee: u32) -> Result<(), String> {
        let proto = self.proto(callee).ok_or("prototype")?;
        self.session
            .define(target, &format!("shared{target:x}"), Some(&proto))?;
        self.shared.insert(target);
        self.learned.insert(target, callee);
        Ok(())
    }

    /// What this lifter's bodies taught it, see [`Self::learn`].
    pub fn learned(&self) -> &BTreeMap<u64, u32> {
        &self.learned
    }

    /// The prototype a virtual call asked for.
    fn requested_proto(
        &mut self,
        e: &Emitter,
        request: &translate::CallProtoRequest,
    ) -> Result<Proto, String> {
        let proto = if let Some(spec) = request.spec {
            self.spec_proto(spec)
        } else {
            let owner = e.layout.method_owner[request.method as usize];
            match self.shared_invoke(owner, request.method, &request.class_args)? {
                Some(proto) => Some(proto),
                None => {
                    self.proto_with_args(request.method, &request.class_args, &request.method_args)
                }
            }
        };
        self.known_layout(proto.ok_or("prototype")?)
    }

    /// `proto`, if the size of every struct in it is known.
    fn known_layout(&self, proto: Proto) -> Result<Proto, String> {
        let ptr_size = self.runtime.arch.pointer_size();
        if proto
            .params
            .iter()
            .chain([&proto.ret])
            .any(|s| matches!(s, Slot::Struct(..)) && slot_size(s, ptr_size).is_none())
        {
            return Err("a virtual call that passes a struct of unknown layout".into());
        }
        Ok(proto)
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
        let thumb = self.runtime.is_thumb(address);
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets)?;
        let proto = self.proto(method).ok_or("prototype")?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))?;
        self.defined.insert(address);
        let length = self.runtime.extent(address);
        let runtime = &self.runtime;
        let started = std::time::Instant::now();
        let template = self.session.analyze(
            address,
            length,
            thumb,
            &tails,
            &[],
            &Default::default(),
            |f, arch, _| ctors::extract(f, arch, &sig, runtime),
        );
        let entry = self
            .stats
            .analyses
            .entry("constructor templates")
            .or_default();
        entry.0 += 1;
        entry.1 += started.elapsed();
        template
    }

    /// Reads accessible methods of external type `class` into normalized
    /// templates (`ExtTemplate`), cached once per type across the run.
    fn load_ext_templates(&mut self, class: u32, image: u32) -> Result<(), String> {
        if self.ext_templates.contains_key(&class) {
            return Ok(());
        }
        // Pre-insert an empty entry so recursive or repeated requests settle.
        self.ext_templates.insert(class, Vec::new());
        let metadata = self.runtime.metadata;
        let Some(def) = metadata.type_def(class) else {
            return Ok(());
        };
        let class_rgctx = metadata
            .image(image)
            .map(|im| self.runtime.registration.rgctx(im.name, def.token))
            .unwrap_or_default();
        let generic_count = if def.generic_container == crate::metadata::NONE {
            0
        } else {
            metadata
                .generic_container(def.generic_container)
                .map_or(0, |c| c.count as usize)
        };
        let mut extracted = Vec::new();
        for method in def.method_start..def.method_start + u32::from(def.method_count) {
            let Some(m) = metadata.method(method) else {
                continue;
            };
            // Only extract public non-abstract non-constructor methods.
            if (m.flags & 7) != 6
                || (m.flags & 0x400) != 0
                || m.name == ".ctor"
                || m.name == ".cctor"
            {
                continue;
            }
            // Locate a compiled canonical body for `method`, preferring direct
            // non-generic bodies, then shared reference-type generic bodies
            // (`class_method_code` / `shared_bodies`), then a non-fully-shared
            // generic class instantiation representative.
            let (address, canonical_owner_ty, proto) =
                if let Some(&addr) = self.runtime.method_addresses.get(&method) {
                    let owner_ty = self.runtime.registration.ty(def.byval_type);
                    let Some(proto) = self.proto(method) else {
                        continue;
                    };
                    (addr, owner_ty, proto)
                } else if generic_count > 0
                    && let Some(&addr) = self
                        .runtime
                        .class_method_code
                        .get(&method)
                        .or_else(|| self.runtime.shared_bodies.get(&method))
                {
                    let class_args =
                        vec![Ty::Primitive(crate::registration::kind::OBJECT); generic_count];
                    let owner_ty = Ty::GenericInst {
                        def: class,
                        value_type: def.is_value_type(),
                        args: class_args.clone(),
                    };
                    let Some(proto) = self.proto_with_args(method, &class_args, &[]) else {
                        continue;
                    };
                    (addr, owner_ty, proto)
                } else if generic_count > 0
                    && let Some((class_args, addr)) =
                        self.runtime.generic_class_method_rep.get(&method).cloned()
                    && !self.runtime.fully_shared.contains(&addr)
                    && class_args.len() == generic_count
                {
                    let owner_ty = Ty::GenericInst {
                        def: class,
                        value_type: def.is_value_type(),
                        args: class_args.clone(),
                    };
                    let Some(proto) = self.proto_with_args(method, &class_args, &[]) else {
                        continue;
                    };
                    (addr, owner_ty, proto)
                } else {
                    continue;
                };
            let length = self.runtime.extent(address);
            if length == 0 || length > 2048 {
                continue;
            }
            let ptr_size = self.runtime.layouts.ptr_size();
            if proto
                .params
                .iter()
                .chain([&proto.ret])
                .any(|s| matches!(s, Slot::Struct(..)) && slot_size(s, ptr_size).is_none())
            {
                continue;
            }
            let thumb = self.runtime.is_thumb(address);
            let (targets, tails) = self.runtime.calls(address);
            if self.define_callees(targets).is_err() {
                continue;
            }
            if self
                .session
                .define(address, &format!("m{method}"), Some(&proto))
                .is_err()
            {
                continue;
            }
            self.defined.insert(address);
            let runtime = &self.runtime;
            let static_fields_off = self.layout.static_fields;
            let started = std::time::Instant::now();
            let tmpl = self
                .session
                .analyze(
                    address,
                    length,
                    thumb,
                    &tails,
                    &[],
                    &Default::default(),
                    |f, arch, _| {
                        ext_templates::extract(
                            f,
                            arch,
                            runtime,
                            class,
                            &canonical_owner_ty,
                            method,
                            &class_rgctx,
                            static_fields_off,
                        )
                    },
                )
                .ok()
                .flatten();
            let entry = self
                .stats
                .analyses
                .entry("external method templates")
                .or_default();
            entry.0 += 1;
            entry.1 += started.elapsed();
            if let Some(t) = tmpl {
                extracted.push(t);
            }
        }
        self.ext_templates.insert(class, extracted);
        Ok(())
    }

    /// The native address of `method`'s body, if any.
    fn method_address(&self, image: u32, method: u32) -> Option<u64> {
        let metadata = self.runtime.metadata;
        let (m, info) = (metadata.method(method)?, metadata.image(image)?);
        self.runtime
            .registration
            .method_pointer(info.name, m.token)
            .or_else(|| self.runtime.shared_bodies.get(&method).copied())
            .or_else(|| self.runtime.class_method_code.get(&method).copied())
            .or_else(|| self.runtime.fully_shared_bodies.get(&method).copied())
    }

    /// The size of `method`'s code in bytes (0 when it has none): how long
    /// analysing it takes, roughly.
    pub fn code_size(&self, image: u32, method: u32) -> u64 {
        self.method_address(image, method)
            .map_or(0, |a| self.runtime.extent(a))
    }

    /// `method`'s body with what it asked `e` for, or why it does not lift:
    /// for lifting ahead, in parallel, with an emitter of its own.
    pub fn lift_ahead(&mut self, e: &mut Emitter, method: u32) -> Result<Recorded, String> {
        if !self.wanted(e, method) {
            return Err("not lifted on request (FATHOM_LIFT_ONLY)".into());
        }
        e.requests = Some(Vec::new());
        let body = self.try_body_contained(e, method);
        let requests = e.requests.take();
        Ok(Recorded {
            body: body?,
            requests: requests.unwrap_or_default(),
        })
    }

    /// FATHOM_LIFT_ONLY=Method,Type.Method,number lifts only those methods
    /// (for looking at one method of a large assembly).
    fn wanted(&self, e: &Emitter, method: u32) -> bool {
        let Ok(only) = std::env::var("FATHOM_LIFT_ONLY") else {
            return true;
        };
        let metadata = self.runtime.metadata;
        let name = metadata.method(method).map_or("?", |m| m.name);
        let owner = metadata
            .type_def(e.layout.method_owner[method as usize])
            .map_or("?", |d| d.name);
        only.split(',')
            .any(|n| n == name || n == method.to_string() || n == format!("{owner}.{name}"))
    }

    /// [`Self::try_body`], with a panic in it a failure of this method
    /// only: one method the lifter does not model must not stop the rest.
    /// The emitter is as a failed body leaves it (rows a body added before
    /// failing are unused, and its IL is never written); the decompiler
    /// session is discarded.
    fn try_body_contained(&mut self, e: &mut Emitter, method: u32) -> Result<Body, String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.try_body(e, method)))
            .unwrap_or_else(|panic| {
                let what = panic
                    .downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| panic.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                self.discard_session();
                Err(format!("the lifter failed: {what}"))
            })
    }

    /// Keeps what [`Self::lift_ahead`] found of `method` for [`Self::body`].
    pub fn lifted_ahead(&mut self, method: u32, body: Result<Recorded, String>) {
        self.ahead.insert(method, body);
    }

    fn failure_record(&self, e: &Emitter, method: u32, reason: String) -> Failure {
        let metadata = self.runtime.metadata;
        let assembly = metadata
            .image(e.image)
            .map_or("", |im| im.name.trim_end_matches(".dll"))
            .to_string();
        let owner = e
            .layout
            .method_owner
            .get(method as usize)
            .copied()
            .unwrap_or(crate::metadata::NONE);
        let type_name = full_type_name(e, owner);
        let (method_name, token, signature) = match metadata.method(method) {
            Some(m) => (
                m.name.to_string(),
                m.token,
                format_method_signature(e, owner, m),
            ),
            None => ("?".to_string(), 0, String::new()),
        };
        let address = self.method_address(e.image, method);
        let code_size = address.map_or(0, |a| self.runtime.extent(a));
        Failure {
            assembly,
            type_name,
            method: method_name,
            signature,
            token,
            address,
            code_size,
            reason,
        }
    }

    /// The lifted body of `method`, or None (and the reason counted).
    pub fn body(&mut self, e: &mut Emitter, method: u32) -> Option<Body> {
        if !self.wanted(e, method) {
            self.stats.failed += 1;
            return None;
        }
        let result = match self.ahead.remove(&method) {
            Some(Err(reason)) => Err(reason),
            Some(Ok(recorded)) => match recorded.replay(e) {
                Some(body) => Ok(body),
                None => self.try_body_contained(e, method),
            },
            None => self.try_body_contained(e, method),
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
                if reason == NO_CODE {
                    let record = self.failure_record(e, method, reason);
                    self.stats.uncompiled.push(record);
                    return None;
                }
                self.stats.failed += 1;
                let key: String = reason.chars().take(60).collect();
                *self.stats.reasons.entry(key).or_default() += 1;
                let record = self.failure_record(e, method, reason);
                self.stats.failures.push(record);
                None
            }
        }
    }
}

fn full_type_name(e: &Emitter, t: u32) -> String {
    let mut chain = Vec::new();
    let mut current = t;
    while current != crate::metadata::NONE && chain.len() < 32 {
        chain.push(current);
        current = e
            .layout
            .enclosing
            .get(current as usize)
            .copied()
            .unwrap_or(crate::metadata::NONE);
    }
    chain.reverse();
    let mut out = String::new();
    for (i, &ty) in chain.iter().enumerate() {
        let Some(def) = e.metadata.type_def(ty) else {
            continue;
        };
        if i == 0 {
            if !def.namespace.is_empty() {
                out.push_str(def.namespace);
                out.push('.');
            }
            out.push_str(def.name);
        } else {
            out.push('+');
            out.push_str(def.name);
        }
    }
    if out.is_empty() { "?".to_string() } else { out }
}

fn format_type_use(e: &Emitter, tu: &TypeUse, type_generics: u32, method_generics: u32) -> String {
    let base = format_ty(e, &tu.ty, type_generics, method_generics);
    if tu.by_ref {
        format!("ref {base}")
    } else {
        base
    }
}

fn format_ty(e: &Emitter, ty: &Ty, type_generics: u32, method_generics: u32) -> String {
    match ty {
        Ty::Primitive(k) => match *k {
            kind::VOID => "void",
            kind::BOOLEAN => "bool",
            kind::CHAR => "char",
            kind::I1 => "sbyte",
            kind::U1 => "byte",
            kind::I2 => "short",
            kind::U2 => "ushort",
            kind::I4 => "int",
            kind::U4 => "uint",
            kind::I8 => "long",
            kind::U8 => "ulong",
            kind::R4 => "float",
            kind::R8 => "double",
            kind::STRING => "string",
            kind::TYPEDBYREF => "TypedReference",
            kind::I => "nint",
            kind::U => "nuint",
            kind::OBJECT => "object",
            _ => "?",
        }
        .to_string(),
        Ty::Def { def, .. } => full_type_name(e, *def),
        Ty::GenericInst { def, args, .. } => {
            let name = full_type_name(e, *def);
            let args = args
                .iter()
                .map(|a| format_ty(e, a, type_generics, method_generics))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name}<{args}>")
        }
        Ty::Var(n) => generic_param_name(e, type_generics, *n).unwrap_or_else(|| format!("!{n}")),
        Ty::MVar(n) => {
            generic_param_name(e, method_generics, *n).unwrap_or_else(|| format!("!!{n}"))
        }
        Ty::Ptr(inner) => format!("{}*", format_ty(e, inner, type_generics, method_generics)),
        Ty::SzArray(inner) => format!("{}[]", format_ty(e, inner, type_generics, method_generics)),
        Ty::Array(inner, rank) => {
            let commas = ",".repeat(usize::from(rank.saturating_sub(1)));
            format!(
                "{}[{commas}]",
                format_ty(e, inner, type_generics, method_generics)
            )
        }
        Ty::FnPtr => "fn*".to_string(),
        Ty::Unknown => "?".to_string(),
    }
}

fn generic_param_name(e: &Emitter, container: u32, index: u16) -> Option<String> {
    if container == crate::metadata::NONE {
        return None;
    }
    let c = e.metadata.generic_container(container)?;
    let p = e
        .metadata
        .generic_parameter(c.parameter_start + u32::from(index))?;
    Some(p.name.to_string())
}

fn format_method_signature(e: &Emitter, owner: u32, m: crate::metadata::MethodDef) -> String {
    let type_generics = e
        .metadata
        .type_def(owner)
        .map_or(crate::metadata::NONE, |d| d.generic_container);
    let method_generics = m.generic_container;
    let ret = format_type_use(
        e,
        &e.registration.type_use(m.return_type),
        type_generics,
        method_generics,
    );
    let mut params = Vec::with_capacity(usize::from(m.parameter_count));
    for p in 0..u32::from(m.parameter_count) {
        if let Some(param) = e.metadata.parameter(m.parameter_start + p) {
            let tu = e.registration.type_use(param.type_index);
            params.push(format_type_use(e, &tu, type_generics, method_generics));
        }
    }
    let prefix = if m.flags & 0x10 != 0 { "static " } else { "" };
    format!("{prefix}{ret}({})", params.join(", "))
}

#[cfg(test)]
mod tests {
    use super::separate_fields;

    #[test]
    fn overlapping_fields_leave_the_smallest_that_cover_all() {
        // Color32: rgba, r, g, b, a.
        let color = [(0, 4), (0, 1), (1, 1), (2, 1), (3, 1)];
        assert_eq!(separate_fields(&color), Some(vec![1, 2, 3, 4]));
        // Decimal: flags, hi, lo, mid, ulomidLE.
        let decimal = [(0, 4), (4, 4), (8, 4), (12, 4), (8, 8)];
        assert_eq!(separate_fields(&decimal), Some(vec![0, 1, 2, 3]));
        assert_eq!(separate_fields(&[(0, 4), (8, 8)]), Some(vec![0, 1]));
        // A byte only the wider field has.
        assert_eq!(separate_fields(&[(0, 4), (0, 1)]), None);
        assert_eq!(separate_fields(&[(0, 4), (2, 4)]), None);
    }
}
