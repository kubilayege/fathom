//! What the code of an IL2CPP build calls and refers to: managed methods by
//! address, the runtime's helpers, and the metadata usage variables through
//! which compiled code reaches classes, methods, fields and string literals.
//!
//! Helpers are found without fingerprints of their code. The library
//! exports its embedding API (`il2cpp_object_new`, `il2cpp_value_box`, …),
//! and each export is a thin wrapper around the internal function the
//! generated code calls too, through wrappers of its own. Exception raisers
//! are found by the exception class name they look up.

use super::arch::{Arch, Arm64};
use super::arch_arm32::Arm32;
use crate::image::Image;
use crate::metadata::{Metadata, NONE};
use crate::registration::{Registration, Ty, kind};
use fathom_cil::det::{HashMap, HashSet};
use std::cell::RefCell;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Helper {
    ObjectNew,
    Box,
    Unbox,
    NewArray,
    ClassInit,
    Raise,
    /// The garbage collector's write barrier after a reference store.
    WriteBarrier,
    /// A raiser of one of the runtime's own exceptions, by class name.
    RaiseNamed(&'static str),
    /// `Object::IsInst(object, klass)`: the object when it is an instance
    /// of the class, else null.
    IsInst,
    /// `il2cpp_codegen_initialize_runtime_metadata(uintptr_t* metadataPointer)` (void).
    MetadataInit,
    /// `il2cpp_codegen_initialize_runtime_metadata_inline(uintptr_t* metadataPointer) -> void*`.
    MetadataInitInline,
    /// `il2cpp_codegen_initialize_method_rgctx(MethodInfo*) -> MethodInfo*`.
    MethodRgctxInit,
    /// `il2cpp_codegen_class_init(Il2CppClass*) -> Il2CppClass*`.
    ClassInitReturn,
    /// `Runtime::GetGenericVirtualMethod(MethodInfo* virtualMethod, MethodInfo* genericMethod) -> MethodInfo*`.
    GetGenericVirtualMethod,
    /// `GetInterfaceInvokeDataFromVTableSlowPath(Il2CppObject*, Il2CppClass* iface, uint32_t slot) -> VirtualInvokeData*`.
    InterfaceInvokeSlowPath,
    /// Outlined `NullCheck(Il2CppObject*)` that returns when non-null and
    /// raises `NullReferenceException` when null.
    NullCheck,
    /// `il2cpp_codegen_memory_barrier()` (`dmb ish; ret`), emitted around
    /// `volatile` field accesses.
    MemoryBarrier,
    /// `il2cpp_codegen_get_instance_field_data_pointer(void* instance, FieldInfo* field) -> void*`:
    /// how fully shared code reaches a field whose offset depends on a type
    /// argument.
    FieldAddress,
    /// 64-bit atomic compare-exchange `(location, value, comparand) -> prev`
    /// (`il2cpp_codegen_atomic_compare_exchange_pointer` and `long` CAS).
    CompareExchange64,
    /// `il2cpp_class_is_assignable_from(Il2CppClass* klass, Il2CppClass* oklass) -> bool`.
    IsAssignableFrom,
    /// `__cxa_begin_catch(void* unwind_ex) -> void*` (returns `&Il2CppExceptionWrapper`).
    CxaBeginCatch,
    /// `__cxa_end_catch()`.
    CxaEndCatch,
    /// `__cxa_allocate_exception(size_t size) -> void*`.
    CxaAllocateException,
    /// `__cxa_throw(void* ex, void* tinfo, void (*dest)(void*))` (noreturn).
    CxaThrow,
    /// `__cxa_rethrow()` (noreturn).
    CxaRethrow,
    /// `_Unwind_Resume(void* unwind_ex)` (noreturn).
    UnwindResume,
    /// `std::terminate()` (`_ZSt9terminatev`, noreturn).
    Terminate,
    /// `abort()` (noreturn).
    Abort,
    /// `memcpy(void* dst, const void* src, size_t n) -> void*`.
    Memcpy,
    /// `memset(void* dst, int val, size_t n) -> void*`.
    Memset,
    /// `memmove(void* dst, const void* src, size_t n) -> void*`.
    Memmove,
    /// `il2cpp_codegen_array_element_type_check(Il2CppArray* arr, Il2CppObject* val)`.
    ArrayElementTypeCheck,
    /// Outlined `Array::SetAt(Il2CppArray* arr, int32_t idx, Il2CppObject* val)`.
    ArraySetAt,
    /// A C `libm` function reached through a PLT stub.
    Libm(MathFn),
}

impl Helper {
    /// How many arguments it reads, at most.
    pub fn arguments(self) -> i32 {
        match self {
            Self::RaiseNamed(_) | Self::CxaEndCatch | Self::CxaRethrow => 0,
            Self::ObjectNew | Self::ClassInit | Self::ClassInitReturn => 1,
            Self::Raise | Self::NullCheck | Self::CxaBeginCatch => 1,
            Self::Box | Self::Unbox | Self::NewArray | Self::IsInst => 2,
            Self::WriteBarrier | Self::FieldAddress => 2,
            _ => i32::MAX,
        }
    }
}

/// A C `libm` math function called through a PLT stub.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MathFn {
    /// `fmodf` / `fmod` (`rem`).
    Rem { single: bool },
    /// `fabsf` / `fabs` (`System.Math.Abs`).
    Abs { single: bool },
    /// `System.Math.<name>(double) -> double` (narrowed when `single`).
    Unary { name: &'static str, single: bool },
    /// `System.Math.<name>(double, double) -> double` (narrowed when `single`).
    Binary { name: &'static str, single: bool },
    /// `modff(float, float*) -> float` / `modf(double, double*) -> double`.
    Modf { single: bool },
    /// `sincosf(float, float*, float*)` / `sincos(double, double*, double*)`.
    Sincos { single: bool },
}

impl MathFn {
    fn from_symbol(name: &str) -> Option<Self> {
        Some(match name {
            "fmodf" => Self::Rem { single: true },
            "fmod" => Self::Rem { single: false },
            "fabsf" => Self::Abs { single: true },
            "fabs" => Self::Abs { single: false },
            "sinf" => Self::Unary {
                name: "Sin",
                single: true,
            },
            "sin" => Self::Unary {
                name: "Sin",
                single: false,
            },
            "cosf" => Self::Unary {
                name: "Cos",
                single: true,
            },
            "cos" => Self::Unary {
                name: "Cos",
                single: false,
            },
            "tanf" => Self::Unary {
                name: "Tan",
                single: true,
            },
            "tan" => Self::Unary {
                name: "Tan",
                single: false,
            },
            "asinf" => Self::Unary {
                name: "Asin",
                single: true,
            },
            "asin" => Self::Unary {
                name: "Asin",
                single: false,
            },
            "acosf" => Self::Unary {
                name: "Acos",
                single: true,
            },
            "acos" => Self::Unary {
                name: "Acos",
                single: false,
            },
            "atanf" => Self::Unary {
                name: "Atan",
                single: true,
            },
            "atan" => Self::Unary {
                name: "Atan",
                single: false,
            },
            "sinhf" => Self::Unary {
                name: "Sinh",
                single: true,
            },
            "sinh" => Self::Unary {
                name: "Sinh",
                single: false,
            },
            "coshf" => Self::Unary {
                name: "Cosh",
                single: true,
            },
            "cosh" => Self::Unary {
                name: "Cosh",
                single: false,
            },
            "tanhf" => Self::Unary {
                name: "Tanh",
                single: true,
            },
            "tanh" => Self::Unary {
                name: "Tanh",
                single: false,
            },
            "expf" => Self::Unary {
                name: "Exp",
                single: true,
            },
            "exp" => Self::Unary {
                name: "Exp",
                single: false,
            },
            "logf" => Self::Unary {
                name: "Log",
                single: true,
            },
            "log" => Self::Unary {
                name: "Log",
                single: false,
            },
            "log10f" => Self::Unary {
                name: "Log10",
                single: true,
            },
            "log10" => Self::Unary {
                name: "Log10",
                single: false,
            },
            "floorf" => Self::Unary {
                name: "Floor",
                single: true,
            },
            "floor" => Self::Unary {
                name: "Floor",
                single: false,
            },
            "ceilf" => Self::Unary {
                name: "Ceiling",
                single: true,
            },
            "ceil" => Self::Unary {
                name: "Ceiling",
                single: false,
            },
            "truncf" => Self::Unary {
                name: "Truncate",
                single: true,
            },
            "trunc" => Self::Unary {
                name: "Truncate",
                single: false,
            },
            "sqrtf" => Self::Unary {
                name: "Sqrt",
                single: true,
            },
            "sqrt" => Self::Unary {
                name: "Sqrt",
                single: false,
            },
            "powf" => Self::Binary {
                name: "Pow",
                single: true,
            },
            "pow" => Self::Binary {
                name: "Pow",
                single: false,
            },
            "atan2f" => Self::Binary {
                name: "Atan2",
                single: true,
            },
            "atan2" => Self::Binary {
                name: "Atan2",
                single: false,
            },
            "modff" => Self::Modf { single: true },
            "modf" => Self::Modf { single: false },
            "sincosf" => Self::Sincos { single: true },
            "sincos" => Self::Sincos { single: false },
            _ => return None,
        })
    }
}

/// What a metadata usage variable stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Usage {
    /// An `Il2CppClass*` of the type with this Il2CppType index.
    Class(u32),
    /// An `Il2CppType*`.
    Type(u32),
    /// A `MethodInfo*` of a method definition.
    Method(u32),
    /// A `FieldInfo*`: (Il2CppType index of the declaring type, field
    /// index within it).
    Field(u32, u32),
    String(u32),
    /// A `MethodInfo*` of a generic method instance (a method spec).
    MethodSpec(u32),
}

const NAMED_EXCEPTIONS: &[&str] = &[
    "NullReferenceException",
    "IndexOutOfRangeException",
    "InvalidCastException",
    "DivideByZeroException",
    "OverflowException",
    "ArrayTypeMismatchException",
    "ArgumentException",
    "ArgumentOutOfRangeException",
    "NotSupportedException",
    "OutOfMemoryException",
];

pub struct Runtime<'a> {
    pub image: &'a Image<'a>,
    pub metadata: &'a Metadata<'a>,
    pub registration: &'a Registration<'a>,
    /// The target processor.
    pub arch: &'static dyn Arch,
    /// Where the fields of types, generic instances among them, are.
    pub layouts: super::layout::Layouts<'a>,
    /// Managed method definitions by the address of their code.
    pub methods: HashMap<u64, Vec<u32>>,
    /// The address of each method definition's code.
    pub method_addresses: HashMap<u32, u64>,
    /// The code a generic method's instances share when all their type
    /// arguments are references, by method definition.
    pub shared_bodies: HashMap<u32, u64>,
    /// Method spec indices by the address of their code.
    pub specs: HashMap<u64, Vec<u32>>,
    /// The code a generic class's method has for instances whose type
    /// arguments are all references, by method definition.
    pub class_method_code: HashMap<u32, u64>,
    /// The code of each generic class instance's methods, by method
    /// definition and the class's type arguments.
    pub instance_code: HashMap<(u32, Vec<Ty>), u64>,
    /// One compiled `(class_args, address)` representative per generic class
    /// method (preferring non-fully-shared bodies, falling back to fully shared
    /// bodies), used to verify trivial accessors whose concrete instantiation
    /// was inlined away.
    pub generic_class_method_rep: HashMap<u32, (Vec<Ty>, u64)>,
    /// Code shared by every instance of a generic method, value types
    /// included (full generic sharing): it takes values of its type
    /// parameters by address, not the way the instance's signature says.
    pub fully_shared: HashSet<u64>,
    /// TypeDef indices of IL2CPP's `__Il2CppFullySharedGeneric*` placeholders.
    pub placeholders: HashSet<u32>,
    /// The enum each kind of number's enums share generic code through
    /// (`System.Int32Enum`), by its kind.
    shared_enums: HashMap<u8, u32>,
    /// The placeholder `MethodSpec` compiled at a fully shared `(address, method)`.
    pub fully_shared_specs: HashMap<(u64, u32), crate::registration::MethodSpec>,
    /// The fully shared code of each generic method definition that has
    /// some (the lowest address when several), for definitions no other
    /// code stands for.
    pub fully_shared_bodies: HashMap<u32, u64>,
    /// Every known function start, sorted.
    pub(super) starts: Vec<u64>,
    /// Normalized addresses of ARM32 Thumb-2 functions (bit 0 was set in the
    /// raw method / generic method pointer).
    thumb_addrs: HashSet<u64>,
    internals: HashMap<u64, Helper>,
    helpers: RefCell<HashMap<u64, Option<Helper>>>,
    /// The internal `Class::IsAssignableFrom` that
    /// `il2cpp_class_is_assignable_from` wraps.
    assignable: Option<u64>,
    /// The internal `Exception::Raise` that `il2cpp_raise_exception` wraps.
    raise: Option<u64>,
    /// The internal write barrier that `il2cpp_gc_wbarrier_set_field` wraps.
    pub write_barrier: Option<u64>,
    /// The outline `__aarch64_cas8_acq_rel` helper called by
    /// `Interlocked.CompareExchange`, when built with outline atomics.
    cas8: Option<u64>,
    /// The address of `il2cpp_defaults`, the runtime's table of the base
    /// library's classes.
    pub defaults: Option<u64>,
    /// Pre-v27 metadata usages at `dest >= metadataUsagesCount` (in Unity 2019
    /// v24 builds `metadataUsagesCount` equals `metadataUsageListsCount`, which
    /// can be smaller than the highest `dest` index in `metadataUsagePairs`).
    extra_usages: HashMap<u64, (u8, u32)>,
    noreturn: RefCell<HashMap<u64, bool>>,
    /// Clang's `__clang_call_terminate`, found by its role in the exception
    /// tables (see [`Self::terminate_by_role`]).
    terminate_role: std::cell::OnceCell<Option<u64>>,
    /// Base library methods found by name: (type, method, parameter
    /// types) to the method definition.
    library: RefCell<HashMap<(String, String, Vec<Ty>), Option<u32>>>,
    /// Lazily-built structural index for matching outlined `_inline` copies of
    /// managed methods back to their canonical `MethodDef` / `MethodSpec`.
    inline_index: std::cell::OnceCell<super::inline_copies::InlineCopyIndex>,
    inline_cache: RefCell<HashMap<u64, Option<super::inline_copies::InlineMatch>>>,
}

/// Whether `ty` is or has as a type argument one of type definitions `defs`.
fn mentions(ty: &Ty, defs: &HashSet<u32>) -> bool {
    match ty {
        Ty::Def { def, .. } => defs.contains(def),
        Ty::GenericInst { def, args, .. } => {
            defs.contains(def) || args.iter().any(|a| mentions(a, defs))
        }
        Ty::SzArray(inner) | Ty::Array(inner, _) | Ty::Ptr(inner) => mentions(inner, defs),
        _ => false,
    }
}

impl<'a> Runtime<'a> {
    pub fn new(
        image: &'a Image<'a>,
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
    ) -> Self {
        let mut methods: HashMap<u64, Vec<u32>> = HashMap::default();
        let mut owner_image = vec![NONE; metadata.type_count() as usize];
        for i in 0..metadata.image_count() {
            if let Some(info) = metadata.image(i) {
                for t in info.type_start..info.type_start + info.type_count {
                    owner_image[t as usize] = i;
                }
            }
        }
        let mut thumb_addrs: HashSet<u64> = HashSet::default();
        for t in 0..metadata.type_count() {
            let Some(def) = metadata.type_def(t) else {
                continue;
            };
            let Some(image_name) = metadata.image(owner_image[t as usize]).map(|i| i.name) else {
                continue;
            };
            for m in def.method_start..def.method_start + u32::from(def.method_count) {
                if let Some(method) = metadata.method(m)
                    && let Some(raw) = registration.method_pointer_raw(image_name, method.token)
                {
                    let address = if image.is_32bit() { raw & !1 } else { raw };
                    if image.is_thumb(raw) {
                        thumb_addrs.insert(address);
                    }
                    methods.entry(address).or_default().push(m);
                }
            }
        }
        let mut specs: HashMap<u64, Vec<u32>> = HashMap::default();
        let mut shared_bodies = HashMap::default();
        let reference = |t: &Ty| {
            matches!(
                t,
                Ty::Primitive(kind::OBJECT | kind::STRING)
                    | Ty::Def {
                        value_type: false,
                        ..
                    }
                    | Ty::GenericInst {
                        value_type: false,
                        ..
                    }
                    | Ty::SzArray(_)
                    | Ty::Array(..)
            )
        };
        // The placeholder types fully shared code is compiled for.
        let placeholders: HashSet<u32> = (0..metadata.type_count())
            .filter(|&t| {
                metadata.type_def(t).is_some_and(|d| {
                    d.namespace == "Unity.IL2CPP.Metadata"
                        && d.name.starts_with("__Il2CppFullySharedGeneric")
                })
            })
            .collect();
        let shared_enums = (0..metadata.type_count())
            .filter_map(|t| {
                let d = metadata.type_def(t)?;
                let known = d.namespace == "System"
                    && matches!(
                        d.name,
                        "ByteEnum"
                            | "SByteEnum"
                            | "Int16Enum"
                            | "UInt16Enum"
                            | "Int32Enum"
                            | "UInt32Enum"
                            | "Int64Enum"
                            | "UInt64Enum"
                    );
                match registration.ty(if known { d.element_type } else { return None }) {
                    Ty::Primitive(k) => Some((k, t)),
                    _ => None,
                }
            })
            .collect();
        let mut fully_shared = HashSet::default();
        let mut fully_shared_specs = HashMap::default();
        let mut fully_shared_bodies: HashMap<u32, u64> = HashMap::default();
        let mut class_method_code = HashMap::default();
        let mut instance_code = HashMap::default();
        let mut generic_class_method_rep: HashMap<u32, (Vec<Ty>, u64)> = HashMap::default();
        let mut rep_non_shared: HashSet<u32> = HashSet::default();
        for (spec, raw) in registration.generic_method_bodies_raw() {
            let address = if image.is_32bit() { raw & !1 } else { raw };
            if image.is_thumb(raw) {
                thumb_addrs.insert(address);
            }
            specs.entry(address).or_default().push(spec);
            if let Some(s) = registration.method_spec(spec)
                && s.class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| mentions(t, &placeholders))
            {
                fully_shared.insert(address);
                let lowest = fully_shared_bodies.entry(s.method).or_insert(address);
                *lowest = (*lowest).min(address);
                fully_shared_specs.entry((address, s.method)).or_insert(s);
            }
            if let Some(s) = registration.method_spec(spec)
                && !s.method_args.is_empty()
                && s.class_args.iter().chain(&s.method_args).all(reference)
                && !s
                    .class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| mentions(t, &placeholders))
            {
                shared_bodies.entry(s.method).or_insert(address);
            }
            if let Some(s) = registration.method_spec(spec)
                && s.method_args.is_empty()
                && !s.class_args.is_empty()
            {
                let has_placeholder = s.class_args.iter().any(|t| mentions(t, &placeholders));
                if !has_placeholder && s.class_args.iter().all(reference) {
                    class_method_code.entry(s.method).or_insert(address);
                }
                if !has_placeholder {
                    if rep_non_shared.insert(s.method) {
                        generic_class_method_rep.insert(s.method, (s.class_args.clone(), address));
                    }
                } else {
                    generic_class_method_rep
                        .entry(s.method)
                        .or_insert_with(|| (s.class_args.clone(), address));
                }
                instance_code
                    .entry((s.method, s.class_args))
                    .or_insert(address);
            }
        }
        let mut starts: BTreeSet<u64> = methods.keys().chain(specs.keys()).copied().collect();
        let mut internals = HashMap::default();
        let exports: &[(&str, Helper)] = &[
            ("il2cpp_object_new", Helper::ObjectNew),
            ("il2cpp_value_box", Helper::Box),
            ("il2cpp_object_unbox", Helper::Unbox),
            ("il2cpp_array_new_specific", Helper::NewArray),
            ("il2cpp_runtime_class_init", Helper::ClassInit),
            ("il2cpp_raise_exception", Helper::Raise),
            ("il2cpp_gc_wbarrier_set_field", Helper::WriteBarrier),
            ("il2cpp_class_is_assignable_from", Helper::IsAssignableFrom),
            ("__cxa_begin_catch", Helper::CxaBeginCatch),
            ("__cxa_end_catch", Helper::CxaEndCatch),
            ("__cxa_allocate_exception", Helper::CxaAllocateException),
            ("__cxa_throw", Helper::CxaThrow),
            ("__cxa_rethrow", Helper::CxaRethrow),
            ("_Unwind_Resume", Helper::UnwindResume),
            ("_ZSt9terminatev", Helper::Terminate),
            ("abort", Helper::Abort),
            ("__stack_chk_fail", Helper::Abort),
            ("memcpy", Helper::Memcpy),
            ("memset", Helper::Memset),
            ("memmove", Helper::Memmove),
        ];
        let runtime_symbols = image.dynamic_symbols();
        for &(name, address) in &runtime_symbols {
            starts.insert(address);
            if let Some((_, helper)) = exports.iter().find(|(n, _)| *n == name) {
                internals.insert(address, *helper);
            }
        }
        let mut plt_helpers = HashMap::default();
        for (name, address) in image.plt_symbols() {
            starts.insert(address);
            if let Some(math) = MathFn::from_symbol(name) {
                plt_helpers.insert(address, Helper::Libm(math));
            } else if let Some((_, helper)) = exports.iter().find(|(n, _)| *n == name) {
                plt_helpers.insert(address, *helper);
            }
        }
        let method_addresses = methods
            .iter()
            .flat_map(|(&a, ms)| ms.iter().map(move |&m| (m, a)))
            .collect();
        let arch: &'static dyn Arch = if image.is_32bit() { &Arm32 } else { &Arm64 };
        let mut runtime = Self {
            image,
            metadata,
            registration,
            arch,
            layouts: super::layout::Layouts::new(metadata, registration),
            method_addresses,
            shared_bodies,
            methods,
            specs,
            class_method_code,
            instance_code,
            shared_enums,
            generic_class_method_rep,
            fully_shared,
            placeholders,
            fully_shared_specs,
            fully_shared_bodies,
            starts: starts.into_iter().collect(),
            thumb_addrs,
            internals: HashMap::default(),
            helpers: RefCell::new(HashMap::default()),
            assignable: None,
            raise: None,
            write_barrier: None,
            cas8: None,
            defaults: None,
            extra_usages: Self::find_extra_v24_usages(image, metadata, registration),
            noreturn: RefCell::new(HashMap::default()),
            terminate_role: std::cell::OnceCell::new(),
            library: RefCell::new(HashMap::default()),
            inline_index: std::cell::OnceCell::new(),
            inline_cache: RefCell::new(HashMap::default()),
        };
        // The internal function each export wraps.
        let mut resolved = plt_helpers;
        for (&export, &helper) in &internals {
            let inner = if helper == Helper::WriteBarrier {
                runtime.arch.barrier(runtime.image, export)
            } else {
                runtime.unwrap(export)
            };
            resolved.insert(inner, helper);
        }
        if let Some(&(_, a)) = runtime_symbols
            .iter()
            .find(|(n, _)| *n == "il2cpp_object_get_virtual_method")
        {
            let vstart = runtime.unwrap(a);
            if let Some(gvm) = runtime.arch.generic_virtual_method(runtime.image, vstart) {
                resolved.insert(gvm, Helper::GetGenericVirtualMethod);
                resolved.insert(runtime.unwrap(gvm), Helper::GetGenericVirtualMethod);
                if let Err(pos) = runtime.starts.binary_search(&gvm) {
                    runtime.starts.insert(pos, gvm);
                }
            }
            if let Some(slow) = runtime.arch.interface_slow_path(runtime.image, vstart) {
                resolved.insert(slow, Helper::InterfaceInvokeSlowPath);
                resolved.insert(runtime.unwrap(slow), Helper::InterfaceInvokeSlowPath);
                if let Err(pos) = runtime.starts.binary_search(&slow) {
                    runtime.starts.insert(pos, slow);
                }
            }
        }
        runtime.internals = resolved;
        runtime.defaults = runtime_symbols
            .iter()
            .find(|(n, _)| *n == "il2cpp_get_corlib")
            .and_then(|&(_, a)| runtime.global_read(runtime.unwrap(a)));
        runtime.assignable = runtime_symbols
            .iter()
            .find(|(n, _)| *n == "il2cpp_class_is_assignable_from")
            .map(|&(_, a)| runtime.unwrap(a));
        runtime.raise = runtime_symbols
            .iter()
            .find(|(n, _)| *n == "il2cpp_raise_exception")
            .map(|&(_, a)| runtime.unwrap(a));
        runtime.write_barrier = runtime_symbols
            .iter()
            .find(|(n, _)| *n == "il2cpp_gc_wbarrier_set_field")
            .map(|&(_, a)| runtime.arch.barrier(runtime.image, a));
        runtime.cas8 = runtime.find_cas8();
        runtime
    }

    /// Whether `ty` (after substituting a fully shared body's placeholder args)
    /// is passed/returned via a `void*` buffer under IL2CPP's full generic
    /// sharing ABI: a `__Il2CppFullySharedGeneric*` placeholder, or a
    /// generic value type whose size depends on one, because one of its
    /// instance fields is such a type (libil2cpp's
    /// `Type::HasVariableRuntimeSizeWhenFullyShared`). A struct of fixed
    /// size over a placeholder (`TaskAwaiter<T>`, a `Task<T>` reference)
    /// is passed and returned in registers like any other.
    pub fn is_fully_shared_type(&self, ty: &Ty) -> bool {
        self.variable_size(ty, 0)
    }

    fn variable_size(&self, ty: &Ty, depth: u32) -> bool {
        match ty {
            Ty::Def { def, .. } => self.placeholders.contains(def),
            Ty::GenericInst {
                def,
                value_type: true,
                args,
            } => {
                if self.placeholders.contains(def) {
                    return true;
                }
                if !args.iter().any(|a| self.mentions_placeholder(a)) {
                    return false;
                }
                // What cannot be read keeps the size variable, as every
                // instance over a placeholder was taken to be before.
                let Some(d) = self.metadata.type_def(*def) else {
                    return true;
                };
                if depth > 16 {
                    return true;
                }
                (0..u32::from(d.field_count)).any(|i| {
                    let Some(f) = self.metadata.field(d.field_start + i) else {
                        return true;
                    };
                    let use_ = self.registration.type_use(f.type_index);
                    use_.attrs & 0x10 == 0
                        && self.variable_size(&super::layout::subst(&use_.ty, args, &[]), depth + 1)
                })
            }
            _ => false,
        }
    }

    fn mentions_placeholder(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Def { def, .. } => self.placeholders.contains(def),
            Ty::GenericInst { def, args, .. } => {
                self.placeholders.contains(def) || args.iter().any(|a| self.mentions_placeholder(a))
            }
            Ty::SzArray(e) | Ty::Ptr(e) => self.mentions_placeholder(e),
            Ty::Array(e, _) => self.mentions_placeholder(e),
            _ => false,
        }
    }

    /// Matches an unregistered code address against canonical managed methods
    /// (for Clang-outlined `IL2CPP_MANAGED_FORCE_INLINE` copies).
    pub fn inline_copy(&self, target: u64) -> Option<super::inline_copies::InlineMatch> {
        if let Some(cached) = self.inline_cache.borrow().get(&target) {
            return cached.clone();
        }
        let index = self
            .inline_index
            .get_or_init(|| super::inline_copies::InlineCopyIndex::build(self));
        let found = index.lookup(self, target);
        self.inline_cache.borrow_mut().insert(target, found.clone());
        found
    }

    /// Canonical code that calls the same code and uses the same metadata
    /// as the unregistered code at `target` (Tier-2 candidates, see
    /// `outlined.rs`).
    pub fn inline_candidates(&self, target: u64) -> Vec<u64> {
        self.inline_index
            .get_or_init(|| super::inline_copies::InlineCopyIndex::build(self))
            .candidates(self, target)
    }

    /// Records a Tier-2 match of the code at `target`.
    pub fn set_inline_copy(&self, target: u64, found: super::inline_copies::InlineMatch) {
        self.inline_cache.borrow_mut().insert(target, Some(found));
    }

    fn effective_fully_shared_spec(
        &self,
        target: u64,
        method: u32,
    ) -> Option<&crate::registration::MethodSpec> {
        if let Some(bs) = self.fully_shared_specs.get(&(target, method)) {
            return Some(bs);
        }
        let canon = self
            .inline_cache
            .borrow()
            .get(&target)
            .and_then(|o| o.as_ref())
            .map(|m| m.canon)?;
        self.fully_shared_specs.get(&(canon, method))
    }

    /// Whether a call to `(target, method)` returns its result through an extra
    /// `void*` output buffer parameter immediately before `MethodInfo*`.
    pub fn fully_shared_ret(&self, target: u64, method: u32) -> bool {
        let Some(bs) = self.effective_fully_shared_spec(target, method) else {
            return false;
        };
        let Some(m) = self.metadata.method(method) else {
            return false;
        };
        let ret_ty = super::layout::subst(
            &self.registration.ty(m.return_type),
            &bs.class_args,
            &bs.method_args,
        );
        self.is_fully_shared_type(&ret_ty)
    }

    /// Whether metadata parameter `param_index` (0-based, excluding `this`) of
    /// `(target, method)` is passed by `void*` address under full generic sharing.
    pub fn fully_shared_param(&self, target: u64, method: u32, param_index: u32) -> bool {
        let Some(bs) = self.effective_fully_shared_spec(target, method) else {
            return false;
        };
        let Some(m) = self.metadata.method(method) else {
            return false;
        };
        let Some(p) = self.metadata.parameter(m.parameter_start + param_index) else {
            return false;
        };
        let u = self.registration.type_use(p.type_index);
        if u.by_ref {
            return false;
        }
        let p_ty = super::layout::subst(&u.ty, &bs.class_args, &bs.method_args);
        self.is_fully_shared_type(&p_ty)
    }

    /// The global a function returns the first word of: `adrp xN, page;
    /// add xN, xN, #lo; ldr x0, [xN]` or `adrp xN, page; ldr x0, [xN, #lo]`.
    fn global_read(&self, address: u64) -> Option<u64> {
        self.arch.global_read(self.image, address)
    }

    /// The base library class `il2cpp_defaults` keeps at `offset`, by its
    /// primitive kind: the table starts with the corlib image(s) (`corlib` +
    /// `corlib_gen` on v29+, or `corlib` alone on pre-v29), then
    /// object, byte, void, boolean, sbyte, short, ushort, int, uint,
    /// IntPtr, UIntPtr, long, ulong, float, double, char and string.
    pub fn default_class(&self, offset: i64) -> Option<u8> {
        const ORDER: [u8; 17] = [
            kind::OBJECT,
            kind::U1,
            kind::VOID,
            kind::BOOLEAN,
            kind::I1,
            kind::I2,
            kind::U2,
            kind::I4,
            kind::U4,
            kind::I,
            kind::U,
            kind::I8,
            kind::U8,
            kind::R4,
            kind::R8,
            kind::CHAR,
            kind::STRING,
        ];
        let p = self.image.pointer_size() as i64;
        let base = if self.metadata.version >= 29 {
            2 * p
        } else {
            p
        };
        if offset < base || offset % p != 0 {
            return None;
        }
        ORDER.get(((offset - base) / p) as usize).copied()
    }

    /// Whether the code at `address` is `Object::IsInst`: it returns a
    /// null object at once, reads the object's class, and asks
    /// `Class::IsAssignableFrom` (the function the exported
    /// `il2cpp_class_is_assignable_from` wraps) about it, near its start.
    fn is_isinst(&self, address: u64) -> bool {
        self.assignable
            .is_some_and(|a| self.arch.is_isinst(self.image, address, a))
    }

    /// What a getter whose whole code reads its result from the object or
    /// struct `x0` points to leaves in the argument registers: (float
    /// register, register number, offset, size) for each, sorted. It may
    /// `ldr` and `ldp` with an unsigned offset from `x0` (until `x0` is
    /// overwritten) and `mov` between integer registers, then `ret`.
    pub fn getter_loads(&self, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        self.arch.getter_loads(self.image, address)
    }

    /// The part of the object or struct `x0` points to that a getter whose
    /// whole code copies it to the caller's memory returns: (offset, size).
    pub fn getter_copies(&self, address: u64) -> Option<(i64, i64)> {
        self.arch.getter_copies(self.image, address, &|target| {
            matches!(self.helper(target), Some(Helper::Memcpy | Helper::Memmove))
        })
    }

    /// Follows thin wrappers: `b X`, or `str x30, [sp, #-16]!` with at
    /// most two plain instructions (argument setup) before `bl X`.
    pub(super) fn unwrap(&self, address: u64) -> u64 {
        self.arch.unwrap(self.image, address)
    }

    /// The helper a call to `target` reaches.
    pub fn helper(&self, target: u64) -> Option<Helper> {
        if let Some(&known) = self.helpers.borrow().get(&target) {
            return known;
        }
        let inner = self.unwrap(target);
        // A managed method that ends in a jump to a helper (a setter and
        // its write barrier) does more than the helper.
        let managed = self.methods.contains_key(&target) || self.specs.contains_key(&target);
        let found = self
            .internals
            .get(&inner)
            .filter(|_| !managed)
            .or_else(|| self.internals.get(&target))
            .copied()
            .or_else(|| {
                if managed || !self.readable(inner) {
                    return None;
                }
                if self.is_isinst(inner) {
                    Some(Helper::IsInst)
                } else if self
                    .arch
                    .is_metadata_init(self.image, inner, self.metadata.version < 27)
                {
                    if self.metadata.version < 27
                        || self.arch.is_void_metadata_init_wrapper(self.image, target)
                    {
                        Some(Helper::MetadataInit)
                    } else {
                        Some(Helper::MetadataInitInline)
                    }
                } else if self.arch.is_method_rgctx_init(self.image, inner) {
                    Some(Helper::MethodRgctxInit)
                } else if self
                    .raise
                    .is_some_and(|r| self.arch.is_class_init_return(self.image, inner, r))
                {
                    Some(Helper::ClassInitReturn)
                } else if self
                    .arch
                    .is_compare_exchange64(self.image, inner, self.cas8)
                {
                    Some(Helper::CompareExchange64)
                } else if self.arch.is_null_check(self.image, inner, &|callee| {
                    let mut visited = BTreeSet::new();
                    self.exception_name(callee, 0, &mut visited) == Some("NullReferenceException")
                }) {
                    Some(Helper::NullCheck)
                } else if self.arch.is_array_element_type_check(
                    self.image,
                    inner,
                    &|callee| self.is_isinst(self.unwrap(callee)),
                    &|callee| {
                        let mut visited = BTreeSet::new();
                        self.exception_name(callee, 0, &mut visited)
                            == Some("ArrayTypeMismatchException")
                    },
                ) {
                    Some(Helper::ArrayElementTypeCheck)
                } else if self.arch.is_array_set_at(
                    self.image,
                    inner,
                    &|callee| {
                        let unwrapped = self.unwrap(callee);
                        self.write_barrier == Some(unwrapped)
                            || self.internals.get(&unwrapped) == Some(&Helper::WriteBarrier)
                    },
                    &|callee| {
                        let mut visited = BTreeSet::new();
                        self.exception_name(callee, 0, &mut visited)
                            == Some("IndexOutOfRangeException")
                    },
                ) {
                    Some(Helper::ArraySetAt)
                } else if self.arch.is_memory_barrier(self.image, inner) {
                    Some(Helper::MemoryBarrier)
                } else if self.arch.is_field_address(self.image, inner) {
                    Some(Helper::FieldAddress)
                } else if self.arch.is_class_init_guard(self.image, inner, &|callee| {
                    let unwrapped = self.arch.unwrap(self.image, callee);
                    self.internals.get(&unwrapped) == Some(&Helper::ClassInit)
                }) {
                    Some(Helper::ClassInit)
                } else if self.is_cxa_raise(inner) {
                    Some(Helper::Raise)
                } else if self.arch.is_unwind_resume(self.image, inner, &|callee| {
                    let unwrapped = self.arch.unwrap(self.image, callee);
                    self.internals
                        .get(&unwrapped)
                        .or_else(|| self.internals.get(&callee))
                        == Some(&Helper::Abort)
                }) {
                    Some(Helper::UnwindResume)
                } else if self.arch.is_clang_terminate(
                    self.image,
                    inner,
                    &|callee| {
                        let unwrapped = self.arch.unwrap(self.image, callee);
                        self.internals
                            .get(&unwrapped)
                            .or_else(|| self.internals.get(&callee))
                            == Some(&Helper::CxaBeginCatch)
                    },
                    &|callee| {
                        let unwrapped = self.arch.unwrap(self.image, callee);
                        self.internals
                            .get(&unwrapped)
                            .or_else(|| self.internals.get(&callee))
                            == Some(&Helper::Terminate)
                    },
                ) {
                    Some(Helper::Terminate)
                } else {
                    None
                }
            })
            .or_else(|| {
                // Managed methods are never helpers.
                if self.methods.contains_key(&target) || self.specs.contains_key(&target) {
                    return None;
                }
                let mut visited = BTreeSet::new();
                self.exception_name(target, 0, &mut visited)
                    .map(Helper::RaiseNamed)
            });
        self.helpers.borrow_mut().insert(target, found);
        found
    }

    /// Whether `address` is `Exception::Rethrow` / `il2cpp_codegen_raise_exception`:
    /// a short noreturn helper (<= 16 instructions) that calls
    /// `__cxa_allocate_exception` and ends with `__cxa_throw`.
    fn is_cxa_raise(&self, address: u64) -> bool {
        let end = self
            .image
            .eh_info(address)
            .filter(|e| e.pc_begin == address && e.pc_end > address)
            .map_or(address + self.extent(address), |e| e.pc_end);
        let len = end.saturating_sub(address);
        if len < 16 || len > 64 || self.arch.leaves(self.image, address, end) {
            return false;
        }
        let Some(last) = self.arch.last_call(self.image, end) else {
            return false;
        };
        let last_inner = self.unwrap(last);
        if self
            .internals
            .get(&last_inner)
            .or_else(|| self.internals.get(&last))
            != Some(&Helper::CxaThrow)
        {
            return false;
        }
        let (targets, _) = self.arch.calls(self.image, address, end);
        targets.into_iter().any(|t| {
            let inner = self.unwrap(t);
            self.internals
                .get(&inner)
                .or_else(|| self.internals.get(&t))
                == Some(&Helper::CxaAllocateException)
        })
    }

    /// Whether the code at `address` is there to be read. What encrypted
    /// code looks like by chance says nothing of the function.
    fn readable(&self, address: u64) -> bool {
        let end = self.next_start(address).unwrap_or(address + 4);
        self.arch
            .readable(self.image, address, end.min(address + 128))
    }

    /// The runtime exception a raiser creates: a short call chain loads
    /// "System" and "<Name>Exception" into argument registers.
    fn exception_name(
        &self,
        address: u64,
        depth: usize,
        visited: &mut BTreeSet<u64>,
    ) -> Option<&'static str> {
        if depth > 3 || !visited.insert(address) || !self.readable(address) {
            return None;
        }
        let (strings, callees) = self.arch.raiser_scan(self.image, address);
        if strings.contains(&"System") {
            for name in NAMED_EXCEPTIONS {
                if strings.contains(name) {
                    return Some(name);
                }
            }
        }
        callees
            .into_iter()
            .find_map(|callee| self.exception_name(callee, depth + 1, visited))
    }

    /// Where `Il2CppClass` keeps its vtable: `il2cpp_object_get_virtual_method`
    /// indexes it as `klass + slot * 16 + offset`.
    pub fn vtable_offset(&self) -> Option<i64> {
        let (_, export) = self
            .image
            .dynamic_symbols()
            .into_iter()
            .find(|(n, _)| *n == "il2cpp_object_get_virtual_method")?;
        let start = self.unwrap(export);
        self.arch.vtable_offset(self.image, start)
    }

    /// The start of the function after `address`.
    pub fn next_start(&self, address: u64) -> Option<u64> {
        let at = self.starts.partition_point(|&s| s <= address);
        self.starts.get(at).copied()
    }

    /// Whether a call to `target` never returns: a raiser, or a function
    /// whose code ends with a call to one.
    pub fn is_noreturn(&self, target: u64) -> bool {
        self.noreturn_at(target, 0)
    }

    fn noreturn_at(&self, target: u64, depth: u32) -> bool {
        if let Some(&known) = self.noreturn.borrow().get(&target) {
            return known;
        }
        // Its code may be unreadable (PairIP encrypts the start of `.text`).
        if self.terminate_by_role() == Some(target) {
            self.noreturn.borrow_mut().insert(target, true);
            return true;
        }
        if depth > 4 {
            return false;
        }
        let result = match self.helper(target) {
            Some(
                Helper::Raise
                | Helper::RaiseNamed(_)
                | Helper::CxaThrow
                | Helper::CxaRethrow
                | Helper::UnwindResume
                | Helper::Terminate
                | Helper::Abort,
            ) => true,
            Some(_) => false,
            None => {
                // No way out of the code but through a raiser: no `ret`,
                // no tail branch or indirect jump out, and the last
                // instruction calls one.
                let end = self
                    .image
                    .eh_info(target)
                    .filter(|e| e.pc_begin == target && e.pc_end > target)
                    .map_or(target + self.extent(target), |e| e.pc_end);
                !self.arch.leaves(self.image, target, end)
                    && end >= target + 4
                    && self.arch.readable(self.image, target, end)
                    && self
                        .arch
                        .last_call(self.image, end)
                        .is_some_and(|callee| self.noreturn_at(callee, depth + 1))
            }
        };
        self.noreturn.borrow_mut().insert(target, result);
        result
    }

    /// Clang's `__clang_call_terminate(void*)` (`__cxa_begin_catch` then
    /// `std::terminate`, never returning), found without reading its code:
    /// clang calls it, and only it, as the first instruction of a terminate
    /// landing pad, whose action is a catch-all; a `catch (...)` pad calls
    /// `__cxa_begin_catch` itself. So it is the one non-`__cxa_begin_catch`
    /// function every catch-all landing pad that starts with a call calls,
    /// provided no other code calls or branches to it. (On a build whose code
    /// is readable, `is_clang_terminate` recognizes the same function.)
    pub fn terminate_by_role(&self) -> Option<u64> {
        *self.terminate_role.get_or_init(|| {
            let begin_catch = |callee: u64| {
                let unwrapped = self.arch.unwrap(self.image, callee);
                self.internals
                    .get(&unwrapped)
                    .or_else(|| self.internals.get(&callee))
                    == Some(&Helper::CxaBeginCatch)
            };
            let mut pads = BTreeSet::new();
            let mut callees = BTreeSet::new();
            for start in self.image.eh_function_starts() {
                let Some(info) = self.image.eh_info(start) else {
                    continue;
                };
                for site in info.sites.iter().filter(|s| s.catch_all) {
                    match self.arch.call_at(self.image, site.landing_pad) {
                        Some(callee) if !begin_catch(callee) => {
                            pads.insert(site.landing_pad);
                            callees.insert(callee);
                        }
                        _ => {}
                    }
                }
            }
            let mut callees = callees.into_iter();
            let (Some(terminate), None) = (callees.next(), callees.next()) else {
                return None;
            };
            // Every other call to it is in landing-pad code too: after a
            // catch-all landing pad of its own function (a terminate pad
            // that first runs a cleanup, such as `__cxa_guard_abort`).
            let in_pad = |site: u64| {
                pads.contains(&site)
                    || self.image.eh_info(site).is_some_and(|info| {
                        info.sites
                            .iter()
                            .any(|s| s.catch_all && s.landing_pad <= site && site < info.pc_end)
                    })
            };
            let only_from_pads = self
                .image
                .executable_segments()
                .into_iter()
                .all(|(address, _, size)| {
                    self.arch
                        .branches_to(self.image, address, address + size, terminate)
                        .into_iter()
                        .all(in_pad)
                });
            if std::env::var_os("FATHOM_TERMINATE_DEBUG").is_some() {
                eprintln!(
                    "terminate by role: {terminate:#x} from {} pads, only from pads {only_from_pads}, helper {:?}",
                    pads.len(),
                    self.helper(terminate)
                );
            }
            only_from_pads.then_some(terminate)
        })
    }

    /// The code method `method` of a generic class has for the instance with
    /// type arguments `class`: its own, or the one it shares with others.
    /// `None` when only code for any type at all is left to run it.
    pub fn instance_method_code(&self, method: u32, class: &[Ty]) -> Option<u64> {
        let code = |args: Vec<Ty>| self.instance_code.get(&(method, args)).copied();
        // References share the code of `object`, enums that of `Int32Enum`
        // and its like.
        let shared = |enums: bool| -> Vec<Ty> {
            class
                .iter()
                .map(|t| {
                    if super::translate::is_ref(t) {
                        return Ty::Primitive(kind::OBJECT);
                    }
                    let held = match t {
                        Ty::Def {
                            def,
                            value_type: true,
                        } if enums => self
                            .metadata
                            .type_def(*def)
                            .filter(|d| d.is_enum())
                            .map(|d| self.registration.ty(d.element_type)),
                        _ => None,
                    };
                    match held {
                        Some(Ty::Primitive(k)) => self.shared_enums.get(&k).map(|&def| Ty::Def {
                            def,
                            value_type: true,
                        }),
                        _ => None,
                    }
                    .unwrap_or_else(|| t.clone())
                })
                .collect()
        };
        code(class.to_vec())
            .or_else(|| code(shared(false)))
            .or_else(|| code(shared(true)))
            .or_else(|| {
                class
                    .iter()
                    .all(super::translate::is_ref)
                    .then(|| self.class_method_code.get(&method).copied())
                    .flatten()
            })
    }

    /// The extent of the function at `address`: up to the next known
    /// function start.
    pub fn extent(&self, address: u64) -> u64 {
        self.next_start(address)
            .map_or(4, |n| n - address)
            .min(512 * 1024)
    }

    /// Whether the function at normalized `address` is compiled in Thumb-2 mode.
    pub fn is_thumb(&self, address: u64) -> bool {
        self.thumb_addrs.contains(&address)
    }

    /// The call targets in the code of the function at `address`, with
    /// tail branches out of it: (targets, tail branch sites).
    pub fn calls(&self, address: u64) -> (Vec<u64>, Vec<u64>) {
        let end = address + self.extent(address);
        self.arch
            .calls_in_mode(self.image, address, end, self.is_thumb(address))
    }

    /// Recovers pre-v27 metadata usages whose destination index is at or above
    /// `Il2CppMetadataRegistration.metadataUsagesCount` (in Unity 2019 v24
    /// builds, `metadataUsagesCount` equals `metadataUsageListsCount` even when
    /// `metadataUsagePairs` references higher destination indices).
    fn find_extra_v24_usages(
        image: &Image,
        metadata: &Metadata,
        registration: &Registration,
    ) -> HashMap<u64, (u8, u32)> {
        let mut extra = HashMap::default();
        if metadata.version >= 27 {
            return extra;
        }
        let pairs = metadata.metadata_usage_pairs();
        let Some(max_dest) = pairs.iter().map(|&(d, _)| d).max() else {
            return extra;
        };
        let type_count = u64::from(metadata.type_count());
        if type_count == 0 {
            return extra;
        }
        let p = image.pointer_size();
        let mut usages_table = None;
        for at in image.words_equal(type_count) {
            if image.word_at(at + 2 * p) != Some(type_count) {
                continue;
            }
            let Some(usages_count) = image.word_at(at + 4 * p) else {
                continue;
            };
            if u64::from(max_dest) < usages_count {
                continue;
            }
            let Some(usages_ptr) = image.pointer(at + 5 * p) else {
                continue;
            };
            let verified = pairs
                .iter()
                .filter(|&&(d, _)| u64::from(d) < usages_count)
                .find_map(|&(d, enc)| {
                    let a = image.pointer(usages_ptr + p * u64::from(d))?;
                    (a != 0).then(|| (a, enc))
                })
                .is_some_and(|(a, enc)| {
                    registration.usage_at(a) == Some(metadata.decode_encoded_index(enc))
                });
            if verified {
                usages_table = Some((usages_ptr, usages_count));
                break;
            }
        }
        let Some((usages_ptr, usages_count)) = usages_table else {
            return extra;
        };
        for (dest, encoded_src) in pairs {
            if u64::from(dest) >= usages_count
                && let Some(addr) = image.pointer(usages_ptr + p * u64::from(dest))
                && addr != 0
                && registration.usage_at(addr).is_none()
            {
                extra.insert(addr, metadata.decode_encoded_index(encoded_src));
            }
        }
        extra
    }

    /// The usage a metadata usage variable at `global` holds before the
    /// runtime resolves it.
    pub fn usage(&self, global: u64) -> Option<Usage> {
        let (kind, index) = if self.metadata.version < 27 {
            self.registration
                .usage_at(global)
                .or_else(|| self.extra_usages.get(&global).copied())?
        } else {
            let raw = self.image.word_at(global)?;
            if raw & 1 == 0 || raw >> 32 != 0 {
                return None;
            }
            (((raw >> 29) & 7) as u8, ((raw & 0x1fff_fffe) >> 1) as u32)
        };
        Some(match kind {
            1 => Usage::Class(index),
            2 => Usage::Type(index),
            3 => Usage::Method(index),
            4 => {
                let (ty, field) = self.metadata.field_ref(index)?;
                Usage::Field(ty, field)
            }
            5 => Usage::String(index),
            6 => Usage::MethodSpec(index),
            _ => return None,
        })
    }

    /// The type definition index of base library type `System.<name>`.
    pub fn library_type(&self, name: &str) -> Option<u32> {
        (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .find(|&t| {
                self.metadata
                    .type_def(t)
                    .is_some_and(|d| d.namespace == "System" && d.name == name)
            })
    }

    /// The static method `name` of base library type `System.<ty>` that
    /// takes `params`.
    pub fn library_method(&self, ty: &str, name: &str, params: &[Ty]) -> Option<u32> {
        let key = (ty.to_string(), name.to_string(), params.to_vec());
        if let Some(&known) = self.library.borrow().get(&key) {
            return known;
        }
        let found = (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .filter_map(|t| self.metadata.type_def(t))
            .filter(|d| d.namespace == "System" && d.name == ty)
            .flat_map(|d| d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.metadata.method(mi).is_some_and(|m| {
                    m.name == name
                        && m.flags & 0x10 != 0
                        && m.flags & 7 == 6
                        && usize::from(m.parameter_count) == params.len()
                        && params.iter().enumerate().all(|(k, want)| {
                            self.metadata
                                .parameter(m.parameter_start + k as u32)
                                .is_some_and(|p| &self.registration.ty(p.type_index) == want)
                        })
                })
            });
        self.library.borrow_mut().insert(key, found);
        found
    }

    /// The public parameterless constructor of the base library's
    /// `System.<ty>`.
    pub fn library_ctor(&self, ty: &str) -> Option<u32> {
        (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .filter_map(|t| self.metadata.type_def(t))
            .filter(|d| d.namespace == "System" && d.name == ty)
            .flat_map(|d| d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.metadata.method(mi).is_some_and(|m| {
                    m.name == ".ctor"
                        && m.flags & 0x10 == 0
                        && m.flags & 7 == 6
                        && m.parameter_count == 0
                })
            })
    }

    /// Finds the outline `__aarch64_cas8_acq_rel` helper called by
    /// `System.Threading.Interlocked.CompareExchange`, when built with
    /// outline atomics.
    fn find_cas8(&self) -> Option<u64> {
        let obj = Ty::Primitive(kind::OBJECT);
        let i64_ty = Ty::Primitive(kind::I8);
        // Prefer the 4-ref internal icall `CompareExchange(ref object, ref object, ref object, ref object)`.
        let icall = (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .filter_map(|t| self.metadata.type_def(t))
            .filter(|d| d.namespace == "System.Threading" && d.name == "Interlocked")
            .flat_map(|d| d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.metadata.method(mi).is_some_and(|m| {
                    m.name == "CompareExchange"
                        && m.flags & 0x10 != 0
                        && m.generic_container == NONE
                        && m.parameter_count == 4
                        && (0..4u32).all(|k| {
                            self.metadata
                                .parameter(m.parameter_start + k)
                                .is_some_and(|p| {
                                    let u = self.registration.type_use(p.type_index);
                                    u.by_ref && u.ty == obj
                                })
                        })
                })
            });
        let candidate = icall.or_else(|| self.interlocked_compare_exchange(&i64_ty))?;
        let addr = *self.method_addresses.get(&candidate)?;
        let inner = self.unwrap(addr);
        self.arch.first_call(self.image, inner)
    }

    /// `System.Threading.Interlocked.CompareExchange(ref ty, ty, ty)`.
    pub fn interlocked_compare_exchange(&self, ty: &Ty) -> Option<u32> {
        (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .filter_map(|t| self.metadata.type_def(t))
            .filter(|d| d.namespace == "System.Threading" && d.name == "Interlocked")
            .flat_map(|d| d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.metadata.method(mi).is_some_and(|m| {
                    m.name == "CompareExchange"
                        && m.flags & 0x10 != 0
                        && m.flags & 7 == 6
                        && m.generic_container == NONE
                        && m.parameter_count == 3
                        && (0..3u32).all(|k| {
                            self.metadata
                                .parameter(m.parameter_start + k)
                                .is_some_and(|p| {
                                    let u = self.registration.type_use(p.type_index);
                                    u.by_ref == (k == 0) && &u.ty == ty
                                })
                        })
                })
            })
    }

    /// `System.Threading.Interlocked.CompareExchange<T>(ref T, T, T)`.
    pub fn interlocked_compare_exchange_generic(&self) -> Option<u32> {
        let mvar0 = Ty::MVar(0);
        (0..self.metadata.image_count())
            .filter_map(|i| self.metadata.image(i))
            .filter(|image| matches!(image.name, "mscorlib.dll" | "System.Private.CoreLib.dll"))
            .flat_map(|image| image.type_start..image.type_start + image.type_count)
            .filter_map(|t| self.metadata.type_def(t))
            .filter(|d| d.namespace == "System.Threading" && d.name == "Interlocked")
            .flat_map(|d| d.method_start..d.method_start + u32::from(d.method_count))
            .find(|&mi| {
                self.metadata.method(mi).is_some_and(|m| {
                    m.name == "CompareExchange"
                        && m.flags & 0x10 != 0
                        && m.flags & 7 == 6
                        && m.generic_container != NONE
                        && m.parameter_count == 3
                        && (0..3u32).all(|k| {
                            self.metadata
                                .parameter(m.parameter_start + k)
                                .is_some_and(|p| {
                                    let u = self.registration.type_use(p.type_index);
                                    u.by_ref == (k == 0) && u.ty == mvar0
                                })
                        })
                })
            })
    }

    /// The type a class usage stands for.
    pub fn class_type(&self, index: u32) -> Ty {
        self.registration.ty(index)
    }
}
