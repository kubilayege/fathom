//! What the code of an IL2CPP build calls and refers to: managed methods by
//! address, the runtime's helpers, and the metadata usage variables through
//! which compiled code reaches classes, methods, fields and string literals.
//!
//! Helpers are found without fingerprints of their code. The library
//! exports its embedding API (`il2cpp_object_new`, `il2cpp_value_box`, …),
//! and each export is a thin wrapper around the internal function the
//! generated code calls too, through wrappers of its own. Exception raisers
//! are found by the exception class name they look up.

use crate::image::Image;
use crate::metadata::{Metadata, NONE};
use crate::registration::{Registration, Ty, kind};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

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
}

/// What a metadata usage variable stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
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
    /// Code shared by every instance of a generic method, value types
    /// included (full generic sharing): it takes values of its type
    /// parameters by address, not the way the instance's signature says.
    pub fully_shared: HashSet<u64>,
    /// Every known function start, sorted.
    starts: Vec<u64>,
    internals: HashMap<u64, Helper>,
    helpers: RefCell<HashMap<u64, Option<Helper>>>,
    /// The internal `Class::IsAssignableFrom` that
    /// `il2cpp_class_is_assignable_from` wraps.
    assignable: Option<u64>,
    /// The address of `il2cpp_defaults`, the runtime's table of the base
    /// library's classes.
    pub defaults: Option<u64>,
    noreturn: RefCell<HashMap<u64, bool>>,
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

/// The target of `b imm26` or `bl imm26`.
fn branch_target(word: u32, at: u64) -> u64 {
    let offset = ((word & 0x03ff_ffff) as i64) << 38 >> 36;
    at.wrapping_add_signed(offset)
}

fn is_b(word: u32) -> bool {
    word & 0xfc00_0000 == 0x1400_0000
}

fn is_bl(word: u32) -> bool {
    word & 0xfc00_0000 == 0x9400_0000
}

impl<'a> Runtime<'a> {
    pub fn new(
        image: &'a Image<'a>,
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
    ) -> Self {
        let mut methods: HashMap<u64, Vec<u32>> = HashMap::new();
        let mut owner_image = vec![NONE; metadata.type_count() as usize];
        for i in 0..metadata.image_count() {
            if let Some(info) = metadata.image(i) {
                for t in info.type_start..info.type_start + info.type_count {
                    owner_image[t as usize] = i;
                }
            }
        }
        for t in 0..metadata.type_count() {
            let Some(def) = metadata.type_def(t) else {
                continue;
            };
            let Some(image_name) = metadata.image(owner_image[t as usize]).map(|i| i.name) else {
                continue;
            };
            for m in def.method_start..def.method_start + u32::from(def.method_count) {
                if let Some(method) = metadata.method(m)
                    && let Some(address) = registration.method_pointer(image_name, method.token)
                {
                    methods.entry(address).or_default().push(m);
                }
            }
        }
        let mut specs: HashMap<u64, Vec<u32>> = HashMap::new();
        let mut shared_bodies = HashMap::new();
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
        let mut fully_shared = HashSet::new();
        let mut class_method_code = HashMap::new();
        let mut instance_code = HashMap::new();
        for (spec, address) in registration.generic_method_bodies() {
            specs.entry(address).or_default().push(spec);
            if let Some(s) = registration.method_spec(spec)
                && s.class_args
                    .iter()
                    .chain(&s.method_args)
                    .any(|t| mentions(t, &placeholders))
            {
                fully_shared.insert(address);
            }
            if let Some(s) = registration.method_spec(spec)
                && s.class_args.is_empty()
                && !s.method_args.is_empty()
                && s.method_args.iter().all(reference)
            {
                shared_bodies.entry(s.method).or_insert(address);
            }
            if let Some(s) = registration.method_spec(spec)
                && s.method_args.is_empty()
                && !s.class_args.is_empty()
            {
                if s.class_args.iter().all(reference) {
                    class_method_code.entry(s.method).or_insert(address);
                }
                instance_code
                    .entry((s.method, s.class_args))
                    .or_insert(address);
            }
        }
        let mut starts: BTreeSet<u64> = methods.keys().chain(specs.keys()).copied().collect();
        let mut internals = HashMap::new();
        let exports: &[(&str, Helper)] = &[
            ("il2cpp_object_new", Helper::ObjectNew),
            ("il2cpp_value_box", Helper::Box),
            ("il2cpp_object_unbox", Helper::Unbox),
            ("il2cpp_array_new_specific", Helper::NewArray),
            ("il2cpp_runtime_class_init", Helper::ClassInit),
            ("il2cpp_raise_exception", Helper::Raise),
            ("il2cpp_gc_wbarrier_set_field", Helper::WriteBarrier),
        ];
        let runtime_symbols = image.dynamic_symbols();
        for &(name, address) in &runtime_symbols {
            starts.insert(address);
            if let Some((_, helper)) = exports.iter().find(|(n, _)| *n == name) {
                internals.insert(address, *helper);
            }
        }
        let method_addresses = methods
            .iter()
            .flat_map(|(&a, ms)| ms.iter().map(move |&m| (m, a)))
            .collect();
        let mut runtime = Self {
            image,
            metadata,
            registration,
            layouts: super::layout::Layouts::new(metadata, registration),
            method_addresses,
            shared_bodies,
            methods,
            specs,
            class_method_code,
            instance_code,
            fully_shared,
            starts: starts.into_iter().collect(),
            internals: HashMap::new(),
            helpers: RefCell::new(HashMap::new()),
            assignable: None,
            defaults: None,
            noreturn: RefCell::new(HashMap::new()),
        };
        // The internal function each export wraps.
        let mut resolved = HashMap::new();
        for (&export, &helper) in &internals {
            resolved.insert(runtime.unwrap(export), helper);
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
        runtime
    }

    /// The global a function returns the first word of: `adrp xN, page;
    /// add xN, xN, #lo; ldr x0, [xN]` or `adrp xN, page; ldr x0, [xN, #lo]`.
    fn global_read(&self, address: u64) -> Option<u64> {
        let adrp = self.word(address)?;
        if adrp & 0x9f00_0000 != 0x9000_0000 {
            return None;
        }
        let register = adrp & 0x1f;
        let imm = (((adrp >> 5) & 0x7_ffff) << 2) | ((adrp >> 29) & 3);
        let imm = ((imm << 11) as i32 >> 11) as i64;
        let page = (address & !0xfff).wrapping_add((imm << 12) as u64);
        let next = self.word(address + 4)?;
        let from = |w: u32| (w >> 5) & 0x1f;
        if next & 0xffc0_0000 == 0x9100_0000 && from(next) == register {
            let base = page + u64::from((next >> 10) & 0xfff);
            let load = self.word(address + 8)?;
            return (load & 0xffff_fc1f == 0xf940_0000 && from(load) == register).then_some(base);
        }
        if next & 0xffc0_001f == 0xf940_0000 && from(next) == register {
            return Some(page + u64::from((next >> 10) & 0xfff) * 8);
        }
        None
    }

    /// The base library class `il2cpp_defaults` keeps at `offset`, by its
    /// primitive kind: the table starts with the corlib images, then
    /// object, byte, void, boolean, sbyte, short, ushort, int, uint,
    /// IntPtr, UIntPtr, long, ulong, float, double, char and string.
    pub fn default_class(offset: i64) -> Option<u8> {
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
        if offset < 0x10 || offset % 8 != 0 {
            return None;
        }
        ORDER.get(((offset - 0x10) / 8) as usize).copied()
    }

    /// Whether the code at `address` is `Object::IsInst`: it returns a
    /// null object at once, reads the object's class, and asks
    /// `Class::IsAssignableFrom` (the function the exported
    /// `il2cpp_class_is_assignable_from` wraps) about it, near its start.
    fn is_isinst(&self, address: u64) -> bool {
        let Some(assignable) = self.assignable else {
            return false;
        };
        let (mut null_return, mut class_load, mut asks) = (false, false, false);
        for i in 0..12u64 {
            let at = address + 4 * i;
            let Some(word) = self.word(at) else { break };
            // cbz x0, ...
            if word & 0xff00_001f == 0xb400_0000 {
                null_return = true;
            }
            // ldr xN, [x0] / [x19] (the object kept in a callee-saved register)
            if word & 0xffff_fc00 == 0xf940_0000 && matches!((word >> 5) & 0x1f, 0 | 19 | 20 | 21) {
                class_load = true;
            }
            if word & 0xfc00_0000 == 0x9400_0000 {
                let offset = (((word & 0x03ff_ffff) << 6) as i32 >> 6) as i64 * 4;
                if at.wrapping_add(offset as u64) == assignable {
                    asks = true;
                    break;
                }
            }
            if word == 0xd65f_03c0 {
                // ret before asking
                break;
            }
        }
        null_return && class_load && asks
    }

    /// What a getter whose whole code reads its result from the object or
    /// struct `x0` points to leaves in the argument registers: (float
    /// register, register number, offset, size) for each, sorted. It may
    /// `ldr` and `ldp` with an unsigned offset from `x0` (until `x0` is
    /// overwritten) and `mov` between integer registers, then `ret`.
    pub fn getter_loads(&self, address: u64) -> Option<Vec<(bool, u32, i64, i32)>> {
        let mut regs: HashMap<(bool, u32), (i64, i32)> = HashMap::new();
        let mut base = true;
        for i in 0..6u64 {
            let word = self.word(address + 4 * i)?;
            if word == 0xd65f_03c0 {
                let mut out: Vec<(bool, u32, i64, i32)> = regs
                    .into_iter()
                    .filter(|&((_, r), _)| r < 8)
                    .map(|((f, r), (o, n))| (f, r, o, n))
                    .collect();
                out.sort_unstable();
                return (!out.is_empty()).then_some(out);
            }
            // mov xd, xm / mov wd, wm (orr with the zero register).
            if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
                let (d, m) = (word & 0x1f, (word >> 16) & 0x1f);
                let value = *regs.get(&(false, m))?;
                let wide = word >> 31 == 1;
                if !wide && value.1 > 4 {
                    return None;
                }
                regs.insert((false, d), value);
                if d == 0 {
                    base = false;
                }
                continue;
            }
            if (word >> 5) & 0x1f != 0 || !base {
                return None;
            }
            let rt = word & 0x1f;
            let imm = i64::from((word >> 10) & 0xfff);
            // LDR (immediate, unsigned offset), integer and SIMD&FP.
            let single = match word & 0xffc0_0000 {
                0xf940_0000 => Some((false, 8)),
                0xb940_0000 => Some((false, 4)),
                0x7940_0000 => Some((false, 2)),
                0x3940_0000 => Some((false, 1)),
                0xfd40_0000 => Some((true, 8)),
                0xbd40_0000 => Some((true, 4)),
                _ => None,
            };
            let loaded: Vec<(bool, u32, i64, i32)> = match single {
                Some((float, size)) => vec![(float, rt, imm * i64::from(size), size)],
                None => {
                    // LDP (signed offset): x, w, d and s pairs.
                    let (float, size) = match word & 0xffc0_0000 {
                        0xa940_0000 => (false, 8),
                        0x2940_0000 => (false, 4),
                        0x6d40_0000 => (true, 8),
                        0x2d40_0000 => (true, 4),
                        _ => return None,
                    };
                    let offset = (((word >> 15) & 0x7f) as i32) << 25 >> 25;
                    let offset = i64::from(offset) * i64::from(size);
                    let rt2 = (word >> 10) & 0x1f;
                    vec![
                        (float, rt, offset, size),
                        (float, rt2, offset + i64::from(size), size),
                    ]
                }
            };
            for (float, r, offset, size) in loaded {
                regs.insert((float, r), (offset, size));
                if !float && r == 0 {
                    base = false;
                }
            }
        }
        None
    }

    fn word(&self, address: u64) -> Option<u32> {
        self.image
            .is_code(address)
            .then(|| self.image.u32_at(address))
            .flatten()
    }

    /// Follows thin wrappers: `b X`, or `str x30, [sp, #-16]!` with at
    /// most two plain instructions (argument setup) before `bl X`.
    fn unwrap(&self, mut address: u64) -> u64 {
        'outer: for _ in 0..4 {
            let Some(first) = self.word(address) else {
                break;
            };
            if is_b(first) {
                address = branch_target(first, address);
                continue;
            }
            // `mov w1, w1; b X` and the like: argument fixes, then a jump.
            for k in 1..=2u64 {
                let Some(word) = self.word(address + 4 * k) else {
                    break;
                };
                if is_b(word) {
                    let plain = (0..k).all(|j| {
                        self.word(address + 4 * j).is_some_and(|w| {
                            w & 0x7c00_0000 != 0x1400_0000
                                && w & 0xfe00_0000 != 0xd600_0000
                                && w != 0xf81f_0ffe
                        })
                    });
                    if plain {
                        address = branch_target(word, address + 4 * k);
                        continue 'outer;
                    }
                    break;
                }
            }
            if first == 0xf81f_0ffe {
                for k in 1..=3u64 {
                    let at = address + 4 * k;
                    let Some(word) = self.word(at) else {
                        break 'outer;
                    };
                    if is_bl(word) {
                        address = branch_target(word, at);
                        continue 'outer;
                    }
                    // Any branch or return ends the wrapper shape.
                    if word & 0x7c00_0000 == 0x1400_0000 || word & 0xfe00_0000 == 0xd600_0000 {
                        break 'outer;
                    }
                }
            }
            break;
        }
        address
    }

    /// The helper a call to `target` reaches.
    pub fn helper(&self, target: u64) -> Option<Helper> {
        if let Some(&known) = self.helpers.borrow().get(&target) {
            return known;
        }
        let inner = self.unwrap(target);
        let found = self
            .internals
            .get(&inner)
            .or_else(|| self.internals.get(&target))
            .copied()
            .or_else(|| {
                let managed =
                    self.methods.contains_key(&target) || self.specs.contains_key(&target);
                (!managed && self.is_isinst(inner)).then_some(Helper::IsInst)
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

    /// The runtime exception a raiser creates: a short call chain loads
    /// "System" and "<Name>Exception" into argument registers.
    fn exception_name(
        &self,
        address: u64,
        depth: usize,
        visited: &mut BTreeSet<u64>,
    ) -> Option<&'static str> {
        if depth > 3 || !visited.insert(address) {
            return None;
        }
        let mut pages = [None::<u64>; 32];
        let mut strings: Vec<&str> = Vec::new();
        let mut callees = Vec::new();
        for i in 0..16u64 {
            let at = address + 4 * i;
            let Some(word) = self.word(at) else { break };
            if word & 0x9f00_0000 == 0x9000_0000 {
                let rd = (word & 31) as usize;
                let imm = i64::from((((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3));
                let page = (imm << 43) >> 43;
                pages[rd] = (at & !0xfff).checked_add_signed(page * 4096);
            } else if word & 0xffc0_0000 == 0x9100_0000 {
                let rn = ((word >> 5) & 31) as usize;
                let imm = u64::from((word >> 10) & 0xfff);
                if let Some(base) = pages[rn]
                    && let Some(text) = self.image.c_string(base + imm)
                {
                    strings.push(text);
                }
            } else if is_bl(word) {
                callees.push(branch_target(word, at));
            } else if is_b(word) {
                callees.push(branch_target(word, at));
                break;
            } else if word & 0xffff_fc1f == 0xd65f_0000 {
                break;
            }
        }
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
        let mut previous = 0u32;
        let mut shifted = None;
        for i in 0..96u64 {
            let word = self.word(start + 4 * i)?;
            // add xd, xn, #imm after an index scaled by 16.
            if word & 0xffc0_0000 == 0x9100_0000 {
                let imm = i64::from((word >> 10) & 0xfff);
                let extended = previous & 0xffe0_0000 == 0x8b20_0000 && (previous >> 10) & 7 == 4;
                let plain = previous & 0xff20_0000 == 0x8b00_0000 && (previous >> 10) & 0x3f == 4;
                if extended {
                    return Some(imm);
                }
                if plain && shifted.is_none() {
                    // That one reads `.method`, 8 bytes in.
                    shifted = Some(imm - 8);
                }
            }
            previous = word;
        }
        shifted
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
        if depth > 4 {
            return false;
        }
        let result = match self.helper(target) {
            Some(Helper::Raise | Helper::RaiseNamed(_)) => true,
            Some(_) => false,
            None => {
                // No way out of the code but through a raiser: no `ret`,
                // no tail branch or indirect jump out, and the last
                // instruction calls one.
                let end = target + self.extent(target);
                let mut leaves = false;
                let mut at = target;
                while at < end && !leaves {
                    if let Some(w) = self.word(at) {
                        leaves = w & 0xffff_fc1f == 0xd65f_0000
                            || w & 0xffff_fc1f == 0xd61f_0000
                            || (is_b(w) && !(target..end).contains(&branch_target(w, at)));
                    }
                    at += 4;
                }
                !leaves
                    && end >= target + 4
                    && self.word(end - 4).is_some_and(|w| {
                        is_bl(w) && self.noreturn_at(branch_target(w, end - 4), depth + 1)
                    })
            }
        };
        self.noreturn.borrow_mut().insert(target, result);
        result
    }

    /// The extent of the function at `address`: up to the next known
    /// function start.
    pub fn extent(&self, address: u64) -> u64 {
        self.next_start(address)
            .map_or(4, |n| n - address)
            .min(512 * 1024)
    }

    /// The call targets in the code of the function at `address`, with
    /// tail branches out of it: (targets, tail branch sites).
    pub fn calls(&self, address: u64) -> (Vec<u64>, Vec<u64>) {
        let end = address + self.extent(address);
        let mut targets = Vec::new();
        let mut tails = Vec::new();
        let mut at = address;
        while at < end {
            if let Some(word) = self.word(at) {
                if is_bl(word) {
                    targets.push(branch_target(word, at));
                } else if is_b(word) {
                    let target = branch_target(word, at);
                    if !(address..end).contains(&target) {
                        targets.push(target);
                        tails.push(at);
                    }
                } else if word & 0xffff_fc1f == 0xd61f_0000 && at > address {
                    // `br xN` after the frame is torn down: an indirect tail call.
                    let previous = self.word(at - 4).unwrap_or(0);
                    if previous & 0xffc0_0000 == 0xa8c0_0000 || previous == 0xf841_07fe {
                        tails.push(at);
                    }
                }
            }
            at += 4;
        }
        (targets, tails)
    }

    /// The usage a metadata usage variable at `global` holds before the
    /// runtime resolves it.
    pub fn usage(&self, global: u64) -> Option<Usage> {
        let raw = self.image.u64_at(global)?;
        if raw & 1 == 0 || raw >> 32 != 0 {
            return None;
        }
        let kind = (raw >> 29) & 7;
        let index = ((raw & 0x1fff_fffe) >> 1) as u32;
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

    /// The type a class usage stands for.
    pub fn class_type(&self, index: u32) -> Ty {
        self.registration.ty(index)
    }
}
