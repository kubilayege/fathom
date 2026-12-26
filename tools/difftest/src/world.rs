//! The memory both runs share: the runtime's structures for classes and
//! methods, and objects made up as inputs. Everything is made from a seed,
//! so a run can be repeated from the same state.

use fathom_il2cpp::Layout as Rows;
use fathom_il2cpp::lift::layout::{Layouts, subst};
use fathom_il2cpp::lift::runtime::{Runtime, Usage};
use fathom_il2cpp::metadata::{Metadata, NONE};
use fathom_il2cpp::registration::{Registration, Ty, TypeUse, kind};
use std::collections::{BTreeMap, HashMap};

pub const HEAP: u64 = 0x10_0000_0000;
const PERSIST_SIZE: u64 = 0x1000_0000;
pub const TEST: u64 = HEAP + PERSIST_SIZE;
const TEST_SIZE: u64 = 0x400_0000;
/// Where what the `k`th call returns is made.
pub const CALL_ARENA: u64 = 0x1_0000;
/// Above this many bytes of objects, new ones hold no others.
const CROWDED: u64 = 0x8000;
const CALLS_AT: u64 = TEST + 0x100_0000;
pub const ALLOC: u64 = TEST + TEST_SIZE;
const ALLOC_SIZE: u64 = 0x400_0000;
/// The interpreter's frames.
pub const FRAMES: u64 = ALLOC + ALLOC_SIZE;
const FRAMES_SIZE: u64 = 0x100_0000;
pub const HEAP_SIZE: u64 = PERSIST_SIZE + TEST_SIZE + ALLOC_SIZE + FRAMES_SIZE;
/// Addresses that stand for code the runtime would supply.
pub const MAGIC: u64 = 0x20_0000_0000;
pub const MAGIC_SIZE: u64 = 0x400_0000;
pub const RETURN: u64 = MAGIC;
pub const DELEGATE: u64 = MAGIC + 16;

/// `Il2CppClass` on 64-bit, metadata version 31 (Unity 2022.3 and 6000.0).
pub mod class {
    pub const ELEMENT: u64 = 0x40;
    pub const CAST: u64 = 0x48;
    pub const PARENT: u64 = 0x58;
    pub const KLASS: u64 = 0x78;
    pub const INTERFACE_OFFSETS: u64 = 0xb0;
    pub const STATIC_FIELDS: u64 = 0xb8;
    pub const HIERARCHY: u64 = 0xc8;
    pub const INSTANCE_SIZE: u64 = 0xf8;
    pub const VTABLE: u64 = 0x138;

    /// The fields whose place depends on the Unity version.
    #[derive(Clone, Copy, Debug)]
    pub struct Late {
        pub cctor_finished: u64,
        pub element_size: u64,
        pub vtable_count: u64,
        pub offsets_count: u64,
        pub depth: u64,
        pub rank: u64,
        pub bits: u64,
    }

    pub const NEW: Late = Late {
        cctor_finished: 0xe4,
        element_size: 0x104,
        vtable_count: 0x12a,
        offsets_count: 0x12e,
        depth: 0x130,
        rank: 0x132,
        bits: 0x135,
    };

    /// Without `stack_slot_size` and with `naturalAligment`.
    pub const OLD: Late = Late {
        cctor_finished: 0xe0,
        element_size: 0x100,
        vtable_count: 0x126,
        offsets_count: 0x12a,
        depth: 0x12c,
        rank: 0x12e,
        bits: 0x132,
    };
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Callee {
    pub method: u32,
    pub class_args: Vec<Ty>,
    pub method_args: Vec<Ty>,
}

pub struct Rng(pub u64);

impl Rng {
    pub fn new(parts: &[u64]) -> Self {
        let mut r = Rng(0x9e37_79b9_7f4a_7c15);
        for &p in parts {
            r.0 ^= p.wrapping_mul(0xff51_afd7_ed55_8ccd);
            r.next();
        }
        r
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Which bump allocator an object comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arena {
    Persist,
    Test,
}

/// Which class layout this build has: casts to a class read the depth of the
/// object's class (`ldrb w, [x, #depth]`).
fn class_layout(rt: &Runtime) -> class::Late {
    let reads = |depth: u64| 0x3940_0000 | (depth as u32) << 10;
    let (mut new, mut old) = (0, 0);
    for (at, _, size) in rt.image.executable_segments() {
        let Some(code) = rt.image.bytes(at, size) else {
            continue;
        };
        for w in code.chunks_exact(4) {
            let w = u32::from_le_bytes(w.try_into().expect("four")) & 0xffff_fc00;
            new += usize::from(w == reads(class::NEW.depth));
            old += usize::from(w == reads(class::OLD.depth));
        }
    }
    if old > new { class::OLD } else { class::NEW }
}

pub struct World<'a> {
    pub rt: Runtime<'a>,
    pub metadata: &'a Metadata<'a>,
    pub registration: &'a Registration<'a>,
    pub rows: &'a Rows,
    late: class::Late,
    pub heap: Vec<u8>,
    persist: u64,
    test: u64,
    alloc: u64,
    call: Option<u64>,
    /// Objects the tested code made: (address, size).
    pub allocated: Vec<(u64, u64)>,
    classes: HashMap<Ty, u64>,
    pub class_of: HashMap<u64, Ty>,
    vtables: HashMap<u64, Vec<Option<Callee>>>,
    methods: HashMap<Callee, u64>,
    pub method_of: HashMap<u64, Callee>,
    types: HashMap<Ty, u64>,
    fields: HashMap<(Ty, u32), u64>,
    pub field_of: HashMap<u64, (Ty, u32)>,
    strings: HashMap<Vec<u16>, u64>,
    /// Entry points of vtable slots: (class, slot).
    pub magic: Vec<(u64, u32)>,
    /// Old values of persistent bytes written since the last reset.
    undo: Vec<(u64, Vec<u8>)>,
    /// Words written since the last reset, with what they held before (for
    /// writes that went through `write`).
    pub touched: BTreeMap<u64, u64>,
    /// An instruction (method, IL offset) and whether it ran.
    pub watch: Option<(u32, u32)>,
    pub reached: bool,
    recording: bool,
    subclasses: HashMap<u32, Vec<u32>>,
    primitive_of: HashMap<u32, u8>,
    /// The call that throws instead of returning, and what.
    pub throws: Option<(usize, Ty)>,
    pub threw: bool,
    pub thrower: String,
    /// Names of runtime exceptions already given an object.
    named: Vec<String>,
    /// Clauses of the tested method whose handler ran.
    pub entered: std::collections::BTreeSet<usize>,
    pub landed: std::collections::BTreeSet<u64>,
    /// What of the tested body ran, on all seeds so far.
    pub cover: crate::aim::Cover,
    /// What the tested body's inputs are drawn from.
    pub aim: std::rc::Rc<crate::aim::Aim>,
    /// Whether some arrays are long.
    pub long: bool,
    /// Static fields as they were before this seed's.
    statics: Vec<(u64, Vec<u8>)>,
    pub fault: Option<String>,
}

fn align(n: u64, a: u64) -> u64 {
    n.div_ceil(a) * a
}

pub fn plain(ty: Ty) -> TypeUse {
    TypeUse {
        ty,
        by_ref: false,
        attrs: 0,
    }
}

impl<'a> World<'a> {
    pub fn new(
        rt: Runtime<'a>,
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
        rows: &'a Rows,
    ) -> Self {
        let mut subclasses: HashMap<u32, Vec<u32>> = HashMap::new();
        for t in 0..metadata.type_count() {
            let Some(d) = metadata.type_def(t) else {
                continue;
            };
            // Concrete classes that can stand for a base or an interface.
            if d.flags & 0xa0 != 0 || d.generic_container != NONE || d.is_value_type() {
                continue;
            }
            let mut add = |ty: Ty| {
                if let Ty::Def { def, .. } = ty {
                    let list = subclasses.entry(def).or_default();
                    if list.len() < 16 {
                        list.push(t);
                    }
                }
            };
            for i in 0..u32::from(d.interface_offsets_count) {
                if let Some((ty, _)) = metadata.interface_offset(d.interface_offsets_start + i) {
                    add(registration.ty(ty));
                }
            }
            let mut at = d.parent;
            for _ in 0..32 {
                if at == NONE {
                    break;
                }
                let ty = registration.ty(at);
                let next = rt
                    .layouts
                    .def_of(&ty)
                    .and_then(|p| metadata.type_def(p))
                    .map_or(NONE, |p| p.parent);
                add(ty);
                at = next;
            }
        }
        let mut primitive_of = HashMap::new();
        for (&k, &t) in &rows.primitives {
            primitive_of.insert(t, k);
        }
        let late = class_layout(&rt);
        Self {
            rt,
            late,
            metadata,
            registration,
            rows,
            heap: vec![0; HEAP_SIZE as usize],
            persist: HEAP + 64,
            test: TEST,
            alloc: ALLOC,
            call: None,
            throws: None,
            threw: false,
            thrower: String::new(),
            named: Vec::new(),
            entered: Default::default(),
            landed: Default::default(),
            cover: Default::default(),
            aim: Default::default(),
            long: false,
            statics: Vec::new(),
            allocated: Vec::new(),
            classes: HashMap::new(),
            class_of: HashMap::new(),
            vtables: HashMap::new(),
            methods: HashMap::new(),
            method_of: HashMap::new(),
            types: HashMap::new(),
            fields: HashMap::new(),
            field_of: HashMap::new(),
            strings: HashMap::new(),
            magic: vec![(0, 0); 2],
            undo: Vec::new(),
            touched: BTreeMap::new(),
            watch: None,
            reached: false,
            recording: false,
            subclasses,
            primitive_of,
            fault: None,
        }
    }

    pub fn layouts(&self) -> &Layouts<'a> {
        &self.rt.layouts
    }

    // Memory.

    fn at(&self, address: u64, size: u64) -> Option<usize> {
        let o = address.checked_sub(HEAP)?;
        (o.checked_add(size)? <= HEAP_SIZE).then_some(o as usize)
    }

    pub fn read(&self, address: u64, size: u64) -> Option<&[u8]> {
        let o = self.at(address, size)?;
        Some(&self.heap[o..o + size as usize])
    }

    pub fn word(&self, address: u64) -> u64 {
        self.read(address, 8)
            .map_or(0, |b| u64::from_le_bytes(b.try_into().expect("8")))
    }

    pub fn word32(&self, address: u64) -> u32 {
        self.read(address, 4)
            .map_or(0, |b| u32::from_le_bytes(b.try_into().expect("4")))
    }

    /// Writes as the tested code does: noted, and undone at the next reset.
    pub fn write(&mut self, address: u64, bytes: &[u8]) -> bool {
        self.note(address, bytes.len() as u64);
        self.put(address, bytes)
    }

    /// Notes that `address` is about to be written.
    pub fn note(&mut self, address: u64, size: u64) {
        if !self.recording || size == 0 {
            return;
        }
        if (HEAP..TEST).contains(&address)
            && let Some(old) = self.read(address, size)
        {
            let old = old.to_vec();
            self.undo.push((address, old));
        }
        if (HEAP..FRAMES).contains(&address) {
            let mut w = address & !7;
            while w < address + size {
                let held = self.word(w);
                self.touched.entry(w).or_insert(held);
                w += 8;
            }
        }
    }

    /// Notes a write the emulator has already made, given what was there.
    pub fn note_done(&mut self, address: u64, old: Vec<u8>) {
        let size = old.len() as u64;
        if (HEAP..TEST).contains(&address) {
            self.undo.push((address, old));
        }
        if (HEAP..FRAMES).contains(&address) {
            let mut w = address & !7;
            while w < address + size {
                self.touched.entry(w).or_insert(0);
                w += 8;
            }
        }
    }

    fn put(&mut self, address: u64, bytes: &[u8]) -> bool {
        match self.at(address, bytes.len() as u64) {
            Some(o) => {
                self.heap[o..o + bytes.len()].copy_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    pub fn put_word32(&mut self, address: u64, v: u32) {
        self.write(address, &v.to_le_bytes());
    }

    fn put64(&mut self, address: u64, v: u64) {
        self.put(address, &v.to_le_bytes());
    }

    fn put32(&mut self, address: u64, v: u32) {
        self.put(address, &v.to_le_bytes());
    }

    fn put16(&mut self, address: u64, v: u16) {
        self.put(address, &v.to_le_bytes());
    }

    /// The persistent state as it was, and nothing else.
    pub fn reset(&mut self) {
        self.recording = false;
        for (a, old) in std::mem::take(&mut self.undo).into_iter().rev() {
            self.put(a, &old);
        }
        for (a, old) in std::mem::take(&mut self.statics).into_iter().rev() {
            self.put(a, &old);
        }
        self.touched.clear();
        self.allocated.clear();
        let base = (TEST - HEAP) as usize;
        let calls = (CALLS_AT - HEAP) as usize;
        let used = (self.test - HEAP) as usize;
        self.heap[base..used].fill(0);
        for k in 0..((TEST_SIZE - (CALLS_AT - TEST)) / CALL_ARENA) as usize {
            let at = calls + k * CALL_ARENA as usize;
            if self.heap[at..at + 16].iter().all(|&b| b == 0) {
                break;
            }
            self.heap[at..at + CALL_ARENA as usize].fill(0);
        }
        for n in 0..16 {
            let at = calls + (201 + n) * CALL_ARENA as usize;
            if self.heap[at..at + 16].iter().any(|&b| b != 0) {
                self.heap[at..at + CALL_ARENA as usize].fill(0);
            }
        }
        let (a, end) = ((ALLOC - HEAP) as usize, (self.alloc - HEAP) as usize);
        self.heap[a..end].fill(0);
        self.test = TEST;
        self.alloc = ALLOC;
        self.fault = None;
    }

    /// Gives the static fields the tested body names new values. The rest of
    /// the persistent state is made once, so on it a branch always goes one way.
    pub fn new_statics(&mut self, seed: u64) {
        for (n, (at, ty)) in self.aim.clone().statics.iter().enumerate() {
            let mut rng = Rng::new(&[seed, n as u64, 13]);
            let v = self.make(ty, 2, &mut rng, Arena::Test);
            if let Some(old) = self.read(*at, v.len() as u64).map(<[u8]>::to_vec) {
                self.statics.push((*at, old));
                self.put(*at, &v);
            }
        }
    }

    pub fn record(&mut self) {
        self.recording = true;
    }

    fn bump(&mut self, arena: Arena, size: u64) -> u64 {
        let size = align(size.max(8), 16);
        let at = match (arena, self.call) {
            (Arena::Persist, _) => &mut self.persist,
            (Arena::Test, Some(_)) => self.call.as_mut().expect("call arena"),
            (Arena::Test, None) => &mut self.test,
        };
        let a = *at;
        *at += size;
        let limit = match arena {
            Arena::Persist => TEST,
            Arena::Test => ALLOC,
        };
        if *at >= limit {
            self.fault = Some("out of memory for inputs".into());
            *at -= size;
        }
        a
    }

    /// The bytes of objects made so far for this seed, or for what one call
    /// of it returns.
    fn made(&self) -> u64 {
        match self.call {
            Some(at) => (at - CALLS_AT) % CALL_ARENA,
            None => self.test - TEST,
        }
    }

    /// Whether objects are made for what the `k`th call returns.
    pub fn enter_call(&mut self, k: Option<usize>) {
        self.call = k.map(|k| CALLS_AT + k as u64 * CALL_ARENA + 16);
        if let Some(c) = self.call {
            // Marks the arena as used, for `reset`.
            self.put64(c - 16, 1);
        }
        if k.is_some_and(|k| CALLS_AT + (k as u64 + 1) * CALL_ARENA > ALLOC) {
            self.fault = Some("too many calls".into());
            self.call = Some(CALLS_AT + 16);
        }
    }

    /// The exception the `k`th call throws: the same object in both runs.
    pub fn thrown(&mut self, k: usize, ty: &Ty, seed: u64) -> u64 {
        self.enter_call(Some(k));
        let mut rng = Rng::new(&[seed, k as u64, 77]);
        let o = self.object_of(ty, 2, &mut rng, Arena::Test);
        self.enter_call(None);
        o
    }

    /// What a method that only ever throws throws instead of returning.
    pub fn always_throws(&mut self, k: usize, callee: &Callee, seed: u64) -> Option<u64> {
        let owner = *self.rows.method_owner.get(callee.method as usize)?;
        if self.metadata.method(callee.method)?.name != "ThrowMinMaxException"
            || self.metadata.type_def(owner)?.name != "Math"
        {
            return None;
        }
        let ty = self.named_type("ArgumentException")?;
        Some(self.thrown(k, &ty, seed)).filter(|&o| o != 0)
    }

    pub fn raised_name(&self, p: u64) -> Option<&str> {
        let n = p.checked_sub(CALLS_AT + 201 * CALL_ARENA)? / CALL_ARENA;
        (n < 16).then_some(self.named.get(n as usize)?.as_str())
    }

    pub fn named_type(&self, name: &str) -> Option<Ty> {
        (0..self.metadata.type_count()).find_map(|t| {
            let d = self.metadata.type_def(t)?;
            (d.name == name && d.namespace.starts_with("System")).then_some(Ty::Def {
                def: t,
                value_type: false,
            })
        })
    }

    /// An object for an exception the runtime raises by name.
    pub fn raised(&mut self, name: &str, seed: u64) -> Option<u64> {
        let n = match self.named.iter().position(|x| x == name) {
            Some(n) => n,
            None => {
                self.named.push(name.into());
                self.named.len() - 1
            }
        };
        if n > 15 {
            return None;
        }
        let ty = self.named_type(name)?;
        Some(self.thrown(201 + n, &ty, seed)).filter(|&o| o != 0)
    }

    /// Memory for an object the tested code makes.
    pub fn allocate(&mut self, size: u64) -> u64 {
        let size = align(size.max(16), 16);
        if self.alloc + size >= FRAMES {
            self.fault = Some("out of memory".into());
            return ALLOC;
        }
        let a = self.alloc;
        self.alloc += size;
        self.allocated.push((a, size));
        a
    }

    // Classes.

    pub fn normal(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Def { def, .. } => match self.primitive_of.get(def) {
                Some(&k) => Ty::Primitive(k),
                None => Ty::Def {
                    def: *def,
                    value_type: self
                        .metadata
                        .type_def(*def)
                        .is_some_and(|d| d.is_value_type()),
                },
            },
            Ty::GenericInst { def, args, .. } => Ty::GenericInst {
                def: *def,
                value_type: self
                    .metadata
                    .type_def(*def)
                    .is_some_and(|d| d.is_value_type()),
                args: args.iter().map(|a| self.normal(a)).collect(),
            },
            Ty::SzArray(e) => Ty::SzArray(Box::new(self.normal(e))),
            Ty::Array(e, r) => Ty::Array(Box::new(self.normal(e)), *r),
            Ty::Ptr(e) => Ty::Ptr(Box::new(self.normal(e))),
            other => other.clone(),
        }
    }

    pub fn is_value(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Primitive(k) => !matches!(*k, kind::OBJECT | kind::STRING),
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => self
                .metadata
                .type_def(*def)
                .is_some_and(|d| d.is_value_type()),
            Ty::Ptr(_) | Ty::FnPtr => true,
            _ => false,
        }
    }

    pub fn size(&self, ty: &Ty) -> Option<u64> {
        self.layouts().size_align(ty).map(|(s, _)| u64::from(s))
    }

    pub fn def_and_args(&self, ty: &Ty) -> Option<(u32, Vec<Ty>)> {
        match ty {
            Ty::GenericInst { def, args, .. } => Some((*def, args.clone())),
            Ty::SzArray(_) | Ty::Array(..) => Some((
                *self.rows.by_name.get(&("System".into(), "Array".into()))?,
                Vec::new(),
            )),
            _ => Some((self.layouts().def_of(ty)?, Vec::new())),
        }
    }

    pub fn parent(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::SzArray(_) | Ty::Array(..) => {
                let def = *self.rows.by_name.get(&("System".into(), "Array".into()))?;
                Some(Ty::Def {
                    def,
                    value_type: false,
                })
            }
            _ => self.layouts().parent(ty).map(|p| self.normal(&p)),
        }
    }

    pub fn interfaces(&self, ty: &Ty) -> Vec<(Ty, u32)> {
        let Some((def, args)) = self.def_and_args(ty) else {
            return Vec::new();
        };
        let Some(d) = self.metadata.type_def(def) else {
            return Vec::new();
        };
        (0..u32::from(d.interface_offsets_count))
            .filter_map(|i| {
                let (t, o) = self
                    .metadata
                    .interface_offset(d.interface_offsets_start + i)?;
                Some((self.normal(&subst(&self.registration.ty(t), &args, &[])), o))
            })
            .collect()
    }

    pub fn is_delegate(&self, ty: &Ty) -> bool {
        self.parent(ty)
            .and_then(|p| self.layouts().def_of(&p))
            .and_then(|p| self.metadata.type_def(p))
            .is_some_and(|d| d.name == "MulticastDelegate")
    }

    pub fn is_interface(&self, ty: &Ty) -> bool {
        self.layouts()
            .def_of(ty)
            .and_then(|d| self.metadata.type_def(d))
            .is_some_and(|d| d.flags & 0x20 != 0)
    }

    /// Whether an object of class `from` is a `to`; None when not known.
    pub fn assignable(&self, from: &Ty, to: &Ty) -> Option<bool> {
        if from == to || *to == Ty::Primitive(kind::OBJECT) {
            return Some(true);
        }
        if let (Ty::SzArray(a), Ty::SzArray(b)) = (from, to) {
            if self.is_value(a) || self.is_value(b) {
                return (a == b).then_some(true);
            }
            return self.assignable(a, b);
        }
        if self.is_interface(to) {
            let all = self.interfaces(from);
            if all.iter().any(|(i, _)| i == to) {
                return Some(true);
            }
            // Variance, and arrays' generic interfaces.
            if matches!(to, Ty::GenericInst { .. })
                && (matches!(from, Ty::SzArray(_))
                    || all
                        .iter()
                        .any(|(i, _)| self.layouts().def_of(i) == self.layouts().def_of(to)))
            {
                return None;
            }
            return Some(false);
        }
        let mut at = from.clone();
        for _ in 0..32 {
            match self.parent(&at) {
                Some(p) if p == *to => return Some(true),
                Some(p) => at = p,
                None => return Some(false),
            }
        }
        None
    }

    fn vtable(&self, ty: &Ty) -> Vec<Option<Callee>> {
        let Some((def, args)) = self.def_and_args(ty) else {
            return Vec::new();
        };
        let Some(d) = self.metadata.type_def(def) else {
            return Vec::new();
        };
        (0..u32::from(d.vtable_count))
            .map(|i| {
                let e = self.metadata.vtable_method(d.vtable_start + i)?;
                let (k, index) = self.metadata.decode_encoded_index(e);
                match k {
                    3 => {
                        let owner = self.rows.method_owner.get(index as usize).copied()?;
                        // The base type that owns it gives the arguments.
                        let mut at = ty.clone();
                        let mut class_args = Vec::new();
                        for _ in 0..32 {
                            if self.def_and_args(&at).map(|a| a.0) == Some(owner) {
                                class_args = self.def_and_args(&at)?.1;
                                break;
                            }
                            at = self.parent(&at)?;
                        }
                        Some(Callee {
                            method: index,
                            class_args,
                            method_args: Vec::new(),
                        })
                    }
                    6 => {
                        let s = self.registration.method_spec(index)?;
                        let sub = |v: &[Ty]| {
                            v.iter()
                                .map(|t| self.normal(&subst(t, &args, &[])))
                                .collect()
                        };
                        Some(Callee {
                            method: s.method,
                            class_args: sub(&s.class_args),
                            method_args: sub(&s.method_args),
                        })
                    }
                    _ => None,
                }
            })
            .collect()
    }

    /// The method in slot `slot` of the class at `klass`.
    pub fn slot_method(&self, klass: u64, slot: u32) -> Option<Callee> {
        self.vtables.get(&klass)?.get(slot as usize)?.clone()
    }

    /// The vtable slot `method` has in the class at `klass`.
    pub fn slot_of(&self, klass: u64, callee: &Callee) -> Option<u32> {
        let m = self.metadata.method(callee.method)?;
        if m.slot == 0xffff {
            return None;
        }
        let owner = *self.rows.method_owner.get(callee.method as usize)?;
        let ty = self.class_of.get(&klass)?;
        if self.metadata.type_def(owner)?.flags & 0x20 == 0 {
            return Some(u32::from(m.slot));
        }
        let all = self.interfaces(ty);
        let of = |exact: bool| {
            all.iter()
                .find(|(i, _)| {
                    self.def_and_args(i)
                        .is_some_and(|(d, a)| d == owner && (!exact || a == callee.class_args))
                })
                .map(|(_, o)| o + u32::from(m.slot))
        };
        of(true).or_else(|| of(false))
    }

    /// The `Il2CppClass` of `ty`.
    pub fn class(&mut self, ty: &Ty) -> u64 {
        let ty = self.normal(ty);
        if let Some(&c) = self.classes.get(&ty) {
            return c;
        }
        let (outer, recording) = (self.call.take(), std::mem::take(&mut self.recording));
        let vtable = self.vtable(&ty);
        let c = self.bump(Arena::Persist, class::VTABLE + 16 * vtable.len() as u64);
        self.classes.insert(ty.clone(), c);
        self.class_of.insert(c, ty.clone());
        for slot in 0..vtable.len() as u32 {
            let code = MAGIC + 16 * self.magic.len() as u64;
            if code + 16 < MAGIC + MAGIC_SIZE {
                self.magic.push((c, slot));
            }
            self.put64(c + class::VTABLE + 16 * u64::from(slot), code);
            if let Some(m) = &vtable[slot as usize] {
                let info = self.method_info(&m.clone());
                self.put64(c + class::VTABLE + 16 * u64::from(slot) + 8, info);
            }
        }
        self.put16(c + self.late.vtable_count, vtable.len() as u16);
        self.vtables.insert(c, vtable);
        self.put64(c + class::KLASS, c);
        self.put64(c + class::CAST, c);
        let element = match &ty {
            Ty::SzArray(e) | Ty::Array(e, _) => {
                let size = self.size(e).unwrap_or(8);
                self.put32(c + self.late.element_size, size as u32);
                let rank = match &ty {
                    Ty::Array(_, r) => *r,
                    _ => 1,
                };
                self.put(c + self.late.rank, &[rank]);
                self.class(&e.clone())
            }
            _ => c,
        };
        self.put64(c + class::ELEMENT, element);
        self.put32(c + self.late.cctor_finished, 1);
        let def = self
            .def_and_args(&ty)
            .and_then(|(d, _)| self.metadata.type_def(d));
        let enumeration = def.is_some_and(|d| d.is_enum()) && !matches!(ty, Ty::SzArray(_));
        // initialized_and_no_error, initialized, enumtype; size_inited, is_vtable_initialized.
        self.put(
            c + self.late.bits,
            &[3 | if enumeration { 4 } else { 0 }, 1 | 32],
        );
        let size = match &ty {
            Ty::SzArray(_) | Ty::Array(..) => 32,
            _ => match self.layouts().of(&ty) {
                Some(l) if self.is_value(&ty) => u64::from(l.size) + 16,
                Some(l) => u64::from(l.size),
                None => self.size(&ty).unwrap_or(8) + 16,
            },
        };
        self.put32(c + class::INSTANCE_SIZE, size as u32);
        // Base types, from the root down.
        let mut chain = vec![ty.clone()];
        while let Some(p) = self.parent(chain.last().expect("one")) {
            if chain.len() > 40 {
                break;
            }
            chain.push(p);
        }
        chain.reverse();
        let table = self.bump(Arena::Persist, 8 * chain.len() as u64);
        for (i, t) in chain.iter().enumerate() {
            let k = self.class(t);
            self.put64(table + 8 * i as u64, k);
        }
        if chain.len() > 1 {
            let p = self.class(&chain[chain.len() - 2].clone());
            self.put64(c + class::PARENT, p);
        }
        self.put64(c + class::HIERARCHY, table);
        self.put(c + self.late.depth, &[chain.len() as u8]);
        let all = self.interfaces(&ty);
        let pairs = self.bump(Arena::Persist, 16 * all.len() as u64);
        for (i, (t, o)) in all.iter().enumerate() {
            let k = self.class(t);
            self.put64(pairs + 16 * i as u64, k);
            self.put32(pairs + 16 * i as u64 + 8, *o);
        }
        self.put64(c + class::INTERFACE_OFFSETS, pairs);
        self.put16(c + self.late.offsets_count, all.len() as u16);
        // Static fields: made up once, so every test sees the same.
        let def = match &ty {
            Ty::Def { def, .. } => Some(*def),
            Ty::Primitive(k) => self.rows.primitives.get(k).copied(),
            _ => None,
        };
        if let Some(def) = def
            && let Some(d) = self.metadata.type_def(def)
        {
            let size = self
                .registration
                .type_size(def)
                .map_or(0, |(_, _, s, _)| u64::from(s));
            let area = self.bump(Arena::Persist, size.max(16) + 16);
            self.put64(c + class::STATIC_FIELDS, area);
            let mut rng = Rng::new(&[7, u64::from(def)]);
            for i in 0..u32::from(d.field_count) {
                let Some(f) = self.metadata.field(d.field_start + i) else {
                    continue;
                };
                let use_ = self.registration.type_use(f.type_index);
                if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 {
                    continue;
                }
                let Some(o) = self.registration.field_offset(def, i) else {
                    continue;
                };
                if o < 0 || o as u64 >= size {
                    continue;
                }
                self.make_into(&use_.ty, area + o as u64, 1, &mut rng, Arena::Persist);
            }
        }
        self.recording = recording;
        self.call = outer;
        c
    }

    pub fn method_info(&mut self, callee: &Callee) -> u64 {
        let callee = Callee {
            method: callee.method,
            class_args: callee.class_args.iter().map(|t| self.normal(t)).collect(),
            method_args: callee.method_args.iter().map(|t| self.normal(t)).collect(),
        };
        if let Some(&m) = self.methods.get(&callee) {
            return m;
        }
        let (outer, recording) = (self.call.take(), std::mem::take(&mut self.recording));
        let p = self.bump(Arena::Persist, 0x58);
        self.methods.insert(callee.clone(), p);
        self.method_of.insert(p, callee.clone());
        let code = self
            .rt
            .method_addresses
            .get(&callee.method)
            .copied()
            .unwrap_or(0);
        let code = if code == 0 && !callee.method_args.is_empty() {
            let at = MAGIC + 16 * self.magic.len() as u64;
            self.magic.push((p, u32::MAX));
            at
        } else {
            code
        };
        self.put64(p, code);
        self.put64(p + 8, code);
        if let Some(d) = self.metadata.method(callee.method) {
            self.put16(p + 0x50, d.slot);
        }
        let owner = self.owner(&callee);
        if let Some(owner) = owner {
            let k = self.class(&owner);
            self.put64(p + 0x20, k);
        }
        self.recording = recording;
        self.call = outer;
        p
    }

    /// The type that declares `callee`, with its arguments.
    pub fn owner(&self, callee: &Callee) -> Option<Ty> {
        let def = *self.rows.method_owner.get(callee.method as usize)?;
        let value_type = self.metadata.type_def(def)?.is_value_type();
        Some(self.normal(&if callee.class_args.is_empty() {
            Ty::Def { def, value_type }
        } else {
            Ty::GenericInst {
                def,
                value_type,
                args: callee.class_args.clone(),
            }
        }))
    }

    /// An `Il2CppType` (nothing looks inside it).
    pub fn type_handle(&mut self, ty: &Ty) -> u64 {
        let ty = self.normal(ty);
        if let Some(&t) = self.types.get(&ty) {
            return t;
        }
        let p = self.bump(Arena::Persist, 16);
        self.types.insert(ty, p);
        p
    }

    pub fn field_handle(&mut self, owner: &Ty, field: u32) -> u64 {
        let key = (self.normal(owner), field);
        if let Some(&f) = self.fields.get(&key) {
            return f;
        }
        let p = self.bump(Arena::Persist, 32);
        self.fields.insert(key.clone(), p);
        self.field_of.insert(p, key);
        p
    }

    pub fn literal(&mut self, text: &[u16]) -> u64 {
        if let Some(&s) = self.strings.get(text) {
            return s;
        }
        let (outer, recording) = (self.call.take(), std::mem::take(&mut self.recording));
        let s = self.make_string(text, Arena::Persist);
        self.strings.insert(text.to_vec(), s);
        self.recording = recording;
        self.call = outer;
        s
    }

    fn make_string(&mut self, text: &[u16], arena: Arena) -> u64 {
        let k = self.class(&Ty::Primitive(kind::STRING));
        let s = self.bump(arena, 20 + 2 * text.len() as u64 + 2);
        self.put64(s, k);
        self.put32(s + 16, text.len() as u32);
        let bytes: Vec<u8> = text.iter().flat_map(|c| c.to_le_bytes()).collect();
        self.put(s + 20, &bytes);
        s
    }

    /// What a metadata usage variable holds once resolved.
    pub fn resolve(&mut self, usage: Usage) -> Option<u64> {
        Some(match usage {
            Usage::Class(i) => {
                let t = self.registration.ty(i);
                self.class(&t)
            }
            Usage::Type(i) => {
                let t = self.registration.ty(i);
                self.type_handle(&t)
            }
            Usage::Method(method) => self.method_info(&Callee {
                method,
                class_args: Vec::new(),
                method_args: Vec::new(),
            }),
            Usage::MethodSpec(i) => {
                let s = self.registration.method_spec(i)?;
                self.method_info(&Callee {
                    method: s.method,
                    class_args: s.class_args,
                    method_args: s.method_args,
                })
            }
            Usage::Field(t, f) => {
                let t = self.registration.ty(t);
                self.field_handle(&t, f)
            }
            Usage::String(i) => {
                let text: Vec<u16> = self.metadata.string_literal(i)?.encode_utf16().collect();
                self.literal(&text)
            }
        })
    }

    /// Memory of its own holding `bytes`.
    pub fn place(&mut self, bytes: &[u8]) -> u64 {
        let p = self.bump(Arena::Test, bytes.len() as u64);
        self.put(p, bytes);
        p
    }

    // Values.

    /// A value of `ty` written at `address`.
    pub fn make_into(&mut self, ty: &Ty, address: u64, depth: u32, rng: &mut Rng, arena: Arena) {
        let v = self.make(ty, depth, rng, arena);
        self.put(address, &v);
    }

    /// The bytes of a made up value of `ty`.
    pub fn make(&mut self, ty: &Ty, depth: u32, rng: &mut Rng, arena: Arena) -> Vec<u8> {
        let ty = self.normal(ty);
        let aim = self.aim.clone();
        let int = |rng: &mut Rng| -> i64 {
            // Next to a constant of the code, as often as not on it.
            if !aim.ints.is_empty() && rng.below(3) == 0 {
                let v = aim.ints[rng.below(aim.ints.len() as u64) as usize];
                return v.wrapping_add([0, 0, 1, -1][rng.below(4) as usize]);
            }
            match rng.below(12) {
                0..=6 => rng.below(5) as i64,
                7 => -1,
                8 => rng.below(100) as i64,
                9 => -(rng.below(50) as i64),
                10 => rng.below(4096) as i64,
                _ => rng.next() as i32 as i64,
            }
        };
        let float = |rng: &mut Rng| -> f64 {
            if rng.below(16) == 0 {
                return [f64::NAN, f64::NAN, f64::INFINITY, f64::NEG_INFINITY]
                    [rng.below(4) as usize];
            }
            if !aim.floats.is_empty() && rng.below(3) == 0 {
                let v = aim.floats[rng.below(aim.floats.len() as u64) as usize];
                return v + [0.0, 0.0, 0.125, -0.125][rng.below(4) as usize];
            }
            match rng.below(10) {
                0 | 1 => 0.0,
                2 => 1.0,
                3 => -1.0,
                4 => 0.5,
                5 => -0.25,
                6 => rng.below(1000) as f64 / 8.0,
                7 => -(rng.below(1000) as f64) / 16.0,
                8 => rng.below(1000) as f64 / 1000.0,
                _ => 1e6,
            }
        };
        match &ty {
            Ty::Primitive(k) => match *k {
                kind::BOOLEAN => vec![rng.below(2) as u8],
                kind::I1 | kind::U1 => vec![int(rng) as u8],
                kind::CHAR => (b"a0 Z_9.\n"[rng.below(8) as usize] as u16)
                    .to_le_bytes()
                    .to_vec(),
                kind::I2 | kind::U2 => (int(rng) as u16).to_le_bytes().to_vec(),
                kind::I4 | kind::U4 => (int(rng) as u32).to_le_bytes().to_vec(),
                // More than an int holds.
                kind::I8 | kind::U8 if rng.below(8) == 0 => {
                    let high = rng.below(1 << 20) << 32;
                    (int(rng) as u64 ^ high).to_le_bytes().to_vec()
                }
                kind::I8 | kind::U8 | kind::I | kind::U => (int(rng) as u64).to_le_bytes().to_vec(),
                kind::R4 => (float(rng) as f32).to_le_bytes().to_vec(),
                kind::R8 => float(rng).to_le_bytes().to_vec(),
                kind::VOID => Vec::new(),
                _ => self.object(&ty, depth, rng, arena).to_le_bytes().to_vec(),
            },
            Ty::Ptr(_) | Ty::FnPtr | Ty::Unknown => vec![0; 8],
            Ty::Def { def, .. } if self.metadata.type_def(*def).is_some_and(|d| d.is_enum()) => {
                let size = self.size(&ty).unwrap_or(4) as usize;
                let n = if !aim.ints.is_empty() && rng.below(3) == 0 {
                    aim.ints[rng.below(aim.ints.len() as u64) as usize] as u64
                } else {
                    rng.below(5)
                };
                let mut b = n.to_le_bytes().to_vec();
                b.truncate(size);
                b
            }
            _ if self.is_value(&ty) => {
                let size = self.size(&ty).unwrap_or(8) as usize;
                let mut out = vec![0u8; size];
                if let Some(l) = self.layouts().of(&ty) {
                    for (_, o, f) in &l.fields {
                        let v = self.make(f, depth, rng, arena);
                        let o = (*o as usize).wrapping_sub(16);
                        if o + v.len() <= size {
                            out[o..o + v.len()].copy_from_slice(&v);
                        }
                    }
                }
                out
            }
            _ => self.object(&ty, depth, rng, arena).to_le_bytes().to_vec(),
        }
    }

    /// An object that is a `ty`, or null.
    fn object(&mut self, ty: &Ty, depth: u32, rng: &mut Rng, arena: Arena) -> u64 {
        if depth == 0 || rng.below(9) == 0 {
            return 0;
        }
        self.object_of(ty, depth, rng, arena)
    }

    pub fn object_of(&mut self, ty: &Ty, depth: u32, rng: &mut Rng, arena: Arena) -> u64 {
        let ty = self.normal(ty);
        let mut depth = depth.saturating_sub(1);
        // Objects of objects grow fast, and most are never looked at.
        if matches!(arena, Arena::Test) && self.made() > CROWDED {
            depth = 0;
        }
        match &ty {
            Ty::Primitive(kind::STRING | kind::OBJECT) => {
                const TEXTS: [&str; 6] = ["", "a", "Level_12", "0.5", "x,y;z", "Hello world"];
                let t: Vec<u16> = TEXTS[rng.below(6) as usize].encode_utf16().collect();
                return self.make_string(&t, arena);
            }
            Ty::SzArray(e) => {
                let n = match self.long && depth > 0 && rng.below(3) == 0 {
                    true => 5 + rng.below(16),
                    false => rng.below(5),
                };
                return self.make_array(&ty, e, n, depth, rng, arena);
            }
            Ty::Array(..) => return 0,
            _ => {}
        }
        // A class that can have objects.
        let mut ty = ty.clone();
        if let Some((def, _)) = self.def_and_args(&ty)
            && self
                .metadata
                .type_def(def)
                .is_some_and(|d| d.flags & 0xa0 != 0)
        {
            match self.subclasses.get(&def) {
                Some(list) if matches!(ty, Ty::Def { .. }) => {
                    ty = Ty::Def {
                        def: list[rng.below(list.len() as u64) as usize],
                        value_type: false,
                    };
                }
                _ => return 0,
            }
        }
        let Some(l) = self.layouts().of(&ty) else {
            return 0;
        };
        let k = self.class(&ty);
        let o = self.bump(arena, u64::from(l.size));
        self.put64(o, k);
        if self.is_delegate(&ty) {
            self.put64(o + 0x18, DELEGATE);
            self.put64(o + 0x40, o);
            return o;
        }
        // Fields, the base types' too.
        let mut at = Some(ty.clone());
        for _ in 0..32 {
            let Some(t) = at else { break };
            if let Some(l) = self.layouts().of(&t) {
                for (_, offset, f) in &l.fields {
                    self.make_into(f, o + u64::from(*offset), depth, rng, arena);
                }
            }
            at = self.parent(&t);
        }
        self.settle(&ty, o, depth, rng, arena);
        o
    }

    fn make_array(
        &mut self,
        ty: &Ty,
        e: &Ty,
        n: u64,
        depth: u32,
        rng: &mut Rng,
        arena: Arena,
    ) -> u64 {
        let size = self.size(e).unwrap_or(8);
        let k = self.class(ty);
        let a = self.bump(arena, 32 + size * n);
        self.put64(a, k);
        self.put64(a + 24, n);
        for i in 0..n {
            self.make_into(e, a + 32 + size * i, depth, rng, arena);
        }
        a
    }

    /// Makes the base library's collections hold together.
    fn settle(&mut self, ty: &Ty, o: u64, depth: u32, rng: &mut Rng, arena: Arena) {
        let Some((def, args)) = self.def_and_args(ty) else {
            return;
        };
        let Some(d) = self.metadata.type_def(def) else {
            return;
        };
        if d.namespace != "System.Collections.Generic" {
            return;
        }
        let field = |w: &Self, name: &str| -> Option<u64> {
            let l = w.layouts().of(ty)?;
            l.fields.iter().find_map(|(i, offset, _)| {
                (w.metadata.field(d.field_start + i)?.name == name)
                    .then_some(o + u64::from(*offset))
            })
        };
        let array = |w: &Self, name: &str| -> Option<Ty> {
            let l = w.layouts().of(ty)?;
            l.fields.iter().find_map(|(i, _, t)| {
                (w.metadata.field(d.field_start + i)?.name == name).then(|| w.normal(t))
            })
        };
        match d.name {
            "List`1" | "Stack`1" | "Queue`1" => {
                let items = if d.name == "List`1" {
                    "_items"
                } else {
                    "_array"
                };
                let count = rng.below(4);
                if let (Some(at), Some(Ty::SzArray(e))) = (field(self, items), array(self, items)) {
                    let a = self.make_array(&Ty::SzArray(e.clone()), &e, 4, depth, rng, arena);
                    self.put64(at, a);
                }
                for (name, v) in [
                    ("_size", count),
                    ("_version", 3),
                    ("_head", 0),
                    ("_tail", count),
                ] {
                    if let Some(at) = field(self, name) {
                        self.put32(at, v as u32);
                    }
                }
            }
            "Dictionary`2" | "HashSet`1" => {
                let _ = args;
                for name in [
                    "_count",
                    "_freeList",
                    "_freeCount",
                    "_version",
                    "_lastIndex",
                    "count",
                    "freeCount",
                    "version",
                ] {
                    if let Some(at) = field(self, name) {
                        self.put32(at, 0);
                    }
                }
                for name in ["_buckets", "_entries", "_slots", "buckets", "entries"] {
                    if let Some(at) = field(self, name) {
                        self.put64(at, 0);
                    }
                }
            }
            _ => {}
        }
    }

    /// Where static field `field` (its number in the definition) of `owner` is.
    pub fn static_field(&mut self, owner: &Ty, field: u32) -> Option<u64> {
        let def = match self.normal(owner) {
            Ty::Def { def, .. } => def,
            Ty::Primitive(k) => *self.rows.primitives.get(&k)?,
            _ => return None,
        };
        let (_, _, size, _) = self.registration.type_size(def)?;
        let o = self.registration.field_offset(def, field)?;
        if o < 0 || o as u32 >= size {
            return None;
        }
        let k = self.class(owner);
        Some(self.word(k + class::STATIC_FIELDS) + o as u64)
    }
}
