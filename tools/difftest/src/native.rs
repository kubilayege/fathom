//! Runs a method's machine code. Calls to managed methods do not run:
//! each is recorded with its registers and answered with made up results.
//! The runtime's helpers are done here.

use crate::uc::{LR, SP, Uc, X29};
use crate::world::*;
use fathom_il2cpp::image::Image;
use fathom_il2cpp::lift::abi::{self, Pass};
use fathom_il2cpp::lift::ghidra::Slot;
use fathom_il2cpp::lift::runtime::{Helper, MathFn};
use fathom_il2cpp::lift::slot;
use fathom_il2cpp::registration::{Ty, TypeUse, kind};
use std::collections::{BTreeMap, HashMap};

const STACK: u64 = 0x30_0000_0000;
const STACK_SIZE: u64 = 0x10_0000;
const TLS: u64 = 0x38_0000_0000;
const PAGE: u64 = 0x4000;

/// What registers hold after a call that may have changed them.
const RUBBISH: u64 = 0xdead_0000_0000;
const FLOAT_RUBBISH: u128 = 0x7ff8_dead_7fc0_dead;

/// Whether an argument is what such a register was left with.
pub fn rubbish(value: &[u8]) -> bool {
    let float = FLOAT_RUBBISH.to_le_bytes();
    match value.len() {
        4 => value == &float[..4],
        8 => {
            let v = u64::from_le_bytes(value.try_into().expect("8"));
            v & !0x1f == RUBBISH || value == &float[..8]
        }
        _ => false,
    }
}

/// Where a call goes.
#[derive(Clone, Debug, PartialEq)]
pub enum Target {
    Direct(u64),
    Virtual {
        klass: u64,
        slot: u32,
    },
    Delegate(u64),
    /// Through a generic method's `MethodInfo`.
    Method(u64),
}

/// The registers and memory a call sees.
#[derive(Clone)]
pub struct Event {
    pub target: Target,
    pub callee: Option<Callee>,
    pub x: [u64; 9],
    pub q: [u128; 8],
    pub sp: u64,
    pub stack: Vec<u8>,
    pub state: BTreeMap<u64, u64>,
    /// The arguments themselves, when it was IL that made the call.
    pub args: Option<Vec<Vec<u8>>>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum End {
    Return,
    /// An exception object the code throws.
    Throw(u64),
    /// One the runtime makes.
    Raise(String),
    /// Followed only this far, and why.
    Cut(String),
}

pub struct Outcome {
    pub events: Vec<Event>,
    pub end: End,
    pub value: Vec<u8>,
    pub state: BTreeMap<u64, u64>,
    pub allocated: Vec<(u64, u64)>,
}

/// How a method is called: `this` and its parameters, with the types put in.
#[derive(Clone, Debug)]
pub struct Shape {
    /// Whether the first parameter is `this`.
    pub this: bool,
    pub params: Vec<TypeUse>,
    pub ret: TypeUse,
    /// Parameters that fully shared generic code takes by address, and
    /// whether it writes its result through a pointer after them all.
    pub addressed: Vec<bool>,
    pub result_addressed: bool,
}

impl Shape {
    /// The shape for a call of `method`'s code at `target`.
    pub fn at(mut self, w: &World, target: &Target, callee: &Callee) -> Self {
        let method = callee.method;
        let a = match target {
            Target::Direct(a) => *a,
            // `Invoke` in line: the way the code of its instance takes them.
            Target::Delegate(_) => {
                let code = w.rt.instance_method_code(method, &callee.class_args);
                match code.or_else(|| w.rt.fully_shared_bodies.get(&method).copied()) {
                    Some(a) => a,
                    None => return self,
                }
            }
            _ => return self,
        };
        if !w.rt.fully_shared.contains(&a) {
            return self;
        }
        let skip = usize::from(self.this);
        for i in skip..self.params.len() {
            // A reference is passed as it is.
            self.addressed[i] = w.is_value(&self.params[i].ty)
                && w.rt.fully_shared_param(a, method, (i - skip) as u32);
        }
        self.result_addressed = w.rt.fully_shared_ret(a, method);
        self
    }
}

pub struct Machine {
    pub uc: Uc,
    image: Vec<u8>,
    image_low: u64,
    stack: Vec<u8>,
    _tls: Vec<u8>,
    _magic: Vec<u8>,
    plt: HashMap<u64, String>,
    heap: *mut u8,
    /// Caught exceptions: where each one's wrapper is.
    caught: Vec<u64>,
    cells: u64,
    /// What the image's data held before this run wrote to it.
    undo: Vec<(u64, Vec<u8>)>,
}

pub fn shape(w: &World, c: &Callee) -> Option<Shape> {
    use fathom_il2cpp::lift::layout::subst;
    let m = w.metadata.method(c.method)?;
    let sub = |u: TypeUse| TypeUse {
        ty: w.normal(&subst(&u.ty, &c.class_args, &c.method_args)),
        ..u
    };
    let mut params = Vec::new();
    let this = m.flags & 0x10 == 0;
    if this {
        let owner = w.owner(c)?;
        params.push(TypeUse {
            by_ref: w.is_value(&owner),
            ty: owner,
            attrs: 0,
        });
    }
    for p in 0..u32::from(m.parameter_count) {
        let p = w.metadata.parameter(m.parameter_start + p)?;
        params.push(sub(w.registration.type_use(p.type_index)));
    }
    Some(Shape {
        this,
        addressed: vec![false; params.len()],
        result_addressed: false,
        params,
        ret: sub(w.registration.type_use(m.return_type)),
    })
}

fn slots(w: &World, s: &Shape) -> Vec<Slot> {
    s.params
        .iter()
        .zip(&s.addressed)
        .map(|(p, &a)| {
            if a {
                Slot::Pointer
            } else {
                slot(w.layouts(), p)
            }
        })
        .collect()
}

fn size_of(w: &World, u: &TypeUse) -> usize {
    if u.by_ref {
        8
    } else {
        w.size(&u.ty).unwrap_or(8) as usize
    }
}

/// The float members of a homogeneous aggregate: (offset, size).
fn members(s: &Slot, base: u32, out: &mut Vec<(usize, usize)>) {
    match s {
        Slot::Float(n) => out.push((base as usize, usize::from(*n))),
        Slot::Struct(_, fields, _) => {
            for (o, f) in fields {
                members(f, base + o, out);
            }
        }
        _ => {}
    }
}

impl Event {
    /// The integer register that holds argument `i` alone.
    pub fn register(w: &World, s: &Shape, i: usize) -> Option<u32> {
        let slots = slots(w, s);
        match (abi::assign(&slots)[i], abi::pass(&slots[i])) {
            (Some((false, r)), _) if s.addressed[i] || size_of(w, &s.params[i]) <= 8 => Some(r),
            (Some((false, r)), Pass::Indirect) => Some(r),
            _ => None,
        }
    }

    /// The bytes of each argument, read the way a method of shape `s` would.
    pub fn arguments(&self, w: &World, s: &Shape) -> Option<Vec<Vec<u8>>> {
        let slots = slots(w, s);
        let regs = abi::assign(&slots);
        let (stack, _) = abi::stack_offsets(&slots);
        slots
            .iter()
            .enumerate()
            .map(|(i, slot)| {
                let size = size_of(w, &s.params[i]);
                let addressed = s.addressed[i];
                let mut out = vec![0u8; size];
                match (regs[i], abi::pass(slot)) {
                    (Some((false, r)), p) if addressed || p == Pass::Indirect => {
                        out = self.memory(w, self.x[r as usize], size)?;
                    }
                    (Some((false, r)), _) => {
                        for (k, chunk) in out.chunks_mut(8).enumerate() {
                            let b = self.x.get(r as usize + k)?.to_le_bytes();
                            chunk.copy_from_slice(&b[..chunk.len()]);
                        }
                    }
                    (Some((true, r)), _) => {
                        let mut m = Vec::new();
                        members(slot, 0, &mut m);
                        for (k, (o, n)) in m.into_iter().enumerate() {
                            let b = self.q.get(r as usize + k)?.to_le_bytes();
                            out.get_mut(o..o + n)?.copy_from_slice(&b[..n]);
                        }
                    }
                    (None, p) => {
                        let (o, _) = stack[i]?;
                        if addressed || p == Pass::Indirect {
                            let b = self.stack.get(o as usize..o as usize + 8)?;
                            let a = u64::from_le_bytes(b.try_into().ok()?);
                            out = self.memory(w, a, size)?;
                        } else {
                            out = self.stack.get(o as usize..o as usize + size)?.to_vec();
                        }
                    }
                }
                Some(out)
            })
            .collect()
    }

    /// Memory as it was at the call.
    pub fn memory(&self, w: &World, address: u64, size: usize) -> Option<Vec<u8>> {
        if let Some(o) = address.checked_sub(self.sp)
            && o as usize + size <= self.stack.len()
        {
            return Some(self.stack[o as usize..o as usize + size].to_vec());
        }
        let mut out = Vec::with_capacity(size);
        w.read(address, size as u64)?;
        for a in address..address + size as u64 {
            let word = match self.state.get(&(a & !7)) {
                Some(&v) => v,
                None if a >= ALLOC => 0,
                // Not written there: what it held at the start.
                None => match w.touched.get(&(a & !7)) {
                    Some(&held) => held,
                    None => w.word(a & !7),
                },
            };
            out.push(word.to_le_bytes()[(a & 7) as usize]);
        }
        Some(out)
    }
}

/// Where values go when memory is written back: a `World` address or the
/// native stack.
impl Machine {
    pub fn new(w: &mut World, image: &Image) -> Result<Self, String> {
        let mut uc = Uc::new()?;
        let segments = image.segments();
        let low = 0u64;
        let mut high = segments.iter().map(|s| s.0 + s.2).max().unwrap_or(0);
        // What follows the last segment is zeroed data (`.bss`).
        high = (high + 0x400_0000).div_ceil(PAGE) * PAGE;
        let mut memory = vec![0u8; high as usize];
        let code = image.executable_segments();
        for &(address, _, size) in &segments {
            if let Some(b) = image.bytes(address, size) {
                memory[address as usize..(address + size) as usize].copy_from_slice(b);
            }
            if code
                .iter()
                .any(|c| c.0 < address + size && address < c.0 + c.2)
            {
                continue;
            }
            let mut a = address.div_ceil(8) * 8;
            while a + 8 <= address + size {
                if image.is_relocated(a) {
                    let v = image.pointer(a).unwrap_or(0);
                    memory[a as usize..a as usize + 8].copy_from_slice(&v.to_le_bytes());
                }
                a += 8;
            }
        }
        // `il2cpp_defaults` holds the base library's classes.
        if let Some(d) = w.rt.defaults {
            for o in (0..0x200).step_by(8) {
                if let Some(k) = w.rt.default_class(o) {
                    let c = w.class(&Ty::Primitive(k));
                    let a = (d as i64 + o) as usize;
                    memory[a..a + 8].copy_from_slice(&c.to_le_bytes());
                }
            }
        }
        let mut stack = vec![0u8; STACK_SIZE as usize];
        let mut tls = vec![0u8; PAGE as usize];
        let mut magic: Vec<u8> =
            std::iter::repeat_n(0xd65f_03c0u32.to_le_bytes(), MAGIC_SIZE as usize / 4)
                .flatten()
                .collect();
        uc.map(low, memory.as_mut_ptr(), high)?;
        uc.map(HEAP, w.heap.as_mut_ptr(), HEAP_SIZE)?;
        uc.map(STACK, stack.as_mut_ptr(), STACK_SIZE)?;
        uc.map(TLS, tls.as_mut_ptr(), PAGE)?;
        uc.map(MAGIC, magic.as_mut_ptr(), MAGIC_SIZE)?;
        uc.set_tls(TLS);
        uc.watch.0.kept = vec![
            (HEAP, w.heap.as_ptr(), HEAP_SIZE),
            (low, memory.as_ptr(), high),
        ];
        let plt = image
            .plt_symbols()
            .into_iter()
            .map(|(n, a)| (a, n.to_string()))
            .collect();
        Ok(Self {
            uc,
            image: memory,
            image_low: low,
            stack,
            _tls: tls,
            _magic: magic,
            plt,
            heap: w.heap.as_mut_ptr(),
            caught: Vec::new(),
            cells: 0,
            undo: Vec::new(),
        })
    }

    fn slice(&mut self, w: &mut World, address: u64, size: u64) -> Option<&mut [u8]> {
        debug_assert_eq!(self.heap, w.heap.as_mut_ptr());
        let (base, all): (u64, &mut Vec<u8>) = if address >= STACK && address < STACK + STACK_SIZE {
            (STACK, &mut self.stack)
        } else if address >= HEAP {
            (HEAP, unsafe { &mut *(&mut w.heap as *mut Vec<u8>) })
        } else {
            (self.image_low, &mut self.image)
        };
        let o = address.checked_sub(base)? as usize;
        all.get_mut(o..o.checked_add(size as usize)?)
    }

    fn load(&mut self, w: &mut World, address: u64, size: u64) -> Result<Vec<u8>, String> {
        self.slice(w, address, size)
            .map(|b| b.to_vec())
            .ok_or_else(|| format!("read of {address:#x}"))
    }

    fn load64(&mut self, w: &mut World, address: u64) -> Result<u64, String> {
        Ok(u64::from_le_bytes(
            self.load(w, address, 8)?.try_into().expect("8"),
        ))
    }

    fn store(&mut self, w: &mut World, address: u64, bytes: &[u8]) -> Result<(), String> {
        if address >= HEAP && address < HEAP + HEAP_SIZE {
            return if w.write(address, bytes) {
                Ok(())
            } else {
                Err("write out of memory".into())
            };
        }
        let size = bytes.len() as u64;
        self.remember(address, size);
        self.slice(w, address, size)
            .ok_or_else(|| format!("write to {address:#x}"))?
            .copy_from_slice(bytes);
        Ok(())
    }

    /// Keeps what image memory held before a write.
    fn remember(&mut self, address: u64, size: u64) {
        if address < self.image.len() as u64
            && let Some(old) = self
                .image
                .get(address as usize..address as usize + size as usize)
        {
            self.undo.push((address, old.to_vec()));
        }
    }

    fn state(w: &World) -> BTreeMap<u64, u64> {
        w.touched.keys().map(|&a| (a, w.word(a))).collect()
    }

    /// Takes in what the code wrote since it last ran.
    fn absorb(&mut self, w: &mut World) {
        for (address, size, old) in std::mem::take(&mut self.uc.watch.0.writes) {
            let old = old[..size as usize].to_vec();
            if address >= HEAP {
                w.note_done(address, old);
            } else {
                self.undo.push((address, old));
            }
        }
    }

    /// Runs the method at `address` with `args` (`this` first).
    pub fn run(
        &mut self,
        w: &mut World,
        address: u64,
        end: u64,
        shape: &Shape,
        args: &[Vec<u8>],
        hints: &HashMap<usize, Callee>,
        seed: u64,
    ) -> Result<Outcome, String> {
        self.stack.fill(0);
        self.caught.clear();
        self.cells = 0;
        for n in 0..31 {
            if n < 29 {
                self.uc.set_x(n, 0);
            }
        }
        self.uc.set(X29, 0);
        for n in 0..8 {
            self.uc.set_q(n, 0);
        }
        let mut sp = STACK + STACK_SIZE - 0x4000;
        let slots = slots(w, shape);
        let regs = abi::assign(&slots);
        let (offsets, _) = abi::stack_offsets(&slots);
        let mut copies = STACK + STACK_SIZE - 0x3000;
        for (i, s) in slots.iter().enumerate() {
            let mut bytes = args[i].clone();
            if abi::pass(s) == Pass::Indirect {
                self.store(w, copies, &bytes)?;
                bytes = copies.to_le_bytes().to_vec();
                copies += (args[i].len() as u64).div_ceil(16) * 16;
            }
            match regs[i] {
                Some((false, r)) => {
                    for (k, chunk) in bytes.chunks(8).enumerate() {
                        let mut b = [0u8; 8];
                        b[..chunk.len()].copy_from_slice(chunk);
                        self.uc.set_x(r + k as u32, u64::from_le_bytes(b));
                    }
                }
                Some((true, r)) => {
                    let mut m = Vec::new();
                    members(s, 0, &mut m);
                    for (k, (o, n)) in m.into_iter().enumerate() {
                        let mut b = [0u8; 16];
                        b[..n].copy_from_slice(&bytes[o..o + n]);
                        self.uc.set_q(r + k as u32, u128::from_le_bytes(b));
                    }
                }
                None => {
                    if let Some((o, _)) = offsets[i] {
                        self.store(w, sp + o, &bytes)?;
                    }
                }
            }
        }
        let ret_slot = slot(w.layouts(), &shape.ret);
        let ret_size = if ret_slot == Slot::Void {
            0
        } else {
            size_of(w, &shape.ret)
        };
        let result_at = STACK + STACK_SIZE - 0x1000;
        self.uc.set_x(8, result_at);
        sp &= !15;
        self.uc.set(SP, sp);
        self.uc.set(LR, RETURN);
        self.uc.watch.0.allowed = vec![(address, end)];
        self.uc.watch.0.entry = address;
        self.uc.watch.0.blocks = 0;
        self.uc.watch.0.writes.clear();
        let mut events = Vec::new();
        let mut pc = address;
        let finish = loop {
            let at = self.uc.run(pc);
            self.absorb(w);
            if let Some(f) = &w.fault {
                return Err(f.clone());
            }
            let at = at?;
            if self.uc.watch.0.blocks > crate::uc::BLOCK_LIMIT {
                return Err("runs too long".into());
            }
            if at == RETURN {
                break End::Return;
            }
            let lr = self.uc.get(LR);
            pc = lr;
            if at >= MAGIC && at < MAGIC + MAGIC_SIZE {
                let target = if at == DELEGATE {
                    Target::Delegate(self.uc.x(0))
                } else {
                    let (klass, slot) = *w
                        .magic
                        .get(((at - MAGIC) / 16) as usize)
                        .ok_or("jump to nowhere")?;
                    if slot == u32::MAX {
                        Target::Method(klass)
                    } else {
                        Target::Virtual { klass, slot }
                    }
                };
                if let Some(e) = self.call(w, target, &mut events, hints, seed)? {
                    match self.unwind(w, &e, lr, (address, end), seed)? {
                        Some(pad) => pc = pad,
                        None => break e,
                    }
                }
                continue;
            }
            let unwinds = matches!(
                w.rt.helper(at),
                Some(
                    Helper::CxaBeginCatch
                        | Helper::CxaEndCatch
                        | Helper::CxaAllocateException
                        | Helper::CxaThrow
                        | Helper::CxaRethrow
                        | Helper::UnwindResume
                )
            );
            if !unwinds && let Some(name) = self.plt.get(&at).cloned() {
                self.import(w, &name)?;
                continue;
            }
            let managed = w.rt.methods.contains_key(&at) || w.rt.specs.contains_key(&at);
            if managed {
                if let Some(e) = self.call(w, Target::Direct(at), &mut events, hints, seed)? {
                    match self.unwind(w, &e, lr, (address, end), seed)? {
                        Some(pad) => pc = pad,
                        None => break e,
                    }
                }
                continue;
            }
            match w.rt.helper(at) {
                Some(h) => {
                    if let Some(e) = self.helper(w, h)? {
                        match self.unwind(w, &e, lr, (address, end), seed)? {
                            Some(pad) => pc = pad,
                            None => break e,
                        }
                    }
                }
                None if let Some(m) = w.rt.inline_copy(at)
                    && w.rt.fully_shared.contains(&m.canon) =>
                {
                    // Another copy of code that works for any type and asks
                    // the runtime about the one it has.
                    if let Some(e) =
                        self.call(w, Target::Direct(m.canon), &mut events, hints, seed)?
                    {
                        match self.unwind(w, &e, lr, (address, end), seed)? {
                            Some(pad) => pc = pad,
                            None => break e,
                        }
                    }
                }
                None => {
                    // Code of the library's own: it runs.
                    let end = match w.rt.image.eh_info(at) {
                        Some(e) if e.pc_begin <= at && at < e.pc_end => (e.pc_begin, e.pc_end),
                        _ => (at, w.rt.next_start(at).unwrap_or(at + 4).min(at + 0x2000)),
                    };
                    if self.uc.watch.0.allowed.len() > 12 {
                        return Err(format!("unknown code at {at:#x}"));
                    }
                    self.uc.watch.0.allowed.push(end);
                    pc = at;
                }
            }
        };
        let mut value = vec![0u8; ret_size];
        if finish == End::Return && ret_size > 0 {
            match abi::pass(&ret_slot) {
                Pass::Indirect => value = self.load(w, result_at, ret_size as u64)?,
                Pass::Float | Pass::Floats(_) => {
                    let mut m = Vec::new();
                    members(&ret_slot, 0, &mut m);
                    for (k, (o, n)) in m.into_iter().enumerate() {
                        value[o..o + n].copy_from_slice(&self.uc.q(k as u32).to_le_bytes()[..n]);
                    }
                }
                _ => {
                    for (k, chunk) in value.chunks_mut(8).enumerate() {
                        let b = self.uc.x(k as u32).to_le_bytes();
                        chunk.copy_from_slice(&b[..chunk.len()]);
                    }
                }
            }
        }
        Ok(Outcome {
            events,
            end: finish,
            value,
            state: Self::state(w),
            allocated: w.allocated.clone(),
        })
    }

    fn cell(&mut self, w: &mut World, p: u64) -> Result<u64, String> {
        self.cells += 1;
        let at = STACK + 0x100 + 16 * self.cells;
        self.store(w, at, &p.to_le_bytes())?;
        Ok(at)
    }

    /// Where the method goes on when what was called at `lr - 4` throws.
    fn unwind(
        &mut self,
        w: &mut World,
        e: &End,
        lr: u64,
        range: (u64, u64),
        seed: u64,
    ) -> Result<Option<u64>, String> {
        if lr == RETURN {
            return Ok(None);
        }
        let site = lr - 4;
        if site < range.0 || site >= range.1 {
            return Err("throws from outlined code".into());
        }
        let Some(info) = w.rt.image.eh_info(site) else {
            return Ok(None);
        };
        let Some(s) = info.sites.iter().find(|s| s.start <= site && site < s.end) else {
            if !info.sites.is_empty() && !info.unwind_only.iter().any(|r| r.0 <= site && site < r.1)
            {
                return Err("throws where nothing may".into());
            }
            return Ok(None);
        };
        let p = match e {
            End::Throw(p) => *p,
            End::Raise(n) => w.raised(n, seed).ok_or("exception by name")?,
            _ => return Ok(None),
        };
        let cell = self.cell(w, p)?;
        for n in 2..18 {
            self.uc.set_x(n, RUBBISH + u64::from(n));
        }
        for n in 0..8 {
            self.uc.set_q(n, FLOAT_RUBBISH);
        }
        self.uc.set_x(0, cell);
        self.uc.set_x(1, s.filter as u64);
        w.landed.insert(s.landing_pad);
        Ok(Some(s.landing_pad))
    }

    /// Records a call and makes up what it returns.
    fn call(
        &mut self,
        w: &mut World,
        target: Target,
        events: &mut Vec<Event>,
        hints: &HashMap<usize, Callee>,
        seed: u64,
    ) -> Result<Option<End>, String> {
        let k = events.len();
        if k >= 200 {
            return Err("too many calls".into());
        }
        let callee = hints.get(&k).cloned().or_else(|| match &target {
            Target::Direct(a) => {
                w.rt.methods
                    .get(a)
                    .and_then(|m| m.first())
                    .map(|&method| Callee {
                        method,
                        class_args: Vec::new(),
                        method_args: Vec::new(),
                    })
                    .or_else(|| {
                        let s = *w.rt.specs.get(a)?.first()?;
                        let s = w.registration.method_spec(s)?;
                        Some(Callee {
                            method: s.method,
                            class_args: s.class_args,
                            method_args: s.method_args,
                        })
                    })
            }
            Target::Virtual { klass, slot } => w.slot_method(*klass, *slot),
            Target::Method(info) => w.method_of.get(info).cloned(),
            Target::Delegate(d) => {
                let k = w.word(*d);
                let ty = w.class_of.get(&k)?.clone();
                let (def, class_args) = w.def_and_args(&ty)?;
                let d = w.metadata.type_def(def)?;
                (d.method_start..d.method_start + u32::from(d.method_count))
                    .find(|&m| w.metadata.method(m).is_some_and(|m| m.name == "Invoke"))
                    .map(|method| Callee {
                        method,
                        class_args,
                        method_args: Vec::new(),
                    })
            }
        });
        let sp = self.uc.get(SP);
        let top = (STACK + STACK_SIZE - sp).min(0x4800);
        let mut x = [0u64; 9];
        for (n, v) in x.iter_mut().enumerate() {
            *v = self.uc.x(n as u32);
        }
        let mut q = [0u128; 8];
        for (n, v) in q.iter_mut().enumerate() {
            *v = self.uc.q(n as u32);
        }
        let event = Event {
            target,
            callee: callee.clone(),
            x,
            q,
            sp,
            stack: self.load(w, sp, top)?,
            state: Self::state(w),
            args: None,
        };
        events.push(event);
        if let Some((at, ty)) = w.throws.clone()
            && at == k
        {
            let p = w.thrown(k, &ty, seed);
            if p == 0 {
                return Err("no object of the exception".into());
            }
            w.threw = true;
            return Ok(Some(End::Throw(p)));
        }
        let Some(callee) = callee else {
            return Ok(None);
        };
        if let Some(p) = w.always_throws(k, &callee, seed) {
            return Ok(Some(End::Throw(p)));
        }
        let Some(s) = shape(w, &callee) else {
            return Err("call of unknown shape".into());
        };
        let event = events.last().expect("pushed");
        let s = s.at(w, &event.target, &callee);
        let event = events.last().expect("pushed");
        let args = event.arguments(w, &s).ok_or("arguments of a call")?;
        let (value, outs) = effects(w, k, seed, &callee, &s, &args);
        for (i, bytes) in outs {
            let p = u64::from_le_bytes(args[i][..8].try_into().expect("8"));
            if p != 0 {
                self.store(w, p, &bytes)?;
            }
        }
        // Registers a call may change hold rubbish after it.
        for n in 1..18 {
            self.uc.set_x(n, RUBBISH + u64::from(n));
        }
        for n in 0..8 {
            self.uc.set_q(n, FLOAT_RUBBISH);
        }
        if s.result_addressed {
            let mut all = slots(w, &s);
            all.push(Slot::Pointer);
            let at = match abi::assign(&all).last() {
                Some(Some((_, r))) => x[*r as usize],
                _ => return Err("result pointer on the stack".into()),
            };
            self.store(w, at, &value)?;
            return Ok(None);
        }
        let ret = slot(w.layouts(), &s.ret);
        match abi::pass(&ret) {
            Pass::None => {}
            Pass::Indirect => self.store(w, x[8], &value)?,
            Pass::Float | Pass::Floats(_) => {
                let mut m = Vec::new();
                members(&ret, 0, &mut m);
                for (k, (o, n)) in m.into_iter().enumerate() {
                    let mut b = [0u8; 16];
                    b[..n].copy_from_slice(&value[o..o + n]);
                    self.uc.set_q(k as u32, u128::from_le_bytes(b));
                }
            }
            _ => {
                for (k, chunk) in value.chunks(8).enumerate() {
                    let mut b = [0u8; 8];
                    b[..chunk.len()].copy_from_slice(chunk);
                    self.uc.set_x(k as u32, u64::from_le_bytes(b));
                }
            }
        }
        Ok(None)
    }

    fn helper(&mut self, w: &mut World, h: Helper) -> Result<Option<End>, String> {
        let (x0, x1, x2) = (self.uc.x(0), self.uc.x(1), self.uc.x(2));
        let raise = |name: &str| Ok(Some(End::Raise(name.to_string())));
        match h {
            Helper::ObjectNew => {
                let size = u64::from(w.word32(x0 + class::INSTANCE_SIZE));
                if !w.class_of.contains_key(&x0) {
                    return Err("object of no class".into());
                }
                let o = w.allocate(size);
                self.store(w, o, &x0.to_le_bytes())?;
                self.uc.set_x(0, o);
            }
            Helper::Box => {
                let ty = w.class_of.get(&x0).cloned().ok_or("box of no class")?;
                let size = w.size(&ty).ok_or("box size")?;
                let v = self.load(w, x1, size)?;
                let o = boxed(w, &ty, &v)?;
                self.uc.set_x(0, o);
            }
            Helper::Unbox => {
                if x0 == 0 {
                    return raise("NullReferenceException");
                }
                self.uc.set_x(0, x0 + 16);
            }
            Helper::NewArray => {
                let ty = w.class_of.get(&x0).cloned().ok_or("array of no class")?;
                let n = x1 as i32;
                if n < 0 {
                    return raise("OverflowException");
                }
                let a = new_array(w, &ty, n as u64)?;
                self.uc.set_x(0, a);
            }
            Helper::ClassInit
            | Helper::ClassInitReturn
            | Helper::MethodRgctxInit
            | Helper::WriteBarrier
            | Helper::MemoryBarrier => {}
            Helper::MetadataInit | Helper::MetadataInitInline => {
                let held = self.load64(w, x0)?;
                let v = if held & 1 == 0 {
                    // Neither a token nor what one resolves to: the build
                    // keeps its data encrypted.
                    if held != 0 && w.read(held, 1).is_none() {
                        return Err("metadata usage not readable".into());
                    }
                    held
                } else {
                    let usage = w.rt.usage(x0).ok_or("metadata usage")?;
                    let v = w.resolve(usage).ok_or("metadata usage")?;
                    // Stays resolved from here on, as in a real process.
                    self.slice(w, x0, 8)
                        .ok_or("usage variable")?
                        .copy_from_slice(&v.to_le_bytes());
                    v
                };
                if h == Helper::MetadataInitInline {
                    self.uc.set_x(0, v);
                }
            }
            Helper::NullCheck => {
                if x0 == 0 {
                    return raise("NullReferenceException");
                }
            }
            Helper::RaiseNamed(name) => return raise(name),
            // Nothing to throw: that is an exception of its own.
            Helper::Raise if x0 == 0 => return raise("NullReferenceException"),
            Helper::Raise => return Ok(Some(End::Throw(x0))),
            Helper::IsInst => {
                let yes = x0 != 0 && is_a(w, x0, x1)?;
                self.uc.set_x(0, if yes { x0 } else { 0 });
            }
            Helper::IsAssignableFrom => {
                let (to, from) = (
                    w.class_of.get(&x0).cloned().ok_or("class")?,
                    w.class_of.get(&x1).cloned().ok_or("class")?,
                );
                let yes = w.assignable(&from, &to).ok_or("cast not decided")?;
                self.uc.set_x(0, u64::from(yes));
            }
            Helper::InterfaceInvokeSlowPath => {
                let klass = self.load64(w, x0)?;
                let from = w.class_of.get(&klass).cloned().ok_or("class")?;
                let want = w.class_of.get(&x1).cloned().ok_or("interface")?;
                let o = w
                    .interfaces(&from)
                    .into_iter()
                    .find(|(i, _)| *i == want)
                    .ok_or("interface not implemented")?
                    .1;
                let slot = u64::from(o) + (x2 & 0xffff);
                self.uc.set_x(0, klass + class::VTABLE + 16 * slot);
            }
            Helper::GetGenericVirtualMethod => {
                let (Some(own), Some(asked)) =
                    (w.method_of.get(&x0).cloned(), w.method_of.get(&x1).cloned())
                else {
                    return Err("generic virtual method of no method".into());
                };
                let m = w.method_info(&Callee {
                    method_args: asked.method_args,
                    ..own
                });
                self.uc.set_x(0, m);
            }
            Helper::CompareExchange64 => {
                let old = self.load64(w, x0)?;
                if old == x2 {
                    self.store(w, x0, &x1.to_le_bytes())?;
                }
                self.uc.set_x(0, old);
            }
            Helper::ArraySetAt => {
                if x0 == 0 {
                    return raise("NullReferenceException");
                }
                let n = w.word(x0 + 24);
                if u64::from(x1 as u32) >= n {
                    return raise("IndexOutOfRangeException");
                }
                self.store(w, x0 + 32 + 8 * u64::from(x1 as u32), &x2.to_le_bytes())?;
            }
            Helper::ArrayElementTypeCheck => {
                if x1 != 0 {
                    let element = w.word(w.word(x0) + class::ELEMENT);
                    if !is_a(w, x1, element)? {
                        return raise("ArrayTypeMismatchException");
                    }
                }
            }
            Helper::Memcpy | Helper::Memmove => self.import(w, "memcpy")?,
            Helper::Memset => self.import(w, "memset")?,
            Helper::Libm(f) => self.math(w, f)?,
            Helper::CxaBeginCatch => self.caught.push(x0),
            Helper::CxaEndCatch => {
                self.caught.pop();
            }
            Helper::CxaAllocateException => {
                let c = self.cell(w, 0)?;
                self.uc.set_x(0, c);
            }
            Helper::CxaThrow | Helper::UnwindResume => {
                return Ok(Some(End::Throw(self.load64(w, x0)?)));
            }
            Helper::CxaRethrow => {
                let c = *self.caught.last().ok_or("rethrow of nothing")?;
                return Ok(Some(End::Throw(self.load64(w, c)?)));
            }
            other => return Err(format!("helper {other:?}")),
        }
        Ok(None)
    }

    fn math(&mut self, w: &mut World, f: MathFn) -> Result<(), String> {
        let single = |b: u128| f32::from_bits(b as u32);
        let double = |b: u128| f64::from_bits(b as u64);
        let (a, b) = (self.uc.q(0), self.uc.q(1));
        let (mut out, narrow) = match f {
            MathFn::Rem { single: s } => (
                if s {
                    f64::from(single(a) % single(b))
                } else {
                    double(a) % double(b)
                },
                s,
            ),
            MathFn::Abs { single: s } => (
                if s {
                    f64::from(single(a).abs())
                } else {
                    double(a).abs()
                },
                s,
            ),
            MathFn::Unary { name, single: s } => {
                let x = if s { f64::from(single(a)) } else { double(a) };
                (crate::il::math1(name, x).ok_or("math")?, s)
            }
            MathFn::Binary { name, single: s } => {
                let (x, y) = if s {
                    (f64::from(single(a)), f64::from(single(b)))
                } else {
                    (double(a), double(b))
                };
                (crate::il::math2(name, x, y).ok_or("math")?, s)
            }
            MathFn::Modf { single: s } => {
                let x = if s { f64::from(single(a)) } else { double(a) };
                let whole = x.trunc();
                let p = self.uc.x(0);
                let bytes = if s {
                    (whole as f32).to_le_bytes().to_vec()
                } else {
                    whole.to_le_bytes().to_vec()
                };
                self.store(w, p, &bytes)?;
                (x - whole, s)
            }
            MathFn::Sincos { single: s } => {
                let x = if s { f64::from(single(a)) } else { double(a) };
                for (r, v) in [(0, x.sin()), (1, x.cos())] {
                    let bytes = if s {
                        (v as f32).to_le_bytes().to_vec()
                    } else {
                        v.to_le_bytes().to_vec()
                    };
                    let p = self.uc.x(r);
                    self.store(w, p, &bytes)?;
                }
                return Ok(());
            }
        };
        if narrow {
            out = f64::from(out as f32);
            self.uc.set_q(0, u128::from((out as f32).to_bits()));
        } else {
            self.uc.set_q(0, u128::from(out.to_bits()));
        }
        Ok(())
    }

    fn import(&mut self, w: &mut World, name: &str) -> Result<(), String> {
        let (x0, x1, x2) = (self.uc.x(0), self.uc.x(1), self.uc.x(2));
        match name.trim_end_matches("@plt") {
            "memcpy" | "memmove" | "__memcpy_chk" => {
                if x2 > 0 {
                    let b = self.load(w, x1, x2)?;
                    self.store(w, x0, &b)?;
                }
            }
            "memset" | "__memset_chk" => {
                if x2 > 0x10_0000 {
                    return Err("memset size".into());
                }
                self.store(w, x0, &vec![x1 as u8; x2 as usize])?;
            }
            "memcmp" => {
                let (a, b) = (self.load(w, x0, x2)?, self.load(w, x1, x2)?);
                let r = a.cmp(&b) as i32;
                self.uc.set_x(0, r as u32 as u64);
            }
            other => {
                let at = self
                    .plt
                    .iter()
                    .find(|(_, n)| n.as_str() == name)
                    .map(|(&a, _)| a);
                match at.and_then(|a| w.rt.helper(a)) {
                    Some(Helper::Libm(f)) => self.math(w, f)?,
                    _ => return Err(format!("import {other}")),
                }
            }
        }
        Ok(())
    }

    /// Puts back what the last run changed in the image's own data.
    pub fn after(&mut self) {
        for (address, old) in std::mem::take(&mut self.undo).into_iter().rev() {
            let at = address as usize;
            self.image[at..at + old.len()].copy_from_slice(&old);
        }
    }
}

/// What the `k`th call gives back: its result, and what it writes through
/// its `ref` and `out` parameters (by parameter).
pub fn effects(
    w: &mut World,
    k: usize,
    seed: u64,
    callee: &Callee,
    s: &Shape,
    args: &[Vec<u8>],
) -> (Vec<u8>, Vec<(usize, Vec<u8>)>) {
    let mut rng = Rng::new(&[seed, k as u64, 99]);
    w.enter_call(Some(k));
    let value = if s.ret.by_ref {
        // A place of its own for a `ref` result.
        let v = w.make(&s.ret.ty, 2, &mut rng, Arena::Test);
        w.place(&v).to_le_bytes().to_vec()
    } else {
        w.make(&s.ret.ty, 2, &mut rng, Arena::Test)
    };
    let mut outs = Vec::new();
    for (i, p) in s.params.iter().enumerate() {
        // `in` parameters, and the struct a method is called on, stay.
        if p.by_ref && !(s.this && i == 0) && p.attrs & 1 == 0 && p.ty != Ty::Primitive(kind::VOID)
        {
            outs.push((i, w.make(&p.ty, 2, &mut rng, Arena::Test)));
        }
    }
    w.enter_call(None);
    // A null string is one, whatever other calls make up:
    // the code after it may go without the null check it no longer needs.
    if args.first().is_some_and(|a| a.iter().all(|b| *b == 0))
        && matches!(
            crate::il::method_name(w, callee).as_str(),
            "String.IsNullOrEmpty" | "String.IsNullOrWhiteSpace"
        )
    {
        return (vec![1], outs);
    }
    (value, outs)
}

pub fn boxed(w: &mut World, ty: &Ty, v: &[u8]) -> Result<u64, String> {
    if let Some((inner, has, value)) = nullable(w, ty) {
        if v[has] == 0 {
            return Ok(0);
        }
        let size = w.size(&inner).ok_or("nullable")? as usize;
        let v = v[value..value + size].to_vec();
        return boxed(w, &inner, &v);
    }
    let k = w.class(ty);
    let o = w.allocate(16 + v.len() as u64);
    w.write(o, &k.to_le_bytes());
    w.write(o + 16, v);
    Ok(o)
}

/// For `Nullable<T>`: `T`, and where `hasValue` and `value` are.
pub fn nullable(w: &World, ty: &Ty) -> Option<(Ty, usize, usize)> {
    let Ty::GenericInst { def, args, .. } = ty else {
        return None;
    };
    let d = w.metadata.type_def(*def)?;
    if d.name != "Nullable`1" {
        return None;
    }
    let l = w.layouts().of(ty)?;
    let mut has = None;
    let mut value = None;
    for (_, o, t) in &l.fields {
        if *t == Ty::Primitive(kind::BOOLEAN) && has.is_none() {
            has = Some(*o as usize - 16);
        } else {
            value = Some(*o as usize - 16);
        }
    }
    Some((args[0].clone(), has?, value?))
}

pub fn new_array(w: &mut World, ty: &Ty, n: u64) -> Result<u64, String> {
    let Ty::SzArray(e) = ty else {
        return Err("array of more dimensions".into());
    };
    let size = w.size(e).ok_or("element size")?;
    if n * size > 0x10_0000 {
        return Err("big array".into());
    }
    let k = w.class(ty);
    let a = w.allocate(32 + n * size);
    w.write(a, &k.to_le_bytes());
    w.write(a + 24, &n.to_le_bytes());
    Ok(a)
}

/// Whether the object at `o` is an instance of the class at `klass`.
pub fn is_a(w: &World, o: u64, klass: u64) -> Result<bool, String> {
    let from = w.class_of.get(&w.word(o)).ok_or("object of no class")?;
    let to = w
        .class_of
        .get(&klass)
        .ok_or_else(|| format!("cast to no class: {klass:#x}"))?;
    w.assignable(from, to)
        .ok_or_else(|| "cast not decided".to_string())
}
