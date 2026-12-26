//! Runs lifted IL over the same memory the machine code ran on. A call is
//! checked against the next call the machine code made; one it did not
//! make was inlined there, so its own body runs instead.

use crate::native::{
    End, Event, Outcome, Shape, Target, boxed, effects, is_a, new_array, nullable, shape,
};
use crate::resolve::{Module, Resolver};
use crate::world::*;
use fathom_cil::opcodes::{Instruction, Operand};
use fathom_cil::sig;
use fathom_cil::tables::{StandAloneSigRow, TableId, Token};
use fathom_il2cpp::lift::dead::Use;
use fathom_il2cpp::registration::{Ty, TypeUse, kind};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Debug)]
pub enum V {
    I4(i32),
    I8(i64),
    /// A native integer, a reference or an address.
    N(u64),
    F4(f32),
    F8(f64),
    S(Vec<u8>),
}

#[derive(Debug)]
pub enum Stop {
    End(End),
    Wrong(String),
    /// Nothing can be said.
    Unclear(String),
    /// The `k`th call has to be answered as a call of this method.
    Hint(usize, Callee),
}

type R<T> = Result<T, Stop>;

fn unclear<T>(why: impl Into<String>) -> R<T> {
    Err(Stop::Unclear(why.into()))
}

fn raise<T>(name: &str) -> R<T> {
    Err(Stop::End(End::Raise(name.into())))
}

trait Or<T> {
    fn need(self, why: &str) -> R<T>;
}

impl<T> Or<T> for Option<T> {
    fn need(self, why: &str) -> R<T> {
        self.ok_or_else(|| Stop::Unclear(why.into()))
    }
}

impl<T> Or<T> for Result<T, String> {
    fn need(self, why: &str) -> R<T> {
        self.map_err(|e| Stop::Unclear(format!("{why}: {e}")))
    }
}

pub fn math1(name: &str, x: f64) -> Option<f64> {
    Some(match name {
        "Sin" => x.sin(),
        "Cos" => x.cos(),
        "Tan" => x.tan(),
        "Asin" => x.asin(),
        "Acos" => x.acos(),
        "Atan" => x.atan(),
        "Sinh" => x.sinh(),
        "Cosh" => x.cosh(),
        "Tanh" => x.tanh(),
        "Exp" => x.exp(),
        "Log" => x.ln(),
        "Log10" => x.log10(),
        "Log2" => x.log2(),
        "Cbrt" => x.cbrt(),
        "Ceiling" => x.ceil(),
        "Floor" => x.floor(),
        "Round" => x.round_ties_even(),
        "Truncate" => x.trunc(),
        "Sqrt" => x.sqrt(),
        "Abs" => x.abs(),
        _ => return None,
    })
}

pub fn math2(name: &str, x: f64, y: f64) -> Option<f64> {
    Some(match name {
        "Pow" => x.powf(y),
        "Atan2" => x.atan2(y),
        "Min" => x.min(y),
        "Max" => x.max(y),
        _ => return None,
    })
}

fn close32(a: u32, b: u32) -> bool {
    let (x, y) = (f32::from_bits(a), f32::from_bits(b));
    a == b
        || (x.is_nan() && y.is_nan())
        || x == y
        || ((x - y).abs() <= x.abs().max(y.abs()) * 1e-5 && x.abs() > 1e-30 && x.abs() < 1e30)
}

fn close64(a: u64, b: u64) -> bool {
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    a == b
        || (x.is_nan() && y.is_nan())
        || x == y
        || ((x - y).abs() <= x.abs().max(y.abs()) * 1e-9 && x.abs() > 1e-200 && x.abs() < 1e200)
}

pub struct Interp<'w, 'a> {
    pub w: &'w mut World<'a>,
    pub r: &'w Resolver<'a>,
    pub native: &'w Outcome,
    pub seed: u64,
    next: usize,
    frame: u64,
    steps: u64,
    depth: u32,
    /// Objects the machine code made and the ones made here for them.
    pairs: HashMap<u64, u64>,
    back: HashMap<u64, u64>,
    sizes: HashMap<u64, u64>,
    /// Bodies run because the machine code had them inlined.
    pub inlined: Vec<u32>,
    /// For IL against IL: the first run writes its calls down here, to be
    /// the `native` of the second.
    pub log: Option<Vec<Event>>,
    /// The state machine both run: its own methods run, the rest are calls.
    pub machine: Option<u32>,
}

/// What to do at the end of a `finally`.
enum After {
    /// The blocks still to run, then where to go.
    Leave(Vec<usize>, usize),
    /// On to the clauses from this one with what is thrown.
    Unwind(End, u32, usize),
}

#[derive(Default)]
struct Run {
    stack: Vec<V>,
    at: usize,
    leaving: Vec<After>,
    /// What each clause's handler was given.
    caught: HashMap<usize, u64>,
    filter: Option<(End, u32, usize)>,
    thrown: Option<(End, u32, usize)>,
}

struct Frame<'m, 'a> {
    module: &'m Module<'a>,
    class: Vec<Ty>,
    method: Vec<Ty>,
    /// The instruction of this body the caller asked about.
    watch: Option<u32>,
    args: Vec<(u64, TypeUse)>,
    locals: Vec<(u64, TypeUse)>,
}

impl<'w, 'a> Interp<'w, 'a> {
    pub fn new(w: &'w mut World<'a>, r: &'w Resolver<'a>, native: &'w Outcome, seed: u64) -> Self {
        Self {
            sizes: native.allocated.iter().copied().collect(),
            w,
            r,
            native,
            seed,
            next: 0,
            frame: FRAMES,
            steps: 0,
            depth: 0,
            pairs: HashMap::new(),
            back: HashMap::new(),
            inlined: Vec::new(),
            log: None,
            machine: None,
        }
    }

    // IL against IL.

    /// What a call sees now, to compare another run's with.
    fn seen(&self, callee: Option<Callee>, args: Vec<Vec<u8>>) -> Event {
        let used = self.frame - FRAMES;
        Event {
            target: Target::Direct(0),
            callee,
            x: [0; 9],
            q: [0; 8],
            sp: FRAMES,
            stack: self.w.read(FRAMES, used).unwrap_or(&[]).to_vec(),
            state: self.state(),
            args: Some(args),
        }
    }

    /// Every word written so far, as it is now.
    pub fn state(&self) -> BTreeMap<u64, u64> {
        self.w
            .touched
            .keys()
            .map(|&a| (a, self.w.word(a)))
            .collect()
    }

    /// The next thing the first run did, when this run did `what`.
    fn expect(&mut self, what: &str) -> R<usize> {
        let k = self.next;
        if k >= self.native.events.len() {
            return Err(match &self.native.end {
                End::Cut(why) => Stop::Unclear(why.clone()),
                _ => Stop::Wrong(format!("{what}, there nothing more")),
            });
        }
        self.next += 1;
        Ok(k)
    }

    /// `MoveNext` returned `moved` with `current`.
    pub fn moved(&mut self, moved: bool, current: Vec<u8>, u: &TypeUse) -> R<()> {
        let args = vec![vec![u8::from(moved)], current];
        if self.log.is_some() {
            let e = self.seen(None, args);
            self.log.get_or_insert_default().push(e);
            return Ok(());
        }
        let k = self.expect("MoveNext returns")?;
        let e = &self.native.events[k];
        let there = e.args.as_ref().need("recorded")?;
        if let Some(c) = &e.callee {
            return Err(Stop::Wrong(format!(
                "MoveNext returns {moved}, there it first calls {}",
                method_name(self.w, c)
            )));
        }
        if there[0] != args[0] {
            return Err(Stop::Wrong(format!(
                "MoveNext returns {moved}, there {}",
                !moved
            )));
        }
        if moved && !args[1].is_empty() {
            self.same_value(&there[1], &args[1], u, Some(e))
                .map_err(|m| Stop::Wrong(format!("Current: {m}")))?;
        }
        self.same_state(Some(k))
            .map_err(|m| Stop::Wrong(format!("when MoveNext returns: {m}")))
    }

    /// A call when both runs are IL: written down, or checked against that.
    fn call_il(&mut self, callee: &Callee, s: &Shape, args: Vec<Vec<u8>>) -> R<Vec<u8>> {
        // One operator stands for both, so that either form agrees.
        if let Some(other) = self.r.opposite(callee.method)
            && self
                .w
                .metadata
                .method(callee.method)
                .is_some_and(|m| m.name == "op_Inequality")
        {
            let other = Callee {
                method: other,
                ..callee.clone()
            };
            let v = self.call_il(&other, s, args)?;
            return Ok(vec![u8::from(v == [0])]);
        }
        let name = method_name(self.w, callee);
        let k = if let Some(log) = &self.log {
            let k = log.len();
            let e = self.seen(Some(callee.clone()), args.clone());
            self.log.get_or_insert_default().push(e);
            k
        } else {
            let k = self.expect(&format!("a call of {name}"))?;
            let e = &self.native.events[k];
            if e.callee.as_ref() != Some(callee) {
                return Err(Stop::Wrong(format!(
                    "a call of {name}, there {}",
                    e.callee
                        .as_ref()
                        .map_or("MoveNext returns".into(), |c| method_name(self.w, c))
                )));
            }
            let there = e.args.as_ref().need("recorded")?;
            for (i, (n, h)) in there.iter().zip(&args).enumerate() {
                self.same_value(n, h, &s.params[i], Some(e))
                    .map_err(|m| Stop::Wrong(format!("call {k} of {name}, argument {i}: {m}")))?;
            }
            self.same_state(Some(k))
                .map_err(|m| Stop::Wrong(format!("at call {k} of {name}: {m}")))?;
            k
        };
        self.answer(k, callee, s, &args)
    }

    /// The made up result of the `k`th call, its `out` parameters written.
    fn answer(&mut self, k: usize, callee: &Callee, s: &Shape, args: &[Vec<u8>]) -> R<Vec<u8>> {
        if let Some(p) = self.w.always_throws(k, callee, self.seed) {
            return Err(Stop::End(End::Throw(p)));
        }
        let (value, outs) = effects(self.w, k, self.seed, callee, s, args);
        for (i, b) in outs {
            // The builder is handed the state machine and leaves it alone.
            if self.is_machine(&s.params[i].ty) {
                continue;
            }
            let p = u64::from_le_bytes(args[i][..8].try_into().expect("8"));
            if p != 0 && !self.w.write(p, &b) {
                return unclear("out parameter");
            }
        }
        Ok(value)
    }

    /// Whether `ty` is the state machine both run.
    fn is_machine(&self, ty: &Ty) -> bool {
        self.machine.is_some() && self.w.def_and_args(ty).map(|d| d.0) == self.machine
    }

    pub fn calls_left(&self) -> usize {
        self.native.events.len() - self.next
    }

    // Values and memory.

    fn underlying(&self, ty: &Ty) -> Ty {
        if let Ty::Def { def, .. } | Ty::GenericInst { def, .. } = ty
            && let Some(d) = self.w.metadata.type_def(*def)
            && d.is_enum()
        {
            return self.w.registration.ty(d.element_type);
        }
        ty.clone()
    }

    fn width(&self, u: &TypeUse) -> R<u64> {
        if u.by_ref {
            return Ok(8);
        }
        if u.ty == Ty::Primitive(kind::VOID) {
            return Ok(0);
        }
        self.w.size(&u.ty).need("size of a type")
    }

    fn value(&self, b: &[u8], u: &TypeUse) -> V {
        let int = |n: usize| {
            let mut a = [0u8; 8];
            a[..n].copy_from_slice(&b[..n]);
            u64::from_le_bytes(a)
        };
        if u.by_ref {
            return V::N(int(8));
        }
        match self.underlying(&u.ty) {
            Ty::Primitive(k) => match k {
                kind::BOOLEAN | kind::U1 => V::I4(b[0] as i32),
                kind::I1 => V::I4(b[0] as i8 as i32),
                kind::CHAR | kind::U2 => V::I4(int(2) as i32),
                kind::I2 => V::I4(int(2) as i16 as i32),
                kind::I4 | kind::U4 => V::I4(int(4) as i32),
                kind::I8 | kind::U8 => V::I8(int(8) as i64),
                kind::R4 => V::F4(f32::from_bits(int(4) as u32)),
                kind::R8 => V::F8(f64::from_bits(int(8))),
                _ => V::N(int(8)),
            },
            t if self.w.is_value(&t) && !matches!(t, Ty::Ptr(_) | Ty::FnPtr) => V::S(b.to_vec()),
            _ => V::N(int(8)),
        }
    }

    fn bytes(&self, v: &V, u: &TypeUse) -> R<Vec<u8>> {
        let size = self.width(u)? as usize;
        let mut b = match v {
            V::S(b) => {
                if b.len() != size {
                    // A struct over its own storage (a one field struct as its field).
                    return if b.len() > size {
                        Ok(b[..size].to_vec())
                    } else {
                        unclear("struct of another size")
                    };
                }
                return Ok(b.clone());
            }
            V::I4(i) => {
                if matches!(self.underlying(&u.ty), Ty::Primitive(kind::R4 | kind::R8)) && !u.by_ref
                {
                    return unclear("an integer where a float goes");
                }
                (*i as i64).to_le_bytes().to_vec()
            }
            V::I8(i) => i.to_le_bytes().to_vec(),
            V::N(n) => n.to_le_bytes().to_vec(),
            V::F4(f) => {
                if size == 8 {
                    f64::from(*f).to_le_bytes().to_vec()
                } else {
                    f.to_le_bytes().to_vec()
                }
            }
            V::F8(f) => {
                if size == 4 {
                    (*f as f32).to_le_bytes().to_vec()
                } else {
                    f.to_le_bytes().to_vec()
                }
            }
        };
        if size > b.len() {
            return unclear("a scalar where a struct goes");
        }
        b.truncate(size);
        Ok(b)
    }

    fn load(&self, at: u64, u: &TypeUse) -> R<V> {
        if at < 0x1000 {
            return raise("NullReferenceException");
        }
        let n = self.width(u)?;
        let b = self.w.read(at, n).need("read out of memory")?;
        Ok(self.value(b, u))
    }

    fn store(&mut self, at: u64, v: &V, u: &TypeUse) -> R<()> {
        if at < 0x1000 {
            return raise("NullReferenceException");
        }
        let b = self.bytes(v, u)?;
        if self.w.write(at, &b) {
            Ok(())
        } else {
            unclear("write out of memory")
        }
    }

    fn push_frame(&mut self, size: u64) -> R<u64> {
        let at = self.frame;
        self.frame += size.div_ceil(16) * 16 + 16;
        if self.frame > FRAMES + 0xf0_0000 {
            return unclear("frames too deep");
        }
        self.w.write(at, &vec![0u8; size as usize]);
        Ok(at)
    }

    // Comparing with the machine code.

    /// Whether pointer `n` there is pointer `i` here.
    fn same_pointer(&mut self, n: u64, i: u64, e: Option<&Event>) -> Result<(), String> {
        let made = |p: u64| (ALLOC..FRAMES).contains(&p);
        if n >= 0x30_0000_0000
            && made(i)
            && let Some(e) = e
        {
            // Boxed on the stack for the call.
            let size = self.sizes_here(i);
            let there = e.memory(self.w, n, size as usize).ok_or("off the stack")?;
            for o in (0..size).step_by(8) {
                let a =
                    u64::from_le_bytes(there[o as usize..o as usize + 8].try_into().expect("8"));
                // The monitor is left unset.
                if o != 8 {
                    self.same_word(a, self.w.word(i + o), Some(e), 0)?;
                }
            }
            return Ok(());
        }
        // One the runtime raises by name there may be written out here.
        if self
            .w
            .raised_name(n)
            .is_some_and(|x| x == type_name_at(self.w, i))
        {
            return Ok(());
        }
        if !made(n) && !made(i) {
            let on_stack = n >= 0x30_0000_0000 && (FRAMES..HEAP + HEAP_SIZE).contains(&i);
            return if n == i || on_stack {
                Ok(())
            } else {
                Err(format!("{} there, {} here", self.show(n), self.show(i)))
            };
        }
        if !made(n) || !made(i) {
            return Err(format!("{} there, {} here", self.show(n), self.show(i)));
        }
        match (self.pairs.get(&n), self.back.get(&i)) {
            (Some(&p), Some(&q)) if p == i && q == n => {}
            (None, None) => {
                self.pairs.insert(n, i);
                self.back.insert(i, n);
            }
            _ => return Err("another object made here".into()),
        }
        self.same_object(n, i, e, 0)
    }

    fn sizes_here(&self, i: u64) -> u64 {
        let k = self.w.word(i);
        u64::from(self.w.word32(k + class::INSTANCE_SIZE)).div_ceil(8) * 8
    }

    fn show(&self, p: u64) -> String {
        if p == 0 {
            return "null".into();
        }
        if let Some(m) = self.w.method_of.get(&p) {
            return method_name(self.w, m);
        }
        let class = self
            .w
            .class_of
            .get(&self.w.word(p))
            .map(|t| type_name(self.w, t));
        match class {
            Some(c) => format!("{c}@{p:#x}"),
            None => format!("{p:#x}"),
        }
    }

    fn there(&self, at: u64, e: Option<&Event>) -> u64 {
        let state = e.map_or(&self.native.state, |e| &e.state);
        match state.get(&at) {
            Some(&v) => v,
            None if at >= ALLOC => 0,
            // Not written there: what it held before anything ran.
            None => self
                .w
                .touched
                .get(&at)
                .copied()
                .unwrap_or_else(|| self.w.word(at)),
        }
    }

    fn same_object(&mut self, n: u64, i: u64, e: Option<&Event>, depth: u32) -> Result<(), String> {
        let Some(&size) = self.sizes.get(&n) else {
            return Err("pointer into an object".into());
        };
        // A closure that keeps other variables than the build's is not
        // comparable field by field.
        let other = self
            .w
            .class_of
            .get(&self.w.word(i))
            .and_then(|t| self.w.def_and_args(t))
            .is_some_and(|(def, _)| self.r.extra_size(def) > 0);
        if depth > 20 || other {
            return Ok(());
        }
        for o in (0..size).step_by(8) {
            let (a, b) = (self.there(n + o, e), self.w.word(i + o));
            self.same_word(a, b, e, depth + 1)
                .map_err(|m| format!("{} +{o:#x}: {m}", self.show(i)))?;
        }
        Ok(())
    }

    fn same_word(&mut self, a: u64, b: u64, e: Option<&Event>, depth: u32) -> Result<(), String> {
        if a == b && !(ALLOC..FRAMES).contains(&a) {
            return Ok(());
        }
        let made = |p: u64| (ALLOC..FRAMES).contains(&p);
        // An exception the runtime raised on one side, `throw new` on the other.
        for (p, q) in [(a, b), (b, a)] {
            if made(q)
                && self
                    .w
                    .raised_name(p)
                    .is_some_and(|n| type_name_at(self.w, q) == n)
            {
                return Ok(());
            }
        }
        if made(a) && made(b) {
            if self.pairs.get(&a) == Some(&b) {
                return Ok(());
            }
            if self.pairs.contains_key(&a) || self.back.contains_key(&b) {
                return Err("another object made here".into());
            }
            self.pairs.insert(a, b);
            self.back.insert(b, a);
            return self.same_object(a, b, e, depth);
        }
        // Two NaNs are the same only when they look computed: -1 and
        // -2 are NaNs too.
        let nan32 = |x: u32| f32::from_bits(x).is_nan() && !matches!(x >> 16, 0x7fc0 | 0xffc0);
        let nan64 = |x: u64| f64::from_bits(x).is_nan() && !matches!(x >> 48, 0x7ff8 | 0xfff8);
        let n32 = |x: u32, y: u32| x == y || !(nan32(x) || nan32(y)) && close32(x, y);
        if (n32(a as u32, b as u32) && n32((a >> 32) as u32, (b >> 32) as u32))
            || !(nan64(a) || nan64(b)) && close64(a, b)
        {
            return Ok(());
        }
        Err(format!("{} there, {} here", self.show(a), self.show(b)))
    }

    /// Whether memory both had from the start now holds the same.
    pub fn same_state(&mut self, k: Option<usize>) -> Result<(), String> {
        let native = self.native;
        let e = k.map(|k| &native.events[k]);
        let state = e.map_or(&native.state, |e| &e.state);
        let words: Vec<u64> = state
            .keys()
            .chain(self.w.touched.keys())
            .copied()
            .filter(|&a| a < ALLOC)
            .collect();
        for at in words {
            let (a, b) = (self.there(at, e), self.w.word(at));
            if a != b || (ALLOC..FRAMES).contains(&a) {
                self.same_word(a, b, e, 0)
                    .map_err(|m| format!("memory at {at:#x}{}: {m}", self.place(at)))?;
            }
        }
        Ok(())
    }

    /// Which static field area or object `at` is in, for a message.
    fn place(&self, at: u64) -> String {
        for back in 0..64u64 {
            let p = (at & !7).wrapping_sub(8 * back);
            if let Some(t) = self.w.class_of.get(&self.w.word(p))
                && p >= TEST
            {
                return format!(" ({} +{:#x})", type_name(self.w, t), at - p);
            }
        }
        String::new()
    }

    /// Whether the bytes `n` there and `i` here are the same `u`.
    pub fn same_value(
        &mut self,
        n: &[u8],
        i: &[u8],
        u: &TypeUse,
        e: Option<&Event>,
    ) -> Result<(), String> {
        let word = |b: &[u8]| {
            let mut a = [0u8; 8];
            let k = b.len().min(8);
            a[..k].copy_from_slice(&b[..k]);
            u64::from_le_bytes(a)
        };
        if u.by_ref {
            let (a, b) = (word(n), word(i));
            // An `out` parameter's old value does not matter.
            if u.attrs & 2 != 0 && u.attrs & 1 == 0 {
                return Ok(());
            }
            // The state machine itself, whose variables are its own.
            if self.is_machine(&u.ty) {
                return Ok(());
            }
            let Some(size) = self.w.size(&u.ty) else {
                return Ok(());
            };
            let there = match e {
                Some(e) => e.memory(self.w, a, size as usize),
                None => None,
            };
            let here = self.w.read(b, size).map(<[u8]>::to_vec);
            return match (there, here) {
                (Some(x), Some(y)) => self
                    .same_value(&x, &y, &plain(u.ty.clone()), e)
                    .map_err(|m| format!("behind a ref: {m}")),
                _ if a == b => Ok(()),
                _ => Err(format!("ref {a:#x} there, {b:#x} here")),
            };
        }
        let ty = self.underlying(&u.ty);
        match &ty {
            Ty::Primitive(kind::R4) => close32(word(n) as u32, word(i) as u32)
                .then_some(())
                .ok_or_else(|| {
                    format!(
                        "{:?} there, {:?} here",
                        f32::from_bits(word(n) as u32),
                        f32::from_bits(word(i) as u32)
                    )
                }),
            Ty::Primitive(kind::R8) => close64(word(n), word(i)).then_some(()).ok_or_else(|| {
                format!(
                    "{:?} there, {:?} here",
                    f64::from_bits(word(n)),
                    f64::from_bits(word(i))
                )
            }),
            Ty::Primitive(k) if !matches!(*k, kind::OBJECT | kind::STRING | kind::I | kind::U) => {
                (n == i)
                    .then_some(())
                    .ok_or_else(|| format!("{:#x} there, {:#x} here", word(n), word(i)))
            }
            t if self.w.is_value(t) && !matches!(t, Ty::Ptr(_) | Ty::FnPtr | Ty::Primitive(_)) => {
                let Some(l) = self.w.layouts().of(t) else {
                    return (n == i).then_some(()).ok_or_else(|| "struct bytes".into());
                };
                for (_, o, f) in &l.fields {
                    let o = *o as usize - 16;
                    let size = self.w.size(f).unwrap_or(0) as usize;
                    let (Some(x), Some(y)) = (n.get(o..o + size), i.get(o..o + size)) else {
                        continue;
                    };
                    self.same_value(x, y, &plain(f.clone()), e)
                        .map_err(|m| format!("struct +{o:#x}: {m}"))?;
                }
                Ok(())
            }
            _ => self.same_pointer(word(n), word(i), e),
        }
    }

    // Calls.

    /// Whether the machine code's next call is this one.
    fn is_next(&self, callee: &Callee, this: Option<u64>, is_virtual: bool) -> bool {
        let Some(e) = self.native.events.get(self.next) else {
            return false;
        };
        let at_address = |m: u32, a: u64| {
            self.w.rt.methods.get(&a).is_some_and(|l| l.contains(&m))
                || self.w.rt.specs.get(&a).is_some_and(|l| {
                    l.iter().any(|&s| {
                        self.w
                            .registration
                            .method_spec(s)
                            .is_some_and(|s| s.method == m)
                    })
                })
        };
        let klass = this.map(|t| self.w.word(t));
        match e.target {
            Target::Direct(a) => {
                at_address(callee.method, a)
                    || (is_virtual
                        && klass
                            .and_then(|k| self.w.slot_method(k, self.w.slot_of(k, callee)?))
                            .is_some_and(|c| at_address(c.method, a)))
            }
            Target::Virtual { klass: k, slot } => {
                klass == Some(k) && self.w.slot_of(k, callee) == Some(slot)
            }
            Target::Method(info) => self.w.method_of.get(&info).is_some_and(|m| {
                m.method_args == callee.method_args
                    && (m.method == callee.method
                        || klass
                            .and_then(|k| self.w.slot_method(k, self.w.slot_of(k, callee)?))
                            .is_some_and(|c| c.method == m.method))
            }),
            Target::Delegate(d) => {
                this.is_some()
                    && self
                        .w
                        .metadata
                        .method(callee.method)
                        .is_some_and(|m| m.name == "Invoke")
                    && {
                        let _ = d;
                        true
                    }
            }
        }
    }

    fn call(&mut self, callee: &Callee, args: Vec<Vec<u8>>, is_virtual: bool) -> R<Vec<u8>> {
        let s = shape(self.w, callee).need("shape of a call")?;
        let name = method_name(self.w, callee);
        let this = s.this.then(|| {
            let mut b = [0u8; 8];
            b.copy_from_slice(&args[0][..8]);
            u64::from_le_bytes(b)
        });
        if is_virtual && this == Some(0) {
            return raise("NullReferenceException");
        }
        if let Some(machine) = self.machine {
            // What only computes may come sooner or later in the C#.
            if let Some(v) = self.engine(callee, &s, &args)? {
                return Ok(v);
            }
            if let Some(v) = self.intrinsic(callee, &s, &args)? {
                return Ok(v);
            }
            if this == Some(0) && !s.params[0].by_ref {
                return raise("NullReferenceException");
            }
            let mut target = callee.clone();
            if is_virtual
                && let Some(t) = this.filter(|_| !s.params[0].by_ref)
                && let Some(slot) = self.w.slot_of(self.w.word(t), callee)
                && let Some(c) = self.w.slot_method(self.w.word(t), slot)
            {
                target = c;
            }
            let owner = self.w.rows.method_owner.get(target.method as usize);
            // Closures and base calls through a stub are the compiler's own.
            let closure = |t: &u32| {
                self.w
                    .metadata
                    .type_def(*t)
                    .is_some_and(|d| d.name.starts_with("<>c__DisplayClass"))
            };
            let own = self.w.metadata.method(target.method).is_some_and(|m| {
                m.name.starts_with("<>n__") || (m.name == ".ctor" && owner.is_some_and(closure))
            });
            if owner == Some(&machine) || own {
                return self.run(&target, args);
            }
            let s = shape(self.w, &target).need("shape of a call")?;
            // Not what the first run called next: the build had it inlined,
            // so the lifted IL has its body and the C# names it again.
            let e = self.native.events.get(self.next);
            let same =
                |c: &Callee| c == &target || self.r.opposite(target.method) == Some(c.method);
            if self.log.is_none() && !e.and_then(|e| e.callee.as_ref()).is_some_and(same) {
                if self.r.body(target.method).is_some() && self.depth <= 12 {
                    return self.run(&target, args);
                }
            }
            return self.call_il(&target, &s, args);
        }
        // The null check raises before the call; the same method may be
        // what a handler calls next.
        if this == Some(0)
            && !s.params[0].by_ref
            && self
                .native
                .events
                .get(self.next)
                .is_some_and(|e| e.x[0] != 0)
        {
            return raise("NullReferenceException");
        }
        if self.is_next(callee, this.filter(|_| !s.params[0].by_ref), is_virtual) {
            return self.matched(callee, &s, args, &name);
        }
        // `!(a == b)` for `a != b` is the same test, by the other operator.
        if let Some(other) = self.r.opposite(callee.method) {
            let other = Callee {
                method: other,
                ..callee.clone()
            };
            if self.is_next(&other, None, false) {
                let v = self.matched(&other, &s, args, &name)?;
                return Ok(vec![u8::from(v == [0])]);
            }
        }
        if let Some(v) = self.intrinsic(callee, &s, &args)? {
            return Ok(v);
        }
        // The build checks `this` before every such call.
        if this == Some(0) && !s.params[0].by_ref {
            return raise("NullReferenceException");
        }
        // Inlined there: which body runs is settled by the object.
        let mut target = callee.clone();
        if is_virtual
            && let Some(t) = this.filter(|_| !s.params[0].by_ref)
            && let Some(slot) = self.w.slot_of(self.w.word(t), callee)
            && let Some(c) = self.w.slot_method(self.w.word(t), slot)
        {
            target = c;
        }
        if let Some(v) = self.engine(&target, &s, &args)? {
            return Ok(v);
        }
        if self.r.body(target.method).is_none() || self.depth > 12 {
            let next = self
                .native
                .events
                .get(self.next)
                .map(|e| self.describe(e))
                .unwrap_or_else(|| "nothing".into());
            return unclear(format!(
                "no body for {name}; next there is {next}, at the end {:?}",
                self.native.end
            ));
        }
        self.inlined.push(target.method);
        self.run(&target, args)
    }

    pub fn describe(&self, e: &Event) -> String {
        match (&e.target, &e.callee) {
            (_, Some(c)) => method_name(self.w, c),
            (t, None) => format!("{t:?}"),
        }
    }

    fn matched(
        &mut self,
        callee: &Callee,
        s: &Shape,
        args: Vec<Vec<u8>>,
        name: &str,
    ) -> R<Vec<u8>> {
        let k = self.next;
        let native = self.native;
        let e = &native.events[k];
        // Both sides must answer the call the same way.
        let answered = e.callee.as_ref().and_then(|c| shape(self.w, c));
        let same = answered.is_some_and(|a| {
            a.ret.ty == s.ret.ty
                && a.ret.by_ref == s.ret.by_ref
                && a.params.len() == s.params.len()
                && a.params
                    .iter()
                    .zip(&s.params)
                    .skip(usize::from(s.this))
                    .all(|(x, y)| (x.by_ref, x.attrs) == (y.by_ref, y.attrs) && x.ty == y.ty)
        });
        if !same && e.callee.as_ref() != Some(callee) {
            return Err(Stop::Hint(k, callee.clone()));
        }
        self.next += 1;
        let s = &s.clone().at(self.w, &e.target, callee);
        let there = e.arguments(self.w, s).need("arguments of a call")?;
        for (i, (n, h)) in there.iter().zip(&args).enumerate() {
            let u = &s.params[i];
            if let Err(m) = self.same_value(n, h, u, Some(e)) {
                // What an earlier call left in the register: nobody set it.
                if crate::native::rubbish(n) {
                    continue;
                }
                // The caller leaves out what the method does not look at.
                if let Target::Direct(a) = e.target
                    && let Some(r) = Event::register(self.w, s, i)
                    && fathom_il2cpp::lift::dead::argument_use(&self.w.rt, a, r) == Use::Ignored
                {
                    continue;
                }
                return Err(Stop::Wrong(format!(
                    "call {k} of {name}, argument {i}: {m}"
                )));
            }
        }
        self.same_state(Some(k))
            .map_err(|m| Stop::Wrong(format!("at call {k} of {name}: {m}")))?;
        if let Some((at, ty)) = self.w.throws.clone()
            && at == k
        {
            let p = self.w.thrown(k, &ty, self.seed);
            self.w.thrower = name.to_string();
            return Err(Stop::End(End::Throw(p)));
        }
        self.answer(k, callee, s, &args)
    }

    /// Small engine methods builds inline, for when their assembly was not
    /// lifted: what `Mathf` works out, and a struct's fields one by one.
    fn engine(&mut self, callee: &Callee, s: &Shape, args: &[Vec<u8>]) -> R<Option<Vec<u8>>> {
        let m = self.w.metadata.method(callee.method).need("method")?;
        let owner = self.w.rows.method_owner[callee.method as usize];
        let d = self.w.metadata.type_def(owner).need("type")?;
        // UniTask's awaiter is only the task it awaits, and builds inline
        // `GetAwaiter` to its constructor.
        if self.machine.is_some() && d.name == "Awaiter" && m.name == ".ctor" && args.len() == 2 {
            let outer = self.w.rows.enclosing[owner as usize];
            let task = self
                .w
                .metadata
                .type_def(outer)
                .is_some_and(|o| matches!(o.name, "UniTask" | "UniTask`1"));
            if task && s.params[1].by_ref {
                let at = |i: usize| u64::from_le_bytes(args[i][..8].try_into().expect("8"));
                let size = self.w.size(&s.params[1].ty).need("size of a task")?;
                let task = self.w.read(at(1), size).need("a task")?.to_vec();
                self.w.write(at(0), &task);
                return Ok(Some(Vec::new()));
            }
        }
        if d.namespace != "UnityEngine" {
            return Ok(None);
        }
        let floats: Option<Vec<f32>> = args
            .iter()
            .zip(&s.params)
            .skip(usize::from(s.this))
            .map(|(b, u)| match self.value(b, u) {
                V::F4(x) => Some(x),
                _ => None,
            })
            .collect();
        if d.name == "Mathf" {
            let ints: Option<Vec<i32>> = args
                .iter()
                .zip(&s.params)
                .map(|(b, u)| match self.value(b, u) {
                    V::I4(x) => Some(x),
                    _ => None,
                })
                .collect();
            let r = match (m.name, ints.as_deref()) {
                ("Max", Some(&[a, b])) => Some(a.max(b)),
                ("Min", Some(&[a, b])) => Some(a.min(b)),
                ("Clamp", Some(&[x, a, b])) => Some(if x < a { a } else { x.min(b) }),
                _ => None,
            };
            if let Some(r) = r {
                return Ok(Some(r.to_le_bytes().to_vec()));
            }
            let r = match (m.name, floats.as_deref()) {
                ("Max", Some(&[a, b])) => Some(if a > b { a } else { b }),
                ("Min", Some(&[a, b])) => Some(if a < b { a } else { b }),
                ("Clamp", Some(&[x, a, b])) => Some(if x < a {
                    a
                } else if x > b {
                    b
                } else {
                    x
                }),
                ("Clamp01", Some(&[x])) => Some(if x < 0.0 {
                    0.0
                } else if x > 1.0 {
                    1.0
                } else {
                    x
                }),
                _ => None,
            };
            return Ok(r.map(|r| r.to_le_bytes().to_vec()));
        }
        let fields = match d.name {
            "Vector2" => 2,
            "Vector3" => 3,
            "Vector4" | "Quaternion" | "Color" => 4,
            _ => return Ok(None),
        };
        // The machine code reads these from statics, which hold anything here.
        let constant: Option<&[f32]> = match (d.name, m.name) {
            (_, "get_zero") => Some(&[0.0; 4]),
            ("Vector2" | "Vector3" | "Vector4", "get_one") => Some(&[1.0; 4]),
            ("Vector2" | "Vector3", "get_up") => Some(&[0.0, 1.0, 0.0]),
            ("Vector2" | "Vector3", "get_down") => Some(&[0.0, -1.0, 0.0]),
            ("Vector2" | "Vector3", "get_right") => Some(&[1.0, 0.0, 0.0]),
            ("Vector2" | "Vector3", "get_left") => Some(&[-1.0, 0.0, 0.0]),
            ("Vector3", "get_forward") => Some(&[0.0, 0.0, 1.0]),
            ("Vector3", "get_back") => Some(&[0.0, 0.0, -1.0]),
            ("Quaternion", "get_identity") => Some(&[0.0, 0.0, 0.0, 1.0]),
            ("Color", "get_white") => Some(&[1.0; 4]),
            ("Color", "get_black") => Some(&[0.0, 0.0, 0.0, 1.0]),
            ("Color", "get_clear") => Some(&[0.0; 4]),
            _ => None,
        };
        if let Some(c) = constant.filter(|_| !s.this && self.machine.is_some()) {
            return Ok(Some(
                c[..fields].iter().flat_map(|x| x.to_le_bytes()).collect(),
            ));
        }
        let (".ctor", Some(mut v)) = (m.name, floats) else {
            return Ok(None);
        };
        while v.len() < fields {
            // The color's own default is opaque.
            v.push(if d.name == "Color" { 1.0 } else { 0.0 });
        }
        let at = u64::from_le_bytes(args[0][..8].try_into().expect("8"));
        for (i, x) in v.iter().enumerate() {
            self.w.write(at + 4 * i as u64, &x.to_le_bytes());
        }
        Ok(Some(Vec::new()))
    }

    /// Methods whose code the compiler or the runtime supplies.
    fn intrinsic(&mut self, callee: &Callee, s: &Shape, args: &[Vec<u8>]) -> R<Option<Vec<u8>>> {
        let m = self.w.metadata.method(callee.method).need("method")?;
        let owner = self.w.rows.method_owner[callee.method as usize];
        let d = self.w.metadata.type_def(owner).need("type")?;
        let v: Vec<V> = args
            .iter()
            .zip(&s.params)
            .map(|(b, u)| self.value(b, u))
            .collect();
        let pointer = |i: usize| match v.get(i) {
            Some(V::N(p)) => *p,
            _ => 0,
        };
        let out = match (d.namespace, d.name, m.name) {
            ("System", "Object", ".ctor") => Vec::new(),
            // What the lifted code throws where the build calls the runtime's
            // raise: only the type of the exception is compared.
            (
                "System",
                "NullReferenceException" | "OverflowException" | "IndexOutOfRangeException",
                ".ctor",
            ) if v.len() == 1 => Vec::new(),
            ("System.Threading", "Thread" | "Interlocked", "MemoryBarrier") => Vec::new(),
            (
                "System",
                "BitConverter",
                "SingleToInt32Bits" | "Int32BitsToSingle" | "DoubleToInt64Bits"
                | "Int64BitsToDouble",
            ) => args[0].clone(),
            ("System", "String", "get_Length") | ("System", "Array", "get_Length") => {
                let p = pointer(0);
                if p == 0 {
                    return raise("NullReferenceException");
                }
                let at = if d.name == "String" { 16 } else { 24 };
                self.w.word32(p + at).to_le_bytes().to_vec()
            }
            ("System", "String", "get_Chars") => {
                let (p, V::I4(i)) = (pointer(0), &v[1]) else {
                    return Ok(None);
                };
                if p == 0 {
                    return raise("NullReferenceException");
                }
                if *i as u32 >= self.w.word32(p + 16) {
                    return raise("IndexOutOfRangeException");
                }
                self.w
                    .read(p + 20 + 2 * *i as u64, 2)
                    .need("string")?
                    .to_vec()
            }
            ("System", "Math" | "MathF", name) => {
                let r = match v.as_slice() {
                    [V::F8(x)] => math1(name, *x),
                    [V::F4(x)] => math1(name, f64::from(*x)),
                    [V::F8(x), V::F8(y)] => math2(name, *x, *y),
                    [V::F4(x), V::F4(y)] => math2(name, f64::from(*x), f64::from(*y)),
                    _ => None,
                };
                let Some(r) = r else { return Ok(None) };
                self.bytes(&V::F8(r), &s.ret)?
            }
            ("System.Collections.Generic", "List`1", "get_Count")
            | ("System.Collections.Generic", "KeyValuePair`2", "get_Key" | "get_Value") => {
                let p = pointer(0);
                if p == 0 {
                    return raise("NullReferenceException");
                }
                let field = match m.name {
                    "get_Count" => "_size",
                    "get_Key" => "key",
                    _ => "value",
                };
                let ty = self.w.owner(callee).need("collection")?;
                let l = self.w.layouts().of(&ty).need("collection")?;
                let (_, o, t) = l
                    .fields
                    .iter()
                    .find(|(n, _, _)| {
                        self.w
                            .metadata
                            .field(d.field_start + n)
                            .is_some_and(|f| f.name == field)
                    })
                    .need("collection")?;
                let o = u64::from(*o) - if self.w.is_value(&ty) { 16 } else { 0 };
                let n = self.w.size(t).need("collection")?;
                self.w.read(p + o, n).need("collection")?.to_vec()
            }
            ("System.Threading", "Interlocked", "CompareExchange") if args.len() == 3 => {
                let p = pointer(0);
                let u = plain(s.params[0].ty.clone());
                let old = self.w.read(p, self.width(&u)?).need("location")?.to_vec();
                if old == args[2] {
                    self.w.write(p, &args[1]);
                }
                old
            }
            ("System.Collections.Generic", "List`1", "Clear" | "Add") => {
                let ty = self.w.owner(callee).need("list")?;
                let list = pointer(0);
                if list == 0 {
                    return raise("NullReferenceException");
                }
                let at = |i: &Self, name: &str| -> R<u64> {
                    let l = i.w.layouts().of(&ty).need("list")?;
                    l.fields
                        .iter()
                        .find(|(n, _, _)| {
                            i.w.metadata
                                .field(d.field_start + n)
                                .is_some_and(|f| f.name == name)
                        })
                        .map(|(_, o, _)| list + u64::from(*o))
                        .need("list")
                };
                let (items, size, version) = (
                    at(self, "_items")?,
                    at(self, "_size")?,
                    at(self, "_version")?,
                );
                let n = self.w.word32(size);
                let clears = self
                    .native
                    .events
                    .get(self.next)
                    // The list's own array: another may be cleared next.
                    .filter(|e| e.x[0] == self.w.word(items))
                    .and_then(|e| e.callee.clone())
                    .filter(|c| method_name(self.w, c) == "Array.Clear");
                if m.name == "Add" {
                    let element = &s.params[1];
                    let a = self.w.word(items);
                    if a == 0 {
                        // Counted before it looks at the array.
                        let v = self.w.word32(version);
                        self.w.put_word32(version, v.wrapping_add(1));
                        return raise("NullReferenceException");
                    }
                    if u64::from(n) >= self.w.word(a + 24) {
                        // `AddWithResize`, a call of its own.
                        return Ok(None);
                    }
                    let v = self.w.word32(version);
                    self.w.put_word32(version, v.wrapping_add(1));
                    self.w.put_word32(size, n + 1);
                    let width = self.width(element)?;
                    self.w.write(a + 32 + width * u64::from(n), &args[1]);
                } else {
                    let v = self.w.word32(version);
                    self.w.put_word32(version, v.wrapping_add(1));
                    self.w.put_word32(size, 0);
                    if n as i32 > 0
                        && let Some(c) = clears
                    {
                        let array = self.w.word(items).to_le_bytes().to_vec();
                        let args = vec![array, vec![0; 4], n.to_le_bytes().to_vec()];
                        self.call(&c, args, false)?;
                    }
                }
                Vec::new()
            }
            ("System", "Nullable`1", name) => {
                let ty = self.w.owner(callee).need("nullable")?;
                let (inner, has, value) = nullable(self.w, &ty).need("nullable")?;
                let p = pointer(0);
                let size = self.w.size(&inner).need("nullable")?;
                let set = self.w.read(p + has as u64, 1).need("nullable")?[0];
                let held = self
                    .w
                    .read(p + value as u64, size)
                    .need("nullable")?
                    .to_vec();
                match (name, args.len()) {
                    ("get_HasValue", _) => vec![set],
                    ("GetValueOrDefault", 1) => held,
                    ("GetValueOrDefault", 2) => {
                        if set != 0 {
                            held
                        } else {
                            args[1].clone()
                        }
                    }
                    ("get_Value", _) if set != 0 => held,
                    (".ctor", _) => {
                        self.w.write(p + value as u64, &args[1]);
                        self.w.write(p + has as u64, &[1]);
                        Vec::new()
                    }
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(out))
    }

    // Bodies.

    pub fn run(&mut self, callee: &Callee, args: Vec<Vec<u8>>) -> R<Vec<u8>> {
        let (module, body) = self.r.body(callee.method).need("no lifted body")?;
        let s = shape(self.w, callee).need("shape")?;
        let start = self.frame;
        self.depth += 1;
        let mut f = Frame {
            module,
            class: callee.class_args.clone(),
            method: callee.method_args.clone(),
            watch: self.w.watch.filter(|w| w.0 == callee.method).map(|w| w.1),
            args: Vec::new(),
            locals: Vec::new(),
        };
        for (b, u) in args.iter().zip(&s.params) {
            let at = self.push_frame(b.len().max(8) as u64)?;
            self.w.write(at, b);
            f.args.push((at, u.clone()));
        }
        if !body.local_signature.is_null() {
            let cil = &module.assembly.metadata;
            let row = StandAloneSigRow::read(&cil.tables, body.local_signature.rid())
                .map_err(|e| e.to_string())
                .need("locals")?;
            let blob = cil
                .blobs
                .get(row.signature.0)
                .map_err(|e| e.to_string())
                .need("locals")?;
            for l in sig::locals(blob)
                .map_err(|e| e.to_string())
                .need("locals")?
            {
                let u = self.r.sig(module, &l).ok_or_else(|| {
                    Stop::Unclear(format!(
                        "type of a local: {}",
                        self.r.describe_sig(module, &l)
                    ))
                })?;
                let u = TypeUse {
                    ty: self.put_in(&u.ty, &f),
                    ..u
                };
                let n = self.width(&u)?;
                let at = self.push_frame(n.max(8))?;
                f.locals.push((at, u));
            }
        }
        let mut code: Vec<Instruction> = Vec::new();
        let mut index = HashMap::new();
        let mut c = fathom_cil::Cursor::new(body.code);
        while !c.is_empty() {
            let i = Instruction::read(&mut c)
                .map_err(|e| e.to_string())
                .need("instruction")?;
            index.insert(i64::from(i.offset), code.len());
            code.push(i);
        }
        let out = self.interpret(&mut f, &s, &code, &index, &body.clauses);
        self.frame = start;
        self.depth -= 1;
        out
    }

    fn put_in(&self, ty: &Ty, f: &Frame) -> Ty {
        self.w.normal(&Resolver::inst(ty, &f.class, &f.method))
    }

    fn unnamed(&self, what: &str, f: &Frame<'_, 'a>, t: Token) -> Stop {
        Stop::Unclear(format!("{what} token: {}", self.r.describe(f.module, t)))
    }

    fn ty(&self, f: &Frame<'_, 'a>, t: Token) -> R<Ty> {
        let ty = self
            .r
            .ty(f.module, t)
            .ok_or_else(|| self.unnamed("type", f, t))?;
        Ok(self.put_in(&ty, f))
    }

    fn callee(&self, f: &Frame<'_, 'a>, t: Token) -> R<Callee> {
        let c = self
            .r
            .callee(f.module, t)
            .ok_or_else(|| self.unnamed("method", f, t))?;
        Ok(Callee {
            method: c.method,
            class_args: c.class_args.iter().map(|t| self.put_in(t, f)).collect(),
            method_args: c.method_args.iter().map(|t| self.put_in(t, f)).collect(),
        })
    }

    /// A field's owner, its offset in an object (or value) and its type.
    fn field(&self, f: &Frame<'_, 'a>, t: Token) -> R<(Ty, u32, u64, Ty)> {
        if let Some((def, past, ty)) = self.r.extra_field(f.module, t) {
            let owner = self.r.def_ty(def);
            if self.w.is_value(&owner) && self.machine != Some(def) {
                return unclear("a field only the recompiled struct has");
            }
            let l = self.w.layouts().of(&owner).need("layout")?;
            let o = u64::from(l.size).div_ceil(16) * 16 + past;
            return Ok((owner, u32::MAX, o, self.put_in(&ty, f)));
        }
        let (owner, n) = self
            .r
            .field(f.module, t)
            .ok_or_else(|| self.unnamed("field", f, t))?;
        let owner = self.put_in(&owner, f);
        let l = self.w.layouts().of(&owner).need("layout")?;
        let (_, o, ty) = l
            .fields
            .iter()
            .find(|(i, _, _)| *i == n)
            .need("field in its layout")?;
        let o = if self.w.is_value(&owner) { *o - 16 } else { *o };
        Ok((owner, n, u64::from(o), self.w.normal(ty)))
    }

    fn static_field(&mut self, f: &Frame<'_, 'a>, t: Token) -> R<(u64, TypeUse)> {
        let (owner, n) = self
            .r
            .field(f.module, t)
            .ok_or_else(|| self.unnamed("field", f, t))?;
        let owner = self.put_in(&owner, f);
        let (def, args) = self.w.def_and_args(&owner).need("field owner")?;
        let d = self.w.metadata.type_def(def).need("field owner")?;
        let fd = self.w.metadata.field(d.field_start + n).need("field")?;
        let u = self.w.registration.type_use(fd.type_index);
        let ty = self.w.normal(&Resolver::inst(&u.ty, &args, &[]));
        let at = self
            .w
            .static_field(&owner, n)
            .need("static field of its kind")?;
        Ok((at, plain(ty)))
    }

    /// Runs a body, sending what is thrown to its handlers.
    fn interpret(
        &mut self,
        f: &mut Frame<'_, 'a>,
        s: &Shape,
        code: &[Instruction],
        index: &HashMap<i64, usize>,
        clauses: &[fathom_cil::ExceptionClause],
    ) -> R<Vec<u8>> {
        let mut st = Run::default();
        loop {
            // What is thrown, where, and the first clause to ask.
            let (e, pc, mut n) = match self.steps(f, s, code, index, clauses, &mut st) {
                Ok(Some(v)) => return Ok(v),
                Ok(None) => st.thrown.take().need("thrown")?,
                Err(Stop::End(e)) if !clauses.is_empty() => (e, code[st.at - 1].offset, 0),
                Err(e) => return Err(e),
            };
            let covers = |c: &fathom_cil::ExceptionClause| {
                pc >= c.try_offset && pc < c.try_offset + c.try_length
            };
            let mut went = false;
            while n < clauses.len() {
                let c = &clauses[n];
                if !covers(c) {
                    n += 1;
                    continue;
                }
                let seed = self.seed;
                let p = match &e {
                    End::Throw(p) => *p,
                    End::Raise(name) => self.w.raised(name, seed).need("exception by name")?,
                    _ => return Err(Stop::End(e)),
                };
                let to = |o: u32| index.get(&i64::from(o)).copied().need("handler");
                st.stack.clear();
                match c.kind() {
                    fathom_cil::ClauseKind::Catch => {
                        let t = self.ty(f, Token(c.class_token_or_filter))?;
                        let k = self.w.class(&t);
                        if !is_a(self.w, p, k).need("catch")? {
                            n += 1;
                            continue;
                        }
                        st.stack.push(V::N(p));
                        st.caught.insert(n, p);
                        st.at = to(c.handler_offset)?;
                    }
                    fathom_cil::ClauseKind::Filter => {
                        st.stack.push(V::N(p));
                        st.caught.insert(n, p);
                        st.filter = Some((e.clone(), pc, n));
                        st.at = to(c.class_token_or_filter)?;
                    }
                    fathom_cil::ClauseKind::Finally | fathom_cil::ClauseKind::Fault => {
                        st.leaving.push(After::Unwind(e.clone(), pc, n + 1));
                        st.at = to(c.handler_offset)?;
                    }
                    _ => return unclear("clause"),
                }
                if self.depth == 1 {
                    self.w.entered.insert(n);
                }
                went = true;
                break;
            }
            if !went {
                return Err(Stop::End(e));
            }
        }
    }

    #[expect(clippy::too_many_lines)]
    fn steps(
        &mut self,
        f: &mut Frame<'_, 'a>,
        s: &Shape,
        code: &[Instruction],
        index: &HashMap<i64, usize>,
        clauses: &[fathom_cil::ExceptionClause],
        st: &mut Run,
    ) -> R<Option<Vec<u8>>> {
        let Run {
            stack,
            at,
            leaving,
            caught,
            filter,
            thrown,
        } = st;
        let mut constrained: Option<Ty> = None;
        // The branch that led here, in the tested body.
        let mut branch: Option<u32> = None;
        macro_rules! pop {
            () => {
                stack.pop().need("empty stack")?
            };
        }
        macro_rules! pointer {
            () => {
                match pop!() {
                    V::N(p) => p,
                    V::I8(p) => p as u64,
                    V::I4(p) => p as i64 as u64,
                    V::S(b) if b.len() == 8 => u64::from_le_bytes(b.try_into().expect("8")),
                    v => return unclear(format!("address expected, got {v:?}")),
                }
            };
        }
        let prim = |k: u8| plain(Ty::Primitive(k));
        loop {
            self.steps += 1;
            if self.steps > 300_000 {
                return unclear("runs too long here");
            }
            if let Some(m) = &self.w.fault {
                return unclear(m.clone());
            }
            let i = code.get(*at).need("ran off the end")?;
            self.w.reached |= f.watch == Some(i.offset);
            if self.depth == 1 {
                self.w.cover.ran.insert(i.offset);
                if let Some(b) = branch.take() {
                    self.w.cover.ways.insert((b, i.offset));
                }
                branch = crate::aim::branches(i).then_some(i.offset);
            }
            *at += 1;
            let name = i.opcode.name.trim_end_matches(".s");
            let token = match i.operand {
                Operand::Token(t) => t,
                _ => Token(0),
            };
            let goto = |t: i64| -> R<usize> { index.get(&t).copied().need("branch target") };
            match name {
                "nop" | "volatile." | "tail." | "unaligned." | "readonly." | "no." => {}
                "ldarg.0" | "ldarg.1" | "ldarg.2" | "ldarg.3" | "ldarg" | "ldarga" | "starg" => {
                    let n = match i.operand {
                        Operand::Var(n) => usize::from(n),
                        _ => usize::from(name.as_bytes()[6] - b'0'),
                    };
                    let (p, u) = f.args.get(n).cloned().need("argument")?;
                    match name {
                        "ldarga" => stack.push(V::N(p)),
                        "starg" => {
                            let v = pop!();
                            self.store(p, &v, &u)?;
                        }
                        _ => stack.push(self.load(p, &u)?),
                    }
                }
                "ldloc.0" | "ldloc.1" | "ldloc.2" | "ldloc.3" | "ldloc" | "ldloca" | "stloc"
                | "stloc.0" | "stloc.1" | "stloc.2" | "stloc.3" => {
                    let n = match i.operand {
                        Operand::Var(n) => usize::from(n),
                        _ => usize::from(name.as_bytes()[6] - b'0'),
                    };
                    let (p, u) = f.locals.get(n).cloned().need("local")?;
                    if name == "ldloca" {
                        stack.push(V::N(p));
                    } else if name.starts_with("stloc") {
                        let v = pop!();
                        self.store(p, &v, &u)?;
                    } else {
                        stack.push(self.load(p, &u)?);
                    }
                }
                "ldnull" => stack.push(V::N(0)),
                "ldc.i4.m1" => stack.push(V::I4(-1)),
                "ldc.i4" => match i.operand {
                    Operand::I(n) => stack.push(V::I4(n)),
                    _ => return unclear("constant"),
                },
                "ldc.i8" => match i.operand {
                    Operand::I8(n) => stack.push(V::I8(n)),
                    _ => return unclear("constant"),
                },
                "ldc.r4" => match i.operand {
                    Operand::R4(n) => stack.push(V::F4(f32::from_bits(n))),
                    _ => return unclear("constant"),
                },
                "ldc.r8" => match i.operand {
                    Operand::R8(n) => stack.push(V::F8(f64::from_bits(n))),
                    _ => return unclear("constant"),
                },
                _ if name.starts_with("ldc.i4.") => {
                    stack.push(V::I4(i32::from(name.as_bytes()[7] - b'0')));
                }
                "dup" => {
                    let v = stack.last().cloned().need("empty stack")?;
                    stack.push(v);
                }
                "pop" => {
                    pop!();
                }
                "br" => {
                    let Operand::Target(t) = i.operand else {
                        return unclear("branch");
                    };
                    *at = goto(t)?;
                }
                "brfalse" | "brtrue" => {
                    let Operand::Target(t) = i.operand else {
                        return unclear("branch");
                    };
                    let set = match pop!() {
                        V::I4(n) => n != 0,
                        V::I8(n) => n != 0,
                        V::N(n) => n != 0,
                        v => return unclear(format!("condition {v:?}")),
                    };
                    if set == (name == "brtrue") {
                        *at = goto(t)?;
                    }
                }
                "beq" | "bge" | "bgt" | "ble" | "blt" | "bne.un" | "bge.un" | "bgt.un"
                | "ble.un" | "blt.un" => {
                    let Operand::Target(t) = i.operand else {
                        return unclear("branch");
                    };
                    let (b, a) = (pop!(), pop!());
                    if compare(&name[1..], &a, &b)? {
                        *at = goto(t)?;
                    }
                }
                "ceq" | "cgt" | "cgt.un" | "clt" | "clt.un" => {
                    let (b, a) = (pop!(), pop!());
                    stack.push(V::I4(i32::from(compare(&name[1..], &a, &b)?)));
                }
                "switch" => {
                    let Operand::Targets(ts) = &i.operand else {
                        return unclear("switch");
                    };
                    let V::I4(n) = pop!() else {
                        return unclear("switch value");
                    };
                    if let Some(&t) = ts.get(n as u32 as usize) {
                        *at = goto(t)?;
                    }
                }
                "ret" => {
                    let u = &s.ret;
                    if self.width(u)? == 0 && !u.by_ref {
                        return Ok(Some(Vec::new()));
                    }
                    let v = pop!();
                    return self.bytes(&v, u).map(Some);
                }
                "add" | "sub" | "mul" | "div" | "div.un" | "rem" | "rem.un" | "and" | "or"
                | "xor" | "shl" | "shr" | "shr.un" | "add.ovf" | "add.ovf.un" | "sub.ovf"
                | "sub.ovf.un" | "mul.ovf" | "mul.ovf.un" => {
                    let (b, a) = (pop!(), pop!());
                    stack.push(arith(name, a, b)?);
                }
                "neg" => {
                    let v = pop!();
                    stack.push(match v {
                        V::I4(n) => V::I4(n.wrapping_neg()),
                        V::I8(n) => V::I8(n.wrapping_neg()),
                        V::N(n) => V::N(n.wrapping_neg()),
                        V::F4(n) => V::F4(-n),
                        V::F8(n) => V::F8(-n),
                        V::S(_) => return unclear("neg"),
                    });
                }
                "not" => {
                    let v = pop!();
                    stack.push(match v {
                        V::I4(n) => V::I4(!n),
                        V::I8(n) => V::I8(!n),
                        V::N(n) => V::N(!n),
                        _ => return unclear("not"),
                    });
                }
                _ if name.starts_with("conv.") => {
                    let v = pop!();
                    stack.push(convert(name, v)?);
                }
                "ckfinite" => {}
                _ if name.starts_with("ldind.") => {
                    let p = pointer!();
                    stack.push(self.load(p, &prim(kind_of(&name[6..]).need("ldind")?))?);
                }
                _ if name.starts_with("stind.") => {
                    let v = pop!();
                    let p = pointer!();
                    self.store(p, &v, &prim(kind_of(&name[6..]).need("stind")?))?;
                }
                "ldobj" => {
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    stack.push(self.load(p, &plain(t))?);
                }
                "stobj" => {
                    let v = pop!();
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    self.store(p, &v, &plain(t))?;
                }
                "cpobj" => {
                    let from = pointer!();
                    let to = pointer!();
                    let t = plain(self.ty(f, token)?);
                    let v = self.load(from, &t)?;
                    self.store(to, &v, &t)?;
                }
                "initobj" => {
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    let n = self.w.size(&t).need("size")?;
                    if p < 0x1000 {
                        return raise("NullReferenceException");
                    }
                    self.w.write(p, &vec![0; n as usize]);
                }
                "sizeof" => {
                    let t = self.ty(f, token)?;
                    stack.push(V::I4(self.w.size(&t).need("size")? as i32));
                }
                "ldstr" => {
                    let text = f
                        .module
                        .assembly
                        .metadata
                        .user_strings
                        .get(token.0 & 0x00ff_ffff)
                        .map_err(|e| e.to_string())
                        .need("string")?;
                    let p = self.w.literal(&text);
                    stack.push(V::N(p));
                }
                "ldfld" | "ldflda" | "stfld" => {
                    // A static field may be named by an instance opcode.
                    let (owner, _, o, ty) = self.field(f, token)?;
                    let u = plain(ty);
                    let value = (name == "stfld").then(|| stack.pop()).flatten();
                    let object = pop!();
                    if name == "ldfld"
                        && let V::S(b) = &object
                        && self.w.is_value(&owner)
                    {
                        let n = self.width(&u)? as usize;
                        let part = b.get(o as usize..o as usize + n).need("field of a value")?;
                        stack.push(self.value(part, &u));
                        continue;
                    }
                    let p = match object {
                        V::N(p) => p,
                        V::I8(p) => p as u64,
                        // A primitive's own field, on its value.
                        v if name == "ldfld" => {
                            stack.push(v);
                            continue;
                        }
                        _ => return unclear("object of a field"),
                    };
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    match name {
                        "ldfld" => stack.push(self.load(p + o, &u)?),
                        "ldflda" => stack.push(V::N(p + o)),
                        _ => self.store(p + o, &value.need("empty stack")?, &u)?,
                    }
                }
                "ldsfld" | "ldsflda" | "stsfld" => {
                    let (p, u) = self.static_field(f, token)?;
                    match name {
                        "ldsfld" => stack.push(self.load(p, &u)?),
                        "ldsflda" => stack.push(V::N(p)),
                        _ => {
                            let v = pop!();
                            self.store(p, &v, &u)?;
                        }
                    }
                }
                "box" => {
                    let v = pop!();
                    let t = self.ty(f, token)?;
                    if !self.w.is_value(&t) {
                        stack.push(v);
                        continue;
                    }
                    let b = self.bytes(&v, &plain(t.clone()))?;
                    let o = boxed(self.w, &t, &b).need("box")?;
                    stack.push(V::N(o));
                }
                "unbox" | "unbox.any" => {
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    if !self.w.is_value(&t) {
                        self.cast(p, &t)?;
                        stack.push(V::N(p));
                        continue;
                    }
                    if nullable(self.w, &t).is_some() {
                        return unclear("unboxing a nullable");
                    }
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    let k = self.w.class(&t);
                    let have = self.w.word(p);
                    let element = |t: &Ty| self.underlying(t);
                    let held = self.w.class_of.get(&have).cloned().need("boxed object")?;
                    if have != k && element(&held) != element(&t) {
                        return raise("InvalidCastException");
                    }
                    if name == "unbox" {
                        stack.push(V::N(p + 16));
                    } else {
                        stack.push(self.load(p + 16, &plain(t))?);
                    }
                }
                "castclass" => {
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    self.cast(p, &t)?;
                    stack.push(V::N(p));
                }
                "isinst" => {
                    let p = pointer!();
                    let t = self.ty(f, token)?;
                    let k = self.w.class(&t);
                    let yes = p != 0 && is_a(self.w, p, k).need("isinst")?;
                    stack.push(V::N(if yes { p } else { 0 }));
                }
                "newarr" => {
                    let n = match pop!() {
                        V::I4(n) => i64::from(n),
                        V::N(n) => n as i64,
                        V::I8(n) => n,
                        _ => return unclear("array length"),
                    };
                    let t = self.ty(f, token)?;
                    if n < 0 {
                        return raise("OverflowException");
                    }
                    let a =
                        new_array(self.w, &Ty::SzArray(Box::new(t)), n as u64).need("newarr")?;
                    stack.push(V::N(a));
                }
                "ldlen" => {
                    let p = pointer!();
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    stack.push(V::N(self.w.word(p + 24)));
                }
                _ if name.starts_with("ldelem") || name.starts_with("stelem") => {
                    let value = name.starts_with("stelem").then(|| stack.pop()).flatten();
                    let n = match pop!() {
                        V::I4(n) => i64::from(n) as u64,
                        V::N(n) => n,
                        V::I8(n) => n as u64,
                        _ => return unclear("array index"),
                    };
                    let p = pointer!();
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    if n >= self.w.word(p + 24) {
                        return raise("IndexOutOfRangeException");
                    }
                    let u = if token.is_null() {
                        prim(kind_of(&name[7..]).need("element")?)
                    } else {
                        plain(self.ty(f, token)?)
                    };
                    let size = self.width(&u)?;
                    let a = p + 32 + size * n;
                    match value {
                        Some(v) => {
                            if name == "stelem.ref"
                                && let V::N(o) = v
                                && o != 0
                            {
                                let element = self.w.word(self.w.word(p) + class::ELEMENT);
                                if !is_a(self.w, o, element).need("element")? {
                                    return raise("ArrayTypeMismatchException");
                                }
                            }
                            self.store(a, &v, &u)?;
                        }
                        None if name == "ldelema" => stack.push(V::N(a)),
                        None => stack.push(self.load(a, &u)?),
                    }
                }
                "ldtoken" => {
                    let p = match token.table_id() {
                        Some(TableId::TypeDef | TableId::TypeRef | TableId::TypeSpec) => {
                            let t = self.ty(f, token)?;
                            self.w.type_handle(&t)
                        }
                        Some(TableId::Field) => {
                            let (t, n) = self.r.field(f.module, token).need("field")?;
                            self.w.field_handle(&t, n)
                        }
                        _ => {
                            let c = self.callee(f, token)?;
                            self.w.method_info(&c)
                        }
                    };
                    stack.push(V::S(p.to_le_bytes().to_vec()));
                }
                "ldftn" => {
                    let c = self.callee(f, token)?;
                    let p = self.w.method_info(&c);
                    stack.push(V::N(p));
                }
                "ldvirtftn" => {
                    let p = pointer!();
                    let c = self.callee(f, token)?;
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    let k = self.w.word(p);
                    let c = self
                        .w
                        .slot_of(k, &c)
                        .and_then(|s| self.w.slot_method(k, s))
                        .need("ldvirtftn")?;
                    let p = self.w.method_info(&c);
                    stack.push(V::N(p));
                }
                "constrained." => constrained = Some(self.ty(f, token)?),
                "call" | "callvirt" => {
                    let c = self.callee(f, token)?;
                    let mut c = c;
                    let mut is_virtual = name == "callvirt";
                    let s = shape(self.w, &c).need("shape of a call")?;
                    let n = s.params.len();
                    if stack.len() < n {
                        return unclear("too few arguments");
                    }
                    let vs = stack.split_off(stack.len() - n);
                    let mut args = Vec::with_capacity(n);
                    for (k, (v, u)) in vs.iter().zip(&s.params).enumerate() {
                        if k == 0
                            && s.this
                            && let Some(t) = constrained.take()
                        {
                            let V::N(p) = v else {
                                return unclear("constrained call");
                            };
                            if !self.w.is_value(&t) {
                                args.push(self.w.read(*p, 8).need("constrained")?.to_vec());
                                continue;
                            }
                            // The struct's own method, on the struct.
                            let k = self.w.class(&t);
                            let own = self
                                .w
                                .slot_of(k, &c)
                                .and_then(|s| self.w.slot_method(k, s))
                                .need("constrained method")?;
                            let theirs = self.w.owner(&own).is_none_or(|o| !self.w.is_value(&o));
                            if theirs {
                                let b = self
                                    .w
                                    .read(*p, self.w.size(&t).need("size")?)
                                    .need("struct")?;
                                let b = b.to_vec();
                                let o = boxed(self.w, &t, &b).need("box")?;
                                args.push(o.to_le_bytes().to_vec());
                            } else {
                                args.push(p.to_le_bytes().to_vec());
                                c = own;
                                is_virtual = false;
                            }
                            continue;
                        }
                        args.push(self.bytes(v, u)?);
                    }
                    constrained = None;
                    let is_static = !s.this;
                    let r = self.call(&c, args, is_virtual && !is_static)?;
                    if !r.is_empty() {
                        stack.push(self.value(&r, &s.ret));
                    }
                }
                "newobj" => {
                    let c = self.callee(f, token)?;
                    let s = shape(self.w, &c).need("shape of a call")?;
                    let n = s.params.len() - 1;
                    if stack.len() < n {
                        return unclear("too few arguments");
                    }
                    let vs = stack.split_off(stack.len() - n);
                    let owner = self.w.owner(&c).need("constructor")?;
                    if owner == Ty::Primitive(kind::STRING) || matches!(owner, Ty::Array(..)) {
                        return unclear("newobj of a string or array");
                    }
                    let value = self.w.is_value(&owner);
                    let p = if value {
                        let n = self.w.size(&owner).need("size")?;
                        self.push_frame(n)?
                    } else {
                        let k = self.w.class(&owner);
                        let size = u64::from(self.w.word32(k + class::INSTANCE_SIZE));
                        let more = self
                            .w
                            .def_and_args(&owner)
                            .map_or(0, |d| self.r.extra_size(d.0));
                        let size = if more > 0 {
                            size.div_ceil(16) * 16 + more
                        } else {
                            size
                        };
                        let o = self.w.allocate(size);
                        self.w.write(o, &k.to_le_bytes());
                        o
                    };
                    let mut args = vec![p.to_le_bytes().to_vec()];
                    for (v, u) in vs.iter().zip(&s.params[1..]) {
                        args.push(self.bytes(v, u)?);
                    }
                    self.call(&c, args, false)?;
                    if value {
                        stack.push(self.load(p, &plain(owner))?);
                    } else {
                        stack.push(V::N(p));
                    }
                }
                "throw" => {
                    let p = pointer!();
                    if p == 0 {
                        return raise("NullReferenceException");
                    }
                    return Err(Stop::End(End::Throw(p)));
                }
                "leave" => {
                    let Operand::Target(t) = i.operand else {
                        return unclear("leave");
                    };
                    stack.clear();
                    let from = i.offset;
                    let mut blocks = Vec::new();
                    for c in clauses {
                        let inside = |o: i64| {
                            o >= i64::from(c.try_offset)
                                && o < i64::from(c.try_offset + c.try_length)
                        };
                        if c.kind() == fathom_cil::ClauseKind::Finally
                            && inside(i64::from(from))
                            && !inside(t)
                        {
                            blocks.push(goto(i64::from(c.handler_offset))?);
                        }
                    }
                    let to = goto(t)?;
                    if blocks.is_empty() {
                        *at = to;
                    } else {
                        *at = blocks.remove(0);
                        leaving.push(After::Leave(blocks, to));
                    }
                }
                "endfinally" => {
                    let (mut blocks, to) = match leaving.pop().need("endfinally")? {
                        After::Leave(b, t) => (b, t),
                        After::Unwind(e, pc, n) => {
                            *thrown = Some((e, pc, n));
                            return Ok(None);
                        }
                    };
                    if blocks.is_empty() {
                        *at = to;
                    } else {
                        *at = blocks.remove(0);
                        leaving.push(After::Leave(blocks, to));
                    }
                }
                "rethrow" => {
                    // Of the innermost handler around it.
                    let p = clauses
                        .iter()
                        .enumerate()
                        .find(|(_, c)| {
                            i.offset >= c.handler_offset
                                && i.offset < c.handler_offset + c.handler_length
                                && matches!(
                                    c.kind(),
                                    fathom_cil::ClauseKind::Catch | fathom_cil::ClauseKind::Filter
                                )
                        })
                        .and_then(|(n, _)| caught.get(&n))
                        .copied()
                        .need("rethrow")?;
                    return Err(Stop::End(End::Throw(p)));
                }
                "endfilter" => {
                    let yes = match pop!() {
                        V::I4(n) => n != 0,
                        v => return unclear(format!("filter {v:?}")),
                    };
                    let (e, pc, n) = filter.take().need("filter")?;
                    if yes {
                        let p = *caught.get(&n).need("filter")?;
                        stack.clear();
                        stack.push(V::N(p));
                        *at = goto(i64::from(clauses[n].handler_offset))?;
                    } else {
                        *thrown = Some((e, pc, n + 1));
                        return Ok(None);
                    }
                }
                other => return unclear(format!("opcode {other}")),
            }
        }
    }

    fn cast(&mut self, p: u64, t: &Ty) -> R<()> {
        let k = self.w.class(t);
        if p != 0 && !is_a(self.w, p, k).need("castclass")? {
            return raise("InvalidCastException");
        }
        Ok(())
    }
}

fn kind_of(name: &str) -> Option<u8> {
    Some(match name {
        "i1" => kind::I1,
        "u1" => kind::U1,
        "i2" => kind::I2,
        "u2" => kind::U2,
        "i4" => kind::I4,
        "u4" => kind::U4,
        "i8" => kind::I8,
        "i" => kind::I,
        "r4" => kind::R4,
        "r8" => kind::R8,
        "ref" => kind::OBJECT,
        _ => return None,
    })
}

/// Two operands as one kind: integers of 4 or 8 bytes, or floats.
enum Pair {
    W(i32, i32),
    X(i64, i64, bool),
    F(f32, f32),
    D(f64, f64),
}

fn pair(a: &V, b: &V) -> R<Pair> {
    Ok(match (a, b) {
        (V::I4(a), V::I4(b)) => Pair::W(*a, *b),
        (V::I8(a), V::I8(b)) => Pair::X(*a, *b, false),
        // Not IL's rules, but how the C# written from it reads.
        (V::I4(a), V::I8(b)) => Pair::X(i64::from(*a), *b, false),
        (V::I8(a), V::I4(b)) => Pair::X(*a, i64::from(*b), false),
        (V::N(a), V::N(b)) => Pair::X(*a as i64, *b as i64, true),
        (V::N(a), V::I4(b)) => Pair::X(*a as i64, i64::from(*b), true),
        (V::I4(a), V::N(b)) => Pair::X(i64::from(*a), *b as i64, true),
        (V::N(a), V::I8(b)) => Pair::X(*a as i64, *b, true),
        (V::I8(a), V::N(b)) => Pair::X(*a, *b as i64, true),
        (V::F4(a), V::F4(b)) => Pair::F(*a, *b),
        (V::F8(a), V::F8(b)) => Pair::D(*a, *b),
        (V::F4(a), V::F8(b)) => Pair::D(f64::from(*a), *b),
        (V::F8(a), V::F4(b)) => Pair::D(*a, f64::from(*b)),
        _ => return Err(Stop::Wrong(format!("invalid IL: operands {a:?} and {b:?}"))),
    })
}

fn compare(op: &str, a: &V, b: &V) -> R<bool> {
    use std::cmp::Ordering::*;
    let (order, unsigned) = match pair(a, b)? {
        Pair::W(a, b) => (Some(a.cmp(&b)), (a as u32).cmp(&(b as u32))),
        Pair::X(a, b, _) => (Some(a.cmp(&b)), (a as u64).cmp(&(b as u64))),
        Pair::F(a, b) => (a.partial_cmp(&b), Equal),
        Pair::D(a, b) => (a.partial_cmp(&b), Equal),
    };
    let float = matches!(a, V::F4(_) | V::F8(_));
    // Of floats, `.un` holds when they do not compare.
    let test = |want: &[std::cmp::Ordering], un: bool| {
        if float {
            order.map_or(un, |o| want.contains(&o))
        } else if un {
            want.contains(&unsigned)
        } else {
            order.is_some_and(|o| want.contains(&o))
        }
    };
    Ok(match op {
        "eq" => test(&[Equal], false),
        "ne.un" => {
            if float {
                order != Some(Equal)
            } else {
                order != Some(Equal)
            }
        }
        "gt" => test(&[Greater], false),
        "lt" => test(&[Less], false),
        "ge" => test(&[Greater, Equal], false),
        "le" => test(&[Less, Equal], false),
        "gt.un" => test(&[Greater], true),
        "lt.un" => test(&[Less], true),
        "ge.un" => test(&[Greater, Equal], true),
        "le.un" => test(&[Less, Equal], true),
        _ => return unclear(format!("comparison {op}")),
    })
}

fn arith(op: &str, a: V, b: V) -> R<V> {
    if let "shl" | "shr" | "shr.un" = op {
        let n = match b {
            V::I4(n) => n as u32,
            V::N(n) => n as u32,
            V::I8(n) => n as u32,
            _ => return unclear("shift"),
        };
        return Ok(match (a, op) {
            (V::I4(a), "shl") => V::I4(a.wrapping_shl(n)),
            (V::I4(a), "shr") => V::I4(a.wrapping_shr(n)),
            (V::I4(a), _) => V::I4((a as u32).wrapping_shr(n) as i32),
            (V::I8(a), "shl") => V::I8(a.wrapping_shl(n)),
            (V::I8(a), "shr") => V::I8(a.wrapping_shr(n)),
            (V::I8(a), _) => V::I8((a as u64).wrapping_shr(n) as i64),
            (V::N(a), "shl") => V::N(a.wrapping_shl(n)),
            (V::N(a), "shr") => V::N((a as i64).wrapping_shr(n) as u64),
            (V::N(a), _) => V::N(a.wrapping_shr(n)),
            _ => return unclear("shift"),
        });
    }
    macro_rules! float {
        ($a:expr, $b:expr) => {
            match op {
                "add" => $a + $b,
                "sub" => $a - $b,
                "mul" => $a * $b,
                "div" => $a / $b,
                "rem" => $a % $b,
                _ => return unclear(format!("{op} of floats")),
            }
        };
    }
    macro_rules! int {
        ($a:expr, $b:expr, $u:ty, $s:ty) => {{
            let (a, b) = ($a, $b);
            if b == 0 && (op.starts_with("div") || op.starts_with("rem")) {
                // Builds leave this check out by default.
                return unclear("division by zero");
            }
            let checked = |r: Option<$s>| match r {
                Some(r) => Ok(r),
                None => raise("OverflowException"),
            };
            let checked_u = |r: Option<$u>| match r {
                Some(r) => Ok(r as $s),
                None => raise("OverflowException"),
            };
            match op {
                "add" => a.wrapping_add(b),
                "sub" => a.wrapping_sub(b),
                "mul" => a.wrapping_mul(b),
                "div" => a.wrapping_div(b),
                "rem" => a.wrapping_rem(b),
                "div.un" => (a as $u / b as $u) as $s,
                "rem.un" => (a as $u % b as $u) as $s,
                "and" => a & b,
                "or" => a | b,
                "xor" => a ^ b,
                "add.ovf" => checked(a.checked_add(b))?,
                "sub.ovf" => checked(a.checked_sub(b))?,
                "mul.ovf" => checked(a.checked_mul(b))?,
                "add.ovf.un" => checked_u((a as $u).checked_add(b as $u))?,
                "sub.ovf.un" => checked_u((a as $u).checked_sub(b as $u))?,
                "mul.ovf.un" => checked_u((a as $u).checked_mul(b as $u))?,
                _ => return unclear(op),
            }
        }};
    }
    Ok(match pair(&a, &b)? {
        Pair::W(a, b) => V::I4(int!(a, b, u32, i32)),
        Pair::X(a, b, native) => {
            let r = int!(a, b, u64, i64);
            if native { V::N(r as u64) } else { V::I8(r) }
        }
        Pair::F(a, b) => V::F4(float!(a, b)),
        Pair::D(a, b) => V::F8(float!(a, b)),
    })
}

fn convert(op: &str, v: V) -> R<V> {
    let float = match v {
        V::F4(f) => Some(f64::from(f)),
        V::F8(f) => Some(f),
        _ => None,
    };
    let unsigned = op.ends_with(".un");
    // As a 64-bit integer, extended the way the source says.
    let wide = match &v {
        V::I4(n) if unsigned || matches!(op, "conv.u8" | "conv.u") => i64::from(*n as u32),
        V::I4(n) => i64::from(*n),
        V::I8(n) => *n,
        V::N(n) => *n as i64,
        V::S(b) if b.len() == 8 => i64::from_le_bytes(b.clone().try_into().expect("8")),
        V::S(_) => return unclear("conversion of a struct"),
        _ => 0,
    };
    let to = op
        .trim_start_matches("conv.")
        .trim_start_matches("ovf.")
        .trim_end_matches(".un");
    if let Some(x) = float {
        return Ok(match to {
            "r4" => V::F4(match v {
                V::F4(f) => f,
                _ => x as f32,
            }),
            "r8" => V::F8(x),
            _ => {
                if !(x > -2147483649.0 && x < 2147483648.0)
                    || (to.starts_with('u') && x < 0.0)
                    || ((to == "i1" || to == "u1" || to == "i2" || to == "u2") && x.abs() > 127.0)
                {
                    return unclear("float outside the integer's range");
                }
                match to {
                    "i8" | "u8" => V::I8(x as i64),
                    "i" | "u" => V::N(x as i64 as u64),
                    _ => V::I4(x as i64 as i32),
                }
            }
        });
    }
    if op.contains("ovf") {
        let value = if unsigned && !matches!(v, V::I4(_)) {
            i128::from(wide as u64)
        } else {
            i128::from(wide)
        };
        let (low, high) = match to {
            "i1" => (i128::from(i8::MIN), i128::from(i8::MAX)),
            "u1" => (0, i128::from(u8::MAX)),
            "i2" => (i128::from(i16::MIN), i128::from(i16::MAX)),
            "u2" => (0, i128::from(u16::MAX)),
            "i4" => (i128::from(i32::MIN), i128::from(i32::MAX)),
            "u4" => (0, i128::from(u32::MAX)),
            "i8" | "i" => (i128::from(i64::MIN), i128::from(i64::MAX)),
            _ => (0, i128::from(u64::MAX)),
        };
        if value < low || value > high {
            return raise("OverflowException");
        }
    }
    Ok(match to {
        "i1" => V::I4(i32::from(wide as i8)),
        "u1" => V::I4(i32::from(wide as u8)),
        "i2" => V::I4(i32::from(wide as i16)),
        "u2" => V::I4(i32::from(wide as u16)),
        "i4" | "u4" => V::I4(wide as i32),
        "i8" | "u8" => V::I8(wide),
        "i" | "u" => V::N(wide as u64),
        "r4" => V::F4(wide as f32),
        "r8" => V::F8(wide as f64),
        "r" => V::F8(match v {
            V::I4(n) => f64::from(n as u32),
            _ => wide as u64 as f64,
        }),
        _ => return unclear(op),
    })
}

pub fn type_name(w: &World, t: &Ty) -> String {
    match t {
        Ty::Def { def, .. } => w
            .metadata
            .type_def(*def)
            .map_or("?".into(), |d| d.name.into()),
        Ty::GenericInst { def, args, .. } => format!(
            "{}<{}>",
            w.metadata.type_def(*def).map_or("?", |d| d.name),
            args.iter()
                .map(|a| type_name(w, a))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Ty::SzArray(e) => format!("{}[]", type_name(w, e)),
        Ty::Primitive(k) => w
            .rows
            .primitives
            .get(k)
            .and_then(|&t| w.metadata.type_def(t))
            .map_or("?".into(), |d| d.name.into()),
        other => format!("{other:?}"),
    }
}

/// The name of the class of the object at `p`.
pub fn type_name_at(w: &World, p: u64) -> String {
    w.class_of
        .get(&w.word(p))
        .map(|t| type_name(w, t))
        .unwrap_or_default()
}

pub fn method_name(w: &World, c: &Callee) -> String {
    let owner = w.owner(c).map_or("?".into(), |t| type_name(w, &t));
    let name = w.metadata.method(c.method).map_or("?", |m| m.name);
    format!("{owner}.{name}")
}
