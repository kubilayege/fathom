//! Checks lifted IL against the machine code it was lifted from: both run
//! on the same made up inputs, and what they do has to be the same.
//!
//!   difftest <libil2cpp.so> <global-metadata.dat> <dll dir> <assembly>
//!            [--seeds N] [--only Type.Method,...] [--jobs N] [--verbose]
//!            [--mutate] [--throw] [--recompiled <dll> [--state-machines]]
//!
//! `--throw` tests exception handlers: it runs the methods that have any with
//! each of their calls in turn throwing instead of returning. With `--mutate`
//! it breaks instructions of the handlers.
//!
//! `--mutate` checks the check: it breaks one instruction in every body and
//! counts how many of the methods that were the same are now found to differ.
//!
//! `--recompiled` takes the assembly a compiler made from the lifted C# and
//! checks that one's IL. Its state machines are numbered its own way, so they
//! cannot run beside the machine code: `--state-machines` runs each against the
//! lifted one instead.
//!
//! `UNICORN_LIB` names Unicorn's dynamic library.

mod il;
mod machines;
mod native;
mod recompiled;
mod resolve;
mod uc;
mod world;

use fathom_il2cpp::Layout as Rows;
use fathom_il2cpp::image::Image;
use fathom_il2cpp::lift::runtime::Runtime;
use fathom_il2cpp::metadata::{Metadata, NONE};
use fathom_il2cpp::registration::Registration;
use il::{Interp, Stop, method_name};
use native::{End, Machine, shape};
use resolve::Resolver;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use world::*;

#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash, PartialOrd, Ord)]
enum Verdict {
    Same,
    Differs,
    Unclear,
}

struct Args {
    paths: Vec<String>,
    seeds: u64,
    /// Only methods whose names hold one of these.
    only: Vec<String>,
    jobs: usize,
    verbose: bool,
    mutate: bool,
    recompiled: Option<String>,
    machines: bool,
    /// Every call throws in turn.
    throws: bool,
}

impl Args {
    fn skips(&self, name: &str) -> bool {
        !self.only.is_empty() && !self.only.iter().any(|o| name.contains(o.as_str()))
    }
}

fn main() -> Result<(), String> {
    let mut a = Args {
        paths: Vec::new(),
        seeds: 32,
        only: Vec::new(),
        jobs: 4,
        verbose: false,
        mutate: false,
        recompiled: None,
        machines: false,
        throws: false,
    };
    let mut it = std::env::args().skip(1);
    while let Some(s) = it.next() {
        let mut next = || it.next().ok_or(format!("{s} needs a value"));
        match s.as_str() {
            "--seeds" => a.seeds = next()?.parse().map_err(|_| "--seeds")?,
            "--jobs" => a.jobs = next()?.parse().map_err(|_| "--jobs")?,
            "--only" => a.only = next()?.split(',').map(str::to_string).collect(),
            "--verbose" => a.verbose = true,
            "--mutate" => a.mutate = true,
            "--throw" => a.throws = true,
            "--recompiled" => a.recompiled = Some(next()?),
            "--state-machines" => a.machines = true,
            _ => a.paths.push(s),
        }
    }
    let [lib, meta, dlls, assembly] = a.paths.as_slice() else {
        return Err("usage: difftest <lib> <metadata> <dll dir> <assembly>".into());
    };
    let read = |p: &str| std::fs::read(p).map_err(|e| format!("{p}: {e}"));
    let (lib, meta) = (read(lib)?, read(meta)?);
    let image = Image::parse(&lib).map_err(|e| e.to_string())?;
    let metadata = Metadata::parse(&meta).map_err(|e| e.to_string())?;
    let registration = Registration::find(&image, &metadata).map_err(|e| e.to_string())?;
    let rows = Rows::new(&metadata).map_err(|e| e.to_string())?;
    let mut assemblies = HashMap::new();
    for f in std::fs::read_dir(dlls).map_err(|e| e.to_string())? {
        let f = f.map_err(|e| e.to_string())?.path();
        if f.extension().is_some_and(|e| e == "dll") {
            let name = f
                .file_stem()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            assemblies.insert(name, std::fs::read(&f).map_err(|e| e.to_string())?);
        }
    }
    let mut todo = Vec::new();
    for i in 0..metadata.image_count() {
        let Some(im) = metadata.image(i) else {
            continue;
        };
        if im.name.trim_end_matches(".dll") != assembly {
            continue;
        }
        for t in im.type_start..im.type_start + im.type_count {
            let Some(d) = metadata.type_def(t) else {
                continue;
            };
            if d.generic_container != NONE {
                continue;
            }
            for m in d.method_start..d.method_start + u32::from(d.method_count) {
                if metadata
                    .method(m)
                    .is_some_and(|m| m.generic_container == NONE)
                {
                    todo.push(m);
                }
            }
        }
    }
    let world = (&image, &metadata, &registration, &rows);
    let mut compiled = assemblies.clone();
    if let Some(path) = &a.recompiled {
        compiled.insert(assembly.clone(), read(path)?);
    }
    let run =
        |checked: &HashMap<String, Vec<u8>>, todo: &[u32], broken: &HashMap<u32, Mutation>| {
            if a.machines {
                run_machines(world, &assemblies, checked, assembly, todo, &a, broken)
            } else {
                let recompiled = a.recompiled.is_some().then_some(assembly.as_str());
                run_all(world, checked, todo, &a, broken, recompiled)
            }
        };
    if a.machines && a.recompiled.is_none() {
        return Err("--state-machines needs --recompiled".into());
    }
    if a.recompiled.is_some() {
        let r = Resolver::new(&metadata, &registration, &rows, &assemblies, None);
        let machine = |m: u32| {
            let t = rows.method_owner[m as usize];
            metadata
                .type_def(t)
                .is_some_and(|d| d.name.starts_with('<') && d.name.contains(">d"))
        };
        todo.retain(|&m| machine(m) == a.machines && r.body(m).is_some());
    }
    if a.throws {
        let r = Resolver::new(&metadata, &registration, &rows, &compiled, None);
        todo.retain(|&m| r.body(m).is_some_and(|(_, b)| !b.clauses.is_empty()));
    }
    let mut results = run(&compiled, &todo, &HashMap::new());
    if a.mutate {
        let broken = {
            let recompiled = a.recompiled.is_some().then_some(assembly.as_str());
            let r = Resolver::new(&metadata, &registration, &rows, &compiled, recompiled);
            mutations(&r, &compiled, &todo, a.throws)
        };
        let mut changed = compiled.clone();
        for m in broken.values() {
            if let Some(bytes) = changed.get_mut(&m.assembly) {
                bytes[m.at..m.at + m.to.len()].copy_from_slice(&m.to);
            }
        }
        let same: HashSet<u32> = results
            .iter()
            .filter(|r| r.2 == Verdict::Same)
            .map(|r| r.0)
            .collect();
        let todo: Vec<u32> = todo
            .into_iter()
            .filter(|m| same.contains(m) && broken.contains_key(m))
            .collect();
        let mut counts: BTreeMap<(&str, String), usize> = BTreeMap::new();
        for (m, name, v, why) in run(&changed, &todo, &broken) {
            let what = &broken[&m];
            let missed = v == Verdict::Same && why != NOT_REACHED;
            let outcome = match v {
                Verdict::Same if !missed => NOT_REACHED.into(),
                Verdict::Same => "missed".into(),
                Verdict::Differs => "found".into(),
                Verdict::Unclear => "unclear".to_string(),
            };
            *counts.entry((what.kind, outcome)).or_default() += 1;
            if missed && a.verbose {
                println!("missed   {name}: {} at {:#x}", what.kind, what.il);
            }
        }
        for ((kind, v), n) in counts {
            println!("{n:6}  {v}  {kind}");
        }
        return Ok(());
    }
    results.sort_by_key(|r| r.0);
    let mut why: BTreeMap<String, usize> = BTreeMap::new();
    let mut counts: BTreeMap<Verdict, usize> = BTreeMap::new();
    for (_, name, v, reason) in &results {
        *counts.entry(*v).or_default() += 1;
        match v {
            Verdict::Differs => println!("differs  {name}: {reason}"),
            Verdict::Unclear => {
                if a.verbose {
                    println!("unclear  {name}: {reason}");
                }
                let key: String = reason
                    .split([':', ';'])
                    .next()
                    .unwrap_or("")
                    .chars()
                    .filter(|c| !c.is_ascii_digit())
                    .take(50)
                    .collect();
                *why.entry(key).or_default() += 1;
            }
            Verdict::Same if a.verbose => println!("same     {name} {reason}"),
            Verdict::Same => {}
        }
    }
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|w| std::cmp::Reverse(w.1));
    for (r, n) in why.iter().take(40) {
        eprintln!("{n:6}  {r}");
    }
    // How much a "same" rests on: a seed that stops early compares nothing.
    let compared: u64 = results
        .iter()
        .filter(|r| r.2 == Verdict::Same)
        .filter_map(|r| r.3.split('/').next()?.parse::<u64>().ok())
        .sum();
    let same = counts.get(&Verdict::Same).copied().unwrap_or(0) as u64;
    eprintln!(
        "{} methods: {counts:?}, {compared} of {} seeds compared in those that are the same",
        results.len(),
        same * a.seeds
    );
    Ok(())
}

const NOT_REACHED: &str = "not reached";

type Results = Vec<(u32, String, Verdict, String)>;

/// One instruction of a method's body changed into another of its size.
struct Mutation {
    kind: &'static str,
    assembly: String,
    /// Where in the assembly's file, and where in the body.
    at: usize,
    il: u32,
    to: Vec<u8>,
}

/// Picks, for each method, one instruction whose change changes what the
/// code computes.
fn mutations(
    r: &Resolver,
    assemblies: &HashMap<String, Vec<u8>>,
    todo: &[u32],
    throws: bool,
) -> HashMap<u32, Mutation> {
    use fathom_cil::opcodes::{Operand, decode};
    let mut out = HashMap::new();
    for &m in todo {
        let Some((_, body)) = r.body(m) else { continue };
        let Some((name, file)) = assemblies
            .iter()
            .find(|(_, f)| f.as_ptr_range().contains(&body.code.as_ptr()))
        else {
            continue;
        };
        let base = body.code.as_ptr() as usize - file.as_ptr() as usize;
        let Ok(insts) = decode(body.code) else {
            continue;
        };
        let handler = |o: u32| {
            body.clauses
                .iter()
                .any(|c| o >= c.handler_offset && o < c.handler_offset + c.handler_length)
        };
        let options: Vec<(&'static str, u32, Vec<u8>)> = insts
            .iter()
            .filter(|i| !throws || handler(i.offset))
            .filter_map(|i| {
                let (kind, to) = match (i.opcode.value, &i.operand) {
                    (0x16, _) if throws => ("0 for 1", vec![0x17]),
                    (0x17, _) if throws => ("1 for 0", vec![0x16]),
                    (0x18, _) if throws => ("2 for 3", vec![0x19]),
                    (0x14, _) if throws => ("null for 0", vec![0x15]),
                    (0x39, _) => ("branch turned round", vec![0x3a]),
                    (0x3a, _) => ("branch turned round", vec![0x39]),
                    (0x58, _) => ("add for sub", vec![0x59]),
                    (0x59, _) => ("add for sub", vec![0x58]),
                    (0x20, Operand::I(v)) => {
                        let mut to = vec![0x20];
                        to.extend(v.wrapping_add(1).to_le_bytes());
                        ("other int", to)
                    }
                    (0x22, Operand::R4(v)) => {
                        let mut to = vec![0x22];
                        to.extend((f32::from_bits(*v) + 1.5).to_le_bytes());
                        ("other float", to)
                    }
                    (0xfe02, _) => ("greater for less", vec![0xfe, 0x04]),
                    (0xfe04, _) => ("greater for less", vec![0xfe, 0x02]),
                    _ => return None,
                };
                Some((kind, i.offset, to))
            })
            .collect();
        if options.is_empty() {
            continue;
        }
        let k = m.wrapping_mul(0x9e37_79b1) as usize % options.len();
        let (kind, il, to) = options.into_iter().nth(k).expect("in range");
        out.insert(
            m,
            Mutation {
                kind,
                assembly: name.clone(),
                at: base + il as usize,
                il,
                to,
            },
        );
    }
    out
}

type Game<'a> = (
    &'a Image<'a>,
    &'a Metadata<'a>,
    &'a Registration<'a>,
    &'a Rows,
);

fn run_all(
    (image, metadata, registration, rows): Game,
    assemblies: &HashMap<String, Vec<u8>>,
    todo: &[u32],
    a: &Args,
    broken: &HashMap<u32, Mutation>,
    recompiled: Option<&str>,
) -> Results {
    let next = AtomicUsize::new(0);
    let mut results: Results = Vec::new();
    std::thread::scope(|s| {
        let threads: Vec<_> = (0..a.jobs)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(s, || -> Result<Vec<_>, String> {
                        let rt = Runtime::new(image, metadata, registration);
                        let r = Resolver::new(metadata, registration, rows, assemblies, recompiled);
                        let mut w = World::new(rt, metadata, registration, rows);
                        let mut machine = Machine::new(&mut w, image)?;
                        let mut out = Vec::new();
                        loop {
                            let k = next.fetch_add(1, Ordering::Relaxed);
                            let Some(&m) = todo.get(k) else { break };
                            let callee = Callee {
                                method: m,
                                class_args: Vec::new(),
                                method_args: Vec::new(),
                            };
                            let name = method_name(&w, &callee);
                            if a.skips(&name) {
                                continue;
                            }
                            if r.body(m).is_none() {
                                continue;
                            }
                            w.watch = broken.get(&m).map(|b| (m, b.il));
                            w.reached = false;
                            let (v, why) = check(&mut w, &r, &mut machine, &callee, a);
                            let why = if w.watch.is_some() && !w.reached {
                                NOT_REACHED.into()
                            } else {
                                why
                            };
                            out.push((m, name, v, why));
                        }
                        Ok(out)
                    })
                    .expect("thread")
            })
            .collect();
        for t in threads {
            match t.join() {
                Ok(Ok(r)) => results.extend(r),
                Ok(Err(e)) => eprintln!("error: {e}"),
                Err(_) => eprintln!("error: a worker panicked"),
            }
        }
    });
    results
}

/// Every iterator the C# has as `yield`, beside the lifted one.
fn run_machines(
    (image, metadata, registration, rows): Game,
    lifted: &HashMap<String, Vec<u8>>,
    compiled: &HashMap<String, Vec<u8>>,
    assembly: &str,
    todo: &[u32],
    a: &Args,
    broken: &HashMap<u32, Mutation>,
) -> Results {
    let rt = Runtime::new(image, metadata, registration);
    let mut w = World::new(rt, metadata, registration, rows);
    let r = Resolver::new(metadata, registration, rows, lifted, None);
    let c = Resolver::new(metadata, registration, rows, compiled, Some(assembly));
    let mut out = Vec::new();
    for &m in todo {
        let t = rows.method_owner[m as usize];
        let Some(it) = machines::state_machine(metadata, t).filter(|it| it.move_next == m) else {
            continue;
        };
        let generic = metadata
            .type_def(t)
            .is_none_or(|d| d.generic_container != NONE);
        if r.body(it.move_next).is_none() {
            continue;
        }
        let outer = metadata
            .type_def(rows.enclosing[t as usize])
            .map_or("", |d| d.name);
        let kind = if it.is_async { " async" } else { "" };
        let name = format!(
            "{outer}.{}{kind}",
            metadata.type_def(t).map_or("", |d| d.name)
        );
        if a.skips(&name) {
            continue;
        }
        if generic || !c.made(t) {
            // Written as the class it is, or not found again.
            if a.verbose {
                let why = if generic { "generic" } else { "not in the C#" };
                eprintln!("left out {name}: {why}");
            }
            continue;
        }
        w.watch = broken.get(&m).map(|b| (m, b.il));
        w.reached = false;
        let (v, mut why) = over_seeds(a, |seed| machines::trial(&mut w, &r, &c, it, seed));
        if w.watch.is_some() && !w.reached {
            why = NOT_REACHED.into();
        }
        out.push((it.move_next, name, v, why));
    }
    out
}

/// Runs one method on every seed: it differs when one run does, and is the
/// same when some run said so and none differed.
fn check<'a>(
    w: &mut World<'a>,
    r: &Resolver<'a>,
    machine: &mut Machine,
    callee: &Callee,
    a: &Args,
) -> (Verdict, String) {
    let at = w.rt.method_addresses.get(&callee.method).copied();
    let (v, why) = if a.throws {
        throwing(w, r, machine, callee, a)
    } else {
        over_seeds(a, |seed| trial(w, r, machine, callee, seed))
    };
    match v {
        Verdict::Differs => (v, format!("{:#x} {why}", at.unwrap_or(0))),
        _ => (v, why),
    }
}

/// Every call throws in turn, something each time else.
fn throwing<'a>(
    w: &mut World<'a>,
    r: &Resolver<'a>,
    machine: &mut Machine,
    callee: &Callee,
    a: &Args,
) -> (Verdict, String) {
    let Some((module, body)) = r.body(callee.method) else {
        return (Verdict::Unclear, "no body".into());
    };
    let clauses = body.clauses.len();
    let mut types: Vec<fathom_il2cpp::registration::Ty> = Vec::new();
    for c in &body.clauses {
        if c.kind() == fathom_cil::ClauseKind::Catch
            && let Some(t) = r.ty(module, fathom_cil::tables::Token(c.class_token_or_filter))
            && !types.contains(&t)
        {
            types.push(t);
        }
    }
    for n in [
        "InvalidOperationException",
        "OperationCanceledException",
        "Exception",
        "IOException",
    ] {
        if let Some(t) = w.named_type(n)
            && !types.contains(&t)
        {
            types.push(t);
        }
    }
    w.entered.clear();
    w.landed.clear();
    let (mut same, mut thrown, mut unclear) = (0, 0, BTreeMap::<String, usize>::new());
    let mut wrong = None;
    'all: for seed in 0..a.seeds {
        for k in 0..41usize {
            // First as it is, then with a call that throws.
            w.throws = k.checked_sub(1).map(|k| {
                let n = Rng::new(&[seed, k as u64, 5]).below(types.len() as u64);
                (k, types[n as usize].clone())
            });
            w.threw = false;
            w.thrower.clear();
            match trial(w, r, machine, callee, seed) {
                Ok(_) => {
                    if w.threw {
                        same += 1;
                        thrown += 1;
                    } else if k > 0 {
                        break;
                    }
                }
                Err(Stop::Unclear(m)) => {
                    *unclear.entry(m).or_default() += 1;
                    if k > 0 && !w.threw {
                        break;
                    }
                }
                Err(e) => {
                    let m = match e {
                        Stop::Wrong(m) => m,
                        e => format!("{e:?}"),
                    };
                    let what = w.throws.as_ref().map_or("no throw".into(), |(k, t)| {
                        format!("call {k} ({}) throws {}", w.thrower, il::type_name(w, t))
                    });
                    wrong = Some(format!("seed {seed}, {what}: {m}"));
                    break 'all;
                }
            }
        }
    }
    w.throws = None;
    let first = unclear
        .iter()
        .max_by_key(|u| u.1)
        .map(|u| format!("{} x{}", u.0, u.1))
        .unwrap_or_default();
    let cover = format!(
        "[{} of {clauses} clauses entered, {} pads, {thrown} throws]",
        w.entered.len(),
        w.landed.len()
    );
    match wrong {
        Some(m) => (Verdict::Differs, format!("{cover} {m}")),
        None if same > 0 => (Verdict::Same, format!("{same}/{} {cover} {first}", same)),
        None => (Verdict::Unclear, format!("{first} {cover}")),
    }
}

fn over_seeds(a: &Args, mut trial: impl FnMut(u64) -> Result<usize, Stop>) -> (Verdict, String) {
    let mut unclear = String::new();
    let mut same = 0;
    for seed in 0..a.seeds {
        match trial(seed) {
            Ok(_) => same += 1,
            Err(Stop::Unclear(m)) => {
                if a.verbose && a.only.len() == 1 {
                    println!("  seed {seed}: unclear: {m}");
                }
                unclear = m;
            }
            Err(Stop::Wrong(m)) => {
                return (Verdict::Differs, format!("seed {seed}: {m}"));
            }
            Err(other) => return (Verdict::Differs, format!("seed {seed}: {other:?}")),
        }
    }
    if same > 0 {
        (Verdict::Same, format!("{same}/{} {unclear}", a.seeds))
    } else {
        (Verdict::Unclear, unclear)
    }
}

fn trial<'a>(
    w: &mut World<'a>,
    r: &Resolver<'a>,
    machine: &mut Machine,
    callee: &Callee,
    seed: u64,
) -> Result<usize, Stop> {
    let bad = Stop::Unclear;
    let address = *w
        .rt
        .method_addresses
        .get(&callee.method)
        .ok_or_else(|| bad("no code".into()))?;
    let end = match w.rt.image.eh_info(address) {
        Some(e) if e.pc_begin <= address && address < e.pc_end => e.pc_end,
        _ => w.rt.next_start(address).unwrap_or(address + 4),
    };
    let s = shape(w, callee).ok_or_else(|| bad("shape".into()))?;
    let inputs = |w: &mut World| -> Vec<Vec<u8>> {
        w.reset();
        let mut rng = Rng::new(&[seed, u64::from(callee.method)]);
        let args = s
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if p.by_ref {
                    let mut v = w.make(&p.ty, 3, &mut rng, Arena::Test);
                    // C# has to set an `out` parameter before anything else
                    // can happen; the machine code need not.
                    if p.attrs & 3 == 2 {
                        v.fill(0);
                    }
                    return w.place(&v).to_le_bytes().to_vec();
                }
                if s.this && i == 0 {
                    return w
                        .object_of(&p.ty, 4, &mut rng, Arena::Test)
                        .to_le_bytes()
                        .to_vec();
                }
                w.make(&p.ty, 3, &mut rng, Arena::Test)
            })
            .collect();
        w.record();
        args
    };
    let mut hints = HashMap::new();
    for _ in 0..40 {
        let args = inputs(w);
        if let Some(f) = w.fault.clone() {
            return Err(bad(f));
        }
        if s.this && args[0] == [0; 8] {
            return Err(bad("no object to call it on".into()));
        }
        let native = machine.run(w, address, end, &s, &args, &hints, seed);
        machine.after();
        let native = native.map_err(|e| bad(format!("native, {e}")))?;
        let args = inputs(w);
        let mut i = Interp::new(w, r, &native, seed);
        let ended = match i.run(callee, args) {
            Ok(v) => {
                if native.end != End::Return {
                    return Err(Stop::Wrong(format!(
                        "there {}, here it returns{}",
                        end_name(i.w, &native.end),
                        pending(&i)
                    )));
                }
                i.same_value(&native.value, &v, &s.ret, None)
                    .map_err(|m| Stop::Wrong(format!("result: {m}")))?;
                None
            }
            Err(Stop::Hint(k, c)) => {
                if hints.insert(k, c.clone()) == Some(c) {
                    return Err(bad("call of two shapes".into()));
                }
                continue;
            }
            Err(Stop::End(e)) => Some(e),
            Err(other) => return Err(other),
        };
        same_end(&mut i, &ended.unwrap_or(End::Return))?;
        return Ok(native.events.len());
    }
    Err(bad("too many hints".into()))
}

/// Whether a run that `ended` so did all the other one did.
fn same_end(i: &mut Interp, ended: &End) -> Result<(), Stop> {
    let there = &i.native.end;
    if i.calls_left() > 0 {
        return Err(Stop::Wrong(format!(
            "{}{}",
            end_name(i.w, ended),
            pending(i)
        )));
    }
    match (there, ended) {
        (End::Return, End::Return) => {}
        (End::Cut(why), _) => return Err(Stop::Unclear(why.clone())),
        (End::Raise(a), End::Raise(b)) if a == b => {}
        // Written out as `throw new` where the runtime's raise
        // shares its code with others.
        (End::Raise(a), End::Throw(b)) | (End::Throw(b), End::Raise(a))
            if il::type_name_at(i.w, *b) == *a => {}
        (End::Throw(a), End::Throw(b)) => {
            let u = plain(fathom_il2cpp::registration::Ty::Primitive(
                fathom_il2cpp::registration::kind::OBJECT,
            ));
            i.same_value(&a.to_le_bytes(), &b.to_le_bytes(), &u, None)
                .map_err(|m| Stop::Wrong(format!("thrown: {m}")))?;
        }
        _ => {
            return Err(Stop::Wrong(format!(
                "there {}, here {}",
                end_name(i.w, there),
                end_name(i.w, ended)
            )));
        }
    }
    i.same_state(None)
        .map_err(|m| Stop::Wrong(format!("at the end: {m}")))
}

fn pending(i: &Interp) -> String {
    let n = i.calls_left();
    if n == 0 {
        return String::new();
    }
    let e = &i.native.events[i.native.events.len() - n];
    format!(", {n} calls left, next {}", i.describe(e))
}

fn end_name(w: &World, e: &End) -> String {
    match e {
        End::Return => "it returns".into(),
        End::Throw(p) => {
            let t = w.class_of.get(&w.word(*p)).map(|t| il::type_name(w, t));
            format!("it throws {}", t.unwrap_or_default())
        }
        End::Raise(n) => format!("it raises {n}"),
        End::Cut(why) => format!("it was followed no further: {why}"),
    }
}
