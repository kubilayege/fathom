//! IL2CPP builds as .NET assemblies.
//!
//! An IL2CPP build keeps the definitions of the assemblies it compiled in
//! `global-metadata.dat` and their code, compiled to machine code, in
//! `libil2cpp.so`. This crate reads both and writes the assemblies back as
//! ECMA-335 images, so the managed decompiler reads an IL2CPP build the same
//! way it reads any other assembly.

pub mod assemblies;
mod attributes;
pub mod csharp;
pub mod fingerprint;
pub mod image;
pub mod lift;
pub mod metadata;
pub mod registration;
mod replay;

pub type Result<T> = std::result::Result<T, String>;

/// Why no method of an App Store copy has a body.
pub const ENCRYPTED: &str = "the code is encrypted (an iOS app as downloaded from the App Store)";

pub use assemblies::{Layout, Written};

/// Every assembly of a build, with `throw null` method bodies.
pub fn write_assemblies(library: &[u8], metadata: &[u8]) -> Result<Vec<Written>> {
    let image = image::Image::parse(library)?;
    let metadata = metadata::Metadata::parse(metadata)?;
    let registration = registration::Registration::find(&image, &metadata)?;
    let layout = Layout::new(&metadata)?;
    (0..metadata.image_count())
        .map(|i| assemblies::write(&metadata, &registration, &layout, i, &mut |_, _| None))
        .collect()
}

/// Every assembly of a build, with the bodies of the methods of the images
/// `lift` accepts (by name) lifted from their ARM64 code.
///
/// Most of the time goes to analysing bodies that turn out not to lift. So
/// first worker threads, each with a decompiler of its own, find out in
/// parallel which bodies lift (dealt round-robin, long ones first); then
/// the bodies that do are lifted again in order, as the assemblies are
/// written, and the others are not analysed again.
pub fn write_assemblies_lifted(
    library: &[u8],
    metadata: &[u8],
    lift: &dyn Fn(&str) -> bool,
) -> Result<(Vec<Written>, lift::Stats)> {
    let parsed = metadata::Metadata::parse(metadata)?;
    let chosen: Vec<bool> = (0..parsed.image_count())
        .map(|i| {
            lift(
                parsed
                    .image(i)
                    .map_or("", |im| im.name)
                    .trim_end_matches(".dll"),
            )
        })
        .collect();
    let layout = Layout::new(&parsed)?;
    let lifted = write_assemblies_lifting(library, metadata, &|m| {
        layout
            .methods
            .get(m as usize)
            .is_some_and(|&(image, _)| chosen.get(image as usize) == Some(&true))
    })?;
    Ok((lifted.written, lifted.stats))
}

/// What [`write_assemblies_lifting`] wrote and learnt.
pub struct Lifted {
    pub written: Vec<Written>,
    pub stats: lift::Stats,
    /// Each method whose body was to be lifted (metadata index): `None`
    /// when it lifted, or why not (with where its code is, when it has
    /// some, and that code's length).
    pub outcomes: fathom_cil::det::HashMap<u32, Option<lift::Failure>>,
}

/// Every assembly of a build, with the bodies of the methods `lift`
/// accepts (by metadata method index) lifted from their ARM64 code.
///
/// Most of the time goes to analysing bodies that turn out not to lift. So
/// first worker threads, each with a decompiler of its own, find out in
/// parallel which bodies lift (dealt round-robin, long ones first); then
/// the bodies that do are lifted again in order, as the assemblies are
/// written, and the others are not analysed again.
pub fn write_assemblies_lifting(
    library: &[u8],
    metadata: &[u8],
    lift: &(dyn Fn(u32) -> bool + Sync),
) -> Result<Lifted> {
    let image = image::Image::parse(library)?;
    if image.is_encrypted() {
        return Err(ENCRYPTED.into());
    }
    let metadata = metadata::Metadata::parse(metadata)?;
    let registration = registration::Registration::find(&image, &metadata)?;
    let layout = Layout::new(&metadata)?;
    let mut chosen: Vec<u32> = (0..metadata.method_count())
        .filter(|&m| lift(m))
        .filter_map(|m| layout.methods.get(m as usize).map(|&(image, _)| image))
        .collect();
    chosen.sort_unstable();
    chosen.dedup();
    // FATHOM_LIFT_SEQUENTIAL=1 lifts every body in order, without the
    // parallel pass: to compare with it.
    let ahead = if std::env::var_os("FATHOM_LIFT_SEQUENTIAL").is_some() {
        Ahead::default()
    } else {
        lift_ahead(
            library,
            &image,
            &metadata,
            &registration,
            &layout,
            &chosen,
            lift,
        )?
    };
    let mut lifter = lift::Lifter::new(library, &image, &metadata, &registration)?;
    ahead.give(&mut lifter);
    // What this build proves of UniTask, for the C# writer (written as
    // those methods' bodies in the otherwise body-less UniTask assembly).
    let proven = lifter.unitask_facts();
    let mut written = Vec::new();
    let mut outcomes = fathom_cil::det::HashMap::default();
    for i in 0..metadata.image_count() {
        written.push(assemblies::write(
            &metadata,
            &registration,
            &layout,
            i,
            &mut |e, m| {
                if lift(m) {
                    let before = (lifter.stats.failures.len(), lifter.stats.uncompiled.len());
                    let body = lifter.body(e, m);
                    let failure = match body {
                        Some(_) => None,
                        None => Some(
                            lifter.stats.failures[before.0..]
                                .last()
                                .or(lifter.stats.uncompiled[before.1..].last())
                                .cloned()
                                .unwrap_or_else(|| lift::Failure {
                                    assembly: String::new(),
                                    type_name: String::new(),
                                    method: String::new(),
                                    signature: String::new(),
                                    token: metadata.method(m).map_or(0, |d| d.token),
                                    address: None,
                                    code_size: 0,
                                    reason: "not lifted on request (FATHOM_LIFT_ONLY)".into(),
                                }),
                        ),
                    };
                    outcomes.insert(m, failure);
                    body
                } else {
                    proven.get(&m).and_then(|p| lifter.proven_body(e, p))
                }
            },
        )?);
    }
    Ok(Lifted {
        written,
        stats: lifter.stats,
        outcomes,
    })
}

/// Like [`write_assemblies_lifting`], starting from top-level metadata types
/// `tops` and closing `tops` over same-assembly type references in metadata and
/// lifted method bodies so each selected assembly is self-contained.
pub(crate) fn write_assemblies_lifting_closed(
    library: &[u8],
    metadata: &[u8],
    tops: &mut fathom_cil::det::HashSet<u32>,
    top_of: &[u32],
    type_by_row: &fathom_cil::det::HashMap<(u32, u32), u32>,
) -> Result<Lifted> {
    let image = image::Image::parse(library)?;
    if image.is_encrypted() {
        return Err(ENCRYPTED.into());
    }
    let parsed = metadata::Metadata::parse(metadata)?;
    let registration = registration::Registration::find(&image, &parsed)?;
    let layout = Layout::new(&parsed)?;

    let mut chosen: Vec<u32> = tops
        .iter()
        .filter_map(|&t| layout.types.get(t as usize).map(|&(img, _)| img))
        .collect();
    chosen.sort_unstable();
    chosen.dedup();

    // 1. Metadata closure before screening/lifting: pull in same-assembly types
    //    referenced by signatures, base types, interfaces, constraints, and
    //    attributes so they are screened and lifted in the first pass.
    for &i in &chosen {
        let stub = assemblies::write(&parsed, &registration, &layout, i, &mut |_, _| None)?;
        let initial_rids: fathom_cil::det::HashSet<u32> = tops
            .iter()
            .filter_map(|&t| {
                let &(img, rid) = layout.types.get(t as usize)?;
                (img == i).then_some(rid)
            })
            .collect();
        let closed_rids = csharp::close_module_types(&stub.bytes, &initial_rids, false);
        for rid in closed_rids {
            if let Some(&t) = type_by_row.get(&(i, rid)) {
                tops.insert(t);
            }
        }
    }

    let method_in_tops = |m: u32, cur: &fathom_cil::det::HashSet<u32>| -> bool {
        layout
            .method_owner
            .get(m as usize)
            .and_then(|&owner| top_of.get(owner as usize))
            .is_some_and(|top| cur.contains(top))
    };

    let sequential = std::env::var_os("FATHOM_LIFT_SEQUENTIAL").is_some();
    let mut lifter = lift::Lifter::new(library, &image, &parsed, &registration)?;
    if !sequential {
        let lifted_vec: Vec<bool> = (0..parsed.method_count() as usize)
            .map(|m| method_in_tops(m as u32, tops))
            .collect();
        lift_ahead(
            library,
            &image,
            &parsed,
            &registration,
            &layout,
            &chosen,
            &|m| lifted_vec[m as usize],
        )?
        .give(&mut lifter);
    }

    let record_lift = |e: &mut assemblies::Emitter<'_>,
                       m: u32,
                       lifter: &mut lift::Lifter<'_>,
                       outcomes: &mut fathom_cil::det::HashMap<u32, Option<lift::Failure>>|
     -> Option<fathom_cil::write::Body> {
        let before = (lifter.stats.failures.len(), lifter.stats.uncompiled.len());
        let body = lifter.body(e, m);
        let failure = match body {
            Some(_) => None,
            None => Some(
                lifter.stats.failures[before.0..]
                    .last()
                    .or(lifter.stats.uncompiled[before.1..].last())
                    .cloned()
                    .unwrap_or_else(|| lift::Failure {
                        assembly: String::new(),
                        type_name: String::new(),
                        method: String::new(),
                        signature: String::new(),
                        token: parsed.method(m).map_or(0, |d| d.token),
                        address: None,
                        code_size: 0,
                        reason: "not lifted on request (FATHOM_LIFT_ONLY)".into(),
                    }),
            ),
        };
        outcomes.insert(m, failure);
        body
    };

    let proven = lifter.unitask_facts();
    let chosen_set: fathom_cil::det::HashSet<u32> = chosen.iter().copied().collect();
    let mut written: Vec<Option<Written>> = (0..parsed.image_count()).map(|_| None).collect();
    let mut pending: fathom_cil::det::HashMap<u32, assemblies::Pending<'_>> =
        fathom_cil::det::HashMap::default();
    let mut outcomes = fathom_cil::det::HashMap::default();
    for i in 0..parsed.image_count() {
        let mut cb = |e: &mut assemblies::Emitter<'_>, m: u32| {
            if method_in_tops(m, tops) {
                record_lift(e, m, &mut lifter, &mut outcomes)
            } else {
                proven.get(&m).and_then(|p| lifter.proven_body(e, p))
            }
        };
        if chosen_set.contains(&i) {
            pending.insert(
                i,
                assemblies::start(&parsed, &registration, &layout, i, &mut cb)?,
            );
        } else {
            written[i as usize] = Some(assemblies::write(
                &parsed,
                &registration,
                &layout,
                i,
                &mut cb,
            )?);
        }
    }

    // 2. Post-lift body closure: lifted IL bodies may call or reference
    //    same-assembly types absent from metadata signatures (e.g. static
    //    extension methods or helper classes). Pull those in, screen only the
    //    new methods, and patch only the newly added method bodies into the
    //    affected pending assemblies so already-lifted methods are never
    //    re-lifted.
    let mut to_check = chosen.clone();
    loop {
        let mut newly_added_tops = fathom_cil::det::HashSet::default();
        let mut changed_images = Vec::new();
        for &i in &to_check {
            let initial_rids: fathom_cil::det::HashSet<u32> = tops
                .iter()
                .filter_map(|&t| {
                    let &(img, rid) = layout.types.get(t as usize)?;
                    (img == i).then_some(rid)
                })
                .collect();
            let snapshot = pending[&i].snapshot();
            let closed_rids = csharp::close_module_types(&snapshot, &initial_rids, true);
            let mut image_changed = false;
            for rid in closed_rids {
                if !initial_rids.contains(&rid)
                    && let Some(&t) = type_by_row.get(&(i, rid))
                    && tops.insert(t)
                {
                    newly_added_tops.insert(t);
                    image_changed = true;
                }
            }
            if image_changed {
                changed_images.push(i);
            }
        }
        if changed_images.is_empty() {
            break;
        }
        let mut new_methods_by_image: fathom_cil::det::HashMap<u32, Vec<u32>> =
            fathom_cil::det::HashMap::default();
        for m in 0..parsed.method_count() {
            if method_in_tops(m, &newly_added_tops)
                && let Some(&(img, _)) = layout.methods.get(m as usize)
            {
                new_methods_by_image.entry(img).or_default().push(m);
            }
        }
        if !sequential {
            let new_methods: Vec<bool> = (0..parsed.method_count() as usize)
                .map(|m| method_in_tops(m as u32, &newly_added_tops))
                .collect();
            lift_ahead(
                library,
                &image,
                &parsed,
                &registration,
                &layout,
                &changed_images,
                &|m| new_methods[m as usize],
            )?
            .give(&mut lifter);
        }
        for &i in &changed_images {
            let Some(methods) = new_methods_by_image.get(&i) else {
                continue;
            };
            if let Some(p) = pending.get_mut(&i) {
                p.patch_methods(methods, &mut |e, m| {
                    record_lift(e, m, &mut lifter, &mut outcomes)
                });
            }
        }
        to_check = changed_images;
    }

    for &i in &chosen {
        if let Some(p) = pending.remove(&i) {
            written[i as usize] = Some(p.finish());
        }
    }
    let written: Vec<Written> = written
        .into_iter()
        .map(|w| w.expect("every image"))
        .collect();

    Ok(Lifted {
        written,
        stats: lifter.stats,
        outcomes,
    })
}

/// Code this long (in bytes) takes long enough to analyse to start first.
const BIG: u64 = 4096;

/// The methods `thread` of `threads` lifts, of `sizes` (method, code
/// size, in order): longest first, each to the thread with the least work
/// so far ([`cost`]), ties to the lowest
/// thread. The same on every run for the same thread count.
fn share(sizes: &[(u32, u64)], threads: usize, thread: usize) -> fathom_cil::det::HashSet<u32> {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|&k| std::cmp::Reverse(sizes[k].1));
    let mut load = vec![0u64; threads.max(1)];
    let mut mine = fathom_cil::det::HashSet::default();
    for k in order {
        let (least, _) = load
            .iter()
            .enumerate()
            .min_by_key(|&(t, &l)| (l, t))
            .expect("one thread");
        load[least] += cost(sizes[k].1);
        if least == thread {
            mine.insert(sizes[k].0);
        }
    }
    mine
}

/// How many decompiler sessions over a library of `library` bytes fit in
/// half of this machine's memory: each has its own copy of the library, and
/// grows by some hundred megabytes over the bodies it analyses.
fn memory_threads(library: u64) -> usize {
    let each = (768 << 20) + 4 * library;
    let memory = physical_memory().unwrap_or(16 << 30);
    (memory / 2 / each).max(1) as usize
}

fn physical_memory() -> Option<u64> {
    if cfg!(target_os = "macos") {
        let out = std::process::Command::new("sysctl")
            .args(["-n", "hw.memsize"])
            .output()
            .ok()?;
        return String::from_utf8(out.stdout).ok()?.trim().parse().ok();
    }
    let info = std::fs::read_to_string("/proc/meminfo").ok()?;
    let line = info.lines().find(|l| l.starts_with("MemTotal:"))?;
    let kilobytes: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kilobytes << 10)
}

/// How long a body of `size` bytes takes to analyse, roughly: longer ones
/// take longer per byte, except that the longest are mostly tables.
fn cost(size: u64) -> u64 {
    let size = size.min(5000);
    256 + size + size * size / 256
}

/// What lifting ahead of writing found.
#[derive(Default)]
struct Ahead {
    /// Each method's body, or why it does not lift.
    bodies: Vec<(u32, std::result::Result<replay::Recorded, String>)>,
    /// Shared code some body named and another could not, with the method
    /// it is ([`lift::Lifter::learn`]).
    learned: std::collections::BTreeMap<u64, u32>,
}

impl Ahead {
    /// Hands `lifter`, which writes the bodies, what was found.
    fn give(self, lifter: &mut lift::Lifter<'_>) {
        for (code, method) in self.learned {
            // Without a prototype the code stays unknown.
            let _ = lifter.learn(code, method);
        }
        for (method, body) in self.bodies {
            lifter.lifted_ahead(method, body);
        }
    }
}

/// Lifts the bodies of the methods of images `chosen` by as many threads as
/// the machine runs at once, to be written in order afterwards.
fn lift_ahead(
    library: &[u8],
    image: &image::Image,
    metadata: &metadata::Metadata,
    registration: &registration::Registration,
    layout: &Layout,
    chosen: &[u32],
    lift: &(dyn Fn(u32) -> bool + Sync),
) -> Result<Ahead> {
    if chosen.is_empty() {
        return Ok(Ahead::default());
    }
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(memory_threads(library.len() as u64));
    // What a thread's decompiler learnt from the bodies it analysed before
    // (a prototype of shared code, say) can decide whether a body lifts: so
    // each thread gets a fixed share, and the bodies found not to lift are
    // the same on every run (on the same machine). The shares are dealt by
    // how long the bodies take to analyse, roughly: longest first, each to
    // the thread with the least so far.
    let results: Vec<Result<Ahead>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|thread| {
                scope.spawn(move || -> Result<Ahead> {
                    let started = std::time::Instant::now();
                    let mut lifter = lift::Lifter::new(library, image, metadata, registration)?;
                    let ready = started.elapsed();
                    let mut sizes: Vec<(u32, u64)> = Vec::new();
                    for &i in chosen {
                        assemblies::write(metadata, registration, layout, i, &mut |_, m| {
                            if lift(m) {
                                sizes.push((m, lifter.code_size(i, m)));
                            }
                            None
                        })?;
                    }
                    let mine = share(&sizes, threads, thread);
                    let mut bodies = Vec::new();
                    let mut count = 0;
                    // Long bodies first, so none starts when the rest are done.
                    for big in [true, false] {
                        for &i in chosen {
                            assemblies::write(metadata, registration, layout, i, &mut |e, m| {
                                if (lifter.code_size(i, m) >= BIG) == big && mine.contains(&m) {
                                    count += 1;
                                    let at = std::time::Instant::now();
                                    let result = lifter.lift_ahead(e, m);
                                    if std::env::var_os("FATHOM_LIFT_TIMES").is_some()
                                        && at.elapsed().as_secs() >= 3
                                    {
                                        eprintln!(
                                            "slow {m}: {} bytes, {:.1?}, {:?}",
                                            lifter.code_size(i, m),
                                            at.elapsed(),
                                            result.as_ref().err()
                                        );
                                    }
                                    bodies.push((m, result));
                                }
                                None
                            })?;
                        }
                    }
                    if std::env::var_os("FATHOM_LIFT_TIMES").is_some() {
                        eprintln!(
                            "lifting thread: ready in {ready:.1?}, {count} methods, done at {:.1?}",
                            started.elapsed()
                        );
                    }
                    Ok(Ahead {
                        bodies,
                        learned: lifter.learned().clone(),
                    })
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("a lifting thread panicked".into()))
            })
            .collect()
    });
    let mut found = Ahead::default();
    for thread in results {
        let thread = thread?;
        found.bodies.extend(thread.bodies);
        for (code, method) in thread.learned {
            // Threads may name one piece of shared code by different
            // methods: the first in the metadata, whatever the thread.
            let named = found.learned.entry(code).or_insert(method);
            *named = method.min(*named);
        }
    }
    // A body that calls shared code only another thread's body could name
    // is tried again, told the name. The others would fail the same way.
    let unnamed = |body: &std::result::Result<_, String>| {
        let code = lift::unknown_code(body.as_ref().err()?)?;
        found.learned.contains_key(&code).then_some(code)
    };
    let mut again = std::collections::BTreeSet::new();
    let all = found.bodies.len();
    found.bodies.retain(|(_, body)| match unnamed(body) {
        Some(code) => {
            again.insert(code);
            false
        }
        None => true,
    });
    if std::env::var_os("FATHOM_LIFT_TIMES").is_some() {
        eprintln!("tried again: {} bodies", all - found.bodies.len());
    }
    found.learned.retain(|code, _| again.contains(code));
    Ok(found)
}
