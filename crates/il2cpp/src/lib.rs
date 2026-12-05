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
pub mod image;
pub mod lift;
pub mod metadata;
pub mod registration;

pub type Result<T> = std::result::Result<T, String>;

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
    let failures = if std::env::var_os("FATHOM_LIFT_SEQUENTIAL").is_some() {
        Vec::new()
    } else {
        screen(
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
    for (method, reason) in failures {
        lifter.known_failure(method, reason);
    }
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

/// Code this long (in bytes) takes long enough to analyse to start first.
const BIG: u64 = 4096;

/// The methods `thread` of `threads` screens, of `sizes` (method, code
/// size, in order): longest first, each to the thread with the least work
/// so far (code size plus a fixed cost per method), ties to the lowest
/// thread. The same on every run for the same thread count.
fn share(sizes: &[(u32, u64)], threads: usize, thread: usize) -> fathom_cil::det::HashSet<u32> {
    let cost = |size: u64| size + 256;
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

/// The methods of images `chosen` whose bodies do not lift, with why,
/// found by as many threads as the machine runs at once.
fn screen(
    library: &[u8],
    image: &image::Image,
    metadata: &metadata::Metadata,
    registration: &registration::Registration,
    layout: &Layout,
    chosen: &[u32],
    lift: &(dyn Fn(u32) -> bool + Sync),
) -> Result<Vec<(u32, String)>> {
    if chosen.is_empty() {
        return Ok(Vec::new());
    }
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    // What a thread's decompiler learnt from the bodies it analysed before
    // (a prototype of shared code, say) can decide whether a body lifts: so
    // each thread gets a fixed share, and the bodies found not to lift are
    // the same on every run (on the same machine). The shares are dealt by
    // how long the bodies take to analyse, roughly: longest first, each to
    // the thread with the least so far.
    let results: Vec<Result<Vec<(u32, String)>>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|thread| {
                scope.spawn(move || -> Result<Vec<(u32, String)>> {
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
                    let mut failed = Vec::new();
                    let mut count = 0;
                    // Long bodies first, so none starts when the rest are done.
                    for big in [true, false] {
                        for &i in chosen {
                            assemblies::write(metadata, registration, layout, i, &mut |e, m| {
                                if (lifter.code_size(i, m) >= BIG) == big && mine.contains(&m) {
                                    count += 1;
                                    let at = std::time::Instant::now();
                                    let result = lifter.screen(e, m);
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
                                    if let Err(reason) = result {
                                        failed.push((m, reason));
                                    }
                                }
                                None
                            })?;
                        }
                    }
                    if std::env::var_os("FATHOM_LIFT_TIMES").is_some() {
                        eprintln!(
                            "screen thread: ready in {ready:.1?}, {count} methods, done at {:.1?}",
                            started.elapsed()
                        );
                    }
                    Ok(failed)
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
    let mut failed = Vec::new();
    for r in results {
        failed.extend(r?);
    }
    // What another body's analysis taught the decompiler first (a
    // prototype for shared code) may make these lift: they are tried again.
    failed.retain(|(_, reason)| !reason.starts_with("a call to unknown code"));
    Ok(failed)
}
