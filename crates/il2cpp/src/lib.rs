//! IL2CPP builds as .NET assemblies.
//!
//! An IL2CPP build keeps the definitions of the assemblies it compiled in
//! `global-metadata.dat` and their code, compiled to machine code, in
//! `libil2cpp.so`. This crate reads both and writes the assemblies back as
//! ECMA-335 images, so the managed decompiler reads an IL2CPP build the same
//! way it reads any other assembly.

pub mod assemblies;
mod attributes;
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
/// parallel which bodies lift (taking methods as they come, so long ones
/// do not hold up a share); then the bodies that do are lifted again in
/// order, as the assemblies are written, and the others are not analysed
/// again.
pub fn write_assemblies_lifted(
    library: &[u8],
    metadata: &[u8],
    lift: &dyn Fn(&str) -> bool,
) -> Result<(Vec<Written>, lift::Stats)> {
    let image = image::Image::parse(library)?;
    let metadata = metadata::Metadata::parse(metadata)?;
    let registration = registration::Registration::find(&image, &metadata)?;
    let layout = Layout::new(&metadata)?;
    let chosen: Vec<u32> = (0..metadata.image_count())
        .filter(|&i| {
            lift(
                metadata
                    .image(i)
                    .map_or("", |im| im.name)
                    .trim_end_matches(".dll"),
            )
        })
        .collect();
    // FATHOM_LIFT_SEQUENTIAL=1 lifts every body in order, without the
    // parallel pass: to compare with it.
    let failures = if std::env::var_os("FATHOM_LIFT_SEQUENTIAL").is_some() {
        Vec::new()
    } else {
        screen(library, &image, &metadata, &registration, &layout, &chosen)?
    };
    let mut lifter = lift::Lifter::new(library, &image, &metadata, &registration)?;
    for (method, reason) in failures {
        lifter.known_failure(method, reason);
    }
    // What this build proves of UniTask, for the C# writer (written as
    // those methods' bodies in the otherwise body-less UniTask assembly).
    let proven = lifter.unitask_facts();
    let mut written = Vec::new();
    for i in 0..metadata.image_count() {
        let lifted = chosen.contains(&i);
        written.push(assemblies::write(
            &metadata,
            &registration,
            &layout,
            i,
            &mut |e, m| {
                if lifted {
                    lifter.body(e, m)
                } else {
                    proven.get(&m).and_then(|p| lifter.proven_body(e, p))
                }
            },
        )?);
    }
    Ok((written, lifter.stats))
}

/// Code this long (in bytes) takes long enough to analyse to start first.
const BIG: u64 = 4096;

/// The methods of images `chosen` whose bodies do not lift, with why,
/// found by as many threads as the machine runs at once.
fn screen(
    library: &[u8],
    image: &image::Image,
    metadata: &metadata::Metadata,
    registration: &registration::Registration,
    layout: &Layout,
    chosen: &[u32],
) -> Result<Vec<(u32, String)>> {
    use std::sync::atomic::{AtomicBool, Ordering};
    if chosen.is_empty() {
        return Ok(Vec::new());
    }
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    // Taken by the first thread to reach it.
    let claimed: Vec<AtomicBool> = (0..metadata.method_count())
        .map(|_| AtomicBool::new(false))
        .collect();
    let results: Vec<Result<Vec<(u32, String)>>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let claimed = &claimed;
                scope.spawn(move || -> Result<Vec<(u32, String)>> {
                    let started = std::time::Instant::now();
                    let mut lifter = lift::Lifter::new(library, image, metadata, registration)?;
                    let ready = started.elapsed();
                    let mut failed = Vec::new();
                    let mut count = 0;
                    // Long bodies first, so none starts when the rest are done.
                    for big in [true, false] {
                        for &i in chosen {
                            assemblies::write(metadata, registration, layout, i, &mut |e, m| {
                                if (lifter.code_size(i, m) >= BIG) == big
                                    && let Some(c) = claimed.get(m as usize)
                                    && !c.swap(true, Ordering::Relaxed)
                                {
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
