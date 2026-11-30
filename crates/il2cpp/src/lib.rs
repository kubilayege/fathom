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
pub fn write_assemblies_lifted(
    library: &[u8],
    metadata: &[u8],
    lift: &dyn Fn(&str) -> bool,
) -> Result<(Vec<Written>, lift::Stats)> {
    let image = image::Image::parse(library)?;
    let metadata = metadata::Metadata::parse(metadata)?;
    let registration = registration::Registration::find(&image, &metadata)?;
    let layout = Layout::new(&metadata)?;
    let mut lifter = lift::Lifter::new(library, &image, &metadata, &registration)?;
    let mut written = Vec::new();
    for i in 0..metadata.image_count() {
        let name = metadata.image(i).map_or("", |im| im.name);
        let chosen = lift(name.trim_end_matches(".dll"));
        written.push(assemblies::write(
            &metadata,
            &registration,
            &layout,
            i,
            &mut |e, m| {
                if chosen { lifter.body(e, m) } else { None }
            },
        )?);
    }
    Ok((written, lifter.stats))
}
