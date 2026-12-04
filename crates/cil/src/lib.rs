//! Reads .NET assemblies as ECMA-335 describes them: the PE/CLI container, the
//! metadata tables and heaps, signature blobs, and IL method bodies.
//!
//! The reader is read-only and bounds-checked, uses no `unsafe`, and has no
//! dependencies. It is the input side of Fathom's managed decompiler.

#![forbid(unsafe_code)]

pub mod body;
pub mod dump;
mod error;
pub mod heaps;
pub mod import;
pub mod ir;
pub mod metadata;
pub mod opcodes;
pub mod pe;
mod reader;
mod relations;
pub mod sig;
pub mod tables;
pub mod universe;
pub mod write;

pub use body::{ClauseKind, ExceptionClause, MethodBody};
pub use error::{Error, Result};
pub use import::Importer;
pub use metadata::Metadata;
pub use pe::{CliHeader, PeFile};
pub use reader::Cursor;
pub use relations::Relations;
pub use tables::{TableId, Tables, Token};
pub use universe::{LoadedFile, Universe};

/// A managed PE image: the container, its CLI header and its metadata.
#[derive(Clone, Debug)]
pub struct Assembly<'a> {
    pub pe: PeFile<'a>,
    pub cli: CliHeader,
    pub metadata: Metadata<'a>,
}

impl<'a> Assembly<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let pe = PeFile::parse(data)?;
        let cli = pe.cli_header()?;
        let metadata = Metadata::parse(pe.slice(cli.metadata.rva, cli.metadata.size)?)?;
        Ok(Self { pe, cli, metadata })
    }

    /// The method body at `rva`.
    pub fn method_body(&self, rva: u32) -> Result<MethodBody<'a>> {
        MethodBody::parse(self.pe.at_rva(rva)?)
    }
}

/// `HashMap` and `HashSet` with a fixed hasher. std's are seeded anew in
/// every process, so the order they iterate in, and with it anything
/// written from such an iteration, could differ between two runs on the
/// same input; with these it cannot.
pub mod det {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::BuildHasherDefault;

    pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<DefaultHasher>>;
    pub type HashSet<T> = std::collections::HashSet<T, BuildHasherDefault<DefaultHasher>>;
}
