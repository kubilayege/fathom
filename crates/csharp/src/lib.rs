//! Writes C# from Fathom's typed IL graphs.
//!
//! The first goal is output that compiles and behaves like the original;
//! readable structure (if/else, loops, expression recovery) builds on it.

pub mod asyncs;
pub mod attributes;
pub mod body;
pub mod closures;
pub mod ctor;
pub mod decl;
pub mod delegates;
pub mod iterators;
pub mod lambda;
pub mod local_functions;
pub mod names;
pub mod naming;
pub mod pinned;
pub mod returns;
pub mod statements;
pub mod strings;
pub mod structure;
pub mod tidy;

pub use decl::Stats;

use fathom_cil::Universe;
use fathom_cil::universe::ModuleId;

/// The C# source of one module, and what could not be translated.
pub fn decompile_module(universe: &Universe, module: ModuleId) -> (String, Stats) {
    decl::ModuleWriter::new(universe, module).write()
}
