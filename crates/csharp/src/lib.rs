//! Writes C# from Fathom's typed IL graphs.
//!
//! The first goal is output that compiles and behaves like the original;
//! readable structure (if/else, loops, expression recovery) builds on it.

pub mod asyncs;
pub mod attributes;
pub mod body;
pub mod branches;
pub mod closures;
pub mod ctor;
pub mod decl;
pub mod delegates;
pub mod extensions;
pub mod framework;
pub mod interpolation;
pub mod iterators;
pub mod lambda;
pub mod local_functions;
pub mod names;
pub mod naming;
pub mod pinned;
pub mod returns;
pub(crate) mod specialise;
pub mod statements;
pub mod strings;
pub mod structs;
pub mod structure;
pub mod switches;
pub mod tidy;
pub mod usings;

pub use decl::{Member, Stats, TypeText};

use fathom_cil::Universe;
use fathom_cil::universe::ModuleId;

/// The C# source of one module, and what could not be translated.
pub fn decompile_module(universe: &Universe, module: ModuleId) -> (String, Stats) {
    decl::ModuleWriter::new(universe, module).write()
}

/// As [`decompile_module`], with the body of every method whose code the
/// caller could not recover (`not_recovered`, method rows) and of every
/// method this writer cannot translate between marker lines:
///
/// ```text
/// //@fathom-fallback 06001234 why
/// throw (global::System.Exception)(null);
/// //@fathom-fallback-end
/// ```
///
/// The reason is the writer's, or empty for a method of `not_recovered`.
/// The caller replaces each marked body, with the original code's
/// pseudocode say. A method of `not_recovered` is not written into another
/// (as a lambda, a local function or a state machine's body), where no
/// marker could stand for it: it stays a method of its own.
pub fn decompile_module_marked(
    universe: &Universe,
    module: ModuleId,
    not_recovered: fathom_cil::det::HashSet<u32>,
) -> (String, Stats) {
    let mut writer = decl::ModuleWriter::new(universe, module);
    writer.mark_fallbacks(not_recovered);
    writer.write()
}

/// As [`decompile_module`] (with `not_recovered`, as
/// [`decompile_module_marked`]), one file per top-level type `keep`
/// accepts (by TypeDef row): see [`decl::ModuleWriter::write_types`].
pub fn decompile_module_types(
    universe: &Universe,
    module: ModuleId,
    not_recovered: Option<fathom_cil::det::HashSet<u32>>,
    keep: &dyn Fn(u32) -> bool,
) -> (Vec<TypeText>, Stats) {
    let mut writer = decl::ModuleWriter::new(universe, module);
    if let Some(rows) = not_recovered {
        writer.mark_fallbacks(rows);
    }
    writer.write_types(keep)
}

/// The first line of a body [`decompile_module_marked`] marks.
pub const FALLBACK_MARK: &str = "//@fathom-fallback ";
/// The line after a marked body.
pub const FALLBACK_END: &str = "//@fathom-fallback-end";
