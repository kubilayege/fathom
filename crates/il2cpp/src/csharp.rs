//! C# for the methods of an IL2CPP build, from its two files alone.
//!
//! [`build`] rebuilds the build's assemblies and lifts the chosen methods'
//! bodies from their ARM64 code; [`Build::csharp`] writes the C# of the
//! chosen assemblies. A method whose code does not lift, or that the C#
//! writer cannot write, keeps its signature and gets a body of comments:
//! why, then its native pseudocode (which the caller supplies, see
//! [`PseudocodeRequest`]). Nothing here stops for one method: a method the
//! lifter fails on, or panics on, is that method's failure.

use std::ops::Range;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::opcodes::{self, Operand};
use fathom_cil::sig::{self, MethodSig, SigKind, TypeSig};
use fathom_cil::tables::{
    CustomAttributeRow, EventRow, FieldRow, GenericParamConstraintRow, InterfaceImplRow,
    MemberRefRow, MethodDefRow, MethodImplRow, MethodSpecRow, PropertyRow, StandAloneSigRow,
    TypeDefRow, TypeSpecRow,
};
use fathom_cil::{Assembly, ClauseKind, LoadedFile, Relations, TableId, Token, Universe};

use crate::metadata::{Metadata, NONE};
use crate::{Layout, Result, Written, lift};

/// Which method bodies [`build`] lifts.
pub enum Lift<'a> {
    /// None: every method keeps a `throw null` stub.
    Nothing,
    /// Every method of the images (by name, without `.dll`) it accepts.
    Images(&'a (dyn Fn(&str) -> bool + Sync)),
    /// Every method of the top-level types it accepts (by metadata type
    /// index) or that hold a type it accepts, nested types included: the
    /// types [`Files::Types`] writes.
    Types(&'a (dyn Fn(u32) -> bool + Sync)),
    /// Like [`Lift::Types`], closing the chosen top-level types over
    /// same-assembly type references in metadata and lifted bodies so every
    /// emitted assembly compiles on its own.
    TypesClosed(&'a (dyn Fn(u32) -> bool + Sync)),
    /// The methods it accepts (by metadata method index), in the top-level
    /// types that hold them; the other methods of those types keep stubs.
    Methods(&'a (dyn Fn(u32) -> bool + Sync)),
}

/// An IL2CPP build's assemblies, with the bodies [`build`] was asked to
/// lift.
pub struct Build<'a> {
    metadata: Metadata<'a>,
    layout: Layout,
    /// Every assembly, with the lifted bodies (stubs elsewhere).
    pub assemblies: Vec<Written>,
    /// The lifter's counts, when it was asked to lift anything and could.
    pub stats: Option<lift::Stats>,
    /// Why nothing was lifted although lifting was asked for: the lifter
    /// could not start on this build. Every method to lift then says so.
    pub lift_error: Option<String>,
    /// Each method that was to be lifted (metadata index): `None` when it
    /// lifted, or why not.
    pub outcomes: HashMap<u32, Option<lift::Failure>>,
    /// The top-level types chosen by [`Lift::Types`] and its like.
    tops: Option<HashSet<u32>>,
    /// Each type's top-level type.
    top_of: Vec<u32>,
    /// Method (metadata index) by image and MethodDef row.
    by_row: HashMap<(u32, u32), u32>,
    /// Top-level type (metadata index) by image and TypeDef row.
    type_by_row: HashMap<(u32, u32), u32>,
    /// How long rebuilding and lifting took.
    pub elapsed: Duration,
}

/// Rebuilds the assemblies of the build (`library` is `libil2cpp.so`,
/// `metadata` its `global-metadata.dat`), lifting the bodies `lift` asks
/// for.
///
/// It fails only when the assemblies cannot be written at all (metadata
/// of a version not read, say). When the lifter cannot start, the
/// assemblies keep stubs and [`Build::lift_error`] says why.
pub fn build<'a>(library: &[u8], metadata: &'a [u8], lift: Lift) -> Result<Build<'a>> {
    let started = Instant::now();
    let parsed = Metadata::parse(metadata)?;
    let layout = Layout::new(&parsed)?;
    let type_count = parsed.type_count() as usize;
    let top_of: Vec<u32> = (0..type_count as u32)
        .map(|t| {
            let mut current = t;
            let mut hops = 0;
            while let Some(&outer) = layout.enclosing.get(current as usize) {
                if outer == NONE || hops > 64 {
                    break;
                }
                current = outer;
                hops += 1;
            }
            current
        })
        .collect();
    let mut by_row = HashMap::default();
    for m in 0..parsed.method_count() {
        if let (Some(&(image, _)), Some(def)) = (layout.methods.get(m as usize), parsed.method(m)) {
            by_row.insert((image, def.token & 0x00ff_ffff), m);
        }
    }
    let mut type_by_row = HashMap::default();
    for t in 0..type_count as u32 {
        if let Some(&(image, rid)) = layout.types.get(t as usize) {
            type_by_row.insert((image, rid), t);
        }
    }
    let image_names: Vec<String> = (0..parsed.image_count())
        .map(|i| {
            parsed
                .image(i)
                .map_or("", |im| im.name)
                .trim_end_matches(".dll")
                .to_string()
        })
        .collect();
    let (tops, close_same_assembly, lifted): (Option<HashSet<u32>>, bool, Vec<bool>) = match lift {
        Lift::Nothing => (None, false, vec![false; parsed.method_count() as usize]),
        Lift::Images(accept) => {
            let images: Vec<bool> = image_names.iter().map(|n| accept(n)).collect();
            let lifted = (0..parsed.method_count() as usize)
                .map(|m| {
                    layout
                        .methods
                        .get(m)
                        .is_some_and(|&(image, _)| images.get(image as usize) == Some(&true))
                })
                .collect();
            (None, false, lifted)
        }
        Lift::Types(accept) | Lift::TypesClosed(accept) => {
            let close = matches!(lift, Lift::TypesClosed(_));
            let tops: HashSet<u32> = (0..type_count as u32)
                .filter(|&t| accept(t))
                .map(|t| top_of[t as usize])
                .collect();
            let lifted = (0..parsed.method_count() as usize)
                .map(|m| {
                    layout
                        .method_owner
                        .get(m)
                        .and_then(|&owner| top_of.get(owner as usize))
                        .is_some_and(|top| tops.contains(top))
                })
                .collect();
            (Some(tops), close, lifted)
        }
        Lift::Methods(accept) => {
            let lifted: Vec<bool> = (0..parsed.method_count()).map(accept).collect();
            let tops = lifted
                .iter()
                .zip(&layout.method_owner)
                .filter(|(lifted, _)| **lifted)
                .filter_map(|(_, &owner)| top_of.get(owner as usize).copied())
                .collect();
            (Some(tops), false, lifted)
        }
    };
    let mut build = Build {
        metadata: parsed,
        layout,
        assemblies: Vec::new(),
        stats: None,
        lift_error: None,
        outcomes: HashMap::default(),
        tops,
        top_of,
        by_row,
        type_by_row,
        elapsed: Duration::ZERO,
    };
    if close_same_assembly {
        let mut closed_tops = build.tops.take().unwrap_or_default();
        if !closed_tops.is_empty() {
            match crate::write_assemblies_lifting_closed(
                library,
                metadata,
                &mut closed_tops,
                &build.top_of,
                &build.type_by_row,
            ) {
                Ok(done) => {
                    build.assemblies = done.written;
                    build.stats = Some(done.stats);
                    build.outcomes = done.outcomes;
                }
                Err(error) => {
                    build.assemblies = crate::write_assemblies(library, metadata)?;
                    let mut chosen: Vec<u32> = closed_tops
                        .iter()
                        .filter_map(|&t| build.layout.types.get(t as usize).map(|&(img, _)| img))
                        .collect();
                    chosen.sort_unstable();
                    chosen.dedup();
                    for i in chosen {
                        let initial_rids: HashSet<u32> = closed_tops
                            .iter()
                            .filter_map(|&t| {
                                let &(img, rid) = build.layout.types.get(t as usize)?;
                                (img == i).then_some(rid)
                            })
                            .collect();
                        if let Some(w) = build.assemblies.get(i as usize) {
                            for rid in close_module_types(&w.bytes, &initial_rids, false) {
                                if let Some(&t) = build.type_by_row.get(&(i, rid)) {
                                    closed_tops.insert(t);
                                }
                            }
                        }
                    }
                    for m in 0..build.metadata.method_count() {
                        let in_tops = build
                            .layout
                            .method_owner
                            .get(m as usize)
                            .and_then(|&owner| build.top_of.get(owner as usize))
                            .is_some_and(|top| closed_tops.contains(top));
                        if !in_tops {
                            continue;
                        }
                        let token = build.metadata.method(m).map_or(0, |d| d.token);
                        build.outcomes.insert(
                            m,
                            Some(lift::Failure {
                                assembly: String::new(),
                                type_name: String::new(),
                                method: String::new(),
                                signature: String::new(),
                                token,
                                address: None,
                                code_size: 0,
                                reason: not_started(&error),
                            }),
                        );
                    }
                    build.lift_error = Some(error);
                }
            }
        } else {
            build.assemblies = crate::write_assemblies(library, metadata)?;
        }
        build.tops = Some(closed_tops);
    } else if lifted.iter().any(|&l| l) {
        match crate::write_assemblies_lifting(library, metadata, &|m| lifted[m as usize]) {
            Ok(done) => {
                build.assemblies = done.written;
                build.stats = Some(done.stats);
                build.outcomes = done.outcomes;
            }
            Err(error) => {
                build.assemblies = crate::write_assemblies(library, metadata)?;
                for (m, _) in lifted.iter().enumerate().filter(|(_, l)| **l) {
                    let m = m as u32;
                    let token = build.metadata.method(m).map_or(0, |d| d.token);
                    build.outcomes.insert(
                        m,
                        Some(lift::Failure {
                            assembly: String::new(),
                            type_name: String::new(),
                            method: String::new(),
                            signature: String::new(),
                            token,
                            address: None,
                            code_size: 0,
                            reason: not_started(&error),
                        }),
                    );
                }
                build.lift_error = Some(error);
            }
        }
    } else {
        build.assemblies = crate::write_assemblies(library, metadata)?;
    }
    build.elapsed = started.elapsed();
    Ok(build)
}

/// How [`Build::csharp`] lays out the readable C# of an assembly.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Files {
    /// One file for the assembly.
    Module,
    /// One file per top-level type (with its nested types): those
    /// [`Lift::Types`] chose, or every one.
    Types,
}

/// What [`Build::csharp`] writes.
pub struct Write<'a> {
    /// The assemblies (by name, without `.dll`) whose C# to write.
    pub images: &'a dyn Fn(&str) -> bool,
    /// The C# as the writer writes it on its own, one file per assembly:
    /// `throw null` stubs for what does not lift, which compiles.
    pub stubs: bool,
    /// The C# with the bodies that do not lift as comments: why, and the
    /// native pseudocode.
    pub readable: Option<Files>,
}

/// A method whose body is to be shown as native pseudocode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PseudocodeRequest {
    /// The native body, when known (the code the lifter tried, which may
    /// be code generic instances share); otherwise the method's own.
    pub address: Option<u64>,
    /// That body's length in bytes, when known.
    pub length: Option<u64>,
    /// The assembly's name without `.dll`, and the method's token in it.
    pub assembly: String,
    pub token: u32,
}

/// The pseudocode of each request in order, or why there is none; or why
/// there is none for any.
pub type PseudocodeResult = std::result::Result<Vec<std::result::Result<String, String>>, String>;

/// The C# [`Build::csharp`] wrote.
pub struct CSharp {
    pub modules: Vec<Module>,
    /// Bodies whose pseudocode was asked for, and how many got it.
    pub pseudocode_requested: usize,
    pub pseudocode_recovered: usize,
    /// How long the pseudocode took.
    pub pseudocode_elapsed: Duration,
}

/// One assembly's C#.
pub struct Module {
    /// Its name, without `.dll`.
    pub name: String,
    /// [`Write::stubs`]: the text, the writer's counts and how long it took.
    pub stubs: Option<(String, fathom_csharp::Stats, Duration)>,
    /// [`Write::readable`]: the files, in the writer's order.
    pub files: Vec<File>,
    /// The writer's counts for them, and how long writing them took.
    pub readable_stats: Option<(fathom_csharp::Stats, Duration)>,
    /// Every method of `files` the lifter was asked for, or the writer
    /// fell back on, in metadata order.
    pub methods: Vec<Method>,
}

/// A file of readable C#.
pub struct File {
    /// The top-level type it holds (metadata index); `None` for a whole
    /// assembly ([`Files::Module`]) or the field data helpers.
    pub type_index: Option<u32>,
    /// That type's namespace and name as the metadata has them (empty for
    /// a whole assembly; `__FathomRuntime` for the helpers).
    pub namespace: String,
    pub name: String,
    /// The C#.
    pub text: String,
    /// The members written in it ([`Files::Types`] only), in order.
    pub members: Vec<Member>,
}

/// A member of a [`File`]: the methods (metadata indices) it stands for,
/// the methods written inside it (lambdas, local functions, and the
/// methods of an async method's or iterator's state machine), and the
/// lines of the file it takes.
pub struct Member {
    pub methods: Vec<u32>,
    pub inside: Vec<u32>,
    pub lines: Range<usize>,
}

/// What became of one method.
pub struct Method {
    /// Its metadata index and token.
    pub index: u32,
    pub token: u32,
    /// The file of [`Module::files`] it is in.
    pub file: Option<usize>,
    /// `None` when its body is lifted C#; otherwise why not.
    pub not_lifted: Option<String>,
    /// For a method not lifted: whether its pseudocode is shown.
    pub pseudocode: bool,
}

impl Build<'_> {
    /// The name of image `i`, without `.dll`.
    fn image_name(&self, i: u32) -> String {
        self.metadata
            .image(i)
            .map_or("", |im| im.name)
            .trim_end_matches(".dll")
            .to_string()
    }

    /// The top-level type chosen for writing, by image and TypeDef row:
    /// `None` when it is not to be written.
    fn chosen_top(&self, image: u32, rid: u32) -> Option<Option<u32>> {
        let t = *self.type_by_row.get(&(image, rid))?;
        match &self.tops {
            Some(tops) if !tops.contains(&t) => None,
            _ => Some(Some(t)),
        }
    }

    /// Writes the C# `write` asks for. `pseudocode` is called once, with
    /// every body to show as pseudocode, unless there is none.
    pub fn csharp(
        &self,
        write: &Write,
        pseudocode: &mut dyn FnMut(&[PseudocodeRequest]) -> PseudocodeResult,
    ) -> CSharp {
        let files: Vec<LoadedFile> = self
            .assemblies
            .iter()
            .map(|w| LoadedFile {
                path: PathBuf::from(&w.name),
                bytes: w.bytes.clone(),
            })
            .collect();
        let universe = Universe::new(&files);
        let image_of: HashMap<String, u32> = (0..self.metadata.image_count())
            .map(|i| (self.image_name(i), i))
            .collect();
        // Methods whose code did not lift: by (assembly, method row), the
        // reason and the native body tried, with its length.
        let mut not_lifted: HashMap<(String, u32), (String, Option<(u64, u64)>)> =
            HashMap::default();
        let mut outcomes: Vec<(&u32, &Option<lift::Failure>)> = self.outcomes.iter().collect();
        outcomes.sort_by_key(|(m, _)| **m);
        for (&m, failure) in outcomes {
            let Some(f) = failure else { continue };
            let image = self
                .layout
                .methods
                .get(m as usize)
                .map_or(NONE, |&(i, _)| i);
            not_lifted.insert(
                (self.image_name(image), f.token & 0x00ff_ffff),
                (f.reason.clone(), f.address.map(|a| (a, f.code_size))),
            );
        }
        let mut modules = Vec::new();
        // Each readable text (module, file) as lines, to fill in.
        let mut texts: Vec<(usize, usize, Vec<String>, Vec<fathom_csharp::Member>)> = Vec::new();
        for (id, module) in universe.modules() {
            let name = module
                .path
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_default();
            if !(write.images)(&name) {
                continue;
            }
            let image = image_of.get(&name).copied().unwrap_or(NONE);
            let mut out = Module {
                name: name.clone(),
                stubs: None,
                files: Vec::new(),
                readable_stats: None,
                methods: Vec::new(),
            };
            if write.stubs {
                let begin = Instant::now();
                let (text, stats) = fathom_csharp::decompile_module(&universe, id);
                out.stubs = Some((text, stats, begin.elapsed()));
            }
            if let Some(layout) = write.readable {
                // With the bodies to replace marked (a lambda or local
                // function whose code did not lift then stays a method).
                let begin = Instant::now();
                let rows: HashSet<u32> = not_lifted
                    .keys()
                    .filter(|(assembly, _)| *assembly == name)
                    .map(|&(_, rid)| rid)
                    .collect();
                let index = modules.len();
                match layout {
                    Files::Module => {
                        let (text, stats) =
                            fathom_csharp::decompile_module_marked(&universe, id, rows);
                        out.readable_stats = Some((stats, begin.elapsed()));
                        out.files.push(File {
                            type_index: None,
                            namespace: String::new(),
                            name: String::new(),
                            text: String::new(),
                            members: Vec::new(),
                        });
                        texts.push((
                            index,
                            0,
                            text.lines().map(str::to_string).collect(),
                            Vec::new(),
                        ));
                    }
                    Files::Types => {
                        let (types, stats) = fathom_csharp::decompile_module_types(
                            &universe,
                            id,
                            Some(rows),
                            &|rid| self.chosen_top(image, rid).is_some(),
                        );
                        out.readable_stats = Some((stats, begin.elapsed()));
                        for t in types {
                            let type_index = if t.rid == 0 {
                                None
                            } else {
                                match self.chosen_top(image, t.rid) {
                                    Some(index) => index,
                                    None => continue,
                                }
                            };
                            texts.push((index, out.files.len(), t.lines, t.members));
                            out.files.push(File {
                                type_index,
                                namespace: t.namespace,
                                name: t.name,
                                text: String::new(),
                                members: Vec::new(),
                            });
                        }
                    }
                }
            }
            modules.push(out);
        }

        // Every marked body's pseudocode, from one run of the engine.
        let begin = Instant::now();
        let mut bodies: Vec<Marked> = Vec::new();
        for (module, _, lines, _) in &texts {
            bodies.extend(marked(&modules[*module].name, lines));
        }
        // A generic definition the build never compiled has none.
        let has_code: Vec<bool> = bodies
            .iter()
            .map(|b| {
                not_lifted
                    .get(&(b.module.clone(), b.rid))
                    .is_none_or(|(reason, _)| reason != lift::NO_CODE)
            })
            .collect();
        let requests: Vec<PseudocodeRequest> = bodies
            .iter()
            .zip(&has_code)
            .filter(|(_, code)| **code)
            .map(|(b, _)| {
                let body = not_lifted
                    .get(&(b.module.clone(), b.rid))
                    .and_then(|&(_, body)| body);
                PseudocodeRequest {
                    address: body.map(|(address, _)| address),
                    length: body.map(|(_, length)| length).filter(|&l| l > 0),
                    assembly: b.module.clone(),
                    token: 0x0600_0000 | b.rid,
                }
            })
            .collect();
        let mut found = if requests.is_empty() {
            Vec::new()
        } else {
            pseudocode(&requests).unwrap_or_else(|e| {
                let why = format!("the pseudocode engine failed: {e}");
                requests.iter().map(|_| Err(why.clone())).collect()
            })
        }
        .into_iter();
        let code: Vec<std::result::Result<String, String>> = has_code
            .iter()
            .map(|&code| {
                if code {
                    found.next().unwrap_or_else(|| Err("no pseudocode".into()))
                } else {
                    Err("the build has no code for it".into())
                }
            })
            .collect();
        let pseudocode_recovered = code.iter().filter(|p| p.is_ok()).count();
        let pseudocode_elapsed = begin.elapsed();

        // What each marked body says, and the bodies in.
        let mut writer_failed: HashMap<(String, u32), String> = HashMap::default();
        let mut shown: HashMap<(String, u32), bool> = HashMap::default();
        let mut replacements = Vec::with_capacity(bodies.len());
        for (b, code) in bodies.iter().zip(&code) {
            let key = (b.module.clone(), b.rid);
            let reason = match not_lifted.get(&key) {
                Some((reason, _)) => reason.clone(),
                None => {
                    let reason = format!("the C# writer cannot write it: {}", b.reason);
                    writer_failed.insert(key.clone(), reason.clone());
                    reason
                }
            };
            shown.insert(key, code.is_ok());
            replacements.push(fallback_body(&reason, code));
        }
        let mut replacements = replacements.into_iter();
        for (module, file, lines, members) in texts {
            let (lines, at) = readable(&lines, &mut replacements);
            let image = image_of.get(&modules[module].name).copied().unwrap_or(NONE);
            let f = &mut modules[module].files[file];
            f.text = lines.join("\n") + "\n";
            f.members = members
                .into_iter()
                .map(|m| Member {
                    methods: m
                        .methods
                        .iter()
                        .filter_map(|rid| self.by_row.get(&(image, *rid)).copied())
                        .collect(),
                    inside: m
                        .inside
                        .iter()
                        .filter_map(|rid| self.by_row.get(&(image, *rid)).copied())
                        .collect(),
                    lines: at[m.lines.start.min(at.len() - 1)]..at[m.lines.end.min(at.len() - 1)],
                })
                .collect();
        }

        // What became of each method of the files.
        for module in &mut modules {
            let Some(&image) = image_of.get(&module.name) else {
                continue;
            };
            let file_of_top: HashMap<u32, usize> = module
                .files
                .iter()
                .enumerate()
                .filter_map(|(k, f)| Some((f.type_index?, k)))
                .collect();
            let whole = module.files.len() == 1 && module.files[0].type_index.is_none();
            let mut methods: Vec<u32> = self
                .outcomes
                .keys()
                .copied()
                .filter(|&m| {
                    self.layout
                        .methods
                        .get(m as usize)
                        .is_some_and(|&(i, _)| i == image)
                })
                .collect();
            for (assembly, rid) in writer_failed.keys() {
                if *assembly == module.name
                    && let Some(&m) = self.by_row.get(&(image, *rid))
                {
                    methods.push(m);
                }
            }
            methods.sort_unstable();
            methods.dedup();
            for m in methods {
                let file = if whole {
                    Some(0)
                } else {
                    let owner = self
                        .layout
                        .method_owner
                        .get(m as usize)
                        .copied()
                        .unwrap_or(NONE);
                    self.top_of
                        .get(owner as usize)
                        .and_then(|top| file_of_top.get(top))
                        .copied()
                };
                if module.files.is_empty() || file.is_none() && !whole {
                    continue;
                }
                let token = self.metadata.method(m).map_or(0, |d| d.token);
                let key = (module.name.clone(), token & 0x00ff_ffff);
                let not_lifted = match self.outcomes.get(&m) {
                    Some(Some(f)) => Some(f.reason.clone()),
                    _ => writer_failed.get(&key).cloned(),
                };
                module.methods.push(Method {
                    index: m,
                    token,
                    file,
                    pseudocode: not_lifted.is_some() && shown.get(&key) == Some(&true),
                    not_lifted,
                });
            }
        }
        CSharp {
            modules,
            pseudocode_requested: requests.len(),
            pseudocode_recovered,
            pseudocode_elapsed,
        }
    }
}

/// A body of the writer's marked output to replace.
struct Marked {
    module: String,
    rid: u32,
    /// The writer's reason, or empty for a method whose code did not lift.
    reason: String,
}

/// The marked bodies of `lines`, in order.
fn marked(module: &str, lines: &[String]) -> Vec<Marked> {
    lines
        .iter()
        .filter_map(|line| {
            let rest = line
                .trim_start()
                .strip_prefix(fathom_csharp::FALLBACK_MARK)?;
            let (token, reason) = rest.split_once(' ').unwrap_or((rest, ""));
            Some(Marked {
                module: module.to_string(),
                rid: u32::from_str_radix(token, 16).ok()? & 0x00ff_ffff,
                reason: reason.to_string(),
            })
        })
        .collect()
}

/// The comment that stands for an unreachable `throw null` in lifted code.
pub const NOT_REACHED: &str = "// fathom: not reached (the code before it never returns)";

/// `lines` with every marked body replaced by `bodies`, in order; and
/// where each line of `lines` (and the end) went.
fn readable(
    lines: &[String],
    bodies: &mut impl Iterator<Item = String>,
) -> (Vec<String>, Vec<usize>) {
    let mut out = Vec::with_capacity(lines.len());
    let mut at = Vec::with_capacity(lines.len() + 1);
    let mut inside = false;
    for line in lines {
        at.push(out.len());
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        if trimmed.starts_with(fathom_csharp::FALLBACK_MARK) {
            inside = true;
            // The marker sits at the braces' depth; the body one deeper.
            for body_line in bodies.next().unwrap_or_default().lines() {
                if body_line.is_empty() {
                    out.push(String::new());
                } else {
                    out.push(format!("{indent}    {body_line}"));
                }
            }
            continue;
        }
        if trimmed == fathom_csharp::FALLBACK_END {
            inside = false;
            continue;
        }
        if inside {
            continue;
        }
        // In lifted code, `throw null` only ends a path after code that
        // never returns (a throw of null fails the method instead): IL
        // needs it, a reader does not.
        if trimmed == "throw (global::System.Exception)(null);" {
            out.push(format!("{indent}{NOT_REACHED}"));
            continue;
        }
        out.push(line.clone());
    }
    at.push(out.len());
    (out, at)
}

/// Why a method has no body when the lifter did not start.
fn not_started(error: &str) -> String {
    if error == crate::ENCRYPTED {
        error.to_owned()
    } else {
        format!("the lifter could not start: {error}")
    }
}

/// A body of comments: why the method is not lifted, then its pseudocode.
fn fallback_body(reason: &str, pseudocode: &std::result::Result<String, String>) -> String {
    let mut body = format!("// fathom: not lifted: {}\n", reason.replace('\n', " "));
    match pseudocode {
        Ok(code) => {
            body.push_str("/*\n");
            // A `*/` in the code would end the comment early.
            body.push_str(&code.trim_end().replace("*/", "*\\/"));
            body.push_str("\n*/\n");
        }
        // Encrypted code has said it all.
        Err(_) if reason == crate::ENCRYPTED => {}
        Err(why) => {
            body.push_str(&format!(
                "// fathom: no pseudocode: {}\n",
                why.replace('\n', "\n// ")
            ));
        }
    }
    body
}

/// Closes `initial_tops` (top-level `TypeDef` row IDs in `bytes`) over all
/// same-assembly `TypeDef`s referenced by their metadata (and, when
/// `include_bodies` is true, their IL method bodies).
pub(crate) fn close_module_types(
    bytes: &[u8],
    initial_tops: &HashSet<u32>,
    include_bodies: bool,
) -> HashSet<u32> {
    let Ok(asm) = Assembly::parse(bytes) else {
        return initial_tops.clone();
    };
    let meta = &asm.metadata;
    let tables = &meta.tables;
    let relations = Relations::build(meta);

    let mut nested_of: HashMap<u32, Vec<u32>> = HashMap::default();
    for (&nested, &enclosing) in &relations.enclosing_type {
        nested_of.entry(enclosing).or_default().push(nested);
    }
    let top_of = |mut rid: u32| -> u32 {
        let mut hops = 0;
        while let Some(&outer) = relations.enclosing_type.get(&rid) {
            if outer == 0 || hops > 64 {
                break;
            }
            rid = outer;
            hops += 1;
        }
        rid
    };
    let is_module = |rid: u32| -> bool {
        TypeDefRow::read(tables, rid).is_ok_and(|row| {
            meta.strings.get(row.name.0).ok().as_deref() == Some("<Module>")
                && meta
                    .strings
                    .get(row.namespace.0)
                    .ok()
                    .as_deref()
                    .unwrap_or("")
                    .is_empty()
        })
    };

    // Reflection names (`Namespace.Type`, `Namespace.Outer+Inner`) for scanning
    // `typeof(...)` strings in CustomAttribute blobs.
    let mut reflection_to_top: HashMap<String, u32> = HashMap::default();
    let type_count = tables.row_count(TableId::TypeDef);
    for rid in 1..=type_count {
        if is_module(rid) {
            continue;
        }
        let mut chain = Vec::new();
        let mut cur = rid;
        let mut hops = 0;
        while cur != 0 && hops <= 64 {
            chain.push(cur);
            match relations.enclosing_type.get(&cur) {
                Some(&outer) if outer != 0 => {
                    cur = outer;
                    hops += 1;
                }
                _ => break,
            }
        }
        chain.reverse();
        let mut full = String::new();
        for (idx, &td) in chain.iter().enumerate() {
            let Ok(row) = TypeDefRow::read(tables, td) else {
                full.clear();
                break;
            };
            let name = meta.strings.get(row.name.0).unwrap_or_default();
            if idx == 0 {
                let ns = meta.strings.get(row.namespace.0).unwrap_or_default();
                if !ns.is_empty() {
                    full.push_str(&ns);
                    full.push('.');
                }
            } else {
                full.push('+');
            }
            full.push_str(&name);
        }
        if !full.is_empty() {
            reflection_to_top.insert(full, top_of(rid));
        }
    }

    struct Walker<'a> {
        asm: &'a Assembly<'a>,
        relations: &'a Relations,
        reflection_to_top: &'a HashMap<String, u32>,
        visited: HashSet<u32>,
        queue: Vec<u32>,
        seen_specs: HashSet<Token>,
    }

    impl<'a> Walker<'a> {
        fn top_of(&self, mut rid: u32) -> u32 {
            let mut hops = 0;
            while let Some(&outer) = self.relations.enclosing_type.get(&rid) {
                if outer == 0 || hops > 64 {
                    break;
                }
                rid = outer;
                hops += 1;
            }
            rid
        }

        fn enqueue_typedef(&mut self, rid: u32) {
            if rid == 0 {
                return;
            }
            let top = self.top_of(rid);
            if top == 0 {
                return;
            }
            let tables = &self.asm.metadata.tables;
            if TypeDefRow::read(tables, top).is_ok_and(|row| {
                self.asm.metadata.strings.get(row.name.0).ok().as_deref() == Some("<Module>")
                    && self
                        .asm
                        .metadata
                        .strings
                        .get(row.namespace.0)
                        .ok()
                        .as_deref()
                        .unwrap_or("")
                        .is_empty()
            }) {
                return;
            }
            if self.visited.insert(top) {
                self.queue.push(top);
            }
        }

        fn visit_type_sig(&mut self, ty: &TypeSig) {
            match ty {
                TypeSig::Primitive(_) | TypeSig::Var(_) | TypeSig::MVar(_) => {}
                TypeSig::Type(_, tok) => self.visit_token(*tok),
                TypeSig::GenericInst(base, args) => {
                    self.visit_type_sig(base);
                    for a in args {
                        self.visit_type_sig(a);
                    }
                }
                TypeSig::Ptr(inner)
                | TypeSig::ByRef(inner)
                | TypeSig::SzArray(inner)
                | TypeSig::Array(inner, _)
                | TypeSig::Pinned(inner) => self.visit_type_sig(inner),
                TypeSig::FnPtr(ms) => self.visit_method_sig(ms),
                TypeSig::Modified { modifier, ty, .. } => {
                    self.visit_type_sig(modifier);
                    self.visit_type_sig(ty);
                }
            }
        }

        fn visit_method_sig(&mut self, ms: &MethodSig) {
            self.visit_type_sig(&ms.ret);
            for p in &ms.params {
                self.visit_type_sig(p);
            }
        }

        fn visit_token(&mut self, tok: Token) {
            if tok.is_null() {
                return;
            }
            let Some(table) = TableId::from_u8(tok.table()) else {
                return;
            };
            let rid = tok.rid();
            let meta = &self.asm.metadata;
            let tables = &meta.tables;
            match table {
                TableId::TypeDef => self.enqueue_typedef(rid),
                TableId::MethodDef => {
                    if let Some(&owner) = self.relations.method_owner.get(&rid) {
                        self.enqueue_typedef(owner);
                    }
                }
                TableId::Field => {
                    if let Some(&owner) = self.relations.field_owner.get(&rid) {
                        self.enqueue_typedef(owner);
                    }
                }
                TableId::TypeSpec => {
                    if !self.seen_specs.insert(tok) {
                        return;
                    }
                    if let Ok(row) = TypeSpecRow::read(tables, rid)
                        && let Ok(blob) = meta.blobs.get(row.signature.0)
                        && let Ok(ty) = sig::type_spec(blob)
                    {
                        self.visit_type_sig(&ty);
                    }
                }
                TableId::MemberRef => {
                    if !self.seen_specs.insert(tok) {
                        return;
                    }
                    if let Ok(row) = MemberRefRow::read(tables, rid) {
                        self.visit_token(row.class);
                        if let Ok(blob) = meta.blobs.get(row.signature.0) {
                            match SigKind::of_blob(blob) {
                                Ok(SigKind::Field) => {
                                    if let Ok(ty) = sig::field(blob) {
                                        self.visit_type_sig(&ty);
                                    }
                                }
                                Ok(SigKind::Method) => {
                                    if let Ok(ms) = sig::method(blob) {
                                        self.visit_method_sig(&ms);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                TableId::MethodSpec => {
                    if !self.seen_specs.insert(tok) {
                        return;
                    }
                    if let Ok(row) = MethodSpecRow::read(tables, rid) {
                        self.visit_token(row.method);
                        if let Ok(blob) = meta.blobs.get(row.instantiation.0)
                            && let Ok(args) = sig::method_spec(blob)
                        {
                            for a in args {
                                self.visit_type_sig(&a);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        fn visit_custom_attrs(&mut self, parent: Token) {
            let Some(rows) = self.relations.custom_attributes.get(&parent) else {
                return;
            };
            let meta = &self.asm.metadata;
            let tables = &meta.tables;
            for &ca_rid in rows {
                let Ok(row) = CustomAttributeRow::read(tables, ca_rid) else {
                    continue;
                };
                self.visit_token(row.constructor);
                // Scan printable tokens inside the attribute blob for reflection
                // type names (`typeof(SomeType)` arguments).
                if let Ok(blob) = meta.blobs.get(row.value.0) {
                    let mut i = 0;
                    while i < blob.len() {
                        let start = i;
                        while i < blob.len()
                            && (blob[i].is_ascii_alphanumeric()
                                || matches!(blob[i], b'.' | b'_' | b'+' | b'`' | b'<' | b'>'))
                        {
                            i += 1;
                        }
                        if i > start
                            && let Ok(s) = std::str::from_utf8(&blob[start..i])
                            && let Some(&top) = self.reflection_to_top.get(s)
                        {
                            self.enqueue_typedef(top);
                        }
                        i += 1;
                    }
                }
            }
        }

        fn visit_generic_params(&mut self, owner: Token) {
            let Some(gps) = self.relations.generic_params.get(&owner) else {
                return;
            };
            let tables = &self.asm.metadata.tables;
            for &gp_rid in gps {
                self.visit_custom_attrs(Token::new(TableId::GenericParam, gp_rid));
                if let Some(constraints) = self.relations.generic_param_constraints.get(&gp_rid) {
                    for &c_rid in constraints {
                        if let Ok(row) = GenericParamConstraintRow::read(tables, c_rid) {
                            self.visit_token(row.constraint);
                        }
                    }
                }
            }
        }
    }

    let mut walker = Walker {
        asm: &asm,
        relations: &relations,
        reflection_to_top: &reflection_to_top,
        visited: HashSet::default(),
        queue: Vec::new(),
        seen_specs: HashSet::default(),
    };
    for &rid in initial_tops {
        walker.enqueue_typedef(rid);
    }

    let mut idx = 0;
    while idx < walker.queue.len() {
        let top = walker.queue[idx];
        idx += 1;
        // Collect `top` and all its nested types.
        let mut family = vec![top];
        let mut fi = 0;
        while fi < family.len() {
            let cur = family[fi];
            fi += 1;
            if let Some(children) = nested_of.get(&cur) {
                family.extend_from_slice(children);
            }
        }
        for td in family {
            if let Ok(row) = TypeDefRow::read(tables, td) {
                walker.visit_token(row.extends);
            }
            if let Some(ifaces) = relations.interface_impls.get(&td) {
                for &ii_rid in ifaces {
                    if let Ok(row) = InterfaceImplRow::read(tables, ii_rid) {
                        walker.visit_token(row.interface);
                    }
                }
            }
            if let Some(mimpls) = relations.method_impls.get(&td) {
                for &mi_rid in mimpls {
                    if let Ok(row) = MethodImplRow::read(tables, mi_rid) {
                        walker.visit_token(row.body);
                        walker.visit_token(row.declaration);
                    }
                }
            }
            walker.visit_custom_attrs(Token::new(TableId::TypeDef, td));
            walker.visit_generic_params(Token::new(TableId::TypeDef, td));

            for f in meta.type_fields(td).unwrap_or_default() {
                if let Ok(row) = FieldRow::read(tables, f)
                    && let Ok(blob) = meta.blobs.get(row.signature.0)
                    && let Ok(ty) = sig::field(blob)
                {
                    walker.visit_type_sig(&ty);
                }
                walker.visit_custom_attrs(Token::new(TableId::Field, f));
            }
            for p in meta.type_properties(td).unwrap_or_default() {
                if let Ok(row) = PropertyRow::read(tables, p)
                    && let Ok(blob) = meta.blobs.get(row.signature.0)
                    && let Ok(ms) = sig::property(blob)
                {
                    walker.visit_method_sig(&ms);
                }
                walker.visit_custom_attrs(Token::new(TableId::Property, p));
            }
            for e in meta.type_events(td).unwrap_or_default() {
                if let Ok(row) = EventRow::read(tables, e) {
                    walker.visit_token(row.event_type);
                }
                walker.visit_custom_attrs(Token::new(TableId::Event, e));
            }
            for m in meta.type_methods(td).unwrap_or_default() {
                let Ok(row) = MethodDefRow::read(tables, m) else {
                    continue;
                };
                if let Ok(blob) = meta.blobs.get(row.signature.0)
                    && let Ok(ms) = sig::method(blob)
                {
                    walker.visit_method_sig(&ms);
                }
                walker.visit_custom_attrs(Token::new(TableId::MethodDef, m));
                walker.visit_generic_params(Token::new(TableId::MethodDef, m));
                for par in meta.method_params(m).unwrap_or_default() {
                    walker.visit_custom_attrs(Token::new(TableId::Param, par));
                }
                if include_bodies
                    && row.rva != 0
                    && let Ok(body) = asm.method_body(row.rva)
                {
                    if !body.local_signature.is_null()
                        && let Ok(sig_row) =
                            StandAloneSigRow::read(tables, body.local_signature.rid())
                        && let Ok(blob) = meta.blobs.get(sig_row.signature.0)
                        && let Ok(locals) = sig::locals(blob)
                    {
                        for l in locals {
                            walker.visit_type_sig(&l);
                        }
                    }
                    for clause in &body.clauses {
                        if clause.kind() == ClauseKind::Catch && clause.class_token_or_filter != 0 {
                            walker.visit_token(Token(clause.class_token_or_filter));
                        }
                    }
                    if let Ok(insns) = opcodes::decode(body.code) {
                        for insn in insns {
                            if let Operand::Token(tok) = insn.operand {
                                walker.visit_token(tok);
                            }
                        }
                    }
                }
            }
        }
    }

    walker.visited
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_string).collect()
    }

    #[test]
    fn marked_bodies_become_comments_and_lines_are_tracked() {
        let text = lines(
            "class A\n{\n    void M()\n    {\n    //@fathom-fallback 06000002 why\n    throw (global::System.Exception)(null);\n    //@fathom-fallback-end\n    }\n    int N()\n    {\n        F();\n        throw (global::System.Exception)(null);\n    }\n}",
        );
        assert_eq!(marked("Asm", &text).len(), 1);
        assert_eq!(marked("Asm", &text)[0].rid, 2);
        assert_eq!(marked("Asm", &text)[0].reason, "why");
        let body = fallback_body("no", &Ok("void M(void)\n{\n  x = 1; /* c */\n}".into()));
        let (out, at) = readable(&text, &mut [body].into_iter());
        let joined = out.join("\n");
        assert!(
            joined.contains("        // fathom: not lifted: no\n        /*\n        void M(void)")
        );
        assert!(joined.contains("x = 1; /* c *\\/"));
        assert!(joined.contains(&format!("        {NOT_REACHED}")));
        assert!(!joined.contains("throw"));
        assert_eq!(at.len(), text.len() + 1);
        // `int N()` keeps its place after the longer body.
        assert_eq!(out[at[8]], "    int N()");
        assert_eq!(*at.last().unwrap(), out.len());
    }

    #[test]
    fn a_body_without_pseudocode_says_why() {
        let body = fallback_body("a\nb", &Err("none\nhere".into()));
        assert_eq!(
            body,
            "// fathom: not lifted: a b\n// fathom: no pseudocode: none\n// here\n"
        );
    }

    #[test]
    fn close_module_types_follows_metadata_and_body_refs() {
        use fathom_cil::sig::{Primitive, TypeKind};
        use fathom_cil::write::{Body, Builder, field_blob, method_blob};

        let mut b = Builder::new();
        let name = b.string("Test");
        let file = b.string("Test.dll");
        let mvid = b.guid([1; 16]);
        b.add(TableId::Module, &[0, file, mvid, 0, 0]);
        b.add(TableId::Assembly, &[0x8004, 1, 0, 0, 0, 0, 0, name, 0]);
        let corlib = b.string("mscorlib");
        let scope = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, 0, 0]);
        let obj_name = b.string("Object");
        let sys_ns = b.string("System");
        let object = b.add(TableId::TypeRef, &[scope.0, obj_name, sys_ns]);

        let mod_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, mod_name, 0, 0, 1, 1]);

        // Pre-compute TypeDef tokens (rid 2 = A, 3 = B, 4 = C, 5 = D, 6 = E).
        let tok_b = Token::new(TableId::TypeDef, 3);
        let tok_c = Token::new(TableId::TypeDef, 4);
        let tok_helper = Token::new(TableId::MethodDef, 2);

        // Field on A of type B (field rid 1).
        let f_sig = b.blob(&field_blob(&TypeSig::Type(TypeKind::Class, tok_b)));
        let f_name = b.string("b");
        b.add(TableId::Field, &[0x0001, f_name, f_sig]);

        // Method 1 on A: `call D::Helper; ret`
        let m_sig = b.blob(&method_blob(&MethodSig {
            header: 0,
            generic_param_count: 0,
            ret: TypeSig::Primitive(Primitive::Void),
            params: vec![],
            required_param_count: 0,
        }));
        let mut code = vec![0x28]; // call
        code.extend_from_slice(&tok_helper.0.to_le_bytes());
        code.push(0x2a); // ret
        let rva_a = b.body(&Body {
            code,
            max_stack: 1,
            ..Default::default()
        });
        let rva_d = b.body(&Body {
            code: vec![0x2a],
            max_stack: 1,
            ..Default::default()
        });
        let run_name = b.string("Run");
        let helper_name = b.string("Helper");
        b.add(TableId::MethodDef, &[rva_a, 0, 0x96, run_name, m_sig, 1]);
        b.add(TableId::MethodDef, &[rva_d, 0, 0x96, helper_name, m_sig, 1]);

        let ns_app = b.string("App");
        let ns_lib = b.string("com.lib");
        let (na, nb, nc, nd, ne) = (
            b.string("A"),
            b.string("B"),
            b.string("C"),
            b.string("D"),
            b.string("E"),
        );
        // rid 2: A (field 1, method 1)
        b.add(TableId::TypeDef, &[0x100001, na, ns_app, object.0, 1, 1]);
        // rid 3: B extends C (no fields, no methods)
        b.add(TableId::TypeDef, &[0x100001, nb, ns_lib, tok_c.0, 2, 2]);
        // rid 4: C extends Object
        b.add(TableId::TypeDef, &[0x100001, nc, ns_lib, object.0, 2, 2]);
        // rid 5: D extends Object (method 2)
        b.add(TableId::TypeDef, &[0x100001, nd, ns_lib, object.0, 2, 2]);
        // rid 6: E extends Object (unrelated)
        b.add(TableId::TypeDef, &[0x100001, ne, ns_lib, object.0, 2, 3]);

        let image = b.finish(Token(0));
        let mut initial = HashSet::default();
        initial.insert(2); // A

        // Metadata-only closure pulls in B and C, not D (body-only) or E.
        let meta_only = close_module_types(&image, &initial, false);
        assert!(meta_only.contains(&2));
        assert!(meta_only.contains(&3));
        assert!(meta_only.contains(&4));
        assert!(!meta_only.contains(&5));
        assert!(!meta_only.contains(&6));

        // Body-inclusive closure also pulls in D, still excluding E.
        let with_bodies = close_module_types(&image, &initial, true);
        assert!(with_bodies.contains(&2));
        assert!(with_bodies.contains(&3));
        assert!(with_bodies.contains(&4));
        assert!(with_bodies.contains(&5));
        assert!(!with_bodies.contains(&6));
    }
}
