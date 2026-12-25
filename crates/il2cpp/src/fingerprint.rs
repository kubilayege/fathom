//! Which methods two builds of a game compiled to the same code.
//!
//! Two builds never share addresses, metadata indices or string literal
//! numbers, so their bytes always differ. A fingerprint reads a method's
//! ARM64 code with every address in it replaced by what is there: the name
//! of the method called, the text of the string literal, the type, the
//! bytes of a constant. Equal fingerprints are the same code doing the same
//! thing to the same names; different ones may still be the same C# (a
//! field that moved, a register chosen differently).

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use crate::image::Image;
use crate::lift::runtime::{Runtime, Usage};
use crate::metadata::{Metadata, NONE};
use crate::registration::{Registration, Ty};
use crate::{Layout, Result};
use fathom_cil::det::HashMap;

/// What each integer register is known to hold: an address in the image.
type Registers = [Option<u64>; 32];

/// How many bytes at an address the code only takes are compared: enough
/// for the lookup tables of ordinary `switch` statements.
const TABLE_BYTES: u64 = 256;
/// How many instructions of a native function without a name name it.
const NATIVE_WORDS: usize = 64;

/// A method of a build.
pub struct Method {
    /// Its metadata method index.
    pub index: u32,
    /// Its assembly's name, without `.dll`, and its token there.
    pub assembly: String,
    pub token: u32,
    /// What its code does (the code of all its generic instances when it
    /// has those); `None` when it has none or the build is not ARM64.
    pub code: Option<u64>,
}

/// The methods of the types `accept` accepts (by metadata type index).
pub fn methods(
    library: &[u8],
    metadata: &[u8],
    accept: &dyn Fn(u32) -> bool,
) -> Result<Vec<Method>> {
    let image = Image::parse(library)?;
    let metadata = Metadata::parse(metadata)?;
    let registration = Registration::find(&image, &metadata)?;
    let layout = Layout::new(&metadata)?;
    let rt = Runtime::new(&image, &metadata, &registration);
    let mut reader = Reader {
        rt: &rt,
        layout: &layout,
        targets: HashMap::default(),
        method_names: HashMap::default(),
    };
    let mut instances: HashMap<u32, Vec<(u64, u64)>> = HashMap::default();
    for (&address, specs) in &rt.specs {
        for spec in specs.iter().filter_map(|&s| registration.method_spec(s)) {
            let arguments = hashed(|h| {
                reader.types(h, &spec.class_args);
                reader.types(h, &spec.method_args);
            });
            let bodies = instances.entry(spec.method).or_default();
            bodies.push((arguments, address));
        }
    }
    let mut found = Vec::new();
    for index in 0..metadata.method_count() {
        let owner = layout.method_owner.get(index as usize).copied();
        if !owner.is_some_and(accept) {
            continue;
        }
        let (Some(method), Some(&(image, _))) =
            (metadata.method(index), layout.methods.get(index as usize))
        else {
            continue;
        };
        let code = if rt.image.is_32bit() {
            None
        } else if let Some(&address) = rt.method_addresses.get(&index) {
            Some(reader.code(address))
        } else {
            instances.get(&index).map(|bodies| {
                let mut bodies: Vec<(u64, u64)> = bodies
                    .iter()
                    .map(|&(arguments, address)| (arguments, reader.code(address)))
                    .collect();
                bodies.sort_unstable();
                bodies.dedup();
                hashed(|h| bodies.hash(h))
            })
        };
        found.push(Method {
            index,
            assembly: metadata
                .image(image)
                .map_or("", |image| image.name)
                .trim_end_matches(".dll")
                .to_string(),
            token: method.token,
            code,
        });
    }
    Ok(found)
}

/// A name without the numbers the compiler gives its own types and members
/// (`<Run>d__12`, `<>c__DisplayClass3_0`), which shift when the source
/// around them changes.
pub fn stable_name(name: &str) -> String {
    match name.rfind('>') {
        Some(at) => {
            let (kept, rest) = name.split_at(at);
            let numbers = |c: char| c.is_ascii_digit() || c == '_';
            kept.to_string() + &rest.replace(numbers, "")
        }
        None => name.to_string(),
    }
}

fn hashed(write: impl FnOnce(&mut DefaultHasher)) -> u64 {
    let mut hasher = DefaultHasher::new();
    write(&mut hasher);
    hasher.finish()
}

struct Reader<'r, 'a> {
    rt: &'r Runtime<'a>,
    layout: &'r Layout,
    /// What code at an address outside the method is.
    targets: HashMap<u64, u64>,
    method_names: HashMap<u32, u64>,
}

impl Reader<'_, '_> {
    /// The fingerprint of the function at `start`.
    fn code(&mut self, start: u64) -> u64 {
        let words = self.words(start, usize::MAX);
        let leaders = registers_at_joins(self.rt.image, start, &words);
        let mut hasher = DefaultHasher::new();
        let mut state = Registers::default();
        for (i, &word) in words.iter().enumerate() {
            if let Some(known) = leaders.get(&i) {
                state = *known;
            }
            let pc = start + i as u64 * 4;
            self.instruction(&mut hasher, word, pc, (start, words.len()), &state);
            if ends(word) {
                state = Registers::default();
            } else {
                advance(self.rt.image, word, pc, &mut state);
            }
        }
        hasher.finish()
    }

    fn words(&self, start: u64, limit: usize) -> Vec<u32> {
        let count = (self.rt.extent(start) / 4).min(limit as u64);
        self.rt
            .image
            .bytes(start, count * 4)
            .unwrap_or_default()
            .chunks_exact(4)
            .map(|word| u32::from_le_bytes(word.try_into().expect("four bytes")))
            .collect()
    }

    /// Adds one instruction, with the addresses it names read.
    fn instruction(
        &mut self,
        h: &mut DefaultHasher,
        word: u32,
        pc: u64,
        body: (u64, usize),
        state: &Registers,
    ) {
        if let Some((target, mask)) = branch(word, pc) {
            (word & !mask).hash(h);
            let inside = target.checked_sub(body.0).map(|d| d / 4);
            match inside.filter(|&d| d < body.1 as u64) {
                Some(at) => (0u8, at as i64 - ((pc - body.0) / 4) as i64).hash(h),
                None => (1u8, self.target(target)).hash(h),
            }
            return;
        }
        if let Some((_, page)) = page(word, pc) {
            // The page alone says nothing; what it leads to is read where
            // it is used.
            (word & 0x9f00_001f).hash(h);
            if word >> 31 == 0 {
                self.data(h, page, 0);
            }
            return;
        }
        let base = state[(word >> 5 & 31) as usize];
        match (literal(word, pc), base) {
            (Some(address), _) => {
                (word & !0x00ff_ffe0).hash(h);
                self.data(h, address, 4 << (word >> 30 & 3).min(2));
            }
            (None, Some(base)) if is_add(word) => {
                (word & !0x003f_fc00).hash(h);
                self.data(h, base + u64::from(word >> 10 & 0xfff), 0);
            }
            (None, Some(base)) if is_offset_access(word) => {
                (word & !0x003f_fc00).hash(h);
                let (offset, size) = offset_access(word);
                let load = word >> 22 & 3 != 0;
                self.data(h, base + offset, if load { size } else { 0 });
            }
            (None, Some(base)) if is_access(word) => {
                word.hash(h);
                self.data(h, base, 0);
            }
            _ => word.hash(h),
        }
    }

    /// What is at `address`, which the code reads `size` bytes of, or only
    /// takes when that is 0.
    fn data(&mut self, h: &mut DefaultHasher, address: u64, size: u64) {
        let image = self.rt.image;
        if image.is_code(address) {
            (2u8, self.target(address)).hash(h);
            return;
        }
        if !image.is_readonly(address, size.max(1)) {
            match self.rt.usage(address) {
                Some(usage) => self.usage(h, usage),
                // A variable: static data the names do not reach.
                None => 3u8.hash(h),
            }
            return;
        }
        if image.is_relocated(address) {
            let to = image.pointer(address).unwrap_or(0);
            4u8.hash(h);
            if image.is_code(to) {
                self.target(to).hash(h);
            } else if let Some(usage) = self.rt.usage(to) {
                self.usage(h, usage);
            }
            return;
        }
        if size > 0 {
            (5u8, image.bytes(address, size)).hash(h);
            return;
        }
        match image.c_string(address) {
            Some(text) if text.len() > 3 && text.bytes().all(|b| (32..127).contains(&b)) => {
                (6u8, text).hash(h);
            }
            _ => {
                let length = (1..=TABLE_BYTES)
                    .rev()
                    .find(|&n| image.is_readonly(address, n))
                    .unwrap_or(0);
                (7u8, image.bytes(address, length)).hash(h);
            }
        }
    }

    fn usage(&mut self, h: &mut DefaultHasher, usage: Usage) {
        let registration = self.rt.registration;
        match usage {
            Usage::Class(ty) => {
                10u8.hash(h);
                self.ty(h, &registration.ty(ty));
            }
            Usage::Type(ty) => {
                11u8.hash(h);
                self.ty(h, &registration.ty(ty));
            }
            Usage::Method(method) => (12u8, self.method(method)).hash(h),
            Usage::Field(ty, field) => {
                13u8.hash(h);
                let ty = registration.ty(ty);
                self.ty(h, &ty);
                if let Ty::Def { def, .. } | Ty::GenericInst { def, .. } = ty
                    && let Some(def) = self.rt.metadata.type_def(def)
                    && let Some(field) = self.rt.metadata.field(def.field_start + field)
                {
                    stable_name(field.name).hash(h);
                }
            }
            Usage::String(index) => (14u8, self.rt.metadata.string_literal(index)).hash(h),
            Usage::MethodSpec(index) => (15u8, self.spec(index)).hash(h),
        }
    }

    /// What code at `address` is: the managed methods it was compiled from
    /// (the first by hash, of methods that share it), a helper of the
    /// runtime, or else its first instructions.
    fn target(&mut self, address: u64) -> u64 {
        if let Some(&known) = self.targets.get(&address) {
            return known;
        }
        let rt = self.rt;
        let methods = rt.methods.get(&address).into_iter().flatten();
        let methods: Vec<u64> = methods.map(|&m| self.method(m)).collect();
        let specs = rt.specs.get(&address).into_iter().flatten();
        let specs: Vec<u64> = specs.map(|&s| self.spec(s)).collect();
        let found = if let Some(first) = methods.into_iter().chain(specs).min() {
            first
        } else if let Some(helper) = rt.helper(address) {
            hashed(|h| (20u8, helper).hash(h))
        } else {
            let mut words = self.words(address, NATIVE_WORDS);
            if let Some(end) = words.iter().position(|&w| ends(w)) {
                words.truncate(end + 1);
            }
            hashed(|h| {
                for &word in &words {
                    native(word).hash(h);
                }
            })
        };
        self.targets.insert(address, found);
        found
    }

    fn spec(&mut self, index: u32) -> u64 {
        let Some(spec) = self.rt.registration.method_spec(index) else {
            return 0;
        };
        let method = self.method(spec.method);
        hashed(|h| {
            method.hash(h);
            self.types(h, &spec.class_args);
            self.types(h, &spec.method_args);
        })
    }

    fn method(&mut self, index: u32) -> u64 {
        if let Some(&known) = self.method_names.get(&index) {
            return known;
        }
        let metadata = self.rt.metadata;
        let registration = self.rt.registration;
        let found = hashed(|h| {
            let Some(method) = metadata.method(index) else {
                return;
            };
            if let Some(&owner) = self.layout.method_owner.get(index as usize) {
                self.type_name(h, owner);
            }
            stable_name(method.name).hash(h);
            (method.flags & 0x10).hash(h);
            let mut used = |ty: u32| {
                let used = registration.type_use(ty);
                self.ty(h, &used.ty);
                used.by_ref.hash(h);
            };
            used(method.return_type);
            for i in 0..u32::from(method.parameter_count) {
                if let Some(parameter) = metadata.parameter(method.parameter_start + i) {
                    used(parameter.type_index);
                }
            }
        });
        self.method_names.insert(index, found);
        found
    }

    fn type_name(&self, h: &mut DefaultHasher, index: u32) {
        let mut current = index;
        for _ in 0..32 {
            let Some(def) = self.rt.metadata.type_def(current) else {
                break;
            };
            (def.namespace, stable_name(def.name)).hash(h);
            current = self
                .layout
                .enclosing
                .get(current as usize)
                .copied()
                .unwrap_or(NONE);
        }
    }

    fn types(&self, h: &mut DefaultHasher, types: &[Ty]) {
        types.len().hash(h);
        for ty in types {
            self.ty(h, ty);
        }
    }

    fn ty(&self, h: &mut DefaultHasher, ty: &Ty) {
        std::mem::discriminant(ty).hash(h);
        match ty {
            Ty::Primitive(kind) => kind.hash(h),
            Ty::Def { def, .. } => self.type_name(h, *def),
            Ty::GenericInst { def, args, .. } => {
                self.type_name(h, *def);
                self.types(h, args);
            }
            Ty::Var(n) | Ty::MVar(n) => n.hash(h),
            Ty::Ptr(inner) | Ty::SzArray(inner) => self.ty(h, inner),
            Ty::Array(inner, rank) => {
                rank.hash(h);
                self.ty(h, inner);
            }
            Ty::FnPtr | Ty::Unknown => {}
        }
    }
}

/// What the registers hold wherever code is jumped to: what every way there
/// agrees on. By instruction number.
fn registers_at_joins(image: &Image, start: u64, words: &[u32]) -> HashMap<usize, Registers> {
    let mut joins: HashMap<usize, Registers> = HashMap::default();
    let meet = |joins: &mut HashMap<usize, Registers>, at: usize, state: &Registers| {
        let Some(known) = joins.get_mut(&at) else {
            joins.insert(at, *state);
            return true;
        };
        let mut changed = false;
        for (known, new) in known.iter_mut().zip(state) {
            if known.is_some() && *known != *new {
                *known = None;
                changed = true;
            }
        }
        changed
    };
    // Each round only forgets registers, so this ends; code that needs more
    // rounds than this is read without any.
    for _ in 0..32 {
        let mut changed = false;
        let mut state = Some(Registers::default());
        for (i, &word) in words.iter().enumerate() {
            if let Some(known) = joins.get(&i).copied() {
                if let Some(before) = &state {
                    changed |= meet(&mut joins, i, before);
                    state = joins.get(&i).copied();
                } else {
                    state = Some(known);
                }
            }
            // Code only a table leads to: nothing is known there.
            let mut now = state.unwrap_or_default();
            let pc = start + i as u64 * 4;
            if let Some((target, _)) = branch(word, pc)
                && word >> 26 != 0x25
                && let Some(at) = target.checked_sub(start).map(|d| (d / 4) as usize)
                && at < words.len()
            {
                changed |= meet(&mut joins, at, &now);
            }
            if ends(word) {
                state = None;
            } else {
                advance(image, word, pc, &mut now);
                state = Some(now);
            }
        }
        if !changed {
            return joins;
        }
    }
    joins
        .into_keys()
        .map(|at| (at, Registers::default()))
        .collect()
}

/// Whether the instruction after `word` is reached another way: after `b`,
/// `br`, `ret` and `brk`.
fn ends(word: u32) -> bool {
    word >> 26 == 0x05
        || matches!(word & 0xffff_fc1f, 0xd61f_0000 | 0xd65f_0000)
        || word & 0xffe0_001f == 0xd420_0000
        || matches!(word & 0xffff_f800, 0xd71f_0800 | 0xd65f_0800)
}

/// Where a direct branch goes, and the bits of `word` that say so.
fn branch(word: u32, pc: u64) -> Option<(u64, u32)> {
    let (mask, low, bits) = if word & 0x7c00_0000 == 0x1400_0000 {
        (0x03ff_ffff, 0, 26)
    } else if word & 0xff00_0000 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
        (0x00ff_ffe0, 5, 19)
    } else if word & 0x7e00_0000 == 0x3600_0000 {
        (0x0007_ffe0, 5, 14)
    } else {
        return None;
    };
    let offset = signed(u64::from((word & mask) >> low), bits) * 4;
    Some((pc.wrapping_add_signed(offset), mask))
}

fn signed(value: u64, bits: u32) -> i64 {
    ((value << (64 - bits)) as i64) >> (64 - bits)
}

/// The register and address of `adrp` (its page) and `adr`.
fn page(word: u32, pc: u64) -> Option<(usize, u64)> {
    if word & 0x1f00_0000 != 0x1000_0000 {
        return None;
    }
    let offset = signed(u64::from((word >> 5 & 0x7_ffff) << 2 | word >> 29 & 3), 21);
    let address = if word >> 31 == 1 {
        (pc & !0xfff).wrapping_add_signed(offset << 12)
    } else {
        pc.wrapping_add_signed(offset)
    };
    Some(((word & 31) as usize, address))
}

/// The address a load from beside the code reads.
fn literal(word: u32, pc: u64) -> Option<u64> {
    (word & 0x3b00_0000 == 0x1800_0000)
        .then(|| pc.wrapping_add_signed(signed(u64::from(word >> 5 & 0x7_ffff), 19) * 4))
}

/// `add xd, xn, #imm`.
fn is_add(word: u32) -> bool {
    word & 0xffc0_0000 == 0x9100_0000
}

/// A load or store.
fn is_access(word: u32) -> bool {
    word >> 25 & 5 == 4
}

/// A load or store at an unsigned offset from a register.
fn is_offset_access(word: u32) -> bool {
    word & 0x3b00_0000 == 0x3900_0000
}

/// The offset and size of [`is_offset_access`].
fn offset_access(word: u32) -> (u64, u64) {
    let vector = word >> 26 & 1 == 1;
    let scale = if vector && word >> 23 & 1 == 1 {
        4
    } else {
        word >> 30
    };
    (u64::from(word >> 10 & 0xfff) << scale, 1 << scale)
}

/// The registers after `word`: what it writes is known only for the
/// instructions that make addresses.
fn advance(image: &Image, word: u32, pc: u64, state: &mut Registers) {
    let d = (word & 31) as usize;
    let n = (word >> 5 & 31) as usize;
    if word >> 26 == 0x25 || word & 0xffff_fc1f == 0xd63f_0000 {
        // A call: the callee's registers.
        for register in state.iter_mut().take(19) {
            *register = None;
        }
        state[30] = None;
        return;
    }
    if branch(word, pc).is_some() {
        return;
    }
    let value = if let Some((_, address)) = page(word, pc) {
        Some(address)
    } else if is_add(word) {
        state[n].map(|base| base + u64::from(word >> 10 & 0xfff))
    } else if word & 0xffe0_ffe0 == 0xaa00_03e0 {
        // mov xd, xm
        state[(word >> 16 & 31) as usize]
    } else if word & 0xffc0_0000 == 0xf940_0000 {
        // A pointer the loader fills in (the global offset table).
        state[n]
            .map(|base| base + offset_access(word).0)
            .filter(|&at| image.is_relocated(at) && image.is_readonly(at, 8))
            .and_then(|at| image.pointer(at))
    } else {
        None
    };
    if is_access(word) {
        // A pair's second register, and the base an access moves.
        if word & 0x3a00_0000 == 0x2800_0000 {
            state[(word >> 10 & 31) as usize] = None;
        }
        let moves = word & 0x3b20_0400 == 0x3800_0400 || word & 0x3a80_0000 == 0x2880_0000;
        if moves {
            state[n] = None;
        }
    }
    state[d] = value;
    state[31] = None;
}

/// An instruction of a native function without its addresses.
fn native(word: u32) -> u32 {
    if let Some((_, mask)) = branch(word, 0) {
        word & !mask
    } else if page(word, 0).is_some() {
        word & 0x9f00_001f
    } else if is_add(word) || is_offset_access(word) {
        word & !0x003f_fc00
    } else {
        word
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiler_generated_names_lose_their_numbers() {
        assert_eq!(stable_name("<Run>d__12"), "<Run>d");
        assert_eq!(stable_name("<>c__DisplayClass3_0"), "<>cDisplayClass");
        assert_eq!(stable_name("<Run>g__Local2|3_0"), "<Run>gLocal|");
        assert_eq!(stable_name("Level_2"), "Level_2");
    }

    #[test]
    fn decodes_what_makes_addresses() {
        // b.ne #-8; cbz x0, #16; tbz w0, #0, #12; bl #4
        assert_eq!(branch(0x54ff_ffc1, 0x1000).map(|b| b.0), Some(0xff8));
        assert_eq!(branch(0xb400_0080, 0x1000).map(|b| b.0), Some(0x1010));
        assert_eq!(branch(0x3600_0060, 0x1000).map(|b| b.0), Some(0x100c));
        assert_eq!(branch(0x9400_0001, 0x1000).map(|b| b.0), Some(0x1004));
        assert_eq!(branch(0xd503_201f, 0x1000), None);
        // adrp x8, #0x2000 (from page 0x1000); adr x0, #-4
        assert_eq!(page(0xd000_0008, 0x1234), Some((8, 0x3000)));
        assert_eq!(page(0x10ff_ffe0, 0x1000), Some((0, 0xffc)));
        // ldr x1, [x8, #0x330]; ldr q0, [x8, #16]; ldrb w9, [x8, #3]
        assert_eq!(offset_access(0xf941_9901), (0x330, 8));
        assert_eq!(offset_access(0x3dc0_0500), (16, 16));
        assert_eq!(offset_access(0x3940_0d09), (3, 1));
        // ret, br x8, b, brk #1; not bl, nop
        assert!([0xd65f_03c0, 0xd61f_0100, 0x1400_0001, 0xd420_0020].map(ends) == [true; 4]);
        assert!([0x9400_0001, 0xd503_201f].map(ends) == [false; 2]);
    }
}
