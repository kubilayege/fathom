//! What a method's inputs should be to reach all of its code, and how much of
//! it they reached.

use crate::resolve::Resolver;
use crate::world::World;
use fathom_cil::opcodes::{Instruction, Operand, decode};
use fathom_il2cpp::registration::Ty;
use std::collections::{BTreeSet, HashSet};

/// What of a method's code ran.
#[derive(Default)]
pub struct Cover {
    /// Instructions, by offset.
    pub ran: HashSet<u32>,
    /// Branches, with where they went.
    pub ways: HashSet<(u32, u32)>,
}

impl Cover {
    pub fn clear(&mut self) {
        self.ran.clear();
        self.ways.clear();
    }
}

/// Whether `i` chooses where to go on.
pub fn branches(i: &Instruction) -> bool {
    matches!(i.operand, Operand::Target(_) | Operand::Targets(_))
        && !matches!(i.opcode.name.trim_end_matches(".s"), "br" | "leave")
}

/// What a method compares its inputs to, and what it reads besides them.
#[derive(Default)]
pub struct Aim {
    pub ints: Vec<i64>,
    pub floats: Vec<f64>,
    /// Static fields: where each is and its type.
    pub statics: Vec<(u64, Ty)>,
}

impl Aim {
    pub fn of(w: &mut World, r: &Resolver, method: u32) -> Self {
        let mut a = Self::default();
        let Some((module, body)) = r.body(method) else {
            return a;
        };
        let Ok(code) = decode(body.code) else {
            return a;
        };
        for i in &code {
            match &i.operand {
                Operand::I(v) => a.ints.push(i64::from(*v)),
                Operand::I8(v) => a.ints.push(*v),
                Operand::R4(v) => a.floats.push(f64::from(f32::from_bits(*v))),
                Operand::R8(v) => a.floats.push(f64::from_bits(*v)),
                Operand::Targets(t) => a.ints.extend(0..=t.len().min(64) as i64),
                Operand::Token(t) if matches!(i.opcode.name, "ldsfld" | "ldsflda") => {
                    let Some((owner @ Ty::Def { .. }, field)) = r.field(module, *t) else {
                        continue;
                    };
                    let Some(ty) = w
                        .def_and_args(&owner)
                        .and_then(|(def, _)| w.metadata.type_def(def))
                        .and_then(|d| w.metadata.field(d.field_start + field))
                        .map(|f| w.registration.type_use(f.type_index).ty)
                    else {
                        continue;
                    };
                    if let Some(at) = w.static_field(&owner, field)
                        && a.statics.iter().all(|s| s.0 != at)
                    {
                        a.statics.push((at, ty));
                    }
                }
                _ => {}
            }
        }
        a.ints.sort_unstable();
        a.ints.dedup();
        a.floats.sort_by(f64::total_cmp);
        a.floats.dedup();
        a
    }
}

/// A method's code, to tell how much of it ran.
pub struct Code {
    /// Instructions that do something.
    real: Vec<u32>,
    /// Every way out of every branch.
    ways: BTreeSet<(u32, u32)>,
}

impl Code {
    pub fn of(r: &Resolver, method: u32) -> Option<Self> {
        let (_, body) = r.body(method)?;
        let code = decode(body.code).ok()?;
        let idle = |i: &Instruction| {
            matches!(
                i.opcode.name.trim_end_matches(".s"),
                "nop" | "br" | "leave" | "endfinally"
            )
        };
        let real = code.iter().filter(|i| !idle(i)).map(|i| i.offset).collect();
        let mut ways = BTreeSet::new();
        for (n, i) in code.iter().enumerate().filter(|(_, i)| branches(i)) {
            ways.extend(code.get(n + 1).map(|next| (i.offset, next.offset)));
            match &i.operand {
                Operand::Target(t) => {
                    ways.insert((i.offset, *t as u32));
                }
                Operand::Targets(t) => ways.extend(t.iter().map(|&t| (i.offset, t as u32))),
                _ => {}
            }
        }
        Some(Self { real, ways })
    }

    fn ran(&self, c: &Cover) -> usize {
        self.real.iter().filter(|&o| c.ran.contains(o)).count()
    }

    fn taken(&self, c: &Cover) -> usize {
        self.ways.iter().filter(|&w| c.ways.contains(w)).count()
    }

    /// Whether every branch went every way.
    pub fn covered(&self, c: &Cover) -> bool {
        self.taken(c) == self.ways.len()
    }

    /// Whether less than half of the code ran.
    pub fn thin(&self, c: &Cover) -> bool {
        self.ran(c) * 2 < self.real.len()
    }

    pub fn show(&self, c: &Cover) -> String {
        format!(
            "{{ran {}/{} ways {}/{}}}",
            self.ran(c),
            self.real.len(),
            self.taken(c),
            self.ways.len()
        )
    }
}
