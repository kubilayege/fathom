//! Whether the code after an inlined call and the arm without the call are the
//! same code.
//!
//! An inlined method that does nothing on a null field is recovered by sending
//! control to the null arm and putting the call before it. That is right only
//! when the null arm is the code after the call. It is not always: for
//! `b.Release(); b.Release();` the compiler may test the field once and send
//! null past both.

use super::*;
use std::collections::BTreeMap;

/// The blocks to compare, as the recoveries so far left them.
pub(super) struct Code<'m> {
    pub by_block: &'m BTreeMap<i32, Vec<OpId>>,
    pub succs: &'m HashMap<i32, Vec<i32>>,
}

/// What an op does that later code or the outside can see, with the constants
/// it is given.
#[derive(PartialEq)]
struct Effect {
    code: OpCode,
    /// The code address called, or the method of a recovered call.
    target: u64,
    constants: Vec<Option<u64>>,
}

/// Blocks compared at most, and blocks in one straight run.
const MAX_PAIRS: u32 = 2000;
const MAX_RUN: usize = 256;

impl Translator<'_, '_, '_, '_> {
    /// Whether the code after `called` reaches `null_arm`, or does what it
    /// does. `own` are ops of `null_arm` that belong to the inlined method.
    pub(super) fn null_arm_goes_on_alike(
        &self,
        called: OpId,
        null_arm: i32,
        own: &[OpId],
        code: &Code<'_>,
    ) -> bool {
        let Some(from) = self.op(called).get_parent() else {
            return false;
        };
        let from = self.block_index(from);
        self.same_code(
            (from, Some(called)),
            null_arm,
            own,
            code,
            &mut Default::default(),
        )
    }

    /// Whether the code from block `x`, or from after an op of it, and the code
    /// from block `y` have the same effects, whichever way control goes.
    fn same_code(
        &self,
        (x, after): (i32, Option<OpId>),
        y: i32,
        own: &[OpId],
        code: &Code<'_>,
        seen: &mut (HashSet<(i32, i32)>, u32),
    ) -> bool {
        if after.is_none() && (x == y || !seen.0.insert((x, y))) {
            return true;
        }
        seen.1 += 1;
        if seen.1 > MAX_PAIRS {
            return false;
        }
        let Some((one, end_x)) = self.straight_run(x, after, own, code) else {
            return false;
        };
        let Some((other, end_y)) = self.straight_run(y, None, own, code) else {
            return false;
        };
        if one != other {
            return false;
        }
        if end_x == end_y {
            return true;
        }
        let ways = |b: i32| code.succs.get(&b).map_or(&[][..], Vec::as_slice);
        let (from_x, from_y) = (ways(end_x), ways(end_y));
        if from_x.len() != from_y.len() {
            return false;
        }
        let before = seen.0.clone();
        if (from_x.iter().zip(from_y)).all(|(&a, &b)| self.same_code((a, None), b, own, code, seen))
        {
            return true;
        }
        // The same branch the other way round.
        seen.0 = before;
        from_x.len() == 2
            && (from_x.iter().zip(from_y.iter().rev()))
                .all(|(&a, &b)| self.same_code((a, None), b, own, code, seen))
    }

    /// The effects from block `b`, or from after an op of it, up to where
    /// control ends or parts, and the block that is in.
    fn straight_run(
        &self,
        mut b: i32,
        mut after: Option<OpId>,
        own: &[OpId],
        code: &Code<'_>,
    ) -> Option<(Vec<Effect>, i32)> {
        let mut effects = Vec::new();
        for _ in 0..MAX_RUN {
            for &o in code.by_block.get(&b).into_iter().flatten() {
                if let Some(op) = after {
                    if op == o {
                        after = None;
                    }
                    continue;
                }
                if own.contains(&o) {
                    continue;
                }
                effects.extend(self.effect(o));
            }
            match code.succs.get(&b).map_or(&[][..], Vec::as_slice) {
                &[next] => b = next,
                _ => return Some((effects, b)),
            }
        }
        None
    }

    fn effect(&self, o: OpId) -> Option<Effect> {
        let op = self.op(o);
        let mut given: Vec<VarnodeId> = Vec::new();
        let mut code = op.code();
        let target = if let Some(call) = self.ext_calls.get(&o) {
            code = OpCode::Call;
            u64::from(call.method)
        } else if self.dropped.contains(&o) {
            return None;
        } else {
            match code {
                OpCode::Call => {
                    given.extend((1..op.num_input()).map(|i| op.get_in(i)));
                    self.target(op)
                }
                OpCode::Callind
                | OpCode::Callother
                | OpCode::Store
                | OpCode::Return
                | OpCode::Branchind => {
                    given.extend((1..op.num_input()).map(|i| op.get_in(i)));
                    0
                }
                _ => return None,
            }
        };
        let constants = (given.into_iter())
            .map(|v| self.constant(self.peel_copy_cast(v)))
            .collect();
        Some(Effect {
            code,
            target,
            constants,
        })
    }
}
