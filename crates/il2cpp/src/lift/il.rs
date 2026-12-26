//! An IL assembler: instructions with labels, long-form branches, and the
//! stack depth tracked for `maxstack`.

use fathom_cil::Token;
use fathom_cil::write::Clause;
use std::collections::{BTreeSet, HashSet};

/// An exception clause recorded by label indices and resolved in [`Asm::finish`].
#[derive(Clone, Copy, Debug)]
pub struct ClauseLabels {
    /// 0 catch, 2 finally.
    pub flags: u32,
    pub try_start: usize,
    pub try_end: usize,
    pub handler_start: usize,
    pub handler_end: usize,
    pub class_or_filter: u32,
}

#[derive(Default)]
pub struct Asm {
    pub code: Vec<u8>,
    /// Label positions, once placed.
    labels: Vec<Option<u32>>,
    /// (where the 4-byte offset goes, label, offset counted from).
    fixups: Vec<(usize, usize, u32)>,
    clauses: Vec<ClauseLabels>,
    depth: i32,
    pub max_depth: i32,
    /// Where cast checks (`ldloc|ldarg x; castclass K; pop`) start.
    cast_checks: Vec<u32>,
}

impl Asm {
    pub fn label(&mut self) -> usize {
        self.labels.push(None);
        self.labels.len() - 1
    }

    pub fn place(&mut self, label: usize) {
        self.labels[label] = Some(self.code.len() as u32);
        // Code after a branch starts with an empty stack.
        self.depth = 0;
    }

    fn stack(&mut self, pop: i32, push: i32) {
        self.depth -= pop;
        self.depth += push;
        self.max_depth = self.max_depth.max(self.depth);
    }

    fn byte(&mut self, b: u8, pop: i32, push: i32) {
        self.code.push(b);
        self.stack(pop, push);
    }

    fn wide(&mut self, b: u8, pop: i32, push: i32) {
        self.code.push(0xfe);
        self.code.push(b);
        self.stack(pop, push);
    }

    fn token(&mut self, b: u8, token: Token, pop: i32, push: i32) {
        self.code.push(b);
        self.code.extend_from_slice(&token.0.to_le_bytes());
        self.stack(pop, push);
    }

    /// `ldftn method`: the method's code pointer, for a delegate.
    pub fn ldftn(&mut self, token: Token) {
        self.wide(0x06, 0, 1);
        self.code.extend_from_slice(&token.0.to_le_bytes());
    }

    /// `ldvirtftn method`: the virtual method's code pointer off the object on
    /// top of the stack, for a delegate.
    pub fn ldvirtftn(&mut self, token: Token) {
        self.wide(0x07, 1, 1);
        self.code.extend_from_slice(&token.0.to_le_bytes());
    }

    pub fn ldarg(&mut self, n: u16) {
        self.wide(0x09, 0, 1);
        self.code.extend_from_slice(&n.to_le_bytes());
    }

    pub fn ldarga(&mut self, n: u16) {
        self.wide(0x0a, 0, 1);
        self.code.extend_from_slice(&n.to_le_bytes());
    }

    pub fn starg(&mut self, n: u16) {
        let [lo, hi] = n.to_le_bytes();
        let len = self.code.len();
        if self.depth == 1
            && len >= 4
            && self.code[len - 4..] == [0xfe, 0x09, lo, hi]
            && !self.labels.contains(&Some(len as u32))
        {
            self.code.truncate(len - 4);
            self.depth = 0;
            return;
        }
        self.wide(0x0b, 1, 0);
        self.code.extend_from_slice(&[lo, hi]);
    }

    pub fn ldloc(&mut self, n: u16) {
        self.wide(0x0c, 0, 1);
        self.code.extend_from_slice(&n.to_le_bytes());
    }

    pub fn ldloca(&mut self, n: u16) {
        self.wide(0x0d, 0, 1);
        self.code.extend_from_slice(&n.to_le_bytes());
    }

    pub fn stloc(&mut self, n: u16) {
        let [lo, hi] = n.to_le_bytes();
        let len = self.code.len();
        if self.depth == 1
            && len >= 4
            && self.code[len - 4..] == [0xfe, 0x0c, lo, hi]
            && !self.labels.contains(&Some(len as u32))
        {
            self.code.truncate(len - 4);
            self.depth = 0;
            return;
        }
        self.wide(0x0e, 1, 0);
        self.code.extend_from_slice(&[lo, hi]);
    }

    pub fn ldnull(&mut self) {
        self.byte(0x14, 0, 1);
    }

    pub fn ldc_i4(&mut self, v: i32) {
        self.byte(0x20, 0, 1);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    pub fn ldc_i8(&mut self, v: i64) {
        self.byte(0x21, 0, 1);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    pub fn ldc_r4(&mut self, v: f32) {
        self.byte(0x22, 0, 1);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    pub fn ldc_r8(&mut self, v: f64) {
        self.byte(0x23, 0, 1);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    pub fn dup(&mut self) {
        self.byte(0x25, 1, 2);
    }

    pub fn pop(&mut self) {
        self.byte(0x26, 1, 0);
    }

    /// `call` or `callvirt` taking `args` values (with `this`) and
    /// pushing a result when `returns`.
    pub fn call(&mut self, token: Token, virtual_call: bool, args: i32, returns: bool) {
        self.token(
            if virtual_call { 0x6f } else { 0x28 },
            token,
            args,
            i32::from(returns),
        );
    }

    pub fn newobj(&mut self, token: Token, args: i32) {
        self.token(0x73, token, args, 1);
    }

    pub fn ret(&mut self, value: bool) {
        self.byte(0x2a, i32::from(value), 0);
    }

    fn branch(&mut self, op: u8, label: usize, pop: i32) {
        self.byte(op, pop, 0);
        let at = self.code.len();
        self.code.extend_from_slice(&[0; 4]);
        self.fixups.push((at, label, at as u32 + 4));
    }

    pub fn br(&mut self, label: usize) {
        self.branch(0x38, label, 0);
    }

    pub fn brtrue(&mut self, label: usize) {
        self.branch(0x3a, label, 1);
    }

    pub fn brfalse(&mut self, label: usize) {
        self.branch(0x39, label, 1);
    }

    pub fn switch(&mut self, labels: &[usize]) {
        self.byte(0x45, 1, 0);
        self.code
            .extend_from_slice(&(labels.len() as u32).to_le_bytes());
        let from = (self.code.len() + labels.len() * 4) as u32;
        for &label in labels {
            let at = self.code.len();
            self.code.extend_from_slice(&[0; 4]);
            self.fixups.push((at, label, from));
        }
    }

    /// A binary arithmetic or comparison op: `add` 0x58, `sub` 0x59,
    /// `mul` 0x5a, `div` 0x5b, `div.un` 0x5c, `rem` 0x5d, `rem.un` 0x5e,
    /// `and` 0x5f, `or` 0x60, `xor` 0x61, `shl` 0x62, `shr` 0x63,
    /// `shr.un` 0x64.
    pub fn binary(&mut self, op: u8) {
        self.byte(op, 2, 1);
    }

    /// `ceq` 1, `cgt` 2, `cgt.un` 3, `clt` 4, `clt.un` 5 (after 0xfe).
    pub fn compare(&mut self, op: u8) {
        self.wide(op, 2, 1);
    }

    /// `neg` 0x65, `not` 0x66, and the `conv.*` ops.
    pub fn unary(&mut self, op: u8) {
        self.byte(op, 1, 1);
    }

    pub fn ldfld(&mut self, token: Token) {
        self.token(0x7b, token, 1, 1);
    }

    pub fn ldflda(&mut self, token: Token) {
        self.token(0x7c, token, 1, 1);
    }

    pub fn stfld(&mut self, token: Token) {
        self.token(0x7d, token, 2, 0);
    }

    pub fn ldsfld(&mut self, token: Token) {
        self.token(0x7e, token, 0, 1);
    }

    pub fn ldsflda(&mut self, token: Token) {
        self.token(0x7f, token, 0, 1);
    }

    pub fn stsfld(&mut self, token: Token) {
        self.token(0x80, token, 1, 0);
    }

    pub fn ldstr(&mut self, token: Token) {
        self.token(0x72, token, 0, 1);
    }

    pub fn newarr(&mut self, token: Token) {
        self.token(0x8d, token, 1, 1);
    }

    pub fn ldlen(&mut self) {
        self.byte(0x8e, 1, 1);
    }

    pub fn ldelem(&mut self, token: Token) {
        self.token(0xa3, token, 2, 1);
    }

    pub fn ldelema(&mut self, token: Token) {
        self.token(0x8f, token, 2, 1);
    }

    pub fn stelem(&mut self, token: Token) {
        self.token(0xa4, token, 3, 0);
    }

    pub fn box_(&mut self, token: Token) {
        self.token(0x8c, token, 1, 1);
    }

    pub fn unbox_any(&mut self, token: Token) {
        self.token(0xa5, token, 1, 1);
    }

    pub fn isinst(&mut self, token: Token) {
        self.token(0x75, token, 1, 1);
    }

    pub fn castclass(&mut self, token: Token) {
        self.token(0x74, token, 1, 1);
    }

    /// Marks the code from `at` on as a cast check, `ldloc|ldarg x;
    /// castclass K; pop`, which [`Self::finish`] drops when the same cast of
    /// the same variable always follows with nothing observable between.
    pub fn mark_cast_check(&mut self, at: usize) {
        self.cast_checks.push(at as u32);
    }

    pub fn ldobj(&mut self, token: Token) {
        self.token(0x71, token, 1, 1);
    }

    pub fn stobj(&mut self, token: Token) {
        self.token(0x81, token, 2, 0);
    }

    pub fn initobj(&mut self, token: Token) {
        self.wide(0x15, 1, 0);
        self.code.extend_from_slice(&token.0.to_le_bytes());
    }

    pub fn constrained(&mut self, token: Token) {
        self.wide(0x16, 0, 0);
        self.code.extend_from_slice(&token.0.to_le_bytes());
    }

    pub fn ldtoken(&mut self, token: Token) {
        self.token(0xd0, token, 0, 1);
    }

    pub fn throw(&mut self) {
        self.byte(0x7a, 1, 0);
    }

    pub fn rethrow(&mut self) {
        self.wide(0x1a, 0, 0);
        self.depth = 0;
    }

    pub fn leave(&mut self, label: usize) {
        self.branch(0xdd, label, 0);
        self.depth = 0;
    }

    pub fn endfinally(&mut self) {
        self.byte(0xdc, 0, 0);
        self.depth = 0;
    }

    /// Records the exception object that the runtime pushes onto the
    /// evaluation stack on entry to a `catch` handler.
    pub fn enter_catch(&mut self) {
        self.depth = 1;
        self.max_depth = self.max_depth.max(1);
    }

    pub fn add_clause(&mut self, clause: ClauseLabels) {
        self.clauses.push(clause);
    }

    /// Where the next instruction goes.
    pub fn position(&self) -> usize {
        self.code.len()
    }

    /// Puts `stloc n` (or `starg n`) at `at`, which must be between two
    /// instructions: it stores the value the code before it left on the
    /// stack. With `keep`, a `dup` goes first, so the value stays there
    /// too. Labels and branches after it move along.
    pub fn insert_store(&mut self, at: usize, n: u16, arg: bool, keep: bool) {
        let store = [0xfe, if arg { 0x0b } else { 0x0e }, n as u8, (n >> 8) as u8];
        let bytes: Vec<u8> = if keep {
            std::iter::once(0x25).chain(store).collect()
        } else {
            store.to_vec()
        };
        let len = bytes.len();
        self.code.splice(at..at, bytes);
        for label in self.labels.iter_mut().flatten() {
            if *label as usize >= at {
                *label += len as u32;
            }
        }
        for (pos, _, from) in &mut self.fixups {
            if *pos >= at {
                *pos += len;
            }
            if *from as usize > at {
                *from += len as u32;
            }
        }
        if keep {
            // The copy is on the stack for a moment.
            self.max_depth = self.max_depth.max(self.depth + 1);
        } else {
            // The value is no longer on the stack.
            self.depth -= 1;
        }
    }

    /// Resolves branches and exception clauses; fails on a label never placed.
    pub fn finish(mut self) -> Result<(Vec<u8>, u16, Vec<Clause>), String> {
        for &(at, label, from) in &self.fixups {
            let target = self.labels[label].ok_or("a branch to a block never written")?;
            let delta = target as i64 - i64::from(from);
            self.code[at..at + 4].copy_from_slice(&(delta as i32).to_le_bytes());
        }
        let mut clauses = Vec::with_capacity(self.clauses.len());
        let mut regions = Vec::with_capacity(self.clauses.len());
        for c in &self.clauses {
            for (s, e) in [(c.try_start, c.try_end), (c.handler_start, c.handler_end)] {
                if let (Some(s), Some(e)) = (self.labels[s], self.labels[e]) {
                    regions.push((s, e));
                }
            }
        }
        if !self.cast_checks.is_empty() {
            drop_redundant_cast_checks(&mut self.code, &self.cast_checks, &regions);
        }
        for c in &self.clauses {
            let ts = self.labels[c.try_start].ok_or("try start label never placed")?;
            let te = self.labels[c.try_end].ok_or("try end label never placed")?;
            let hs = self.labels[c.handler_start].ok_or("handler start label never placed")?;
            let he = self.labels[c.handler_end].ok_or("handler end label never placed")?;
            if te <= ts || he <= hs {
                return Err("empty exception handling region".into());
            }
            clauses.push(Clause {
                flags: c.flags,
                try_offset: ts,
                try_length: te - ts,
                handler_offset: hs,
                handler_length: he - hs,
                class_or_filter: c.class_or_filter,
            });
        }
        Ok((
            self.code,
            self.max_depth.clamp(1, u16::MAX as i32) as u16 + 1,
            clauses,
        ))
    }
}

/// A local that is read though nothing ever sets it: the machine code
/// filled it in a way the lifter did not see, and the IL would go on with
/// zeros. Copies into locals that are themselves never read do not count.
pub fn unset_local_read(code: &[u8]) -> Option<u16> {
    let (set, read) = locals_used(code);
    read.into_iter().find(|n| !set.contains(n))
}

/// The locals `code` sets, and those it reads for more than a copy into a
/// local that is itself never read.
pub fn locals_used(code: &[u8]) -> (HashSet<u16>, BTreeSet<u16>) {
    use fathom_cil::opcodes::{Operand, decode};
    let insts = decode(code).unwrap_or_default();
    let local = |i: usize| -> Option<(u16, u16)> {
        let inst = insts.get(i)?;
        match (inst.opcode.value, &inst.operand) {
            (op @ (0xfe0c..=0xfe0e), Operand::Var(n)) => Some((op, *n)),
            _ => None,
        }
    };
    let mut set = HashSet::new();
    let mut read = BTreeSet::new();
    // Plain copies: (from, to).
    let mut copies = Vec::new();
    for i in 0..insts.len() {
        match local(i) {
            Some((0xfe0c, n)) => match local(i + 1) {
                Some((0xfe0e, to)) => copies.push((n, to)),
                _ => {
                    read.insert(n);
                }
            },
            Some((0xfe0e, n)) => {
                if i == 0 || !matches!(local(i - 1), Some((0xfe0c, _))) {
                    set.insert(n);
                }
            }
            // `ldobj` and `ldfld` only read through the address; whatever
            // else takes it may write.
            Some((_, n)) => match insts.get(i + 1).map(|next| next.opcode.value) {
                Some(0x71 | 0x7b) => {
                    read.insert(n);
                }
                _ => {
                    set.insert(n);
                }
            },
            None => {}
        }
    }
    loop {
        let before = (set.len(), read.len());
        for &(from, to) in &copies {
            if set.contains(&from) {
                set.insert(to);
            }
            if read.contains(&to) {
                read.insert(from);
            }
        }
        if (set.len(), read.len()) == before {
            break;
        }
    }
    (set, read)
}

/// Overwrites with `nop`s the copies of locals `code` never sets, once
/// [`unset_local_read`] found that all of them go into locals never read. One
/// whose address is taken may be read there: its copies stay.
pub fn drop_unset_copies(code: &mut [u8]) {
    use fathom_cil::opcodes::{Operand, decode};
    let (set, read) = locals_used(code);
    let insts = decode(code).unwrap_or_default();
    let addressed: HashSet<u16> = insts
        .iter()
        .filter_map(|i| match (i.opcode.value, &i.operand) {
            (0xfe0d, Operand::Var(n)) => Some(*n),
            _ => None,
        })
        .collect();
    for pair in insts.windows(2) {
        let (Operand::Var(from), Operand::Var(to)) = (&pair[0].operand, &pair[1].operand) else {
            continue;
        };
        if (pair[0].opcode.value, pair[1].opcode.value) == (0xfe0c, 0xfe0e)
            && !set.contains(from)
            && !read.contains(to)
            && !addressed.contains(to)
        {
            // Two bytes of opcode and two of operand each.
            let at = pair[0].offset as usize;
            code[at..at + 8].fill(0);
        }
    }
}

/// Drops the cast checks at `checks` (each `ldloc|ldarg x; castclass K;
/// pop`, overwritten with `nop`s) after which the code always goes on, in
/// the same exception regions, through loads that neither throw nor change
/// anything and unconditional branches, to `ldloc|ldarg x; castclass K`:
/// the same cast fails at the same point with the same state. A load of
/// `x` without its `castclass` does not count, even where the C# would
/// cast it: the IL is what is lifted, and the C# casts only where the types
/// it gives the variable need it.
fn drop_redundant_cast_checks(code: &mut [u8], checks: &[u32], regions: &[(u32, u32)]) {
    use fathom_cil::opcodes::{Instruction, Operand, decode};
    let Ok(insts) = decode(code) else {
        return;
    };
    let at: std::collections::HashMap<u32, usize> = insts
        .iter()
        .enumerate()
        .map(|(i, inst)| (inst.offset, i))
        .collect();
    let var = |inst: &Instruction| -> Option<(bool, u16)> {
        match (inst.opcode.value, &inst.operand) {
            (0xfe0c, Operand::Var(n)) => Some((false, *n)),
            (0xfe09, Operand::Var(n)) => Some((true, *n)),
            _ => None,
        }
    };
    let inside = |offset: u32| -> Vec<usize> {
        regions
            .iter()
            .enumerate()
            .filter(|(_, (s, e))| *s <= offset && offset < *e)
            .map(|(i, _)| i)
            .collect()
    };
    for &check in checks {
        let Some(&i) = at.get(&check) else { continue };
        let (Some(load), Some(cast), Some(pop)) =
            (insts.get(i), insts.get(i + 1), insts.get(i + 2))
        else {
            continue;
        };
        let (Some(x), 0x74, 0x26) = (var(load), cast.opcode.value, pop.opcode.value) else {
            continue;
        };
        let home = inside(check);
        let mut j = i + 3;
        let mut redundant = false;
        for _ in 0..64 {
            let Some(inst) = insts.get(j) else { break };
            if inside(inst.offset) != home {
                break;
            }
            if var(inst) == Some(x)
                && insts
                    .get(j + 1)
                    .is_some_and(|c| c.opcode.value == 0x74 && c.operand == cast.operand)
            {
                redundant = true;
                break;
            }
            match (inst.opcode.value, &inst.operand) {
                // br, br.s
                (0x38 | 0x2b, Operand::Target(t)) => match at.get(&(*t as u32)) {
                    Some(&k) => j = k,
                    None => break,
                },
                // nop, ldarg*, ldloc*, ldloca, ldarga, ldnull, ldc.*, ldstr, dup
                (0x00 | 0x02..=0x09 | 0x0e | 0x0f | 0x11 | 0x12 | 0x14..=0x23 | 0x25 | 0x72, _)
                | (0xfe09 | 0xfe0a | 0xfe0c | 0xfe0d, _) => j += 1,
                _ => break,
            }
        }
        if redundant {
            let end = pop.offset as usize + 1;
            code[check as usize..end].fill(0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unset_locals() {
        let code = |build: fn(&mut Asm)| {
            let mut asm = Asm::default();
            build(&mut asm);
            asm.code
        };
        // Read, never set.
        let c = code(|a| {
            a.ldloc(1);
            a.pop();
        });
        assert_eq!(unset_local_read(&c), Some(1));
        // Set through its address.
        let c = code(|a| {
            a.ldloca(1);
            a.initobj(Token(0x0200_0001));
            a.ldloc(1);
            a.pop();
        });
        assert_eq!(unset_local_read(&c), None);
        // Copied into a local nothing reads, then into one that is read.
        let c = code(|a| {
            a.ldloc(1);
            a.stloc(2);
        });
        assert_eq!(unset_local_read(&c), None);
        // Such a copy goes; that of a local that is set stays.
        let mut c = code(|a| {
            a.ldloca(3);
            a.initobj(Token(0x0200_0001));
            a.ldloc(3);
            a.stloc(4);
            a.ldloc(1);
            a.stloc(2);
        });
        let before = c.clone();
        drop_unset_copies(&mut c);
        let kept = before.len() - 8;
        assert_eq!(c[..kept], before[..kept]);
        assert_eq!(c[kept..], [0; 8]);
        // One whose address is taken may be read through it.
        let mut c = code(|a| {
            a.ldloc(1);
            a.stloc(2);
            a.ldloca(2);
            a.call(Token(0x0600_0001), false, 1, false);
        });
        let before = c.clone();
        drop_unset_copies(&mut c);
        assert_eq!(c, before);
        let c = code(|a| {
            a.ldloc(1);
            a.stloc(2);
            a.ldloca(2);
            a.ldobj(Token(0x0200_0001));
        });
        assert_eq!(unset_local_read(&c), Some(1));
    }
}
