//! The function as a whole: blocks and their branches, the ops' code, and
//! the conditions and arithmetic in it.

use super::*;

/// Whether `condition` compares a value as wide as a reference, `pointer`
/// bytes, for equality.
fn tests_a_reference(f: &Funcdata, mut condition: VarnodeId, pointer: i32) -> bool {
    while let Some(op) = f.vn(condition).get_def().map(|d| f.op(d)) {
        match op.code() {
            OpCode::Copy | OpCode::BoolNegate => condition = op.get_in(0),
            OpCode::IntEqual | OpCode::IntNotequal => {
                return f.vn(op.get_in(0)).get_size() >= pointer;
            }
            _ => return false,
        }
    }
    false
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn block_index(&self, b: BlockId) -> i32 {
        self.f.block(b).get_index()
    }

    /// Whether `op` inside a candidate dropped init block is merely a
    /// post-call reload (or copy/cast of one) whose value flows only into
    /// `Multiequal`s in `keep` where the fast-path edge `fast_pred -> keep`
    /// already carries the same value or loads from the exact same `Place`.
    fn redundant_init_reload(
        &mut self,
        o: OpId,
        block_ops: &[OpId],
        cond_ops: &HashSet<OpId>,
        keep: i32,
        fast_pred: i32,
        slow_pred: i32,
        by_index: &HashMap<i32, BlockId>,
    ) -> R<bool> {
        let op = self.op(o);
        if !matches!(op.code(), OpCode::Load | OpCode::Copy | OpCode::Cast) {
            return Ok(false);
        }
        let Some(out) = op.get_out() else {
            return Ok(false);
        };
        let keep_block = self.f.block(by_index[&keep]);
        let pred_pos = |pred: i32| -> Option<i32> {
            (0..keep_block.size_in())
                .find(|&i| self.block_index(keep_block.get_in(i)) == pred)
                .map(|i| i as i32)
        };
        let (Some(fast_i), Some(slow_i)) = (pred_pos(fast_pred), pred_pos(slow_pred)) else {
            return Ok(false);
        };
        // Follow single-use Copy/Cast chains inside the dropped block to the
        // varnode(s) consumed by `keep`'s `Multiequal`s.
        let mut leaf = out;
        for _ in 0..4 {
            let users = self.f.vn(leaf).descend();
            if users.len() == 1
                && block_ops.contains(&users[0])
                && matches!(self.op(users[0]).code(), OpCode::Copy | OpCode::Cast)
                && let Some(next) = self.op(users[0]).get_out()
            {
                leaf = next;
            } else {
                break;
            }
        }
        let users = self.f.vn(leaf).descend();
        if users.is_empty() {
            return Ok(false);
        }
        // Check that every non-cond user is a `Multiequal` in `keep`
        // consuming `leaf` on the slow-path edge before querying types/places.
        let mut has_phi_user = false;
        for &u in users {
            if cond_ops.contains(&u) {
                continue;
            }
            let uop = self.op(u);
            if uop.code() != OpCode::Multiequal
                || uop.get_parent().map(|b| self.block_index(b)) != Some(keep)
                || uop.get_in(slow_i) != leaf
            {
                return Ok(false);
            }
            has_phi_user = true;
        }
        if !has_phi_user {
            return Ok(false);
        }
        // Unwrap Copy/Cast back to the defining Load (or root value).
        let mut src_vn = out;
        for _ in 0..4 {
            match self.def(src_vn) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => {
                    src_vn = d.get_in(0);
                }
                _ => break,
            }
        }
        let mut slow_load_place: Option<Option<Place>> = None;
        for &u in users {
            if cond_ops.contains(&u) {
                continue;
            }
            let uop = self.op(u);
            let fast_in = self.root(uop.get_in(fast_i));
            // The very same value: the merge makes one variable of all its
            // inputs, so the variable says nothing.
            let same_val = src_vn == fast_in;
            let same_load = if !same_val {
                let sp = match &slow_load_place {
                    Some(p) => p,
                    None => {
                        let p = match self.def(src_vn) {
                            Some(d) if d.code() == OpCode::Load => self.place_of(d.get_in(1))?,
                            _ => None,
                        };
                        slow_load_place.insert(p)
                    }
                };
                if let Some(sp) = sp
                    && let Some(fd) = self.def(fast_in)
                    && fd.code() == OpCode::Load
                    && let Some(fp) = self.place_of(fd.get_in(1))?
                {
                    self.same_place(&fp, sp)
                } else {
                    false
                }
            } else {
                false
            };
            if !same_val && !same_load {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the edge from `slow` gives a merge in `keep` the address of
    /// something else than the edge from `fast` does (`x ? ref a : ref T.b`,
    /// whose second arm also initializes the class `T`).
    fn brings_another_address(
        &mut self,
        keep: i32,
        fast: i32,
        slow: i32,
        by_index: &HashMap<i32, BlockId>,
        keep_ops: &[OpId],
    ) -> bool {
        let block = self.f.block(by_index[&keep]);
        let from =
            |pred: i32| (0..block.size_in()).find(|&i| self.block_index(block.get_in(i)) == pred);
        let (Some(fast), Some(slow)) = (from(fast), from(slow)) else {
            return false;
        };
        let merges: Vec<(VarnodeId, VarnodeId)> = keep_ops
            .iter()
            .map(|&o| self.op(o))
            .filter(|op| {
                op.code() == OpCode::Multiequal
                    && op.get_out().is_some_and(|out| {
                        self.space(out) != "ram" && !self.f.vn(out).descend().is_empty()
                    })
            })
            .map(|op| (op.get_in(fast), op.get_in(slow)))
            .collect();
        merges
            .into_iter()
            .any(|(fast, slow)| match (self.sem(slow), self.sem(fast)) {
                (Ok(slow @ (Sem::Statics(_) | Sem::Addr(_))), Ok(fast)) => slow != fast,
                _ => false,
            })
    }

    /// Whether a block does nothing C# shows: metadata initialisation,
    /// class initialisation, flag updates (including a block whose trailing
    /// branch was already forced to skip an inner skippable init block).
    pub(super) fn skippable(&mut self, ops: &[OpId], forced_next: Option<i32>) -> R<bool> {
        Ok(self.skippable_state(ops, forced_next, None)? == Some(true))
    }

    /// The arm to keep of a lazy init test when the compiler copied the
    /// code after the init into both arms (Apple clang's tail duplication):
    /// `if (!ready) { init(); X } else { X }`. C# has neither the test nor
    /// the init, so both arms are the same source code, and the arm that
    /// finds everything ready is it.
    ///
    /// The other arm has to prove what the test is about: it either
    /// initializes metadata and sets the very flag tested, or initializes
    /// the very class whose field is tested.
    fn duplicated_init_keep(
        &mut self,
        b: BlockId,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<Option<i32>> {
        let fb = self.f.block(b);
        if fb.size_out() != 2 {
            return Ok(None);
        }
        let Some(&last) = by_block
            .get(&self.block_index(b))
            .and_then(|ops| ops.last())
        else {
            return Ok(None);
        };
        if self.op(last).code() != OpCode::Cbranch {
            return Ok(None);
        }
        let Some((tested, when_zero)) = self.zero_tested(self.op(last).get_in(1)) else {
            return Ok(None);
        };
        let flag = self.flag_place(tested)?;
        let class = self.class_field_of(tested)?;
        if flag.is_none() && class.is_none() {
            return Ok(None);
        }
        // Where a value of zero (not ready) goes.
        let taken = when_zero ^ self.op(last).is_boolean_flip();
        let init = self.block_index(fb.get_out(i32::from(taken)));
        let keep = self.block_index(fb.get_out(i32::from(!taken)));
        let (mut metadata, mut set, mut calls) = (false, false, 0);
        for &o in by_block.get(&init).map(Vec::as_slice).unwrap_or(&[]) {
            let op = self.op(o);
            match op.code() {
                OpCode::Call => {
                    metadata |= self.is_metadata_init(op)?;
                    calls += 1;
                    if calls > 1
                        || class.is_none()
                        || !matches!(
                            self.rt.helper(self.target(op)),
                            Some(Helper::ClassInit | Helper::ClassInitReturn)
                        )
                    {
                        continue;
                    }
                    // The class may still be in its register from the
                    // test, and then the call shows no argument.
                    let of = if op.num_input() < 2 {
                        class
                    } else {
                        match self.sem(op.get_in(1))? {
                            Sem::Usage(Usage::Class(t)) => Some(ClassOf::Type(t)),
                            Sem::Klass(object) => Some(ClassOf::Object(object)),
                            _ => None,
                        }
                    };
                    if of == class {
                        return Ok(Some(keep));
                    }
                }
                OpCode::Copy
                    if self.constant(op.get_in(0)) == Some(1)
                        && let Some(out) = op.get_out()
                        && self.space(out) == "ram" =>
                {
                    set |= flag == Some((false, self.f.vn(out).get_offset()));
                }
                OpCode::Store
                    if op.num_input() >= 3
                        && self.f.vn(op.get_in(2)).get_size() == 1
                        && self.constant(op.get_in(2)) == Some(1) =>
                {
                    let place = self.pointed_flag(op.get_in(1))?;
                    set |= place.is_some() && place == flag;
                }
                _ => {}
            }
        }
        Ok((metadata && set).then_some(keep))
    }

    /// Drops what only the tests of the forced init branches compute. The
    /// test can be worked out in an earlier block than its branch, where it
    /// would otherwise be kept as a value for later.
    fn drop_init_conditions(
        &mut self,
        init_forced: &HashSet<i32>,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        let mut unused: HashSet<OpId> = HashSet::default();
        let mut work: Vec<VarnodeId> = Vec::new();
        for index in init_forced {
            if let Some(&last) = by_block.get(index).and_then(|ops| ops.last())
                && self.op(last).code() == OpCode::Cbranch
            {
                unused.insert(last);
                work.push(self.op(last).get_in(1));
            }
        }
        while let Some(v) = work.pop() {
            let Some(d) = self.f.vn(v).get_def() else {
                continue;
            };
            let op = self.op(d);
            let runtime_only = match op.code() {
                OpCode::Copy
                | OpCode::Cast
                | OpCode::IntZext
                | OpCode::IntAnd
                | OpCode::IntEqual
                | OpCode::IntNotequal
                | OpCode::BoolNegate
                | OpCode::Subpiece => self.space(v) != "ram",
                OpCode::Load => matches!(
                    self.sem(v)?,
                    Sem::Global(_) | Sem::ClassField { .. } | Sem::Ignore
                ),
                OpCode::Multiequal => self.sem(v)? == Sem::Ignore,
                _ => false,
            };
            if runtime_only
                && self.f.vn(v).descend().iter().all(|u| unused.contains(u))
                && unused.insert(d)
            {
                self.dropped.insert(d);
                work.extend((0..op.num_input()).map(|i| op.get_in(i)));
            }
        }
        Ok(())
    }

    /// The class whose runtime field `v` holds, also where the read was
    /// copied into the arms before a merge.
    fn class_field_of(&mut self, v: VarnodeId) -> R<Option<ClassOf>> {
        let reads = match self.def(v) {
            Some(op) if op.code() == OpCode::Multiequal => {
                (0..op.num_input()).map(|i| op.get_in(i)).collect()
            }
            _ => vec![v],
        };
        let mut found = None;
        for read in reads {
            let Sem::ClassField { of, offset } = self.sem(read)? else {
                return Ok(None);
            };
            if found.is_some_and(|f| f != (of, offset)) {
                return Ok(None);
            }
            found = Some((of, offset));
        }
        Ok(found.map(|(of, _)| of))
    }

    /// The value a branch condition compares, whole or its low bit, with
    /// zero or one, and what the condition is when that value is zero.
    fn zero_tested(&self, cond: VarnodeId) -> Option<(VarnodeId, bool)> {
        let mut v = cond;
        let mut steps: Vec<(OpCode, u64)> = Vec::new();
        for _ in 0..12 {
            let op = self.def(v).filter(|_| self.space(v) != "ram");
            let step = match op.map(|op| (op, op.code())) {
                Some((op, code @ (OpCode::Copy | OpCode::Cast | OpCode::IntZext))) => {
                    (op.get_in(0), code, 0)
                }
                Some((op, code @ OpCode::BoolNegate)) => (op.get_in(0), code, 0),
                Some((
                    op,
                    code @ (OpCode::IntEqual
                    | OpCode::IntNotequal
                    | OpCode::IntAnd
                    | OpCode::Subpiece),
                )) => (
                    op.get_in(0),
                    code,
                    self.constant(op.get_in(1)).filter(|&c| c <= 1)?,
                ),
                Some((_, OpCode::Load | OpCode::Multiequal)) | None => {
                    let zero = steps.iter().rev().fold(0, |x, &(code, c)| match code {
                        OpCode::BoolNegate => u64::from(x == 0),
                        OpCode::IntEqual => u64::from(x == c),
                        OpCode::IntNotequal => u64::from(x != c),
                        OpCode::IntAnd => x & c,
                        OpCode::Subpiece => x >> (8 * c),
                        _ => x,
                    });
                    return Some((v, zero != 0));
                }
                Some(_) => return None,
            };
            v = step.0;
            steps.push((step.1, step.2));
        }
        None
    }

    /// Where a one-byte global is kept: its address, or, when the first
    /// part is true, the address of the pointer to it.
    fn flag_place(&mut self, v: VarnodeId) -> R<Option<(bool, u64)>> {
        if self.f.vn(v).get_size() != 1 {
            return Ok(None);
        }
        if self.space(v) == "ram" {
            return Ok(Some((false, self.f.vn(v).get_offset())));
        }
        match self.def(v) {
            Some(op) if op.code() == OpCode::Load => self.pointed_flag(op.get_in(1)),
            Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => {
                self.flag_place(op.get_in(0))
            }
            // The read was copied into the arms before a merge.
            Some(op) if op.code() == OpCode::Multiequal => {
                let mut place = None;
                for i in 0..op.num_input() {
                    let read = self.root(op.get_in(i));
                    let is_read = self.space(read) == "ram"
                        || self.def(read).is_some_and(|d| d.code() == OpCode::Load);
                    let at = if is_read {
                        self.flag_place(read)?
                    } else {
                        None
                    };
                    if at.is_none() || i > 0 && at != place {
                        return Ok(None);
                    }
                    place = at;
                }
                Ok(place)
            }
            _ => Ok(None),
        }
    }

    fn pointed_flag(&mut self, pointer: VarnodeId) -> R<Option<(bool, u64)>> {
        if let Some(address) = self.constant(pointer) {
            return Ok(Some((false, address)));
        }
        Ok(match self.sem(pointer)? {
            Sem::Global(slot) => Some((true, slot)),
            _ => None,
        })
    }

    /// Classifies a block for init-guard collapsing:
    /// - `None`: has observable C# effects (cannot be skipped).
    /// - `Some(true)`: skippable and performs at least one runtime init op.
    /// - `Some(false)`: skippable pure metadata/reload step with no init op
    ///   of its own (valid inside a multi-block init chain that has one).
    fn skippable_state(
        &mut self,
        ops: &[OpId],
        forced_next: Option<i32>,
        reload_ctx: Option<(i32, i32, i32, &HashMap<i32, BlockId>)>,
    ) -> R<Option<bool>> {
        // When the block's trailing Cbranch is already forced, comparisons
        // feeding only that Cbranch are part of the dropped init check.
        let mut cond_ops: HashSet<OpId> = HashSet::default();
        if forced_next.is_some()
            && let Some(&last) = ops.last()
            && self.op(last).code() == OpCode::Cbranch
        {
            cond_ops.insert(last);
            let mut work = vec![self.op(last).get_in(1)];
            while let Some(v) = work.pop() {
                if let Some(d) = self.f.vn(v).get_def()
                    && ops.contains(&d)
                    && self.f.vn(v).descend().iter().all(|u| cond_ops.contains(u))
                    && matches!(
                        self.op(d).code(),
                        OpCode::IntEqual
                            | OpCode::IntNotequal
                            | OpCode::IntAnd
                            | OpCode::IntOr
                            | OpCode::IntRight
                            | OpCode::IntSright
                            | OpCode::Subpiece
                            | OpCode::BoolNegate
                            | OpCode::Copy
                            | OpCode::Cast
                            | OpCode::IntZext
                    )
                    && cond_ops.insert(d)
                {
                    let dop = self.op(d);
                    for i in 0..dop.num_input() {
                        work.push(dop.get_in(i));
                    }
                }
            }
        }
        // Ops inside `ops` whose output feeds only a `MetadataInit` call's
        // arguments (e.g. pre-v27 `ldr w0, [xGOT]` loading the `uint32_t`
        // metadata usage list index for `il2cpp_codegen_initialize_method`).
        let mut meta_arg_ops: HashSet<OpId> = HashSet::default();
        let mut meta_work: Vec<VarnodeId> = Vec::new();
        for &o in ops {
            let op = self.op(o);
            if op.code() == OpCode::Call && self.is_metadata_init(op)? {
                meta_arg_ops.insert(o);
                for i in 1..op.num_input() {
                    meta_work.push(op.get_in(i));
                }
            }
        }
        while let Some(v) = meta_work.pop() {
            if let Some(d) = self.f.vn(v).get_def()
                && ops.contains(&d)
                && self
                    .f
                    .vn(v)
                    .descend()
                    .iter()
                    .all(|u| meta_arg_ops.contains(u))
            {
                let dop = self.op(d);
                let ok = match dop.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::IntZext => true,
                    OpCode::Load => {
                        let ptr = dop.get_in(1);
                        self.constant(ptr).is_some()
                            || matches!(self.sem(ptr)?, Sem::Global(_) | Sem::UsageAddr(_))
                    }
                    _ => false,
                };
                if ok && meta_arg_ops.insert(d) {
                    for i in 0..dop.num_input() {
                        meta_work.push(dop.get_in(i));
                    }
                }
            }
        }
        let mut init = false;
        for &o in ops {
            if cond_ops.contains(&o) {
                continue;
            }
            let op = self.op(o);
            if op.code() != OpCode::Call && meta_arg_ops.contains(&o) {
                continue;
            }
            match op.code() {
                OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                OpCode::Copy if op.get_out().is_some_and(|out| self.space(out) == "ram") => {
                    init = true;
                }
                OpCode::Store
                    if op.num_input() >= 3
                        && self.f.vn(op.get_in(2)).get_size() == 1
                        && self.constant(op.get_in(2)) == Some(1)
                        && (self.constant(op.get_in(1)).is_some()
                            || matches!(self.sem(op.get_in(1))?, Sem::Global(_))) =>
                {
                    init = true;
                }
                OpCode::Call => {
                    let target = self.target(op);
                    let helper = self.rt.helper(target);
                    let metadata_value = helper == Some(Helper::MetadataInitInline)
                        && op.get_out().is_some_and(|o| {
                            !self.f.vn(o).descend().is_empty()
                                && !self.only_method_info(o)
                                && (matches!(
                                    self.sem(o),
                                    Ok(Sem::Usage(Usage::String(_) | Usage::Field(..)))
                                ) || (op.num_input() >= 2
                                    && matches!(self.sem(op.get_in(1)), Ok(Sem::StringAddr))))
                        });
                    if (!metadata_value && self.is_metadata_init(op)?)
                        || self.upkeep(op)?.is_some()
                        || matches!(
                            helper,
                            Some(
                                Helper::ClassInit
                                    | Helper::MethodRgctxInit
                                    | Helper::ClassInitReturn
                                    | Helper::NullCheck
                                    | Helper::MemoryBarrier,
                            )
                        )
                    {
                        init = true;
                    } else {
                        return Ok(None);
                    }
                }
                _ => {
                    if let Some(out) = op.get_out()
                        && !matches!(
                            self.sem(out)?,
                            Sem::Value
                                | Sem::Usage(Usage::String(_) | Usage::Field(..))
                                | Sem::StringAddr
                                | Sem::Mixed(_)
                                | Sem::Packed
                                | Sem::Wide(_)
                        )
                    {
                        continue;
                    }
                    // A pure Copy/Cast that feeds only `Multiequal`s in the
                    // already-dropped target of a forced branch (e.g. Ghidra's
                    // edge copies into a synthetic EH landing pad) is dead.
                    if let Some(next_blk) = forced_next
                        && matches!(op.code(), OpCode::Copy | OpCode::Cast)
                        && let Some(out) = op.get_out()
                        && !self.f.vn(out).descend().is_empty()
                        && self.f.vn(out).descend().iter().all(|&u| {
                            let uop = self.op(u);
                            uop.code() == OpCode::Multiequal
                                && uop
                                    .get_parent()
                                    .is_some_and(|b| self.block_index(b) != next_blk)
                        })
                    {
                        continue;
                    }
                    if let Some((keep, fast_pred, slow_pred, by_index)) = reload_ctx
                        && self.redundant_init_reload(
                            o, ops, &cond_ops, keep, fast_pred, slow_pred, by_index,
                        )?
                    {
                        continue;
                    }
                    return Ok(None);
                }
            }
        }
        Ok(Some(init))
    }

    /// Whether a block only raises one of the runtime's exceptions.
    pub(super) fn raises(&mut self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(self.rt.helper(self.target(op)), Some(Helper::RaiseNamed(_)))
        })
    }

    /// The calls of `ops` that are of methods, not of the runtime.
    fn method_calls<'o>(
        &self,
        ops: &'o [OpId],
    ) -> impl Iterator<Item = &'x PcodeOp> + use<'_, 'o, 'x, 'e, 'a, 'r> {
        ops.iter()
            .map(|&o| self.op(o))
            .filter(|op| match op.code() {
                OpCode::Call => self.rt.helper(self.target(op)).is_none(),
                OpCode::Callind => true,
                _ => false,
            })
    }

    /// Whether `ops` call a method, not only the runtime.
    fn calls_a_method(&self, ops: &[OpId]) -> bool {
        self.method_calls(ops).next().is_some()
    }

    /// Whether `kept` makes the calls of the null raise `raise`, then one on
    /// the null value: `x.M(y.P)` reads `y.P` before it throws for `x`, as
    /// the C# does.
    fn raises_after_the_arguments(&self, x: VarnodeId, raise: &[OpId], kept: &[OpId]) -> bool {
        let mut kept = self.method_calls(kept);
        let same = self.method_calls(raise).all(|r| {
            kept.next().is_some_and(|k| {
                r.code() == OpCode::Call
                    && k.code() == OpCode::Call
                    && self.target(r) == self.target(k)
            })
        });
        same && kept
            .next()
            .is_some_and(|k| k.num_input() > 1 && self.root(k.get_in(1)) == self.root(x))
    }

    /// Whether the C# throws what block `raise` does without being told,
    /// when the branch that ends `from` goes there: a null check compares
    /// a reference (see `checks.rs`), an array store or a cast makes its
    /// own test. Not an overflow, and not a null reference by some other
    /// condition: the compiler knew the value to be null on that path, and
    /// left nothing of the dereference but the exception.
    fn raise_implied(&mut self, from: &[OpId], raise: &[OpId], kept: &[OpId]) -> bool {
        if self.raises_named(raise, "OverflowException") {
            return false;
        }
        if !self.raises_named(raise, "NullReferenceException") {
            return true;
        }
        let Some(&last) = from.last() else {
            return true;
        };
        let pointer = self.rt.arch.pointer_size() as i32;
        let condition = self.f.op(last).get_in(1);
        tests_a_reference(self.f, condition, pointer)
            && (!self.calls_a_method(raise)
                || self
                    .null_tested(condition)
                    .is_none_or(|x| self.raises_after_the_arguments(x, raise, kept)))
    }

    /// The value `condition` compares with null.
    pub(super) fn null_tested(&self, condition: VarnodeId) -> Option<VarnodeId> {
        let op = self.def(condition)?;
        let (a, b) = (op.get_in(0), (op.num_input() > 1).then(|| op.get_in(1))?);
        match (self.constant(a), self.constant(b)) {
            (None, Some(0)) => Some(a),
            (Some(0), None) => Some(b),
            _ => None,
        }
    }

    pub(super) fn raises_named(&mut self, ops: &[OpId], name: &str) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(self.rt.helper(self.target(op)), Some(Helper::RaiseNamed(n)) if n == name)
        })
    }

    /// The `IsInst` call whose result `v` is, through copies and casts.
    pub(super) fn isinst_call(&self, mut v: VarnodeId) -> Option<OpId> {
        for _ in 0..8 {
            let d = self.f.vn(v).get_def()?;
            let op = self.f.op(d);
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::Call if self.rt.helper(self.target(op)) == Some(Helper::IsInst) => {
                    return Some(d);
                }
                _ => return None,
            }
        }
        None
    }

    /// Whether an indirect effect on a stack slot carries a value stored
    /// into the slot (not the slot's own earlier value).
    pub(super) fn folded_stack_store(&self, op: &PcodeOp) -> bool {
        let (Some(out), value) = (op.get_out(), op.get_in(0)) else {
            return false;
        };
        let out_off = self.f.vn(out).get_offset();
        self.space(out) == "stack"
            && !self.f.vn(value).is_constant()
            && (self.space(value) != "stack" || self.f.vn(value).get_offset() != out_off)
            && !(self.f.vn(value).get_size() == self.f.vn(out).get_size()
                && self.same_stack_origin(value) == Some(out_off))
    }

    /// Whether the call an `Indirect` stands for is of a method, not of the
    /// runtime.
    pub(super) fn passed_managed(&self, op: &PcodeOp) -> bool {
        if self.space(op.get_in(1)) != "iop" {
            return true;
        }
        let call = self.op(PcodeOp::get_op_from_const(
            self.f.vn(op.get_in(1)).get_addr(),
        ));
        match call.code() {
            OpCode::Call => self.rt.helper(self.target(call)).is_none(),
            _ => true,
        }
    }

    /// Whether `v` is this method's `this`, through copies and casts.
    pub(super) fn is_this(&mut self, mut v: VarnodeId) -> R<bool> {
        if self.sig.is_static {
            return Ok(false);
        }
        for _ in 0..8 {
            if self.is_reg_input(v) {
                return Ok(self.input_arg(v)? == Some(0));
            }
            match self.def(v) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => v = op.get_in(0),
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    /// Whether nothing reads `v` but calls, as their hidden MethodInfo
    /// argument: a register a call left and the next call passes on in
    /// the MethodInfo's place without reading it.
    pub(super) fn only_method_info(&self, v: VarnodeId) -> bool {
        let mut work = vec![v];
        let mut seen = HashSet::default();
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            for &o in self.f.vn(x).descend() {
                let op = self.f.op(o);
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal | OpCode::Indirect => {
                        if let Some(out) = op.get_out() {
                            work.push(out);
                        }
                    }
                    OpCode::Call | OpCode::Callind if self.only_past_arguments(op, x) => {}
                    _ => return false,
                }
            }
        }
        true
    }

    /// Whether the call `op` gets `x` only past the arguments it reads: as
    /// its hidden MethodInfo argument, or as one a runtime function does not
    /// have.
    pub(super) fn only_past_arguments(&self, op: &PcodeOp, x: VarnodeId) -> bool {
        let last = op.num_input() - 1;
        // The runtime's own functions take no MethodInfo: what Ghidra passes
        // them past their arguments they never read.
        if op.code() == OpCode::Call
            && let Some(helper) = self.rt.helper(self.target(op))
        {
            return !(1..=helper.arguments().min(last)).any(|i| op.get_in(i) == x);
        }
        if last < 1 || (0..last).any(|i| op.get_in(i) == x) {
            return false;
        }
        // A method's declared arguments come before it.
        let declared = (op.code() == OpCode::Call)
            .then(|| self.rt.methods.get(&self.target(op)))
            .flatten()
            .and_then(|ms| {
                ms.iter()
                    .filter_map(|&m| self.rt.metadata.method(m))
                    .map(|m| usize::from(m.parameter_count) + usize::from(m.flags & 0x10 == 0))
                    .min()
            });
        declared.is_none_or(|n| last > n as i32)
    }

    /// A call that initialises metadata usage variables.
    pub(super) fn is_metadata_init(&mut self, op: &PcodeOp) -> R<bool> {
        if matches!(
            self.rt.helper(self.target(op)),
            Some(Helper::MetadataInit | Helper::MetadataInitInline)
        ) {
            return Ok(true);
        }
        if op.num_input() != 2 || op.get_out().is_some_and(|o| !self.only_method_info(o)) {
            return Ok(false);
        }
        let arg = op.get_in(1);
        if let Sem::UsageAddr(_) = self.sem(arg)? {
            return Ok(true);
        }
        if !self.f.vn(arg).is_constant() {
            return Ok(false);
        }
        Ok(self.rt.usage(self.f.vn(arg).get_offset()).is_some())
    }

    pub fn run(mut self) -> R<Body> {
        // Some queries take a failed one for "not known": the budget is
        // checked again at the end.
        let body = self
            .translate()
            .and_then(|body| self.within_budget().map(|()| body));
        if std::env::var_os("FATHOM_LIFT_TIMES").is_some() {
            eprintln!("steps {}", self.steps.get());
        }
        if let Err(reason) = &body
            && (reason.starts_with("NEEDCALLPROTO:") || reason.starts_with("NEEDCALLSPEC:"))
        {
            self.ask_for_other_call_protos();
        }
        body
    }

    /// Fails with the stack values `code` reads too late, if any.
    fn ask_to_keep_slots(&self, code: &[u8]) -> R<()> {
        if self.late_slot_locals.is_empty() {
            return Ok(());
        }
        let (_, read) = crate::lift::il::locals_used(code);
        let mut late: Vec<VarnodeId> = self
            .late_slot_locals
            .iter()
            .filter(|(_, l)| read.contains(l))
            .map(|(&v, _)| v)
            .collect();
        if late.is_empty() {
            return Ok(());
        }
        late.sort_unstable_by_key(|v| v.0);
        let by_block = crate::lift::dump::ops_by_block(self.f);
        let made_at = |v: &VarnodeId| {
            let made = self.f.vn(*v).get_def()?;
            by_block.iter().find_map(|(b, ops)| {
                let at = ops.iter().position(|&o| o == made)?;
                Some(format!("{b}/{at}"))
            })
        };
        let places: Option<Vec<String>> = late.iter().map(made_at).collect();
        let Some(late) = places.filter(|_| late.iter().all(|v| !self.kept_slots.contains(v)))
        else {
            fail!("a stack value read after its slot is written again");
        };
        fail!("NEEDSLOT:{}", late.join(","));
    }

    /// Fails with the classes a pass wanted the templates of, if any.
    fn ask_for_templates(&mut self, need: &str) -> R<()> {
        let mut wanted = std::mem::take(&mut self.wanted_templates);
        if wanted.is_empty() {
            return Ok(());
        }
        wanted.sort_unstable();
        wanted.dedup();
        let wanted: Vec<String> = wanted.iter().map(u32::to_string).collect();
        fail!("{need}:{}", wanted.join(","));
    }

    fn translate(&mut self) -> R<Body> {
        let f = self.f;
        let mut by_block = crate::lift::dump::ops_by_block(f);
        self.build_classes();
        if !self.eh_sites.is_empty() {
            let landing: HashSet<i32> = by_block
                .iter()
                .filter(|(_, ops)| {
                    ops.iter().any(|&o| {
                        self.op(o).code() == OpCode::Call
                            && self.rt.helper(self.target(self.op(o)))
                                == Some(Helper::CxaBeginCatch)
                    })
                })
                .map(|(&b, _)| b)
                .collect();
            for ops in by_block.values_mut() {
                self.copy_before_throwing(ops, &landing);
            }
        }
        // Written varnodes per high variable, for merged types.
        for ops in by_block.values() {
            for &o in ops {
                if let Some(out) = f.op(o).get_out()
                    && let Some(h) = self.key(out)
                {
                    self.members.entry(h).or_default().push(out);
                }
            }
        }
        let merges: Vec<OpId> = by_block
            .values()
            .flatten()
            .copied()
            .filter(|&o| {
                f.op(o).code() == OpCode::Multiequal
                    && f.op(o).get_out().is_some_and(|v| self.space(v) != "ram")
            })
            .collect();
        // Parameters reassigned in the body keep their argument.
        let mut inputs = Vec::new();
        let mut id = f.begin_op_alive();
        while let Some(o) = id {
            let op = f.op(o);
            for i in 0..op.num_input() {
                let v = op.get_in(i);
                if self.is_reg_input(v)
                    || matches!(self.stack_param_of(v), Ok(Some(StackParam::Whole(_))))
                {
                    inputs.push(v);
                }
            }
            id = f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
        }
        let mut init_from_arg: Vec<(u16, VarnodeId)> = Vec::new();
        for v in inputs {
            if let Some(Some(a)) = self.input_arg(v).ok()
                && let Some(h) = self.key(v)
            {
                // C# cannot assign `this` of a class: if `this` shares its high
                // variable with a value written in the body (e.g. `this as T`
                // setting the register to null), copy `this` into a local at
                // entry instead of writing `starg 0`.
                let param = &self.sig.params[usize::from(a)].ty;
                let mut needs_widened_local = false;
                if a == 0 && !self.sig.is_static {
                    let members = self.members.get(&h).cloned().unwrap_or_default();
                    let written = members.iter().any(|&m| {
                        self.def(m).is_some_and(|d| {
                            !matches!(d.code(), OpCode::Multiequal | OpCode::Indirect)
                        })
                    });
                    if written {
                        if param.by_ref {
                            fail!("a merge of this with another value");
                        }
                        needs_widened_local = true;
                    }
                }
                // If a non-`this` reference parameter shares its high variable
                // with a value of a type not assignable to the parameter (e.g.
                // merged with a base class or sibling class), keep the high
                // variable in a widened local initialised from the argument at
                // method entry instead of overwriting the argument directly.
                if !needs_widened_local
                    && (a != 0 || self.sig.is_static)
                    && !param.by_ref
                    && is_ref(&param.ty)
                {
                    let p_ty = param.ty.clone();
                    let p_size = self.size_of(&p_ty);
                    for &m in self.members.get(&h).cloned().unwrap_or_default().iter() {
                        if let Some(mt) = self.ty(m)?
                            && ((is_ref(&mt) && !self.assignable_ref(&mt, &p_ty))
                                || self
                                    .single_ref_field(&mt, p_size)
                                    .is_some_and(|f| self.assignable_ref(&p_ty, &f)))
                        {
                            needs_widened_local = true;
                            break;
                        }
                    }
                }
                // If a `bool` parameter shares its high variable with a non-0/1
                // constant or a non-bool integer/enum value, keep the high
                // variable in a widened local initialised from the argument at
                // method entry instead of overwriting the `bool` parameter.
                if !needs_widened_local
                    && (a != 0 || self.sig.is_static)
                    && !param.by_ref
                    && param.ty == Ty::Primitive(kind::BOOLEAN)
                    && self
                        .widened_bool_high_ty(h, self.f.vn(v).get_size())?
                        .is_some()
                {
                    needs_widened_local = true;
                }
                if needs_widened_local {
                    if !init_from_arg
                        .iter()
                        .any(|(_, prev)| self.key(*prev) == Some(h))
                    {
                        init_from_arg.push((a, v));
                    }
                } else {
                    self.arg_of_high.insert(h, a);
                }
            }
        }
        self.find_inductions(&merges, true)?;
        self.find_int_inductions(&merges, &by_block);
        let graph = f.block(f.get_basic_blocks());
        let blocks: Vec<BlockId> = (0..graph.get_size()).map(|i| graph.get_block(i)).collect();
        let by_index: HashMap<i32, BlockId> =
            blocks.iter().map(|&b| (self.block_index(b), b)).collect();
        let all_blocks: Vec<i32> = blocks.iter().map(|&b| self.block_index(b)).collect();
        // Record unique-predecessor Cbranch guards for `.rodata` switch tables.
        let mut pred_counts: HashMap<BlockId, usize> = HashMap::default();
        for &b in &blocks {
            let fb = f.block(b);
            for i in 0..fb.size_out() {
                *pred_counts.entry(fb.get_out(i)).or_default() += 1;
            }
        }
        for &b in &blocks {
            let fb = f.block(b);
            let idx = self.block_index(b);
            let last_cbranch = by_block
                .get(&idx)
                .and_then(|ops| ops.last().copied())
                .filter(|&o| f.op(o).code() == OpCode::Cbranch);
            if fb.size_out() == 2
                && let Some(cb) = last_cbranch
            {
                let (false_b, true_b) = (fb.get_out(0), fb.get_out(1));
                if pred_counts.get(&false_b) == Some(&1) {
                    self.block_guard.insert(false_b, (b, Some((cb, false))));
                }
                if pred_counts.get(&true_b) == Some(&1) {
                    self.block_guard.insert(true_b, (b, Some((cb, true))));
                }
            } else if fb.size_out() == 1 {
                let next_b = fb.get_out(0);
                if pred_counts.get(&next_b) == Some(&1) {
                    self.block_guard.insert(next_b, (b, None));
                }
            }
        }
        // Successors after dropping implied checks.
        let mut successors: HashMap<i32, Vec<i32>> = HashMap::default();
        let eh_detected = if !self.eh_sites.is_empty() {
            Some(self.detect_eh_edges(&blocks, &by_block, &by_index)?)
        } else {
            None
        };
        self.find_stack_types(&all_blocks, &by_block, None)?;
        let mut forced: HashMap<i32, i32> = self.find_dispatches(&blocks, &by_block)?;
        if let Some((ref eh_edges, _, _, _)) = eh_detected {
            for (&b, &normal) in eh_edges {
                forced.insert(b, normal);
            }
        }
        // An interface call on what another returns walks that object's
        // class: the walk is understood once the other call is found.
        // Stack struct slots (such as an enumerator's Current) and
        // interface dispatches also feed each other.
        for _ in 0..4 {
            let known = (
                self.dropped.len(),
                self.inductions.len(),
                self.sem_overrides.len(),
                self.struct_slots.len(),
                self.stack_types.len(),
            );
            self.sem_memo.clear();
            self.ty_memo.clear();
            self.find_inductions(&merges, true)?;
            self.find_stack_types(&all_blocks, &by_block, None)?;
            forced.extend(self.find_dispatches(&blocks, &by_block)?);
            if (
                self.dropped.len(),
                self.inductions.len(),
                self.sem_overrides.len(),
                self.struct_slots.len(),
                self.stack_types.len(),
            ) == known
            {
                break;
            }
        }
        self.sem_memo.clear();
        self.ty_memo.clear();
        self.find_inductions(&merges, false)?;
        let mut transferred_eh_seeds: HashMap<i32, i32> = HashMap::default();
        let mut init_forced: HashSet<i32> = HashSet::default();
        for &b in &blocks {
            let index = self.block_index(b);
            let fb = f.block(b);
            let outs: Vec<i32> = (0..fb.size_out())
                .map(|i| self.block_index(fb.get_out(i)))
                .collect();
            // The depth guard of a type test goes on to the test, which
            // fails where the guard would have.
            if outs.len() == 2
                && !forced.contains_key(&index)
                && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                && f.op(last).code() == OpCode::Cbranch
                && let Some((object, class)) = self.depth_check(f.op(last).get_in(1))?
            {
                let empty_ops = Vec::new();
                let pure_fail = |ops: &[OpId]| -> bool {
                    ops.iter().all(|&o| {
                        let op = f.op(o);
                        matches!(
                            op.code(),
                            OpCode::Copy | OpCode::Cast | OpCode::Branch | OpCode::Indirect
                        )
                    })
                };
                let unwrap_phi = |t: &Self, mut v: VarnodeId| -> VarnodeId {
                    for _ in 0..8 {
                        match t.def(v) {
                            Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => {
                                v = op.get_in(0);
                            }
                            _ => break,
                        }
                    }
                    v
                };
                let same_phi_val = |t: &Self, v1: VarnodeId, v2: VarnodeId| -> bool {
                    let a = unwrap_phi(t, v1);
                    let b = unwrap_phi(t, v2);
                    match (t.constant(a), t.constant(b)) {
                        (Some(c1), Some(c2)) => c1 == c2,
                        (None, None) => {
                            t.root(a) == t.root(b) || (t.key(a).is_some() && t.key(a) == t.key(b))
                        }
                        _ => false,
                    }
                };
                let pure_return = |ops: &[OpId]| -> Option<VarnodeId> {
                    let &last = ops.last()?;
                    let ret = f.op(last);
                    if ret.code() != OpCode::Return || ret.num_input() < 2 {
                        return None;
                    }
                    let ok = ops[..ops.len() - 1].iter().all(|&o| {
                        matches!(
                            f.op(o).code(),
                            OpCode::Copy | OpCode::Cast | OpCode::Indirect | OpCode::Multiequal
                        )
                    });
                    ok.then(|| ret.get_in(1))
                };
                let unwrap_bool = |t: &Self, mut v: VarnodeId| -> VarnodeId {
                    for _ in 0..8 {
                        match t.def(v) {
                            Some(op)
                                if matches!(
                                    op.code(),
                                    OpCode::Copy | OpCode::Cast | OpCode::IntZext
                                ) =>
                            {
                                v = op.get_in(0);
                            }
                            Some(op)
                                if op.code() == OpCode::IntAnd
                                    && t.constant(op.get_in(1)) == Some(1) =>
                            {
                                v = op.get_in(0);
                            }
                            _ => break,
                        }
                    }
                    v
                };
                let pred_index = |t: &Self, join: i32, pred: i32| -> Option<i32> {
                    let jb = f.block(by_index[&join]);
                    (0..jb.size_in())
                        .find(|&i| t.block_index(jb.get_in(i)) == pred)
                        .map(|i| i as i32)
                };
                let mut keep = None;
                for (k, d) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let k_ops = by_block.get(&k).unwrap_or(&empty_ops);
                    let d_ops = by_block.get(&d).unwrap_or(&empty_ops);
                    let tb = f.block(by_index[&k]);
                    let test_outs: Vec<i32> = (0..tb.size_out())
                        .map(|i| self.block_index(tb.get_out(i)))
                        .collect();
                    let db = f.block(by_index[&d]);
                    let d_outs: Vec<i32> = (0..db.size_out())
                        .map(|i| self.block_index(db.get_out(i)))
                        .collect();
                    // Case 1: `k` ends with a Cbranch on the type test.
                    if let Some(&test_last) = k_ops.last()
                        && f.op(test_last).code() == OpCode::Cbranch
                        && let Some(cond) = self.def(f.op(test_last).get_in(1))
                        && let Some((o, c)) = self.type_test(cond)?
                        && c == class
                        && self.key(o) == self.key(self.root(object))
                    {
                        if test_outs.contains(&d) {
                            keep = Some(k);
                            break;
                        }
                        // Twin pure fail-arms (e.g. ARM64 `csel` for `x as K`):
                        // `d` and one arm `f` of `k` both purely materialize the
                        // same value (typically `null`) into the same join block
                        // (either directly `f -> join` or via a pure intermediate
                        // merge `f -> mid -> join` when `x as K` itself feeds an
                        // outer ternary merge).
                        if d_outs.len() == 1 && pure_fail(d_ops) {
                            let join = d_outs[0];
                            if let Some(idx_d) = pred_index(&self, join, d) {
                                let join_ops = by_block.get(&join).unwrap_or(&empty_ops);
                                for &f_arm in &test_outs {
                                    let fb_arm = f.block(by_index[&f_arm]);
                                    if fb_arm.size_out() != 1
                                        || !pure_fail(by_block.get(&f_arm).unwrap_or(&empty_ops))
                                    {
                                        continue;
                                    }
                                    let f_next = self.block_index(fb_arm.get_out(0));
                                    if f_next == join
                                        && let Some(idx_f) = pred_index(&self, join, f_arm)
                                        && join_ops.iter().all(|&jo| {
                                            let jop = f.op(jo);
                                            if jop.code() != OpCode::Multiequal
                                                || jop
                                                    .get_out()
                                                    .is_none_or(|ov| self.space(ov) == "ram")
                                            {
                                                return true;
                                            }
                                            same_phi_val(
                                                &self,
                                                jop.get_in(idx_d),
                                                jop.get_in(idx_f),
                                            )
                                        })
                                    {
                                        keep = Some(k);
                                        break;
                                    }
                                    // One-hop pure intermediate merge `f_arm -> mid -> join`.
                                    let mid = f_next;
                                    let fb_mid = f.block(by_index[&mid]);
                                    let mid_pure =
                                        by_block.get(&mid).unwrap_or(&empty_ops).iter().all(
                                            |&mo| {
                                                matches!(
                                                    f.op(mo).code(),
                                                    OpCode::Copy
                                                        | OpCode::Cast
                                                        | OpCode::Branch
                                                        | OpCode::Indirect
                                                        | OpCode::Multiequal
                                                )
                                            },
                                        );
                                    if fb_mid.size_out() == 1
                                        && self.block_index(fb_mid.get_out(0)) == join
                                        && mid_pure
                                        && let Some(idx_mid_in_join) = pred_index(&self, join, mid)
                                        && let Some(idx_f_in_mid) = pred_index(&self, mid, f_arm)
                                        && join_ops.iter().all(|&jo| {
                                            let jop = f.op(jo);
                                            if jop.code() != OpCode::Multiequal
                                                || jop
                                                    .get_out()
                                                    .is_none_or(|ov| self.space(ov) == "ram")
                                            {
                                                return true;
                                            }
                                            let v_mid =
                                                unwrap_phi(&self, jop.get_in(idx_mid_in_join));
                                            let v_from_f = match self.def(v_mid) {
                                                Some(mop)
                                                    if mop.code() == OpCode::Multiequal
                                                        && mop
                                                            .get_parent()
                                                            .map(|b| self.block_index(b))
                                                            == Some(mid) =>
                                                {
                                                    mop.get_in(idx_f_in_mid)
                                                }
                                                _ => v_mid,
                                            };
                                            same_phi_val(&self, jop.get_in(idx_d), v_from_f)
                                        })
                                    {
                                        keep = Some(k);
                                        break;
                                    }
                                }
                            }
                        }
                        // Tail-duplicated return (e.g. `return x as K`): `d`
                        // returns a constant directly while `f_arm -> join`
                        // returns the same constant via a Multiequal in `join`.
                        if keep.is_none()
                            && d_outs.is_empty()
                            && let Some(ret_d) = pure_return(d_ops)
                        {
                            for &f_arm in &test_outs {
                                let fb_arm = f.block(by_index[&f_arm]);
                                if fb_arm.size_out() == 1
                                    && pure_fail(by_block.get(&f_arm).unwrap_or(&empty_ops))
                                {
                                    let join = self.block_index(fb_arm.get_out(0));
                                    let join_ops = by_block.get(&join).unwrap_or(&empty_ops);
                                    if let Some(ret_j) = pure_return(join_ops)
                                        && let Some(idx_f) = pred_index(&self, join, f_arm)
                                    {
                                        let ret_f = match self.def(unwrap_phi(&self, ret_j)) {
                                            Some(op) if op.code() == OpCode::Multiequal => {
                                                op.get_in(idx_f)
                                            }
                                            _ => ret_j,
                                        };
                                        if same_phi_val(&self, ret_d, ret_f) {
                                            keep = Some(k);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if keep.is_some() {
                            break;
                        }
                    }
                    // Case 2: non-branching `cset` value test (`bool b = x is K`):
                    // either `k` and `d` both flow to `join`, or both return
                    // directly (tail-duplicated `return x is K`).
                    let side_effect_free = k_ops.iter().all(|&ko| {
                        !matches!(
                            f.op(ko).code(),
                            OpCode::Call | OpCode::Callind | OpCode::Store | OpCode::Cbranch
                        )
                    });
                    if side_effect_free
                        && ((test_outs.len() == 1 && d_outs == test_outs && pure_fail(d_ops))
                            || (test_outs.is_empty()
                                && d_outs.is_empty()
                                && pure_return(d_ops).is_some()))
                    {
                        let mut found_test = None;
                        for &ko in k_ops {
                            let kop = f.op(ko);
                            if let Some((o, c)) = self.type_test(kop)?
                                && c == class
                                && self.key(o) == self.key(self.root(object))
                                && let Some(tout) = kop.get_out()
                            {
                                found_test = Some((tout, kop.code()));
                                break;
                            }
                        }
                        if let Some((tout, tcode)) = found_test {
                            let fail_const = if tcode == OpCode::IntEqual {
                                0u64
                            } else {
                                1u64
                            };
                            if test_outs.is_empty() {
                                if let (Some(ret_d), Some(&last_k)) =
                                    (pure_return(d_ops), k_ops.last())
                                    && f.op(last_k).code() == OpCode::Return
                                    && f.op(last_k).num_input() >= 2
                                    && unwrap_bool(&self, f.op(last_k).get_in(1)) == tout
                                    && self.constant(unwrap_phi(&self, ret_d)) == Some(fail_const)
                                {
                                    keep = Some(k);
                                    break;
                                }
                            } else {
                                let join = d_outs[0];
                                if let (Some(idx_d), Some(idx_k)) =
                                    (pred_index(&self, join, d), pred_index(&self, join, k))
                                {
                                    let join_ops = by_block.get(&join).unwrap_or(&empty_ops);
                                    let ok = join_ops.iter().all(|&jo| {
                                        let jop = f.op(jo);
                                        if jop.code() != OpCode::Multiequal
                                            || jop
                                                .get_out()
                                                .is_none_or(|ov| self.space(ov) == "ram")
                                        {
                                            return true;
                                        }
                                        let vd = jop.get_in(idx_d);
                                        let vk = jop.get_in(idx_k);
                                        same_phi_val(&self, vd, vk)
                                            || (unwrap_bool(&self, vk) == tout
                                                && self.constant(unwrap_phi(&self, vd))
                                                    == Some(fail_const))
                                    });
                                    if ok {
                                        keep = Some(k);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                let Some(keep) = keep else {
                    fail!("a class hierarchy check not understood");
                };
                forced.insert(index, keep);
            }
            if outs.len() == 2
                && !forced.contains_key(&index)
                && by_block
                    .get(&index)
                    .and_then(|ops| ops.last())
                    .is_some_and(|&o| f.op(o).code() == OpCode::Cbranch)
            {
                let empty = Vec::new();
                for (keep, drop) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let dropped = by_block.get(&drop).unwrap_or(&empty).clone();
                    // Both raise, one after a call the other does not make
                    // (`a.M(b.P)` with `a` null still reads `b.P`).
                    let kept = by_block.get(&keep).unwrap_or(&empty);
                    if self.raises(&dropped)
                        && self.raises(kept)
                        && self.calls_a_method(&dropped)
                        && !self.calls_a_method(kept)
                    {
                        continue;
                    }
                    let drop_forced = forced.get(&drop).copied();
                    let drop_next = drop_forced.or_else(|| {
                        let fb = f.block(by_index[&drop]);
                        (fb.size_out() == 1).then(|| self.block_index(fb.get_out(0)))
                    });
                    let skip_to_keep = drop_next == Some(keep)
                        && self.skippable(&dropped, drop_forced)?
                        && !self.brings_another_address(
                            keep,
                            index,
                            drop,
                            &by_index,
                            by_block.get(&keep).unwrap_or(&empty),
                        );
                    let drop_pure_trampoline = drop_next.is_some()
                        && dropped.iter().all(|&o| {
                            matches!(
                                f.op(o).code(),
                                OpCode::Copy
                                    | OpCode::Cast
                                    | OpCode::Indirect
                                    | OpCode::Multiequal
                                    | OpCode::Branch
                            )
                        });
                    let raise_block = if self.raises(&dropped) {
                        Some(drop)
                    } else if drop_pure_trampoline
                        && let Some(dn) = drop_next
                        && self.raises(by_block.get(&dn).unwrap_or(&empty))
                    {
                        Some(dn)
                    } else {
                        None
                    };
                    let raise_block = match raise_block {
                        Some(rb)
                            if self.raise_implied(
                                by_block.get(&index).unwrap_or(&empty),
                                by_block.get(&rb).unwrap_or(&empty),
                                kept,
                            ) =>
                        {
                            Some(rb)
                        }
                        // The C# throws it, as the native code does.
                        Some(_) => continue,
                        None => None,
                    };
                    if raise_block.is_some() || skip_to_keep {
                        forced.insert(index, keep);
                        if skip_to_keep {
                            init_forced.insert(index);
                        }
                        if let Some(rb) = raise_block
                            && let Some((_, ref eh_seed_lps, _, _)) = eh_detected
                            && let Some(&lp) = eh_seed_lps.get(&rb)
                        {
                            // Keep the block that actually executes the
                            // null/bounds-checked CIL instruction inside the
                            // `try` region guarding `lp`.
                            transferred_eh_seeds.insert(keep, lp);
                            self.raise_pads.insert(index, lp);
                        }
                        // A cast: an `isinst` whose null result raises
                        // InvalidCastException.
                        if raise_block.is_some_and(|rb| {
                            self.raises_named(
                                by_block.get(&rb).unwrap_or(&empty),
                                "InvalidCastException",
                            )
                        }) && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            for i in 0..2 {
                                if let Some(call) = self.isinst_call(cond.get_in(i)) {
                                    self.castclass.insert(call);
                                }
                            }
                            // An inlined hierarchy test: the cast is checked
                            // here, before the code after it runs, not at the
                            // first use that needs the class.
                            if let Some((object, class)) = self.type_test_read(cond)? {
                                self.cast_checks.insert(index, (object, class));
                            }
                        }
                        // A null check: the value is about to be a call's
                        // receiver.
                        if raise_block.is_some_and(|rb| {
                            self.raises_named(
                                by_block.get(&rb).unwrap_or(&empty),
                                "NullReferenceException",
                            )
                        }) && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            if let Some((object, class)) = self.type_test_read(cond)?
                                && let Some(h) = self.key(self.root(object))
                            {
                                self.as_casts.insert(h, class);
                            }
                            for (x, y) in [
                                (cond.get_in(0), cond.get_in(1)),
                                (cond.get_in(1), cond.get_in(0)),
                            ] {
                                if self.f.vn(y).is_constant()
                                    && self.f.vn(y).get_offset() == 0
                                    && !self.f.vn(x).is_constant()
                                {
                                    // One that raises after calls is left
                                    // to the C# (`raises_after_the_arguments`).
                                    let raise = raise_block.and_then(|rb| by_block.get(&rb));
                                    if !raise.is_some_and(|r| self.calls_a_method(r)) {
                                        self.null_checked.push((index, None, x));
                                    }
                                }
                            }
                        }
                        // A bounds check: the index against the array's length.
                        if raise_block.is_some_and(|rb| {
                            self.raises_named(
                                by_block.get(&rb).unwrap_or(&empty),
                                "IndexOutOfRangeException",
                            )
                        }) && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                        {
                            let test = f.op(last).get_in(1);
                            if let Some((array, at, adjust)) = self.bounds_test(test)? {
                                self.bounds_checked.push((index, array, at, adjust));
                            } else if let Some((array, at, adjust)) =
                                self.rewritten_bounds_test(test)?
                            {
                                self.rewritten_bounds.push((index, array, at, adjust));
                            }
                        }
                        break;
                    }
                }
            }
        }
        // Collapse nested and multi-block skippable init chains (e.g. metadata
        // or class init split across synthetic EH blocks inside a `try`,
        // two-stage `has_cctor` -> `cctor_finished` -> `ClassInit` guards, or
        // init followed by a redundant post-call field reload into `keep`).
        for _ in 0..16 {
            let mut changed = false;
            let empty = Vec::new();
            for &b in &blocks {
                let index = self.block_index(b);
                if forced.contains_key(&index) {
                    continue;
                }
                let fb = f.block(b);
                if fb.size_out() != 2
                    || !by_block
                        .get(&index)
                        .and_then(|ops| ops.last())
                        .is_some_and(|&o| f.op(o).code() == OpCode::Cbranch)
                {
                    continue;
                }
                let outs = [
                    self.block_index(fb.get_out(0)),
                    self.block_index(fb.get_out(1)),
                ];
                for (keep, drop) in [(outs[0], outs[1]), (outs[1], outs[0])] {
                    let mut chain: Vec<i32> = Vec::new();
                    let mut cur = drop;
                    let mut reaches_keep = false;
                    // The arm that finds everything ready may only copy
                    // registers before the arms meet.
                    let kb = f.block(by_index[&keep]);
                    let only_copies = kb.size_in() == 1
                        && kb.size_out() == 1
                        && by_block.get(&keep).is_none_or(|ops| {
                            ops.iter().all(|&o| {
                                matches!(
                                    f.op(o).code(),
                                    OpCode::Copy | OpCode::Cast | OpCode::Branch
                                ) && f.op(o).get_out().is_none_or(|v| self.space(v) != "ram")
                            })
                        });
                    let (join, fast_pred) = if only_copies {
                        (self.block_index(kb.get_out(0)), keep)
                    } else {
                        (keep, index)
                    };
                    for _ in 0..16 {
                        if cur == join {
                            reaches_keep = !chain.is_empty();
                            break;
                        }
                        if cur == index || chain.contains(&cur) {
                            break;
                        }
                        chain.push(cur);
                        let next = forced.get(&cur).copied().or_else(|| {
                            let dfb = f.block(by_index[&cur]);
                            (dfb.size_out() == 1).then(|| self.block_index(dfb.get_out(0)))
                        });
                        match next {
                            Some(n) => cur = n,
                            None => break,
                        }
                    }
                    if !reaches_keep {
                        continue;
                    }
                    let slow_pred = *chain.last().unwrap();
                    let mut has_init = false;
                    let mut all_skippable = true;
                    for &cb in &chain {
                        let cb_forced = forced.get(&cb).copied();
                        let dropped = by_block.get(&cb).unwrap_or(&empty).clone();
                        match self.skippable_state(
                            &dropped,
                            cb_forced,
                            Some((join, fast_pred, slow_pred, &by_index)),
                        )? {
                            Some(is_init) => {
                                has_init |= is_init || init_forced.contains(&cb);
                            }
                            None => {
                                all_skippable = false;
                                break;
                            }
                        }
                    }
                    if all_skippable
                        && has_init
                        && !self.brings_another_address(
                            join,
                            fast_pred,
                            slow_pred,
                            &by_index,
                            by_block.get(&join).unwrap_or(&empty),
                        )
                    {
                        forced.insert(index, keep);
                        init_forced.insert(index);
                        if let Some((_, ref eh_seed_lps, _, _)) = eh_detected {
                            for &cb in &chain {
                                if let Some(&lp) = eh_seed_lps.get(&cb) {
                                    transferred_eh_seeds.entry(keep).or_insert(lp);
                                }
                            }
                        }
                        changed = true;
                        break;
                    }
                }
            }
            // Once no pure init chain is left: a lazy init whose arms both
            // go on with their own copy of the code after it.
            if !changed {
                for &b in &blocks {
                    let index = self.block_index(b);
                    if forced.contains_key(&index) {
                        continue;
                    }
                    if let Some(keep) = self.duplicated_init_keep(b, &by_block)? {
                        forced.insert(index, keep);
                        init_forced.insert(index);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // `skippable_state` / `redundant_init_reload` query `sem`/`ty` before
        // `forced` edges and `self.tests` are finalized; clear both memos so
        // pre-narrowing entries never shadow later lookups.
        self.sem_memo.clear();
        self.ty_memo.clear();
        self.recover_list_adds(
            &blocks,
            &by_block,
            &mut forced,
            eh_detected.as_ref().map(|(_, seeds, _, _)| seeds),
            &mut transferred_eh_seeds,
        )?;
        self.recover_list_clears(
            &blocks,
            &by_block,
            &by_index,
            &mut forced,
            eh_detected.as_ref().map(|(_, seeds, _, _)| seeds),
            &mut transferred_eh_seeds,
        )?;
        let mut branch_overrides: HashMap<i32, Vec<i32>> = HashMap::default();
        let recovered = self.recover_inlined_externals(
            &blocks,
            &by_block,
            &by_index,
            &mut forced,
            &mut branch_overrides,
            eh_detected.as_ref().map(|(_, seeds, _, _)| seeds),
            &mut transferred_eh_seeds,
        );
        self.ask_for_templates("NEEDEXT")?;
        recovered?;
        self.sem_memo.clear();
        self.ty_memo.clear();
        for &b in &blocks {
            let index = self.block_index(b);
            let fb = f.block(b);
            let outs: Vec<i32> = (0..fb.size_out())
                .map(|i| self.block_index(fb.get_out(i)))
                .collect();
            successors.insert(
                index,
                if let Some(ov) = branch_overrides.get(&index) {
                    ov.clone()
                } else if let Some(&k) = forced.get(&index) {
                    vec![k]
                } else {
                    outs
                },
            );
        }
        // Blocks reached from the entry (or tree-ordered with EH regions).
        let entry = self.block_index(blocks[0]);
        let mut order: Vec<i32> =
            if let Some((_, eh_seed_lps, eh_cbranch_ops, lp_begin_ops)) = eh_detected {
                let (whole_blocks, whole_successors) = (by_block.clone(), successors.clone());
                // As written first; then with less and less taken for C#'s own
                // shapes (see `plan_eh`).
                let mut plan = Err(String::new());
                for (store_and_go_on, whole_dispatch) in
                    [(false, false), (true, false), (false, true), (true, true)]
                {
                    by_block.clone_from(&whole_blocks);
                    successors.clone_from(&whole_successors);
                    let next = self.plan_eh(
                        entry,
                        &blocks,
                        &mut by_block,
                        &by_index,
                        &mut successors,
                        eh_seed_lps.clone(),
                        eh_cbranch_ops.clone(),
                        lp_begin_ops.clone(),
                        &transferred_eh_seeds,
                        store_and_go_on,
                        whole_dispatch,
                    );
                    if let Err(e) = &next
                        && std::env::var_os("FATHOM_LIFT_DEBUG").is_some()
                    {
                        eprintln!("  eh plan {store_and_go_on} {whole_dispatch}: {e}");
                    }
                    plan = next;
                    if plan.is_ok() {
                        break;
                    }
                }
                let plan = plan?;
                let ord = plan.order.clone();
                self.dropped.extend(plan.dropped_ops.iter().copied());
                self.eh = Some(plan);
                self.sem_memo.clear();
                self.ty_memo.clear();
                ord
            } else {
                let mut reached = HashSet::default();
                let mut work = vec![entry];
                while let Some(b) = work.pop() {
                    if reached.insert(b) {
                        work.extend(successors.get(&b).cloned().unwrap_or_default());
                    }
                }
                let mut ord: Vec<i32> = blocks
                    .iter()
                    .map(|&b| self.block_index(b))
                    .filter(|b| reached.contains(b))
                    .collect();
                ord.sort_unstable();
                if ord.first() != Some(&entry) {
                    ord.retain(|&b| b != entry);
                    ord.insert(0, entry);
                }
                ord
            };
        self.drop_init_conditions(&init_forced, &by_block)?;
        let _ = &mut order;
        for &b in &order {
            let label = self.asm.label();
            self.labels.insert(b, label);
        }
        let planned = self.plan_constructors(&order, &by_block);
        self.ask_for_templates("NEEDCTOR")?;
        planned?;
        self.find_stack_types(&order, &by_block, Some(&successors))?;
        self.drop_dead_stack_writes(&order, &by_block, &by_index, &successors)?;
        self.propagate_spilled_stack_addrs(&by_block)?;
        self.find_zeroings(&order, &by_block);
        self.coalesce_edge_struct_copies(&order, &by_block, &by_index, &successors)?;
        self.find_struct_writes(&order, &by_block)?;
        self.coalesce_edge_struct_loads(&order, &by_block, &by_index, &successors)?;
        if !self.struct_writes.is_empty() {
            let mut cw_used: HashSet<VarnodeId> = HashSet::default();
            for cw in self.struct_writes.values().flatten() {
                let mut tmp = Vec::new();
                self.coalesced_write_inputs(cw, &mut tmp);
                cw_used.extend(tmp);
            }
            // Read only by such writes, or by copies only they read: those come
            // after what they copy, so from the last to the first.
            for &b in order.iter().rev() {
                for &o in by_block.get(&b).map_or(&[][..], Vec::as_slice).iter().rev() {
                    if let Some(v) = f.op(o).get_out()
                        && self.space(v) != "stack"
                        && self.space(v) != "ram"
                        && !cw_used.contains(&v)
                        && !f.vn(v).descend().is_empty()
                        && f.vn(v).descend().iter().all(|&u| {
                            self.struct_writes.contains_key(&u)
                                || matches!(
                                    self.op(u).code(),
                                    OpCode::Copy | OpCode::Cast | OpCode::Piece | OpCode::Subpiece
                                ) && (self.op(u).get_out())
                                    .is_some_and(|out| self.coalesced_dead.contains(&out))
                        })
                    {
                        self.coalesced_dead.insert(v);
                    }
                }
            }
        }
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                if let Some((object, class)) = self.type_test(op)? {
                    for v in [object, self.root(object)] {
                        if let Some(h) = self.key(v) {
                            let tests = self.tests.entry(h).or_default();
                            if !tests.contains(&class) {
                                tests.push(class);
                            }
                        }
                    }
                }
            }
        }
        self.plan_fake_boxes(&order, &by_block)?;
        self.find_dead_args(&order, &by_block, &successors)?;
        self.plan_merged_place_addrs(&order, &by_block, &by_index, &successors)?;
        // Variables kept on the stack, which code may read through their
        // address: every value given them is kept (except EH `active_ex` /
        // `__activeExceptionsCount` bookkeeping slots).
        let stack_highs: HashSet<u32> = self
            .members
            .iter()
            .filter(|(h, ms)| {
                ms.iter().any(|&m| self.space(m) == "stack")
                    && !self
                        .eh
                        .as_ref()
                        .is_some_and(|eh| eh.active_ex_highs.contains(*h))
            })
            .map(|(&h, _)| h)
            .collect();
        // What the kept effects read, transitively.
        let mut work: Vec<VarnodeId> = Vec::new();
        work.extend(self.cast_checks.values().map(|&(object, _)| object));
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if self.dropped.contains(&o) {
                    continue;
                }
                // `rethrow` takes nothing.
                if (self.eh.as_ref()).is_some_and(|eh| eh.rethrow_calls.contains(&o)) {
                    continue;
                }
                if let Some((_, receiver)) = self.synthetic_calls.get(&o) {
                    work.push(*receiver);
                    continue;
                }
                if let Some(ec) = self.ext_calls.get(&o) {
                    self.ext_call_inputs(ec, &mut work);
                    continue;
                }
                if let Some(cw) = self.struct_writes.get(&o) {
                    if let Some(w) = cw {
                        self.coalesced_write_inputs(w, &mut work);
                    }
                    continue;
                }
                if let Some((_, args)) = self.plans.get(&o).or(self.base_plans.get(&o)) {
                    work.extend(args.iter().copied());
                    continue;
                }
                if let Some(&receiver) = self.receivers.get(&o) {
                    work.push(receiver);
                }
                if let Some(&(_, val, _)) = self.fake_boxes.get(&o) {
                    work.push(val);
                }
                if let Some(out) = op.get_out()
                    && op.code() != OpCode::Indirect
                    && !self.coalesced_dead.contains(&out)
                    && self.key(out).is_some_and(|h| stack_highs.contains(&h))
                {
                    work.push(out);
                }
                match op.code() {
                    OpCode::Store | OpCode::Return | OpCode::Branchind => {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    // A stack slot may be read through its address: what
                    // it is given is kept.
                    OpCode::Copy | OpCode::Subpiece | OpCode::Piece | OpCode::Cast
                        if op.get_out().is_some_and(|v| self.space(v) == "stack") =>
                    {
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Callind {
                            let del = match self.delegate_invoke(o) {
                                Ok(res) => res,
                                Err(e) if e.starts_with("NEEDCALLPROTO:") => return Err(e),
                                Err(_) => None,
                            };
                            if let Some((d, invoke, dty, args, result)) = del {
                                work.push(d);
                                work.extend(args);
                                work.extend(result);
                                let class = match &dty {
                                    Ty::GenericInst { args, .. } => args.clone(),
                                    _ => Vec::new(),
                                };
                                if self.fixed_calls.contains(&op.get_addr().get_offset())
                                    && let Some(dm) = self.rt.metadata.method(invoke)
                                    && self.passes_ret(&subst(
                                        &self.rt.registration.ty(dm.return_type),
                                        &class,
                                        &[],
                                    )) == abi::Pass::Indirect
                                    && op.num_input() > 1
                                {
                                    work.push(op.get_in(1));
                                }
                                continue;
                            }
                            work.push(op.get_in(0));
                        }
                        // A managed method's last input is its MethodInfo,
                        // which the IL call does not pass: whatever the
                        // register held then is not read.
                        let is_rgctx_callind = op.code() == OpCode::Callind
                            && op.num_input() > 1
                            && (self.callee_overrides.contains_key(&op_key(op))
                                || matches!(self.sem(op.get_in(0)), Ok(Sem::RgctxFn(_))))
                            && (self.fixed_calls.contains(&op.get_addr().get_offset())
                                || matches!(
                                    self.sem(op.get_in(op.num_input() - 1)),
                                    Ok(Sem::RgctxMethod(_) | Sem::Usage(Usage::MethodSpec(_)))
                                ));
                        let end = if (op.code() == OpCode::Call
                            && op.num_input() > 1
                            && matches!(self.callee(op), Ok(Some(_))))
                            || is_rgctx_callind
                        {
                            op.num_input() - 1
                        } else {
                            op.num_input()
                        };
                        let fake_recv = self.fake_boxes.get(&o).map(|fb| fb.2);
                        work.extend(
                            (1..end)
                                .filter(|&i| {
                                    !self.dead_args.contains(&(o, i)) && fake_recv != Some(i)
                                })
                                .map(|i| op.get_in(i)),
                        )
                    }
                    OpCode::Cbranch
                        if !forced.contains_key(&b)
                            && successors.get(&b).is_some_and(|s| s.len() > 1)
                            && !self
                                .eh
                                .as_ref()
                                .is_some_and(|eh| eh.endfinally_ops.contains(&o)) =>
                    {
                        work.push(op.get_in(1))
                    }
                    // A store into a stack slot right before a call, which
                    // Ghidra folds into the call's effect on the slot: the
                    // slot may be read through its address.
                    OpCode::Indirect if self.folded_stack_store(op) => work.push(op.get_in(0)),
                    _ => {}
                }
            }
        }
        // What the kept effects read decides which null checks a
        // dereference covers (a load nothing reads is not written); the
        // values of the ones kept are read too.
        let mut null_checks_planned = false;
        loop {
            while let Some(v) = work.pop() {
                let Some(h) = self.key(v) else { continue };
                if f.vn(v).is_constant() || !self.needed.insert(h) {
                    continue;
                }
                let mut members = self.members.get(&h).cloned().unwrap_or_default();
                members.push(v);
                for m in members {
                    if self
                        .eh
                        .as_ref()
                        .is_some_and(|eh| eh.catch_ex_loads.contains_key(&m))
                    {
                        continue;
                    }
                    if let Some(ptr) = self.eh.as_ref().and_then(|eh| {
                        eh.finally_reloads
                            .values()
                            .flatten()
                            .find_map(|&(out, p)| (out == m).then_some(p))
                    }) {
                        work.push(ptr);
                        continue;
                    }
                    if let Some(eh) = self.eh.as_ref() {
                        for h in eh.handler_values.iter().filter(|h| h.out == m) {
                            work.extend(h.at_start.values().chain(h.after.values()));
                        }
                    }
                    if let Some(op) = self.def(m)
                        && !matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Indirect)
                        && !self.merged_results.contains_key(&m)
                    {
                        // A type test reads only the object.
                        if let Ok(Some((object, _))) = self.type_test(op) {
                            work.push(object);
                            continue;
                        }
                        work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                    }
                    for loads in self.edge_place_loads.values() {
                        for item in loads {
                            if item.target == m {
                                work.extend(item.source.varnodes());
                            }
                        }
                    }
                }
            }
            if null_checks_planned {
                break;
            }
            null_checks_planned = true;
            work = self.plan_null_checks(&by_block, &by_index, &successors)?;
        }
        // Allocate the entry selector of each multi-entry `try` dispatcher.
        if let Some(mut eh) = self.eh.take() {
            for (d, (_, local)) in &mut eh.entry_dispatch {
                if !eh.dispatch_after.contains_key(d) {
                    *local = Some(self.temp(&Ty::Primitive(kind::I4)));
                }
            }
            for (d, first) in &eh.dispatch_after {
                let local = eh.entry_dispatch[first].1;
                eh.entry_dispatch.get_mut(d).unwrap().1 = local;
            }
            self.eh = Some(eh);
        }
        // Allocate locals for live caught exceptions in `catch` handlers.
        if let Some(mut eh) = self.eh.take() {
            for (ri, r) in eh.regions.iter_mut().enumerate() {
                if let eh::HandlerKind::Catches(arms) = &mut r.handler {
                    for (ai, arm) in arms.iter_mut().enumerate() {
                        let used = eh
                            .catch_ex_loads
                            .iter()
                            .any(|(&v, &(r_i, a_i))| r_i == ri && a_i == ai && self.is_needed(v));
                        if used {
                            let l = self.temp(&arm.catch_ty);
                            arm.ex_local = Some(l);
                        }
                    }
                }
            }
            self.eh = Some(eh);
        }
        if let Some(mut eh) = self.eh.take() {
            for h in &mut eh.handler_values {
                if self.is_needed(h.out) {
                    let ty = self.ty(h.out)?.ok_or("a merge of unknown type")?;
                    h.local = Some(self.temp(&ty));
                }
            }
            self.eh = Some(eh);
        }
        // Pre-emission SSA copy propagation and single-use expression inlining.
        self.plan_edge_stack_stores(&order, &by_block, &by_index, &successors)?;
        self.activate_int_inductions(&order, &by_block, &successors)?;
        self.plan_addr_snapshots(&order, &by_block, &successors)?;
        self.plan_inlines(&order, &by_block, &successors, &forced)?;
        self.plan_packed_merge_stores(&order, &by_block)?;
        // Pre-allocate region boundary labels when EH is active.
        let mut slot_start_labels: HashMap<eh::RegionSlot, usize> = HashMap::default();
        let mut slot_end_labels: HashMap<eh::RegionSlot, usize> = HashMap::default();
        if let Some(ref eh) = self.eh {
            for slots in eh.boundary_before.values() {
                for &s in slots {
                    slot_start_labels
                        .entry(s)
                        .or_insert_with(|| self.asm.label());
                }
            }
            for slots in eh.boundary_after.values() {
                for &s in slots {
                    slot_end_labels.entry(s).or_insert_with(|| self.asm.label());
                }
            }
        }
        for (a, v) in init_from_arg {
            if self.key(v).is_some_and(|h| self.needed.contains(&h))
                && let Holder::Local(l) = self.holder_of(v)?
            {
                if let Some(lt) = self.local_types.get(&l).cloned()
                    && self.is_struct(&lt)
                    && !self.is_struct(&self.sig.params[usize::from(a)].ty.ty)
                {
                    self.build_struct(v, &lt)?;
                } else {
                    self.asm.ldarg(a);
                }
                self.asm.stloc(l);
            }
        }
        let empty = Vec::new();
        for (pos, &b) in order.iter().enumerate() {
            // A `try` that starts inside its first block: its start labels
            // go in after the ops before it (`EhPlan::split_entries`).
            let mut split: Option<(usize, Vec<eh::RegionSlot>)> = None;
            if let Some(eh) = self.eh.as_ref()
                && let Some(&k) = eh.split_entries.get(&b)
            {
                let slots = eh.boundary_before.get(&pos).cloned().unwrap_or_default();
                if slots.is_empty() || slots.iter().any(|&(_, arm)| arm.is_some()) {
                    fail!("exception handling not supported");
                }
                split = Some((k, slots));
            }
            if split.is_none()
                && let Some(slots) = self
                    .eh
                    .as_ref()
                    .and_then(|eh| eh.boundary_before.get(&pos).cloned())
            {
                // Place outermost start labels first; emit catch entry prelude
                // right after the catch handler's start label (before `b`'s own
                // branch label so loops starting at `b` don't re-run `stloc`/`pop`).
                for &slot in slots.iter().rev() {
                    self.asm.place(slot_start_labels[&slot]);
                }
                for &slot in slots.iter().rev() {
                    if let (ri, Some(ai)) = slot
                        && let Some(eh::HandlerKind::Catches(arms)) =
                            self.eh.as_ref().map(|eh| &eh.regions[ri].handler)
                    {
                        self.asm.enter_catch();
                        match arms[ai].ex_local {
                            Some(l) => self.asm.stloc(l),
                            None => self.asm.pop(),
                        }
                        let values: Vec<(u16, VarnodeId)> = self
                            .eh
                            .iter()
                            .flat_map(|eh| &eh.handler_values)
                            .filter(|h| h.region == ri)
                            .filter_map(|h| Some((h.local?, h.out)))
                            .collect();
                        for (local, out) in values {
                            self.asm.ldloc(local);
                            self.store_direct(out)?;
                        }
                    }
                }
            }
            self.asm.place(self.labels[&b]);
            if let Some(reloads) = self
                .eh
                .as_ref()
                .and_then(|eh| eh.finally_reloads.get(&b).cloned())
            {
                for (phi_out, ptr) in reloads {
                    if self.is_needed(phi_out) {
                        let place = self
                            .place_of(ptr)?
                            .ok_or("finally reload from unknown address")?;
                        self.load_place(&place)?;
                        self.store_direct(phi_out)?;
                    }
                }
            }
            self.set_handler_values(b, &[])?;
            let late = self.checks_after.iter().find(|&(_, &to)| to == b);
            if let Some((&from, _)) = late {
                self.emit_block_checks(from)?;
            }
            let ops = by_block.get(&b).unwrap_or(&empty).clone();
            let mut ended = false;
            if self
                .eh
                .as_ref()
                .is_some_and(|eh| eh.synth_rethrows.contains(&b))
            {
                self.asm.rethrow();
                ended = true;
            }
            if !ended && self.emit_entry_dispatch(b)? {
                ended = true;
            }
            for (i, &o) in if ended { &empty } else { &ops }.iter().enumerate() {
                if let Some((k, slots)) = &split
                    && i == *k
                {
                    // What comes before the `try` is done there.
                    if ops[..i].iter().any(|d| {
                        self.deferred_ops.contains(d) && !self.deferred_emitted.contains(d)
                    }) {
                        fail!("exception handling not supported");
                    }
                    self.spill();
                    for &slot in slots.iter().rev() {
                        self.asm.place(slot_start_labels[&slot]);
                    }
                }
                let start = self.asm.position();
                self.op_start = start;
                let result = self.emit(o, b, &successors, forced.contains_key(&b));
                self.settle(o, start);
                ended = result.map_err(|e| {
                    if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                        let op = f.op(o);
                        format!("{e} (at {:#x} {:?})", op.get_addr().get_offset(), op.code())
                    } else {
                        e
                    }
                })?;
                if ended {
                    break;
                }
                self.keep_slot_values(o)?;
                self.set_handler_values(b, &ops[..=i])?;
            }
            self.spill();
            if !ended {
                self.emit_block_end_counter_steps(b);
                // Falls through to its single successor.
                match successors.get(&b).map(Vec::as_slice) {
                    Some([next]) => {
                        self.emit_jump(b, *next)?;
                    }
                    _ => fail!("block {b} ends without a branch"),
                }
            }
            if let Some(slots) = self
                .eh
                .as_ref()
                .and_then(|eh| eh.boundary_after.get(&pos).cloned())
            {
                for &slot in &slots {
                    self.asm.place(slot_end_labels[&slot]);
                }
            }
        }
        // Emit the shared return trampoline outside all EH regions when any
        // `Return` appeared inside a `try` or `catch` region.
        if let Some((ret_label, ret_local)) = self.eh.as_ref().and_then(|eh| eh.ret_trampoline) {
            self.asm.place(ret_label);
            if let Some(l) = ret_local {
                self.asm.ldloc(l);
                self.asm.ret(true);
            } else {
                self.asm.ret(false);
            }
        }
        let sets: usize = self
            .eh
            .iter()
            .flat_map(|eh| &eh.handler_values)
            .filter(|h| h.local.is_some())
            .map(|h| h.at_start.len() + h.after.len())
            .sum();
        if sets != self.handler_sets_done {
            fail!("exception handling not supported");
        }
        self.register_eh_clauses(&slot_start_labels, &slot_end_labels)?;
        // Every `Sem::Uninit` merged into a live value variable must have
        // actually received its constructed object on its emitted path.
        let emitted: HashSet<i32> = order.iter().copied().collect();
        for &b in &order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = f.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(m) = op.get_out() else { continue };
                if self.space(m) == "ram"
                    || self.key(m).is_none_or(|h| !self.needed.contains(&h))
                    || self.sem(m)? != Sem::Value
                {
                    continue;
                }
                for i in 0..op.num_input() {
                    let x = op.get_in(i);
                    if let Sem::Uninit(_) = self.sem(x)? {
                        let from_emitted = self
                            .def(x)
                            .and_then(|d| d.get_parent())
                            .is_some_and(|p| emitted.contains(&self.block_index(p)));
                        if !from_emitted {
                            continue;
                        }
                        if !self.written_uninits.contains(&x) {
                            let holder = self.uninit_origin(x)?;
                            if !(self.constructed.contains(&holder)
                                && self.key(x) == self.key(holder))
                            {
                                fail!("an unconstructed object merged with a value");
                            }
                        }
                    }
                }
            }
        }
        let max_stack = self.asm.max_depth;
        let (mut code, _, clauses) = std::mem::take(&mut self.asm).finish()?;
        self.ask_to_keep_slots(&code)?;
        if crate::lift::il::unset_local_read(&code).is_some() {
            fail!("a local that nothing sets");
        }
        crate::lift::il::drop_unset_copies(&mut code);
        let locals = if self.locals.is_empty() {
            0
        } else {
            self.e.locals(&self.locals).0
        };
        Ok(Body {
            code,
            max_stack: (max_stack + 2).clamp(8, 0xffff) as u16,
            locals,
            init_locals: true,
            clauses,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::ghidra::tests::analyzed;
    use crate::lift::ghidra::{Proto, Slot};

    /// Whether the one branch of `code` tests a reference.
    fn branch_tests_a_reference(code: &[u32]) -> bool {
        let proto = Proto {
            ret: Slot::Int(4),
            params: vec![Slot::Pointer, Slot::Int(4)],
        };
        analyzed(code, &proto, |f| {
            let mut found = Vec::new();
            let mut id = f.begin_op_alive();
            while let Some(o) = id {
                if f.op(o).code() == OpCode::Cbranch {
                    found.push(tests_a_reference(f, f.op(o).get_in(1), 8));
                }
                id = f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
            }
            assert_eq!(found.len(), 1);
            found[0]
        })
    }

    /// A null raise behind a branch on something else than a reference is not
    /// what the C# throws by itself: it has to be written.
    #[test]
    fn only_a_test_of_a_reference_implies_a_null_raise() {
        // cbz x0, +12; str w1, [x0]; ret; str w1, [x1]; ret
        let tail = [0xb900_0001, 0xd65f_03c0, 0xb900_0021, 0xd65f_03c0];
        let with = |branch: u32| [&[branch][..], &tail].concat();
        assert!(branch_tests_a_reference(&with(0xb400_0060)));
        // cbz w1, +12
        assert!(!branch_tests_a_reference(&with(0x3400_0061)));
    }
}
