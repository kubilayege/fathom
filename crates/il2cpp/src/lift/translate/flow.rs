//! The function as a whole: blocks and their branches, the ops' code, and
//! the conditions and arithmetic in it.

use super::values::RodataTable;
use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn block_index(&self, b: BlockId) -> i32 {
        self.f.block(b).get_index()
    }

    /// Whether a block does nothing C# shows: metadata initialisation,
    /// class initialisation, flag updates (including a block whose trailing
    /// branch was already forced to skip an inner skippable init block).
    pub(super) fn skippable(&mut self, ops: &[OpId], is_forced: bool) -> R<bool> {
        // When the block's trailing Cbranch is already forced, comparisons
        // feeding only that Cbranch are part of the dropped init check.
        let mut cond_ops: HashSet<OpId> = HashSet::new();
        if is_forced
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
        let mut init = false;
        for &o in ops {
            if cond_ops.contains(&o) {
                continue;
            }
            let op = self.op(o);
            match op.code() {
                OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                OpCode::Copy if op.get_out().is_some_and(|out| self.space(out) == "ram") => {
                    init = true;
                }
                OpCode::Call => {
                    let target = self.target(op);
                    let helper = self.rt.helper(target);
                    let metadata_value = helper == Some(Helper::MetadataInitInline)
                        && op.get_out().is_some_and(|o| {
                            !self.f.vn(o).descend().is_empty()
                                && !self.only_method_info(o)
                                && matches!(
                                    self.sem(o),
                                    Ok(Sem::Usage(Usage::String(_) | Usage::Field(..)))
                                )
                        });
                    if (!metadata_value && self.is_metadata_init(op)?)
                        || self.upkeep(op)?.is_some()
                        || matches!(
                            helper,
                            Some(
                                Helper::ClassInit
                                    | Helper::MethodRgctxInit
                                    | Helper::ClassInitReturn
                                    | Helper::NullCheck,
                            )
                        )
                    {
                        init = true;
                    } else {
                        return Ok(false);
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
                    return Ok(false);
                }
            }
        }
        Ok(init)
    }

    /// Whether a block only raises one of the runtime's exceptions.
    pub(super) fn raises(&mut self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(self.rt.helper(self.target(op)), Some(Helper::RaiseNamed(_)))
        })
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
        self.space(out) == "stack"
            && !self.f.vn(value).is_constant()
            && (self.space(value) != "stack"
                || self.f.vn(value).get_offset() != self.f.vn(out).get_offset())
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
        let mut seen = HashSet::new();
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
                    OpCode::Call | OpCode::Callind
                        if op.num_input() > 1 && op.get_in(op.num_input() - 1) == x =>
                    {
                        let mut i = 0;
                        while i < op.num_input() - 1 {
                            if op.get_in(i) == x {
                                return false;
                            }
                            i += 1;
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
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
        let f = self.f;
        let by_block = crate::lift::dump::ops_by_block(f);
        self.build_classes();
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
                    for &m in self.members.get(&h).cloned().unwrap_or_default().iter() {
                        if let Some(mt) = self.ty(m)?
                            && is_ref(&mt)
                            && !self.assignable_ref(&mt, &p_ty)
                        {
                            needs_widened_local = true;
                            break;
                        }
                    }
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
        let graph = f.block(f.get_basic_blocks());
        let blocks: Vec<BlockId> = (0..graph.get_size()).map(|i| graph.get_block(i)).collect();
        let by_index: HashMap<i32, BlockId> =
            blocks.iter().map(|&b| (self.block_index(b), b)).collect();
        let all_blocks: Vec<i32> = blocks.iter().map(|&b| self.block_index(b)).collect();
        // Record unique-predecessor Cbranch guards for `.rodata` switch tables.
        let mut pred_counts: HashMap<BlockId, usize> = HashMap::new();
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
        let mut successors: HashMap<i32, Vec<i32>> = HashMap::new();
        self.find_stack_types(&all_blocks, &by_block)?;
        let mut forced: HashMap<i32, i32> = self.find_dispatches(&blocks, &by_block)?;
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
            self.find_stack_types(&all_blocks, &by_block)?;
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
                        // same value (typically `null`) into the same join block.
                        if d_outs.len() == 1 && pure_fail(d_ops) {
                            let join = d_outs[0];
                            if let Some(idx_d) = pred_index(&self, join, d) {
                                let join_ops = by_block.get(&join).unwrap_or(&empty_ops);
                                for &f_arm in &test_outs {
                                    let fb_arm = f.block(by_index[&f_arm]);
                                    if fb_arm.size_out() == 1
                                        && self.block_index(fb_arm.get_out(0)) == join
                                        && pure_fail(by_block.get(&f_arm).unwrap_or(&empty_ops))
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
                    let drop_forced = forced.contains_key(&drop);
                    let drop_next = forced.get(&drop).copied().or_else(|| {
                        let fb = f.block(by_index[&drop]);
                        (fb.size_out() == 1).then(|| self.block_index(fb.get_out(0)))
                    });
                    let skip_to_keep =
                        drop_next == Some(keep) && self.skippable(&dropped, drop_forced)?;
                    if self.raises(&dropped) || skip_to_keep {
                        forced.insert(index, keep);
                        // A cast: an `isinst` whose null result raises
                        // InvalidCastException.
                        if self.raises_named(&dropped, "InvalidCastException")
                            && let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            for i in 0..2 {
                                if let Some(call) = self.isinst_call(cond.get_in(i)) {
                                    self.castclass.insert(call);
                                }
                            }
                        }
                        // A null check: the value is about to be a call's
                        // receiver.
                        if let Some(&last) = by_block.get(&index).and_then(|ops| ops.last())
                            && f.op(last).code() == OpCode::Cbranch
                            && let Some(cond) = self.def(f.op(last).get_in(1))
                            && matches!(cond.code(), OpCode::IntEqual | OpCode::IntNotequal)
                        {
                            for (x, y) in [
                                (cond.get_in(0), cond.get_in(1)),
                                (cond.get_in(1), cond.get_in(0)),
                            ] {
                                if self.f.vn(y).is_constant()
                                    && self.f.vn(y).get_offset() == 0
                                    && !self.f.vn(x).is_constant()
                                {
                                    self.null_checked.push((index, x));
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }
        // Collapse nested skippable init blocks (e.g. metadata init followed
        // by an RGCTX init guard inside the same outer guard).
        for _ in 0..4 {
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
                    let drop_forced = forced.contains_key(&drop);
                    let drop_next = forced.get(&drop).copied().or_else(|| {
                        let dfb = f.block(by_index[&drop]);
                        (dfb.size_out() == 1).then(|| self.block_index(dfb.get_out(0)))
                    });
                    if drop_next == Some(keep) {
                        let dropped = by_block.get(&drop).unwrap_or(&empty).clone();
                        if self.skippable(&dropped, drop_forced)? {
                            forced.insert(index, keep);
                            changed = true;
                            break;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for &b in &blocks {
            let index = self.block_index(b);
            let fb = f.block(b);
            let outs: Vec<i32> = (0..fb.size_out())
                .map(|i| self.block_index(fb.get_out(i)))
                .collect();
            successors.insert(
                index,
                match forced.get(&index) {
                    Some(&k) => vec![k],
                    None => outs,
                },
            );
        }
        // Blocks reached from the entry.
        let entry = self.block_index(blocks[0]);
        let mut reached = HashSet::new();
        let mut work = vec![entry];
        while let Some(b) = work.pop() {
            if reached.insert(b) {
                work.extend(successors.get(&b).cloned().unwrap_or_default());
            }
        }
        let mut order: Vec<i32> = blocks
            .iter()
            .map(|&b| self.block_index(b))
            .filter(|b| reached.contains(b))
            .collect();
        order.sort_unstable();
        if order.first() != Some(&entry) {
            order.retain(|&b| b != entry);
            order.insert(0, entry);
        }
        for &b in &order {
            let label = self.asm.label();
            self.labels.insert(b, label);
        }
        self.plan_constructors(&order, &by_block)?;
        self.find_stack_types(&order, &by_block)?;
        self.find_zeroings(&order, &by_block);
        self.find_struct_writes(&order, &by_block)?;
        if !self.struct_writes.is_empty() {
            let mut cw_used: HashSet<VarnodeId> = HashSet::new();
            for cw in self.struct_writes.values().flatten() {
                let mut tmp = Vec::new();
                self.coalesced_write_inputs(cw, &mut tmp);
                cw_used.extend(tmp);
            }
            for &b in &order {
                for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    if let Some(v) = f.op(o).get_out()
                        && self.space(v) != "stack"
                        && self.space(v) != "ram"
                        && !cw_used.contains(&v)
                        && !f.vn(v).descend().is_empty()
                        && f.vn(v)
                            .descend()
                            .iter()
                            .all(|u| self.struct_writes.contains_key(u))
                    {
                        self.coalesced_dead.insert(v);
                    }
                }
            }
        }
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = self.op(o);
                if let Some((object, class)) = self.type_test(op)?
                    && let Some(h) = self.key(object)
                {
                    let tests = self.tests.entry(h).or_default();
                    if !tests.contains(&class) {
                        tests.push(class);
                    }
                }
            }
        }
        self.find_dead_args(&order, &by_block)?;
        // Variables kept on the stack, which code may read through their
        // address: every value given them is kept.
        let stack_highs: HashSet<u32> = self
            .members
            .iter()
            .filter(|(_, ms)| ms.iter().any(|&m| self.space(m) == "stack"))
            .map(|(&h, _)| h)
            .collect();
        // What the kept effects read, transitively.
        let mut work: Vec<VarnodeId> = Vec::new();
        for &b in &order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if self.dropped.contains(&o) {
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
                    OpCode::Callind if matches!(self.delegate_invoke(o), Ok(Some(_))) => {
                        if let Ok(Some((d, _, _, args))) = self.delegate_invoke(o) {
                            work.push(d);
                            work.extend(args);
                        }
                    }
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Callind {
                            work.push(op.get_in(0));
                        }
                        // A managed method's last input is its MethodInfo,
                        // which the IL call does not pass: whatever the
                        // register held then is not read.
                        let end = if op.code() == OpCode::Call
                            && op.num_input() > 1
                            && matches!(self.callee(op), Ok(Some(_)))
                        {
                            op.num_input() - 1
                        } else {
                            op.num_input()
                        };
                        work.extend(
                            (1..end)
                                .filter(|&i| !self.dead_args.contains(&(o, i)))
                                .map(|i| op.get_in(i)),
                        )
                    }
                    OpCode::Cbranch if !forced.contains_key(&b) => work.push(op.get_in(1)),
                    // A store into a stack slot right before a call, which
                    // Ghidra folds into the call's effect on the slot: the
                    // slot may be read through its address.
                    OpCode::Indirect if self.folded_stack_store(op) => work.push(op.get_in(0)),
                    _ => {}
                }
            }
        }
        while let Some(v) = work.pop() {
            let Some(h) = self.key(v) else { continue };
            if f.vn(v).is_constant() || !self.needed.insert(h) {
                continue;
            }
            let mut members = self.members.get(&h).cloned().unwrap_or_default();
            members.push(v);
            for m in members {
                if let Some(op) = self.def(m)
                    && !matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Indirect)
                {
                    // A type test reads only the object.
                    if let Ok(Some((object, _))) = self.type_test(op) {
                        work.push(object);
                        continue;
                    }
                    work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                }
            }
        }
        for (a, v) in init_from_arg {
            if self.key(v).is_some_and(|h| self.needed.contains(&h))
                && let Holder::Local(l) = self.holder_of(v)?
            {
                self.asm.ldarg(a);
                self.asm.stloc(l);
            }
        }
        let empty = Vec::new();
        for &b in &order {
            self.asm.place(self.labels[&b]);
            let ops = by_block.get(&b).unwrap_or(&empty).clone();
            let mut ended = false;
            for &o in &ops {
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
            }
            self.spill();
            if !ended {
                // Falls through to its single successor.
                match successors.get(&b).map(Vec::as_slice) {
                    Some([next]) => {
                        let label = self.labels[next];
                        self.asm.br(label);
                    }
                    _ => fail!("block {b} ends without a branch"),
                }
            }
        }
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
                            let holder = self.uninit_holder(x)?;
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
        let (code, _) = std::mem::take(&mut self.asm).finish()?;
        let locals = if self.locals.is_empty() {
            0
        } else {
            let blob = write::locals_blob(&self.locals);
            let at = self.e.builder.blob(&blob);
            self.e.builder.add(TableId::StandAloneSig, &[at]).0
        };
        Ok(Body {
            code,
            max_stack: (max_stack + 2).clamp(8, 0xffff) as u16,
            locals,
            init_locals: true,
            clauses: Vec::new(),
        })
    }

    /// Emits one op; true when it ended the block.
    pub(super) fn emit(
        &mut self,
        o: OpId,
        block: i32,
        successors: &HashMap<i32, Vec<i32>>,
        forced: bool,
    ) -> R<bool> {
        let op = self.op(o);
        self.current = Some(o);
        let out = op.get_out();
        let code = op.code();
        if self.dropped.contains(&o) {
            return Ok(false);
        }
        if let Some(cw) = self.struct_writes.get(&o).cloned() {
            if let Some(w) = cw {
                self.emit_coalesced_struct_write(w)?;
            }
            return Ok(false);
        }
        if let Some((ctor, args)) = self.base_plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            self.asm.ldarg(0);
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            self.widen_method(ctor)?;
            let token = self.e.method_ref(ctor, None);
            self.asm.call(token, false, args.len() as i32 + 1, false);
            return Ok(false);
        }
        if let Some((ctor, args)) = self.plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            let token = self.e.method_ref(ctor, None);
            self.asm.newobj(token, args.len() as i32);
            self.finish_newobj(op.get_in(1))?;
            return Ok(false);
        }
        // A stepping pointer starts or steps: its counter does.
        if let Some(v) = out {
            if let Some(&h) = self.induction_start.get(&v) {
                let c = self.counter(h);
                self.asm.ldc_i4(0);
                self.asm.stloc(c);
                return Ok(false);
            }
            if let Some(&h) = self.induction_step.get(&v) {
                let c = self.counter(h);
                self.asm.ldloc(c);
                self.asm.ldc_i4(1);
                self.asm.binary(0x58);
                self.asm.stloc(c);
                return Ok(false);
            }
        }
        // Values of skipped computations, and ones nothing reads, need no
        // code.
        if let Some(v) = out
            && !matches!(code, OpCode::Call | OpCode::Callind | OpCode::Store)
        {
            if self.space(v) == "ram" {
                return Ok(false);
            }
            // A stack slot may be read through its address, which the
            // varnodes do not show: its writes stay. Otherwise a value no
            // op reads, or whose variable nothing needs, is dead.
            if self.space(v) != "stack"
                && (self.coalesced_dead.contains(&v)
                    || self.f.vn(v).descend().is_empty()
                    || self.key(v).is_none_or(|h| !self.needed.contains(&h)))
            {
                return Ok(false);
            }
            // The bytes of a struct kept on the stack: its fields.
            if self.space(v) == "stack" && self.struct_slot_at(self.f.vn(v).get_offset()).is_some()
            {
                if self.is_stack_self_view(op) {
                    return Ok(false);
                }
                if let Some(&zeroing) = self.current.and_then(|c| self.zeroings.get(&c)) {
                    if let Some(start) = zeroing {
                        self.zero_slot(start)?;
                    }
                    return Ok(false);
                }
                match code {
                    OpCode::Indirect if self.folded_stack_store(op) => {
                        self.store_slot_fields(v, op)?
                    }
                    OpCode::Indirect | OpCode::Multiequal => {}
                    _ => self.store_slot_fields(v, op)?,
                }
                return Ok(false);
            }
            match self.sem(v)? {
                Sem::Value => {}
                Sem::Usage(Usage::String(index)) => {
                    if self.space(v) == "stack"
                        && code != OpCode::Multiequal
                        && (code != OpCode::Indirect || self.folded_stack_store(op))
                    {
                        let text = self
                            .rt
                            .metadata
                            .string_literal(index)
                            .ok_or("string literal")?
                            .to_string();
                        let token = self.e.builder.user_string(&text);
                        let slot = self.f.vn(v).get_offset();
                        let local = self.stack_local(slot, Some(&Ty::Primitive(kind::STRING)))?;
                        self.asm.ldstr(token);
                        self.asm.stloc(local);
                    } else {
                        self.emit_merged_string(v, index)?;
                    }
                    return Ok(false);
                }
                Sem::UsageAddr(at) => {
                    if let Some(Usage::String(index)) = self.rt.usage(at)
                        && self.feeds_string_addr(v)?
                    {
                        let text = self
                            .rt
                            .metadata
                            .string_literal(index)
                            .ok_or("string literal")?
                            .to_string();
                        let token = self.e.builder.user_string(&text);
                        self.asm.ldstr(token);
                        self.store_direct(v)?;
                    }
                    return Ok(false);
                }
                Sem::Statics(_) | Sem::Addr(_) => {
                    if self.feeds_string_addr(v)?
                        && let Some(p) = self.place_of(v)?
                    {
                        self.load_place(&p)?;
                        self.store_direct(v)?;
                    }
                    return Ok(false);
                }
                Sem::StringAddr => {
                    if code == OpCode::Load
                        && let Some(RodataTable::Strings { index, literals }) =
                            self.rodata_table(op)
                    {
                        self.emit_rodata_strings(v, index, &literals)?;
                    } else if matches!(code, OpCode::Copy | OpCode::Cast)
                        && self.key(v) != self.key(op.get_in(0))
                    {
                        match self.slot_of(op.get_in(0))? {
                            Holder::Arg(a) => self.asm.ldarg(a),
                            Holder::Local(l) => self.asm.ldloc(l),
                        }
                        self.store_direct(v)?;
                    }
                    return Ok(false);
                }
                Sem::Uninit(_) => {
                    let holder = self.uninit_holder(v)?;
                    if self.constructed.contains(&holder) {
                        if matches!(code, OpCode::Copy | OpCode::Cast)
                            && self.key(v) != self.key(holder)
                        {
                            if let Holder::Local(l) = self.holder_of(v)?
                                && let Some(t) = self.local_types.get(&l).cloned()
                                && self.is_struct(&t)
                            {
                                self.build_struct(holder, &t)?;
                                self.asm.stloc(l);
                            } else {
                                self.load(holder, None)?;
                                self.store_direct(v)?;
                            }
                            self.written_uninits.insert(v);
                        } else if code == OpCode::Indirect {
                            if self.folded_stack_store(op) && self.key(v) != self.key(op.get_in(0))
                            {
                                let slot = self.f.vn(v).get_offset();
                                let want = self.ty(v)?;
                                let local = self.stack_local(slot, want.as_ref())?;
                                self.load(holder, want.as_ref())?;
                                self.asm.stloc(local);
                                self.written_uninits.insert(v);
                            } else if self.key(v) == self.key(op.get_in(0))
                                && self.written_uninits.contains(&op.get_in(0))
                            {
                                self.written_uninits.insert(v);
                            }
                        } else if self.key(v) == self.key(holder) {
                            self.written_uninits.insert(v);
                        }
                    }
                    return Ok(false);
                }
                Sem::Mixed(msg) if self.space(v) == "stack" => fail!("{msg}"),
                // Read field by field where used; what it is made of is
                // kept as it is now.
                Sem::Packed => {
                    if self.space(v) == "stack"
                        && code != OpCode::Multiequal
                        && (code != OpCode::Indirect || self.folded_stack_store(op))
                    {
                        let src = if matches!(code, OpCode::Copy | OpCode::Cast | OpCode::Indirect)
                        {
                            op.get_in(0)
                        } else {
                            v
                        };
                        let slot = self.f.vn(v).get_offset();
                        let want = self.stack_types.get(&slot).cloned();
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.load(src, want.as_ref())?;
                        self.asm.stloc(local);
                        return Ok(false);
                    }
                    if self.is_needed(v) {
                        self.snapshot_inputs(op)?;
                        // A struct variable (a parameter, say) given new
                        // bytes.
                        if let Some(t) = self.struct_variable(v)? {
                            self.build_struct(v, &t)?;
                            self.store(v)?;
                        }
                    }
                    return Ok(false);
                }
                Sem::Wide(a) => {
                    if self.is_needed(v) {
                        self.copy_wide(v, &a)?;
                    }
                    return Ok(false);
                }
                _ => return Ok(false),
            }
        }
        match code {
            OpCode::Indirect if self.folded_stack_store(op) => {
                let v = out.unwrap();
                let value = op.get_in(0);
                if self.key(value) != self.key(v) {
                    let slot = self.f.vn(v).get_offset();
                    let want = self.ty(value)?;
                    let local = self.stack_local(slot, want.as_ref())?;
                    self.load(value, want.as_ref())?;
                    self.asm.stloc(local);
                }
            }
            OpCode::Indirect | OpCode::Multiequal => {}
            OpCode::Piece
                if out.is_some_and(|v| self.space(v) == "stack")
                    && self.emit_stack_piece(out.unwrap(), op)? => {}
            OpCode::Copy | OpCode::Cast => {
                let v = out.unwrap();
                let src = op.get_in(0);
                // A `ref` parameter is read where it is used.
                if self.byref_arg(src)?.is_some() {
                    return Ok(false);
                }
                if !self.f.vn(src).is_constant()
                    && self.key(src) == self.key(v)
                    && !self.f.vn(src).is_input()
                {
                    return Ok(false);
                }
                let want = match self.ty(v)? {
                    Some(t) => Some(t),
                    None => self.use_type(v, 0)?,
                };
                match want {
                    // A struct variable given the bytes of a struct.
                    Some(t)
                        if self.is_struct(&t) && self.struct_value(src)?.as_ref() != Some(&t) =>
                    {
                        self.build_struct(src, &t)?
                    }
                    _ => self.load(src, want.as_ref())?,
                }
                self.store(v)?;
            }
            OpCode::Load => {
                let v = out.unwrap();
                if self.sem(op.get_in(1))? == Sem::StringAddr {
                    match self.slot_of(op.get_in(1))? {
                        Holder::Arg(a) => self.asm.ldarg(a),
                        Holder::Local(l) => self.asm.ldloc(l),
                    }
                    self.store(v)?;
                    return Ok(false);
                }
                match self.place_of(op.get_in(1))? {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(v)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.asm.ldloc(local);
                    }
                    Some(p) => {
                        // The first field of a struct, loaded into the
                        // variable of that struct (one field the size of the
                        // struct): the struct.
                        let wanted = match self.holder_of(v)? {
                            Holder::Local(l) => self.local_types.get(&l).cloned(),
                            Holder::Arg(_) => None,
                        };
                        let whole = wanted.filter(|w| self.is_struct(w)).and_then(|w| {
                            let (outer, ty, at) = self.outermost_struct(&p)?;
                            (ty == w
                                && at == 0
                                && self.size_of(&w) == i64::from(self.f.vn(v).get_size()))
                            .then_some((outer, ty))
                        });
                        match whole {
                            Some((outer, ty)) => {
                                self.load_struct(&outer, &ty)?;
                                if let Holder::Local(l) = self.holder_of(v)? {
                                    self.asm.stloc(l);
                                    return Ok(false);
                                }
                            }
                            None => self.load_place(&p)?,
                        }
                    }
                    None => {
                        if let Some((idx, cases, ty)) = self.conditional_places(op.get_in(1))? {
                            self.emit_conditional_load(idx, &cases, &ty)?;
                        } else if let Some(RodataTable::Scalars {
                            index,
                            size,
                            values,
                        }) = self.rodata_table(op)
                        {
                            self.emit_rodata_scalars(v, index, size, &values)?;
                        } else if let Some(a) = self.addr_of(op.get_in(1))?
                            && let Some(ep) = self.place_at_any(a)?
                            && let Some(ety) = self.place_ty(&ep)
                            && self.is_empty_struct(&ety)
                        {
                            let local = self.fill(&ety, &[])?;
                            self.asm.ldloc(local);
                        } else {
                            fail!("a load from an address not understood");
                        }
                    }
                }
                self.store(v)?;
            }
            OpCode::Store => {
                let value = op.get_in(2);
                let place = self.place_of(op.get_in(1))?;
                // Several fields at once, or a struct's bytes.
                let wide = match &place {
                    Some(Place::Stack(_)) | None => false,
                    Some(p) => self
                        .place_ty(p)
                        .is_some_and(|t| i64::from(self.f.vn(value).get_size()) > self.size_of(&t)),
                };
                if wide || (place.is_some() && self.structy(value)?) {
                    let a = self
                        .addr_of(op.get_in(1))?
                        .ok_or("a store of several fields")?;
                    return self.store_fields(&a, value).map(|_| false);
                }
                match place {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(value)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        self.load(value, want.as_ref())?;
                        self.asm.stloc(local);
                    }
                    Some(p) => {
                        let store_size = i64::from(self.f.vn(value).get_size());
                        if let Some((outer, sty)) =
                            self.nonsettable_enclosing_struct(&p, store_size)
                        {
                            if self.is_zero(value) {
                                self.store_default(&outer, &sty)?;
                            } else {
                                self.store_place(&outer, |t| t.build_struct(value, &sty))?;
                            }
                        } else {
                            let ty = self.place_ty(&p);
                            self.store_place(&p, |t| t.load(value, ty.as_ref()))?;
                        }
                    }
                    None => {
                        let store_size = i64::from(self.f.vn(value).get_size());
                        if let Some((idx, cases, _)) = self.conditional_places(op.get_in(1))? {
                            self.emit_conditional_store(idx, &cases, value)?;
                            return Ok(false);
                        }
                        if let Some(a) = self.addr_of(op.get_in(1))? {
                            if let Some(ep) = self.place_at_any(a.clone())?
                                && let Some(ety) = self.place_ty(&ep)
                                && self.is_empty_struct(&ety)
                            {
                                self.store_default(&ep, &ety)?;
                                return Ok(false);
                            }
                            if self.is_zero(value) && self.is_padding(&a, store_size)? {
                                return Ok(false);
                            }
                        }
                        fail!("a store to an address not understood")
                    }
                }
            }
            OpCode::Call => return self.call(op).map(|_| false),
            OpCode::Callind => return self.call_indirect(op).map(|_| false),
            OpCode::Branch => {
                let next = successors
                    .get(&block)
                    .and_then(|s| s.first())
                    .ok_or("branch")?;
                let label = self.labels[next];
                self.asm.br(label);
                return Ok(true);
            }
            OpCode::Cbranch => {
                let outs = successors.get(&block).cloned().unwrap_or_default();
                if forced || outs.len() == 1 {
                    let label = self.labels[&outs[0]];
                    self.asm.br(label);
                    return Ok(true);
                }
                let (false_out, true_out) = (outs[0], outs[1]);
                self.condition(op.get_in(1))?;
                let (t, fl) = (self.labels[&true_out], self.labels[&false_out]);
                if op.is_boolean_flip() {
                    self.asm.brfalse(t);
                } else {
                    self.asm.brtrue(t);
                }
                self.asm.br(fl);
                return Ok(true);
            }
            OpCode::Branchind => {
                self.emit_branchind(o, block, successors, forced)?;
                return Ok(true);
            }
            OpCode::Return => {
                let ret = self.sig.ret.ty.clone();
                if self.returns_indirect() {
                    let l = self.result_local(&ret);
                    self.asm.ldloc(l);
                    self.asm.ret(true);
                } else if self.is_struct(&ret) && self.is_empty_struct(&ret) {
                    let l = self.fill(&ret, &[])?;
                    self.asm.ldloc(l);
                    self.asm.ret(true);
                } else if op.num_input() > 1 && self.is_struct(&ret) {
                    self.build_struct(op.get_in(1), &ret)?;
                    self.asm.ret(true);
                } else if op.num_input() > 1 {
                    self.load(op.get_in(1), Some(&ret))?;
                    self.asm.ret(true);
                } else {
                    self.asm.ret(false);
                }
                return Ok(true);
            }
            _ => self.arithmetic(op)?,
        }
        Ok(false)
    }

    pub(super) fn element_index(&mut self, index: Option<Index>, constant: i64) -> R<()> {
        match index {
            Some(Index::Counter(h)) => {
                let counter = self.counter(h);
                self.asm.ldloc(counter);
                if constant != 0 {
                    self.asm.ldc_i4(constant as i32);
                    self.asm.binary(0x58);
                }
            }
            Some(Index::Value(i)) => {
                self.load(i, Some(&Ty::Primitive(kind::I4)))?;
                if self.f.vn(i).get_size() == 8 {
                    self.asm.unary(0x69);
                }
                if constant != 0 {
                    self.asm.ldc_i4(constant as i32);
                    self.asm.binary(0x58);
                }
            }
            None => self.asm.ldc_i4(constant as i32),
        }
        Ok(())
    }

    /// Pushes a branch condition as 0 or 1.
    pub(super) fn condition(&mut self, v: VarnodeId) -> R<()> {
        self.load(v, Some(&Ty::Primitive(kind::BOOLEAN)))
    }

    /// The bool that `op`, an and with 1, keeps the low bit of (widened
    /// first or not): a value C# has as that bool. Only a bool whose
    /// variable keeps it (one assignment) is taken past the widening.
    pub(super) fn masked_bool(&mut self, op: &PcodeOp) -> R<Option<VarnodeId>> {
        if op.code() != OpCode::IntAnd {
            return Ok(None);
        }
        let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
        for (x, mask) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            if self.constant(mask) != Some(1) {
                continue;
            }
            if self.ty(x)? == bool_ty {
                return Ok(Some(x));
            }
            let mut inner = x;
            for _ in 0..4 {
                match self.def(inner) {
                    Some(d)
                        if matches!(d.code(), OpCode::IntZext | OpCode::Cast | OpCode::Copy) =>
                    {
                        inner = d.get_in(0)
                    }
                    _ => break,
                }
            }
            let single = self.f.vn(inner).is_input()
                || self
                    .key(inner)
                    .is_some_and(|h| self.members.get(&h).is_none_or(|m| m.len() == 1));
            if inner != x && single && self.ty(inner)? == bool_ty && self.sem(inner)? == Sem::Value
            {
                return Ok(Some(inner));
            }
        }
        Ok(None)
    }

    pub(super) fn arithmetic(&mut self, op: &PcodeOp) -> R<()> {
        let Some(v) = op.get_out() else {
            fail!("{:?} without an output", op.code())
        };
        if let Some(b) = self.masked_bool(op)? {
            self.load(b, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            return self.store(v);
        }
        if let Some((object, class)) = self.type_test(op)? {
            let ty = self.rt.registration.ty(class);
            self.load(object, Some(&Ty::Primitive(kind::OBJECT)))?;
            let token = self.e.type_def_or_ref(&ty);
            self.asm.isinst(token);
            self.asm.ldnull();
            // cgt.un: not null; ceq: null.
            self.asm
                .compare(if op.code() == OpCode::IntEqual { 3 } else { 1 });
            return self.store(v);
        }
        // Integer operations on a float's bits (a sign flip by xor, an
        // absolute value by and) have no C# form without reinterpreting.
        if matches!(
            op.code(),
            OpCode::IntAnd
                | OpCode::IntOr
                | OpCode::IntXor
                | OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::IntRight
                | OpCode::IntSright
                | OpCode::IntNegate
                | OpCode::Int2comp
        ) {
            for i in 0..op.num_input() {
                if self
                    .ty(op.get_in(i))?
                    .is_some_and(|t| matches!(t, Ty::Primitive(kind::R4 | kind::R8)))
                {
                    fail!("integer arithmetic on a float's bits");
                }
            }
        }
        // Only comparisons may take an object reference (with null or
        // another reference).
        if !matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
            for i in 0..op.num_input() {
                if self.ty(op.get_in(i))?.is_some_and(|t| is_ref(&t)) {
                    fail!("arithmetic on an object reference");
                }
            }
        }
        let size = self.f.vn(v).get_size();
        let a = op.get_in(0);
        let in_size = self.f.vn(a).get_size();
        // Operand type: what the inputs are, so `x == null` loads null.
        let operand = |t: &mut Self| -> R<Option<Ty>> {
            for i in 0..op.num_input() {
                // A struct of one field takes part as its field.
                if let Some(ty) = t.ty(op.get_in(i))?
                    && !t.is_struct(&ty)
                {
                    return Ok(Some(ty));
                }
            }
            Ok(None)
        };
        let binary = |t: &mut Self, il: u8| -> R<()> {
            let ty = operand(t)?;
            t.load(op.get_in(0), ty.as_ref())?;
            t.load(op.get_in(1), ty.as_ref())?;
            t.asm.binary(il);
            Ok(())
        };
        let compare = |t: &mut Self, il: u8, negate: bool, swap: bool| -> R<()> {
            let ty = operand(t)?;
            let (x, y) = if swap {
                (op.get_in(1), op.get_in(0))
            } else {
                (op.get_in(0), op.get_in(1))
            };
            // Comparing a type parameter against null (or another value of
            // the same type parameter): box to `object` so CIL `ceq` is valid
            // for both reference and value type instantiations (`(object)x == null`
            // is false for `int 0`, unlike comparing against `default(T)`).
            if matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal)
                && let Some(ref tp @ (Ty::Var(_) | Ty::MVar(_))) = ty
            {
                let token = t.e.type_def_or_ref(tp);
                for v in [x, y] {
                    if t.f.vn(v).is_constant() {
                        if t.f.vn(v).get_offset() != 0 {
                            fail!("a non-null constant of a type parameter");
                        }
                        t.asm.ldnull();
                    } else {
                        t.load(v, Some(tp))?;
                        t.asm.box_(token);
                    }
                }
            } else {
                t.load(x, ty.as_ref())?;
                t.load(y, ty.as_ref())?;
            }
            t.asm.compare(il);
            if negate {
                t.asm.ldc_i4(0);
                t.asm.compare(1);
            }
            Ok(())
        };
        match op.code() {
            OpCode::IntAdd | OpCode::FloatAdd => binary(self, 0x58)?,
            OpCode::IntSub | OpCode::FloatSub => binary(self, 0x59)?,
            OpCode::IntMult | OpCode::FloatMult => binary(self, 0x5a)?,
            OpCode::IntSdiv | OpCode::FloatDiv => binary(self, 0x5b)?,
            OpCode::IntDiv => binary(self, 0x5c)?,
            OpCode::IntSrem => binary(self, 0x5d)?,
            OpCode::IntRem => binary(self, 0x5e)?,
            OpCode::IntAnd | OpCode::BoolAnd => binary(self, 0x5f)?,
            OpCode::IntOr | OpCode::BoolOr => binary(self, 0x60)?,
            OpCode::IntXor | OpCode::BoolXor => binary(self, 0x61)?,
            OpCode::IntLeft | OpCode::IntRight | OpCode::IntSright => {
                self.load(op.get_in(0), None)?;
                self.load(op.get_in(1), Some(&Ty::Primitive(kind::I4)))?;
                if self.f.vn(op.get_in(1)).get_size() == 8 {
                    self.asm.unary(0x69);
                }
                self.asm.binary(match op.code() {
                    OpCode::IntLeft => 0x62,
                    OpCode::IntSright => 0x63,
                    _ => 0x64,
                });
            }
            OpCode::Int2comp | OpCode::FloatNeg => {
                self.load(a, None)?;
                self.asm.unary(0x65);
            }
            OpCode::IntNegate => {
                self.load(a, None)?;
                self.asm.unary(0x66);
            }
            OpCode::BoolNegate => {
                self.load(a, None)?;
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntEqual | OpCode::FloatEqual => compare(self, 1, false, false)?,
            OpCode::IntNotequal | OpCode::FloatNotequal => compare(self, 1, true, false)?,
            OpCode::IntSless => compare(self, 4, false, false)?,
            OpCode::IntLess => compare(self, 5, false, false)?,
            OpCode::FloatLess => compare(self, 4, false, false)?,
            OpCode::IntSlessequal => compare(self, 2, true, false)?,
            OpCode::IntLessequal => compare(self, 3, true, false)?,
            OpCode::FloatLessequal => compare(self, 3, true, false)?,
            OpCode::FloatNan => {
                self.load(a, None)?;
                self.load(a, None)?;
                self.asm.compare(1);
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
            OpCode::IntZext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0xd2, // conv.u1
                    (2, _) if size <= 4 => 0xd1, // conv.u2
                    (_, 8) => 0x6e,              // conv.u8
                    _ => 0x6d,                   // conv.u4
                });
            }
            OpCode::IntSext => {
                self.load(a, None)?;
                self.asm.unary(match (in_size, size) {
                    (1, _) if size <= 4 => 0x67, // conv.i1
                    (2, _) if size <= 4 => 0x68, // conv.i2
                    (_, 8) => 0x6a,              // conv.i8
                    _ => 0x69,                   // conv.i4
                });
            }
            OpCode::Subpiece => {
                let shift = self.constant(op.get_in(1)).unwrap_or(0);
                // Bytes of a stack variable that are a variable of their own
                // (an `out` argument's, say): that variable.
                if self.space(a) == "stack" {
                    let start = self.f.vn(a).get_offset();
                    let inner: Vec<u64> = self
                        .stack_types
                        .keys()
                        .copied()
                        .filter(|&k| {
                            k != start
                                && k.wrapping_sub(start) < u64::from(self.f.vn(a).get_size() as u32)
                        })
                        .collect();
                    if !inner.is_empty() {
                        let at = start.wrapping_add(shift);
                        let fits = self
                            .stack_types
                            .get(&at)
                            .is_some_and(|t| self.size_of(t) == i64::from(size));
                        if !fits {
                            fail!("part of a stack variable that holds several");
                        }
                        let ty = self.stack_types.get(&at).cloned();
                        let local = self.stack_local(at, ty.as_ref())?;
                        // Already in the variable the result goes to.
                        if matches!(self.holder_of(v)?, Holder::Local(l) if l == local) {
                            return Ok(());
                        }
                        self.asm.ldloc(local);
                        return self.store(v);
                    }
                }
                self.load(a, None)?;
                if shift != 0 {
                    self.asm.ldc_i4((shift * 8) as i32);
                    self.asm.binary(0x64);
                }
                self.asm.unary(match size {
                    1 => 0xd2,
                    2 => 0xd1,
                    4 => 0x69,
                    _ => 0x6a,
                });
            }
            OpCode::FloatInt2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatFloat2float => {
                self.load(a, None)?;
                self.asm.unary(if size == 4 { 0x6b } else { 0x6c });
            }
            OpCode::FloatTrunc => {
                match self
                    .rt
                    .arch
                    .float_op(self.rt.image, op.get_addr().get_offset())
                {
                    Some(FloatOp::FloatToFloat { kind, single }) => {
                        self.emit_float_round(a, in_size, kind, single)?;
                    }
                    Some(FloatOp::FloatToInt {
                        kind,
                        unsigned,
                        wide,
                    }) => {
                        if kind == FloatRoundKind::Trunc {
                            self.load(a, None)?;
                        } else {
                            self.emit_float_round(a, in_size, kind, false)?;
                        }
                        self.asm.unary(match (unsigned, wide) {
                            (false, false) => 0x69, // conv.i4
                            (false, true) => 0x6a,  // conv.i8
                            (true, false) => 0x6d,  // conv.u4
                            (true, true) => 0x6e,   // conv.u8
                        });
                    }
                    None => {
                        self.load(a, None)?;
                        self.asm.unary(if size == 8 { 0x6a } else { 0x69 });
                    }
                }
            }
            // `Math.Abs`, which only clears the sign as the code does.
            OpCode::FloatAbs => {
                let ty = Ty::Primitive(if size == 4 { kind::R4 } else { kind::R8 });
                let abs = self
                    .rt
                    .library_method("Math", "Abs", std::slice::from_ref(&ty))
                    .ok_or("Math.Abs")?;
                self.load(a, Some(&ty))?;
                let token = self.method_token(abs, None);
                self.asm.call(token, false, 1, true);
            }
            // `Math.Sqrt`: a single's square root is the double's rounded,
            // the double having more than twice its precision.
            OpCode::FloatSqrt => {
                let double = Ty::Primitive(kind::R8);
                let sqrt = self
                    .rt
                    .library_method("Math", "Sqrt", std::slice::from_ref(&double))
                    .ok_or("Math.Sqrt")?;
                self.load(
                    a,
                    Some(&Ty::Primitive(if size == 4 { kind::R4 } else { kind::R8 })),
                )?;
                if size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                let token = self.method_token(sqrt, None);
                self.asm.call(token, false, 1, true);
                if size == 4 {
                    self.asm.unary(0x6b); // conv.r4
                }
            }
            OpCode::FloatCeil => {
                self.emit_float_round(a, in_size, FloatRoundKind::Ceil, size == 4)?;
            }
            OpCode::FloatFloor => {
                self.emit_float_round(a, in_size, FloatRoundKind::Floor, size == 4)?;
            }
            OpCode::FloatRound => {
                self.emit_float_round(a, in_size, FloatRoundKind::NearestEven, size == 4)?;
            }
            OpCode::Callother => fail!("p-code Callother {}", self.userop(op)),
            other => fail!("p-code {other:?}"),
        }
        // Narrow results keep their width.
        if matches!(
            op.code(),
            OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntLeft
                | OpCode::Int2comp
                | OpCode::IntNegate
        ) {
            match size {
                1 => self.asm.unary(0xd2),
                2 => self.asm.unary(0xd1),
                _ => {}
            }
        }
        self.store(v)
    }

    /// Emits a floating-point round-to-integral operation for `a` (`in_size`
    /// bytes, 4 or 8), leaving a `float` (when `out_single`) or `double` on
    /// the IL evaluation stack.
    fn emit_float_round(
        &mut self,
        a: VarnodeId,
        in_size: i32,
        kind: FloatRoundKind,
        out_single: bool,
    ) -> R<()> {
        let in_ty = Ty::Primitive(if in_size == 4 { kind::R4 } else { kind::R8 });
        let double = Ty::Primitive(kind::R8);
        match kind {
            FloatRoundKind::Ceil | FloatRoundKind::Floor | FloatRoundKind::NearestEven => {
                let name = match kind {
                    FloatRoundKind::Ceil => "Ceiling",
                    FloatRoundKind::Floor => "Floor",
                    FloatRoundKind::NearestEven => "Round",
                    _ => unreachable!(),
                };
                let m = self
                    .rt
                    .library_method("Math", name, std::slice::from_ref(&double))
                    .ok_or(name)?;
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                let token = self.method_token(m, None);
                self.asm.call(token, false, 1, true);
            }
            FloatRoundKind::NearestAway => {
                let mid = self
                    .rt
                    .library_type("MidpointRounding")
                    .ok_or("MidpointRounding")?;
                let mid_ty = Ty::Def {
                    def: mid,
                    value_type: true,
                };
                let m = self
                    .rt
                    .library_method("Math", "Round", &[double, mid_ty])
                    .ok_or("Math.Round")?;
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                self.asm.ldc_i4(1); // MidpointRounding.AwayFromZero
                let token = self.method_token(m, None);
                self.asm.call(token, false, 2, true);
            }
            FloatRoundKind::Trunc => {
                self.load(a, Some(&in_ty))?;
                if in_size == 4 {
                    self.asm.unary(0x6c); // conv.r8
                }
                if let Some(m) =
                    self.rt
                        .library_method("Math", "Truncate", std::slice::from_ref(&double))
                {
                    let token = self.method_token(m, None);
                    self.asm.call(token, false, 1, true);
                } else {
                    let tmp = self.temp(&double);
                    self.asm.stloc(tmp);
                    self.asm.ldloc(tmp);
                    self.asm.ldloc(tmp);
                    self.asm.ldc_r8(1.0);
                    self.asm.binary(0x5d); // rem
                    self.asm.binary(0x59); // sub
                }
            }
        }
        if out_single {
            self.asm.unary(0x6b); // conv.r4
        }
        Ok(())
    }

    /// Emits `ldstr` into `v`'s variable when `v` (a string literal usage)
    /// feeds a `Multiequal` merge of the same high variable.
    pub(super) fn emit_merged_string(&mut self, v: VarnodeId, index: u32) -> R<()> {
        let h = self.key(v);
        let mut feeds_merge = false;
        let descends: Vec<OpId> = self.f.vn(v).descend().to_vec();
        for d in descends {
            let dop = self.f.op(d);
            if dop.code() == OpCode::Multiequal
                && let Some(m) = dop.get_out()
                && self.key(m) == h
                && self.sem(m)? == Sem::Value
            {
                feeds_merge = true;
                break;
            }
        }
        if feeds_merge {
            let text = self
                .rt
                .metadata
                .string_literal(index)
                .ok_or("string literal")?
                .to_string();
            let token = self.e.builder.user_string(&text);
            self.asm.ldstr(token);
            self.store_direct(v)?;
        }
        Ok(())
    }

    pub(super) fn feeds_string_addr(&mut self, v: VarnodeId) -> R<bool> {
        let h = self.key(v);
        let descends: Vec<OpId> = self.f.vn(v).descend().to_vec();
        for d in descends {
            let dop = self.f.op(d);
            if dop.code() == OpCode::Multiequal
                && let Some(m) = dop.get_out()
                && self.key(m) == h
                && self.sem(m)? == Sem::StringAddr
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn emit_rodata_strings(&mut self, v: VarnodeId, index: VarnodeId, literals: &[u32]) -> R<()> {
        let labels: Vec<usize> = (0..literals.len()).map(|_| self.asm.label()).collect();
        let end = self.asm.label();
        self.load(index, Some(&Ty::Primitive(kind::I4)))?;
        if self.f.vn(index).get_size() == 8 {
            self.asm.unary(0x69); // conv.i4
        }
        self.asm.switch(&labels);
        self.asm.ldnull();
        self.store_direct(v)?;
        self.asm.br(end);
        for (label, &str_idx) in labels.into_iter().zip(literals) {
            self.asm.place(label);
            let text = self
                .rt
                .metadata
                .string_literal(str_idx)
                .ok_or("string literal")?
                .to_string();
            let token = self.e.builder.user_string(&text);
            self.asm.ldstr(token);
            self.store_direct(v)?;
            self.asm.br(end);
        }
        self.asm.place(end);
        Ok(())
    }

    fn emit_rodata_scalars(
        &mut self,
        v: VarnodeId,
        index: VarnodeId,
        size: i32,
        values: &[u64],
    ) -> R<()> {
        let ty = self
            .ty(v)?
            .or_else(|| self.use_type(v, 0).ok().flatten())
            .unwrap_or_else(|| int_ty(size));
        let tmp = self.temp(&ty);
        let labels: Vec<usize> = (0..values.len()).map(|_| self.asm.label()).collect();
        let end = self.asm.label();
        self.load(index, Some(&Ty::Primitive(kind::I4)))?;
        if self.f.vn(index).get_size() == 8 {
            self.asm.unary(0x69); // conv.i4
        }
        self.asm.switch(&labels);
        self.push_scalar_const(0, size, &ty);
        self.asm.stloc(tmp);
        self.asm.br(end);
        for (label, &val) in labels.into_iter().zip(values) {
            self.asm.place(label);
            self.push_scalar_const(val, size, &ty);
            self.asm.stloc(tmp);
            self.asm.br(end);
        }
        self.asm.place(end);
        self.asm.ldloc(tmp);
        Ok(())
    }

    fn push_scalar_const(&mut self, val: u64, size: i32, ty: &Ty) {
        match ty {
            Ty::Primitive(kind::R4) => self.asm.ldc_r4(f32::from_bits(val as u32)),
            Ty::Primitive(kind::R8) => self.asm.ldc_r8(f64::from_bits(val)),
            Ty::Primitive(kind::I8 | kind::U8) => self.asm.ldc_i8(val as i64),
            Ty::Primitive(kind::I1) => self.asm.ldc_i4(val as i8 as i32),
            Ty::Primitive(kind::I2) => self.asm.ldc_i4(val as i16 as i32),
            _ if size == 8 => self.asm.ldc_i8(val as i64),
            _ => self.asm.ldc_i4(val as i32),
        }
    }

    fn emit_conditional_load(&mut self, idx: VarnodeId, cases: &[(i64, Place)], ty: &Ty) -> R<()> {
        let tmp = self.temp(ty);
        let end = self.asm.label();
        let wide = self.f.vn(idx).get_size() == 8;
        for (i, (off, place)) in cases.iter().enumerate() {
            if i + 1 < cases.len() {
                let next = self.asm.label();
                self.load(idx, None)?;
                if wide {
                    self.asm.ldc_i8(*off);
                } else {
                    self.asm.ldc_i4(*off as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brfalse(next);
                self.load_place(place)?;
                self.asm.stloc(tmp);
                self.asm.br(end);
                self.asm.place(next);
            } else {
                self.load_place(place)?;
                self.asm.stloc(tmp);
            }
        }
        self.asm.place(end);
        self.asm.ldloc(tmp);
        Ok(())
    }

    fn emit_conditional_store(
        &mut self,
        idx: VarnodeId,
        cases: &[(i64, Place)],
        value: VarnodeId,
    ) -> R<()> {
        let end = self.asm.label();
        let wide = self.f.vn(idx).get_size() == 8;
        for (i, (off, place)) in cases.iter().enumerate() {
            let pty = self.place_ty(place);
            if i + 1 < cases.len() {
                let next = self.asm.label();
                self.load(idx, None)?;
                if wide {
                    self.asm.ldc_i8(*off);
                } else {
                    self.asm.ldc_i4(*off as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brfalse(next);
                self.store_place(place, |t| t.load(value, pty.as_ref()))?;
                self.asm.br(end);
                self.asm.place(next);
            } else {
                self.store_place(place, |t| t.load(value, pty.as_ref()))?;
            }
        }
        self.asm.place(end);
        Ok(())
    }

    /// Handles `OpCode::Piece` writing to a combined stack varnode whose byte
    /// sub-ranges correspond to individual scalar `stack_types` locals (e.g.
    /// two adjacent `int` locals merged by Ghidra into one 8-byte stack slot).
    /// Returns `Ok(true)` if handled cleanly.
    fn emit_stack_piece(&mut self, out: VarnodeId, op: &PcodeOp) -> R<bool> {
        let start = self.f.vn(out).get_offset();
        let total = u64::from(self.f.vn(out).get_size() as u32);
        let mut pieces: Vec<(u64, i32, VarnodeId)> = Vec::new();
        let mut stack = vec![(start, op)];
        while let Some((base, pop)) = stack.pop() {
            let high = pop.get_in(0);
            let low = pop.get_in(1);
            let low_size = self.f.vn(low).get_size();
            let high_size = self.f.vn(high).get_size();
            let high_off = base.wrapping_add(low_size as u64);
            for (off, vn, sz) in [(base, low, low_size), (high_off, high, high_size)] {
                if let Some(dop) = self.def(vn)
                    && dop.code() == OpCode::Piece
                {
                    stack.push((off, dop));
                } else {
                    pieces.push((off, sz, vn));
                }
            }
        }
        // Check that every non-self-copy piece matches a typed scalar stack slot
        // (or is a constant 0 writing padding between scalar slots).
        let is_self_copy = |t: &Self, off: u64, sz: i32, vn: VarnodeId| -> bool {
            let rel = off.wrapping_sub(start);
            if t.space(vn) == "stack"
                && t.f.vn(vn).get_offset() == off
                && t.f.vn(vn).get_size() == sz
            {
                return true;
            }
            if let Some(dop) = t.def(vn)
                && dop.code() == OpCode::Subpiece
                && t.space(dop.get_in(0)) == "stack"
                && t.f.vn(dop.get_in(0)).get_offset() == start
                && t.constant(dop.get_in(1)) == Some(rel)
            {
                return true;
            }
            false
        };
        let mut writes: Vec<(u64, Ty, VarnodeId)> = Vec::new();
        for (off, sz, vn) in pieces {
            if is_self_copy(self, off, sz, vn) {
                continue;
            }
            if let Some(ty) = self.stack_types.get(&off).cloned()
                && self.size_of(&ty) == i64::from(sz)
            {
                writes.push((off, ty, vn));
            } else if self.is_zero(vn)
                && !self.stack_types.iter().any(|(&k, t)| {
                    let ks = self.size_of(t) as u64;
                    off < k.wrapping_add(ks) && k < off.wrapping_add(sz as u64)
                })
            {
                // Zeroing padding bytes next to a narrow scalar local.
                continue;
            } else {
                return Ok(false);
            }
        }
        // Also ensure at least one known scalar slot lies within [start, start+total).
        let has_slot = self
            .stack_types
            .keys()
            .any(|&k| k.wrapping_sub(start) < total);
        if !has_slot {
            return Ok(false);
        }
        for (off, ty, vn) in writes {
            let local = self.stack_local(off, Some(&ty))?;
            self.load(vn, Some(&ty))?;
            self.asm.stloc(local);
        }
        Ok(true)
    }

    pub(super) fn is_needed(&self, v: VarnodeId) -> bool {
        self.space(v) != "ram" && self.key(v).is_some_and(|h| self.needed.contains(&h))
    }

    fn is_signed_int(&self, ty: &Ty) -> bool {
        let prim = match ty {
            Ty::Primitive(k) => Some(*k),
            Ty::Def {
                def,
                value_type: true,
            } => self
                .rt
                .metadata
                .type_def(*def)
                .filter(|d| d.is_enum())
                .and_then(|d| match self.rt.registration.ty(d.element_type) {
                    Ty::Primitive(k) => Some(k),
                    _ => None,
                }),
            _ => None,
        };
        !matches!(
            prim,
            Some(kind::BOOLEAN | kind::U1 | kind::CHAR | kind::U2 | kind::U4 | kind::U8 | kind::U)
        )
    }

    fn emit_branchind(
        &mut self,
        o: OpId,
        block: i32,
        successors: &HashMap<i32, Vec<i32>>,
        forced: bool,
    ) -> R<()> {
        let outs = successors.get(&block).cloned().unwrap_or_default();
        if forced || outs.len() == 1 {
            let next = outs.first().ok_or("indirect branch")?;
            self.asm.br(self.labels[next]);
            return Ok(());
        }
        let op = self.op(o);
        let jt_id = self
            .f
            .find_jump_table(o)
            .ok_or("an indirect branch without a jump table")?;
        let jt = self.f.jump_table(jt_id);
        if !jt.is_recovered() || !jt.is_labelled() || jt.is_partial() {
            fail!("an incomplete jump table");
        }
        let parent = op.get_parent().ok_or("indirect branch block")?;
        let fb = self.f.block(parent);
        if fb.size_out() as usize != outs.len() {
            fail!("jump table edges do not match block successors");
        }
        let mut switch_var = op.get_in(0);
        let mut size = self.f.vn(switch_var).get_size();
        if !matches!(size, 1 | 2 | 4 | 8) {
            fail!("a jump table on an unsupported value size");
        }
        // Ghidra's sentinel for folded default guards (`jumptable::NO_LABEL`).
        const NO_LABEL: u64 = 0xBAD1ABE1BAD1ABE1;
        // Unwrap 8-byte zero/sign-extension of a 4-byte switch variable when
        // every case label fits in the 4-byte source range, so CIL `switch`
        // can dispatch directly on the 32-bit value.
        if size == 8 {
            let mut cur = switch_var;
            for _ in 0..4 {
                match self.def(cur) {
                    Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => {
                        cur = d.get_in(0);
                    }
                    Some(d)
                        if matches!(d.code(), OpCode::IntZext | OpCode::IntSext)
                            && self.f.vn(d.get_in(0)).get_size() == 4 =>
                    {
                        let zext = d.code() == OpCode::IntZext;
                        let fits = jt.block2addr.iter().all(|pair| {
                            let idx = pair.address_index;
                            if idx < 0 || (idx as usize) >= jt.label.len() {
                                return false;
                            }
                            let raw = jt.get_label_by_index(idx);
                            if raw == NO_LABEL {
                                return true;
                            }
                            if zext {
                                raw <= u64::from(u32::MAX)
                            } else {
                                (raw as i64) == i64::from(raw as i32)
                            }
                        });
                        if fits {
                            switch_var = d.get_in(0);
                            size = 4;
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        let var_ty = self.ty(switch_var)?;
        let want = var_ty
            .clone()
            .filter(|t| !is_ref(t) && !self.is_struct(t) && self.size_of(t) == i64::from(size))
            .unwrap_or_else(|| int_ty(size));
        let signed = self.is_signed_int(&want);
        let decode_label = |raw: u64| -> i64 {
            match size {
                1 => {
                    if signed {
                        raw as u8 as i8 as i64
                    } else {
                        raw as u8 as i64
                    }
                }
                2 => {
                    if signed {
                        raw as u16 as i16 as i64
                    } else {
                        raw as u16 as i64
                    }
                }
                4 => {
                    if signed {
                        raw as u32 as i32 as i64
                    } else {
                        raw as u32 as i64
                    }
                }
                _ => raw as i64,
            }
        };
        let mut default_block: Option<i32> = None;
        for pos in 0..fb.size_out() {
            if fb.is_default_branch(pos) {
                default_block = Some(outs[pos as usize]);
                break;
            }
        }
        if default_block.is_none() && jt.get_default_block() >= 0 {
            let d = jt.get_default_block() as usize;
            if d < outs.len() {
                default_block = Some(outs[d]);
            }
        }
        let mut cases: std::collections::BTreeMap<i64, i32> = std::collections::BTreeMap::new();
        let mut seen_pos: HashSet<i32> = HashSet::new();
        for pair in &jt.block2addr {
            let pos = pair.block_position;
            if pos < 0 || (pos as usize) >= outs.len() {
                fail!("jump table edge out of range");
            }
            seen_pos.insert(pos);
            let target = outs[pos as usize];
            let idx = pair.address_index;
            if idx < 0 || (idx as usize) >= jt.label.len() {
                fail!("jump table label out of range");
            }
            let raw = jt.get_label_by_index(idx);
            if raw == NO_LABEL {
                default_block.get_or_insert(target);
                continue;
            }
            let val = decode_label(raw);
            if let Some(&prev) = cases.get(&val)
                && prev != target
            {
                fail!("conflicting jump table case");
            }
            cases.insert(val, target);
        }
        if default_block.is_none() {
            let unlabelled: Vec<i32> = (0..fb.size_out())
                .filter(|p| !seen_pos.contains(p))
                .map(|p| outs[p as usize])
                .collect();
            if unlabelled.len() == 1 {
                default_block = Some(unlabelled[0]);
            } else if unlabelled.len() > 1 {
                fail!("a jump table with multiple unlabelled edges");
            }
        }
        if cases.is_empty() {
            let Some(def) = default_block else {
                fail!("an empty jump table");
            };
            self.asm.br(self.labels[&def]);
            return Ok(());
        }
        let default_target = default_block.unwrap_or_else(|| *cases.values().next().unwrap());
        let default_label = self.labels[&default_target];
        let (&min_val, _) = cases.iter().next().unwrap();
        let (&max_val, _) = cases.iter().next_back().unwrap();
        let span = (max_val as i128 - min_val as i128) as u128;
        let max_dense = (cases.len() as u128)
            .saturating_mul(4)
            .saturating_add(16)
            .min(4096);
        if size <= 4 && min_val >= 0 && (max_val as u128) <= max_dense {
            let len = (max_val as usize) + 1;
            let mut table = vec![default_label; len];
            for (&val, &target) in &cases {
                table[val as usize] = self.labels[&target];
            }
            self.load(switch_var, Some(&want))?;
            self.asm.switch(&table);
            self.asm.br(default_label);
        } else if size <= 4 && span <= max_dense {
            let len = (span as usize) + 1;
            let mut table = vec![default_label; len];
            for (&val, &target) in &cases {
                table[(val - min_val) as usize] = self.labels[&target];
            }
            self.load(switch_var, Some(&want))?;
            if min_val != 0 {
                self.asm.ldc_i4(min_val as i32);
                self.asm.binary(0x59); // sub
            }
            self.asm.switch(&table);
            self.asm.br(default_label);
        } else {
            let tmp = self.temp(&want);
            self.load(switch_var, Some(&want))?;
            self.asm.stloc(tmp);
            for (&val, &target) in &cases {
                if target == default_target {
                    continue;
                }
                self.asm.ldloc(tmp);
                if size == 8 {
                    self.asm.ldc_i8(val);
                } else {
                    self.asm.ldc_i4(val as i32);
                }
                self.asm.compare(1); // ceq
                self.asm.brtrue(self.labels[&target]);
            }
            self.asm.br(default_label);
        }
        Ok(())
    }
}
