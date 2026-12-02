//! The function as a whole: blocks and their branches, the ops' code, and
//! the conditions and arithmetic in it.

use super::parts::StructOf;
use super::tables::RodataTable;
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
        let mut by_block = crate::lift::dump::ops_by_block(f);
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
        let eh_detected = if !self.eh_sites.is_empty() {
            Some(self.detect_eh_edges(&blocks, &by_block, &by_index)?)
        } else {
            None
        };
        self.find_stack_types(&all_blocks, &by_block)?;
        let mut forced: HashMap<i32, i32> = self.find_dispatches(&blocks, &by_block)?;
        if let Some((ref eh_edges, _, _)) = eh_detected {
            for (&b, &(normal, _)) in eh_edges {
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
        let mut transferred_eh_seeds: HashMap<i32, i32> = HashMap::new();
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
                    if raise_block.is_some() || skip_to_keep {
                        forced.insert(index, keep);
                        if let Some(rb) = raise_block
                            && let Some((ref eh_edges, _, _)) = eh_detected
                            && let Some(&(_, lp)) = eh_edges.get(&rb)
                        {
                            // Keep the block that actually executes the
                            // null/bounds-checked CIL instruction inside the
                            // `try` region guarding `lp`.
                            transferred_eh_seeds.insert(keep, lp);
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
        // Blocks reached from the entry (or tree-ordered with EH regions).
        let entry = self.block_index(blocks[0]);
        let mut order: Vec<i32> =
            if let Some((eh_edges, eh_cbranch_ops, lp_begin_ops)) = eh_detected {
                let plan = self.plan_eh(
                    entry,
                    &blocks,
                    &mut by_block,
                    &by_index,
                    &mut successors,
                    eh_edges,
                    eh_cbranch_ops,
                    lp_begin_ops,
                    &transferred_eh_seeds,
                )?;
                let ord = plan.order.clone();
                self.dropped.extend(plan.dropped_ops.iter().copied());
                self.eh = Some(plan);
                self.sem_memo.clear();
                self.ty_memo.clear();
                ord
            } else {
                let mut reached = HashSet::new();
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
        let _ = &mut order;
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
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Callind {
                            let del = match self.delegate_invoke(o) {
                                Ok(res) => res,
                                Err(e) if e.starts_with("NEEDCALLPROTO:") => return Err(e),
                                Err(_) => None,
                            };
                            if let Some((d, invoke, dty, args)) = del {
                                work.push(d);
                                work.extend(args);
                                let class = match &dty {
                                    Ty::GenericInst { args, .. } => args.clone(),
                                    _ => Vec::new(),
                                };
                                if self.fixed_calls.contains(&op.get_addr().get_offset())
                                    && let Some(dm) = self.rt.metadata.method(invoke)
                                    && self.passes(&subst(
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
        // Pre-emission SSA copy propagation and single-use expression inlining.
        self.plan_inlines(&order, &by_block, &successors, &forced)?;
        // Pre-allocate region boundary labels when EH is active.
        let mut slot_start_labels: HashMap<eh::RegionSlot, usize> = HashMap::new();
        let mut slot_end_labels: HashMap<eh::RegionSlot, usize> = HashMap::new();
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
                self.asm.ldarg(a);
                self.asm.stloc(l);
            }
        }
        let empty = Vec::new();
        for (pos, &b) in order.iter().enumerate() {
            if let Some(slots) = self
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
                if ended {
                    break;
                }
            }
            self.spill();
            if !ended {
                // Falls through to its single successor.
                match successors.get(&b).map(Vec::as_slice) {
                    Some([next]) => {
                        self.emit_jump(b, *next);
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
        let (code, _, clauses) = std::mem::take(&mut self.asm).finish()?;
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
            clauses,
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
        if self.dropped.contains(&o) || self.inline_skip.contains(&o) {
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
                            if self.uninit_copy_needs_store(v)? {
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
                            }
                            self.written_uninits.insert(v);
                        } else if code == OpCode::Indirect {
                            if self.folded_stack_store(op) {
                                let slot = self.f.vn(v).get_offset();
                                let want = self.ty(v)?;
                                let local = self.stack_local(slot, want.as_ref())?;
                                if self.holder_of(holder).ok() != Some(Holder::Local(local)) {
                                    self.load(holder, want.as_ref())?;
                                    self.asm.stloc(local);
                                }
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
                        let self_struct = want.as_ref().is_some_and(|w| {
                            self.is_struct(w)
                                && matches!(
                                    self.struct_of(src, w),
                                    Ok(StructOf::At(Place::Local { local: l, .. })) if l == local
                                )
                        });
                        if !self_struct {
                            self.load(src, want.as_ref())?;
                            self.asm.stloc(local);
                        }
                        return Ok(false);
                    }
                    if self.is_needed(v) {
                        self.snapshot_inputs(op)?;
                        // A struct variable (a parameter, say) given new
                        // bytes.
                        if let Some(t) = self.struct_variable(v)? {
                            let target = self.holder_of(v)?;
                            let self_copy = match self.struct_of(v, &t)? {
                                StructOf::At(Place::Local { local, .. }) => {
                                    target == Holder::Local(local)
                                }
                                StructOf::At(Place::Pointee { arg, .. }) => {
                                    target == Holder::Arg(arg)
                                }
                                _ => false,
                            };
                            if !self_copy {
                                self.build_struct(v, &t)?;
                                self.store(v)?;
                            }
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
                let slot = self.f.vn(v).get_offset();
                let want = self.ty(value)?;
                let local = self.stack_local(slot, want.as_ref())?;
                if self.holder_of(value).ok() != Some(Holder::Local(local)) {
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
                let src = self.resolve_alias(op.get_in(0));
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
                if !self.f.vn(src).is_constant()
                    && !self.deferred_vn.contains_key(&src)
                    && self.sem(src)? == Sem::Value
                    && self.holder_of(src).ok() == self.holder_of(v).ok()
                    && self.holder_of(v).is_ok()
                {
                    return Ok(false);
                }
                match want {
                    // A struct variable given the bytes of a struct.
                    Some(t)
                        if self.is_struct(&t) && self.struct_value(src)?.as_ref() != Some(&t) =>
                    {
                        let target = self.holder_of(v)?;
                        let self_copy = match self.struct_of(src, &t)? {
                            StructOf::At(Place::Local { local, .. }) => {
                                target == Holder::Local(local)
                            }
                            StructOf::At(Place::Pointee { arg, .. }) => target == Holder::Arg(arg),
                            _ => false,
                        };
                        if self_copy {
                            return Ok(false);
                        }
                        self.build_struct(src, &t)?
                    }
                    _ => self.load(src, want.as_ref())?,
                }
                self.store(v)?;
            }
            OpCode::Load => {
                let v = out.unwrap();
                if let Some((ri, ai)) = self
                    .eh
                    .as_ref()
                    .and_then(|eh| eh.catch_ex_loads.get(&v).copied())
                {
                    if let Some(eh::HandlerKind::Catches(arms)) =
                        self.eh.as_ref().map(|eh| &eh.regions[ri].handler)
                        && let Some(l) = arms[ai].ex_local
                    {
                        self.asm.ldloc(l);
                        self.store(v)?;
                    }
                    return Ok(false);
                }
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
            OpCode::Call => {
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.rethrow_calls.contains(&o))
                {
                    self.asm.rethrow();
                    return Ok(true);
                }
                let is_raise = matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::Raise | Helper::RaiseNamed(_))
                );
                self.call(op)?;
                return Ok(is_raise);
            }
            OpCode::Callind => return self.call_indirect(op).map(|_| false),
            OpCode::Branch => {
                let next = *successors
                    .get(&block)
                    .and_then(|s| s.first())
                    .ok_or("branch")?;
                self.emit_jump(block, next);
                return Ok(true);
            }
            OpCode::Cbranch => {
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.endfinally_ops.contains(&o))
                {
                    self.asm.endfinally();
                    return Ok(true);
                }
                let outs = successors.get(&block).cloned().unwrap_or_default();
                if forced || outs.len() == 1 {
                    self.emit_jump(block, outs[0]);
                    return Ok(true);
                }
                let (false_out, true_out) = (outs[0], outs[1]);
                let flip = self.emit_branch_condition(op.get_in(1), op.is_boolean_flip())?;
                let mut trampolines = Vec::new();
                let t = self.branch_label(block, true_out, &mut trampolines);
                if flip {
                    self.asm.brfalse(t);
                } else {
                    self.asm.brtrue(t);
                }
                self.emit_jump(block, false_out);
                self.emit_trampolines(&trampolines);
                return Ok(true);
            }
            OpCode::Branchind => {
                self.emit_branchind(o, block, successors, forced)?;
                return Ok(true);
            }
            OpCode::Return => {
                let in_eh = self.eh.as_ref().is_some_and(|eh| eh.in_region(block));
                if in_eh && op.get_halt_type() != 0 {
                    self.asm.ldnull();
                    self.asm.throw();
                    return Ok(true);
                }
                let ret = self.sig.ret.ty.clone();
                let has_val = if self.returns_indirect() {
                    let l = self.result_local(&ret);
                    self.asm.ldloc(l);
                    true
                } else if self.is_struct(&ret) && self.is_empty_struct(&ret) {
                    let l = self.fill(&ret, &[])?;
                    self.asm.ldloc(l);
                    true
                } else if op.num_input() > 1 && self.is_struct(&ret) {
                    self.build_struct(op.get_in(1), &ret)?;
                    true
                } else if op.num_input() > 1 {
                    self.load(op.get_in(1), Some(&ret))?;
                    true
                } else {
                    false
                };
                if in_eh {
                    let (ret_label, ret_local) =
                        match self.eh.as_ref().and_then(|eh| eh.ret_trampoline) {
                            Some(pair) => pair,
                            None => {
                                let lbl = self.asm.label();
                                let loc = has_val.then(|| self.temp(&ret));
                                if let Some(eh) = self.eh.as_mut() {
                                    eh.ret_trampoline = Some((lbl, loc));
                                }
                                (lbl, loc)
                            }
                        };
                    if let Some(l) = ret_local {
                        self.asm.stloc(l);
                    }
                    self.asm.leave(ret_label);
                } else {
                    self.asm.ret(has_val);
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

    pub(super) fn is_needed(&self, v: VarnodeId) -> bool {
        self.space(v) != "ram" && self.key(v).is_some_and(|h| self.needed.contains(&h))
    }
}
