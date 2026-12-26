//! Merged place addresses (`Multiequal` over compatible `Sem::Addr`s read
//! exclusively by `Load` with no intervening mutation or early exit).
//!
//! Clang routinely hoists field/element address computations across `if`/`else`
//! or `csel` chains and merges the pointers before a single shared `ldr` (e.g.
//! `cond ? obj.a : obj.b`, `cond ? arr[i] : this.fallback`, or 4 parallel
//! `csel`s selecting between two `Color` fields). Because an address may point
//! at an array element or nullable object guarded by the branch, each arm's
//! value is loaded on its incoming CFG edge into a dedicated local rather than
//! speculatively before the branch.

use super::*;

/// Where an edge-emitted `PlaceAddr` load gets its value on an incoming CFG
/// edge into a merged address `Multiequal`.
#[derive(Clone, Debug)]
pub(super) enum EdgePlaceSource {
    /// Load a scalar/reference place via `load_place`.
    Place(Place),
    /// Load a whole struct value via `load_struct`.
    WholeStruct(Place, Ty),
    /// Load a string literal via `ldstr`.
    StringLiteral(u32),
    /// Copy from an upstream `PlaceAddr` `Multiequal`'s local.
    MergedVar(VarnodeId),
}

impl EdgePlaceSource {
    pub(super) fn varnodes(&self) -> Vec<VarnodeId> {
        let mut out = Vec::new();
        match self {
            EdgePlaceSource::Place(p) | EdgePlaceSource::WholeStruct(p, _) => {
                collect_place_varnodes(p, &mut out);
            }
            EdgePlaceSource::StringLiteral(_) => {}
            EdgePlaceSource::MergedVar(v) => out.push(*v),
        }
        out
    }
}

/// One merged-address load scheduled on a CFG edge `(src_block, dst_block)`.
#[derive(Clone, Debug)]
pub(super) struct EdgePlaceLoad {
    pub target: VarnodeId,
    pub source: EdgePlaceSource,
}

fn collect_place_varnodes(p: &Place, out: &mut Vec<VarnodeId>) {
    match p {
        Place::Field { object, .. } => out.push(*object),
        Place::Length(array) => out.push(*array),
        Place::Element { array, index, .. } => {
            out.push(*array);
            if let Some(Index::Value(i)) = index {
                out.push(*i);
            }
        }
        Place::Inner { outer, .. } => collect_place_varnodes(outer, out),
        Place::Value { v, .. } => out.push(*v),
        Place::Static { .. }
        | Place::Stack(_)
        | Place::Slot { .. }
        | Place::Pointee { .. }
        | Place::Local { .. }
        | Place::Result { .. } => {}
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn has_edge_place_loads(&self, src: i32) -> bool {
        self.edge_place_loads.keys().any(|&(s, _)| s == src)
    }

    /// Resolves a `Sem::PlaceAddr` varnode (through any `Copy`/`Cast`) to its
    /// dedicated IL local.
    pub(super) fn place_addr_local(&mut self, mut v: VarnodeId) -> R<u16> {
        for _ in 0..8 {
            if self.sem_overrides.contains_key(&v) {
                break;
            }
            if let Some(op) = self.def(v)
                && matches!(op.code(), OpCode::Copy | OpCode::Cast)
            {
                v = op.get_in(0);
            } else {
                break;
            }
        }
        let canon = self.place_addr_share.get(&v).copied().unwrap_or(v);
        if let Some(&l) = self.place_addr_locals.get(&canon) {
            return Ok(l);
        }
        let ty = match self.sem_overrides.get(&canon).cloned() {
            Some(Sem::PlaceAddr(t)) => t,
            _ => fail!("missing PlaceAddr type"),
        };
        let l = self.temp(&ty);
        self.place_addr_locals.insert(canon, l);
        Ok(l)
    }

    /// Emits all live `PlaceAddr` loads scheduled on the CFG edge `(src, dst)`.
    pub(super) fn emit_edge_place_loads(&mut self, src: i32, dst: i32) -> R<()> {
        let Some(entries) = self.edge_place_loads.get(&(src, dst)).cloned() else {
            return Ok(());
        };
        let mut active: Vec<(u16, EdgePlaceSource)> = Vec::new();
        for entry in entries {
            if !self.is_needed(entry.target) {
                continue;
            }
            let dst_local = self.place_addr_local(entry.target)?;
            if let EdgePlaceSource::MergedVar(u) = entry.source {
                let src_local = self.place_addr_local(u)?;
                if src_local == dst_local {
                    continue;
                }
            }
            active.push((dst_local, entry.source));
        }
        if active.is_empty() {
            return Ok(());
        }
        let written: HashSet<u16> = active.iter().map(|(l, _)| *l).collect();
        let has_overlap = active.iter().any(|(_, s)| {
            if let EdgePlaceSource::MergedVar(u) = s {
                self.place_addr_local(*u)
                    .is_ok_and(|sl| written.contains(&sl))
            } else {
                false
            }
        });
        if has_overlap {
            let mut staged: Vec<(u16, u16)> = Vec::new();
            for (dst_local, source) in active {
                let ty = self
                    .local_types
                    .get(&dst_local)
                    .cloned()
                    .ok_or("missing local type for PlaceAddr")?;
                self.emit_edge_place_source(&source, Some(&ty))?;
                let tmp = self.temp(&ty);
                self.asm.stloc(tmp);
                staged.push((dst_local, tmp));
            }
            for (dst_local, tmp) in staged {
                self.asm.ldloc(tmp);
                self.asm.stloc(dst_local);
            }
        } else {
            for (dst_local, source) in active {
                let ty = self.local_types.get(&dst_local).cloned();
                self.emit_edge_place_source(&source, ty.as_ref())?;
                self.asm.stloc(dst_local);
            }
        }
        Ok(())
    }

    fn emit_edge_place_source(&mut self, source: &EdgePlaceSource, want: Option<&Ty>) -> R<()> {
        match source {
            EdgePlaceSource::Place(Place::Stack(slot)) => {
                let local = self.stack_local(*slot, want)?;
                self.asm.ldloc(local);
            }
            EdgePlaceSource::Place(p) => self.load_place(p)?,
            EdgePlaceSource::WholeStruct(p, ty) => self.load_struct(p, ty)?,
            EdgePlaceSource::StringLiteral(idx) => {
                let text = self
                    .rt
                    .metadata
                    .string_literal(*idx)
                    .ok_or("string literal")?
                    .to_string();
                let token = self.e.user_string(&text);
                self.asm.ldstr(token);
            }
            EdgePlaceSource::MergedVar(u) => {
                let l = self.place_addr_local(*u)?;
                self.asm.ldloc(l);
            }
        }
        Ok(())
    }

    /// Detects `Multiequal`s (and acyclic chains of them, e.g. Clang `csel`
    /// over field/element addresses) that merge compatible place addresses and
    /// are only read by `Load` with no intervening mutation or early exit.
    /// Schedules each arm's load on its incoming CFG edge into a dedicated
    /// `Sem::PlaceAddr(Ty)` local so the `Load` reads it directly.
    pub(super) fn plan_merged_place_addrs(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty_ops: Vec<OpId> = Vec::new();
        let empty_blocks: Vec<i32> = Vec::new();
        let emitted: HashSet<i32> = order.iter().copied().collect();
        let mut active_ops: HashSet<OpId> = HashSet::default();
        let mut op_block: HashMap<OpId, i32> = HashMap::default();
        let mut preds_of: HashMap<i32, Vec<i32>> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if !self.dropped.contains(&o) {
                    active_ops.insert(o);
                    op_block.insert(o, b);
                }
            }
            for &s in successors.get(&b).unwrap_or(&empty_blocks) {
                if emitted.contains(&s) {
                    preds_of.entry(s).or_default().push(b);
                }
            }
        }

        // Phase A: collect `Sem::Mixed` `Multiequal` candidates.
        let mut candidates: HashMap<VarnodeId, (i32, OpId)> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(m) = op.get_out() else { continue };
                if matches!(self.space(m).as_str(), "ram" | "stack") {
                    continue;
                }
                if !matches!(self.sem(m), Ok(Sem::Mixed(_))) {
                    continue;
                }
                let Some(&bid) = by_index.get(&b) else {
                    continue;
                };
                let fb = self.f.block(bid);
                if fb.size_in() != op.num_input() {
                    continue;
                }
                let mut has_live = false;
                let mut has_eh_redirect = false;
                for i in 0..op.num_input() {
                    let pred = self.block_index(fb.get_in(i));
                    if emitted.contains(&pred)
                        && successors.get(&pred).is_some_and(|s| s.contains(&b))
                    {
                        has_live = true;
                        if self
                            .eh
                            .as_ref()
                            .is_some_and(|eh| eh.finally_redirects.contains_key(&(pred, b)))
                        {
                            has_eh_redirect = true;
                            break;
                        }
                    }
                }
                if has_live && !has_eh_redirect {
                    candidates.insert(m, (b, o));
                }
            }
        }
        if candidates.is_empty() {
            return Ok(());
        }

        // Prune candidates until every remaining candidate's forward closure
        // consists exclusively of acyclic `Copy`/`Cast`/remaining-candidates
        // ending in >= 1 `Load` of uniform byte size.
        struct SinkInfo {
            load_size: i64,
            /// Added to the merged address before every load, and the sums.
            delta: i64,
            sums: Vec<VarnodeId>,
            loads: Vec<(OpId, VarnodeId)>,
            direct_load: bool,
            downstream_merges: Vec<VarnodeId>,
        }
        let mut sink_info: HashMap<VarnodeId, SinkInfo> = HashMap::default();
        // What an op adds to the address `cur`, when a constant.
        let added = |t: &Self, uop: &PcodeOp, cur: VarnodeId| -> Option<i64> {
            if uop.get_in(0) != cur {
                return None;
            }
            let c = t.constant(uop.get_in(1))? as i64;
            match uop.code() {
                OpCode::IntAdd | OpCode::Ptrsub => Some(c),
                OpCode::Ptradd => Some(c.wrapping_mul(t.constant(uop.get_in(2))? as i64)),
                _ => None,
            }
        };
        loop {
            sink_info.clear();
            let mut to_remove: Vec<VarnodeId> = Vec::new();
            for &m in candidates.keys() {
                let mut visited: HashSet<(VarnodeId, bool)> = HashSet::default();
                let mut stack: Vec<(VarnodeId, bool, i64)> = vec![(m, true, 0)];
                let mut delta: Option<i64> = None;
                let mut sums: Vec<VarnodeId> = Vec::new();
                let mut loads: Vec<(OpId, VarnodeId)> = Vec::new();
                let mut load_size: Option<i64> = None;
                let mut direct_load = false;
                let mut downstream_merges: Vec<VarnodeId> = Vec::new();
                let mut ok = true;
                let mut saw_use = false;
                while let Some((cur, is_direct, sum)) = stack.pop() {
                    if !visited.insert((cur, is_direct)) {
                        continue;
                    }
                    for &u in self.f.vn(cur).descend() {
                        if !active_ops.contains(&u) {
                            continue;
                        }
                        saw_use = true;
                        let uop = self.op(u);
                        match uop.code() {
                            OpCode::Copy | OpCode::Cast => {
                                let Some(out) = uop.get_out() else {
                                    ok = false;
                                    break;
                                };
                                if matches!(self.space(out).as_str(), "ram" | "stack") {
                                    ok = false;
                                    break;
                                }
                                if sum != 0 {
                                    sums.push(out);
                                }
                                stack.push((out, is_direct, sum));
                            }
                            OpCode::IntAdd | OpCode::Ptradd | OpCode::Ptrsub => {
                                let Some((out, c)) = uop.get_out().zip(added(self, &uop, cur))
                                else {
                                    ok = false;
                                    break;
                                };
                                if matches!(self.space(out).as_str(), "ram" | "stack") {
                                    ok = false;
                                    break;
                                }
                                sums.push(out);
                                stack.push((out, is_direct, sum + c));
                            }
                            OpCode::Multiequal => {
                                let Some(out) = uop.get_out() else {
                                    ok = false;
                                    break;
                                };
                                if out == m || sum != 0 || !candidates.contains_key(&out) {
                                    ok = false;
                                    break;
                                }
                                if is_direct && !downstream_merges.contains(&out) {
                                    downstream_merges.push(out);
                                }
                                stack.push((out, false, 0));
                            }
                            OpCode::Load => {
                                if uop.num_input() < 2 || uop.get_in(1) != cur {
                                    ok = false;
                                    break;
                                }
                                let Some(out) = uop.get_out() else {
                                    ok = false;
                                    break;
                                };
                                let sz = i64::from(self.f.vn(out).get_size());
                                match load_size {
                                    None => load_size = Some(sz),
                                    Some(prev) if prev == sz => {}
                                    Some(_) => {
                                        ok = false;
                                        break;
                                    }
                                }
                                if delta.is_some_and(|d| d != sum) {
                                    ok = false;
                                    break;
                                }
                                delta = Some(sum);
                                if is_direct {
                                    direct_load = true;
                                }
                                loads.push((u, out));
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                let delta = delta.unwrap_or(0);
                if delta != 0 && !downstream_merges.is_empty() {
                    ok = false;
                }
                if ok && saw_use && !loads.is_empty() {
                    sink_info.insert(
                        m,
                        SinkInfo {
                            load_size: load_size.unwrap(),
                            delta,
                            sums,
                            loads,
                            direct_load,
                            downstream_merges,
                        },
                    );
                } else {
                    to_remove.push(m);
                }
            }
            if to_remove.is_empty() {
                break;
            }
            for m in to_remove {
                candidates.remove(&m);
            }
        }
        if candidates.is_empty() {
            return Ok(());
        }

        // Phase B: resolve arms topologically (upstream merges before downstream).
        struct ResolvedMerge {
            block: i32,
            ty: Ty,
            is_whole_struct: bool,
            arms: Vec<(i32, EdgePlaceSource)>,
            leaf_addrs: Vec<Addr>,
            /// No arm's load can throw where it is made.
            non_trapping: bool,
            upstream: Vec<VarnodeId>,
        }
        let mut resolved: HashMap<VarnodeId, ResolvedMerge> = HashMap::default();
        let mut failed_resolve: HashSet<VarnodeId> = HashSet::default();
        let max_rounds = candidates.len().max(1);
        for _ in 0..max_rounds {
            let mut progress = false;
            let pending: Vec<VarnodeId> = candidates
                .keys()
                .copied()
                .filter(|m| !resolved.contains_key(m) && !failed_resolve.contains(m))
                .collect();
            if pending.is_empty() {
                break;
            }
            for m in pending {
                let (b, o) = candidates[&m];
                let op = self.op(o);
                let fb = self.f.block(by_index[&b]);
                let info = &sink_info[&m];

                // Deduplicate live incoming edges `(pred, input_vn)`.
                let mut edge_inputs: Vec<(i32, VarnodeId)> = Vec::new();
                let mut ambiguous = false;
                for i in 0..op.num_input() {
                    let pred = self.block_index(fb.get_in(i));
                    if !emitted.contains(&pred)
                        || !successors.get(&pred).is_some_and(|s| s.contains(&b))
                    {
                        continue;
                    }
                    let inp = op.get_in(i);
                    if let Some(&(_, prev_inp)) = edge_inputs.iter().find(|&&(p, _)| p == pred) {
                        if prev_inp != inp {
                            ambiguous = true;
                            break;
                        }
                    } else {
                        edge_inputs.push((pred, inp));
                    }
                }
                if ambiguous || edge_inputs.is_empty() {
                    failed_resolve.insert(m);
                    progress = true;
                    continue;
                }

                enum RawArm {
                    Merged(VarnodeId),
                    StringLit(u32),
                    Addr(Addr, Option<OpId>),
                }
                let mut raw_arms: Vec<(i32, RawArm)> = Vec::new();
                let mut wait_upstream = false;
                let mut bad = false;
                for &(pred, inp) in &edge_inputs {
                    let mut base_x = inp;
                    for _ in 0..8 {
                        if candidates.contains_key(&base_x) {
                            break;
                        }
                        if let Some(dop) = self.def(base_x)
                            && matches!(dop.code(), OpCode::Copy | OpCode::Cast)
                        {
                            base_x = dop.get_in(0);
                        } else {
                            break;
                        }
                    }
                    if candidates.contains_key(&base_x) {
                        // Its place would be read before the addition.
                        if info.delta != 0 {
                            bad = true;
                            break;
                        }
                        if failed_resolve.contains(&base_x) {
                            bad = true;
                            break;
                        }
                        if !resolved.contains_key(&base_x) {
                            wait_upstream = true;
                            break;
                        }
                        raw_arms.push((pred, RawArm::Merged(base_x)));
                        continue;
                    }
                    if let Ok(Sem::UsageAddr(at)) = self.sem(base_x)
                        && let Some(Usage::String(str_idx)) = self.rt.usage(at)
                    {
                        raw_arms.push((pred, RawArm::StringLit(str_idx)));
                        continue;
                    }
                    let def_op = self.f.vn(base_x).get_def();
                    let saved = self.current;
                    self.current = def_op;
                    let mut addr = self.addr_of(base_x).ok().flatten();
                    // An object itself, whose field is reached by what is
                    // added after the merge.
                    if addr.is_none() && info.delta != 0 {
                        addr = self.base_of(base_x).ok().flatten().map(|base| Addr {
                            base,
                            offset: 0,
                            index: None,
                        });
                    }
                    self.current = saved;
                    let Some(mut addr) = addr else {
                        bad = true;
                        break;
                    };
                    addr.offset += info.delta;
                    if !self.addr_stable_at_block_end(
                        &addr, def_op, pred, by_block, &op_block, &preds_of,
                    ) {
                        bad = true;
                        break;
                    }
                    raw_arms.push((pred, RawArm::Addr(addr, def_op)));
                }
                if wait_upstream {
                    continue;
                }
                if bad {
                    failed_resolve.insert(m);
                    progress = true;
                    continue;
                }

                let mut leaf_addrs: Vec<Addr> = Vec::new();
                let mut upstream: Vec<VarnodeId> = Vec::new();
                let mut has_string_lit = false;
                let mut non_trapping = true;
                for (pred, arm) in &raw_arms {
                    match arm {
                        RawArm::Merged(u) => {
                            if !upstream.contains(u) {
                                upstream.push(*u);
                            }
                            leaf_addrs.extend(resolved[u].leaf_addrs.iter().cloned());
                            non_trapping &= resolved[u].non_trapping;
                        }
                        RawArm::StringLit(_) => has_string_lit = true,
                        RawArm::Addr(a, _) => {
                            leaf_addrs.push(a.clone());
                            non_trapping &= self.addr_is_non_trapping(a)
                                || self.null_tested_on_edge(a, *pred, b, by_block, by_index);
                        }
                    }
                }

                // Try whole-struct resolution first when all arms name the same
                // struct of size `load_size`.
                let mut chosen: Option<(Ty, bool, Vec<(i32, EdgePlaceSource)>)> = None;
                let all_upstream_struct = !has_string_lit
                    && upstream.iter().all(|u| {
                        let rm = &resolved[u];
                        rm.is_whole_struct && self.size_of(&rm.ty) == info.load_size
                    });
                if all_upstream_struct {
                    let mut struct_ty: Option<Ty> = None;
                    let mut struct_arms: Vec<(i32, EdgePlaceSource)> = Vec::new();
                    let mut struct_ok = true;
                    let mut prefer_struct = false;
                    for (pred, arm) in &raw_arms {
                        match arm {
                            RawArm::Merged(u) => {
                                let t = resolved[u].ty.clone();
                                match &struct_ty {
                                    None => struct_ty = Some(t),
                                    Some(prev) if *prev == t => {}
                                    Some(_) => {
                                        struct_ok = false;
                                        break;
                                    }
                                }
                                struct_arms.push((*pred, EdgePlaceSource::MergedVar(*u)));
                            }
                            RawArm::Addr(a, def_op) => {
                                let saved = self.current;
                                self.current = *def_op;
                                let p_any = self.place_at_any(a.clone()).ok().flatten();
                                let p_scalar = self.place_at(a.clone()).ok().flatten();
                                self.current = saved;
                                let Some(p) = p_any else {
                                    struct_ok = false;
                                    break;
                                };
                                let Some(t) = self.place_ty(&p) else {
                                    struct_ok = false;
                                    break;
                                };
                                if !self.is_struct(&t)
                                    || self.is_empty_struct(&t)
                                    || self.size_of(&t) != info.load_size
                                {
                                    struct_ok = false;
                                    break;
                                }
                                match &struct_ty {
                                    None => struct_ty = Some(t.clone()),
                                    Some(prev) if *prev == t => {}
                                    Some(_) => {
                                        struct_ok = false;
                                        break;
                                    }
                                }
                                if self.struct_fields(&t).is_some_and(|(_, fs)| fs.len() > 1) {
                                    prefer_struct = true;
                                }
                                match p_scalar {
                                    None => prefer_struct = true,
                                    Some(
                                        Place::Field {
                                            owner,
                                            field,
                                            owner_ty,
                                            ..
                                        }
                                        | Place::Inner {
                                            owner,
                                            field,
                                            owner_ty,
                                            ..
                                        },
                                    ) if !self.field_visible(owner, field)
                                        && self
                                            .trivial_getter(owner, field, &owner_ty)
                                            .is_none() =>
                                    {
                                        prefer_struct = true;
                                    }
                                    _ => {}
                                }
                                struct_arms.push((*pred, EdgePlaceSource::WholeStruct(p, t)));
                            }
                            RawArm::StringLit(_) => {
                                struct_ok = false;
                                break;
                            }
                        }
                    }
                    if struct_ok && let Some(sty) = struct_ty {
                        if !prefer_struct {
                            for &(_, lv) in &info.loads {
                                if self.use_type(lv, 0).ok().flatten().as_ref() == Some(&sty) {
                                    prefer_struct = true;
                                    break;
                                }
                            }
                        }
                        if prefer_struct {
                            chosen = Some((sty, true, struct_arms));
                        }
                    }
                }

                // Otherwise resolve every arm as a scalar/reference place.
                if chosen.is_none() {
                    let mut common: Option<Ty> = None;
                    let mut scalar_arms: Vec<(i32, EdgePlaceSource)> = Vec::new();
                    let mut scalar_ok = true;
                    for (pred, arm) in &raw_arms {
                        let (ty_i, src) = match arm {
                            RawArm::Merged(u) => {
                                let rm = &resolved[u];
                                if rm.is_whole_struct {
                                    scalar_ok = false;
                                    break;
                                }
                                (rm.ty.clone(), EdgePlaceSource::MergedVar(*u))
                            }
                            RawArm::StringLit(idx) => (
                                Ty::Primitive(kind::STRING),
                                EdgePlaceSource::StringLiteral(*idx),
                            ),
                            RawArm::Addr(a, def_op) => {
                                let saved = self.current;
                                self.current = *def_op;
                                let p = self.place_at(a.clone()).ok().flatten();
                                self.current = saved;
                                let Some(p) = p else {
                                    scalar_ok = false;
                                    break;
                                };
                                let ty_opt = match &p {
                                    Place::Length(_) => Some(Ty::Primitive(kind::I4)),
                                    Place::Stack(slot) => self.stack_types.get(slot).cloned(),
                                    _ => self.place_ty(&p),
                                };
                                let Some(t) = ty_opt else {
                                    scalar_ok = false;
                                    break;
                                };
                                if self.is_struct(&t) {
                                    scalar_ok = false;
                                    break;
                                }
                                (t, EdgePlaceSource::Place(p))
                            }
                        };
                        common = match common {
                            None => Some(ty_i),
                            Some(prev) if prev == ty_i => Some(prev),
                            Some(prev) if is_ref(&prev) && is_ref(&ty_i) => {
                                Some(self.common_ref_type(&prev, &ty_i))
                            }
                            _ => {
                                scalar_ok = false;
                                break;
                            }
                        };
                        scalar_arms.push((*pred, src));
                    }
                    if scalar_ok && let Some(ty) = common {
                        let ty_size = self.size_of(&ty);
                        let size_ok = if info.load_size == ty_size {
                            true
                        } else if info.load_size > ty_size && ty_size > 0 {
                            let pad_len = info.load_size - ty_size;
                            let all_pad = !leaf_addrs.is_empty()
                                && leaf_addrs.iter().all(|a| {
                                    let pad = Addr {
                                        base: a.base.clone(),
                                        offset: a.offset.wrapping_add(ty_size),
                                        index: a.index,
                                    };
                                    self.is_padding(&pad, pad_len).ok() == Some(true)
                                });
                            all_pad
                                && info.loads.iter().all(|&(_, lv)| {
                                    self.padded_load_uses_only_low(lv, ty_size, &active_ops)
                                })
                        } else {
                            false
                        };
                        if size_ok {
                            chosen = Some((ty, false, scalar_arms));
                        }
                    }
                }

                if let Some((ty, is_whole_struct, arms)) = chosen {
                    resolved.insert(
                        m,
                        ResolvedMerge {
                            block: b,
                            ty,
                            is_whole_struct,
                            arms,
                            leaf_addrs,
                            non_trapping,
                            upstream,
                        },
                    );
                } else {
                    failed_resolve.insert(m);
                }
                progress = true;
            }
            if !progress {
                break;
            }
        }
        if resolved.is_empty() {
            return Ok(());
        }

        // Phase C: verify control-flow and memory stability between each
        // resolved merge's block and its terminal `Load`s; prune transitively.
        let mut non_trapping_loads: HashSet<OpId> = HashSet::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() == OpCode::Load
                    && op.num_input() >= 2
                    && let Ok(Some(a)) = self.addr_of(op.get_in(1))
                    && self.addr_is_non_trapping(&a)
                {
                    non_trapping_loads.insert(o);
                }
            }
        }
        let non_trapping_merges: HashSet<VarnodeId> = resolved
            .iter()
            .filter(|(_, rm)| rm.non_trapping)
            .map(|(&m, _)| m)
            .collect();
        loop {
            let all_loads: HashSet<OpId> = resolved
                .keys()
                .flat_map(|m| sink_info[m].loads.iter().map(|&(lo, _)| lo))
                .collect();
            let mut drop_set: Vec<VarnodeId> = Vec::new();
            for (&m, rm) in &resolved {
                if rm.upstream.iter().any(|u| !resolved.contains_key(u)) {
                    drop_set.push(m);
                    continue;
                }
                let info = &sink_info[&m];
                if info
                    .downstream_merges
                    .iter()
                    .any(|dm| !resolved.contains_key(dm))
                {
                    drop_set.push(m);
                    continue;
                }
                let my_loads: HashSet<OpId> = info.loads.iter().map(|&(lo, _)| lo).collect();
                let arms_non_trapping = non_trapping_merges.contains(&m);
                let mut visiting = HashSet::default();
                let mut verified = HashSet::default();
                if !self.paths_safe_to_loads(
                    rm.block,
                    &my_loads,
                    &all_loads,
                    &non_trapping_loads,
                    arms_non_trapping,
                    by_block,
                    successors,
                    &emitted,
                    &mut visiting,
                    &mut verified,
                ) {
                    drop_set.push(m);
                }
            }
            if drop_set.is_empty() {
                break;
            }
            for m in drop_set {
                resolved.remove(&m);
            }
        }
        if resolved.is_empty() {
            return Ok(());
        }

        // Phase D: share locals across single-consumer same-type merge chains,
        // install `Sem::PlaceAddr(ty)` overrides, and schedule edge loads.
        let mut parent_share: HashMap<VarnodeId, VarnodeId> = HashMap::default();
        for (&m, rm) in &resolved {
            let info = &sink_info[&m];
            if !info.direct_load
                && info.downstream_merges.len() == 1
                && let Some(dm) = info.downstream_merges.first().copied()
                && let Some(drm) = resolved.get(&dm)
                && drm.ty == rm.ty
            {
                parent_share.insert(m, dm);
            }
        }
        for &m in resolved.keys() {
            let mut root = m;
            while let Some(&next) = parent_share.get(&root) {
                root = next;
            }
            if root != m {
                self.place_addr_share.insert(m, root);
            }
        }
        let mut resolved_keys: Vec<VarnodeId> = resolved.keys().copied().collect();
        resolved_keys.sort_unstable_by_key(|v| v.0);
        for m in resolved_keys {
            let rm = &resolved[&m];
            self.sem_overrides.insert(m, Sem::PlaceAddr(rm.ty.clone()));
            let canon_m = self.place_addr_share.get(&m).copied().unwrap_or(m);
            for &sum in &sink_info[&m].sums {
                self.sem_overrides
                    .insert(sum, Sem::PlaceAddr(rm.ty.clone()));
                self.place_addr_share.insert(sum, canon_m);
            }
            for (pred, source) in &rm.arms {
                if let EdgePlaceSource::MergedVar(u) = source {
                    let canon_u = self.place_addr_share.get(u).copied().unwrap_or(*u);
                    if canon_u == canon_m {
                        continue;
                    }
                }
                self.edge_place_loads
                    .entry((*pred, rm.block))
                    .or_default()
                    .push(EdgePlaceLoad {
                        target: m,
                        source: source.clone(),
                    });
            }
        }
        self.sem_memo.clear();
        self.ty_memo.clear();
        Ok(())
    }

    /// Whether all varnodes (and induction counters) referenced by `addr` are
    /// guaranteed un-clobbered at the end of `pred`.
    fn addr_stable_at_block_end(
        &self,
        addr: &Addr,
        def_op: Option<OpId>,
        pred: i32,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        op_block: &HashMap<OpId, i32>,
        preds_of: &HashMap<i32, Vec<i32>>,
    ) -> bool {
        let mut vns: Vec<VarnodeId> = Vec::new();
        if let Base::Object(o) = addr.base {
            vns.push(o);
        }
        if let Some((Index::Value(i), _)) = addr.index {
            vns.push(i);
        }
        if let Some((Index::Counter(ch), _)) = addr.index {
            let Some(dop) = def_op else {
                return false;
            };
            if op_block.get(&dop) != Some(&pred) {
                return false;
            }
            if let Some(ops) = by_block.get(&pred)
                && let Some(pos) = ops.iter().position(|&x| x == dop)
            {
                for &after in &ops[pos + 1..] {
                    if let Some(out) = self.op(after).get_out()
                        && (self.induction_start.get(&out) == Some(&ch)
                            || self.induction_step.get(&out) == Some(&ch))
                    {
                        return false;
                    }
                }
            }
        }
        let empty_ops: Vec<OpId> = Vec::new();
        let empty_blocks: Vec<i32> = Vec::new();
        for u in vns {
            if self.f.vn(u).is_constant() {
                continue;
            }
            let Some(h) = self.key(u) else {
                return false;
            };
            let other_defs: Vec<(OpId, i32)> = self
                .members
                .get(&h)
                .map(|ms| {
                    ms.iter()
                        .filter(|&&w| w != u)
                        .filter_map(|&w| {
                            let wop = self.f.vn(w).get_def()?;
                            let &wb = op_block.get(&wop)?;
                            let op = self.op(wop);
                            if op.code() == OpCode::Multiequal
                                || (op.code() == OpCode::Indirect && !self.folded_stack_store(op))
                            {
                                return None;
                            }
                            Some((wop, wb))
                        })
                        .collect()
                })
                .unwrap_or_default();
            if other_defs.is_empty() {
                continue;
            }
            let u_def = self.f.vn(u).get_def();
            let u_block = u_def.and_then(|d| op_block.get(&d).copied());
            if u_block == Some(pred)
                && let Some(uop) = u_def
            {
                let ops = by_block.get(&pred).unwrap_or(&empty_ops);
                let Some(pos) = ops.iter().position(|&x| x == uop) else {
                    return false;
                };
                for &(wop, wb) in &other_defs {
                    if wb == pred && ops[pos + 1..].contains(&wop) {
                        return false;
                    }
                }
                continue;
            }
            // Walk backwards from `pred` stopping at `u_block` and ensure no
            // clobbering definition of `h` lies on any path between `u` and
            // the end of `pred`.
            let mut visited: HashSet<i32> = HashSet::default();
            let mut work: Vec<i32> = vec![pred];
            while let Some(cur) = work.pop() {
                if !visited.insert(cur) {
                    continue;
                }
                if Some(cur) == u_block
                    && let Some(uop) = u_def
                {
                    let ops = by_block.get(&cur).unwrap_or(&empty_ops);
                    let Some(pos) = ops.iter().position(|&x| x == uop) else {
                        return false;
                    };
                    for &(wop, wb) in &other_defs {
                        if wb == cur && ops[pos + 1..].contains(&wop) {
                            return false;
                        }
                    }
                    continue;
                }
                if other_defs.iter().any(|&(_, wb)| wb == cur) {
                    return false;
                }
                for &p in preds_of.get(&cur).unwrap_or(&empty_blocks) {
                    work.push(p);
                }
            }
        }
        true
    }

    /// Whether a wider-than-field `Load` output `lv` only feeds `Piece` or
    /// zero-offset `Subpiece` of width `ty_size` (so padding bytes are never
    /// observed).
    fn padded_load_uses_only_low(
        &self,
        lv: VarnodeId,
        ty_size: i64,
        active_ops: &HashSet<OpId>,
    ) -> bool {
        let mut visited: HashSet<VarnodeId> = HashSet::default();
        let mut stack: Vec<VarnodeId> = vec![lv];
        let mut saw_use = false;
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            for &u in self.f.vn(cur).descend() {
                if !active_ops.contains(&u) {
                    continue;
                }
                saw_use = true;
                let uop = self.op(u);
                match uop.code() {
                    OpCode::Copy | OpCode::Cast => {
                        let Some(out) = uop.get_out() else {
                            return false;
                        };
                        stack.push(out);
                    }
                    OpCode::Piece => {}
                    OpCode::Subpiece => {
                        let Some(out) = uop.get_out() else {
                            return false;
                        };
                        if self.constant(uop.get_in(1)) != Some(0)
                            || i64::from(self.f.vn(out).get_size()) != ty_size
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
        }
        saw_use
    }

    /// Whether `addr` is a field of an object tested against null on the way
    /// from block `pred` to `block`.
    fn null_tested_on_edge(
        &self,
        addr: &Addr,
        pred: i32,
        block: i32,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> bool {
        let (Base::Object(o), None) = (&addr.base, &addr.index) else {
            return false;
        };
        let Some(&at) = by_index.get(&pred) else {
            return false;
        };
        let fb = self.f.block(at);
        if fb.size_out() == 2
            && let Some(&last) = by_block.get(&pred).and_then(|ops| ops.last())
            && self.op(last).code() == OpCode::Cbranch
        {
            let to = |k| self.block_index(fb.get_out(k)) == block;
            if to(0) != to(1) && self.branch_excludes(last, to(1), *o, 0) {
                return true;
            }
        }
        self.dominating_excludes(at, *o, 0)
    }

    /// Whether loading from `addr` cannot throw `NullReferenceException` or
    /// `IndexOutOfRangeException`.
    fn addr_is_non_trapping(&mut self, addr: &Addr) -> bool {
        if addr.index.is_some() {
            return false;
        }
        match &addr.base {
            Base::Stack(_) | Base::Result | Base::Statics(_) => true,
            Base::ArgPointee(a) => self
                .sig
                .params
                .get(usize::from(*a))
                .is_some_and(|p| !p.ty.by_ref),
            Base::Object(o) => {
                !self.sig.is_static && self.input_arg(self.root(*o)).ok().flatten() == Some(0)
            }
            _ => false,
        }
    }

    /// Verifies that every CFG path from `cur` reaches a load in `my_loads`
    /// acyclically without executing any mutating, trapping, or exiting op.
    #[allow(clippy::too_many_arguments)]
    fn paths_safe_to_loads(
        &self,
        cur: i32,
        my_loads: &HashSet<OpId>,
        all_loads: &HashSet<OpId>,
        non_trapping_loads: &HashSet<OpId>,
        arms_non_trapping: bool,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        emitted: &HashSet<i32>,
        visiting: &mut HashSet<i32>,
        verified: &mut HashSet<i32>,
    ) -> bool {
        if verified.contains(&cur) {
            return true;
        }
        if !visiting.insert(cur) {
            return false;
        }
        let empty_ops: Vec<OpId> = Vec::new();
        let empty_blocks: Vec<i32> = Vec::new();
        let ops = by_block.get(&cur).unwrap_or(&empty_ops);
        let last_load_idx = ops.iter().rposition(|o| my_loads.contains(o));
        let scan = match last_load_idx {
            Some(idx) => &ops[..idx],
            None => &ops[..],
        };
        for &o in scan {
            if self.dropped.contains(&o) {
                continue;
            }
            let op = self.op(o);
            match op.code() {
                OpCode::Load
                    if all_loads.contains(&o)
                        || arms_non_trapping
                        || non_trapping_loads.contains(&o) => {}
                OpCode::Indirect if !self.folded_stack_store(op) => {}
                OpCode::Multiequal
                | OpCode::Copy
                | OpCode::Cast
                | OpCode::Ptradd
                | OpCode::Ptrsub
                | OpCode::Branch
                | OpCode::Cbranch
                | OpCode::Subpiece
                | OpCode::Piece
                | OpCode::IntZext
                | OpCode::IntSext
                | OpCode::IntAdd
                | OpCode::IntSub
                | OpCode::IntMult
                | OpCode::IntAnd
                | OpCode::IntOr
                | OpCode::IntXor
                | OpCode::IntLeft
                | OpCode::IntRight
                | OpCode::IntSright
                | OpCode::Int2comp
                | OpCode::IntNegate
                | OpCode::IntEqual
                | OpCode::IntNotequal
                | OpCode::IntLess
                | OpCode::IntLessequal
                | OpCode::IntSless
                | OpCode::IntSlessequal
                | OpCode::BoolNegate
                | OpCode::BoolAnd
                | OpCode::BoolOr
                | OpCode::BoolXor
                | OpCode::FloatEqual
                | OpCode::FloatNotequal
                | OpCode::FloatLess
                | OpCode::FloatLessequal
                | OpCode::FloatNan
                | OpCode::FloatAdd
                | OpCode::FloatSub
                | OpCode::FloatMult
                | OpCode::FloatDiv
                | OpCode::FloatNeg
                | OpCode::FloatAbs
                | OpCode::FloatSqrt
                | OpCode::FloatCeil
                | OpCode::FloatFloor
                | OpCode::FloatRound
                | OpCode::FloatInt2float
                | OpCode::FloatFloat2float
                | OpCode::FloatTrunc => {}
                _ => {
                    visiting.remove(&cur);
                    return false;
                }
            }
        }
        if last_load_idx.is_some() {
            visiting.remove(&cur);
            verified.insert(cur);
            return true;
        }
        let succs = successors.get(&cur).unwrap_or(&empty_blocks);
        if succs.is_empty() {
            visiting.remove(&cur);
            return false;
        }
        for &s in succs {
            if !emitted.contains(&s)
                || !self.paths_safe_to_loads(
                    s,
                    my_loads,
                    all_loads,
                    non_trapping_loads,
                    arms_non_trapping,
                    by_block,
                    successors,
                    emitted,
                    visiting,
                    verified,
                )
            {
                visiting.remove(&cur);
                return false;
            }
        }
        visiting.remove(&cur);
        verified.insert(cur);
        true
    }
}
