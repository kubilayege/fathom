//! Interface calls. The generated code finds an interface method's
//! `VirtualInvokeData` in the object's class inline: it walks the class's
//! interface offsets for the interface, and takes the vtable entry at the
//! offset found plus the method's slot; when the walk finds nothing it
//! asks the runtime (`GetInterfaceInvokeDataFromVTableSlowPath(object,
//! interface, slot)`). Both paths merge into the address the call loads
//! the method pointer and the MethodInfo from.
//!
//! The merge is [`Base::Interface`]; the walk's branches go straight to
//! the runtime's path, which gives the same answer, and the runtime call
//! itself is dropped: what is left is a call through the interface slot,
//! which IL makes with `callvirt` on the interface method.

use super::*;

impl Translator<'_, '_, '_, '_> {
    /// Finds interface dispatches: overrides the merged address's meaning
    /// and gives the walk's branches to force, by block index.
    pub(super) fn find_dispatches(
        &mut self,
        blocks: &[BlockId],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<HashMap<i32, i32>> {
        let mut forced = HashMap::default();
        for (&b, ops) in by_block {
            for &o in ops {
                let op = self.op(o);
                let Some((object, interface, slot)) = self.slow_path(op)? else {
                    continue;
                };
                let Some(out) = op.get_out() else { continue };
                // Through copies to the merge with the walk's result.
                let mut chain = vec![out];
                let mut merge = None;
                let mut at = out;
                for _ in 0..4 {
                    let uses: Vec<OpId> = self.f.vn(at).descend().to_vec();
                    let [u] = uses[..] else { break };
                    let use_op = self.op(u);
                    match use_op.code() {
                        OpCode::Copy | OpCode::Cast => {
                            let Some(next) = use_op.get_out() else { break };
                            chain.push(next);
                            at = next;
                        }
                        OpCode::Multiequal => {
                            merge = Some(u);
                            break;
                        }
                        _ => break,
                    }
                }
                // Without a merge the compiler gave each path its own copy
                // of the call and of all that follows (Apple clang's tail
                // duplication): the runtime's path is then complete.
                let (merged, inputs) = match merge {
                    Some(m) => {
                        let merge_op = self.op(m);
                        let Some(merged) = merge_op.get_out() else {
                            continue;
                        };
                        let inputs = (0..merge_op.num_input()).map(|i| merge_op.get_in(i));
                        (Some(merged), inputs.collect())
                    }
                    None if self.reads_invoke_data(at) => (None, Vec::new()),
                    None => continue,
                };
                // Every other input: a vtable entry of the same object's
                // class, at an offset the walk found.
                let mut found = true;
                for x in inputs {
                    if chain.contains(&x) {
                        continue;
                    }
                    let fits = match self.sem(x) {
                        Ok(Sem::Addr(Addr {
                            base: Base::Klass(k),
                            offset,
                            index: Some((_, 16)),
                        })) => {
                            // The slot may be added to the offset found
                            // before it is scaled: the runtime's answer is
                            // the one taken.
                            offset >= self.layout.vtable
                                && (offset - self.layout.vtable) % self.layout.vtable_entry == 0
                                && self.key(self.root(k)) == self.key(self.root(object))
                        }
                        _ => false,
                    };
                    if !fits {
                        found = false;
                    }
                }
                if !found {
                    continue;
                }
                let address = Sem::Addr(Addr {
                    base: Base::Interface {
                        object,
                        interface,
                        slot,
                    },
                    offset: 0,
                    index: None,
                });
                for v in chain.into_iter().chain(merged) {
                    self.sem_overrides.insert(v, address.clone());
                }
                self.dropped.insert(o);
                // The walk's branches that can go to the runtime's path go
                // there.
                for &blk in blocks {
                    let index = self.block_index(blk);
                    let fb = self.f.block(blk);
                    let outs: Vec<i32> = (0..fb.size_out())
                        .map(|i| self.block_index(fb.get_out(i)))
                        .collect();
                    if outs.len() != 2 || !outs.contains(&b) {
                        continue;
                    }
                    let Some(&last) = by_block.get(&index).and_then(|ops| ops.last()) else {
                        continue;
                    };
                    let branch = self.op(last);
                    if branch.code() == OpCode::Cbranch
                        && self.class_data(branch.get_in(1), &mut HashSet::default())
                    {
                        forced.insert(index, b);
                    }
                }
            }
        }
        Ok(forced)
    }

    /// Whether `v` is used only as a `VirtualInvokeData*`: its method
    /// pointer is read, and its MethodInfo at the next word.
    fn reads_invoke_data(&self, v: VarnodeId) -> bool {
        let uses = self.f.vn(v).descend();
        !uses.is_empty()
            && uses.iter().all(|&u| {
                let op = self.op(u);
                match op.code() {
                    OpCode::Load => op.get_in(1) == v,
                    OpCode::Ptradd | OpCode::Ptrsub | OpCode::IntAdd => {
                        op.get_in(0) == v
                            && op.get_out().is_some_and(|out| {
                                self.f
                                    .vn(out)
                                    .descend()
                                    .iter()
                                    .all(|&l| self.op(l).code() == OpCode::Load)
                            })
                    }
                    _ => false,
                }
            })
    }

    /// The (object, interface, slot) of a call of the runtime's interface
    /// lookup: unnamed code given an object, an interface class (from metadata
    /// or `MethodSpec->klass`) and a constant or `MethodSpec->slot` slot.
    fn slow_path(&mut self, op: &PcodeOp) -> R<Option<(VarnodeId, InterfaceRef, i64)>> {
        if op.code() != OpCode::Call || op.num_input() != 4 || op.get_out().is_none() {
            return Ok(None);
        }
        let target = self.target(op);
        let helper = self.rt.helper(target);
        if self.rt.methods.contains_key(&target)
            || self.rt.specs.contains_key(&target)
            || !matches!(helper, None | Some(Helper::InterfaceInvokeSlowPath))
        {
            return Ok(None);
        }
        let object = op.get_in(1);
        if !self.is_object(object)? {
            return Ok(None);
        }
        match self.sem(op.get_in(2))? {
            Sem::Usage(Usage::Class(interface)) => {
                let Some(slot) = self.constant(op.get_in(3)) else {
                    return Ok(None);
                };
                // Only an interface is looked up this way.
                let is_interface = self
                    .rt
                    .layouts
                    .def_of(&self.rt.registration.ty(interface))
                    .and_then(|d| self.rt.metadata.type_def(d))
                    .is_some_and(|d| d.flags & 0x20 != 0);
                Ok(is_interface.then_some((object, InterfaceRef::Type(interface), slot as i64)))
            }
            Sem::MethodClass(spec_idx) => {
                let Some(spec) = self.rt.registration.method_spec(spec_idx) else {
                    return Ok(None);
                };
                let Some(m) = self.rt.metadata.method(spec.method) else {
                    return Ok(None);
                };
                let owner = self
                    .e
                    .layout
                    .method_owner
                    .get(spec.method as usize)
                    .copied();
                let is_interface = owner
                    .and_then(|d| self.rt.metadata.type_def(d))
                    .is_some_and(|d| d.flags & 0x20 != 0);
                if !is_interface {
                    return Ok(None);
                }
                let slot_ok = matches!(self.sem(op.get_in(3))?, Sem::MethodSlot(s) if s == spec_idx)
                    || self.constant(op.get_in(3)) == Some(u64::from(m.slot));
                Ok(slot_ok.then_some((object, InterfaceRef::Spec(spec_idx), i64::from(m.slot))))
            }
            _ => Ok(None),
        }
    }

    /// Whether `v` comes only from class metadata (an object's class, the
    /// tables it points to, metadata usages) and constants: what the
    /// interface walk computes and branches on.
    fn class_data(&mut self, v: VarnodeId, seen: &mut HashSet<VarnodeId>) -> bool {
        if !seen.insert(v) || self.f.vn(v).is_constant() {
            return true;
        }
        if matches!(
            self.sem(v),
            Ok(Sem::Klass(_)
                | Sem::Usage(Usage::Class(_) | Usage::MethodSpec(_) | Usage::Method(_))
                | Sem::MethodClass(_)
                | Sem::MethodSlot(_)
                | Sem::ClassField { .. })
        ) {
            return true;
        }
        let Some(op) = self.def(v) else {
            return false;
        };
        match op.code() {
            OpCode::Load => {
                let ptr = op.get_in(1);
                match self.sem(ptr) {
                    Ok(Sem::Addr(Addr {
                        base: Base::Klass(_),
                        ..
                    })) => true,
                    _ => self.class_data(ptr, seen),
                }
            }
            OpCode::Copy
            | OpCode::Cast
            | OpCode::IntZext
            | OpCode::IntSext
            | OpCode::IntAdd
            | OpCode::IntSub
            | OpCode::IntMult
            | OpCode::IntLeft
            | OpCode::Ptradd
            | OpCode::Ptrsub
            | OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::IntLess
            | OpCode::IntSless
            | OpCode::IntLessequal
            | OpCode::IntSlessequal
            | OpCode::BoolNegate
            | OpCode::Multiequal => {
                (0..op.num_input()).all(|i| self.class_data(op.get_in(i), seen))
            }
            _ => false,
        }
    }
}
