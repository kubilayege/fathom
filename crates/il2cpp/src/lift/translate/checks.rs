//! Null checks IL2CPP makes that the C# does not need: a null check is
//! dropped when the code goes on to dereference the value before it does
//! anything else, so that the dereference fails where the check would. A
//! check the dereference does not cover (an effect runs first on some
//! path, or no path dereferences the value) is kept where the code makes
//! it: `if (x == null) throw new NullReferenceException();`.

use super::eh::{HandlerKind, TryRegion};
use super::*;

/// What one op does, for a null check of `x` in front of it.
enum Step {
    /// Reads or writes through `x`: fails where the check would.
    Deref,
    /// Throws `NullReferenceException` itself.
    Throws,
    /// Nothing C# can see.
    Nothing,
    /// An effect, a return, or another exception.
    Observable,
}

/// What becomes of a checked value's variable before the check is made.
enum Stepped {
    No,
    /// It holds this value then: the checked one plus a constant.
    By(VarnodeId, i64),
    Unknown,
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    fn same_value(&self, a: VarnodeId, b: VarnodeId) -> bool {
        let (ra, rb) = (self.root(a), self.root(b));
        ra == rb || self.key(ra).is_some_and(|k| Some(k) == self.key(rb))
    }

    /// Whether `v` is the checked value: `xs` is it and the merges that
    /// carry it on the way.
    fn is_x(&self, v: VarnodeId, xs: &[VarnodeId]) -> bool {
        xs.iter().any(|&x| self.same_value(v, x))
    }

    /// Whether `addr` is a field, element or length of the object `x`
    /// (past the object header).
    /// For a bounds check (`at` the index it checks: a value plus a
    /// constant), an element of the array `xs` that fails whenever the
    /// check does: at the same index, at a constant index no smaller than
    /// a constant one, or any element for index 0 (the array is empty).
    fn addr_in(
        &mut self,
        addr: VarnodeId,
        xs: &[VarnodeId],
        addrs: &[VarnodeId],
        at: Option<(VarnodeId, i64)>,
    ) -> bool {
        if self.is_x(addr, addrs) {
            return true;
        }
        let Ok(Some(Addr {
            base: Base::Object(o),
            offset,
            index,
        })) = self.address(addr)
        else {
            return false;
        };
        if !self.is_x(o, xs) {
            return false;
        }
        let header = self.layout.object_header;
        let arr_elems = self.layout.array_elements;
        let Some((at, adjust)) = at else {
            return offset >= header || index.is_some();
        };
        if offset < arr_elems && index.is_none() {
            return false;
        }
        let checked = self
            .constant(self.strip_ext(at))
            .map(|c| (c as i64).wrapping_add(adjust) as u64);
        if checked == Some(0) {
            return true;
        }
        match index {
            Some((Index::Value(i), scale)) if scale > 0 => {
                // The element's index: `i` plus what the offset adds past
                // the header (`a[i - 4]` is `a + (i << 3)`), the rest a
                // field of the element.
                let (i, added) = self.linear_index(i);
                let (at, checked) = self.linear_index(at);
                added + (offset - arr_elems).div_euclid(scale) == checked + adjust
                    && self.same_index(i, at, 4)
            }
            Some((Index::Value(_), _)) => false,
            Some((Index::Counter(_), _)) => false,
            None => {
                // A constant index: the element's, from its offset.
                let Ok(Some(Ty::SzArray(element))) = self.ty(o) else {
                    return false;
                };
                let size = self.element_size(&element);
                size > 0 && checked.is_some_and(|c| ((offset - arr_elems) / size) as u64 >= c)
            }
        }
    }

    /// Whether a load at `addr` that is not the checked access throws
    /// another exception first in the lift where the native code throws
    /// the check's: a field or element of an object whose own null check
    /// comes after the check on this path (`nulls`: a null object throws
    /// `NullReferenceException`), or an element of an array whose bounds
    /// check does (`bounds`), when the check throws the other exception.
    /// An object checked before it throws there natively as well.
    fn load_throws_first(
        &mut self,
        addr: VarnodeId,
        xs: &[VarnodeId],
        at: Option<(VarnodeId, i64)>,
        (nulls, bounds): (&[VarnodeId], &[VarnodeId]),
    ) -> R<bool> {
        let Some(Addr {
            base: Base::Object(o),
            offset,
            index,
        }) = self.address(addr)?
        else {
            return Ok(false);
        };
        if (offset < self.layout.object_header && index.is_none()) || self.is_x(o, xs) {
            return Ok(false);
        }
        Ok(match at {
            Some(_) => self.is_x(o, nulls),
            None => {
                let array = matches!(self.ty(o)?, Some(Ty::SzArray(_)));
                (index.is_some() || (array && offset >= self.layout.array_elements))
                    && self.is_x(o, bounds)
            }
        })
    }

    /// An index as a value plus a constant (`i - 4` as `i` and -4).
    fn linear_index(&self, mut v: VarnodeId) -> (VarnodeId, i64) {
        let mut added = 0i64;
        for _ in 0..8 {
            v = self.strip_ext(v);
            let Some(op) = self.def(v) else { break };
            let sign = match op.code() {
                OpCode::IntAdd => 1,
                OpCode::IntSub => -1,
                _ => break,
            };
            let constant = |t: &Self, x: VarnodeId| {
                t.constant(x).map(|c| {
                    let bits = 8 * t.f.vn(x).get_size().clamp(1, 8) as u32;
                    ((c << (64 - bits)) as i64) >> (64 - bits)
                })
            };
            if let Some(c) = constant(self, op.get_in(1)) {
                added = added.wrapping_add(sign * c);
                v = op.get_in(0);
            } else if sign == 1
                && let Some(c) = constant(self, op.get_in(0))
            {
                added = added.wrapping_add(c);
                v = op.get_in(1);
            } else {
                break;
            }
        }
        (self.strip_ext(v), added)
    }

    /// Whether two indices are the same: the same value, equal constants,
    /// or the same arithmetic of such (the lift may compute `i - 4` once
    /// for the check and again for the access), through the copies, casts,
    /// extensions and truncations an index goes through.
    fn same_index(&self, a: VarnodeId, b: VarnodeId, depth: u32) -> bool {
        let (a, b) = (self.strip_ext(a), self.strip_ext(b));
        if self.same_value(a, b) {
            return true;
        }
        let signed = |t: &Self, v: VarnodeId| {
            t.constant(v).map(|c| {
                let bits = 8 * t.f.vn(v).get_size().clamp(1, 8) as u32;
                ((c << (64 - bits)) as i64) >> (64 - bits)
            })
        };
        if let (Some(x), Some(y)) = (signed(self, a), signed(self, b)) {
            return x == y;
        }
        if depth == 0 {
            return false;
        }
        let (Some(da), Some(db)) = (self.def(a), self.def(b)) else {
            return false;
        };
        da.code() == db.code()
            && matches!(
                da.code(),
                OpCode::IntAdd
                    | OpCode::IntSub
                    | OpCode::IntMult
                    | OpCode::IntLeft
                    | OpCode::IntAnd
                    | OpCode::IntOr
                    | OpCode::IntXor
            )
            && da.num_input() == db.num_input()
            && (0..da.num_input()).all(|k| self.same_index(da.get_in(k), db.get_in(k), depth - 1))
    }

    /// `v` without the copies, casts, extensions and truncations an index
    /// goes through.
    fn strip_ext(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..8 {
            match self.def(v) {
                Some(op)
                    if matches!(
                        op.code(),
                        OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext
                    ) || (op.code() == OpCode::Subpiece
                        && self.constant(op.get_in(1)) == Some(0)) =>
                {
                    v = op.get_in(0);
                }
                _ => break,
            }
        }
        v
    }

    /// A bounds check's condition: `index` compared with `array.Length`, or
    /// the length with 0 for index 0 (`cbz`): (array, index, a constant to
    /// add to it). The index is what passes when it is below the length
    /// (`i < length`, `length <= i`); `length < c` and `c <= length` check
    /// index `c - 1`.
    pub(super) fn bounds_test(
        &mut self,
        cond: VarnodeId,
    ) -> R<Option<(VarnodeId, VarnodeId, i64)>> {
        let mut c = cond;
        for _ in 0..4 {
            match self.def(c) {
                Some(op) if matches!(op.code(), OpCode::BoolNegate | OpCode::Copy) => {
                    c = op.get_in(0);
                }
                _ => break,
            }
        }
        let Some(op) = self.def(c) else {
            return Ok(None);
        };
        let (zero, strict) = match op.code() {
            OpCode::IntLess | OpCode::IntSless => (false, true),
            OpCode::IntLessequal | OpCode::IntSlessequal => (false, false),
            OpCode::IntEqual | OpCode::IntNotequal => (true, false),
            _ => return Ok(None),
        };
        for (first, (len, at)) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))]
            .into_iter()
            .enumerate()
        {
            if zero && self.constant(at) != Some(0) {
                continue;
            }
            // `length < c` (the length first) and `c <= length` check c - 1.
            let adjust = if !zero && strict == (first == 0) {
                -1
            } else {
                0
            };
            if let Some(load) = self.def(self.strip_ext(len))
                && load.code() == OpCode::Load
                && let Some(Addr {
                    base: Base::Object(array),
                    offset,
                    index: None,
                }) = self.address(load.get_in(1))?
                && offset == self.layout.array_length
            {
                return Ok(Some((array, at, adjust)));
            }
        }
        Ok(None)
    }

    /// A bounds check in a form Ghidra or the compiler gives the comparison
    /// when it knows more of the length: (array, index, a constant to add).
    /// `length & !(2^k - 1) == 0` checks index `2^k - 1`; `length == i` index
    /// `i`, where the length is known to be no smaller; and the length may be
    /// one of several loads of it.
    pub(super) fn rewritten_bounds_test(
        &mut self,
        cond: VarnodeId,
    ) -> R<Option<(VarnodeId, VarnodeId, i64)>> {
        let mut c = cond;
        while let Some(op) = self.def(c)
            && matches!(op.code(), OpCode::BoolNegate | OpCode::Copy)
        {
            c = op.get_in(0);
        }
        let Some(op) = self.def(c) else {
            return Ok(None);
        };
        let strict = match op.code() {
            OpCode::IntEqual | OpCode::IntNotequal => {
                for (x, y) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
                    if self.constant(y) != Some(0) {
                        if let Some(array) = self.length_of(x, 0)? {
                            return Ok(Some((array, y, 0)));
                        }
                    } else if let Some(and) = self.def(self.strip_ext(x))
                        && and.code() == OpCode::IntAnd
                        && let Some(mask) = self.constant(and.get_in(1))
                        && let index = u64::from(!(mask as u32))
                        && (index + 1).is_power_of_two()
                        && let Some(array) = self.length_of(and.get_in(0), 0)?
                    {
                        let at = and.get_in(1);
                        let bits = 64 - 8 * self.f.vn(at).get_size().clamp(1, 8) as u32;
                        let mask = ((mask << bits) as i64) >> bits;
                        return Ok(Some((array, at, index as i64 - mask)));
                    }
                }
                return Ok(None);
            }
            OpCode::IntLess | OpCode::IntSless => true,
            OpCode::IntLessequal | OpCode::IntSlessequal => false,
            _ => return Ok(None),
        };
        for first in [true, false] {
            let (len, at) = (op.get_in(i32::from(!first)), op.get_in(i32::from(first)));
            if let Some(array) = self.length_of(len, 0)? {
                return Ok(Some((array, at, -i64::from(strict == first))));
            }
        }
        Ok(None)
    }

    /// The array `v` is the length of, through merges of loads of it.
    fn length_of(&mut self, v: VarnodeId, depth: u32) -> R<Option<VarnodeId>> {
        let v = self.strip_ext(v);
        let Some(op) = self.def(v).filter(|_| depth < 6) else {
            return Ok(None);
        };
        Ok(match op.code() {
            OpCode::Load => match self.address(op.get_in(1))? {
                Some(Addr {
                    base: Base::Object(array),
                    offset,
                    index: None,
                }) if offset == self.layout.array_length => Some(array),
                _ => None,
            },
            OpCode::IntAnd if self.constant(op.get_in(1)) == Some(0xffff_ffff) => {
                self.length_of(op.get_in(0), depth + 1)?
            }
            OpCode::Multiequal => {
                let mut found = None;
                for x in (0..op.num_input()).map(|i| op.get_in(i)) {
                    if x == v {
                        continue;
                    }
                    match (self.length_of(x, depth + 1)?, found) {
                        (Some(a), None) => found = Some(a),
                        (Some(a), Some(b)) if self.same_value(a, b) => {}
                        _ => return Ok(None),
                    }
                }
                found
            }
            _ => None,
        })
    }

    /// Whether code after block `block` still reads or writes an element of
    /// `array`: it makes its own bounds check.
    fn element_used_after(
        &mut self,
        array: VarnodeId,
        block: i32,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let mut seen = HashSet::default();
        let mut work = successors.get(&block).cloned().unwrap_or_default();
        while let Some(b) = work.pop() {
            if !seen.insert(b) {
                continue;
            }
            for &o in by_block.get(&b).into_iter().flatten() {
                let op = self.op(o);
                let kept = match op.code() {
                    OpCode::Load => op.get_out().is_some_and(|v| self.read_by_kept_code(v)),
                    OpCode::Store | OpCode::Call | OpCode::Callind => true,
                    _ => false,
                };
                if !kept || self.dropped.contains(&o) {
                    continue;
                }
                for v in (1..op.num_input()).map(|i| op.get_in(i)) {
                    if let Some(Addr {
                        base: Base::Object(x),
                        offset,
                        index,
                    }) = self.address(v)?
                        && (index.is_some() || offset >= self.layout.array_elements)
                        && self.same_value(x, array)
                    {
                        return Ok(true);
                    }
                }
            }
            work.extend(successors.get(&b).into_iter().flatten());
        }
        Ok(false)
    }

    /// Whether code the lift writes reads `v`: a kept variable, or a value
    /// a kept op other than a comparison takes (a struct read whole).
    fn read_by_kept_code(&self, v: VarnodeId) -> bool {
        self.is_needed(v)
            || self.f.vn(v).descend().iter().any(|&d| {
                !self.dropped.contains(&d)
                    && !matches!(
                        self.f.op(d).code(),
                        OpCode::IntEqual
                            | OpCode::IntNotequal
                            | OpCode::IntLess
                            | OpCode::IntLessequal
                            | OpCode::IntSless
                            | OpCode::IntSlessequal
                            | OpCode::Cbranch
                            | OpCode::BoolNegate
                            | OpCode::Indirect
                    )
            })
    }

    /// Whether `addr` is in an object this code allocated and has not
    /// constructed yet: nothing else sees it.
    fn fresh_object(&mut self, addr: VarnodeId) -> bool {
        match self.address(addr) {
            Ok(Some(Addr {
                base: Base::Object(o),
                ..
            })) => matches!(self.sem(o), Ok(Sem::Uninit(_))),
            _ => false,
        }
    }

    fn is_delegate_ctor(&self, m: u32) -> bool {
        let Some(method) = self.rt.metadata.method(m) else {
            return false;
        };
        if method.name != ".ctor" {
            return false;
        }
        let owner = self.e.layout.method_owner[m as usize];
        self.rt
            .metadata
            .type_def(owner)
            .filter(|d| d.parent != NONE)
            .is_some_and(|d| match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } => self
                    .rt
                    .metadata
                    .type_def(def)
                    .is_some_and(|p| p.namespace == "System" && p.name == "MulticastDelegate"),
                _ => false,
            })
    }

    fn null_check_step(
        &mut self,
        o: OpId,
        xs: &[VarnodeId],
        addrs: &[VarnodeId],
        at: Option<(VarnodeId, i64)>,
        later: (&[VarnodeId], &[VarnodeId]),
    ) -> R<Step> {
        // A bounds check: only an access to the element covers it.
        let on_x = |found: bool| {
            if found && at.is_none() {
                Step::Deref
            } else {
                Step::Observable
            }
        };
        if self.dropped.contains(&o) {
            return Ok(Step::Nothing);
        }
        let op = self.op(o);
        Ok(match op.code() {
            OpCode::Load => {
                if !op.get_out().is_some_and(|v| self.read_by_kept_code(v)) {
                    Step::Nothing
                } else if self.addr_in(op.get_in(1), xs, addrs, at) {
                    Step::Deref
                } else if self.load_throws_first(op.get_in(1), xs, at, later)? {
                    Step::Observable
                } else {
                    Step::Nothing
                }
            }
            OpCode::Store => {
                let addr = op.get_in(1);
                if self.addr_in(addr, xs, addrs, at) {
                    Step::Deref
                } else if self.fresh_object(addr)
                    || self.space(op.get_in(0)) == "stack"
                    || matches!(
                        self.address(addr),
                        Ok(Some(Addr {
                            base: Base::Stack(_),
                            ..
                        }))
                    )
                {
                    Step::Nothing
                } else {
                    Step::Observable
                }
            }
            OpCode::Call | OpCode::Callind => {
                if let Some((_, receiver)) = self.synthetic_calls.get(&o) {
                    return Ok(on_x(self.is_x(*receiver, xs)));
                }
                if let Some(mut ec) = self.ext_calls.get(&o).cloned() {
                    // What the receiver place reads.
                    let mut on = Vec::new();
                    ec.args.clear();
                    if ec.receiver.is_some() {
                        self.ext_call_inputs(&ec, &mut on);
                    }
                    return Ok(on_x(on.iter().any(|&v| self.is_x(v, xs))));
                }
                // `ref x.field` (or an element) passed: its address is taken
                // first.
                for k in 1..op.num_input() {
                    if self.addr_in(op.get_in(k), xs, addrs, at) {
                        return Ok(Step::Deref);
                    }
                }
                if op.code() == OpCode::Call {
                    match self.rt.helper(self.target(op)) {
                        Some(Helper::RaiseNamed("NullReferenceException")) if at.is_none() => {
                            return Ok(Step::Throws);
                        }
                        Some(Helper::RaiseNamed("IndexOutOfRangeException")) if at.is_some() => {
                            return Ok(Step::Throws);
                        }
                        Some(
                            Helper::NullCheck
                            | Helper::ArrayElementTypeCheck
                            | Helper::MemoryBarrier
                            | Helper::IsInst
                            | Helper::ClassInit
                            | Helper::ClassInitReturn
                            | Helper::MetadataInit
                            | Helper::MetadataInitInline
                            | Helper::MethodRgctxInit
                            | Helper::WriteBarrier
                            | Helper::ObjectNew
                            | Helper::NewArray
                            | Helper::Box
                            | Helper::GetGenericVirtualMethod
                            | Helper::InterfaceInvokeSlowPath
                            | Helper::IsAssignableFrom,
                        ) => return Ok(Step::Nothing),
                        Some(_) => return Ok(Step::Observable),
                        None => {}
                    }
                }
                if let Some(&r) = self.receivers.get(&o)
                    && self.is_x(r, xs)
                {
                    return Ok(on_x(true));
                }
                if op.code() == OpCode::Callind
                    && let Ok(Some((d, ..))) = self.delegate_invoke(o)
                {
                    return Ok(on_x(self.is_x(d, xs)));
                }
                if op.code() == OpCode::Callind
                    && let Ok(Sem::VSlot { object, .. } | Sem::GenericVirtual { object, .. }) =
                        self.sem(op.get_in(0))
                    && self.is_x(object, xs)
                {
                    return Ok(on_x(true));
                }
                // A delegate's constructor runs no managed code.
                if let Ok(Some((m, _))) = self.call_params(op)
                    && self.is_delegate_ctor(m)
                {
                    return Ok(Step::Nothing);
                }
                // A call of an instance method on `x`.
                if !self.plans.contains_key(&o)
                    && !self.base_plans.contains_key(&o)
                    && let Ok(Some((m, types))) = self.call_params(op)
                    && self
                        .rt
                        .metadata
                        .method(m)
                        .is_some_and(|d| d.flags & 0x10 == 0)
                    && let Ok(slots) = self.arg_slots(o, &types)
                    && let Some(&slot) = slots.first()
                    && slot < op.num_input()
                    && self.is_x(op.get_in(slot), xs)
                {
                    return Ok(on_x(true));
                }
                Step::Observable
            }
            // A division throws only by zero (or -1, signed).
            OpCode::IntDiv | OpCode::IntSdiv | OpCode::IntRem | OpCode::IntSrem => {
                let size = self.f.vn(op.get_in(1)).get_size().min(8);
                let ones = u64::MAX >> (64 - 8 * size);
                let signed = matches!(op.code(), OpCode::IntSdiv | OpCode::IntSrem);
                match self.constant(op.get_in(1)) {
                    Some(c) if c != 0 && !(signed && c == ones) => Step::Nothing,
                    _ => Step::Observable,
                }
            }
            OpCode::Return | OpCode::Branchind | OpCode::Callother => Step::Observable,
            _ => Step::Nothing,
        })
    }

    /// Whether every path from op `start` of block `block` dereferences `x`
    /// (or throws `NullReferenceException`) before anything observable.
    /// A merge that takes `x` from the block a path comes through is `x`
    /// on that path. The null and bounds checks of other values a path
    /// passes are noted on it: a load through one of those values throws
    /// where the native code throws this check's exception.
    pub(super) fn null_check_covered(
        &mut self,
        x: VarnodeId,
        at: Option<(VarnodeId, i64)>,
        block: i32,
        start: usize,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let empty = Vec::new();
        // The checked value and its merges, addresses in it, and the values
        // null checked and bounds checked since.
        type Carried = (
            Vec<VarnodeId>,
            Vec<VarnodeId>,
            Vec<VarnodeId>,
            Vec<VarnodeId>,
        );
        let mut work: Vec<(i32, usize, Carried)> =
            vec![(block, start, (vec![x], Vec::new(), Vec::new(), Vec::new()))];
        let mut seen: HashSet<(i32, Carried)> = HashSet::default();
        let mut steps = 0usize;
        while let Some((b, from, mut carried)) = work.pop() {
            // A block followed once with the same values answers for every
            // way into it; a loop back into one did nothing observable.
            if from == 0 && !seen.insert((b, carried.clone())) {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            let mut ended = false;
            for &o in ops.iter().skip(from) {
                steps += 1;
                if steps > 4000 {
                    return Ok(false);
                }
                // An outlined null check of another value.
                for &(_, _, y) in self
                    .null_checked
                    .iter()
                    .filter(|c| c.0 == b && c.1 == Some(o))
                {
                    carried.2.push(y);
                }
                let (xs, addrs, nulls, bounds) = &carried;
                match self.null_check_step(o, xs, addrs, at, (nulls, bounds))? {
                    Step::Deref | Step::Throws => {
                        if !self.caught_alike(block, b) {
                            return Ok(false);
                        }
                        ended = true;
                        break;
                    }
                    Step::Observable => return Ok(false),
                    Step::Nothing => {}
                }
            }
            if ended {
                continue;
            }
            // A cast checked here of another value throws
            // InvalidCastException first.
            if let Some(&(object, _)) = self.cast_checks.get(&b)
                && !self.is_x(object, &carried.0)
            {
                return Ok(false);
            }
            // The checks at this block's end (not the one followed from
            // the end of its own block).
            if !(b == block && from == start) {
                for &(_, _, y) in self
                    .null_checked
                    .iter()
                    .filter(|c| c.0 == b && c.1.is_none())
                {
                    carried.2.push(y);
                }
                if at.is_none()
                    && let Some(&(array, ..)) = self.bounds_checks.get(&b)
                    && self.is_x(array, &carried.0)
                    && self.caught_alike(block, b)
                {
                    continue;
                }
                // A check kept there throws before the access that would
                // have covered this one, and not always the same.
                if self.bounds_checks.contains_key(&b)
                    || (at.is_some() && self.null_checks.contains_key(&b))
                {
                    return Ok(false);
                }
                for &(_, array, _, _) in self.bounds_checked.iter().filter(|c| c.0 == b) {
                    carried.3.push(array);
                }
            }
            let (xs, addrs, nulls, bounds) = &carried;
            let succ = successors.get(&b).cloned().unwrap_or_default();
            if succ.is_empty() {
                return Ok(false);
            }
            for s in succ {
                let (mut next, mut next_addrs) = (xs.clone(), addrs.clone());
                if let Some(&sb) = by_index.get(&s) {
                    let fb = self.f.block(sb);
                    if let Some(i) =
                        (0..fb.size_in()).find(|&i| self.block_index(fb.get_in(i)) == b)
                    {
                        for &o in by_block.get(&s).unwrap_or(&empty) {
                            let op = self.op(o);
                            if op.code() != OpCode::Multiequal || (i as i32) >= op.num_input() {
                                continue;
                            }
                            let (input, Some(out)) = (op.get_in(i as i32), op.get_out()) else {
                                continue;
                            };
                            if self.is_x(input, xs) {
                                if !next.contains(&out) {
                                    next.push(out);
                                }
                            } else if self.addr_in(input, xs, addrs, at)
                                && !next_addrs.contains(&out)
                            {
                                next_addrs.push(out);
                            }
                        }
                    }
                }
                next.sort_unstable();
                next_addrs.sort_unstable();
                let (mut nulls, mut bounds) = (nulls.clone(), bounds.clone());
                for list in [&mut nulls, &mut bounds] {
                    list.sort_unstable();
                    list.dedup();
                }
                work.push((s, 0, (next, next_addrs, nulls, bounds)));
            }
        }
        Ok(true)
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Whether nothing reads `v` but comparisons and branches: a field the
    /// C# only dereferences for a member it does not use. Its null check is
    /// all that is left of it, and its bounds check when the member was an
    /// element (`a[i];` compares the length and reads nothing).
    fn only_compared(&self, v: VarnodeId) -> bool {
        if self.space(v) == "ram" {
            return false;
        }
        let length = self.layout.array_length as u64;
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        enum Is {
            Array,
            LengthAt,
            Length,
        }
        let (mut seen, mut work) = (HashSet::default(), vec![(v, Is::Array)]);
        while let Some((v, is)) = work.pop() {
            if !seen.insert((v, is)) {
                continue;
            }
            for &o in self.f.vn(v).descend() {
                let op = self.f.op(o);
                let next = match (op.code(), is) {
                    (OpCode::Copy | OpCode::Cast, _) => is,
                    (OpCode::IntEqual | OpCode::IntNotequal | OpCode::Cbranch, _) => continue,
                    (OpCode::IntLess | OpCode::IntLessequal, Is::Length) => continue,
                    (OpCode::IntZext | OpCode::IntSext, Is::Length) => is,
                    (OpCode::IntAdd, Is::Array)
                        if (0..2).any(|i| self.constant(op.get_in(i)) == Some(length)) =>
                    {
                        Is::LengthAt
                    }
                    (OpCode::Ptradd, Is::Array)
                        if op.get_in(0) == v
                            && self
                                .constant(op.get_in(1))
                                .zip(self.constant(op.get_in(2)))
                                .is_some_and(|(n, size)| n.wrapping_mul(size) == length) =>
                    {
                        Is::LengthAt
                    }
                    (OpCode::Load, Is::LengthAt) => Is::Length,
                    _ => return false,
                };
                work.extend(op.get_out().map(|out| (out, next)));
            }
        }
        true
    }

    /// Whether region `r` stops a `NullReferenceException` or an
    /// `IndexOutOfRangeException` thrown in it.
    fn stops_faults(&self, r: &TryRegion) -> bool {
        let HandlerKind::Catches(arms) = &r.handler else {
            return true;
        };
        const CAUGHT_BY: [&str; 5] = [
            "Object",
            "Exception",
            "SystemException",
            "NullReferenceException",
            "IndexOutOfRangeException",
        ];
        arms.iter().any(|arm| match &arm.catch_ty {
            Ty::Def { def, .. } => {
                (CAUGHT_BY.iter()).any(|t| self.rt.library_type(t) == Some(*def))
            }
            _ => true,
        })
    }

    /// The region whose handler a null or bounds check failing in block `b`
    /// goes to.
    fn handled_in(&self, b: i32) -> Option<usize> {
        // Innermost first.
        let regions = &self.eh.as_ref()?.regions;
        (regions.iter()).position(|r| r.try_blocks.contains(&b) && self.stops_faults(r))
    }

    /// The region whose handler the raise of the check at the end of block
    /// `check` goes to.
    fn raised_in(&self, check: i32) -> Option<usize> {
        let regions = &self.eh.as_ref()?.regions;
        let Some(from) =
            (self.raise_pads.get(&check)).and_then(|lp| regions.iter().position(|r| r.lp == *lp))
        else {
            return self.handled_in(check);
        };
        (from..regions.len()).find(|&i| {
            regions[from].try_blocks.is_subset(&regions[i].try_blocks)
                && self.stops_faults(&regions[i])
        })
    }

    /// Whether an exception in block `b` goes to the same handler as the one
    /// the check at the end of block `check` raises.
    fn caught_alike(&self, check: i32, b: i32) -> bool {
        b == check || self.handled_in(b) == self.raised_in(check)
    }

    /// The null checks no dereference covers ([`Self::null_check_covered`]),
    /// kept: at the end of a block that branched to the raiser, or at an
    /// outlined `NullCheck` call. Their values.
    pub(super) fn plan_null_checks(
        &mut self,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<Vec<VarnodeId>> {
        let mut kept = Vec::new();
        let mut bounds = self.bounds_checked.clone();
        for test in self.rewritten_bounds.clone() {
            if !self.element_used_after(test.1, test.0, by_block, successors)? {
                bounds.push(test);
            }
        }
        // A kept check may uncover others before it. The bounds checks first:
        // one that is kept reads the array, and so covers its null check.
        loop {
            let before = kept.len();
            loop {
                let before = kept.len();
                self.keep_bounds_checks(&bounds, &mut kept, by_block, by_index, successors)?;
                if kept.len() == before {
                    break;
                }
            }
            self.keep_null_checks(&mut kept, by_block, by_index, successors)?;
            if kept.len() == before {
                break;
            }
        }
        self.place_checks(by_block, successors)?;
        Ok(kept)
    }

    fn keep_bounds_checks(
        &mut self,
        bounds: &[(i32, VarnodeId, VarnodeId, i64)],
        kept: &mut Vec<VarnodeId>,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty = Vec::new();
        for &(b, array, at, adjust) in bounds {
            if self.bounds_checks.contains_key(&b)
                || successors.get(&b).is_none_or(|next| next.len() != 1)
                || !(self.is_needed(array) || self.only_compared(array))
                || self.sem(array)? != Sem::Value
                || self.sem(at)? != Sem::Value
                || !matches!(self.ty(array)?, Some(Ty::SzArray(_)))
            {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            if self.null_check_covered(
                array,
                Some((at, adjust)),
                b,
                ops.len(),
                by_block,
                by_index,
                successors,
            )? {
                continue;
            }
            let (at, adjust) = match self.stepped_in_block(at, ops) {
                Stepped::No => (at, adjust),
                Stepped::By(next, added) => (next, adjust - added),
                Stepped::Unknown => fail!("a checked index changed before the check"),
            };
            if !matches!(self.stepped_in_block(array, ops), Stepped::No) {
                fail!("a checked array changed before the check");
            }
            self.bounds_checks.insert(b, (array, at, adjust));
            kept.push(array);
            kept.push(at);
        }
        Ok(())
    }

    fn keep_null_checks(
        &mut self,
        kept: &mut Vec<VarnodeId>,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty = Vec::new();
        let checks = self.null_checked.clone();
        let mut done: HashSet<(i32, Option<OpId>)> = HashSet::default();
        for (b, call, x) in checks {
            if !done.insert((b, call))
                || !successors.contains_key(&b)
                || match call {
                    Some(c) => self.null_check_ops.contains_key(&c),
                    None => self.null_checks.contains_key(&b),
                }
            {
                continue;
            }
            // A value only code the C# calls instead reads (a list's items
            // in an inlined `List.Add`) is that code's to check.
            if !(self.is_needed(x) || self.only_compared(x))
                || self.sem(x)? != Sem::Value
                || !self.ty(x)?.is_some_and(|t| is_ref(&t))
            {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            let covered = match call {
                Some(c) => {
                    let Some(at) = ops.iter().position(|&o| o == c) else {
                        continue;
                    };
                    self.null_check_covered(x, None, b, at + 1, by_block, by_index, successors)?
                }
                None => {
                    if successors.get(&b).is_none_or(|next| next.len() != 1) {
                        continue;
                    }
                    // From the end of the block, through the edge's merges.
                    self.null_check_covered(x, None, b, ops.len(), by_block, by_index, successors)?
                }
            };
            if covered {
                continue;
            }
            match call {
                Some(c) => {
                    self.null_check_ops.insert(c, x);
                }
                None => {
                    if !matches!(self.stepped_in_block(x, ops), Stepped::No) {
                        fail!("a checked reference changed before the check");
                    }
                    self.null_checks.insert(b, x);
                }
            }
            kept.push(x);
        }
        Ok(())
    }

    /// Whether the variable of `x` takes another value in block `ops` after
    /// `x` is compared there: the check at the block's end would read that
    /// one (`cmp i, length; add i, i, #1; b.hs`).
    fn stepped_in_block(&self, x: VarnodeId, ops: &[OpId]) -> Stepped {
        let Some(h) = self.key(x) else {
            return Stepped::No;
        };
        let def = self.f.vn(x).get_def();
        let from = ops
            .iter()
            .position(|&o| Some(o) == def)
            .map_or(0, |at| at + 1);
        let mut stepped = Stepped::No;
        for &o in &ops[from..] {
            let op = self.op(o);
            let Some(out) = op.get_out() else { continue };
            if out == x || self.key(out) != Some(h) {
                continue;
            }
            match op.code() {
                // A merge comes before the block's other ops.
                OpCode::Multiequal => continue,
                OpCode::Indirect | OpCode::Copy | OpCode::Cast
                    if self.root(op.get_in(0)) == self.root(x) =>
                {
                    continue;
                }
                _ => {}
            }
            stepped = if matches!(stepped, Stepped::No)
                && self.f.vn(out).get_size() == self.f.vn(x).get_size()
                && op.code() == OpCode::IntAdd
                && self.root(op.get_in(0)) == self.root(x)
                && let Some(c) = self.constant(op.get_in(1))
            {
                let bits = 8 * self.f.vn(x).get_size().clamp(1, 8) as u32;
                Stepped::By(out, ((c << (64 - bits)) as i64) >> (64 - bits))
            } else {
                Stepped::Unknown
            };
        }
        stepped
    }

    /// `_ = array[index];`, or for an index computed in 64 bits
    /// `if ((uint)index >= (uint)array.Length) throw new IndexOutOfRangeException();`
    pub(super) fn emit_bounds_check(
        &mut self,
        array: VarnodeId,
        at: VarnodeId,
        adjust: i64,
    ) -> R<()> {
        let ctor = self
            .rt
            .library_ctor("IndexOutOfRangeException")
            .ok_or("IndexOutOfRangeException's constructor")?;
        let wide = self.f.vn(at).get_size() == 8;
        self.spill();
        if !wide && let Some(Ty::SzArray(element)) = self.ty(array)? {
            self.load(array, None)?;
            self.load(at, Some(&Ty::Primitive(kind::I4)))?;
            self.add_index_constant(adjust);
            let token = self.e.type_def_or_ref(&element);
            self.asm.ldelem(token);
            self.asm.pop();
            return Ok(());
        }
        let index_ty = Ty::Primitive(if wide { kind::I8 } else { kind::I4 });
        self.load(at, Some(&index_ty))?;
        if adjust != 0 {
            if wide {
                self.asm.ldc_i8(adjust);
            } else {
                self.asm.ldc_i4(adjust as i32);
            }
            // add
            self.asm.binary(0x58);
        }
        self.load(array, None)?;
        self.asm.ldlen();
        // conv.i8 / conv.i4
        self.asm.unary(if wide { 0x6a } else { 0x69 });
        let ok = self.asm.label();
        // clt.un
        self.asm.compare(5);
        self.asm.brtrue(ok);
        let token = self.e.method_ref(ctor, None);
        self.asm.newobj(token, 0);
        self.asm.throw();
        self.asm.place(ok);
        Ok(())
    }

    /// The null and bounds checks kept at the end of `block`.
    pub(super) fn emit_block_checks(&mut self, block: i32) -> R<()> {
        if let Some(&x) = self.null_checks.get(&block) {
            self.emit_null_check(x)?;
        }
        if let Some(&(array, at, adjust)) = self.bounds_checks.get(&block) {
            self.emit_bounds_check(array, at, adjust)?;
        }
        Ok(())
    }

    /// Finds the kept checks whose block is before the `try` they raise in.
    fn place_checks(
        &mut self,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let Some(eh) = &self.eh else { return Ok(()) };
        let mut moved = Vec::new();
        for &b in self.null_checks.keys().chain(self.bounds_checks.keys()) {
            let raised_in = self.raised_in(b);
            if self.handled_in(b) == raised_in {
                continue;
            }
            let Some(&[to]) = successors.get(&b).map(Vec::as_slice) else {
                fail!("a check raises in a `try` it is not in");
            };
            let ways = eh
                .order
                .iter()
                .filter(|from| successors.get(from).is_some_and(|next| next.contains(&to)));
            if self.handled_in(to) != raised_in
                || ways.count() != 1
                || eh.split_entries.contains_key(&to)
                || self.cast_checks.contains_key(&b)
                || by_block.get(&to).is_none_or(Vec::is_empty)
            {
                fail!("a check raises in a `try` it is not in");
            }
            moved.push((b, to));
        }
        self.checks_after.extend(moved);
        Ok(())
    }

    /// `if (x == null) throw new NullReferenceException();`
    pub(super) fn emit_null_check(&mut self, x: VarnodeId) -> R<()> {
        let ctor = self
            .rt
            .library_ctor("NullReferenceException")
            .ok_or("NullReferenceException's constructor")?;
        self.spill();
        self.load(x, None)?;
        let ok = self.asm.label();
        self.asm.brtrue(ok);
        let token = self.e.method_ref(ctor, None);
        self.asm.newobj(token, 0);
        self.asm.throw();
        self.asm.place(ok);
        Ok(())
    }
}
