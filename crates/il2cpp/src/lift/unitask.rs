//! Facts about Cysharp's `UniTask` that the C# writer's `await` re-sugaring
//! relies on, proven from this build's code rather than assumed from the
//! type names:
//!
//! - `UniTask.GetAwaiter()` is `new Awaiter(in this)`;
//! - `UniTask.Awaiter.IsCompleted` is `task.Status != UniTaskStatus.Pending`;
//!
//! (likewise for `UniTask<T>`). Each proven fact becomes the body of that
//! method in the written (otherwise body-less) `UniTask` assembly, which the
//! writer reads before it turns an inlined await back into `await`.

use super::*;
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;

/// One of `UniTask` and `UniTask<T>`, with its nested `Awaiter`.
#[derive(Clone, Copy, Debug)]
pub struct UniTaskPair {
    pub task: u32,
    pub awaiter: u32,
}

impl<'a> Lifter<'a> {
    /// `UniTask` and `UniTask<T>` (with their awaiters) in this build.
    pub(super) fn unitask_pairs(&self) -> Vec<UniTaskPair> {
        let metadata = self.runtime.metadata;
        let mut pairs = Vec::new();
        for t in 0..metadata.type_count() {
            let Some(d) = metadata.type_def(t) else {
                continue;
            };
            if d.namespace != "Cysharp.Threading.Tasks"
                || !matches!(d.name, "UniTask" | "UniTask`1")
                || d.declaring_type != crate::metadata::NONE
                || !d.is_value_type()
            {
                continue;
            }
            let awaiter = (d.nested_start..d.nested_start + u32::from(d.nested_count))
                .filter_map(|n| metadata.nested_type(n))
                .find(|&n| metadata.type_def(n).is_some_and(|nd| nd.name == "Awaiter"));
            if let Some(awaiter) = awaiter {
                pairs.push(UniTaskPair { task: t, awaiter });
            }
        }
        pairs
    }
}

impl<'a> Lifter<'a> {
    /// Code for `method` of `class` (direct, or a shared or representative
    /// generic body), with the owner type and prototype it was compiled for.
    pub(super) fn some_body(&self, class: u32, method: u32) -> Option<(u64, Ty, Proto)> {
        let metadata = self.runtime.metadata;
        let def = metadata.type_def(class)?;
        let generic_count = if def.generic_container == crate::metadata::NONE {
            0
        } else {
            metadata
                .generic_container(def.generic_container)
                .map_or(0, |c| c.count as usize)
        };
        if let Some(&addr) = self.runtime.method_addresses.get(&method) {
            let owner = self.runtime.registration.ty(def.byval_type);
            return Some((addr, owner, self.proto(method)?));
        }
        if generic_count == 0 {
            return None;
        }
        let (args, addr) = if let Some(&addr) = self
            .runtime
            .class_method_code
            .get(&method)
            .or_else(|| self.runtime.shared_bodies.get(&method))
        {
            (vec![Ty::Primitive(kind::OBJECT); generic_count], addr)
        } else {
            let (args, addr) = self
                .runtime
                .generic_class_method_rep
                .get(&method)
                .cloned()?;
            if self.runtime.fully_shared.contains(&addr) || args.len() != generic_count {
                return None;
            }
            (args, addr)
        };
        let owner = Ty::GenericInst {
            def: class,
            value_type: def.is_value_type(),
            args: args.clone(),
        };
        Some((addr, owner, self.proto_with_args(method, &args, &[])?))
    }
}

/// What a `UniTask` method was proven to be, for its written body.
#[derive(Clone, Copy, Debug)]
pub enum Proven {
    /// `GetAwaiter()`: `new Awaiter(in this)`, by `ctor`.
    GetAwaiter { pair: UniTaskPair, ctor: u32 },
    /// `Awaiter.IsCompleted`: `task.Status != 0`, by the `task` field
    /// (index within the awaiter) and `UniTask.get_Status`.
    IsCompleted {
        pair: UniTaskPair,
        task_field: u32,
        status: u32,
    },
}

/// Where a copied value goes.
#[derive(Clone, Copy)]
enum Dest<'s> {
    /// The value the function returns in registers.
    Returned,
    /// Memory at the pointer an input register holds.
    Memory(&'s str),
}

fn register_input(f: &Funcdata, arch: &Architecture, name: &str) -> Option<VarnodeId> {
    let translate = arch.translate.as_ref()?;
    let ptr_size = arch
        .manager
        .get_default_code_space()
        .map_or(8, |s| s.get_addr_size() as i32);
    let mut id = f.begin_op_alive();
    let mut found = None;
    while let Some(op) = id {
        let o = f.op(op);
        for i in 0..o.num_input() {
            let v = o.get_in(i);
            let n = f.vn(v);
            if n.is_input()
                && n.get_size() == ptr_size
                && n.get_space().is_some_and(|s| {
                    s.get_name() == "register"
                        && translate.get_register_name(s, n.get_offset(), ptr_size) == name
                })
            {
                found = Some(v);
            }
        }
        id = f
            .obank
            .next_in_list(op, ghidra_decompiler::op::PcodeOp::INSERT_LIST);
    }
    found
}

/// `ptr` as `base` plus a constant.
fn offset_from(f: &Funcdata, mut ptr: VarnodeId, base: VarnodeId) -> Option<i64> {
    let mut delta = 0i64;
    for _ in 0..16 {
        if ptr == base {
            return Some(delta);
        }
        let op = f.op(f.vn(ptr).get_def()?);
        let constant = |k: i32| {
            let n = f.vn(op.get_in(k));
            n.is_constant().then(|| n.get_offset() as i64)
        };
        match op.code() {
            OpCode::Copy | OpCode::Cast => {}
            OpCode::Ptrsub | OpCode::IntAdd => delta = delta.wrapping_add(constant(1)?),
            OpCode::Ptradd => delta = delta.wrapping_add(constant(1)?.wrapping_mul(constant(2)?)),
            _ => return None,
        }
        ptr = op.get_in(0);
    }
    None
}

/// For each byte of `v`, the offset of the byte of `*src` it is a copy
/// of (`None` when it is not one).
fn source_bytes(f: &Funcdata, v: VarnodeId, src: VarnodeId, depth: u32) -> Vec<Option<i64>> {
    let size = f.vn(v).get_size() as usize;
    let unknown = vec![None; size];
    if depth > 24 {
        return unknown;
    }
    let Some(op) = f.vn(v).get_def().map(|d| f.op(d)) else {
        return unknown;
    };
    match op.code() {
        // A call's effect on a stack copy: the calls are checked to be
        // ones that do not write it.
        OpCode::Copy | OpCode::Cast | OpCode::Indirect => {
            source_bytes(f, op.get_in(0), src, depth + 1)
        }
        OpCode::Piece => {
            let mut bytes = source_bytes(f, op.get_in(1), src, depth + 1);
            bytes.extend(source_bytes(f, op.get_in(0), src, depth + 1));
            bytes
        }
        OpCode::Subpiece => {
            let skip = f.vn(op.get_in(1)).get_offset() as usize;
            source_bytes(f, op.get_in(0), src, depth + 1)
                .into_iter()
                .skip(skip)
                .take(size)
                .collect()
        }
        OpCode::Load => match offset_from(f, op.get_in(1), src) {
            Some(at) => (0..size as i64).map(|k| Some(at + k)).collect(),
            None => unknown,
        },
        _ => unknown,
    }
}

/// Whether the analysed function copies the `size` bytes `src` (an input
/// register) points at to `dest`, byte for byte, and has no other effect
/// than calls to `harmless` helpers.
fn copies(
    f: &Funcdata,
    arch: &Architecture,
    src: &str,
    dest: Dest,
    size: i64,
    harmless: &dyn Fn(&ghidra_decompiler::op::PcodeOp) -> bool,
) -> bool {
    let Some(src) = register_input(f, arch, src) else {
        return false;
    };
    let dest_base = match dest {
        Dest::Returned => None,
        Dest::Memory(name) => match register_input(f, arch, name) {
            Some(v) => Some(v),
            None => return false,
        },
    };
    let mut returns = Vec::new();
    for (block, ops) in super::dump::ops_by_block(f) {
        for &o in &ops {
            let op = f.op(o);
            match op.code() {
                OpCode::Return => returns.push((block, o)),
                OpCode::Call if harmless(op) => {}
                OpCode::Call
                | OpCode::Callind
                | OpCode::Callother
                | OpCode::Branchind
                | OpCode::New => return false,
                // Stores go to the destination only.
                OpCode::Store => {
                    let Some(base) = dest_base else {
                        return false;
                    };
                    let width = i64::from(f.vn(op.get_in(2)).get_size());
                    if offset_from(f, op.get_in(1), base)
                        .is_none_or(|at| at < 0 || at + width > size)
                    {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    let [(last, ret)] = returns[..] else {
        return false;
    };
    let wanted: Vec<Option<i64>> = (0..size).map(Some).collect();
    match dest_base {
        None => {
            let op = f.op(ret);
            op.num_input() == 2 && source_bytes(f, op.get_in(1), src, 0) == wanted
        }
        Some(base) => {
            // The block that returns runs last on every path that returns:
            // its stores decide what the destination holds.
            let blocks = f.get_basic_blocks();
            let graph = f.block(blocks);
            let terminal = (0..graph.get_size())
                .map(|i| graph.get_block(i))
                .find(|&b| f.block(b).get_index() == last)
                .is_some_and(|b| f.block(b).size_out() == 0);
            if !terminal {
                return false;
            }
            let mut held = vec![None; size as usize];
            let ops = super::dump::ops_by_block(f)
                .remove(&last)
                .unwrap_or_default();
            for o in ops {
                let op = f.op(o);
                if op.code() != OpCode::Store {
                    continue;
                }
                let Some(at) = offset_from(f, op.get_in(1), base) else {
                    return false;
                };
                for (k, b) in source_bytes(f, op.get_in(2), src, 0)
                    .into_iter()
                    .enumerate()
                {
                    held[at as usize + k] = b;
                }
            }
            held == wanted
        }
    }
}

impl<'a> Lifter<'a> {
    /// The metadata index of `class`'s method `name` with `params`
    /// parameters.
    fn method_named(&self, class: u32, name: &str, params: u16) -> Option<u32> {
        let metadata = self.runtime.metadata;
        let def = metadata.type_def(class)?;
        (def.method_start..def.method_start + u32::from(def.method_count)).find(|&m| {
            metadata
                .method(m)
                .is_some_and(|x| x.name == name && x.parameter_count == params)
        })
    }

    /// Analyses `method`'s code (of `class`) and reads it with `read`.
    fn read_body<R>(
        &mut self,
        class: u32,
        method: u32,
        read: impl FnOnce(&Funcdata, &Architecture, &Runtime, &Proto) -> R,
    ) -> Option<R> {
        let (address, _, proto) = self.some_body(class, method)?;
        let length = self.runtime.extent(address);
        if length == 0 || length > 2048 {
            return None;
        }
        let thumb = self.runtime.is_thumb(address);
        let (targets, tails) = self.runtime.calls(address);
        self.define_callees(targets).ok()?;
        self.session
            .define(address, &format!("m{method}"), Some(&proto))
            .ok()?;
        self.defined.insert(address);
        let runtime = &self.runtime;
        self.session
            .analyze(
                address,
                length,
                thumb,
                &tails,
                &[],
                &Default::default(),
                |f, arch, _| {
                    if std::env::var_os("FATHOM_UNITASK_DEBUG").is_some() {
                        eprintln!(
                            "method {method} at {address:#x} {proto:?}\n{}",
                            dump::function(f, arch)
                        );
                    }
                    read(f, arch, runtime, &proto)
                },
            )
            .ok()
    }

    /// The `UniTask` methods whose bodies this build proves, by method.
    pub fn unitask_facts(&mut self) -> HashMap<u32, Proven> {
        let mut proven = HashMap::default();
        for pair in self.unitask_pairs() {
            let found = self.prove_get_awaiter(pair);
            if std::env::var_os("FATHOM_UNITASK_DEBUG").is_some() {
                eprintln!("unitask {pair:?}: GetAwaiter {found:?}");
            }
            if let Some((get, ctor)) = found {
                proven.insert(get, Proven::GetAwaiter { pair, ctor });
            }
            let found = self.prove_is_completed(pair);
            if std::env::var_os("FATHOM_UNITASK_DEBUG").is_some() {
                eprintln!("unitask {pair:?}: IsCompleted {found:?}");
            }
            if let Some((is_completed, proof)) = found {
                proven.insert(is_completed, proof);
            }
        }
        proven
    }

    /// The awaiter's only instance field: the task, of the `UniTask` type
    /// itself (instantiated with the awaiter's own type parameter when
    /// generic), at offset 0 (when not generic).
    fn awaiter_task_field(&self, pair: UniTaskPair) -> Option<u32> {
        let metadata = self.runtime.metadata;
        let registration = &self.runtime.registration;
        let def = metadata.type_def(pair.awaiter)?;
        let mut instance = (0..u32::from(def.field_count)).filter(|&k| {
            metadata
                .field(def.field_start + k)
                .is_some_and(|fd| registration.type_use(fd.type_index).attrs & 0x10 == 0)
        });
        let (k, None) = (instance.next()?, instance.next()) else {
            return None;
        };
        let field = metadata.field(def.field_start + k)?;
        let ty = registration.type_use(field.type_index);

        let is_task = match &ty.ty {
            Ty::Def { def, .. } => *def == pair.task,
            Ty::GenericInst { def, args, .. } => {
                *def == pair.task && matches!(args.as_slice(), [Ty::Var(0)])
            }
            _ => false,
        };
        // A generic definition has no layout of its own: its instances'
        // are checked where they are used.
        let generic = def.generic_container != crate::metadata::NONE;
        let header = i32::try_from(self.runtime.layouts.header_size()).ok()?;
        let at_start = generic || registration.field_offset(pair.awaiter, k)? == header;
        (is_task && !ty.by_ref && at_start).then_some(k)
    }

    /// `GetAwaiter()` and the awaiter's `Awaiter(in UniTask)` constructor
    /// both copy the task's bytes into the awaiter, whose only field is
    /// the task: then `t.GetAwaiter()` is `new Awaiter(in t)`.
    fn prove_get_awaiter(&mut self, pair: UniTaskPair) -> Option<(u32, u32)> {
        self.awaiter_task_field(pair)?;
        let get = self.method_named(pair.task, "GetAwaiter", 0)?;
        let ctor = self.method_named(pair.awaiter, ".ctor", 1)?;
        let metadata = self.runtime.metadata;
        let param = metadata.parameter(metadata.method(ctor)?.parameter_start)?;
        let param = self.runtime.registration.type_use(param.type_index);
        let takes_task = param.by_ref
            && match &param.ty {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def == pair.task,
                _ => false,
            };
        if !takes_task {
            return None;
        }
        let harmless = |rt: &Runtime, op: &ghidra_decompiler::op::PcodeOp, f: &Funcdata| {
            let v = f.vn(op.get_in(0));
            let target = if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
                let id =
                    ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
                f.call_spec(id).get_entry_address().get_offset()
            } else {
                v.get_offset()
            };
            matches!(
                rt.helper(target),
                Some(
                    Helper::WriteBarrier
                        | Helper::ClassInit
                        | Helper::ClassInitReturn
                        | Helper::MetadataInit
                        | Helper::MetadataInitInline
                        | Helper::MethodRgctxInit
                )
            )
        };
        let returned = self.read_body(pair.task, get, |f, arch, rt, proto| {
            // The awaiter, as compiled: the task at offset 0 and nothing else.
            let Slot::Struct(_, fields, size) = &proto.ret else {
                return false;
            };
            if !matches!(fields.as_slice(), [(0, Slot::Struct(_, _, inner))] if inner == size) {
                return false;
            }
            let size = *size as i64;
            let indirect = rt.arch.return_pass(&proto.ret) == super::abi::Pass::Indirect;
            let (src, dest) = if indirect {
                let src_reg = if rt.arch.sret_in_arg0() {
                    rt.arch.second_arg_register()
                } else {
                    rt.arch.first_arg_register()
                };
                (src_reg, Dest::Memory(rt.arch.result_address_register()))
            } else {
                (rt.arch.first_arg_register(), Dest::Returned)
            };
            copies(f, arch, src, dest, size, &|op| harmless(rt, op, f))
        })?;
        let size = match self.some_body(pair.task, get)?.2.ret {
            Slot::Struct(_, _, size) => size as i64,
            _ => return None,
        };
        let built = self.read_body(pair.awaiter, ctor, |f, arch, rt, _| {
            copies(
                f,
                arch,
                rt.arch.second_arg_register(),
                Dest::Memory(rt.arch.first_arg_register()),
                size,
                &|op| harmless(rt, op, f),
            )
        })?;
        (returned && built).then_some((get, ctor))
    }

    /// `Awaiter.IsCompleted` and `UniTask.Status` both read the task's
    /// source and call the same interface method with its token (or give
    /// a constant without a source), IsCompleted comparing the result
    /// with 0: then `a.IsCompleted` is `a.task.Status != 0`.
    fn prove_is_completed(&mut self, pair: UniTaskPair) -> Option<(u32, Proven)> {
        use ext_templates::ExtBody;
        let task_field = self.awaiter_task_field(pair)?;
        let is_completed = self.method_named(pair.awaiter, "get_IsCompleted", 0)?;
        let status = self.method_named(pair.task, "get_Status", 0)?;
        let metadata = self.runtime.metadata;
        let image = (0..metadata.image_count()).find(|&i| {
            metadata.image(i).is_some_and(|im| {
                (im.type_start..im.type_start + im.type_count).contains(&pair.task)
            })
        })?;
        self.load_ext_templates(pair.task, image).ok()?;
        self.load_ext_templates(pair.awaiter, image).ok()?;
        let template = |class: u32, method: u32| {
            self.ext_templates
                .get(&class)?
                .iter()
                .find(|t| t.method == method)
                .map(|t| t.body.clone())
        };
        let (
            Some(ExtBody::GuardedIface {
                field_path: a_path,
                iface_def: a_iface,
                slot: a_slot,
                extra_field_paths: a_extra,
                extra_param_count: 0,
                null_store: None,
                returns_bool_ne_zero: true,
                null_ret_const: Some(a_null),
                null_ret_field_path: None,
            }),
            Some(ExtBody::GuardedIface {
                field_path: s_path,
                iface_def: s_iface,
                slot: s_slot,
                extra_field_paths: s_extra,
                extra_param_count: 0,
                null_store: None,
                returns_bool_ne_zero: false,
                null_ret_const: Some(s_null),
                null_ret_field_path: None,
            }),
        ) = (
            template(pair.awaiter, is_completed),
            template(pair.task, status),
        )
        else {
            return None;
        };
        let through_task = |p: &Vec<(u32, u32)>, q: &Vec<(u32, u32)>| {
            p.split_first()
                .is_some_and(|(first, rest)| *first == (pair.awaiter, task_field) && rest == q)
        };
        let same = a_iface == s_iface
            && a_slot == s_slot
            && through_task(&a_path, &s_path)
            && a_extra.len() == s_extra.len()
            && a_extra
                .iter()
                .zip(&s_extra)
                .all(|(p, q)| through_task(p, q))
            && a_null == u64::from(s_null != 0);
        same.then_some((
            is_completed,
            Proven::IsCompleted {
                pair,
                task_field,
                status,
            },
        ))
    }
}

impl<'a> Lifter<'a> {
    /// The body `proven` gives its method, in the assembly `e` writes.
    pub fn proven_body(&self, e: &mut Emitter, proven: &Proven) -> Option<Body> {
        let metadata = self.runtime.metadata;
        // Members of a generic `UniTask<T>` are referenced on its own
        // instance `UniTask<T>` (`Awaiter<T>`).
        let on = |e: &mut Emitter, class: u32| {
            let generic = metadata
                .type_def(class)
                .is_some_and(|d| d.generic_container != crate::metadata::NONE);
            generic.then(|| {
                e.type_def_or_ref(&Ty::GenericInst {
                    def: class,
                    value_type: true,
                    args: vec![Ty::Var(0)],
                })
            })
        };
        let mut asm = il::Asm::default();
        match *proven {
            Proven::GetAwaiter { pair, ctor } => {
                let parent = on(e, pair.awaiter);
                let token = e.method_ref(ctor, parent);
                asm.ldarg(0);
                asm.newobj(token, 1);
            }
            Proven::IsCompleted {
                pair,
                task_field,
                status,
            } => {
                let start = metadata.type_def(pair.awaiter)?.field_start;
                let parent = on(e, pair.awaiter);
                let field = e.field_ref(pair.awaiter, start + task_field, parent);
                let parent = on(e, pair.task);
                let get_status = e.method_ref(status, parent);
                asm.ldarg(0);
                asm.ldflda(field);
                asm.call(get_status, false, 1, true);
                asm.ldc_i4(0);
                asm.compare(3); // cgt.un
            }
        }
        asm.ret(true);
        let (code, max_stack, clauses) = asm.finish().ok()?;
        Some(Body {
            code,
            max_stack,
            locals: 0,
            init_locals: false,
            clauses,
        })
    }
}
