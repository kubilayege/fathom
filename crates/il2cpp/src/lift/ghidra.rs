//! A Ghidra decompiler session over `libil2cpp.so`: functions with the
//! prototypes the metadata gives them, analysed into SSA p-code.

use super::splice::{Spliced, Splices};
use crate::Result;
use crate::image::EhSite;
use fathom_cil::det::HashMap;
use ghidra_decompiler::action::BREAK_START;
use ghidra_decompiler::address::Address;
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::arena::ArenaId;
use ghidra_decompiler::block::{BlockKind, FlowBlock};
use ghidra_decompiler::database::{Database, SymbolId, SymbolKind};
use ghidra_decompiler::embedded_languages::EMBEDDED_FILES;
use ghidra_decompiler::flow::{ERROR_BADDATA, ERROR_UNIMPLEMENTED, FlowInfo};
use ghidra_decompiler::fspec::{FuncProto, PrototypePieces};
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::marshal::{Decoder, XmlDecode};
use ghidra_decompiler::op::{OpId, PcodeOp, PcodeOpBank};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::program::Program;
use ghidra_decompiler::types::{TypeId, TypeMetatype};
use ghidra_decompiler::varnode::VarnodeBank;
use std::collections::BTreeSet;

/// Sentinel unmapped RAM address loaded as the opaque condition of synthetic
/// exception-dispatch `Cbranch` edges injected after throwing calls.
pub const EH_COND_ADDR: u64 = 0xffff_0000_0000_0010;
/// Sentinel unmapped RAM address loaded into `x0` at the entry of each
/// landing pad to decouple the incoming unwind exception from normal values.
pub const EH_EX_ADDR: u64 = 0xffff_0000_0000_0018;
/// 32-bit equivalents of [`EH_COND_ADDR`] and [`EH_EX_ADDR`].
pub const EH_COND_ADDR_32: u64 = 0xffff_0010;
pub const EH_EX_ADDR_32: u64 = 0xffff_0018;

pub fn is_eh_cond_addr(addr: u64) -> bool {
    matches!(addr, EH_COND_ADDR | EH_COND_ADDR_32)
}

/// AAPCS32 softfp-with-VFP prototype model for Android `armeabi-v7a`:
/// matches Ghidra's `__stdcall_softfp` parameter/return rules (core `r0`–`r3`
/// + 4-byte stack, 8-byte alignment, `r0:r1` 64-bit return, `r0` hidden sret
/// for structs > 4 bytes) while preserving VFP callee-saved `d8`–`d15`, `lr`,
/// `pc` as unaffected and caller-saved `d0`–`d7` as killed by call.
const AAPCS32_SOFTFP_XML: &str = r#"<prototype name="__aapcs32_softfp_vfp" extrapop="0" stackshift="0">
  <input>
    <pentry minsize="1" maxsize="4"><register name="r0"/></pentry>
    <pentry minsize="1" maxsize="4"><register name="r1"/></pentry>
    <pentry minsize="1" maxsize="4"><register name="r2"/></pentry>
    <pentry minsize="1" maxsize="4"><register name="r3"/></pentry>
    <pentry minsize="1" maxsize="500" align="4"><addr offset="0" space="stack"/></pentry>
    <rule><datatype name="any"/><join align="true"/></rule>
  </input>
  <output>
    <pentry minsize="1" maxsize="4" extension="inttype"><register name="r0"/></pentry>
    <pentry minsize="1" maxsize="4" extension="inttype"><register name="r1"/></pentry>
    <rule><datatype name="struct" minsize="5"/><hidden_return/></rule>
    <rule><datatype name="union" minsize="5"/><hidden_return/></rule>
    <rule><datatype name="any"/><join/></rule>
  </output>
  <unaffected>
    <register name="r4"/>
    <register name="r5"/>
    <register name="r6"/>
    <register name="r7"/>
    <register name="r8"/>
    <register name="r9"/>
    <register name="r10"/>
    <register name="r11"/>
    <register name="d8"/>
    <register name="d9"/>
    <register name="d10"/>
    <register name="d11"/>
    <register name="d12"/>
    <register name="d13"/>
    <register name="d14"/>
    <register name="d15"/>
    <register name="sp"/>
    <register name="lr"/>
    <register name="pc"/>
  </unaffected>
  <killedbycall>
    <register name="r0"/>
    <register name="r1"/>
    <register name="r2"/>
    <register name="r3"/>
    <register name="r12"/>
    <register name="d0"/>
    <register name="d1"/>
    <register name="d2"/>
    <register name="d3"/>
    <register name="d4"/>
    <register name="d5"/>
    <register name="d6"/>
    <register name="d7"/>
  </killedbycall>
</prototype>"#;

/// How a value travels in a call, as far as register assignment goes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Slot {
    Void,
    /// An integer of this many bytes.
    Int(u8),
    /// A float of 4 or 8 bytes.
    Float(u8),
    Pointer,
    /// A struct with fields (offset, slot), and its size.
    Struct(String, Vec<(u32, Slot)>, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Proto {
    pub ret: Slot,
    pub params: Vec<Slot>,
}

/// The registers each indirect call passes its arguments in, in order.
///
/// Ghidra names the call's inputs after the values passed, not after the
/// registers that carry them: an argument copied into `x0` from `x1` shows
/// up as the `x1` varnode. Only the call's prototype says where each goes.
pub type CallRegisters = HashMap<OpId, Vec<String>>;

fn call_registers(f: &Funcdata, arch: &Architecture) -> CallRegisters {
    let mut out = CallRegisters::default();
    for i in 0..f.num_calls() {
        let spec = f.call_spec(f.get_call_specs(i));
        // The inputs are built from the used trials, in trial order; the
        // trials stay after the prototype is settled.
        let trials = spec.get_active_input_ref();
        let mut registers = Vec::new();
        for t in 0..trials.get_num_trials() {
            let trial = trials.get_trial(t);
            if !trial.is_used() {
                continue;
            }
            let address = trial.get_address();
            let name = match (address.get_space(), arch.translate.as_ref()) {
                (Some(space), Some(tr)) if space.get_name() == "register" => {
                    tr.get_register_name(space, address.get_offset(), trial.get_size())
                }
                _ => String::new(),
            };
            registers.push(name);
        }
        out.insert(spec.get_op(), registers);
    }
    out
}

pub struct Session {
    program: Program,
    is_32bit: bool,
    ptr_size: i32,
    defined: HashMap<u64, SymbolId>,
    types: HashMap<Slot, TypeId>,
    /// Prototypes for indirect calls, by function and call address.
    call_protos: HashMap<u64, Vec<(u64, Proto)>>,
    /// Callee addresses known never to throw a C++ exception (e.g. `__cxa_end_catch`
    /// in IL2CPP, where caught objects are POD `Il2CppExceptionWrapper` with a
    /// trivial destructor).
    no_throw: fathom_cil::det::HashSet<u64>,
}

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

fn install_arm32_softfp_model(architecture: &mut Architecture) -> Result<()> {
    let manager = architecture.manager.clone();
    let trans = architecture.translate.clone();
    let mut decoder = XmlDecode::new(Some(&manager), 0);
    decoder.set_translate(trans.as_deref());
    decoder
        .ingest_stream(&mut AAPCS32_SOFTFP_XML.as_bytes())
        .map_err(err)?;
    let model_id = architecture.decode_proto(&mut decoder).map_err(err)?;
    architecture.set_default_model(model_id);
    Ok(())
}

/// Ghidra's AAPCS64 model with a missing part put in: once a struct of
/// floats does not fit in the registers left, every float after it goes on
/// the stack too (rule C.3). Ghidra takes away registers for the struct's
/// size only, counting 16 bytes for each, so a `float` after a `Vector3`
/// that went on the stack was read from `s7`.
fn install_arm64_model(architecture: &mut Architecture) -> Result<()> {
    let spec = EMBEDDED_FILES
        .iter()
        .find(|f| f.path.ends_with("AARCH64.cspec"))
        .and_then(|f| std::str::from_utf8(f.data).ok())
        .ok_or("no ARM64 compiler spec")?;
    let start = spec
        .find("<prototype name=\"__cdecl\"")
        .ok_or("no ARM64 prototype")?;
    let end = spec[start..]
        .find("</prototype>")
        .ok_or("no end of the ARM64 prototype")?;
    let partly = "<consume_extra storage=\"float\"/>";
    let model = &spec[start..start + end + "</prototype>".len()];
    if model.matches(partly).count() != 1 {
        return Err("another ARM64 prototype than expected".into());
    }
    let model = model
        .replace(partly, "<consume_remaining storage=\"float\"/>")
        .replace("name=\"__cdecl\"", "name=\"__aapcs64\"");
    let manager = architecture.manager.clone();
    let trans = architecture.translate.clone();
    let mut decoder = XmlDecode::new(Some(&manager), 0);
    decoder.set_translate(trans.as_deref());
    decoder.ingest_stream(&mut model.as_bytes()).map_err(err)?;
    let model_id = architecture.decode_proto(&mut decoder).map_err(err)?;
    architecture.set_default_model(model_id);
    Ok(())
}

/// Makes the analysis stop before each dead code pass, for
/// [`keep_filled_locals`]. The two passes share a name; the inner one is
/// renamed so that each can be found.
fn stop_before_dead_code(architecture: &mut Architecture) -> Result<()> {
    architecture
        .with_current_action(|action, _| {
            let inner = action.get_sub_action("mainloop:deadcode").map(|a| {
                a.base_mut().name = "innerdeadcode".to_string();
                a.base_mut().breakpoint |= BREAK_START;
            });
            let outer = action
                .get_sub_action("fullloop:deadcode")
                .map(|a| a.base_mut().breakpoint |= BREAK_START);
            Ok(inner.and(outer).is_some())
        })
        .map_err(err)?
        .then_some(())
        .ok_or_else(|| "no dead code pass to stop at".to_string().into())
}

/// Turns off the rules that make a computation of doubles one of floats when
/// its result is stored as a float, and that drop a rounding to float: the
/// numbers they give differ in the last bits.
fn keep_float_widths(architecture: &mut Architecture) -> Result<()> {
    let off = architecture
        .with_current_action(|action, _| {
            Ok(action.disable_rule("subfloat_convert") && action.disable_rule("floatcast"))
        })
        .map_err(err)?;
    off.then_some(())
        .ok_or_else(|| "no float rules to turn off".to_string().into())
}

/// Runs the current action to its end.
fn run_action(
    function: &mut Funcdata,
    architecture: &mut Architecture,
) -> ghidra_decompiler::error::Result<i32> {
    architecture.with_current_action(|action, architecture| {
        action.reset(function, architecture);
        loop {
            let result = action.perform(function, architecture)?;
            if result >= 0 {
                return Ok(result);
            }
            keep_filled_locals(function);
        }
    })
}

/// Counts what a call leaves in a local passed to it by address as written.
///
/// Ghidra drops the values a method leaves in memory a later call may read
/// when they come from nothing but unset stack. A local only ever filled
/// through its address is such stack to it, so `SinCos(a, out s, out c);
/// view.up = new(s, c); view.Project(…)` lost its second statement.
fn keep_filled_locals(function: &mut Funcdata) {
    let mut filled = Vec::new();
    let mut cur = function.begin_op_alive();
    while let Some(id) = cur {
        let op = function.op(id);
        if op.code() == OpCode::Indirect
            && !op.is_indirect_store()
            && let Some(out) = op.get_out()
            && !function.vn(out).is_direct_write()
            && function
                .vn(out)
                .get_space()
                .is_some_and(|s| s.get_name() == "stack")
        {
            filled.push(out);
        }
        cur = function.obank.next_in_list(id, PcodeOp::INSERT_LIST);
    }
    for &v in &filled {
        function.vn_mut(v).set_direct_write();
    }
    while let Some(v) = filled.pop() {
        for op in function.vn(v).descend().to_vec() {
            if let Some(out) = function.op(op).get_out()
                && !function.vn(out).is_direct_write()
            {
                function.vn_mut(out).set_direct_write();
                filled.push(out);
            }
        }
    }
}

fn set_arm_tmode(architecture: &mut Architecture, address: u64, length: u64, thumb: bool) {
    let Some(space) = architecture.manager.get_default_code_space() else {
        return;
    };
    let Some(ctx) = architecture.context.as_ref() else {
        return;
    };
    let Ok(mut ctx) = ctx.lock() else {
        return;
    };
    let start = Address::new(space, address);
    let end = if length > 0 {
        start.add(length as i64)
    } else {
        Address::invalid()
    };
    let _ = ctx.set_variable_region("TMode", &start, &end, u32::from(thumb));
}

impl Session {
    pub fn new(library: Vec<u8>) -> Result<Self> {
        let mut program = Program::from_image("libil2cpp", library, None).map_err(err)?;
        let architecture = program.architecture();
        architecture.max_instructions = 100_000;
        architecture.flowoptions |= ERROR_BADDATA | ERROR_UNIMPLEMENTED;
        architecture.readonlypropagate = true;
        let ptr_size = architecture
            .manager
            .get_default_code_space()
            .map_or(8, |s| s.get_addr_size() as i32);
        let is_32bit = ptr_size == 4;
        if is_32bit {
            if install_arm32_softfp_model(architecture).is_err()
                && let Some(softfp) = architecture.get_model("__stdcall_softfp")
            {
                architecture.set_default_model(softfp);
            }
        } else if program.language_id().starts_with("AARCH64") {
            install_arm64_model(program.architecture())?;
        }
        stop_before_dead_code(program.architecture())?;
        keep_float_widths(program.architecture())?;
        Ok(Self {
            program,
            is_32bit,
            ptr_size,
            defined: HashMap::default(),
            types: HashMap::default(),
            call_protos: HashMap::default(),
            no_throw: fathom_cil::det::HashSet::default(),
        })
    }

    fn ty(&mut self, slot: &Slot) -> Result<TypeId> {
        if let Some(&t) = self.types.get(slot) {
            return Ok(t);
        }
        let architecture = self.program.architecture();
        let made = match slot {
            Slot::Void => architecture
                .types_mut()
                .map_err(err)?
                .get_type_void()
                .map_err(err)?,
            Slot::Int(size) => architecture
                .types_mut()
                .map_err(err)?
                .get_base(i32::from(*size), TypeMetatype::Int)
                .map_err(err)?,
            Slot::Float(size) => architecture
                .types_mut()
                .map_err(err)?
                .get_base(i32::from(*size), TypeMetatype::Float)
                .map_err(err)?,
            Slot::Pointer => {
                let ptr_size = self.ptr_size;
                let types = architecture.types_mut().map_err(err)?;
                let byte = types.get_base(1, TypeMetatype::Unknown).map_err(err)?;
                types.get_type_pointer(ptr_size, byte, 1).map_err(err)?
            }
            Slot::Struct(name, fields, size) => {
                let field_types: Vec<(u32, TypeId)> = fields
                    .iter()
                    .map(|(offset, slot)| Ok((*offset, self.ty(slot)?)))
                    .collect::<Result<_>>()?;
                let architecture = self.program.architecture();
                let types = architecture.types_mut().map_err(err)?;
                let layout = types.get_type_struct(name).map_err(err)?;
                if types.get(layout).get_size() == 0 {
                    let mut list: Vec<_> = field_types
                        .iter()
                        .enumerate()
                        .map(|(i, (offset, t))| {
                            ghidra_decompiler::types::TypeField::new(
                                *offset as i32,
                                -1,
                                &format!("f{i}"),
                                *t,
                            )
                        })
                        .collect();
                    types
                        .assign_raw_fields_struct(layout, &mut list, &mut [])
                        .map_err(err)?;
                }
                if types.get(layout).get_size() != *size as i32 {
                    return Err(format!("struct {name} laid out to another size"));
                }
                layout
            }
        };
        self.types.insert(slot.clone(), made);
        Ok(made)
    }

    /// Names the function at `address` and fixes its prototype.
    pub fn define(&mut self, address: u64, name: &str, proto: Option<&Proto>) -> Result<SymbolId> {
        let symbol = match self.defined.get(&address) {
            Some(&symbol) => symbol,
            None => {
                let architecture = self.program.architecture();
                let space = architecture
                    .manager
                    .get_default_code_space()
                    .ok_or("Missing ARM64 address space")?;
                let position = Address::new(space, address);
                let symbols = architecture.symboltab_mut().map_err(err)?;
                let scope = symbols.get_global_scope().ok_or("Missing global scope")?;
                let symbol = match symbols.scope_find_function(scope, &position) {
                    Some(symbol) => symbol,
                    None => Database::scope_add_function(architecture, scope, &position, name)
                        .map_err(err)?,
                };
                self.defined.insert(address, symbol);
                symbol
            }
        };
        if let Some(proto) = proto {
            let outtype = self.ty(&proto.ret)?;
            let intypes = proto
                .params
                .iter()
                .map(|p| self.ty(p))
                .collect::<Result<Vec<_>>>()?;
            let architecture = self.program.architecture();
            let model = architecture.defaultfp;
            let pieces = PrototypePieces {
                model,
                name: name.to_string(),
                outtype: Some(outtype),
                innames: (0..intypes.len()).map(|i| format!("a{i}")).collect(),
                intypes,
                first_var_arg_slot: -1,
            };
            architecture
                .with_function(symbol, |function, architecture| {
                    function
                        .get_func_proto_mut()
                        .set_pieces(&pieces, architecture)
                })
                .map_err(err)?;
        }
        Ok(symbol)
    }

    /// A copy of the prototype of the function at `address` (defined).
    pub fn proto_snapshot(&mut self, address: u64) -> Result<FuncProto> {
        let symbol = *self.defined.get(&address).ok_or("function not defined")?;
        self.program
            .architecture()
            .with_function(symbol, |function, _| {
                let mut saved = FuncProto::new();
                saved.copy(function.get_func_proto())?;
                Ok(saved)
            })
            .map_err(err)
    }

    /// Puts back a prototype taken by `proto_snapshot`.
    pub fn proto_restore(&mut self, address: u64, saved: &FuncProto) -> Result<()> {
        let symbol = *self.defined.get(&address).ok_or("function not defined")?;
        self.program
            .architecture()
            .with_function(symbol, |function, _| {
                function.get_func_proto_mut().copy(saved)?;
                Ok(())
            })
            .map_err(err)
    }

    /// Fixes the prototype of the indirect call at `callpoint` in the
    /// function at `function` (a virtual call whose method is known).
    pub fn call_proto(&mut self, function: u64, callpoint: u64, proto: &Proto) {
        let list = self.call_protos.entry(function).or_default();
        list.retain(|(c, _)| *c != callpoint);
        list.push((callpoint, proto.clone()));
    }

    /// The calls in `function` with a fixed prototype.
    pub fn fixed_calls(&self, function: u64) -> fathom_cil::det::HashSet<u64> {
        self.call_protos
            .get(&function)
            .map(|l| l.iter().map(|(c, _)| *c).collect())
            .unwrap_or_default()
    }

    /// Marks the function at `address` as never returning.
    pub fn set_no_return(&mut self, address: u64) -> Result<()> {
        let symbol = self.define(address, &format!("noreturn_{address:x}"), None)?;
        self.program
            .architecture()
            .with_function(symbol, |function, _| {
                function.get_func_proto_mut().set_no_return(true);
                Ok(())
            })
            .map_err(err)
    }

    /// Marks the function at `address` as never throwing a C++ exception
    /// (suppresses synthetic `.eh_frame` exception edges on direct calls to it).
    pub fn set_no_throw(&mut self, address: u64) {
        self.no_throw.insert(address);
    }

    /// Analyses the function at `address` (defined first), whose code runs
    /// for `length` bytes and whose branches at `tail_calls` leave it, and
    /// hands the result to `read`. When `eh_sites` is non-empty, landing pads
    /// with `action > 0` are included in the CFG via synthetic exception edges.
    /// The calls in `splices` are analysed as the code they reach.
    #[allow(clippy::too_many_arguments)]
    pub fn analyze<R>(
        &mut self,
        address: u64,
        length: u64,
        thumb: bool,
        tail_calls: &[u64],
        eh_sites: &[EhSite],
        splices: &Splices,
        read: impl FnOnce(&Funcdata, &Architecture, &CallRegisters) -> R,
    ) -> Result<R> {
        let symbol = *self.defined.get(&address).ok_or("function not defined")?;
        // The fixed prototypes of indirect calls.
        let mut call_pieces = Vec::new();
        for (callpoint, proto) in self.call_protos.get(&address).cloned().unwrap_or_default() {
            let outtype = self.ty(&proto.ret)?;
            let intypes = proto
                .params
                .iter()
                .map(|p| self.ty(p))
                .collect::<Result<Vec<_>>>()?;
            let model = self.program.architecture().defaultfp;
            call_pieces.push((
                callpoint,
                PrototypePieces {
                    model,
                    name: format!("call_{callpoint:x}"),
                    outtype: Some(outtype),
                    innames: (0..intypes.len()).map(|i| format!("a{i}")).collect(),
                    intypes,
                    first_var_arg_slot: -1,
                },
            ));
        }
        let is_32bit = self.is_32bit;
        let architecture = self.program.architecture();
        if is_32bit {
            set_arm_tmode(architecture, address, length, thumb);
        }
        let space = architecture
            .manager
            .get_default_code_space()
            .ok_or("Missing code address space")?;
        let first = Address::new(space.clone(), address);
        let sites: Vec<Address> = tail_calls
            .iter()
            .map(|&a| Address::new(space.clone(), a))
            .collect();
        let original_flow = architecture.flowoptions;
        let no_throw = &self.no_throw;
        architecture.flowoptions |= ghidra_decompiler::flow::ERROR_OUTOFBOUNDS;
        let code = architecture.translate.clone();
        if !splices.is_empty()
            && let Some(code) = &code
        {
            architecture.translate = Some(std::sync::Arc::new(Spliced {
                code: code.clone(),
                splices: splices.clone(),
            }));
        }
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            architecture.with_function(symbol, |function, architecture| {
                if function.has_no_code() {
                    return Ok(Err("no code".to_string()));
                }
                let first_new = architecture.symboltab_mut()?.symbols.next_id();
                if function.is_proc_started() {
                    architecture.clear_analysis(function);
                }
                for site in &sites {
                    function
                        .get_override()
                        .insert_flow_override(site, "callreturn")?;
                }
                for (callpoint, pieces) in &call_pieces {
                    let Some(model) = pieces.model else { continue };
                    let mut proto = FuncProto::new();
                    let void = architecture.types_mut()?.get_type_void()?;
                    proto.set_internal(model, void, architecture);
                    proto.set_pieces(pieces, architecture)?;
                    let at = Address::new(space.clone(), *callpoint);
                    function
                        .get_override()
                        .insert_proto_override(&at, Box::new(proto));
                }
                let mut injected_eh = false;
                if length > 0 {
                    if eh_sites.is_empty() {
                        function.follow_flow(
                            &first,
                            &first.add(length as i64 - 1),
                            architecture,
                        )?;
                    } else {
                        injected_eh = follow_flow_with_eh(
                            function,
                            &first,
                            address,
                            length,
                            eh_sites,
                            splices,
                            no_throw,
                            architecture,
                        )?;
                    }
                }
                let mut analysis = run_action(function, architecture);
                // Ghidra's ActionRestartGroup calls clear_analysis and re-runs
                // plain follow_flow (without our EH landing pads) when it
                // learns a dead-code delay or prototype override. Because
                // those overrides persist in `function.get_override()`,
                // re-running follow_flow_with_eh once after a restart keeps
                // both the learned overrides and the EH CFG intact.
                if injected_eh {
                    for _ in 0..3 {
                        if analysis.is_err() || has_eh_sentinel(function) {
                            break;
                        }
                        architecture.clear_analysis(function);
                        follow_flow_with_eh(
                            function,
                            &first,
                            address,
                            length,
                            eh_sites,
                            splices,
                            no_throw,
                            architecture,
                        )?;
                        analysis = run_action(function, architecture);
                    }
                    if analysis.is_ok() && !has_eh_sentinel(function) {
                        reclaim_function(function, architecture, first_new)?;
                        return Ok(Err("exception handling analysis restarted".to_string()));
                    }
                }
                let out = analysis
                    .map(|_| {
                        let calls = call_registers(function, architecture);
                        read(function, architecture, &calls)
                    })
                    .map_err(err);
                reclaim_function(function, architecture, first_new)?;
                Ok(out)
            })
        }));
        architecture.flowoptions = original_flow;
        architecture.translate = code;
        match result {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => Err(err(e)),
            Err(_) => Err("the decompiler panicked".into()),
        }
    }
}

fn reclaim_function(
    function: &mut Funcdata,
    architecture: &mut Architecture,
    first_new: SymbolId,
) -> ghidra_decompiler::error::Result<()> {
    let translator = architecture.translator()?;
    architecture.clear_analysis(function);

    // Drop unlocked base globals inferred during this method so the global
    // symbol table does not grow unboundedly across 100k+ method builds.
    if let Some(global) = architecture.symboltab_mut()?.get_global_scope() {
        let symbols = architecture.symboltab_mut()?;
        for index in first_new.index()..symbols.symbols.capacity_ids() {
            let id = SymbolId::from_index(index);
            let inferred = symbols.symbols.try_get(id).is_some_and(|symbol| {
                symbol.scope == global
                    && matches!(symbol.kind, SymbolKind::Base)
                    && !symbol.is_type_locked()
                    && !symbol.is_name_locked()
            });
            if inferred {
                symbols.scope_remove_symbol(global, id);
            }
        }
    }

    // Upstream arenas leave tombstones on clear; reset the transient banks so
    // cached function symbols do not retain peak per-method allocations.
    function.vbank = VarnodeBank::new(&architecture.manager, translator.as_ref());
    function.obank = PcodeOpBank::new();
    function.highs = Default::default();
    function.groups = Default::default();
    function.callspecs = Default::default();
    function.qlst = Vec::new();
    function.heritage = Default::default();
    function.covermerge = Default::default();
    if function.jumpvec.is_empty() {
        function.jumptables = Default::default();
    }
    if function.blocks.capacity_ids() > 2 {
        function.blocks = Default::default();
        function.bblocks = function
            .blocks
            .alloc(FlowBlock::new_graph_kind(BlockKind::Graph));
        function.sblocks = function
            .blocks
            .alloc(FlowBlock::new_graph_kind(BlockKind::Graph));
    }
    Ok(())
}

fn has_eh_sentinel(f: &Funcdata) -> bool {
    let mut cur = f.begin_op_alive();
    while let Some(o) = cur {
        let op = f.op(o);
        for i in 0..op.num_input() {
            let vn = f.vn(op.get_in(i));
            if vn.get_space().is_some_and(|s| s.get_name() == "ram")
                && matches!(
                    vn.get_offset(),
                    EH_COND_ADDR | EH_EX_ADDR | EH_COND_ADDR_32 | EH_EX_ADDR_32
                )
            {
                return true;
            }
        }
        cur = f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
    }
    false
}

/// Runs `FlowInfo` over both the normal function entry and every `action > 0`
/// exception landing pad in `eh_sites`, wiring synthetic exception-dispatch
/// edges from covered calls to their landing pads before building basic blocks.
/// Returns `true` when at least one synthetic EH edge was injected.
#[allow(clippy::too_many_arguments)]
fn follow_flow_with_eh(
    function: &mut Funcdata,
    first: &Address,
    address: u64,
    length: u64,
    eh_sites: &[EhSite],
    splices: &Splices,
    no_throw: &fathom_cil::det::HashSet<u64>,
    architecture: &mut Architecture,
) -> ghidra_decompiler::error::Result<bool> {
    let space = first
        .get_space()
        .cloned()
        .ok_or_else(|| ghidra_decompiler::error::Error::Lowlevel("missing code space".into()))?;
    let ram = architecture
        .manager
        .get_default_data_space()
        .unwrap_or_else(|| space.clone());
    let catch_lps: BTreeSet<u64> = eh_sites
        .iter()
        .filter(|s| s.action > 0)
        .map(|s| s.landing_pad)
        .collect();
    if catch_lps.is_empty() {
        function.follow_flow(first, &first.add(length as i64 - 1), architecture)?;
        return Ok(false);
    }
    let end_va = address + length;
    for &lp in &catch_lps {
        if !(address..end_va).contains(&lp) && !splices.holds(lp) {
            return Err(ghidra_decompiler::error::Error::Lowlevel(format!(
                "landing pad {lp:#x} out of function bounds [{address:#x}, {end_va:#x})"
            )));
        }
    }
    let fl = architecture.flowoptions;
    let mut flow = FlowInfo::new(function);
    // With copies of other code past the method, the translator tells what
    // is outside both.
    let last = Address::new(space.clone(), (end_va - 1).max(splices.end()));
    flow.set_range(first, &last);
    flow.set_flags(fl);
    flow.set_maximum_instructions(architecture.max_instructions);
    flow.generate_ops(function, architecture)?;
    for &lp in &catch_lps {
        let lp_addr = Address::new(space.clone(), lp);
        function.baseaddr = lp_addr;
        flow.generate_ops(function, architecture)?;
    }
    function.baseaddr = first.clone();

    let ptr_size = space.get_addr_size() as i32;
    let is_32bit = ptr_size == 4;
    let eh_cond = if is_32bit {
        EH_COND_ADDR_32
    } else {
        EH_COND_ADDR
    };
    let eh_ex = if is_32bit { EH_EX_ADDR_32 } else { EH_EX_ADDR };
    let (r0_name, r1_name) = if is_32bit { ("r0", "r1") } else { ("x0", "x1") };

    // Register locations for incoming unwind arguments (x0/r0 = exception object,
    // x1/r1 = type selector).
    let (x0_addr, x1_addr) = {
        let tr = architecture.translate.as_ref().ok_or_else(|| {
            ghidra_decompiler::error::Error::Lowlevel("missing translator".into())
        })?;
        let r0 = tr.get_register(r0_name)?;
        let r1 = tr.get_register(r1_name)?;
        let s0 = r0.space.ok_or_else(|| {
            ghidra_decompiler::error::Error::Lowlevel("missing r0/x0 register space".into())
        })?;
        let s1 = r1.space.ok_or_else(|| {
            ghidra_decompiler::error::Error::Lowlevel("missing r1/x1 register space".into())
        })?;
        (Address::new(s0, r0.offset), Address::new(s1, r1.offset))
    };

    // Prepend `x0 = Load(ram, EH_EX_ADDR); x1 = 1` to each catch landing pad
    // so Ghidra decouples `x0` from normal return values and constant-folds
    // the `w1 == 1` selector check.
    for &lp in &catch_lps {
        let lp_addr = Address::new(space.clone(), lp);
        let lp_first = flow.target(&lp_addr, function)?;
        let mut prev = None;
        let mut cur = function.obank.begin_dead();
        while let Some(op) = cur {
            if op == lp_first {
                break;
            }
            prev = Some(op);
            cur = function.obank.next_in_list(op, PcodeOp::INSERT_LIST);
        }
        let Some(prev_op) = prev else {
            return Err(ghidra_decompiler::error::Error::Lowlevel(
                "landing pad coincides with function entry".into(),
            ));
        };
        let load_ex = function.new_op(2, &lp_addr);
        function.op_set_opcode(load_ex, OpCode::Load, architecture);
        let ram_vn = function.new_varnode_space(&ram, architecture);
        let ex_addr_vn = function.new_constant(ptr_size, eh_ex, architecture);
        function.op_set_input(load_ex, ram_vn, 0)?;
        function.op_set_input(load_ex, ex_addr_vn, 1)?;
        let _ = function.new_varnode_out(ptr_size, &x0_addr, load_ex, architecture)?;

        let set_sel = function.new_op(1, &lp_addr);
        function.op_set_opcode(set_sel, OpCode::Copy, architecture);
        let one_vn = function.new_constant(ptr_size, 1, architecture);
        function.op_set_input(set_sel, one_vn, 0)?;
        let _ = function.new_varnode_out(ptr_size, &x1_addr, set_sel, architecture)?;

        function.op_dead_insert_after(load_ex, prev_op)?;
        function.op_dead_insert_after(set_sel, load_ex)?;
        function.op_mut(lp_first).clear_flag(PcodeOp::STARTBASIC);
        function.op_mark_start_basic(load_ex);
        function.op_mark_start_instruction(load_ex);
        flow.update_target(lp_first, load_ex, function);
    }

    // Split basic blocks at every `action > 0` call-site start so instructions
    // before a `try` block stay in a separate basic block outside `try`.
    for site in eh_sites {
        if site.action > 0
            && site.start != address
            && ((address..end_va).contains(&site.start) || splices.holds(site.start))
        {
            let start_addr = Address::new(space.clone(), site.start);
            if let Ok(op) = flow.target(&start_addr, function) {
                function.op_mark_start_basic(op);
            }
        }
    }

    // Collect every call covered by an `action > 0` call-site and insert a
    // synthetic conditional branch to its landing pad immediately after it.
    let mut edges: Vec<(OpId, Address, u64)> = Vec::new();
    let mut cur = function.obank.begin_dead();
    while let Some(op) = cur {
        let next = function.obank.next_in_list(op, PcodeOp::INSERT_LIST);
        let pcop = function.op(op);
        if matches!(pcop.code(), OpCode::Call | OpCode::Callind) {
            let is_nothrow = pcop.code() == OpCode::Call && pcop.num_input() > 0 && {
                let v = function.vn(pcop.get_in(0));
                let target_va = if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
                    let id =
                        ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
                    function.call_spec(id).get_entry_address().get_offset()
                } else {
                    v.get_offset()
                };
                no_throw.contains(&target_va)
            };
            if !is_nothrow {
                let call_addr = pcop.get_addr().clone();
                let va = call_addr.get_offset();
                if let Some(site) = eh_sites
                    .iter()
                    .find(|s| s.action > 0 && va >= s.start && va < s.end)
                {
                    edges.push((op, call_addr, site.landing_pad));
                }
            }
        }
        cur = next;
    }

    let edge_count = edges.len();
    for (call_op, call_addr, lp) in edges {
        let next_dead = function.obank.next_in_list(call_op, PcodeOp::INSERT_LIST);
        let fallthru = if let Some(n) = next_dead
            && !function.op(n).is_instruction_start()
        {
            n
        } else {
            flow.target(&call_addr.add(4), function)?
        };
        let cond_op = function.new_op(2, &call_addr);
        function.op_set_opcode(cond_op, OpCode::Load, architecture);
        let ram_vn = function.new_varnode_space(&ram, architecture);
        let cond_addr_vn = function.new_constant(ptr_size, eh_cond, architecture);
        function.op_set_input(cond_op, ram_vn, 0)?;
        function.op_set_input(cond_op, cond_addr_vn, 1)?;
        let cond_out = function.new_unique_out(1, cond_op, architecture)?;

        let cbranch = function.new_op(2, &call_addr);
        function.op_set_opcode(cbranch, OpCode::Cbranch, architecture);
        let lp_addr = Address::new(space.clone(), lp);
        let lp_ref = function.new_code_ref(&lp_addr, architecture);
        function.op_set_input(cbranch, lp_ref, 0)?;
        function.op_set_input(cbranch, cond_out, 1)?;

        function.op_dead_insert_after(cond_op, call_op)?;
        function.op_dead_insert_after(cbranch, cond_op)?;
        function.op_mark_start_basic(fallthru);
    }

    function.size = flow.get_size();
    flow.generate_blocks(function, architecture)?;
    function.flags |= Funcdata::BLOCKS_GENERATED;
    function.switch_over_jump_tables(&flow, architecture)?;
    if flow.has_unimplemented() {
        function.flags |= Funcdata::UNIMPLEMENTED_PRESENT;
    }
    if flow.has_bad_data() {
        function.flags |= Funcdata::BADDATA_PRESENT;
    }
    Ok(edge_count > 0)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Where [`elf_of`] puts the code.
    pub(crate) const AT: usize = 0x200;

    /// An ARM64 library with `code` alone in it.
    pub(crate) fn elf_of(code: &[u32]) -> Vec<u8> {
        let mut elf = vec![0u8; 0x1000];
        let mut put = |at: usize, bytes: &[u8]| elf[at..at + bytes.len()].copy_from_slice(bytes);
        put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        put(16, &3u16.to_le_bytes()); // ET_DYN
        put(18, &183u16.to_le_bytes()); // EM_AARCH64
        put(20, &1u32.to_le_bytes());
        put(0x20, &0x40u64.to_le_bytes()); // program headers
        put(0x34, &0x40u16.to_le_bytes());
        put(0x36, &56u16.to_le_bytes());
        put(0x38, &1u16.to_le_bytes());
        put(0x40, &1u32.to_le_bytes()); // PT_LOAD
        put(0x44, &5u32.to_le_bytes()); // R | X
        put(0x60, &0x1000u64.to_le_bytes()); // size in the file
        put(0x68, &0x1000u64.to_le_bytes()); // and in memory
        put(0x70, &0x1000u64.to_le_bytes());
        // Ghidra reads the sections: the code, and their names.
        put(0x28, &0x100u64.to_le_bytes());
        put(0x3a, &64u16.to_le_bytes());
        put(0x3c, &3u16.to_le_bytes());
        put(0x3e, &2u16.to_le_bytes());
        put(0x1c0, b"\0.text\0.shstrtab\0");
        for (at, name, kind, flags, start, size) in [
            (0x140, 1u32, 1u32, 6u64, AT as u64, 0xe00u64),
            (0x180, 7, 3, 0, 0x1c0, 17),
        ] {
            put(at, &name.to_le_bytes());
            put(at + 4, &kind.to_le_bytes());
            put(at + 8, &flags.to_le_bytes());
            put(at + 16, &start.to_le_bytes());
            put(at + 24, &start.to_le_bytes());
            put(at + 32, &size.to_le_bytes());
            put(at + 48, &1u64.to_le_bytes());
        }
        for (i, word) in code.iter().enumerate() {
            put(AT + 4 * i, &word.to_le_bytes());
        }
        elf
    }

    /// Analyses `code`, one function.
    pub(crate) fn analyzed<R>(code: &[u32], proto: &Proto, read: impl FnOnce(&Funcdata) -> R) -> R {
        let mut session = Session::new(elf_of(code)).unwrap();
        session.define(AT as u64, "f", Some(proto)).unwrap();
        let length = 4 * code.len() as u64;
        session
            .analyze(
                AT as u64,
                length,
                false,
                &[],
                &[],
                &Splices::default(),
                |f, _, _| read(f),
            )
            .unwrap()
    }

    /// `(float)(x * (double)n + (double)n)`: computed in double, then rounded.
    #[test]
    fn arithmetic_of_doubles_is_not_narrowed_to_float() {
        let code = [
            0x1e22_c000, // fcvt d0, s0
            0x9e62_0001, // scvtf d1, x0
            0x1e61_0800, // fmul d0, d0, d1
            0x1e61_2800, // fadd d0, d0, d1
            0x1e62_4000, // fcvt s0, d0
            0xd65f_03c0, // ret
        ];
        let proto = Proto {
            ret: Slot::Float(4),
            params: vec![Slot::Float(4), Slot::Int(8)],
        };
        let widths = analyzed(&code, &proto, |f| {
            let mut widths = Vec::new();
            let mut id = f.begin_op_alive();
            while let Some(o) = id {
                let op = f.op(o);
                if matches!(op.code(), OpCode::FloatMult | OpCode::FloatAdd) {
                    widths.push(f.vn(op.get_out().unwrap()).get_size());
                }
                id = f.obank.next_in_list(o, PcodeOp::INSERT_LIST);
            }
            widths
        });
        assert_eq!(widths, [8, 8]);
    }
}
