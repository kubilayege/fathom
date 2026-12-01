//! A Ghidra decompiler session over `libil2cpp.so`: functions with the
//! prototypes the metadata gives them, analysed into SSA p-code.

use crate::Result;
use ghidra_decompiler::address::Address;
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::database::{Database, SymbolId};
use ghidra_decompiler::flow::{ERROR_BADDATA, ERROR_UNIMPLEMENTED};
use ghidra_decompiler::fspec::{FuncProto, PrototypePieces};
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::OpId;
use ghidra_decompiler::program::Program;
use ghidra_decompiler::types::{TypeId, TypeMetatype};
use std::collections::HashMap;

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
    let mut out = CallRegisters::new();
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
    defined: HashMap<u64, SymbolId>,
    types: HashMap<Slot, TypeId>,
    /// Prototypes for indirect calls, by function and call address.
    call_protos: HashMap<u64, Vec<(u64, Proto)>>,
}

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

impl Session {
    pub fn new(library: Vec<u8>) -> Result<Self> {
        let mut program = Program::from_image("libil2cpp", library, None).map_err(err)?;
        let architecture = program.architecture();
        architecture.max_instructions = 100_000;
        architecture.flowoptions |= ERROR_BADDATA | ERROR_UNIMPLEMENTED;
        architecture.readonlypropagate = true;
        Ok(Self {
            program,
            defined: HashMap::new(),
            types: HashMap::new(),
            call_protos: HashMap::new(),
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
                let types = architecture.types_mut().map_err(err)?;
                let byte = types.get_base(1, TypeMetatype::Unknown).map_err(err)?;
                types.get_type_pointer(8, byte, 1).map_err(err)?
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

    /// Fixes the prototype of the indirect call at `callpoint` in the
    /// function at `function` (a virtual call whose method is known).
    pub fn call_proto(&mut self, function: u64, callpoint: u64, proto: &Proto) {
        let list = self.call_protos.entry(function).or_default();
        list.retain(|(c, _)| *c != callpoint);
        list.push((callpoint, proto.clone()));
    }

    /// The calls in `function` with a fixed prototype.
    pub fn fixed_calls(&self, function: u64) -> std::collections::HashSet<u64> {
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

    /// Analyses the function at `address` (defined first), whose code runs
    /// for `length` bytes and whose branches at `tail_calls` leave it, and
    /// hands the result to `read`.
    pub fn analyze<R>(
        &mut self,
        address: u64,
        length: u64,
        tail_calls: &[u64],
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
        let architecture = self.program.architecture();
        let space = architecture
            .manager
            .get_default_code_space()
            .ok_or("Missing ARM64 address space")?;
        let first = Address::new(space.clone(), address);
        let sites: Vec<Address> = tail_calls
            .iter()
            .map(|&a| Address::new(space.clone(), a))
            .collect();
        let original_flow = architecture.flowoptions;
        architecture.flowoptions |= ghidra_decompiler::flow::ERROR_OUTOFBOUNDS;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            architecture.with_function(symbol, |function, architecture| {
                if function.has_no_code() {
                    return Ok(Err("no code".to_string()));
                }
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
                if length > 0 {
                    function.follow_flow(&first, &first.add(length as i64 - 1), architecture)?;
                }
                let analysis = architecture.with_current_action(|action, architecture| {
                    action.reset(function, architecture);
                    action.perform(function, architecture)
                });
                let out = analysis
                    .map(|_| {
                        let calls = call_registers(function, architecture);
                        read(function, architecture, &calls)
                    })
                    .map_err(err);
                architecture.clear_analysis(function);
                Ok(out)
            })
        }));
        architecture.flowoptions = original_flow;
        match result {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => Err(err(e)),
            Err(_) => Err("the decompiler panicked".into()),
        }
    }
}
