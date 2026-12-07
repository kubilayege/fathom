use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use ghidra_decompiler::action::{Action, ActionBase, ActionGroup, ActionGroupList};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::error::Result;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::program::Program;

pub(crate) type RegisterParameters = BTreeMap<String, String>;

#[derive(Default)]
pub(crate) struct CapturedParameters {
    pub(crate) integer: RegisterParameters,
    pub(crate) float: RegisterParameters,
}

pub(crate) struct ParameterCapture {
    parameters: Arc<Mutex<CapturedParameters>>,
}

impl ParameterCapture {
    pub(crate) fn install(program: &mut Program) -> Self {
        let parameters = Arc::new(Mutex::new(CapturedParameters::default()));
        let actions = &mut program.architecture().allacts;
        if let Some(name) = actions.currentact.clone()
            && let Some(action) = actions.actionmap.remove(&name)
        {
            // Observe the same completed analysis the printer uses, before its symbols are cleared.
            let mut observed = ActionGroup::new(0, &name);
            observed.add_action(action);
            observed.add_action(Box::new(CaptureParameters {
                base: ActionBase::new(0, "capture-register-parameters", ""),
                parameters: Arc::clone(&parameters),
            }));
            actions.register_action(&name, Box::new(observed));
        }
        Self { parameters }
    }

    pub(crate) fn take(&self) -> CapturedParameters {
        self.parameters
            .lock()
            .ok()
            .map(|mut parameters| std::mem::take(&mut *parameters))
            .unwrap_or_default()
    }
}

pub(crate) fn capture<T>(
    program: &mut Program,
    decompile: impl FnOnce(&mut Program) -> T,
) -> (T, CapturedParameters) {
    let capture = ParameterCapture::install(program);
    let result = decompile(program);
    (result, capture.take())
}

struct CaptureParameters {
    base: ActionBase,
    parameters: Arc<Mutex<CapturedParameters>>,
}

impl Action for CaptureParameters {
    fn base(&self) -> &ActionBase {
        &self.base
    }

    fn base_mut(&mut self) -> &mut ActionBase {
        &mut self.base
    }

    fn clone_action(&self, _groups: &ActionGroupList) -> Option<Box<dyn Action>> {
        None
    }

    fn apply(&mut self, function: &mut Funcdata, arch: &mut Architecture) -> Result<i32> {
        if let Ok(mut parameters) = self.parameters.lock() {
            *parameters = register_parameters(function, arch);
        }
        Ok(0)
    }
}

fn register_parameters(function: &mut Funcdata, arch: &Architecture) -> CapturedParameters {
    let (Ok(translate), Some(symbols)) = (arch.translator(), arch.symboltab.as_deref()) else {
        return CapturedParameters::default();
    };
    let proto = function.get_func_proto_mut();
    let mut int_lanes: BTreeMap<u8, Option<(String, String)>> = BTreeMap::new();
    let mut float_lanes: BTreeMap<u8, Option<(String, String)>> = BTreeMap::new();
    for index in 0..proto.num_params(arch) {
        let Some(parameter) = proto.get_param(index, arch) else {
            continue;
        };
        let address = parameter.get_address(arch);
        let Some(space) = address.get_space() else {
            continue;
        };
        let register = translate
            .get_register_name(space, address.get_offset(), parameter.get_size(arch))
            .to_ascii_lowercase();
        let (target_map, lane) = match register.as_bytes() {
            [b'x' | b'w', lane @ b'0'..=b'7'] => (&mut int_lanes, *lane),
            [b'r', lane @ b'0'..=b'3'] => (&mut int_lanes, *lane),
            [b's' | b'd', lane @ b'0'..=b'7'] => (&mut float_lanes, *lane),
            _ => continue,
        };
        let Ok(sym_id) = parameter.get_symbol() else {
            continue;
        };
        let symbol = symbols.symbol(sym_id);
        let name = symbol.get_display_name();
        let binding =
            (!symbol.has_merge_problems() && !name.is_empty()).then(|| (register, name.to_owned()));
        target_map
            .entry(lane)
            .and_modify(|entry| *entry = None)
            .or_insert(binding);
    }
    CapturedParameters {
        integer: int_lanes.into_values().flatten().collect(),
        float: float_lanes.into_values().flatten().collect(),
    }
}
