use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use ghidra_decompiler::action::{Action, ActionBase, ActionGroup, ActionGroupList};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::error::Result;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::program::Program;

pub(crate) type RegisterParameters = BTreeMap<String, String>;

pub(crate) struct ParameterCapture {
    parameters: Arc<Mutex<RegisterParameters>>,
}

impl ParameterCapture {
    pub(crate) fn install(program: &mut Program) -> Self {
        let parameters = Arc::new(Mutex::new(RegisterParameters::new()));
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

    pub(crate) fn take(&self) -> RegisterParameters {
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
) -> (T, RegisterParameters) {
    let capture = ParameterCapture::install(program);
    let result = decompile(program);
    (result, capture.take())
}

struct CaptureParameters {
    base: ActionBase,
    parameters: Arc<Mutex<RegisterParameters>>,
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
            *parameters = integer_parameters(function, arch);
        }
        Ok(0)
    }
}

fn integer_parameters(function: &mut Funcdata, arch: &Architecture) -> RegisterParameters {
    let (Ok(translate), Some(symbols)) = (arch.translator(), arch.symboltab.as_deref()) else {
        return RegisterParameters::new();
    };
    let proto = function.get_func_proto_mut();
    let bindings = (0..proto.num_params(arch)).filter_map(|index| {
        let parameter = proto.get_param(index, arch)?;
        let address = parameter.get_address(arch);
        let register = translate
            .get_register_name(
                address.get_space()?,
                address.get_offset(),
                parameter.get_size(arch),
            )
            .to_ascii_lowercase();
        let [b'x' | b'w', lane @ b'0'..=b'7'] = register.as_bytes() else {
            return None;
        };
        let symbol = symbols.symbol(parameter.get_symbol().ok()?);
        let name = symbol.get_display_name();
        let lane = *lane;
        let binding =
            (!symbol.has_merge_problems() && !name.is_empty()).then(|| (register, name.to_owned()));
        Some((lane, binding))
    });
    let mut by_lane = BTreeMap::new();
    for (lane, binding) in bindings {
        by_lane
            .entry(lane)
            .and_modify(|entry| *entry = None)
            .or_insert(binding);
    }
    by_lane.into_values().flatten().collect()
}
