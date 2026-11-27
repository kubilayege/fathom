use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::database::SymbolId;
use ghidra_decompiler::error::{Error, Result};
use ghidra_decompiler::fspec::{ParameterPieces, PrototypePieces, assign_storage_glb};
use ghidra_decompiler::types::{TypeField, TypeMetatype};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum HfaReturn {
    Vector2,
    Vector3,
    Vector4,
    Quaternion,
    Rect,
    Color,
}

impl HfaReturn {
    pub(crate) fn parse(text: &str) -> Option<Self> {
        Some(match text {
            "UnityEngine.Vector2" => Self::Vector2,
            "UnityEngine.Vector3" => Self::Vector3,
            "UnityEngine.Vector4" => Self::Vector4,
            "UnityEngine.Quaternion" => Self::Quaternion,
            "UnityEngine.Rect" => Self::Rect,
            "UnityEngine.Color" => Self::Color,
            _ => return None,
        })
    }

    pub(crate) fn output(self, architecture: &mut Architecture) -> Result<ParameterPieces> {
        let (name, members): (_, &[_]) = match self {
            Self::Vector2 => ("Vector2", &["x", "y"]),
            Self::Vector3 => ("Vector3", &["x", "y", "z"]),
            Self::Vector4 => ("Vector4", &["x", "y", "z", "w"]),
            Self::Quaternion => ("Quaternion", &["x", "y", "z", "w"]),
            Self::Rect => ("Rect", &["x", "y", "width", "height"]),
            Self::Color => ("Color", &["r", "g", "b", "a"]),
        };
        let types = architecture.types_mut()?;
        let float = types.get_base(4, TypeMetatype::Float)?;
        let layout = types.get_type_struct(name)?;
        if types.get(layout).get_size() == 0 {
            let mut fields: Vec<_> = members
                .iter()
                .map(|member| TypeField::new(0, -1, member, float))
                .collect();
            types.assign_raw_fields_struct(layout, &mut fields, &mut [])?;
        }

        // The AArch64 compiler spec assigns a homogeneous float aggregate to s0..s3.
        let model = architecture
            .defaultfp
            .ok_or_else(|| Error::Lowlevel("Missing ARM64 prototype model".into()))?;
        let proto = PrototypePieces {
            model: Some(model),
            outtype: Some(layout),
            first_var_arg_slot: -1,
            ..Default::default()
        };
        let mut pieces = Vec::new();
        assign_storage_glb(model, &proto, &mut pieces, false, architecture)?;
        pieces
            .into_iter()
            .next()
            .ok_or_else(|| Error::Lowlevel("Missing ARM64 aggregate return storage".into()))
    }
}

pub(crate) fn lock_output(
    architecture: &mut Architecture,
    symbol: SymbolId,
    output: &ParameterPieces,
) -> Result<()> {
    architecture.with_function(symbol, |function, architecture| {
        let proto = function.get_func_proto_mut();
        proto.set_output(output, architecture)?;
        proto.set_output_lock(true, architecture);
        Ok(())
    })
}
