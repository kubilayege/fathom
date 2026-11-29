//! CIL instructions (ECMA-335 III) and their decoding.

use crate::error::{Result, bail};
use crate::reader::Cursor;
use crate::tables::Token;

/// How an opcode's operand is encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandType {
    None,
    ShortBranch,
    Branch,
    ShortI,
    I,
    I8,
    ShortR,
    R,
    ShortVar,
    Var,
    Method,
    Field,
    Type,
    Token,
    String,
    Sig,
    Switch,
}

impl OperandType {
    fn is_token(self) -> bool {
        matches!(
            self,
            Self::Method | Self::Field | Self::Type | Self::Token | Self::String | Self::Sig
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpCode {
    /// The one-byte value, or `0xfe00 | second` for two-byte opcodes.
    pub value: u16,
    pub name: &'static str,
    pub operand: OperandType,
}

macro_rules! opcodes {
    ($( $value:literal $name:literal $operand:ident )*) => {
        pub const OPCODES: &[OpCode] = &[ $( OpCode { value: $value, name: $name, operand: OperandType::$operand }, )* ];
    };
}

opcodes! {
    0x00 "nop" None
    0x01 "break" None
    0x02 "ldarg.0" None
    0x03 "ldarg.1" None
    0x04 "ldarg.2" None
    0x05 "ldarg.3" None
    0x06 "ldloc.0" None
    0x07 "ldloc.1" None
    0x08 "ldloc.2" None
    0x09 "ldloc.3" None
    0x0a "stloc.0" None
    0x0b "stloc.1" None
    0x0c "stloc.2" None
    0x0d "stloc.3" None
    0x0e "ldarg.s" ShortVar
    0x0f "ldarga.s" ShortVar
    0x10 "starg.s" ShortVar
    0x11 "ldloc.s" ShortVar
    0x12 "ldloca.s" ShortVar
    0x13 "stloc.s" ShortVar
    0x14 "ldnull" None
    0x15 "ldc.i4.m1" None
    0x16 "ldc.i4.0" None
    0x17 "ldc.i4.1" None
    0x18 "ldc.i4.2" None
    0x19 "ldc.i4.3" None
    0x1a "ldc.i4.4" None
    0x1b "ldc.i4.5" None
    0x1c "ldc.i4.6" None
    0x1d "ldc.i4.7" None
    0x1e "ldc.i4.8" None
    0x1f "ldc.i4.s" ShortI
    0x20 "ldc.i4" I
    0x21 "ldc.i8" I8
    0x22 "ldc.r4" ShortR
    0x23 "ldc.r8" R
    0x25 "dup" None
    0x26 "pop" None
    0x27 "jmp" Method
    0x28 "call" Method
    0x29 "calli" Sig
    0x2a "ret" None
    0x2b "br.s" ShortBranch
    0x2c "brfalse.s" ShortBranch
    0x2d "brtrue.s" ShortBranch
    0x2e "beq.s" ShortBranch
    0x2f "bge.s" ShortBranch
    0x30 "bgt.s" ShortBranch
    0x31 "ble.s" ShortBranch
    0x32 "blt.s" ShortBranch
    0x33 "bne.un.s" ShortBranch
    0x34 "bge.un.s" ShortBranch
    0x35 "bgt.un.s" ShortBranch
    0x36 "ble.un.s" ShortBranch
    0x37 "blt.un.s" ShortBranch
    0x38 "br" Branch
    0x39 "brfalse" Branch
    0x3a "brtrue" Branch
    0x3b "beq" Branch
    0x3c "bge" Branch
    0x3d "bgt" Branch
    0x3e "ble" Branch
    0x3f "blt" Branch
    0x40 "bne.un" Branch
    0x41 "bge.un" Branch
    0x42 "bgt.un" Branch
    0x43 "ble.un" Branch
    0x44 "blt.un" Branch
    0x45 "switch" Switch
    0x46 "ldind.i1" None
    0x47 "ldind.u1" None
    0x48 "ldind.i2" None
    0x49 "ldind.u2" None
    0x4a "ldind.i4" None
    0x4b "ldind.u4" None
    0x4c "ldind.i8" None
    0x4d "ldind.i" None
    0x4e "ldind.r4" None
    0x4f "ldind.r8" None
    0x50 "ldind.ref" None
    0x51 "stind.ref" None
    0x52 "stind.i1" None
    0x53 "stind.i2" None
    0x54 "stind.i4" None
    0x55 "stind.i8" None
    0x56 "stind.r4" None
    0x57 "stind.r8" None
    0x58 "add" None
    0x59 "sub" None
    0x5a "mul" None
    0x5b "div" None
    0x5c "div.un" None
    0x5d "rem" None
    0x5e "rem.un" None
    0x5f "and" None
    0x60 "or" None
    0x61 "xor" None
    0x62 "shl" None
    0x63 "shr" None
    0x64 "shr.un" None
    0x65 "neg" None
    0x66 "not" None
    0x67 "conv.i1" None
    0x68 "conv.i2" None
    0x69 "conv.i4" None
    0x6a "conv.i8" None
    0x6b "conv.r4" None
    0x6c "conv.r8" None
    0x6d "conv.u4" None
    0x6e "conv.u8" None
    0x6f "callvirt" Method
    0x70 "cpobj" Type
    0x71 "ldobj" Type
    0x72 "ldstr" String
    0x73 "newobj" Method
    0x74 "castclass" Type
    0x75 "isinst" Type
    0x76 "conv.r.un" None
    0x79 "unbox" Type
    0x7a "throw" None
    0x7b "ldfld" Field
    0x7c "ldflda" Field
    0x7d "stfld" Field
    0x7e "ldsfld" Field
    0x7f "ldsflda" Field
    0x80 "stsfld" Field
    0x81 "stobj" Type
    0x82 "conv.ovf.i1.un" None
    0x83 "conv.ovf.i2.un" None
    0x84 "conv.ovf.i4.un" None
    0x85 "conv.ovf.i8.un" None
    0x86 "conv.ovf.u1.un" None
    0x87 "conv.ovf.u2.un" None
    0x88 "conv.ovf.u4.un" None
    0x89 "conv.ovf.u8.un" None
    0x8a "conv.ovf.i.un" None
    0x8b "conv.ovf.u.un" None
    0x8c "box" Type
    0x8d "newarr" Type
    0x8e "ldlen" None
    0x8f "ldelema" Type
    0x90 "ldelem.i1" None
    0x91 "ldelem.u1" None
    0x92 "ldelem.i2" None
    0x93 "ldelem.u2" None
    0x94 "ldelem.i4" None
    0x95 "ldelem.u4" None
    0x96 "ldelem.i8" None
    0x97 "ldelem.i" None
    0x98 "ldelem.r4" None
    0x99 "ldelem.r8" None
    0x9a "ldelem.ref" None
    0x9b "stelem.i" None
    0x9c "stelem.i1" None
    0x9d "stelem.i2" None
    0x9e "stelem.i4" None
    0x9f "stelem.i8" None
    0xa0 "stelem.r4" None
    0xa1 "stelem.r8" None
    0xa2 "stelem.ref" None
    0xa3 "ldelem" Type
    0xa4 "stelem" Type
    0xa5 "unbox.any" Type
    0xb3 "conv.ovf.i1" None
    0xb4 "conv.ovf.u1" None
    0xb5 "conv.ovf.i2" None
    0xb6 "conv.ovf.u2" None
    0xb7 "conv.ovf.i4" None
    0xb8 "conv.ovf.u4" None
    0xb9 "conv.ovf.i8" None
    0xba "conv.ovf.u8" None
    0xc2 "refanyval" Type
    0xc3 "ckfinite" None
    0xc6 "mkrefany" Type
    0xd0 "ldtoken" Token
    0xd1 "conv.u2" None
    0xd2 "conv.u1" None
    0xd3 "conv.i" None
    0xd4 "conv.ovf.i" None
    0xd5 "conv.ovf.u" None
    0xd6 "add.ovf" None
    0xd7 "add.ovf.un" None
    0xd8 "mul.ovf" None
    0xd9 "mul.ovf.un" None
    0xda "sub.ovf" None
    0xdb "sub.ovf.un" None
    0xdc "endfinally" None
    0xdd "leave" Branch
    0xde "leave.s" ShortBranch
    0xdf "stind.i" None
    0xe0 "conv.u" None
    0xfe00 "arglist" None
    0xfe01 "ceq" None
    0xfe02 "cgt" None
    0xfe03 "cgt.un" None
    0xfe04 "clt" None
    0xfe05 "clt.un" None
    0xfe06 "ldftn" Method
    0xfe07 "ldvirtftn" Method
    0xfe09 "ldarg" Var
    0xfe0a "ldarga" Var
    0xfe0b "starg" Var
    0xfe0c "ldloc" Var
    0xfe0d "ldloca" Var
    0xfe0e "stloc" Var
    0xfe0f "localloc" None
    0xfe11 "endfilter" None
    0xfe12 "unaligned." ShortI
    0xfe13 "volatile." None
    0xfe14 "tail." None
    0xfe15 "initobj" Type
    0xfe16 "constrained." Type
    0xfe17 "cpblk" None
    0xfe18 "initblk" None
    0xfe19 "no." ShortI
    0xfe1a "rethrow" None
    0xfe1c "sizeof" Type
    0xfe1d "refanytype" None
    0xfe1e "readonly." None
}

const fn build_tables() -> ([Option<u8>; 256], [Option<u8>; 32]) {
    let mut one = [None; 256];
    let mut two = [None; 32];
    let mut index = 0;
    while index < OPCODES.len() {
        let value = OPCODES[index].value;
        if value >= 0xfe00 {
            two[(value & 0xff) as usize] = Some(index as u8);
        } else {
            one[value as usize] = Some(index as u8);
        }
        index += 1;
    }
    (one, two)
}

const TABLES: ([Option<u8>; 256], [Option<u8>; 32]) = build_tables();

/// The opcode for a one-byte value.
pub fn one_byte(value: u8) -> Option<&'static OpCode> {
    TABLES.0[value as usize].map(|index| &OPCODES[index as usize])
}

/// The opcode for the byte after `0xfe`.
pub fn two_byte(value: u8) -> Option<&'static OpCode> {
    TABLES
        .1
        .get(value as usize)
        .copied()
        .flatten()
        .map(|index| &OPCODES[index as usize])
}

#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    None,
    /// Absolute IL offset of a branch target (may be out of range in bad IL).
    Target(i64),
    Targets(Vec<i64>),
    I(i32),
    I8(i64),
    /// Raw IEEE bits of an `ldc.r4` operand.
    R4(u32),
    /// Raw IEEE bits of an `ldc.r8` operand.
    R8(u64),
    Var(u16),
    Token(Token),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Instruction {
    pub offset: u32,
    pub opcode: &'static OpCode,
    pub operand: Operand,
}

impl Instruction {
    /// Decodes the instruction at the cursor; `None` at the end of the code.
    pub fn read(cursor: &mut Cursor) -> Result<Self> {
        let offset = cursor.pos() as u32;
        let first = cursor.u8()?;
        let opcode = if first == 0xfe {
            let second = cursor.u8()?;
            two_byte(second).ok_or_else(|| {
                crate::Error::new(format!(
                    "unknown opcode 0xfe {second:#04x} at IL_{offset:04x}"
                ))
            })?
        } else {
            one_byte(first).ok_or_else(|| {
                crate::Error::new(format!("unknown opcode {first:#04x} at IL_{offset:04x}"))
            })?
        };
        let operand = match opcode.operand {
            OperandType::None => Operand::None,
            OperandType::ShortBranch => {
                let delta = cursor.u8()? as i8;
                Operand::Target(cursor.pos() as i64 + i64::from(delta))
            }
            OperandType::Branch => {
                let delta = cursor.u32()? as i32;
                Operand::Target(cursor.pos() as i64 + i64::from(delta))
            }
            OperandType::ShortI => Operand::I(i32::from(cursor.u8()? as i8)),
            OperandType::I => Operand::I(cursor.u32()? as i32),
            OperandType::I8 => Operand::I8(cursor.u64()? as i64),
            OperandType::ShortR => Operand::R4(cursor.u32()?),
            OperandType::R => Operand::R8(cursor.u64()?),
            OperandType::ShortVar => Operand::Var(cursor.u8()?.into()),
            OperandType::Var => Operand::Var(cursor.u16()?),
            OperandType::Switch => {
                let count = cursor.u32()? as usize;
                if count > cursor.remaining() / 4 {
                    bail!("switch at IL_{offset:04x} has {count} targets past the end of the code");
                }
                let deltas = (0..count)
                    .map(|_| cursor.u32().map(|d| d as i32))
                    .collect::<Result<Vec<_>>>()?;
                let base = cursor.pos() as i64;
                Operand::Targets(
                    deltas
                        .into_iter()
                        .map(|delta| base + i64::from(delta))
                        .collect(),
                )
            }
            kind => {
                debug_assert!(kind.is_token());
                Operand::Token(Token(cursor.u32()?))
            }
        };
        Ok(Self {
            offset,
            opcode,
            operand,
        })
    }
}

/// Decodes all of `code`.
pub fn decode(code: &[u8]) -> Result<Vec<Instruction>> {
    let mut cursor = Cursor::new(code);
    let mut instructions = Vec::new();
    while !cursor.is_empty() {
        instructions.push(Instruction::read(&mut cursor)?);
    }
    Ok(instructions)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opcode_values_are_unique_and_sorted() {
        for pair in OPCODES.windows(2) {
            assert!(
                pair[0].value < pair[1].value,
                "{:?} before {:?}",
                pair[0],
                pair[1]
            );
        }
        assert_eq!(one_byte(0x28).unwrap().name, "call");
        assert_eq!(two_byte(0x16).unwrap().name, "constrained.");
        assert!(one_byte(0x24).is_none());
    }

    #[test]
    fn decodes_branches_and_switches_to_absolute_targets() {
        // br.s +2; switch (2 targets: +0, -7); ret
        let code = [
            0x2b, 0x02, 0x45, 0x02, 0, 0, 0, 0, 0, 0, 0, 0xf9, 0xff, 0xff, 0xff, 0x2a,
        ];
        let instructions = decode(&code).unwrap();
        assert_eq!(instructions[0].operand, Operand::Target(4));
        assert_eq!(instructions[1].operand, Operand::Targets(vec![15, 8]));
        assert_eq!(instructions[2].opcode.name, "ret");
    }
}
