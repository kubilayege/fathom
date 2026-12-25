use std::io::Write;
use std::num::NonZeroUsize;

use capstone::prelude::*;
use object::{Architecture, BinaryFormat, FileKind, Object, ObjectSection, SectionFlags};
use serde::Serialize;

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub struct Binary<'data> {
    file: object::File<'data>,
    arch: Architecture,
    arch_name: &'static str,
    format: &'static str,
}

#[derive(Serialize)]
struct SectionList {
    format: &'static str,
    arch: &'static str,
    entry: u64,
    sections: Vec<Section>,
}

#[derive(Serialize)]
struct Section {
    name: String,
    segment: Option<String>,
    address: u64,
    size: u64,
    executable: bool,
}

#[derive(Serialize)]
struct Instruction<'a> {
    offset: u64,
    address: u64,
    bytes: &'a str,
    mnemonic: &'a str,
    operands: &'a str,
}

impl<'data> Binary<'data> {
    pub fn parse(data: &'data [u8]) -> Result<Self> {
        let kind = FileKind::parse(data)?;
        if matches!(kind, FileKind::MachOFat32 | FileKind::MachOFat64) {
            return Err("universal Mach-O requires a single-architecture slice".into());
        }

        let file = object::File::parse(data)?;
        let format = match file.format() {
            BinaryFormat::Elf => "elf",
            BinaryFormat::MachO => "mach-o",
            BinaryFormat::Pe => "pe",
            format => return Err(format!("unsupported binary format {format:?}").into()),
        };
        let arch = file.architecture();
        let arch_name = match arch {
            Architecture::Aarch64 => "aarch64",
            Architecture::Arm => "arm",
            Architecture::X86_64 => "x86_64",
            _ => return Err(format!("unsupported architecture {arch:?}").into()),
        };
        let expected_64 = arch != Architecture::Arm;
        if file.is_64() != expected_64 || !file.is_little_endian() {
            return Err(if expected_64 {
                "expected a 64-bit little-endian binary"
            } else {
                "expected a 32-bit little-endian ARM binary"
            }
            .into());
        }
        Ok(Self {
            file,
            arch,
            arch_name,
            format,
        })
    }

    pub fn write_sections(&self, out: &mut impl Write) -> Result<()> {
        let sections = self
            .file
            .sections()
            .map(|section| {
                Ok(Section {
                    name: section.name()?.to_owned(),
                    segment: section.segment_name()?.map(str::to_owned),
                    address: section.address(),
                    size: section.size(),
                    executable: is_executable(section.flags()),
                })
            })
            .collect::<object::Result<_>>()?;
        write_json_line(
            out,
            &SectionList {
                format: self.format,
                arch: self.arch_name,
                entry: self.file.entry(),
                sections,
            },
        )
    }

    pub fn disassemble(
        &self,
        selector: &str,
        max_bytes: Option<NonZeroUsize>,
        out: &mut impl Write,
    ) -> Result<()> {
        let (segment, name) = match selector.split_once(',') {
            Some((segment, name)) => (Some(segment.as_bytes()), name.as_bytes()),
            None => (None, selector.as_bytes()),
        };
        if name.is_empty() || segment == Some(&[]) {
            return Err("section selector must contain a name".into());
        }

        let mut selected = None;
        for section in self.file.sections() {
            if section.name_bytes()? != name {
                continue;
            }
            if segment.is_some() && section.segment_name_bytes()? != segment {
                continue;
            }
            if selected.replace(section).is_some() {
                return Err(format!("section selector {selector:?} is ambiguous").into());
            }
        }
        let section = selected.ok_or_else(|| format!("section {selector:?} was not found"))?;
        if !is_executable(section.flags()) {
            return Err(format!("section {selector:?} is not marked as code").into());
        }
        let data = section.data()?;
        disassemble_bytes(self.arch, section.address(), data, max_bytes, out)
    }
}

pub(crate) fn is_executable(flags: SectionFlags) -> bool {
    match flags {
        SectionFlags::Elf { sh_flags, .. } => sh_flags.contains(object::elf::SHF_EXECINSTR),
        SectionFlags::MachO { flags, .. } => flags.intersects(
            object::macho::S_ATTR_PURE_INSTRUCTIONS | object::macho::S_ATTR_SOME_INSTRUCTIONS,
        ),
        SectionFlags::Coff { characteristics } => {
            characteristics.contains(object::pe::IMAGE_SCN_MEM_EXECUTE)
        }
        _ => false,
    }
}

fn disassemble_bytes(
    arch: Architecture,
    address: u64,
    data: &[u8],
    max_bytes: Option<NonZeroUsize>,
    out: &mut impl Write,
) -> Result<()> {
    let data = if let Some(max_bytes) = max_bytes {
        let limit = max_bytes.get();
        if arch == Architecture::Aarch64 && limit % 4 != 0 {
            return Err("--max-bytes must be a multiple of 4 for AArch64".into());
        }
        &data[..limit.min(data.len())]
    } else {
        data
    };
    let (address, arm_thumb) = if arch == Architecture::Arm && address & 1 != 0 {
        (address & !1, true)
    } else {
        (address, false)
    };
    address
        .checked_add(data.len() as u64)
        .ok_or("section address range overflows 64 bits")?;

    let mut decoder = match arch {
        Architecture::Aarch64 => Capstone::new()
            .arm64()
            .mode(arch::arm64::ArchMode::Arm)
            .build()?,
        Architecture::Arm => Capstone::new()
            .arm()
            .mode(if arm_thumb {
                arch::arm::ArchMode::Thumb
            } else {
                arch::arm::ArchMode::Arm
            })
            .build()?,
        Architecture::X86_64 => Capstone::new()
            .x86()
            .mode(arch::x86::ArchMode::Mode64)
            .build()?,
        _ => return Err("unsupported instruction set".into()),
    };
    decoder.set_skipdata(true)?;
    let mut instructions = decoder.disasm_iter(data, address)?;
    while let Some(instruction) = instructions.next() {
        write_instruction(
            out,
            address,
            instruction.address(),
            instruction.bytes(),
            instruction.mnemonic().unwrap_or(".byte"),
            instruction.op_str().unwrap_or(""),
        )?;
    }

    // Capstone stops before a partial AArch64 instruction at the end of a section.
    for (offset, byte) in instructions.code().iter().enumerate() {
        write_instruction(
            out,
            address,
            instructions.addr() + offset as u64,
            &[*byte],
            ".byte",
            "",
        )?;
    }
    Ok(())
}

fn write_instruction(
    out: &mut impl Write,
    base: u64,
    address: u64,
    bytes: &[u8],
    mnemonic: &str,
    operands: &str,
) -> Result<()> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buffer = [0; 30];
    let hex = buffer
        .get_mut(..bytes.len() * 2)
        .ok_or("instruction length exceeds 15 bytes")?;
    for (byte, digits) in bytes.iter().zip(hex.chunks_exact_mut(2)) {
        digits[0] = HEX[(byte >> 4) as usize];
        digits[1] = HEX[(byte & 0xf) as usize];
    }
    write_json_line(
        out,
        &Instruction {
            offset: address - base,
            address,
            bytes: std::str::from_utf8(hex)?,
            mnemonic,
            operands,
        },
    )
}

fn write_json_line(out: &mut impl Write, record: &impl Serialize) -> Result<()> {
    serde_json::to_writer(&mut *out, record)?;
    out.write_all(b"\n")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    #[test]
    fn arm64_preserves_undecodable_bytes_and_resumes() {
        let bytes = [0xff, 0xff, 0xff, 0xff, 0x1f, 0x20, 0x03, 0xd5, 0x01];
        let mut output = Vec::new();
        disassemble_bytes(Architecture::Aarch64, 0x1000, &bytes, None, &mut output).unwrap();
        let records: Vec<Value> = serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<serde_json::Result<_>>()
            .unwrap();

        assert_eq!(records.len(), 3);
        assert_eq!(records[0]["mnemonic"], ".byte");
        assert_eq!(records[0]["bytes"], "ffffffff");
        assert_eq!(records[1]["offset"], 4);
        assert_eq!(records[1]["address"], 0x1004);
        assert_eq!(records[1]["mnemonic"], "nop");
        assert_eq!(records[2]["mnemonic"], ".byte");
        assert_eq!(records[2]["offset"], 8);
        assert_eq!(records[2]["bytes"], "01");
    }

    #[test]
    fn arm64_limit_preserves_the_section_prefix() {
        let bytes = [0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6];
        let mut full = Vec::new();
        disassemble_bytes(Architecture::Aarch64, 0x1000, &bytes, None, &mut full).unwrap();

        let mut prefix = Vec::new();
        disassemble_bytes(
            Architecture::Aarch64,
            0x1000,
            &bytes,
            NonZeroUsize::new(4),
            &mut prefix,
        )
        .unwrap();
        let first_line = full.iter().position(|byte| *byte == b'\n').unwrap();
        assert_eq!(prefix, full[..=first_line]);

        let mut oversized = Vec::new();
        disassemble_bytes(
            Architecture::Aarch64,
            0x1000,
            &bytes,
            NonZeroUsize::new(12),
            &mut oversized,
        )
        .unwrap();
        assert_eq!(oversized, full);

        let mut unaligned = Vec::new();
        assert!(
            disassemble_bytes(
                Architecture::Aarch64,
                0x1000,
                &bytes,
                NonZeroUsize::new(3),
                &mut unaligned
            )
            .is_err()
        );
        assert!(unaligned.is_empty());
    }

    #[test]
    fn malformed_binary_and_address_overflow_fail() {
        assert!(Binary::parse(b"\x7fELF\x02\x01\x01").is_err());
        let mut output = Vec::new();
        assert!(
            disassemble_bytes(Architecture::X86_64, u64::MAX, &[0x90], None, &mut output).is_err()
        );
        assert!(output.is_empty());
    }

    #[test]
    fn arm32_and_thumb_disassemble_cleanly() {
        // ARM: ldr r0, [r0] ; bx lr
        let arm_bytes = [0x00, 0x00, 0x90, 0xe5, 0x1e, 0xff, 0x2f, 0xe1];
        let mut arm_out = Vec::new();
        disassemble_bytes(Architecture::Arm, 0x1000, &arm_bytes, None, &mut arm_out).unwrap();
        let arm_records: Vec<Value> = serde_json::Deserializer::from_slice(&arm_out)
            .into_iter()
            .collect::<serde_json::Result<_>>()
            .unwrap();
        assert_eq!(arm_records.len(), 2);
        assert_eq!(arm_records[0]["mnemonic"], "ldr");
        assert_eq!(arm_records[1]["mnemonic"], "bx");

        // Thumb (bit 0 set on address): adds r0, #1 ; bx lr
        let thumb_bytes = [0x01, 0x30, 0x70, 0x47];
        let mut thumb_out = Vec::new();
        disassemble_bytes(
            Architecture::Arm,
            0x2001,
            &thumb_bytes,
            None,
            &mut thumb_out,
        )
        .unwrap();
        let thumb_records: Vec<Value> = serde_json::Deserializer::from_slice(&thumb_out)
            .into_iter()
            .collect::<serde_json::Result<_>>()
            .unwrap();
        assert_eq!(thumb_records.len(), 2);
        assert_eq!(thumb_records[0]["address"], 0x2000);
        assert_eq!(thumb_records[0]["mnemonic"], "adds");
        assert_eq!(thumb_records[1]["mnemonic"], "bx");
    }
}
