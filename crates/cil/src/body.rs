//! Method bodies: headers, IL bytes and exception handling clauses (ECMA-335 II.25.4).

use crate::error::{Result, bail};
use crate::reader::Cursor;
use crate::tables::Token;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    Catch,
    Filter,
    Finally,
    Fault,
    Other(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExceptionClause {
    pub flags: u32,
    pub try_offset: u32,
    pub try_length: u32,
    pub handler_offset: u32,
    pub handler_length: u32,
    /// The catch type token for a catch clause, or the filter offset for a filter.
    pub class_token_or_filter: u32,
}

impl ExceptionClause {
    pub fn kind(&self) -> ClauseKind {
        match self.flags {
            0 => ClauseKind::Catch,
            1 => ClauseKind::Filter,
            2 => ClauseKind::Finally,
            4 => ClauseKind::Fault,
            other => ClauseKind::Other(other),
        }
    }
}

#[derive(Clone, Debug)]
pub struct MethodBody<'a> {
    pub fat: bool,
    pub max_stack: u16,
    pub init_locals: bool,
    /// The StandAloneSig token of the locals, or null.
    pub local_signature: Token,
    pub code: &'a [u8],
    pub clauses: Vec<ExceptionClause>,
    /// Header, code, padding and EH sections together.
    pub size: usize,
}

mod flags {
    pub const FORMAT_MASK: u8 = 0x03;
    pub const TINY: u8 = 0x02;
    pub const FAT: u8 = 0x03;
    pub const MORE_SECTIONS: u16 = 0x08;
    pub const INIT_LOCALS: u16 = 0x10;
    pub const SECTION_EH_TABLE: u8 = 0x01;
    pub const SECTION_FAT: u8 = 0x40;
    pub const SECTION_MORE: u8 = 0x80;
}

impl<'a> MethodBody<'a> {
    /// Parses the body starting at the first byte of `data`, which extends to
    /// the end of the containing section.
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let mut cursor = Cursor::new(data);
        let first = cursor.peek_u8()?;
        match first & flags::FORMAT_MASK {
            flags::TINY => {
                cursor.skip(1)?;
                let code = cursor.bytes((first >> 2).into())?;
                Ok(Self {
                    fat: false,
                    max_stack: 8,
                    init_locals: false,
                    local_signature: Token(0),
                    code,
                    clauses: Vec::new(),
                    size: cursor.pos(),
                })
            }
            flags::FAT => {
                let flags_and_size = cursor.u16()?;
                let header_size = usize::from(flags_and_size >> 12) * 4;
                if header_size < 12 {
                    bail!("fat method header declares {header_size} bytes");
                }
                let max_stack = cursor.u16()?;
                let code_size = cursor.u32()? as usize;
                let local_signature = Token(cursor.u32()?);
                cursor = Cursor::at(data, header_size)?;
                let code = cursor.bytes(code_size)?;
                let mut clauses = Vec::new();
                if flags_and_size & flags::MORE_SECTIONS != 0 {
                    loop {
                        cursor.align4()?;
                        let kind = cursor.u8()?;
                        if kind & flags::SECTION_EH_TABLE == 0 {
                            bail!("method data section kind {kind:#04x} is not an exception table");
                        }
                        if kind & flags::SECTION_FAT != 0 {
                            let size = cursor.array::<3>()?;
                            let size = u32::from_le_bytes([size[0], size[1], size[2], 0]) as usize;
                            for _ in 0..size / 24 {
                                clauses.push(ExceptionClause {
                                    flags: cursor.u32()?,
                                    try_offset: cursor.u32()?,
                                    try_length: cursor.u32()?,
                                    handler_offset: cursor.u32()?,
                                    handler_length: cursor.u32()?,
                                    class_token_or_filter: cursor.u32()?,
                                });
                            }
                        } else {
                            let size = usize::from(cursor.u8()?);
                            cursor.skip(2)?;
                            for _ in 0..size / 12 {
                                clauses.push(ExceptionClause {
                                    flags: cursor.u16()?.into(),
                                    try_offset: cursor.u16()?.into(),
                                    try_length: cursor.u8()?.into(),
                                    handler_offset: cursor.u16()?.into(),
                                    handler_length: cursor.u8()?.into(),
                                    class_token_or_filter: cursor.u32()?,
                                });
                            }
                        }
                        if kind & flags::SECTION_MORE == 0 {
                            break;
                        }
                    }
                }
                Ok(Self {
                    fat: true,
                    max_stack,
                    init_locals: flags_and_size & flags::INIT_LOCALS != 0,
                    local_signature,
                    code,
                    clauses,
                    size: cursor.pos(),
                })
            }
            _ => bail!("invalid method header byte {first:#04x}"),
        }
    }
}
