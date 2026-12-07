//! Writes .NET assemblies: metadata tables and heaps (ECMA-335 II.24),
//! signature blobs (II.23.2), method bodies (II.25.4) and the PE/CLI
//! container (II.25) around them.
//!
//! The builder takes rows in the column order `TableId::columns` gives, the
//! same schema the reader uses, so whatever it writes reads back through
//! [`crate::Assembly`]. Row references are plain row numbers for `Index`
//! columns and full tokens for coded ones. Tables the format keeps sorted
//! are sorted when the image is written, and every reference to a moved
//! row follows it.

use crate::det::HashMap;
use crate::sig::{ArrayShape, MethodSig, Primitive, TypeKind, TypeSig, element};
use crate::tables::{CodedIndex, Column, TableId, Token};

/// Appends `value` in the compressed unsigned integer encoding (II.23.2).
pub fn compressed_u32(value: u32, out: &mut Vec<u8>) {
    if value < 0x80 {
        out.push(value as u8);
    } else if value < 0x4000 {
        out.extend_from_slice(&((value as u16) | 0x8000).to_be_bytes());
    } else {
        out.extend_from_slice(&(value | 0xc000_0000).to_be_bytes());
    }
}

/// Appends `value` in the compressed signed integer encoding (II.23.2).
pub fn compressed_i32(value: i32, out: &mut Vec<u8>) {
    let rotate = |bits: u32, value: i32| -> u32 {
        let mask = (1u32 << bits) - 1;
        let raw = (value as u32) & mask;
        ((raw << 1) | (raw >> (bits - 1))) & mask
    };
    if (-0x40..0x40).contains(&value) {
        out.push(rotate(7, value) as u8);
    } else if (-0x2000..0x2000).contains(&value) {
        out.extend_from_slice(&((rotate(14, value) as u16) | 0x8000).to_be_bytes());
    } else {
        out.extend_from_slice(&(rotate(29, value) | 0xc000_0000).to_be_bytes());
    }
}

fn type_handle(token: Token, out: &mut Vec<u8>) {
    let tag = match token.table_id() {
        Some(TableId::TypeDef) => 0,
        Some(TableId::TypeRef) => 1,
        _ => 2,
    };
    compressed_u32((token.rid() << 2) | tag, out);
}

/// Appends a type in signature encoding.
pub fn encode_type(ty: &TypeSig, out: &mut Vec<u8>) {
    use element::*;
    let code = |c: u32, out: &mut Vec<u8>| out.push(c as u8);
    match ty {
        TypeSig::Primitive(p) => code(
            match p {
                Primitive::Void => VOID,
                Primitive::Bool => BOOLEAN,
                Primitive::Char => CHAR,
                Primitive::I1 => I1,
                Primitive::U1 => U1,
                Primitive::I2 => I2,
                Primitive::U2 => U2,
                Primitive::I4 => I4,
                Primitive::U4 => U4,
                Primitive::I8 => I8,
                Primitive::U8 => U8,
                Primitive::R4 => R4,
                Primitive::R8 => R8,
                Primitive::String => STRING,
                Primitive::Object => OBJECT,
                Primitive::IntPtr => I,
                Primitive::UIntPtr => U,
                Primitive::TypedReference => TYPEDBYREF,
            },
            out,
        ),
        TypeSig::Type(kind, token) => {
            match kind {
                TypeKind::ValueType => code(VALUETYPE, out),
                TypeKind::Class => code(CLASS, out),
                TypeKind::Unspecified => {}
            }
            type_handle(*token, out);
        }
        TypeSig::GenericInst(generic, args) => {
            code(GENERICINST, out);
            encode_type(generic, out);
            compressed_u32(args.len() as u32, out);
            for arg in args {
                encode_type(arg, out);
            }
        }
        TypeSig::Var(n) => {
            code(VAR, out);
            compressed_u32(*n, out);
        }
        TypeSig::MVar(n) => {
            code(MVAR, out);
            compressed_u32(*n, out);
        }
        TypeSig::Ptr(inner) => {
            code(PTR, out);
            encode_type(inner, out);
        }
        TypeSig::ByRef(inner) => {
            code(BYREF, out);
            encode_type(inner, out);
        }
        TypeSig::Pinned(inner) => {
            code(PINNED, out);
            encode_type(inner, out);
        }
        TypeSig::SzArray(inner) => {
            code(SZARRAY, out);
            encode_type(inner, out);
        }
        TypeSig::Array(
            inner,
            ArrayShape {
                rank,
                sizes,
                lower_bounds,
            },
        ) => {
            code(ARRAY, out);
            encode_type(inner, out);
            compressed_u32(*rank, out);
            compressed_u32(sizes.len() as u32, out);
            for size in sizes {
                compressed_u32(*size, out);
            }
            compressed_u32(lower_bounds.len() as u32, out);
            for bound in lower_bounds {
                compressed_i32(*bound, out);
            }
        }
        TypeSig::FnPtr(method) => {
            code(FNPTR, out);
            encode_method(method, out);
        }
        TypeSig::Modified {
            required,
            modifier,
            ty,
        } => {
            code(if *required { CMOD_REQD } else { CMOD_OPT }, out);
            match &**modifier {
                TypeSig::Type(_, token) => type_handle(*token, out),
                other => encode_type(other, out),
            }
            encode_type(ty, out);
        }
    }
}

/// Appends a method or property signature.
pub fn encode_method(sig: &MethodSig, out: &mut Vec<u8>) {
    out.push(sig.header);
    if sig.header & crate::sig::header::GENERIC != 0 {
        compressed_u32(sig.generic_param_count, out);
    }
    compressed_u32(sig.params.len() as u32, out);
    encode_type(&sig.ret, out);
    for (i, param) in sig.params.iter().enumerate() {
        if i == sig.required_param_count && sig.required_param_count < sig.params.len() {
            out.push(element::SENTINEL as u8);
        }
        encode_type(param, out);
    }
}

/// A signature blob for a method.
pub fn method_blob(sig: &MethodSig) -> Vec<u8> {
    let mut out = Vec::new();
    encode_method(sig, &mut out);
    out
}

/// A signature blob for a field of type `ty`.
pub fn field_blob(ty: &TypeSig) -> Vec<u8> {
    let mut out = vec![crate::sig::header::FIELD];
    encode_type(ty, &mut out);
    out
}

/// A TypeSpec blob.
pub fn type_blob(ty: &TypeSig) -> Vec<u8> {
    let mut out = Vec::new();
    encode_type(ty, &mut out);
    out
}

/// A MethodSpec instantiation blob.
pub fn method_spec_blob(args: &[TypeSig]) -> Vec<u8> {
    let mut out = vec![crate::sig::header::METHOD_SPEC];
    compressed_u32(args.len() as u32, &mut out);
    for arg in args {
        encode_type(arg, &mut out);
    }
    out
}

/// A local variable signature blob.
pub fn locals_blob(locals: &[TypeSig]) -> Vec<u8> {
    let mut out = vec![crate::sig::header::LOCAL_SIG];
    compressed_u32(locals.len() as u32, &mut out);
    for local in locals {
        encode_type(local, &mut out);
    }
    out
}

/// An exception handling clause of a method body, with IL offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    /// 0 catch, 1 filter, 2 finally, 4 fault.
    pub flags: u32,
    pub try_offset: u32,
    pub try_length: u32,
    pub handler_offset: u32,
    pub handler_length: u32,
    /// The catch type token, or the filter's offset.
    pub class_or_filter: u32,
}

/// A method body to write.
#[derive(Clone, Debug, Default)]
pub struct Body {
    pub code: Vec<u8>,
    pub max_stack: u16,
    /// A StandAloneSig token, or zero.
    pub locals: u32,
    pub init_locals: bool,
    pub clauses: Vec<Clause>,
}

/// Rows, heaps and bodies of one module being built.
#[derive(Clone)]
pub struct Builder {
    strings: Vec<u8>,
    string_map: HashMap<String, u32>,
    blobs: Vec<u8>,
    blob_map: HashMap<Vec<u8>, u32>,
    user_strings: Vec<u8>,
    user_string_map: HashMap<String, u32>,
    guids: Vec<[u8; 16]>,
    rows: Vec<Vec<Vec<u32>>>,
    il: Vec<u8>,
    field_data: Vec<u8>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

/// Where `MethodDef.rva` values of bodies are counted from: written values
/// are offsets into the body area plus one, zero meaning none.
const BODY_BIAS: u32 = 1;

impl Builder {
    pub fn new() -> Self {
        Self {
            strings: vec![0],
            string_map: HashMap::default(),
            blobs: vec![0],
            blob_map: HashMap::default(),
            user_strings: vec![0],
            user_string_map: HashMap::default(),
            guids: Vec::new(),
            rows: vec![Vec::new(); 64],
            il: Vec::new(),
            field_data: Vec::new(),
        }
    }

    /// The `#Strings` index of `text`, adding it when new.
    pub fn string(&mut self, text: &str) -> u32 {
        if text.is_empty() {
            return 0;
        }
        if let Some(&at) = self.string_map.get(text) {
            return at;
        }
        let at = self.strings.len() as u32;
        self.strings.extend_from_slice(text.as_bytes());
        self.strings.push(0);
        self.string_map.insert(text.to_string(), at);
        at
    }

    /// The `#Blob` index of `bytes`, adding it when new.
    pub fn blob(&mut self, bytes: &[u8]) -> u32 {
        if bytes.is_empty() {
            return 0;
        }
        if let Some(&at) = self.blob_map.get(bytes) {
            return at;
        }
        let at = self.blobs.len() as u32;
        compressed_u32(bytes.len() as u32, &mut self.blobs);
        self.blobs.extend_from_slice(bytes);
        self.blob_map.insert(bytes.to_vec(), at);
        at
    }

    /// The token (`0x70……`) of a user string.
    pub fn user_string(&mut self, text: &str) -> Token {
        if let Some(&at) = self.user_string_map.get(text) {
            return Token(0x7000_0000 | at);
        }
        let at = self.user_strings.len() as u32;
        let units: Vec<u16> = text.encode_utf16().collect();
        compressed_u32(units.len() as u32 * 2 + 1, &mut self.user_strings);
        let mut special = 0u8;
        for &unit in &units {
            self.user_strings.extend_from_slice(&unit.to_le_bytes());
            if unit >= 0x7f || matches!(unit, 0x01..=0x08 | 0x0e..=0x1f | 0x27 | 0x2d) {
                special = 1;
            }
        }
        self.user_strings.push(special);
        self.user_string_map.insert(text.to_string(), at);
        Token(0x7000_0000 | at)
    }

    /// The one-based `#GUID` index of a new GUID.
    pub fn guid(&mut self, guid: [u8; 16]) -> u32 {
        self.guids.push(guid);
        self.guids.len() as u32
    }

    /// Adds a row. `Index` columns take row numbers; coded columns take
    /// tokens (`Token.0`), and `MethodDef.rva` takes [`Builder::body`]'s value.
    pub fn add(&mut self, table: TableId, values: &[u32]) -> Token {
        assert_eq!(
            values.len(),
            table.columns().len(),
            "{} has {} columns",
            table.name(),
            table.columns().len()
        );
        let rows = &mut self.rows[table as usize];
        rows.push(values.to_vec());
        Token::new(table, rows.len() as u32)
    }

    pub fn row_count(&self, table: TableId) -> u32 {
        self.rows[table as usize].len() as u32
    }

    /// Changes one column of a row added earlier.
    pub fn set(&mut self, token: Token, column: usize, value: u32) {
        let table = token.table() as usize;
        self.rows[table][token.rid() as usize - 1][column] = value;
    }

    pub fn get(&self, token: Token, column: usize) -> u32 {
        self.rows[token.table() as usize][token.rid() as usize - 1][column]
    }

    /// Stores a method body and returns the value for `MethodDef.rva`.
    pub fn body(&mut self, body: &Body) -> u32 {
        let tiny = body.code.len() < 64
            && body.max_stack <= 8
            && body.locals == 0
            && body.clauses.is_empty();
        if tiny {
            let at = self.il.len() as u32;
            self.il.push(((body.code.len() as u8) << 2) | 0x2);
            self.il.extend_from_slice(&body.code);
            return at + BODY_BIAS;
        }
        while !self.il.len().is_multiple_of(4) {
            self.il.push(0);
        }
        let at = self.il.len() as u32;
        let mut flags: u16 = 0x3003;
        if body.init_locals {
            flags |= 0x10;
        }
        if !body.clauses.is_empty() {
            flags |= 0x08;
        }
        self.il.extend_from_slice(&flags.to_le_bytes());
        self.il.extend_from_slice(&body.max_stack.to_le_bytes());
        self.il
            .extend_from_slice(&(body.code.len() as u32).to_le_bytes());
        self.il.extend_from_slice(&body.locals.to_le_bytes());
        self.il.extend_from_slice(&body.code);
        if !body.clauses.is_empty() {
            while !self.il.len().is_multiple_of(4) {
                self.il.push(0);
            }
            // Always the fat form: 24 bytes a clause.
            let size = 4 + 24 * body.clauses.len() as u32;
            self.il.push(0x41);
            self.il.extend_from_slice(&size.to_le_bytes()[..3]);
            for clause in &body.clauses {
                for value in [
                    clause.flags,
                    clause.try_offset,
                    clause.try_length,
                    clause.handler_offset,
                    clause.handler_length,
                    clause.class_or_filter,
                ] {
                    self.il.extend_from_slice(&value.to_le_bytes());
                }
            }
        }
        at + BODY_BIAS
    }

    /// Stores initial data for a `FieldRVA` row and returns the value for its
    /// `rva` column.
    pub fn field_data(&mut self, bytes: &[u8]) -> u32 {
        while !self.field_data.len().is_multiple_of(8) {
            self.field_data.push(0);
        }
        let at = self.field_data.len() as u32;
        self.field_data.extend_from_slice(bytes);
        at
    }

    /// Sorts the tables the format keeps sorted, carrying references along.
    fn sort(&mut self) {
        use TableId::*;
        // (table, key columns)
        let sorted: [(TableId, &[usize]); 14] = [
            (InterfaceImpl, &[0, 1]),
            (Constant, &[1]),
            (CustomAttribute, &[0]),
            (FieldMarshal, &[0]),
            (DeclSecurity, &[1]),
            (ClassLayout, &[2]),
            (FieldLayout, &[1]),
            (MethodSemantics, &[2]),
            (MethodImpl, &[0]),
            (ImplMap, &[1]),
            (FieldRva, &[1]),
            (NestedClass, &[0]),
            (GenericParam, &[2, 0]),
            (GenericParamConstraint, &[0]),
        ];
        for (table, keys) in sorted {
            let columns = table.columns();
            let key = |row: &Vec<u32>| -> Vec<u32> {
                keys.iter()
                    .map(|&k| match columns[k] {
                        Column::Coded(kind) => encode_coded(kind, Token(row[k])),
                        _ => row[k],
                    })
                    .collect()
            };
            let rows = &self.rows[table as usize];
            let mut order: Vec<usize> = (0..rows.len()).collect();
            order.sort_by_key(|&i| key(&rows[i]));
            if order.iter().enumerate().all(|(new, &old)| new == old) {
                continue;
            }
            let mut new_rid = vec![0u32; rows.len() + 1];
            for (new, &old) in order.iter().enumerate() {
                new_rid[old + 1] = new as u32 + 1;
            }
            let moved: Vec<Vec<u32>> = order.iter().map(|&i| rows[i].clone()).collect();
            self.rows[table as usize] = moved;
            // Follow the moved rows.
            for other in TableId::ALL {
                let columns = other.columns();
                for row in &mut self.rows[*other as usize] {
                    for (c, column) in columns.iter().enumerate() {
                        match column {
                            Column::Index(t) if *t == table && row[c] != 0 => {
                                row[c] = new_rid[row[c] as usize];
                            }
                            Column::Coded(_) => {
                                let token = Token(row[c]);
                                if token.table() == table as u8 && token.rid() != 0 {
                                    row[c] = Token::new(table, new_rid[token.rid() as usize]).0;
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    /// The metadata block (`BSJB` root and streams). `body_rva` and `data_rva`
    /// are where the body area and the field data area will be loaded.
    fn metadata(&self, body_rva: u32, data_rva: u32) -> Vec<u8> {
        let rows = |t: TableId| self.rows[t as usize].len() as u32;
        let large_strings = self.strings.len() >= 0x1_0000;
        let large_guids = self.guids.len() >= 0x1_0000;
        let large_blobs = self.blobs.len() >= 0x1_0000;
        let index_width = |t: TableId| if rows(t) >= 0x1_0000 { 4 } else { 2 };
        let coded_width = |kind: CodedIndex| {
            let limit = 1u32 << (16 - kind.tag_bits());
            let largest = kind
                .tables()
                .iter()
                .flatten()
                .map(|t| rows(*t))
                .max()
                .unwrap_or(0);
            if largest >= limit { 4 } else { 2 }
        };
        let mut tables = Vec::new();
        tables.extend_from_slice(&0u32.to_le_bytes());
        tables.push(2);
        tables.push(0);
        tables.push(
            u8::from(large_strings) | (u8::from(large_guids) << 1) | (u8::from(large_blobs) << 2),
        );
        tables.push(1);
        let mut valid = 0u64;
        for t in TableId::ALL {
            if rows(*t) > 0 {
                valid |= 1 << (*t as u8);
            }
        }
        tables.extend_from_slice(&valid.to_le_bytes());
        tables.extend_from_slice(&0x0000_1600_3301_fa00u64.to_le_bytes());
        for t in TableId::ALL {
            if rows(*t) > 0 {
                tables.extend_from_slice(&rows(*t).to_le_bytes());
            }
        }
        for t in TableId::ALL {
            for row in &self.rows[*t as usize] {
                for (c, column) in t.columns().iter().enumerate() {
                    let mut value = row[c];
                    if *t == TableId::MethodDef && c == 0 && value != 0 {
                        value = value - BODY_BIAS + body_rva;
                    }
                    if *t == TableId::FieldRva && c == 0 {
                        value += data_rva;
                    }
                    let width = match column {
                        Column::U16 | Column::U8Padded => 2,
                        Column::U32 => 4,
                        Column::String => {
                            if large_strings {
                                4
                            } else {
                                2
                            }
                        }
                        Column::Guid => {
                            if large_guids {
                                4
                            } else {
                                2
                            }
                        }
                        Column::Blob => {
                            if large_blobs {
                                4
                            } else {
                                2
                            }
                        }
                        Column::Index(target) => index_width(*target),
                        Column::Coded(kind) => {
                            value = encode_coded(*kind, Token(value));
                            coded_width(*kind)
                        }
                    };
                    tables.extend_from_slice(&value.to_le_bytes()[..width]);
                }
            }
        }
        let pad4 = |bytes: &mut Vec<u8>| {
            while !bytes.len().is_multiple_of(4) {
                bytes.push(0);
            }
        };
        pad4(&mut tables);
        let mut strings = self.strings.clone();
        pad4(&mut strings);
        let mut user_strings = self.user_strings.clone();
        pad4(&mut user_strings);
        let mut blobs = self.blobs.clone();
        pad4(&mut blobs);
        let guids: Vec<u8> = self.guids.iter().flatten().copied().collect();
        let streams: [(&str, &[u8]); 5] = [
            ("#~", &tables),
            ("#Strings", &strings),
            ("#US", &user_strings),
            ("#GUID", &guids),
            ("#Blob", &blobs),
        ];
        let version = b"v4.0.30319\0\0";
        let header_size = 16
            + version.len()
            + 4
            + streams
                .iter()
                .map(|(name, _)| 8 + (name.len() + 1).next_multiple_of(4))
                .sum::<usize>();
        let mut out = Vec::new();
        out.extend_from_slice(&0x424a_5342u32.to_le_bytes());
        out.extend_from_slice(&1u16.to_le_bytes());
        out.extend_from_slice(&1u16.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&(version.len() as u32).to_le_bytes());
        out.extend_from_slice(version);
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&(streams.len() as u16).to_le_bytes());
        let mut offset = header_size;
        for (name, data) in &streams {
            out.extend_from_slice(&(offset as u32).to_le_bytes());
            out.extend_from_slice(&(data.len() as u32).to_le_bytes());
            out.extend_from_slice(name.as_bytes());
            out.push(0);
            pad4(&mut out);
            offset += data.len();
        }
        assert_eq!(out.len(), header_size);
        for (_, data) in &streams {
            out.extend_from_slice(data);
        }
        out
    }

    /// The finished PE image of a library (`entry_point` zero) or program.
    pub fn finish(mut self, entry_point: Token) -> Vec<u8> {
        self.sort();
        const FILE_ALIGNMENT: u32 = 0x200;
        const SECTION_ALIGNMENT: u32 = 0x2000;
        const TEXT_RVA: u32 = 0x2000;
        const HEADERS: u32 = 0x200;
        const CLI_SIZE: u32 = 72;
        let body_rva = TEXT_RVA + CLI_SIZE;
        let data_rva = (body_rva + self.il.len() as u32).next_multiple_of(8);
        let metadata_rva = (data_rva + self.field_data.len() as u32).next_multiple_of(4);
        let metadata = self.metadata(body_rva, data_rva);
        let text_size = metadata_rva - TEXT_RVA + metadata.len() as u32;
        let raw_size = text_size.next_multiple_of(FILE_ALIGNMENT);
        let image_size = (TEXT_RVA + text_size).next_multiple_of(SECTION_ALIGNMENT);

        let mut out = vec![0u8; HEADERS as usize];
        // DOS header and stub.
        out[0] = b'M';
        out[1] = b'Z';
        out[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        let mut at = 0x80usize;
        let mut put = |bytes: &[u8], out: &mut Vec<u8>| {
            out[at..at + bytes.len()].copy_from_slice(bytes);
            at += bytes.len();
        };
        put(b"PE\0\0", &mut out);
        // COFF header: i386, one section, no symbols, PE32 optional header.
        put(&0x14cu16.to_le_bytes(), &mut out);
        put(&1u16.to_le_bytes(), &mut out);
        put(&0u32.to_le_bytes(), &mut out);
        put(&0u32.to_le_bytes(), &mut out);
        put(&0u32.to_le_bytes(), &mut out);
        put(&224u16.to_le_bytes(), &mut out);
        let characteristics: u16 = if entry_point.is_null() {
            0x2102
        } else {
            0x0102
        };
        put(&characteristics.to_le_bytes(), &mut out);
        // Optional header.
        put(&0x10bu16.to_le_bytes(), &mut out);
        put(&[8, 0], &mut out);
        put(&raw_size.to_le_bytes(), &mut out); // code size
        put(&0u32.to_le_bytes(), &mut out); // initialized data
        put(&0u32.to_le_bytes(), &mut out); // uninitialized data
        put(&0u32.to_le_bytes(), &mut out); // entry point
        put(&TEXT_RVA.to_le_bytes(), &mut out); // base of code
        put(&0u32.to_le_bytes(), &mut out); // base of data
        put(&0x0040_0000u32.to_le_bytes(), &mut out); // image base
        put(&SECTION_ALIGNMENT.to_le_bytes(), &mut out);
        put(&FILE_ALIGNMENT.to_le_bytes(), &mut out);
        for v in [4u16, 0, 0, 0, 4, 0] {
            put(&v.to_le_bytes(), &mut out);
        }
        put(&0u32.to_le_bytes(), &mut out); // win32 version
        put(&image_size.to_le_bytes(), &mut out);
        put(&HEADERS.to_le_bytes(), &mut out);
        put(&0u32.to_le_bytes(), &mut out); // checksum
        put(&3u16.to_le_bytes(), &mut out); // console subsystem
        put(&0x8540u16.to_le_bytes(), &mut out); // dynamic base, NX, no SEH, terminal server aware
        for v in [0x10_0000u32, 0x1000, 0x10_0000, 0x1000, 0, 16] {
            put(&v.to_le_bytes(), &mut out);
        }
        for directory in 0..16 {
            let (rva, size) = if directory == 14 {
                (TEXT_RVA, CLI_SIZE)
            } else {
                (0, 0)
            };
            put(&rva.to_le_bytes(), &mut out);
            put(&size.to_le_bytes(), &mut out);
        }
        // Section table.
        put(b".text\0\0\0", &mut out);
        put(&text_size.to_le_bytes(), &mut out);
        put(&TEXT_RVA.to_le_bytes(), &mut out);
        put(&raw_size.to_le_bytes(), &mut out);
        put(&HEADERS.to_le_bytes(), &mut out);
        put(&[0u8; 12], &mut out);
        put(&0x6000_0020u32.to_le_bytes(), &mut out);

        // .text: CLI header, bodies, field data, metadata.
        let mut text = Vec::with_capacity(raw_size as usize);
        text.extend_from_slice(&CLI_SIZE.to_le_bytes());
        text.extend_from_slice(&2u16.to_le_bytes());
        text.extend_from_slice(&5u16.to_le_bytes());
        text.extend_from_slice(&metadata_rva.to_le_bytes());
        text.extend_from_slice(&(metadata.len() as u32).to_le_bytes());
        text.extend_from_slice(&1u32.to_le_bytes()); // IL only
        text.extend_from_slice(&entry_point.0.to_le_bytes());
        text.resize(CLI_SIZE as usize, 0);
        text.extend_from_slice(&self.il);
        text.resize((data_rva - TEXT_RVA) as usize, 0);
        text.extend_from_slice(&self.field_data);
        text.resize((metadata_rva - TEXT_RVA) as usize, 0);
        text.extend_from_slice(&metadata);
        text.resize(raw_size as usize, 0);
        out.extend_from_slice(&text);
        out
    }
}

/// The stored value of a coded index.
pub fn encode_coded(kind: CodedIndex, token: Token) -> u32 {
    if token.rid() == 0 {
        return 0;
    }
    let tag = kind
        .tables()
        .iter()
        .position(|t| *t == token.table_id())
        .unwrap_or_else(|| panic!("{token:?} is not a {kind:?}")) as u32;
    (token.rid() << kind.tag_bits()) | tag
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::{MethodDefRow, TypeDefRow};

    #[test]
    fn compressed_integers_round_trip() {
        for value in [0u32, 1, 0x7f, 0x80, 0x3fff, 0x4000, 0x1fff_ffff] {
            let mut out = Vec::new();
            compressed_u32(value, &mut out);
            assert_eq!(crate::Cursor::new(&out).compressed_u32().unwrap(), value);
        }
        for value in [
            0i32,
            1,
            -1,
            63,
            -64,
            64,
            -65,
            8191,
            -8192,
            8192,
            -8193,
            0x0fff_ffff,
            -0x1000_0000,
        ] {
            let mut out = Vec::new();
            compressed_i32(value, &mut out);
            assert_eq!(
                crate::Cursor::new(&out).compressed_i32().unwrap(),
                value,
                "{value}"
            );
        }
    }

    #[test]
    fn a_written_assembly_reads_back() {
        let mut b = Builder::new();
        let s = |b: &mut Builder, t: &str| b.string(t);
        let name = s(&mut b, "Test");
        let file = s(&mut b, "Test.dll");
        let mvid = b.guid([7; 16]);
        b.add(TableId::Module, &[0, file, mvid, 0, 0]);
        b.add(TableId::Assembly, &[0x8004, 1, 2, 3, 4, 0, 0, name, 0]);
        let corlib = s(&mut b, "mscorlib");
        let scope = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, 0, 0]);
        let (object_name, system) = (s(&mut b, "Object"), s(&mut b, "System"));
        let object = b.add(TableId::TypeRef, &[scope.0, object_name, system]);
        let module = s(&mut b, "<Module>");
        b.add(TableId::TypeDef, &[0, module, 0, 0, 1, 1]);
        let sig = MethodSig {
            header: crate::sig::header::HAS_THIS,
            generic_param_count: 0,
            ret: TypeSig::Primitive(Primitive::I4),
            params: vec![TypeSig::SzArray(Box::new(TypeSig::Primitive(
                Primitive::String,
            )))],
            required_param_count: 1,
        };
        let blob = b.blob(&method_blob(&sig));
        let rva = b.body(&Body {
            code: vec![0x16, 0x2a],
            max_stack: 1,
            ..Default::default()
        });
        let (c, n, m, args) = (
            s(&mut b, "C"),
            s(&mut b, "N"),
            s(&mut b, "M"),
            s(&mut b, "args"),
        );
        b.add(TableId::TypeDef, &[0x100001, c, n, object.0, 1, 1]);
        b.add(TableId::MethodDef, &[rva, 0, 0x86, m, blob, 1]);
        b.add(TableId::Param, &[0, 1, args]);
        let image = b.finish(Token(0));
        let assembly = crate::Assembly::parse(&image).unwrap();
        let tables = &assembly.metadata.tables;
        let row = TypeDefRow::read(tables, 2).unwrap();
        assert_eq!(assembly.metadata.strings.get(row.name.0).unwrap(), "C");
        assert_eq!(row.extends, object);
        let method = MethodDefRow::read(tables, 1).unwrap();
        let read =
            crate::sig::method(assembly.metadata.blobs.get(method.signature.0).unwrap()).unwrap();
        assert_eq!(read, sig);
        let body = assembly.method_body(method.rva).unwrap();
        assert_eq!(body.code, &[0x16, 0x2a]);
    }
}
