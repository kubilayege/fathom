//! The table stream (`#~` or `#-`) and the typed rows of every table
//! (ECMA-335 II.22, II.24.2.6, and the Portable PDB tables 0x30 to 0x37).

use crate::error::{Result, bail};
use crate::reader::Cursor;
use std::fmt;

/// A metadata token: table number in the high byte, one-based row in the low 24 bits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Token(pub u32);

impl Token {
    pub fn new(table: TableId, rid: u32) -> Self {
        Self(((table as u32) << 24) | rid)
    }

    pub fn table(self) -> u8 {
        (self.0 >> 24) as u8
    }

    pub fn table_id(self) -> Option<TableId> {
        TableId::from_u8(self.table())
    }

    pub fn rid(self) -> u32 {
        self.0 & 0x00ff_ffff
    }

    pub fn is_null(self) -> bool {
        self.rid() == 0
    }
}

impl fmt::Debug for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#010x}", self.0)
    }
}

/// Index into `#Strings`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct StringIndex(pub u32);
/// Index into `#Blob`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct BlobIndex(pub u32);
/// One-based index into `#GUID`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct GuidIndex(pub u32);

/// The storage of one table column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Column {
    U16,
    U32,
    /// A one-byte value followed by a padding byte (`Constant.Type`).
    U8Padded,
    String,
    Guid,
    Blob,
    Index(TableId),
    Coded(CodedIndex),
}

/// ECMA-335 II.24.2.6 coded index kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodedIndex {
    TypeDefOrRef,
    HasConstant,
    HasCustomAttribute,
    HasFieldMarshal,
    HasDeclSecurity,
    MemberRefParent,
    HasSemantics,
    MethodDefOrRef,
    MemberForwarded,
    Implementation,
    CustomAttributeType,
    ResolutionScope,
    TypeOrMethodDef,
    HasCustomDebugInformation,
}

impl CodedIndex {
    /// The tables selected by each tag value; `None` marks an unused tag.
    pub fn tables(self) -> &'static [Option<TableId>] {
        use TableId::*;
        match self {
            Self::TypeDefOrRef => &[Some(TypeDef), Some(TypeRef), Some(TypeSpec)],
            Self::HasConstant => &[Some(Field), Some(Param), Some(Property)],
            Self::HasCustomAttribute => &[
                Some(MethodDef),
                Some(Field),
                Some(TypeRef),
                Some(TypeDef),
                Some(Param),
                Some(InterfaceImpl),
                Some(MemberRef),
                Some(Module),
                Some(DeclSecurity),
                Some(Property),
                Some(Event),
                Some(StandAloneSig),
                Some(ModuleRef),
                Some(TypeSpec),
                Some(Assembly),
                Some(AssemblyRef),
                Some(File),
                Some(ExportedType),
                Some(ManifestResource),
                Some(GenericParam),
                Some(GenericParamConstraint),
                Some(MethodSpec),
            ],
            Self::HasFieldMarshal => &[Some(Field), Some(Param)],
            Self::HasDeclSecurity => &[Some(TypeDef), Some(MethodDef), Some(Assembly)],
            Self::MemberRefParent => &[
                Some(TypeDef),
                Some(TypeRef),
                Some(ModuleRef),
                Some(MethodDef),
                Some(TypeSpec),
            ],
            Self::HasSemantics => &[Some(Event), Some(Property)],
            Self::MethodDefOrRef => &[Some(MethodDef), Some(MemberRef)],
            Self::MemberForwarded => &[Some(Field), Some(MethodDef)],
            Self::Implementation => &[Some(File), Some(AssemblyRef), Some(ExportedType)],
            Self::CustomAttributeType => &[None, None, Some(MethodDef), Some(MemberRef), None],
            Self::ResolutionScope => &[
                Some(Module),
                Some(ModuleRef),
                Some(AssemblyRef),
                Some(TypeRef),
            ],
            Self::TypeOrMethodDef => &[Some(TypeDef), Some(MethodDef)],
            Self::HasCustomDebugInformation => &[
                Some(MethodDef),
                Some(Field),
                Some(TypeRef),
                Some(TypeDef),
                Some(Param),
                Some(InterfaceImpl),
                Some(MemberRef),
                Some(Module),
                Some(DeclSecurity),
                Some(Property),
                Some(Event),
                Some(StandAloneSig),
                Some(ModuleRef),
                Some(TypeSpec),
                Some(Assembly),
                Some(AssemblyRef),
                Some(File),
                Some(ExportedType),
                Some(ManifestResource),
                Some(GenericParam),
                Some(GenericParamConstraint),
                Some(MethodSpec),
                Some(Document),
                Some(LocalScope),
                Some(LocalVariable),
                Some(LocalConstant),
                Some(ImportScope),
            ],
        }
    }

    pub fn tag_bits(self) -> u32 {
        let count = self.tables().len() as u32;
        32 - (count - 1).leading_zeros()
    }

    pub fn decode(self, value: u32) -> Result<Token> {
        let bits = self.tag_bits();
        let tag = (value & ((1 << bits) - 1)) as usize;
        let Some(Some(table)) = self.tables().get(tag) else {
            bail!("{self:?} coded index {value:#x} has an invalid tag {tag}");
        };
        let rid = value >> bits;
        if rid > 0x00ff_ffff {
            bail!("{self:?} coded index {value:#x} has a row past 24 bits");
        }
        Ok(Token::new(*table, rid))
    }
}

macro_rules! column {
    (u16) => {
        Column::U16
    };
    (u32) => {
        Column::U32
    };
    (u8pad) => {
        Column::U8Padded
    };
    (string) => {
        Column::String
    };
    (guid) => {
        Column::Guid
    };
    (blob) => {
        Column::Blob
    };
    (index $table:ident) => {
        Column::Index(TableId::$table)
    };
    (coded $kind:ident) => {
        Column::Coded(CodedIndex::$kind)
    };
}

macro_rules! field_type {
    (u16) => {
        u16
    };
    (u32) => {
        u32
    };
    (u8pad) => {
        u8
    };
    (string) => {
        StringIndex
    };
    (guid) => {
        GuidIndex
    };
    (blob) => {
        BlobIndex
    };
    (index $table:ident) => {
        u32
    };
    (coded $kind:ident) => {
        Token
    };
}

macro_rules! field_value {
    ($value:ident, u16) => {
        $value as u16
    };
    ($value:ident, u32) => {
        $value
    };
    ($value:ident, u8pad) => {
        $value as u8
    };
    ($value:ident, string) => {
        StringIndex($value)
    };
    ($value:ident, guid) => {
        GuidIndex($value)
    };
    ($value:ident, blob) => {
        BlobIndex($value)
    };
    ($value:ident, index $table:ident) => {
        $value
    };
    ($value:ident, coded $kind:ident) => {
        CodedIndex::$kind.decode($value)?
    };
}

macro_rules! tables {
    ($( $id:literal $name:ident $row:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* $(,)? } )*) => {
        /// Metadata table numbers.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        #[repr(u8)]
        pub enum TableId { $( $name = $id, )* }

        impl TableId {
            pub const ALL: &'static [TableId] = &[ $( TableId::$name, )* ];

            pub fn from_u8(value: u8) -> Option<Self> {
                match value { $( $id => Some(Self::$name), )* _ => None }
            }

            pub fn name(self) -> &'static str {
                match self { $( Self::$name => stringify!($name), )* }
            }

            pub fn columns(self) -> &'static [Column] {
                match self { $( Self::$name => &[ $( column!($kind $( $arg )?), )* ], )* }
            }
        }

        $(
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub struct $row { $( pub $field: field_type!($kind $( $arg )?), )* }

            impl $row {
                pub const TABLE: TableId = TableId::$name;

                #[allow(unused_assignments, unused_mut, unused_variables)]
                pub fn read(tables: &Tables, rid: u32) -> Result<Self> {
                    let row = tables.row(TableId::$name, rid)?;
                    let mut column = 0;
                    Ok(Self { $( $field: {
                        let value = row.get(column);
                        column += 1;
                        field_value!(value, $kind $( $arg )?)
                    }, )* })
                }
            }
        )*
    };
}

tables! {
    0x00 Module ModuleRow { generation: u16, name: string, mvid: guid, enc_id: guid, enc_base_id: guid }
    0x01 TypeRef TypeRefRow { resolution_scope: coded(ResolutionScope), name: string, namespace: string }
    0x02 TypeDef TypeDefRow {
        flags: u32, name: string, namespace: string, extends: coded(TypeDefOrRef),
        field_list: index(Field), method_list: index(MethodDef),
    }
    0x03 FieldPtr FieldPtrRow { field: index(Field) }
    0x04 Field FieldRow { flags: u16, name: string, signature: blob }
    0x05 MethodPtr MethodPtrRow { method: index(MethodDef) }
    0x06 MethodDef MethodDefRow {
        rva: u32, impl_flags: u16, flags: u16, name: string, signature: blob, param_list: index(Param),
    }
    0x07 ParamPtr ParamPtrRow { param: index(Param) }
    0x08 Param ParamRow { flags: u16, sequence: u16, name: string }
    0x09 InterfaceImpl InterfaceImplRow { class: index(TypeDef), interface: coded(TypeDefOrRef) }
    0x0a MemberRef MemberRefRow { class: coded(MemberRefParent), name: string, signature: blob }
    0x0b Constant ConstantRow { kind: u8pad, parent: coded(HasConstant), value: blob }
    0x0c CustomAttribute CustomAttributeRow {
        parent: coded(HasCustomAttribute), constructor: coded(CustomAttributeType), value: blob,
    }
    0x0d FieldMarshal FieldMarshalRow { parent: coded(HasFieldMarshal), native_type: blob }
    0x0e DeclSecurity DeclSecurityRow { action: u16, parent: coded(HasDeclSecurity), permission_set: blob }
    0x0f ClassLayout ClassLayoutRow { packing_size: u16, class_size: u32, parent: index(TypeDef) }
    0x10 FieldLayout FieldLayoutRow { offset: u32, field: index(Field) }
    0x11 StandAloneSig StandAloneSigRow { signature: blob }
    0x12 EventMap EventMapRow { parent: index(TypeDef), event_list: index(Event) }
    0x13 EventPtr EventPtrRow { event: index(Event) }
    0x14 Event EventRow { flags: u16, name: string, event_type: coded(TypeDefOrRef) }
    0x15 PropertyMap PropertyMapRow { parent: index(TypeDef), property_list: index(Property) }
    0x16 PropertyPtr PropertyPtrRow { property: index(Property) }
    0x17 Property PropertyRow { flags: u16, name: string, signature: blob }
    0x18 MethodSemantics MethodSemanticsRow {
        semantics: u16, method: index(MethodDef), association: coded(HasSemantics),
    }
    0x19 MethodImpl MethodImplRow {
        class: index(TypeDef), body: coded(MethodDefOrRef), declaration: coded(MethodDefOrRef),
    }
    0x1a ModuleRef ModuleRefRow { name: string }
    0x1b TypeSpec TypeSpecRow { signature: blob }
    0x1c ImplMap ImplMapRow {
        flags: u16, member_forwarded: coded(MemberForwarded), import_name: string, import_scope: index(ModuleRef),
    }
    0x1d FieldRva FieldRvaRow { rva: u32, field: index(Field) }
    0x1e EncLog EncLogRow { token: u32, func_code: u32 }
    0x1f EncMap EncMapRow { token: u32 }
    0x20 Assembly AssemblyRow {
        hash_algorithm: u32, major: u16, minor: u16, build: u16, revision: u16, flags: u32,
        public_key: blob, name: string, culture: string,
    }
    0x21 AssemblyProcessor AssemblyProcessorRow { processor: u32 }
    0x22 AssemblyOs AssemblyOsRow { platform: u32, major: u32, minor: u32 }
    0x23 AssemblyRef AssemblyRefRow {
        major: u16, minor: u16, build: u16, revision: u16, flags: u32, public_key_or_token: blob,
        name: string, culture: string, hash_value: blob,
    }
    0x24 AssemblyRefProcessor AssemblyRefProcessorRow { processor: u32, assembly_ref: index(AssemblyRef) }
    0x25 AssemblyRefOs AssemblyRefOsRow { platform: u32, major: u32, minor: u32, assembly_ref: index(AssemblyRef) }
    0x26 File FileRow { flags: u32, name: string, hash_value: blob }
    0x27 ExportedType ExportedTypeRow {
        flags: u32, type_def_id: u32, name: string, namespace: string, implementation: coded(Implementation),
    }
    0x28 ManifestResource ManifestResourceRow {
        offset: u32, flags: u32, name: string, implementation: coded(Implementation),
    }
    0x29 NestedClass NestedClassRow { nested: index(TypeDef), enclosing: index(TypeDef) }
    0x2a GenericParam GenericParamRow { number: u16, flags: u16, owner: coded(TypeOrMethodDef), name: string }
    0x2b MethodSpec MethodSpecRow { method: coded(MethodDefOrRef), instantiation: blob }
    0x2c GenericParamConstraint GenericParamConstraintRow {
        owner: index(GenericParam), constraint: coded(TypeDefOrRef),
    }
    0x30 Document DocumentRow { name: blob, hash_algorithm: guid, hash: blob, language: guid }
    0x31 MethodDebugInformation MethodDebugInformationRow { document: index(Document), sequence_points: blob }
    0x32 LocalScope LocalScopeRow {
        method: index(MethodDef), import_scope: index(ImportScope), variable_list: index(LocalVariable),
        constant_list: index(LocalConstant), start_offset: u32, length: u32,
    }
    0x33 LocalVariable LocalVariableRow { attributes: u16, index: u16, name: string }
    0x34 LocalConstant LocalConstantRow { name: string, signature: blob }
    0x35 ImportScope ImportScopeRow { parent: index(ImportScope), imports: blob }
    0x36 StateMachineMethod StateMachineMethodRow { move_next: index(MethodDef), kickoff: index(MethodDef) }
    0x37 CustomDebugInformation CustomDebugInformationRow {
        parent: coded(HasCustomDebugInformation), kind: guid, value: blob,
    }
}

#[derive(Clone, Debug)]
struct Layout {
    offset: usize,
    row_size: usize,
    columns: Vec<(usize, usize)>,
}

/// Heap size flags in the table stream header.
pub mod heap_sizes {
    pub const LARGE_STRINGS: u8 = 0x01;
    pub const LARGE_GUIDS: u8 = 0x02;
    pub const LARGE_BLOBS: u8 = 0x04;
    pub const EXTRA_DATA: u8 = 0x40;
}

/// The decoded table stream: row counts, column layouts, and raw row access.
#[derive(Clone, Debug)]
pub struct Tables<'a> {
    data: &'a [u8],
    pub major_version: u8,
    pub minor_version: u8,
    pub heap_sizes: u8,
    pub valid: u64,
    pub sorted: u64,
    rows: [u32; 64],
    layouts: Vec<Option<Layout>>,
}

/// A raw row: the decoded unsigned value of each column.
pub struct Row<'t> {
    bytes: &'t [u8],
    layout: &'t Layout,
}

impl Row<'_> {
    pub fn get(&self, column: usize) -> u32 {
        let (offset, width) = self.layout.columns[column];
        let mut value = 0u32;
        for (shift, byte) in self.bytes[offset..offset + width].iter().enumerate() {
            value |= u32::from(*byte) << (8 * shift);
        }
        value
    }
}

impl<'a> Tables<'a> {
    /// Parses a table stream. `large_indices` forces four-byte heap and table
    /// references, as a `#JTD` stream does for minimal delta metadata.
    pub fn parse(data: &'a [u8], large_indices: bool) -> Result<Self> {
        let mut cursor = Cursor::new(data);
        cursor.skip(4)?;
        let major_version = cursor.u8()?;
        let minor_version = cursor.u8()?;
        let heap_sizes = cursor.u8()?;
        cursor.skip(1)?;
        let valid = cursor.u64()?;
        let sorted = cursor.u64()?;
        let mut rows = [0u32; 64];
        for (table, count) in rows.iter_mut().enumerate() {
            if valid & (1 << table) != 0 {
                *count = cursor.u32()?;
            }
        }
        if heap_sizes & heap_sizes::EXTRA_DATA != 0 {
            cursor.skip(4)?;
        }
        let heap_width = |flag: u8| {
            if large_indices || heap_sizes & flag != 0 {
                4
            } else {
                2
            }
        };
        let string_width = heap_width(heap_sizes::LARGE_STRINGS);
        let guid_width = heap_width(heap_sizes::LARGE_GUIDS);
        let blob_width = heap_width(heap_sizes::LARGE_BLOBS);
        let index_width = |table: TableId| {
            if large_indices || rows[table as usize] >= 0x1_0000 {
                4
            } else {
                2
            }
        };
        let coded_width = |kind: CodedIndex| {
            let limit = 1u32 << (16 - kind.tag_bits());
            let largest = kind
                .tables()
                .iter()
                .flatten()
                .map(|t| rows[*t as usize])
                .max()
                .unwrap_or(0);
            if large_indices || largest >= limit {
                4
            } else {
                2
            }
        };
        let mut layouts = vec![None; 64];
        let mut offset = cursor.pos();
        for table in 0..64u8 {
            if valid & (1 << table) == 0 {
                continue;
            }
            let Some(id) = TableId::from_u8(table) else {
                bail!("the table stream declares unknown table {table:#04x}");
            };
            let mut columns = Vec::new();
            let mut row_size = 0;
            for column in id.columns() {
                let width = match column {
                    Column::U16 | Column::U8Padded => 2,
                    Column::U32 => 4,
                    Column::String => string_width,
                    Column::Guid => guid_width,
                    Column::Blob => blob_width,
                    Column::Index(target) => index_width(*target),
                    Column::Coded(kind) => coded_width(*kind),
                };
                columns.push((row_size, width));
                row_size += width;
            }
            let size = row_size * rows[table as usize] as usize;
            if offset + size > data.len() {
                bail!(
                    "table {} ({} rows of {row_size} bytes) passes the end of the table stream",
                    id.name(),
                    rows[table as usize]
                );
            }
            layouts[table as usize] = Some(Layout {
                offset,
                row_size,
                columns,
            });
            offset += size;
        }
        Ok(Self {
            data,
            major_version,
            minor_version,
            heap_sizes,
            valid,
            sorted,
            rows,
            layouts,
        })
    }

    pub fn row_count(&self, table: TableId) -> u32 {
        self.rows[table as usize]
    }

    pub fn is_sorted(&self, table: TableId) -> bool {
        self.sorted & (1 << table as u8) != 0
    }

    /// Byte size of one row, or zero for an absent table.
    pub fn row_size(&self, table: TableId) -> usize {
        self.layouts[table as usize]
            .as_ref()
            .map_or(0, |layout| layout.row_size)
    }

    /// Offset of the table's first row within the table stream.
    pub fn offset(&self, table: TableId) -> Option<usize> {
        self.layouts[table as usize]
            .as_ref()
            .map(|layout| layout.offset)
    }

    pub fn row(&self, table: TableId, rid: u32) -> Result<Row<'_>> {
        let count = self.rows[table as usize];
        if rid == 0 || rid > count {
            bail!("{} row {rid} is out of range (1..={count})", table.name());
        }
        let layout = self.layouts[table as usize]
            .as_ref()
            .expect("present table has a layout");
        let start = layout.offset + (rid as usize - 1) * layout.row_size;
        Ok(Row {
            bytes: &self.data[start..start + layout.row_size],
            layout,
        })
    }
}
