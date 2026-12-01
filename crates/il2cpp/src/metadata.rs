//! `global-metadata.dat`: the definitions IL2CPP keeps from the assemblies
//! it compiled. Versions 31 (Unity 2022.3 to 6000.0) and 39 (Unity 6000.1
//! and later).
//!
//! Indices are positions in the tables below; `NONE` (all bits set) marks a
//! missing index. Type references (`type_index`) point into the
//! `Il2CppType` table that lives in the library, read by
//! [`crate::registration`].
//!
//! Version 39 gives each section a row count besides its offset and size,
//! and writes some indices as narrow as their target table allows: type
//! indices, type definition indices, generic container indices and
//! parameter indices take 1, 2 or 4 bytes (all bits set still meaning
//! none). A type index is as wide as a parameter row has bytes beyond its
//! name and token, since the `Il2CppType` table is in the library; the
//! others follow their table's row count. It drops a type definition's
//! element type and a string literal's length (the next literal's start
//! ends it), and adds a module token to an assembly. The row sizes this
//! gives are checked for every table on reading.

use crate::Result;

const MAGIC: u32 = 0xfab1_1baf;
/// The metadata versions read.
pub const VERSIONS: [u32; 2] = [31, 39];
pub const NONE: u32 = u32::MAX;

/// The bytes of the indices whose width varies (version 39).
#[derive(Clone, Copy, Debug, PartialEq)]
struct Widths {
    ty: usize,
    def: usize,
    container: usize,
    parameter: usize,
}

/// How many bytes index a table of `count` rows, all bits set kept for
/// none.
fn index_width(count: usize) -> usize {
    if count <= 0xff {
        1
    } else if count <= 0xffff {
        2
    } else {
        4
    }
}

/// Reads a row's fields in order.
struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn u32(&mut self) -> u32 {
        let v = u32_at(self.bytes, self.at);
        self.at += 4;
        v
    }

    fn u16(&mut self) -> u16 {
        let v = u16_at(self.bytes, self.at);
        self.at += 2;
        v
    }

    /// An index `width` bytes wide; all bits set is none.
    fn index(&mut self, width: usize) -> u32 {
        let v = match width {
            1 => u32::from(self.bytes[self.at]).wrapping_add(1) as u8 as u32,
            2 => u32::from(u16_at(self.bytes, self.at)).wrapping_add(1) & 0xffff,
            _ => u32_at(self.bytes, self.at).wrapping_add(1),
        };
        self.at += width;
        // Shifted by one so that all bits set (none) is zero.
        v.wrapping_sub(1)
    }
}

#[derive(Clone, Copy)]
struct Table<'a> {
    bytes: &'a [u8],
    row: usize,
}

impl<'a> Table<'a> {
    fn len(&self) -> usize {
        self.bytes.len() / self.row
    }

    fn row(&self, index: u32) -> Option<&'a [u8]> {
        let start = (index as usize).checked_mul(self.row)?;
        self.bytes.get(start..start.checked_add(self.row)?)
    }
}

fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().expect("row width"))
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("row width"))
}

pub struct Metadata<'a> {
    data: &'a [u8],
    pub version: u32,
    widths: Widths,
    /// The Il2CppType index of `System.Enum` (version 39 writes an enum's
    /// underlying type where its base type would be).
    enum_type: u32,
    strings: &'a [u8],
    string_literals: Table<'a>,
    string_literal_data: &'a [u8],
    events: Table<'a>,
    properties: Table<'a>,
    methods: Table<'a>,
    parameter_defaults: Table<'a>,
    field_defaults: Table<'a>,
    default_data: &'a [u8],
    parameters: Table<'a>,
    fields: Table<'a>,
    generic_parameters: Table<'a>,
    generic_constraints: Table<'a>,
    generic_containers: Table<'a>,
    nested_types: Table<'a>,
    interfaces: Table<'a>,
    vtable_methods: Table<'a>,
    interface_offsets: Table<'a>,
    types: Table<'a>,
    images: Table<'a>,
    assemblies: Table<'a>,
    field_refs: Table<'a>,
    referenced_assemblies: Table<'a>,
    attribute_data: &'a [u8],
    attribute_ranges: Table<'a>,
}

#[derive(Clone, Copy, Debug)]
pub struct TypeDef<'a> {
    pub name: &'a str,
    pub namespace: &'a str,
    pub byval_type: u32,
    pub declaring_type: u32,
    pub parent: u32,
    pub element_type: u32,
    pub generic_container: u32,
    pub flags: u32,
    pub field_start: u32,
    pub method_start: u32,
    pub event_start: u32,
    pub property_start: u32,
    pub nested_start: u32,
    pub interfaces_start: u32,
    pub vtable_start: u32,
    pub interface_offsets_start: u32,
    pub method_count: u16,
    pub property_count: u16,
    pub field_count: u16,
    pub event_count: u16,
    pub nested_count: u16,
    pub vtable_count: u16,
    pub interfaces_count: u16,
    pub interface_offsets_count: u16,
    pub bits: u32,
    pub token: u32,
}

impl TypeDef<'_> {
    pub fn is_value_type(&self) -> bool {
        self.bits & 1 != 0
    }

    pub fn is_enum(&self) -> bool {
        self.bits & 2 != 0
    }

    /// The packing size given in a `StructLayout`, when one was.
    pub fn packing(&self) -> Option<u16> {
        // packing_size (bits 6..9) holds the log2 code; the specified one
        // (bits 12..15) is kept when bit 10 says packing was not default.
        (self.bits >> 10 & 1 == 0).then(|| {
            let code = self.bits >> 12 & 0xf;
            if code == 0 { 0 } else { 1 << (code - 1) }
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct MethodDef<'a> {
    pub name: &'a str,
    pub declaring_type: u32,
    pub return_type: u32,
    pub return_parameter_token: u32,
    pub parameter_start: u32,
    pub generic_container: u32,
    pub token: u32,
    pub flags: u16,
    pub impl_flags: u16,
    pub slot: u16,
    pub parameter_count: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct ParameterDef<'a> {
    pub name: &'a str,
    pub token: u32,
    pub type_index: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldDef<'a> {
    pub name: &'a str,
    pub type_index: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct PropertyDef<'a> {
    pub name: &'a str,
    /// Getter and setter as offsets from the type's first method.
    pub get: u32,
    pub set: u32,
    pub flags: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct EventDef<'a> {
    pub name: &'a str,
    pub type_index: u32,
    pub add: u32,
    pub remove: u32,
    pub raise: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GenericContainer {
    /// The type or method definition that owns the parameters.
    pub owner: u32,
    pub count: u32,
    pub is_method: bool,
    pub parameter_start: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GenericParameter<'a> {
    pub container: u32,
    pub name: &'a str,
    pub constraint_start: u16,
    pub constraint_count: u16,
    pub number: u16,
    pub flags: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct Image<'a> {
    pub name: &'a str,
    pub assembly: u32,
    pub type_start: u32,
    pub type_count: u32,
    pub exported_type_start: u32,
    pub exported_type_count: u32,
    pub entry_point: u32,
    pub token: u32,
    pub attribute_start: u32,
    pub attribute_count: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct AssemblyDef<'a> {
    pub image: u32,
    pub token: u32,
    pub referenced_start: u32,
    pub referenced_count: u32,
    pub name: &'a str,
    pub culture: &'a str,
    pub hash_algorithm: u32,
    pub flags: u32,
    pub version: [u16; 4],
    pub public_key_token: [u8; 8],
    /// The public key; empty when the assembly has none.
    pub public_key: &'a [u8],
}

/// A default value: the Il2CppType of the data and where it starts.
#[derive(Clone, Copy, Debug)]
pub struct DefaultValue {
    pub type_index: u32,
    pub data: u32,
}

impl<'a> Metadata<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let word = |at: usize| -> Result<u32> {
            data.get(at..at + 4)
                .map(|b| u32::from_le_bytes(b.try_into().expect("four bytes")))
                .ok_or_else(|| "The metadata file is truncated".to_string())
        };
        if word(0)? != MAGIC {
            return Err("The metadata file does not start with the IL2CPP signature".into());
        }
        let version = word(4)?;
        if !VERSIONS.contains(&version) {
            return Err(format!(
                "IL2CPP metadata version {version} is not supported yet (versions 31, Unity 2022.3 \
                 to 6000.0, and 39, Unity 6000.1 and later, are)"
            ));
        }
        // Each section: offset and size; version 39 adds the row count.
        let entry = if version >= 39 { 12 } else { 8 };
        let header = 8 + 31 * entry;
        let section = |index: usize| -> Result<&'a [u8]> {
            let start = word(8 + index * entry)? as usize;
            let size = word(12 + index * entry)? as usize;
            start
                .checked_add(size)
                .filter(|_| start >= header)
                .and_then(|end| data.get(start..end))
                .ok_or_else(|| format!("Metadata section {index} lies outside the file"))
        };
        let count = |index: usize| -> Result<usize> { Ok(word(16 + index * entry)? as usize) };
        let widths = if version >= 39 {
            let parameters = count(10)?;
            Widths {
                ty: section(10)?
                    .len()
                    .checked_div(parameters)
                    .and_then(|row| row.checked_sub(8))
                    .filter(|w| matches!(w, 1 | 2 | 4))
                    .unwrap_or(4),
                def: index_width(count(19)?),
                container: index_width(count(14)?),
                parameter: index_width(parameters),
            }
        } else {
            Widths {
                ty: 4,
                def: 4,
                container: 4,
                parameter: 4,
            }
        };
        let w = widths;
        let v39 = version >= 39;
        let table = |index: usize, row: usize| -> Result<Table<'a>> {
            let bytes = section(index)?;
            let whole =
                bytes.len().is_multiple_of(row) && (!v39 || bytes.len() / row == count(index)?);
            if !whole {
                return Err(format!(
                    "Metadata section {index} is not a whole number of {row}-byte rows"
                ));
            }
            Ok(Table { bytes, row })
        };
        let mut metadata = Self {
            data,
            version,
            widths,
            enum_type: NONE,
            string_literals: table(0, if v39 { 4 } else { 8 })?,
            string_literal_data: section(1)?,
            strings: section(2)?,
            events: table(3, 20 + w.ty)?,
            properties: table(4, 20)?,
            methods: table(5, 20 + w.def + w.ty + w.parameter + w.container)?,
            parameter_defaults: table(6, 4 + w.parameter + w.ty)?,
            field_defaults: table(7, 8 + w.ty)?,
            default_data: section(8)?,
            parameters: table(10, 8 + w.ty)?,
            fields: table(11, 8 + w.ty)?,
            generic_parameters: table(12, 12 + w.container)?,
            generic_constraints: table(13, w.ty)?,
            generic_containers: table(14, 16)?,
            nested_types: table(15, 4)?,
            interfaces: table(16, w.ty)?,
            vtable_methods: table(17, 4)?,
            interface_offsets: table(18, 4 + w.ty)?,
            types: table(19, if v39 { 68 + 3 * w.ty + w.container } else { 88 })?,
            images: table(20, 32 + 2 * w.def)?,
            assemblies: table(21, if v39 { 68 } else { 64 })?,
            field_refs: table(22, 4 + w.ty)?,
            referenced_assemblies: table(23, 4)?,
            attribute_data: section(24)?,
            attribute_ranges: table(25, 8)?,
        };
        if v39 {
            metadata.enum_type = (0..metadata.type_count())
                .filter_map(|t| metadata.type_def(t))
                .find(|d| d.namespace == "System" && d.name == "Enum")
                .map_or(NONE, |d| d.byval_type);
        }
        Ok(metadata)
    }

    pub fn bytes(&self) -> &'a [u8] {
        self.data
    }

    pub fn string(&self, offset: u32) -> &'a str {
        let Some(bytes) = self.strings.get(offset as usize..) else {
            return "";
        };
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        std::str::from_utf8(&bytes[..end]).unwrap_or("")
    }

    pub fn type_count(&self) -> u32 {
        self.types.len() as u32
    }

    pub fn method_count(&self) -> u32 {
        self.methods.len() as u32
    }

    pub fn field_count(&self) -> u32 {
        self.fields.len() as u32
    }

    pub fn image_count(&self) -> u32 {
        self.images.len() as u32
    }

    pub fn assembly_count(&self) -> u32 {
        self.assemblies.len() as u32
    }

    pub fn string_literal_count(&self) -> u32 {
        self.string_literals.len() as u32
    }

    pub fn type_def(&self, index: u32) -> Option<TypeDef<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.types.row(index)?);
        let name = self.string(c.u32());
        let namespace = self.string(c.u32());
        let byval_type = c.index(w.ty);
        let declaring_type = c.index(w.ty);
        let parent = c.index(w.ty);
        let element_type = if self.version >= 39 {
            NONE
        } else {
            c.index(w.ty)
        };
        let mut d = TypeDef {
            name,
            namespace,
            byval_type,
            declaring_type,
            parent,
            element_type,
            generic_container: c.index(w.container),
            flags: c.u32(),
            field_start: c.u32(),
            method_start: c.u32(),
            event_start: c.u32(),
            property_start: c.u32(),
            nested_start: c.u32(),
            interfaces_start: c.u32(),
            vtable_start: c.u32(),
            interface_offsets_start: c.u32(),
            method_count: c.u16(),
            property_count: c.u16(),
            field_count: c.u16(),
            event_count: c.u16(),
            nested_count: c.u16(),
            vtable_count: c.u16(),
            interfaces_count: c.u16(),
            interface_offsets_count: c.u16(),
            bits: c.u32(),
            token: c.u32(),
        };
        // Version 39 keeps an enum's underlying type where the base type
        // goes; the base type is System.Enum.
        if self.version >= 39 {
            if d.is_enum() {
                d.element_type = d.parent;
                d.parent = self.enum_type;
            } else {
                d.element_type = d.byval_type;
            }
        }
        Some(d)
    }

    pub fn method(&self, index: u32) -> Option<MethodDef<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.methods.row(index)?);
        Some(MethodDef {
            name: self.string(c.u32()),
            declaring_type: c.index(w.def),
            return_type: c.index(w.ty),
            return_parameter_token: c.u32(),
            parameter_start: c.index(w.parameter),
            generic_container: c.index(w.container),
            token: c.u32(),
            flags: c.u16(),
            impl_flags: c.u16(),
            slot: c.u16(),
            parameter_count: c.u16(),
        })
    }

    pub fn parameter(&self, index: u32) -> Option<ParameterDef<'a>> {
        let mut c = Cursor::new(self.parameters.row(index)?);
        Some(ParameterDef {
            name: self.string(c.u32()),
            token: c.u32(),
            type_index: c.index(self.widths.ty),
        })
    }

    pub fn field(&self, index: u32) -> Option<FieldDef<'a>> {
        let mut c = Cursor::new(self.fields.row(index)?);
        Some(FieldDef {
            name: self.string(c.u32()),
            type_index: c.index(self.widths.ty),
            token: c.u32(),
        })
    }

    pub fn property(&self, index: u32) -> Option<PropertyDef<'a>> {
        let r = self.properties.row(index)?;
        Some(PropertyDef {
            name: self.string(u32_at(r, 0)),
            get: u32_at(r, 4),
            set: u32_at(r, 8),
            flags: u32_at(r, 12),
            token: u32_at(r, 16),
        })
    }

    pub fn event(&self, index: u32) -> Option<EventDef<'a>> {
        let mut c = Cursor::new(self.events.row(index)?);
        Some(EventDef {
            name: self.string(c.u32()),
            type_index: c.index(self.widths.ty),
            add: c.u32(),
            remove: c.u32(),
            raise: c.u32(),
            token: c.u32(),
        })
    }

    pub fn generic_container(&self, index: u32) -> Option<GenericContainer> {
        let r = self.generic_containers.row(index)?;
        Some(GenericContainer {
            owner: u32_at(r, 0),
            count: u32_at(r, 4),
            is_method: u32_at(r, 8) != 0,
            parameter_start: u32_at(r, 12),
        })
    }

    pub fn generic_parameter(&self, index: u32) -> Option<GenericParameter<'a>> {
        let mut c = Cursor::new(self.generic_parameters.row(index)?);
        Some(GenericParameter {
            container: c.index(self.widths.container),
            name: self.string(c.u32()),
            constraint_start: c.u16(),
            constraint_count: c.u16(),
            number: c.u16(),
            flags: c.u16(),
        })
    }

    /// The Il2CppType index of a generic parameter constraint.
    pub fn generic_constraint(&self, index: u32) -> Option<u32> {
        Some(Cursor::new(self.generic_constraints.row(index)?).index(self.widths.ty))
    }

    pub fn nested_type(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.nested_types.row(index)?, 0))
    }

    /// The Il2CppType index of an implemented interface.
    pub fn interface(&self, index: u32) -> Option<u32> {
        Some(Cursor::new(self.interfaces.row(index)?).index(self.widths.ty))
    }

    /// An encoded method index: the usage kind in the top three bits.
    pub fn vtable_method(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.vtable_methods.row(index)?, 0))
    }

    /// (Il2CppType index of the interface, first vtable slot).
    pub fn interface_offset(&self, index: u32) -> Option<(u32, u32)> {
        let mut c = Cursor::new(self.interface_offsets.row(index)?);
        Some((c.index(self.widths.ty), c.u32()))
    }

    pub fn image(&self, index: u32) -> Option<Image<'a>> {
        let def = self.widths.def;
        let mut c = Cursor::new(self.images.row(index)?);
        Some(Image {
            name: self.string(c.u32()),
            assembly: c.u32(),
            type_start: c.index(def),
            type_count: c.u32(),
            exported_type_start: c.index(def),
            exported_type_count: c.u32(),
            entry_point: c.u32(),
            token: c.u32(),
            attribute_start: c.u32(),
            attribute_count: c.u32(),
        })
    }

    pub fn assembly(&self, index: u32) -> Option<AssemblyDef<'a>> {
        let row = self.assemblies.row(index)?;
        // Version 39 has a module token after the assembly's: read the rest
        // as if it were not there.
        let mut shifted;
        let r: &[u8] = if self.version >= 39 {
            shifted = row[..8].to_vec();
            shifted.extend_from_slice(&row[12..]);
            &shifted
        } else {
            row
        };
        Some(AssemblyDef {
            image: u32_at(r, 0),
            token: u32_at(r, 4),
            referenced_start: u32_at(r, 8),
            referenced_count: u32_at(r, 12),
            name: self.string(u32_at(r, 16)),
            culture: self.string(u32_at(r, 20)),
            hash_algorithm: u32_at(r, 28),
            flags: u32_at(r, 36),
            version: [
                u32_at(r, 40) as u16,
                u32_at(r, 44) as u16,
                u32_at(r, 48) as u16,
                u32_at(r, 52) as u16,
            ],
            public_key_token: r[56..64].try_into().expect("eight bytes"),
            public_key: {
                // A compressed length, then the key's bytes.
                let at = u32_at(r, 24) as usize;
                let bytes = self.strings.get(at..).unwrap_or(&[]);
                match bytes.first() {
                    Some(&first) if first < 0x80 => {
                        bytes.get(1..1 + usize::from(first)).unwrap_or(&[])
                    }
                    Some(&first) if first < 0xc0 && bytes.len() >= 2 => {
                        let length = (usize::from(first & 0x3f) << 8) | usize::from(bytes[1]);
                        bytes.get(2..2 + length).unwrap_or(&[])
                    }
                    _ => &[],
                }
            },
        })
    }

    /// The assembly index an assembly references.
    pub fn referenced_assembly(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.referenced_assemblies.row(index)?, 0))
    }

    /// (Il2CppType index of the declaring type, field index within it).
    pub fn field_ref(&self, index: u32) -> Option<(u32, u32)> {
        let mut c = Cursor::new(self.field_refs.row(index)?);
        Some((c.index(self.widths.ty), c.u32()))
    }

    /// The text of a string literal.
    pub fn string_literal(&self, index: u32) -> Option<&'a str> {
        let r = self.string_literals.row(index)?;
        let (length, start) = if self.version >= 39 {
            // Only where it starts; the next one (a last row ends the data)
            // says where it ends.
            let start = u32_at(r, 0) as usize;
            let end = match self.string_literals.row(index + 1) {
                Some(next) => u32_at(next, 0) as usize,
                None => self.string_literal_data.len(),
            };
            (end.checked_sub(start)?, start)
        } else {
            (u32_at(r, 0) as usize, u32_at(r, 4) as usize)
        };
        std::str::from_utf8(
            self.string_literal_data
                .get(start..start.checked_add(length)?)?,
        )
        .ok()
    }

    /// (owner, Il2CppType index, data offset) of a default value row; the
    /// owner is `owner` bytes wide.
    fn default_row(&self, table: &Table<'a>, owner: usize, index: u32) -> Option<(u32, u32, u32)> {
        let mut c = Cursor::new(table.row(index)?);
        Some((c.index(owner), c.index(self.widths.ty), c.u32()))
    }

    fn find_default(&self, table: &Table<'a>, owner: usize, of: u32) -> Option<DefaultValue> {
        let found = |(_, type_index, data): (u32, u32, u32)| DefaultValue { type_index, data };
        // Rows are sorted by owner.
        let (mut low, mut high) = (0usize, table.len());
        while low < high {
            let mid = (low + high) / 2;
            let r = self.default_row(table, owner, mid as u32)?;
            match r.0.cmp(&of) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => return Some(found(r)),
            }
        }
        // Not sorted after all: scan.
        (0..table.len() as u32)
            .filter_map(|i| self.default_row(table, owner, i))
            .find(|r| r.0 == of)
            .map(found)
    }

    pub fn field_default(&self, field: u32) -> Option<DefaultValue> {
        self.find_default(&self.field_defaults, 4, field)
    }

    pub fn parameter_default(&self, parameter: u32) -> Option<DefaultValue> {
        self.find_default(&self.parameter_defaults, self.widths.parameter, parameter)
    }

    /// Default value and field data bytes from `offset` on.
    pub fn default_data(&self, offset: u32) -> Option<&'a [u8]> {
        self.default_data.get(offset as usize..)
    }

    /// The custom attribute blob of the token's owner in an image.
    pub fn attribute_blob(&self, image: &Image<'a>, token: u32) -> Option<&'a [u8]> {
        let start = image.attribute_start;
        let end = start.checked_add(image.attribute_count)?;
        let (mut low, mut high) = (start, end);
        while low < high {
            let mid = (low + high) / 2;
            let r = self.attribute_ranges.row(mid)?;
            match u32_at(r, 0).cmp(&token) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => {
                    let from = u32_at(r, 4) as usize;
                    let to = match self.attribute_ranges.row(mid + 1) {
                        Some(next) => u32_at(next, 4) as usize,
                        None => self.attribute_data.len(),
                    };
                    return self.attribute_data.get(from..to);
                }
            }
        }
        None
    }
}
