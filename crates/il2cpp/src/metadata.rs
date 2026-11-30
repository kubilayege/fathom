//! `global-metadata.dat`, metadata version 31 (Unity 2022.3 and 6000): the
//! definitions IL2CPP keeps from the assemblies it compiled.
//!
//! Indices are positions in the tables below; `NONE` (all bits set) marks a
//! missing index. Type references (`type_index`) point into the
//! `Il2CppType` table that lives in the library, read by
//! [`crate::registration`].

use crate::Result;

const MAGIC: u32 = 0xfab1_1baf;
pub const VERSION: u32 = 31;
const HEADER_SIZE: usize = 256;
pub const NONE: u32 = u32::MAX;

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
        if version != VERSION {
            return Err(format!(
                "IL2CPP metadata version {version} is not supported yet (version {VERSION}, Unity 2022.3 and 6000, is)"
            ));
        }
        let section = |index: usize| -> Result<&'a [u8]> {
            let start = word(8 + index * 8)? as usize;
            let size = word(12 + index * 8)? as usize;
            start
                .checked_add(size)
                .filter(|_| start >= HEADER_SIZE)
                .and_then(|end| data.get(start..end))
                .ok_or_else(|| format!("Metadata section {index} lies outside the file"))
        };
        let table = |index: usize, row: usize| -> Result<Table<'a>> {
            let bytes = section(index)?;
            if !bytes.len().is_multiple_of(row) {
                return Err(format!(
                    "Metadata section {index} is not a whole number of {row}-byte rows"
                ));
            }
            Ok(Table { bytes, row })
        };
        Ok(Self {
            data,
            string_literals: table(0, 8)?,
            string_literal_data: section(1)?,
            strings: section(2)?,
            events: table(3, 24)?,
            properties: table(4, 20)?,
            methods: table(5, 36)?,
            parameter_defaults: table(6, 12)?,
            field_defaults: table(7, 12)?,
            default_data: section(8)?,
            parameters: table(10, 12)?,
            fields: table(11, 12)?,
            generic_parameters: table(12, 16)?,
            generic_constraints: table(13, 4)?,
            generic_containers: table(14, 16)?,
            nested_types: table(15, 4)?,
            interfaces: table(16, 4)?,
            vtable_methods: table(17, 4)?,
            interface_offsets: table(18, 8)?,
            types: table(19, 88)?,
            images: table(20, 40)?,
            assemblies: table(21, 64)?,
            field_refs: table(22, 8)?,
            referenced_assemblies: table(23, 4)?,
            attribute_data: section(24)?,
            attribute_ranges: table(25, 8)?,
        })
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
        let r = self.types.row(index)?;
        Some(TypeDef {
            name: self.string(u32_at(r, 0)),
            namespace: self.string(u32_at(r, 4)),
            byval_type: u32_at(r, 8),
            declaring_type: u32_at(r, 12),
            parent: u32_at(r, 16),
            element_type: u32_at(r, 20),
            generic_container: u32_at(r, 24),
            flags: u32_at(r, 28),
            field_start: u32_at(r, 32),
            method_start: u32_at(r, 36),
            event_start: u32_at(r, 40),
            property_start: u32_at(r, 44),
            nested_start: u32_at(r, 48),
            interfaces_start: u32_at(r, 52),
            vtable_start: u32_at(r, 56),
            interface_offsets_start: u32_at(r, 60),
            method_count: u16_at(r, 64),
            property_count: u16_at(r, 66),
            field_count: u16_at(r, 68),
            event_count: u16_at(r, 70),
            nested_count: u16_at(r, 72),
            vtable_count: u16_at(r, 74),
            interfaces_count: u16_at(r, 76),
            interface_offsets_count: u16_at(r, 78),
            bits: u32_at(r, 80),
            token: u32_at(r, 84),
        })
    }

    pub fn method(&self, index: u32) -> Option<MethodDef<'a>> {
        let r = self.methods.row(index)?;
        Some(MethodDef {
            name: self.string(u32_at(r, 0)),
            declaring_type: u32_at(r, 4),
            return_type: u32_at(r, 8),
            return_parameter_token: u32_at(r, 12),
            parameter_start: u32_at(r, 16),
            generic_container: u32_at(r, 20),
            token: u32_at(r, 24),
            flags: u16_at(r, 28),
            impl_flags: u16_at(r, 30),
            slot: u16_at(r, 32),
            parameter_count: u16_at(r, 34),
        })
    }

    pub fn parameter(&self, index: u32) -> Option<ParameterDef<'a>> {
        let r = self.parameters.row(index)?;
        Some(ParameterDef {
            name: self.string(u32_at(r, 0)),
            token: u32_at(r, 4),
            type_index: u32_at(r, 8),
        })
    }

    pub fn field(&self, index: u32) -> Option<FieldDef<'a>> {
        let r = self.fields.row(index)?;
        Some(FieldDef {
            name: self.string(u32_at(r, 0)),
            type_index: u32_at(r, 4),
            token: u32_at(r, 8),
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
        let r = self.events.row(index)?;
        Some(EventDef {
            name: self.string(u32_at(r, 0)),
            type_index: u32_at(r, 4),
            add: u32_at(r, 8),
            remove: u32_at(r, 12),
            raise: u32_at(r, 16),
            token: u32_at(r, 20),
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
        let r = self.generic_parameters.row(index)?;
        Some(GenericParameter {
            container: u32_at(r, 0),
            name: self.string(u32_at(r, 4)),
            constraint_start: u16_at(r, 8),
            constraint_count: u16_at(r, 10),
            number: u16_at(r, 12),
            flags: u16_at(r, 14),
        })
    }

    /// The Il2CppType index of a generic parameter constraint.
    pub fn generic_constraint(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.generic_constraints.row(index)?, 0))
    }

    pub fn nested_type(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.nested_types.row(index)?, 0))
    }

    /// The Il2CppType index of an implemented interface.
    pub fn interface(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.interfaces.row(index)?, 0))
    }

    /// An encoded method index: the usage kind in the top three bits.
    pub fn vtable_method(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.vtable_methods.row(index)?, 0))
    }

    /// (Il2CppType index of the interface, first vtable slot).
    pub fn interface_offset(&self, index: u32) -> Option<(u32, u32)> {
        let r = self.interface_offsets.row(index)?;
        Some((u32_at(r, 0), u32_at(r, 4)))
    }

    pub fn image(&self, index: u32) -> Option<Image<'a>> {
        let r = self.images.row(index)?;
        Some(Image {
            name: self.string(u32_at(r, 0)),
            assembly: u32_at(r, 4),
            type_start: u32_at(r, 8),
            type_count: u32_at(r, 12),
            exported_type_start: u32_at(r, 16),
            exported_type_count: u32_at(r, 20),
            entry_point: u32_at(r, 24),
            token: u32_at(r, 28),
            attribute_start: u32_at(r, 32),
            attribute_count: u32_at(r, 36),
        })
    }

    pub fn assembly(&self, index: u32) -> Option<AssemblyDef<'a>> {
        let r = self.assemblies.row(index)?;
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
        let r = self.field_refs.row(index)?;
        Some((u32_at(r, 0), u32_at(r, 4)))
    }

    /// The text of a string literal.
    pub fn string_literal(&self, index: u32) -> Option<&'a str> {
        let r = self.string_literals.row(index)?;
        let (length, start) = (u32_at(r, 0) as usize, u32_at(r, 4) as usize);
        std::str::from_utf8(
            self.string_literal_data
                .get(start..start.checked_add(length)?)?,
        )
        .ok()
    }

    fn find_default(&self, table: &Table<'a>, owner: u32) -> Option<DefaultValue> {
        // Rows are sorted by owner.
        let (mut low, mut high) = (0usize, table.len());
        while low < high {
            let mid = (low + high) / 2;
            let r = table.row(mid as u32)?;
            match u32_at(r, 0).cmp(&owner) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => {
                    return Some(DefaultValue {
                        type_index: u32_at(r, 4),
                        data: u32_at(r, 8),
                    });
                }
            }
        }
        // Not sorted after all: scan.
        (0..table.len() as u32).find_map(|i| {
            let r = table.row(i)?;
            (u32_at(r, 0) == owner).then(|| DefaultValue {
                type_index: u32_at(r, 4),
                data: u32_at(r, 8),
            })
        })
    }

    pub fn field_default(&self, field: u32) -> Option<DefaultValue> {
        self.find_default(&self.field_defaults, field)
    }

    pub fn parameter_default(&self, parameter: u32) -> Option<DefaultValue> {
        self.find_default(&self.parameter_defaults, parameter)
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
