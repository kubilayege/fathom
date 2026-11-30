//! Member lists and the lookups that tie rows of one table to rows of another.

use crate::error::{Result, bail};
use crate::metadata::Metadata;
use crate::tables::*;
use std::collections::HashMap;

impl Metadata<'_> {
    /// Rows `first..=last` of `target`, resolved through `pointer` when that
    /// table has rows. This mirrors how the runtime reads member lists.
    fn list(&self, first: u32, last: u32, target: TableId, pointer: TableId) -> Result<Vec<u32>> {
        if first > last {
            return Ok(Vec::new());
        }
        if (last - first) as usize
            > self
                .tables
                .row_count(target)
                .max(self.tables.row_count(pointer)) as usize
        {
            bail!(
                "{} list {first}..={last} is longer than the table",
                target.name()
            );
        }
        if self.tables.row_count(pointer) == 0 {
            return Ok((first..=last).collect());
        }
        (first..=last)
            .map(|rid| self.tables.row(pointer, rid).map(|row| row.get(0)))
            .collect()
    }

    /// End of a member list that runs to the end of its table.
    fn list_end(&self, target: TableId, pointer: TableId) -> u32 {
        match self.tables.row_count(pointer) {
            0 => self.tables.row_count(target),
            count => count,
        }
    }

    /// Bounds of the list that `owner` row starts in column `column` of `table`.
    fn owned_range(
        &self,
        table: TableId,
        owner: u32,
        column: usize,
        target: TableId,
        pointer: TableId,
    ) -> Result<(u32, u32)> {
        let first = self.tables.row(table, owner)?.get(column);
        if first == 0 {
            return Ok((1, 0));
        }
        let last = if owner == self.tables.row_count(table) {
            self.list_end(target, pointer)
        } else {
            self.tables
                .row(table, owner + 1)?
                .get(column)
                .wrapping_sub(1)
        };
        Ok((first, last))
    }

    pub fn type_fields(&self, type_def: u32) -> Result<Vec<u32>> {
        let (first, last) = self.owned_range(
            TableId::TypeDef,
            type_def,
            4,
            TableId::Field,
            TableId::FieldPtr,
        )?;
        self.list(first, last, TableId::Field, TableId::FieldPtr)
    }

    pub fn type_methods(&self, type_def: u32) -> Result<Vec<u32>> {
        let (first, last) = self.owned_range(
            TableId::TypeDef,
            type_def,
            5,
            TableId::MethodDef,
            TableId::MethodPtr,
        )?;
        self.list(first, last, TableId::MethodDef, TableId::MethodPtr)
    }

    pub fn method_params(&self, method: u32) -> Result<Vec<u32>> {
        let (first, last) = self.owned_range(
            TableId::MethodDef,
            method,
            5,
            TableId::Param,
            TableId::ParamPtr,
        )?;
        self.list(first, last, TableId::Param, TableId::ParamPtr)
    }

    fn map_row(&self, table: TableId, type_def: u32) -> Option<u32> {
        (1..=self.tables.row_count(table))
            .find(|&rid| self.tables.row(table, rid).map(|row| row.get(0)) == Ok(type_def))
    }

    pub fn type_properties(&self, type_def: u32) -> Result<Vec<u32>> {
        let Some(map) = self.map_row(TableId::PropertyMap, type_def) else {
            return Ok(Vec::new());
        };
        let (first, last) = self.owned_range(
            TableId::PropertyMap,
            map,
            1,
            TableId::Property,
            TableId::PropertyPtr,
        )?;
        self.list(first, last, TableId::Property, TableId::PropertyPtr)
    }

    pub fn type_events(&self, type_def: u32) -> Result<Vec<u32>> {
        let Some(map) = self.map_row(TableId::EventMap, type_def) else {
            return Ok(Vec::new());
        };
        let (first, last) =
            self.owned_range(TableId::EventMap, map, 1, TableId::Event, TableId::EventPtr)?;
        self.list(first, last, TableId::Event, TableId::EventPtr)
    }
}

/// Reverse lookups between tables, built once per module. A malformed row or
/// member list only drops its own entries, so one bad row cannot hide the rest.
#[derive(Clone, Debug, Default)]
pub struct Relations {
    pub method_owner: HashMap<u32, u32>,
    pub field_owner: HashMap<u32, u32>,
    pub enclosing_type: HashMap<u32, u32>,
    pub generic_params: HashMap<Token, Vec<u32>>,
    pub generic_param_constraints: HashMap<u32, Vec<u32>>,
    pub interface_impls: HashMap<u32, Vec<u32>>,
    pub method_impls: HashMap<u32, Vec<u32>>,
    pub semantics: HashMap<Token, Vec<u32>>,
    pub constant: HashMap<Token, u32>,
    pub field_marshal: HashMap<Token, u32>,
    pub impl_map: HashMap<Token, u32>,
    pub class_layout: HashMap<u32, u32>,
    pub field_layout: HashMap<u32, u32>,
    pub field_rva: HashMap<u32, u32>,
    /// MethodSemantics rows by method: (association, row).
    pub method_semantics: HashMap<u32, Vec<(Token, u32)>>,
    /// CustomAttribute rows by the token they are attached to.
    pub custom_attributes: HashMap<Token, Vec<u32>>,
}

impl Relations {
    pub fn build(metadata: &Metadata) -> Self {
        let tables = &metadata.tables;
        let mut relations = Self::default();
        let rows = |table| 1..=tables.row_count(table);

        for type_def in rows(TableId::TypeDef) {
            for method in metadata.type_methods(type_def).unwrap_or_default() {
                relations.method_owner.insert(method, type_def);
            }
            for field in metadata.type_fields(type_def).unwrap_or_default() {
                relations.field_owner.insert(field, type_def);
            }
        }
        for rid in rows(TableId::NestedClass) {
            let Ok(row) = NestedClassRow::read(tables, rid) else {
                continue;
            };
            relations
                .enclosing_type
                .entry(row.nested)
                .or_insert(row.enclosing);
        }
        for rid in rows(TableId::GenericParam) {
            let Ok(row) = GenericParamRow::read(tables, rid) else {
                continue;
            };
            relations
                .generic_params
                .entry(row.owner)
                .or_default()
                .push(rid);
        }
        for rid in rows(TableId::GenericParamConstraint) {
            let Ok(row) = GenericParamConstraintRow::read(tables, rid) else {
                continue;
            };
            relations
                .generic_param_constraints
                .entry(row.owner)
                .or_default()
                .push(rid);
        }
        for rid in rows(TableId::InterfaceImpl) {
            let Ok(row) = InterfaceImplRow::read(tables, rid) else {
                continue;
            };
            relations
                .interface_impls
                .entry(row.class)
                .or_default()
                .push(rid);
        }
        for rid in rows(TableId::MethodImpl) {
            let Ok(row) = MethodImplRow::read(tables, rid) else {
                continue;
            };
            relations
                .method_impls
                .entry(row.class)
                .or_default()
                .push(rid);
        }
        for rid in rows(TableId::MethodSemantics) {
            let Ok(row) = MethodSemanticsRow::read(tables, rid) else {
                continue;
            };
            relations
                .semantics
                .entry(row.association)
                .or_default()
                .push(rid);
            relations
                .method_semantics
                .entry(row.method)
                .or_default()
                .push((row.association, rid));
        }
        for rid in rows(TableId::Constant) {
            let Ok(row) = ConstantRow::read(tables, rid) else {
                continue;
            };
            relations.constant.entry(row.parent).or_insert(rid);
        }
        for rid in rows(TableId::FieldMarshal) {
            let Ok(row) = FieldMarshalRow::read(tables, rid) else {
                continue;
            };
            relations.field_marshal.entry(row.parent).or_insert(rid);
        }
        for rid in rows(TableId::ImplMap) {
            let Ok(row) = ImplMapRow::read(tables, rid) else {
                continue;
            };
            relations
                .impl_map
                .entry(row.member_forwarded)
                .or_insert(rid);
        }
        for rid in rows(TableId::ClassLayout) {
            let Ok(row) = ClassLayoutRow::read(tables, rid) else {
                continue;
            };
            relations.class_layout.entry(row.parent).or_insert(rid);
        }
        for rid in rows(TableId::FieldLayout) {
            let Ok(row) = FieldLayoutRow::read(tables, rid) else {
                continue;
            };
            relations.field_layout.entry(row.field).or_insert(rid);
        }
        for rid in rows(TableId::FieldRva) {
            let Ok(row) = FieldRvaRow::read(tables, rid) else {
                continue;
            };
            relations.field_rva.entry(row.field).or_insert(rid);
        }
        for rid in rows(TableId::CustomAttribute) {
            let Ok(row) = CustomAttributeRow::read(tables, rid) else {
                continue;
            };
            relations
                .custom_attributes
                .entry(row.parent)
                .or_default()
                .push(rid);
        }
        relations
    }
}
