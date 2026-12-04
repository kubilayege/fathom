//! Lifts a method's IL into the typed control-flow graph of [`crate::ir`].
//!
//! The import runs in two passes. The first finds every block's entry stack by
//! abstract interpretation over the stack categories, merging at joins until
//! nothing changes. The second builds the graph once, with block parameters of
//! those final types, so no value is ever retyped after it is used.

use crate::det::HashMap;
use crate::error::{Error, Result, bail};
use crate::ir::*;
use crate::opcodes::{Instruction, Operand};
use crate::sig::{self, MethodSig, Primitive, TypeKind, TypeSig};
use crate::tables::*;
use crate::universe::{ModuleId, TypeDefId, Universe};
use crate::{Assembly, ClauseKind, Relations};
use std::collections::BTreeSet;

/// Imports method bodies of one module. Built with [`Importer::in_universe`],
/// it resolves types defined in other assemblies to learn whether they are
/// enums, value types or classes; built with [`Importer::new`], such a type
/// keeps its token and may get the `Unknown` stack category.
pub struct Importer<'m, 'a> {
    assembly: &'m Assembly<'a>,
    relations: &'m Relations,
    universe: Option<(&'m Universe<'a>, ModuleId)>,
}

struct MethodContext {
    args: Vec<Ty>,
    locals: Vec<Ty>,
    ret: Option<Ty>,
}

/// One basic block before it is typed: a range of decoded instructions.
#[derive(Clone, Copy)]
struct Span {
    first: usize,
    end: usize,
}

const MAX_PASSES_PER_BLOCK: usize = 64;

impl<'m, 'a> Importer<'m, 'a> {
    pub fn new(assembly: &'m Assembly<'a>, relations: &'m Relations) -> Self {
        Self {
            assembly,
            relations,
            universe: None,
        }
    }

    /// An importer for `module` that resolves types across `universe`.
    pub fn in_universe(universe: &'m Universe<'a>, module: ModuleId) -> Self {
        let loaded = universe.module(module);
        Self {
            assembly: &loaded.assembly,
            relations: &loaded.relations,
            universe: Some((universe, module)),
        }
    }

    /// The stack category of a type resolved in the universe.
    fn kind_of_definition(&self, universe: &Universe<'a>, id: TypeDefId) -> Option<StackKind> {
        match universe.enum_underlying(id).ok()? {
            Some(TypeSig::Primitive(primitive)) => {
                Some(self.kind_of(&TypeSig::Primitive(primitive)))
            }
            Some(_) => Some(StackKind::Value),
            None => Some(if universe.is_value_type(id).ok()? {
                StackKind::Value
            } else {
                StackKind::Ref
            }),
        }
    }

    fn tables(&self) -> &Tables<'a> {
        &self.assembly.metadata.tables
    }

    fn blob(&self, index: BlobIndex) -> Result<&'a [u8]> {
        self.assembly.metadata.blobs.get(index.0)
    }

    fn name_is(&self, name: StringIndex, namespace: StringIndex, expected: (&str, &str)) -> bool {
        let strings = &self.assembly.metadata.strings;
        strings.bytes(namespace.0).ok() == Some(expected.0.as_bytes())
            && strings.bytes(name.0).ok() == Some(expected.1.as_bytes())
    }

    /// The primitive a TypeDef or TypeRef token of a top-level `System` type
    /// stands for.
    fn primitive_named(&self, token: Token) -> Option<Primitive> {
        let (name, namespace) = match token.table_id() {
            Some(TableId::TypeRef) => {
                let row = TypeRefRow::read(self.tables(), token.rid()).ok()?;
                if row.resolution_scope.table_id() == Some(TableId::TypeRef) {
                    return None;
                }
                (row.name, row.namespace)
            }
            Some(TableId::TypeDef) => {
                if self.relations.enclosing_type.contains_key(&token.rid()) {
                    return None;
                }
                let row = TypeDefRow::read(self.tables(), token.rid()).ok()?;
                (row.name, row.namespace)
            }
            _ => return None,
        };
        let strings = &self.assembly.metadata.strings;
        if strings.bytes(namespace.0).ok()? != b"System" {
            return None;
        }
        Some(match strings.bytes(name.0).ok()? {
            b"Boolean" => Primitive::Bool,
            b"Char" => Primitive::Char,
            b"SByte" => Primitive::I1,
            b"Byte" => Primitive::U1,
            b"Int16" => Primitive::I2,
            b"UInt16" => Primitive::U2,
            b"Int32" => Primitive::I4,
            b"UInt32" => Primitive::U4,
            b"Int64" => Primitive::I8,
            b"UInt64" => Primitive::U8,
            b"Single" => Primitive::R4,
            b"Double" => Primitive::R8,
            b"IntPtr" => Primitive::IntPtr,
            b"UIntPtr" => Primitive::UIntPtr,
            _ => return None,
        })
    }

    /// Whether `token` (TypeDef or TypeRef) names `namespace.name`.
    fn token_names(&self, token: Token, expected: (&str, &str)) -> bool {
        match token.table_id() {
            Some(TableId::TypeRef) => TypeRefRow::read(self.tables(), token.rid())
                .is_ok_and(|row| self.name_is(row.name, row.namespace, expected)),
            Some(TableId::TypeDef) => TypeDefRow::read(self.tables(), token.rid())
                .is_ok_and(|row| self.name_is(row.name, row.namespace, expected)),
            _ => false,
        }
    }

    /// For a TypeDef of this module: `Some(underlying)` for an enum, `Some(None)`
    /// for another value type, `None` for a reference type.
    fn local_value_type(&self, rid: u32) -> Option<Option<TypeSig>> {
        let row = TypeDefRow::read(self.tables(), rid).ok()?;
        if row.extends.is_null() || self.name_is(row.name, row.namespace, ("System", "Enum")) {
            return None;
        }
        if self.token_names(row.extends, ("System", "Enum")) {
            let underlying = self
                .assembly
                .metadata
                .type_fields(rid)
                .ok()
                .and_then(|fields| {
                    fields.into_iter().find_map(|field| {
                        let field = FieldRow::read(self.tables(), field).ok()?;
                        if field.flags & 0x10 != 0 {
                            return None; // static
                        }
                        sig::field(self.blob(field.signature).ok()?).ok()
                    })
                });
            return Some(underlying);
        }
        if self.token_names(row.extends, ("System", "ValueType"))
            && !self.name_is(row.name, row.namespace, ("System", "Enum"))
        {
            return Some(None);
        }
        None
    }

    /// The type a TypeDef, TypeRef or TypeSpec token denotes.
    fn token_type(&self, token: Token) -> Result<TypeSig> {
        match token.table_id() {
            Some(TableId::TypeDef) => {
                let kind = match self.local_value_type(token.rid()) {
                    Some(_) => TypeKind::ValueType,
                    None => TypeKind::Class,
                };
                Ok(TypeSig::Type(kind, token))
            }
            Some(TableId::TypeRef) => Ok(TypeSig::Type(TypeKind::Unspecified, token)),
            Some(TableId::TypeSpec) => {
                let row = TypeSpecRow::read(self.tables(), token.rid())?;
                sig::type_spec(self.blob(row.signature)?)
            }
            _ => bail!("token {:#010x} is not a type", token.0),
        }
    }

    /// The stack type of a value of type `sig`.
    fn ty_of(&self, sig: &TypeSig) -> Ty {
        let kind = self.kind_of(sig);
        Ty::exact(kind, sig.clone())
    }

    fn kind_of(&self, sig: &TypeSig) -> StackKind {
        match sig {
            TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => self.kind_of(ty),
            TypeSig::Primitive(primitive) => match primitive {
                Primitive::Bool
                | Primitive::Char
                | Primitive::I1
                | Primitive::U1
                | Primitive::I2
                | Primitive::U2
                | Primitive::I4
                | Primitive::U4 => StackKind::I4,
                Primitive::I8 | Primitive::U8 => StackKind::I8,
                Primitive::IntPtr | Primitive::UIntPtr => StackKind::I,
                Primitive::R4 | Primitive::R8 => StackKind::F,
                Primitive::String | Primitive::Object => StackKind::Ref,
                Primitive::TypedReference => StackKind::Value,
                Primitive::Void => StackKind::Unknown,
            },
            TypeSig::Ptr(_) | TypeSig::FnPtr(_) => StackKind::I,
            TypeSig::ByRef(_) => StackKind::ByRef,
            TypeSig::SzArray(_) | TypeSig::Array(..) => StackKind::Ref,
            TypeSig::GenericInst(generic, _) => match self.kind_of(generic) {
                StackKind::I4 | StackKind::I8 => StackKind::Value,
                other => other,
            },
            TypeSig::Var(_) | TypeSig::MVar(_) => StackKind::Unknown,
            // `System.Int32` named by a token (unbox.any, box, ldobj)
            // is the primitive.
            TypeSig::Type(_, token) if let Some(primitive) = self.primitive_named(*token) => {
                self.kind_of(&TypeSig::Primitive(primitive))
            }
            TypeSig::Type(kind, token) => match (kind, token.table_id()) {
                (TypeKind::Class, _) => StackKind::Ref,
                (_, Some(TableId::TypeDef | TableId::TypeRef))
                    if let Some(kind) = self.universe.and_then(|(universe, module)| {
                        let id = universe.resolve_type_token(module, *token).ok()?;
                        self.kind_of_definition(universe, id)
                    }) =>
                {
                    kind
                }
                (_, Some(TableId::TypeDef)) => match self.local_value_type(token.rid()) {
                    Some(Some(underlying)) => self.kind_of(&underlying),
                    Some(None) => StackKind::Value,
                    None if *kind == TypeKind::ValueType => StackKind::Value,
                    None => StackKind::Ref,
                },
                (_, Some(TableId::TypeSpec)) => match self.token_type(*token) {
                    Ok(spec) if !matches!(spec, TypeSig::Type(_, t) if t == *token) => {
                        self.kind_of(&spec)
                    }
                    _ => StackKind::Unknown,
                },
                (TypeKind::ValueType, _) => StackKind::Value,
                _ => StackKind::Unknown,
            },
        }
    }

    /// The signature a call to `token` uses, with the generic arguments of the
    /// declaring type and method substituted where the token supplies them.
    fn method_sig(&self, token: Token) -> Result<MethodSig> {
        match token.table_id() {
            Some(TableId::MethodDef) => {
                let row = MethodDefRow::read(self.tables(), token.rid())?;
                sig::method(self.blob(row.signature)?)
            }
            Some(TableId::MemberRef) => {
                let row = MemberRefRow::read(self.tables(), token.rid())?;
                let signature = sig::method(self.blob(row.signature)?)?;
                let class_args = self.class_args(row.class);
                Ok(subst_method(&signature, &class_args, &[]))
            }
            Some(TableId::MethodSpec) => {
                let row = MethodSpecRow::read(self.tables(), token.rid())?;
                let method_args = sig::method_spec(self.blob(row.instantiation)?)?;
                let generic = self.method_sig(row.method)?;
                Ok(subst_method(&generic, &[], &method_args))
            }
            _ => bail!("token {:#010x} is not a method", token.0),
        }
    }

    /// The type that declares the method `token`, for `newobj`.
    fn method_parent(&self, token: Token) -> Result<TypeSig> {
        match token.table_id() {
            Some(TableId::MethodDef) => match self.relations.method_owner.get(&token.rid()) {
                Some(&owner) => self.token_type(Token::new(TableId::TypeDef, owner)),
                None => bail!("method {:#010x} has no declaring type", token.0),
            },
            Some(TableId::MemberRef) => {
                let row = MemberRefRow::read(self.tables(), token.rid())?;
                self.token_type(row.class)
            }
            Some(TableId::MethodSpec) => {
                let row = MethodSpecRow::read(self.tables(), token.rid())?;
                self.method_parent(row.method)
            }
            _ => bail!("token {:#010x} is not a method", token.0),
        }
    }

    fn class_args(&self, parent: Token) -> Vec<TypeSig> {
        if parent.table_id() != Some(TableId::TypeSpec) {
            return Vec::new();
        }
        match self.token_type(parent) {
            Ok(TypeSig::GenericInst(_, args)) => args,
            _ => Vec::new(),
        }
    }

    fn field_type(&self, token: Token) -> Result<TypeSig> {
        match token.table_id() {
            Some(TableId::Field) => {
                let row = FieldRow::read(self.tables(), token.rid())?;
                sig::field(self.blob(row.signature)?)
            }
            Some(TableId::MemberRef) => {
                let row = MemberRefRow::read(self.tables(), token.rid())?;
                let field = sig::field(self.blob(row.signature)?)?;
                Ok(subst(&field, &self.class_args(row.class), &[]))
            }
            _ => bail!("token {:#010x} is not a field", token.0),
        }
    }

    fn method_context(
        &self,
        rid: u32,
        row: &MethodDefRow,
        local_signature: Token,
    ) -> Result<MethodContext> {
        let signature = sig::method(self.blob(row.signature)?)?;
        let mut args = Vec::new();
        let has_this = signature.header & sig::header::HAS_THIS != 0;
        let explicit_this = signature.header & sig::header::EXPLICIT_THIS != 0;
        if has_this && !explicit_this {
            let owner = self.relations.method_owner.get(&rid).copied().unwrap_or(0);
            let owner_token = Token::new(TableId::TypeDef, owner);
            let mut this = self.token_type(owner_token)?;
            let generic_count = self
                .relations
                .generic_params
                .get(&owner_token)
                .map_or(0, Vec::len);
            if generic_count > 0 {
                this = TypeSig::GenericInst(
                    Box::new(this),
                    (0..generic_count as u32).map(TypeSig::Var).collect(),
                );
            }
            args.push(if self.kind_of(&this) == StackKind::Ref {
                Ty::exact(StackKind::Ref, this)
            } else {
                Ty::exact(StackKind::ByRef, TypeSig::ByRef(Box::new(this)))
            });
        }
        args.extend(signature.params.iter().map(|p| self.ty_of(p)));
        let locals = if local_signature.is_null() {
            Vec::new()
        } else {
            if local_signature.table_id() != Some(TableId::StandAloneSig) {
                bail!(
                    "local signature token {:#010x} is not a StandAloneSig",
                    local_signature.0
                );
            }
            let row = StandAloneSigRow::read(self.tables(), local_signature.rid())?;
            sig::locals(self.blob(row.signature)?)?
                .iter()
                .map(|l| self.ty_of(l))
                .collect()
        };
        let ret = self.return_ty(&signature.ret);
        Ok(MethodContext { args, locals, ret })
    }

    /// Imports the body of MethodDef row `rid`.
    pub fn import(&self, rid: u32) -> Result<Function> {
        let row = MethodDefRow::read(self.tables(), rid)?;
        if row.rva == 0 || row.impl_flags & 3 != 0 {
            bail!("method {rid} has no IL body");
        }
        let body = self.assembly.method_body(row.rva)?;
        let instructions = crate::opcodes::decode(body.code)?;
        if instructions.is_empty() {
            bail!("method {rid} has an empty IL body");
        }
        let context = self.method_context(rid, &row, body.local_signature)?;
        let code_size = body.code.len() as u32;

        let mut index_of =
            HashMap::with_capacity_and_hasher(instructions.len(), Default::default());
        for (index, instruction) in instructions.iter().enumerate() {
            index_of.insert(instruction.offset, index);
        }
        let boundary = |offset: u32, what: &str| -> Result<()> {
            if offset == code_size || index_of.contains_key(&offset) {
                Ok(())
            } else {
                bail!("{what} IL_{offset:04x} is not an instruction boundary")
            }
        };

        let mut leaders = BTreeSet::from([0u32]);
        for (index, instruction) in instructions.iter().enumerate() {
            let next = instructions.get(index + 1).map(|i| i.offset);
            match &instruction.operand {
                Operand::Target(target) => {
                    let target = target_offset(*target, code_size)?;
                    boundary(target, "branch target")?;
                    leaders.insert(target);
                }
                Operand::Targets(targets) => {
                    for &target in targets {
                        let target = target_offset(target, code_size)?;
                        boundary(target, "switch target")?;
                        leaders.insert(target);
                    }
                }
                _ => {}
            }
            if ends_block(instruction) {
                leaders.extend(next);
            }
            // A store to a pinned local ends its block, so the region the
            // pin covers starts at a block boundary.
            let stored = match (instruction.opcode.value, &instruction.operand) {
                (code @ 0x0a..=0x0d, _) => Some(code - 0x0a),
                (0x13 | 0xfe0e, Operand::Var(n)) => Some(*n),
                _ => None,
            };
            if let Some(local) = stored
                && context
                    .locals
                    .get(local as usize)
                    .and_then(|l| l.sig.as_ref())
                    .is_some_and(is_pinned)
            {
                leaders.extend(next);
            }
        }
        for clause in &body.clauses {
            let try_end = clause.try_offset.checked_add(clause.try_length);
            let handler_end = clause.handler_offset.checked_add(clause.handler_length);
            let (Some(try_end), Some(handler_end)) = (try_end, handler_end) else {
                bail!("exception clause range overflows");
            };
            let mut points = vec![
                clause.try_offset,
                try_end,
                clause.handler_offset,
                handler_end,
            ];
            if clause.kind() == ClauseKind::Filter {
                if clause.class_token_or_filter >= clause.handler_offset {
                    bail!(
                        "filter at IL_{:04x} does not precede its handler",
                        clause.class_token_or_filter
                    );
                }
                points.push(clause.class_token_or_filter);
            }
            for point in points {
                if point > code_size {
                    bail!("exception clause offset IL_{point:04x} is past the code end");
                }
                boundary(point, "exception clause offset")?;
                if point < code_size {
                    leaders.insert(point);
                }
            }
        }
        leaders.retain(|&offset| offset < code_size);
        let starts: Vec<u32> = leaders.into_iter().collect();
        let spans: Vec<Span> = starts
            .iter()
            .enumerate()
            .map(|(b, start)| {
                let first = index_of[start];
                let end = starts
                    .get(b + 1)
                    .map_or(instructions.len(), |next| index_of[next]);
                Span { first, end }
            })
            .collect();
        let block_at: HashMap<u32, usize> =
            starts.iter().enumerate().map(|(b, &s)| (s, b)).collect();

        let regions = build_regions(&body.clauses);
        let mut seeds: Vec<(usize, Vec<Ty>)> = vec![(0, Vec::new())];
        let exception = |token: Option<Token>| -> Result<Ty> {
            Ok(match token {
                Some(token) => Ty::exact(StackKind::Ref, self.token_type(token)?),
                None => Ty::exact(StackKind::Ref, TypeSig::Primitive(Primitive::Object)),
            })
        };
        for region in &regions {
            let Some(&block) = block_at.get(&region.start) else {
                continue;
            };
            let stack = match region.kind {
                RegionKind::Catch => vec![exception(region.catch_type)?],
                RegionKind::Filter | RegionKind::FilterHandler => vec![exception(None)?],
                _ => continue,
            };
            seeds.push((block, stack));
        }
        for region in &regions {
            if matches!(region.kind, RegionKind::Finally | RegionKind::Fault)
                && let Some(&block) = block_at.get(&region.start)
            {
                seeds.push((block, Vec::new()));
            }
        }

        // Pass 1: entry stack types.
        let mut entry: Vec<Option<Vec<Ty>>> = vec![None; spans.len()];
        let mut conflicts = BTreeSet::new();
        let mut worklist = Vec::new();
        for (block, stack) in seeds {
            merge_into(&mut entry[block], stack, starts[block], &mut conflicts)?;
            worklist.push(block);
        }
        let mut passes = vec![0usize; spans.len()];
        while let Some(block) = worklist.pop() {
            passes[block] += 1;
            if passes[block] > MAX_PASSES_PER_BLOCK {
                bail!("stack types at IL_{:04x} do not settle", starts[block]);
            }
            let mut scratch = Function::empty(Token(0));
            let stack = entry[block].clone().expect("queued blocks have a stack");
            let lowered = self.lower(
                &context,
                &instructions,
                &spans,
                &block_at,
                block,
                &stack,
                &mut scratch,
            )?;
            for (successor, edge_values) in lowered.exits {
                let types = edge_values
                    .iter()
                    .map(|v| scratch.value(*v).ty.clone())
                    .collect();
                if merge_into(
                    &mut entry[successor],
                    types,
                    starts[successor],
                    &mut conflicts,
                )? {
                    worklist.push(successor);
                }
            }
        }

        // Pass 2: the graph.
        let mut function = Function::empty(Token::new(TableId::MethodDef, rid));
        function.args = context.args.clone();
        function.locals = context.locals.clone();
        function.ret = context.ret.clone();
        function.init_locals = body.init_locals;
        let mut new_id = vec![None; spans.len()];
        for (block, stack) in entry.iter().enumerate() {
            if stack.is_some() {
                new_id[block] = Some(BlockId(new_id.iter().flatten().count() as u32));
            } else {
                let start = starts[block];
                let end = starts.get(block + 1).copied().unwrap_or(code_size);
                function.unreachable_bytes += end - start;
            }
        }
        for &at in &conflicts {
            function.diagnostics.push(Diagnostic {
                il_offset: at,
                message: "incompatible stack types merge here".into(),
            });
        }
        for (block, stack) in entry.iter().enumerate() {
            let Some(stack) = stack else { continue };
            let lowered = self.lower(
                &context,
                &instructions,
                &spans,
                &block_at,
                block,
                stack,
                &mut function,
            )?;
            let mut lowered_block = lowered.block;
            let remap =
                |target: BlockId| new_id[target.0 as usize].expect("successors are reachable");
            remap_terminator(&mut lowered_block.terminator, remap);
            function.max_stack = function.max_stack.max(lowered.max_stack);
            function.diagnostics.extend(lowered.diagnostics);
            lowered_block.il_end = starts.get(block + 1).copied().unwrap_or(code_size);
            function.blocks.push(lowered_block);
        }
        function.regions = regions;
        for block in &mut function.blocks {
            block.region = innermost_region(&function.regions, block.il_start);
        }
        Ok(function)
    }

    /// Lowers block `block` from `entry`. Value definitions refer to the block's
    /// final position, which is the number of blocks already in `function`.
    #[allow(clippy::too_many_arguments)]
    fn lower(
        &self,
        context: &MethodContext,
        instructions: &[Instruction],
        spans: &[Span],
        block_at: &HashMap<u32, usize>,
        block: usize,
        entry: &[Ty],
        function: &mut Function,
    ) -> Result<Lowered> {
        let here = BlockId(function.blocks.len() as u32);
        let span = spans[block];
        let mut lower = Lowerer {
            function,
            here,
            insts: Vec::new(),
            stack: Vec::new(),
            params: Vec::new(),
            max_stack: entry.len(),
            prefixes: Prefixes::default(),
            diagnostics: Vec::new(),
        };
        for (index, ty) in entry.iter().enumerate() {
            let id = lower.new_value(
                ty.clone(),
                ValueDef::Param {
                    block: here,
                    index: index as u32,
                },
            );
            lower.params.push(id);
            lower.stack.push(id);
        }
        let block_of = |offset: i64| -> Result<usize> {
            u32::try_from(offset)
                .ok()
                .and_then(|offset| block_at.get(&offset).copied())
                .ok_or_else(|| Error::new(format!("IL offset {offset} does not start a block")))
        };
        let mut exits = Vec::new();
        let mut terminator = None;
        for instruction in &instructions[span.first..span.end] {
            if let Some(end) = self.step(context, &mut lower, instruction, &block_of)? {
                terminator = Some(end);
                break;
            }
        }
        let terminator = match terminator {
            Some(terminator) => terminator,
            None => {
                let next = block + 1;
                if next >= spans.len() {
                    bail!(
                        "IL_{:04x} falls through the end of the method",
                        instructions[span.end - 1].offset
                    );
                }
                Terminator::Jump(Edge {
                    target: BlockId(next as u32),
                    args: lower.stack.clone(),
                })
            }
        };
        for edge in terminator.edges() {
            exits.push((edge.target.0 as usize, edge.args.clone()));
        }
        if let Terminator::Leave(target) = terminator {
            exits.push((target.0 as usize, Vec::new()));
        }
        let il_start = instructions[span.first].offset;
        Ok(Lowered {
            block: Block {
                il_start,
                il_end: il_start,
                region: None,
                params: lower.params,
                insts: lower.insts,
                terminator,
            },
            exits,
            max_stack: lower.max_stack,
            diagnostics: lower.diagnostics,
        })
    }

    /// Lowers one instruction; returns the block's terminator when it ends the block.
    fn step(
        &self,
        context: &MethodContext,
        lower: &mut Lowerer,
        instruction: &Instruction,
        block_of: &dyn Fn(i64) -> Result<usize>,
    ) -> Result<Option<Terminator>> {
        let at = instruction.offset;
        let token = || match instruction.operand {
            Operand::Token(token) => token,
            _ => Token(0),
        };
        let var = || match instruction.operand {
            Operand::Var(index) => index,
            _ => 0,
        };
        let edge = |lower: &Lowerer, offset: i64| -> Result<Edge> {
            Ok(Edge {
                target: BlockId(block_of(offset)? as u32),
                args: lower.stack.clone(),
            })
        };
        let code = instruction.opcode.value;
        match code {
            0x00 => {}
            0x01 => lower.emit(at, Op::Break, 0, None)?,
            0x02..=0x05 => self.load_arg(context, lower, at, code - 0x02)?,
            0x06..=0x09 => self.load_local(context, lower, at, code - 0x06)?,
            0x0a..=0x0d => self.store_local(context, lower, at, code - 0x0a)?,
            0x0e | 0xfe09 => self.load_arg(context, lower, at, var())?,
            0x0f | 0xfe0a => {
                let ty = arg_ty(context, var(), at)?;
                lower.emit(at, Op::LdArgA(var()), 0, Some(byref_to(&ty)))?;
            }
            0x10 | 0xfe0b => {
                arg_ty(context, var(), at)?;
                lower.emit(at, Op::StArg(var()), 1, None)?;
            }
            0x11 | 0xfe0c => self.load_local(context, lower, at, var())?,
            0x12 | 0xfe0d => {
                let ty = local_ty(context, var(), at)?;
                lower.emit(at, Op::LdLocA(var()), 0, Some(byref_to(&ty)))?;
            }
            0x13 | 0xfe0e => self.store_local(context, lower, at, var())?,
            0x14 => lower.emit(
                at,
                Op::Const(Constant::Null),
                0,
                Some(Ty::kind(StackKind::Ref)),
            )?,
            0x15..=0x1e => {
                let value = i32::from(code as i16 - 0x16);
                lower.emit(
                    at,
                    Op::Const(Constant::I4(value)),
                    0,
                    Some(prim(StackKind::I4, Primitive::I4)),
                )?;
            }
            0x1f | 0x20 => {
                let Operand::I(value) = instruction.operand else {
                    unreachable!()
                };
                lower.emit(
                    at,
                    Op::Const(Constant::I4(value)),
                    0,
                    Some(prim(StackKind::I4, Primitive::I4)),
                )?;
            }
            0x21 => {
                let Operand::I8(value) = instruction.operand else {
                    unreachable!()
                };
                lower.emit(
                    at,
                    Op::Const(Constant::I8(value)),
                    0,
                    Some(prim(StackKind::I8, Primitive::I8)),
                )?;
            }
            0x22 => {
                let Operand::R4(bits) = instruction.operand else {
                    unreachable!()
                };
                lower.emit(
                    at,
                    Op::Const(Constant::R4(bits)),
                    0,
                    Some(prim(StackKind::F, Primitive::R4)),
                )?;
            }
            0x23 => {
                let Operand::R8(bits) = instruction.operand else {
                    unreachable!()
                };
                lower.emit(
                    at,
                    Op::Const(Constant::R8(bits)),
                    0,
                    Some(prim(StackKind::F, Primitive::R8)),
                )?;
            }
            0x25 => {
                let value = lower.pop(at)?;
                lower.push(value);
                lower.push(value);
            }
            0x26 => {
                lower.pop(at)?;
            }
            0x27 => {
                lower.check_prefixes_consumed(at);
                if !lower.stack.is_empty() {
                    bail!("jmp at IL_{at:04x} with a non-empty stack");
                }
                return Ok(Some(Terminator::Jmp(token())));
            }
            0x28 | 0x6f | 0x73 => {
                let kind = match code {
                    0x28 => CallKind::Call,
                    0x6f => CallKind::CallVirt,
                    _ => CallKind::NewObj,
                };
                let method = token();
                let signature = self.method_sig(method)?;
                let has_this = signature.header & sig::header::HAS_THIS != 0
                    && signature.header & sig::header::EXPLICIT_THIS == 0;
                let count =
                    signature.params.len() + usize::from(has_this && kind != CallKind::NewObj);
                let result = if kind == CallKind::NewObj {
                    let parent = self.method_parent(method)?;
                    Some(self.ty_of(&parent))
                } else {
                    self.return_ty(&signature.ret)
                };
                lower.emit(at, Op::Call { kind, method }, count, result)?;
            }
            0x29 => {
                let signature_token = token();
                if signature_token.table_id() != Some(TableId::StandAloneSig) {
                    bail!("calli at IL_{at:04x} does not name a StandAloneSig");
                }
                let row = StandAloneSigRow::read(self.tables(), signature_token.rid())?;
                let signature = sig::method(self.blob(row.signature)?)?;
                let has_this = signature.header & sig::header::HAS_THIS != 0
                    && signature.header & sig::header::EXPLICIT_THIS == 0;
                let count = signature.params.len() + usize::from(has_this) + 1;
                let result = self.return_ty(&signature.ret);
                lower.emit(
                    at,
                    Op::CallIndirect {
                        signature: signature_token,
                    },
                    count,
                    result,
                )?;
            }
            0x2a => {
                lower.check_prefixes_consumed(at);
                let value = match &context.ret {
                    Some(_) => Some(lower.pop(at)?),
                    None => None,
                };
                if !lower.stack.is_empty() {
                    lower.note(
                        at,
                        format!("ret leaves {} values on the stack", lower.stack.len()),
                    );
                }
                return Ok(Some(Terminator::Return(value)));
            }
            0x2b | 0x38 => {
                lower.check_prefixes_consumed(at);
                return Ok(Some(Terminator::Jump(edge(lower, target(instruction))?)));
            }
            0x2c | 0x2d | 0x39 | 0x3a => {
                let operand = lower.pop(at)?;
                let condition = if code == 0x2c || code == 0x39 {
                    Condition::False
                } else {
                    Condition::True
                };
                return Ok(Some(self.branch(
                    lower,
                    instruction,
                    condition,
                    vec![operand],
                    block_of,
                )?));
            }
            0x2e..=0x37 | 0x3b..=0x44 => {
                let right = lower.pop(at)?;
                let left = lower.pop(at)?;
                let index = if code <= 0x37 {
                    code - 0x2e
                } else {
                    code - 0x3b
                };
                let condition = [
                    Condition::Eq,
                    Condition::Ge,
                    Condition::Gt,
                    Condition::Le,
                    Condition::Lt,
                    Condition::NeUn,
                    Condition::GeUn,
                    Condition::GtUn,
                    Condition::LeUn,
                    Condition::LtUn,
                ][index as usize];
                return Ok(Some(self.branch(
                    lower,
                    instruction,
                    condition,
                    vec![left, right],
                    block_of,
                )?));
            }
            0x45 => {
                let value = lower.pop(at)?;
                let Operand::Targets(targets) = &instruction.operand else {
                    unreachable!()
                };
                let targets = targets
                    .iter()
                    .map(|&t| edge(lower, t))
                    .collect::<Result<_>>()?;
                let default = self.fallthrough(lower, instruction, block_of)?;
                return Ok(Some(Terminator::Switch {
                    value,
                    targets,
                    default,
                }));
            }
            0x46..=0x50 => {
                let (memory, kind, primitive) = LOAD_IND[(code - 0x46) as usize];
                let address = lower.peek(at)?;
                let ty = match (memory, &lower.function.value(address).ty.sig) {
                    (MemType::Ref, Some(TypeSig::ByRef(inner))) => self.ty_of(inner),
                    _ => primitive.map_or(Ty::kind(kind), |p| prim(kind, p)),
                };
                lower.emit(at, Op::LdInd(memory), 1, Some(ty))?;
            }
            0x51..=0x57 | 0xdf => {
                let memory = match code {
                    0x51 => MemType::Ref,
                    0x52 => MemType::I1,
                    0x53 => MemType::I2,
                    0x54 => MemType::I4,
                    0x55 => MemType::I8,
                    0x56 => MemType::R4,
                    0x57 => MemType::R8,
                    _ => MemType::I,
                };
                lower.emit(at, Op::StInd(memory), 2, None)?;
            }
            0x58..=0x64 | 0xd6..=0xdb => {
                let op = match code {
                    0x58 => BinaryOp::Add,
                    0x59 => BinaryOp::Sub,
                    0x5a => BinaryOp::Mul,
                    0x5b => BinaryOp::Div,
                    0x5c => BinaryOp::DivUn,
                    0x5d => BinaryOp::Rem,
                    0x5e => BinaryOp::RemUn,
                    0x5f => BinaryOp::And,
                    0x60 => BinaryOp::Or,
                    0x61 => BinaryOp::Xor,
                    0x62 => BinaryOp::Shl,
                    0x63 => BinaryOp::Shr,
                    0x64 => BinaryOp::ShrUn,
                    0xd6 => BinaryOp::AddOvf,
                    0xd7 => BinaryOp::AddOvfUn,
                    0xd8 => BinaryOp::MulOvf,
                    0xd9 => BinaryOp::MulOvfUn,
                    0xda => BinaryOp::SubOvf,
                    _ => BinaryOp::SubOvfUn,
                };
                let right = lower.peek_at(at, 0)?;
                let left = lower.peek_at(at, 1)?;
                let left_kind = lower.function.value(left).ty.kind;
                let right_kind = lower.function.value(right).ty.kind;
                let kind = binary_kind(op, left_kind, right_kind);
                lower.emit(at, Op::Binary(op), 2, Some(Ty::kind(kind)))?;
            }
            0x65 | 0x66 => {
                let operand = lower.peek(at)?;
                let kind = numeric(lower.function.value(operand).ty.kind);
                let op = if code == 0x65 {
                    UnaryOp::Neg
                } else {
                    UnaryOp::Not
                };
                lower.emit(at, Op::Unary(op), 1, Some(Ty::kind(kind)))?;
            }
            0x67..=0x6e | 0x76 | 0x82..=0x8b | 0xb3..=0xba | 0xd1..=0xd5 | 0xe0 => {
                let (to, overflow, unsigned) = conversion(code);
                lower.emit(
                    at,
                    Op::Conv {
                        to,
                        overflow,
                        unsigned,
                    },
                    1,
                    Some(conv_ty(to)),
                )?;
            }
            0x70 => lower.emit(at, Op::CpObj(token()), 2, None)?,
            0x71 => {
                let ty = self.ty_of(&self.token_type(token())?);
                lower.emit(at, Op::LdObj(token()), 1, Some(ty))?;
            }
            0x72 => lower.emit(
                at,
                Op::Const(Constant::String(token())),
                0,
                Some(prim(StackKind::Ref, Primitive::String)),
            )?,
            0x74 | 0x75 => {
                let target = self.token_type(token())?;
                let op = if code == 0x74 {
                    Op::CastClass(token())
                } else {
                    Op::IsInst(token())
                };
                lower.emit(at, op, 1, Some(Ty::exact(StackKind::Ref, target)))?;
            }
            0x79 => {
                let target = self.token_type(token())?;
                lower.emit(
                    at,
                    Op::Unbox(token()),
                    1,
                    Some(Ty::exact(
                        StackKind::ByRef,
                        TypeSig::ByRef(Box::new(target)),
                    )),
                )?;
            }
            0x7a => {
                let value = lower.pop(at)?;
                return Ok(Some(Terminator::Throw(value)));
            }
            0x7b | 0x7c | 0x7e | 0x7f => {
                let field = self.field_type(token())?;
                let (op, pops) = match code {
                    0x7b => (Op::LdFld(token()), 1),
                    0x7c => (Op::LdFldA(token()), 1),
                    0x7e => (Op::LdSFld(token()), 0),
                    _ => (Op::LdSFldA(token()), 0),
                };
                let ty = if code == 0x7c || code == 0x7f {
                    Ty::exact(StackKind::ByRef, TypeSig::ByRef(Box::new(field)))
                } else {
                    self.ty_of(&field)
                };
                lower.emit(at, op, pops, Some(ty))?;
            }
            0x7d => lower.emit(at, Op::StFld(token()), 2, None)?,
            0x80 => lower.emit(at, Op::StSFld(token()), 1, None)?,
            0x81 => lower.emit(at, Op::StObj(token()), 2, None)?,
            0x8c => {
                let target = self.token_type(token())?;
                lower.emit(
                    at,
                    Op::Box(token()),
                    1,
                    Some(Ty::exact(StackKind::Ref, target)),
                )?;
            }
            0x8d => {
                let element = self.token_type(token())?;
                let ty = Ty::exact(StackKind::Ref, TypeSig::SzArray(Box::new(element)));
                lower.emit(at, Op::NewArr(token()), 1, Some(ty))?;
            }
            0x8e => lower.emit(
                at,
                Op::LdLen,
                1,
                Some(prim(StackKind::I, Primitive::UIntPtr)),
            )?,
            0x8f => {
                let element = self.token_type(token())?;
                let ty = Ty::exact(StackKind::ByRef, TypeSig::ByRef(Box::new(element)));
                lower.emit(at, Op::LdElemA(token()), 2, Some(ty))?;
            }
            0x90..=0x9a => {
                let (memory, kind, primitive) = LOAD_ELEM[(code - 0x90) as usize];
                let array = lower.peek_at(at, 1)?;
                let ty = match (memory, &lower.function.value(array).ty.sig) {
                    (MemType::Ref, Some(TypeSig::SzArray(element))) => self.ty_of(element),
                    _ => primitive.map_or(Ty::kind(kind), |p| prim(kind, p)),
                };
                lower.emit(at, Op::LdElem(memory), 2, Some(ty))?;
            }
            0x9b..=0xa2 => {
                let memory = [
                    MemType::I,
                    MemType::I1,
                    MemType::I2,
                    MemType::I4,
                    MemType::I8,
                    MemType::R4,
                    MemType::R8,
                    MemType::Ref,
                ][(code - 0x9b) as usize];
                lower.emit(at, Op::StElem(memory), 3, None)?;
            }
            0xa3 => {
                let ty = self.ty_of(&self.token_type(token())?);
                lower.emit(at, Op::LdElemAny(token()), 2, Some(ty))?;
            }
            0xa4 => lower.emit(at, Op::StElemAny(token()), 3, None)?,
            0xa5 => {
                let ty = self.ty_of(&self.token_type(token())?);
                lower.emit(at, Op::UnboxAny(token()), 1, Some(ty))?;
            }
            0xc2 => {
                let target = self.token_type(token())?;
                lower.emit(
                    at,
                    Op::RefAnyVal(token()),
                    1,
                    Some(Ty::exact(
                        StackKind::ByRef,
                        TypeSig::ByRef(Box::new(target)),
                    )),
                )?;
            }
            0xc3 => {
                let operand = lower.peek(at)?;
                let ty = lower.function.value(operand).ty.clone();
                lower.emit(at, Op::CkFinite, 1, Some(ty))?;
            }
            0xc6 => lower.emit(
                at,
                Op::MkRefAny(token()),
                1,
                Some(prim(StackKind::Value, Primitive::TypedReference)),
            )?,
            0xd0 => lower.emit(
                at,
                Op::LdToken(token()),
                0,
                Some(Ty::kind(StackKind::Value)),
            )?,
            0xdc => {
                lower.check_prefixes_consumed(at);
                return Ok(Some(Terminator::EndFinally));
            }
            0xdd | 0xde => {
                lower.check_prefixes_consumed(at);
                return Ok(Some(Terminator::Leave(BlockId(
                    block_of(target(instruction))? as u32,
                ))));
            }
            0xfe00 => lower.emit(at, Op::ArgList, 0, Some(Ty::kind(StackKind::Value)))?,
            0xfe01..=0xfe05 => {
                let op = [
                    CompareOp::Eq,
                    CompareOp::Gt,
                    CompareOp::GtUn,
                    CompareOp::Lt,
                    CompareOp::LtUn,
                ][(code - 0xfe01) as usize];
                lower.emit(at, Op::Compare(op), 2, Some(Ty::kind(StackKind::I4)))?;
            }
            0xfe06 => lower.emit(at, Op::LdFtn(token()), 0, Some(Ty::kind(StackKind::I)))?,
            0xfe07 => lower.emit(at, Op::LdVirtFtn(token()), 1, Some(Ty::kind(StackKind::I)))?,
            0xfe0f => lower.emit(at, Op::LocAlloc, 1, Some(Ty::kind(StackKind::I)))?,
            0xfe11 => {
                let value = lower.pop(at)?;
                return Ok(Some(Terminator::EndFilter(value)));
            }
            0xfe12 => {
                let Operand::I(value) = instruction.operand else {
                    unreachable!()
                };
                lower.prefixes.unaligned = Some(value as u8);
            }
            0xfe13 => lower.prefixes.volatile = true,
            0xfe14 => lower.prefixes.tail = true,
            0xfe15 => lower.emit(at, Op::InitObj(token()), 1, None)?,
            0xfe16 => lower.prefixes.constrained = Some(token()),
            0xfe17 => lower.emit(at, Op::CpBlk, 3, None)?,
            0xfe18 => lower.emit(at, Op::InitBlk, 3, None)?,
            0xfe19 => {
                let Operand::I(value) = instruction.operand else {
                    unreachable!()
                };
                lower.prefixes.no = value as u8;
            }
            0xfe1a => {
                lower.check_prefixes_consumed(at);
                return Ok(Some(Terminator::Rethrow));
            }
            0xfe1c => lower.emit(
                at,
                Op::SizeOf(token()),
                0,
                Some(prim(StackKind::I4, Primitive::U4)),
            )?,
            0xfe1d => lower.emit(at, Op::RefAnyType, 1, Some(Ty::kind(StackKind::Value)))?,
            0xfe1e => lower.prefixes.readonly = true,
            _ => bail!("opcode {:#06x} at IL_{at:04x} is not handled", code),
        }
        Ok(None)
    }

    /// The stack type a call returns, or `None` for `void`, including a void
    /// under custom modifiers such as an init-only setter's
    /// `modreq(IsExternalInit) void`.
    fn return_ty(&self, ret: &TypeSig) -> Option<Ty> {
        let mut unmodified = ret;
        while let TypeSig::Modified { ty, .. } = unmodified {
            unmodified = ty;
        }
        match unmodified {
            TypeSig::Primitive(Primitive::Void) => None,
            _ => Some(self.ty_of(ret)),
        }
    }

    fn load_arg(
        &self,
        context: &MethodContext,
        lower: &mut Lowerer,
        at: u32,
        index: u16,
    ) -> Result<()> {
        let ty = arg_ty(context, index, at)?;
        lower.emit(at, Op::LdArg(index), 0, Some(ty))
    }

    fn load_local(
        &self,
        context: &MethodContext,
        lower: &mut Lowerer,
        at: u32,
        index: u16,
    ) -> Result<()> {
        let ty = local_ty(context, index, at)?;
        lower.emit(at, Op::LdLoc(index), 0, Some(ty))
    }

    fn store_local(
        &self,
        context: &MethodContext,
        lower: &mut Lowerer,
        at: u32,
        index: u16,
    ) -> Result<()> {
        local_ty(context, index, at)?;
        lower.emit(at, Op::StLoc(index), 1, None)
    }

    fn branch(
        &self,
        lower: &mut Lowerer,
        instruction: &Instruction,
        condition: Condition,
        operands: Vec<ValueId>,
        block_of: &dyn Fn(i64) -> Result<usize>,
    ) -> Result<Terminator> {
        lower.check_prefixes_consumed(instruction.offset);
        let taken = Edge {
            target: BlockId(block_of(target(instruction))? as u32),
            args: lower.stack.clone(),
        };
        let fallthrough = self.fallthrough(lower, instruction, block_of)?;
        Ok(Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        })
    }

    fn fallthrough(
        &self,
        lower: &Lowerer,
        instruction: &Instruction,
        block_of: &dyn Fn(i64) -> Result<usize>,
    ) -> Result<Edge> {
        let next = i64::from(instruction.offset) + instruction_size(instruction) as i64;
        let target = block_of(next).map_err(|_| {
            Error::new(format!(
                "IL_{:04x} falls through the end of the method",
                instruction.offset
            ))
        })?;
        Ok(Edge {
            target: BlockId(target as u32),
            args: lower.stack.clone(),
        })
    }
}

struct Lowered {
    block: Block,
    exits: Vec<(usize, Vec<ValueId>)>,
    max_stack: usize,
    diagnostics: Vec<Diagnostic>,
}

struct Lowerer<'f> {
    function: &'f mut Function,
    here: BlockId,
    insts: Vec<Inst>,
    stack: Vec<ValueId>,
    params: Vec<ValueId>,
    max_stack: usize,
    prefixes: Prefixes,
    diagnostics: Vec<Diagnostic>,
}

impl Lowerer<'_> {
    fn new_value(&mut self, ty: Ty, def: ValueDef) -> ValueId {
        let id = ValueId(self.function.values.len() as u32);
        self.function.values.push(Value { ty, def });
        id
    }

    fn push(&mut self, value: ValueId) {
        self.stack.push(value);
        self.max_stack = self.max_stack.max(self.stack.len());
    }

    fn pop(&mut self, at: u32) -> Result<ValueId> {
        self.stack
            .pop()
            .ok_or_else(|| Error::new(format!("stack underflow at IL_{at:04x}")))
    }

    fn peek(&self, at: u32) -> Result<ValueId> {
        self.peek_at(at, 0)
    }

    fn peek_at(&self, at: u32, depth: usize) -> Result<ValueId> {
        self.stack
            .len()
            .checked_sub(depth + 1)
            .map(|index| self.stack[index])
            .ok_or_else(|| Error::new(format!("stack underflow at IL_{at:04x}")))
    }

    fn note(&mut self, at: u32, message: String) {
        self.diagnostics.push(Diagnostic {
            il_offset: at,
            message,
        });
    }

    fn check_prefixes_consumed(&mut self, at: u32) {
        if !self.prefixes.is_empty() {
            self.note(
                at,
                "a prefix applies to an instruction that takes none".into(),
            );
            self.prefixes = Prefixes::default();
        }
    }

    /// Pops `pops` operands, appends the instruction and pushes its result.
    fn emit(&mut self, at: u32, op: Op, pops: usize, result: Option<Ty>) -> Result<()> {
        if self.stack.len() < pops {
            bail!(
                "stack underflow at IL_{at:04x}: needs {pops}, has {}",
                self.stack.len()
            );
        }
        let args = self.stack.split_off(self.stack.len() - pops);
        let index = self.insts.len() as u32;
        let result = result.map(|ty| {
            self.new_value(
                ty,
                ValueDef::Inst {
                    block: self.here,
                    index,
                },
            )
        });
        self.insts.push(Inst {
            il_offset: at,
            op,
            args,
            result,
            prefixes: std::mem::take(&mut self.prefixes),
        });
        if let Some(result) = result {
            self.push(result);
        }
        Ok(())
    }
}

impl Function {
    fn empty(method: Token) -> Self {
        Self {
            method,
            args: Vec::new(),
            locals: Vec::new(),
            init_locals: false,
            ret: None,
            blocks: Vec::new(),
            values: Vec::new(),
            regions: Vec::new(),
            max_stack: 0,
            unreachable_bytes: 0,
            diagnostics: Vec::new(),
        }
    }
}

type LoadForm = (MemType, StackKind, Option<Primitive>);

const LOAD_IND: [LoadForm; 11] = [
    (MemType::I1, StackKind::I4, Some(Primitive::I1)),
    (MemType::U1, StackKind::I4, Some(Primitive::U1)),
    (MemType::I2, StackKind::I4, Some(Primitive::I2)),
    (MemType::U2, StackKind::I4, Some(Primitive::U2)),
    (MemType::I4, StackKind::I4, Some(Primitive::I4)),
    (MemType::U4, StackKind::I4, Some(Primitive::U4)),
    (MemType::I8, StackKind::I8, Some(Primitive::I8)),
    (MemType::I, StackKind::I, Some(Primitive::IntPtr)),
    (MemType::R4, StackKind::F, Some(Primitive::R4)),
    (MemType::R8, StackKind::F, Some(Primitive::R8)),
    (MemType::Ref, StackKind::Ref, None),
];

const LOAD_ELEM: [LoadForm; 11] = LOAD_IND;

fn prim(kind: StackKind, primitive: Primitive) -> Ty {
    Ty::exact(kind, TypeSig::Primitive(primitive))
}

fn byref_to(ty: &Ty) -> Ty {
    match &ty.sig {
        Some(sig) => Ty::exact(StackKind::ByRef, TypeSig::ByRef(Box::new(sig.clone()))),
        None => Ty::kind(StackKind::ByRef),
    }
}

fn arg_ty(context: &MethodContext, index: u16, at: u32) -> Result<Ty> {
    match context.args.get(usize::from(index)) {
        Some(ty) => Ok(ty.clone()),
        None => bail!("argument {index} at IL_{at:04x} does not exist"),
    }
}

fn local_ty(context: &MethodContext, index: u16, at: u32) -> Result<Ty> {
    match context.locals.get(usize::from(index)) {
        Some(ty) => Ok(ty.clone()),
        None => bail!("local {index} at IL_{at:04x} does not exist"),
    }
}

fn target(instruction: &Instruction) -> i64 {
    match instruction.operand {
        Operand::Target(target) => target,
        _ => unreachable!("branch without a target"),
    }
}

fn target_offset(target: i64, code_size: u32) -> Result<u32> {
    if target < 0 || target >= i64::from(code_size) {
        bail!("branch target {target} is outside the method's {code_size} bytes of IL");
    }
    Ok(target as u32)
}

fn instruction_size(instruction: &Instruction) -> usize {
    let opcode = if instruction.opcode.value >= 0xfe00 {
        2
    } else {
        1
    };
    use crate::opcodes::OperandType as T;
    opcode
        + match instruction.opcode.operand {
            T::None => 0,
            T::ShortBranch | T::ShortI | T::ShortVar => 1,
            T::Var => 2,
            T::I8 | T::R => 8,
            T::Switch => match &instruction.operand {
                Operand::Targets(targets) => 4 + 4 * targets.len(),
                _ => 4,
            },
            _ => 4,
        }
}

fn ends_block(instruction: &Instruction) -> bool {
    matches!(
        instruction.opcode.value,
        0x27 | 0x2a | 0x2b..=0x45 | 0x7a | 0xdc..=0xde | 0xfe11 | 0xfe1a
    )
}

/// A numeric kind for an operand whose kind is a value type (an enum from
/// another assembly) or unknown.
fn numeric(kind: StackKind) -> StackKind {
    match kind {
        StackKind::Value | StackKind::Unknown => StackKind::I4,
        other => other,
    }
}

/// The result kind of a binary operation (ECMA-335 III.1.5, tables 2 to 5),
/// leniently extended to the unverifiable mixes real code contains.
fn binary_kind(op: BinaryOp, left: StackKind, right: StackKind) -> StackKind {
    use StackKind::*;
    if matches!(op, BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShrUn) {
        return numeric(left);
    }
    let unresolved = |k| matches!(k, Value | Unknown | Ref);
    let (left, right) = match (unresolved(left), unresolved(right)) {
        (true, true) => (I4, I4),
        (true, false) => (right, right),
        (false, true) => (left, left),
        _ => (left, right),
    };
    match (left, right) {
        (ByRef, ByRef) => I,
        (ByRef, _) | (_, ByRef) => ByRef,
        _ => {
            let rank = |k| match k {
                I4 => 0,
                I => 1,
                I8 => 2,
                _ => 3,
            };
            if rank(left) >= rank(right) {
                left
            } else {
                right
            }
        }
    }
}

fn conversion(code: u16) -> (ConvTarget, bool, bool) {
    use ConvTarget::*;
    match code {
        0x67 => (I1, false, false),
        0x68 => (I2, false, false),
        0x69 => (I4, false, false),
        0x6a => (I8, false, false),
        0x6b => (R4, false, false),
        0x6c => (R8, false, false),
        0x6d => (U4, false, false),
        0x6e => (U8, false, false),
        0x76 => (RUn, false, true),
        0x82 => (I1, true, true),
        0x83 => (I2, true, true),
        0x84 => (I4, true, true),
        0x85 => (I8, true, true),
        0x86 => (U1, true, true),
        0x87 => (U2, true, true),
        0x88 => (U4, true, true),
        0x89 => (U8, true, true),
        0x8a => (I, true, true),
        0x8b => (U, true, true),
        0xb3 => (I1, true, false),
        0xb4 => (U1, true, false),
        0xb5 => (I2, true, false),
        0xb6 => (U2, true, false),
        0xb7 => (I4, true, false),
        0xb8 => (U4, true, false),
        0xb9 => (I8, true, false),
        0xba => (U8, true, false),
        0xd1 => (U2, false, false),
        0xd2 => (U1, false, false),
        0xd3 => (I, false, false),
        0xd4 => (I, true, false),
        0xd5 => (U, true, false),
        _ => (U, false, false), // 0xe0 conv.u
    }
}

fn conv_ty(to: ConvTarget) -> Ty {
    use ConvTarget::*;
    let (kind, primitive) = match to {
        I1 => (StackKind::I4, Primitive::I1),
        I2 => (StackKind::I4, Primitive::I2),
        I4 => (StackKind::I4, Primitive::I4),
        U1 => (StackKind::I4, Primitive::U1),
        U2 => (StackKind::I4, Primitive::U2),
        U4 => (StackKind::I4, Primitive::U4),
        I8 => (StackKind::I8, Primitive::I8),
        U8 => (StackKind::I8, Primitive::U8),
        I => (StackKind::I, Primitive::IntPtr),
        U => (StackKind::I, Primitive::UIntPtr),
        R4 => (StackKind::F, Primitive::R4),
        R8 | RUn => (StackKind::F, Primitive::R8),
    };
    prim(kind, primitive)
}

/// Merges `incoming` into a block's entry stack; returns whether it changed.
/// Adds `at` to `conflicts` when two known, incompatible categories meet.
fn merge_into(
    slot: &mut Option<Vec<Ty>>,
    incoming: Vec<Ty>,
    at: u32,
    conflicts: &mut BTreeSet<u32>,
) -> Result<bool> {
    let Some(current) = slot else {
        *slot = Some(incoming);
        return Ok(true);
    };
    if current.len() != incoming.len() {
        bail!(
            "stack depth at IL_{at:04x} is {} on one path and {} on another",
            current.len(),
            incoming.len()
        );
    }
    let mut changed = false;
    for (existing, new) in current.iter_mut().zip(incoming) {
        let (merged, conflict) = merge_ty(existing, &new);
        if conflict {
            conflicts.insert(at);
        }
        if merged != *existing {
            *existing = merged;
            changed = true;
        }
    }
    Ok(changed)
}

/// The type of a stack slot that holds `a` on one path and `b` on another,
/// and whether the two categories genuinely conflict.
fn merge_ty(a: &Ty, b: &Ty) -> (Ty, bool) {
    use StackKind::*;
    if a == b {
        return (a.clone(), false);
    }
    if a.kind == b.kind {
        // Keep the signature when only custom modifiers differ.
        let sig = match (&a.sig, &b.sig) {
            (Some(x), Some(y)) if unmodified(x) == unmodified(y) => Some(unmodified(x).clone()),
            _ => None,
        };
        return (Ty { kind: a.kind, sig }, false);
    }
    let kind = match (a.kind, b.kind) {
        (Unknown, other) | (other, Unknown) => other,
        (I4, I) | (I, I4) => I,
        (Value, k @ (I4 | I8 | I | F)) | (k @ (I4 | I8 | I | F), Value) => k,
        (ByRef, I) | (I, ByRef) => I,
        (Ref, Value) | (Value, Ref) => Ref,
        _ => return (Ty::kind(Unknown), true),
    };
    (Ty::kind(kind), false)
}

/// Whether a local's type is pinned (possibly under custom modifiers).
pub fn is_pinned(sig: &TypeSig) -> bool {
    match sig {
        TypeSig::Pinned(_) => true,
        TypeSig::Modified { ty, .. } => is_pinned(ty),
        _ => false,
    }
}

fn unmodified(sig: &TypeSig) -> &TypeSig {
    match sig {
        TypeSig::Modified { ty, .. } => unmodified(ty),
        other => other,
    }
}

fn remap_terminator(terminator: &mut Terminator, remap: impl Fn(BlockId) -> BlockId) {
    let fix = |edge: &mut Edge| edge.target = remap(edge.target);
    match terminator {
        Terminator::Jump(edge) => fix(edge),
        Terminator::Branch {
            taken, fallthrough, ..
        } => {
            fix(taken);
            fix(fallthrough);
        }
        Terminator::Switch {
            targets, default, ..
        } => {
            targets.iter_mut().for_each(fix);
            fix(default);
        }
        Terminator::Leave(target) => *target = remap(*target),
        _ => {}
    }
}

fn build_regions(clauses: &[crate::ExceptionClause]) -> Vec<Region> {
    let mut regions: Vec<Region> = Vec::new();
    for (index, clause) in clauses.iter().enumerate() {
        let try_end = clause.try_offset + clause.try_length;
        match regions
            .iter_mut()
            .find(|r| r.kind == RegionKind::Try && r.start == clause.try_offset && r.end == try_end)
        {
            Some(region) => region.clauses.push(index),
            None => regions.push(Region {
                kind: RegionKind::Try,
                start: clause.try_offset,
                end: try_end,
                parent: None,
                clauses: vec![index],
                catch_type: None,
            }),
        }
        let handler_end = clause.handler_offset + clause.handler_length;
        let (kind, catch_type) = match clause.kind() {
            ClauseKind::Catch => (RegionKind::Catch, Some(Token(clause.class_token_or_filter))),
            ClauseKind::Filter => {
                regions.push(Region {
                    kind: RegionKind::Filter,
                    start: clause.class_token_or_filter,
                    end: clause.handler_offset,
                    parent: None,
                    clauses: vec![index],
                    catch_type: None,
                });
                (RegionKind::FilterHandler, None)
            }
            ClauseKind::Finally => (RegionKind::Finally, None),
            _ => (RegionKind::Fault, None),
        };
        regions.push(Region {
            kind,
            start: clause.handler_offset,
            end: handler_end,
            parent: None,
            clauses: vec![index],
            catch_type,
        });
    }
    // A region's parent is the smallest other region that contains it. With
    // equal ranges a try sits inside a handler, never the other way around.
    let rank = |r: &Region| (r.end - r.start, u8::from(r.kind != RegionKind::Try));
    for index in 0..regions.len() {
        let inner = &regions[index];
        let parent = regions
            .iter()
            .enumerate()
            .filter(|(other, outer)| {
                *other != index
                    && outer.start <= inner.start
                    && inner.end <= outer.end
                    && rank(outer) > rank(inner)
            })
            .min_by_key(|(_, outer)| rank(outer))
            .map(|(other, _)| RegionId(other as u32));
        regions[index].parent = parent;
    }
    regions
}

fn innermost_region(regions: &[Region], offset: u32) -> Option<RegionId> {
    let rank = |r: &Region| (r.end - r.start, u8::from(r.kind != RegionKind::Try));
    regions
        .iter()
        .enumerate()
        .filter(|(_, r)| r.start <= offset && offset < r.end)
        .min_by_key(|(_, r)| rank(r))
        .map(|(index, _)| RegionId(index as u32))
}

fn subst(sig: &TypeSig, class: &[TypeSig], method: &[TypeSig]) -> TypeSig {
    let go = |inner: &TypeSig| Box::new(subst(inner, class, method));
    match sig {
        TypeSig::Var(n) => class.get(*n as usize).cloned().unwrap_or(TypeSig::Var(*n)),
        TypeSig::MVar(n) => method
            .get(*n as usize)
            .cloned()
            .unwrap_or(TypeSig::MVar(*n)),
        TypeSig::Primitive(_) | TypeSig::Type(..) => sig.clone(),
        TypeSig::GenericInst(generic, args) => TypeSig::GenericInst(
            go(generic),
            args.iter().map(|a| subst(a, class, method)).collect(),
        ),
        TypeSig::Ptr(inner) => TypeSig::Ptr(go(inner)),
        TypeSig::ByRef(inner) => TypeSig::ByRef(go(inner)),
        TypeSig::SzArray(inner) => TypeSig::SzArray(go(inner)),
        TypeSig::Array(inner, shape) => TypeSig::Array(go(inner), shape.clone()),
        TypeSig::Pinned(inner) => TypeSig::Pinned(go(inner)),
        TypeSig::Modified {
            required,
            modifier,
            ty,
        } => TypeSig::Modified {
            required: *required,
            modifier: modifier.clone(),
            ty: go(ty),
        },
        TypeSig::FnPtr(signature) => {
            TypeSig::FnPtr(Box::new(subst_method(signature, class, method)))
        }
    }
}

fn subst_method(signature: &MethodSig, class: &[TypeSig], method: &[TypeSig]) -> MethodSig {
    MethodSig {
        ret: subst(&signature.ret, class, method),
        params: signature
            .params
            .iter()
            .map(|p| subst(p, class, method))
            .collect(),
        ..signature.clone()
    }
}
