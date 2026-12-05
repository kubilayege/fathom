//! A set of loaded modules in which type and member references resolve to
//! their definitions across assemblies (ECMA-335 II.22.38, II.22.25, II.22.14).
//!
//! Resolution follows the rules the runtime uses: a TypeRef names its scope
//! (this module, another module, an assembly, or an enclosing TypeRef) and a
//! namespace-qualified name; an assembly can forward a name to another through
//! its ExportedType table; a MemberRef names its parent type, a name and a
//! signature, and matches the member of that name whose signature is equal
//! once every type token is resolved.

use crate::det::HashMap;
use crate::error::{Error, Result, bail};
use crate::sig::{self, MethodSig, SigKind, TypeSig};
use crate::tables::*;
use crate::{Assembly, Relations};
use std::path::{Path, PathBuf};

/// The bytes of one file, owned by the caller so the universe can borrow them.
#[derive(Clone, Debug)]
pub struct LoadedFile {
    pub path: PathBuf,
    pub bytes: Vec<u8>,
}

impl LoadedFile {
    pub fn read(path: impl AsRef<Path>) -> std::io::Result<Self> {
        let path = path.as_ref().to_path_buf();
        Ok(Self {
            bytes: std::fs::read(&path)?,
            path,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ModuleId(pub u32);

/// A TypeDef row of a loaded module: the identity of a type definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeDefId {
    pub module: ModuleId,
    pub rid: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MethodDefId {
    pub module: ModuleId,
    pub rid: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FieldDefId {
    pub module: ModuleId,
    pub rid: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberDef {
    Method(MethodDefId),
    Field(FieldDefId),
}

/// What a MemberRef resolves to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberTarget {
    Member(MemberDef),
    /// A method of an array type (`Get`, `Set`, `Address`, `.ctor`), which the
    /// runtime provides and no module defines.
    ArrayMethod,
}

/// Major, minor, build and revision.
pub type Version = [u16; 4];

/// One loaded module and its lookup tables.
pub struct Module<'a> {
    pub path: PathBuf,
    pub assembly: Assembly<'a>,
    pub relations: Relations,
    /// The Assembly row's name, or the Module row's name for a netmodule.
    pub name: String,
    pub version: Version,
    top_level: HashMap<(Vec<u8>, Vec<u8>), u32>,
    nested: HashMap<(u32, Vec<u8>), u32>,
    exported: HashMap<(Vec<u8>, Vec<u8>), u32>,
}

impl<'a> Module<'a> {
    fn new(file: &'a LoadedFile) -> Result<Self> {
        let assembly = Assembly::parse(&file.bytes)?;
        let relations = Relations::build(&assembly.metadata);
        let metadata = &assembly.metadata;
        let tables = &metadata.tables;
        let (name, version) = if tables.row_count(TableId::Assembly) > 0 {
            let row = AssemblyRow::read(tables, 1)?;
            (
                metadata.strings.get(row.name.0)?,
                [row.major, row.minor, row.build, row.revision],
            )
        } else {
            let row = ModuleRow::read(tables, 1)?;
            (metadata.strings.get(row.name.0)?, [0; 4])
        };
        let bytes = |index: StringIndex| metadata.strings.bytes(index.0).map(<[u8]>::to_vec);
        let mut top_level = HashMap::default();
        let mut nested = HashMap::default();
        for rid in 1..=tables.row_count(TableId::TypeDef) {
            let Ok(row) = TypeDefRow::read(tables, rid) else {
                continue;
            };
            let (Ok(name), Ok(namespace)) = (bytes(row.name), bytes(row.namespace)) else {
                continue;
            };
            match relations.enclosing_type.get(&rid) {
                Some(&enclosing) => nested.entry((enclosing, name)).or_insert(rid),
                None => top_level.entry((namespace, name)).or_insert(rid),
            };
        }
        let mut exported = HashMap::default();
        for rid in 1..=tables.row_count(TableId::ExportedType) {
            let Ok(row) = ExportedTypeRow::read(tables, rid) else {
                continue;
            };
            let (Ok(name), Ok(namespace)) = (bytes(row.name), bytes(row.namespace)) else {
                continue;
            };
            // A nested exported type is reached through its forwarded parent.
            if row.implementation.table_id() != Some(TableId::ExportedType) {
                exported.entry((namespace, name)).or_insert(rid);
            }
        }
        Ok(Self {
            path: file.path.clone(),
            assembly,
            relations,
            name,
            version,
            top_level,
            nested,
            exported,
        })
    }

    pub fn metadata(&self) -> &crate::Metadata<'a> {
        &self.assembly.metadata
    }

    fn tables(&self) -> &Tables<'a> {
        &self.assembly.metadata.tables
    }

    fn string(&self, index: StringIndex) -> Result<&'a [u8]> {
        self.assembly.metadata.strings.bytes(index.0)
    }

    fn blob(&self, index: BlobIndex) -> Result<&'a [u8]> {
        self.assembly.metadata.blobs.get(index.0)
    }
}

/// How deep forwarders and nested references may chain before we give up.
const MAX_HOPS: u32 = 64;

/// A set of modules in which references resolve across assemblies.
pub struct Universe<'a> {
    modules: Vec<Module<'a>>,
    by_name: HashMap<String, ModuleId>,
    /// The resolution of every TypeRef row, per module.
    type_refs: Vec<Vec<Option<TypeDefId>>>,
    /// This universe's number, never another's in the process.
    id: u64,
}

impl<'a> Universe<'a> {
    /// Loads every file that parses as a managed module. An assembly name
    /// that several files share resolves to the highest version, the rule
    /// `PathAssemblyResolver` uses.
    pub fn new(files: &'a [LoadedFile]) -> Self {
        let modules: Vec<Module> = files
            .iter()
            .filter_map(|file| Module::new(file).ok())
            .collect();
        let mut by_name: HashMap<String, ModuleId> = HashMap::default();
        for (index, module) in modules.iter().enumerate() {
            let id = ModuleId(index as u32);
            by_name
                .entry(module.name.to_ascii_lowercase())
                .and_modify(|existing| {
                    if modules[existing.0 as usize].version < module.version {
                        *existing = id;
                    }
                })
                .or_insert(id);
        }
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let mut universe = Self {
            modules,
            by_name,
            type_refs: Vec::new(),
            id: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
        };
        let type_refs = (0..universe.modules.len())
            .map(|index| {
                let module = ModuleId(index as u32);
                let count = universe.modules[index].tables().row_count(TableId::TypeRef);
                (1..=count)
                    .map(|rid| universe.resolve_type_ref_uncached(module, rid, 0).ok())
                    .collect()
            })
            .collect();
        universe.type_refs = type_refs;
        universe
    }

    /// A number no other universe of the process has: a key for what is
    /// worked out from one universe (an address can be another's later).
    pub fn id(&self) -> u64 {
        self.id
    }

    pub fn modules(&self) -> impl Iterator<Item = (ModuleId, &Module<'a>)> {
        self.modules
            .iter()
            .enumerate()
            .map(|(index, module)| (ModuleId(index as u32), module))
    }

    pub fn module(&self, id: ModuleId) -> &Module<'a> {
        &self.modules[id.0 as usize]
    }

    /// The module of the assembly called `name`, ignoring case.
    /// A type definition by namespace and its chain of names (outermost
    /// first), in the named assembly or, without one, in any module.
    /// Searching every module is slow in a large universe.
    pub fn find_type(
        &self,
        assembly: Option<&str>,
        namespace: &str,
        names: &[&str],
    ) -> Option<TypeDefId> {
        let find_in = |id: ModuleId| -> Option<TypeDefId> {
            let module = self.module(id);
            let (first, rest) = names.split_first()?;
            let mut rid = *module
                .top_level
                .get(&(namespace.as_bytes().to_vec(), first.as_bytes().to_vec()))?;
            for name in rest {
                rid = *module.nested.get(&(rid, name.as_bytes().to_vec()))?;
            }
            Some(TypeDefId { module: id, rid })
        };
        match assembly {
            Some(name) => self.find_assembly(name).and_then(find_in),
            None => (0..self.modules.len() as u32).find_map(|m| find_in(ModuleId(m))),
        }
    }

    pub fn find_assembly(&self, name: &str) -> Option<ModuleId> {
        self.by_name.get(&name.to_ascii_lowercase()).copied()
    }

    fn find_assembly_bytes(&self, name: &[u8]) -> Option<ModuleId> {
        std::str::from_utf8(name)
            .ok()
            .and_then(|name| self.find_assembly(name))
    }

    /// Resolves a TypeDef or TypeRef token of `module` to its definition.
    pub fn resolve_type_token(&self, module: ModuleId, token: Token) -> Result<TypeDefId> {
        match token.table_id() {
            Some(TableId::TypeDef) if token.rid() >= 1 => Ok(TypeDefId {
                module,
                rid: token.rid(),
            }),
            Some(TableId::TypeRef) => self.type_refs[module.0 as usize]
                .get((token.rid() as usize).wrapping_sub(1))
                .copied()
                .flatten()
                .ok_or_else(|| self.type_ref_error(module, token.rid())),
            Some(TableId::TypeSpec) => {
                let row = TypeSpecRow::read(self.module(module).tables(), token.rid())?;
                match sig::type_spec(self.module(module).blob(row.signature)?)? {
                    TypeSig::GenericInst(generic, _) => match *generic {
                        TypeSig::Type(_, inner) => self.resolve_type_token(module, inner),
                        other => bail!("generic instance of {other} has no definition"),
                    },
                    other => bail!("type specification {other} has no single definition"),
                }
            }
            _ => bail!("token {:#010x} is not a type", token.0),
        }
    }

    fn type_ref_error(&self, module: ModuleId, rid: u32) -> Error {
        match self.resolve_type_ref_uncached(module, rid, 0) {
            Err(error) => error,
            Ok(_) => Error::new("type reference resolved inconsistently"),
        }
    }

    fn resolve_type_ref_uncached(
        &self,
        module: ModuleId,
        rid: u32,
        hops: u32,
    ) -> Result<TypeDefId> {
        if hops > MAX_HOPS {
            bail!("type reference chain is longer than {MAX_HOPS}");
        }
        let source = self.module(module);
        let row = TypeRefRow::read(source.tables(), rid)?;
        let name = source.string(row.name)?;
        let namespace = source.string(row.namespace)?;
        let scope = row.resolution_scope;
        match scope.table_id() {
            Some(TableId::TypeRef) if !scope.is_null() => {
                let enclosing = self.resolve_type_ref_uncached(module, scope.rid(), hops + 1)?;
                self.find_nested(enclosing, name)
            }
            Some(TableId::Module) => self.find_top_level(module, namespace, name, hops),
            Some(TableId::ModuleRef) => {
                let module_ref = ModuleRefRow::read(source.tables(), scope.rid())?;
                let target = self.find_module_file(module, source.string(module_ref.name)?)?;
                self.find_top_level(target, namespace, name, hops)
            }
            Some(TableId::AssemblyRef) => match self.assembly_ref(module, scope.rid()) {
                Ok(target) => self.find_top_level(target, namespace, name, hops),
                // Like ILSpy, look the name up in every loaded module when the
                // referenced assembly itself is missing.
                Err(missing) => self
                    .find_top_level_anywhere(module, namespace, name)
                    .ok_or(missing),
            },
            _ => bail!(
                "type reference {} has no resolution scope",
                String::from_utf8_lossy(name)
            ),
        }
    }

    fn assembly_ref(&self, module: ModuleId, rid: u32) -> Result<ModuleId> {
        let source = self.module(module);
        let row = AssemblyRefRow::read(source.tables(), rid)?;
        let name = source.string(row.name)?;
        self.find_assembly_bytes(name).ok_or_else(|| {
            Error::new(format!(
                "assembly {} is not loaded",
                String::from_utf8_lossy(name)
            ))
        })
    }

    /// A module of the same assembly, by file name.
    fn find_module_file(&self, from: ModuleId, file: &[u8]) -> Result<ModuleId> {
        let folder = self.module(from).path.parent().map(Path::to_path_buf);
        let file = String::from_utf8_lossy(file);
        self.modules()
            .find(|(_, module)| {
                module.path.parent().map(Path::to_path_buf) == folder
                    && module
                        .path
                        .file_name()
                        .is_some_and(|n| n.to_string_lossy().eq_ignore_ascii_case(&file))
            })
            .map(|(id, _)| id)
            .ok_or_else(|| Error::new(format!("module {file} is not loaded")))
    }

    /// A top-level type of `module`, following the module's type forwarders.
    fn find_top_level(
        &self,
        module: ModuleId,
        namespace: &[u8],
        name: &[u8],
        hops: u32,
    ) -> Result<TypeDefId> {
        if hops > MAX_HOPS {
            bail!("type forwarding chain is longer than {MAX_HOPS}");
        }
        let target = self.module(module);
        if let Some(&rid) = target.top_level.get(&(namespace.to_vec(), name.to_vec())) {
            return Ok(TypeDefId { module, rid });
        }
        if let Some(&exported) = target.exported.get(&(namespace.to_vec(), name.to_vec())) {
            return self.follow_exported(module, exported, namespace, name, hops + 1);
        }
        bail!(
            "type {}.{} is not in {}",
            String::from_utf8_lossy(namespace),
            String::from_utf8_lossy(name),
            target.name
        )
    }

    /// A top-level type of that name in `from`, else in the first module that
    /// defines it.
    fn find_top_level_anywhere(
        &self,
        from: ModuleId,
        namespace: &[u8],
        name: &[u8],
    ) -> Option<TypeDefId> {
        let key = (namespace.to_vec(), name.to_vec());
        std::iter::once(from)
            .chain(self.modules().map(|(id, _)| id))
            .find_map(|module| {
                self.module(module)
                    .top_level
                    .get(&key)
                    .map(|&rid| TypeDefId { module, rid })
            })
    }

    fn follow_exported(
        &self,
        module: ModuleId,
        rid: u32,
        namespace: &[u8],
        name: &[u8],
        hops: u32,
    ) -> Result<TypeDefId> {
        let row = ExportedTypeRow::read(self.module(module).tables(), rid)?;
        let implementation = row.implementation;
        match implementation.table_id() {
            Some(TableId::AssemblyRef) => {
                let target = self.assembly_ref(module, implementation.rid())?;
                self.find_top_level(target, namespace, name, hops)
            }
            Some(TableId::File) => {
                let file = FileRow::read(self.module(module).tables(), implementation.rid())?;
                let target =
                    self.find_module_file(module, self.module(module).string(file.name)?)?;
                self.find_top_level(target, namespace, name, hops)
            }
            _ => bail!(
                "exported type {} has an unsupported implementation",
                String::from_utf8_lossy(name)
            ),
        }
    }

    /// A type nested in `enclosing` called `name`. When the enclosing type was
    /// forwarded, `enclosing` is already its definition in the target module.
    fn find_nested(&self, enclosing: TypeDefId, name: &[u8]) -> Result<TypeDefId> {
        let module = self.module(enclosing.module);
        match module.nested.get(&(enclosing.rid, name.to_vec())) {
            Some(&rid) => Ok(TypeDefId {
                module: enclosing.module,
                rid,
            }),
            None => bail!(
                "type {} has no nested type {}",
                self.type_name(enclosing),
                String::from_utf8_lossy(name)
            ),
        }
    }

    /// The namespace and the chain of names, outermost first, of the type a
    /// TypeDef or TypeRef token names, without resolving it.
    pub fn full_name(&self, module: ModuleId, token: Token) -> Option<(&'a [u8], Vec<&'a [u8]>)> {
        let source = self.module(module);
        let mut names = Vec::new();
        let mut current = token;
        for _ in 0..MAX_HOPS {
            let (namespace, name, _) = self.token_name(module, current)?;
            names.push(name);
            let enclosing = match current.table_id()? {
                TableId::TypeDef => source
                    .relations
                    .enclosing_type
                    .get(&current.rid())
                    .map(|&rid| Token::new(TableId::TypeDef, rid)),
                _ => {
                    let row = TypeRefRow::read(source.tables(), current.rid()).ok()?;
                    (row.resolution_scope.table_id() == Some(TableId::TypeRef))
                        .then_some(row.resolution_scope)
                }
            };
            match enclosing {
                Some(outer) => current = outer,
                None => {
                    names.reverse();
                    return Some((namespace, names));
                }
            }
        }
        None
    }

    /// `Namespace.Outer+Inner`, for messages and tests.
    pub fn type_name(&self, id: TypeDefId) -> String {
        let module = self.module(id.module);
        let Ok(row) = TypeDefRow::read(module.tables(), id.rid) else {
            return "?".into();
        };
        let name = module
            .metadata()
            .strings
            .get(row.name.0)
            .unwrap_or_default();
        match module.relations.enclosing_type.get(&id.rid) {
            Some(&enclosing) => format!(
                "{}+{name}",
                self.type_name(TypeDefId {
                    module: id.module,
                    rid: enclosing
                })
            ),
            None => {
                let namespace = module
                    .metadata()
                    .strings
                    .get(row.namespace.0)
                    .unwrap_or_default();
                if namespace.is_empty() {
                    name
                } else {
                    format!("{namespace}.{name}")
                }
            }
        }
    }

    fn type_is_named(&self, id: TypeDefId, namespace: &str, name: &str) -> bool {
        let module = self.module(id.module);
        !module.relations.enclosing_type.contains_key(&id.rid)
            && TypeDefRow::read(module.tables(), id.rid).is_ok_and(|row| {
                module.string(row.namespace).ok() == Some(namespace.as_bytes())
                    && module.string(row.name).ok() == Some(name.as_bytes())
            })
    }

    /// The definition of the type `id` derives from, if any.
    pub fn base_type(&self, id: TypeDefId) -> Result<Option<TypeDefId>> {
        let row = TypeDefRow::read(self.module(id.module).tables(), id.rid)?;
        if row.extends.is_null() {
            return Ok(None);
        }
        self.resolve_type_token(id.module, row.extends).map(Some)
    }

    /// The namespace and name of the type a TypeDef or TypeRef token names,
    /// without resolving it, and whether it is nested.
    fn token_name(&self, module: ModuleId, token: Token) -> Option<(&'a [u8], &'a [u8], bool)> {
        let source = self.module(module);
        match token.table_id()? {
            TableId::TypeDef => {
                let row = TypeDefRow::read(source.tables(), token.rid()).ok()?;
                let nested = source.relations.enclosing_type.contains_key(&token.rid());
                Some((
                    source.string(row.namespace).ok()?,
                    source.string(row.name).ok()?,
                    nested,
                ))
            }
            TableId::TypeRef => {
                let row = TypeRefRow::read(source.tables(), token.rid()).ok()?;
                let nested = row.resolution_scope.table_id() == Some(TableId::TypeRef);
                Some((
                    source.string(row.namespace).ok()?,
                    source.string(row.name).ok()?,
                    nested,
                ))
            }
            _ => None,
        }
    }

    fn base_is_named(&self, id: TypeDefId, namespace: &str, name: &str) -> Result<bool> {
        let row = TypeDefRow::read(self.module(id.module).tables(), id.rid)?;
        Ok(self
            .token_name(id.module, row.extends)
            .is_some_and(|(ns, n, nested)| {
                !nested && ns == namespace.as_bytes() && n == name.as_bytes()
            }))
    }

    /// Whether `id` is a value type. A value type derives directly from
    /// System.ValueType or System.Enum (ECMA-335 II.13), so this reads the base
    /// type's name and needs no other assembly; System.Enum itself is a class.
    pub fn is_value_type(&self, id: TypeDefId) -> Result<bool> {
        if self.type_is_named(id, "System", "Enum") {
            return Ok(false);
        }
        Ok(self.base_is_named(id, "System", "ValueType")?
            || self.base_is_named(id, "System", "Enum")?)
    }

    /// For an enum, the type of its instance field: its underlying type.
    pub fn enum_underlying(&self, id: TypeDefId) -> Result<Option<TypeSig>> {
        if !self.base_is_named(id, "System", "Enum")? {
            return Ok(None);
        }
        let module = self.module(id.module);
        for field in module.metadata().type_fields(id.rid)? {
            let row = FieldRow::read(module.tables(), field)?;
            if row.flags & 0x10 == 0 {
                return sig::field(module.blob(row.signature)?).map(Some);
            }
        }
        bail!("enum {} has no instance field", self.type_name(id))
    }

    /// Resolves MemberRef row `rid` of `module`.
    pub fn resolve_member_ref(&self, module: ModuleId, rid: u32) -> Result<MemberTarget> {
        let source = self.module(module);
        let row = MemberRefRow::read(source.tables(), rid)?;
        let name = source.string(row.name)?;
        let blob = source.blob(row.signature)?;
        let parent = row.class;
        let owner = match parent.table_id() {
            Some(TableId::MethodDef) => {
                return Ok(MemberTarget::Member(MemberDef::Method(MethodDefId {
                    module,
                    rid: parent.rid(),
                })));
            }
            Some(TableId::ModuleRef) => {
                let module_ref = ModuleRefRow::read(source.tables(), parent.rid())?;
                let target = self.find_module_file(module, source.string(module_ref.name)?)?;
                TypeDefId {
                    module: target,
                    rid: 1,
                }
            }
            Some(TableId::TypeSpec) => {
                let spec = TypeSpecRow::read(source.tables(), parent.rid())?;
                match sig::type_spec(source.blob(spec.signature)?)? {
                    TypeSig::Array(..) | TypeSig::SzArray(_) => {
                        return Ok(MemberTarget::ArrayMethod);
                    }
                    _ => self.resolve_type_token(module, parent)?,
                }
            }
            _ => self.resolve_type_token(module, parent)?,
        };
        match SigKind::of_blob(blob)? {
            SigKind::Field => {
                let wanted = sig::field(blob)?;
                self.find_field(owner, name, module, &wanted)
                    .map(|field| MemberTarget::Member(MemberDef::Field(field)))
            }
            SigKind::Method | SigKind::Property => {
                let wanted = sig::method(blob)?;
                self.find_method(owner, name, module, &wanted)
                    .map(|method| MemberTarget::Member(MemberDef::Method(method)))
            }
            other => bail!("member reference signature of kind {other:?}"),
        }
    }

    fn find_method(
        &self,
        owner: TypeDefId,
        name: &[u8],
        from: ModuleId,
        wanted: &MethodSig,
    ) -> Result<MethodDefId> {
        let module = self.module(owner.module);
        for method in module.metadata().type_methods(owner.rid)? {
            let row = MethodDefRow::read(module.tables(), method)?;
            if module.string(row.name)? != name {
                continue;
            }
            let Ok(candidate) = sig::method(module.blob(row.signature)?) else {
                continue;
            };
            if self.method_sigs_equal(from, wanted, owner.module, &candidate) {
                return Ok(MethodDefId {
                    module: owner.module,
                    rid: method,
                });
            }
        }
        bail!(
            "{} has no method {} with that signature",
            self.type_name(owner),
            String::from_utf8_lossy(name)
        )
    }

    fn find_field(
        &self,
        owner: TypeDefId,
        name: &[u8],
        from: ModuleId,
        wanted: &TypeSig,
    ) -> Result<FieldDefId> {
        let module = self.module(owner.module);
        for field in module.metadata().type_fields(owner.rid)? {
            let row = FieldRow::read(module.tables(), field)?;
            if module.string(row.name)? != name {
                continue;
            }
            let Ok(candidate) = sig::field(module.blob(row.signature)?) else {
                continue;
            };
            if self.types_equal(from, wanted, owner.module, &candidate) {
                return Ok(FieldDefId {
                    module: owner.module,
                    rid: field,
                });
            }
        }
        bail!(
            "{} has no field {} of that type",
            self.type_name(owner),
            String::from_utf8_lossy(name)
        )
    }

    /// Whether a reference's signature in module `a` names the definition's
    /// signature in module `b`. A vararg call site lists its extra arguments
    /// after a sentinel; only the parameters before it belong to the method.
    pub fn method_sigs_equal(
        &self,
        ma: ModuleId,
        a: &MethodSig,
        mb: ModuleId,
        b: &MethodSig,
    ) -> bool {
        fn required(s: &MethodSig) -> &[TypeSig] {
            &s.params[..s.required_param_count]
        }
        a.header == b.header
            && a.generic_param_count == b.generic_param_count
            && required(a).len() == required(b).len()
            && self.types_equal(ma, &a.ret, mb, &b.ret)
            && required(a)
                .iter()
                .zip(required(b))
                .all(|(x, y)| self.types_equal(ma, x, mb, y))
    }

    /// Whether type `a` of module `ma` and type `b` of module `mb` are the same
    /// type, comparing named types by their resolved definitions.
    pub fn types_equal(&self, ma: ModuleId, a: &TypeSig, mb: ModuleId, b: &TypeSig) -> bool {
        use TypeSig as T;
        match (a, b) {
            (T::Primitive(x), T::Primitive(y)) => x == y,
            (T::Type(_, x), T::Type(_, y)) => self.named_types_equal(ma, *x, mb, *y),
            (T::GenericInst(x, xs), T::GenericInst(y, ys)) => {
                self.types_equal(ma, x, mb, y)
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|(x, y)| self.types_equal(ma, x, mb, y))
            }
            (T::Var(x), T::Var(y)) | (T::MVar(x), T::MVar(y)) => x == y,
            (T::Ptr(x), T::Ptr(y))
            | (T::ByRef(x), T::ByRef(y))
            | (T::SzArray(x), T::SzArray(y))
            | (T::Pinned(x), T::Pinned(y)) => self.types_equal(ma, x, mb, y),
            (T::Array(x, xs), T::Array(y, ys)) => xs == ys && self.types_equal(ma, x, mb, y),
            (T::FnPtr(x), T::FnPtr(y)) => self.method_sigs_equal(ma, x, mb, y),
            (
                T::Modified {
                    required: rx,
                    modifier: mx,
                    ty: x,
                },
                T::Modified {
                    required: ry,
                    modifier: my,
                    ty: y,
                },
            ) => rx == ry && self.types_equal(ma, mx, mb, my) && self.types_equal(ma, x, mb, y),
            _ => false,
        }
    }

    fn named_types_equal(&self, ma: ModuleId, a: Token, mb: ModuleId, b: Token) -> bool {
        let spec = |module: ModuleId, token: Token| -> Option<TypeSig> {
            let row = TypeSpecRow::read(self.module(module).tables(), token.rid()).ok()?;
            sig::type_spec(self.module(module).blob(row.signature).ok()?).ok()
        };
        match (
            a.table_id() == Some(TableId::TypeSpec),
            b.table_id() == Some(TableId::TypeSpec),
        ) {
            (true, true) => match (spec(ma, a), spec(mb, b)) {
                (Some(x), Some(y)) => self.types_equal(ma, &x, mb, &y),
                _ => false,
            },
            (false, false) => match (
                self.resolve_type_token(ma, a),
                self.resolve_type_token(mb, b),
            ) {
                (Ok(x), Ok(y)) => x == y,
                // Like ILSpy, compare types that do not resolve by full name.
                _ => self
                    .full_name(ma, a)
                    .is_some_and(|x| Some(x) == self.full_name(mb, b)),
            },
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_universe_has_its_own_id() {
        let first = Universe::new(&[]);
        let id = first.id();
        drop(first);
        // Made where the first one was, it is still another universe.
        let second = Universe::new(&[]);
        assert_ne!(second.id(), id);
    }
}
