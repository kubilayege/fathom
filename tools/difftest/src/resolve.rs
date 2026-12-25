//! What the tokens in a lifted assembly stand for in the build's metadata.

use crate::recompiled;
use crate::world::Callee;
use fathom_cil::metadata::Metadata as Cil;
use fathom_cil::sig::{self, Primitive, TypeSig};
use fathom_cil::tables::{
    AssemblyRefRow, MemberRefRow, MethodSpecRow, TableId, Token, TypeRefRow, TypeSpecRow,
};
use fathom_cil::{Assembly, MethodBody};
use fathom_il2cpp::Layout as Rows;
use fathom_il2cpp::lift::layout::subst;
use fathom_il2cpp::metadata::Metadata;
use fathom_il2cpp::registration::{Registration, Ty, TypeUse, kind};
use std::cell::RefCell;
use std::collections::HashMap;

pub struct Module<'a> {
    pub assembly: Assembly<'a>,
    pub image: u32,
    types: RefCell<HashMap<u32, Option<u32>>>,
    callees: RefCell<HashMap<u32, Option<Callee>>>,
    field_refs: RefCell<HashMap<u32, Option<(Ty, u32)>>>,
}

impl Module<'_> {
    /// Settles which types the rows of a recompiled assembly are.
    pub fn set_types(&self, types: &HashMap<u32, u32>) {
        let table = u32::from(TableId::TypeDef as u8) << 24;
        let mut known = self.types.borrow_mut();
        known.clear();
        for rid in 1..=self.assembly.metadata.tables.row_count(TableId::TypeDef) {
            known.insert(table | rid, types.get(&rid).copied());
        }
    }
}

pub struct Resolver<'a> {
    pub metadata: &'a Metadata<'a>,
    pub registration: &'a Registration<'a>,
    pub rows: &'a Rows,
    pub modules: Vec<Option<Module<'a>>>,
    images: HashMap<String, u32>,
    types: HashMap<(u32, u32), u32>,
    methods: HashMap<(u32, u32), u32>,
    /// Field by row: (its type, its number there).
    fields: HashMap<(u32, u32), (u32, u32)>,
    names: HashMap<(u32, String, String), u32>,
    primitive_of: HashMap<u32, u8>,
    /// The assembly compiled from C#: its image and what its rows are.
    recompiled: Option<(u32, recompiled::Rows)>,
}

fn primitive(p: Primitive) -> u8 {
    match p {
        Primitive::Void => kind::VOID,
        Primitive::Bool => kind::BOOLEAN,
        Primitive::Char => kind::CHAR,
        Primitive::I1 => kind::I1,
        Primitive::U1 => kind::U1,
        Primitive::I2 => kind::I2,
        Primitive::U2 => kind::U2,
        Primitive::I4 => kind::I4,
        Primitive::U4 => kind::U4,
        Primitive::I8 => kind::I8,
        Primitive::U8 => kind::U8,
        Primitive::R4 => kind::R4,
        Primitive::R8 => kind::R8,
        Primitive::String => kind::STRING,
        Primitive::Object => kind::OBJECT,
        Primitive::IntPtr => kind::I,
        Primitive::UIntPtr => kind::U,
        Primitive::TypedReference => kind::TYPEDBYREF,
    }
}

impl<'a> Resolver<'a> {
    pub fn new(
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
        rows: &'a Rows,
        assemblies: &'a HashMap<String, Vec<u8>>,
        recompiled: Option<&str>,
    ) -> Self {
        let mut images = HashMap::new();
        let mut modules = Vec::new();
        for i in 0..metadata.image_count() {
            let name = metadata.image(i).map_or("", |im| im.name);
            let name = name.trim_end_matches(".dll").to_string();
            modules.push(
                assemblies
                    .get(&name)
                    .and_then(|b| Assembly::parse(b).ok())
                    .map(|assembly| Module {
                        assembly,
                        image: i,
                        types: RefCell::default(),
                        callees: RefCell::default(),
                        field_refs: RefCell::default(),
                    }),
            );
            images.insert(name, i);
        }
        let mut names = HashMap::new();
        let mut types = HashMap::new();
        let mut fields = HashMap::new();
        for t in 0..metadata.type_count() {
            let Some(d) = metadata.type_def(t) else {
                continue;
            };
            let (image, rid) = rows.types[t as usize];
            types.insert((image, rid), t);
            if rows.enclosing[t as usize] == u32::MAX {
                names.insert((image, d.namespace.to_string(), d.name.to_string()), t);
            }
            for f in 0..u32::from(d.field_count) {
                let row = rows.fields[(d.field_start + f) as usize];
                fields.insert(row, (t, f));
            }
        }
        let methods = rows
            .methods
            .iter()
            .enumerate()
            .map(|(m, &row)| (row, m as u32))
            .collect();
        let mut r = Self {
            metadata,
            registration,
            rows,
            modules,
            images,
            types,
            methods,
            fields,
            names,
            primitive_of: rows.primitives.iter().map(|(&k, &t)| (t, k)).collect(),
            recompiled: None,
        };
        if let Some(name) = recompiled
            && let Some(&image) = r.images.get(name)
            && let Some(module) = &r.modules[image as usize]
        {
            let known = recompiled::rows(&r, module);
            r.recompiled = Some((image, known));
        }
        r
    }

    fn recompiled(&self, image: u32) -> Option<&recompiled::Rows> {
        self.recompiled
            .as_ref()
            .filter(|r| r.0 == image)
            .map(|r| &r.1)
    }

    /// The operator that answers the opposite: of `==`, `!=` with the same
    /// operands, and the other way round.
    pub fn opposite(&self, m: u32) -> Option<u32> {
        let d = self.metadata.method(m)?;
        let other = match d.name {
            "op_Equality" => "op_Inequality",
            "op_Inequality" => "op_Equality",
            _ => return None,
        };
        let ty = |d: &fathom_il2cpp::metadata::MethodDef, i: u32| {
            let p = self.metadata.parameter(d.parameter_start + i)?;
            Some(self.plain(&self.registration.type_use(p.type_index).ty))
        };
        let t = self
            .metadata
            .type_def(*self.rows.method_owner.get(m as usize)?)?;
        (t.method_start..t.method_start + u32::from(t.method_count)).find(|&o| {
            self.metadata
                .method(o)
                .is_some_and(|o| o.name == other && (0..2).all(|i| ty(&o, i) == ty(&d, i)))
        })
    }

    /// The types of an image that are not in another: (number, (namespace, name)).
    pub fn top_level(&self, image: u32) -> Vec<(u32, (&str, &str))> {
        self.names
            .iter()
            .filter(|((i, _, _), _)| *i == image)
            .map(|((_, space, name), &t)| (t, (space.as_str(), name.as_str())))
            .collect()
    }

    /// Bytes an object of type `def` needs past the build's own fields.
    pub fn extra_size(&self, def: u32) -> u64 {
        self.recompiled
            .as_ref()
            .and_then(|r| r.1.extra_size.get(&def))
            .copied()
            .unwrap_or(0)
    }

    /// Whether the compiler made type `def` itself, as it does for `yield`.
    pub fn made(&self, def: u32) -> bool {
        self.recompiled
            .as_ref()
            .is_some_and(|r| r.1.made.contains(&def))
    }

    /// A field only the recompiled type has: its owner, how far past the
    /// build's own fields it is, and its type.
    pub fn extra_field(&self, module: &Module<'a>, token: Token) -> Option<(u32, u64, Ty)> {
        let rows = self.recompiled(module.image)?;
        if token.table_id()? != TableId::Field {
            return None;
        }
        let &(owner, at) = rows.extra.get(&token.rid())?;
        let cil = &module.assembly.metadata;
        let row = fathom_cil::tables::FieldRow::read(&cil.tables, token.rid()).ok()?;
        let s = sig::field(cil.blobs.get(row.signature.0).ok()?).ok()?;
        Some((owner, at, self.sig(module, &s)?.ty))
    }

    /// The lifted body of method `m`, when it has one.
    pub fn body(&self, m: u32) -> Option<(&Module<'a>, MethodBody<'a>)> {
        let (image, rid) = *self.rows.methods.get(m as usize)?;
        let module = self.modules.get(image as usize)?.as_ref()?;
        let rid = match self.recompiled(image) {
            Some(r) => *r.bodies.get(&m)?,
            None => rid,
        };
        let row =
            fathom_cil::tables::MethodDefRow::read(&module.assembly.metadata.tables, rid).ok()?;
        if row.rva == 0 {
            return None;
        }
        let body = module.assembly.method_body(row.rva).ok()?;
        // `ldnull; throw` stands for a body that did not lift; the C# has a
        // cast between the two.
        let stub = matches!(body.code, [0x14, 0x7a] | [0x14, 0x74, _, _, _, _, 0x7a]);
        (!stub).then_some((module, body))
    }

    fn type_def(&self, module: &Module<'a>, token: Token) -> Option<u32> {
        if let Some(&t) = module.types.borrow().get(&token.0) {
            return t;
        }
        let cil: &Cil = &module.assembly.metadata;
        let found = (|| match token.table_id()? {
            TableId::TypeDef => self.types.get(&(module.image, token.rid())).copied(),
            TableId::TypeRef => {
                let r = TypeRefRow::read(&cil.tables, token.rid()).ok()?;
                let name = cil.strings.get(r.name.0).ok()?;
                let namespace = cil.strings.get(r.namespace.0).ok()?;
                match r.resolution_scope.table_id()? {
                    TableId::TypeRef => {
                        let outer = self.type_def(module, r.resolution_scope)?;
                        let d = self.metadata.type_def(outer)?;
                        (0..u32::from(d.nested_count))
                            .filter_map(|n| self.metadata.nested_type(d.nested_start + n))
                            .find(|&t| self.metadata.type_def(t).is_some_and(|d| d.name == name))
                    }
                    TableId::AssemblyRef => {
                        let a = AssemblyRefRow::read(&cil.tables, r.resolution_scope.rid()).ok()?;
                        let assembly = cil.strings.get(a.name.0).ok()?;
                        match self.images.get(&assembly) {
                            Some(&image) => self.names.get(&(image, namespace, name)).copied(),
                            // A facade, such as netstandard.
                            None => (0..self.modules.len() as u32)
                                .find_map(|i| self.names.get(&(i, namespace.clone(), name.clone())))
                                .copied(),
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        })();
        module.types.borrow_mut().insert(token.0, found);
        found
    }

    pub fn def_ty(&self, def: u32) -> Ty {
        match self.primitive_of.get(&def) {
            Some(&k) => Ty::Primitive(k),
            None => Ty::Def {
                def,
                value_type: self
                    .metadata
                    .type_def(def)
                    .is_some_and(|d| d.is_value_type()),
            },
        }
    }

    pub fn sig(&self, module: &Module<'a>, s: &TypeSig) -> Option<TypeUse> {
        let mut by_ref = false;
        let ty = match s {
            TypeSig::Primitive(p) => Ty::Primitive(primitive(*p)),
            TypeSig::Type(_, t) => return self.ty(module, *t).map(crate::world::plain),
            TypeSig::GenericInst(g, args) => {
                let TypeSig::Type(_, t) = &**g else {
                    return None;
                };
                let def = self.type_def(module, *t)?;
                Ty::GenericInst {
                    def,
                    value_type: self.metadata.type_def(def)?.is_value_type(),
                    args: args
                        .iter()
                        .map(|a| self.sig(module, a).map(|u| u.ty))
                        .collect::<Option<_>>()?,
                }
            }
            TypeSig::Var(n) => Ty::Var(*n as u16),
            TypeSig::MVar(n) => Ty::MVar(*n as u16),
            TypeSig::Ptr(e) => Ty::Ptr(Box::new(self.sig(module, e)?.ty)),
            TypeSig::ByRef(e) => {
                by_ref = true;
                self.sig(module, e)?.ty
            }
            TypeSig::SzArray(e) => Ty::SzArray(Box::new(self.sig(module, e)?.ty)),
            TypeSig::Array(e, shape) => {
                Ty::Array(Box::new(self.sig(module, e)?.ty), shape.rank as u8)
            }
            TypeSig::FnPtr(_) => Ty::FnPtr,
            TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => return self.sig(module, ty),
        };
        Some(TypeUse {
            ty,
            by_ref,
            attrs: 0,
        })
    }

    /// The type a TypeDefOrRef token names.
    pub fn ty(&self, module: &Module<'a>, token: Token) -> Option<Ty> {
        if token.table_id()? == TableId::TypeSpec {
            let cil = &module.assembly.metadata;
            let row = TypeSpecRow::read(&cil.tables, token.rid()).ok()?;
            let s = sig::type_spec(cil.blobs.get(row.signature.0).ok()?).ok()?;
            return self.sig(module, &s).map(|u| u.ty);
        }
        self.type_def(module, token).map(|d| self.def_ty(d))
    }

    fn parts(&self, ty: &Ty) -> Option<(u32, Vec<Ty>)> {
        match ty {
            Ty::Def { def, .. } => Some((*def, Vec::new())),
            Ty::GenericInst { def, args, .. } => Some((*def, args.clone())),
            Ty::Primitive(k) => Some((*self.rows.primitives.get(k)?, Vec::new())),
            _ => None,
        }
    }

    /// Whether method `m` has the signature `want`.
    pub fn same_signature(&self, module: &Module<'a>, m: u32, want: &sig::MethodSig) -> bool {
        let Some(def) = self.metadata.method(m) else {
            return false;
        };
        let generic = self
            .metadata
            .generic_container(def.generic_container)
            .filter(|_| def.generic_container != u32::MAX)
            .map_or(0, |g| g.count);
        let same = |have: TypeUse, u: &TypeSig| {
            self.sig(module, u).is_some_and(|u| {
                u.by_ref == have.by_ref && self.plain(&u.ty) == self.plain(&have.ty)
            })
        };
        usize::from(def.parameter_count) == want.params.len()
            && (def.flags & 0x10 == 0) == (want.header & 0x20 != 0)
            && generic == want.generic_param_count
            && want.params.iter().enumerate().all(|(i, p)| {
                self.metadata
                    .parameter(def.parameter_start + i as u32)
                    .is_some_and(|have| same(self.registration.type_use(have.type_index), p))
            })
            && self.sig(module, &want.ret).is_some_and(|u| {
                let have = self.registration.type_use(def.return_type);
                self.plain(&u.ty) == self.plain(&have.ty)
            })
    }

    /// The method a token names, its type arguments as written.
    pub fn callee(&self, module: &Module<'a>, token: Token) -> Option<Callee> {
        if let Some(c) = module.callees.borrow().get(&token.0) {
            return c.clone();
        }
        let cil = &module.assembly.metadata;
        let found = (|| match token.table_id()? {
            TableId::MethodDef => {
                let method = match self.recompiled(module.image) {
                    Some(r) => *r.methods.get(&token.rid())?,
                    None => *self.methods.get(&(module.image, token.rid()))?,
                };
                Some(Callee {
                    method,
                    class_args: Vec::new(),
                    method_args: Vec::new(),
                })
            }
            TableId::MethodSpec => {
                let row = MethodSpecRow::read(&cil.tables, token.rid()).ok()?;
                let mut c = self.callee(module, row.method)?;
                c.method_args = sig::method_spec(cil.blobs.get(row.instantiation.0).ok()?)
                    .ok()?
                    .iter()
                    .map(|a| self.sig(module, a).map(|u| u.ty))
                    .collect::<Option<_>>()?;
                Some(c)
            }
            TableId::MemberRef => {
                let row = MemberRefRow::read(&cil.tables, token.rid()).ok()?;
                let name = cil.strings.get(row.name.0).ok()?;
                let want = sig::method(cil.blobs.get(row.signature.0).ok()?).ok()?;
                let owner = self.ty(module, row.class)?;
                let (def, class_args) = self.parts(&owner)?;
                let d = self.metadata.type_def(def)?;
                let same = |m: u32| -> bool {
                    let Some(def) = self.metadata.method(m) else {
                        return false;
                    };
                    def.name == name && self.same_signature(module, m, &want)
                };
                let method = (d.method_start..d.method_start + u32::from(d.method_count))
                    .find(|&m| same(m))?;
                Some(Callee {
                    method,
                    class_args,
                    method_args: Vec::new(),
                })
            }
            _ => None,
        })();
        module.callees.borrow_mut().insert(token.0, found.clone());
        found
    }

    /// Type definitions of primitives as the primitives.
    pub fn plain(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Def { def, .. } => self.def_ty(*def),
            Ty::GenericInst { def, args, .. } => Ty::GenericInst {
                def: *def,
                value_type: false,
                args: args.iter().map(|a| self.plain(a)).collect(),
            },
            Ty::SzArray(e) => Ty::SzArray(Box::new(self.plain(e))),
            Ty::Array(e, r) => Ty::Array(Box::new(self.plain(e)), *r),
            Ty::Ptr(e) => Ty::Ptr(Box::new(self.plain(e))),
            other => other.clone(),
        }
    }

    /// The field a token names: its declaring type (arguments as written)
    /// and its number there.
    pub fn field(&self, module: &Module<'a>, token: Token) -> Option<(Ty, u32)> {
        if let Some(f) = module.field_refs.borrow().get(&token.0) {
            return f.clone();
        }
        let cil = &module.assembly.metadata;
        let found = (|| match token.table_id()? {
            TableId::Field => {
                let &(t, f) = match self.recompiled(module.image) {
                    Some(r) => r.fields.get(&token.rid())?,
                    None => self.fields.get(&(module.image, token.rid()))?,
                };
                Some((self.def_ty(t), f))
            }
            TableId::MemberRef => {
                let row = MemberRefRow::read(&cil.tables, token.rid()).ok()?;
                let name = cil.strings.get(row.name.0).ok()?;
                let owner = self.ty(module, row.class)?;
                let (def, _) = self.parts(&owner)?;
                let d = self.metadata.type_def(def)?;
                let f = (0..u32::from(d.field_count)).find(|&f| {
                    self.metadata
                        .field(d.field_start + f)
                        .is_some_and(|f| f.name == name)
                })?;
                Some((owner, f))
            }
            _ => None,
        })();
        module
            .field_refs
            .borrow_mut()
            .insert(token.0, found.clone());
        found
    }

    /// What a token names, for a message.
    pub fn describe(&self, module: &Module<'a>, token: Token) -> String {
        let cil = &module.assembly.metadata;
        let text = |s: fathom_cil::tables::StringIndex| cil.strings.get(s.0).unwrap_or_default();
        let t = &cil.tables;
        let rid = token.rid();
        let name = match token.table_id() {
            Some(TableId::TypeRef) => TypeRefRow::read(t, rid).ok().map(|r| {
                let scope = match r.resolution_scope.table_id() {
                    Some(TableId::AssemblyRef) => {
                        AssemblyRefRow::read(t, r.resolution_scope.rid()).map(|a| text(a.name))
                    }
                    _ => Ok(self.describe(module, r.resolution_scope)),
                };
                format!(
                    "[{}]{}.{}",
                    scope.unwrap_or_default(),
                    text(r.namespace),
                    text(r.name)
                )
            }),
            Some(TableId::TypeDef) => fathom_cil::tables::TypeDefRow::read(t, rid)
                .ok()
                .map(|r| text(r.name)),
            Some(TableId::MethodDef) => fathom_cil::tables::MethodDefRow::read(t, rid)
                .ok()
                .map(|r| text(r.name)),
            Some(TableId::Field) => fathom_cil::tables::FieldRow::read(t, rid)
                .ok()
                .map(|r| text(r.name)),
            Some(TableId::MemberRef) => MemberRefRow::read(t, rid)
                .ok()
                .map(|r| format!("{}::{}", self.describe(module, r.class), text(r.name))),
            Some(TableId::MethodSpec) => MethodSpecRow::read(t, rid)
                .ok()
                .map(|r| self.describe(module, r.method)),
            Some(TableId::TypeSpec) => TypeSpecRow::read(t, rid)
                .ok()
                .and_then(|r| sig::type_spec(cil.blobs.get(r.signature.0).ok()?).ok())
                .map(|s| self.describe_sig(module, &s)),
            _ => None,
        };
        name.unwrap_or_else(|| format!("{:#x}", token.0))
    }

    pub fn describe_sig(&self, module: &Module<'a>, s: &TypeSig) -> String {
        match s {
            TypeSig::Type(_, t) => self.describe(module, *t),
            TypeSig::GenericInst(g, args) => format!(
                "{}<{}>",
                self.describe_sig(module, g),
                args.iter()
                    .map(|a| self.describe_sig(module, a))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            other => format!("{other:?}"),
        }
    }

    pub fn inst(ty: &Ty, class: &[Ty], method: &[Ty]) -> Ty {
        subst(ty, class, method)
    }
}
