//! What the tokens in a lifted assembly stand for in the build's metadata.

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
        Self {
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
        }
    }

    /// The lifted body of method `m`, when it has one.
    pub fn body(&self, m: u32) -> Option<(&Module<'a>, MethodBody<'a>)> {
        let (image, rid) = *self.rows.methods.get(m as usize)?;
        let module = self.modules.get(image as usize)?.as_ref()?;
        let row =
            fathom_cil::tables::MethodDefRow::read(&module.assembly.metadata.tables, rid).ok()?;
        if row.rva == 0 {
            return None;
        }
        let body = module.assembly.method_body(row.rva).ok()?;
        // `ldnull; throw` stands for a body that did not lift.
        (body.code != [0x14, 0x7a]).then_some((module, body))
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
                        let image = *self.images.get(&cil.strings.get(a.name.0).ok()?)?;
                        self.names.get(&(image, namespace, name)).copied()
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

    /// The method a token names, its type arguments as written.
    pub fn callee(&self, module: &Module<'a>, token: Token) -> Option<Callee> {
        if let Some(c) = module.callees.borrow().get(&token.0) {
            return c.clone();
        }
        let cil = &module.assembly.metadata;
        let found = (|| match token.table_id()? {
            TableId::MethodDef => {
                let method = *self.methods.get(&(module.image, token.rid()))?;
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
                    def.name == name
                        && usize::from(def.parameter_count) == want.params.len()
                        && (def.flags & 0x10 == 0) == (want.header & 0x20 != 0)
                        && {
                            let generic = self
                                .metadata
                                .generic_container(def.generic_container)
                                .filter(|_| def.generic_container != u32::MAX)
                                .map_or(0, |g| g.count);
                            generic == want.generic_param_count
                        }
                        && want.params.iter().enumerate().all(|(i, p)| {
                            let Some(have) =
                                self.metadata.parameter(def.parameter_start + i as u32)
                            else {
                                return false;
                            };
                            let have = self.registration.type_use(have.type_index);
                            self.sig(module, p).is_some_and(|u| {
                                u.by_ref == have.by_ref && self.plain(&u.ty) == self.plain(&have.ty)
                            })
                        })
                        && {
                            let have = self.registration.type_use(def.return_type);
                            self.sig(module, &want.ret)
                                .is_some_and(|u| self.plain(&u.ty) == self.plain(&have.ty))
                        }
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
    fn plain(&self, ty: &Ty) -> Ty {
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
                let &(t, f) = self.fields.get(&(module.image, token.rid()))?;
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

    pub fn inst(ty: &Ty, class: &[Ty], method: &[Ty]) -> Ty {
        subst(ty, class, method)
    }
}
