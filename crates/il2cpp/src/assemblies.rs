//! The .NET assemblies an IL2CPP build was made from, rebuilt from its
//! metadata: every type with its fields, methods, properties, events,
//! generic parameters, interfaces, nested types, constants and explicit
//! interface implementations, in the token order the original assemblies
//! had. Method bodies come from the `bodies` callback; a method it has no
//! body for gets `throw null`.

use crate::Result;
use crate::metadata::{Metadata, NONE, TypeDef};
use crate::registration::{Registration, Ty, TypeUse, kind};
use crate::replay::Request;
use fathom_cil::det::HashMap;
use fathom_cil::sig::{ArrayShape, MethodSig, Primitive, TypeKind, TypeSig, header};
use fathom_cil::write::{self, Body, Builder};
use fathom_cil::{TableId, Token};

/// The attribute that makes a `ref` parameter `in`.
const READ_ONLY: &str = "IsReadOnlyAttribute";

/// Where each definition went: image index and row number.
pub struct Layout {
    /// Per type definition: (image, TypeDef rid).
    pub types: Vec<(u32, u32)>,
    /// Per method definition: (image, MethodDef rid).
    pub methods: Vec<(u32, u32)>,
    /// Per field definition: (image, Field rid).
    pub fields: Vec<(u32, u32)>,
    /// Per type definition: its enclosing type.
    pub enclosing: Vec<u32>,
    /// Per method definition: its declaring type.
    pub method_owner: Vec<u32>,
    /// Per image: type definitions in row order, `<Module>` first.
    pub image_types: Vec<Vec<u32>>,
    /// The `System` type definition of each primitive element kind.
    pub primitives: HashMap<u8, u32>,
    /// Top-level type definitions by namespace and name.
    pub by_name: HashMap<(String, String), u32>,
}

impl Layout {
    pub fn new(metadata: &Metadata) -> Result<Self> {
        let type_count = metadata.type_count() as usize;
        let mut layout = Layout {
            types: vec![(NONE, 0); type_count],
            methods: vec![(NONE, 0); metadata.method_count() as usize],
            fields: vec![(NONE, 0); metadata.field_count() as usize],
            enclosing: vec![NONE; type_count],
            method_owner: vec![NONE; metadata.method_count() as usize],
            image_types: Vec::new(),
            primitives: HashMap::default(),
            by_name: HashMap::default(),
        };
        for t in 0..type_count as u32 {
            let def = metadata.type_def(t).ok_or("Truncated type table")?;
            for n in 0..u32::from(def.nested_count) {
                if let Some(child) = metadata.nested_type(def.nested_start + n)
                    && let Some(slot) = layout.enclosing.get_mut(child as usize)
                {
                    *slot = t;
                }
            }
            for m in 0..u32::from(def.method_count) {
                if let Some(slot) = layout.method_owner.get_mut((def.method_start + m) as usize) {
                    *slot = t;
                }
            }
        }
        for i in 0..metadata.image_count() {
            let image = metadata.image(i).ok_or("Truncated image table")?;
            let mut order: Vec<u32> =
                (image.type_start..image.type_start + image.type_count).collect();
            order.sort_by_key(|&t| metadata.type_def(t).map_or(u32::MAX, |d| d.token));
            let (mut field_rid, mut method_rid) = (1u32, 1u32);
            for (row, &t) in order.iter().enumerate() {
                let def = metadata.type_def(t).ok_or("Truncated type table")?;
                layout.types[t as usize] = (i, row as u32 + 1);
                for f in 0..u32::from(def.field_count) {
                    layout.fields[(def.field_start + f) as usize] = (i, field_rid);
                    field_rid += 1;
                }
                for m in 0..u32::from(def.method_count) {
                    layout.methods[(def.method_start + m) as usize] = (i, method_rid);
                    method_rid += 1;
                }
            }
            layout.image_types.push(order);
        }
        let names: &[(u8, &str)] = &[
            (kind::VOID, "Void"),
            (kind::BOOLEAN, "Boolean"),
            (kind::CHAR, "Char"),
            (kind::I1, "SByte"),
            (kind::U1, "Byte"),
            (kind::I2, "Int16"),
            (kind::U2, "UInt16"),
            (kind::I4, "Int32"),
            (kind::U4, "UInt32"),
            (kind::I8, "Int64"),
            (kind::U8, "UInt64"),
            (kind::R4, "Single"),
            (kind::R8, "Double"),
            (kind::STRING, "String"),
            (kind::TYPEDBYREF, "TypedReference"),
            (kind::I, "IntPtr"),
            (kind::U, "UIntPtr"),
            (kind::OBJECT, "Object"),
        ];
        for t in 0..type_count as u32 {
            let def = metadata.type_def(t).ok_or("Truncated type table")?;
            if layout.enclosing[t as usize] != NONE {
                continue;
            }
            layout
                .by_name
                .entry((def.namespace.to_string(), def.name.to_string()))
                .or_insert(t);
            if def.namespace != "System" {
                continue;
            }
            if let Some((k, _)) = names.iter().find(|(_, n)| *n == def.name) {
                layout.primitives.entry(*k).or_insert(t);
            }
        }
        Ok(layout)
    }
}

/// Field attributes and constants.
mod attrs {
    pub const FIELD_STATIC: u16 = 0x10;
    pub const FIELD_HAS_DEFAULT: u16 = 0x8000;
    pub const FIELD_HAS_RVA: u16 = 0x100;
    pub const PARAM_HAS_DEFAULT: u16 = 0x1000;
    pub const METHOD_STATIC: u16 = 0x10;
    pub const METHOD_ABSTRACT: u16 = 0x400;
    pub const METHOD_PINVOKE: u16 = 0x2000;
    pub const IMPL_RUNTIME: u16 = 0x3;
    pub const IMPL_INTERNAL_CALL: u16 = 0x1000;
}

/// What a method body is to be: the bytes and the tokens it needs made.
pub type Bodies<'b> = dyn FnMut(&mut Emitter, u32) -> Option<Body> + 'b;

/// Writes one assembly.
pub struct Emitter<'a> {
    pub metadata: &'a Metadata<'a>,
    pub registration: &'a Registration<'a>,
    pub layout: &'a Layout,
    pub image: u32,
    pub builder: Builder,
    assembly_refs: HashMap<u32, Token>,
    type_refs: HashMap<u32, Token>,
    type_specs: HashMap<Vec<u8>, Token>,
    member_refs: HashMap<(Token, String, Vec<u8>), Token>,
    method_specs: HashMap<(Token, Vec<u8>), Token>,
    module_ref: Option<Token>,
    named_refs: HashMap<(String, String), Token>,
    /// Field rows (by rid) lifted code inlined from elsewhere uses, to be
    /// written `internal` instead of `private`.
    pub widen_fields: fathom_cil::det::HashSet<u32>,
    /// The same for method rows.
    pub widen_methods: fathom_cil::det::HashSet<u32>,
    /// Parameters with an `IsReadOnlyAttribute`: `in` ones.
    read_only: fathom_cil::det::HashSet<Token>,
    /// Read-only field rows lifted code writes outside a constructor, to
    /// be written without `initonly`.
    pub writable_fields: fathom_cil::det::HashSet<u32>,
    /// What a body being recorded asked for so far.
    pub(crate) requests: Option<Vec<Request>>,
}

impl<'a> Emitter<'a> {
    fn new(
        metadata: &'a Metadata<'a>,
        registration: &'a Registration<'a>,
        layout: &'a Layout,
        image: u32,
    ) -> Self {
        Self {
            metadata,
            registration,
            layout,
            image,
            builder: Builder::new(),
            assembly_refs: HashMap::default(),
            type_refs: HashMap::default(),
            type_specs: HashMap::default(),
            member_refs: HashMap::default(),
            method_specs: HashMap::default(),
            module_ref: None,
            named_refs: HashMap::default(),
            widen_fields: fathom_cil::det::HashSet::default(),
            writable_fields: fathom_cil::det::HashSet::default(),
            widen_methods: fathom_cil::det::HashSet::default(),
            read_only: fathom_cil::det::HashSet::default(),
            requests: None,
        }
    }

    /// Runs `ask`, and keeps what it was when a body is recorded. What it
    /// asks for itself is part of it.
    fn recorded<T>(
        &mut self,
        ask: impl FnOnce(&mut Self) -> T,
        request: impl FnOnce(&T) -> Request,
    ) -> T {
        let requests = self.requests.take();
        let got = ask(self);
        if let Some(mut requests) = requests {
            requests.push(request(&got));
            self.requests = Some(requests);
        }
        got
    }

    /// A type in signature form.
    pub fn sig(&mut self, ty: &Ty) -> TypeSig {
        self.recorded(|e| e.make_sig(ty), |s| Request::Sig(ty.clone(), s.clone()))
    }

    /// A TypeDefOrRef token for a type: a definition, reference or spec.
    pub fn type_def_or_ref(&mut self, ty: &Ty) -> Token {
        self.recorded(
            |e| e.make_type_def_or_ref(ty),
            |&t| Request::Type(ty.clone(), t),
        )
    }

    /// A MethodDef or MemberRef token for method `m` on `parent` (a
    /// TypeDef, TypeRef or TypeSpec token; the declaring type when None).
    pub fn method_ref(&mut self, m: u32, parent: Option<Token>) -> Token {
        self.recorded(
            |e| e.make_method_ref(m, parent),
            |&t| Request::Method(m, parent, t),
        )
    }

    /// A MemberRef or FieldDef token for field `f` of type `owner`, on
    /// `parent` (a TypeSpec for fields of generic instances).
    pub fn field_ref(&mut self, owner: u32, f: u32, parent: Option<Token>) -> Token {
        self.recorded(
            |e| e.make_field_ref(owner, f, parent),
            |&t| Request::Field(owner, f, parent, t),
        )
    }

    /// A MethodSpec token for a generic method instance.
    pub fn method_spec(&mut self, method: Token, args: &[Ty]) -> Token {
        self.recorded(
            |e| e.make_method_spec(method, args),
            |&t| Request::MethodSpec(method, args.to_vec(), t),
        )
    }

    /// The token of a string literal.
    pub fn user_string(&mut self, text: &str) -> Token {
        self.recorded(
            |e| e.builder.user_string(text),
            |&t| Request::Text(text.to_string(), t),
        )
    }

    /// The signature token of a body's locals.
    pub fn locals(&mut self, locals: &[TypeSig]) -> Token {
        self.recorded(
            |e| {
                let at = e.builder.blob(&write::locals_blob(locals));
                e.builder.add(TableId::StandAloneSig, &[at])
            },
            |&t| Request::Locals(locals.to_vec(), t),
        )
    }

    /// Makes a private nested type of this assembly (and the type arguments
    /// and elements in `ty`) internal.
    pub fn widen_type(&mut self, ty: &Ty) {
        self.recorded(|e| e.do_widen_type(ty), |()| Request::WidenType(ty.clone()));
    }

    /// Makes a method of this assembly visible to all of it.
    pub fn widen_method(&mut self, rid: u32) {
        self.recorded(
            |e| {
                if rid <= e.builder.row_count(TableId::MethodDef) {
                    e.widen_row(Token::new(TableId::MethodDef, rid), 2);
                } else {
                    e.widen_methods.insert(rid);
                }
            },
            |()| Request::WidenMethod(rid),
        );
    }

    /// The same for a field.
    pub fn widen_field(&mut self, rid: u32) {
        self.recorded(
            |e| {
                if rid <= e.builder.row_count(TableId::Field) {
                    e.widen_row(Token::new(TableId::Field, rid), 0);
                } else {
                    // The field's row comes later; it is widened when written.
                    e.widen_fields.insert(rid);
                }
            },
            |()| Request::WidenField(rid),
        );
    }

    /// Drops `readonly` from a field lifted code writes.
    pub fn make_writable(&mut self, rid: u32) {
        self.recorded(
            |e| {
                if rid <= e.builder.row_count(TableId::Field) {
                    let token = Token::new(TableId::Field, rid);
                    let flags = e.builder.get(token, 0);
                    e.builder.set(token, 0, flags & !0x20);
                } else {
                    e.writable_fields.insert(rid);
                }
            },
            |()| Request::Writable(rid),
        );
    }

    /// `private` becomes `internal`, `protected` `protected internal`.
    fn widen_row(&mut self, token: Token, column: usize) {
        let flags = self.builder.get(token, column);
        let wider = match flags & 7 {
            1 | 2 => 3,
            4 => 5,
            other => other,
        };
        self.builder.set(token, column, (flags & !7) | wider);
    }

    fn do_widen_type(&mut self, ty: &Ty) {
        match ty {
            Ty::Def { def, .. } => {
                let (image, type_rid) = self.layout.types[*def as usize];
                if image == self.image {
                    let token = Token::new(TableId::TypeDef, type_rid);
                    let flags = self.builder.get(token, 0);
                    // NestedPrivate and NestedFamANDAssem become NestedAssembly;
                    // NestedFamily becomes NestedFamORAssem.
                    let wider = match flags & 7 {
                        3 | 6 => Some(5),
                        4 => Some(7),
                        _ => None,
                    };
                    if let Some(wider) = wider {
                        self.builder.set(token, 0, (flags & !7) | wider);
                        // What its visible fields hold must now be visible too.
                        if let Some(d) = self.metadata.type_def(*def) {
                            for f in 0..u32::from(d.field_count) {
                                let Some(field) = self.metadata.field(d.field_start + f) else {
                                    continue;
                                };
                                let use_ = self.registration.type_use(field.type_index);
                                if matches!(use_.attrs & 7, 3 | 5 | 6) {
                                    self.do_widen_type(&use_.ty);
                                }
                            }
                            // And what its visible methods take and return,
                            // and what it derives from.
                            for m in 0..u32::from(d.method_count) {
                                let Some(method) = self.metadata.method(d.method_start + m) else {
                                    continue;
                                };
                                if !matches!(method.flags & 7, 3 | 5 | 6) {
                                    continue;
                                }
                                let params = (0..u32::from(method.parameter_count))
                                    .filter_map(|p| {
                                        self.metadata.parameter(method.parameter_start + p)
                                    })
                                    .map(|p| p.type_index);
                                let types: Vec<u32> =
                                    std::iter::once(method.return_type).chain(params).collect();
                                for ty in types {
                                    self.do_widen_type(&self.registration.type_use(ty).ty);
                                }
                            }
                            if d.parent != NONE {
                                self.do_widen_type(&self.registration.ty(d.parent));
                            }
                        }
                    }
                    if let Some(&outer) = self.layout.enclosing.get(*def as usize)
                        && outer != NONE
                    {
                        self.do_widen_type(&Ty::Def {
                            def: outer,
                            value_type: false,
                        });
                    }
                }
            }
            Ty::GenericInst { def, args, .. } => {
                self.do_widen_type(&Ty::Def {
                    def: *def,
                    value_type: false,
                });
                for a in args {
                    self.do_widen_type(a);
                }
            }
            Ty::SzArray(inner) | Ty::Array(inner, _) | Ty::Ptr(inner) => self.do_widen_type(inner),
            _ => {}
        }
    }

    pub(crate) fn def(&self, t: u32) -> TypeDef<'a> {
        self.metadata.type_def(t).expect("type definition index")
    }

    fn assembly_ref(&mut self, assembly: u32) -> Token {
        if let Some(&token) = self.assembly_refs.get(&assembly) {
            return token;
        }
        let a = self.metadata.assembly(assembly).expect("assembly index");
        let token_blob = if a.public_key_token == [0; 8] {
            0
        } else {
            self.builder.blob(&a.public_key_token)
        };
        let name = self.builder.string(a.name);
        let culture = self.builder.string(a.culture);
        let [major, minor, build, revision] = a.version;
        let token = self.builder.add(
            TableId::AssemblyRef,
            &[
                u32::from(major),
                u32::from(minor),
                u32::from(build),
                u32::from(revision),
                0,
                token_blob,
                name,
                culture,
                0,
            ],
        );
        self.assembly_refs.insert(assembly, token);
        token
    }

    /// The TypeDef or TypeRef token of a type definition.
    pub fn type_token(&mut self, t: u32) -> Token {
        let (image, rid) = self.layout.types[t as usize];
        if image == self.image {
            return Token::new(TableId::TypeDef, rid);
        }
        if let Some(&token) = self.type_refs.get(&t) {
            return token;
        }
        let enclosing = self.layout.enclosing[t as usize];
        let scope = if enclosing != NONE {
            self.type_token(enclosing)
        } else {
            let assembly = self.metadata.image(image).expect("image index").assembly;
            self.assembly_ref(assembly)
        };
        let def = self.def(t);
        let name = self.builder.string(def.name);
        let namespace = if enclosing != NONE {
            0
        } else {
            self.builder.string(def.namespace)
        };
        let token = self
            .builder
            .add(TableId::TypeRef, &[scope.0, name, namespace]);
        self.type_refs.insert(t, token);
        token
    }

    /// A token for `namespace.name`: its definition, or a reference into
    /// the base library when the build no longer has it.
    pub fn named_type(&mut self, namespace: &str, name: &str) -> Token {
        if let Some(&t) = self
            .layout
            .by_name
            .get(&(namespace.to_string(), name.to_string()))
        {
            return self.type_token(t);
        }
        self.library_type_ref(namespace, name)
    }

    /// A reference to a type of the base library, which may lack it.
    fn library_type_ref(&mut self, namespace: &str, name: &str) -> Token {
        let corlib = self
            .layout
            .primitives
            .get(&kind::OBJECT)
            .map(|&t| self.layout.types[t as usize].0)
            .and_then(|image| self.metadata.image(image))
            .map(|image| image.assembly);
        let scope = match corlib {
            Some(assembly) => self.assembly_ref(assembly),
            None => Token(0),
        };
        let key = (namespace.to_string(), name.to_string());
        if let Some(&token) = self.named_refs.get(&key) {
            return token;
        }
        let (n, ns) = (self.builder.string(name), self.builder.string(namespace));
        let token = self.builder.add(TableId::TypeRef, &[scope.0, n, ns]);
        self.named_refs.insert(key, token);
        token
    }

    /// Adds the attribute that constructor `ctor` (`token`) makes to
    /// `parent`.
    pub(crate) fn add_attribute(&mut self, parent: Token, ctor: u32, token: Token, value: u32) {
        let owner = self.layout.method_owner[ctor as usize];
        if self.def(owner).name == READ_ONLY {
            self.read_only.insert(parent);
        }
        self.builder
            .add(TableId::CustomAttribute, &[parent.0, token.0, value]);
    }

    /// Marks the parameter `param` as `in`, where the build has stripped the
    /// compiler's attribute for it: `[In] ref` is what is left, and code
    /// that uses the method needs the attribute to read it as `in`.
    fn mark_read_only(&mut self, param: Token) {
        if self.read_only.contains(&param) {
            return;
        }
        let parent = self.library_type_ref("System.Runtime.CompilerServices", READ_ONLY);
        let sig = vec![header::HAS_THIS, 0, 1];
        let key = (parent, ".ctor".to_string(), sig);
        let ctor = match self.member_refs.get(&key) {
            Some(&t) => t,
            None => {
                let (name, blob) = (self.builder.string(&key.1), self.builder.blob(&key.2));
                let t = self
                    .builder
                    .add(TableId::MemberRef, &[parent.0, name, blob]);
                self.member_refs.insert(key, t);
                t
            }
        };
        let value = self.builder.blob(&[1, 0, 0, 0]);
        self.builder
            .add(TableId::CustomAttribute, &[param.0, ctor.0, value]);
    }

    fn is_value_type(&self, t: u32) -> bool {
        self.def(t).is_value_type()
    }

    /// A type in signature form.
    fn make_sig(&mut self, ty: &Ty) -> TypeSig {
        match ty {
            Ty::Primitive(k) => TypeSig::Primitive(match *k {
                kind::VOID => Primitive::Void,
                kind::BOOLEAN => Primitive::Bool,
                kind::CHAR => Primitive::Char,
                kind::I1 => Primitive::I1,
                kind::U1 => Primitive::U1,
                kind::I2 => Primitive::I2,
                kind::U2 => Primitive::U2,
                kind::I4 => Primitive::I4,
                kind::U4 => Primitive::U4,
                kind::I8 => Primitive::I8,
                kind::U8 => Primitive::U8,
                kind::R4 => Primitive::R4,
                kind::R8 => Primitive::R8,
                kind::STRING => Primitive::String,
                kind::TYPEDBYREF => Primitive::TypedReference,
                kind::I => Primitive::IntPtr,
                kind::U => Primitive::UIntPtr,
                _ => Primitive::Object,
            }),
            Ty::Def { def, .. } => {
                let kind = if self.is_value_type(*def) {
                    TypeKind::ValueType
                } else {
                    TypeKind::Class
                };
                TypeSig::Type(kind, self.type_token(*def))
            }
            Ty::GenericInst { def, args, .. } => {
                let kind = if self.is_value_type(*def) {
                    TypeKind::ValueType
                } else {
                    TypeKind::Class
                };
                let generic = TypeSig::Type(kind, self.type_token(*def));
                let args = args.iter().map(|a| self.sig(a)).collect();
                TypeSig::GenericInst(Box::new(generic), args)
            }
            Ty::Var(n) => TypeSig::Var(u32::from(*n)),
            Ty::MVar(n) => TypeSig::MVar(u32::from(*n)),
            Ty::Ptr(inner) => TypeSig::Ptr(Box::new(self.sig(inner))),
            Ty::SzArray(inner) => TypeSig::SzArray(Box::new(self.sig(inner))),
            Ty::Array(inner, rank) => TypeSig::Array(
                Box::new(self.sig(inner)),
                ArrayShape {
                    rank: u32::from(*rank),
                    sizes: Vec::new(),
                    lower_bounds: vec![0; *rank as usize],
                },
            ),
            Ty::FnPtr => TypeSig::Primitive(Primitive::IntPtr),
            Ty::Unknown => TypeSig::Primitive(Primitive::Object),
        }
    }

    pub fn use_sig(&mut self, ty: &TypeUse) -> TypeSig {
        let sig = self.sig(&ty.ty);
        if ty.by_ref {
            TypeSig::ByRef(Box::new(sig))
        } else {
            sig
        }
    }

    /// A TypeDefOrRef token for a type: a definition, reference or spec.
    fn make_type_def_or_ref(&mut self, ty: &Ty) -> Token {
        if let Ty::Def { def, .. } = ty {
            return self.type_token(*def);
        }
        // `object` as a base type, `int` as a constraint: the System type.
        if let Ty::Primitive(k) = ty
            && let Some(&def) = self.layout.primitives.get(k)
        {
            return self.type_token(def);
        }
        let sig = self.sig(ty);
        self.type_spec(&sig)
    }

    pub fn type_spec(&mut self, sig: &TypeSig) -> Token {
        if let TypeSig::Type(_, token) = sig {
            return *token;
        }
        let blob = write::type_blob(sig);
        if let Some(&token) = self.type_specs.get(&blob) {
            return token;
        }
        let at = self.builder.blob(&blob);
        let token = self.builder.add(TableId::TypeSpec, &[at]);
        self.type_specs.insert(blob, token);
        token
    }

    /// The signature of a method definition, in this module's tokens.
    pub fn method_sig(&mut self, m: u32) -> MethodSig {
        let method = self.metadata.method(m).expect("method index");
        let generic = (method.generic_container != NONE)
            .then(|| self.metadata.generic_container(method.generic_container))
            .flatten();
        let mut head = 0u8;
        if method.flags & attrs::METHOD_STATIC == 0 {
            head |= header::HAS_THIS;
        }
        if generic.is_some() {
            head |= header::GENERIC;
        }
        let ret = self.registration.type_use(method.return_type);
        let ret = self.use_sig(&ret);
        // A virtual method's `in` parameter is `modreq(InAttribute) ref`,
        // a modifier IL2CPP does not keep.
        let virtual_method = method.flags & 0x40 != 0;
        let params: Vec<TypeSig> = (0..u32::from(method.parameter_count))
            .map(|p| {
                let param = self
                    .metadata
                    .parameter(method.parameter_start + p)
                    .expect("parameter index");
                let ty = self.registration.type_use(param.type_index);
                let sig = self.use_sig(&ty);
                if virtual_method && ty.by_ref && ty.attrs & 0x3 == 0x1 {
                    let modifier = self.named_type("System.Runtime.InteropServices", "InAttribute");
                    TypeSig::Modified {
                        required: true,
                        modifier: Box::new(TypeSig::Type(TypeKind::Class, modifier)),
                        ty: Box::new(sig),
                    }
                } else {
                    sig
                }
            })
            .collect();
        MethodSig {
            header: head,
            generic_param_count: generic.map_or(0, |g| g.count),
            ret,
            required_param_count: params.len(),
            params,
        }
    }

    /// A MethodDef or MemberRef token for method `m` on `parent` (a
    /// TypeDef, TypeRef or TypeSpec token; the declaring type when None).
    fn make_method_ref(&mut self, m: u32, parent: Option<Token>) -> Token {
        let (image, rid) = self.layout.methods[m as usize];
        let owner = self.layout.method_owner[m as usize];
        let parent = parent.unwrap_or_else(|| self.type_token(owner));
        if image == self.image && parent.table_id() == Some(TableId::TypeDef) {
            return Token::new(TableId::MethodDef, rid);
        }
        let sig = write::method_blob(&self.method_sig(m));
        let name = self
            .metadata
            .method(m)
            .expect("method index")
            .name
            .to_string();
        let key = (parent, name, sig);
        if let Some(&token) = self.member_refs.get(&key) {
            return token;
        }
        let name_at = self.builder.string(&key.1);
        let sig_at = self.builder.blob(&key.2);
        let token = self
            .builder
            .add(TableId::MemberRef, &[parent.0, name_at, sig_at]);
        self.member_refs.insert(key, token);
        token
    }

    /// A MemberRef or FieldDef token for field `f` of type `owner`, on
    /// `parent` (a TypeSpec for fields of generic instances).
    fn make_field_ref(&mut self, owner: u32, f: u32, parent: Option<Token>) -> Token {
        let (image, rid) = self.layout.fields[f as usize];
        let parent = parent.unwrap_or_else(|| self.type_token(owner));
        if image == self.image && parent.table_id() == Some(TableId::TypeDef) {
            return Token::new(TableId::Field, rid);
        }
        let field = self.metadata.field(f).expect("field index");
        let mut ty = self.registration.type_use(field.type_index);
        ty.attrs = 0;
        let sig = self.use_sig(&ty);
        let blob = write::field_blob(&sig);
        let key = (parent, field.name.to_string(), blob);
        if let Some(&token) = self.member_refs.get(&key) {
            return token;
        }
        let name_at = self.builder.string(&key.1);
        let sig_at = self.builder.blob(&key.2);
        let token = self
            .builder
            .add(TableId::MemberRef, &[parent.0, name_at, sig_at]);
        self.member_refs.insert(key, token);
        token
    }

    /// A MethodSpec token for a generic method instance.
    fn make_method_spec(&mut self, method: Token, args: &[Ty]) -> Token {
        let args: Vec<TypeSig> = args.iter().map(|a| self.sig(a)).collect();
        let blob = write::method_spec_blob(&args);
        if let Some(&token) = self.method_specs.get(&(method, blob.clone())) {
            return token;
        }
        let at = self.builder.blob(&blob);
        let token = self.builder.add(TableId::MethodSpec, &[method.0, at]);
        self.method_specs.insert((method, blob), token);
        token
    }

    /// The element type and ECMA-335 blob of a default value.
    fn constant(&mut self, type_index: u32, data: u32) -> Option<(u32, Vec<u8>)> {
        let mut ty = self.registration.ty(type_index);
        // An enum's constant is stored as its underlying type.
        if let Ty::Def {
            def,
            value_type: true,
        } = ty
        {
            let d = self.def(def);
            if d.is_enum() {
                ty = self.registration.ty(d.element_type);
            }
        }
        let k = match ty {
            Ty::Primitive(k) => k,
            _ => kind::CLASS,
        };
        if data == NONE {
            return Some((u32::from(kind::CLASS), vec![0; 4]));
        }
        let bytes = self.metadata.default_data(data)?;
        let fixed = |n: usize| bytes.get(..n).map(<[u8]>::to_vec);
        let compressed = self.metadata.version >= 29;
        let value = match k {
            kind::BOOLEAN | kind::I1 | kind::U1 => fixed(1)?,
            kind::CHAR | kind::I2 | kind::U2 => fixed(2)?,
            kind::I4 => {
                if compressed {
                    compressed_i32(bytes)?.to_le_bytes().to_vec()
                } else {
                    fixed(4)?
                }
            }
            kind::U4 => {
                if compressed {
                    compressed_u32(bytes)?.0.to_le_bytes().to_vec()
                } else {
                    fixed(4)?
                }
            }
            kind::I8 | kind::U8 | kind::R8 => fixed(8)?,
            kind::R4 => fixed(4)?,
            kind::STRING => {
                let (length, used) = if compressed {
                    compressed_i32_len(bytes)?
                } else {
                    let b: [u8; 4] = bytes.get(..4)?.try_into().ok()?;
                    (i32::from_le_bytes(b), 4)
                };
                let text =
                    std::str::from_utf8(bytes.get(used..used + usize::try_from(length).ok()?)?)
                        .ok()?;
                text.encode_utf16().flat_map(u16::to_le_bytes).collect()
            }
            _ => return Some((u32::from(kind::CLASS), vec![0; 4])),
        };
        Some((u32::from(k), value))
    }

    fn module_ref(&mut self) -> Token {
        if let Some(token) = self.module_ref {
            return token;
        }
        let name = self.builder.string("__Internal");
        let token = self.builder.add(TableId::ModuleRef, &[name]);
        self.module_ref = Some(token);
        token
    }
}

fn compressed_u32(data: &[u8]) -> Option<(u32, usize)> {
    let first = *data.first()?;
    Some(match first {
        0x00..=0x7f => (u32::from(first), 1),
        0x80..=0xbf => ((u32::from(first & 0x3f) << 8) | u32::from(*data.get(1)?), 2),
        0xc0..=0xdf => (
            (u32::from(first & 0x1f) << 24)
                | (u32::from(*data.get(1)?) << 16)
                | (u32::from(*data.get(2)?) << 8)
                | u32::from(*data.get(3)?),
            4,
        ),
        0xf0 => (u32::from_le_bytes(data.get(1..5)?.try_into().ok()?), 5),
        0xfe => (u32::MAX - 1, 1),
        0xff => (u32::MAX, 1),
        _ => return None,
    })
}

/// IL2CPP's signed encoding: the sign in the low bit, `-0` for i32::MIN.
fn compressed_i32_len(data: &[u8]) -> Option<(i32, usize)> {
    let (raw, used) = compressed_u32(data)?;
    if raw == u32::MAX {
        return Some((i32::MIN, used));
    }
    let value = if raw & 1 != 0 {
        -((raw >> 1) as i32) - 1
    } else {
        (raw >> 1) as i32
    };
    Some((value, used))
}

fn compressed_i32(data: &[u8]) -> Option<i32> {
    compressed_i32_len(data).map(|(v, _)| v)
}

/// A deterministic GUID for a module name.
fn mvid(name: &str) -> [u8; 16] {
    let mut out = [0u8; 16];
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for (i, chunk) in out.chunks_mut(8).enumerate() {
        for b in name.bytes().chain(std::iter::once(i as u8)) {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
        chunk.copy_from_slice(&hash.to_le_bytes());
    }
    out
}

/// The `ldnull; throw` body of a method whose code is not known.
pub fn throw_null() -> Body {
    Body {
        code: vec![0x14, 0x7a],
        max_stack: 1,
        ..Default::default()
    }
}

/// One assembly's image: its file name and bytes.
pub struct Written {
    pub name: String,
    pub bytes: Vec<u8>,
}

/// An assembly whose tables have been emitted and whose method bodies can still
/// be patched in before serializing the PE image.
pub(crate) struct Pending<'a> {
    e: Emitter<'a>,
    name: String,
    entry: Token,
}

impl<'a> Pending<'a> {
    /// Replaces the bodies of `methods` (metadata method indices in this image)
    /// when `bodies` produces one, leaving already-written bodies untouched.
    pub(crate) fn patch_methods(&mut self, methods: &[u32], bodies: &mut Bodies) {
        for &index in methods {
            let Some(method) = self.e.metadata.method(index) else {
                continue;
            };
            let no_body = method.flags & attrs::METHOD_ABSTRACT != 0
                || method.flags & attrs::METHOD_PINVOKE != 0
                || method.impl_flags & (attrs::IMPL_INTERNAL_CALL | attrs::IMPL_RUNTIME) != 0;
            if no_body {
                continue;
            }
            if let Some(body) = bodies(&mut self.e, index) {
                let rva = self.e.builder.body(&body);
                let token = Token::new(TableId::MethodDef, self.e.layout.methods[index as usize].1);
                self.e.builder.set(token, 0, rva);
            }
        }
    }

    /// Serializes a snapshot of the assembly so far without consuming `self`.
    pub(crate) fn snapshot(&self) -> Vec<u8> {
        self.e.builder.clone().finish(self.entry)
    }

    /// Consumes `self` and emits the final PE assembly bytes.
    pub(crate) fn finish(self) -> Written {
        Written {
            name: self.name,
            bytes: self.e.builder.finish(self.entry),
        }
    }
}

/// Writes image `image` of the build.
pub fn write(
    metadata: &Metadata,
    registration: &Registration,
    layout: &Layout,
    image: u32,
    bodies: &mut Bodies,
) -> Result<Written> {
    Ok(start(metadata, registration, layout, image, bodies)?.finish())
}

/// Emits image `image` into a [`Pending`] builder ready for optional body
/// patching before [`Pending::finish`].
pub(crate) fn start<'a>(
    metadata: &'a Metadata<'a>,
    registration: &'a Registration<'a>,
    layout: &'a Layout,
    image: u32,
    bodies: &mut Bodies,
) -> Result<Pending<'a>> {
    let info = metadata.image(image).ok_or("image index")?;
    let mut e = Emitter::new(metadata, registration, layout, image);
    let assembly = metadata.assembly(info.assembly).ok_or("assembly index")?;

    // Module and assembly.
    let module_name = e.builder.string(info.name);
    let guid = e.builder.guid(mvid(info.name));
    e.builder
        .add(TableId::Module, &[0, module_name, guid, 0, 0]);
    let name = e.builder.string(assembly.name);
    let culture = e.builder.string(assembly.culture);
    let [major, minor, build, revision] = assembly.version;
    // The full key, so references by key token find this assembly.
    let (flags, key) = if assembly.public_key.len() > 1 {
        (0x1, e.builder.blob(assembly.public_key))
    } else {
        (0, 0)
    };
    e.builder.add(
        TableId::Assembly,
        &[
            0x8004,
            u32::from(major),
            u32::from(minor),
            u32::from(build),
            u32::from(revision),
            flags,
            key,
            name,
            culture,
        ],
    );

    let mut owners: Vec<crate::attributes::Owner> = Vec::new();
    let mut read_only: Vec<Token> = Vec::new();
    owners.push(crate::attributes::Owner {
        original_token: assembly.token,
        custom_attribute_index: assembly.custom_attribute_index,
        parent: Token::new(TableId::Assembly, 1),
    });
    let types = &layout.image_types[image as usize];
    let first = |t: u32| -> (u32, u32) {
        let def = metadata.type_def(t).expect("type");
        let field = if def.field_count == 0 {
            NONE
        } else {
            layout.fields[def.field_start as usize].1
        };
        let method = if def.method_count == 0 {
            NONE
        } else {
            layout.methods[def.method_start as usize].1
        };
        (field, method)
    };
    let field_total: u32 = types
        .iter()
        .map(|&t| u32::from(metadata.type_def(t).unwrap().field_count))
        .sum();
    let method_total: u32 = types
        .iter()
        .map(|&t| u32::from(metadata.type_def(t).unwrap().method_count))
        .sum();

    // TypeDef rows, with field and method lists.
    let mut next_field = 1u32;
    let mut next_method = 1u32;
    let mut type_rows = Vec::new();
    for &t in types {
        let def = metadata.type_def(t).ok_or("type")?;
        let (field, method) = first(t);
        if field != NONE {
            next_field = field;
        }
        if method != NONE {
            next_method = method;
        }
        let name = e.builder.string(def.name);
        let namespace = e.builder.string(def.namespace);
        let token = e.builder.add(
            TableId::TypeDef,
            &[def.flags, name, namespace, 0, next_field, next_method],
        );
        owners.push(crate::attributes::Owner {
            original_token: def.token,
            custom_attribute_index: def.custom_attribute_index,
            parent: token,
        });
        next_field += u32::from(def.field_count);
        next_method += u32::from(def.method_count);
        type_rows.push((t, token));
    }
    debug_assert_eq!(next_field.max(1) - 1, field_total.max(next_field - 1));
    let _ = (field_total, method_total);

    let object_header = (2 * registration.image.pointer_size()) as u32;
    let mut param_rid = 1u32;
    for &(t, type_token) in &type_rows {
        let def = metadata.type_def(t).ok_or("type")?;
        if def.parent != NONE {
            let parent = registration.ty(def.parent);
            let extends = e.type_def_or_ref(&parent);
            e.builder.set(type_token, 3, extends.0);
        }
        // Fields.
        for f in 0..u32::from(def.field_count) {
            let index = def.field_start + f;
            let field = metadata.field(index).ok_or("field")?;
            let mut ty = registration.type_use(field.type_index);
            let flags = ty.attrs;
            ty.attrs = 0;
            let sig = e.use_sig(&ty);
            let name = e.builder.string(field.name);
            let blob = e.builder.blob(&write::field_blob(&sig));
            let token = e
                .builder
                .add(TableId::Field, &[u32::from(flags), name, blob]);
            if e.widen_fields.contains(&token.rid()) {
                let wider = match flags & 7 {
                    1 | 2 => 3,
                    4 => 5,
                    other => other,
                };
                e.builder.set(token, 0, u32::from(flags & !7 | wider));
            }
            if e.writable_fields.contains(&token.rid()) {
                let flags = e.builder.get(token, 0);
                e.builder.set(token, 0, flags & !0x20);
            }
            debug_assert_eq!(token.rid(), layout.fields[index as usize].1);
            owners.push(crate::attributes::Owner {
                original_token: field.token,
                custom_attribute_index: field.custom_attribute_index,
                parent: token,
            });
            if flags & attrs::FIELD_HAS_DEFAULT != 0
                && let Some(value) = metadata.field_default(index)
                && let Some((k, bytes)) = e.constant(value.type_index, value.data)
            {
                let blob = e.builder.blob(&bytes);
                e.builder.add(TableId::Constant, &[k, token.0, blob]);
            }
            if flags & attrs::FIELD_HAS_RVA != 0
                && let Some(value) = metadata.field_default(index)
                && let Ty::Def { def: data_type, .. } = registration.ty(field.type_index)
                && let Some((size, ..)) = registration.type_size(data_type)
                && let Some(bytes) = metadata
                    .default_data(value.data)
                    .and_then(|b| b.get(..size.saturating_sub(object_header) as usize))
            {
                let at = e.builder.field_data(bytes);
                e.builder.add(TableId::FieldRva, &[at, token.rid()]);
            }
            if def.flags & 0x10 != 0 && flags & attrs::FIELD_STATIC == 0 {
                // Explicit layout: offsets count from the object header
                // (a boxed value's, for structs), which C# leaves out.
                if let Some(offset) = registration.field_offset(t, f) {
                    let offset = (offset - object_header as i32).max(0) as u32;
                    e.builder.add(TableId::FieldLayout, &[offset, token.rid()]);
                }
            }
        }
        // Methods and parameters.
        for m in 0..u32::from(def.method_count) {
            let index = def.method_start + m;
            let method = metadata.method(index).ok_or("method")?;
            let sig = e.method_sig(index);
            let name = e.builder.string(method.name);
            let blob = e.builder.blob(&write::method_blob(&sig));
            let no_body = method.flags & attrs::METHOD_ABSTRACT != 0
                || method.flags & attrs::METHOD_PINVOKE != 0
                || method.impl_flags & (attrs::IMPL_INTERNAL_CALL | attrs::IMPL_RUNTIME) != 0;
            let token = Token::new(TableId::MethodDef, layout.methods[index as usize].1);
            let rva = if no_body {
                0
            } else {
                let body = bodies(&mut e, index).unwrap_or_else(throw_null);
                e.builder.body(&body)
            };
            let added = e.builder.add(
                TableId::MethodDef,
                &[
                    rva,
                    u32::from(method.impl_flags),
                    u32::from(method.flags),
                    name,
                    blob,
                    param_rid,
                ],
            );
            if e.widen_methods.contains(&added.rid()) {
                let flags = e.builder.get(added, 2);
                let wider = match flags & 7 {
                    1 | 2 => 3,
                    4 => 5,
                    other => other,
                };
                e.builder.set(added, 2, (flags & !7) | wider);
            }
            debug_assert_eq!(added, token);
            owners.push(crate::attributes::Owner {
                original_token: method.token,
                custom_attribute_index: method.custom_attribute_index,
                parent: token,
            });
            if method.return_parameter_token != 0
                && metadata
                    .attribute_blob(&info, method.return_parameter_token)
                    .is_some()
            {
                let ret_flags = registration.type_use(method.return_type).attrs;
                let empty = e.builder.string("");
                let ret_param = e
                    .builder
                    .add(TableId::Param, &[u32::from(ret_flags), 0, empty]);
                param_rid += 1;
                owners.push(crate::attributes::Owner {
                    original_token: method.return_parameter_token,
                    custom_attribute_index: NONE,
                    parent: ret_param,
                });
            }
            for p in 0..u32::from(method.parameter_count) {
                let parameter = metadata
                    .parameter(method.parameter_start + p)
                    .ok_or("parameter")?;
                let use_ = registration.type_use(parameter.type_index);
                let flags = use_.attrs;
                let name = e.builder.string(parameter.name);
                let param = e
                    .builder
                    .add(TableId::Param, &[u32::from(flags), p + 1, name]);
                param_rid += 1;
                if use_.by_ref && flags & 3 == 1 && method.flags & attrs::METHOD_PINVOKE == 0 {
                    read_only.push(param);
                }
                owners.push(crate::attributes::Owner {
                    original_token: parameter.token,
                    custom_attribute_index: parameter.custom_attribute_index,
                    parent: param,
                });
                if flags & attrs::PARAM_HAS_DEFAULT != 0
                    && let Some(value) = metadata.parameter_default(method.parameter_start + p)
                    && let Some((k, bytes)) = e.constant(value.type_index, value.data)
                {
                    let blob = e.builder.blob(&bytes);
                    e.builder.add(TableId::Constant, &[k, param.0, blob]);
                }
            }
            if method.flags & attrs::METHOD_PINVOKE != 0 {
                let scope = e.module_ref();
                let import = e.builder.string(method.name);
                e.builder
                    .add(TableId::ImplMap, &[0x0100, token.0, import, scope.rid()]);
            }
            if method.generic_container != NONE {
                generic_parameters(&mut e, method.generic_container, token)?;
            }
        }
        if def.generic_container != NONE {
            generic_parameters(&mut e, def.generic_container, type_token)?;
        }
        // Interfaces.
        for i in 0..u32::from(def.interfaces_count) {
            let Some(interface) = metadata.interface(def.interfaces_start + i) else {
                continue;
            };
            let ty = registration.ty(interface);
            let token = e.type_def_or_ref(&ty);
            e.builder
                .add(TableId::InterfaceImpl, &[type_token.rid(), token.0]);
        }
        // Nested types.
        for n in 0..u32::from(def.nested_count) {
            if let Some(child) = metadata.nested_type(def.nested_start + n) {
                let (image_of, rid) = layout.types[child as usize];
                if image_of == image {
                    e.builder
                        .add(TableId::NestedClass, &[rid, type_token.rid()]);
                }
            }
        }
        // A struct with a size and no fields (a fixed buffer, constant data
        // for array initializers) keeps its size.
        if def.is_value_type() && !def.is_enum() {
            let instance_fields = (0..u32::from(def.field_count)).any(|f| {
                metadata
                    .field(def.field_start + f)
                    .is_some_and(|field| registration.type_use(field.type_index).attrs & 0x10 == 0)
            });
            if !instance_fields
                && let Some((size, ..)) = registration.type_size(t)
                && size > object_header
            {
                e.builder.add(
                    TableId::ClassLayout,
                    &[1, size - object_header, type_token.rid()],
                );
            }
        }
        properties_and_events(&mut e, t, &def, type_token, &mut owners)?;
        explicit_implementations(&mut e, t, &def, type_token);
    }

    crate::attributes::write(&mut e, &owners)?;
    for param in read_only {
        e.mark_read_only(param);
    }
    let entry = if info.entry_point != NONE {
        Token::new(
            TableId::MethodDef,
            layout.methods[info.entry_point as usize].1,
        )
    } else {
        Token(0)
    };
    Ok(Pending {
        e,
        name: info.name.to_string(),
        entry,
    })
}

fn generic_parameters(e: &mut Emitter, container: u32, owner: Token) -> Result<()> {
    let c = e
        .metadata
        .generic_container(container)
        .ok_or("generic container")?;
    for p in 0..c.count {
        let param = e
            .metadata
            .generic_parameter(c.parameter_start + p)
            .ok_or("generic parameter")?;
        let name = e.builder.string(param.name);
        let row = e.builder.add(
            TableId::GenericParam,
            &[
                u32::from(param.number),
                u32::from(param.flags),
                owner.0,
                name,
            ],
        );
        for k in 0..u32::from(param.constraint_count) {
            let Some(constraint) = e
                .metadata
                .generic_constraint(u32::from(param.constraint_start) + k)
            else {
                continue;
            };
            let ty = e.registration.ty(constraint);
            let token = e.type_def_or_ref(&ty);
            e.builder
                .add(TableId::GenericParamConstraint, &[row.rid(), token.0]);
        }
    }
    Ok(())
}

/// A property or event to write: its name, flags, original token and
/// accessors as offsets from the type's first method.
struct Member {
    name: String,
    flags: u32,
    token: Option<u32>,
    custom_attribute_index: u32,
    /// (semantics, method offset)
    accessors: Vec<(u32, u32)>,
    /// The event's Il2CppType.
    event_type: Option<u32>,
}

fn properties_and_events(
    e: &mut Emitter,
    _t: u32,
    def: &TypeDef,
    type_token: Token,
    owners: &mut Vec<crate::attributes::Owner>,
) -> Result<()> {
    let count = u32::from(def.method_count);
    let valid = |relative: u32| relative != NONE && relative < count;
    let mut properties = Vec::new();
    let mut events = Vec::new();
    let mut claimed = fathom_cil::det::HashSet::default();
    for p in 0..u32::from(def.property_count) {
        let property = e
            .metadata
            .property(def.property_start + p)
            .ok_or("property")?;
        let mut accessors = Vec::new();
        for (relative, semantics) in [(property.get, 0x2), (property.set, 0x1)] {
            if valid(relative) {
                accessors.push((semantics, relative));
                claimed.insert(relative);
            }
        }
        properties.push(Member {
            name: property.name.to_string(),
            flags: property.flags & 0xffff,
            token: Some(property.token),
            custom_attribute_index: property.custom_attribute_index,
            accessors,
            event_type: None,
        });
    }
    for v in 0..u32::from(def.event_count) {
        let event = e.metadata.event(def.event_start + v).ok_or("event")?;
        let mut accessors = Vec::new();
        for (relative, semantics) in [(event.add, 0x8), (event.remove, 0x10), (event.raise, 0x20)] {
            if valid(relative) {
                accessors.push((semantics, relative));
                claimed.insert(relative);
            }
        }
        let attrs = e.registration.type_use(event.type_index).attrs;
        events.push(Member {
            name: event.name.to_string(),
            flags: u32::from(attrs),
            token: Some(event.token),
            custom_attribute_index: event.custom_attribute_index,
            accessors,
            event_type: Some(event.type_index),
        });
    }
    stripped_members(e, def, &claimed, &mut properties, &mut events);
    properties.retain(|p| !p.accessors.is_empty());

    if !properties.is_empty() {
        let first = e.builder.row_count(TableId::Property) + 1;
        e.builder
            .add(TableId::PropertyMap, &[type_token.rid(), first]);
    }
    for property in &properties {
        let getter = property.accessors.iter().find(|a| a.0 == 0x2).map(|a| a.1);
        let setter = property.accessors.iter().find(|a| a.0 == 0x1).map(|a| a.1);
        // The signature follows the getter, or the setter without its value.
        let sig = if let Some(getter) = getter {
            let mut sig = e.method_sig(def.method_start + getter);
            sig.header = header::PROPERTY | (sig.header & header::HAS_THIS);
            sig.generic_param_count = 0;
            sig
        } else if let Some(setter) = setter {
            let mut sig = e.method_sig(def.method_start + setter);
            sig.header = header::PROPERTY | (sig.header & header::HAS_THIS);
            sig.generic_param_count = 0;
            sig.ret = sig
                .params
                .pop()
                .unwrap_or(TypeSig::Primitive(Primitive::Object));
            sig.required_param_count = sig.params.len();
            sig
        } else {
            continue;
        };
        let name = e.builder.string(&property.name);
        let blob = e.builder.blob(&write::method_blob(&sig));
        let row = e
            .builder
            .add(TableId::Property, &[property.flags, name, blob]);
        if let Some(token) = property.token {
            owners.push(crate::attributes::Owner {
                original_token: token,
                custom_attribute_index: property.custom_attribute_index,
                parent: row,
            });
        }
        for &(semantics, relative) in &property.accessors {
            let method = e.layout.methods[(def.method_start + relative) as usize].1;
            e.builder
                .add(TableId::MethodSemantics, &[semantics, method, row.0]);
        }
    }
    if !events.is_empty() {
        let first = e.builder.row_count(TableId::Event) + 1;
        e.builder.add(TableId::EventMap, &[type_token.rid(), first]);
    }
    for event in &events {
        let event_type = match event.event_type {
            Some(index) => {
                let ty = e.registration.ty(index);
                e.type_def_or_ref(&ty)
            }
            None => Token(0),
        };
        let name = e.builder.string(&event.name);
        let row = e
            .builder
            .add(TableId::Event, &[event.flags, name, event_type.0]);
        if let Some(token) = event.token {
            owners.push(crate::attributes::Owner {
                original_token: token,
                custom_attribute_index: event.custom_attribute_index,
                parent: row,
            });
        }
        for &(semantics, relative) in &event.accessors {
            let method = e.layout.methods[(def.method_start + relative) as usize].1;
            e.builder
                .add(TableId::MethodSemantics, &[semantics, method, row.0]);
        }
    }
    Ok(())
}

/// Properties and events the linker removed while keeping their accessors:
/// `get_X`/`set_X` and `add_X`/`remove_X` methods no row claims that C#
/// could only have written as accessors: marked special, an explicit
/// implementation (`Ns.IFace.get_X`), or an override. A name some other
/// member of the type has is left alone.
fn stripped_members(
    e: &Emitter,
    def: &TypeDef,
    claimed: &fathom_cil::det::HashSet<u32>,
    properties: &mut Vec<Member>,
    events: &mut Vec<Member>,
) {
    const SPECIAL_NAME: u16 = 0x800;
    const VIRTUAL: u16 = 0x40;
    const NEW_SLOT: u16 = 0x100;
    let mut taken: fathom_cil::det::HashSet<&str> = fathom_cil::det::HashSet::default();
    for f in 0..u32::from(def.field_count) {
        if let Some(field) = e.metadata.field(def.field_start + f) {
            taken.insert(field.name);
        }
    }
    for m in 0..u32::from(def.method_count) {
        if let Some(method) = e.metadata.method(def.method_start + m) {
            taken.insert(method.name);
        }
    }
    for n in 0..u32::from(def.nested_count) {
        if let Some(child) = e
            .metadata
            .nested_type(def.nested_start + n)
            .and_then(|c| e.metadata.type_def(c))
        {
            taken.insert(child.name);
        }
    }
    for member in properties.iter().chain(events.iter()) {
        taken.insert(member.name.as_str());
    }
    let taken: fathom_cil::det::HashSet<String> = taken.into_iter().map(str::to_string).collect();
    for relative in 0..u32::from(def.method_count) {
        if claimed.contains(&relative) {
            continue;
        }
        let Some(method) = e.metadata.method(def.method_start + relative) else {
            continue;
        };
        let (prefix, member) = match split_explicit(method.name) {
            Some((prefix, member)) => (Some(prefix), member),
            None => (None, method.name),
        };
        let overrides = method.flags & VIRTUAL != 0 && method.flags & NEW_SLOT == 0;
        if method.flags & SPECIAL_NAME == 0 && prefix.is_none() && !overrides {
            continue;
        }
        let Some((kind, name)) = ["get_", "set_", "add_", "remove_"]
            .iter()
            .find_map(|k| member.strip_prefix(k).map(|n| (*k, n)))
        else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        let full = match prefix {
            Some(prefix) => format!("{prefix}.{name}"),
            None => name.to_string(),
        };
        let synthesized =
            |list: &Vec<Member>| list.iter().any(|m| m.name == full && m.token.is_none());
        if taken.contains(&full) && !synthesized(properties) && !synthesized(events) {
            continue;
        }
        let (list, semantics) = match kind {
            "get_" => (&mut *properties, 0x2),
            "set_" => (&mut *properties, 0x1),
            "add_" => (&mut *events, 0x8),
            _ => (&mut *events, 0x10),
        };
        // An accessor's shape: getters return, setters and event accessors
        // take the value last.
        let returns = e.registration.type_use(method.return_type).ty != Ty::Primitive(kind::VOID);
        let shaped = match kind {
            "get_" => returns,
            "set_" => !returns && method.parameter_count >= 1,
            _ => !returns && method.parameter_count == 1,
        };
        if !shaped {
            continue;
        }
        match list.iter_mut().find(|m| m.name == full) {
            Some(existing) if !existing.accessors.iter().any(|a| a.0 == semantics) => {
                existing.accessors.push((semantics, relative));
            }
            Some(_) => {}
            None => {
                let event_type = (semantics & 0x18 != 0).then(|| {
                    let param = e
                        .metadata
                        .method(def.method_start + relative)
                        .and_then(|m| e.metadata.parameter(m.parameter_start));
                    param.map_or(NONE, |p| p.type_index)
                });
                list.push(Member {
                    name: full,
                    flags: 0,
                    token: None,
                    custom_attribute_index: NONE,
                    accessors: vec![(semantics, relative)],
                    event_type: event_type.filter(|&t| t != NONE),
                });
            }
        }
    }
}

/// MethodImpl rows for interface methods a method of another name
/// implements: read from the vtable, and for what that leaves (interfaces
/// have no vtable) from the `Namespace.Interface.Method` name the compiler
/// gives an explicit implementation.
fn explicit_implementations(e: &mut Emitter, t: u32, def: &TypeDef, type_token: Token) {
    let mut done = fathom_cil::det::HashSet::default();
    vtable_implementations(e, t, def, type_token, &mut done);
    for m in 0..u32::from(def.method_count) {
        let body = def.method_start + m;
        if done.contains(&body) {
            continue;
        }
        let Some(method) = e.metadata.method(body) else {
            continue;
        };
        if method.name.starts_with('.') || method.flags & attrs::METHOD_STATIC != 0 {
            continue;
        }
        let Some((prefix, member)) = split_explicit(method.name) else {
            continue;
        };
        let base = prefix.split('<').next().unwrap_or(prefix);
        let mut found: Vec<(Ty, u32)> = Vec::new();
        for i in 0..u32::from(def.interfaces_count) {
            let Some(interface) = e.metadata.interface(def.interfaces_start + i) else {
                continue;
            };
            let ty = e.registration.ty(interface);
            let (Ty::Def { def: idef, .. } | Ty::GenericInst { def: idef, .. }) = ty else {
                continue;
            };
            if qualified_name(e, idef) != base {
                continue;
            }
            let Some(interface_def) = e.metadata.type_def(idef) else {
                continue;
            };
            for k in 0..u32::from(interface_def.method_count) {
                let declaration = interface_def.method_start + k;
                if let Some(candidate) = e.metadata.method(declaration)
                    && candidate.name == member
                    && candidate.parameter_count == method.parameter_count
                    && candidate.flags & attrs::METHOD_STATIC == 0
                {
                    found.push((ty.clone(), declaration));
                }
            }
        }
        // A generic interface and a plain one of the same name, or several
        // instances of one generic interface: the one the name spells.
        let generic = prefix.contains('<');
        found.retain(|(ty, _)| matches!(ty, Ty::GenericInst { .. }) == generic);
        if found.len() > 1 {
            let wanted: String = prefix.chars().filter(|c| !c.is_whitespace()).collect();
            if let Some(exact) = found
                .iter()
                .find(|(ty, _)| display_name(e, ty, def.generic_container) == wanted)
                .cloned()
            {
                found = vec![exact];
            }
        }
        let Some((ty, declaration)) = found.into_iter().next() else {
            continue;
        };
        let parent = e.type_def_or_ref(&ty);
        let declaration_token = e.method_ref(declaration, Some(parent));
        let body_token = Token::new(TableId::MethodDef, e.layout.methods[body as usize].1);
        e.builder.add(
            TableId::MethodImpl,
            &[type_token.rid(), body_token.0, declaration_token.0],
        );
    }
}

/// `Ns.IFace<T>.Method` as (`Ns.IFace<T>`, `Method`), splitting at the last
/// dot outside angle brackets.
fn split_explicit(name: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut split = None;
    for (i, c) in name.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            '.' if depth == 0 => split = Some(i),
            _ => {}
        }
    }
    let at = split?;
    (at > 0).then(|| (&name[..at], &name[at + 1..]))
}

/// `Namespace.Outer.Name` without arity suffixes, as explicit
/// implementation names spell a type.
fn qualified_name(e: &Emitter, t: u32) -> String {
    let def = e.def(t);
    let name = def.name.split('`').next().unwrap_or(def.name);
    let enclosing = e.layout.enclosing[t as usize];
    if enclosing != NONE {
        format!("{}.{name}", qualified_name(e, enclosing))
    } else if def.namespace.is_empty() {
        name.to_string()
    } else {
        format!("{}.{name}", def.namespace)
    }
}

/// A type as an explicit implementation name spells it; type parameters
/// are named from generic container `generics`.
fn display_name(e: &Emitter, ty: &Ty, generics: u32) -> String {
    match ty {
        Ty::Def { def, .. } => qualified_name(e, *def),
        Ty::GenericInst { def, args, .. } => format!(
            "{}<{}>",
            qualified_name(e, *def),
            args.iter()
                .map(|a| display_name(e, a, generics))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Ty::Primitive(k) => match *k {
            kind::OBJECT => "object",
            kind::STRING => "string",
            kind::BOOLEAN => "bool",
            kind::CHAR => "char",
            kind::I1 => "sbyte",
            kind::U1 => "byte",
            kind::I2 => "short",
            kind::U2 => "ushort",
            kind::I4 => "int",
            kind::U4 => "uint",
            kind::I8 => "long",
            kind::U8 => "ulong",
            kind::R4 => "float",
            kind::R8 => "double",
            kind::I => "nint",
            kind::U => "nuint",
            _ => "?",
        }
        .to_string(),
        Ty::Var(n) => e
            .metadata
            .generic_container(generics)
            .and_then(|c| {
                e.metadata
                    .generic_parameter(c.parameter_start + u32::from(*n))
            })
            .map_or_else(|| format!("!{n}"), |p| p.name.to_string()),
        Ty::MVar(n) => format!("!!{n}"),
        Ty::SzArray(inner) => format!("{}[]", display_name(e, inner, generics)),
        Ty::Ptr(inner) => format!("{}*", display_name(e, inner, generics)),
        _ => "?".to_string(),
    }
}

fn vtable_implementations(
    e: &mut Emitter,
    t: u32,
    def: &TypeDef,
    type_token: Token,
    done: &mut fathom_cil::det::HashSet<u32>,
) {
    for i in 0..u32::from(def.interface_offsets_count) {
        let Some((interface, offset)) =
            e.metadata.interface_offset(def.interface_offsets_start + i)
        else {
            continue;
        };
        let interface_ty = e.registration.ty(interface);
        let interface_def = match &interface_ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
            _ => continue,
        };
        let Some(idef) = e.metadata.type_def(interface_def) else {
            continue;
        };
        for m in 0..u32::from(idef.method_count) {
            let declaration = idef.method_start + m;
            let Some(method) = e.metadata.method(declaration) else {
                continue;
            };
            if method.flags & attrs::METHOD_STATIC != 0 || method.slot == u16::MAX {
                continue;
            }
            let slot = offset + u32::from(method.slot);
            if slot >= u32::from(def.vtable_count) {
                continue;
            }
            let Some(encoded) = e.metadata.vtable_method(def.vtable_start + slot) else {
                continue;
            };
            // Usage kind 3 is a method definition.
            let (usage_kind, body) = e.metadata.decode_encoded_index(encoded);
            if usage_kind != 3 {
                continue;
            }
            if e.layout.method_owner.get(body as usize) != Some(&t) {
                continue;
            }
            let Some(implementation) = e.metadata.method(body) else {
                continue;
            };
            // A public method of the same name implements it implicitly; a
            // non-public one (an iterator's `MoveNext`) explicitly.
            if implementation.name == method.name && implementation.flags & 7 == 6 {
                continue;
            }
            let parent = e.type_def_or_ref(&interface_ty);
            let declaration_token = e.method_ref(declaration, Some(parent));
            let body_token = Token::new(TableId::MethodDef, e.layout.methods[body as usize].1);
            e.builder.add(
                TableId::MethodImpl,
                &[type_token.rid(), body_token.0, declaration_token.0],
            );
            done.insert(body);
        }
    }
}
