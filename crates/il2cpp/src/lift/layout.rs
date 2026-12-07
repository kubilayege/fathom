//! Where IL2CPP puts the instance fields of a type.
//!
//! The registration has the offsets and sizes the code generator worked
//! out for each type definition, but not for the instances of a generic
//! one (it gives zeros for those): the runtime lays them out when it first
//! meets one. This does the same, the way `il2cpp::vm::Class` and
//! `FieldLayout::LayoutFields` do: fields in declaration order, each at
//! the next multiple of its alignment (capped by the `StructLayout`
//! packing), after the base type's fields, and the size rounded up to the
//! largest alignment.
//!
//! Type parameters left open stand for references: generic code is
//! lifted from the code that instances with reference type arguments
//! share.

use crate::metadata::Metadata;
use crate::registration::{Registration, Ty, kind};
use fathom_cil::det::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

const NONE: u32 = u32::MAX;

/// The instance fields of a type.
#[derive(Debug)]
pub struct Layout {
    /// For a value type, the bytes of a value (without the header a boxed
    /// one has); for a class, the bytes of an object, header included.
    pub size: u32,
    /// Where a derived class's fields start: the end of the last field.
    pub actual: u32,
    /// The largest alignment of a field (the base type's included), or 0
    /// when that is not known.
    pub align: u32,
    /// The type's own instance fields: (number in its definition, offset
    /// counting an object header (a value type's too, as the registration
    /// counts them), type with the type arguments put in).
    pub fields: Vec<(u32, u32, Ty)>,
}

pub struct Layouts<'a> {
    pub metadata: &'a Metadata<'a>,
    pub registration: &'a Registration<'a>,
    cache: RefCell<HashMap<Ty, Option<Rc<Layout>>>>,
    /// The definitions of `object`, `string` and the other types with an
    /// element kind of their own.
    primitives: HashMap<u8, u32>,
}

/// `ty` with type parameters `Var(n)` replaced by `args[n]`.
pub fn subst(ty: &Ty, class: &[Ty], method: &[Ty]) -> Ty {
    match ty {
        Ty::Var(n) => class
            .get(usize::from(*n))
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        Ty::MVar(n) => method
            .get(usize::from(*n))
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        Ty::GenericInst {
            def,
            value_type,
            args,
        } => Ty::GenericInst {
            def: *def,
            value_type: *value_type,
            args: args.iter().map(|a| subst(a, class, method)).collect(),
        },
        Ty::SzArray(inner) => Ty::SzArray(Box::new(subst(inner, class, method))),
        Ty::Array(inner, rank) => Ty::Array(Box::new(subst(inner, class, method)), *rank),
        Ty::Ptr(inner) => Ty::Ptr(Box::new(subst(inner, class, method))),
        other => other.clone(),
    }
}

fn align_to(n: u32, align: u32) -> u32 {
    n.div_ceil(align.max(1)) * align.max(1)
}

impl<'a> Layouts<'a> {
    pub fn new(metadata: &'a Metadata<'a>, registration: &'a Registration<'a>) -> Self {
        let mut primitives = HashMap::default();
        for t in 0..metadata.type_count() {
            if let Some(d) = metadata.type_def(t)
                && let Ty::Primitive(k) = registration.ty(d.byval_type)
            {
                primitives.entry(k).or_insert(t);
            }
        }
        Self {
            metadata,
            registration,
            cache: RefCell::new(HashMap::default()),
            primitives,
        }
    }

    /// The definition and type arguments of a class or value type. A
    /// generic definition used as itself has its own parameters.
    fn parts(&self, ty: &Ty) -> Option<(u32, Vec<Ty>)> {
        match ty {
            Ty::Def { def, .. } => {
                let d = self.metadata.type_def(*def)?;
                let count = if d.generic_container == NONE {
                    0
                } else {
                    self.metadata
                        .generic_container(d.generic_container)
                        .map_or(0, |c| c.count)
                };
                Some((*def, (0..count).map(|n| Ty::Var(n as u16)).collect()))
            }
            Ty::GenericInst { def, args, .. } => Some((*def, args.clone())),
            Ty::Primitive(k) => Some((*self.primitives.get(k)?, Vec::new())),
            _ => None,
        }
    }

    /// The definition of a class or value type.
    pub fn def_of(&self, ty: &Ty) -> Option<u32> {
        match ty {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => Some(*def),
            Ty::Primitive(k) => self.primitives.get(k).copied(),
            _ => None,
        }
    }

    /// The base type of a class or value type, with its type arguments.
    pub fn parent(&self, ty: &Ty) -> Option<Ty> {
        let (def, args) = self.parts(ty)?;
        let d = self.metadata.type_def(def)?;
        if d.parent == NONE {
            return None;
        }
        Some(subst(&self.registration.ty(d.parent), &args, &[]))
    }

    /// Pointer width in bytes (4 on 32-bit, 8 on 64-bit).
    pub fn ptr_size(&self) -> u32 {
        if self.registration.is_32bit() { 4 } else { 8 }
    }

    /// Size of an `Il2CppObject` header (`klass` + `monitor`): 8 on 32-bit, 16 on 64-bit.
    pub fn header_size(&self) -> u32 {
        2 * self.ptr_size()
    }

    /// The (size, alignment) of a value of type `ty` kept in a field, an
    /// array element or a local: a reference for a class.
    pub fn size_align(&self, ty: &Ty) -> Option<(u32, u32)> {
        let p = self.ptr_size();
        Some(match ty {
            Ty::Primitive(kind::BOOLEAN | kind::I1 | kind::U1) => (1, 1),
            Ty::Primitive(kind::CHAR | kind::I2 | kind::U2) => (2, 2),
            Ty::Primitive(kind::I4 | kind::U4 | kind::R4) => (4, 4),
            Ty::Primitive(kind::I8 | kind::U8 | kind::R8) => (8, 8),
            Ty::Primitive(kind::TYPEDBYREF | kind::VOID) | Ty::Unknown => return None,
            Ty::Primitive(_) | Ty::Ptr(_) | Ty::FnPtr | Ty::SzArray(_) | Ty::Array(..) => (p, p),
            // A parameter left open stands for a reference.
            Ty::Var(_) | Ty::MVar(_) => (p, p),
            Ty::Def {
                value_type: false, ..
            }
            | Ty::GenericInst {
                value_type: false, ..
            } => (p, p),
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } if self.metadata.type_def(*def)?.is_enum() => {
                let d = self.metadata.type_def(*def)?;
                self.size_align(&self.registration.ty(d.element_type))?
            }
            _ => {
                let l = self.of(ty)?;
                (l.size, l.align)
            }
        })
    }

    /// The layout of a class or value type, or None when it is not known
    /// (an explicit layout of a generic type, a field of unknown size).
    pub fn of(&self, ty: &Ty) -> Option<Rc<Layout>> {
        let key = match ty {
            Ty::Def { def, value_type } => Ty::Def {
                def: *def,
                value_type: *value_type,
            },
            Ty::GenericInst { .. } => ty.clone(),
            Ty::Primitive(k) => Ty::Def {
                def: *self.primitives.get(k)?,
                value_type: false,
            },
            _ => return None,
        };
        if let Some(known) = self.cache.borrow().get(&key) {
            return known.clone();
        }
        // A type that contains itself (through a broken registration)
        // stops here.
        self.cache.borrow_mut().insert(key.clone(), None);
        let made = self.make(&key).map(Rc::new);
        self.cache.borrow_mut().insert(key, made.clone());
        made
    }

    fn make(&self, ty: &Ty) -> Option<Layout> {
        let (def, args) = self.parts(ty)?;
        let d = self.metadata.type_def(def)?;
        let instance: Vec<(u32, Ty)> = (0..u32::from(d.field_count))
            .filter_map(|i| {
                let f = self.metadata.field(d.field_start + i)?;
                let use_ = self.registration.type_use(f.type_index);
                (use_.attrs & 0x10 == 0).then(|| (i, subst(&use_.ty, &args, &[])))
            })
            .collect();
        if args.is_empty() {
            return self.registered(ty, def, instance);
        }
        // Explicit layouts give offsets the registration keeps only for
        // the definition.
        if d.flags & 0x18 == 0x10 {
            return None;
        }
        self.lay_out(ty, def, instance)
    }

    /// Where the runtime puts fields `instance` of type `ty` (of
    /// definition `def`).
    fn lay_out(&self, ty: &Ty, def: u32, instance: Vec<(u32, Ty)>) -> Option<Layout> {
        let d = self.metadata.type_def(def)?;
        let value_type = d.is_value_type();
        let (mut actual, mut align) = self.start(ty, value_type)?;
        let packing = d.packing().filter(|&p| p != 0).map(u32::from);
        let mut fields = Vec::new();
        for (i, fty) in instance {
            let (size, natural) = self.size_align(&fty)?;
            if natural == 0 {
                return None;
            }
            let a = packing.map_or(natural, |p| natural.min(p));
            let offset = align_to(actual, a);
            fields.push((i, offset, fty));
            actual = offset + size.max(1);
            align = align.max(a);
        }
        let header = self.header_size();
        let size = if value_type {
            if fields.is_empty() {
                1
            } else {
                align_to(actual, align) - header
            }
        } else {
            align_to(actual, align)
        };
        Some(Layout {
            size,
            actual,
            align,
            fields,
        })
    }

    /// Where the fields of a type start, and the alignment its base type
    /// sets.
    fn start(&self, ty: &Ty, value_type: bool) -> Option<(u32, u32)> {
        let header = self.header_size();
        if value_type {
            return Some((header, 1));
        }
        match self.parent(ty) {
            Some(p) => {
                let base = self.of(&p)?;
                (base.align != 0).then_some((base.actual, base.align))
            }
            None => Some((header, self.ptr_size())),
        }
    }

    /// The layout the registration has for a type definition.
    fn registered(&self, ty: &Ty, def: u32, instance: Vec<(u32, Ty)>) -> Option<Layout> {
        let header = self.header_size();
        let d = self.metadata.type_def(def)?;
        let (instance_size, ..) = self.registration.type_size(def)?;
        let value_type = d.is_value_type();
        // How explicit layouts align is not worked out here: types laid
        // out after one are not either.
        let (mut actual, mut align, mut exact) = match self.start(ty, value_type) {
            Some((actual, align)) => (actual, align, d.flags & 0x18 != 0x10),
            None => (header, 0, false),
        };
        let packing = d.packing().filter(|&p| p != 0).map(u32::from);
        let mut fields = Vec::new();
        for (i, fty) in instance {
            let offset = u32::try_from(self.registration.field_offset(def, i)?).ok()?;
            match self.size_align(&fty) {
                Some((size, natural)) if natural != 0 => {
                    actual = actual.max(offset + size.max(1));
                    align = align.max(packing.map_or(natural, |p| natural.min(p)));
                }
                _ => exact = false,
            }
            fields.push((i, offset, fty));
        }
        if !exact {
            align = 0;
        }
        let size = if value_type {
            instance_size.checked_sub(header)?
        } else {
            instance_size
        };
        Some(Layout {
            size,
            actual,
            align,
            fields,
        })
    }

    /// Lays out a type definition the way generic instances are, without
    /// the registration's offsets: for checking this against them.
    pub fn computed(&self, def: u32) -> Option<Layout> {
        let d = self.metadata.type_def(def)?;
        if d.generic_container != NONE || d.flags & 0x18 == 0x10 {
            return None;
        }
        let ty = self.registration.ty(d.byval_type);
        let instance: Vec<(u32, Ty)> = (0..u32::from(d.field_count))
            .filter_map(|i| {
                let f = self.metadata.field(d.field_start + i)?;
                let use_ = self.registration.type_use(f.type_index);
                (use_.attrs & 0x10 == 0).then_some((i, use_.ty))
            })
            .collect();
        self.lay_out(&ty, def, instance)
    }
}
