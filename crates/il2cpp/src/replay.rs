//! Bodies lifted with one emitter, written with another. A body names types
//! and members by the tokens of the module it was lifted for; what it asked
//! that module's emitter for is recorded, so that asking another emitter of
//! the same assembly the same things, in the same order, gives the module
//! and the tokens it would have had if it had been lifted there.

use crate::assemblies::Emitter;
use crate::registration::Ty;
use fathom_cil::det::HashMap;
use fathom_cil::opcodes::{Operand, decode};
use fathom_cil::sig::TypeSig;
use fathom_cil::write::{Body, Clause};
use fathom_cil::{TableId, Token};

/// Something lifted code asked its emitter for, and what it got.
#[derive(Clone, Debug)]
pub enum Request {
    Type(Ty, Token),
    Sig(Ty, TypeSig),
    Method(u32, Option<Token>, Token),
    Field(u32, u32, Option<Token>, Token),
    MethodSpec(Token, Vec<Ty>, Token),
    Text(String, Token),
    Locals(Vec<TypeSig>, Token),
    WidenType(Ty),
    WidenMethod(u32),
    WidenField(u32),
    Writable(u32),
}

/// A lifted body and what it asked for on the way.
#[derive(Clone, Debug)]
pub struct Recorded {
    pub requests: Vec<Request>,
    pub body: Body,
}

/// The new token of each one recorded.
#[derive(Default)]
struct Tokens(HashMap<Token, Token>);

impl Tokens {
    fn learn(&mut self, old: Token, new: Token) {
        self.0.insert(old, new);
    }

    /// The tokens in one signature read from two emitters.
    fn learn_sig(&mut self, old: &TypeSig, new: &TypeSig) {
        match (old, new) {
            (TypeSig::Type(_, a), TypeSig::Type(_, b)) => self.learn(*a, *b),
            (TypeSig::GenericInst(a, x), TypeSig::GenericInst(b, y)) => {
                self.learn_sig(a, b);
                for (a, b) in x.iter().zip(y) {
                    self.learn_sig(a, b);
                }
            }
            (TypeSig::Ptr(a), TypeSig::Ptr(b))
            | (TypeSig::ByRef(a), TypeSig::ByRef(b))
            | (TypeSig::SzArray(a), TypeSig::SzArray(b))
            | (TypeSig::Array(a, _), TypeSig::Array(b, _))
            | (TypeSig::Pinned(a), TypeSig::Pinned(b)) => self.learn_sig(a, b),
            _ => {}
        }
    }

    fn get(&self, old: Token) -> Option<Token> {
        if let Some(&new) = self.0.get(&old) {
            return Some(new);
        }
        // Definitions are the same rows in every module of the assembly.
        matches!(
            old.table_id(),
            Some(TableId::TypeDef | TableId::MethodDef | TableId::Field)
        )
        .then_some(old)
    }

    fn sig(&self, old: &TypeSig) -> Option<TypeSig> {
        let boxed = |s: &TypeSig| Some(Box::new(self.sig(s)?));
        Some(match old {
            TypeSig::Primitive(_) | TypeSig::Var(_) | TypeSig::MVar(_) => old.clone(),
            TypeSig::Type(k, t) => TypeSig::Type(*k, self.get(*t)?),
            TypeSig::GenericInst(g, args) => TypeSig::GenericInst(
                boxed(g)?,
                args.iter().map(|a| self.sig(a)).collect::<Option<_>>()?,
            ),
            TypeSig::Ptr(s) => TypeSig::Ptr(boxed(s)?),
            TypeSig::ByRef(s) => TypeSig::ByRef(boxed(s)?),
            TypeSig::SzArray(s) => TypeSig::SzArray(boxed(s)?),
            TypeSig::Array(s, shape) => TypeSig::Array(boxed(s)?, shape.clone()),
            TypeSig::Pinned(s) => TypeSig::Pinned(boxed(s)?),
            TypeSig::FnPtr(_) | TypeSig::Modified { .. } => return None,
        })
    }
}

impl Recorded {
    /// The body in `e`'s tokens. `None` when something in it was not
    /// recorded: it has to be lifted there.
    pub fn replay(self, e: &mut Emitter) -> Option<Body> {
        let mut tokens = Tokens::default();
        let parent = |tokens: &Tokens, p: Option<Token>| match p {
            Some(p) => tokens.get(p).map(Some),
            None => Some(None),
        };
        for request in self.requests {
            match request {
                Request::Type(ty, old) => {
                    let new = e.type_def_or_ref(&ty);
                    tokens.learn(old, new);
                }
                Request::Sig(ty, old) => {
                    let new = e.sig(&ty);
                    tokens.learn_sig(&old, &new);
                }
                Request::Method(m, p, old) => {
                    let p = parent(&tokens, p)?;
                    let new = e.method_ref(m, p);
                    tokens.learn(old, new);
                }
                Request::Field(owner, f, p, old) => {
                    let p = parent(&tokens, p)?;
                    let new = e.field_ref(owner, f, p);
                    tokens.learn(old, new);
                }
                Request::MethodSpec(method, args, old) => {
                    let method = tokens.get(method)?;
                    let new = e.method_spec(method, &args);
                    tokens.learn(old, new);
                }
                Request::Text(text, old) => {
                    let new = e.user_string(&text);
                    tokens.learn(old, new);
                }
                Request::Locals(sigs, old) => {
                    let sigs: Option<Vec<_>> = sigs.iter().map(|s| tokens.sig(s)).collect();
                    let new = e.locals(&sigs?);
                    tokens.learn(old, new);
                }
                Request::WidenType(ty) => e.widen_type(&ty),
                Request::WidenMethod(rid) => e.widen_method(rid),
                Request::WidenField(rid) => e.widen_field(rid),
                Request::Writable(rid) => e.make_writable(rid),
            }
        }
        let mut body = self.body;
        for inst in decode(&body.code).ok()? {
            if let Operand::Token(old) = inst.operand {
                let new = tokens.get(old)?;
                let at = inst.offset as usize + if inst.opcode.value > 0xff { 2 } else { 1 };
                body.code
                    .get_mut(at..at + 4)?
                    .copy_from_slice(&new.0.to_le_bytes());
            }
        }
        if body.locals != 0 {
            body.locals = tokens.get(Token(body.locals))?.0;
        }
        for Clause {
            flags,
            class_or_filter,
            ..
        } in &mut body.clauses
        {
            if *flags == 0 && *class_or_filter != 0 {
                *class_or_filter = tokens.get(Token(*class_or_filter))?.0;
            }
        }
        Some(body)
    }
}
