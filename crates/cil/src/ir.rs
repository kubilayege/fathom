//! A typed control-flow graph for one method body.
//!
//! Evaluation-stack values become SSA values: each is defined once, by an
//! instruction or as a block parameter, and a value that is on the stack across
//! a branch reaches the target as an edge argument. Arguments and locals stay
//! mutable slots read and written by `LdArg`/`StLoc` and friends; promoting them
//! to SSA needs alias analysis and is a later pass.
//!
//! The first line of the module is the whole contract: this graph is a faithful
//! lifting of the IL. Nothing here is simplified, reordered or recognised.

use crate::sig::TypeSig;
use crate::tables::Token;
use std::fmt::{self, Write as _};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ValueId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RegionId(pub u32);

/// The evaluation stack categories of ECMA-335 III.1.1, plus `Unknown` for a
/// value whose category needs another assembly (an imported value type, a
/// generic parameter) or that merged incompatible categories.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StackKind {
    I4,
    I8,
    /// Native int, also unmanaged pointers and function pointers.
    I,
    /// Floating point; the exact width is in the type signature.
    F,
    /// An object reference.
    Ref,
    /// A managed pointer.
    ByRef,
    /// A value type instance.
    Value,
    Unknown,
}

impl StackKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::I4 => "i4",
            Self::I8 => "i8",
            Self::I => "i",
            Self::F => "f",
            Self::Ref => "ref",
            Self::ByRef => "byref",
            Self::Value => "value",
            Self::Unknown => "?",
        }
    }
}

/// A stack value's type: its category, and the exact signature when known.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ty {
    pub kind: StackKind,
    pub sig: Option<TypeSig>,
}

impl Ty {
    pub fn kind(kind: StackKind) -> Self {
        Self { kind, sig: None }
    }

    pub fn exact(kind: StackKind, sig: TypeSig) -> Self {
        Self {
            kind,
            sig: Some(sig),
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.sig {
            Some(sig) => write!(f, "{}:{}", self.kind.name(), sig),
            None => f.write_str(self.kind.name()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constant {
    I4(i32),
    I8(i64),
    /// IEEE bits of a float32.
    R4(u32),
    /// IEEE bits of a float64.
    R8(u64),
    Null,
    /// A `#US` string, by its `ldstr` token.
    String(Token),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    DivUn,
    Rem,
    RemUn,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    ShrUn,
    AddOvf,
    AddOvfUn,
    SubOvf,
    SubOvfUn,
    MulOvf,
    MulOvfUn,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareOp {
    Eq,
    Gt,
    GtUn,
    Lt,
    LtUn,
}

/// The target of a `conv` instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConvTarget {
    I1,
    I2,
    I4,
    I8,
    U1,
    U2,
    U4,
    U8,
    I,
    U,
    R4,
    R8,
    /// `conv.r.un`: an unsigned integer to floating point.
    RUn,
}

/// The element or pointee type of `ldind`, `stind`, `ldelem` and `stelem`
/// forms that encode it in the opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemType {
    I1,
    U1,
    I2,
    U2,
    I4,
    U4,
    I8,
    I,
    R4,
    R8,
    Ref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallKind {
    Call,
    CallVirt,
    NewObj,
}

/// Prefixes that modified an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Prefixes {
    pub volatile: bool,
    pub tail: bool,
    pub readonly: bool,
    pub unaligned: Option<u8>,
    pub constrained: Option<Token>,
    /// The `no.` flags: 1 type check, 2 range check, 4 null check.
    pub no: u8,
}

impl Prefixes {
    pub fn is_empty(&self) -> bool {
        *self == Self::default()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Const(Constant),
    LdArg(u16),
    LdArgA(u16),
    StArg(u16),
    LdLoc(u16),
    LdLocA(u16),
    StLoc(u16),
    Binary(BinaryOp),
    Unary(UnaryOp),
    Compare(CompareOp),
    Conv {
        to: ConvTarget,
        overflow: bool,
        unsigned: bool,
    },
    Call {
        kind: CallKind,
        method: Token,
    },
    /// `calli`: the last argument is the function pointer.
    CallIndirect {
        signature: Token,
    },
    LdFtn(Token),
    LdVirtFtn(Token),
    LdFld(Token),
    LdFldA(Token),
    StFld(Token),
    LdSFld(Token),
    LdSFldA(Token),
    StSFld(Token),
    LdInd(MemType),
    StInd(MemType),
    LdObj(Token),
    StObj(Token),
    CpObj(Token),
    InitObj(Token),
    NewArr(Token),
    LdLen,
    LdElem(MemType),
    LdElemAny(Token),
    LdElemA(Token),
    StElem(MemType),
    StElemAny(Token),
    Box(Token),
    Unbox(Token),
    UnboxAny(Token),
    CastClass(Token),
    IsInst(Token),
    LdToken(Token),
    SizeOf(Token),
    LocAlloc,
    MkRefAny(Token),
    RefAnyVal(Token),
    RefAnyType,
    CkFinite,
    ArgList,
    CpBlk,
    InitBlk,
    Break,
    /// `yield return` of its argument. The importer never creates it; a
    /// backend that rewrites an iterator's state machine into the method it
    /// came from puts it where the state machine returned a value.
    Yield,
    /// `await` of its argument, an awaitable value; the result is what the
    /// awaiter's `GetResult` returns. Like `Yield`, only a backend's rewrite
    /// of an async state machine puts it in.
    Await,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Inst {
    /// Offset of the instruction's first byte, after any prefixes.
    pub il_offset: u32,
    pub op: Op,
    pub args: Vec<ValueId>,
    pub result: Option<ValueId>,
    pub prefixes: Prefixes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Condition {
    /// `brtrue`: one operand.
    True,
    /// `brfalse`: one operand.
    False,
    Eq,
    NeUn,
    Ge,
    GeUn,
    Gt,
    GtUn,
    Le,
    LeUn,
    Lt,
    LtUn,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Edge {
    pub target: BlockId,
    /// One value per target block parameter: the stack, bottom first.
    pub args: Vec<ValueId>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Terminator {
    Jump(Edge),
    Branch {
        condition: Condition,
        operands: Vec<ValueId>,
        taken: Edge,
        fallthrough: Edge,
    },
    Switch {
        value: ValueId,
        targets: Vec<Edge>,
        default: Edge,
    },
    Return(Option<ValueId>),
    Throw(ValueId),
    Rethrow,
    /// `leave`: exits protected regions, running their finally handlers, and
    /// empties the stack.
    Leave(BlockId),
    EndFinally,
    EndFilter(ValueId),
    /// `jmp`: transfers to another method with the current arguments.
    Jmp(Token),
}

impl Terminator {
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Self::Jump(edge) => vec![edge.target],
            Self::Branch {
                taken, fallthrough, ..
            } => vec![taken.target, fallthrough.target],
            Self::Switch {
                targets, default, ..
            } => targets
                .iter()
                .chain(std::iter::once(default))
                .map(|e| e.target)
                .collect(),
            Self::Leave(target) => vec![*target],
            _ => Vec::new(),
        }
    }

    pub fn edges(&self) -> Vec<&Edge> {
        match self {
            Self::Jump(edge) => vec![edge],
            Self::Branch {
                taken, fallthrough, ..
            } => vec![taken, fallthrough],
            Self::Switch {
                targets, default, ..
            } => targets.iter().chain(std::iter::once(default)).collect(),
            _ => Vec::new(),
        }
    }

    pub fn operands(&self) -> Vec<ValueId> {
        match self {
            Self::Branch { operands, .. } => operands.clone(),
            Self::Switch { value, .. } | Self::Throw(value) | Self::EndFilter(value) => {
                vec![*value]
            }
            Self::Return(value) => value.iter().copied().collect(),
            _ => Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    /// A protected range; `clauses` lists the handlers guarding it.
    Try,
    Catch,
    Filter,
    /// The handler that runs when a filter accepts.
    FilterHandler,
    Finally,
    Fault,
    /// The blocks a store to a pinned local keeps pinned. The importer never
    /// creates these; a backend may add them to write `fixed` statements.
    Pinned,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Region {
    pub kind: RegionKind,
    pub start: u32,
    pub end: u32,
    pub parent: Option<RegionId>,
    /// For a try region: the indices of its clauses in the method body.
    pub clauses: Vec<usize>,
    /// For a catch region: the caught type.
    pub catch_type: Option<Token>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub il_start: u32,
    pub il_end: u32,
    /// The innermost region containing the block.
    pub region: Option<RegionId>,
    /// The stack on entry, bottom first.
    pub params: Vec<ValueId>,
    pub insts: Vec<Inst>,
    pub terminator: Terminator,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueDef {
    Param { block: BlockId, index: u32 },
    Inst { block: BlockId, index: u32 },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Value {
    pub ty: Ty,
    pub def: ValueDef,
}

/// Something worth knowing about the IL that did not stop the import.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub il_offset: u32,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub method: Token,
    pub args: Vec<Ty>,
    pub locals: Vec<Ty>,
    pub init_locals: bool,
    pub ret: Option<Ty>,
    /// The first block is the entry.
    pub blocks: Vec<Block>,
    pub values: Vec<Value>,
    pub regions: Vec<Region>,
    /// The deepest the evaluation stack gets.
    pub max_stack: usize,
    /// Bytes of IL no path reaches; they are left out of the graph.
    pub unreachable_bytes: u32,
    pub diagnostics: Vec<Diagnostic>,
}

impl Function {
    pub fn value(&self, id: ValueId) -> &Value {
        &self.values[id.0 as usize]
    }

    pub fn block(&self, id: BlockId) -> &Block {
        &self.blocks[id.0 as usize]
    }

    /// Checks the graph's structural invariants: every operand is defined
    /// earlier in its block or is one of the block's parameters, every edge
    /// passes one argument per target parameter, and definitions agree with
    /// the value table.
    pub fn verify(&self) -> Result<(), String> {
        for (b, block) in self.blocks.iter().enumerate() {
            let here = BlockId(b as u32);
            let mut available: std::collections::HashSet<ValueId> = Default::default();
            for (index, &param) in block.params.iter().enumerate() {
                if self.value(param).def
                    != (ValueDef::Param {
                        block: here,
                        index: index as u32,
                    })
                {
                    return Err(format!(
                        "b{b} parameter {index} is v{} with a different definition",
                        param.0
                    ));
                }
                available.insert(param);
            }
            for (index, inst) in block.insts.iter().enumerate() {
                for arg in &inst.args {
                    if !available.contains(arg) {
                        return Err(format!(
                            "b{b} instruction {index} uses v{} before it is defined",
                            arg.0
                        ));
                    }
                }
                if let Some(result) = inst.result {
                    if self.value(result).def
                        != (ValueDef::Inst {
                            block: here,
                            index: index as u32,
                        })
                    {
                        return Err(format!(
                            "b{b} instruction {index} result v{} is defined elsewhere",
                            result.0
                        ));
                    }
                    available.insert(result);
                }
            }
            for operand in block.terminator.operands() {
                if !available.contains(&operand) {
                    return Err(format!("b{b} terminator uses undefined v{}", operand.0));
                }
            }
            for edge in block.terminator.edges() {
                let Some(target) = self.blocks.get(edge.target.0 as usize) else {
                    return Err(format!("b{b} branches to missing b{}", edge.target.0));
                };
                if edge.args.len() != target.params.len() {
                    return Err(format!(
                        "b{b} passes {} values to b{} which takes {}",
                        edge.args.len(),
                        edge.target.0,
                        target.params.len()
                    ));
                }
                for arg in &edge.args {
                    if !available.contains(arg) {
                        return Err(format!(
                            "b{b} passes undefined v{} to b{}",
                            arg.0, edge.target.0
                        ));
                    }
                }
            }
            if let Terminator::Leave(target) = block.terminator
                && self
                    .blocks
                    .get(target.0 as usize)
                    .is_none_or(|t| !t.params.is_empty())
            {
                return Err(format!(
                    "b{b} leaves to b{} which is missing or takes values",
                    target.0
                ));
            }
        }
        Ok(())
    }

    /// A deterministic text form, for tests and debugging.
    pub fn display(&self) -> String {
        let mut out = String::new();
        let list = |tys: &[Ty]| {
            tys.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        };
        writeln!(out, "function {:#010x}", self.method.0).ok();
        writeln!(out, "  args ({})", list(&self.args)).ok();
        writeln!(
            out,
            "  locals ({}){}",
            list(&self.locals),
            if self.init_locals { " init" } else { "" }
        )
        .ok();
        if let Some(ret) = &self.ret {
            writeln!(out, "  returns {ret}").ok();
        }
        for (index, region) in self.regions.iter().enumerate() {
            write!(
                out,
                "  r{index} {:?} IL_{:04x}..IL_{:04x}",
                region.kind, region.start, region.end
            )
            .ok();
            if let Some(parent) = region.parent {
                write!(out, " in r{}", parent.0).ok();
            }
            if let Some(catch) = region.catch_type {
                write!(out, " catch {:#010x}", catch.0).ok();
            }
            out.push('\n');
        }
        for (b, block) in self.blocks.iter().enumerate() {
            write!(
                out,
                "b{b} IL_{:04x}..IL_{:04x}",
                block.il_start, block.il_end
            )
            .ok();
            if let Some(region) = block.region {
                write!(out, " r{}", region.0).ok();
            }
            if !block.params.is_empty() {
                let params = block
                    .params
                    .iter()
                    .map(|p| format!("v{}: {}", p.0, self.value(*p).ty))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(out, " ({params})").ok();
            }
            out.push('\n');
            for inst in &block.insts {
                out.push_str("  ");
                if let Some(result) = inst.result {
                    write!(out, "v{} = ", result.0).ok();
                }
                write!(out, "{}", op_name(&inst.op)).ok();
                for arg in &inst.args {
                    write!(out, " v{}", arg.0).ok();
                }
                if !inst.prefixes.is_empty() {
                    write!(out, " {:?}", inst.prefixes).ok();
                }
                if let Some(result) = inst.result {
                    write!(out, " : {}", self.value(result).ty).ok();
                }
                out.push('\n');
            }
            writeln!(out, "  {}", terminator_text(&block.terminator)).ok();
        }
        for diagnostic in &self.diagnostics {
            writeln!(
                out,
                "  note IL_{:04x}: {}",
                diagnostic.il_offset, diagnostic.message
            )
            .ok();
        }
        out
    }
}

fn op_name(op: &Op) -> String {
    match op {
        Op::Const(Constant::I4(v)) => format!("const.i4 {v}"),
        Op::Const(Constant::I8(v)) => format!("const.i8 {v}"),
        Op::Const(Constant::R4(v)) => format!("const.r4 {}", f32::from_bits(*v)),
        Op::Const(Constant::R8(v)) => format!("const.r8 {}", f64::from_bits(*v)),
        Op::Const(Constant::Null) => "const.null".into(),
        Op::Const(Constant::String(t)) => format!("const.str {:#010x}", t.0),
        other => {
            let text = format!("{other:?}");
            text.replace("Token(", "(")
        }
    }
}

fn edge_text(edge: &Edge) -> String {
    let args = edge
        .args
        .iter()
        .map(|a| format!("v{}", a.0))
        .collect::<Vec<_>>()
        .join(", ");
    format!("b{}({args})", edge.target.0)
}

fn terminator_text(terminator: &Terminator) -> String {
    match terminator {
        Terminator::Jump(edge) => format!("jump {}", edge_text(edge)),
        Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } => {
            let operands = operands
                .iter()
                .map(|v| format!("v{}", v.0))
                .collect::<Vec<_>>()
                .join(" ");
            format!(
                "branch {condition:?} {operands} -> {} else {}",
                edge_text(taken),
                edge_text(fallthrough)
            )
        }
        Terminator::Switch {
            value,
            targets,
            default,
        } => {
            let targets = targets.iter().map(edge_text).collect::<Vec<_>>().join(", ");
            format!(
                "switch v{} [{targets}] else {}",
                value.0,
                edge_text(default)
            )
        }
        Terminator::Return(Some(value)) => format!("return v{}", value.0),
        Terminator::Return(None) => "return".into(),
        Terminator::Throw(value) => format!("throw v{}", value.0),
        Terminator::Rethrow => "rethrow".into(),
        Terminator::Leave(target) => format!("leave b{}", target.0),
        Terminator::EndFinally => "endfinally".into(),
        Terminator::EndFilter(value) => format!("endfilter v{}", value.0),
        Terminator::Jmp(token) => format!("jmp {:#010x}", token.0),
    }
}
