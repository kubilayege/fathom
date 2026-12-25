//! Method bodies: one typed graph to C# statements.
//!
//! This first form is correct before it is pretty. Every block becomes a
//! labelled run of statements ending in `goto`, `return` or `throw`;
//! exception regions become real `try`/`catch`/`finally` statements; a stack
//! value is inlined into its single consumer only when the instructions that
//! computed it are exactly the ones before that consumer, so C#'s left-to-right
//! evaluation reproduces the IL order; anything else goes through a temporary.
//! Constructs this does not support make the whole method unsupported rather
//! than approximate.

use crate::names::{Generics, TypeNamer, ident, string_literal};
use crate::structure::{self, Analysis, Graph, Stmt};
use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;
use fathom_cil::sig::{self, MethodSig, Primitive, TypeKind, TypeSig, header};
use fathom_cil::tables::*;
use fathom_cil::universe::{MemberDef, MemberTarget, MethodDefId, ModuleId, TypeDefId};
use fathom_cil::{TableId, Universe};

/// Why a body could not be written.
pub type Unsupported = String;

macro_rules! unsupported {
    ($($arg:tt)*) => { return Err(format!($($arg)*)) };
}

/// What the body translation needs to know about the method.
#[derive(Clone)]
pub struct MethodContext {
    pub universe_module: ModuleId,
    pub method: MethodDefId,
    pub declaring: TypeDefId,
    /// Argument names by IL index, `this` first for instance methods.
    pub arg_names: Vec<String>,
    /// Argument types by IL index; `this` of a struct is `ref`.
    pub arg_sigs: Vec<TypeSig>,
    /// For each IL argument: `ref`, `out`, `in` or empty.
    pub arg_modes: Vec<&'static str>,
    pub ret: TypeSig,
    pub generics: Generics,
    pub is_instance_ctor: bool,
    pub is_value_type: bool,
    /// For an iterator written with `yield`: the type it yields.
    pub yield_type: Option<TypeSig>,
    /// For an async method written with `await`: the type it returns, if
    /// it returns a value (`T` of `Task<T>`).
    pub async_result: Option<Option<TypeSig>>,
}

/// A translated body.
pub struct Translated {
    pub text: String,
    /// Regions left in the goto form because their graph is irreducible.
    pub goto_regions: usize,
    /// `: base(...)` or `: this(...)` for a constructor.
    pub initializer: Option<String>,
    /// Own fields set before the base constructor call, with their values:
    /// field initializers in C#.
    pub field_initializers: Vec<(String, String)>,
    /// Fields of closure classes the body reads or writes, by class.
    pub closure_fields: crate::closures::Fields,
    /// The field initializers read the constructor's parameters.
    pub fields_read_parameters: bool,
}

#[derive(Clone, Debug)]
struct Expr {
    text: String,
    /// The C# static type; `None` for the `null` literal or when unknown.
    ty: Option<TypeSig>,
    /// The text denotes a variable the value is the address of.
    byref: bool,
    /// The text mentions a local, temporary or stack variable.
    uses_locals: bool,
    /// Top-level `==`/`!=` whose negation is guaranteed equivalent to flipping
    /// the operator (built-in non-float/reference/bool/enum/int equality or a
    /// known complementary BCL/Unity equality pair).
    flippable_eq: bool,
}

impl Expr {
    fn new(text: impl Into<String>, ty: Option<TypeSig>) -> Self {
        Self {
            text: text.into(),
            ty,
            byref: false,
            uses_locals: false,
            flippable_eq: false,
        }
    }

    fn local(text: impl Into<String>, ty: Option<TypeSig>) -> Self {
        Self {
            uses_locals: true,
            ..Self::new(text, ty)
        }
    }

    fn reference(mut self) -> Self {
        self.byref = true;
        self
    }
}

fn int() -> TypeSig {
    TypeSig::Primitive(Primitive::I4)
}

fn prim(p: Primitive) -> TypeSig {
    TypeSig::Primitive(p)
}

/// Whether `name` (a primitive's IL name) is a number C# converts
/// implicitly to or from another.
fn numeric(name: &str) -> bool {
    matches!(
        name,
        "char" | "i1" | "u1" | "i2" | "u2" | "i4" | "u4" | "i8" | "u8" | "r4" | "r8" | "i" | "u"
    )
}

fn unmodified(sig: &TypeSig) -> &TypeSig {
    match sig {
        TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => unmodified(ty),
        other => other,
    }
}

/// `new ty(args)`; a native integer's constructor is a cast in C#.
fn creation(ty: &str, args: &[String]) -> String {
    match ty {
        "nint" | "nuint" => format!("({ty})({})", args.join(", ")),
        _ => format!("new {ty}({})", args.join(", ")),
    }
}

fn paren(text: &str) -> String {
    let simple = text
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == ':' || c == '@');
    if simple || structure::wrapped(text) {
        text.to_string()
    } else {
        format!("({text})")
    }
}

/// The value of an integer literal (`5`, `(-5)`, `5L`, `5u`), if `text`
/// is one.
fn integer_literal(text: &str) -> Option<i128> {
    let text = structure::strip_parens(text);
    let digits = text.trim_end_matches(['L', 'U', 'u', 'l']);
    if digits.is_empty() || digits.starts_with('+') {
        return None;
    }
    digits.parse::<i128>().ok()
}

/// The negation of a bool expression: the operand of a `!`, a safe
/// complementary equality (`==` <-> `!=` on non-float built-in comparisons or
/// known complementary BCL/Unity operators) flipped, or `!` and the expression.
/// Returns `(text, flippable_eq)`.
fn not(expr: &Expr) -> (String, bool) {
    let text = &expr.text;
    if let Some(inner) = structure::unwrap_negation(text) {
        return (paren(inner), false);
    }
    if expr.flippable_eq || structure::strip_parens(text).starts_with("(object)(") {
        let flipped = structure::negate(text);
        if !flipped.starts_with('!') {
            return (paren(&flipped), true);
        }
    }
    let out = if is_postfix(text) || structure::wrapped(text) {
        format!("!{text}")
    } else {
        format!("!({text})")
    };
    (out, false)
}

/// Whether an expression is a name, member access, call or index chain,
/// which binds tighter than a prefix operator: its spaces are all inside
/// brackets.
fn is_postfix(text: &str) -> bool {
    if !text.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '@') {
        return false;
    }
    let mut depth = 0i32;
    let mut quoted = false;
    let mut previous = ' ';
    for c in text.chars() {
        if quoted {
            if c == '"' && previous != '\\' {
                quoted = false;
            }
        } else {
            match c {
                '"' => quoted = true,
                '(' | '[' | '<' => depth += 1,
                ')' | ']' | '>' => depth -= 1,
                ' ' if depth == 0 => return false,
                _ => {}
            }
        }
        previous = c;
    }
    depth == 0 && !quoted
}

/// Where `name` can be declared in `text` as an `out` variable: its first
/// mention is an `out` argument the expression always evaluates.
fn out_declaration(text: &str, name: &str) -> Option<usize> {
    let at = *crate::ctor::occurrences(text, name).first()?;
    let before = &text[..at];
    let argument = before
        .strip_suffix("out ")
        .is_some_and(|b| !b.ends_with(|c: char| c.is_alphanumeric() || c == '_'));
    let conditional = ["&&", "||", "?", "=>"].iter().any(|op| before.contains(op));
    // `out l0.field` passes a field, not the variable.
    let whole = !text[at + name.len()..].starts_with(['.', '[']);
    (argument && whole && !conditional).then_some(at)
}

/// `number` as a literal of primitive type `ty` (keeping the type: `1u`,
/// `((byte)1)`), when the type holds it.
fn typed_literal(ty: &str, number: i128) -> Option<String> {
    let (low, high): (i128, i128) = match ty {
        "sbyte" => (i8::MIN.into(), i8::MAX.into()),
        "byte" => (0, u8::MAX.into()),
        "short" => (i16::MIN.into(), i16::MAX.into()),
        "ushort" => (0, u16::MAX.into()),
        "char" => (0, u16::MAX.into()),
        "int" => (i32::MIN.into(), i32::MAX.into()),
        "uint" => (0, u32::MAX.into()),
        "long" => (i64::MIN.into(), i64::MAX.into()),
        "ulong" => (0, u64::MAX.into()),
        "nint" => (i32::MIN.into(), i32::MAX.into()),
        "nuint" => (0, u32::MAX.into()),
        _ => return None,
    };
    if !(low..=high).contains(&number) {
        return None;
    }
    if ty == "char"
        && let Some(literal) = crate::names::char_literal(number as u16)
    {
        return Some(literal);
    }
    let text = match ty {
        "int" => format!("{number}"),
        "uint" => format!("{number}u"),
        "long" => format!("{number}L"),
        "ulong" => format!("{number}UL"),
        _ => {
            return Some(format!(
                "(({ty}){})",
                if number < 0 {
                    format!("({number})")
                } else {
                    number.to_string()
                }
            ));
        }
    };
    Some(if number < 0 {
        format!("({text})")
    } else {
        text
    })
}

/// Which blocks run: those the entry or a handler's first block reaches.
fn reachable_blocks(function: &Function) -> Vec<bool> {
    let mut reached = vec![false; function.blocks.len()];
    let mut work = vec![0usize];
    for region in &function.regions {
        if region.kind != RegionKind::Try
            && region.kind != RegionKind::Pinned
            && let Some(first) = function
                .blocks
                .iter()
                .position(|b| b.il_start == region.start)
        {
            work.push(first);
        }
    }
    while let Some(index) = work.pop() {
        if index >= reached.len() || reached[index] {
            continue;
        }
        reached[index] = true;
        for successor in function.blocks[index].terminator.successors() {
            work.push(successor.0 as usize);
        }
    }
    reached
}

/// Finds the statement starting with `prefix` (`l3 = `), or the first one
/// passing the variable as an always evaluated `out` argument; when every
/// one of the variable's `total` mentions follows it in its block, makes it
/// a declaration of type `ty`.
fn declare_at(stmts: &mut [Stmt], prefix: &str, ty: &str, total: usize) -> bool {
    let name = prefix.trim_end_matches(" = ");
    for k in 0..stmts.len() {
        let header = match &stmts[k] {
            Stmt::Line(line) => Some(line.as_str()),
            Stmt::If { cond, .. } => Some(cond.as_str()),
            _ => None,
        };
        let assignment =
            matches!(&stmts[k], Stmt::Line(line) if line.trim_start().starts_with(prefix));
        let out = header.and_then(|h| out_declaration(h, name));
        if assignment || out.is_some() {
            // The value cannot read the variable it initializes.
            if assignment
                && let Stmt::Line(line) = &stmts[k]
                && crate::ctor::occurrences(line, name).len() != 1
            {
                return false;
            }
            let mut rest = Vec::new();
            structure::print(&stmts[k..], 0, &mut rest);
            if crate::ctor::occurrences(&rest.join("\n"), name).len() != total {
                return false;
            }
            // A goto to a label in the scope from before the declaration
            // would pass it. Labels elsewhere cannot: C# jumps only out of
            // blocks, and one before the declaration makes a backward jump
            // run it again. Labels print as `L: ;`.
            let label = |l: &String| {
                let t = l.trim();
                t.strip_suffix(": ;")
                    .or_else(|| t.strip_suffix(':'))
                    .filter(|w| {
                        *w != "default"
                            && !w.is_empty()
                            && w.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    })
                    .map(str::to_string)
            };
            // Such a jump leaves the variable unassigned for C# when its
            // first mention after the label reads it.
            let mut before = Vec::new();
            structure::print(&stmts[..k], 0, &mut before);
            let before = before.join("\n");
            let assigns = |line: &str| {
                line.trim_start()
                    .strip_prefix(prefix)
                    .is_some_and(|value| crate::ctor::occurrences(value, name).is_empty())
            };
            let passes = rest.iter().enumerate().any(|(i, l)| {
                label(l).is_some_and(|l| before.contains(&format!("goto {l};")))
                    && rest[i + 1..]
                        .iter()
                        .position(|m| !crate::ctor::occurrences(m, name).is_empty())
                        .is_some_and(|m| {
                            let m = i + 1 + m;
                            // An assignment a further jump goes around does
                            // not count.
                            !assigns(&rest[m])
                                || rest[i + 1..m].iter().any(|g| {
                                    g.split("goto ").nth(1).is_some_and(|g| {
                                        let to = g.trim_end().trim_end_matches(';');
                                        rest[m..].iter().any(|l| label(l).as_deref() == Some(to))
                                    })
                                })
                        })
            });
            if passes {
                return false;
            }
            match (&mut stmts[k], out) {
                (Stmt::Line(line), None) => *line = format!("{ty} {}", line.trim_start()),
                (Stmt::Line(text) | Stmt::If { cond: text, .. }, Some(at)) => {
                    text.insert_str(at, &format!("{ty} "));
                }
                _ => unreachable!("a line or an if"),
            }
            return true;
        }
        // `using (x = X)` declares x for the statement alone, which cannot
        // write it or take its address.
        if let Stmt::Try { head, .. } = &stmts[k]
            && let Some(value) = head.strip_prefix(&format!("using ({prefix}"))
        {
            let mut own = Vec::new();
            structure::print(&stmts[k..=k], 0, &mut own);
            let own = own.join("\n");
            let mentions = crate::ctor::occurrences(&own, name);
            let escapes = mentions.iter().any(|&at| {
                let before = own[..at].trim_end();
                before.ends_with("ref") || before.ends_with("out") || before.ends_with('&')
            });
            if mentions.len() != total || crate::ctor::occurrences(head, name).len() != 1 || escapes
            {
                return false;
            }
            let value = value.to_string();
            if let Stmt::Try { head, .. } = &mut stmts[k] {
                *head = format!("using ({ty} {name} = {value}");
            }
            return true;
        }
        let found = match &mut stmts[k] {
            Stmt::If {
                then, otherwise, ..
            } => declare_at(then, prefix, ty, total) || declare_at(otherwise, prefix, ty, total),
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                declare_at(body, prefix, ty, total)
            }
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .any(|(_, b)| declare_at(b, prefix, ty, total)),
            Stmt::Try { body, handlers, .. } => {
                declare_at(body, prefix, ty, total)
                    || handlers
                        .iter_mut()
                        .any(|(_, b)| declare_at(b, prefix, ty, total))
            }
            _ => false,
        };
        if found {
            return true;
        }
    }
    false
}

/// How a block ends, with the slot assignments each outgoing edge needs.
enum Term {
    Goto(Vec<String>, BlockId),
    Branch {
        cond: String,
        taken: (Vec<String>, BlockId),
        fall: (Vec<String>, BlockId),
    },
    Switch {
        value: String,
        /// The label of each case: its index, or a switch on a string's
        /// literals.
        labels: Vec<String>,
        cases: Vec<(Vec<String>, BlockId)>,
        default: (Vec<String>, BlockId),
    },
    /// Return, throw, rethrow, or the end of a handler.
    Lines(Vec<String>),
}

/// A node of a region's graph: a block of the region, or a try statement
/// nested directly in it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Node {
    Block(BlockId),
    Try(RegionId),
}

/// One region being structured.
struct RegionCx {
    region: Option<RegionId>,
    nodes: Vec<Node>,
    analysis: Analysis,
}

/// A method's C# name, declaring type text, substituted signature, explicit
/// type arguments and declaring type.
type MethodRef = (
    String,
    Option<String>,
    MethodSig,
    Vec<String>,
    Option<TypeSig>,
);

/// How a callee is called: what its parameters take and what kind of member
/// it is in C#.
#[derive(Clone, Debug, Default)]
struct Callee {
    modes: Vec<&'static str>,
    property: Option<(String, bool, usize)>,
    event: Option<(String, bool)>,
    operator: Option<&'static str>,
    is_virtual: bool,
    is_delegate_ctor: bool,
    /// For an explicit interface implementation: the interface and the
    /// interface member's name.
    explicit: Option<(String, String)>,
}

pub struct BodyWriter<'c, 'u, 'a> {
    universe: &'u Universe<'a>,
    namer: TypeNamer<'u, 'a>,
    cx: &'c MethodContext,
    function: &'c Function,
    uses: Vec<u32>,
    edge_uses: HashSet<ValueId>,
    temps: HashMap<ValueId, Expr>,
    pending: Vec<(ValueId, Expr)>,
    lines: Vec<String>,
    indent: usize,
    counter: usize,
    initializer: Option<String>,
    callees: HashMap<Token, Callee>,
    end_labels: HashMap<u32, String>,
    /// Arguments and locals no instruction writes or takes the address of:
    /// loading them gives the same value anywhere in the method.
    stable_args: HashSet<u16>,
    stable_locals: HashSet<u16>,
    /// Values whose expression is a constant or a load of a stable slot.
    deferrable: HashSet<ValueId>,
    /// Arrays being filled in order by stelem, written as `new T[] { ... }`
    /// if the filling completes before anything else happens.
    initializers: Vec<ArrayInit>,
    /// Index in the current block of the instruction being written, and of
    /// the instruction (or terminator) that consumes each value.
    current: usize,
    consumer: HashMap<ValueId, usize>,
    /// The ldflda being written reads a field of an object, not of a struct
    /// in a variable, so it null-checks the object.
    object_field_address: bool,
    /// conv.r.un results by their text, with the unsigned source they convert:
    /// the JIT turns conv.r.un then conv.r4 into one conversion to float.
    unsigned_to_float: HashMap<String, String>,
    goto_regions: usize,
    /// Local functions holding exception filters.
    filter_functions: Vec<Vec<String>>,
    /// Per local: loads, stores and address uses in the whole method.
    local_loads: HashMap<u16, usize>,
    local_writes: HashMap<u16, usize>,
    /// Locals whose only use is `initobj` then one load: the load reads
    /// `default(T)`.
    default_locals: HashMap<u16, String>,
    /// What each `fixed` region pins.
    pinned_targets: HashMap<RegionId, crate::pinned::Target>,
    /// Case labels of the switches on strings, by their block.
    string_cases: HashMap<BlockId, Vec<String>>,
    /// Own fields a constructor sets before its base constructor call.
    field_initializers: Vec<(String, String)>,
    closure_fields: std::cell::RefCell<crate::closures::Fields>,
    fields_read_parameters: bool,
    /// Blocks the entry or a handler reaches.
    reachable: Vec<bool>,
}

#[derive(Clone, Debug)]
struct ArrayInit {
    array: ValueId,
    element: TypeSig,
    length: usize,
    creation: String,
    elements: Vec<String>,
    uses_locals: bool,
    /// How many pending values were computed before the array was created.
    mark: usize,
}

impl<'c, 'u, 'a> BodyWriter<'c, 'u, 'a> {
    pub fn translate(
        universe: &'u Universe<'a>,
        cx: &'c MethodContext,
        function: &'c Function,
    ) -> Result<Translated, Unsupported> {
        // Stores nothing reads go first: a branch they leave empty goes next.
        let probe = BodyWriter::new(universe, cx, function, HashMap::default());
        let pure_call = |token: Token| probe.is_bit_cast(token);
        let stored = crate::branches::drop_dead_stores(function, &pure_call);
        let function = stored.as_ref().unwrap_or(function);
        let jumped = crate::branches::drop_empty(function);
        let function = jumped.as_ref().unwrap_or(function);
        let plain = if stored.is_some() || jumped.is_some() {
            BodyWriter::new(universe, cx, function, HashMap::default())
        } else {
            probe
        };
        let pins_string = |token: Token| {
            plain.method_ref(token).is_ok_and(|(name, _, _, _, owner)| {
                name == "GetPinnableReference"
                    && matches!(owner, Some(TypeSig::Primitive(Primitive::String)))
            })
        };
        let is_cache = |token: Token| plain.is_delegate_cache(token);
        let uncached = crate::delegates::uncache(function, &is_cache);
        let function = uncached.as_ref().unwrap_or(function);
        let classify = |token: Token| plain.string_op(token);
        let literal = |token: Token| plain.string_constant(token);
        let switched = crate::strings::recover(function, &classify, &literal);
        let (function, string_cases) = match &switched {
            Some((f, cases)) => (f, cases.clone()),
            None => (function, HashMap::default()),
        };
        let domain = |ty: &Ty| plain.switch_domain(ty);
        let int_switched = crate::switches::recover(function, &domain);
        let (function, string_cases) = match &int_switched {
            Some((f, cases)) => {
                let mut labels = string_cases;
                for (block, values) in cases {
                    let Terminator::Switch { value, .. } = &f.block(*block).terminator else {
                        continue;
                    };
                    let sig = f.value(*value).ty.sig.clone();
                    let case = |k: i64| plain.case_label(sig.as_ref(), k);
                    labels.insert(
                        *block,
                        values
                            .iter()
                            .map(|v| {
                                v.iter()
                                    .map(|&k| case(k))
                                    .collect::<Vec<_>>()
                                    .join(":\ncase ")
                            })
                            .collect(),
                    );
                }
                (f, labels)
            }
            None => (function, string_cases),
        };
        let direct = crate::returns::direct(function);
        let function = direct.as_ref().unwrap_or(function);
        let mut writer = match crate::pinned::add_regions(function, &pins_string)? {
            Some(pins) => {
                return BodyWriter::new(universe, cx, &pins.function, pins.targets)
                    .with_string_cases(string_cases)
                    .run();
            }
            None if uncached.is_some()
                || direct.is_some()
                || switched.is_some()
                || int_switched.is_some() =>
            {
                BodyWriter::new(universe, cx, function, HashMap::default())
            }
            None => plain,
        };
        writer.string_cases = string_cases;
        writer.run()
    }

    fn with_string_cases(mut self, cases: HashMap<BlockId, Vec<String>>) -> Self {
        self.string_cases = cases;
        self
    }

    /// Whether a method token is one of `BitConverter`'s bit casts between
    /// floats and integers of a size, which read their argument only.
    fn is_bit_cast(&self, token: Token) -> bool {
        self.method_ref(token).is_ok_and(|(name, owner, _, _, _)| {
            owner.is_some_and(|o| o.ends_with("System.BitConverter"))
                && matches!(
                    name.as_str(),
                    "SingleToInt32Bits"
                        | "Int32BitsToSingle"
                        | "DoubleToInt64Bits"
                        | "Int64BitsToDouble"
                        | "SingleToUInt32Bits"
                        | "UInt32BitsToSingle"
                        | "DoubleToUInt64Bits"
                        | "UInt64BitsToDouble"
                )
        })
    }

    /// What a method token does to a string a switch dispatches on.
    fn string_op(&self, token: Token) -> Option<crate::strings::StringOp> {
        use crate::strings::StringOp;
        let (name, _, _, _, owner) = self.method_ref(token).ok()?;
        let on_string = matches!(owner, Some(TypeSig::Primitive(Primitive::String)));
        match name.as_str() {
            "get_Length" if on_string => Some(StringOp::Length),
            "get_Chars" if on_string => Some(StringOp::Chars),
            "op_Equality" | "Equals" if on_string => Some(StringOp::Equality),
            "ComputeStringHash" => Some(StringOp::Hash),
            _ => None,
        }
    }

    /// The C# literal of a `#US` string.
    fn string_constant(&self, token: Token) -> Option<String> {
        let units = self
            .universe
            .module(self.cx.universe_module)
            .metadata()
            .user_strings
            .get(token.rid())
            .ok()?;
        Some(string_literal(&units))
    }

    fn run(mut self) -> Result<Translated, Unsupported> {
        self.write()?;
        Ok(Translated {
            text: self.lines.join("\n"),
            goto_regions: self.goto_regions,
            initializer: self.initializer,
            field_initializers: self.field_initializers,
            closure_fields: self.closure_fields.into_inner(),
            fields_read_parameters: self.fields_read_parameters,
        })
    }

    fn new(
        universe: &'u Universe<'a>,
        cx: &'c MethodContext,
        function: &'c Function,
        pinned_targets: HashMap<RegionId, crate::pinned::Target>,
    ) -> Self {
        let mut uses = vec![0u32; function.values.len()];
        let mut edge_uses = HashSet::default();
        for block in &function.blocks {
            for inst in &block.insts {
                for arg in &inst.args {
                    uses[arg.0 as usize] += 1;
                }
            }
            for operand in block.terminator.operands() {
                uses[operand.0 as usize] += 1;
            }
            for edge in block.terminator.edges() {
                for arg in &edge.args {
                    uses[arg.0 as usize] += 1;
                    edge_uses.insert(*arg);
                }
            }
        }
        let mut written_args = HashSet::default();
        let mut written_locals = HashSet::default();
        for inst in function.blocks.iter().flat_map(|b| &b.insts) {
            match inst.op {
                Op::StArg(n) | Op::LdArgA(n) => {
                    written_args.insert(n);
                }
                Op::StLoc(n) | Op::LdLocA(n) => {
                    written_locals.insert(n);
                }
                _ => {}
            }
        }
        let stable_args = (0..function.args.len() as u16)
            .filter(|n| !written_args.contains(n))
            .collect();
        let stable_locals = (0..function.locals.len() as u16)
            .filter(|n| !written_locals.contains(n))
            .collect();
        let mut writer = Self {
            universe,
            namer: TypeNamer {
                universe,
                module: cx.universe_module,
            },
            cx,
            function,
            uses,
            edge_uses,
            temps: HashMap::default(),
            pending: Vec::new(),
            lines: Vec::new(),
            indent: 1,
            counter: 0,
            initializer: None,
            callees: HashMap::default(),
            end_labels: HashMap::default(),
            stable_args,
            stable_locals,
            deferrable: HashSet::default(),
            initializers: Vec::new(),
            current: 0,
            consumer: HashMap::default(),
            object_field_address: false,
            unsigned_to_float: HashMap::default(),
            goto_regions: 0,
            filter_functions: Vec::new(),
            local_loads: HashMap::default(),
            local_writes: HashMap::default(),
            default_locals: HashMap::default(),
            pinned_targets,
            string_cases: HashMap::default(),
            field_initializers: Vec::new(),
            closure_fields: Default::default(),
            fields_read_parameters: false,
            reachable: reachable_blocks(function),
        };
        for inst in function.blocks.iter().flat_map(|b| &b.insts) {
            match inst.op {
                Op::LdLoc(n) => *writer.local_loads.entry(n).or_default() += 1,
                Op::StLoc(n) | Op::LdLocA(n) => *writer.local_writes.entry(n).or_default() += 1,
                _ => {}
            }
        }
        writer
    }

    fn ty(&self, sig: &TypeSig) -> Result<String, Unsupported> {
        self.namer.ty(sig, &self.cx.generics)
    }

    fn line(&mut self, text: impl AsRef<str>) {
        self.lines
            .push(format!("{}{}", "    ".repeat(self.indent), text.as_ref()));
    }

    /// `unchecked(text)` where the default context would not do: C#
    /// checks overflow in constant expressions even in unchecked code, so
    /// only an expression of constants keeps it; any other is written
    /// plainly, which the default unchecked context runs the same.
    fn unchecked(&self, text: String) -> String {
        if !self.is_constant_text(&text) {
            return paren(&text);
        }
        // `(T)(literal)`: a literal T holds needs no unchecked, and an enum
        // holds any small non-negative one.
        if let Some(rest) = text.strip_prefix('(')
            && let Some((ty, literal)) = rest.split_once(')')
            && !ty.contains('(')
        {
            let literal = literal.trim_start_matches('(').trim_end_matches(')');
            // A suffix types the literal; the cast gives the type.
            let digits = literal.trim_end_matches(['L', 'U', 'u', 'l']);
            if let Ok(number) = digits.parse::<i128>() {
                if let Some(typed) = typed_literal(ty, number) {
                    return typed;
                }
                if ty.starts_with("global::") && (0..=127).contains(&number) {
                    return format!("(({ty}){number})");
                }
            }
        }
        format!("unchecked({text})")
    }

    /// Whether `text` might be a constant expression: it reads no
    /// variable, parameter or `this`, indexes nothing and calls nothing.
    fn is_constant_text(&self, text: &str) -> bool {
        let mut constant = true;
        crate::lambda::identifiers(text, |_, word| {
            if word == "this"
                || word == "base"
                || crate::lambda::is_generated(word)
                || self.cx.arg_names.iter().any(|a| a == word)
            {
                constant = false;
            }
        });
        if !constant {
            return false;
        }
        let bytes = text.as_bytes();
        let mut in_literal = None;
        for (i, &b) in bytes.iter().enumerate() {
            match in_literal {
                Some(quote) => {
                    if b == quote && bytes[i - 1] != b'\\' {
                        in_literal = None;
                    }
                }
                None if b == b'"' || b == b'\'' => in_literal = Some(b),
                None if b == b'[' => return false,
                None if b == b'(' && i > 0 => {
                    let start = text[..i]
                        .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .map_or(0, |p| p + 1);
                    let word = &text[start..i];
                    if !word.is_empty()
                        && !matches!(
                            word,
                            "unchecked" | "checked" | "sizeof" | "default" | "typeof" | "nameof"
                        )
                    {
                        return false;
                    }
                }
                None => {}
            }
        }
        true
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.counter += 1;
        format!("{prefix}{}", self.counter)
    }

    fn write(&mut self) -> Result<(), Unsupported> {
        // Locals.
        for (index, local) in self.function.locals.iter().enumerate() {
            let Some(sig) = &local.sig else {
                unsupported!("local {index} has no type")
            };
            let declaration = self.declare(&format!("l{index}"), sig)?;
            self.line(declaration);
        }
        // Stack slots that cross blocks.
        for block in &self.function.blocks {
            for (index, param) in block.params.iter().enumerate() {
                let ty = self.function.value(*param).ty.clone();
                let sig = self.slot_sig(&ty)?;
                let name = self.slot_name(block.il_start, index);
                let declaration = self.declare(&name, &sig)?;
                self.lines.push(format!("    {declaration}"));
            }
        }
        // `out` parameters need not be written before return in IL. C#
        // code never reads one first, so a default value reads the same
        // (and needs no `Unsafe`, which not every target has).
        for (index, mode) in self.cx.arg_modes.iter().enumerate() {
            if *mode == "out" && self.returns_before_use(index as u16) {
                let name = self.cx.arg_names[index].clone();
                self.line(format!("{name} = default;"));
            }
        }
        let mut stmts = self.structure_region(None, BlockId(0))?;
        structure::simplify(&mut stmts);
        if self.initializer.is_some() {
            self.lift_initializer(&mut stmts)?;
        }
        self.declare_closures_in_place(&mut stmts)?;
        let mut local_types = HashMap::default();
        for (index, local) in self.function.locals.iter().enumerate() {
            if let Some(sig) = &local.sig {
                local_types.insert(format!("l{index}"), self.ty(sig)?);
            }
        }
        let statements_cx = crate::statements::Context {
            local_types: &local_types,
            retyped: Default::default(),
        };
        let declared = crate::statements::recover(&mut stmts, &statements_cx);
        // Locals the passes narrowed keep their declaration, retyped.
        let mut retyped_locals = HashSet::default();
        for (name, ty) in statements_cx.retyped.into_inner() {
            for line in &mut self.lines {
                if let Some(old) = local_types.get(&name)
                    && line.trim() == format!("{old} {name} = default;")
                {
                    *line = line.replacen(old.as_str(), &ty, 1);
                }
            }
            retyped_locals.insert(name.clone());
            local_types.insert(name, ty);
        }
        for name in declared {
            let declaration = format!(" {name} = default;");
            self.lines.retain(|line| !line.ends_with(&declaration));
        }
        self.declare_in_place(&mut stmts);
        let fold_info = self.fold_info(&retyped_locals);
        let mut printed = Vec::new();
        structure::print(&stmts, 0, &mut printed);
        let is_type = |text: &str| self.is_type_text(text);
        crate::tidy::fold_temporaries_with(&mut stmts, &printed.join("\n"), &fold_info, &is_type);
        // Struct locals filled field by field for one use: constructions.
        // A local whose declaration is all the rest of the body says of it.
        let mut printed = Vec::new();
        structure::print(&stmts, 0, &mut printed);
        let prelude = self.lines.join("\n");
        let struct_locals: HashMap<String, String> = local_types
            .iter()
            .filter(|(name, ty)| {
                let declaration = format!("{ty} {name} = default;");
                let mentions = crate::ctor::occurrences(&prelude, name).len();
                mentions == 0
                    || (mentions == 1 && self.lines.iter().any(|l| l.trim() == declaration))
            })
            .map(|(name, ty)| (name.clone(), ty.clone()))
            .collect();
        let is_type = |text: &str| self.is_type_text(text);
        let before_structs = stmts.clone();
        for name in
            crate::structs::constructions(&mut stmts, &printed.join("\n"), &struct_locals, &is_type)
        {
            let declaration = format!(" {name} = default;");
            self.lines.retain(|line| !line.ends_with(&declaration));
        }
        if stmts != before_structs {
            let mut printed = Vec::new();
            structure::print(&stmts, 0, &mut printed);
            let is_type = |text: &str| self.is_type_text(text);
            crate::tidy::fold_temporaries_with(
                &mut stmts,
                &printed.join("\n"),
                &fold_info,
                &is_type,
            );
        }
        let mut printed = Vec::new();
        structure::print(&stmts, 0, &mut printed);
        crate::tidy::math_calls(&mut stmts, &printed.join("\n"), self.mathf());
        crate::tidy::implicit_local_casts(&mut stmts);
        // Falling off the end of a void method returns implicitly.
        if matches!(stmts.last(), Some(Stmt::Line(line)) if line == "return;") {
            stmts.pop();
        }
        let mut out = Vec::new();
        structure::print(&stmts, self.indent, &mut out);
        // Exception filters, as local functions the catch clauses call.
        let printed = out.join("\n");
        for function in std::mem::take(&mut self.filter_functions) {
            // A helper whose call went into a recovered statement.
            if let Some(name) = function.first().and_then(|h| {
                h.split_whitespace()
                    .find(|w| w.starts_with("__constrained"))
                    .and_then(|w| w.split('<').next())
            }) && crate::ctor::occurrences(&printed, name).is_empty()
            {
                continue;
            }
            out.push(String::new());
            out.extend(
                function
                    .into_iter()
                    .map(|line| format!("{}{line}", "    ".repeat(self.indent))),
            );
        }
        // Declarations nothing reads or writes any more (slots and locals
        // whose code moved into an initializer or was never there).
        let used = out.join("\n");
        self.lines.retain(|line| {
            let Some((left, _)) = line.split_once(" = ") else {
                return true;
            };
            let name = left.rsplit(' ').next().unwrap_or(left);
            let declaration = line.trim_end().ends_with("= default;")
                || line.trim_end().ends_with("NullRef<")
                || line.contains("Unsafe.NullRef<");
            !declaration || !crate::ctor::occurrences(&used, name).is_empty()
        });
        self.lines.extend(out);
        Ok(())
    }

    /// SSA provenance facts for [`crate::tidy::fold_temporaries_with`]:
    /// locals with an exact reference type (safe to fold into receiver and
    /// write-through positions) and non-volatile `this.<field>` single-load
    /// locals (safe to hoist forward across non-interfering statements).
    fn fold_info(&self, retyped_locals: &HashSet<String>) -> crate::tidy::FoldInfo {
        let mut info = crate::tidy::FoldInfo::default();
        let n_locals = self.function.locals.len();
        if n_locals == 0 {
            return info;
        }
        for block in &self.function.blocks {
            for inst in &block.insts {
                if let Op::Call {
                    kind: CallKind::NewObj,
                    method,
                    ..
                } = &inst.op
                    && let Ok((_, Some(owner), _, _, Some(sig))) = self.method_ref(*method)
                    && !self.is_collection(&sig)
                {
                    info.not_collections.insert(owner);
                }
            }
        }
        let explicit_layout = TypeDefRow::read(
            &self
                .universe
                .module(self.cx.declaring.module)
                .metadata()
                .tables,
            self.cx.declaring.rid,
        )
        .is_ok_and(|row| (row.flags & 0x18) == 0x10);
        let mut def_inst: HashMap<ValueId, &Inst> = HashMap::default();
        for block in &self.function.blocks {
            for inst in &block.insts {
                if let Some(res) = inst.result {
                    def_inst.insert(res, inst);
                }
            }
        }
        let mut addr_taken = vec![false; n_locals];
        let mut store_count = vec![0u32; n_locals];
        let mut all_exact_ref: Vec<bool> = self
            .function
            .locals
            .iter()
            .map(|l| l.sig.as_ref().is_some_and(|s| self.is_reference_type(s)))
            .collect();
        let mut this_field_load = vec![false; n_locals];
        for block in &self.function.blocks {
            for inst in &block.insts {
                match inst.op {
                    Op::LdLocA(n) if (n as usize) < n_locals => {
                        addr_taken[n as usize] = true;
                    }
                    Op::StLoc(n) if (n as usize) < n_locals => {
                        let idx = n as usize;
                        store_count[idx] += 1;
                        if all_exact_ref[idx] {
                            let local_sig = self.function.locals[idx].sig.as_ref();
                            let val_sig = self.function.value(inst.args[0]).ty.sig.as_ref();
                            if !matches!(
                                (local_sig, val_sig),
                                (Some(ls), Some(vs)) if unmodified(ls) == unmodified(vs)
                            ) {
                                all_exact_ref[idx] = false;
                            }
                        }
                        if !explicit_layout && !self.cx.is_value_type && store_count[idx] == 1 {
                            if let Some(def) = def_inst.get(&inst.args[0])
                                && let Op::LdFld(field_tok) = def.op
                                && !def.args.is_empty()
                                && self.is_this_value(def.args[0])
                                && self.field(field_tok).is_ok_and(|(_, fty, _)| {
                                    !matches!(fty, TypeSig::Modified { .. })
                                })
                            {
                                this_field_load[idx] = true;
                            }
                        } else {
                            this_field_load[idx] = false;
                        }
                    }
                    _ => {}
                }
            }
        }
        for idx in 0..n_locals {
            if addr_taken[idx] {
                continue;
            }
            let name = format!("l{idx}");
            if all_exact_ref[idx] && store_count[idx] > 0 && !retyped_locals.contains(&name) {
                info.exact_ref_locals.insert(name.clone());
            }
            if this_field_load[idx] && store_count[idx] == 1 {
                info.this_field_locals.insert(name);
            }
        }
        info
    }

    /// Whether `text` is a type as the namer spells one
    /// (`global::Ns.Outer<A>.Inner`), so that a member after it is static.
    fn is_type_text(&self, text: &str) -> bool {
        let Some(path) = text.strip_prefix("global::") else {
            return false;
        };
        // The names at the dots outside type arguments, with their arity.
        let mut segments = Vec::new();
        let (mut depth, mut arity, mut name) = (0usize, 0usize, String::new());
        for c in path.chars() {
            match c {
                '<' => {
                    if depth == 0 {
                        arity = 1;
                    }
                    depth += 1;
                }
                '>' => depth = depth.saturating_sub(1),
                ',' if depth == 1 => arity += 1,
                '.' if depth == 0 => {
                    segments.push((std::mem::take(&mut name), arity));
                    arity = 0;
                }
                c if depth == 0 => name.push(c),
                _ => {}
            }
        }
        segments.push((name, arity));
        // Each split into a namespace and a top-level type, then the types
        // nested in it.
        (0..segments.len()).any(|split| {
            let (top, top_arity) = &segments[split];
            if segments[..split].iter().any(|(_, arity)| *arity > 0) || top.starts_with("__") {
                return false;
            }
            let namespace: Vec<&str> = segments[..split]
                .iter()
                .map(|(name, _)| name.trim_start_matches('@'))
                .collect();
            let top = match top_arity {
                0 => top.trim_start_matches('@').to_string(),
                n => format!("{}`{n}", top.trim_start_matches('@')),
            };
            let Some(mut ty) = self.universe.find_type(None, &namespace.join("."), &[&top]) else {
                return false;
            };
            for (name, arity) in &segments[split + 1..] {
                match self.nested_type(ty, name, *arity) {
                    Some(inner) => ty = inner,
                    None => return false,
                }
            }
            true
        })
    }

    /// The type nested in `outer` that the namer spells `name` with `arity`
    /// type arguments.
    fn nested_type(&self, outer: TypeDefId, name: &str, arity: usize) -> Option<TypeDefId> {
        let module = self.universe.module(outer.module);
        let mut inner: Vec<u32> = module
            .relations
            .enclosing_type
            .iter()
            .filter(|&(_, &enclosing)| enclosing == outer.rid)
            .map(|(&inner, _)| inner)
            .collect();
        inner.sort_unstable();
        inner.into_iter().find_map(|rid| {
            let (_, names) = self
                .universe
                .full_name(outer.module, Token::new(TableId::TypeDef, rid))?;
            let raw = String::from_utf8_lossy(names.last()?);
            let (raw, raw_arity) = crate::names::split_arity(&raw);
            (raw_arity == arity && ident(raw) == name).then_some(TypeDefId {
                module: outer.module,
                rid,
            })
        })
    }

    /// Whether a value is always the `this` reference of a struct method,
    /// which C# can only write as `this`: copied into a `ref` variable, the
    /// struct's readonly fields could not be set through it.
    fn is_struct_this(&self, value: ValueId) -> bool {
        self.cx.is_value_type && self.is_this_value(value)
    }

    /// Whether a value is always the method's `this`: a load of an unwritten
    /// argument 0, possibly passed along through stack slots.
    fn is_this_value(&self, value: ValueId) -> bool {
        if self.cx.arg_names.first().map(String::as_str) != Some("this")
            || !self.stable_args.contains(&0)
        {
            return false;
        }
        let mut seen = HashSet::default();
        let mut work = vec![value];
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            match self.function.value(v).def {
                ValueDef::Inst { block, index } => {
                    if !matches!(
                        self.function.block(block).insts[index as usize].op,
                        Op::LdArg(0)
                    ) {
                        return false;
                    }
                }
                ValueDef::Param { block, index } => {
                    // Only edges that can run: a block nothing reaches any
                    // more (its code moved) passes nothing. A handler's
                    // entry gets its exception from no edge at all.
                    let mut reached = false;
                    for (from, pred) in self.function.blocks.iter().enumerate() {
                        if !self.reachable[from] {
                            continue;
                        }
                        for edge in pred.terminator.edges() {
                            if edge.target == block {
                                work.push(edge.args[index as usize]);
                                reached = true;
                            }
                        }
                    }
                    if !reached {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// A closure object (display class instance) made once per run of a
    /// block — a loop body — must be a new variable each time for lambdas
    /// to capture the right one: its local is declared where it is
    /// assigned, when it is assigned once and only used after that in the
    /// same block.
    fn declare_closures_in_place(&mut self, stmts: &mut [Stmt]) -> Result<(), Unsupported> {
        for (index, local) in self.function.locals.iter().enumerate() {
            let Some(sig) = &local.sig else { continue };
            let ty = self.ty(sig)?;
            if !ty.contains("DisplayClass") {
                continue;
            }
            let n = index as u16;
            let written = self
                .function
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i.op, Op::StLoc(m) | Op::LdLocA(m) if m == n))
                .count();
            if written != 1 {
                continue;
            }
            let name = format!("l{index}");
            let mut all = Vec::new();
            structure::print(stmts, 0, &mut all);
            let total = crate::ctor::occurrences(&all.join("\n"), &name).len();
            let prefix = format!("{name} = ");
            if declare_at(stmts, &prefix, &ty, total) {
                let declaration = format!(" {name} = default;");
                self.lines.retain(|line| !line.ends_with(&declaration));
            }
        }
        Ok(())
    }

    /// Declares each local and stack slot at its first assignment when
    /// that assignment comes before every other mention in its block, as
    /// C# scopes it, and no label in that scope lets a jump pass it.
    fn declare_in_place(&mut self, stmts: &mut [Stmt]) {
        let mut all = Vec::new();
        structure::print(stmts, 0, &mut all);
        let text = all.join("\n");
        let mut kept = Vec::with_capacity(self.lines.len());
        for line in std::mem::take(&mut self.lines) {
            let declaration = line
                .trim()
                .strip_suffix(" = default;")
                .and_then(|d| d.rsplit_once(' '))
                .filter(|(ty, name)| {
                    !ty.starts_with("ref ")
                        && !name.is_empty()
                        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                });
            if let Some((ty, name)) = declaration {
                let total = crate::ctor::occurrences(&text, name).len();
                if total > 0 && declare_at(stmts, &format!("{name} = "), ty, total) {
                    continue;
                }
            }
            kept.push(line);
        }
        self.lines = kept;
    }

    /// Whether a field is a compiler's cache for a lambda's delegate
    /// (`<>9__0_0`, or `CS$<>9__CachedAnonymousMethodDelegate1`).
    fn is_delegate_cache(&self, token: Token) -> bool {
        let module = self.universe.module(self.cx.universe_module);
        let metadata = module.metadata();
        let name = match token.table_id() {
            Some(TableId::Field) => FieldRow::read(&metadata.tables, token.rid())
                .ok()
                .and_then(|row| metadata.strings.get(row.name.0).ok()),
            Some(TableId::MemberRef) => MemberRefRow::read(&metadata.tables, token.rid())
                .ok()
                .and_then(|row| metadata.strings.get(row.name.0).ok()),
            _ => None,
        };
        name.is_some_and(|n| {
            n.starts_with("<>9__") || n.starts_with("CS$<>9__CachedAnonymousMethodDelegate")
        })
    }

    /// Whether a method of this module is a lambda or anonymous method body
    /// the compiler generated (`<Outer>b__N_M`).
    fn is_lambda_method(&self, rid: u32) -> bool {
        let module = self.universe.module(self.cx.universe_module);
        MethodDefRow::read(&module.metadata().tables, rid)
            .ok()
            .and_then(|row| module.metadata().strings.get(row.name.0).ok())
            .is_some_and(|name| name.starts_with('<') && name.contains(">b__"))
    }

    /// Instance field names of a non-explicit-layout value type, in metadata
    /// order, when `sig` names a struct whose layout is known.
    fn sequential_struct_fields(&self, sig: &TypeSig) -> Option<Vec<String>> {
        let token = match unmodified(sig) {
            TypeSig::Type(_, token) => *token,
            TypeSig::GenericInst(base, _) => match unmodified(base) {
                TypeSig::Type(_, token) => *token,
                _ => return None,
            },
            _ => return None,
        };
        let id = self
            .universe
            .resolve_type_token(self.cx.universe_module, token)
            .ok()?;
        if !self.universe.is_value_type(id).unwrap_or(false) {
            return None;
        }
        let metadata = self.universe.module(id.module).metadata();
        let row = TypeDefRow::read(&metadata.tables, id.rid).ok()?;
        // Skip ExplicitLayout structs, whose fields may overlap (unions).
        if row.flags & 0x18 == 0x10 {
            return None;
        }
        let mut fields = Vec::new();
        for f in metadata.type_fields(id.rid).ok()? {
            let frow = FieldRow::read(&metadata.tables, f).ok()?;
            // Non-static fields only (`Static = 0x10`).
            if frow.flags & 0x10 == 0 {
                fields.push(crate::decl::field_name(self.universe, id.module, f));
            }
        }
        (!fields.is_empty()).then_some(fields)
    }

    /// Moves the constructor's prologue into its initializer and field
    /// initializers.
    fn lift_initializer(&mut self, stmts: &mut Vec<Stmt>) -> Result<(), Unsupported> {
        let mut locals = HashMap::default();
        let mut struct_fields: HashMap<String, Vec<String>> = HashMap::default();
        for (index, local) in self.function.locals.iter().enumerate() {
            if let Some(sig) = &local.sig
                && !matches!(unmodified(sig), TypeSig::ByRef(_))
            {
                let ty = self.ty(sig)?;
                if !struct_fields.contains_key(&ty)
                    && let Some(fields) = self.sequential_struct_fields(sig)
                {
                    struct_fields.insert(ty.clone(), fields);
                }
                locals.insert(format!("l{index}"), ty);
            }
        }
        let value_args: Vec<String> = self
            .cx
            .arg_names
            .iter()
            .zip(&self.cx.arg_modes)
            .filter(|(_, mode)| mode.is_empty())
            .map(|(name, _)| name.clone())
            .collect();
        let names = crate::ctor::Names {
            args: &self.cx.arg_names,
            value_args: &value_args,
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = crate::ctor::lift(stmts, &names)?;
        if lifted.initializer.starts_with("this(") && !lifted.fields.is_empty() {
            unsupported!(
                "constructor that sets fields before calling another constructor of its type"
            );
        }
        // The initializer declares its `out` locals.
        for name in &lifted.out_locals {
            let prefix = format!(" {name} = ");
            self.lines
                .retain(|line| !line.contains(&prefix) || !line.trim_end().ends_with("= default;"));
        }
        for (index, statement) in lifted.deferred.into_iter().enumerate() {
            stmts.insert(index, Stmt::Line(statement));
        }
        self.initializer = Some(lifted.initializer);
        self.field_initializers = lifted.fields;
        self.fields_read_parameters = lifted.fields_read_parameters;
        Ok(())
    }

    // ----- structured control flow -----

    fn try_label(&self, region: RegionId) -> String {
        format!(
            "L_{:04x}_r{}",
            self.function.regions[region.0 as usize].start, region.0
        )
    }

    fn node_label(&self, node: Node) -> String {
        match node {
            Node::Block(block) => self.label(block),
            Node::Try(region) => self.try_label(region),
        }
    }

    /// The node of `region` a jump to `target` arrives at: the block when it is
    /// directly in the region, or the try statement nested in the region that
    /// starts with it.
    fn node_of(&self, region: Option<RegionId>, target: BlockId) -> Option<Node> {
        let block = self.function.block(target);
        if block.region == region {
            return Some(Node::Block(target));
        }
        let mut current = block.region;
        while let Some(id) = current {
            let info = &self.function.regions[id.0 as usize];
            if info.parent == region {
                return (matches!(info.kind, RegionKind::Try | RegionKind::Pinned)
                    && info.start == block.il_start)
                    .then_some(Node::Try(id));
            }
            current = info.parent;
        }
        None
    }

    /// Whether a block is inside try region `root` or one of its handlers.
    fn in_try_statement(&self, block: &Block, root: RegionId) -> bool {
        let clauses = &self.function.regions[root.0 as usize].clauses;
        self.region_chain(block.region).into_iter().any(|id| {
            let region = &self.function.regions[id.0 as usize];
            id == root
                || (region.kind != RegionKind::Try
                    && region.clauses.iter().all(|c| clauses.contains(c))
                    && !region.clauses.is_empty()
                    && region.parent == self.function.regions[root.0 as usize].parent)
        })
    }

    fn targets(terminator: &Terminator) -> Vec<BlockId> {
        terminator.successors()
    }

    /// Structured statements for the blocks and try statements directly in
    /// `region`, entered at `entry`. Falls back to labelled blocks and gotos
    /// when the region's graph is irreducible.
    fn structure_region(
        &mut self,
        region: Option<RegionId>,
        entry: BlockId,
    ) -> Result<Vec<Stmt>, Unsupported> {
        let mut nodes: Vec<Node> = Vec::new();
        for (index, block) in self.function.blocks.iter().enumerate() {
            if block.region == region {
                nodes.push(Node::Block(BlockId(index as u32)));
            }
        }
        for (index, child) in self.function.regions.iter().enumerate() {
            if child.parent == region && matches!(child.kind, RegionKind::Try | RegionKind::Pinned)
            {
                nodes.push(Node::Try(RegionId(index as u32)));
            }
        }
        let index_of = |node: Node| nodes.iter().position(|n| *n == node);
        let mut graph = Graph {
            successors: vec![Vec::new(); nodes.len()],
            entry: 0,
            forced_merge_sources: Default::default(),
            switch_sources: Default::default(),
        };
        for (index, node) in nodes.iter().enumerate() {
            match node {
                Node::Block(block) => {
                    let terminator = &self.function.block(*block).terminator;
                    for target in Self::targets(terminator) {
                        if let Some(target) = self.node_of(region, target).and_then(index_of) {
                            graph.successors[index].push(target);
                        }
                    }
                }
                Node::Try(root) => {
                    graph.forced_merge_sources.insert(index);
                    for block in &self.function.blocks {
                        if !self.in_try_statement(block, *root) {
                            continue;
                        }
                        for target in Self::targets(&block.terminator) {
                            if let Some(target) = self.node_of(region, target).and_then(index_of)
                                && target != index
                                && !graph.successors[index].contains(&target)
                            {
                                graph.successors[index].push(target);
                            }
                        }
                    }
                }
            }
        }
        let Some(entry_index) = self.node_of(region, entry).and_then(index_of) else {
            unsupported!(
                "region entry IL_{:04x} is not in the region",
                self.function.block(entry).il_start
            )
        };
        graph.entry = entry_index;
        let Some(analysis) = Analysis::new(&graph) else {
            // Irreducible: keep labelled blocks and gotos for this region.
            self.goto_regions += 1;
            let saved_lines = std::mem::take(&mut self.lines);
            let saved_indent = std::mem::replace(&mut self.indent, 0);
            let result = self.write_region(region);
            let lines = std::mem::replace(&mut self.lines, saved_lines);
            self.indent = saved_indent;
            result?;
            return Ok(vec![Stmt::Raw(lines)]);
        };
        let cx = RegionCx {
            region,
            nodes,
            analysis,
        };
        let mut loops = Vec::new();
        self.do_tree(&cx, entry_index, &mut loops)
    }

    fn do_tree(
        &mut self,
        cx: &RegionCx,
        x: usize,
        loops: &mut Vec<usize>,
    ) -> Result<Vec<Stmt>, Unsupported> {
        let mut merges: Vec<usize> = cx.analysis.children[x]
            .iter()
            .copied()
            .filter(|c| cx.analysis.merge.contains(c))
            .collect();
        merges.sort_by_key(|&c| cx.analysis.order[c]);
        let label = self.node_label(cx.nodes[x]);
        let mut out = vec![Stmt::Label(label.clone())];
        if cx.analysis.loop_headers.contains(&x) {
            loops.push(x);
            let mut body = vec![Stmt::Label(format!("{label}_c"))];
            let inner = self.node_within(cx, x, &merges, loops);
            loops.pop();
            body.extend(inner?);
            out.push(Stmt::Loop {
                cond: "true".into(),
                body,
            });
        } else {
            out.extend(self.node_within(cx, x, &merges, loops)?);
        }
        Ok(out)
    }

    fn node_within(
        &mut self,
        cx: &RegionCx,
        x: usize,
        merges: &[usize],
        loops: &mut Vec<usize>,
    ) -> Result<Vec<Stmt>, Unsupported> {
        match merges.split_last() {
            None => self.node_code(cx, x, loops),
            Some((&last, rest)) => {
                let mut out = self.node_within(cx, x, rest, loops)?;
                out.extend(self.do_tree(cx, last, loops)?);
                Ok(out)
            }
        }
    }

    fn node_code(
        &mut self,
        cx: &RegionCx,
        x: usize,
        loops: &mut Vec<usize>,
    ) -> Result<Vec<Stmt>, Unsupported> {
        let block = match cx.nodes[x] {
            Node::Try(region)
                if self.function.regions[region.0 as usize].kind == RegionKind::Pinned =>
            {
                return self.fixed_statement(region);
            }
            Node::Try(region) => return self.try_statement(region),
            Node::Block(block) => block,
        };
        let (lines, term) = self.block_code(block)?;
        let mut out: Vec<Stmt> = lines.into_iter().map(Stmt::Line).collect();
        match term {
            Term::Goto(assigns, target) => {
                out.extend(self.do_branch(cx, x, block, target, assigns, loops)?)
            }
            Term::Branch { cond, taken, fall } => {
                let then = self.do_branch(cx, x, block, taken.1, taken.0, loops)?;
                let otherwise = self.do_branch(cx, x, block, fall.1, fall.0, loops)?;
                out.push(Stmt::If {
                    cond,
                    then,
                    otherwise,
                });
            }
            Term::Switch {
                value,
                labels,
                cases,
                default,
            } => {
                let mut sections: Vec<(String, Vec<Stmt>)> = Vec::new();
                let mut by_target: HashMap<BlockId, usize> = HashMap::default();
                for (label, (assigns, target)) in labels.into_iter().zip(cases) {
                    // Cases going to the same code share its section.
                    if assigns.is_empty()
                        && let Some(&at) = by_target.get(&target)
                    {
                        sections[at].0.push_str(&format!("\ncase {label}:"));
                        continue;
                    }
                    let plain = assigns.is_empty();
                    let mut section = self.do_branch(cx, x, block, target, assigns, loops)?;
                    // A section must not fall through; falling out of it means
                    // continuing after the switch, which is what `break` does.
                    if !structure::ends_in_jump(&section) {
                        section.push(Stmt::Break);
                    }
                    if plain {
                        by_target.insert(target, sections.len());
                    }
                    sections.push((format!("case {label}:"), section));
                }
                let mut otherwise = self.do_branch(cx, x, block, default.1, default.0, loops)?;
                // Default code of its own goes in the switch, so the cases'
                // jumps past it become breaks.
                let first = otherwise.iter().find(|s| !matches!(s, Stmt::Label(_)));
                // So does a default that only jumps: the code after the
                // switch is then where the cases go on, which their jumps
                // there say as breaks.
                let own_code = first.is_some()
                    && (!matches!(first, Some(Stmt::Goto(_)))
                        || matches!(otherwise.as_slice(), [Stmt::Goto(_)]))
                    && !matches!(otherwise.last(), Some(Stmt::Label(_)));
                if own_code && !sections.is_empty() {
                    if !structure::ends_in_jump(&otherwise) {
                        otherwise.push(Stmt::Break);
                    }
                    sections.push(("default:".into(), std::mem::take(&mut otherwise)));
                }
                out.push(Stmt::Switch {
                    value,
                    cases: sections,
                });
                out.extend(otherwise);
            }
            Term::Lines(lines) => {
                for line in lines {
                    match line
                        .strip_prefix("goto ")
                        .and_then(|rest| rest.strip_suffix(';'))
                    {
                        Some(label) => out.push(Stmt::Goto(label.to_string())),
                        None => out.push(Stmt::Line(line)),
                    }
                }
            }
        }
        Ok(out)
    }

    fn do_branch(
        &mut self,
        cx: &RegionCx,
        x: usize,
        from: BlockId,
        target: BlockId,
        assigns: Vec<String>,
        loops: &mut Vec<usize>,
    ) -> Result<Vec<Stmt>, Unsupported> {
        let mut out: Vec<Stmt> = assigns.into_iter().map(Stmt::Line).collect();
        let Some(node) = self.node_of(cx.region, target) else {
            out.push(Stmt::Goto(self.goto_label(from, target)));
            return Ok(out);
        };
        let t = cx
            .nodes
            .iter()
            .position(|n| *n == node)
            .expect("node of the region");
        if cx.analysis.order[t] <= cx.analysis.order[x] {
            // A back edge: continue the loop it heads.
            if loops.last() == Some(&t) {
                out.push(Stmt::Continue);
            } else {
                out.push(Stmt::Goto(format!("{}_c", self.node_label(node))));
            }
        } else if cx.analysis.merge.contains(&t) {
            out.push(Stmt::Goto(self.node_label(node)));
        } else {
            out.extend(self.do_tree(cx, t, loops)?);
        }
        Ok(out)
    }

    /// Writes a filter region as a local function taking the exception and
    /// returning whether the handler runs; returns its name.
    fn filter_function(&mut self, filter: RegionId) -> Result<String, Unsupported> {
        let region = self.function.regions[filter.0 as usize].clone();
        let entry = self.block_at(region.start)?;
        let name = format!("__filter{}", filter.0);
        let mut stmts = Vec::new();
        if !self.function.block(entry).params.is_empty() {
            stmts.push(Stmt::Line(format!(
                "{} = exception;",
                self.slot_name(region.start, 0)
            )));
        }
        stmts.extend(self.structure_region(Some(filter), entry)?);
        structure::simplify(&mut stmts);
        let mut body = Vec::new();
        structure::print(&stmts, 1, &mut body);
        // A local function cannot capture references, ref structs or the
        // `this` of a struct.
        let mut forbidden: Vec<String> = Vec::new();
        for (index, sig) in self.cx.arg_sigs.iter().enumerate() {
            if matches!(unmodified(sig), TypeSig::ByRef(_)) || self.is_byref_like(sig) {
                forbidden.push(self.cx.arg_names[index].clone());
            }
        }
        for (index, local) in self.function.locals.iter().enumerate() {
            if local.sig.as_ref().is_some_and(|s| {
                matches!(unmodified(s), TypeSig::ByRef(_)) || self.is_byref_like(s)
            }) {
                forbidden.push(format!("l{index}"));
            }
        }
        let text = body.join("\n");
        let words: HashSet<&str> = text
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .collect();
        if let Some(name) = forbidden.iter().find(|n| words.contains(n.as_str())) {
            unsupported!(
                "exception filter that reads {name}, which a local function cannot capture"
            );
        }
        if self.cx.is_value_type && words.contains("this") {
            unsupported!("exception filter in a struct method that reads this");
        }
        if words.iter().any(|w| {
            w.starts_with('v') && w[1..].chars().all(|c| c.is_ascii_digit()) && w.len() > 1
        }) && text.contains("ref ")
        {
            unsupported!("exception filter with a ref temporary");
        }
        let mut function = vec![format!("bool {name}(object exception)"), "{".to_string()];
        function.extend(body);
        function.push("}".to_string());
        self.filter_functions.push(function);
        Ok(name)
    }

    /// The `fixed` statement head that pins what the local of a pinned
    /// region refers to.
    fn fixed_head(&mut self, region: RegionId) -> Result<String, Unsupported> {
        let local = match self.pinned_targets[&region] {
            crate::pinned::Target::Local(local) => local,
            crate::pinned::Target::String { arg, index } => {
                let name = if arg {
                    self.arg_expr(index).text
                } else {
                    format!("l{index}")
                };
                return Ok(format!(
                    "fixed (byte* __pin{} = &global::__FathomRuntime.PinTarget({name}))",
                    region.0
                ));
            }
        };
        let name = format!("l{local}");
        let slot = &self.function.locals[local as usize];
        let target = match slot.sig.as_ref().map(unmodified) {
            Some(TypeSig::ByRef(inner)) => format!(
                "&global::System.Runtime.CompilerServices.Unsafe.As<{}, byte>(ref {name})",
                self.ty(inner)?
            ),
            _ if slot.kind == StackKind::Ref => {
                format!("&global::__FathomRuntime.PinTarget({name})")
            }
            _ => unsupported!("pinned local {local} of an unexpected type"),
        };
        Ok(format!("fixed (byte* __pin{} = {target})", region.0))
    }

    fn fixed_statement(&mut self, region: RegionId) -> Result<Vec<Stmt>, Unsupported> {
        let head = self.fixed_head(region)?;
        let entry = self.block_at(self.function.regions[region.0 as usize].start)?;
        let body = self.structure_region(Some(region), entry)?;
        Ok(vec![Stmt::Try {
            head,
            body,
            handlers: Vec::new(),
        }])
    }

    /// A try region and its handlers as nested try statements.
    fn try_statement(&mut self, try_region: RegionId) -> Result<Vec<Stmt>, Unsupported> {
        let region = self.function.regions[try_region.0 as usize].clone();
        let handlers: Vec<(RegionId, Region)> = region
            .clauses
            .iter()
            .map(|clause| {
                self.function
                    .regions
                    .iter()
                    .enumerate()
                    .find(|(_, r)| {
                        r.kind != RegionKind::Try
                            && r.kind != RegionKind::Filter
                            && r.clauses == [*clause]
                    })
                    .map(|(index, r)| (RegionId(index as u32), r.clone()))
                    .ok_or_else(|| format!("clause {clause} has no handler region"))
            })
            .collect::<Result<_, _>>()?;
        let mut groups: Vec<Vec<(RegionId, Region)>> = vec![Vec::new()];
        for handler in handlers {
            let closes = matches!(handler.1.kind, RegionKind::Finally);
            groups.last_mut().unwrap().push(handler);
            if closes {
                groups.push(Vec::new());
            }
        }
        groups.retain(|group| !group.is_empty());
        let entry = self.block_at(region.start)?;
        let mut body = self.structure_region(Some(try_region), entry)?;
        for group in groups {
            let mut handler_stmts = Vec::new();
            for (handler, handler_region) in group {
                let handler_entry = self.block_at(handler_region.start)?;
                match handler_region.kind {
                    RegionKind::Catch => {
                        let token = handler_region.catch_type.unwrap_or_default();
                        let mut ty = self.ty(&self.token_sig(token)?)?;
                        if ty == "object" {
                            ty = "global::System.Exception".into();
                        }
                        let name = format!("e{}", handler.0);
                        let mut stmts = Vec::new();
                        if !self.function.block(handler_entry).params.is_empty() {
                            stmts.push(Stmt::Line(format!(
                                "{} = {name};",
                                self.slot_name(handler_region.start, 0)
                            )));
                        }
                        stmts.extend(self.structure_region(Some(handler), handler_entry)?);
                        handler_stmts.push((format!("catch ({ty} {name})"), stmts));
                    }
                    RegionKind::FilterHandler => {
                        let clause = handler_region.clauses[0];
                        let filter = self
                            .function
                            .regions
                            .iter()
                            .position(|r| r.kind == RegionKind::Filter && r.clauses == [clause])
                            .map(|index| RegionId(index as u32))
                            .ok_or("filter handler without a filter")?;
                        let function = self.filter_function(filter)?;
                        let name = format!("e{}", handler.0);
                        let mut stmts = Vec::new();
                        if !self.function.block(handler_entry).params.is_empty() {
                            stmts.push(Stmt::Line(format!(
                                "{} = {name};",
                                self.slot_name(handler_region.start, 0)
                            )));
                        }
                        stmts.extend(self.structure_region(Some(handler), handler_entry)?);
                        handler_stmts.push((
                            format!(
                                "catch (global::System.Exception {name}) when ({function}({name}))"
                            ),
                            stmts,
                        ));
                    }
                    RegionKind::Finally | RegionKind::Fault => {
                        let finally = handler_region.kind == RegionKind::Finally;
                        let end = format!("L_end_r{}", handler.0);
                        self.end_labels.insert(handler.0, end.clone());
                        let mut stmts = self.structure_region(Some(handler), handler_entry)?;
                        stmts.push(Stmt::Label(end));
                        if !finally {
                            stmts.push(Stmt::Line("throw;".into()));
                        }
                        handler_stmts
                            .push((if finally { "finally" } else { "catch" }.to_string(), stmts));
                    }
                    other => unsupported!("handler region {other:?}"),
                }
            }
            body = vec![Stmt::Try {
                head: "try".into(),
                body,
                handlers: handler_stmts,
            }];
        }
        Ok(body)
    }

    /// `T name = default;` or, for a managed pointer, a ref local to nothing.
    fn declare(&self, name: &str, sig: &TypeSig) -> Result<String, Unsupported> {
        match unmodified(sig) {
            TypeSig::ByRef(inner) => {
                let inner = self.ty(inner)?;
                Ok(format!(
                    "ref {inner} {name} = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<{inner}>();"
                ))
            }
            other => {
                // A ref struct local starts with the narrowest scope so that
                // later assignments from stack-bound values are allowed.
                let scoped = if self.is_byref_like(other) {
                    "scoped "
                } else {
                    ""
                };
                Ok(format!("{scoped}{} {name} = default;", self.ty(other)?))
            }
        }
    }

    /// Whether a custom attribute whose type is named `name` is on `parent`
    /// in `module`.
    fn has_attribute_on(&self, module: ModuleId, parent: Token, name: &str) -> bool {
        let loaded = self.universe.module(module);
        let tables = &loaded.metadata().tables;
        let Some(rows) = loaded.relations.custom_attributes.get(&parent) else {
            return false;
        };
        rows.iter().any(|&rid| {
            let Ok(row) = CustomAttributeRow::read(tables, rid) else {
                return false;
            };
            let owner = match row.constructor.table_id() {
                Some(TableId::MemberRef) => MemberRefRow::read(tables, row.constructor.rid())
                    .ok()
                    .map(|r| r.class),
                Some(TableId::MethodDef) => loaded
                    .relations
                    .method_owner
                    .get(&row.constructor.rid())
                    .map(|&o| Token::new(TableId::TypeDef, o)),
                _ => None,
            };
            owner
                .and_then(|owner| self.universe.full_name(module, owner))
                .is_some_and(|(_, names)| names.last() == Some(&name.as_bytes()))
        })
    }

    /// Whether `sig` is a ref struct (TypedReference, ArgIterator, Span, or a
    /// type marked IsByRefLike).
    fn is_byref_like(&self, sig: &TypeSig) -> bool {
        let token = match unmodified(sig) {
            TypeSig::Primitive(Primitive::TypedReference) => return true,
            TypeSig::Type(_, token) => *token,
            TypeSig::GenericInst(generic, _) => match &**generic {
                TypeSig::Type(_, token) => *token,
                _ => return false,
            },
            _ => return false,
        };
        let Ok(id) = self
            .universe
            .resolve_type_token(self.cx.universe_module, token)
        else {
            return false;
        };
        self.has_attribute_on(
            id.module,
            Token::new(TableId::TypeDef, id.rid),
            "IsByRefLikeAttribute",
        )
    }

    fn slot_sig(&self, ty: &Ty) -> Result<TypeSig, Unsupported> {
        if let Some(sig) = &ty.sig {
            return Ok(unmodified(sig).clone());
        }
        Ok(match ty.kind {
            StackKind::I4 => int(),
            StackKind::I8 => prim(Primitive::I8),
            StackKind::I => prim(Primitive::IntPtr),
            StackKind::F => prim(Primitive::R8),
            StackKind::Ref => prim(Primitive::Object),
            other => unsupported!("a stack slot of category {other:?} without a type"),
        })
    }

    /// Whether C# could see `out` argument `n` unassigned: a path reaches
    /// `return`, or a read through it, before a store through it, or its
    /// address is used other than to store through, read through or pass
    /// on (to an `out` parameter, say). Handlers start with nothing
    /// assigned.
    fn returns_before_use(&self, n: u16) -> bool {
        let f = &self.function;
        let address: HashSet<ValueId> = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i.op, Op::LdArg(a) if a == n))
            .filter_map(|i| i.result)
            .collect();
        // What each block does first through the address: assign (true)
        // or read (false).
        let mut first: Vec<Option<bool>> = vec![None; f.blocks.len()];
        for (b, block) in f.blocks.iter().enumerate() {
            for (j, inst) in block.insts.iter().enumerate() {
                if matches!(inst.op, Op::LdArgA(a) | Op::StArg(a) if a == n) {
                    return true;
                }
                for (k, arg) in inst.args.iter().enumerate() {
                    if !address.contains(arg) {
                        continue;
                    }
                    // The address must be loaded right for the store: one
                    // held across other statements becomes a ref local,
                    // which C# rejects for an unassigned out parameter.
                    let loaded = block.insts[..j]
                        .iter()
                        .rposition(|i| i.result == Some(*arg));
                    let direct = loaded.is_some_and(|i| {
                        block.insts[i + 1..j].iter().all(|x| {
                            matches!(
                                x.op,
                                Op::Const(_)
                                    | Op::LdArg(_)
                                    | Op::LdLoc(_)
                                    | Op::LdLocA(_)
                                    | Op::LdArgA(_)
                                    | Op::LdToken(_)
                                    | Op::LdFld(_)
                                    | Op::LdSFld(_)
                                    | Op::Binary(_)
                                    | Op::Unary(_)
                                    | Op::Compare(_)
                                    | Op::Conv { .. }
                            )
                        })
                    });
                    let assigns = match inst.op {
                        Op::StInd(_) | Op::StObj(_) | Op::InitObj(_) if k == 0 && direct => true,
                        Op::Call { .. } | Op::CallIndirect { .. } if direct => true,
                        Op::LdInd(_) | Op::LdObj(_) if direct => false,
                        _ => return true,
                    };
                    first[b].get_or_insert(assigns);
                }
            }
            let edge_args = block
                .terminator
                .edges()
                .into_iter()
                .flat_map(|e| e.args.iter().copied());
            if block
                .terminator
                .operands()
                .into_iter()
                .chain(edge_args)
                .any(|v| address.contains(&v))
            {
                return true;
            }
        }
        let mut seen = vec![false; f.blocks.len()];
        let mut work = vec![0usize];
        for region in &f.regions {
            if !matches!(region.kind, RegionKind::Try | RegionKind::Pinned)
                && let Some(first) = f.blocks.iter().position(|b| b.il_start == region.start)
            {
                work.push(first);
            }
        }
        while let Some(b) = work.pop() {
            if seen[b] {
                continue;
            }
            seen[b] = true;
            match first[b] {
                Some(true) => continue,
                Some(false) => return true,
                None => {}
            }
            if matches!(f.blocks[b].terminator, Terminator::Return(_)) {
                return true;
            }
            for s in f.blocks[b].terminator.successors() {
                work.push(s.0 as usize);
            }
        }
        false
    }

    fn slot_name(&self, block_start: u32, index: usize) -> String {
        format!("s{block_start:x}_{index}")
    }

    fn label(&self, block: BlockId) -> String {
        format!("L_{:04x}", self.function.block(block).il_start)
    }

    fn write_region(&mut self, region: Option<RegionId>) -> Result<(), Unsupported> {
        enum Item {
            Block(usize),
            Try(usize),
        }
        let mut items: Vec<(u32, Item)> = Vec::new();
        for (index, block) in self.function.blocks.iter().enumerate() {
            if block.region == region {
                items.push((block.il_start, Item::Block(index)));
            }
        }
        for (index, child) in self.function.regions.iter().enumerate() {
            if child.parent == region && matches!(child.kind, RegionKind::Try | RegionKind::Pinned)
            {
                items.push((child.start, Item::Try(index)));
            }
        }
        items.sort_by_key(|(start, item)| (*start, matches!(item, Item::Block(_))));
        for (_, item) in items {
            match item {
                Item::Block(index) => self.write_block(BlockId(index as u32))?,
                Item::Try(index) if self.function.regions[index].kind == RegionKind::Pinned => {
                    let id = RegionId(index as u32);
                    let start = self.function.regions[index].start;
                    self.line(format!("L_{start:04x}_r{index}: ;"));
                    let head = self.fixed_head(id)?;
                    self.line(head);
                    self.line("{");
                    self.indent += 1;
                    self.write_region(Some(id))?;
                    self.indent -= 1;
                    self.line("}");
                }
                Item::Try(index) => self.write_try(RegionId(index as u32))?,
            }
        }
        Ok(())
    }

    fn write_try(&mut self, try_region: RegionId) -> Result<(), Unsupported> {
        let region = self.function.regions[try_region.0 as usize].clone();
        self.line(format!("L_{:04x}_r{}: ;", region.start, try_region.0));
        // Clauses are listed innermost first; C# can put several catches and
        // one finally on a try, so open a new try around them as needed.
        let handlers: Vec<(RegionId, Region)> = region
            .clauses
            .iter()
            .map(|clause| {
                self.function
                    .regions
                    .iter()
                    .enumerate()
                    .find(|(_, r)| {
                        r.kind != RegionKind::Try
                            && r.kind != RegionKind::Filter
                            && r.clauses == [*clause]
                    })
                    .map(|(index, r)| (RegionId(index as u32), r.clone()))
                    .ok_or_else(|| format!("clause {clause} has no handler region"))
            })
            .collect::<Result<_, _>>()?;
        let mut groups: Vec<Vec<(RegionId, Region)>> = vec![Vec::new()];
        for handler in handlers {
            let closes = matches!(handler.1.kind, RegionKind::Finally);
            groups.last_mut().unwrap().push(handler);
            if closes {
                groups.push(Vec::new());
            }
        }
        groups.retain(|group| !group.is_empty());
        for _ in 0..groups.len() {
            self.line("try");
            self.line("{");
            self.indent += 1;
        }
        self.write_region(Some(try_region))?;
        for group in groups {
            self.indent -= 1;
            self.line("}");
            for (handler, region) in group {
                match region.kind {
                    RegionKind::Catch => {
                        let token = region.catch_type.unwrap_or_default();
                        let mut ty = self.ty(&self.token_sig(token)?)?;
                        if ty == "object" {
                            ty = "global::System.Exception".into();
                        }
                        let name = format!("e{}", handler.0);
                        self.line(format!("catch ({ty} {name})"));
                        self.line("{");
                        self.indent += 1;
                        let entry = self.block_at(region.start)?;
                        let slot = self.slot_name(region.start, 0);
                        if !self.function.block(entry).params.is_empty() {
                            self.line(format!("{slot} = {name};"));
                        }
                        self.write_region(Some(handler))?;
                        self.indent -= 1;
                        self.line("}");
                    }
                    RegionKind::Finally | RegionKind::Fault => {
                        let finally = region.kind == RegionKind::Finally;
                        self.line(if finally { "finally" } else { "catch" });
                        self.line("{");
                        self.indent += 1;
                        let end = format!("L_end_r{}", handler.0);
                        self.end_labels.insert(handler.0, end.clone());
                        self.write_region(Some(handler))?;
                        self.line(format!("{end}: ;"));
                        if !finally {
                            self.line("throw;");
                        }
                        self.indent -= 1;
                        self.line("}");
                    }
                    other => unsupported!("handler region {other:?}"),
                }
            }
        }
        Ok(())
    }

    fn block_at(&self, offset: u32) -> Result<BlockId, Unsupported> {
        self.function
            .blocks
            .iter()
            .position(|b| b.il_start == offset)
            .map(|index| BlockId(index as u32))
            .ok_or_else(|| format!("no block at IL_{offset:04x}"))
    }

    fn token_sig(&self, token: Token) -> Result<TypeSig, Unsupported> {
        match token.table_id() {
            Some(TableId::TypeSpec) => {
                let module = self.universe.module(self.cx.universe_module);
                let row = TypeSpecRow::read(&module.metadata().tables, token.rid())
                    .map_err(|e| e.to_string())?;
                let blob = module
                    .metadata()
                    .blobs
                    .get(row.signature.0)
                    .map_err(|e| e.to_string())?;
                sig::type_spec(blob).map_err(|e| e.to_string())
            }
            Some(TableId::TypeDef | TableId::TypeRef) => {
                if let Some(primitive) =
                    crate::names::primitive_named(self.universe, self.cx.universe_module, token)
                {
                    return Ok(TypeSig::Primitive(primitive));
                }
                let kind = match self
                    .universe
                    .resolve_type_token(self.cx.universe_module, token)
                {
                    Ok(id) if self.universe.is_value_type(id).unwrap_or(false) => {
                        TypeKind::ValueType
                    }
                    Ok(_) => TypeKind::Class,
                    Err(_) => TypeKind::Unspecified,
                };
                Ok(TypeSig::Type(kind, token))
            }
            _ => unsupported!("token {:#010x} is not a type", token.0),
        }
    }

    /// The values a variable of type `ty` holds as an `int` on the stack,
    /// for the integer and enum types a switch may test.
    fn switch_domain(&self, ty: &Ty) -> Option<(i64, i64)> {
        let sig = ty.sig.as_ref()?;
        let primitive = match unmodified(sig) {
            TypeSig::Primitive(p) => *p,
            other => self.enum_underlying(other)?,
        };
        Some(match primitive {
            Primitive::I1 => (i8::MIN.into(), i8::MAX.into()),
            Primitive::U1 => (0, u8::MAX.into()),
            Primitive::I2 => (i16::MIN.into(), i16::MAX.into()),
            Primitive::U2 | Primitive::Char => (0, u16::MAX.into()),
            Primitive::I4 | Primitive::U4 => (i32::MIN.into(), i32::MAX.into()),
            _ => return None,
        })
    }

    /// The case label of `k`, a switched `int` stack value, for a switch
    /// on a variable of type `sig`.
    fn case_label(&self, sig: Option<&TypeSig>, k: i64) -> String {
        let Some(sig) = sig else {
            return k.to_string();
        };
        match unmodified(sig) {
            TypeSig::Primitive(Primitive::Char) => {
                crate::names::char_literal(k as u16).unwrap_or_else(|| format!("(char){k}"))
            }
            TypeSig::Primitive(Primitive::U4) => (k as u32).to_string(),
            TypeSig::Primitive(_) => k.to_string(),
            other => {
                if let Some(member) = self.enum_member_text(other, k.into(), true) {
                    return member;
                }
                let value = match self.enum_underlying(other) {
                    Some(Primitive::U4) => (k as u32).to_string(),
                    _ => k.to_string(),
                };
                match self.ty(other) {
                    Ok(ty) if value.starts_with('-') => format!("({ty})({value})"),
                    Ok(ty) => format!("({ty}){value}"),
                    Err(_) => value,
                }
            }
        }
    }

    /// The enum underlying primitive of a value type signature, if it is an enum.
    fn enum_underlying(&self, sig: &TypeSig) -> Option<Primitive> {
        let TypeSig::Type(_, token) = unmodified(sig) else {
            return None;
        };
        let id = self
            .universe
            .resolve_type_token(self.cx.universe_module, *token)
            .ok()?;
        match self.universe.enum_underlying(id).ok()?? {
            TypeSig::Primitive(p) => Some(p),
            _ => None,
        }
    }

    fn is_reference_type(&self, sig: &TypeSig) -> bool {
        match unmodified(sig) {
            TypeSig::Primitive(Primitive::String | Primitive::Object) => true,
            TypeSig::SzArray(_) | TypeSig::Array(..) => true,
            TypeSig::Type(TypeKind::Class, _) => true,
            TypeSig::GenericInst(generic, _) => self.is_reference_type(generic),
            TypeSig::Type(_, token) => self
                .universe
                .resolve_type_token(self.cx.universe_module, *token)
                .is_ok_and(|id| !self.universe.is_value_type(id).unwrap_or(true)),
            _ => false,
        }
    }

    // ----- blocks -----

    /// The statements of a block and how it ends.
    fn block_code(&mut self, block_id: BlockId) -> Result<(Vec<String>, Term), Unsupported> {
        let block = self.function.block(block_id).clone();
        // Block parameters read their stack slot.
        for (index, param) in block.params.iter().enumerate() {
            let name = self.slot_name(block.il_start, index);
            let ty = self.slot_sig(&self.function.value(*param).ty)?;
            let mut expr = if self.is_this_value(*param) {
                Expr::new("this", Some(ty.clone()))
            } else {
                Expr::local(name, Some(ty.clone()))
            };
            if matches!(ty, TypeSig::ByRef(_)) {
                expr.byref = true;
            }
            self.temps.insert(*param, expr);
        }
        self.pending.clear();
        self.consumer.clear();
        for (index, inst) in block.insts.iter().enumerate() {
            for arg in &inst.args {
                self.consumer.insert(*arg, index);
            }
        }
        for operand in block.terminator.operands() {
            self.consumer.insert(operand, block.insts.len());
        }
        let saved_lines = std::mem::take(&mut self.lines);
        let saved_indent = std::mem::replace(&mut self.indent, 0);
        let result = (|| {
            for (index, inst) in block.insts.iter().enumerate() {
                self.current = index;
                self.write_inst(inst)?;
            }
            self.term(block_id, &block)
        })();
        let lines = std::mem::replace(&mut self.lines, saved_lines);
        self.indent = saved_indent;
        Ok((lines, result?))
    }

    /// The goto form of a block, for regions that cannot be structured.
    fn write_block(&mut self, block_id: BlockId) -> Result<(), Unsupported> {
        let label = self.label(block_id);
        self.line(format!("{label}: ;"));
        let (lines, term) = self.block_code(block_id)?;
        for line in lines {
            self.line(line);
        }
        let goto =
            |this: &Self, target: BlockId| format!("goto {};", this.goto_label(block_id, target));
        match term {
            Term::Goto(assigns, target) => {
                for line in assigns {
                    self.line(line);
                }
                self.line(goto(self, target));
            }
            Term::Branch { cond, taken, fall } => {
                self.line(format!("if ({cond})"));
                self.line("{");
                self.indent += 1;
                for line in taken.0 {
                    self.line(line);
                }
                self.line(goto(self, taken.1));
                self.indent -= 1;
                self.line("}");
                for line in fall.0 {
                    self.line(line);
                }
                self.line(goto(self, fall.1));
            }
            Term::Switch {
                value,
                labels,
                cases,
                default,
            } => {
                self.line(format!("switch ({value})"));
                self.line("{");
                self.indent += 1;
                for (label, (assigns, target)) in labels.into_iter().zip(cases) {
                    self.line(format!("case {label}:"));
                    self.indent += 1;
                    for line in assigns {
                        self.line(line);
                    }
                    self.line(goto(self, target));
                    self.indent -= 1;
                }
                self.indent -= 1;
                self.line("}");
                for line in default.0 {
                    self.line(line);
                }
                self.line(goto(self, default.1));
            }
            Term::Lines(lines) => {
                for line in lines {
                    self.line(line);
                }
            }
        }
        Ok(())
    }

    /// Collects operands. Values on top of the pending stack are inlined; IL
    /// consumers always take the top of the evaluation stack, so whatever stays
    /// pending below was computed earlier and is written before the next
    /// statement. A pending operand that is not on top is stored together with
    /// everything below it, unless it is a constant or a stable load.
    fn operands(&mut self, values: &[ValueId]) -> Result<Vec<Expr>, Unsupported> {
        let mut inline = vec![false; values.len()];
        let mut top = self.pending.len();
        for (index, value) in values.iter().enumerate().rev() {
            if top > 0 && self.pending[top - 1].0 == *value {
                inline[index] = true;
                top -= 1;
            } else if self
                .initializers
                .iter()
                .any(|i| i.array == *value && i.elements.len() == i.length)
            {
                inline[index] = true;
            } else {
                break;
            }
        }
        let mut exprs = Vec::with_capacity(values.len());
        for (index, value) in values.iter().enumerate() {
            if let Some(expr) = self.take_initializer(*value)? {
                exprs.push(expr);
                continue;
            }
            match self.pending.iter().position(|(v, _)| v == value) {
                Some(position) if inline[index] || self.deferrable.contains(value) => {
                    exprs.push(self.pending.remove(position).1);
                }
                Some(position) => {
                    self.flush_until(position + 1)?;
                    match self.pending.iter().position(|(v, _)| v == value) {
                        Some(position) => exprs.push(self.pending.remove(position).1),
                        None => exprs.push(
                            self.temps
                                .get(value)
                                .cloned()
                                .ok_or_else(|| format!("value v{} has no expression", value.0))?,
                        ),
                    }
                }
                None => {
                    exprs.push(
                        self.temps
                            .get(value)
                            .cloned()
                            .ok_or_else(|| format!("value v{} has no expression", value.0))?,
                    );
                }
            }
        }
        Ok(exprs)
    }

    /// Materialises the first `count` pending values into temporaries. A
    /// constant or a load of a slot nothing writes evaluates the same later,
    /// so it stays pending instead.
    fn flush_until(&mut self, count: usize) -> Result<(), Unsupported> {
        let flushed: Vec<(ValueId, Expr)> = self.pending.drain(..count).collect();
        let mut kept = Vec::new();
        for (value, expr) in flushed {
            if self.deferrable.contains(&value) {
                kept.push((value, expr));
            } else {
                self.materialize(value, expr)?;
            }
        }
        kept.append(&mut self.pending);
        self.pending = kept;
        Ok(())
    }

    fn materialize(&mut self, value: ValueId, expr: Expr) -> Result<(), Unsupported> {
        self.flush_initializers()?;
        let name = format!("v{}", value.0);
        if expr.byref {
            let inner = match &expr.ty {
                Some(TypeSig::ByRef(inner)) => self.ty(inner)?,
                Some(other) => self.ty(other)?,
                None => unsupported!("an address of unknown type"),
            };
            self.line(format!("ref {inner} {name} = ref {};", expr.text));
        } else {
            let ty = match &expr.ty {
                Some(sig) => self.ty(sig)?,
                None => "object".into(),
            };
            self.line(format!("{ty} {name} = {};", expr.text));
        }
        self.temps.insert(
            value,
            Expr {
                text: name,
                ty: expr.ty,
                byref: expr.byref,
                uses_locals: true,
                flippable_eq: false,
            },
        );
        Ok(())
    }

    /// Records a value's expression: inlined later if it has one use in this
    /// block, written to a temporary now otherwise.
    fn produce(&mut self, value: ValueId, expr: Expr, inst_op: &Op) -> Result<(), Unsupported> {
        let uses = self.uses[value.0 as usize];
        if uses == 0 {
            let pure = matches!(
                inst_op,
                Op::Const(_)
                    | Op::LdArg(_)
                    | Op::LdLoc(_)
                    | Op::LdArgA(_)
                    | Op::LdLocA(_)
                    | Op::LdFtn(_)
                    | Op::SizeOf(_)
            );
            if !pure {
                self.flush_until(self.pending.len())?;
                self.line(format!("_ = {};", expr.text));
            }
            return Ok(());
        }
        let stable = match inst_op {
            Op::Const(_) => true,
            // A struct's `this` is a reference that never changes.
            Op::LdArg(n) => {
                self.stable_args.contains(n) && (!expr.byref || self.is_struct_this(value))
            }
            Op::LdLoc(n) => self.stable_locals.contains(n) && !expr.byref,
            _ => false,
        };
        // The address of a local, an argument or a static field never changes,
        // and neither does a load of a slot nothing writes: every use can
        // repeat the expression instead of sharing a temporary.
        let alias = matches!(inst_op, Op::LdLocA(_) | Op::LdArgA(_) | Op::LdSFldA(_))
            || (stable && !matches!(inst_op, Op::Const(Constant::String(_))));
        if alias && (uses > 1 || self.edge_uses.contains(&value)) {
            self.temps.insert(value, expr);
            return Ok(());
        }
        if stable && uses == 1 && !self.edge_uses.contains(&value) {
            self.deferrable.insert(value);
        }
        // ldflda on an object, ldelema and unbox check their operands when
        // they run; C# checks an assignment target only when it stores. Such
        // an address is inlined only into the instruction right after it.
        let checks_early = match inst_op {
            Op::LdElemA(_) | Op::Unbox(_) => true,
            Op::LdFldA(_) => self.object_field_address,
            _ => false,
        };
        let far = self
            .consumer
            .get(&value)
            .is_none_or(|&consumer| consumer != self.current + 1);
        let must_store = uses > 1
            || self.edge_uses.contains(&value)
            || matches!(inst_op, Op::LocAlloc)
            || (checks_early && far);
        if must_store {
            self.flush_until(self.pending.len())?;
            self.materialize(value, expr)
        } else {
            self.pending.push((value, expr));
            Ok(())
        }
    }

    /// Writes a statement; everything still pending was computed before it.
    fn statement(&mut self, text: String) -> Result<(), Unsupported> {
        self.flush_until(self.pending.len())?;
        self.flush_initializers()?;
        self.line(text);
        Ok(())
    }

    /// Writes arrays still being filled as a creation and element stores.
    fn flush_initializers(&mut self) -> Result<(), Unsupported> {
        let initializers = std::mem::take(&mut self.initializers);
        // Values computed before the first array was created come first.
        if let Some(first) = initializers.first() {
            self.flush_until(first.mark.min(self.pending.len()))?;
        }
        for init in initializers {
            let name = format!("v{}", init.array.0);
            let array_type = self.ty(&TypeSig::SzArray(Box::new(init.element.clone())))?;
            self.line(format!("{array_type} {name} = {};", init.creation));
            for (index, element) in init.elements.iter().enumerate() {
                self.line(format!("{name}[{index}] = {element};"));
            }
            self.temps.insert(
                init.array,
                Expr {
                    text: name,
                    ty: Some(TypeSig::SzArray(Box::new(init.element))),
                    byref: false,
                    uses_locals: true,
                    flippable_eq: false,
                },
            );
        }
        Ok(())
    }

    /// The expression of a completed initializer, if `value` is one.
    fn take_initializer(&mut self, value: ValueId) -> Result<Option<Expr>, Unsupported> {
        let Some(position) = self.initializers.iter().position(|i| i.array == value) else {
            return Ok(None);
        };
        if self.initializers[position].elements.len() != self.initializers[position].length {
            self.flush_initializers()?;
            return Ok(None);
        }
        let init = self.initializers.remove(position);
        let array_type = self.ty(&TypeSig::SzArray(Box::new(init.element.clone())))?;
        let text = format!("new {array_type} {{ {} }}", init.elements.join(", "));
        let mut expr = Expr::new(text, Some(TypeSig::SzArray(Box::new(init.element))));
        expr.uses_locals = init.uses_locals;
        Ok(Some(expr))
    }

    // ----- conversions -----

    /// `sig` with a named System primitive (`valuetype System.Boolean`)
    /// written as the primitive.
    fn canonical(&self, sig: &TypeSig) -> TypeSig {
        match unmodified(sig) {
            TypeSig::Type(_, token) => {
                match crate::names::primitive_named(self.universe, self.cx.universe_module, *token)
                {
                    Some(primitive) => TypeSig::Primitive(primitive),
                    None => unmodified(sig).clone(),
                }
            }
            other => other.clone(),
        }
    }

    /// `expr` as a value of type `target`.
    fn convert(&self, expr: &Expr, target: &TypeSig) -> Result<String, Unsupported> {
        let target = &self.canonical(target);
        let canonical_from = expr.ty.as_ref().map(|t| self.canonical(t));
        let expr = &Expr {
            ty: canonical_from,
            ..expr.clone()
        };
        if let Some(TypeSig::ByRef(inner)) = expr.ty.as_ref().map(unmodified)
            && matches!(
                target,
                TypeSig::Ptr(_) | TypeSig::Primitive(Primitive::IntPtr | Primitive::UIntPtr)
            )
        {
            // A managed pointer handed on as an unmanaged one (the IL relies
            // on the target being pinned or not movable).
            let inner_text = self.ty(inner)?;
            return Ok(format!(
                "(({})global::System.Runtime.CompilerServices.Unsafe.AsPointer<{inner_text}>(ref {}))",
                self.ty(target)?,
                expr.text
            ));
        }
        if expr.byref {
            // Reading through an address gives the variable's value.
            if let Some(TypeSig::ByRef(inner)) = &expr.ty {
                let read = Expr {
                    byref: false,
                    ty: Some((**inner).clone()),
                    ..expr.clone()
                };
                return self.convert(&read, target);
            }
            return Ok(expr.text.clone());
        }
        if let Some(token) = expr.text.strip_prefix("__field:") {
            let token = u32::from_str_radix(token, 16).map_err(|e| e.to_string())?;
            return self.member_handle(Token(token));
        }
        if expr.text.starts_with("__ftn:") || expr.text.starts_with("__vftn:") {
            unsupported!("a method or field handle outside the patterns C# can express");
        }
        if expr.ty.is_none() && expr.text != "null" {
            // A value of a type this module cannot name, such as a runtime handle.
            return Ok(expr.text.clone());
        }
        let Some(from) = expr.ty.as_ref().map(unmodified) else {
            // The null literal.
            return Ok(
                if matches!(target, TypeSig::Ptr(_) | TypeSig::FnPtr(_))
                    || self.is_reference_type(target)
                {
                    format!("({})null", self.ty(target)?)
                } else {
                    "default".into()
                },
            );
        };
        if from == target {
            return Ok(expr.text.clone());
        }
        let target_text = self.ty(target)?;
        let is_bool = |s: &TypeSig| matches!(s, TypeSig::Primitive(Primitive::Bool));
        let numeric = |s: &TypeSig| {
            matches!(
                s,
                TypeSig::Primitive(
                    Primitive::Char
                        | Primitive::I1
                        | Primitive::U1
                        | Primitive::I2
                        | Primitive::U2
                        | Primitive::I4
                        | Primitive::U4
                        | Primitive::I8
                        | Primitive::U8
                        | Primitive::R4
                        | Primitive::R8
                        | Primitive::IntPtr
                        | Primitive::UIntPtr
                )
            ) || self.enum_underlying(s).is_some()
        };
        if is_bool(target) {
            match expr.text.as_str() {
                "0" => return Ok("false".into()),
                "1" => return Ok("true".into()),
                _ => {}
            }
            if numeric(from) {
                return Ok(format!("({} != 0)", paren(&self.cast_numeric(expr, from)?)));
            }
            if matches!(from, TypeSig::Ptr(_)) {
                return Ok(format!("({} != null)", paren(&expr.text)));
            }
            return Ok(format!("({} != null)", paren(&expr.text)));
        }
        if is_bool(from) {
            let as_int = format!("({} ? 1 : 0)", paren(&expr.text));
            return Ok(if matches!(target, TypeSig::Primitive(Primitive::I4)) {
                as_int
            } else {
                self.unchecked(format!("({target_text})({as_int})"))
            });
        }
        if let TypeSig::Var(_) | TypeSig::MVar(_) = target {
            return Ok(format!("({target_text})(object)({})", expr.text));
        }
        if matches!(from, TypeSig::Var(_) | TypeSig::MVar(_))
            && !matches!(
                target,
                TypeSig::Primitive(Primitive::Object) | TypeSig::Ptr(_)
            )
        {
            return Ok(format!("({target_text})(object)({})", expr.text));
        }
        // An integer constant as an enum: the member of that value.
        if self.enum_underlying(target).is_some()
            && !matches!(from, TypeSig::Primitive(Primitive::R4 | Primitive::R8))
            && let Some(value) = integer_literal(&expr.text)
            && let Some(member) = self.enum_member_text(target, value, true)
        {
            return Ok(member);
        }
        if numeric(target) && numeric(from) {
            // IL conversions never check overflow unless they say so. One
            // that cannot overflow needs no unchecked.
            let text = format!("({target_text})({})", expr.text);
            if self.never_overflows(from, target) {
                // A literal still prints as one of the type.
                let typed = self.unchecked(text.clone());
                return Ok(if typed.starts_with("unchecked(") {
                    format!("({text})")
                } else {
                    typed
                });
            }
            return Ok(self.unchecked(text));
        }
        Ok(format!("({target_text})({})", expr.text))
    }

    /// `expr` as the value assigned to a variable, field, array element or
    /// return value of type `target`: as `convert` writes it, without a
    /// cast C# makes implicitly there. Assignment binds the same whatever
    /// the value's static type, so an implicit conversion needs no cast:
    /// a cast to object (boxing or a reference conversion: C# allows no
    /// other cast to object), the null literal, or a class converted to
    /// one of its base classes.
    fn assigned(&self, expr: &Expr, target: &TypeSig) -> Result<String, Unsupported> {
        let text = self.convert(expr, target)?;
        let target = self.canonical(target);
        if text.ends_with(")null") && text.starts_with('(') && self.is_reference_type(&target) {
            let ty = &text[1..text.len() - ")null".len()];
            if !ty.contains(['(', ')']) {
                return Ok("null".into());
            }
        }
        if target == prim(Primitive::Object)
            && let Some(inner) = text.strip_prefix("(object)")
            && structure::wrapped(inner)
        {
            return Ok(inner[1..inner.len() - 1].to_string());
        }
        if !expr.byref
            && text != expr.text
            && let (Some(from), TypeSig::Type(_, target_token)) = (expr.ty.as_ref(), &target)
            && let TypeSig::Type(_, from_token) = self.canonical(from)
            && let Some(chain) = self.class_chain(from_token)
            && let Ok(target_id) = self
                .universe
                .resolve_type_token(self.cx.universe_module, *target_token)
            && chain.contains(&target_id)
            && text == format!("({})({})", self.ty(&target)?, expr.text)
        {
            return Ok(expr.text.clone());
        }
        Ok(text)
    }

    /// [`Self::assigned`], marked for the last pass when the target is of
    /// the value's own delegate type (see `usings::method_group`): a
    /// delegate creation over an instance method's group that lands there,
    /// even after tidy folds a local into it, is then written as the group,
    /// which C# converts to that type as `new D(x.M)` creates it. Only for
    /// targets that stay where they are (fields, elements, returns,
    /// arguments of a call one method takes), never a local tidy could
    /// move into another use.
    fn assigned_group(
        &self,
        expr: &Expr,
        target: &TypeSig,
        locals: bool,
    ) -> Result<String, Unsupported> {
        let text = self.assigned(expr, target)?;
        let target = self.canonical(target);
        // What can become a creation there: one, or (as an argument, with
        // `locals`) a local the body writer made up, which tidy may replace
        // with its value. A named variable stays what it is, and a field
        // store keeps its plain value, which the constructor pass reads.
        let generated = |t: &str| {
            let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
            t.strip_prefix('l').is_some_and(digits)
                || t.strip_prefix('v').is_some_and(digits)
                || t.strip_prefix('s').is_some_and(|r| {
                    r.split_once('_').is_some_and(|(o, i)| {
                        !o.is_empty() && o.bytes().all(|b| b.is_ascii_hexdigit()) && digits(i)
                    })
                })
        };
        if expr.byref
            || expr.ty.as_ref().map(|t| self.canonical(t)) != Some(target.clone())
            || !self.is_delegate(&target)
            || text.contains('\u{2}')
            || !(text.contains(crate::usings::METHOD_GROUP) || locals && generated(&text))
        {
            return Ok(text);
        }
        Ok(format!("{}({text})", crate::usings::GROUP_SLOT))
    }

    /// Whether `sig` names a delegate type.
    fn is_delegate(&self, sig: &TypeSig) -> bool {
        let token = match unmodified(sig) {
            TypeSig::Type(_, token) => *token,
            TypeSig::GenericInst(generic, _) => match &**generic {
                TypeSig::Type(_, token) => *token,
                _ => return false,
            },
            _ => return false,
        };
        self.class_chain(token).is_some_and(|chain| {
            chain
                .iter()
                .any(|&id| self.universe.type_name(id) == "System.MulticastDelegate")
        })
    }

    /// The constant `value` of enum `sig` as its members: `E.A`, or for a
    /// `[Flags]` enum `(E.A | E.B)`. With `wrap`, `value` is first taken
    /// modulo the enum's underlying type, as an IL conversion does; without,
    /// it must be in its range.
    fn enum_member_text(&self, sig: &TypeSig, value: i128, wrap: bool) -> Option<String> {
        let TypeSig::Type(_, token) = unmodified(sig) else {
            return None;
        };
        let id = self
            .universe
            .resolve_type_token(self.cx.universe_module, *token)
            .ok()?;
        let underlying = self.enum_underlying(sig)?;
        let (bits, signed) = match underlying {
            Primitive::I1 => (8, true),
            Primitive::U1 => (8, false),
            Primitive::I2 => (16, true),
            Primitive::U2 | Primitive::Char => (16, false),
            Primitive::I4 => (32, true),
            Primitive::U4 => (32, false),
            Primitive::I8 => (64, true),
            Primitive::U8 => (64, false),
            _ => return None,
        };
        let (low, high) = if signed {
            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
        } else {
            (0, (1i128 << bits) - 1)
        };
        let value = if wrap {
            let modulus = 1i128 << bits;
            let unsigned = value.rem_euclid(modulus);
            if signed && unsigned > high {
                unsigned - modulus
            } else {
                unsigned
            }
        } else if (low..=high).contains(&value) {
            value
        } else {
            return None;
        };
        let members = crate::decl::enum_members(self.universe, id, value)?;
        let ty = self.ty(sig).ok()?;
        let parts: Vec<String> = members.iter().map(|m| format!("{ty}.{m}")).collect();
        Some(if parts.len() == 1 {
            parts[0].clone()
        } else {
            format!("({})", parts.join(" | "))
        })
    }

    /// Whether converting a `from` to a `target` (numeric types or enums)
    /// never overflows, so a constant converts without `unchecked`: every
    /// value of `from` is one of `target`, or `target` is a float type
    /// (out-of-range constants become infinities there, not errors).
    fn never_overflows(&self, from: &TypeSig, target: &TypeSig) -> bool {
        let primitive = |sig: &TypeSig| match unmodified(sig) {
            TypeSig::Primitive(p) => Some(*p),
            other => self.enum_underlying(other),
        };
        let (Some(from), Some(target)) = (primitive(from), primitive(target)) else {
            return false;
        };
        let range = |p: Primitive| -> Option<(i128, i128)> {
            Some(match p {
                Primitive::I1 => (i8::MIN.into(), i8::MAX.into()),
                Primitive::U1 => (0, u8::MAX.into()),
                Primitive::I2 => (i16::MIN.into(), i16::MAX.into()),
                Primitive::U2 | Primitive::Char => (0, u16::MAX.into()),
                Primitive::I4 => (i32::MIN.into(), i32::MAX.into()),
                Primitive::U4 => (0, u32::MAX.into()),
                Primitive::I8 => (i64::MIN.into(), i64::MAX.into()),
                Primitive::U8 => (0, u64::MAX.into()),
                _ => return None,
            })
        };
        if matches!(target, Primitive::R4 | Primitive::R8) {
            return range(from).is_some() || matches!(from, Primitive::R4 | Primitive::R8);
        }
        match (range(from), range(target)) {
            (Some((from_low, from_high)), Some((low, high))) => {
                low <= from_low && from_high <= high
            }
            _ => false,
        }
    }

    /// A numeric operand as an integer that `!= 0` accepts.
    fn cast_numeric(&self, expr: &Expr, from: &TypeSig) -> Result<String, Unsupported> {
        Ok(match self.enum_underlying(from) {
            Some(p) => self.unchecked(format!("({})({})", TypeNamer::primitive(p), expr.text)),
            None => expr.text.clone(),
        })
    }

    /// An operand normalised to the IL stack category `kind`.
    fn as_kind(&self, expr: &Expr, kind: StackKind) -> Result<String, Unsupported> {
        let target = match kind {
            StackKind::I4 => int(),
            StackKind::I8 => prim(Primitive::I8),
            StackKind::I => prim(Primitive::IntPtr),
            StackKind::F => match expr.ty.as_ref().map(unmodified) {
                Some(TypeSig::Primitive(Primitive::R4)) => prim(Primitive::R4),
                _ => prim(Primitive::R8),
            },
            other => unsupported!("arithmetic on {other:?}"),
        };
        if let Some(TypeSig::Ptr(_) | TypeSig::FnPtr(_)) = expr.ty.as_ref().map(unmodified) {
            return Ok(format!("(nint)({})", expr.text));
        }
        self.convert(expr, &target)
    }

    fn unsigned_of(kind: StackKind) -> Option<&'static str> {
        match kind {
            StackKind::I4 => Some("uint"),
            StackKind::I8 => Some("ulong"),
            StackKind::I => Some("nuint"),
            _ => None,
        }
    }

    fn signed_of(kind: StackKind) -> &'static str {
        match kind {
            StackKind::I4 => "int",
            StackKind::I8 => "long",
            StackKind::I => "nint",
            _ => "double",
        }
    }

    fn kind_sig(kind: StackKind) -> TypeSig {
        match kind {
            StackKind::I8 => prim(Primitive::I8),
            StackKind::I => prim(Primitive::IntPtr),
            StackKind::F => prim(Primitive::R8),
            _ => int(),
        }
    }

    /// The category an operand has on the IL stack.
    fn kind_of_value(&self, value: ValueId) -> StackKind {
        self.function.value(value).ty.kind
    }

    // ----- instructions -----

    fn write_inst(&mut self, inst: &Inst) -> Result<(), Unsupported> {
        // `no.` only allows skipping checks; performing them is also correct.
        if inst.prefixes.unaligned.is_some()
            && !matches!(
                inst.op,
                Op::LdInd(_) | Op::StInd(_) | Op::LdObj(_) | Op::StObj(_) | Op::CpBlk | Op::InitBlk
            )
        {
            unsupported!("unaligned. prefix on {:?}", inst.op);
        }
        // A stelem filling an open array initializer does not read the array.
        let filling = matches!(inst.op, Op::StElem(_) | Op::StElemAny(_))
            && self
                .initializers
                .last()
                .is_some_and(|i| i.array == inst.args[0]);
        let mut args = if filling {
            let mut rest = self.operands(&inst.args[1..])?;
            rest.insert(0, Expr::new("", None));
            rest
        } else {
            self.operands(&inst.args)?
        };
        if filling {
            let init = self.initializers.last().expect("checked");
            if args[1].text != init.elements.len().to_string() || init.elements.len() >= init.length
            {
                self.flush_initializers()?;
                args[0] = self
                    .temps
                    .get(&inst.args[0])
                    .cloned()
                    .ok_or("array without a variable")?;
            }
        }
        let result = inst.result;
        let result_ty = result.map(|r| self.function.value(r).ty.clone());
        let value_expr: Option<Expr> = match &inst.op {
            Op::Await => {
                let operand = &args[0].text;
                let text = if is_postfix(operand) {
                    format!("await {operand}")
                } else {
                    format!("await {}", paren(operand))
                };
                match inst.result {
                    Some(result) => {
                        let ty = self.function.value(result).ty.sig.clone();
                        let mut expr = Expr::new(text, ty);
                        expr.uses_locals = true;
                        self.produce(result, expr, &inst.op)?;
                    }
                    None => self.statement(format!("{text};"))?,
                }
                None
            }
            Op::Yield => {
                let ty = self
                    .cx
                    .yield_type
                    .clone()
                    .ok_or("yield outside an iterator")?;
                let value = self.assigned_group(&args[0], &ty, false)?;
                self.statement(format!("yield return {value};"))?;
                None
            }
            Op::Const(constant) => Some(self.constant(*constant)?),
            Op::LdArg(index) => Some(self.arg_expr(*index)),
            Op::LdArgA(index) => {
                let expr = self.arg_expr(*index);
                if expr.byref {
                    unsupported!("address of a by-reference argument");
                }
                let ty = expr.ty.clone().map(|t| TypeSig::ByRef(Box::new(t)));
                Some(Expr { ty, ..expr }.reference())
            }
            Op::StArg(index) => {
                let target = self.arg_expr(*index);
                let text = if target.byref {
                    let pointee = match target.ty.as_ref().map(unmodified) {
                        Some(TypeSig::ByRef(inner)) => Some((**inner).clone()),
                        _ => None,
                    };
                    format!(
                        "{} = ref {};",
                        target.text,
                        self.address_as(&args[0], pointee.as_ref())?
                    )
                } else {
                    format!(
                        "{} = {};",
                        target.text,
                        self.assigned(&args[0], target.ty.as_ref().unwrap_or(&int()))?
                    )
                };
                self.statement(text)?;
                None
            }
            Op::LdLoc(index) if self.default_locals.contains_key(index) => {
                let text = self.default_locals.remove(index).expect("checked");
                let ty = self.local_expr(*index)?.ty;
                Some(Expr::new(text, ty))
            }
            Op::LdLoc(index) => Some(self.local_expr(*index)?),
            Op::LdLocA(index) => {
                let expr = self.local_expr(*index)?;
                if expr.byref {
                    unsupported!("address of a ref local");
                }
                let ty = expr.ty.clone().map(|t| TypeSig::ByRef(Box::new(t)));
                Some(Expr { ty, ..expr }.reference())
            }
            Op::StLoc(index) => {
                let target = self.local_expr(*index)?;
                let text = if target.byref {
                    let pointee = match target.ty.as_ref().map(unmodified) {
                        Some(TypeSig::ByRef(inner)) => Some((**inner).clone()),
                        _ => None,
                    };
                    format!(
                        "{} = ref {};",
                        target.text,
                        self.address_as(&args[0], pointee.as_ref())?
                    )
                } else {
                    // Keeps its conversion: tidy may fold the local into its
                    // one use, where the value must keep the local's type.
                    // `tidy::implicit_local_casts` drops the casts the
                    // assignments left then do not need.
                    format!(
                        "{} = {};",
                        target.text,
                        self.convert(&args[0], target.ty.as_ref().unwrap_or(&int()))?
                    )
                };
                self.statement(text)?;
                None
            }
            Op::Binary(op) => Some(self.binary(*op, inst, &args)?),
            Op::Unary(op) => {
                let kind = self.kind_of_value(inst.args[0]);
                let operand = self.as_kind(&args[0], kind)?;
                let symbol = if *op == UnaryOp::Neg { "-" } else { "~" };
                Some(Expr::new(
                    self.unchecked(format!("{symbol}{}", paren(&operand))),
                    Some(Self::kind_sig(kind)),
                ))
            }
            Op::Compare(op) => Some(self.compare(*op, inst, &args)?),
            Op::Conv {
                to,
                overflow,
                unsigned,
            } => Some(self.conversion(*to, *overflow, *unsigned, inst, &args[0])?),
            Op::Call { kind, method } => return self.call(*kind, *method, inst, args, result),
            Op::CallIndirect { signature } => {
                let row = StandAloneSigRow::read(self.tables(), signature.rid())
                    .map_err(|e| e.to_string())?;
                let blob = self.blobs(row.signature.0)?;
                let callee = sig::method(blob).map_err(|e| e.to_string())?;
                if callee.header & header::HAS_THIS != 0 {
                    unsupported!("calli with an instance signature");
                }
                let pointer_type = self
                    .namer
                    .ty(&TypeSig::FnPtr(Box::new(callee.clone())), &self.cx.generics)?;
                let (pointer, call_args) = args.split_last().expect("calli has a pointer");
                let mut texts = Vec::new();
                for (arg, param) in call_args.iter().zip(&callee.params) {
                    texts.push(self.argument(arg, param, "")?);
                }
                let text = format!("(({pointer_type})({}))({})", pointer.text, texts.join(", "));
                if result.is_some() {
                    Some(Expr::new(text, Some(unmodified(&callee.ret).clone())))
                } else {
                    self.statement(format!("{text};"))?;
                    None
                }
            }
            Op::LdFtn(_) | Op::LdVirtFtn(_) => {
                // Only as the argument of a delegate constructor.
                let Some(result) = result else { return Ok(()) };
                // A newobj taking an object and this pointer constructs a delegate,
                // even when the delegate type is in an assembly not loaded.
                let consumed_by_delegate =
                    self.function.blocks.iter().flat_map(|b| &b.insts).any(|i| {
                        i.args.len() == 2
                            && i.args.last() == Some(&result)
                            && matches!(
                                i.op,
                                Op::Call {
                                    kind: CallKind::NewObj,
                                    ..
                                }
                            )
                    });
                if !consumed_by_delegate {
                    // A function pointer: `&Type.Method` typed by its signature.
                    let Op::LdFtn(method) = inst.op else {
                        unsupported!("ldvirtftn outside a delegate constructor");
                    };
                    let (name, owner, signature, type_args, _) = self.method_ref(method)?;
                    if signature.header & header::HAS_THIS != 0 {
                        unsupported!("function pointer to an instance method");
                    }
                    let unmanaged = self.resolve_method(method).is_some_and(|id| {
                        self.has_attribute_on(
                            id.module,
                            Token::new(TableId::MethodDef, id.rid),
                            "UnmanagedCallersOnlyAttribute",
                        )
                    });
                    let mut pointer_sig = signature.clone();
                    if unmanaged {
                        pointer_sig.header = header::UNMANAGED;
                    }
                    let pointer_type = self.namer.ty(
                        &TypeSig::FnPtr(Box::new(pointer_sig.clone())),
                        &self.cx.generics,
                    )?;
                    let generic = if type_args.is_empty() {
                        String::new()
                    } else {
                        format!("<{}>", type_args.join(", "))
                    };
                    let owner = owner.ok_or("function pointer target without a declaring type")?;
                    let text = format!("(({pointer_type})&{owner}.{name}{generic})");
                    let expr = Expr::new(text, Some(TypeSig::FnPtr(Box::new(pointer_sig))));
                    self.produce(result, expr, &inst.op)?;
                    return Ok(());
                }
                let target = if let Op::LdVirtFtn(_) = inst.op {
                    Some(args[0].clone())
                } else {
                    None
                };
                let method = match inst.op {
                    Op::LdFtn(m) | Op::LdVirtFtn(m) => m,
                    _ => unreachable!(),
                };
                let mut expr = Expr::new(format!("__ftn:{:x}", method.0), None);
                expr.uses_locals = target.as_ref().is_some_and(|t| t.uses_locals);
                if let Some(target) = target {
                    // The receiver of ldvirtftn is the dup of the delegate target.
                    expr.text = format!("__vftn:{:x}:{}", method.0, target.text);
                }
                Some(expr)
            }
            Op::LdFld(field) | Op::LdFldA(field) => {
                self.object_field_address = !args[0].byref;
                let (name, field_ty, _) = self.field(*field)?;
                let receiver = self.receiver(&args[0], *field)?;
                let expr = Expr {
                    text: format!("{receiver}.{name}"),
                    ty: Some(field_ty.clone()),
                    byref: false,
                    uses_locals: args[0].uses_locals,
                    flippable_eq: false,
                };
                Some(if matches!(inst.op, Op::LdFldA(_)) {
                    Expr {
                        ty: Some(TypeSig::ByRef(Box::new(field_ty))),
                        ..expr
                    }
                    .reference()
                } else {
                    expr
                })
            }
            Op::StFld(field) => {
                let (name, field_ty, _) = self.field(*field)?;
                let receiver = self.receiver(&args[0], *field)?;
                let value = self.assigned_group(&args[1], &field_ty, false)?;
                self.statement(format!("{receiver}.{name} = {value};"))?;
                None
            }
            Op::LdSFld(field) | Op::LdSFldA(field) => {
                let (name, field_ty, owner) = self.field(*field)?;
                let text = format!("{owner}.{name}");
                Some(if matches!(inst.op, Op::LdSFldA(_)) {
                    if self.is_rva_field(*field) {
                        if field.table_id() != Some(TableId::Field) {
                            unsupported!("address of another module's field with initial data");
                        }
                        // The data lives in a pinned array declared beside the field.
                        let ty = self.ty(&field_ty)?;
                        let text = format!(
                            "global::System.Runtime.CompilerServices.Unsafe.As<byte, {ty}>(ref {owner}.{name}__data[0])"
                        );
                        return self.produce(
                            result.ok_or("ldsflda without result")?,
                            Expr::new(text, Some(TypeSig::ByRef(Box::new(field_ty)))).reference(),
                            &inst.op,
                        );
                    }
                    Expr::new(text, Some(TypeSig::ByRef(Box::new(field_ty)))).reference()
                } else {
                    Expr::new(text, Some(field_ty))
                })
            }
            Op::StSFld(field) => {
                let (name, field_ty, owner) = self.field(*field)?;
                let value = self.assigned_group(&args[0], &field_ty, false)?;
                self.statement(format!("{owner}.{name} = {value};"))?;
                None
            }
            Op::LdInd(_) | Op::LdObj(_) => {
                let ty = match &inst.op {
                    Op::LdInd(memory) => self.mem_sig(*memory, &args[0]),
                    Op::LdObj(token) => self.token_sig(*token)?,
                    _ => unreachable!(),
                };
                if inst.prefixes.unaligned.is_some() {
                    let text = format!(
                        "global::System.Runtime.CompilerServices.Unsafe.ReadUnaligned<{}>({})",
                        self.ty(&ty)?,
                        self.unaligned_address(&args[0], &ty)?
                    );
                    Some(Expr::new(text, Some(ty)))
                } else {
                    Some(self.deref(&args[0], &ty)?)
                }
            }
            Op::StInd(_) | Op::StObj(_) => {
                let ty = match &inst.op {
                    Op::StInd(memory) => self.mem_sig(*memory, &args[0]),
                    Op::StObj(token) => self.token_sig(*token)?,
                    _ => unreachable!(),
                };
                let value = self.convert(&args[1], &ty)?;
                if inst.prefixes.unaligned.is_some() {
                    let text = format!(
                        "global::System.Runtime.CompilerServices.Unsafe.WriteUnaligned<{}>({}, {value});",
                        self.ty(&ty)?,
                        self.unaligned_address(&args[0], &ty)?
                    );
                    self.statement(text)?;
                } else {
                    let target = self.deref(&args[0], &ty)?;
                    self.statement(format!("{} = {value};", target.text))?;
                }
                None
            }
            Op::CpObj(token) => {
                let ty = self.token_sig(*token)?;
                let target = self.deref(&args[0], &ty)?;
                let source = self.deref(&args[1], &ty)?;
                self.statement(format!("{} = {};", target.text, source.text))?;
                None
            }
            Op::InitObj(token) if self.default_temporary(inst).is_some() => {
                let local = self.default_temporary(inst).expect("checked");
                let ty = self.token_sig(*token)?;
                let text = format!("default({})", self.ty(&ty)?);
                self.default_locals.insert(local, text);
                None
            }
            Op::InitObj(token) => {
                let ty = self.token_sig(*token)?;
                let target = self.deref(&args[0], &ty)?;
                let text = format!("{} = default({});", target.text, self.ty(&ty)?);
                self.statement(text)?;
                None
            }
            Op::NewArr(token) => {
                let element = self.token_sig(*token)?;
                let length = self.index(&args[0])?;
                let constant_length = match self
                    .function
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .find(|i| i.result == Some(inst.args[0]))
                {
                    Some(Inst {
                        op: Op::Const(Constant::I4(n)),
                        ..
                    }) if *n >= 0 && *n <= 4096 => Some(*n as usize),
                    _ => None,
                };
                if let (Some(n), Some(result)) = (constant_length, result) {
                    let creation = self.new_array(&element, &length)?;
                    if n > 0
                        && self.uses[result.0 as usize] == n as u32 + 1
                        && !self.edge_uses.contains(&result)
                    {
                        let mark = self.pending.len();
                        self.initializers.push(ArrayInit {
                            mark,
                            array: result,
                            element,
                            length: n,
                            creation,
                            elements: Vec::new(),
                            uses_locals: args[0].uses_locals,
                        });
                        return Ok(());
                    }
                }
                Some(Expr::new(
                    self.new_array(&element, &length)?,
                    Some(TypeSig::SzArray(Box::new(element))),
                ))
            }
            Op::LdLen => Some(Expr::new(
                format!("{}.Length", paren(&args[0].text)),
                Some(int()),
            )),
            Op::LdElem(_) | Op::LdElemAny(_) | Op::LdElemA(_) => {
                let element = match &inst.op {
                    Op::LdElemAny(token) | Op::LdElemA(token) => self.token_sig(*token)?,
                    Op::LdElem(memory) => self.element_sig(*memory, &args[0]),
                    _ => unreachable!(),
                };
                let array = self.array_operand(&args[0], &element)?;
                let text = format!("{array}[{}]", self.index(&args[1])?);
                let mut expr = Expr::new(text, Some(element.clone()));
                expr.uses_locals = args[0].uses_locals || args[1].uses_locals;
                Some(if matches!(inst.op, Op::LdElemA(_)) {
                    Expr {
                        ty: Some(TypeSig::ByRef(Box::new(element))),
                        ..expr
                    }
                    .reference()
                } else {
                    expr
                })
            }
            Op::StElem(_) | Op::StElemAny(_)
                if self.initializers.last().is_some_and(|i| {
                    i.array == inst.args[0]
                        && args[1].text == i.elements.len().to_string()
                        && i.elements.len() < i.length
                }) =>
            {
                let element = self.initializers.last().expect("checked").element.clone();
                let value = self.assigned_group(&args[2], &element, false)?;
                let init = self.initializers.last_mut().expect("checked");
                init.uses_locals |= args[2].uses_locals;
                init.elements.push(value);
                None
            }
            Op::StElem(_) | Op::StElemAny(_) => {
                let element = match &inst.op {
                    Op::StElemAny(token) => self.token_sig(*token)?,
                    Op::StElem(memory) => self.element_sig(*memory, &args[0]),
                    _ => unreachable!(),
                };
                let array = self.array_operand(&args[0], &element)?;
                let index = self.index(&args[1])?;
                let value = self.assigned_group(&args[2], &element, false)?;
                self.statement(format!("{array}[{index}] = {value};"))?;
                None
            }
            Op::Box(token) => {
                let ty = self.token_sig(*token)?;
                let value = self.convert(&args[0], &ty)?;
                Some(Expr::new(
                    format!("(object)({value})"),
                    Some(prim(Primitive::Object)),
                ))
            }
            Op::UnboxAny(token) | Op::CastClass(token) => {
                let ty = self.token_sig(*token)?;
                let object = if self.casts_through_object(args[0].ty.as_ref(), &ty) {
                    format!("(object)({})", args[0].text)
                } else {
                    self.as_object(&args[0])?
                };
                let text = format!("({})({object})", self.ty(&ty)?);
                Some(Expr::new(text, Some(ty)))
            }
            Op::Unbox(token) => {
                let ty = self.token_sig(*token)?;
                let text = format!(
                    "global::System.Runtime.CompilerServices.Unsafe.Unbox<{}>({})",
                    self.ty(&ty)?,
                    self.as_object(&args[0])?
                );
                Some(Expr::new(text, Some(TypeSig::ByRef(Box::new(ty)))).reference())
            }
            Op::IsInst(token) => {
                let ty = self.token_sig(*token)?;
                let name = self.fresh("t");
                let object = self.as_object(&args[0])?;
                let nullable = matches!(&ty, TypeSig::GenericInst(generic, _)
                    if matches!(**generic, TypeSig::Type(_, t) if self.universe.full_name(self.cx.universe_module, t).is_some_and(|(ns, n)| ns == b"System" && n == [b"Nullable`1".as_slice()])));
                let reference = self.is_reference_type(&ty) || nullable;
                let text = if reference {
                    format!("({object} as {})", self.ty(&ty)?)
                } else {
                    format!(
                        "({object} is {} {name} ? (object){name} : null)",
                        self.ty(&ty)?
                    )
                };
                Some(Expr::new(
                    text,
                    Some(if reference {
                        ty
                    } else {
                        prim(Primitive::Object)
                    }),
                ))
            }
            Op::LdToken(token) => match token.table_id() {
                Some(TableId::TypeDef | TableId::TypeRef | TableId::TypeSpec) => {
                    let ty = match token.table_id() {
                        Some(TableId::TypeDef | TableId::TypeRef) => self
                            .namer
                            .open_generic(*token)
                            .unwrap_or(self.ty(&self.token_sig(*token)?)?),
                        _ => self.ty(&self.token_sig(*token)?)?,
                    };
                    Some(Expr::new(format!("typeof({ty}).TypeHandle"), None))
                }
                _ => {
                    // Only as RuntimeHelpers.InitializeArray's field argument.
                    Some(Expr::new(format!("__field:{:x}", token.0), None))
                }
            },
            Op::SizeOf(token) => {
                let ty = self.ty(&self.token_sig(*token)?)?;
                Some(Expr::new(format!("sizeof({ty})"), Some(int())))
            }
            Op::LocAlloc => {
                let size = self.convert(&args[0], &int())?;
                Some(Expr::new(
                    format!("stackalloc byte[{size}]"),
                    Some(TypeSig::Ptr(Box::new(prim(Primitive::U1)))),
                ))
            }
            Op::MkRefAny(token) => {
                let ty = self.token_sig(*token)?;
                let target = self.deref(&args[0], &ty)?;
                Some(Expr::new(
                    format!("__makeref({})", target.text),
                    Some(prim(Primitive::TypedReference)),
                ))
            }
            Op::RefAnyVal(token) => {
                let ty = self.token_sig(*token)?;
                let text = format!("__refvalue({}, {})", args[0].text, self.ty(&ty)?);
                Some(Expr::new(text, Some(TypeSig::ByRef(Box::new(ty)))).reference())
            }
            Op::RefAnyType => Some(Expr::new(
                format!("__reftype({}).TypeHandle", args[0].text),
                None,
            )),
            Op::CkFinite => {
                let name = self.fresh("f");
                let text = format!(
                    "({} is var {name} && global::System.Double.IsFinite({name}) ? {name} : throw new global::System.ArithmeticException())",
                    args[0].text
                );
                Some(Expr::new(text, args[0].ty.clone()))
            }
            Op::ArgList => Some(Expr::new("__arglist", None)),
            Op::CpBlk | Op::InitBlk => {
                // Unsafe takes two pointers or two byte references.
                let references = args[0].byref || (matches!(inst.op, Op::CpBlk) && args[1].byref);
                let pointer = |expr: &Expr| -> Result<String, Unsupported> {
                    if !references {
                        return Ok(format!("(void*)({})", expr.text));
                    }
                    if expr.byref {
                        let inner = match expr.ty.as_ref().map(unmodified) {
                            Some(TypeSig::ByRef(inner)) => self.ty(inner)?,
                            _ => "byte".into(),
                        };
                        Ok(format!(
                            "ref global::System.Runtime.CompilerServices.Unsafe.As<{inner}, byte>(ref {})",
                            expr.text
                        ))
                    } else {
                        Ok(format!("ref *(byte*)({})", expr.text))
                    }
                };
                let size = format!("(uint)({})", args[2].text);
                let text = if matches!(inst.op, Op::CpBlk) {
                    format!(
                        "global::System.Runtime.CompilerServices.Unsafe.CopyBlock{}({}, {}, {size});",
                        if inst.prefixes.unaligned.is_some() {
                            "Unaligned"
                        } else {
                            ""
                        },
                        pointer(&args[0])?,
                        pointer(&args[1])?
                    )
                } else {
                    format!(
                        "global::System.Runtime.CompilerServices.Unsafe.InitBlock{}({}, (byte)({}), {size});",
                        if inst.prefixes.unaligned.is_some() {
                            "Unaligned"
                        } else {
                            ""
                        },
                        pointer(&args[0])?,
                        args[1].text
                    )
                };
                self.statement(text)?;
                None
            }
            Op::Break => {
                self.statement("global::System.Diagnostics.Debugger.Break();".into())?;
                None
            }
        };
        if let (Some(result), Some(mut expr)) = (result, value_expr) {
            expr.uses_locals |= args.iter().any(|a| a.uses_locals);
            let _ = result_ty;
            self.produce(result, expr, &inst.op)?;
        }
        Ok(())
    }

    /// For `initobj` on the address of a local that is written only here and
    /// read once, right after: that local.
    fn default_temporary(&self, inst: &Inst) -> Option<u16> {
        let address = inst.args.first()?;
        let (block, index) = match self.function.value(*address).def {
            ValueDef::Inst { block, index } => (block, index),
            ValueDef::Param { .. } => return None,
        };
        let Op::LdLocA(local) = self.function.block(block).insts.get(index as usize)?.op else {
            return None;
        };
        let insts = &self.function.block(block).insts;
        let next = insts.get(self.current + 1)?;
        let alone =
            self.local_writes.get(&local) == Some(&1) && self.local_loads.get(&local) == Some(&1);
        (alone && next.op == Op::LdLoc(local)).then_some(local)
    }

    fn tables(&self) -> &Tables<'a> {
        &self
            .universe
            .module(self.cx.universe_module)
            .metadata()
            .tables
    }

    fn blobs(&self, index: u32) -> Result<&'a [u8], Unsupported> {
        self.universe
            .module(self.cx.universe_module)
            .metadata()
            .blobs
            .get(index)
            .map_err(|e| e.to_string())
    }

    fn constant(&self, constant: Constant) -> Result<Expr, Unsupported> {
        Ok(match constant {
            Constant::I4(value) => Expr::new(
                if value == i32::MIN {
                    "int.MinValue".into()
                } else if value < 0 {
                    format!("({value})")
                } else {
                    value.to_string()
                },
                Some(int()),
            ),
            Constant::I8(value) => Expr::new(
                if value == i64::MIN {
                    "long.MinValue".into()
                } else if value < 0 {
                    format!("({value}L)")
                } else {
                    format!("{value}L")
                },
                Some(prim(Primitive::I8)),
            ),
            Constant::R4(bits) => Expr::new(
                float_literal(
                    f64::from(f32::from_bits(bits)),
                    f32::from_bits(bits).is_nan(),
                    true,
                    bits as u64,
                ),
                Some(prim(Primitive::R4)),
            ),
            Constant::R8(bits) => Expr::new(
                float_literal(
                    f64::from_bits(bits),
                    f64::from_bits(bits).is_nan(),
                    false,
                    bits,
                ),
                Some(prim(Primitive::R8)),
            ),
            Constant::Null => Expr::new("null", None),
            Constant::String(token) => {
                let units = self
                    .universe
                    .module(self.cx.universe_module)
                    .metadata()
                    .user_strings
                    .get(token.rid())
                    .map_err(|e| e.to_string())?;
                Expr::new(string_literal(&units), Some(prim(Primitive::String)))
            }
        })
    }

    fn arg_expr(&self, index: u16) -> Expr {
        let index = usize::from(index);
        let name = self
            .cx
            .arg_names
            .get(index)
            .cloned()
            .unwrap_or_else(|| format!("arg{index}"));
        let sig = self.cx.arg_sigs.get(index).cloned();
        match sig.as_ref().map(unmodified) {
            Some(TypeSig::ByRef(inner)) => {
                Expr::new(name, Some(TypeSig::ByRef(inner.clone()))).reference()
            }
            _ => Expr::new(name, sig),
        }
    }

    fn local_expr(&self, index: u16) -> Result<Expr, Unsupported> {
        let local = self
            .function
            .locals
            .get(usize::from(index))
            .ok_or("local out of range")?;
        let sig = local.sig.as_ref().map(|s| unmodified(s).clone());
        let name = format!("l{index}");
        Ok(match &sig {
            Some(TypeSig::ByRef(_)) => Expr::local(name, sig).reference(),
            _ => Expr::local(name, sig),
        })
    }

    /// The first argument of Unsafe.ReadUnaligned/WriteUnaligned for an address.
    fn unaligned_address(&self, address: &Expr, ty: &TypeSig) -> Result<String, Unsupported> {
        if address.byref {
            Ok(format!(
                "ref global::System.Runtime.CompilerServices.Unsafe.As<{}, byte>(ref {})",
                self.ty(ty)?,
                address.text
            ))
        } else {
            Ok(format!("(void*)({})", address.text))
        }
    }

    /// The variable an address expression points at, for `ref` and `= ref`.
    fn address(&self, expr: &Expr) -> Result<String, Unsupported> {
        self.address_as(expr, None)
    }

    /// Like `address`; an unmanaged pointer becomes the variable it points
    /// at, of type `pointee` when the pointer's own type does not say.
    fn address_as(&self, expr: &Expr, pointee: Option<&TypeSig>) -> Result<String, Unsupported> {
        if expr.byref {
            return Ok(expr.text.clone());
        }
        let pointee = match (expr.ty.as_ref().map(unmodified), pointee) {
            (Some(TypeSig::Ptr(inner)), _) => (**inner).clone(),
            (_, Some(pointee)) => pointee.clone(),
            _ => unsupported!("a pointer of unknown type used as a managed reference"),
        };
        Ok(format!("(*({}*)({}))", self.ty(&pointee)?, expr.text))
    }

    /// The variable `address` points at, as an lvalue of type `ty`.
    fn deref(&self, address: &Expr, ty: &TypeSig) -> Result<Expr, Unsupported> {
        if address.byref {
            return Ok(Expr {
                ty: Some(ty.clone()),
                byref: false,
                ..address.clone()
            });
        }
        let pointee = self.ty(ty)?;
        Ok(Expr {
            text: format!("(*({pointee}*)({}))", address.text),
            ty: Some(ty.clone()),
            byref: false,
            uses_locals: address.uses_locals,
            flippable_eq: false,
        })
    }

    fn mem_sig(&self, memory: MemType, address: &Expr) -> TypeSig {
        // The variable's own type: stind.i1 also writes bools and sbyte enums.
        if let Some(TypeSig::ByRef(inner) | TypeSig::Ptr(inner)) =
            address.ty.as_ref().map(unmodified)
        {
            let inner = self.canonical(inner);
            let width = |s: &TypeSig| -> Option<u8> {
                let p = match s {
                    TypeSig::Primitive(p) => *p,
                    other => self.enum_underlying(other)?,
                };
                Some(match p {
                    Primitive::Bool | Primitive::I1 | Primitive::U1 => 1,
                    Primitive::Char | Primitive::I2 | Primitive::U2 => 2,
                    Primitive::I4 | Primitive::U4 | Primitive::R4 => 4,
                    Primitive::I8 | Primitive::U8 | Primitive::R8 => 8,
                    Primitive::IntPtr | Primitive::UIntPtr => 0,
                    _ => return None,
                })
            };
            let wanted = match memory {
                MemType::I1 | MemType::U1 => Some(1),
                MemType::I2 | MemType::U2 => Some(2),
                MemType::I4 | MemType::U4 | MemType::R4 => Some(4),
                MemType::I8 | MemType::R8 => Some(8),
                MemType::I => Some(0),
                MemType::Ref => None,
            };
            if memory != MemType::Ref && width(&inner).is_some() && width(&inner) == wanted {
                return inner;
            }
            // stind.i/ldind.i also move pointers.
            if memory == MemType::I && matches!(inner, TypeSig::Ptr(_) | TypeSig::FnPtr(_)) {
                return inner;
            }
        }
        match memory {
            MemType::I1 => prim(Primitive::I1),
            MemType::U1 => prim(Primitive::U1),
            MemType::I2 => prim(Primitive::I2),
            MemType::U2 => prim(Primitive::U2),
            MemType::I4 => prim(Primitive::I4),
            MemType::U4 => prim(Primitive::U4),
            MemType::I8 => prim(Primitive::I8),
            MemType::I => prim(Primitive::IntPtr),
            MemType::R4 => prim(Primitive::R4),
            MemType::R8 => prim(Primitive::R8),
            MemType::Ref => match address.ty.as_ref().map(unmodified) {
                Some(TypeSig::ByRef(inner) | TypeSig::Ptr(inner)) => (**inner).clone(),
                _ => prim(Primitive::Object),
            },
        }
    }

    fn element_sig(&self, memory: MemType, array: &Expr) -> TypeSig {
        match (memory, array.ty.as_ref().map(unmodified)) {
            // The array's own element type: stelem.i2 also writes char arrays.
            (_, Some(TypeSig::SzArray(element))) => (**element).clone(),
            (MemType::Ref, _) => prim(Primitive::Object),
            _ => self.mem_sig(memory, array),
        }
    }

    /// The array operand cast to an array of `element` when its type is not known.
    fn array_operand(&self, array: &Expr, element: &TypeSig) -> Result<String, Unsupported> {
        match array.ty.as_ref().map(unmodified) {
            Some(TypeSig::SzArray(_)) => Ok(paren(&array.text)),
            _ => Ok(format!(
                "(({})({}))",
                self.ty(&TypeSig::SzArray(Box::new(element.clone())))?,
                array.text
            )),
        }
    }

    fn index(&self, expr: &Expr) -> Result<String, Unsupported> {
        match expr.ty.as_ref().map(unmodified) {
            Some(TypeSig::Primitive(
                Primitive::I4
                | Primitive::I8
                | Primitive::IntPtr
                | Primitive::U4
                | Primitive::U8
                | Primitive::UIntPtr,
            )) => Ok(expr.text.clone()),
            _ => self.convert(expr, &int()),
        }
    }

    fn new_array(&self, element: &TypeSig, length: &str) -> Result<String, Unsupported> {
        // `new T[n]` where T may itself be an array: the size goes in the
        // first rank specifier, before the element type's own ranks.
        let element_text = self.ty(element)?;
        let split = element_text.find('[').filter(|_| {
            matches!(
                unmodified(element),
                TypeSig::SzArray(_) | TypeSig::Array(..)
            )
        });
        Ok(match split {
            Some(at) => format!(
                "new {}[{length}]{}",
                &element_text[..at],
                &element_text[at..]
            ),
            None => format!("new {element_text}[{length}]"),
        })
    }

    /// An operand for a reference comparison, never the bare `null` of a
    /// typed context.
    fn object_text(&self, expr: &Expr) -> String {
        expr.text.clone()
    }

    /// `left op right` (`==` or `!=`) as a reference comparison. An operand
    /// is cast to object unless C# compares it by reference as it is: the
    /// null literal, or a class, interface or array type no class of which
    /// declares `==` or `!=` (string, delegates and `UnityEngine.Object`
    /// do), compared with null or with a type it converts to or from.
    fn reference_comparison(&self, left: &Expr, operator: &str, right: &Expr) -> String {
        // An integer zero is the null of an address: boxed, it would be an
        // object of its own, equal to nothing.
        let is_null = |e: &Expr| {
            (e.text == "null" && e.ty.is_none())
                || (integer_literal(&e.text) == Some(0)
                    && matches!(
                        e.ty.as_ref().map(unmodified),
                        Some(TypeSig::Primitive(
                            Primitive::I4
                                | Primitive::U4
                                | Primitive::I8
                                | Primitive::U8
                                | Primitive::IntPtr
                                | Primitive::UIntPtr
                        ))
                    ))
        };
        let plain =
            |e: &Expr| !e.byref && e.ty.as_ref().is_some_and(|t| self.compares_by_reference(t));
        let bare = |e: &Expr| {
            if is_postfix(&e.text) || structure::wrapped(&e.text) {
                e.text.clone()
            } else {
                format!("({})", e.text)
            }
        };
        let cast = |e: &Expr| format!("(object)({})", self.object_text(e));
        let (l, r) = match (is_null(left), is_null(right)) {
            (true, true) => (cast(left), cast(right)),
            (false, true) if plain(left) => (bare(left), "null".into()),
            (false, true) => (cast(left), "null".into()),
            (true, false) if plain(right) => ("null".into(), bare(right)),
            (true, false) => ("null".into(), cast(right)),
            (false, false)
                if plain(left)
                    && plain(right)
                    && self.related(left.ty.as_ref(), right.ty.as_ref()) =>
            {
                (bare(left), bare(right))
            }
            (false, false) => (cast(left), cast(right)),
        };
        format!("({l} {operator} {r})")
    }

    /// Whether C# compares values of `sig` with `==` by reference: object,
    /// an array, or a class or interface none of whose classes declares
    /// `operator ==` or `operator !=`.
    fn compares_by_reference(&self, sig: &TypeSig) -> bool {
        match unmodified(sig) {
            TypeSig::Primitive(Primitive::Object) => true,
            TypeSig::SzArray(_) | TypeSig::Array(..) => true,
            TypeSig::Type(_, token) => self.without_equality(*token),
            TypeSig::GenericInst(generic, _) => match &**generic {
                TypeSig::Type(_, token) => self.without_equality(*token),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether `token` is a reference type none of whose classes declares
    /// `op_Equality` or `op_Inequality` (in the full framework assemblies
    /// for a framework class: IL2CPP strips the operators a game does not
    /// call, and the C# compiles against all of them).
    fn without_equality(&self, token: Token) -> bool {
        let Some(chain) = self.class_chain(token) else {
            return false;
        };
        chain.iter().all(|&id| {
            self.framework(id).flatten().is_none_or(|m| !m.equality)
                && self.methods_named(id, "op_Equality") == 0
                && self.methods_named(id, "op_Inequality") == 0
        })
    }

    /// What the full framework assemblies declare in `id` when it is one of
    /// their types ([`crate::framework`]): `Some(None)` for one declaring
    /// none of what they list.
    fn framework(&self, id: TypeDefId) -> Option<Option<&'static crate::framework::Members>> {
        let (namespace, names) = self
            .universe
            .full_name(id.module, Token::new(TableId::TypeDef, id.rid))?;
        let namespace = String::from_utf8_lossy(namespace);
        if !crate::framework::is_framework(&namespace, &String::from_utf8_lossy(names.first()?)) {
            return None;
        }
        let names: Vec<_> = names.iter().map(|n| String::from_utf8_lossy(n)).collect();
        Some(crate::framework::members(&namespace, &names.join("/")))
    }

    /// Whether `id` is a class a game's class may derive from: not sealed,
    /// not an interface or a value type.
    fn open_class(&self, id: TypeDefId) -> bool {
        TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
            .is_ok_and(|row| row.flags & (0x20 | 0x100) == 0)
            && !self.universe.is_value_type(id).unwrap_or(true)
    }

    /// Whether a lookup of methods named `name` in `id` may find more than
    /// the metadata has: `id` is a framework type that declares more of
    /// them in the full assemblies (a class a game's class may derive from
    /// has its list), or one whose methods are not listed (a sealed class,
    /// a struct, an interface: the owner of the call, whose other overloads
    /// may be stripped). Every type's constructors are listed.
    fn may_have_more(&self, id: TypeDefId, name: &str) -> bool {
        let Some(members) = self.framework(id) else {
            return false;
        };
        // A delegate type has its one `Invoke`.
        if name == "Invoke"
            && let Ok(Some(base)) = self.universe.base_type(id)
            && self.universe.type_name(base) == "System.MulticastDelegate"
        {
            return false;
        }
        let open_class = self.open_class(id);
        let more = members.is_some_and(|m| m.count(name) > self.methods_named(id, name));
        if name == ".ctor" {
            more
        } else {
            !open_class || more
        }
    }

    /// A reference type and its base classes, most derived first; `None`
    /// for a value type or a type that does not resolve.
    fn class_chain(&self, token: Token) -> Option<Vec<TypeDefId>> {
        self.type_chain(token, false)
    }

    /// As [`Self::class_chain`], for a struct too with `structs` (its chain
    /// is the struct, `ValueType` and `object`).
    fn type_chain(&self, token: Token, structs: bool) -> Option<Vec<TypeDefId>> {
        let mut id = self
            .universe
            .resolve_type_token(self.cx.universe_module, token)
            .ok()?;
        if !structs && self.universe.is_value_type(id).unwrap_or(true) {
            return None;
        }
        let mut chain = vec![id];
        for _ in 0..64 {
            match self.universe.base_type(id) {
                Ok(Some(base)) => {
                    chain.push(base);
                    id = base;
                }
                Ok(None) => return Some(chain),
                Err(_) => return None,
            }
        }
        None
    }

    /// Whether a call to `name` (a constructor for `NewObj`) on `owner`,
    /// through `receiver` if it has one, has one candidate method: the
    /// classes C# may look the name up in (the owner's and the receiver's,
    /// with their base classes) declare one method of that name in all.
    fn single_candidate(
        &self,
        kind: CallKind,
        name: &str,
        owner: Option<&TypeSig>,
        receiver: Option<&Expr>,
    ) -> bool {
        self.candidates(kind, name, owner, receiver) == Some((1, false))
    }

    /// How many methods C# may look `name` up in for this call the metadata
    /// has, and whether there may be more it no longer has.
    fn candidates(
        &self,
        kind: CallKind,
        name: &str,
        owner: Option<&TypeSig>,
        receiver: Option<&Expr>,
    ) -> Option<(usize, bool)> {
        let class = |sig: &TypeSig| match unmodified(sig) {
            TypeSig::Type(_, token) => Some(*token),
            TypeSig::GenericInst(generic, _) => match &**generic {
                TypeSig::Type(_, token) => Some(*token),
                _ => None,
            },
            _ => None,
        };
        let owner_chain = self.class_chain(owner.and_then(class)?)?;
        if kind == CallKind::NewObj {
            return Some((
                self.methods_named(owner_chain[0], ".ctor"),
                self.may_have_more(owner_chain[0], ".ctor"),
            ));
        }
        let mut types: Vec<TypeDefId> = owner_chain;
        if let Some(receiver) = receiver {
            if receiver.byref {
                return None;
            }
            types.extend(self.class_chain(receiver.ty.as_ref().and_then(class)?)?);
        }
        types.sort_unstable_by_key(|id| (id.module.0, id.rid));
        types.dedup();
        let interface = types.iter().any(|id| {
            TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
                .is_ok_and(|row| row.flags & 0x20 != 0)
        });
        (!interface).then(|| {
            (
                types.iter().map(|&id| self.methods_named(id, name)).sum(),
                types.iter().any(|&id| self.may_have_more(id, name)),
            )
        })
    }

    /// Whether, of the methods C# may look `name` up in for this call (as
    /// [`Self::single_candidate`] finds them), exactly one can take `count`
    /// arguments: with that many parameters, or more whose extra ones are
    /// optional, or a `params` array.
    fn one_with_arity(
        &self,
        kind: CallKind,
        name: &str,
        owner: Option<&TypeSig>,
        receiver: Option<&Expr>,
        count: usize,
    ) -> bool {
        self.one_applicable(kind, name, owner, receiver, count, &|_, _| false)
    }

    /// As [`Self::one_with_arity`], not counting the methods `excluded`
    /// (given each one's module and signature) shows no call with these
    /// arguments can bind to.
    fn one_applicable(
        &self,
        kind: CallKind,
        name: &str,
        owner: Option<&TypeSig>,
        receiver: Option<&Expr>,
        count: usize,
        excluded: &dyn Fn(ModuleId, &MethodSig) -> bool,
    ) -> bool {
        let class = |sig: &TypeSig| match unmodified(sig) {
            TypeSig::Type(_, token) => Some(*token),
            TypeSig::GenericInst(generic, _) => match &**generic {
                TypeSig::Type(_, token) => Some(*token),
                _ => None,
            },
            _ => None,
        };
        // A static method of a struct is looked up in the struct.
        let structs = receiver.is_none() && kind != CallKind::NewObj;
        let Some(owner_chain) = owner
            .and_then(class)
            .and_then(|o| self.type_chain(o, structs))
        else {
            return false;
        };
        let name = if kind == CallKind::NewObj {
            ".ctor"
        } else {
            name
        };
        let mut types: Vec<TypeDefId> = if kind == CallKind::NewObj {
            vec![owner_chain[0]]
        } else {
            owner_chain
        };
        if kind != CallKind::NewObj
            && let Some(receiver) = receiver
        {
            if receiver.byref {
                return false;
            }
            let Some(chain) = receiver
                .ty
                .as_ref()
                .and_then(class)
                .and_then(|t| self.class_chain(t))
            else {
                return false;
            };
            types.extend(chain);
        }
        types.sort_unstable_by_key(|id| (id.module.0, id.rid));
        types.dedup();
        let mut candidates = 0;
        for id in types {
            // A framework class may have lost overloads that take this many
            // arguments: the full assemblies' count, checked below.
            let full = match self.framework(id) {
                Some(members) if name == ".ctor" || self.open_class(id) => {
                    Some(members.map_or(0, |m| m.taking(name, count)))
                }
                Some(_) => return false,
                None => None,
            };
            let mut taking = 0;
            let module = self.universe.module(id.module);
            let metadata = module.metadata();
            let tables = &metadata.tables;
            if TypeDefRow::read(tables, id.rid).is_ok_and(|row| row.flags & 0x20 != 0) {
                return false;
            }
            for m in metadata.type_methods(id.rid).unwrap_or_default() {
                let Ok(row) = MethodDefRow::read(tables, m) else {
                    return false;
                };
                if metadata.strings.get(row.name.0).ok().as_deref() != Some(name) {
                    continue;
                }
                let Some(sig) = metadata
                    .blobs
                    .get(row.signature.0)
                    .ok()
                    .and_then(|blob| sig::method(blob).ok())
                else {
                    return false;
                };
                let n = sig.params.len();
                let params: Vec<(u16, u16, u32)> = metadata
                    .method_params(m)
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|rid| {
                        let p = ParamRow::read(tables, rid).ok()?;
                        Some((p.sequence, p.flags, rid))
                    })
                    .collect();
                let flags_of = |index: usize| {
                    params
                        .iter()
                        .find(|(sequence, _, _)| usize::from(*sequence) == index + 1)
                        .copied()
                };
                let params_array = n > 0
                    && flags_of(n - 1).is_some_and(|(_, _, rid)| {
                        self.has_attribute_on(
                            id.module,
                            Token::new(TableId::Param, rid),
                            "ParamArrayAttribute",
                        )
                    });
                let optional_rest = n > count
                    && (count..n).all(|i| {
                        flags_of(i).is_some_and(|(_, flags, _)| flags & (0x1000 | 0x10) != 0)
                    });
                if n == count || optional_rest || (params_array && n - 1 <= count) {
                    taking += 1;
                    if !excluded(id.module, &sig) {
                        candidates += 1;
                    }
                }
            }
            if full.is_some_and(|full| full > taking) {
                return false;
            }
        }
        candidates == 1
    }

    /// How many of the last arguments of a call to `method` (`values`, its
    /// parameters' arguments) are the constants their parameters declare
    /// as default values, which C# passes for an argument left out. Not
    /// for a parameter whose left-out argument C# fills otherwise (caller
    /// information) or a `params` array.
    fn default_tail(&self, method: Token, values: &[ValueId]) -> usize {
        let Some(id) = self.resolve_method(method) else {
            return 0;
        };
        let module = self.universe.module(id.module);
        let metadata = module.metadata();
        let tables = &metadata.tables;
        let params: Vec<(u16, u16, u32)> = metadata
            .method_params(id.rid)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|rid| {
                let p = ParamRow::read(tables, rid).ok()?;
                Some((p.sequence, p.flags, rid))
            })
            .collect();
        let mut count = 0;
        for (index, &value) in values.iter().enumerate().rev() {
            let Some(&(_, flags, rid)) = params
                .iter()
                .find(|(sequence, _, _)| usize::from(*sequence) == index + 1)
            else {
                break;
            };
            let token = Token::new(TableId::Param, rid);
            if flags & 0x1000 == 0
                || [
                    "CallerMemberNameAttribute",
                    "CallerFilePathAttribute",
                    "CallerLineNumberAttribute",
                    "CallerArgumentExpressionAttribute",
                    "ParamArrayAttribute",
                ]
                .iter()
                .any(|a| self.has_attribute_on(id.module, token, a))
            {
                break;
            }
            let Some(constant) = module
                .relations
                .constant
                .get(&token)
                .and_then(|&c| ConstantRow::read(tables, c).ok())
            else {
                break;
            };
            let Ok(blob) = metadata.blobs.get(constant.value.0) else {
                break;
            };
            let ValueDef::Inst { block, index } = self.function.value(value).def else {
                break;
            };
            let inst = &self.function.block(block).insts[index as usize];
            let Op::Const(argument) = inst.op else {
                break;
            };
            let bits = |n: usize| -> Option<u64> {
                let bytes = blob.get(..n)?;
                (blob.len() == n).then(|| {
                    bytes
                        .iter()
                        .rev()
                        .fold(0u64, |v, b| (v << 8) | u64::from(*b))
                })
            };
            let same = match (argument, constant.kind) {
                (Constant::I4(k), 0x02..=0x09) => {
                    crate::decl::constant_integer(constant.kind, blob)
                        .is_some_and(|c| c.rem_euclid(1 << 32) == i128::from(k).rem_euclid(1 << 32))
                }
                (Constant::I8(k), 0x0a | 0x0b) => {
                    crate::decl::constant_integer(constant.kind, blob)
                        .is_some_and(|c| c.rem_euclid(1 << 64) == i128::from(k).rem_euclid(1 << 64))
                }
                (Constant::R4(k), 0x0c) => bits(4) == Some(u64::from(k)),
                (Constant::R8(k), 0x0d) => bits(8) == Some(k),
                (Constant::Null, 0x12) => bits(4) == Some(0),
                (Constant::String(token), 0x0e) => {
                    let units: Vec<u16> = blob
                        .chunks_exact(2)
                        .map(|c| u16::from_le_bytes([c[0], c[1]]))
                        .collect();
                    self.universe
                        .module(self.cx.universe_module)
                        .metadata()
                        .user_strings
                        .get(token.rid())
                        .is_ok_and(|s| s == units)
                }
                _ => false,
            };
            if !same || inst.result != Some(value) {
                break;
            }
            count += 1;
        }
        count
    }

    /// Whether a parameter of type `theirs` (a signature of `module`) takes
    /// no value of `ours` (a bool, enum, struct or class of `our_module`'s
    /// signatures). Only identity, boxing, reference conversions to base
    /// classes and interfaces, and user-defined operators convert such a
    /// value: so it is not taken by another primitive or enum unless `ours`
    /// or a base class of it declares an implicit conversion from itself,
    /// nor by another struct or a class `ours` does not derive from unless
    /// one of them declares an implicit conversion at all. A framework
    /// type's conversions are the full assemblies' ([`crate::framework`]). Object, interfaces, generic
    /// parameters, arrays and constructed types may take it.
    fn cannot_take(
        &self,
        our_module: ModuleId,
        ours: &TypeSig,
        module: ModuleId,
        theirs: &TypeSig,
    ) -> bool {
        let type_id = |m: ModuleId, sig: &TypeSig| match unmodified(sig) {
            TypeSig::Type(_, token) => self.universe.resolve_type_token(m, *token).ok(),
            _ => None,
        };
        let is_enum = |id: TypeDefId| self.universe.enum_underlying(id).ok().flatten().is_some();
        let is_interface = |id: TypeDefId| {
            TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
                .map_or(true, |row| row.flags & 0x20 != 0)
        };
        let ours_id = type_id(our_module, ours);
        // A framework type's conversions as the full assemblies have them.
        let framework_converts =
            |id: TypeDefId| self.framework(id).flatten().is_some_and(|m| m.implicit);
        // `ours` declares `implicit operator X(ours)`.
        let ours_converts =
            ours_id.is_some_and(|id| !is_enum(id) && self.implicit_conversions(id, true));
        if ours_converts || ours_id.is_some_and(is_interface) {
            return false;
        }
        // A base class of ours declares `implicit operator X(base)`, which
        // converts ours too (`UnityEngine.Object`'s `bool` serves every
        // component). For a framework class the full assemblies say what X
        // is; `to` is the primitive parameter, None for any other.
        let inherited = |to: Option<Primitive>| {
            let mut class = ours_id.filter(|&id| !is_enum(id));
            for _ in 0..64 {
                let Some(id) = class else { break };
                let converts = match self.framework(id) {
                    Some(members) => members.is_some_and(|m| {
                        m.implicit_to.iter().any(|t| match to {
                            Some(p) => {
                                t == "*" || t == p.name() || (numeric(t) && numeric(p.name()))
                            }
                            None => t == "*",
                        })
                    }),
                    None => self.implicit_conversions(id, true),
                };
                if converts {
                    return true;
                }
                class = match self.universe.base_type(id) {
                    Ok(next) => next,
                    Err(_) => return true,
                };
            }
            false
        };
        match unmodified(theirs) {
            TypeSig::Primitive(p) => {
                !matches!(p, Primitive::Object)
                    && unmodified(ours) != unmodified(theirs)
                    && !inherited(Some(*p))
            }
            TypeSig::Type(_, _) => {
                let Some(id) = type_id(module, theirs) else {
                    return false;
                };
                if Some(id) == ours_id || is_interface(id) {
                    return false;
                }
                // A base class of ours takes it.
                let mut base = ours_id;
                for _ in 0..64 {
                    let Some(at) = base else { break };
                    if at == id {
                        return false;
                    }
                    base = match self.universe.base_type(at) {
                        Ok(next) => next,
                        Err(_) => return false,
                    };
                }
                is_enum(id)
                    || !(inherited(None)
                        || framework_converts(id)
                        || self.implicit_conversions(id, false))
            }
            _ => false,
        }
    }

    /// Whether type `id` declares an implicit conversion operator: any, or
    /// with `from_itself` one taking a value of `id`.
    fn implicit_conversions(&self, id: TypeDefId, from_itself: bool) -> bool {
        let module = self.universe.module(id.module);
        let metadata = module.metadata();
        metadata
            .type_methods(id.rid)
            .unwrap_or_default()
            .into_iter()
            .any(|m| {
                let Ok(row) = MethodDefRow::read(&metadata.tables, m) else {
                    return true;
                };
                if metadata.strings.get(row.name.0).ok().as_deref() != Some("op_Implicit") {
                    return false;
                }
                if !from_itself {
                    return true;
                }
                let Some(sig) = metadata
                    .blobs
                    .get(row.signature.0)
                    .ok()
                    .and_then(|blob| sig::method(blob).ok())
                else {
                    return true;
                };
                sig.params.first().is_none_or(|p| match unmodified(p) {
                    TypeSig::Type(_, token) => self
                        .universe
                        .resolve_type_token(id.module, *token)
                        .is_ok_and(|t| t == id),
                    _ => false,
                })
            })
    }

    /// How many methods `id` declares with the name `name`.
    fn methods_named(&self, id: TypeDefId, name: &str) -> usize {
        let module = self.universe.module(id.module);
        let metadata = module.metadata();
        metadata
            .type_methods(id.rid)
            .unwrap_or_default()
            .into_iter()
            .filter(|&m| {
                MethodDefRow::read(&metadata.tables, m)
                    .is_ok_and(|row| metadata.strings.get(row.name.0).ok().as_deref() == Some(name))
            })
            .count()
    }

    /// Whether one of two types converts to the other by an identity or
    /// implicit reference conversion through base classes.
    fn related(&self, a: Option<&TypeSig>, b: Option<&TypeSig>) -> bool {
        let (Some(a), Some(b)) = (a.map(|t| self.canonical(t)), b.map(|t| self.canonical(t)))
        else {
            return false;
        };
        let object = TypeSig::Primitive(Primitive::Object);
        if a == b || a == object || b == object {
            return true;
        }
        let token = |t: &TypeSig| match t {
            TypeSig::Type(_, token) => Some(*token),
            _ => None,
        };
        let (Some(ta), Some(tb)) = (token(&a), token(&b)) else {
            return false;
        };
        let resolve = |t: Token| {
            self.universe
                .resolve_type_token(self.cx.universe_module, t)
                .ok()
        };
        let (Some(ia), Some(ib)) = (resolve(ta), resolve(tb)) else {
            return false;
        };
        self.class_chain(ta)
            .is_some_and(|chain| chain.contains(&ib))
            || self
                .class_chain(tb)
                .is_some_and(|chain| chain.contains(&ia))
    }

    /// The operands of a call to the user-defined `==` or `!=` (`name`) of
    /// `owner`, written without their conversions to `owner` where C#
    /// would pick the same operator: `owner` declares one of that name and
    /// each operand is null or of a class deriving from `owner` with no
    /// such operator between.
    fn operator_operands(
        &self,
        name: &str,
        owner: Option<&TypeSig>,
        args: &[Expr],
    ) -> Option<Vec<String>> {
        if !matches!(name, "op_Equality" | "op_Inequality") || args.len() != 2 {
            return None;
        }
        let owner_token = match owner.map(unmodified)? {
            TypeSig::Type(_, token) => *token,
            _ => return None,
        };
        let owner_id = *self.class_chain(owner_token)?.first()?;
        if self.methods_named(owner_id, name) != 1 {
            return None;
        }
        let is_null = |e: &Expr| e.text == "null" && e.ty.is_none();
        if args.iter().all(is_null) {
            return None;
        }
        let mut texts = Vec::new();
        for arg in args {
            if is_null(arg) {
                texts.push("null".to_string());
                continue;
            }
            if arg.byref {
                return None;
            }
            let token = match arg.ty.as_ref().map(unmodified)? {
                TypeSig::Type(_, token) => *token,
                _ => return None,
            };
            let chain = self.class_chain(token)?;
            let at = chain.iter().position(|&id| id == owner_id)?;
            if chain[..at]
                .iter()
                .any(|&id| self.methods_named(id, name) > 0)
            {
                return None;
            }
            texts.push(if is_postfix(&arg.text) || structure::wrapped(&arg.text) {
                arg.text.clone()
            } else {
                format!("({})", arg.text)
            });
        }
        Some(texts)
    }

    /// Whether `op_Equality` / `op_Inequality` on `owner` is a known exact
    /// boolean complement pair (BCL primitives/value types or `UnityEngine.Object`)
    /// whose opposite operator exists and resolves identically for `args`, and we
    /// are not inside an equality operator ourselves.
    fn has_complementary_equality(
        &self,
        name: &str,
        owner: Option<&TypeSig>,
        args: &[Expr],
        unwrapped_operands: bool,
    ) -> bool {
        let opposite = match name {
            "op_Equality" => "op_Inequality",
            "op_Inequality" => "op_Equality",
            _ => return false,
        };
        if args.len() != 2 {
            return false;
        }
        // Never flip inside an equality/inequality operator body itself.
        let enclosing_module = self.universe.module(self.cx.method.module);
        if let Ok(row) = MethodDefRow::read(&enclosing_module.metadata().tables, self.cx.method.rid)
            && let Ok(enclosing_name) = enclosing_module.metadata().strings.get(row.name.0)
            && matches!(enclosing_name.as_str(), "op_Equality" | "op_Inequality")
        {
            return false;
        }
        let Some(owner_sig) = owner.map(unmodified) else {
            return false;
        };
        if matches!(owner_sig, TypeSig::Primitive(Primitive::String)) {
            return true;
        }
        let TypeSig::Type(_, token) = owner_sig else {
            return false;
        };
        let Ok(owner_id) = self
            .universe
            .resolve_type_token(self.cx.universe_module, *token)
        else {
            return false;
        };
        let Some((ns, names)) = self
            .universe
            .full_name(owner_id.module, Token::new(TableId::TypeDef, owner_id.rid))
        else {
            return false;
        };
        let known = match (ns, names.as_slice()) {
            (b"UnityEngine", [b"Object"]) => true,
            (
                b"System",
                [
                    b"String" | b"Type" | b"Delegate" | b"Decimal" | b"Guid" | b"DateTime"
                    | b"TimeSpan",
                ],
            ) => true,
            _ => false,
        };
        if !known {
            return false;
        }
        if self.methods_named(owner_id, opposite) != 1 {
            return false;
        }
        if unwrapped_operands {
            self.operator_operands(opposite, owner, args).is_some()
        } else {
            true
        }
    }

    fn as_object(&self, expr: &Expr) -> Result<String, Unsupported> {
        match expr.ty.as_ref().map(unmodified) {
            Some(sig) if self.is_reference_type(sig) => Ok(paren(&expr.text)),
            None => Ok("(object)null".into()),
            _ => Ok(format!("(object)({})", expr.text)),
        }
    }

    /// The receiver of an instance field access.
    fn receiver(&self, object: &Expr, field: Token) -> Result<String, Unsupported> {
        if object.byref {
            return Ok(object.text.clone());
        }
        let owner = self.field_owner_sig(field)?;
        if let Some(TypeSig::Ptr(inner)) = object.ty.as_ref().map(unmodified) {
            // Through a pointer to another type, as the field's own type.
            let pointee = if **inner != owner && !self.is_reference_type(&owner) {
                &owner
            } else {
                &**inner
            };
            return Ok(format!("(*({}*)({}))", self.ty(pointee)?, object.text));
        }
        // A struct's field read through an address held as a number.
        if matches!(
            object.ty.as_ref().map(unmodified),
            Some(TypeSig::Primitive(Primitive::IntPtr | Primitive::UIntPtr))
        ) && !self.is_reference_type(&owner)
        {
            return Ok(format!("(*({}*)({}))", self.ty(&owner)?, object.text));
        }
        let field_name = self
            .field(field)
            .map(|(name, _, _)| name)
            .unwrap_or_default();
        match object.ty.as_ref().map(unmodified) {
            Some(sig) if *sig == owner => Ok(paren(&object.text)),
            // A field of a base class read through `this`: `base.` reaches it
            // even when this class declares a field of the same name.
            _ if object.text == "this" && self.is_reference_type(&owner) => {
                let own =
                    self.self_type_sig(Token::new(TableId::TypeDef, self.cx.declaring.rid))?;
                if own == owner || self.derives_from(&own, &owner, &field_name) {
                    Ok("this".into())
                } else {
                    Ok("base".into())
                }
            }
            Some(sig) if self.derives_from(sig, &owner, &field_name) => Ok(paren(&object.text)),
            _ => {
                if !self.is_reference_type(&owner) {
                    // A value type passed by value: read the copy.
                    return Ok(format!("(({})({}))", self.ty(&owner)?, object.text));
                }
                Ok(format!("(({})({}))", self.ty(&owner)?, object.text))
            }
        }
    }

    fn field_owner_sig(&self, field: Token) -> Result<TypeSig, Unsupported> {
        match field.table_id() {
            Some(TableId::Field) => {
                let owner = self
                    .universe
                    .module(self.cx.universe_module)
                    .relations
                    .field_owner
                    .get(&field.rid())
                    .copied()
                    .ok_or("field without owner")?;
                self.self_type_sig(Token::new(TableId::TypeDef, owner))
            }
            Some(TableId::MemberRef) => {
                let row =
                    MemberRefRow::read(self.tables(), field.rid()).map_err(|e| e.to_string())?;
                self.token_sig(row.class)
            }
            _ => unsupported!("field token {:#010x}", field.0),
        }
    }

    /// A TypeDef as seen from inside itself: generic over its own parameters.
    fn self_type_sig(&self, token: Token) -> Result<TypeSig, Unsupported> {
        let base = self.token_sig(token)?;
        let count = self
            .universe
            .module(self.cx.universe_module)
            .relations
            .generic_params
            .get(&token)
            .map_or(0, Vec::len);
        Ok(if count > 0 {
            TypeSig::GenericInst(
                Box::new(base),
                (0..count as u32).map(TypeSig::Var).collect(),
            )
        } else {
            base
        })
    }

    /// A field's C# name, type and declaring type text.
    fn field(&self, token: Token) -> Result<(String, TypeSig, String), Unsupported> {
        let module = self.universe.module(self.cx.universe_module);
        let strings = &module.metadata().strings;
        match token.table_id() {
            Some(TableId::Field) => {
                let row = FieldRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                let name =
                    crate::decl::field_name(self.universe, self.cx.universe_module, token.rid());
                let ty = sig::field(self.blobs(row.signature.0)?).map_err(|e| e.to_string())?;
                let owner = self.ty(&self.field_owner_sig(token)?)?;
                let _ = strings;
                let ty = unmodified(&ty).clone();
                if crate::closures::is_closure_class(&owner) {
                    let text = self.ty(&ty)?;
                    crate::closures::record(
                        &mut self.closure_fields.borrow_mut(),
                        &owner,
                        &name,
                        &text,
                    );
                }
                Ok((name, ty, owner))
            }
            Some(TableId::MemberRef) => {
                let row =
                    MemberRefRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                let ty = sig::field(self.blobs(row.signature.0)?).map_err(|e| e.to_string())?;
                let parent = self.token_sig(row.class)?;
                let class_args = match &parent {
                    TypeSig::GenericInst(_, args) => args.clone(),
                    _ => Vec::new(),
                };
                let ty = subst(unmodified(&ty), &class_args, &[]);
                // A field defined in this universe may have been renamed.
                let name = match self
                    .universe
                    .resolve_member_ref(self.cx.universe_module, token.rid())
                {
                    Ok(MemberTarget::Member(MemberDef::Field(field))) => {
                        crate::decl::field_name(self.universe, field.module, field.rid)
                    }
                    _ => ident(&strings.get(row.name.0).map_err(|e| e.to_string())?),
                };
                let owner = self.ty(&parent)?;
                if crate::closures::is_closure_class(&owner) {
                    let text = self.ty(&ty)?;
                    crate::closures::record(
                        &mut self.closure_fields.borrow_mut(),
                        &owner,
                        &name,
                        &text,
                    );
                }
                Ok((name, ty, owner))
            }
            _ => unsupported!("field token {:#010x}", token.0),
        }
    }

    /// The runtime handle of a field or method, found by reflection: C#
    /// writes `ldtoken` of a member only inside expression trees.
    fn member_handle(&self, token: Token) -> Result<String, Unsupported> {
        // Public, non-public, instance, static, declared only.
        const FLAGS: &str = "(global::System.Reflection.BindingFlags)62";
        let is_field = match token.table_id() {
            Some(TableId::Field) => true,
            Some(TableId::MemberRef) => {
                let row =
                    MemberRefRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                self.blobs(row.signature.0)?.first() == Some(&0x06)
            }
            _ => false,
        };
        if is_field {
            let (name, _, owner) = self.field(token)?;
            return Ok(format!(
                "typeof({owner}).GetField(\"{}\", {FLAGS}).FieldHandle",
                name.trim_start_matches('@')
            ));
        }
        if !matches!(
            token.table_id(),
            Some(TableId::MethodDef | TableId::MemberRef)
        ) {
            unsupported!("a handle of a generic method instance");
        }
        let (name, owner, signature, _, _) = self.method_ref(token)?;
        if signature.generic_param_count > 0 {
            unsupported!("a handle of a generic method");
        }
        let owner = owner.ok_or("method handle without a declaring type")?;
        let types = signature
            .params
            .iter()
            .map(|p| Ok(format!("typeof({})", self.ty(p)?)))
            .collect::<Result<Vec<_>, Unsupported>>()?
            .join(", ");
        let types = format!("new global::System.Type[] {{ {types} }}");
        Ok(if name == ".ctor" || name == ".cctor" {
            let flags = if name == ".cctor" {
                "(global::System.Reflection.BindingFlags)40"
            } else {
                FLAGS
            };
            format!("typeof({owner}).GetConstructor({flags}, null, {types}, null).MethodHandle")
        } else {
            format!(
                "typeof({owner}).GetMethod(\"{}\", {FLAGS}, null, {types}, null).MethodHandle",
                name.trim_start_matches('@')
            )
        })
    }

    fn is_rva_field(&self, token: Token) -> bool {
        let target = match token.table_id() {
            Some(TableId::Field) => Some((self.cx.universe_module, token.rid())),
            Some(TableId::MemberRef) => match self
                .universe
                .resolve_member_ref(self.cx.universe_module, token.rid())
            {
                Ok(MemberTarget::Member(MemberDef::Field(field))) => {
                    Some((field.module, field.rid))
                }
                _ => None,
            },
            _ => None,
        };
        target.is_some_and(|(module, rid)| {
            self.universe
                .module(module)
                .relations
                .field_rva
                .contains_key(&rid)
        })
    }

    // ----- arithmetic -----

    fn binary(&mut self, op: BinaryOp, inst: &Inst, args: &[Expr]) -> Result<Expr, Unsupported> {
        let left_kind = self.kind_of_value(inst.args[0]);
        let right_kind = self.kind_of_value(inst.args[1]);
        let result_kind = self
            .function
            .value(inst.result.expect("binary result"))
            .ty
            .kind;
        if matches!(result_kind, StackKind::ByRef)
            || matches!(left_kind, StackKind::ByRef)
            || matches!(right_kind, StackKind::ByRef)
        {
            return self.byref_arithmetic(op, left_kind, right_kind, args);
        }
        let kind = match result_kind {
            StackKind::I4 | StackKind::I8 | StackKind::I | StackKind::F => result_kind,
            _ => unsupported!("arithmetic producing {result_kind:?}"),
        };
        use BinaryOp::*;
        if matches!(op, Shl | Shr | ShrUn) {
            let value = self.as_kind(&args[0], kind)?;
            let amount = self.convert(&args[1], &int())?;
            let text = match op {
                Shl => self.unchecked(format!("{} << {}", paren(&value), paren(&amount))),
                Shr => format!("({} >> {})", paren(&value), paren(&amount)),
                _ => {
                    let unsigned = Self::unsigned_of(kind).ok_or("shr.un on floating point")?;
                    let shifted = self.unchecked(format!("({unsigned})({value})"));
                    self.unchecked(format!(
                        "({})({shifted} >> {})",
                        Self::signed_of(kind),
                        paren(&amount)
                    ))
                }
            };
            return Ok(Expr::new(text, Some(Self::kind_sig(kind))));
        }
        let float_r4 = kind == StackKind::F
            && args.iter().all(|a| {
                matches!(
                    a.ty.as_ref().map(unmodified),
                    Some(TypeSig::Primitive(Primitive::R4))
                )
            });
        let operand = |this: &Self, expr: &Expr| -> Result<String, Unsupported> {
            if kind == StackKind::F {
                return this.convert(
                    expr,
                    &if float_r4 {
                        prim(Primitive::R4)
                    } else {
                        prim(Primitive::R8)
                    },
                );
            }
            this.as_kind(expr, kind)
        };
        let left = operand(self, &args[0])?;
        let right = operand(self, &args[1])?;
        let symbol = match op {
            Add | AddOvf | AddOvfUn => "+",
            Sub | SubOvf | SubOvfUn => "-",
            Mul | MulOvf | MulOvfUn => "*",
            Div | DivUn => "/",
            Rem | RemUn => "%",
            And => "&",
            Or => "|",
            Xor => "^",
            _ => unreachable!(),
        };
        let unsigned = matches!(op, DivUn | RemUn | AddOvfUn | SubOvfUn | MulOvfUn);
        let checked = matches!(
            op,
            AddOvf | AddOvfUn | SubOvf | SubOvfUn | MulOvf | MulOvfUn
        );
        let text = if unsigned {
            let unsigned_type =
                Self::unsigned_of(kind).ok_or("unsigned arithmetic on floating point")?;
            let core = format!(
                "{} {symbol} {}",
                self.unchecked(format!("({unsigned_type})({left})")),
                self.unchecked(format!("({unsigned_type})({right})"))
            );
            let core = if checked {
                format!("checked({core})")
            } else {
                format!("({core})")
            };
            self.unchecked(format!("({})({core})", Self::signed_of(kind)))
        } else {
            let core = format!("{} {symbol} {}", paren(&left), paren(&right));
            if checked {
                format!("checked({core})")
            } else {
                self.unchecked(core)
            }
        };
        let sig = if kind == StackKind::F && float_r4 {
            prim(Primitive::R4)
        } else {
            Self::kind_sig(kind)
        };
        Ok(Expr::new(text, Some(sig)))
    }

    /// `other`'s variable as a reference of `like`'s type, for Unsafe calls
    /// that take two references of one type.
    fn retype_ref(&self, other: &Expr, like: &Expr) -> Result<String, Unsupported> {
        let inner = |e: &Expr| match e.ty.as_ref().map(unmodified) {
            Some(TypeSig::ByRef(inner)) => Some((**inner).clone()),
            _ => None,
        };
        match (inner(other), inner(like)) {
            (Some(a), Some(b)) if a == b => Ok(other.text.clone()),
            (Some(a), Some(b)) => Ok(format!(
                "global::System.Runtime.CompilerServices.Unsafe.As<{}, {}>(ref {})",
                self.ty(&a)?,
                self.ty(&b)?,
                other.text
            )),
            _ => unsupported!("managed pointers of unknown type compared"),
        }
    }

    /// IL adds and subtracts bytes on managed pointers; Unsafe does the same.
    fn byref_arithmetic(
        &self,
        op: BinaryOp,
        left_kind: StackKind,
        right_kind: StackKind,
        args: &[Expr],
    ) -> Result<Expr, Unsupported> {
        let pointee = |expr: &Expr| -> Option<TypeSig> {
            match expr.ty.as_ref().map(unmodified) {
                Some(TypeSig::ByRef(inner)) => Some((**inner).clone()),
                _ => None,
            }
        };
        let unsafe_ = "global::System.Runtime.CompilerServices.Unsafe";
        match (left_kind, right_kind, op) {
            (StackKind::ByRef, StackKind::ByRef, BinaryOp::Sub) => {
                let (Some(a), Some(b)) = (pointee(&args[0]), pointee(&args[1])) else {
                    unsupported!("difference of managed pointers of unknown type")
                };
                let a_text = self.ty(&a)?;
                let b_ref = if a == b {
                    args[1].text.clone()
                } else {
                    format!(
                        "{unsafe_}.As<{}, {a_text}>(ref {})",
                        self.ty(&b)?,
                        args[1].text
                    )
                };
                Ok(Expr::new(
                    format!(
                        "{unsafe_}.ByteOffset<{a_text}>(ref {b_ref}, ref {})",
                        args[0].text
                    ),
                    Some(prim(Primitive::IntPtr)),
                ))
            }
            (StackKind::ByRef, _, BinaryOp::Add | BinaryOp::Sub)
            | (_, StackKind::ByRef, BinaryOp::Add) => {
                let (pointer, offset) = if left_kind == StackKind::ByRef {
                    (&args[0], &args[1])
                } else {
                    (&args[1], &args[0])
                };
                let Some(inner) = pointee(pointer) else {
                    unsupported!("arithmetic on a managed pointer of unknown type")
                };
                let inner_text = self.ty(&inner)?;
                let offset = self.as_kind(offset, StackKind::I)?;
                let function = if op == BinaryOp::Sub {
                    "SubtractByteOffset"
                } else {
                    "AddByteOffset"
                };
                let text = format!(
                    "{unsafe_}.{function}<{inner_text}>(ref {}, {offset})",
                    pointer.text
                );
                Ok(Expr::new(text, Some(TypeSig::ByRef(Box::new(inner)))).reference())
            }
            _ => unsupported!("arithmetic {op:?} on managed pointers"),
        }
    }

    fn compare_text(
        &self,
        condition: Condition,
        left_value: ValueId,
        right_value: ValueId,
        left: &Expr,
        right: &Expr,
    ) -> Result<(String, bool), Unsupported> {
        let left_kind = self.kind_of_value(left_value);
        let right_kind = self.kind_of_value(right_value);
        let references = |k: StackKind| {
            matches!(
                k,
                StackKind::Ref | StackKind::ByRef | StackKind::Unknown | StackKind::Value
            )
        };
        if references(left_kind) || references(right_kind) {
            if left.byref && right.byref {
                let same = format!(
                    "global::System.Runtime.CompilerServices.Unsafe.AreSame(ref {}, ref {})",
                    left.text,
                    self.retype_ref(right, left)?
                );
                let (l, r) = (&left.text, self.retype_ref(right, left)?);
                return Ok((
                    match condition {
                        Condition::Eq => same,
                        Condition::NeUn => format!("!{same}"),
                        Condition::Lt | Condition::LtUn => format!(
                            "global::System.Runtime.CompilerServices.Unsafe.IsAddressLessThan(ref {l}, ref {r})"
                        ),
                        Condition::Gt | Condition::GtUn => format!(
                            "global::System.Runtime.CompilerServices.Unsafe.IsAddressGreaterThan(ref {l}, ref {r})"
                        ),
                        Condition::Ge | Condition::GeUn => format!(
                            "!global::System.Runtime.CompilerServices.Unsafe.IsAddressLessThan(ref {l}, ref {r})"
                        ),
                        Condition::Le | Condition::LeUn => format!(
                            "!global::System.Runtime.CompilerServices.Unsafe.IsAddressGreaterThan(ref {l}, ref {r})"
                        ),
                        Condition::True | Condition::False => unreachable!(),
                    },
                    false,
                ));
            }
            let operator = match condition {
                Condition::Eq => "==",
                Condition::NeUn | Condition::GtUn => "!=",
                _ => unsupported!("ordering comparison of references"),
            };
            if left.byref || right.byref {
                // A managed pointer compared with null.
                let (reference, other) = if left.byref {
                    (left, right)
                } else {
                    (right, left)
                };
                if other.text == "null" || other.text == "0" {
                    let test = format!(
                        "global::System.Runtime.CompilerServices.Unsafe.IsNullRef(ref {})",
                        reference.text
                    );
                    return Ok((
                        if operator == "==" {
                            test
                        } else {
                            format!("!{test}")
                        },
                        false,
                    ));
                }
                unsupported!("comparison of a managed pointer with a value");
            }
            return Ok((self.reference_comparison(left, operator, right), true));
        }
        // A bool compared with 0, 1 or another bool, as compilers test
        // and negate bools: the bool itself, its negation, `==`.
        let is_bool =
            |e: &Expr| !e.byref && e.ty.as_ref().map(unmodified) == Some(&prim(Primitive::Bool));
        for (b, other) in [(left, right), (right, left)] {
            if !is_bool(b) {
                continue;
            }
            let zero = matches!(other.text.as_str(), "0" | "false");
            let one = matches!(other.text.as_str(), "1" | "true");
            let other_first = std::ptr::eq(b, right);
            match condition {
                Condition::Eq if zero => return Ok(not(b)),
                Condition::Eq if one => return Ok((paren(&b.text), b.flippable_eq)),
                Condition::NeUn if zero => return Ok((paren(&b.text), b.flippable_eq)),
                Condition::NeUn if one => return Ok(not(b)),
                // `x > 0` unsigned, the compiler's `x != 0`.
                Condition::GtUn if zero && !other_first => {
                    return Ok((paren(&b.text), b.flippable_eq));
                }
                Condition::Eq if is_bool(other) => {
                    return Ok((
                        format!("({} == {})", paren(&left.text), paren(&right.text)),
                        true,
                    ));
                }
                Condition::NeUn if is_bool(other) => {
                    return Ok((
                        format!("({} != {})", paren(&left.text), paren(&right.text)),
                        true,
                    ));
                }
                _ => {}
            }
        }
        // An enum compared for equality with one of its members' values:
        // the member, which the enum's `==` compares the same.
        if matches!(condition, Condition::Eq | Condition::NeUn) {
            for (e, other) in [(left, right), (right, left)] {
                if e.byref
                    || other
                        .ty
                        .as_ref()
                        .is_some_and(|t| self.enum_underlying(t).is_some())
                {
                    continue;
                }
                let Some(ty) = e.ty.as_ref().filter(|t| self.enum_underlying(t).is_some()) else {
                    continue;
                };
                let Some(value) = integer_literal(&other.text) else {
                    continue;
                };
                let Some(member) = self.enum_member_text(ty, value, false) else {
                    continue;
                };
                let operator = if condition == Condition::Eq {
                    "=="
                } else {
                    "!="
                };
                let text = if is_postfix(&e.text) || structure::wrapped(&e.text) {
                    e.text.clone()
                } else {
                    format!("({})", e.text)
                };
                let cmp = if std::ptr::eq(e, left) {
                    format!("({text} {operator} {member})")
                } else {
                    format!("({member} {operator} {text})")
                };
                return Ok((cmp, true));
            }
        }
        let kind = if left_kind == StackKind::F || right_kind == StackKind::F {
            StackKind::F
        } else if left_kind == StackKind::I8 || right_kind == StackKind::I8 {
            StackKind::I8
        } else if left_kind == StackKind::I || right_kind == StackKind::I {
            StackKind::I
        } else {
            StackKind::I4
        };
        let float = kind == StackKind::F;
        let operand = |expr: &Expr| -> Result<String, Unsupported> {
            if float {
                return self.convert(
                    expr,
                    &match expr.ty.as_ref().map(unmodified) {
                        Some(TypeSig::Primitive(Primitive::R4)) => prim(Primitive::R4),
                        _ => prim(Primitive::R8),
                    },
                );
            }
            self.as_kind(expr, kind)
        };
        let (l, r) = (operand(left)?, operand(right)?);
        // Inequality is the same signed or not.
        let unsigned = matches!(
            condition,
            Condition::GeUn | Condition::GtUn | Condition::LeUn | Condition::LtUn
        );
        let (l, r) = if unsigned && !float {
            let u = Self::unsigned_of(kind).expect("integer");
            (
                self.unchecked(format!("({u})({l})")),
                self.unchecked(format!("({u})({r})")),
            )
        } else {
            (paren(&l), paren(&r))
        };
        let flippable = !float && matches!(condition, Condition::Eq | Condition::NeUn);
        Ok((
            match condition {
                Condition::Eq => format!("({l} == {r})"),
                Condition::NeUn => format!("({l} != {r})"),
                // For floating point, the .un forms are also true when unordered.
                Condition::Ge => format!("({l} >= {r})"),
                Condition::Gt => format!("({l} > {r})"),
                Condition::Le => format!("({l} <= {r})"),
                Condition::Lt => format!("({l} < {r})"),
                Condition::GeUn if float => format!("!({l} < {r})"),
                Condition::GtUn if float => format!("!({l} <= {r})"),
                Condition::LeUn if float => format!("!({l} > {r})"),
                Condition::LtUn if float => format!("!({l} >= {r})"),
                Condition::GeUn => format!("({l} >= {r})"),
                Condition::GtUn => format!("({l} > {r})"),
                Condition::LeUn => format!("({l} <= {r})"),
                Condition::LtUn => format!("({l} < {r})"),
                Condition::True | Condition::False => unreachable!(),
            },
            flippable,
        ))
    }

    fn compare(&mut self, op: CompareOp, inst: &Inst, args: &[Expr]) -> Result<Expr, Unsupported> {
        let condition = match op {
            CompareOp::Eq => Condition::Eq,
            CompareOp::Gt => Condition::Gt,
            CompareOp::GtUn => Condition::GtUn,
            CompareOp::Lt => Condition::Lt,
            CompareOp::LtUn => Condition::LtUn,
        };
        let (text, flippable_eq) =
            self.compare_text(condition, inst.args[0], inst.args[1], &args[0], &args[1])?;
        let mut expr = Expr::new(text, Some(prim(Primitive::Bool)));
        expr.flippable_eq = flippable_eq;
        Ok(expr)
    }

    fn conversion(
        &mut self,
        to: ConvTarget,
        overflow: bool,
        unsigned: bool,
        inst: &Inst,
        operand: &Expr,
    ) -> Result<Expr, Unsupported> {
        let kind = self.kind_of_value(inst.args[0]);
        let (target, primitive) = match to {
            ConvTarget::I1 => ("sbyte", Primitive::I1),
            ConvTarget::I2 => ("short", Primitive::I2),
            ConvTarget::I4 => ("int", Primitive::I4),
            ConvTarget::I8 => ("long", Primitive::I8),
            ConvTarget::U1 => ("byte", Primitive::U1),
            ConvTarget::U2 => ("ushort", Primitive::U2),
            ConvTarget::U4 => ("uint", Primitive::U4),
            ConvTarget::U8 => ("ulong", Primitive::U8),
            ConvTarget::I => ("nint", Primitive::IntPtr),
            ConvTarget::U => ("nuint", Primitive::UIntPtr),
            ConvTarget::R4 => ("float", Primitive::R4),
            ConvTarget::R8 | ConvTarget::RUn => ("double", Primitive::R8),
        };
        // A value already of the target type (an array's length read as
        // a native int and converted back): nothing to convert.
        // Integers only: a conversion to double marks where `(float)` of
        // an unsigned value rounds twice.
        if !overflow
            && !matches!(to, ConvTarget::RUn | ConvTarget::R4 | ConvTarget::R8)
            && !operand.byref
            && operand.ty.as_ref().map(unmodified) == Some(&prim(primitive))
        {
            return Ok(operand.clone());
        }
        let source = if operand.byref || kind == StackKind::ByRef {
            // A managed pointer as an address (the IL relies on it being pinned).
            let inner = match operand.ty.as_ref().map(unmodified) {
                Some(TypeSig::ByRef(inner)) => self.ty(inner)?,
                _ => unsupported!("conversion of a managed pointer of unknown type"),
            };
            format!(
                "((nint)global::System.Runtime.CompilerServices.Unsafe.AsPointer<{inner}>(ref {}))",
                operand.text
            )
        } else if matches!(kind, StackKind::Ref) {
            // An object reference as the address of the object.
            format!(
                // Passed by value (no `in`): the argument need not be a
                // variable of type object.
                "global::System.Runtime.CompilerServices.Unsafe.As<object, nint>(ref global::System.Runtime.CompilerServices.Unsafe.AsRef<object>((object)({})))",
                operand.text
            )
        } else if kind == StackKind::F {
            self.convert(
                operand,
                &match operand.ty.as_ref().map(unmodified) {
                    Some(TypeSig::Primitive(Primitive::R4)) => prim(Primitive::R4),
                    _ => prim(Primitive::R8),
                },
            )?
        } else {
            self.as_kind(
                operand,
                if matches!(kind, StackKind::I4 | StackKind::I8 | StackKind::I) {
                    kind
                } else {
                    StackKind::I4
                },
            )?
        };
        // conv.u8 and conv.u zero-extend a narrower integer, as the .un
        // forms treat their source as unsigned.
        let widening_unsigned = matches!(to, ConvTarget::U8 | ConvTarget::U)
            && kind == StackKind::I4
            || to == ConvTarget::U8 && kind == StackKind::I;
        let source = if (unsigned || widening_unsigned) && kind != StackKind::F {
            self.unchecked(format!(
                "({})({source})",
                Self::unsigned_of(kind).unwrap_or("uint")
            ))
        } else {
            paren(&source)
        };
        if to == ConvTarget::R4
            && let Some(unsigned) = self.unsigned_to_float.get(&operand.text)
        {
            return Ok(Expr::new(
                self.unchecked(format!("(float){unsigned}")),
                Some(prim(Primitive::R4)),
            ));
        }
        let text = if overflow {
            format!("checked(({target}){source})")
        } else {
            self.unchecked(format!("({target}){source}"))
        };
        if to == ConvTarget::RUn {
            self.unsigned_to_float.insert(text.clone(), source.clone());
        }
        Ok(Expr::new(text, Some(prim(primitive))))
    }

    // ----- calls -----

    fn callee(&mut self, token: Token) -> Callee {
        if let Some(callee) = self.callees.get(&token) {
            return callee.clone();
        }
        let callee = self.compute_callee(token).unwrap_or_default();
        self.callees.insert(token, callee.clone());
        callee
    }

    fn resolve_method(&self, token: Token) -> Option<MethodDefId> {
        match token.table_id()? {
            TableId::MethodDef => Some(MethodDefId {
                module: self.cx.universe_module,
                rid: token.rid(),
            }),
            TableId::MemberRef => match self
                .universe
                .resolve_member_ref(self.cx.universe_module, token.rid())
                .ok()?
            {
                MemberTarget::Member(MemberDef::Method(method)) => Some(method),
                _ => None,
            },
            TableId::MethodSpec => {
                let row = MethodSpecRow::read(self.tables(), token.rid()).ok()?;
                self.resolve_method(row.method)
            }
            _ => None,
        }
    }

    fn compute_callee(&self, token: Token) -> Option<Callee> {
        let id = self.resolve_method(token)?;
        let module = self.universe.module(id.module);
        let tables = &module.metadata().tables;
        let row = MethodDefRow::read(tables, id.rid).ok()?;
        let signature = sig::method(module.metadata().blobs.get(row.signature.0).ok()?).ok()?;
        let mut callee = Callee {
            is_virtual: row.flags & 0x40 != 0,
            ..Callee::default()
        };
        callee.modes = crate::decl::param_modes(self.universe, id, &signature);
        let name = module.metadata().strings.get(row.name.0).ok()?;
        let special = row.flags & 0x800 != 0;
        if special {
            let rows = module.relations.method_semantics.get(&id.rid);
            for (association, semantics_rid) in rows.into_iter().flatten() {
                {
                    let semantics = MethodSemanticsRow::read(tables, *semantics_rid).ok()?;
                    match association.table_id()? {
                        TableId::Property => {
                            let property = PropertyRow::read(tables, association.rid()).ok()?;
                            let property_name =
                                module.metadata().strings.get(property.name.0).ok()?;
                            let getter = semantics.semantics & 0x2 != 0;
                            let index_count = signature.params.len() - usize::from(!getter);
                            if semantics.semantics & 0x3 != 0 {
                                callee.property = Some((property_name, getter, index_count));
                            }
                        }
                        TableId::Event => {
                            let event = EventRow::read(tables, association.rid()).ok()?;
                            let event_name = module.metadata().strings.get(event.name.0).ok()?;
                            if semantics.semantics & 0x18 != 0 {
                                callee.event = Some((event_name, semantics.semantics & 0x8 != 0));
                            }
                        }
                        _ => {}
                    }
                }
            }
            callee.operator = operator_symbol(&name);
        }
        if let Some((interface, interface_name)) = crate::decl::explicit_target(self.universe, id)
            && let Ok(text) = (TypeNamer {
                universe: self.universe,
                module: id.module,
            })
            .ty(&interface, &self.cx.generics)
        {
            callee.explicit = Some((text, ident(&interface_name)));
        }
        if name == ".ctor" {
            let owner = module.relations.method_owner.get(&id.rid)?;
            let owner_row = TypeDefRow::read(tables, *owner).ok()?;
            let base = owner_row.extends;
            callee.is_delegate_ctor = !base.is_null()
                && self
                    .universe
                    .full_name(id.module, base)
                    .is_some_and(|(ns, names)| {
                        ns == b"System" && names == [b"MulticastDelegate".as_slice()]
                    });
        }
        Some(callee)
    }

    /// The method's C# name, declaring type text and substituted signature.
    fn method_ref(&self, token: Token) -> Result<MethodRef, Unsupported> {
        self.method_ref_with_args(token, &[])
    }

    fn method_ref_with_args(
        &self,
        token: Token,
        method_args: &[TypeSig],
    ) -> Result<MethodRef, Unsupported> {
        let module = self.universe.module(self.cx.universe_module);
        let strings = &module.metadata().strings;
        match token.table_id() {
            Some(TableId::MethodDef) => {
                let row =
                    MethodDefRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                let signature =
                    sig::method(self.blobs(row.signature.0)?).map_err(|e| e.to_string())?;
                let owner = module
                    .relations
                    .method_owner
                    .get(&token.rid())
                    .copied()
                    .ok_or("method without owner")?;
                let owner_sig = self.self_type_sig(Token::new(TableId::TypeDef, owner))?;
                let name =
                    crate::decl::method_name(self.universe, self.cx.universe_module, token.rid());
                Ok((
                    name,
                    Some(self.ty(&owner_sig)?),
                    subst_method(&signature, &[], method_args),
                    Vec::new(),
                    Some(owner_sig),
                ))
            }
            Some(TableId::MemberRef) => {
                let row =
                    MemberRefRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                let signature =
                    sig::method(self.blobs(row.signature.0)?).map_err(|e| e.to_string())?;
                let raw = strings.get(row.name.0).map_err(|e| e.to_string())?;
                let name = match self.resolve_method(token) {
                    Some(id) => crate::decl::method_name(self.universe, id.module, id.rid),
                    None if raw == ".ctor" || raw == ".cctor" => raw.clone(),
                    None => ident(&raw),
                };
                let (owner, owner_sig, class_args) = match row.class.table_id() {
                    Some(TableId::TypeDef | TableId::TypeRef | TableId::TypeSpec) => {
                        let owner = self.token_sig(row.class)?;
                        let args = match &owner {
                            TypeSig::GenericInst(_, args) => args.clone(),
                            _ => Vec::new(),
                        };
                        (Some(self.ty(&owner)?), Some(owner), args)
                    }
                    Some(TableId::MethodDef) => {
                        let (name, owner, _, _, owner_sig) = self.method_ref(row.class)?;
                        let _ = name;
                        (owner, owner_sig, Vec::new())
                    }
                    _ => unsupported!("method reference parent {:#010x}", row.class.0),
                };
                Ok((
                    name,
                    owner,
                    subst_method(&signature, &class_args, method_args),
                    Vec::new(),
                    owner_sig,
                ))
            }
            Some(TableId::MethodSpec) => {
                let row =
                    MethodSpecRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                let args = sig::method_spec(self.blobs(row.instantiation.0)?)
                    .map_err(|e| e.to_string())?;
                let (name, owner, signature, _, owner_sig) =
                    self.method_ref_with_args(row.method, &args)?;
                let arg_texts = args
                    .iter()
                    .map(|a| self.ty(a))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((name, owner, signature, arg_texts, owner_sig))
            }
            _ => unsupported!("method token {:#010x}", token.0),
        }
    }

    fn argument(&self, arg: &Expr, param: &TypeSig, mode: &str) -> Result<String, Unsupported> {
        match unmodified(param) {
            TypeSig::ByRef(inner) => {
                let mode = if mode.is_empty() { "ref" } else { mode };
                Ok(format!("{mode} {}", self.address_as(arg, Some(inner))?))
            }
            other => self.convert(arg, other),
        }
    }

    fn call(
        &mut self,
        kind: CallKind,
        method: Token,
        inst: &Inst,
        args: Vec<Expr>,
        result: Option<ValueId>,
    ) -> Result<(), Unsupported> {
        let (name, owner, signature, type_args, owner_sig) = self.method_ref(method)?;
        let callee = self.callee(method);
        let has_this = signature.header & header::HAS_THIS != 0
            && signature.header & header::EXPLICIT_THIS == 0;
        let vararg = signature.header & header::KIND_MASK == header::VARARG;
        let owner_text = owner.clone().unwrap_or_default();
        let generic = if type_args.is_empty() {
            String::new()
        } else {
            format!("<{}>", type_args.join(", "))
        };
        let uses_locals = args.iter().any(|a| a.uses_locals);
        // A type nothing uses: naming it does nothing.
        if result.is_none_or(|r| self.uses[r.0 as usize] == 0)
            && name == "GetTypeFromHandle"
            && owner_text.ends_with("System.Type")
        {
            return Ok(());
        }

        // Array methods of multi-dimensional arrays.
        if let Some(TypeSig::Array(element, _)) = owner_sig.as_ref().map(unmodified) {
            let element = (**element).clone();
            let mut indices = Vec::new();
            let index_args = match (kind, name.as_str()) {
                (CallKind::NewObj, _) => &args[..],
                (_, "Set") => &args[1..args.len() - 1],
                _ => &args[1..],
            };
            for index in index_args {
                indices.push(self.index(index)?);
            }
            let access = |array: &Expr| format!("{}[{}]", paren(&array.text), indices.join(", "));
            let expr = match (kind, name.as_str()) {
                (CallKind::NewObj, _) => {
                    let element_text = self.ty(&element)?;
                    Expr::new(
                        format!("new {element_text}[{}]", indices.join(", ")),
                        owner_sig.clone(),
                    )
                }
                (_, "Get") => Expr::new(access(&args[0]), Some(element.clone())),
                (_, "Address") => Expr::new(
                    access(&args[0]),
                    Some(TypeSig::ByRef(Box::new(element.clone()))),
                )
                .reference(),
                (_, "Set") => {
                    let value = self.assigned(args.last().unwrap(), &element)?;
                    return self.statement(format!("{} = {value};", access(&args[0])));
                }
                _ => unsupported!("array method {name}"),
            };
            if let Some(result) = result {
                let mut expr = expr;
                expr.uses_locals = uses_locals;
                self.produce(result, expr, &inst.op)?;
            }
            return Ok(());
        }

        // Delegate construction from a method pointer.
        let pointer_argument = args.len() == 2
            && (args[1].text.starts_with("__ftn:") || args[1].text.starts_with("__vftn:"));
        if kind == CallKind::NewObj && (callee.is_delegate_ctor || pointer_argument) {
            let pointer = &args[1].text;
            let (target_method, receiver) = if let Some(rest) = pointer.strip_prefix("__vftn:") {
                let (hex, receiver) = rest.split_once(':').ok_or("bad virtual function pointer")?;
                (
                    Token(u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?),
                    Some(receiver.to_string()),
                )
            } else if let Some(hex) = pointer.strip_prefix("__ftn:") {
                (
                    Token(u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?),
                    None,
                )
            } else {
                unsupported!("delegate constructed from a computed pointer");
            };
            let (target_name, target_owner, target_sig, target_args, _) =
                self.method_ref(target_method)?;
            let generic = if target_args.is_empty() {
                String::new()
            } else {
                format!("<{}>", target_args.join(", "))
            };
            let instance = target_sig.header & header::HAS_THIS != 0;
            let group = if instance {
                let receiver = receiver.unwrap_or_else(|| args[0].text.clone());
                let owner = target_owner.ok_or("delegate target without owner")?;
                // ldftn (not ldvirtftn) of a base class method on `this`:
                // `base.M` binds without virtual dispatch, as it does.
                let base_method = pointer.starts_with("__ftn:")
                    && (receiver == "this" || self.is_this_value(inst.args[0]))
                    && !self.cx.is_value_type
                    && owner != self.declaring_type_text()?;
                if base_method {
                    format!("base.{target_name}{generic}")
                } else {
                    // C# forbids accessing a base class's `protected` member
                    // through a qualifier cast up to the base type (CS1540);
                    // keep the derived receiver as-is.
                    let is_protected = self.resolve_method(target_method).is_some_and(|id| {
                        let md = self.universe.module(id.module).metadata();
                        MethodDefRow::read(&md.tables, id.rid)
                            .is_ok_and(|r| matches!(r.flags & 7, 2 | 4 | 5))
                    });
                    if is_protected && owner != self.declaring_type_text()? {
                        format!("({receiver}).{target_name}{generic}")
                    } else if receiver == "this" && owner == self.declaring_type_text()? {
                        // A cast of `this` to its own class changes nothing
                        // member lookup sees.
                        format!("this.{target_name}{generic}")
                    } else {
                        format!("(({owner})({receiver})).{target_name}{generic}")
                    }
                }
            } else if args[0].ty.is_some() && !args[0].text.ends_with("null") {
                // A static method closed over its first argument: C# writes
                // it as an extension method group on that argument, typed as
                // the parameter so the receiver's own members do not hide it.
                let first = target_sig
                    .params
                    .first()
                    .ok_or("closed delegate over a method without parameters")?;
                let first_text = self.ty(unmodified(first))?;
                if self.declares_member(first, &target_name) {
                    // The parameter's type has a member of that name, which
                    // hides the extension: bind the argument in a helper.
                    let owner = target_owner
                        .clone()
                        .ok_or("delegate target without owner")?;
                    let helper = self.fresh("__bind");
                    let mut params = Vec::new();
                    let mut names = vec!["first".to_string()];
                    for (index, param) in target_sig.params.iter().enumerate().skip(1) {
                        if matches!(unmodified(param), TypeSig::ByRef(_)) {
                            unsupported!("closed delegate over a method with ref parameters");
                        }
                        params.push(format!("{} a{index}", self.ty(unmodified(param))?));
                        names.push(format!("a{index}"));
                    }
                    self.filter_functions.push(vec![
                        format!("static {owner_text} {helper}({first_text} first)"),
                        "{".into(),
                        format!(
                            "    return new {owner_text}(({}) => {owner}.{target_name}{generic}({}));",
                            params.join(", "),
                            names.join(", ")
                        ),
                        "}".into(),
                    ]);
                    let mut expr = Expr::new(format!("{helper}({})", args[0].text), owner_sig);
                    expr.uses_locals = uses_locals;
                    if let Some(result) = result {
                        self.produce(result, expr, &inst.op)?;
                    }
                    return Ok(());
                }
                format!("(({first_text})({})).{target_name}{generic}", args[0].text)
            } else {
                format!(
                    "{}.{target_name}{generic}",
                    target_owner.ok_or("delegate target without owner")?
                )
            };
            // An instance method's group marked: the last pass writes it
            // bare where the target gives the delegate type (see
            // `usings::method_group`). Roslyn caches the delegate of a
            // static method's group in a field, which `new` does not.
            let mut text = if instance {
                format!("new {owner_text}({}({group}))", crate::usings::METHOD_GROUP)
            } else {
                format!("new {owner_text}({group})")
            };
            // A compiler-generated method (`<Main>b__0_0`) is a lambda: mark
            // the creation so the declaration writer can put the lambda here.
            if matches!(
                target_method.table_id(),
                Some(TableId::MethodDef | TableId::MemberRef)
            ) && target_args.is_empty()
                && !pointer.starts_with("__vftn:")
                && let Some(definition) = self.resolve_method(target_method)
                && definition.module == self.cx.universe_module
                && self.is_lambda_method(definition.rid)
            {
                let receiver = if instance {
                    args[0].text.clone()
                } else {
                    String::new()
                };
                text = crate::lambda::marker(definition.rid, &receiver, &owner_text, &text);
            }
            let mut expr = Expr::new(text, owner_sig);
            expr.uses_locals = uses_locals;
            if let Some(result) = result {
                self.produce(result, expr, &inst.op)?;
            }
            return Ok(());
        }

        // RuntimeHelpers.InitializeArray(array, field) fills an array from data.
        if name == "InitializeArray" && owner_text.ends_with("RuntimeHelpers") {
            return self.initialize_array(&args);
        }
        // RuntimeHelpers.CreateSpan<T>(field) views a field's data.
        if name == "CreateSpan" && owner_text.ends_with("RuntimeHelpers") {
            let Some(hex) = args.first().and_then(|a| a.text.strip_prefix("__field:")) else {
                unsupported!("CreateSpan without a field token");
            };
            let token = Token(u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?);
            if token.table_id() != Some(TableId::Field) {
                unsupported!("CreateSpan over another module's field");
            }
            let (field_name, _, field_owner) = self.field(token)?;
            let element = type_args
                .first()
                .ok_or("CreateSpan without a type argument")?;
            let text = format!(
                "global::System.Runtime.InteropServices.MemoryMarshal.Cast<byte, {element}>(new global::System.ReadOnlySpan<byte>({field_owner}.{field_name}__data))"
            );
            let mut expr = Expr::new(text, Some(unmodified(&signature.ret).clone()));
            expr.uses_locals = false;
            return match result {
                Some(result) => self.produce(result, expr, &inst.op),
                None => Ok(()),
            };
        }
        let (receiver, rest) = if has_this && kind != CallKind::NewObj {
            (Some(&args[0]), &args[1..])
        } else {
            (None, &args[..])
        };
        let required = signature.required_param_count.min(signature.params.len());
        let mut texts = Vec::new();
        let is_operator = callee.operator.is_some();
        for (index, (arg, param)) in rest
            .iter()
            .zip(&signature.params)
            .enumerate()
            .take(required)
        {
            if is_operator && let TypeSig::ByRef(inner) = unmodified(param) {
                texts.push(self.address_as(arg, Some(inner))?);
            } else {
                let mode = callee.modes.get(index).copied().unwrap_or("");
                texts.push(self.argument(arg, param, mode)?);
            }
        }
        if vararg {
            let mut extra = Vec::new();
            for (arg, param) in rest.iter().zip(&signature.params).skip(required) {
                extra.push(self.argument(arg, param, "")?);
            }
            texts.push(format!("__arglist({})", extra.join(", ")));
        }
        // With one method of that name to call, an argument needs no cast
        // C# makes implicitly: overload resolution has nothing else to pick.
        if !vararg
            && callee.property.is_none()
            && callee.event.is_none()
            && callee.operator.is_none()
            && self.single_candidate(kind, &name, owner_sig.as_ref(), receiver)
        {
            for (index, (arg, param)) in rest
                .iter()
                .zip(&signature.params)
                .enumerate()
                .take(required)
            {
                let mode = callee.modes.get(index).copied().unwrap_or("");
                if mode.is_empty() && !matches!(unmodified(param), TypeSig::ByRef(_)) {
                    texts[index] = self.assigned_group(arg, param, false)?;
                }
            }
        }
        // `in` is only needed to choose between methods; a parameter of an
        // engine method is one in some versions of Unity and by value in
        // others, or both, where the one by value only calls the other.
        if callee.modes.contains(&"in")
            && (self.is_engine_type(owner_sig.as_ref())
                || self
                    .candidates(kind, &name, owner_sig.as_ref(), receiver)
                    .is_some_and(|(known, _)| known == 1))
        {
            for (text, mode) in texts.iter_mut().zip(&callee.modes) {
                if *mode == "in"
                    && let Some(plain) = text.strip_prefix("in ")
                {
                    *text = plain.to_string();
                }
            }
        }

        // A delegate creation over a method group as an argument where one
        // method of the name takes this many arguments: the group, which
        // only that method's parameter then converts.
        if !vararg
            && callee.property.is_none()
            && callee.event.is_none()
            && callee.operator.is_none()
            && !texts.iter().any(|t| t.contains(crate::usings::GROUP_SLOT))
            && rest
                .iter()
                .zip(&signature.params)
                .any(|(arg, param)| arg.ty.is_some() && self.is_delegate(&self.canonical(param)))
            && self.one_with_arity(kind, &name, owner_sig.as_ref(), receiver, texts.len())
        {
            for (index, (arg, param)) in rest
                .iter()
                .zip(&signature.params)
                .enumerate()
                .take(required)
            {
                let mode = callee.modes.get(index).copied().unwrap_or("");
                if mode.is_empty() && !matches!(unmodified(param), TypeSig::ByRef(_)) {
                    let slot = self.assigned_group(arg, param, true)?;
                    if slot.starts_with(crate::usings::GROUP_SLOT) {
                        texts[index] = slot;
                    }
                }
            }
        }

        // Trailing arguments that are their parameters' default values go,
        // where the shorter call still binds to this method.
        if !vararg
            && callee.property.is_none()
            && callee.event.is_none()
            && callee.operator.is_none()
            && texts.len() == signature.params.len()
        {
            let first = usize::from(has_this && kind != CallKind::NewObj);
            let values = &inst.args[first..];
            let mut drop = self.default_tail(method, values);
            // The kept arguments whose C# type is exactly their parameter's,
            // an enum or bool (a variable of it, a member or a literal),
            // rule out another method taking a different type there.
            let exact: Vec<Option<TypeSig>> = rest
                .iter()
                .zip(&signature.params)
                .zip(&texts)
                .map(|((arg, param), text)| {
                    let param = self.canonical(param);
                    let typed = arg.ty.as_ref().map(|t| self.canonical(t)) == Some(param.clone())
                        || text == "true"
                        || text == "false"
                        || self.ty(&param).is_ok_and(|t| {
                            text.strip_prefix(&format!("{t}.")).is_some_and(|m| {
                                m.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            })
                        });
                    let simple = matches!(param, TypeSig::Primitive(Primitive::Bool))
                        || matches!(param, TypeSig::Type(..));
                    (typed && simple).then_some(param)
                })
                .collect();
            let our_module = self.cx.universe_module;
            while drop > 0 {
                let kept = texts.len() - drop;
                let excluded = |module: ModuleId, sig: &MethodSig| {
                    exact
                        .iter()
                        .zip(&sig.params)
                        .take(kept)
                        .any(|(ours, theirs)| {
                            ours.as_ref().is_some_and(|ours| {
                                self.cannot_take(our_module, ours, module, theirs)
                            })
                        })
                };
                if self.one_applicable(kind, &name, owner_sig.as_ref(), receiver, kept, &excluded) {
                    break;
                }
                drop -= 1;
            }
            texts.truncate(texts.len() - drop);
        }

        let ret = unmodified(&signature.ret).clone();
        let returns = !matches!(ret, TypeSig::Primitive(Primitive::Void));

        // Constructors.
        if name == ".ctor" || name == "_ctor" {
            if kind == CallKind::NewObj {
                let text = creation(&owner_text, &texts);
                let mut expr = Expr::new(text, owner_sig);
                expr.uses_locals = uses_locals;
                if let Some(result) = result {
                    self.produce(result, expr, &inst.op)?;
                } else {
                    self.statement(format!("_ = {};", expr.text))?;
                }
                return Ok(());
            }
            let receiver = receiver.ok_or("constructor call without this")?;
            let is_this = receiver.text == "this" || self.is_this_value(inst.args[0]);
            if is_this && self.cx.is_instance_ctor && !self.cx.is_value_type {
                if self.initializer.is_some() {
                    unsupported!("base constructor call that C# cannot express as an initializer");
                }
                let own = Some(self.declaring_type_text()?) == owner;
                let call = format!(
                    "{}({})",
                    if own { "this" } else { "base" },
                    texts.join(", ")
                );
                // Placed once the body is structured; see `ctor::lift`.
                self.statement(format!("{}{call};", crate::ctor::MARKER))?;
                self.initializer = Some(call);
                return Ok(());
            }
            let target = if receiver.byref {
                receiver.text.clone()
            } else {
                // A constructor run on raw memory; on an object it would be a
                // constructor chain C# can only write as an initializer.
                let owner = owner_sig
                    .as_ref()
                    .ok_or("constructor without a declaring type")?;
                if self.is_reference_type(owner)
                    || !matches!(
                        receiver.ty.as_ref().map(unmodified),
                        Some(TypeSig::Ptr(_)) | None
                    ) && self.kind_of_value(inst.args[0]) != StackKind::I
                {
                    unsupported!("constructor call on an object that C# cannot express");
                }
                self.address_as(receiver, Some(owner))?
            };
            let value = creation(&owner_text, &texts);
            return self.statement(format!("{target} = {value};"));
        }

        // Properties, events and operators.
        if let Some((property, getter, index_count)) = callee.property.clone() {
            let member_name = if index_count > 0 {
                "Item".to_string()
            } else {
                ident(&property)
            };
            let member_params: Option<usize> = None;
            let target = match receiver {
                Some(receiver) => self.call_receiver(
                    receiver,
                    owner_sig.as_ref(),
                    &member_name,
                    member_params,
                    inst,
                )?,
                None => owner_text.clone(),
            };
            let base_access = (kind == CallKind::Call || !callee.is_virtual)
                && receiver.is_some_and(|r| r.text == "this")
                && self.is_base_class(owner_sig.as_ref());
            let target = if base_access {
                "base".to_string()
            } else {
                target
            };
            let indexed = index_count > 0;
            let access = if indexed {
                let (indices, _) = texts.split_at(index_count);
                format!("{target}[{}]", indices.join(", "))
            } else {
                format!("{target}.{}", ident(&property))
            };
            if getter {
                let mut expr = Expr::new(access, Some(ret.clone()));
                if matches!(ret, TypeSig::ByRef(_)) {
                    expr.byref = true;
                }
                expr.uses_locals = uses_locals;
                return match result {
                    Some(result) => self.produce(result, expr, &inst.op),
                    None => self.statement(format!("_ = {};", expr.text)),
                };
            }
            let value = texts.last().cloned().ok_or("setter without value")?;
            return self.statement(format!("{access} = {value};"));
        }
        if let Some((event, add)) = callee.event.clone() {
            let member_name = ident(&event);
            let member_params: Option<usize> = None;
            let target = match receiver {
                Some(receiver) => self.call_receiver(
                    receiver,
                    owner_sig.as_ref(),
                    &member_name,
                    member_params,
                    inst,
                )?,
                None => owner_text.clone(),
            };
            // A base class's event on `this`, as for properties: `base.`
            // reaches it when this class hides the name.
            let base_access = (kind == CallKind::Call || !callee.is_virtual)
                && receiver.is_some_and(|r| r.text == "this")
                && self.is_base_class(owner_sig.as_ref());
            let target = if base_access {
                "base".to_string()
            } else {
                target
            };
            let handler = texts
                .first()
                .cloned()
                .ok_or("event accessor without handler")?;
            return self.statement(format!(
                "{target}.{} {} {handler};",
                ident(&event),
                if add { "+=" } else { "-=" }
            ));
        }
        if let Some(symbol) = callee.operator {
            let unwrapped = self.operator_operands(&name, owner_sig.as_ref(), rest);
            let unwrapped_operands = unwrapped.is_some();
            let texts = unwrapped.unwrap_or(texts);
            let text = match (symbol, texts.as_slice()) {
                ("implicit" | "explicit", [operand]) => {
                    format!("(({})({operand}))", self.ty(&ret)?)
                }
                ("true", [operand]) => format!("({operand} ? true : false)"),
                ("false", [_]) => unsupported!("operator false"),
                (op, [operand]) => format!("({op}{})", paren(operand)),
                (op, [left, right]) => format!("({} {op} {})", paren(left), paren(right)),
                _ => unsupported!("operator with {} operands", texts.len()),
            };
            let mut expr = Expr::new(text, Some(ret));
            expr.uses_locals = uses_locals;
            expr.flippable_eq = self.has_complementary_equality(
                &name,
                owner_sig.as_ref(),
                rest,
                unwrapped_operands,
            );
            return match result {
                Some(result) => self.produce(result, expr, &inst.op),
                None => self.statement(format!("_ = {};", expr.text)),
            };
        }

        // An interface method a struct implements explicitly, called on the
        // struct in place (either via `constrained.` on the interface method
        // or a direct call to the explicit implementation): C# reaches it
        // without boxing only through a type parameter constrained to the
        // interface.
        let explicit_byref = callee.explicit.as_ref().and_then(|(iface, iface_name)| {
            (receiver.is_some_and(|r| r.byref)
                && type_args.is_empty()
                && !vararg
                && !signature
                    .params
                    .iter()
                    .any(|p| matches!(unmodified(p), TypeSig::ByRef(_))))
            .then(|| (iface.clone(), iface_name.clone()))
        });
        let constrained_explicit = explicit_byref.or_else(|| {
            let constrained = inst.prefixes.constrained?;
            let owner = owner_sig.as_ref()?;
            (type_args.is_empty()
                && !vararg
                && receiver.is_some_and(|r| r.byref)
                && self.is_interface(owner)
                && self.implements_explicitly(constrained, &name)
                && !signature
                    .params
                    .iter()
                    .any(|p| matches!(unmodified(p), TypeSig::ByRef(_))))
            .then(|| (owner_text.clone(), name.clone()))
        });
        if let Some((iface_text, iface_member)) = constrained_explicit {
            let receiver = receiver.ok_or("constrained call without receiver")?;
            let helper = self.fresh("__constrained");
            let mut params = vec!["ref __T self".to_string()];
            let mut names = Vec::new();
            for (index, param) in signature.params.iter().enumerate() {
                params.push(format!("{} a{index}", self.ty(unmodified(param))?));
                names.push(format!("a{index}"));
            }
            let ret_text = if returns {
                self.ty(&ret)?
            } else {
                "void".into()
            };
            self.filter_functions.push(vec![
                format!(
                    "static {ret_text} {helper}<__T>({}) where __T : {iface_text}",
                    params.join(", ")
                ),
                "{".into(),
                format!(
                    "    {}self.{iface_member}({});",
                    if returns { "return " } else { "" },
                    names.join(", ")
                ),
                "}".into(),
            ]);
            let mut arguments = vec![format!("ref {}", receiver.text)];
            arguments.extend(texts.iter().cloned());
            let text = format!("{helper}({})", arguments.join(", "));
            if returns {
                let mut expr = Expr::new(text, Some(ret.clone()));
                expr.uses_locals = true;
                return match result {
                    Some(result) => self.produce(result, expr, &inst.op),
                    None => self.statement(format!("{};", expr.text)),
                };
            }
            return self.statement(format!("{text};"));
        }
        if let Some((interface, interface_name)) = callee.explicit.clone() {
            let receiver = receiver.ok_or("explicit implementation called without a receiver")?;
            let target = format!("(({interface})({}))", self.as_object(receiver)?);
            let text = format!("{target}.{interface_name}{generic}({})", texts.join(", "));
            if returns {
                let mut expr = Expr::new(text, Some(ret.clone()));
                expr.uses_locals = uses_locals;
                return match result {
                    Some(result) => self.produce(result, expr, &inst.op),
                    None => self.statement(format!("{};", expr.text)),
                };
            }
            return self.statement(format!("{text};"));
        }
        let member_name = name.clone();
        let member_params = Some(signature.params.len());
        let call_text = match receiver {
            Some(receiver) => {
                let target = self.call_receiver(
                    receiver,
                    owner_sig.as_ref(),
                    &member_name,
                    member_params,
                    inst,
                )?;
                // A call on `this` to a base class member: `base.` reaches it
                // even when this class hides or overrides the name.
                let base_call = (kind == CallKind::Call || !callee.is_virtual)
                    && receiver.text == "this"
                    && self.is_base_class(owner_sig.as_ref())
                    && !self.cx.is_value_type;
                if base_call {
                    format!("base.{name}{generic}({})", texts.join(", "))
                } else {
                    format!("{target}.{name}{generic}({})", texts.join(", "))
                }
            }
            None => match self.extension_receiver(method, &name, &signature, rest, &owner_text)? {
                // Written `receiver.M(...)` where `using` can import the
                // owner's namespace (see `crate::extensions`).
                Some(first) => format!(
                    "{owner_text}.{}{name}{generic}({}({first}){}{})",
                    crate::extensions::CALL,
                    crate::extensions::RECEIVER,
                    if texts.len() > 1 { ", " } else { "" },
                    texts[1..].join(", ")
                ),
                None if self.interpolates(&name, owner_sig.as_ref(), &signature, rest)
                    && !texts
                        .iter()
                        .any(|t| t.contains('\u{2}') || t.contains('\n')) =>
                {
                    format!(
                        "{owner_text}.{name}({})",
                        texts
                            .iter()
                            .map(|t| format!("{}({t})", crate::interpolation::PART))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                None => format!("{owner_text}.{name}{generic}({})", texts.join(", ")),
            },
        };
        if returns {
            let mut call_text = call_text;
            if let TypeSig::Modified { required: true, .. } = &signature.ret
                && let TypeSig::ByRef(inner) = &ret
            {
                // A `ref readonly` return (required modifier InAttribute):
                // IL may write through it, C# only through AsRef.
                call_text = format!(
                    "global::System.Runtime.CompilerServices.Unsafe.AsRef<{}>(in {call_text})",
                    self.ty(inner)?
                );
            }
            let mut expr = Expr::new(call_text, Some(ret.clone()));
            if matches!(ret, TypeSig::ByRef(_)) {
                expr.byref = true;
            }
            expr.uses_locals = uses_locals;
            match result {
                Some(result) => self.produce(result, expr, &inst.op),
                None => self.statement(format!("{};", expr.text)),
            }
        } else {
            self.statement(format!("{call_text};"))
        }
    }

    /// Whether a static call is `string.Concat` of two to four strings or
    /// `string.Format` of a format and one to three objects not all
    /// strings, which the
    /// last pass writes as an interpolated string where it can (see
    /// `crate::interpolation`).
    fn interpolates(
        &self,
        name: &str,
        owner: Option<&TypeSig>,
        signature: &MethodSig,
        args: &[Expr],
    ) -> bool {
        let string = TypeSig::Primitive(Primitive::String);
        let object = TypeSig::Primitive(Primitive::Object);
        if owner.map(|o| self.canonical(o)) != Some(string.clone())
            || signature.header & header::HAS_THIS != 0
            || signature.generic_param_count != 0
            || self.canonical(&signature.ret) != string
            || !(2..=4).contains(&signature.params.len())
        {
            return false;
        }
        let params: Vec<TypeSig> = signature.params.iter().map(|p| self.canonical(p)).collect();
        match name {
            "Concat" => params.iter().all(|p| *p == string),
            // With string holes only, the interpolated string would be a
            // `Concat`: at least one hole is of another (known) type.
            "Format" => {
                let types: Option<Vec<TypeSig>> = args
                    .iter()
                    .skip(1)
                    .map(|a| a.ty.as_ref().map(|t| self.canonical(t)))
                    .collect();
                params[0] == string
                    && params[1..].iter().all(|p| *p == object)
                    && types.is_some_and(|types| types.iter().any(|t| *t != string))
            }
            _ => false,
        }
    }

    /// Whether `owner` is a class of the engine (`UnityEngine` and below).
    fn is_engine_type(&self, owner: Option<&TypeSig>) -> bool {
        let Some(TypeSig::Type(_, token)) = owner.map(unmodified) else {
            return false;
        };
        self.universe
            .resolve_type_token(self.cx.universe_module, *token)
            .ok()
            .and_then(|id| {
                self.universe
                    .full_name(id.module, Token::new(TableId::TypeDef, id.rid))
            })
            .is_some_and(|(ns, _)| ns == b"UnityEngine" || ns.starts_with(b"UnityEngine."))
    }

    /// The `UnityEngine.Mathf` methods [`crate::tidy::math_calls`] may
    /// write, where the loaded modules have them.
    fn mathf(&self) -> crate::tidy::Mathf {
        let Some(id) = self.universe.find_type(None, "UnityEngine", &["Mathf"]) else {
            return crate::tidy::Mathf::default();
        };
        // Both overloads (float and int) of each, the source's types.
        crate::tidy::Mathf {
            clamp: self.methods_named(id, "Clamp") >= 2,
            clamp01: self.methods_named(id, "Clamp01") >= 1,
            min: self.methods_named(id, "Min") >= 2,
            max: self.methods_named(id, "Max") >= 2,
        }
    }

    /// The receiver text of a static call to write as an extension method
    /// call `receiver.M(...)`, when C# binds that to the same method (see
    /// `crate::extensions`): the method is an extension method, no other
    /// class of the loaded modules declares one of that name, member lookup
    /// on the receiver's type finds nothing of that name, and the receiver
    /// converts to the first parameter by an identity, reference or boxing
    /// conversion as written.
    fn extension_receiver(
        &self,
        method: Token,
        name: &str,
        signature: &MethodSig,
        args: &[Expr],
        owner_text: &str,
    ) -> Result<Option<String>, Unsupported> {
        let (Some(param), Some(first)) = (signature.params.first(), args.first()) else {
            return Ok(None);
        };
        let param = unmodified(param);
        if matches!(
            param,
            TypeSig::ByRef(_) | TypeSig::Ptr(_) | TypeSig::FnPtr(_)
        ) || signature.header & header::KIND_MASK == header::VARARG
            || !owner_text.starts_with("global::")
            || owner_text.contains('<')
        {
            return Ok(None);
        }
        let Some(definition) = self.resolve_method(method) else {
            return Ok(None);
        };
        if !crate::extensions::has_attribute(
            self.universe,
            definition.module,
            Token::new(TableId::MethodDef, definition.rid),
            "ExtensionAttribute",
        ) {
            return Ok(None);
        }
        let Some(&owner_rid) = self
            .universe
            .module(definition.module)
            .relations
            .method_owner
            .get(&definition.rid)
        else {
            return Ok(None);
        };
        let owner_class = TypeDefId {
            module: definition.module,
            rid: owner_rid,
        };
        let index = crate::extensions::methods_by_name(self.universe);
        let others: Vec<&crate::extensions::Extension> = index
            .get(name)
            .map(|all| all.iter().filter(|e| e.class != owner_class).collect())
            .unwrap_or_default();
        let Some(first_ty) = first.ty.as_ref() else {
            return Ok(None);
        };
        if first.byref
            || first.text == "null"
            || first.text.starts_with("__")
            || first.text.contains("=>")
            || first.text.contains('\u{2}')
        {
            return Ok(None);
        }
        let text = self.argument(first, param, "")?;
        // The receiver's static type: the parameter's when the argument
        // is cast to it, else the argument's own.
        let cast = text != first.text;
        let receiver_ty = if cast {
            param.clone()
        } else {
            self.canonical(first_ty)
        };
        if !cast {
            let param_c = self.canonical(param);
            let converts = receiver_ty == param_c
                || matches!(param_c, TypeSig::Var(_) | TypeSig::MVar(_))
                || param_c == TypeSig::Primitive(Primitive::Object)
                || self.is_interface(&param_c)
                || (self.is_reference_type(&receiver_ty)
                    && self.related(Some(&receiver_ty), Some(&param_c)));
            if !converts {
                return Ok(None);
            }
        }
        if self.lookup_finds(&receiver_ty, name) != Some(false) {
            return Ok(None);
        }
        // Another class's extension method of the name that might apply
        // would join the candidates once its namespace is imported.
        for other in others {
            let applies = match &other.first {
                Some(first) => !self.never_receives(&receiver_ty, other.class.module, first),
                None => true,
            };
            if applies {
                return Ok(None);
            }
        }
        Ok(Some(text))
    }

    /// The type definition a signature names (a primitive's `System`
    /// struct or class, an array's `System.Array`) in `module`.
    fn sig_definition(&self, module: ModuleId, sig: &TypeSig) -> Option<TypeDefId> {
        let system = |n: &str| self.universe.find_type(None, "System", &[n]);
        let sig = if module == self.cx.universe_module {
            self.canonical(sig)
        } else {
            unmodified(sig).clone()
        };
        match sig {
            TypeSig::Type(_, token) => self.universe.resolve_type_token(module, token).ok(),
            TypeSig::GenericInst(generic, _) => match *generic {
                TypeSig::Type(_, token) => self.universe.resolve_type_token(module, token).ok(),
                _ => None,
            },
            TypeSig::SzArray(_) | TypeSig::Array(..) => system("Array"),
            TypeSig::Primitive(Primitive::String) => system("String"),
            TypeSig::Primitive(Primitive::Object) => system("Object"),
            _ => None,
        }
    }

    /// Whether C# refuses a cast from `from` to `to` written directly: from a
    /// class to a type parameter, or from a sealed class to an interface it
    /// does not list.
    fn casts_through_object(&self, from: Option<&TypeSig>, to: &TypeSig) -> bool {
        let Some(from) = from.filter(|t| self.is_reference_type(t)) else {
            return false;
        };
        let module = self.cx.universe_module;
        let flags = |sig: &TypeSig| {
            let id = self.sig_definition(module, sig)?;
            let tables = &self.universe.module(id.module).metadata().tables;
            Some((id, TypeDefRow::read(tables, id.rid).ok()?.flags))
        };
        let from = unmodified(from);
        if matches!(from, TypeSig::Primitive(Primitive::Object)) {
            return false;
        }
        match unmodified(to) {
            TypeSig::Var(_) | TypeSig::MVar(_) => {
                !matches!(from, TypeSig::Var(_) | TypeSig::MVar(_))
                    && flags(from).is_some_and(|(_, f)| f & 0x20 == 0)
            }
            to => match (flags(from), flags(to)) {
                (Some((id, f)), Some((_, t))) => {
                    f & 0x100 != 0
                        && t & 0x20 != 0
                        && (matches!(to, TypeSig::GenericInst(..))
                            || self
                                .interfaces_of(id)
                                .is_none_or(|i| flags(to).is_some_and(|(to, _)| !i.contains(&to))))
                }
                _ => false,
            },
        }
    }

    /// Whether C# takes a collection initializer for type `sig`: it is an
    /// `IEnumerable`, or not known not to be.
    fn is_collection(&self, sig: &TypeSig) -> bool {
        let Some(id) = self.sig_definition(self.cx.universe_module, sig) else {
            return true;
        };
        let Some(interfaces) = self.interfaces_of(id) else {
            return true;
        };
        interfaces.iter().any(|i| {
            let module = self.universe.module(i.module).metadata();
            TypeDefRow::read(&module.tables, i.rid)
                .ok()
                .and_then(|row| module.strings.get(row.name.0).ok())
                .is_some_and(|name| name == "IEnumerable")
        })
    }

    /// Every interface `id`, its base classes and their interfaces
    /// implement or derive from (`id` itself when it is one); `None` when
    /// one does not resolve.
    fn interfaces_of(&self, id: TypeDefId) -> Option<HashSet<TypeDefId>> {
        let mut found = HashSet::default();
        let mut work = vec![id];
        let mut seen = HashSet::default();
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            let module = self.universe.module(id.module);
            let metadata = module.metadata();
            let tables = &metadata.tables;
            if TypeDefRow::read(tables, id.rid).ok()?.flags & 0x20 != 0 {
                found.insert(id);
            }
            if let Some(base) = self.universe.base_type(id).ok()? {
                work.push(base);
            }
            for &row in module
                .relations
                .interface_impls
                .get(&id.rid)
                .map(Vec::as_slice)
                .unwrap_or_default()
            {
                let implementation = InterfaceImplRow::read(tables, row).ok()?;
                let token = match implementation.interface.table_id() {
                    Some(TableId::TypeSpec) => {
                        let spec =
                            TypeSpecRow::read(tables, implementation.interface.rid()).ok()?;
                        let blob = metadata.blobs.get(spec.signature.0).ok()?;
                        match sig::type_spec(blob).ok()? {
                            TypeSig::GenericInst(generic, _) => match *generic {
                                TypeSig::Type(_, token) => token,
                                _ => return None,
                            },
                            _ => return None,
                        }
                    }
                    _ => implementation.interface,
                };
                work.push(self.universe.resolve_type_token(id.module, token).ok()?);
            }
        }
        Some(found)
    }

    /// Whether a receiver of type `receiver` can never be the first
    /// argument of an extension method whose first parameter is `first`
    /// (in `module`): no identity, implicit reference or boxing conversion
    /// takes it there, the only ones C# allows for a receiver.
    fn never_receives(&self, receiver: &TypeSig, module: ModuleId, first: &TypeSig) -> bool {
        let (Some(r), Some(p)) = (
            self.sig_definition(self.cx.universe_module, receiver),
            self.sig_definition(module, first),
        ) else {
            return false;
        };
        if r == p {
            return false;
        }
        let flags = |id: TypeDefId| {
            TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
                .map(|row| row.flags)
                .ok()
        };
        let (Some(r_flags), Some(p_flags)) = (flags(r), flags(p)) else {
            return false;
        };
        let interface = |f: u32| f & 0x20 != 0;
        let (Ok(r_value), Ok(p_value)) = (
            self.universe.is_value_type(r),
            self.universe.is_value_type(p),
        ) else {
            return false;
        };
        // A struct receives only its own type.
        if p_value {
            return true;
        }
        let name = self.universe.type_name(p);
        if matches!(
            name.as_str(),
            "System.Object" | "System.ValueType" | "System.Enum"
        ) {
            return false;
        }
        if interface(p_flags) {
            // An interface receives what implements it (or one deriving
            // from it): never when every interface the receiver's type and
            // its bases implement resolves and none is it.
            return self.interfaces_of(r).is_some_and(|all| !all.contains(&p));
        }
        // A class other than those: a struct does not box to it, nor does
        // an interface convert to it.
        if r_value || interface(r_flags) {
            return true;
        }
        // Two classes: only a base class receives.
        let mut id = r;
        for _ in 0..64 {
            match self.universe.base_type(id) {
                Ok(Some(base)) if base == p => return false,
                Ok(Some(base)) => id = base,
                Ok(None) => return true,
                Err(_) => return false,
            }
        }
        false
    }

    /// Whether member lookup of `name` on a value of type `sig` finds a
    /// member (in the type, its base classes, or the base interfaces of an
    /// interface); `None` when unsure.
    fn lookup_finds(&self, sig: &TypeSig, name: &str) -> Option<bool> {
        let system = |n: &str| self.universe.find_type(None, "System", &[n]);
        let start = match self.canonical(sig) {
            TypeSig::Type(_, token) => self
                .universe
                .resolve_type_token(self.cx.universe_module, token)
                .ok()?,
            TypeSig::GenericInst(generic, _) => match *generic {
                TypeSig::Type(_, token) => self
                    .universe
                    .resolve_type_token(self.cx.universe_module, token)
                    .ok()?,
                _ => return None,
            },
            TypeSig::SzArray(_) | TypeSig::Array(..) => system("Array")?,
            TypeSig::Primitive(p) => system(match p {
                Primitive::Bool => "Boolean",
                Primitive::Char => "Char",
                Primitive::I1 => "SByte",
                Primitive::U1 => "Byte",
                Primitive::I2 => "Int16",
                Primitive::U2 => "UInt16",
                Primitive::I4 => "Int32",
                Primitive::U4 => "UInt32",
                Primitive::I8 => "Int64",
                Primitive::U8 => "UInt64",
                Primitive::R4 => "Single",
                Primitive::R8 => "Double",
                Primitive::String => "String",
                Primitive::Object => "Object",
                Primitive::IntPtr => "IntPtr",
                Primitive::UIntPtr => "UIntPtr",
                _ => return None,
            })?,
            _ => return None,
        };
        let mut work = vec![start];
        let mut seen = HashSet::default();
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            let module = self.universe.module(id.module);
            let metadata = module.metadata();
            let tables = &metadata.tables;
            let named = |index: StringIndex| metadata.strings.get(index.0).is_ok_and(|n| n == name);
            let declares = metadata
                .type_methods(id.rid)
                .unwrap_or_default()
                .into_iter()
                .any(|m| MethodDefRow::read(tables, m).is_ok_and(|r| named(r.name)))
                || metadata
                    .type_properties(id.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|p| PropertyRow::read(tables, p).is_ok_and(|r| named(r.name)))
                || metadata
                    .type_fields(id.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|f| FieldRow::read(tables, f).is_ok_and(|r| named(r.name)))
                || metadata
                    .type_events(id.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|e| EventRow::read(tables, e).is_ok_and(|r| named(r.name)))
                || module
                    .relations
                    .enclosing_type
                    .iter()
                    .any(|(&nested, &outer)| {
                        outer == id.rid
                            && TypeDefRow::read(tables, nested).is_ok_and(|r| named(r.name))
                    });
            if declares {
                return Some(true);
            }
            match self.universe.base_type(id) {
                Ok(Some(base)) => work.push(base),
                Ok(None) => {}
                Err(_) => return None,
            }
            let interface = TypeDefRow::read(tables, id.rid).ok()?.flags & 0x20 != 0;
            if interface {
                work.push(system("Object")?);
                for &row in module
                    .relations
                    .interface_impls
                    .get(&id.rid)
                    .map(Vec::as_slice)
                    .unwrap_or_default()
                {
                    let implementation = InterfaceImplRow::read(tables, row).ok()?;
                    let token = match implementation.interface.table_id() {
                        Some(TableId::TypeSpec) => {
                            let spec =
                                TypeSpecRow::read(tables, implementation.interface.rid()).ok()?;
                            let blob = metadata.blobs.get(spec.signature.0).ok()?;
                            match sig::type_spec(blob).ok()? {
                                TypeSig::GenericInst(generic, _) => match *generic {
                                    TypeSig::Type(_, token) => token,
                                    _ => return None,
                                },
                                _ => return None,
                            }
                        }
                        _ => implementation.interface,
                    };
                    work.push(self.universe.resolve_type_token(id.module, token).ok()?);
                }
            }
        }
        Some(false)
    }

    /// Whether the type a signature names declares a method, property or
    /// field called `name`.
    fn declares_member(&self, sig: &TypeSig, name: &str) -> bool {
        let Some(id) = self.class_definition(sig) else {
            return false;
        };
        let metadata = self.universe.module(id.module).metadata();
        let named = |index: StringIndex| metadata.strings.get(index.0).is_ok_and(|n| n == name);
        metadata
            .type_methods(id.rid)
            .unwrap_or_default()
            .into_iter()
            .any(|m| MethodDefRow::read(&metadata.tables, m).is_ok_and(|r| named(r.name)))
            || metadata
                .type_properties(id.rid)
                .unwrap_or_default()
                .into_iter()
                .any(|p| PropertyRow::read(&metadata.tables, p).is_ok_and(|r| named(r.name)))
            || metadata
                .type_fields(id.rid)
                .unwrap_or_default()
                .into_iter()
                .any(|f| FieldRow::read(&metadata.tables, f).is_ok_and(|r| named(r.name)))
    }

    /// Whether a type signature names an interface.
    fn is_interface(&self, sig: &TypeSig) -> bool {
        self.class_definition(sig).is_some_and(|id| {
            TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
                .is_ok_and(|r| r.flags & 0x20 != 0)
        })
    }

    /// Whether the value type `token` names has no public method `name`:
    /// it implements the interface method of that name explicitly.
    fn implements_explicitly(&self, token: Token, name: &str) -> bool {
        let Ok(sig) = self.token_sig(token) else {
            return false;
        };
        if self.is_reference_type(&sig) {
            return false;
        }
        let Some(id) = self.class_definition(&sig) else {
            return false;
        };
        let module = self.universe.module(id.module);
        let metadata = module.metadata();
        !metadata
            .type_methods(id.rid)
            .unwrap_or_default()
            .into_iter()
            .any(|m| {
                MethodDefRow::read(&metadata.tables, m).is_ok_and(|r| {
                    r.flags & 7 == 6
                        && r.flags & 0x10 == 0
                        && metadata.strings.get(r.name.0).is_ok_and(|n| n == name)
                })
            })
    }

    /// The definition a class type signature names.
    fn class_definition(&self, sig: &TypeSig) -> Option<TypeDefId> {
        match unmodified(sig) {
            TypeSig::Type(_, token) => self
                .universe
                .resolve_type_token(self.cx.universe_module, *token)
                .ok(),
            TypeSig::GenericInst(generic, _) => self.class_definition(generic),
            _ => None,
        }
    }

    /// Whether `ty` is a class deriving from class `owner` with no type in
    /// between declaring a member called `name`, so C# member lookup on `ty`
    /// finds the owner's member without a cast.
    fn derives_from(&self, ty: &TypeSig, owner: &TypeSig, name: &str) -> bool {
        self.derives_without_hiding(ty, owner, name, None)
    }

    /// Like `derives_from`, for a method with `params` parameters: C# hides
    /// by signature, so only a same-named method with as many parameters that
    /// is not an override hides it.
    fn derives_without_hiding(
        &self,
        ty: &TypeSig,
        owner: &TypeSig,
        name: &str,
        params: Option<usize>,
    ) -> bool {
        let (Some(mut current), Some(target)) =
            (self.class_definition(ty), self.class_definition(owner))
        else {
            return false;
        };
        if !self.is_reference_type(owner) || !self.is_reference_type(ty) {
            return false;
        }
        for _ in 0..64 {
            if current == target {
                return true;
            }
            let module = self.universe.module(current.module);
            // An override does not hide: lookup still reaches the same slot.
            let declares = module
                .metadata()
                .type_methods(current.rid)
                .unwrap_or_default()
                .into_iter()
                .any(|m| {
                    MethodDefRow::read(&module.metadata().tables, m).is_ok_and(|r| {
                        let same_arity = params.is_none_or(|count| {
                            module
                                .metadata()
                                .blobs
                                .get(r.signature.0)
                                .ok()
                                .and_then(|b| sig::method(b).ok())
                                .is_some_and(|s| s.params.len() == count)
                        });
                        crate::decl::method_name(self.universe, current.module, m) == name
                            && same_arity
                            && !(r.flags & 0x40 != 0 && r.flags & 0x100 == 0)
                    })
                });
            let metadata = module.metadata();
            let named = |index: StringIndex| {
                metadata
                    .strings
                    .get(index.0)
                    .is_ok_and(|n| ident(&n) == name)
            };
            let is_override_assoc = |assoc: Token| -> bool {
                module.relations.semantics.get(&assoc).is_some_and(|rids| {
                    !rids.is_empty()
                        && rids.iter().all(|&srid| {
                            MethodSemanticsRow::read(&metadata.tables, srid).is_ok_and(|s| {
                                MethodDefRow::read(&metadata.tables, s.method)
                                    .is_ok_and(|m| m.flags & 0x40 != 0 && m.flags & 0x100 == 0)
                            })
                        })
                })
            };
            let declares = declares
                || metadata
                    .type_properties(current.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|p| {
                        PropertyRow::read(&metadata.tables, p).is_ok_and(|r| named(r.name))
                            && !is_override_assoc(Token::new(TableId::Property, p))
                    })
                || metadata
                    .type_events(current.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|e| {
                        EventRow::read(&metadata.tables, e).is_ok_and(|r| named(r.name))
                            && !is_override_assoc(Token::new(TableId::Event, e))
                    })
                || metadata
                    .type_fields(current.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .any(|f| FieldRow::read(&metadata.tables, f).is_ok_and(|r| named(r.name)));
            if declares && current != target {
                return false;
            }
            match self.universe.base_type(current) {
                Ok(Some(base)) => current = base,
                _ => return false,
            }
        }
        false
    }

    fn is_base_class(&self, owner: Option<&TypeSig>) -> bool {
        let Some(owner) = owner else {
            return false;
        };
        let Some(owner_id) = self.class_definition(owner) else {
            return false;
        };
        if owner_id == self.cx.declaring {
            return false;
        }
        self.class_chain(Token::new(TableId::TypeDef, self.cx.declaring.rid))
            .is_some_and(|chain| chain.into_iter().skip(1).any(|id| id == owner_id))
    }

    fn call_receiver(
        &self,
        receiver: &Expr,
        owner: Option<&TypeSig>,
        name: &str,
        params: Option<usize>,
        inst: &Inst,
    ) -> Result<String, Unsupported> {
        if receiver.byref {
            return Ok(receiver.text.clone());
        }
        if inst.prefixes.constrained.is_some() {
            return Ok(paren(&receiver.text));
        }
        let Some(owner) = owner else {
            return Ok(paren(&receiver.text));
        };
        // A struct method called through a pointer runs on the struct the
        // pointer points at.
        if matches!(receiver.ty.as_ref().map(unmodified), Some(TypeSig::Ptr(_)))
            && !self.is_reference_type(owner)
        {
            return Ok(format!("(*({}*)({}))", self.ty(owner)?, receiver.text));
        }
        let interface = self.class_definition(owner).is_some_and(|id| {
            TypeDefRow::read(&self.universe.module(id.module).metadata().tables, id.rid)
                .is_ok_and(|r| r.flags & 0x20 != 0)
        });
        match receiver.ty.as_ref().map(unmodified) {
            Some(ty) if ty == unmodified(owner) => Ok(paren(&receiver.text)),
            // An interface member may be implemented explicitly: call it
            // through the interface.
            _ if interface => Ok(format!(
                "(({})({}))",
                self.ty(owner)?,
                self.as_object(receiver)?
            )),
            _ if receiver.text == "this"
                && (self.class_definition(owner) == Some(self.cx.declaring)
                    || self.is_base_class(Some(owner))) =>
            {
                Ok("this".into())
            }
            Some(ty) if self.derives_without_hiding(ty, owner, name, params) => {
                Ok(paren(&receiver.text))
            }
            _ => Ok(format!(
                "(({})({}))",
                self.ty(owner)?,
                self.as_object(receiver)?
            )),
        }
    }

    fn declaring_type_text(&self) -> Result<String, Unsupported> {
        let sig = self.self_type_sig(Token::new(TableId::TypeDef, self.cx.declaring.rid))?;
        self.ty(&sig)
    }

    fn initialize_array(&mut self, args: &[Expr]) -> Result<(), Unsupported> {
        let Some(hex) = args[1].text.strip_prefix("__field:") else {
            unsupported!("InitializeArray without a field token")
        };
        let token = Token(u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?);
        if token.table_id() != Some(TableId::Field) {
            unsupported!("InitializeArray from another module's field");
        }
        let bytes = crate::decl::rva_data(self.universe, self.cx.universe_module, token.rid())?;
        // The array was just created into a temporary: give the creation
        // its elements instead (`new int[] { 1, 2 }`).
        if let Some(TypeSig::SzArray(element)) = args[0].ty.as_ref().map(unmodified)
            && let Some(elements) = self.decode_elements(element, bytes)
        {
            let element_text = self.ty(element)?;
            // `T[] v = new T[n];`, or a local set (the length maybe a long).
            let creations = [
                format!(
                    " {} = new {element_text}[{}];",
                    args[0].text,
                    elements.len()
                ),
                format!(
                    " {} = new {element_text}[{}L];",
                    args[0].text,
                    elements.len()
                ),
            ];
            if let Some((line, suffix)) = self.lines.iter_mut().rev().find_map(|l| {
                let padded = format!(" {l}");
                let suffix = creations.iter().find(|c| padded.ends_with(c.as_str()))?;
                Some((l, suffix.clone()))
            }) {
                // The text before the name and the space in front of it
                // (none for a line that starts with the name).
                let head = match line.len().checked_sub(suffix.len()) {
                    Some(keep) => format!("{} ", &line[..keep]),
                    None => String::new(),
                };
                *line = format!(
                    "{head}{} = new {element_text}[] {{ {} }};",
                    args[0].text,
                    elements.join(", ")
                );
                return Ok(());
            }
        }
        let size = bytes.len();
        let list = bytes
            .iter()
            .map(|b| b.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let array = paren(&args[0].text);
        self.statement(format!(
            "global::System.Buffer.BlockCopy(new byte[] {{ {list} }}, 0, {array}, 0, {size});"
        ))
    }

    /// The elements of a primitive array stored as little-endian `bytes`.
    fn decode_elements(&self, element: &TypeSig, bytes: &[u8]) -> Option<Vec<String>> {
        let primitive = match unmodified(element) {
            TypeSig::Primitive(p) => *p,
            other => self.enum_underlying(other)?,
        };
        let enum_text = match unmodified(element) {
            TypeSig::Primitive(_) => None,
            other => Some(self.ty(other).ok()?),
        };
        let size = match primitive {
            Primitive::Bool | Primitive::I1 | Primitive::U1 => 1,
            Primitive::Char | Primitive::I2 | Primitive::U2 => 2,
            Primitive::I4 | Primitive::U4 | Primitive::R4 => 4,
            Primitive::I8 | Primitive::U8 | Primitive::R8 => 8,
            _ => return None,
        };
        if !bytes.len().is_multiple_of(size) || bytes.len() / size > 4096 {
            return None;
        }
        let mut out = Vec::new();
        for chunk in bytes.chunks(size) {
            let mut raw = [0u8; 8];
            raw[..size].copy_from_slice(chunk);
            let bits = u64::from_le_bytes(raw);
            let text = match primitive {
                Primitive::Bool => (if bits != 0 { "true" } else { "false" }).to_string(),
                Primitive::I1 => format!("{}", bits as u8 as i8),
                Primitive::U1 => format!("{}", bits as u8),
                Primitive::Char => crate::names::char_literal(bits as u16)
                    .unwrap_or_else(|| format!("'\\u{:04x}'", bits as u16)),
                Primitive::I2 => format!("{}", bits as u16 as i16),
                Primitive::U2 => format!("{}", bits as u16),
                Primitive::I4 => match bits as u32 as i32 {
                    i32::MIN => "int.MinValue".to_string(),
                    v => format!("{v}"),
                },
                Primitive::U4 => format!("{}u", bits as u32),
                Primitive::I8 => match bits as i64 {
                    i64::MIN => "long.MinValue".to_string(),
                    v => format!("{v}L"),
                },
                Primitive::U8 => format!("{bits}UL"),
                Primitive::R4 => {
                    let value = f32::from_bits(bits as u32);
                    float_literal(f64::from(value), value.is_nan(), true, bits)
                }
                Primitive::R8 => {
                    let value = f64::from_bits(bits);
                    float_literal(value, value.is_nan(), false, bits)
                }
                _ => return None,
            };
            out.push(match &enum_text {
                Some(name) => {
                    let value = match primitive {
                        Primitive::I1 => i128::from(bits as u8 as i8),
                        Primitive::I2 => i128::from(bits as u16 as i16),
                        Primitive::I4 => i128::from(bits as u32 as i32),
                        Primitive::I8 => i128::from(bits as i64),
                        _ => i128::from(bits),
                    };
                    self.enum_member_text(element, value, false)
                        .unwrap_or_else(|| format!("({name})({text})"))
                }
                None => text,
            });
        }
        Some(out)
    }

    // ----- terminators -----

    /// The assignments of an edge's values to its target's stack slots.
    fn edge_assigns(&mut self, edge: &Edge) -> Result<Vec<String>, Unsupported> {
        let target = self.function.block(edge.target).clone();
        let mut statements = Vec::new();
        let mut values = Vec::new();
        let mut params = Vec::new();
        for (index, arg) in edge.args.iter().enumerate() {
            // A slot that always holds `this` reads as `this`.
            if self.is_this_value(target.params[index]) {
                continue;
            }
            let expr = self
                .temps
                .get(arg)
                .cloned()
                .ok_or_else(|| format!("edge value v{} has no variable", arg.0))?;
            let slot = self.slot_name(target.il_start, index);
            values.push((slot, expr));
            params.push(target.params[index]);
        }
        // Parallel copy: go through temporaries when a target slot is read.
        let reads_target = values.iter().any(|(_, expr)| {
            (0..values.len()).any(|i| expr.text == self.slot_name(target.il_start, i))
        });
        if reads_target {
            let mut temps = Vec::new();
            for (slot, expr) in &values {
                let name = format!("{slot}_next");
                let ty = self.slot_sig(&self.function.value(params[temps.len()]).ty)?;
                if expr.byref {
                    let inner = match &ty {
                        TypeSig::ByRef(inner) => self.ty(inner)?,
                        other => self.ty(other)?,
                    };
                    statements.push(format!("ref {inner} {name} = ref {};", expr.text));
                } else {
                    statements.push(format!(
                        "{} {name} = {};",
                        self.ty(&ty)?,
                        self.convert(expr, &ty)?
                    ));
                }
                temps.push((slot.clone(), name, expr.byref));
            }
            for (slot, name, byref) in temps {
                statements.push(if byref {
                    format!("{slot} = ref {name};")
                } else {
                    format!("{slot} = {name};")
                });
            }
        } else {
            for (index, (slot, expr)) in values.iter().enumerate() {
                let ty = self.slot_sig(&self.function.value(params[index]).ty)?;
                statements.push(if expr.byref {
                    format!("{slot} = ref {};", expr.text)
                } else {
                    format!("{slot} = {};", self.convert(expr, &ty)?)
                });
            }
        }
        Ok(statements)
    }

    /// The label to jump to: the try's outer label when entering a try region
    /// at its first block from outside it.
    fn goto_label(&self, from: BlockId, to: BlockId) -> String {
        let target = self.function.block(to);
        let source_regions = self.region_chain(self.function.block(from).region);
        let mut outermost = None;
        for (index, region) in self.function.regions.iter().enumerate() {
            if matches!(region.kind, RegionKind::Try | RegionKind::Pinned)
                && region.start == target.il_start
                && !source_regions.contains(&RegionId(index as u32))
            {
                let size = region.end - region.start;
                if outermost.is_none_or(|(_, best)| size > best) {
                    outermost = Some((index, size));
                }
            }
        }
        match outermost {
            Some((index, _)) => format!("L_{:04x}_r{index}", target.il_start),
            None => self.label(to),
        }
    }

    fn region_chain(&self, mut region: Option<RegionId>) -> Vec<RegionId> {
        let mut chain = Vec::new();
        while let Some(id) = region {
            chain.push(id);
            region = self.function.regions[id.0 as usize].parent;
        }
        chain
    }

    fn term(&mut self, block_id: BlockId, block: &Block) -> Result<Term, Unsupported> {
        let operands = block.terminator.operands();
        let exprs = self.operands(&operands)?;
        // Values passed on edges were stored when they were produced.
        self.flush_until(self.pending.len())?;
        self.flush_initializers()?;
        let edge = |this: &mut Self, edge: &Edge| -> Result<(Vec<String>, BlockId), Unsupported> {
            Ok((this.edge_assigns(edge)?, edge.target))
        };
        Ok(match &block.terminator {
            Terminator::Jump(target) => {
                let (assigns, target) = edge(self, target)?;
                Term::Goto(assigns, target)
            }
            Terminator::Branch {
                condition,
                operands,
                taken,
                fallthrough,
            } => {
                let test = match condition {
                    Condition::True | Condition::False => {
                        let value = &exprs[0];
                        let kind = self.kind_of_value(operands[0]);
                        let when_true = *condition == Condition::True;
                        match kind {
                            StackKind::Ref | StackKind::Unknown | StackKind::Value => {
                                let null = Expr::new("null", None);
                                let operator = if when_true { "!=" } else { "==" };
                                let test = self.reference_comparison(value, operator, &null);
                                structure::strip_parens(&test).to_string()
                            }
                            StackKind::ByRef if value.byref => format!(
                                "{}global::System.Runtime.CompilerServices.Unsafe.IsNullRef(ref {})",
                                if when_true { "!" } else { "" },
                                value.text
                            ),
                            StackKind::ByRef => unsupported!("branch on a managed pointer"),
                            _ => {
                                let operator = if when_true { "!=" } else { "==" };
                                match value.ty.as_ref().map(unmodified) {
                                    Some(TypeSig::Primitive(Primitive::Bool)) => {
                                        if when_true {
                                            paren(&value.text)
                                        } else {
                                            structure::strip_parens(&not(value).0).to_string()
                                        }
                                    }
                                    Some(TypeSig::Ptr(_)) => {
                                        format!("{} {operator} null", paren(&value.text))
                                    }
                                    _ => format!(
                                        "{} {operator} 0",
                                        paren(&self.as_kind(value, kind)?)
                                    ),
                                }
                            }
                        }
                    }
                    other => {
                        self.compare_text(*other, operands[0], operands[1], &exprs[0], &exprs[1])?
                            .0
                    }
                };
                Term::Branch {
                    cond: test,
                    taken: edge(self, taken)?,
                    fall: edge(self, fallthrough)?,
                }
            }
            Terminator::Switch {
                targets, default, ..
            } => {
                // A switch on an enum value of 32 bits or fewer: on the
                // enum, its cases the members.
                let enum_switch = exprs[0]
                    .ty
                    .as_ref()
                    .filter(|sig| {
                        !exprs[0].byref
                            && !matches!(unmodified(sig), TypeSig::Primitive(_))
                            && self
                                .switch_domain(&Ty {
                                    kind: StackKind::I4,
                                    sig: Some((*sig).clone()),
                                })
                                .is_some()
                    })
                    .cloned();
                let (value, labels) = match self.string_cases.get(&block_id) {
                    Some(labels) => (exprs[0].text.clone(), labels.clone()),
                    None => match enum_switch {
                        Some(sig) => (
                            exprs[0].text.clone(),
                            (0..targets.len())
                                .map(|i| self.case_label(Some(&sig), i as i64))
                                .collect(),
                        ),
                        None => (
                            self.convert(&exprs[0], &int())?,
                            (0..targets.len()).map(|i| i.to_string()).collect(),
                        ),
                    },
                };
                let mut cases = Vec::new();
                for target in targets {
                    cases.push(edge(self, target)?);
                }
                Term::Switch {
                    value,
                    labels,
                    cases,
                    default: edge(self, default)?,
                }
            }
            Terminator::Return(value) => Term::Lines(vec![match value {
                Some(_) if self.cx.async_result.is_some() => {
                    let ret = self
                        .cx
                        .async_result
                        .clone()
                        .flatten()
                        .ok_or("value returned from an async method without one")?;
                    format!("return {};", self.assigned_group(&exprs[0], &ret, false)?)
                }
                Some(_) => {
                    let ret = self.cx.ret.clone();
                    if let TypeSig::ByRef(_) = unmodified(&ret) {
                        format!("return ref {};", self.address(&exprs[0])?)
                    } else {
                        format!("return {};", self.assigned_group(&exprs[0], &ret, false)?)
                    }
                }
                None if self.cx.yield_type.is_some() => "yield break;".into(),
                None => "return;".into(),
            }]),
            Terminator::Throw(_) => {
                let value = &exprs[0];
                Term::Lines(vec![match value.ty.as_ref().map(unmodified) {
                    Some(TypeSig::Primitive(Primitive::Object)) | None => {
                        format!("throw (global::System.Exception)({});", value.text)
                    }
                    _ => format!("throw {};", paren(&value.text)),
                }])
            }
            Terminator::Rethrow => Term::Lines(vec!["throw;".into()]),
            Terminator::Leave(target) => Term::Goto(Vec::new(), *target),
            Terminator::EndFinally => {
                let handler = self.region_chain(block.region).into_iter().find(|r| {
                    matches!(
                        self.function.regions[r.0 as usize].kind,
                        RegionKind::Finally | RegionKind::Fault
                    )
                });
                let label = handler
                    .and_then(|r| self.end_labels.get(&r.0).cloned())
                    .ok_or("endfinally outside a handler")?;
                let _ = block_id;
                Term::Lines(vec![format!("goto {label};")])
            }
            Terminator::EndFilter(_) => {
                let accept = self.convert(&exprs[0], &prim(Primitive::Bool))?;
                Term::Lines(vec![format!("return {accept};")])
            }
            Terminator::Jmp(_) => unsupported!("jmp"),
        })
    }
}

fn float_literal(value: f64, nan: bool, single: bool, bits: u64) -> String {
    let (suffix, name) = if single {
        ("f", "float")
    } else {
        ("d", "double")
    };
    if nan {
        // Keep the exact NaN payload.
        return if single {
            format!(
                "global::System.BitConverter.Int32BitsToSingle({})",
                bits as u32 as i32
            )
        } else {
            format!(
                "global::System.BitConverter.Int64BitsToDouble({})",
                bits as i64
            )
        };
    }
    // The bounds C# names.
    let named = if single {
        let v = value as f32;
        [
            (f32::MAX, "MaxValue"),
            (f32::MIN, "MinValue"),
            (f32::from_bits(1), "Epsilon"),
        ]
        .into_iter()
        .find(|(bound, _)| bound.to_bits() == v.to_bits())
        .map(|(_, n)| n)
    } else {
        [
            (f64::MAX, "MaxValue"),
            (f64::MIN, "MinValue"),
            (f64::from_bits(1), "Epsilon"),
        ]
        .into_iter()
        .find(|(bound, _)| bound.to_bits() == value.to_bits())
        .map(|(_, n)| n)
    };
    if let Some(bound) = named {
        return format!("{name}.{bound}");
    }
    if value.is_infinite() {
        return format!(
            "{name}.{}",
            if value > 0.0 {
                "PositiveInfinity"
            } else {
                "NegativeInfinity"
            }
        );
    }
    let text = if single {
        format!("{:?}", value as f32)
    } else {
        format!("{value:?}")
    };
    if text.starts_with('-') {
        format!("({text}{suffix})")
    } else {
        format!("{text}{suffix}")
    }
}

fn operator_symbol(name: &str) -> Option<&'static str> {
    Some(match name {
        "op_Addition" => "+",
        "op_Subtraction" => "-",
        "op_Multiply" => "*",
        "op_Division" => "/",
        "op_Modulus" => "%",
        "op_BitwiseAnd" => "&",
        "op_BitwiseOr" => "|",
        "op_ExclusiveOr" => "^",
        "op_LeftShift" => "<<",
        "op_RightShift" => ">>",
        "op_Equality" => "==",
        "op_Inequality" => "!=",
        "op_LessThan" => "<",
        "op_GreaterThan" => ">",
        "op_LessThanOrEqual" => "<=",
        "op_GreaterThanOrEqual" => ">=",
        "op_UnaryNegation" => "-",
        "op_UnaryPlus" => "+",
        "op_LogicalNot" => "!",
        "op_OnesComplement" => "~",
        "op_Increment" => "++",
        "op_Decrement" => "--",
        "op_Implicit" => "implicit",
        "op_Explicit" => "explicit",
        "op_True" => "true",
        "op_False" => "false",
        _ => return None,
    })
}

pub fn subst(sig: &TypeSig, class: &[TypeSig], method: &[TypeSig]) -> TypeSig {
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

pub fn subst_method(signature: &MethodSig, class: &[TypeSig], method: &[TypeSig]) -> MethodSig {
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

#[cfg(test)]
mod declare_tests {
    use super::*;

    fn line(s: &str) -> Stmt {
        Stmt::Line(s.into())
    }

    #[test]
    fn declaration_passed_by_a_jump_that_reads_it_stays_default() {
        // `goto L` from before the assignment reaches a read of x: C# would
        // report x unassigned, so x keeps its `= default` declaration.
        let mut stmts = vec![
            Stmt::If {
                cond: "c".into(),
                then: vec![Stmt::Goto("L".into())],
                otherwise: vec![],
            },
            line("x = F();"),
            Stmt::Label("L".into()),
            line("G(x);"),
        ];
        assert!(!declare_at(&mut stmts, "x = ", "int", 2));
    }

    #[test]
    fn declaration_passed_by_a_jump_that_assigns_it_first_moves_in_place() {
        let mut stmts = vec![
            Stmt::If {
                cond: "c".into(),
                then: vec![Stmt::Goto("L".into())],
                otherwise: vec![],
            },
            line("x = F();"),
            line("G(x);"),
            Stmt::Label("L".into()),
            line("x = H();"),
            line("G(x);"),
        ];
        assert!(declare_at(&mut stmts, "x = ", "int", 4));
        assert_eq!(stmts[1], line("int x = F();"));
    }
}
