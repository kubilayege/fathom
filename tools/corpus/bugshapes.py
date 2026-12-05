#!/usr/bin/env python3
# /// script
# requires-python = ">=3.10"
# dependencies = ["tree-sitter>=0.23", "tree-sitter-c-sharp>=0.23"]
# ///
"""Corpus-wide lint for known miscompile shapes in lifted C#.

Scans `<corpus>/<group>/<pkg>/lift/cs/Assembly-CSharp.cs` for every game in
`games.txt` and reports counts and examples for:

  (a) zeroed-place receiver: a field or element place `P = default(...)`
      followed, on a forward path with no intervening write to `P`, by a
      call (or property access) whose receiver is `P`.
  (b) default-local receiver: a local declared bare, initialized or assigned `default`
      and then used as a call receiver on such a path.
  (c) bool-to-enum: a Boolean value (bool local, `?:` with 0/1 arms, or
      integer arithmetic over those) flowing into an enum cast, return,
      assignment or initializer.
  (d) async parameter dropped: an `async` method that never reads one of
      its parameters but reads a local of the same type declared bare or
      `default` (the state machine field holding the parameter became a
      local when re-sugaring lost the kickoff's copy).
  (e) wide shift of a 32-bit value: `x >> n` or `x << n` with a constant
      `n >= 32` whose left operand is a cast to, or a local or parameter
      of, `int`/`uint` (C# masks the count to 5 bits, so it shifts by
      `n - 32`; native code shifted a 64-bit value), or `(int)(x << n)`
      with `n >= 32`, which keeps none of the shifted bits.
  (g) a comparison with a NaN constant: `<`, `<=`, `>`, `>=` or `==`
      against `float.NaN`, `double.NaN` or a `BitConverter` bit cast of a
      NaN pattern, which is always false. No source writes it; it is what
      an integer comparison of a float's bits (a NaN or infinity test by
      exponent) becomes when lifted as a float comparison.
  (f) a `throw null` stub in the readable output
      (`<corpus>/<group>/<pkg>/lift/readable/Assembly-CSharp.cs`, which
      `il2cs` writes with `FATHOM_CS_MODE=both`): a `throw` of `null`,
      cast or not. A method that does not lift must show its native
      pseudocode there instead, so this must be 0. It is not looked for
      in the compile-check output (`lift/cs`), which keeps the stubs.

The forward search handles if/else arms separately and stops at labels,
loops, switches, exception regions and jumps. Expressions are scanned
lexically. A whole-place write kills the origin. A child write ends the
search for that child but can leave other parts of the receiver zeroed.

Receivers whose type is fieldless (for example `UniTaskVoid`) read nothing,
and a default `Nullable<T>`'s `GetValueOrDefault()` or `HasValue` reads what
null means, so they go to a separate `benign` count and are excluded from
the gate.

Usage:
  bugshapes.py [--corpus DIR] [--games PKG ...] [--examples N] [--json OUT]
  bugshapes.py --file Assembly-CSharp.cs [--readable-file Assembly-CSharp.cs]

Run with `uv run tools/corpus/bugshapes.py` (pulls tree-sitter), or plain
`python3` when `tree_sitter` and `tree_sitter_c_sharp` are importable. If
they are not, the directory in `$FATHOM_PYVENDOR` is added to `sys.path`.
"""
import argparse
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

try:
    import tree_sitter as ts
    import tree_sitter_c_sharp as tscs
except ImportError:
    vendor = os.environ.get(
        "FATHOM_PYVENDOR", str(Path.home() / ".cache/fathom/work/audit/vendor")
    )
    sys.path.insert(0, vendor)
    import tree_sitter as ts
    import tree_sitter_c_sharp as tscs

SCRIPT_DIR = Path(__file__).resolve().parent
PARSER = ts.Parser(ts.Language(tscs.language()))

# Observed, receiver-independent members. Keep the explicit type and
# member together so this exclusion never applies to an extension method
# or to a different member that has not been checked.
BENIGN_RECEIVERS = {
    "Cysharp.Threading.Tasks.UniTaskVoid": {"Forget"},
    "Cysharp.Threading.Tasks.SwitchToThreadPoolAwaitable.Awaiter": {
        "GetResult", "IsCompleted",
    },
    "System.Runtime.CompilerServices.YieldAwaitable": {"GetAwaiter"},
}



def benign_members(typ):
    """The benign members of a receiver type, written in full or, as the
    C# writer shortens names with `using` directives, by its last names
    (`UniTaskVoid`, `SwitchToThreadPoolAwaitable.Awaiter`)."""
    if typ in BENIGN_RECEIVERS:
        return BENIGN_RECEIVERS[typ]
    # A default `Nullable<T>` is null: reading whether it has a value, or
    # its value or default, is what the code means on a null path.
    if typ.endswith("?") or typ.startswith(("Nullable<", "System.Nullable<")):
        return ("GetValueOrDefault", "HasValue")
    for full, members in BENIGN_RECEIVERS.items():
        if full.endswith("." + typ):
            return members
    return ()


# Common external enums that the lifted assembly does not declare.
EXTERNAL_ENUMS = {
    "Space", "RuntimePlatform", "Ease", "CycleMode", "UpdateType", "Axis",
    "TouchPhase", "KeyCode", "PlayerLoopTiming", "TextAlignmentOptions",
    "FontStyles", "LoadSceneMode", "ForceMode", "ForceMode2D", "RigidbodyType2D",
    "SystemLanguage", "ScreenOrientation", "FilterMode", "TextureFormat",
    "DayOfWeek", "StringComparison", "UniTaskStatus", "LogType", "HideFlags",
    "PrimitiveType", "CameraClearFlags", "RenderMode", "ProductType",
}

NESTED_FUNCS = {"lambda_expression", "anonymous_method_expression"}

FUNCS = NESTED_FUNCS | {
    "method_declaration", "constructor_declaration", "destructor_declaration",
    "accessor_declaration", "operator_declaration",
    "conversion_operator_declaration", "local_function_statement",
}
LOOPS = {"while_statement", "do_statement", "for_statement", "foreach_statement"}
JUMPS = {
    "return_statement", "goto_statement", "throw_statement", "break_statement",
    "continue_statement",
}


def txt(n):
    return n.text.decode("utf-8", "replace") if n is not None else ""


def norm(s):
    s = re.sub(r"\s+", "", s).replace("global::", "")
    while s.startswith("(") and s.endswith(")") and balanced(s[1:-1]):
        s = s[1:-1]
    return s


def balanced(s):
    d = 0
    for ch in s:
        if ch == "(":
            d += 1
        elif ch == ")":
            d -= 1
            if d < 0:
                return False
    return d == 0


def unwrap(n):
    while n is not None and n.type in ("parenthesized_expression", "checked_expression"):
        n = n.named_children[-1] if n.named_child_count else None
    return n


def walk(n, *, owned=False):
    stack = [n]
    while stack:
        x = stack.pop()
        if owned and x != n and x.type in FUNCS:
            continue
        yield x
        stack.extend(reversed(x.named_children))


def initializer(declarator):
    return next((c.next_sibling for c in declarator.children if c.type == "="), None)


def is_default(n):
    n = unwrap(n)
    return n is not None and n.type in ("default_expression", "default_literal") or (
        n is not None and txt(n).strip() == "default"
    )


def default_type(n):
    n = unwrap(n)
    t = n.child_by_field_name("type") if n is not None else None
    if t is None and n is not None and n.type == "default_expression":
        kids = [c for c in n.named_children]
        t = kids[0] if kids else None
    return norm(txt(t)) if t is not None else ""


# --- write / use detection ------------------------------------------------

def strip_unary(s):
    return norm(re.sub(r"\+\+|--", "", s))


def events(node, key):
    """Source-ordered receiver uses and writes of place text `key` in `node`.

    Yields (pos, "use"|"write", kind, n). A plain assignment writes after its
    right side evaluates; an assignment to a member or element of `key` is a
    partial write and also ends the scan.
    """
    for n in walk(node, owned=True):
        t = n.type
        if t == "assignment_expression":
            left = norm(txt(n.child_by_field_name("left")))
            if left == key or left.startswith(key + ".") or left.startswith(key + "["):
                r = n.child_by_field_name("right")
                yield ((r.end_byte if r is not None else n.end_byte), "write", None, n)
        elif t in ("prefix_unary_expression", "postfix_unary_expression"):
            s = txt(n)
            if ("++" in s or "--" in s) and strip_unary(s) == key:
                yield (n.start_byte, "write", None, n)
            elif s.startswith("&") and norm(s[1:]) == key:
                yield (n.start_byte, "write", None, n)
        elif t == "argument":
            m = re.match(r"^(ref|out)\s+(.*)$", txt(n).strip(), re.S)
            if m and norm(m.group(2)) == key:
                # A ref/out argument can overwrite the place only when its
                # callee runs, after other argument expressions have run.
                call = n.parent.parent if n.parent is not None else None
                yield ((call.end_byte if call is not None else n.end_byte),
                       "write", None, n)
        elif t == "variable_declarator":
            if txt(n.child_by_field_name("name")) == key and initializer(n) is not None:
                yield (n.end_byte, "write", None, n)
        elif t == "member_access_expression":
            e = unwrap(n.child_by_field_name("expression"))
            cast_receiver = e is not None and e.type == "cast_expression"
            while e is not None and e.type == "cast_expression":
                e = unwrap(e.child_by_field_name("value"))
            if e is None or norm(txt(e)) != key:
                continue
            parent = n.parent
            if parent is not None and parent.type == "invocation_expression" \
                    and parent.child_by_field_name("function") == n:
                yield (n.start_byte, "use", "cast call" if cast_receiver else "call", parent)
            elif not is_write_target(n) and txt(n.child_by_field_name("name")) in PROPS:
                yield (n.start_byte, "use", "prop", n)


# Property reads that run code on the receiver. Other member reads are
# usually fields (`ValueTuple.Item1`, Unity `BezierKnot.Position`), which a
# text scan cannot tell apart from properties, so they are not counted.
PROPS = {"IsCompleted", "Result", "Status", "HasValue", "Value", "Current"}


def is_write_target(n):
    """Whether member access `n` is (a prefix of) an assignment target or a
    `ref`/`out` argument."""
    cur = n
    while cur.parent is not None and cur.parent.type in ("member_access_expression", "element_access_expression") \
            and cur.parent.child_by_field_name("expression") == cur:
        cur = cur.parent
    p = cur.parent
    if p is not None and p.type == "assignment_expression" and p.child_by_field_name("left") == cur:
        return True
    if p is not None and p.type == "argument" and re.match(r"^(ref|out)\b", txt(p).strip()):
        return True
    return False


def first_event(node, key, limit=None):
    best = None
    for ev in events(node, key):
        if limit is not None and ev[0] >= limit:
            continue
        if best is None or ev[0] < best[0]:
            best = ev
    return best


# --- forward lexical path --------------------------------------------------

BOUNDARIES = FUNCS | LOOPS | {"switch_statement", "try_statement", "labeled_statement"}


def scan_stmt(stmt, key):
    """Return (first use, can reach the next statement with the origin live)."""
    if stmt.type in BOUNDARIES:
        return None, False
    if stmt.type == "block":
        for child in stmt.named_children:
            use, live = scan_stmt(child, key)
            if use is not None or not live:
                return use, live
        return None, True
    if stmt.type == "if_statement":
        condition = stmt.child_by_field_name("condition")
        ev = first_event(condition, key) if condition is not None else None
        if ev is not None:
            return (ev, True) if ev[1] == "use" else (None, False)
        live = False
        for arm in ("consequence", "alternative"):
            child = stmt.child_by_field_name(arm)
            use, reaches = scan_stmt(child, key) if child is not None else (None, True)
            if use is not None:
                return use, reaches
            live |= reaches
        return None, live
    ev = first_event(stmt, key)
    if ev is not None:
        return (ev, True) if ev[1] == "use" else (None, False)
    return None, stmt.type not in JUMPS


def scan_forward(stmt, key, *, after=None):
    """Find a live use on a supported forward path from the origin."""
    if after is not None:
        for sibling in stmt.named_children:
            if sibling.type == "variable_declaration":
                for declarator in sibling.named_children:
                    if declarator.start_byte > after:
                        use, live = scan_stmt(declarator, key)
                        if use is not None or not live:
                            return use
    cur = stmt
    while cur.parent is not None:
        parent = cur.parent
        if parent.type == "block":
            sibling = cur.next_named_sibling
            while sibling is not None:
                use, live = scan_stmt(sibling, key)
                if use is not None or not live:
                    return use
                sibling = sibling.next_named_sibling
        elif parent.type != "if_statement":
            break
        cur = parent
    return None


# --- shape (c) -------------------------------------------------------------

def bool_flow(expr, at, ctx, seen=frozenset()):
    types, inits, writes = ctx
    expr = unwrap(expr)
    if expr is None:
        return False
    if expr.type in {"boolean_literal", "is_expression", "is_pattern_expression"}:
        return True
    if expr.type == "prefix_unary_expression" and expr.children[0].type == "!":
        return True
    if expr.type == "cast_expression":
        if norm(txt(expr.child_by_field_name("type"))) in {"bool", "System.Boolean"}:
            return True
        return bool_flow(expr.child_by_field_name("value"), at, ctx, seen)
    if expr.type == "conditional_expression":
        a = expr.child_by_field_name("consequence")
        b = expr.child_by_field_name("alternative")
        if {norm(txt(a)), norm(txt(b))} == {"0", "1"}:
            return True
        return bool_flow(a, at, ctx, seen) or bool_flow(b, at, ctx, seen)
    if expr.type == "identifier":
        name = txt(expr)
        if types.get(name) in {"bool", "System.Boolean"}:
            return True
        if name in seen:
            return False
        defs = ([inits[name]] if name in inits else []) + writes.get(name, [])
        return any(
            bool_flow(v, d.start_byte, ctx, seen | {name})
            for d, v in defs
            if v is not None and d.end_byte <= at
        )
    if expr.type == "binary_expression":
        op = txt(expr.child_by_field_name("operator"))
        if op in {"==", "!=", "<", ">", "<=", ">=", "&&", "||"}:
            return True
        if op in {"+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", ">>>"}:
            return any(
                bool_flow(expr.child_by_field_name(k), at, ctx, seen)
                for k in ("left", "right")
            )
    return False


def fn_context(fn, body):
    types, inits, writes = {}, {}, {}
    params = fn.child_by_field_name("parameters")
    if params is not None:
        for param in params.named_children:
            if param.type == "parameter":
                types[txt(param.child_by_field_name("name"))] = norm(txt(param.child_by_field_name("type")))
    for n in walk(body, owned=True):
        if n.type == "variable_declaration":
            typ = norm(txt(n.child_by_field_name("type")))
            for d in n.named_children:
                if d.type != "variable_declarator":
                    continue
                name = txt(d.child_by_field_name("name"))
                types[name] = typ
                value = initializer(d)
                if value is not None:
                    inits[name] = (d, value)
        elif n.type == "assignment_expression":
            left = unwrap(n.child_by_field_name("left"))
            if left is not None and left.type == "identifier":
                writes.setdefault(txt(left), []).append((n, n.child_by_field_name("right")))
    return types, inits, writes


def is_enum(typ, enums):
    return "<" not in typ and typ.rsplit(".", 1)[-1] in enums


def scan_enums(body, ret, ctx, enums, fields):
    types, inits, _ = ctx
    out = []
    for n in walk(body, owned=True):
        if n.type == "cast_expression":
            typ, val = norm(txt(n.child_by_field_name("type"))), n.child_by_field_name("value")
        elif n.type in {"return_statement", "arrow_expression_clause"}:
            if not n.named_child_count:
                continue
            typ, val = ret, n.named_children[-1]
            if unwrap(val).type == "cast_expression":
                continue
        elif n.type == "assignment_expression":
            lhs = norm(txt(n.child_by_field_name("left")))
            typ = fields.get(lhs[5:], "") if lhs.startswith("this.") else types.get(lhs, fields.get(lhs, ""))
            val = n.child_by_field_name("right")
            if val is None or unwrap(val).type == "cast_expression":
                continue
        elif n.type == "variable_declarator":
            name = txt(n.child_by_field_name("name"))
            if name not in inits or inits[name][0] != n:
                continue
            typ, val = types.get(name, ""), inits[name][1]
            if unwrap(val).type == "cast_expression":
                continue
        else:
            continue
        if not is_enum(typ, enums):
            continue
        if bool_flow(val, n.start_byte, ctx):
            out.append(n)
    return out


# --- driver ------------------------------------------------------------------

# --- shapes (d) and (e) ---------------------------------------------------

def scan_async_params(fn, body, local_types):
    """(d): parameters an async method never reads, with a same-typed bare
    or `default` local that it reads instead."""
    if fn.type != "method_declaration" or not any(
        c.type == "modifier" and txt(c) == "async" for c in fn.children
    ):
        return
    params = fn.child_by_field_name("parameters")
    if params is None:
        return
    used = {txt(n) for n in walk(body, owned=False) if n.type == "identifier"}
    defaults = {}
    for n in walk(body, owned=True):
        if n.type != "variable_declaration":
            continue
        typ = norm(txt(n.child_by_field_name("type")))
        for d in n.named_children:
            if d.type != "variable_declarator":
                continue
            val = initializer(d)
            if val is None or is_default(val):
                defaults.setdefault(typ, []).append((d, txt(d.child_by_field_name("name"))))
    reads = Counter(txt(n) for n in walk(body, owned=False) if n.type == "identifier")
    for param in params.named_children:
        if param.type != "parameter":
            continue
        name = txt(param.child_by_field_name("name"))
        typ = norm(txt(param.child_by_field_name("type")))
        if not name or name in used:
            continue
        for d, local in defaults.get(typ, ()):
            # The declaration's own name counts once.
            if reads[local] > 1:
                yield d, f"{typ} {name} unread; {local} = default read"
                break


def scan_wide_shifts(body, local_types):
    """(e): shifts by a constant >= 32 of a 32-bit integer, and a 32-bit
    cast of a left shift by >= 32 (keeps none of the shifted bits)."""
    narrow = ("int", "uint", "System.Int32", "System.UInt32")
    for n in walk(body, owned=False):
        if n.type == "cast_expression" and norm(txt(n.child_by_field_name("type"))) in narrow:
            inner = unwrap(n.child_by_field_name("value"))
            if inner is not None and inner.type == "binary_expression" and txt(
                inner.child_by_field_name("operator")
            ) == "<<":
                count = unwrap(inner.child_by_field_name("right"))
                if count is not None and count.type == "integer_literal":
                    try:
                        if int(txt(count).rstrip("uUlL"), 0) >= 32:
                            yield n
                    except ValueError:
                        pass
            continue
        if n.type != "binary_expression":
            continue
        op = txt(n.child_by_field_name("operator"))
        if op not in (">>", "<<", ">>>"):
            continue
        right = unwrap(n.child_by_field_name("right"))
        if right is None or right.type != "integer_literal":
            continue
        try:
            count = int(txt(right).rstrip("uUlL"), 0)
        except ValueError:
            continue
        if count < 32:
            continue
        left = unwrap(n.child_by_field_name("left"))
        if left is None:
            continue
        if left.type == "cast_expression":
            typ = norm(txt(left.child_by_field_name("type")))
        elif left.type == "identifier":
            typ = local_types.get(txt(left), "")
        else:
            continue
        if typ in narrow:
            yield n


def is_nan_constant(n):
    """Whether an expression is a NaN constant: `float.NaN`, `double.NaN`
    or `BitConverter.Int32BitsToSingle(k)` / `Int64BitsToDouble(k)` of a
    NaN bit pattern."""
    n = unwrap(n)
    if n is None:
        return False
    text = norm(txt(n))
    if text in ("float.NaN", "double.NaN", "System.Single.NaN", "System.Double.NaN",
                "Single.NaN", "Double.NaN"):
        return True
    if n.type != "invocation_expression":
        return False
    function = norm(txt(n.child_by_field_name("function")))
    args = n.child_by_field_name("arguments")
    values = [unwrap(a.named_children[0]) for a in args.named_children] if args is not None else []
    if len(values) != 1 or values[0] is None:
        return False
    try:
        k = int(txt(values[0]).strip("()").rstrip("uUlL"), 0)
    except ValueError:
        return False
    if function.endswith("Int32BitsToSingle"):
        k &= 0xFFFFFFFF
        return (k & 0x7F800000) == 0x7F800000 and (k & 0x7FFFFF) != 0
    if function.endswith("Int64BitsToDouble"):
        k &= 0xFFFFFFFFFFFFFFFF
        return (k & 0x7FF0000000000000) == 0x7FF0000000000000 and (k & 0xFFFFFFFFFFFFF) != 0
    return False


def scan_nan_compares(body):
    """(g): an ordered or `==` comparison with a NaN constant."""
    for n in walk(body, owned=False):
        if n.type != "binary_expression":
            continue
        if txt(n.child_by_field_name("operator")) not in ("<", "<=", ">", ">=", "=="):
            continue
        if is_nan_constant(n.child_by_field_name("left")) or is_nan_constant(n.child_by_field_name("right")):
            yield n


def enclosing_type_and_member(fn):
    names = []
    n = fn
    while n is not None:
        if n.type in ("class_declaration", "struct_declaration", "interface_declaration",
                      "record_declaration") or n.type in FUNCS:
            nm = n.child_by_field_name("name")
            if nm is not None:
                names.append(txt(nm))
            elif n.type == "accessor_declaration":
                names.append(txt(n).split("{")[0].split()[-1] if txt(n).strip() else "accessor")
        if n.type in NESTED_FUNCS:
            names.append(f"lambda@{n.start_point.row + 1}")
        if n.type == "property_declaration" or n.type == "indexer_declaration":
            nm = n.child_by_field_name("name")
            names.append(txt(nm) if nm is not None else "this[]")
        n = n.parent
    return ".".join(reversed(names))


def scan_file(path, max_examples):
    src = Path(path).read_bytes()
    tree = PARSER.parse(src)
    enums = {
        txt(n.child_by_field_name("name"))
        for n in walk(tree.root_node)
        if n.type == "enum_declaration"
    } | EXTERNAL_ENUMS
    type_fields = {}
    counts = Counter()
    examples = {"a": [], "b": [], "c": [], "d": [], "e": [], "g": [], "benign": []}
    by_type = {"a": Counter(), "b": Counter(), "benign": Counter()}
    methods = {"a": set(), "b": set(), "c": set(), "d": set(), "e": set(), "g": set()}

    def note(shape, fn, line, text, typ=None):
        counts[shape] += 1
        if shape in methods:
            methods[shape].add(fn.id)
        if typ is not None and shape in by_type:
            by_type[shape][typ] += 1
        if len(examples[shape]) < max_examples:
            examples[shape].append({
                "method": enclosing_type_and_member(fn),
                "line": line,
                "text": text[:200],
                **({"type": typ} if typ else {}),
            })

    for fn in walk(tree.root_node):
        if fn.type not in FUNCS:
            continue
        body = fn.child_by_field_name("body")
        if body is None:
            continue
        owner = fn.parent
        while owner is not None and owner.type not in {"class_declaration", "struct_declaration", "record_declaration"}:
            owner = owner.parent
        fields = {}
        if owner is not None:
            if owner.id not in type_fields:
                declarations = owner.child_by_field_name("body")
                fields = {}
                for member in declarations.named_children if declarations is not None else ():
                    if member.type == "field_declaration":
                        decl = next((c for c in member.named_children if c.type == "variable_declaration"), None)
                        if decl is not None:
                            typ = norm(txt(decl.child_by_field_name("type")))
                            for d in decl.named_children:
                                if d.type == "variable_declarator":
                                    fields[txt(d.child_by_field_name("name"))] = typ
                    elif member.type == "property_declaration":
                        fields[txt(member.child_by_field_name("name"))] = norm(txt(member.child_by_field_name("type")))
                type_fields[owner.id] = fields
            fields = type_fields[owner.id]

        ctx = fn_context(fn, body)
        local_types, _, _ = ctx

        def receiver(origin, stmt, key, typ, shape, after=None):
            ev = scan_forward(stmt, key, after=after)
            if ev is None:
                return
            _, _, kind, use = ev
            member = use.child_by_field_name("function") if kind == "call" else use if kind == "prop" else None
            name = txt(member.child_by_field_name("name")) if member is not None else ""
            text = f"{norm(txt(origin))} => {txt(use).strip()}"
            if name in benign_members(typ):
                shape = "benign"
            note(shape, fn, use.start_point.row + 1, text, typ)

        for n in walk(body, owned=True):
            if n.type == "expression_statement" and n.named_child_count == 1:
                assignment = n.named_children[0]
                if assignment.type != "assignment_expression" or txt(assignment.child_by_field_name("operator")) != "=":
                    continue
                right = assignment.child_by_field_name("right")
                if not is_default(right):
                    continue
                left = unwrap(assignment.child_by_field_name("left"))
                key = norm(txt(left))
                if not key or key == "this":
                    continue
                name = key[5:] if key.startswith("this.") else key
                is_local = left.type == "identifier" and name in local_types
                typ = default_type(right) or (local_types.get(name, "") if is_local else fields.get(name, ""))
                receiver(n, n, key, typ, "b" if is_local else "a")
            elif n.type == "local_declaration_statement":
                decl = next((c for c in n.named_children if c.type == "variable_declaration"), None)
                if decl is None:
                    continue
                dtyp = norm(txt(decl.child_by_field_name("type")))
                for d in decl.named_children:
                    if d.type != "variable_declarator":
                        continue
                    val = initializer(d)
                    if val is None or is_default(val):
                        key = txt(d.child_by_field_name("name"))
                        receiver(d, n, key, default_type(val) or dtyp, "b", after=d.start_byte)

        for site, text in scan_async_params(fn, body, local_types):
            note("d", fn, site.start_point.row + 1, text)
        for site in scan_wide_shifts(body, local_types):
            note("e", fn, site.start_point.row + 1, txt(site).strip())
        for site in scan_nan_compares(body):
            note("g", fn, site.start_point.row + 1, txt(site).strip())

        ret_node = fn.child_by_field_name("returns") or fn.child_by_field_name("type")
        if fn.type == "accessor_declaration" and any(c.type == "get" for c in fn.children):
            prop = fn.parent.parent
            ret_node = prop.child_by_field_name("type")
        ret = norm(txt(ret_node))
        for sink in scan_enums(body, ret, ctx, enums, fields):
            note("c", fn, sink.start_point.row + 1, txt(sink).strip())

    return {
        "sites": dict(counts),
        "methods": {k: len(v) for k, v in methods.items()},
        "by_type": {k: dict(v.most_common(12)) for k, v in by_type.items()},
        "examples": examples,
    }


def is_null(n):
    """Whether an expression is `null`, through parentheses and casts."""
    while n is not None and n.type in ("parenthesized_expression", "cast_expression"):
        n = n.child_by_field_name("value") if n.type == "cast_expression" else (
            n.named_children[0] if n.named_children else None)
    return n is not None and n.type == "null_literal"


def scan_stubs(path, max_examples):
    """Shape (f): `throw null` stubs (cast or not) in readable output."""
    tree = PARSER.parse(Path(path).read_bytes())
    sites = []
    for n in walk(tree.root_node):
        if n.type in ("throw_statement", "throw_expression"):
            value = n.named_children[0] if n.named_children else None
            if is_null(value):
                sites.append(n)
    return {
        "sites": len(sites),
        "examples": [{"line": n.start_point.row + 1, "text": txt(n).strip()}
                     for n in sites[:max_examples]],
    }


def games(corpus, only):
    for line in (SCRIPT_DIR / "games.txt").read_text().splitlines():
        parts = line.split()
        if len(parts) < 2 or parts[0].startswith("#"):
            continue
        grp, pkg = parts[0], parts[1]
        if only and pkg not in only and grp not in only:
            continue
        yield pkg, corpus / grp / pkg / "lift/cs/Assembly-CSharp.cs"


def readable_of(path):
    """The readable output next to a compile-check `lift/cs` file."""
    return path.parent.parent / "readable" / path.name


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--corpus", type=Path,
                    default=Path(os.environ.get("FATHOM_CORPUS", Path.home() / ".cache/fathom/corpus")))
    ap.add_argument("--games", nargs="*", default=[])
    ap.add_argument("--file", type=Path)
    ap.add_argument("--examples", type=int, default=3)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--readable-file", type=Path,
                    help="with --file: the readable output to look for (f) in")
    args = ap.parse_args()

    targets = [(args.file.name, args.file)] if args.file else list(games(args.corpus, set(args.games)))
    report = {}
    total = Counter()
    total_m = Counter()
    for name, path in targets:
        if not path.exists():
            print(f"{name}: missing {path}")
            continue
        r = scan_file(path, args.examples)
        report[name] = r
        total.update(r["sites"])
        total_m.update(r["methods"])
        s = r["sites"]
        readable = args.readable_file if args.file else readable_of(path)
        f_count = "missing"
        if readable is not None and readable.exists():
            stubs = scan_stubs(readable, args.examples)
            r["readable"] = stubs
            s["f"] = stubs["sites"]
            total["f"] += stubs["sites"]
            f_count = stubs["sites"]
        print(f"{name}: a={s.get('a', 0)} b={s.get('b', 0)} c={s.get('c', 0)} "
              f"d={s.get('d', 0)} e={s.get('e', 0)} f={f_count} g={s.get('g', 0)} "
              f"benign={s.get('benign', 0)}")
        for shape in ("a", "b", "c", "d", "e", "g"):
            for ex in r["examples"][shape]:
                print(f"  ({shape}) {ex['method']}:{ex['line']}  {ex['text']}")
        for ex in r.get("readable", {}).get("examples", []):
            print(f"  (f) {readable}:{ex['line']}  {ex['text']}")
    print(f"TOTAL sites: a={total['a']} b={total['b']} c={total['c']} d={total['d']} "
          f"e={total['e']} f={total['f']} g={total['g']} benign={total['benign']}  methods: "
          f"a={total_m['a']} b={total_m['b']} c={total_m['c']} d={total_m['d']} e={total_m['e']} "
          f"g={total_m['g']}")
    if args.json:
        args.json.write_text(json.dumps({"total": dict(total), "total_methods": dict(total_m),
                                         "games": report}, indent=2) + "\n")


if __name__ == "__main__":
    main()
