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
  (b) default-local receiver: a local initialized or assigned `default`
      and then used as a call receiver on such a path.
  (c) bool-to-enum: a Boolean value (bool local, `?:` with 0/1 arms, or
      integer arithmetic over those) flowing into an enum cast, return,
      assignment or initializer.

The forward path is lexical and conservative. It walks later statements in
the same block and leaves through `if`/`else`/`try` to the statements after
them. It stops at a label (a join point), at a loop or `switch` boundary, and
after `return`/`goto`/`throw`/`break`/`continue`. A write to `P` stops the
scan: assignment, `ref`/`out`, `++`/`--`, or an assignment to a member
of `P`.

Receivers whose type is fieldless (for example `UniTaskVoid`) read nothing,
so they go to a separate `benign` count and are excluded from the gate.

Usage:
  bugshapes.py [--corpus DIR] [--games PKG ...] [--examples N] [--json OUT]
  bugshapes.py --file Assembly-CSharp.cs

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

# Types with no instance fields: reading a default value of these observes
# nothing, so calls on a default receiver are benign.
FIELDLESS = {
    "Cysharp.Threading.Tasks.UniTaskVoid",
    "Cysharp.Threading.Tasks.SwitchToThreadPoolAwaitable",
    "Cysharp.Threading.Tasks.SwitchToThreadPoolAwaitable.Awaiter",
    "Cysharp.Threading.Tasks.SwitchToTaskPoolAwaitable",
    "Cysharp.Threading.Tasks.SwitchToTaskPoolAwaitable.Awaiter",
    "System.Runtime.CompilerServices.YieldAwaitable",
    "System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter",
}

# Common external enums that the lifted assembly does not declare.
EXTERNAL_ENUMS = {
    "Space", "RuntimePlatform", "Ease", "CycleMode", "UpdateType", "Axis",
    "TouchPhase", "KeyCode", "PlayerLoopTiming", "TextAlignmentOptions",
    "FontStyles", "LoadSceneMode", "ForceMode", "ForceMode2D", "RigidbodyType2D",
    "SystemLanguage", "ScreenOrientation", "FilterMode", "TextureFormat",
    "DayOfWeek", "StringComparison", "UniTaskStatus", "LogType", "HideFlags",
    "PrimitiveType", "CameraClearFlags", "RenderMode", "ProductType",
}

FUNCS = {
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


def walk(n):
    stack = [n]
    while stack:
        x = stack.pop()
        yield x
        stack.extend(reversed(x.named_children))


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
    for n in walk(node):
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
                yield (n.start_byte, "write", None, n)
        elif t == "member_access_expression":
            e = unwrap(n.child_by_field_name("expression"))
            while e is not None and e.type == "cast_expression":
                e = unwrap(e.child_by_field_name("value"))
            if e is None or norm(txt(e)) != key:
                continue
            parent = n.parent
            if parent is not None and parent.type == "invocation_expression" \
                    and parent.child_by_field_name("function") == n:
                yield (n.start_byte, "use", "call", parent)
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

STOP_OWNERS = FUNCS | LOOPS | {
    "switch_section", "switch_statement", "switch_body", "lambda_expression",
    "anonymous_method_expression",
}
PASS_OWNERS = {
    "if_statement", "else_clause", "try_statement", "catch_clause",
    "finally_clause", "labeled_statement", "using_statement", "lock_statement",
    "fixed_statement", "unsafe_statement", "checked_statement",
}


def scan_forward(stmt, key):
    """From the statement after `stmt`, finds the first receiver use of `key`.

    Returns (pos, "use", kind, node) or None.
    """
    cur = stmt
    while True:
        parent = cur.parent
        if parent is None or parent.type in STOP_OWNERS:
            return None
        if parent.type == "block":
            sib = cur.next_named_sibling
            while sib is not None:
                r = scan_stmt(sib, key)
                if r == "stop":
                    return None
                if r is not None:
                    return r
                if sib.type in JUMPS:
                    return None
                sib = sib.next_named_sibling
            cur = parent
            continue
        if parent.type in PASS_OWNERS:
            cur = parent
            continue
        return None


def scan_stmt(s, key):
    """First event in statement `s`: a use, "stop", or None."""
    if s.type == "labeled_statement":
        return "stop"
    label_at = None
    for n in walk(s):
        if n.type == "labeled_statement":
            label_at = n.start_byte if label_at is None else min(label_at, n.start_byte)
    ev = first_event(s, key, label_at)
    if ev is None:
        return "stop" if label_at is not None else None
    if ev[1] == "write":
        return "stop"
    return ev


# --- shape (c) -------------------------------------------------------------

def bool_flow(expr, at, ctx, seen=frozenset()):
    types, inits, writes = ctx
    expr = unwrap(expr)
    if expr is None:
        return False
    if expr.type == "cast_expression":
        return bool_flow(expr.child_by_field_name("value"), at, ctx, seen)
    if expr.type == "conditional_expression":
        a = expr.child_by_field_name("consequence")
        b = expr.child_by_field_name("alternative")
        if {norm(txt(a)), norm(txt(b))} == {"0", "1"}:
            return True
        return bool_flow(a, at, ctx, seen) or bool_flow(b, at, ctx, seen)
    if expr.type == "identifier":
        name = txt(expr)
        if types.get(name) == "bool":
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
        if op in {"+", "-", "*", "&", "|", "^", "<<", ">>"}:
            return any(
                bool_flow(expr.child_by_field_name(k), at, ctx, seen)
                for k in ("left", "right")
            )
    return False


def fn_context(body):
    types, inits, writes = {}, {}, {}
    for n in walk(body):
        if n.type == "variable_declaration":
            typ = norm(txt(n.child_by_field_name("type")))
            for d in n.named_children:
                if d.type != "variable_declarator":
                    continue
                name = txt(d.child_by_field_name("name"))
                types[name] = typ
                if d.named_child_count > 1:
                    inits[name] = (d, d.named_children[-1])
        elif n.type == "assignment_expression":
            left = unwrap(n.child_by_field_name("left"))
            if left is not None and left.type == "identifier":
                writes.setdefault(txt(left), []).append((n, n.child_by_field_name("right")))
    return types, inits, writes


def is_enum(typ, enums):
    return "<" not in typ and typ.rsplit(".", 1)[-1] in enums


def scan_enums(body, ret, ctx, enums):
    types, inits, _ = ctx
    out = []
    for n in walk(body):
        if n.type == "cast_expression":
            typ, val = norm(txt(n.child_by_field_name("type"))), n.child_by_field_name("value")
        elif n.type == "return_statement":
            if not n.named_child_count:
                continue
            typ, val = ret, n.named_children[-1]
            if unwrap(val).type == "cast_expression":
                continue
        elif n.type == "assignment_expression":
            typ, val = types.get(txt(n.child_by_field_name("left")), ""), n.child_by_field_name("right")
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
        if n.type == "property_declaration" or n.type == "indexer_declaration":
            nm = n.child_by_field_name("name")
            names.append(txt(nm) if nm is not None else "this[]")
        n = n.parent
    return ".".join(reversed(names))


def scan_file(path, max_examples):
    src = Path(path).read_bytes()
    tree = PARSER.parse(src)
    enums = set(re.findall(rb"\benum\s+(\w+)", src))
    enums = {e.decode() for e in enums} | EXTERNAL_ENUMS
    counts = Counter()
    examples = {"a": [], "b": [], "c": [], "benign": []}
    by_type = {"a": Counter(), "b": Counter(), "benign": Counter()}
    methods = {"a": set(), "b": set(), "c": set()}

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
        local_types = {}
        for n in walk(body):
            if n.type == "variable_declaration":
                typ = norm(txt(n.child_by_field_name("type")))
                for d in n.named_children:
                    if d.type == "variable_declarator":
                        local_types[txt(d.child_by_field_name("name"))] = typ

        for n in walk(body):
            key = typ = stmt = None
            if n.type == "expression_statement" and n.named_child_count == 1:
                a = n.named_children[0]
                if a.type == "assignment_expression" and txt(a.child_by_field_name("operator")) == "=" \
                        and is_default(a.child_by_field_name("right")):
                    left = unwrap(a.child_by_field_name("left"))
                    key = norm(txt(left))
                    typ = default_type(a.child_by_field_name("right"))
                    if not typ and left is not None and left.type == "identifier":
                        typ = local_types.get(key, "")
                    stmt = n
                    shape = "b" if left is not None and left.type == "identifier" else "a"
            elif n.type == "local_declaration_statement":
                decl = next((c for c in n.named_children if c.type == "variable_declaration"), None)
                if decl is not None:
                    dtyp = norm(txt(decl.child_by_field_name("type")))
                    for d in decl.named_children:
                        if d.type == "variable_declarator" and d.named_child_count > 1 \
                                and is_default(d.named_children[-1]):
                            key = txt(d.child_by_field_name("name"))
                            typ = default_type(d.named_children[-1]) or dtyp
                            stmt = n
                            shape = "b"
                            break
            if key is None or not key or key == "this":
                continue
            ev = scan_forward(stmt, key)
            if ev is None:
                continue
            _, _, kind, use = ev
            line = use.start_point[0] + 1
            text = f"{norm(txt(stmt))} => {txt(use).strip()}"
            if typ in FIELDLESS:
                note("benign", fn, line, text, typ)
            else:
                note(shape, fn, line, text, typ)

        ret_node = fn.child_by_field_name("returns") or fn.child_by_field_name("type")
        ret = norm(txt(ret_node)) if ret_node is not None else ""
        ctx = fn_context(body)
        for sink in scan_enums(body, ret, ctx, enums):
            note("c", fn, sink.start_point[0] + 1, txt(sink).strip())

    return {
        "sites": dict(counts),
        "methods": {k: len(v) for k, v in methods.items()},
        "by_type": {k: dict(v.most_common(12)) for k, v in by_type.items()},
        "examples": examples,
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--corpus", type=Path,
                    default=Path(os.environ.get("FATHOM_CORPUS", Path.home() / ".cache/fathom/corpus")))
    ap.add_argument("--games", nargs="*", default=[])
    ap.add_argument("--file", type=Path)
    ap.add_argument("--examples", type=int, default=3)
    ap.add_argument("--json", type=Path)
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
        print(f"{name}: a={s.get('a', 0)} b={s.get('b', 0)} c={s.get('c', 0)} benign={s.get('benign', 0)}")
        for shape in ("a", "b", "c"):
            for ex in r["examples"][shape]:
                print(f"  ({shape}) {ex['method']}:{ex['line']}  {ex['text']}")
    print(f"TOTAL sites: a={total['a']} b={total['b']} c={total['c']} benign={total['benign']}"
          f"  methods: a={total_m['a']} b={total_m['b']} c={total_m['c']}")
    if args.json:
        args.json.write_text(json.dumps({"total": dict(total), "total_methods": dict(total_m),
                                         "games": report}, indent=2) + "\n")


if __name__ == "__main__":
    main()
