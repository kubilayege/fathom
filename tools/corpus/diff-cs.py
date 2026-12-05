#!/usr/bin/env python3
"""Compare previously lifted Assembly-CSharp.cs method bodies against current run."""
import argparse
import difflib
import os
import re

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CORPUS = os.environ.get(
    "FATHOM_CORPUS", os.path.expanduser("~/.cache/fathom/corpus")
)
GAMES_FILE = os.path.join(SCRIPT_DIR, "games.txt")

TYPE_RE = re.compile(
    r"\b(namespace|class|struct|interface|enum)\s+([^\s:{<]+(?:<[^>]+>)?)")
STUB_LINES = {
    "throw (global::System.Exception)(null);",
}


def load_games(path=GAMES_FILE):
    games = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            parts = line.split()
            if len(parts) >= 2:
                games.append((parts[0], parts[1]))
    return games


QUALIFIED_RE = re.compile(r"(?:global::)?(?:[A-Za-z_@][\w@]*\.)+(?=[A-Za-z_@])")
DOTTED_RE = re.compile(r"(?<![\w@.])(?:global::)?[A-Za-z_@][\w@]*(?:\.[A-Za-z_@][\w@]*)*")
NULLABLE_RE = re.compile(r"\bNullable<")


def unnullable(text):
    """`Nullable<T>` as `T?`, nested type arguments included."""
    while True:
        m = NULLABLE_RE.search(text)
        if not m:
            return text
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {"<": 1, ">": -1}.get(text[i], 0)
            i += 1
        if depth:
            return text
        text = text[: m.start()] + text[m.end() : i - 1] + "?" + text[i:]


def key_text(signature):
    """A method's signature with types by their last name, so the same
    method matches across runs that qualify names differently."""
    text = signature.replace("global::", "").replace("unsafe ", "")
    text = re.sub(r" : base\(\)$", "", text)
    return unnullable(QUALIFIED_RE.sub("", text))


def namespaces_of(path):
    """The namespaces a file declares or imports."""
    found = set()
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.match(r"\s*(?:using|namespace)\s+([\w.@]+)\s*;?\s*$", line)
            if m:
                parts = m.group(1).split(".")
                for end in range(1, len(parts) + 1):
                    found.add(".".join(parts[:end]))
    return found


def body_text(lines, namespaces):
    """Body lines without `global::` and namespace qualifiers (--normalize)."""

    def unqualify(m):
        parts = m.group(0).removeprefix("global::").split(".")
        for end in range(len(parts) - 1, 0, -1):
            if ".".join(parts[:end]) in namespaces:
                return ".".join(parts[end:])
        return ".".join(parts)

    out = []
    for line in lines:
        out.append(unnullable(DOTTED_RE.sub(unqualify, line)))
    return out


def is_stub(body_lines):
    stripped = [l.strip() for l in body_lines if l.strip()]
    if not stripped:
        return False
    if len(stripped) == 1 and (
        stripped[0] in STUB_LINES
        or stripped[0].startswith("throw null; // fathom: unsupported:")
    ):
        return True
    return False


def parse_methods(path):
    """Return dict[(scope_key, sig)] -> (is_stub, body_lines)."""
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        lines = f.read().splitlines()

    methods = {}
    occ = {}
    scope_stack = []  # list of (indent, name)
    n = len(lines)
    i = 0
    while i < n:
        line = lines[i]
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))

        if stripped == "}":
            while scope_stack and scope_stack[-1][0] >= indent:
                scope_stack.pop()
            i += 1
            continue

        if (
            i + 1 < n
            and lines[i + 1].strip() == "{"
            and (len(lines[i + 1]) - len(lines[i + 1].lstrip(" "))) == indent
        ):
            m_type = TYPE_RE.search(stripped)
            is_container = False
            if m_type and not ("(" in stripped.split(m_type.group(1))[0]):
                is_container = True
            elif (
                stripped.split()[-1] not in ("get", "set", "add", "remove")
                and "(" not in stripped
            ):
                is_container = True

            if is_container:
                label = key_text(m_type.group(2) if m_type else stripped)
                scope_stack.append((indent, label))
                i += 2
                continue
            else:
                start = i + 2
                j = start
                while j < n:
                    if (
                        lines[j].strip() == "}"
                        and (len(lines[j]) - len(lines[j].lstrip(" "))) == indent
                    ):
                        break
                    j += 1
                body = lines[start:j]
                scope = ".".join(name for _, name in scope_stack)
                base_key = (scope, key_text(stripped))
                k = occ.get(base_key, 0)
                occ[base_key] = k + 1
                key = base_key if k == 0 else (scope, f"{base_key[1]}#{k}")
                methods[key] = (is_stub(body), body)
                i = j + 1
                continue
        i += 1
    return methods


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default=DEFAULT_CORPUS, help="Corpus root dir")
    ap.add_argument(
        "--prev",
        default=None,
        help="Folder with <pkg>.cs snapshots (default: <corpus>/prev_cs)",
    )
    ap.add_argument(
        "--show", type=int, default=10, help="Show diffs for up to N changed methods"
    )
    ap.add_argument("--list", action="store_true", help="List all changed method keys")
    ap.add_argument("--games", nargs="*", help="Subset of games")
    ap.add_argument(
        "--normalize",
        action="store_true",
        help="Compare bodies without global:: qualifiers",
    )
    args = ap.parse_args()

    prev_dir = args.prev or os.path.join(args.corpus, "prev_cs")
    games = load_games()

    tot_changed = tot_new = tot_regressed = tot_prev_lifted = 0
    shown = 0
    for sub, g in games:
        if args.games and g not in args.games and sub not in args.games:
            continue
        prev_p = os.path.join(prev_dir, f"{g}.cs")
        curr_p = os.path.join(args.corpus, sub, g, "lift/cs/Assembly-CSharp.cs")
        if not os.path.exists(prev_p) or not os.path.exists(curr_p):
            print(f"{g:28s} MISSING ({prev_p} or {curr_p})")
            continue
        pm = parse_methods(prev_p)
        cm = parse_methods(curr_p)
        namespaces = namespaces_of(prev_p) | namespaces_of(curr_p) if args.normalize else set()

        changed = []
        newly_lifted = []
        regressed = []
        prev_lifted = 0
        for key, (p_stub, p_body) in pm.items():
            if not p_stub:
                prev_lifted += 1
            if key not in cm:
                if not p_stub:
                    regressed.append(key)
                continue
            c_stub, c_body = cm[key]
            if p_stub and not c_stub:
                newly_lifted.append(key)
            elif not p_stub and c_stub:
                regressed.append(key)
            elif (
                not p_stub
                and not c_stub
                and p_body != c_body
                and (
                    not args.normalize
                    or body_text(p_body, namespaces) != body_text(c_body, namespaces)
                )
            ):
                changed.append((key, p_body, c_body))

        tot_changed += len(changed)
        tot_new += len(newly_lifted)
        tot_regressed += len(regressed)
        tot_prev_lifted += prev_lifted
        print(
            f"{g:28s} prev_lifted={prev_lifted:6d}  new={len(newly_lifted):+5d}"
            f"  regressed={len(regressed):4d}  changed={len(changed):4d}"
        )
        if args.list:
            for key, _, _ in changed:
                print(f"    CHANGED: {key[0]} :: {key[1]}")
            for key in regressed:
                print(f"    REGRESSED: {key[0]} :: {key[1]}")
        for key, p_body, c_body in changed:
            if shown < args.show:
                shown += 1
                print(f"--- DIFF [{g}] {key[0]} :: {key[1]}")
                for dl in difflib.unified_diff(
                    p_body, c_body, fromfile="prev", tofile="curr", lineterm=""
                ):
                    print("  " + dl)

    print("-" * 76)
    print(
        f"{'TOTAL':28s} prev_lifted={tot_prev_lifted:6d}  new={tot_new:+5d}"
        f"  regressed={tot_regressed:4d}  changed={tot_changed:4d}"
    )


if __name__ == "__main__":
    main()
