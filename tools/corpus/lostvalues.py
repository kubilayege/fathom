#!/usr/bin/env python3
"""Two signs of a value the lifter lost, per lifted game.

  unset     IL locals read on a path that never set them. C# has no such
            thing, so the lifter missed what the machine code wrote.
  deadload  C# locals set from a field or an array element and never read.
            Machine code has no such loads: the value was used and the use
            went somewhere else.

Neither is always a bug (a copy of a struct nothing reads, a pair of registers loads a field nobody wants), so compare
the counts, or with --list the methods, of two runs: they must not rise.

  lostvalues.py OUT_ROOT [--list] [--cildump PATH]

OUT_ROOT is the output of run.sh: <group>/<pkg>/lift/{dll,cs}.
"""
import argparse
import collections
import concurrent.futures
import pathlib
import re
import subprocess

REPO = pathlib.Path(__file__).resolve().parents[2]
ENDS = ("ret", "throw", "rethrow", "endfinally", "endfilter")


def selectors(ins):
    """The locals only ever set to constants or to one another."""
    given, passed = collections.defaultdict(list), set()
    for i, (_, op, arg) in enumerate(ins):
        if op.startswith("ldloca"):
            passed.add(arg)
        elif op.startswith("stloc"):
            before = ins[i - 1]
            number = before[1].startswith("ldc.i4")
            copied = before[1].startswith("ldloc") and not before[1].startswith("ldloca")
            given[arg].append("" if number else before[2] if copied else None)
    found = {x for x in given if x not in passed and None not in given[x]}
    while bad := {x for x in found if any(g and g not in found for g in given[x])}:
        found -= bad
    return found


def tested(ins, first, last, value):
    """What the branch at `last` tests, from the selectors' values."""

    def pushed(i):
        if i < first:
            return None
        op, arg = ins[i][1:]
        if op.startswith("ldc.i4"):
            return int(arg) if re.fullmatch(r"-?\d+", arg) else None
        plain = op.startswith("ldloc") and not op.startswith("ldloca")
        return value.get(arg) if plain else None

    if ins[last - 1][1] == "ceq":
        a, b = pushed(last - 3), pushed(last - 2)
        return None if a is None or b is None else int(a == b)
    return pushed(last - 1)


def unset_locals(ins, clauses):
    """The locals `ins` may read before anything set them.

    `clauses` are (try start, try end, handler, whether it is a finally).
    A branch on a selector goes only where the value it was given leads.
    """
    at = {o: i for i, (o, _, _) in enumerate(ins)}
    leaders, after, falls = {0}, {}, {}
    for i, (_, op, arg) in enumerate(ins):
        if op == "switch":
            targets = [int(x) for x in re.findall(r"\d+", arg)]
        elif op.startswith(("b", "leave")) and re.fullmatch(r"\d+", arg):
            targets = [int(arg)] if op not in ("box", "break") else []
        elif op in ENDS:
            targets = []
        else:
            continue
        on = op not in ("br", "br.s", *ENDS) and not op.startswith("leave")
        after[i] = [at[t] for t in targets if t in at]
        falls[i] = [i + 1] if on and i + 1 < len(ins) else []
        leaders.update(after[i])
        if i + 1 < len(ins):
            leaders.add(i + 1)
    for clause in clauses:
        leaders.update(at[x] for x in clause[:3] if x in at)
    blocks = sorted(leaders)
    end = dict(zip(blocks, blocks[1:] + [len(ins)]))
    tracked = selectors(ins)

    def sets(b, stop=None):
        ops = ins[b : stop or end[b]]
        return {arg for _, op, arg in ops if op.startswith(("stloc", "ldloca"))}

    def always(handler):
        """What every way through a finally sets."""
        known, work, left = {}, [(handler, frozenset())], None
        while work:
            b, have = work.pop()
            have = known.get(b, have) & have
            if known.get(b) == have:
                continue
            known[b] = have
            last = end[b] - 1
            if ins[last][1] != "endfinally":
                on = [end[b]] if end[b] < len(ins) else []
                for n in after.get(last, []) + falls.get(last, on):
                    work.append((n, have | sets(b)))
        for b, have in known.items():
            if ins[end[b] - 1][1] == "endfinally":
                have = have | sets(b)
                left = have if left is None else left & have
        return left or frozenset()

    # What is surely set where a block starts, for each set of selector values.
    known, work = {}, []

    def reach(b, have, value):
        key = (b, tuple(sorted(value.items())))
        have = known.get(key, have) & have
        if known.get(key) != have:
            known[key] = have
            work.append(key)

    reach(0, frozenset(), {})
    unset = set()
    while work:
        key = work.pop()
        b, value, have = key[0], dict(key[1]), known[key]
        states = [dict(value)]
        for i in range(b, end[b]):
            _, op, arg = ins[i]
            if op.startswith("stloc") and arg in tracked:
                got = tested(ins, b, i, value)
                value.pop(arg, None)
                if got is not None:
                    value[arg] = got
                states.append(dict(value))
        for start, stop, handler, _ in clauses:
            if start <= ins[b][0] < stop and handler in at:
                inside = [sets(x) for x in blocks if start <= ins[x][0] < stop]
                for state in states:
                    reach(at[handler], have.union(*inside), state)
        have = have | sets(b)
        last = end[b] - 1
        op = ins[last][1]
        nexts = after.get(last, []) + falls.get(last, [end[b]] if end[b] < len(ins) else [])
        if op.startswith("leave"):
            for start, stop, handler, is_finally in clauses:
                leaves = nexts and not start <= ins[nexts[0]][0] < stop
                if is_finally and start <= ins[last][0] < stop and leaves and handler in at:
                    have = have | always(at[handler])
        elif op == "switch" or op.startswith(("brtrue", "brfalse")):
            got = tested(ins, b, last, value)
            if got is not None and op == "switch":
                way = after[last][got : got + 1] if got >= 0 else []
                nexts = way or falls[last]
            elif got is not None:
                nexts = after[last] if bool(got) == op.startswith("brtrue") else falls[last]
        for n in nexts:
            reach(n, have, value)
    for (b, _), have in known.items():
        have = set(have)
        for _, op, arg in ins[b : end[b]]:
            if op.startswith(("stloc", "ldloca")):
                have.add(arg)
            elif op.startswith("ldloc") and arg not in have:
                unset.add(arg)
    return sorted(unset)


def unset(dll, cildump):
    """(method, locals) of each method of `dll` that reads an unset local."""
    text = subprocess.run([cildump, dll], capture_output=True, text=True, check=True).stdout
    found, name, ins, clauses = [], None, [], []

    def flush():
        if name and ins and (bad := unset_locals(ins, clauses)):
            found.append((name, " ".join(bad)))

    for line in text.split("\n"):
        if line.startswith("method "):
            flush()
            name = line.split()[2] + " " + re.search(r"name=(\S+)", line)[1]
            ins, clauses = [], []
        elif line.startswith("  IL_"):
            part = line.split(None, 2)
            ins.append((int(part[0][3:], 16), part[1], part[2] if len(part) > 2 else ""))
        elif m := re.search(r"try=(\d+)\+(\d+) handler=(\d+)\+", line):
            start, size, handler = map(int, m.groups())
            clauses.append((start, start + size, handler, "kind=2" in line))
    flush()
    return found


SIGNATURE = re.compile(
    r"^(\s+)(?:\[.*\] )?((public|private|protected|internal|static|override|virtual|sealed"
    r"|new|unsafe|async|extern|explicit|implicit) )*[\w.<>\[\],? ]+\(.*\)( where .*)?$"
)
STATEMENT = re.compile(r"\s*(if|while|for|foreach|switch|using|lock|catch|return|else)\b")
DECLARED = re.compile(r"^\s+(?:[\w.<>\[\],?]+ )(\w+) = (.*);$")
CAST = re.compile(r"\((?:\w|\.|<|>|\[|\]|\?)+\)\(")


def dead_loads(source):
    """(signature, declaration) of each field or element read for nothing."""
    lines, found, i = source.read_text(errors="replace").split("\n"), [], 0
    while i < len(lines) - 1:
        opens = lines[i + 1].strip() == "{" and not STATEMENT.match(lines[i])
        if opens and SIGNATURE.match(lines[i]):
            close, e = lines[i + 1][:-1] + "}", i + 2
            while e < len(lines) and lines[e] != close:
                e += 1
            body = lines[i + 2 : e]
            words = collections.Counter(re.findall(r"(?<![\w.])\w+\b", "\n".join(body)))
            for line in body:
                d = DECLARED.match(line)
                if not d or words[d[1]] != 1:
                    continue
                value = d[2]
                calls = re.search(r"\w\(", CAST.sub("((", value))
                plain = re.sub(r"\d+\.\d+\w?|default\([^)]*\)", "", value)
                if calls or value.startswith(("ref ", "new ", "default")):
                    continue
                if re.search(r"[.\[]", plain):
                    found.append((lines[i].strip(), line.strip()))
            i = e
        i += 1
    return found


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("out_root", type=pathlib.Path)
    p.add_argument("--list", action="store_true", help="print each one")
    p.add_argument("--cildump", default=REPO / "target/release/examples/cildump")
    a = p.parse_args()
    lifts = sorted(a.out_root.glob("*/*/lift"))
    if not lifts:
        raise SystemExit(f"no <group>/<pkg>/lift under {a.out_root}")

    def scan(lift):
        return (
            unset(lift / "dll/Assembly-CSharp.dll", a.cildump),
            dead_loads(lift / "cs/Assembly-CSharp.cs"),
        )

    total = [0, 0]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for lift, found in zip(lifts, pool.map(scan, lifts)):
            print(f"{lift.parent.name}: unset {len(found[0])}, deadload {len(found[1])}")
            for k, kind in enumerate(("unset", "deadload")):
                total[k] += len(found[k])
                if a.list:
                    for x in found[k]:
                        print(f"  {kind} {x[0]}: {x[1]}")
    print(f"total: unset {total[0]}, deadload {total[1]}")


if __name__ == "__main__":
    main()
