#!/usr/bin/env python3
"""Two signs of a value the lifter lost, per lifted game.

  unset     IL locals read on a path that never set them. C# has no such
            thing, so the lifter missed what the machine code wrote.
  deadload  C# locals set from a field or an array element and never read.
            Machine code has no such loads: the value was used and the use
            went somewhere else.

Neither is always a bug (a state machine's selectors are set on no path
that reads them, a pair of registers loads a field nobody wants), so compare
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


def unset_locals(ins, clauses):
    """The locals `ins` may read before anything set them."""
    at = {o: i for i, (o, _, _) in enumerate(ins)}
    leaders, after = {0}, {}
    for i, (_, op, arg) in enumerate(ins):
        if op == "switch":
            targets = [int(x) for x in re.findall(r"\d+", arg)]
        elif op.startswith(("b", "leave")) and re.fullmatch(r"\d+", arg):
            targets = [int(arg)] if op not in ("box", "break") else []
        elif op in ENDS:
            targets = []
        else:
            continue
        nexts = [at[t] for t in targets if t in at]
        falls = op not in ("br", "br.s", *ENDS) and not op.startswith("leave")
        if falls and i + 1 < len(ins):
            nexts.append(i + 1)
        after[i] = nexts
        leaders.update(nexts)
        if i + 1 < len(ins):
            leaders.add(i + 1)
    for clause in clauses:
        leaders.update(at[x] for x in clause if x in at)
    blocks = sorted(leaders)
    end = dict(zip(blocks, blocks[1:] + [len(ins)]))
    sets, reads = {}, {}
    for b in blocks:
        s, r = set(), set()
        for _, op, arg in ins[b : end[b]]:
            if op.startswith(("stloc", "ldloca")):
                s.add(arg)
            elif op.startswith("ldloc") and arg not in s:
                r.add(arg)
        sets[b], reads[b] = s, r
    known, work = {0: frozenset()}, [0]

    def reach(block, have):
        new = have if block not in known else known[block] & have
        if known.get(block) != new:
            known[block] = frozenset(new)
            work.append(block)

    while work:
        b = work.pop()
        for start, stop, handler in clauses:
            if start <= ins[b][0] < stop and handler in at:
                inside = (sets[x] for x in blocks if start <= ins[x][0] < stop)
                reach(at[handler], known[b].union(*inside))
        fall = [end[b]] if end[b] < len(ins) else []
        for n in after.get(end[b] - 1, fall):
            reach(n, known[b] | sets[b])
    return sorted(set().union(*(reads[b] - known[b] for b in known)))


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
            clauses.append((start, start + size, handler))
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
