#!/usr/bin/env python3
"""Compares cilresolve with ilspy/IlSpyOracle for one universe.

  cilresolve LIST OURS
  ilspy/IlSpyOracle LIST THEIRS
  compare-ilspy.py LIST OURS THEIRS

Prints how many TypeRef, MemberRef and TypeDef lines agree, how many of those
both sides leave unresolved, and examples of every kind of difference.
"""
import sys, collections
list_path, ours, theirs = sys.argv[1], sys.argv[2], sys.argv[3]
paths = open(list_path).read().splitlines()
c = collections.Counter(); examples = collections.defaultdict(list)
for i, p in enumerate(paths):
    r = open(f"{ours}/{i}.txt").read().splitlines()
    o = open(f"{theirs}/{i}.txt").read().splitlines()
    if (r and r[0] == "notloaded") or (o and o[0] == "notloaded"):
        c["notloaded " + (r[0] if r else "") + " / " + (o[0] if o else "")] += 1; continue
    if o and o[0].startswith("CRASH"): c["ilspy crash"] += 1; continue
    if len(r) != len(o): c["length mismatch"] += 1; examples["length"].append(p); continue
    for a, b in zip(r, o):
        kind = a.split(" ")[0]
        if a == b:
            c[kind + " same"] += 1
            if a.endswith(" ERR") or "=ERR" in a: c[kind + " same, both unresolved"] += 1
        else:
            if kind == "typedef":
                fa = dict(x.split("=",1) for x in a.split(" ")[2:]); fb = dict(x.split("=",1) for x in b.split(" ")[2:])
                key = kind + " DIFF " + ",".join(k for k in fa if fa[k] != fb.get(k))
            else:
                key = kind + " DIFF " + ("ours ERR" if a.endswith(" ERR") else "ilspy ERR" if b.endswith(" ERR") else "different target")
            c[key] += 1
            examples[key].append((p.split("/")[-1], a, b))
for k, v in sorted(c.items()): print(f"{v:9} {k}")
for k, v in examples.items():
    for e in v[:3]: print("  e.g.", k, "|", e)
