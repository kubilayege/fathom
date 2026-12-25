#!/usr/bin/env python3
"""Reproducible independent validation harness for `fathom symbol-index` and `fathom symbolicate`.

Cross-checks Fathom's indexed IL2CPP method starts, interior offsets, and
post-end/gap boundaries against independent toolchain symbols (`llvm-nm -S`,
`llvm-readelf`, `nm`, `dwarfdump`) without modifying any build inputs.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import zipfile
from collections import Counter
from pathlib import Path


def run_cmd(cmd, stdin_bytes=None):
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        input=stdin_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stderr:\n{proc.stderr.decode('utf-8', errors='replace')}"
        )
    return proc.stdout, proc.stderr, dt


def find_unity_ndk_tool(name):
    candidates = sorted(
        Path("/Applications/Unity/Hub/Editor").glob(
            f"*/PlaybackEngines/AndroidPlayer/NDK/toolchains/llvm/prebuilt/*/bin/{name}"
        ),
        reverse=True,
    )
    for c in candidates:
        if c.is_file():
            return str(c)
    return name


def parse_llvm_nm_sizes(llvm_nm, so_path, arm32=False):
    """Returns (func_sizes: dict[addr, (size, [names])], all_func_starts: list[addr])."""
    out, _, dt = run_cmd([llvm_nm, "-S", "--defined-only", "-n", str(so_path)])
    func_sizes = {}
    all_code_syms = {}
    for line in out.decode("utf-8", errors="replace").splitlines():
        parts = line.split()
        if len(parts) < 3:
            continue
        # Format with size: ADDR SIZE TYPE NAME; without size: ADDR TYPE NAME
        if len(parts) >= 4 and len(parts[2]) == 1:
            addr = int(parts[0], 16)
            size = int(parts[1], 16)
            sym_type = parts[2]
            name = parts[3]
        elif len(parts[1]) == 1:
            addr = int(parts[0], 16)
            size = 0
            sym_type = parts[1]
            name = parts[2]
        else:
            continue
        if sym_type not in ("t", "T", "w", "W"):
            continue
        if arm32:
            addr &= ~1
        if addr == 0:
            continue
        all_code_syms.setdefault(addr, []).append(name)
        if size > 0:
            prev = func_sizes.get(addr)
            if prev is None:
                func_sizes[addr] = (size, [name])
            else:
                prev_sz, names = prev
                names.append(name)
                func_sizes[addr] = (max(prev_sz, size), names)
    return func_sizes, all_code_syms, dt


def parse_elf_build_id(llvm_readelf, so_path):
    out, _, _ = run_cmd([llvm_readelf, "-n", str(so_path)])
    m = re.search(r"Build ID:\s*([0-9a-fA-F]+)", out.decode("utf-8", errors="replace"))
    return m.group(1).lower() if m else None


def symbolicate_batch(fathom_bin, index_path, frames, extra_args=None):
    payload = json.dumps(frames).encode("utf-8")
    cmd = [str(fathom_bin), "symbolicate", "--index", str(index_path), "--frames", "-"]
    if extra_args:
        cmd.extend(extra_args)
    out, _, dt = run_cmd(cmd, stdin_bytes=payload)
    return json.loads(out.decode("utf-8")), dt


def verify_android(args):
    llvm_nm = args.llvm_nm or find_unity_ndk_tool("llvm-nm")
    llvm_readelf = args.llvm_readelf or find_unity_ndk_tool("llvm-readelf")
    arm32 = args.abi == "armeabi-v7a"
    step = 2 if arm32 else 4

    with tempfile.TemporaryDirectory(prefix="fathom-val-android-") as tmp:
        tmp = Path(tmp)
        # Extract unstripped .so from symbols.zip if a zip was supplied
        if str(args.symbols).endswith(".zip"):
            with zipfile.ZipFile(args.symbols) as z:
                names = set(z.namelist())
                candidates = [
                    f"{prefix}{args.abi}/{name}"
                    for prefix in ("", "lib/")
                    for name in (
                        "libil2cpp.so",
                        "libil2cpp.so.dbg",
                        "libil2cpp.dbg.so",
                        "libil2cpp.so.sym",
                        "libil2cpp.sym.so",
                    )
                ]
                member = next((c for c in candidates if c in names), None)
                if member is None:
                    sys.exit(f"{args.symbols}: no libil2cpp.so symbols for {args.abi}")
                unstripped_so = tmp / "unstripped_libil2cpp.so"
                with z.open(member) as src, open(unstripped_so, "wb") as dst:
                    while True:
                        chunk = src.read(1 << 20)
                        if not chunk:
                            break
                        dst.write(chunk)
        else:
            unstripped_so = Path(args.symbols)

        indep_build_id = parse_elf_build_id(llvm_readelf, unstripped_so)
        func_sizes, all_code_syms, nm_dt = parse_llvm_nm_sizes(llvm_nm, unstripped_so, arm32=arm32)

        modes = [
            ("next_start_only", ["--no-unwind-bounds"]),
            ("stripped_default", []),
            ("with_debug_symbols", ["--symbols", str(args.symbols)]),
        ]

        report = {
            "platform": "android",
            "abi": args.abi,
            "input": [str(p) for p in args.input],
            "symbols": str(args.symbols),
            "independentBuildId": indep_build_id,
            "independentSymtabFuncsWithSize": len(func_sizes),
            "llvmNmSeconds": round(nm_dt, 3),
            "modes": {},
        }

        il2cpp_range = None
        for mode_name, extra in modes:
            idx_path = tmp / f"index_{mode_name}.json"
            cmd = [
                str(args.fathom),
                "symbol-index",
                *[str(p) for p in args.input],
                "--abi",
                args.abi,
                "-o",
                str(idx_path),
                "-q",
                *extra,
            ]
            _, _, build_dt = run_cmd(cmd)
            idx = json.loads(idx_path.read_text())
            idx_bytes = idx_path.stat().st_size

            # Verify Build ID matches independent llvm-readelf
            assert idx["binary"]["buildId"] == indep_build_id, (
                f"Build ID mismatch: fathom={idx['binary']['buildId']} vs readelf={indep_build_id}"
            )

            if il2cpp_range is None:
                for sec in idx["binary"]["codeSections"]:
                    if sec["name"] == "il2cpp":
                        il2cpp_range = (int(sec["start"], 16), int(sec["end"], 16))

            bodies = idx["bodies"]
            indexed_addrs = {int(b["address"], 16) for b in bodies}

            # All assemblies & Assembly-CSharp stats
            def eval_subset(subset_bodies):
                total = len(subset_bodies)
                exact_start_in_nm = 0
                exact_start_with_size = 0
                len_equal = 0
                len_over = 0
                len_under = 0
                len_unknown = 0
                max_over = 0
                total_over_bytes = 0
                over_examples = []
                for b in subset_bodies:
                    addr = int(b["address"], 16)
                    if addr in all_code_syms:
                        exact_start_in_nm += 1
                    if addr in func_sizes:
                        exact_start_with_size += 1
                        elf_sz, elf_names = func_sizes[addr]
                        blen = b.get("length")
                        if blen is None:
                            len_unknown += 1
                        elif blen == elf_sz:
                            len_equal += 1
                        elif blen > elf_sz:
                            len_over += 1
                            diff = blen - elf_sz
                            total_over_bytes += diff
                            if diff > max_over:
                                max_over = diff
                            if len(over_examples) < 5:
                                c0 = b["candidates"][0]
                                over_examples.append({
                                    "address": b["address"],
                                    "method": f"{c0['type']}.{c0['method']}",
                                    "indexedLength": blen,
                                    "elfSize": elf_sz,
                                    "overshoot": diff,
                                    "boundsSource": b["boundsSource"],
                                    "elfSymbol": elf_names[0],
                                })
                        else:
                            len_under += 1
                return {
                    "bodies": total,
                    "startMatchedInSymtab": exact_start_in_nm,
                    "startWithElfSize": exact_start_with_size,
                    "lengthEqual": len_equal,
                    "lengthOverEstimated": len_over,
                    "lengthUnderEstimated": len_under,
                    "lengthUnknown": len_unknown,
                    "maxOvershootBytes": max_over,
                    "totalOvershootBytes": total_over_bytes,
                    "overshootExamples": over_examples,
                }

            ac_bodies = [
                b
                for b in bodies
                if any(c["assembly"] == "Assembly-CSharp" for c in b["candidates"])
            ]
            # Also count method-start entries in Assembly-CSharp (matching `fathom methods -a Assembly-CSharp`)
            ac_method_entries = sum(
                sum(1 for c in b["candidates"] if c["assembly"] == "Assembly-CSharp")
                for b in bodies
            )

            # Build deterministic probe suite:
            # 1. Exact start + interior (start+step, mid, end-step) for sampled bodies with elf_sz >= 2*step
            # 2. Immediate post-end probes (start + elf_sz) where start+elf_sz is NOT another indexed IL2CPP body
            # 3. Non-managed native functions inside `il2cpp` section (present in llvm-nm, absent from IL2CPP index)
            start_probes = []
            interior_probes = []
            post_end_gap_probes = []
            # 4. A return address one past the last instruction, where the next method starts
            return_probes = []

            stride = max(1, len(bodies) // 4000)
            for i, b in enumerate(bodies):
                addr = int(b["address"], 16)
                if addr not in func_sizes:
                    continue
                elf_sz, _ = func_sizes[addr]
                post_addr = addr + elf_sz
                # Check ALL post-end gap addresses (when post_addr is not itself an indexed body!)
                if (
                    il2cpp_range
                    and il2cpp_range[0] <= post_addr < il2cpp_range[1]
                    and post_addr not in indexed_addrs
                ):
                    post_end_gap_probes.append((addr, post_addr))
                if elf_sz >= 2 * step and post_addr in indexed_addrs:
                    return_probes.append((addr, post_addr))
                if i % stride != 0:
                    continue
                start_probes.append((addr, addr))
                if elf_sz >= 2 * step:
                    interior_probes.append((addr, addr + step))
                    mid = addr + ((elf_sz // 2) // step) * step
                    if mid != addr and mid != addr + step:
                        interior_probes.append((addr, mid))
                    last = addr + elf_sz - step
                    if last > addr:
                        interior_probes.append((addr, last))

            # Independent non-managed native functions inside `il2cpp` section
            non_il2cpp_native_funcs = []
            if il2cpp_range:
                for sym_addr, (sym_sz, sym_names) in func_sizes.items():
                    if (
                        il2cpp_range[0] <= sym_addr < il2cpp_range[1]
                        and sym_addr not in indexed_addrs
                    ):
                        non_il2cpp_native_funcs.append((sym_addr, sym_sz, sym_names[0]))

            # Cap gap probes for fast batch CLI call while preserving determinism
            gap_sample = post_end_gap_probes[:5000]
            native_sample = non_il2cpp_native_funcs[:5000]

            # Run symbolicate end-to-end with build-id verification and ASLR load-address round-trip!
            load_base = 0x7B10000000 if not arm32 else 0xA0000000
            all_frames = []
            for _, probe in start_probes:
                all_frames.append({"runtimePc": hex(load_base + probe)})
            n_start = len(start_probes)
            for _, probe in interior_probes:
                all_frames.append({"runtimePc": hex(load_base + probe)})
            n_interior = len(interior_probes)
            for _, probe in gap_sample:
                all_frames.append({"runtimePc": hex(load_base + probe)})
            n_gap = len(gap_sample)
            for sym_addr, _, _ in native_sample:
                all_frames.append({"runtimePc": hex(load_base + sym_addr)})
            n_native = len(native_sample)
            return_sample = return_probes[:: max(1, len(return_probes) // 5000)]
            for _, probe in return_sample:
                all_frames.append({"runtimePc": hex(load_base + probe), "returnAddress": True})

            res_doc, sym_dt = symbolicate_batch(
                args.fathom,
                idx_path,
                {
                    "buildId": indep_build_id,
                    "abi": None,
                    "loadAddress": hex(load_base),
                    "frames": all_frames,
                }
                if False
                else {
                    "buildId": indep_build_id,
                    "module": idx["binary"]["module"],
                    "arch": args.abi,
                    "loadAddress": hex(load_base),
                    "frames": all_frames,
                },
            )
            results = res_doc["results"]
            r_start = results[:n_start]
            r_interior = results[n_start : n_start + n_interior]
            r_gap = results[n_start + n_interior : n_start + n_interior + n_gap]
            r_native = results[n_start + n_interior + n_gap :][:n_native]
            r_return = results[n_start + n_interior + n_gap + n_native :]
            return_ok = sum(
                1
                for (exp, _), r in zip(return_sample, r_return)
                if r["status"] in ("resolved", "estimated", "ambiguous")
                and int(r["startAddress"], 16) == exp
            )

            start_ok = sum(
                1
                for (exp, _), r in zip(start_probes, r_start)
                if r["status"] in ("resolved", "ambiguous")
                and int(r["startAddress"], 16) == exp
                and r["offset"] == 0
            )
            interior_ok = sum(
                1
                for (exp, _), r in zip(interior_probes, r_interior)
                if r["status"] in ("resolved", "estimated", "ambiguous")
                and int(r["startAddress"], 16) == exp
            )
            interior_statuses = Counter(r["status"] for r in r_interior)
            interior_conf = Counter(r["confidence"] for r in r_interior)
            # Post-end gap addresses should NOT be attributed to a managed method!
            gap_false_attr = sum(
                1 for r in r_gap if r["status"] in ("resolved", "estimated", "ambiguous")
            )
            gap_false_resolved_non_est = sum(
                1
                for r in r_gap
                if r["status"] in ("resolved", "ambiguous") and not r["estimated"]
            )
            # Non-managed native functions inside `il2cpp` section should NOT be falsely attributed!
            native_false_attr = sum(
                1 for r in r_native if r["status"] in ("resolved", "estimated", "ambiguous")
            )
            native_false_resolved_non_est = sum(
                1
                for r in r_native
                if r["status"] in ("resolved", "ambiguous") and not r["estimated"]
            )

            report["modes"][mode_name] = {
                "indexBuildSeconds": round(build_dt, 3),
                "indexSizeMiB": round(idx_bytes / (1024 * 1024), 2),
                "boundsStrategy": idx["bounds"]["strategy"],
                "boundsCounts": idx["bounds"]["counts"],
                "sharedBodies": idx["stats"]["sharedBodies"],
                "allAssemblies": eval_subset(bodies),
                "assemblyCSharp": {
                    **eval_subset(ac_bodies),
                    "methodEntriesWithAddress": ac_method_entries,
                },
                "probes": {
                    "symbolicateBatchFrames": len(all_frames),
                    "symbolicateBatchSeconds": round(sym_dt, 3),
                    "exactStart": {"tested": n_start, "correct": start_ok},
                    "inMethodTrueBody": {
                        "tested": n_interior,
                        "correct": interior_ok,
                        "statuses": dict(interior_statuses),
                        "confidences": dict(interior_conf),
                    },
                    "returnAddressAtNextStart": {
                        "tested": len(return_sample),
                        "correct": return_ok,
                    },
                    "postEndGapTotalInSection": len(post_end_gap_probes),
                    "postEndGap": {
                        "tested": n_gap,
                        "falseAttributions": gap_false_attr,
                        "falseAttributionsMarkedExactOrHigh": gap_false_resolved_non_est,
                        "correctlyUnknown": n_gap - gap_false_attr,
                    },
                    "nonManagedNativeFuncsInIl2cppSectionTotal": len(non_il2cpp_native_funcs),
                    "nonManagedNativeFuncsInIl2cppSection": {
                        "tested": n_native,
                        "falseAttributions": native_false_attr,
                        "falseAttributionsMarkedExactOrHigh": native_false_resolved_non_est,
                        "correctlyUnknown": n_native - native_false_attr,
                    },
                },
            }

        print(json.dumps(report, indent=2))


def parse_dsym_nm(dsym_dwarf_bin):
    out, _, dt = run_cmd(["nm", "-n", str(dsym_dwarf_bin)])
    syms = {}
    for line in out.decode("utf-8", errors="replace").splitlines():
        parts = line.split()
        if len(parts) < 3 or len(parts[1]) != 1:
            continue
        if parts[1] not in ("t", "T", "s", "S"):
            continue
        addr = int(parts[0], 16)
        if addr == 0:
            continue
        syms.setdefault(addr, []).append(parts[2])
    return syms, dt


def dwarfdump_lookup_subprogram(dsym_path, addr):
    out, _, _ = run_cmd(["dwarfdump", "--lookup", hex(addr), str(dsym_path)])
    text = out.decode("utf-8", errors="replace")
    sub = None
    low_pc = None
    high_pc = None
    name = None
    in_sub = False
    for line in text.splitlines():
        if "DW_TAG_subprogram" in line:
            in_sub = True
            low_pc = high_pc = name = None
        elif in_sub and "DW_TAG_" in line:
            if low_pc is not None:
                sub = (low_pc, high_pc, name)
            in_sub = False
        elif in_sub:
            m = re.search(r"DW_AT_low_pc\s*\(0x([0-9a-fA-F]+)\)", line)
            if m:
                low_pc = int(m.group(1), 16)
            m = re.search(r"DW_AT_high_pc\s*\(0x([0-9a-fA-F]+)\)", line)
            if m:
                high_pc = int(m.group(1), 16)
            m = re.search(r'DW_AT_name\s*\("([^"]+)"\)', line)
            if m:
                name = m.group(1)
    if in_sub and low_pc is not None:
        sub = (low_pc, high_pc, name)
    return sub


def verify_ios(args):
    dsym_path = Path(args.dsym) if args.dsym else None
    dsym_bin = None
    if dsym_path:
        cand = dsym_path / "Contents/Resources/DWARF"
        if cand.is_dir():
            files = sorted(p for p in cand.iterdir() if p.is_file())
            dsym_bin = files[0]
        else:
            dsym_bin = dsym_path

    indep_uuid = None
    if dsym_path:
        out, _, _ = run_cmd(["dwarfdump", "--uuid", str(dsym_path)])
        m = re.search(r"UUID:\s*([0-9A-Fa-f-]+)\s*\(arm64\)", out.decode("utf-8", errors="replace"))
        if m:
            indep_uuid = m.group(1).upper()

    dsym_syms, nm_dt = parse_dsym_nm(dsym_bin) if dsym_bin else ({}, 0.0)
    dsym_sorted_addrs = sorted(dsym_syms.keys())

    with tempfile.TemporaryDirectory(prefix="fathom-val-ios-") as tmp:
        tmp = Path(tmp)
        modes = [
            ("next_start_only", ["--no-unwind-bounds"]),
            ("stripped_default", []),
        ]
        if dsym_path:
            modes.append(("with_dsym", ["--symbols", str(dsym_path)]))

        report = {
            "platform": "ios",
            "input": [str(p) for p in args.input],
            "dsym": str(dsym_path) if dsym_path else None,
            "independentUuid": indep_uuid,
            "dsymCodeSymbolStarts": len(dsym_syms),
            "nmSeconds": round(nm_dt, 3),
            "modes": {},
        }

        il2cpp_range = None
        for mode_name, extra in modes:
            idx_path = tmp / f"index_{mode_name}.json"
            cmd = [
                str(args.fathom),
                "symbol-index",
                *[str(p) for p in args.input],
                "-o",
                str(idx_path),
                "-q",
                *extra,
            ]
            _, _, build_dt = run_cmd(cmd)
            idx = json.loads(idx_path.read_text())
            idx_bytes = idx_path.stat().st_size

            if indep_uuid:
                assert idx["binary"]["buildId"] == indep_uuid, (
                    f"UUID mismatch: fathom={idx['binary']['buildId']} vs dwarfdump={indep_uuid}"
                )

            if il2cpp_range is None:
                for sec in idx["binary"]["codeSections"]:
                    if sec["name"].endswith(",il2cpp") or sec["name"] == "il2cpp":
                        il2cpp_range = (int(sec["start"], 16), int(sec["end"], 16))

            bodies = idx["bodies"]
            indexed_addrs = {int(b["address"], 16) for b in bodies}

            # Compute next-symbol distance from independent dSYM nm table
            import bisect

            def dsym_next_len(addr):
                if addr not in dsym_syms or not il2cpp_range:
                    return None
                pos = bisect.bisect_right(dsym_sorted_addrs, addr)
                end = il2cpp_range[1]
                if pos < len(dsym_sorted_addrs):
                    end = min(end, dsym_sorted_addrs[pos])
                return end - addr if end > addr else None

            def eval_subset(subset_bodies):
                total = len(subset_bodies)
                in_dsym = 0
                len_equal_dsym = 0
                len_over_dsym = 0
                len_under_dsym = 0
                max_over = 0
                over_examples = []
                for b in subset_bodies:
                    addr = int(b["address"], 16)
                    if addr in dsym_syms:
                        in_dsym += 1
                        dsym_len = dsym_next_len(addr)
                        blen = b.get("length")
                        if dsym_len is not None and blen is not None:
                            if blen == dsym_len:
                                len_equal_dsym += 1
                            elif blen > dsym_len:
                                len_over_dsym += 1
                                diff = blen - dsym_len
                                max_over = max(max_over, diff)
                                if len(over_examples) < 5:
                                    c0 = b["candidates"][0]
                                    over_examples.append({
                                        "address": b["address"],
                                        "method": f"{c0['type']}.{c0['method']}",
                                        "indexedLength": blen,
                                        "dsymNextSymLength": dsym_len,
                                        "overshoot": diff,
                                        "boundsSource": b["boundsSource"],
                                    })
                            else:
                                len_under_dsym += 1
                return {
                    "bodies": total,
                    "startMatchedInDsym": in_dsym,
                    "lengthEqualDsymNextSym": len_equal_dsym,
                    "lengthOverDsymNextSym": len_over_dsym,
                    "lengthUnderDsymNextSym": len_under_dsym,
                    "maxOvershootVsDsymNextSym": max_over,
                    "overshootExamples": over_examples,
                }

            ac_bodies = [
                b
                for b in bodies
                if any(c["assembly"] == "Assembly-CSharp" for c in b["candidates"])
            ]
            ac_method_entries = sum(
                sum(1 for c in b["candidates"] if c["assembly"] == "Assembly-CSharp")
                for b in bodies
            )

            # Non-IL2CPP native functions inside __TEXT,il2cpp (present in dSYM nm, absent from IL2CPP index)
            non_il2cpp_native = []
            if il2cpp_range and dsym_syms:
                for addr, names in dsym_syms.items():
                    if il2cpp_range[0] <= addr < il2cpp_range[1] and addr not in indexed_addrs:
                        non_il2cpp_native.append((addr, names[0]))

            # Batch symbolicate with ASLR slide + UUID verification
            slide = 0x4ABC000
            pref_base = int(idx["binary"]["preferredImageBase"], 16)
            load_addr = pref_base + slide
            stride = max(1, len(bodies) // 3000)
            start_probes = [int(b["address"], 16) for i, b in enumerate(bodies) if i % stride == 0]
            native_sample = non_il2cpp_native[:5000]
            frames = [{"runtimePc": hex(load_addr + (a - pref_base))} for a in start_probes]
            frames.extend(
                {"runtimePc": hex(load_addr + (a - pref_base))} for a, _ in native_sample
            )
            res_doc, sym_dt = symbolicate_batch(
                args.fathom,
                idx_path,
                {
                    "uuid": idx["binary"]["buildId"],
                    "module": idx["binary"]["module"],
                    "arch": idx["binary"]["abi"],
                    "loadAddress": hex(load_addr),
                    "frames": frames,
                }
                if idx["binary"]["buildId"]
                else {"loadAddress": hex(load_addr), "frames": frames},
            )
            results = res_doc["results"]
            r_start = results[: len(start_probes)]
            r_native = results[len(start_probes) :]
            start_ok = sum(
                1
                for exp, r in zip(start_probes, r_start)
                if r["status"] in ("resolved", "ambiguous")
                and int(r["startAddress"], 16) == exp
                and r["offset"] == 0
            )
            native_false = sum(
                1 for r in r_native if r["status"] in ("resolved", "estimated", "ambiguous")
            )

            # Cross-check a stratified sample directly against `dwarfdump --lookup`!
            dwarf_check = None
            if dsym_path and bodies:
                sample_bodies = [bodies[i] for i in range(0, len(bodies), max(1, len(bodies) // 25))][:25]
                dwarf_exact_start = 0
                dwarf_interior_ok = 0
                dwarf_interior_tested = 0
                dwarf_end_gap_tested = 0
                dwarf_end_gap_false = 0
                dwarf_len_diff = 0
                for b in sample_bodies:
                    addr = int(b["address"], 16)
                    sub = dwarfdump_lookup_subprogram(dsym_path, addr)
                    if not sub or sub[0] != addr or sub[1] is None or sub[1] <= addr:
                        continue
                    dwarf_exact_start += 1
                    dwarf_len = sub[1] - addr
                    if b.get("length") is not None and b["length"] != dwarf_len:
                        dwarf_len_diff += 1
                    # Interior probe inside true DWARF [low_pc, high_pc)
                    if dwarf_len >= 8:
                        dwarf_interior_tested += 1
                        mid = addr + ((dwarf_len // 2) // 4) * 4
                        r = symbolicate_batch(
                            args.fathom,
                            idx_path,
                            [{"address": hex(mid)}],
                        )[0]["results"][0]
                        if (
                            r["status"] in ("resolved", "estimated", "ambiguous")
                            and int(r["startAddress"], 16) == addr
                        ):
                            dwarf_interior_ok += 1
                    # Post-DWARF-high_pc probe if not another indexed body
                    if sub[1] not in indexed_addrs:
                        dwarf_end_gap_tested += 1
                        r = symbolicate_batch(
                            args.fathom,
                            idx_path,
                            [{"address": hex(sub[1])}],
                        )[0]["results"][0]
                        if r["status"] in ("resolved", "estimated", "ambiguous"):
                            dwarf_end_gap_false += 1
                dwarf_check = {
                    "sampledBodies": len(sample_bodies),
                    "matchedDwarfLowPc": dwarf_exact_start,
                    "lengthDiffVsDwarfHighPc": dwarf_len_diff,
                    "interiorTested": dwarf_interior_tested,
                    "interiorCorrect": dwarf_interior_ok,
                    "postHighPcGapTested": dwarf_end_gap_tested,
                    "postHighPcGapFalseAttribution": dwarf_end_gap_false,
                }

            report["modes"][mode_name] = {
                "indexBuildSeconds": round(build_dt, 3),
                "indexSizeMiB": round(idx_bytes / (1024 * 1024), 2),
                "boundsStrategy": idx["bounds"]["strategy"],
                "boundsCounts": idx["bounds"]["counts"],
                "sharedBodies": idx["stats"]["sharedBodies"],
                "allAssemblies": eval_subset(bodies),
                "assemblyCSharp": {
                    **eval_subset(ac_bodies),
                    "methodEntriesWithAddress": ac_method_entries,
                },
                "probes": {
                    "symbolicateBatchFrames": len(frames),
                    "symbolicateBatchSeconds": round(sym_dt, 3),
                    "exactStart": {"tested": len(start_probes), "correct": start_ok},
                    "nonManagedNativeFuncsInIl2cppSectionTotal": len(non_il2cpp_native),
                    "nonManagedNativeFuncsInIl2cppSection": {
                        "tested": len(native_sample),
                        "falseAttributions": native_false,
                        "correctlyUnknown": len(native_sample) - native_false,
                    },
                    "dwarfdumpSample": dwarf_check,
                },
            }

        print(json.dumps(report, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fathom", default="./target/release/fathom", help="Path to fathom binary")
    sub = parser.add_subparsers(dest="cmd", required=True)

    pa = sub.add_parser("android", help="Validate Android ELF build against unstripped symbols")
    pa.add_argument("--input", nargs="+", required=True, help="AAB, APK(s), or libil2cpp.so + metadata")
    pa.add_argument("--symbols", required=True, help="Unstripped libil2cpp.so or *IL2CPP.symbols.zip")
    pa.add_argument("--abi", default="arm64-v8a", choices=["arm64-v8a", "armeabi-v7a"])
    pa.add_argument("--llvm-nm", default=None)
    pa.add_argument("--llvm-readelf", default=None)

    pi = sub.add_parser("ios", help="Validate iOS Mach-O build against dSYM")
    pi.add_argument("--input", nargs="+", required=True, help=".app, .xcarchive, .ipa, or UnityFramework + metadata")
    pi.add_argument("--dsym", default=None, help="Matching .dSYM bundle or DWARF binary")

    args = parser.parse_args()
    if args.cmd == "android":
        verify_android(args)
    elif args.cmd == "ios":
        verify_ios(args)


if __name__ == "__main__":
    main()
