#!/usr/bin/env python3
"""Compile original Bee Colony Assembly-CSharp, decompile both orig and lifted
DLLs with csmethods, compare per method, and check against fidelity-triage.json.
"""
import argparse
import difflib
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

DROP_DEFINES = {
    "UNITY_EDITOR",
    "UNITY_EDITOR_64",
    "UNITY_EDITOR_OSX",
    "UNITY_EDITOR_WIN",
    "UNITY_EDITOR_LINUX",
    "ENABLE_EDITOR_GAME_SERVICES",
    "ENABLE_EDITOR_HUB_LICENSE",
    "EDITOR_ONLY_NAVMESH_BUILDER_DEPRECATED",
    "UNITY_INCLUDE_TESTS",
    "ENABLE_UNITY_COLLECTIONS_CHECKS",
    "DEBUG",
    "TRACE",
    "UNITY_ASSERTIONS",
    "ENABLE_PROFILER",
    "DEVELOPMENT_BUILD",
    "ENABLE_MONO",
    "PLATFORM_SUPPORTS_MONO",
    "PLATFORM_IOS",
    "UNITY_IOS",
    "PLATFORM_IPHONE",
    "UNITY_IPHONE",
    "UNITY_IPHONE_API",
    "ENABLE_IOS_ON_DEMAND_RESOURCES",
    "ENABLE_IOS_APP_SLICING",
    "ENABLE_GAMECENTER",
}

ADD_DEFINES = (
    "UNITY_ANDROID",
    "PLATFORM_ANDROID",
    "UNITY_ANDROID_API",
    "ENABLE_IL2CPP",
)

# Fallback defines if Assembly-CSharp.csproj is unavailable.
FALLBACK_DEFINES = [
    "UNITY_6000_0_68",
    "UNITY_6000_0",
    "UNITY_6000",
    "UNITY_5_3_OR_NEWER",
    "UNITY_5_4_OR_NEWER",
    "UNITY_5_5_OR_NEWER",
    "UNITY_5_6_OR_NEWER",
    "UNITY_2017_1_OR_NEWER",
    "UNITY_2017_2_OR_NEWER",
    "UNITY_2017_3_OR_NEWER",
    "UNITY_2017_4_OR_NEWER",
    "UNITY_2018_1_OR_NEWER",
    "UNITY_2018_2_OR_NEWER",
    "UNITY_2018_3_OR_NEWER",
    "UNITY_2018_4_OR_NEWER",
    "UNITY_2019_1_OR_NEWER",
    "UNITY_2019_2_OR_NEWER",
    "UNITY_2019_3_OR_NEWER",
    "UNITY_2019_4_OR_NEWER",
    "UNITY_2020_1_OR_NEWER",
    "UNITY_2020_2_OR_NEWER",
    "UNITY_2020_3_OR_NEWER",
    "UNITY_2021_1_OR_NEWER",
    "UNITY_2021_2_OR_NEWER",
    "UNITY_2021_3_OR_NEWER",
    "UNITY_2022_1_OR_NEWER",
    "UNITY_2022_2_OR_NEWER",
    "UNITY_2022_3_OR_NEWER",
    "UNITY_2023_1_OR_NEWER",
    "UNITY_2023_2_OR_NEWER",
    "UNITY_2023_3_OR_NEWER",
    "UNITY_6000_0_OR_NEWER",
    "ENABLE_LEGACY_INPUT_MANAGER",
    "NET_4_6",
    "NET_UNITY_4_8",
    "MOREMOUNTAINS_NICEVIBRATIONS_INSTALLED",
    "FIREBASE_APP",
    "FIREBASE_FIRESTORE",
    "FIREBASE_REMOTE_CONFIG",
    "TextMeshPro",
    "CSHARP_7_OR_LATER",
    "CSHARP_7_3_OR_NEWER",
] + list(ADD_DEFINES)

STRING_LIT_RE = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'')
# Generated local identifiers produced by fathom-csharp's BodyWriter
LOCAL_IDENT_RE = re.compile(
    r"(?<!\.)\b(?:[lvte]\d+|s[0-9a-f]+_\d+|f\d+_[A-Za-z0-9_]+|[A-Za-z0-9_]+_current)\b"
)
LABEL_IDENT_RE = re.compile(
    r"(?<!\.)\b(?:IL_[0-9a-fA-F]+|L_[0-9a-fA-F_]+|__constrained\d+|__filter\d+|__pin\d+|__bind\d+)\b"
)


def select_assembly_csharp_files(src_root):
    assets = os.path.join(src_root, "Assets")
    asm_dirs = set()
    for root, _, files in os.walk(assets):
        for f in files:
            if f.endswith((".asmdef", ".asmref")):
                asm_dirs.add(os.path.relpath(root, src_root))

    def excluded(rel_path):
        parts = rel_path.split(os.sep)
        if any(p.startswith(".") or p.endswith("~") for p in parts):
            return True
        dir_parts = parts[:-1]
        if any(
            x in dir_parts
            for x in (
                "Editor",
                "WebPlayerTemplates",
                "Plugins",
                "Standard Assets",
                "Pro Standard Assets",
            )
        ):
            return True
        for i in range(1, len(dir_parts) + 1):
            if "/".join(dir_parts[:i]) in asm_dirs:
                return True
        return False

    selected = []
    for root, _, files in os.walk(assets):
        for f in files:
            if f.endswith(".cs"):
                rel = os.path.relpath(os.path.join(root, f), src_root)
                if not excluded(rel):
                    selected.append(rel)
    selected.sort()
    return selected


def load_defines(csproj_path):
    if csproj_path and os.path.exists(csproj_path):
        tree = ET.parse(csproj_path)
        for elem in tree.getroot().iter():
            if elem.tag.split("}")[-1] == "DefineConstants" and elem.text:
                raw = [d.strip() for d in elem.text.split(";") if d.strip()]
                defs = [
                    d
                    for d in raw
                    if d not in DROP_DEFINES and not d.startswith("UNITY_EDITOR")
                ]
                for d in ADD_DEFINES:
                    if d not in defs:
                        defs.append(d)
                return defs
    return list(FALLBACK_DEFINES)


def find_csc():
    sdks = (
        subprocess.check_output(["dotnet", "--list-sdks"], text=True)
        .strip()
        .splitlines()
    )
    last = sdks[-1]
    ver = last.split()[0]
    root = last.split("[")[1].rstrip("]")
    return os.path.join(root, ver, "Roslyn", "bincore", "csc.dll")


def compile_original(src_root, stubs_dll_dir, unity_contents, csproj_path, out_dir):
    os.makedirs(out_dir, exist_ok=True)
    selected_rel = select_assembly_csharp_files(src_root)
    defs = load_defines(csproj_path)
    csc = find_csc()

    rsp = []
    for f in sorted(
        glob.glob(f"{unity_contents}/UnityReferenceAssemblies/unity-4.8-api/*.dll")
    ):
        rsp.append(f"-r:{f}")
    for f in sorted(
        glob.glob(
            f"{unity_contents}/UnityReferenceAssemblies/unity-4.8-api/Facades/*.dll"
        )
    ):
        rsp.append(f"-r:{f}")
    for f in sorted(glob.glob(f"{unity_contents}/Managed/UnityEngine/*.dll")):
        rsp.append(f"-r:{f}")

    skip_base = {"mscorlib", "netstandard", "System", "__Generated", "Assembly-CSharp"}
    for f in sorted(glob.glob(os.path.join(stubs_dll_dir, "*.dll"))):
        b = os.path.splitext(os.path.basename(f))[0]
        if b in skip_base or b.startswith("System.") or b.startswith("Mono."):
            continue
        if os.path.exists(f"{unity_contents}/Managed/UnityEngine/{b}.dll"):
            continue
        rsp.append(f"-r:{f}")

    out_dll = os.path.join(out_dir, "Assembly-CSharp.dll")
    rsp.extend(
        [
            "-nologo",
            "-noconfig",
            "-nostdlib+",
            "-optimize+",
            "-langversion:9.0",
            "-nullable:disable",
            "-unsafe+",
            "-target:library",
            f"-define:{';'.join(defs)}",
            "-nowarn:CS0162,CS0164,CS0168,CS0219,CS0414,CS0649,CS0169,CS0067,CS1701,CS1702,CS0618,CS0108,CS0436",
            f"-out:{out_dll}",
        ]
    )
    for rel in selected_rel:
        rsp.append(f'"{os.path.join(src_root, rel)}"')

    rsp_path = os.path.join(out_dir, "Assembly-CSharp.rsp")
    with open(rsp_path, "w", encoding="utf-8") as fp:
        fp.write("\n".join(rsp) + "\n")

    res = subprocess.run(["dotnet", csc, f"@{rsp_path}"], capture_output=True, text=True)
    log_path = os.path.join(out_dir, "compile.log")
    with open(log_path, "w", encoding="utf-8") as fp:
        fp.write(res.stdout + res.stderr)
    if res.returncode != 0:
        errs = [l for l in (res.stdout + res.stderr).splitlines() if "error CS" in l]
        sys.stderr.write(
            f"error: original Assembly-CSharp failed to compile ({len(errs)} errors); see {log_path}\n"
        )
        for e in errs[:20]:
            sys.stderr.write(f"  {e}\n")
        sys.exit(1)
    return out_dll, len(selected_rel)


def run_csmethods(csmethods_bin, dll_path, out_jsonl, ref_dir):
    res = subprocess.run(
        [csmethods_bin, dll_path, out_jsonl, ref_dir], capture_output=True, text=True
    )
    if res.returncode != 0:
        sys.stderr.write(f"error: csmethods failed on {dll_path}:\n{res.stderr}\n")
        sys.exit(1)
    return res.stderr.strip()


def method_key(d):
    ar = f"`{d['generic_arity']}" if d["generic_arity"] else ""
    return f"{d['declaring_type']}::{d['name']}{ar}({', '.join(d['params'])})"


def load_methods(jsonl_path):
    out = {}
    dups = {}
    with open(jsonl_path, "r", encoding="utf-8") as fp:
        for line in fp:
            d = json.loads(line)
            base = method_key(d)
            k = dups.get(base, 0)
            dups[base] = k + 1
            key = base if k == 0 else f"{base}#{k}"
            out[key] = d
    return out


def render_method(d):
    parts = []
    if d.get("initializer"):
        parts.append(f"// init: {d['initializer']}")
    for field_name, value in d.get("field_initializers", []):
        parts.append(f"this.{field_name} = {value};")
    if d.get("unsupported") is not None:
        parts.append(f"// fathom-csharp unsupported: {d['unsupported']}")
    elif d.get("body"):
        parts.append(d["body"])
    return "\n".join(parts)


def normalize_body(text):
    lines = [re.sub(r"[ \t]+", " ", l.strip()) for l in text.splitlines() if l.strip()]
    joined = "\n".join(lines)

    strings = []

    def mask_str(m):
        strings.append(m.group(0))
        return f"__STR{len(strings) - 1}__"

    masked = STRING_LIT_RE.sub(mask_str, joined)

    vmap = {}

    def repl_local(m):
        tok = m.group(0)
        if tok not in vmap:
            vmap[tok] = f"v{len(vmap)}"
        return vmap[tok]

    masked = LOCAL_IDENT_RE.sub(repl_local, masked)

    lmap = {}

    def repl_label(m):
        tok = m.group(0)
        if tok not in lmap:
            lmap[tok] = f"LBL{len(lmap)}"
        return lmap[tok]

    masked = LABEL_IDENT_RE.sub(repl_label, masked)
    return re.sub(r"__STR(\d+)__", lambda m: strings[int(m.group(1))], masked)


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def safe_filename(key, idx):
    slug = re.sub(r"[^A-Za-z0-9._-]+", "_", key).strip("_")
    if len(slug) > 120:
        slug = slug[:120] + "_" + sha256_text(key)[:8]
    return f"{idx:04d}_{slug}.diff"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True, help="Exported cube-colony source dir")
    ap.add_argument(
        "--stubs-dll", required=True, help="Directory of stub DLLs from il2cs"
    )
    ap.add_argument(
        "--lifted-dll", required=True, help="Directory of lifted DLLs from il2cs"
    )
    ap.add_argument("--unity", required=True, help="Unity.app/Contents path")
    ap.add_argument("--csproj", default="", help="Optional Assembly-CSharp.csproj")
    ap.add_argument("--csmethods", required=True, help="Path to csmethods binary")
    ap.add_argument("--out", required=True, help="Output directory")
    ap.add_argument(
        "--title",
        default="Bee Colony (com.joygame.beecolony 1.0.4 vs cube-colony@1cfb17f0) Fidelity Summary",
        help="Summary title line",
    )
    ap.add_argument(
        "--triage", default="", help="Optional path to fidelity-triage.json"
    )
    args = ap.parse_args()

    orig_dir = os.path.join(args.out, "orig")
    orig_dll, selected_count = compile_original(
        args.src, args.stubs_dll, args.unity, args.csproj, orig_dir
    )

    orig_jsonl = os.path.join(orig_dir, "methods.jsonl")
    lifted_jsonl = os.path.join(args.out, "lifted_methods.jsonl")
    orig_stats = run_csmethods(args.csmethods, orig_dll, orig_jsonl, args.stubs_dll)
    lifted_stats = run_csmethods(
        args.csmethods,
        os.path.join(args.lifted_dll, "Assembly-CSharp.dll"),
        lifted_jsonl,
        args.lifted_dll,
    )

    orig_methods = load_methods(orig_jsonl)
    lifted_methods = load_methods(lifted_jsonl)

    diffs_dir = os.path.join(args.out, "diffs")
    if os.path.exists(diffs_dir):
        shutil.rmtree(diffs_dir)
    os.makedirs(diffs_dir, exist_ok=True)

    counts = {
        "identical": 0,
        "differs": 0,
        "not_lifted": 0,
        "only_original": 0,
        "only_lifted": 0,
    }
    records = {}
    diff_idx = 0

    for key in sorted(set(orig_methods.keys()) | set(lifted_methods.keys())):
        o = orig_methods.get(key)
        l = lifted_methods.get(key)
        if o is None:
            counts["only_lifted"] += 1
            nl = normalize_body(render_method(l))
            records[key] = {
                "status": "only_lifted",
                "lifted_is_stub": l["is_stub"],
                "lifted_unsupported": l["unsupported"],
                "lifted_sha256": sha256_text(nl),
            }
        elif l is None:
            counts["only_original"] += 1
            no = normalize_body(render_method(o))
            records[key] = {
                "status": "only_original",
                "orig_unsupported": o["unsupported"],
                "orig_sha256": sha256_text(no),
            }
        elif l["is_stub"]:
            counts["not_lifted"] += 1
            no = normalize_body(render_method(o))
            records[key] = {
                "status": "not_lifted",
                "orig_unsupported": o["unsupported"],
                "orig_sha256": sha256_text(no),
                "lifted_sha256": sha256_text("throw (global::System.Exception)(null);"),
            }
        else:
            no = normalize_body(render_method(o))
            nl = normalize_body(render_method(l))
            o_hash = sha256_text(no)
            l_hash = sha256_text(nl)
            if no == nl:
                counts["identical"] += 1
                records[key] = {
                    "status": "identical",
                    "orig_unsupported": o["unsupported"],
                    "lifted_unsupported": l["unsupported"],
                    "orig_sha256": o_hash,
                    "lifted_sha256": l_hash,
                }
            else:
                counts["differs"] += 1
                diff_idx += 1
                diff_name = safe_filename(key, diff_idx)
                diff_lines = list(
                    difflib.unified_diff(
                        no.splitlines(),
                        nl.splitlines(),
                        fromfile=f"orig/{key}",
                        tofile=f"lifted/{key}",
                        lineterm="",
                    )
                )
                with open(
                    os.path.join(diffs_dir, diff_name), "w", encoding="utf-8"
                ) as dfp:
                    dfp.write("\n".join(diff_lines) + "\n")
                records[key] = {
                    "status": "differs",
                    "orig_unsupported": o["unsupported"],
                    "lifted_unsupported": l["unsupported"],
                    "orig_sha256": o_hash,
                    "lifted_sha256": l_hash,
                    "diff_file": os.path.join("diffs", diff_name),
                }

    metadata_methods = len(lifted_methods)
    metadata_not_lifted = sum(1 for m in lifted_methods.values() if m["is_stub"])
    metadata_lifted = metadata_methods - metadata_not_lifted
    matched_lifted = counts["identical"] + counts["differs"]

    triage_report = None
    if args.triage and os.path.exists(args.triage):
        with open(args.triage, "r", encoding="utf-8") as tfp:
            triage = json.load(tfp)
        entries = triage.get("sample", [])
        verdict_counts = {"equivalent": 0, "wrong": 0, "unclear": 0}
        changed_methods = []
        for entry in entries:
            v = entry.get("verdict", "unclear")
            verdict_counts[v] = verdict_counts.get(v, 0) + 1
            k = entry["method"]
            cur = records.get(k)
            if cur is None:
                changed_methods.append(
                    {"method": k, "verdict": v, "change": "missing_in_current"}
                )
            elif cur["status"] != "differs":
                changed_methods.append(
                    {
                        "method": k,
                        "verdict": v,
                        "change": f"status:{cur['status']}",
                    }
                )
            elif entry.get("lifted_sha256") and cur.get("lifted_sha256") != entry["lifted_sha256"]:
                changed_methods.append(
                    {
                        "method": k,
                        "verdict": v,
                        "change": f"lifted_body_changed:{entry['lifted_sha256']}->{cur['lifted_sha256']}",
                    }
                )
        n = len(entries)
        wrong_of_differs = (verdict_counts["wrong"] / n) if n else 0.0
        est_wrong_count = wrong_of_differs * counts["differs"]
        est_wrong_of_lifted = (
            (est_wrong_count / matched_lifted) if matched_lifted else 0.0
        )
        triage_report = {
            "triage_file": args.triage,
            "date": triage.get("date"),
            "seed": triage.get("seed"),
            "sample_size": n,
            "verdicts": verdict_counts,
            "wrong_rate_of_differs": round(wrong_of_differs, 4),
            "estimated_wrong_rate_of_lifted": round(est_wrong_of_lifted, 4),
            "changed_since_triage": changed_methods,
        }

    summary = {
        "source_files_compiled": selected_count,
        "orig_csmethods_stats": orig_stats,
        "lifted_csmethods_stats": lifted_stats,
        "metadata_methods": metadata_methods,
        "metadata_lifted": metadata_lifted,
        "metadata_not_lifted": metadata_not_lifted,
        "orig_methods": len(orig_methods),
        "matched_methods": counts["identical"] + counts["differs"] + counts["not_lifted"],
        "counts": counts,
        "triage": triage_report,
    }

    with open(os.path.join(args.out, "fidelity.json"), "w", encoding="utf-8") as fp:
        json.dump({"summary": summary, "methods": records}, fp, indent=2)

    lines = [
        args.title,
        "================================================================================",
        f"Source files compiled: {selected_count} (.cs in Assembly-CSharp, 0 errors)",
        f"Orig decompiled:       {orig_stats}",
        f"Lifted decompiled:     {lifted_stats}",
        "",
        f"Methods in metadata:   {metadata_methods}",
        f"  Lifted:              {metadata_lifted} ({100.0 * metadata_lifted / metadata_methods:.1f}%)",
        f"  Not lifted (stub):   {metadata_not_lifted} ({100.0 * metadata_not_lifted / metadata_methods:.1f}%)",
        "",
        f"Per-method comparison (matched={summary['matched_methods']}):",
        f"  identical:           {counts['identical']} ({100.0 * counts['identical'] / max(1, matched_lifted):.1f}% of matched lifted)",
        f"  differs:             {counts['differs']} ({100.0 * counts['differs'] / max(1, matched_lifted):.1f}% of matched lifted)",
        f"  not_lifted:          {counts['not_lifted']} (+ {metadata_not_lifted - counts['not_lifted']} in only_lifted = {metadata_not_lifted} total stubs)",
        f"  only_original:       {counts['only_original']}",
        f"  only_lifted:         {counts['only_lifted']}",
    ]

    if triage_report is not None:
        v = triage_report["verdicts"]
        n = triage_report["sample_size"]
        lines.extend(
            [
                "",
                f"Last triage ({triage_report['date']}, seed={triage_report['seed']}, n={n} sampled from differs):",
                f"  equivalent:          {v['equivalent']} / {n} ({100.0 * v['equivalent'] / max(1, n):.1f}%)",
                f"  wrong:               {v['wrong']} / {n} ({100.0 * v['wrong'] / max(1, n):.1f}% of differs -> est. {100.0 * triage_report['estimated_wrong_rate_of_lifted']:.1f}% of matched lifted)",
                f"  unclear:             {v['unclear']} / {n} ({100.0 * v['unclear'] / max(1, n):.1f}%)",
                f"  triaged methods changed since triage: {len(triage_report['changed_since_triage'])}",
            ]
        )
        for ch in triage_report["changed_since_triage"][:20]:
            lines.append(
                f"    [{ch['verdict']}] {ch['method']} -> {ch['change']}"
            )
    else:
        lines.extend(["", "Triage: no fidelity-triage.json loaded."])

    summary_text = "\n".join(lines) + "\n"
    with open(os.path.join(args.out, "summary.txt"), "w", encoding="utf-8") as fp:
        fp.write(summary_text)
    print(summary_text, end="")


if __name__ == "__main__":
    main()
