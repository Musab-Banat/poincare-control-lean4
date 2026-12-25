#!/usr/bin/env python3
"""Layer-1 pre-push static verification gate for runs/poincare-control/ (Lean 4.36.0)."""

import hashlib
import os
import re
import sys

BANNED_RE = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|"
    r"trustCompiler|axiom|unsafe|partial|implemented_by)\b|_native\."
)
THM_RE = re.compile(r"^\s*(?:@\[.*?\]\s*)*(?:theorem)\s+([A-Za-z0-9_'.]+)", re.M)
PRINT_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_'.]+)", re.M)


def strip_lean_comments(src: str) -> tuple[str, int]:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out), depth


def audit_directory(pc_dir: str, require_inline_print_axioms: bool = False) -> int:
    errors: list[str] = []
    warnings: list[str] = []

    # 1. lean-toolchain check
    tc_path = os.path.join(pc_dir, "lean-toolchain")
    if not os.path.exists(tc_path):
        errors.append("MISSING lean-toolchain")
    else:
        tc = open(tc_path, encoding="utf-8").read().strip()
        if tc != "leanprover/lean4:v4.36.0":
            errors.append(f"UNEXPECTED lean-toolchain: {tc!r}")

    # 2. lakefile.toml & zero orphan .lean files
    lake_path = os.path.join(pc_dir, "lakefile.toml")
    if not os.path.exists(lake_path):
        errors.append("MISSING lakefile.toml")
        lake_txt = ""
    else:
        lake_txt = open(lake_path, encoding="utf-8").read()

    lean_files = sorted(f for f in os.listdir(pc_dir) if f.endswith(".lean"))
    for f in lean_files:
        mod_name = f[:-5]
        if mod_name not in lake_txt:
            errors.append(f"ORPHAN .lean file not registered in lakefile.toml: {f}")

    # 3. Static scan of every .lean file
    total_thms = 0
    total_prints = 0
    for f in lean_files:
        raw = open(os.path.join(pc_dir, f), encoding="utf-8").read()
        code, rem_depth = strip_lean_comments(raw)
        if rem_depth != 0:
            errors.append(f"UNCLOSED nested comment in {f} (depth={rem_depth})")
        code_no_print = re.sub(r"#print\s+axioms\b", "", code)
        for m in BANNED_RE.finditer(code_no_print):
            errors.append(f"BANNED token {m.group(0)!r} in {f}")
        thms = THM_RE.findall(code)
        prints = set(PRINT_RE.findall(code))
        total_thms += len(thms)
        total_prints += len(prints)
        if require_inline_print_axioms:
            for t in thms:
                if not any(p == t or p.endswith("." + t) for p in prints):
                    errors.append(f"MISSING inline #print axioms for {f}:{t}")

    if not require_inline_print_axioms and total_prints < total_thms:
        warnings.append(
            f"Inline #print axioms present for {total_prints}/{total_thms} theorems "
            "(verified via CI harness script)."
        )

    # 4. MANIFEST.sha256 exact integrity check
    manifest_path = os.path.join(pc_dir, "MANIFEST.sha256")
    manifest_count = 0
    if not os.path.exists(manifest_path):
        errors.append("MISSING MANIFEST.sha256")
    else:
        for line in open(manifest_path, encoding="utf-8"):
            line = line.strip()
            if not line:
                continue
            manifest_count += 1
            expected, rel = line.split(None, 1)
            rel_clean = rel.lstrip("./")
            target = os.path.join(pc_dir, rel_clean)
            if not os.path.exists(target):
                errors.append(f"MANIFEST missing file: {rel_clean}")
            else:
                actual = hashlib.sha256(open(target, "rb").read()).hexdigest()
                if actual != expected:
                    errors.append(
                        f"MANIFEST hash mismatch: {rel_clean} "
                        f"(expected {expected[:12]}..., got {actual[:12]}...)"
                    )

    print(
        f"Audit summary: {len(lean_files)} Lean files | {total_thms} theorems | "
        f"{manifest_count} MANIFEST entries | {len(errors)} errors | {len(warnings)} warnings"
    )
    for w in warnings:
        print("  WARN:", w)
    for e in errors:
        print("  ERROR:", e)
    return 1 if errors else 0


if __name__ == "__main__":
    target_dir = sys.argv[1] if len(sys.argv) > 1 else "."
    strict = "--strict-inline-axioms" in sys.argv[2:]
    sys.exit(audit_directory(target_dir, require_inline_print_axioms=strict))
