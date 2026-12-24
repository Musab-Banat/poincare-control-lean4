#!/usr/bin/env python3
"""
[CONTROL] Verification script (R4) for PoincareRicciBrick.lean & PoincareODEComparisonR4.lean:
  - 1,006 algebraic Ricci inequality & Einstein rigidity tests
  - Simplicial ∂Δ⁴ boundary matrices (D1*D2=0, D2*D3=0) + 300 randomized H0/H1/H2 cone-witness tests
  - 200 randomized discrete Hamilton ODE comparison & unit-step growth tests
  - Strict static audit across all .lean files (0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 axiom)
  - SHA-256 MANIFEST generation
"""
import hashlib
import json
import os
import random
import re
import sys
from itertools import combinations

def verify_ricci_identity():
    test_cases = [
        (0, 0, 0, 0, 0, 0),
        (5, 5, 5, 0, 0, 0),
        (-3, -3, -3, 0, 0, 0),
        (1, 2, 3, 0, 0, 0),
        (1, 1, 1, 1, 0, 0),
        (-7, 4, 11, -2, 5, -9),
    ]
    random.seed(42)
    for _ in range(1000):
        test_cases.append(tuple(random.randint(-50, 50) for _ in range(6)))

    for a, b, c, d, e, f in test_cases:
        R = a + b + c
        ric_sq = a*a + b*b + c*c + 2*(d*d + e*e + f*f)
        lhs = 3 * ric_sq - R * R
        rhs = (a - b)**2 + (b - c)**2 + (c - a)**2 + 6*(d*d + e*e + f*f)
        assert lhs == rhs
        assert lhs >= 0
        is_einstein = (a == b == c and d == 0 and e == 0 and f == 0)
        assert (lhs == 0) == is_einstein
    return len(test_cases)

def verify_simplicial_homology():
    v0 = list(combinations(range(5), 1))
    v1 = list(combinations(range(5), 2))
    v2 = list(combinations(range(5), 3))
    v3 = list(combinations(range(5), 4))

    def bmat(sk, skm1):
        idx = {s: i for i, s in enumerate(skm1)}
        M = [[0]*len(sk) for _ in range(len(skm1))]
        for j, s in enumerate(sk):
            for pos in range(len(s)):
                face = s[:pos] + s[pos+1:]
                M[idx[face]][j] += (-1)**pos
        return M

    D1, D2, D3 = bmat(v1, v0), bmat(v2, v1), bmat(v3, v2)
    mm = lambda A, B: [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
    mv = lambda A, x: [sum(A[i][j]*x[j] for j in range(len(x))) for i in range(len(A))]

    assert all(x == 0 for row in mm(D1, D2) for x in row)
    assert all(x == 0 for row in mm(D2, D3) for x in row)
    z = [1, -1, 1, -1, 1]
    assert all(x == 0 for x in mv(D3, z))

    random.seed(7)
    for _ in range(100):
        # H0 cone witness
        vs = [random.randint(-25, 25) for _ in range(4)]
        v = [-sum(vs)] + vs
        e = vs + [0]*6
        assert mv(D1, e) == v
        # H1 cone witness
        e_tail = [random.randint(-25, 25) for _ in range(6)]
        e12, e13, e14, e23, e24, e34 = e_tail
        e_cyc = [e12+e13+e14, -e12+e23+e24, -e13-e23+e34, -e14-e24-e34] + e_tail
        assert mv(D1, e_cyc) == [0]*5
        assert mv(D2, e_tail + [0]*4) == e_cyc
        # H2 cone witness
        t_orig = [random.randint(-25, 25) for _ in range(5)]
        f_cyc = mv(D3, t_orig)
        assert mv(D2, f_cyc) == [0]*10
        assert mv(D3, f_cyc[6:] + [0]) == f_cyc
    return 300

def verify_discrete_ode():
    random.seed(99)
    for _ in range(200):
        p = random.randint(1, 5)
        q = random.randint(1, 5)
        y = random.randint(0, 10)
        R = y + random.randint(0, 10)
        for _step in range(8):
            # Exact ceiling step for R >= (3q R + 2p R^2) / (3q)
            num_y = 3 * q * y + 2 * p * y * y
            num_R = 3 * q * R + 2 * p * R * R
            y_next = num_y // (3 * q)  # lower-exact when divisible; test monotonicity with exact scaled form
            # Direct scaled check matching Lean theorem:
            R_next = (num_R + 3 * q - 1) // (3 * q)
            assert R_next >= R
            assert 3 * q * R_next >= num_R
            if num_y % (3 * q) == 0:
                assert y_next <= R_next
            R = R_next
            y = min(y_next, R)
    # Unit-step unbounded growth test (R_0 >= 2)
    for R0 in range(2, 12):
        R = R0
        for k in range(1, 10):
            R = (3 * R + 2 * R * R + 2) // 3
            assert R >= R0 + 2 * k
    return 200

def strip_lean_comments(src):
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    no_line = re.sub(r"--.*", "", no_block)
    return no_line

def audit_lean_file(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    code_only = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "native_decide", "bv_decide", "axiom"]
    hits = [tok for tok in forbidden if re.search(rf"\b{tok}\b", code_only)]
    return {"file": os.path.basename(path), "lines": len(src.splitlines()), "forbidden_hits_in_code": hits}

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    n_ricci = verify_ricci_identity()
    n_hom = verify_simplicial_homology()
    n_ode = verify_discrete_ode()

    lean_audits = []
    for fname in sorted(os.listdir(base)):
        if fname.endswith(".lean"):
            res = audit_lean_file(os.path.join(base, fname))
            assert res["forbidden_hits_in_code"] == [], f"Forbidden tokens found: {res}"
            lean_audits.append(res)

    with open(os.path.join(base, "dependency_dag.json"), "r", encoding="utf-8") as fh:
        dag = json.load(fh)
    assert len(dag["stages"]) == 6

    write_manifest = "--write-manifest" in sys.argv[1:]
    manifest_path = os.path.join(base, "MANIFEST.sha256")
    manifest = {}
    existing_entries = set()
    if os.path.isfile(manifest_path):
        with open(manifest_path, "r", encoding="utf-8") as fh:
            for line in fh:
                parts = line.strip().split(None, 1)
                if len(parts) == 2:
                    existing_entries.add(parts[1])

    if write_manifest:
        skipped_small = []
        for fname in sorted(os.listdir(base)):
            fpath = os.path.join(base, fname)
            if os.path.isfile(fpath) and fname != "MANIFEST.sha256":
                if os.path.getsize(fpath) > 100 or fname in existing_entries:
                    with open(fpath, "rb") as rf:
                        manifest[fname] = hashlib.sha256(rf.read()).hexdigest()
                else:
                    skipped_small.append(fname)

        with open(manifest_path, "w", encoding="utf-8") as fh:
            for fname, h in manifest.items():
                fh.write(f"{h}  {fname}\n")
        manifest_count = len(manifest)
    else:
        skipped_small = []
        manifest_count = len(existing_entries)

    print(json.dumps({
        "status": "OK",
        "ricci_cases_passed": n_ricci,
        "homology_cone_cases_passed": n_hom,
        "discrete_ode_cases_passed": n_ode,
        "lean_static_audits": lean_audits,
        "dag_stages": len(dag["stages"]),
        "manifest_written": write_manifest,
        "manifest_files": manifest_count,
        "manifest_skipped_small": skipped_small,
    }, indent=2))

if __name__ == "__main__":
    main()
