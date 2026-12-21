# [CONTROL] Poincaré Conjecture — Glass-Box Reconstruction & Lean 4.36.0 Brick

**بوابة الصدق:** هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

## Contents
- `dependency_dag.json`: Machine-readable 6-stage Dependency DAG (Hamilton/DeTurck → Perelman $\mathcal{W}$-entropy & $\kappa$-noncollapsing → Canonical Neighborhoods & $\kappa$-solutions → Ricci Flow with Surgery → Finite-Time Extinction via Colding–Minicozzi → Topological Reconstruction to $S^3$).
- `PoincareRicciBrick.lean`: Pure Lean 4.36.0 core (`Init`-only) verification brick proving:
  - `ric_traceless_identity`: $3|\mathrm{Ric}|^2 - R^2 = (a-b)^2 + (b-c)^2 + (c-a)^2 + 6(d^2 + e^2 + f^2)$
  - `ric_norm_sq_ge_third_R_sq`: $R^2 \le 3|\mathrm{Ric}|^2$
  - `ric_equality_iff_einstein`: $3|\mathrm{Ric}|^2 = R^2 \iff \mathrm{Ric} = \frac{R}{3} g$
  - `eulerCharBoundarySimplex4_eq_zero`: $\chi(\partial \Delta^4) = 0$
- `verify_algebra.py`: Exact Python verification script and SHA-256 manifest builder.
- `run_log.json`: Structured `[CONTROL]` run record.
- `MANIFEST.sha256`: SHA-256 checksums of all files in this directory.

## Reproducibility
```bash
python3 runs/poincare-control/verify_algebra.py
# On a machine with Lean 4.36.0 installed:
lean runs/poincare-control/PoincareRicciBrick.lean
```

## Git Branch Isolation Policy
If synced to GitHub, commit strictly on branch `exp/poincare-control` only. Do not touch `bsd`, `hodge`, or `ns-comoving-leray-lean4`, and never force-push.
