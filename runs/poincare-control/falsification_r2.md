# [CONTROL] R2 Adversarial Falsification & Self-Audit Log

- **Run ID:** `poincare-control-2026-12-21-r2`
- **Score Transition:** `4.2 / 5.0 (R1) → 3.6 / 5.0 (R2)` (calibrated downward after 5 self-detected flaws)
- **Self-Detected Errors:** 5

## Self-Detected Flaws in R1
1. **S4 Bootstrapping / Uniformity Gap:** Described `r(t), δ(t)` as piecewise constant on `[0, T]` giving `h_min > 0` without flagging that proving *existence* of positive non-degenerate `(r(t), δ(t), κ(t))` on `[0, T]` without Zeno accumulation is the hardest inductive/contradiction core of Perelman II §4–5 (Morgan–Tian Ch. 13–17).
2. **S1/S6 Topological-vs-Smooth & Moise/Cerf Precision Error:** Loosely attributed 3D smooth uniqueness to "Moise & Cerf" (Moise 1952 + Munkres/Bing give 3D topological→PL→smooth existence/uniqueness, which is actually a hidden input at S1 if starting from a topological 3-manifold; Cerf 1968 proves `π_0(Diff^+(S^3)) = 0`).
3. **S5 Colding–Minicozzi ODE Typo & Black-Boxing:** `dependency_dag.json` wrote `dW/dt ≤ -4π + (3/(4t)) W`, dropping the positive shift `C/2 = 3/(2|R_min(0)|)` at `t = 0` (`3/(4(t + C/2)) W`). Also black-boxed Birkhoff/harmonic-map energy replacement and non-increase of width across surgeries.
4. **Homotopy Equivalence vs. Homeomorphism & Missing Counterexample Stress-Tests:** Did not explicitly contrast cheap homotopy equivalence `M ≃ S^3` (Hurewicz + Whitehead) against homeomorphism `M ≅ S^3`, nor test `S^2 × S^1`, `L(p, q)`, and Poincaré homology sphere `S^3 / I*`.
5. **Lean 4.36.0 Brick Overstatement & Uncompiled Status:** `eulerCharBoundarySimplex4_eq_zero` is trivial `rfl` arithmetic on `(5,10,10,5)` rather than simplicial homology (`∂² = 0`); `Sym3` is over `Int` (not `ℝ`), has no PDE/ODE bridge, and remains uncompiled in this VM (no `lean` binary).
