# [CONTROL] Poincaré Conjecture — Glass-Box Reconstruction & Lean 4.36.0 Bricks

**بوابة الصدق:** هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

- **Repository / Branch:** `Musab-Banat/poincare-control-lean4` (`exp/poincare-control`, isolated under `runs/poincare-control/`)
- **CI Status:** **PASS** — `poincare-control-ci.yml` (`Lean v4.36.0`, **6/6 libraries compiled**, **31/31 `#print axioms` checks** restricted strictly to `{propext, Classical.choice, Quot.sound}`; `0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`, `0 custom axioms`).
- **Strict Red-Scale Score:** **`3/5`** (verified partial Lean 4.36.0 bricks + glass-box dependency DAG; `4+/5` is forbidden for partial reconstructions).

## Verified Lean 4.36.0 Bricks (`Init`-only, zero Mathlib4)
1. `PoincareRicciBrick.lean` (292 lines): 3D algebraic Ricci inequality ($3|\mathrm{Ric}|^2 - R^2$, equality iff Einstein) and complete integral simplicial homology of $\partial\Delta^4 \cong S^3$.
2. `PoincareODEComparisonR4.lean` (125 lines): discrete Hamilton scalar ODE monotonicity and comparison bounds.
3. `PoincareS6FreeProductR5.lean` (156 lines): counterexample separation ($\mathbb{Z}$, $\mathbb{Z}/p\mathbb{Z}$, Poincaré homology sphere $S^3/I^*$) and Stage `S6` connected-sum summand collapse.
4. `PoincareA5PerfectR6.lean` (142 lines): non-triviality and perfectness of $A_5$ (commutator killing under homomorphisms to abelian groups).
5. `PoincareHamiltonReactionR7.lean` (135 lines): 3D nonnegative curvature cone inwardness and scalar reaction bridge inequality.
6. `PoincareNoZenoExtinctionR8.lean` (99 lines): discrete volume-drop no-Zeno surgery bound ($N\varepsilon \le V(0) + G_{\mathrm{tot}}$) and discrete Colding–Minicozzi width extinction ($W(K) \le 0$).

## Glass-Box Architecture & Literature Dossiers
- `dependency_dag.json` (`R9-ci7-verified`): 6-stage Dependency DAG (`S1`–`S6`) mapping each verified Lean brick alongside its remaining analytic/PDE gap.
- `falsification_r2.md`: adversarial falsification log (`R1 -> R2`) and counterexample matrix.
- `glassbox_controversies_r9.md`: four key mathematical controversies/gaps (Perelman II Thm 7.4, surgery parameter non-circularity, Perelman III vs. Colding–Minicozzi 2008 sweepout width, 2006 completeness debate & Moise 3D smooth structure).
- `kleiner_lott_vs_morgan_tian_r10.md`: comparison matrix of **Kleiner–Lott (2008)** vs. **Morgan–Tian (2007/2015)** across `S2`–`S5`, plus Qi S. Zhang (2009) and Bamler–Kleiner (2022) context.

## Reproducibility
```bash
bash runs/poincare-control/verify_poincare_lean.sh
```
Covers `verify_algebra.py` (`1006 + 300 + 200 PASS`, static audit, SHA-256 manifest), `lake build` for all 6 libraries on `leanprover/lean4:v4.36.0`, and the 31-theorem `#print axioms` audit.

## Git Branch Isolation Policy
Commit strictly on branch `exp/poincare-control` inside `runs/poincare-control/` only. Never force-push and never touch `Musab-Banat.github.io`, `bsd-higher-rank-lean4`, `hodge-lean4`, `ns-comoving-leray-lean4`, or Antigravity #1/#2 files.
