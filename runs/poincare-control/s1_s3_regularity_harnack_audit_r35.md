هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# Audit Report — Round R35 Path B: `S1 ↔ S3` Regularity & Harnack Sub-Spine
**Project:** Isolated `[CONTROL]` Poincaré Conjecture Glass-Box (`runs/poincare-control/`)  
**Round:** R35 Path B Audit (Complementing R34 Path A Blueprint `s1_s3_regularity_harnack_blueprint_r34.md`)  
**Date:** 2026-12-23  
**Scope:** Strictly read-only audit of `LEMMAS_VERIFIED.md`, `dependency_dag.json`, and `s1_s3_regularity_harnack_blueprint_r34.md`, plus SymPy/NumPy edge-case numerical verification.

---

## 1. How `PoincareRegularityHarnackBridgeR35.lean` Strengthens the `S1 ↔ S3` Regularity Sub-Spine

### Current Architecture (`R31`, `R32`, `R33`) vs. Planned `R35`
Across the verified `CI #112` (`43f5d70`) baseline (**28/28 Lean 4.36.0 libraries, 206/206 theorems, `0` dead `_h...` hypotheses, standard axioms `{propext, Classical.choice, Quot.sound}` only**):
- **`PoincarePinchingCanonicalBridgeR31.lean`** (`R23 + R16 + R17`, 4 theorems) connects Hamilton–Ivey pinching (`S1`) to the algebraic curvature-gap models of 3D $\kappa$-solutions and canonical neighborhood scaling invariants (`S3`).
- **`PoincareNoncollapsingCanonicalBridgeR32.lean`** (`R18 + R26 + R17`, 4 theorems) connects Gaussian density / $\mu$-monotonicity and $\mathcal{L}$-distance bounds (`S2`) to canonical neighborhood scaling and two-sided Harnack comparison (`S3`), closing the global `S1→S2→S3→S4→S5→S6` loop.
- **`PoincareMasterChainR33.lean`** (`R27 + R29 + R30 + R31 + R32`, 4 theorems) unites all 6 stages in a quintuple cross-import master spine.
- **What `R35` adds (`R7 + R11 + R24 + R25`):** It supplies the **missing local regularity & Harnack sub-spine** that was previously left isolated inside individual `S1` (`R7`, `R11`) and `S2` (`R24`, `R25`) bricks:
  1. `reaction_weyl_traceless_bridge` (`R7 + R11`) equates the excess of Hamilton's 3D curvature-operator reaction over $\frac{2}{3}R^2$ to the 3D Weyl-free trace-free Ricci norm squared $3|\mathrm{Ric}|^2 - R^2$, proving algebraically that the gap vanishes iff the metric is 3D Einstein (constant sectional curvature).
  2. `nonneg_cone_harnack_improves_pinching` (`R7 + R11 + R25`) chains inwardness of the $\mathrm{Ric} \ge 0$ cone (`R7`), discrete scalar Harnack monotonicity (`R25`—using the **post-R27 cleaned signature** without dead `_dt`/`_hdt`, correcting the stale line 166 of `LEMMAS_VERIFIED.md`), and monotone pinching improvement (`R11`).
  3. `shi_damped_heat_controls_gradient_and_scalar_reaction` (`R7 + R24`) pairs Shi's damped heat-equation RHS estimate and earlier-time gradient control (`R24`) with Hamilton's 3D scalar reaction lower bound (`R7`) on a shared state `(l, m, n, G, t1, t2)`.
  4. `s1_s3_regularity_harnack_engine` (`R7 + R11 + R24 + R25`) unites the $\mathrm{Rm} \ge 0$ cone, 3D trace/scalar identity, Shi rescaled gradient bound, Hamilton finite-time trace Harnack lower bound + Ricci monotonicity, and Perelman's conjugate-heat $f$-upper bound with `G` shared as $|\nabla f|^2$.

### Explicit Honesty & Scope Boundary (No Overclaiming)
- **What `R35` proves:** Discrete, algebraic, order-theoretic, and scaling-invariant consequences of the PDE inequalities on `Int` (`Init`-only Lean 4.36.0), with zero dead hypotheses once implemented and registered in `lakefile.toml` and `verify_poincare_lean.sh`.
- **What `R35` does *not* prove:** DeTurck parabolic short-time existence/uniqueness, Hamilton's 3D tensor maximum principle, Shi's analytic cutoff-function maximum principle, the analytic derivation of Hamilton's matrix Harnack or Perelman's conjugate-heat Harnack inequality, $\mathcal{L}$-geodesic cut-locus barrier regularity, or Cheeger–Gromov compactness. Consistent with `[DEAD-END | MasterChain-OverclaimFullProof]`, the project remains a partial algebraic/inductive Glass-Box reconstruction (`[CONTROL]` ceiling `3/5`).

---

## 2. Three Concrete Mathematician Debate Points in Regularity & Harnack Theory

1. **Hamilton's Matrix Harnack ($\mathrm{Rm} \ge 0$) vs. Perelman's Conjugate-Heat Differential Harnack (No Curvature Sign Assumption)**  
   Hamilton's 1993 differential Harnack inequality (for both the matrix expression $M_{ij}$ and its trace $H(t) = \partial_t R + R/t + 2\langle \nabla R, V \rangle + 2\,\mathrm{Ric}(V,V) \ge 0$) relies critically on the tensor maximum principle preserving $\mathrm{Rm} \ge 0$ and convexity of the reaction terms; as verified numerically below, it fails immediately on negative-curvature Einstein spaces $H^3(-c)$ and products $H^2(-1)\times\mathbb{R}$. By contrast, Perelman's differential Harnack inequality (Perelman I §9, Corollary 9.3) for a positive fundamental solution $u = (4\pi\tau)^{-n/2} e^{-f}$ of the conjugate heat equation $\square^* u = (-\partial_t - \Delta + R)u = 0$,
   $$v = \bigl[\tau(2\Delta f - |\nabla f|^2 + R) + f - n\bigr] u \le 0,$$
   and the associated $\mathcal{W}$-entropy monotonicity $\frac{d}{dt}\mathcal{W}(g,f,\tau) = 2\tau\int |\mathrm{Ric} + \nabla^2 f - \frac{1}{2\tau} g|^2 u\, dV \ge 0$ hold on **every** closed Ricci flow with **no sign assumption on $\mathrm{Rm}$**. The classical analytic trade-off debated in expositions is *locality vs. sign*: Hamilton's Harnack is pointwise/forward-in-time on complete flows with $\mathrm{Rm} \ge 0$ and directly yields $\partial_t R \ge 0$ on ancient solutions, whereas Perelman's requires solving a backward parabolic equation $\square^* u = 0$ on a closed manifold and gives integrated/Gaussian-weighted control rather than pointwise curvature monotonicity.

2. **Shi's Local Interior Derivative Estimates vs. Perelman's Pseudolocality Under Missing Global Curvature Bounds**  
   Shi's 1989 local derivative estimate gives $|\nabla^m \mathrm{Rm}| \le C(n,m,K,r,T)/t^{m/2}$ on $B_{g(0)}(p, r/2) \times (0, T]$, *provided* one already knows a spacetime curvature bound $|\mathrm{Rm}| \le K$ on the entire parabolic cylinder $B_{g(0)}(p, r) \times [0, T]$ (and completeness/regularity on the slice). In contrast, Perelman's **Pseudolocality Theorem** (Perelman I §10.1, §10.3) requires **only** an *initial* ($t=0$) lower bound on scalar curvature ($R \ge -1$) and an almost-Euclidean isoperimetric constant on a single ball $B_{g(0)}(x_0, r_0)$—with *no* a priori curvature bound for $t > 0$—to deduce a forward-in-time curvature bound $|\mathrm{Rm}(x,t)| \le \alpha t^{-1} + (\varepsilon r_0)^{-2}$ on a smaller ball for $t \in (0, (\varepsilon r_0)^2]$. Mathematicians (e.g., Kleiner–Lott §§30–36, Morgan–Tian Ch. 8) emphasize that pseudolocality is strictly harder to prove (relying on Perelman's point-picking, $\mathcal{W}$-entropy localization with cutoff functions, and contradiction via ancient/non-Euclidean limits) and cannot replace Shi for higher derivatives $|\nabla^m \mathrm{Rm}|$: in practice, pseudolocality bootstraps the *zero-order* bound $|\mathrm{Rm}| \le K$ forward in time, and Shi's estimate then upgrades it to $C^\infty$ bounds on interior slabs $t \ge \delta > 0$.

3. **Kleiner–Lott's Exposition of Harnack-to-Pinching in 3D Ancient $\kappa$-Solutions**  
   In classifying 3D ancient $\kappa$-solutions (Perelman I §11; Kleiner–Lott §§38–52), a subtle analytic link converts Hamilton's trace Harnack ($\partial_t R \ge 0$, which follows from taking $t_0 \to -\infty$ once $\mathrm{Rm} \ge 0$ is established via Hamilton–Ivey pinching on blow-up limits) into uniform curvature-gradient bounds $|\nabla R| \le C R^{3/2}$ and $|\partial_t R| \le C R^2$, and ultimately into **length-scale comparison** and asymptotic neck/cap geometry. Kleiner–Lott specifically highlight two technical subtleties that are frequently glossed over in sketches: (a) applying the Harnack inequality along minimizing geodesics gives a *time-shifted* comparison $R(x, t_1) \le R(y, t_2) \exp(\frac{d(x,y)^2}{4(t_2-t_1)})$ (in the trace form with $t_2 > t_1$), so controlling spatial ratios at a *fixed* time requires careful noncollapsing compactness rather than Hamilton's inequality alone; and (b) in the proof of the Canonical Neighborhood Theorem (Perelman I §12.1), passing from a point-picked blow-up limit back to the original flow requires checking that the ancient $\kappa$-solution limit has **bounded curvature on each time slice**, which is itself bootstrapped via the Harnack inequality and the $\kappa$-noncollapsing volume ratio.

---

## 3. Python (SymPy / NumPy) Edge-Case Numerical Audit

### Symbolic Formulas Verified (SymPy)
- **$H^3(-c)$** ($g(t) = (1+4ct)g_0$): $R(t) = \dfrac{-6}{4t + 1/c}$, $\partial_t R(t) = \dfrac{24c^2}{(4ct+1)^2}$, and
  $$H(t) = \partial_t R + \frac{R}{t} = \frac{-6c}{t(4ct+1)^2} < 0 \quad (\forall c > 0,\; t > 0).$$
- **$H^2(-1) \times \mathbb{R}$** ($g(t) = (1+2t)g_{H^2} \oplus g_{\mathbb{R}}$): $R(t) = \dfrac{-2}{2t + 1}$, $\partial_t R(t) = \dfrac{4}{(2t+1)^2}$, and
  $$H(t) = \partial_t R + \frac{R}{t} = \frac{-2}{t(2t+1)^2} < 0 \quad (\forall t > 0).$$
- **Shrinking $S^3$**: $R(t) = \dfrac{3}{2(T-t)}$, $\partial_t R(t) = \dfrac{3}{2(T-t)^2}$, and
  $$H(t) = \partial_t R + \frac{R}{t} = \frac{3T}{2t(T-t)^2} > 0 \quad (\forall 0 < t < T).$$

### Numerical Comparison: Hamilton Trace Harnack $H(t)$ vs. Perelman $\mathcal{W}$-Entropy Integrand Density
For the Perelman $\mathcal{W}$-entropy monotonicity density $\mathcal{D}_{\mathcal{W}} = 2\tau\left|\mathrm{Ric} + \nabla^2 f - \frac{1}{2\tau} g\right|^2 \ge 0$ (multiplying the strictly positive weight $(4\pi\tau)^{-3/2}e^{-f}$), we evaluate the constant-$f$ test ($\nabla^2 f = 0$) at $\tau = 1.0$, and additionally at the matched shrinking-soliton scale $\tau = T - t$ on $S^3$ ($T = 2.0$ chosen so all $t \in \{0.01, 0.1, 1.0\}$ are strictly before the singular time):

| Model | $t$ | $R(t)$ | $\partial_t R(t)$ | $R(t)/t$ | $H(t) = \partial_t R + R/t$ | $H(t) \ge 0$? | $\left\|\mathrm{Ric} - \frac{g}{2\tau}\right\|^2$ ($\tau=1$) | $2\tau\left\|\mathrm{Ric} - \frac{g}{2\tau}\right\|^2$ ($\tau=1$) | Matched $\tau=T-t$ |
|---|---:|---:|---:|---:|---:|:---:|---:|---:|---:|
| $H^3(-0.5)$ | `0.01` | `-2.9412` | `5.7670` | `-294.1176` | **`-288.3506`** | NO | `6.5747` | `13.1494` | — |
| $H^3(-0.5)$ | `0.10` | `-2.5000` | `4.1667` | `-25.0000` | **`-20.8333`** | NO | `5.3333` | `10.6667` | — |
| $H^3(-0.5)$ | `1.00` | `-1.0000` | `0.6667` | `-1.0000` | **`-0.3333`** | NO | `2.0833` | `4.1667` | — |
| $H^3(-1.0)$ | `0.01` | `-5.7692` | `22.1893` | `-576.9231` | **`-554.7337`** | NO | `17.6139` | `35.2278` | — |
| $H^3(-1.0)$ | `0.10` | `-4.2857` | `12.2449` | `-42.8571` | **`-30.6122`** | NO | `11.1582` | `22.3163` | — |
| $H^3(-1.0)$ | `1.00` | `-1.2000` | `0.9600` | `-1.2000` | **`-0.2400`** | NO | `2.4300` | `4.8600` | — |
| $H^3(-2.0)$ | `0.01` | `-11.1111` | `82.3045` | `-1111.1111` | **`-1028.8066`** | NO | `53.0134` | `106.0267` | — |
| $H^3(-2.0)$ | `0.10` | `-6.6667` | `29.6296` | `-66.6667` | **`-37.0370`** | NO | `22.2315` | `44.4630` | — |
| $H^3(-2.0)$ | `1.00` | `-1.3333` | `1.1852` | `-1.3333` | **`-0.1481`** | NO | `2.6759` | `5.3519` | — |
| $H^2(-1)\times\mathbb{R}$ | `0.01` | `-1.9608` | `3.8447` | `-196.0784` | **`-192.2338`** | NO | `4.6331` | `9.2662` | — |
| $H^2(-1)\times\mathbb{R}$ | `0.10` | `-1.6667` | `2.7778` | `-16.6667` | **`-13.8889`** | NO | `3.8056` | `7.6111` | — |
| $H^2(-1)\times\mathbb{R}$ | `1.00` | `-0.6667` | `0.4444` | `-0.6667` | **`-0.2222`** | NO | `1.6389` | `3.2778` | — |
| $S^3$ ($T=2.0$) | `0.01` | `0.7538` | `0.3788` | `75.3769` | **`75.7557`** | YES | `0.1856` | `0.3712` | `0.0000e+00` |
| $S^3$ ($T=2.0$) | `0.10` | `0.7895` | `0.4155` | `7.8947` | **`8.3102`** | YES | `0.1683` | `0.3366` | `0.0000e+00` |
| $S^3$ ($T=2.0$) | `1.00` | `1.5000` | `1.5000` | `1.5000` | **`3.0000`** | YES | `0.0000` | `0.0000` | `0.0000e+00` |

**Key Audit Observation:** On every negative-curvature model, $\partial_t R > 0$ yet $R/t \ll -\partial_t R$, forcing $H(t) < 0$ everywhere and diverging to $-\infty$ as $t \to 0^+$. Conversely, Perelman's $\mathcal{W}$-entropy integrand is a pure Frobenius square $\left|\mathrm{Ric} + \nabla^2 f - \frac{1}{2\tau} g\right|^2 \ge 0$, remaining strictly non-negative on both hyperbolic and spherical geometries and vanishing identically only on gradient shrinking Ricci solitons at the matched scale $\tau = T - t$.

---

## 4. Non-Duplicate Dead-End

- **`[DEAD-END | Regularity-MatrixHarnackNegativeCurv]`** Assuming Hamilton's matrix/trace Harnack inequality $H(t) = \partial_t R + R/t \ge 0$ (or its vector-field generalization $M_{ij} \ge 0$) can be invoked directly inside the `S1 ↔ S3` regularity sub-spine (`R35`) on regions with *any* negative sectional curvature—simply because $\partial_t R > 0$ holds on expanding Einstein/product models—fails quantitatively: on hyperbolic 3-space $H^3(-c)$ ($R(t) = -6/(4t+1/c)$) we get $H(t) = -6c/[t(4ct+1)^2] < 0$ (e.g., `-1028.8066` at $c=2, t=0.01$; `-554.7337` at $c=1, t=0.01$; `-288.3506` at $c=0.5, t=0.01$), and on the product $H^2(-1)\times\mathbb{R}$ ($R(t) = -2/(2t+1)$) we get $H(t) = -2/[t(2t+1)^2] < 0$ (`-192.2338` at $t=0.01$), even though $\partial_t R > 0$ in every row. Hamilton's Harnack branch in `R35` must stay strictly gated behind $\mathrm{Rm} \ge 0$ (from `R7` / ancient Hamilton–Ivey limits), while sign-free regularity must route through Perelman's $\mathcal{W}$-entropy / conjugate-heat Harnack ($\square^* u = 0$).

---

## 5. Verification Boundary
UNVERIFIED / GAPS: This is a read-only Path B audit report; `PoincareRegularityHarnackBridgeR35.lean` has not yet been written or compiled under Lean 4.36.0 (`lake build` / CI), and no files inside `/working_dir/c_4ac66b4f1f5d38d6/` were modified. All numerical values were verified via Python (SymPy/NumPy) in `/working_dir/c_8c820c742c9997dc`.
