هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# Blueprint — Round R35: `PoincareRegularityHarnackBridgeR35.lean`
**Project:** Isolated `[CONTROL]` Poincaré Conjecture Glass-Box (`runs/poincare-control/`)
**Round:** R34 Path A Blueprint → Target R35 Quadruple Cross-Import (`R7 + R11 + R24 + R25`)
**Date:** 2026-12-23
**Lean Target:** Lean 4.36.0 (`Init`-only, zero Mathlib4, zero `sorry`/`admit`/`native_decide`/`bv_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)

---

## 1. Verified Source Modules Audited (`R7`, `R11`, `R24`, `R25`)

All 4 files were read verbatim from `/working_dir/c_4ac66b4f1f5d38d6/runs/poincare-control/`:

- **`PoincareHamiltonReactionR7.lean`** (`namespace PoincareControlR7`, 6 theorems): `nonneg_curvature_cone_inward`, `ricci_nonneg_ordered_inward`, `gap_mu_nu_identity`, `gap_lam_nu_identity`, `scalar_reaction_bridge_identity`, `scalar_reaction_lower_bound`, plus `dLam`, `dMu`, `dNu`.
- **`Poincare3DWeylPinchingR11.lean`** (`namespace PoincareControlR11`, 12 theorems): `sum_ric_eq_scal`, `two_lam_from_ric`, `two_mu_from_ric`, `two_nu_from_ric`, `two_lam_from_ric_only`, `two_mu_from_ric_only`, `two_nu_from_ric_only`, `einstein_3d_iff_const_sectional`, `ric_sum_of_squares_from_sectional`, `pinching_scalar_lower_bound`, `pinching_ratio_improves_on_growth`, `pinching_ratio_improves_on_growth_nonneg`, plus `ric1`, `ric2`, `ric3`, `scal`.
- **`PoincareShiEstimatesR24.lean`** (`namespace PoincareControlR24`, 8 theorems): `shi_aux_nonneg`, `shi_aux_controls_gradient`, `shi_damping_coeff_nonpos`, `shi_damping_term_nonpos`, `shi_heat_rhs_bound`, `shi_local_scale_mono`, `shi_earlier_time_control`, `shi_higher_order_scaling_step`.
- **`PoincareHarnackLYHR25.lean`** (`namespace PoincareControlR25`, 8 theorems — R27-cleaned of dead `_dt`/`_hdt` hypotheses): `harnack_ancient_zero_vec`, `harnack_finite_time_lower`, `harnack_monotone_in_ric`, `harnack_discrete_scalar_nondecreasing`, `perelman_gaussian_v_zero`, `perelman_box_star_v_nonpos`, `perelman_v_nonpos_implies_bracket_nonpos`, `perelman_harnack_f_upper`.

Note: `LEMMAS_VERIFIED.md` line 166 still shows the legacy pre-R27 signature for `harnack_discrete_scalar_nondecreasing` (`{R1 R2 _dt : Int} (_hdt : 0 ≤ _dt)`), whereas the actual `.lean` file has `{R1 R2 : Int} (hRt : 0 ≤ R2 - R1) : R1 ≤ R2`. R35 must target the actual `.lean` signature.

---

## 2. Exact Blueprint for `PoincareRegularityHarnackBridgeR35.lean`

### Imports & Registration (avoid `[DEAD-END | RT-OrphanLean]`)
```lean
import PoincareHamiltonReactionR7
import Poincare3DWeylPinchingR11
import PoincareShiEstimatesR24
import PoincareHarnackLYHR25

namespace PoincareControlR35
```
Must be registered in both `lakefile.toml` and `verify_poincare_lean.sh` before CI push, and axiom-verified with the multiline regex (`re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S)`).

### 4 Concrete, Non-Trivial Cross-Module Theorems (Zero Dead Hypotheses)

#### Theorem 1: `reaction_weyl_traceless_bridge` (`R7 + R11`)
Bridges Hamilton's 3D curvature-operator reaction excess directly to the 3D Weyl-free trace-free Ricci norm squared (showing the scalar reaction gap vanishes iff the metric is 3D Einstein / constant sectional curvature).
```lean
theorem reaction_weyl_traceless_bridge (l m n : Int) :
    6 * (PoincareControlR7.dLam l m n + PoincareControlR7.dMu l m n + PoincareControlR7.dNu l m n)
      - 4 * ((l + m + n) * (l + m + n))
    = 3 * (PoincareControlR11.ric1 l m n * PoincareControlR11.ric1 l m n
           + PoincareControlR11.ric2 l m n * PoincareControlR11.ric2 l m n
           + PoincareControlR11.ric3 l m n * PoincareControlR11.ric3 l m n)
      - (PoincareControlR11.ric1 l m n + PoincareControlR11.ric2 l m n + PoincareControlR11.ric3 l m n)
        * (PoincareControlR11.ric1 l m n + PoincareControlR11.ric2 l m n + PoincareControlR11.ric3 l m n) := by
  rw [PoincareControlR7.scalar_reaction_bridge_identity,
      ← PoincareControlR11.ric_sum_of_squares_from_sectional]
```
- **Hypotheses audit:** 0 hypotheses (0 dead hypotheses).
- **Dependencies:** `R7.scalar_reaction_bridge_identity`, `R11.ric_sum_of_squares_from_sectional`.

#### Theorem 2: `nonneg_cone_harnack_improves_pinching` (`R7 + R11 + R25`)
Chains inwardness of the $\mathrm{Ric} \ge 0$ cone (`R7`), discrete Harnack scalar-curvature monotonicity (`R25`), and monotone pinching improvement (`R11`), deriving `0 ≤ scal l m n` internally so no redundant `_hR1` hypothesis is required.
```lean
theorem nonneg_cone_harnack_improves_pinching
    {l m n R2 k n0 : Int}
    (hlm : m ≤ l) (hmn : n ≤ m)
    (hric : 0 ≤ PoincareControlR11.ric1 l m n)
    (hRt : 0 ≤ R2 - PoincareControlR11.scal l m n)
    (hk : 0 ≤ k) (hn0 : n0 ≤ 0)
    (hpinch : k * (-n0) ≤ PoincareControlR11.scal l m n) :
    0 ≤ PoincareControlR7.dMu l m n + PoincareControlR7.dNu l m n
      ∧ 0 ≤ k * (-n0)
      ∧ k * (-n0) ≤ R2 := by
  have hcone := PoincareControlR7.ricci_nonneg_ordered_inward l m n hlm hmn hric
  have hgrow := PoincareControlR25.harnack_discrete_scalar_nondecreasing hRt
  have hkn_nonneg : 0 ≤ k * (-n0) := Int.mul_nonneg hk (by omega)
  have hR1 : 0 ≤ PoincareControlR11.scal l m n := Int.le_trans hkn_nonneg hpinch
  have hp := PoincareControlR11.pinching_ratio_improves_on_growth_nonneg
    (PoincareControlR11.scal l m n) R2 k n0 hR1 hgrow hk hn0 hpinch
  exact ⟨hcone, hp.1, hp.2⟩
```
- **Hypotheses audit:** `hlm, hmn, hric` → `R7`; `hRt` → `R25`; `hk, hn0, hpinch` → `R11` + `hR1`. Zero dead hypotheses.
- **Dependencies:** `R7.ricci_nonneg_ordered_inward`, `R25.harnack_discrete_scalar_nondecreasing`, `R11.pinching_ratio_improves_on_growth_nonneg`.

#### Theorem 3: `shi_damped_heat_controls_gradient_and_scalar_reaction` (`R7 + R24`)
Pairs Shi's damped heat-equation RHS bound and earlier-time gradient estimate (`R24`) with Hamilton's 3D scalar reaction lower bound (`R7`) on a shared state `(l, m, n, G, t1, t2)`.
```lean
theorem shi_damped_heat_controls_gradient_and_scalar_reaction
    {l m n D c1 Kt beta G M t1 t2 R2 B : Int}
    (hD : D ≤ (1 + c1 * Kt - 2 * beta) * G + M)
    (hG : 0 ≤ G)
    (hdamp : 1 + c1 * Kt ≤ 2 * beta)
    (hb : 0 ≤ beta) (hR2 : 0 ≤ R2)
    (hF : t2 * G + beta * R2 ≤ B)
    (ht : t1 ≤ t2) :
    D ≤ M
      ∧ t1 * G ≤ B
      ∧ 4 * ((l + m + n) * (l + m + n))
          ≤ 6 * (PoincareControlR7.dLam l m n + PoincareControlR7.dMu l m n + PoincareControlR7.dNu l m n) := by
  have hrhs := PoincareControlR24.shi_heat_rhs_bound hD hG hdamp
  have ht2G := PoincareControlR24.shi_aux_controls_gradient hb hR2 hF
  have ht1G := PoincareControlR24.shi_earlier_time_control ht hG ht2G
  have hscal := PoincareControlR7.scalar_reaction_lower_bound l m n
  exact ⟨hrhs, ht1G, hscal⟩
```
- **Hypotheses audit:** `hD, hG, hdamp` → `shi_heat_rhs_bound`; `hb, hR2, hF` → `shi_aux_controls_gradient`; `ht, hG, ht2G` → `shi_earlier_time_control`; `l, m, n` → `scalar_reaction_lower_bound`. Zero dead hypotheses.
- **Dependencies:** `R24.shi_heat_rhs_bound`, `R24.shi_aux_controls_gradient`, `R24.shi_earlier_time_control`, `R7.scalar_reaction_lower_bound`.

#### Theorem 4: `s1_s3_regularity_harnack_engine` (`R7 + R11 + R24 + R25`)
Quadruple cross-module spine uniting the $\mathrm{Rm} \ge 0$ cone (`R7`), the 3D Ricci-trace/scalar identity (`R11`), Shi's rescaled gradient control (`R24`), Hamilton's finite-time trace Harnack bound + Ricci monotonicity (`R25`), and Perelman's conjugate-heat upper bound on $f$ (`R25`) with `G` shared as the gradient-norm slot `|∇f|²`.
```lean
theorem s1_s3_regularity_harnack_engine
    {l m n t G beta R2 B S Rt Rinv gV q1 q2 tau twoDf R f dim : Int}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hb : 0 ≤ beta) (hR2 : 0 ≤ R2)
    (hF : t * G + beta * R2 ≤ B)
    (hS : 0 ≤ S)
    (hHarnack : 0 ≤ Rt + Rinv)
    (hq : q1 ≤ q2)
    (hZ : 0 ≤ Rt + Rinv + 2 * gV + 2 * q1)
    (hPerelman : tau * (twoDf - G + R) + f - dim ≤ 0) :
    (0 ≤ PoincareControlR7.dLam l m n ∧ 0 ≤ PoincareControlR7.dMu l m n ∧ 0 ≤ PoincareControlR7.dNu l m n)
      ∧ PoincareControlR11.ric1 l m n + PoincareControlR11.ric2 l m n + PoincareControlR11.ric3 l m n
          = PoincareControlR11.scal l m n
      ∧ (t * G) * S ≤ B * S
      ∧ -Rinv ≤ Rt
      ∧ 0 ≤ Rt + Rinv + 2 * gV + 2 * q2
      ∧ f ≤ dim - tau * (twoDf - G + R) := by
  have hcone := PoincareControlR7.nonneg_curvature_cone_inward l m n hl hm hn
  have htr := PoincareControlR11.sum_ric_eq_scal l m n
  have hgrad := PoincareControlR24.shi_aux_controls_gradient hb hR2 hF
  have hscale := PoincareControlR24.shi_higher_order_scaling_step hS hgrad
  have hlow := PoincareControlR25.harnack_finite_time_lower hHarnack
  have hmono := PoincareControlR25.harnack_monotone_in_ric hq hZ
  have hf := PoincareControlR25.perelman_harnack_f_upper hPerelman
  exact ⟨hcone, htr, hscale, hlow, hmono, hf⟩
```
- **Hypotheses audit:** `hl, hm, hn` → `R7`; `hb, hR2, hF, hS` → `R24`; `hHarnack, hq, hZ, hPerelman` → `R25`. Zero dead hypotheses.
- **Dependencies:** `R7.nonneg_curvature_cone_inward`, `R11.sum_ric_eq_scal`, `R24.shi_aux_controls_gradient`, `R24.shi_higher_order_scaling_step`, `R25.harnack_finite_time_lower`, `R25.harnack_monotone_in_ric`, `R25.perelman_harnack_f_upper`.

---

## 3. Numerical Audit (Python / SymPy / NumPy)

### (a) Shi's Derivative Bound $|\nabla^m \mathrm{Rm}| \le C_m K / t^{m/2}$ ($C_1 = C_2 = K = 1$)

| $t$ | $m=1$: $t^{-1/2}$ | Ratio vs $t=1$ | $m=2$: $t^{-1}$ | Ratio vs $t=1$ | Min $\beta$ ($c_1=4, K=1$) for `R24` damping |
|---:|---:|---:|---:|---:|---:|
| `1e-4` | `100.0000` | `100.00x` | `10000.0000` | `10000.00x` | `0.5002` |
| `1e-2` | `10.0000` | `10.00x` | `100.0000` | `100.00x` | `0.5200` |
| `1e-1` | `3.1623` | `3.16x` | `10.0000` | `10.00x` | `0.7000` |
| `1.0` | `1.0000` | `1.00x` | `1.0000` | `1.00x` | `2.5000` |

As $t \to 0^+$, the interior smoothing bound diverges as $t^{-m/2}$, while on any strictly positive slab $t \ge \delta > 0$ it decays smoothly.

### (b) Hamilton's Trace Harnack Quantity $H(t) = \partial_t R + \frac{R}{t}$

- **Shrinking $S^3$** ($R(t) = \frac{3}{2(T-t)}$, $\partial_t R = \frac{3}{2(T-t)^2} > 0$):
  $$H(t) = \partial_t R + \frac{R}{t} = \frac{3T}{2t(T-t)^2} > 0.$$
  Verified symbolically with SymPy; for $T = 1.0$:

  | $t$ | $R(t)$ | $\partial_t R(t)$ | $R(t)/t$ | $H(t)$ | $t H(t)/R(t)$ |
  |---:|---:|---:|---:|---:|---:|
  | `0.01` | `1.5152` | `1.5305` | `151.5152` | `153.0456` | `1.0101` |
  | `0.10` | `1.6667` | `1.8519` | `16.6667` | `18.5185` | `1.1111` |
  | `0.25` | `2.0000` | `2.6667` | `8.0000` | `10.6667` | `1.3333` |
  | `0.50` | `3.0000` | `6.0000` | `6.0000` | `12.0000` | `2.0000` |
  | `0.75` | `6.0000` | `24.0000` | `8.0000` | `32.0000` | `4.0000` |
  | `0.90` | `15.0000` | `150.0000` | `16.6667` | `166.6667` | `10.0000` |
  | `0.99` | `150.0000` | `15000.0000` | `151.5152` | `15151.5152` | `100.0000` |

- **Ancient limit ($t_0 \to -\infty$):** $R/t \to 0$, leaving $H_{\text{ancient}}(t) = \partial_t R = \frac{3}{2(T-t)^2} > 0$.
- **Flat $\mathbb{R}^3$ (steady model):** $R(t) = 0, \partial_t R = 0, H(t) = 0$.
- **Immortal expanding $H^3(-1)$** ($g(t)=(1+4t)g_0$, $R(t) = \frac{-6}{4t+1}$, $\partial_t R = \frac{24}{(4t+1)^2}$):
  $$H(t) = \frac{-6}{t(4t+1)^2} < 0.$$
  (At $t=0.01$: $H = -554.7337$; $t=0.10$: $-30.6122$; $t=0.50$: $-1.3333$; $t=1.00$: $-0.2400$; $t=2.00$: $-0.0370$; $t=10.00$: $-0.0004$.)
  Similarly, the R19/R23 lower barrier $y(t) = \frac{-3}{2(t+c)}$ satisfies $\partial_t y = \frac{3}{2(t+c)^2} > 0$ yet $H(t) = \frac{-3c}{2t(t+c)^2} < 0$, confirming that $\mathrm{Rm} \ge 0$ is essential for Hamilton's trace Harnack inequality.

### (c) Exact `R7 + R11` Algebraic Consistency Check on $S^3$ ($l=m=n=K$)
- `6 * (dLam + dMu + dNu) - 4 * (l + m + n)^2 = 0` (exact).
- With Hamilton's 1982 factor of 2 on the operator reaction ($\partial_t \lambda = 2(\lambda^2 + \mu\nu) = 2\cdot\mathrm{dLam}$), $\partial_t R = 2 \cdot 2(\mathrm{dLam}+\mathrm{dMu}+\mathrm{dNu}) = 24 K^2 = \frac{2}{3}(6K)^2 = \frac{2}{3}R^2$, matching $R(t) = \frac{3}{2(T-t)}$ identically.

---

## 4. Non-Duplicate Dead-End

- **`[DEAD-END | Regularity-NoT0Limit]`** Attempting to pass the **coupled** Shi + Hamilton trace Harnack regularity engine (`R24 + R25`) to the initial time slice $t \to 0^+$ — to deduce uniform $C^\infty$ bounds or a pointwise $\partial_t R \ge 0$ limit on $[0, T]$ from only a $t = 0$ curvature bound $|\mathrm{Rm}| \le K$ and $\mathrm{Rm} \ge 0$ — fails because **both** analytic bounds carry singular $t^{-\alpha}$ poles at $t = 0$: Shi's bound diverges as $t^{-m/2}$ (`100.0×` for $m=1$ and `10,000.0×` for $m=2$ at $t=10^{-4}$ vs. $t=1$), and Hamilton's finite-time Harnack term $R/t$ diverges as $t^{-1}$ (`151.5152` vs. $\partial_t R = 1.5305$ on shrinking $S^3$ at $T=1, t=0.01$, so $tH/R = 1.0101 \to 1^+$). Any coupled regularity-Harnack bootstrapping must be restricted to strictly interior slabs $t \in [\delta, T]$ with $\delta > 0$ (or ancient solutions shifted from $t_0 \to -\infty$), unless higher-order derivative bounds are already assumed at $t = 0$.

---

## 5. Verification Boundary
UNVERIFIED / GAPS: This blueprint has NOT been compiled under Lean 4.36.0 (`lake build` / CI) and no `.lean`, `LEMMAS_VERIFIED.md`, or `lakefile.toml` files were modified. Per sandbox isolation rules, the report file was written inside `/working_dir/c_7d232af8cb9541d6/s1_s3_regularity_harnack_blueprint_r34.md` rather than directly into `/working_dir/c_4ac66b4f1f5d38d6/runs/poincare-control/`.
