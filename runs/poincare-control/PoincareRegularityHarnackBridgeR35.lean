import PoincareHamiltonReactionR7
import Poincare3DWeylPinchingR11
import PoincareShiEstimatesR24
import PoincareHarnackLYHR25

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareRegularityHarnackBridgeR35.lean — Brick R35 (Quadruple Bridge: R7 + R11 + R24 + R25)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 4 local imports only, zero Mathlib4)
-- Stages covered: S1–S3 regularity & Harnack cross-module bridge.
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.
-- Note: Uses post-R34 signature of `PoincareControlR11.pinching_ratio_improves_on_growth_nonneg`
--       (without the removed `hR1` hypothesis) and post-R27 signature of
--       `PoincareControlR25.harnack_discrete_scalar_nondecreasing` (without `_dt`/`_hdt`).

namespace PoincareControlR35

/-- 1. Bridges Hamilton's 3D curvature-operator reaction excess (R7) directly
    to the 3D Weyl-free trace-free Ricci norm squared (R11). -/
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

/-- 2. Chains inwardness of the Ric ≥ 0 cone (R7), discrete Harnack scalar-curvature
    monotonicity (R25), and monotone pinching improvement (R11, post-R34 signature
    without redundant `hR1`). -/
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
  have hp := PoincareControlR11.pinching_ratio_improves_on_growth_nonneg
    (PoincareControlR11.scal l m n) R2 k n0 hgrow hk hn0 hpinch
  exact ⟨hcone, hp.1, hp.2⟩

/-- 3. Pairs Shi's damped heat-equation RHS bound and earlier-time gradient estimate (R24)
    with Hamilton's 3D scalar reaction lower bound (R7) on shared state `(l, m, n, G, t1, t2)`. -/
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

/-- 4. Quadruple cross-module spine uniting the Rm ≥ 0 cone (R7), the 3D Ricci-trace/scalar
    identity (R11), Shi's rescaled gradient control (R24), Hamilton's finite-time trace
    Harnack bound + Ricci monotonicity (R25), and Perelman's conjugate-heat upper bound
    on `f` (R25) with `G` shared as the gradient-norm slot `|∇f|²`. -/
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

end PoincareControlR35

#print axioms PoincareControlR35.reaction_weyl_traceless_bridge
#print axioms PoincareControlR35.nonneg_cone_harnack_improves_pinching
#print axioms PoincareControlR35.shi_damped_heat_controls_gradient_and_scalar_reaction
#print axioms PoincareControlR35.s1_s3_regularity_harnack_engine
