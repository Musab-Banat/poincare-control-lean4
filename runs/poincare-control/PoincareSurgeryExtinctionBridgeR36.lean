import PoincareSurgeryNeckR13
import PoincarePrimeExtinctionR15
import PoincareScalarMinSurgeryR19
import PoincareExtinctionBoundsR21

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareSurgeryExtinctionBridgeR36.lean — Brick R36 (Quadruple Bridge: R13 + R15 + R19 + R21)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 4 local imports only, zero Mathlib4)
-- Stages covered: S4 (surgery neck & scalar-min bounds) → S5 (prime decomposition & finite extinction).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR36

/-- 1. Chains the discrete ε-neck excised volume lower bound (R13) directly as the
    positivity/nonnegativity witness into R19's strict volume drop, volume upper-bound
    preservation, and normalized volume strict drop across surgery. -/
theorem neck_surgery_strict_vol_drop_and_bound
    {v0 v1 L r B S : Int}
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hstep : v1 ≤ v0 - PoincareControlR13.neckVolRemoved L r)
    (hb : v0 ≤ B)
    (hS : 0 < S) :
    16 ≤ PoincareControlR13.neckVolRemoved L r
      ∧ v0 - PoincareControlR13.neckVolRemoved L r < v0
      ∧ v1 ≤ B
      ∧ (v0 - PoincareControlR13.neckVolRemoved L r) * S < v0 * S := by
  have h16 : 16 ≤ PoincareControlR13.neckVolRemoved L r :=
    PoincareControlR13.neckVolRemoved_pos L r hL hr
  have hpos : 0 < PoincareControlR13.neckVolRemoved L r := by omega
  have hnn : 0 ≤ PoincareControlR13.neckVolRemoved L r :=
    Int.le_of_lt hpos
  have hdrop : v0 - PoincareControlR13.neckVolRemoved L r < v0 :=
    PoincareControlR19.vol_drop_across_surgery v0 (PoincareControlR13.neckVolRemoved L r) hpos
  have hbound : v1 ≤ B :=
    PoincareControlR19.vol_upper_bound_preserved_by_surgery
      v0 v1 (PoincareControlR13.neckVolRemoved L r) B hnn hstep hb
  have hnorm : (v0 - PoincareControlR13.neckVolRemoved L r) * S < v0 * S :=
    PoincareControlR19.normalized_vol_surgery_strict_drop
      v0 (PoincareControlR13.neckVolRemoved L r) S hS hpos
  exact ⟨h16, hdrop, hbound, hnorm⟩

/-- 2. Combines cap-gluing pinching preservation (R13), nonnegativity of the post-surgery
    minimum scalar curvature (R19), and finite-time forced width extinction (R15),
    sharing the cap curvature lower bound `rcap` across R13 and R19. -/
theorem surgery_preserves_pinching_scalar_and_width_extinction
    {w1 w2 k n nc R rmin rcap g d : Int}
    {W : Nat → Int} {K : Nat}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hk : 0 ≤ k) (hnc : 0 ≤ nc)
    (hrmin : 0 ≤ rmin) (hrcap : 0 ≤ rcap)
    (hpinch : k * (-n) ≤ R)
    (hstep : ∀ j, W (j + 1) ≤ W j + g - d)
    (hreach : W 0 ≤ (K : Int) * (d - g)) :
    k * (-(w1 * n + w2 * nc)) ≤ w1 * R + w2 * rcap
      ∧ 0 ≤ PoincareControlR19.surgeryMin rmin rcap
      ∧ W K ≤ 0 := by
  have hp := PoincareControlR13.cap_glue_preserves_pinching
    w1 w2 k n nc R rcap hw1 hw2 hk hnc hrcap hpinch
  have hmin := PoincareControlR19.surgeryMin_nonneg_of_nonneg rmin rcap hrmin hrcap
  have hext := PoincareControlR15.forced_width_finite_extinction W g d K hstep hreach
  exact ⟨hp, hmin, hext⟩

/-- 3. Combines forced width strict drop (R15) with the sharper-rate extinction barrier
    comparison and earlier-extinction consequence (R21). -/
theorem width_strict_drop_and_sharper_extinction_barrier
    (u v : Nat → Int) {g b1 b2 : Int} (T : Nat)
    (hgb2 : g < b2)
    (hb : b1 ≤ b2)
    (h0 : u 0 ≤ v 0)
    (hu : ∀ k, u (k + 1) ≤ u k - b2 + g)
    (hv : ∀ k, v k - b1 + g ≤ v (k + 1))
    (hT : v T ≤ 0) :
    (∀ k, u (k + 1) < u k)
      ∧ (∀ k, u k ≤ v k)
      ∧ u T ≤ 0 := by
  have hstep_u : ∀ k, u (k + 1) ≤ u k + g - b2 := fun k => by
    have h := hu k
    omega
  have hdrop : ∀ k, u (k + 1) < u k := fun k =>
    PoincareControlR15.forced_width_strict_drop u g b2 hgb2 hstep_u k
  have huv : ∀ k, u k ≤ v k :=
    PoincareControlR21.extinction_barrier_comparison u v (fun _ => g) hb h0 hu hv
  have hearly : u T ≤ 0 :=
    PoincareControlR21.sharper_rate_earlier_extinction u v huv T hT
  exact ⟨hdrop, huv, hearly⟩

/-- 4. Quadruple cross-module spine uniting S4 surgery topology and neck volume drop
    (R13 → R19), minimum scalar curvature preservation across surgery (R19), finite-time
    forced width extinction (R15), and nontriviality of `π₃` from positive initial sweepout
    width `W 0` (R21). -/
theorem s4_to_s5_surgery_extinction_engine
    (ops : List PoincareControlR13.SurgeryOp)
    (s : PoincareControlR13.SurgeryState)
    (W : Nat → Int)
    {v L r rmin rcap g d : Int}
    {K : Nat}
    {pi3_trivial : Prop}
    (hpi1 : s.badPi1 = 0)
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrmin : rmin ≤ rcap)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - d)
    (hreach : W 0 ≤ (K : Int) * (d - g))
    (htriv : pi3_trivial → W 0 = 0)
    (hpos : 0 < W 0) :
    (PoincareControlR13.applyOps ops s).badPi1 = 0
      ∧ v - PoincareControlR13.neckVolRemoved L r < v
      ∧ rmin ≤ PoincareControlR19.surgeryMin rmin rcap
      ∧ W K ≤ 0
      ∧ ¬ pi3_trivial := by
  have hsc := PoincareControlR13.applyOps_preserves_simply_connected ops s hpi1
  have h16 := PoincareControlR13.neckVolRemoved_pos L r hL hr
  have hpos_drop : 0 < PoincareControlR13.neckVolRemoved L r := by omega
  have hdrop := PoincareControlR19.vol_drop_across_surgery v (PoincareControlR13.neckVolRemoved L r) hpos_drop
  have hmin := PoincareControlR19.surgeryMin_ge_rmin rmin rcap hrmin
  have hext := PoincareControlR15.forced_width_finite_extinction W g d K hstep hreach
  have hpi3 := PoincareControlR21.sweepout_pos_requires_nontrivial_pi3 htriv hpos
  exact ⟨hsc, hdrop, hmin, hext, hpi3⟩

end PoincareControlR36

#print axioms PoincareControlR36.neck_surgery_strict_vol_drop_and_bound
#print axioms PoincareControlR36.surgery_preserves_pinching_scalar_and_width_extinction
#print axioms PoincareControlR36.width_strict_drop_and_sharper_extinction_barrier
#print axioms PoincareControlR36.s4_to_s5_surgery_extinction_engine
