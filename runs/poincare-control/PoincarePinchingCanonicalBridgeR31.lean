/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincarePinchingCanonicalBridgeR31.lean — Brick R31 (1st triple cross-import bridge)
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init + 3 local bricks only, zero Mathlib4)
-/

import PoincareHamiltonIveyR23
import PoincareKappaSolutionR16
import PoincareCanonicalNbhdR17

namespace PoincareControlR31

open PoincareControlR23 PoincareControlR16 PoincareControlR17

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x :=
  if hx : 0 ≤ x then
    Int.mul_nonneg hx hx
  else by
    have hnx : 0 ≤ -x := by omega
    have hsq : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg x x] at hsq
    exact hsq

theorem pinching_forces_rotSym_pos_scalar_and_nonneg_ric
    {X L ks kr : Int}
    (hX : 0 < X)
    (hL : 0 < L)
    (hP : X * L ≤ scal (rotSymModel ks kr))
    (hks : 0 ≤ ks)
    (hkr : 0 ≤ kr) :
    0 < scal (rotSymModel ks kr) ∧
      0 ≤ ric1 (rotSymModel ks kr) ∧
      0 ≤ ric2 (rotSymModel ks kr) ∧
      0 ≤ ric3 (rotSymModel ks kr) ∧
      scal (rotSymModel ks kr) * scal (rotSymModel ks kr) ≤ 3 * ricNormSq (rotSymModel ks kr) := by
  have hR : 0 < scal (rotSymModel ks kr) := pinching_forces_scalar_pos hX hL hP
  have hric : 0 ≤ ric1 (rotSymModel ks kr) ∧ 0 ≤ ric2 (rotSymModel ks kr) ∧
      0 ≤ ric3 (rotSymModel ks kr) :=
    rotSym_nonneg_curvature_gives_nonneg_ric ks kr hks hkr
  have hgap :
      3 * ricNormSq (rotSymModel ks kr) - scal (rotSymModel ks kr) * scal (rotSymModel ks kr) =
        2 * (ks - kr) * (ks - kr) :=
    rotSym_traceless_gap ks kr
  have hsq : 0 ≤ (ks - kr) * (ks - kr) := int_mul_self_nonneg (ks - kr)
  have h2sq : 0 ≤ 2 * (ks - kr) * (ks - kr) := by
    rw [Int.mul_assoc 2 (ks - kr) (ks - kr)]
    exact Int.mul_nonneg (by omega : (0 : Int) ≤ 2) hsq
  have hein :
      scal (rotSymModel ks kr) * scal (rotSymModel ks kr) ≤ 3 * ricNormSq (rotSymModel ks kr) := by
    omega
  exact ⟨hR, hric.1, hric.2.1, hric.2.2, hein⟩

theorem blowup_pinching_implies_scaled_grad_and_dt_bounds
    {X K L R s C g dtR : Int}
    (hX : 0 < X)
    (hKL : K ≤ L)
    (hP : X * L ≤ R)
    (hg : g * g ≤ C * (R * R * R))
    (hdt : dtR ≤ C * (R * R)) :
    K * X ≤ R ∧
      (s * s * s * g) * (s * s * s * g) ≤ C * ((s * s * R) * (s * s * R) * (s * s * R)) ∧
      s * s * s * s * dtR ≤ C * ((s * s * R) * (s * s * R)) :=
  ⟨pinching_blowup_vanishing hX hKL hP,
   grad_bound_scale_invariant s C g R hg,
   dt_bound_scale_invariant s C dtR R hdt⟩

theorem pinched_cylinder_neck_strictly_non_einstein_and_harnack
    {X L K u u0 d : Int}
    (hX : 0 < X)
    (hL : 0 < L)
    (hP : X * L ≤ scal (cylinderModel K))
    (hu : 0 ≤ u)
    (hu0 : 0 ≤ u0)
    (hlo : u0 - u ≤ d)
    (hhi : u - u0 ≤ d)
    (hd : 2 * d ≤ u0) :
    0 < K ∧
      scal (cylinderModel K) * scal (cylinderModel K) < 3 * ricNormSq (cylinderModel K) ∧
      u0 * u0 ≤ 4 * (u * u) ∧
      4 * (u * u) ≤ 9 * (u0 * u0) := by
  have hR : 0 < scal (cylinderModel K) := pinching_forces_scalar_pos hX hL hP
  have hcs : scal (cylinderModel K) = 2 * K := cylinder_scal K
  have hKpos : 0 < K := by omega
  have hKne : K ≠ 0 := by omega
  have hstrict :
      scal (cylinderModel K) * scal (cylinderModel K) < 3 * ricNormSq (cylinderModel K) :=
    cylinder_strictly_non_einstein K hKne
  have hlip : u0 ≤ 2 * u ∧ 2 * u ≤ 3 * u0 :=
    inv_sqrt_from_lipschitz u u0 d hlo hhi hd
  have hharnack : u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0) :=
    inv_sqrt_two_sided_harnack u u0 hu hu0 hlip.1 hlip.2
  exact ⟨hKpos, hstrict, hharnack.1, hharnack.2⟩

theorem s1_to_s3_canonical_nbhd_pinching_bridge
    {l m n X L R Rcap s r : Int}
    (hnm : n ≤ m)
    (hml : m ≤ l)
    (hR : 0 < 2 * (l + m + n))
    (hP : X * L ≤ R)
    (hcap : 0 ≤ Rcap) :
    0 < l ∧
      X * L ≤ R + Rcap ∧
      (s * s * R) * (r * r) = R * ((s * r) * (s * r)) :=
  ⟨three_dim_pinching_implies_lambda_pos hnm hml hR,
   pinching_preserves_under_nonneg_cap hP hcap,
   neck_radius_scale_invariant s R r⟩

end PoincareControlR31

#print axioms PoincareControlR31.pinching_forces_rotSym_pos_scalar_and_nonneg_ric
#print axioms PoincareControlR31.blowup_pinching_implies_scaled_grad_and_dt_bounds
#print axioms PoincareControlR31.pinched_cylinder_neck_strictly_non_einstein_and_harnack
#print axioms PoincareControlR31.s1_to_s3_canonical_nbhd_pinching_bridge
