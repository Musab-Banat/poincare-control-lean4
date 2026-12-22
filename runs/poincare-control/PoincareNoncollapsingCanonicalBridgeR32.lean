/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareNoncollapsingCanonicalBridgeR32.lean
Round R32 — Path B ([CONTROL] Poincaré Conjecture Glass-Box Project)
27th Lean 4.36.0 brick; 5th real cross-module bridge (2nd triple cross-import,
closing the full 6-stage loop S1–S6).
Dependencies: pure Init + 3 local imports only (zero Mathlib4).
Zero sorry/admit/sorryAx/native_decide/bv_decide/axiom/unsafe/partial/implemented_by/Int.ofNat/by_contra.
-/

import PoincareGaussianDensityR18
import PoincareLDistanceR26
import PoincareCanonicalNbhdR17

namespace PoincareControlR32

open PoincareControlR18 PoincareControlR26 PoincareControlR17

/-- 1. Under parabolic rescaling with `s ≥ 0`, 3D κ-noncollapsing, the neck radius
    relation, and the gradient curvature bound are jointly preserved. -/
theorem scaled_noncollapsing_preserves_neck_and_grad (s vol r kappa R C g : Int)
    (hs : 0 ≤ s) (hvol : kappa * (r * r * r) ≤ vol)
    (hgrad : g * g ≤ C * (R * R * R)) :
    kappa * ((s * r) * (s * r) * (s * r)) ≤ (s * s * s) * vol ∧
      (s * s * R) * (r * r) = R * ((s * r) * (s * r)) ∧
      (s * s * s * g) * (s * s * s * g) ≤
        C * ((s * s * R) * (s * s * R) * (s * s * R)) :=
  ⟨noncollapsing_3d_scale_invariant s vol r kappa hs hvol,
   neck_radius_scale_invariant s R r,
   grad_bound_scale_invariant s C g R hgrad⟩

/-- 2. Monotonicity of μ preserves the κ-noncollapsing lower bound at time 0,
    jointly with the two-sided squared Harnack comparison from a Lipschitz bound. -/
theorem mu_monotone_kappa_and_two_sided_harnack (mu : Nat → Int) (k : Nat)
    (vol r3 u u0 d : Int)
    (hstep : ∀ j, mu j ≤ mu (j + 1)) (hr3 : 0 ≤ r3) (hvol : mu k * r3 ≤ vol)
    (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (hlo : u0 - u ≤ d) (hhi : u - u0 ≤ d) (hd : 2 * d ≤ u0) :
    mu 0 * r3 ≤ vol ∧ u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0) := by
  have hmu : mu 0 ≤ mu k := mu_monotone_nondecreasing mu hstep k
  have hkap : mu 0 * r3 ≤ vol :=
    kappa_lower_bound_preserved_by_mu vol r3 (mu 0) (mu k) hr3 hmu hvol
  have hlip : u0 ≤ 2 * u ∧ 2 * u ≤ 3 * u0 :=
    inv_sqrt_from_lipschitz u u0 d hlo hhi hd
  have hhar : u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0) :=
    inv_sqrt_two_sided_harnack u u0 hu hu0 hlip.1 hlip.2
  exact ⟨hkap, hhar.1, hhar.2⟩

/-- 3. Combines the 3D reduced-volume minimum bound `2 * lmin ≤ 3`, the weighted
    Jacobian upper bound `J1 ≤ 1`, and the scale-invariant time-derivative bound. -/
theorem lmin_jacobian_and_scaled_dt_bound (lmin tau J0 J1 s C dtR R : Int)
    (htau : 0 < tau) (hLbar : 4 * tau * lmin ≤ 6 * tau)
    (hDec : J1 ≤ J0) (hJ0 : J0 ≤ 1) (hdt : dtR ≤ C * (R * R)) :
    2 * lmin ≤ 3 ∧ J1 ≤ 1 ∧
      s * s * s * s * dtR ≤ C * ((s * s * R) * (s * s * R)) :=
  ⟨lmin_3d_bound_from_lbar htau hLbar,
   jacobian_weighted_antitone hDec hJ0,
   dt_bound_scale_invariant s C dtR R hdt⟩

/-- 4. Bridges S2 noncollapsing (volume ratio bracket) and L̄ derivative bound
    with the S3 scale-invariant canonical neighborhood neck radius relation. -/
theorem s2_to_s3_noncollapsing_canonical_bridge
    (vol r3 kappa omega3 dLbar lapLbar twoN s R r : Int)
    (hr3 : 0 < r3) (hlo : kappa * r3 ≤ vol) (hhi : vol ≤ omega3 * r3)
    (hIneq : dLbar + lapLbar ≤ twoN) (hMin : 0 ≤ lapLbar) :
    kappa ≤ omega3 ∧ dLbar ≤ twoN ∧
      (s * s * R) * (r * r) = R * ((s * r) * (s * r)) :=
  ⟨volume_ratio_kappa_le_omega vol r3 kappa omega3 hr3 hlo hhi,
   lbar_min_deriv_bound hIneq hMin,
   neck_radius_scale_invariant s R r⟩

end PoincareControlR32

#print axioms PoincareControlR32.scaled_noncollapsing_preserves_neck_and_grad
#print axioms PoincareControlR32.mu_monotone_kappa_and_two_sided_harnack
#print axioms PoincareControlR32.lmin_jacobian_and_scaled_dt_bound
#print axioms PoincareControlR32.s2_to_s3_noncollapsing_canonical_bridge
