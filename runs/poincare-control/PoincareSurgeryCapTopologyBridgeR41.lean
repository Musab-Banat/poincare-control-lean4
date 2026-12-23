import PoincareSurgeryNeckR13
import PoincareCanonicalNbhdR17
import PoincareModernDebatesBridgeR40

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareSurgeryCapTopologyBridgeR41.lean — Brick R41 (34th brick, Surgery-Cap Topology Bridge)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 3 local imports only, zero Mathlib4)
-- Scope: Bridges discrete 3D S^2-surgery Euler-characteristic conservation, cap-gluing
--   pinching preservation, simple-connectedness and zero-handle preservation, positive
--   neck volume removal, and scale-invariant Harnack/gradient bounds from R13 and R17
--   with PoincareControlR40.singular_flow_envelope_stability (transitive 33/33 modules).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR41

/-- 1. Discrete 3D S^2-surgery Euler-characteristic conservation (cutting along S^2
    with chi(S^2) = 2 and gluing two B^3 caps with chi(B^3) = 1), cap-gluing linear
    curvature pinching preservation (R13), and neck radius scale invariance (R17). -/
theorem neck_cap_euler_and_pinching_stability
    (chi_before chi_after : Int)
    (hchi : chi_after = chi_before - 2 + 2 * 1)
    (w1 w2 k n nc R Rc : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hk : 0 ≤ k) (hnc : 0 ≤ nc) (hRc : 0 ≤ Rc)
    (hpinch : k * (-n) ≤ R)
    (scale r : Int) :
    chi_after = chi_before
      ∧ k * (-(w1 * n + w2 * nc)) ≤ w1 * R + w2 * Rc
      ∧ (scale * scale * R) * (r * r) = R * ((scale * r) * (scale * r)) := by
  have hchi_eq : chi_after = chi_before := by
    rw [hchi]
    omega
  have hcap :=
    PoincareControlR13.cap_glue_preserves_pinching w1 w2 k n nc R Rc hw1 hw2 hk hnc hRc hpinch
  have hscale := PoincareControlR17.neck_radius_scale_invariant scale R r
  exact ⟨hchi_eq, hcap, hscale⟩

/-- 2. A finite sequence of discrete 3D S^2-surgery operations on a simply connected,
    zero-handle state preserves both invariants, while every excised epsilon-neck with
    positive length and radius parameters removes at least 16 discrete volume units. -/
theorem handle_cut_and_simply_connected_preservation
    (ops : List PoincareControlR13.SurgeryOp)
    (s : PoincareControlR13.SurgeryState)
    (hpi1 : s.badPi1 = 0)
    (hhandles : s.handles = 0)
    (L r : Int) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (PoincareControlR13.applyOps ops s).badPi1 = 0
      ∧ (PoincareControlR13.applyOps ops s).handles = 0
      ∧ 16 ≤ PoincareControlR13.neckVolRemoved L r := by
  have h1 := PoincareControlR13.applyOps_preserves_simply_connected ops s hpi1
  have h2 := PoincareControlR13.applyOps_preserves_zero_handles ops s hhandles
  have h3 := PoincareControlR13.neckVolRemoved_pos L r hL hr
  exact ⟨h1, h2, h3⟩

/-- 3. Two-sided squared Harnack comparison combined with scale invariance of the
    curvature gradient bound on an epsilon-neck / canonical neighborhood (R17). -/
theorem neck_vs_cap_scale_invariant_harnack_guard
    (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (hlo : u0 ≤ 2 * u) (hhi : 2 * u ≤ 3 * u0)
    (scale C g R : Int)
    (hgrad : g * g ≤ C * (R * R * R)) :
    (u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0))
      ∧ (scale * scale * scale * g) * (scale * scale * scale * g) ≤
          C * ((scale * scale * R) * (scale * scale * R) * (scale * scale * R)) := by
  have hharnack := PoincareControlR17.inv_sqrt_two_sided_harnack u u0 hu hu0 hlo hhi
  have hscale_grad := PoincareControlR17.grad_bound_scale_invariant scale C g R hgrad
  exact ⟨hharnack, hscale_grad⟩

/-- 4. Unified surgery-cap topology bridge composing Theorems 1, 2, and 3 directly with
    PoincareControlR40.singular_flow_envelope_stability, reaching all 33/33
    non-circular modules transitively. -/
theorem surgery_cap_topology_unified_with_r40_apex
    (chi_before chi_after : Int)
    (hchi : chi_after = chi_before - 2 + 2 * 1)
    (w1 w2 k n nc R Rc : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hk : 0 ≤ k) (hnc : 0 ≤ nc) (hRc : 0 ≤ Rc)
    (hpinch : k * (-n) ≤ R)
    (scale rNeck : Int)
    (ops : List PoincareControlR13.SurgeryOp)
    (s : PoincareControlR13.SurgeryState)
    (hpi1 : s.badPi1 = 0)
    (hhandles : s.handles = 0)
    (Lneck rCut : Int) (hLneck : 1 ≤ Lneck) (hrCut : 1 ≤ rCut)
    (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (hlo : u0 ≤ 2 * u) (hhi : 2 * u ≤ 3 * u0)
    (Cgrad gGrad : Int)
    (hgrad : gGrad * gGrad ≤ Cgrad * (R * R * R))
    (Lenv Wenv Uenv : Nat → Int) (eta : Int) (T : Nat)
    (hLW : ∀ j, Lenv j ≤ Wenv j)
    (hWU : ∀ j, Wenv j ≤ Uenv j)
    (hEnv : ∀ j, Uenv j - Lenv j ≤ eta)
    (hLT : Lenv T ≤ 0) :
    (chi_after = chi_before
      ∧ k * (-(w1 * n + w2 * nc)) ≤ w1 * R + w2 * Rc
      ∧ (scale * scale * R) * (rNeck * rNeck) = R * ((scale * rNeck) * (scale * rNeck)))
      ∧ ((PoincareControlR13.applyOps ops s).badPi1 = 0
          ∧ (PoincareControlR13.applyOps ops s).handles = 0
          ∧ 16 ≤ PoincareControlR13.neckVolRemoved Lneck rCut)
      ∧ ((u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0))
          ∧ (scale * scale * scale * gGrad) * (scale * scale * scale * gGrad) ≤
              Cgrad * ((scale * scale * R) * (scale * scale * R) * (scale * scale * R)))
      ∧ (Lenv T ≤ Wenv T ∧ Wenv T ≤ eta ∧ (eta = 0 → Wenv T ≤ 0)) := by
  have ht1 :=
    neck_cap_euler_and_pinching_stability
      chi_before chi_after hchi w1 w2 k n nc R Rc hw1 hw2 hk hnc hRc hpinch scale rNeck
  have ht2 :=
    handle_cut_and_simply_connected_preservation ops s hpi1 hhandles Lneck rCut hLneck hrCut
  have ht3 :=
    neck_vs_cap_scale_invariant_harnack_guard u u0 hu hu0 hlo hhi scale Cgrad gGrad R hgrad
  have hr40 :=
    PoincareControlR40.singular_flow_envelope_stability Lenv Wenv Uenv eta T hLW hWU hEnv hLT
  exact ⟨ht1, ht2, ht3, hr40⟩

end PoincareControlR41

#print axioms PoincareControlR41.neck_cap_euler_and_pinching_stability
#print axioms PoincareControlR41.handle_cut_and_simply_connected_preservation
#print axioms PoincareControlR41.neck_vs_cap_scale_invariant_harnack_guard
#print axioms PoincareControlR41.surgery_cap_topology_unified_with_r40_apex
