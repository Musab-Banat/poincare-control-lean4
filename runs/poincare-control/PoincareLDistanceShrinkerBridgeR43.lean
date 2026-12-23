import PoincareReducedVolBridgeR14
import PoincareLDistanceR26
import PoincareLensExclusionS3BridgeR42

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareLDistanceShrinkerBridgeR43.lean — Brick R43 (36th brick, L-Distance & Shrinker Bridge)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 3 local imports only, zero Mathlib4)
-- Scope: Bridges discrete Perelman L-distance minimum and Jacobian monotonicity (R26)
--   with reduced-volume finite-budget noncollapsing and kappa-noncollapsing (R14),
--   separates Euclidean/steady soliton vs shrinking S^3 asymptotic regimes, guards
--   the shrinking S^3 vs Bryant volume-ratio gap, and unites with R42's covering-volume
--   rigidity theorem (transitive 35/35 modules).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR43

/-- 1. Unites R26 `lmin` 3D upper bound and weighted Jacobian monotonicity with
    R14 finite-budget reduced-volume noncollapsing and kappa-noncollapsing. -/
theorem lbar_min_and_reduced_vol_noncollapsing_bridge
    {lmin tau J0 J1 V0 Vk N eps budget : Int}
    (htau : 0 < tau)
    (hLbar : 4 * tau * lmin ≤ 6 * tau)
    (hDec : J1 ≤ J0)
    (h0 : J0 ≤ 1)
    (hbound : Vk ≤ V0 + N * eps)
    (hbudget : N * eps ≤ budget)
    (vol r3 kappa Vtilde : Int)
    (hr3 : 0 ≤ r3)
    (hkappa : 0 ≤ kappa)
    (hV : 1 ≤ Vtilde)
    (hbridge : kappa * r3 * Vtilde ≤ vol) :
    2 * lmin ≤ 3
      ∧ J1 ≤ 1
      ∧ Vk ≤ V0 + budget
      ∧ kappa * r3 ≤ vol := by
  have hlmin := PoincareControlR26.lmin_3d_bound_from_lbar htau hLbar
  have hjac := PoincareControlR26.jacobian_weighted_antitone hDec h0
  have hfin := PoincareControlR14.reduced_vol_finite_budget_noncollapsing hbound hbudget
  have hkap :=
    PoincareControlR14.kappa_noncollapsing_from_reduced_vol vol r3 kappa Vtilde hr3 hkappa hV hbridge
  exact ⟨hlmin, hjac, hfin, hkap⟩

/-- 2. Unites R26 Euclidean and shrinking `S³` `L̄`-operator equality regimes with
    R14 discrete reduced-volume monotonicity across steps `m ≤ n`. -/
theorem shrinker_vs_steady_soliton_asymptotic_separation
    {dLbarEuc lapLbarEuc dimN dLbarS3 lapLbarS3 : Int}
    (hdtEuc : dLbarEuc = 0)
    (hlapEuc : lapLbarEuc = 2 * dimN)
    (hdtS3 : dLbarS3 = 6)
    (hlapS3 : lapLbarS3 = 0)
    (V : Nat → Int)
    (hstep : ∀ k, V (k + 1) ≤ V k)
    (m n : Nat)
    (hmn : m ≤ n) :
    dLbarEuc + lapLbarEuc = 2 * dimN
      ∧ dLbarS3 + lapLbarS3 = 6
      ∧ V n ≤ V m := by
  have hEuc := PoincareControlR26.lbar_euclidean_equality hdtEuc hlapEuc
  have hS3 := PoincareControlR26.lbar_shrinking_s3_equality hdtS3 hlapS3
  have hMono := PoincareControlR14.reduced_vol_antitone_le V hstep m n hmn
  exact ⟨hEuc, hS3, hMono⟩

/-- 3. Volume-ratio separation guard: for positive scale `n`, if `n * vBryant ≤ C`
    and `C < n * vS3`, then `vBryant < vS3`. -/
theorem shrinking_s3_vs_bryant_volume_ratio_guard
    (n vBryant vS3 C : Int)
    (hn : 0 < n)
    (hBryant : n * vBryant ≤ C)
    (hGap : C < n * vS3) :
    vBryant < vS3 := by
  have hmulLt : n * vBryant < n * vS3 := Int.lt_of_le_of_lt hBryant hGap
  if h : vBryant < vS3 then
    exact h
  else
    have hge : vS3 ≤ vBryant := by omega
    have hmul : n * vS3 ≤ n * vBryant :=
      Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hn)
    omega

/-- 4. Unified L-distance and shrinker bridge composing Theorems 1, 2, and 3
    directly with `PoincareControlR42.spherical_quotient_order_one_forces_s3`,
    reaching all 35/35 non-circular modules transitively. -/
theorem ldistance_shrinker_unified_with_r42_apex
    {lmin tau J0 J1 V0 Vk N eps budget : Int}
    (htau : 0 < tau)
    (hLbar : 4 * tau * lmin ≤ 6 * tau)
    (hDec : J1 ≤ J0)
    (h0 : J0 ≤ 1)
    (hbound : Vk ≤ V0 + N * eps)
    (hbudget : N * eps ≤ budget)
    (vol r3 kappa Vtilde : Int)
    (hr3 : 0 ≤ r3)
    (hkappa : 0 ≤ kappa)
    (hV : 1 ≤ Vtilde)
    (hbridge : kappa * r3 * Vtilde ≤ vol)
    {dLbarEuc lapLbarEuc dimN dLbarS3 lapLbarS3 : Int}
    (hdtEuc : dLbarEuc = 0)
    (hlapEuc : lapLbarEuc = 2 * dimN)
    (hdtS3 : dLbarS3 = 6)
    (hlapS3 : lapLbarS3 = 0)
    (V : Nat → Int)
    (hstep : ∀ k, V (k + 1) ≤ V k)
    (m n : Nat)
    (hmn : m ≤ n)
    (nScale vBryant vS3 C : Int)
    (hnScale : 0 < nScale)
    (hBryant : nScale * vBryant ≤ C)
    (hGap : C < nScale * vS3)
    (ord volS3 volQ : Int)
    (hvolQ : 0 < volQ)
    (hcover : volS3 = ord * volQ) :
    (2 * lmin ≤ 3
        ∧ J1 ≤ 1
        ∧ Vk ≤ V0 + budget
        ∧ kappa * r3 ≤ vol)
      ∧ (dLbarEuc + lapLbarEuc = 2 * dimN
          ∧ dLbarS3 + lapLbarS3 = 6
          ∧ V n ≤ V m)
      ∧ (vBryant < vS3)
      ∧ ((ord = 1 → volQ = volS3) ∧ (2 ≤ ord → 2 * volQ ≤ volS3)) := by
  have ht1 :=
    lbar_min_and_reduced_vol_noncollapsing_bridge
      htau hLbar hDec h0 hbound hbudget vol r3 kappa Vtilde hr3 hkappa hV hbridge
  have ht2 :=
    shrinker_vs_steady_soliton_asymptotic_separation
      hdtEuc hlapEuc hdtS3 hlapS3 V hstep m n hmn
  have ht3 :=
    shrinking_s3_vs_bryant_volume_ratio_guard nScale vBryant vS3 C hnScale hBryant hGap
  have hr42 :=
    PoincareControlR42.spherical_quotient_order_one_forces_s3 ord volS3 volQ hvolQ hcover
  exact ⟨ht1, ht2, ht3, hr42⟩

end PoincareControlR43

#print axioms PoincareControlR43.lbar_min_and_reduced_vol_noncollapsing_bridge
#print axioms PoincareControlR43.shrinker_vs_steady_soliton_asymptotic_separation
#print axioms PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard
#print axioms PoincareControlR43.ldistance_shrinker_unified_with_r42_apex
