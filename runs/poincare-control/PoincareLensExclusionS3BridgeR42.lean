import PoincarePrimeExtinctionR15
import PoincareConnectedSumBridgeR27
import PoincareSurgeryCapTopologyBridgeR41

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareLensExclusionS3BridgeR42.lean — Brick R42 (35th brick, Lens Exclusion & S^3 Bridge)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 3 local imports only, zero Mathlib4)
-- Scope: Bridges discrete lens-space and S^2 x S^1 handle exclusion (R15, R27),
--   finite width extinction and non-circular S6 prime S^3 collapse (R15, R27),
--   covering-volume order-one rigidity for spherical quotients, and surgery-cap
--   invariance from PoincareControlR41 (transitive 34/34 modules).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR42

/-- 1. Unites R27 retraction-based lens and `S² × S¹` handle exclusion with R15
    prime-summand obstruction theorems for nontrivial quotients and handles. -/
theorem lens_and_handle_factors_excluded_from_simply_connected_sum
    {P : PoincareControlR5.SimpleGroup}
    (hP : PoincareControlR5.IsTrivialGroup P)
    (d : PoincareControlR5.ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount →
      Nonempty (PoincareControlR5.HasRetraction PoincareControlR5.ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (PoincareControlR5.HasRetraction (PoincareControlR5.ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0)
    (pQ : PoincareControlR15.PrimeSummand)
    (psQ : List PoincareControlR15.PrimeSummand)
    (hmemQ : pQ ∈ psQ)
    (hPiQ : 2 ≤ pQ.pi1Order)
    (pH : PoincareControlR15.PrimeSummand)
    (psH : List PoincareControlR15.PrimeSummand)
    (hmemH : pH ∈ psH)
    (hHH : pH.isHandle = true) :
    (∀ n, n ∈ d.sphericalOrders → ¬ (2 ≤ n) ∧ n ≠ 0)
      ∧ d.handleCount = 0
      ∧ ¬ PoincareControlR15.allSimplyConnected psQ
      ∧ ¬ PoincareControlR15.allSimplyConnected psH := by
  have hLens :=
    PoincareControlR27.no_lens_factor_when_pi1_trivial hP d hOrderGivesZMod hNoZero
  have hHandle :=
    PoincareControlR27.no_s2xs1_factor_when_pi1_trivial hP d hHandleGivesZ
  have hQuotBlock :=
    PoincareControlR15.nontrivial_quotient_blocks_simply_connected pQ psQ hmemQ hPiQ
  have hHandleBlock :=
    PoincareControlR15.handle_blocks_simply_connected pH psH hmemH hHH
  exact ⟨hLens, hHandle, hQuotBlock, hHandleBlock⟩

/-- 2. Unites R15 prime `S³` collapse and forced-width finite extinction with
    R27's non-circular Stage S6 summand collapse. -/
theorem finite_extinction_and_prime_s3_collapse
    {P : PoincareControlR5.SimpleGroup}
    (hP : PoincareControlR5.IsTrivialGroup P)
    (d : PoincareControlR5.ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount →
      Nonempty (PoincareControlR5.HasRetraction PoincareControlR5.ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (PoincareControlR5.HasRetraction (PoincareControlR5.ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0)
    (ps : List PoincareControlR15.PrimeSummand)
    (hSC : PoincareControlR15.allSimplyConnected ps)
    (W : Nat → Int) (g dStep : Int) (K : Nat)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - dStep)
    (hreach : W 0 ≤ (K : Int) * (dStep - g)) :
    (∀ p, p ∈ ps → PoincareControlR15.isS3 p = true)
      ∧ W K ≤ 0
      ∧ PoincareControlR5.allSummandsAreS3 d := by
  have hAllS3 := PoincareControlR15.all_simply_connected_all_S3 ps hSC
  have hExt := PoincareControlR15.forced_width_finite_extinction W g dStep K hstep hreach
  have hS6 :=
    PoincareControlR27.noncircular_s6_collapse hP d hHandleGivesZ hOrderGivesZMod hNoZero
  exact ⟨hAllS3, hExt, hS6⟩

/-- 3. Covering-volume rigidity for a spherical quotient `S³/Γ`: order 1 forces
    volume equality with `S³`, while order ≥ 2 forces at most half the volume. -/
theorem spherical_quotient_order_one_forces_s3
    (ord volS3 volQ : Int)
    (hvolQ : 0 < volQ)
    (hcover : volS3 = ord * volQ) :
    (ord = 1 → volQ = volS3) ∧ (2 ≤ ord → 2 * volQ ≤ volS3) := by
  constructor
  · intro h1
    rw [h1, Int.one_mul] at hcover
    exact hcover.symm
  · intro h2
    have hmul : 2 * volQ ≤ ord * volQ :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hvolQ)
    rw [← hcover] at hmul
    exact hmul

/-- 4. Unified lens-exclusion bridge composing Theorems 1, 2, and 3 directly with
    `PoincareControlR41.handle_cut_and_simply_connected_preservation`, reaching
    all 34/34 non-circular modules transitively. -/
theorem lens_exclusion_unified_with_r41_apex
    {P : PoincareControlR5.SimpleGroup}
    (hP : PoincareControlR5.IsTrivialGroup P)
    (d : PoincareControlR5.ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount →
      Nonempty (PoincareControlR5.HasRetraction PoincareControlR5.ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (PoincareControlR5.HasRetraction (PoincareControlR5.ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0)
    (pQ : PoincareControlR15.PrimeSummand)
    (psQ : List PoincareControlR15.PrimeSummand)
    (hmemQ : pQ ∈ psQ)
    (hPiQ : 2 ≤ pQ.pi1Order)
    (pH : PoincareControlR15.PrimeSummand)
    (psH : List PoincareControlR15.PrimeSummand)
    (hmemH : pH ∈ psH)
    (hHH : pH.isHandle = true)
    (ps : List PoincareControlR15.PrimeSummand)
    (hSC : PoincareControlR15.allSimplyConnected ps)
    (W : Nat → Int) (g dStep : Int) (K : Nat)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - dStep)
    (hreach : W 0 ≤ (K : Int) * (dStep - g))
    (ord volS3 volQ : Int)
    (hvolQ : 0 < volQ)
    (hcover : volS3 = ord * volQ)
    (ops : List PoincareControlR13.SurgeryOp)
    (s : PoincareControlR13.SurgeryState)
    (hpi1 : s.badPi1 = 0)
    (hhandles : s.handles = 0)
    (Lneck rCut : Int) (hLneck : 1 ≤ Lneck) (hrCut : 1 ≤ rCut) :
    ((∀ n, n ∈ d.sphericalOrders → ¬ (2 ≤ n) ∧ n ≠ 0)
        ∧ d.handleCount = 0
        ∧ ¬ PoincareControlR15.allSimplyConnected psQ
        ∧ ¬ PoincareControlR15.allSimplyConnected psH)
      ∧ ((∀ p, p ∈ ps → PoincareControlR15.isS3 p = true)
          ∧ W K ≤ 0
          ∧ PoincareControlR5.allSummandsAreS3 d)
      ∧ ((ord = 1 → volQ = volS3) ∧ (2 ≤ ord → 2 * volQ ≤ volS3))
      ∧ ((PoincareControlR13.applyOps ops s).badPi1 = 0
          ∧ (PoincareControlR13.applyOps ops s).handles = 0
          ∧ 16 ≤ PoincareControlR13.neckVolRemoved Lneck rCut) := by
  have ht1 :=
    lens_and_handle_factors_excluded_from_simply_connected_sum
      hP d hHandleGivesZ hOrderGivesZMod hNoZero pQ psQ hmemQ hPiQ pH psH hmemH hHH
  have ht2 :=
    finite_extinction_and_prime_s3_collapse
      hP d hHandleGivesZ hOrderGivesZMod hNoZero ps hSC W g dStep K hstep hreach
  have ht3 :=
    spherical_quotient_order_one_forces_s3 ord volS3 volQ hvolQ hcover
  have hr41 :=
    PoincareControlR41.handle_cut_and_simply_connected_preservation
      ops s hpi1 hhandles Lneck rCut hLneck hrCut
  exact ⟨ht1, ht2, ht3, hr41⟩

end PoincareControlR42

#print axioms PoincareControlR42.lens_and_handle_factors_excluded_from_simply_connected_sum
#print axioms PoincareControlR42.finite_extinction_and_prime_s3_collapse
#print axioms PoincareControlR42.spherical_quotient_order_one_forces_s3
#print axioms PoincareControlR42.lens_exclusion_unified_with_r41_apex
