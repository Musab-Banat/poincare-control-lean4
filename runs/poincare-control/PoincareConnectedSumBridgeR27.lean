/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareConnectedSumBridgeR27.lean — Round R27-hygiene-and-bridge
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init + real cross-import of PoincareS6FreeProductR5)
Purpose:
  Breaks the 0-cross-import isolation and avoids the circular definitional
  identity `pi1Trivial = isS3` in R22 by actually importing `PoincareS6FreeProductR5`
  and deriving factor triviality and summand collapse from genuine `SimpleGroup`
  retractions.
-/

import PoincareS6FreeProductR5

namespace PoincareControlR27

open PoincareControlR5

/-- Every group factor that retracts from a trivial free product `P` must be trivial. -/
theorem free_product_retraction_kills_factors
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (factors : List SimpleGroup)
    (hRetr : ∀ G, G ∈ factors → Nonempty (HasRetraction G P)) :
    ∀ G, G ∈ factors → IsTrivialGroup G := by
  intro G hG
  have ⟨hR⟩ := hRetr G hG
  exact trivial_of_retraction_from_trivial hP hR

/-- Rules out any `S² × S¹` summand (`π₁ ≅ ℤ`) via real retraction into trivial `P`. -/
theorem no_s2xs1_factor_when_pi1_trivial
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount → Nonempty (HasRetraction ZGroup P)) :
    d.handleCount = 0 := by
  if h : d.handleCount = 0 then
    exact h
  else
    have hpos : 0 < d.handleCount := by omega
    exact False.elim (no_retraction_Z_from_trivial hP (hHandleGivesZ hpos))

/-- Rules out any lens-space / spherical quotient summand (`|Γ| ≥ 2`) via `ZModGroup`. -/
theorem no_lens_factor_when_pi1_trivial
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (HasRetraction (ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0) :
    ∀ n, n ∈ d.sphericalOrders → ¬ (2 ≤ n) ∧ n ≠ 0 := by
  intro n hn
  refine ⟨?_, hNoZero n hn⟩
  intro hge2
  exact no_retraction_ZMod_from_trivial n hge2 hP (hOrderGivesZMod n hn hge2)

/-- Non-circular Stage S6 collapse combining `no_retraction_Z_from_trivial`,
    `no_retraction_ZMod_from_trivial`, and `poincare_s6_summand_collapse`. -/
theorem noncircular_s6_collapse
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount → Nonempty (HasRetraction ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (HasRetraction (ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0) :
    allSummandsAreS3 d :=
  poincare_s6_summand_collapse d
    (no_s2xs1_factor_when_pi1_trivial hP d hHandleGivesZ)
    (no_lens_factor_when_pi1_trivial hP d hOrderGivesZMod hNoZero)

end PoincareControlR27
