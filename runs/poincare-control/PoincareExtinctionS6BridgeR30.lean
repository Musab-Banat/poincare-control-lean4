/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareExtinctionS6BridgeR30.lean — Round R30 (25th brick, 3rd cross-module bridge)
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init + double cross-import)
Imports:
  - PoincareExtinctionBoundsR21
  - PoincareConnectedSumBridgeR27 (transitively importing PoincareS6FreeProductR5)
-/

import PoincareExtinctionBoundsR21
import PoincareConnectedSumBridgeR27

namespace PoincareControlR30

open PoincareControlR5 PoincareControlR21 PoincareControlR27

/-- Combines sweepout positivity (`π₃ ≠ 0`) with barrier comparison and finite
    extinction bound `u T ≤ 0` from `PoincareExtinctionBoundsR21`. -/
theorem extinction_implies_pi3_nontrivial_and_finite_bound
    {pi3_trivial : Prop} {W : Int}
    (htriv : pi3_trivial → W = 0)
    (hpos : 0 < W)
    (u v g : Nat → Int) {b1 b2 : Int}
    (hb : b1 ≤ b2)
    (h0 : u 0 ≤ v 0)
    (hu : ∀ k, u (k + 1) ≤ u k - b2 + g k)
    (hv : ∀ k, v k - b1 + g k ≤ v (k + 1))
    (T : Nat)
    (hT : v T ≤ 0) :
    ¬ pi3_trivial ∧ u T ≤ 0 := by
  have hpi3 : ¬ pi3_trivial :=
    sweepout_pos_requires_nontrivial_pi3 htriv hpos
  have huv : ∀ k, u k ≤ v k :=
    extinction_barrier_comparison u v g hb h0 hu hv
  have hExt : u T ≤ 0 :=
    sharper_rate_earlier_extinction u v huv T hT
  exact ⟨hpi3, hExt⟩

/-- Given finite extinction `u T ≤ 0` and a trivial fundamental group `P` with
    retractions for handles and spherical quotients of `d`, rules out both
    `S² × S¹` handles and lens-space factors. -/
theorem extinct_simply_connected_kills_handles_and_lenses
    (u : Nat → Int) (T : Nat) (hExt : u T ≤ 0)
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount → Nonempty (HasRetraction ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (HasRetraction (ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0) :
    u T ≤ 0 ∧ d.handleCount = 0 ∧
      (∀ n, n ∈ d.sphericalOrders → ¬ (2 ≤ n) ∧ n ≠ 0) :=
  ⟨hExt,
   no_s2xs1_factor_when_pi1_trivial hP d hHandleGivesZ,
   no_lens_factor_when_pi1_trivial hP d hOrderGivesZMod hNoZero⟩

/-- Full Stage S5 → S6 endgame bridge combining barrier-driven finite extinction
    with the non-circular `SimpleGroup` retraction collapse to `S³` summands. -/
theorem s5_to_s6_poincare_endgame_collapse
    (u v g : Nat → Int) {b1 b2 : Int}
    (hb : b1 ≤ b2)
    (h0 : u 0 ≤ v 0)
    (hu : ∀ k, u (k + 1) ≤ u k - b2 + g k)
    (hv : ∀ k, v k - b1 + g k ≤ v (k + 1))
    (T : Nat)
    (hT : v T ≤ 0)
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount → Nonempty (HasRetraction ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (HasRetraction (ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0) :
    u T ≤ 0 ∧ allSummandsAreS3 d := by
  have huv : ∀ k, u k ≤ v k :=
    extinction_barrier_comparison u v g hb h0 hu hv
  have hExt : u T ≤ 0 :=
    sharper_rate_earlier_extinction u v huv T hT
  have hS3 : allSummandsAreS3 d :=
    noncircular_s6_collapse hP d hHandleGivesZ hOrderGivesZMod hNoZero
  exact ⟨hExt, hS3⟩

/-- Combines the Colding–Minicozzi `4π`-rate quartic scaling bound (`T1 ≤ 16 * T2`)
    with the non-circular Stage S6 collapse to `S³` summands. -/
theorem colding_minicozzi_4pi_preserves_s6_collapse
    {x T1 T2 : Int}
    (h1 : T1 ≤ (2 * x) * (2 * x) * (2 * x) * (2 * x))
    (h2 : x * x * x * x ≤ T2)
    {P : SimpleGroup}
    (hP : IsTrivialGroup P)
    (d : ConnectedSumDecomp)
    (hHandleGivesZ : 0 < d.handleCount → Nonempty (HasRetraction ZGroup P))
    (hOrderGivesZMod : ∀ n, n ∈ d.sphericalOrders →
      ∀ (hn : 2 ≤ n), Nonempty (HasRetraction (ZModGroup n hn) P))
    (hNoZero : ∀ n, n ∈ d.sphericalOrders → n ≠ 0) :
    T1 ≤ 16 * T2 ∧ allSummandsAreS3 d :=
  ⟨double_rate_sixteen_bound h1 h2,
   noncircular_s6_collapse hP d hHandleGivesZ hOrderGivesZMod hNoZero⟩

end PoincareControlR30

#print axioms PoincareControlR30.extinction_implies_pi3_nontrivial_and_finite_bound
#print axioms PoincareControlR30.extinct_simply_connected_kills_handles_and_lenses
#print axioms PoincareControlR30.s5_to_s6_poincare_endgame_collapse
#print axioms PoincareControlR30.colding_minicozzi_4pi_preserves_s6_collapse
