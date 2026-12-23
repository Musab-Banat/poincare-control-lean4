import PoincareSurgeryBudgetBridgeR29
import PoincareFoundationWiringBridgeR38

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareModernDebatesBridgeR40.lean — Brick R40 (33rd brick, Modern Debates Bridge)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 2 local imports only, zero Mathlib4)
-- Scope: Formalizes Debates #3, #4, and #5 from mathlib4_gaps_and_debates_r39.md and
--   unites them with PoincareControlR29 and PoincareControlR38 (transitive 32/32 modules).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR40

/-- 1. Debate #3 (Colding–Minicozzi vs. Perelman extinction gap): by induction on `k : Nat`,
    a faster per-step width drop (`-4 * d` vs. `-2 * d`) accumulates at least a `2 * d * k`
    lead over the slower decay under the same inter-surgery growth sequence `g`. -/
theorem cm_vs_perelman_extinction_gap
    (W_cm W_p g : Nat → Int) (d : Int)
    (h0 : W_cm 0 ≤ W_p 0)
    (hcm : ∀ j, W_cm (j + 1) ≤ W_cm j + g j - 4 * d)
    (hp : ∀ j, W_p j + g j - 2 * d ≤ W_p (j + 1)) :
    ∀ k : Nat, W_cm k + 2 * d * (k : Int) ≤ W_p k := by
  intro k
  induction k with
  | zero =>
    have hmul0 : 2 * d * ((0 : Nat) : Int) = 0 := Int.mul_zero (2 * d)
    rw [hmul0, Int.add_zero]
    exact h0
  | succ k ih =>
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hmul : 2 * d * ((k + 1 : Nat) : Int) = 2 * d * (k : Int) + 2 * d := by
      rw [hcast, Int.mul_add, Int.mul_one]
    have hstep_cm := hcm k
    have hstep_p := hp k
    omega

/-- 2. Debate #4 (Zhang uniform Sobolev noncollapsing vs. surgery budget): unites
    `PoincareControlR29.s4_to_s2_reduced_vol_envelope` with a surgery-independent
    uniform noncollapsing floor `kappa_unif * r3 ≤ vol` and nonnegative cumulative
    degradation `0 ≤ Nmax * eps`. -/
theorem zhang_uniform_noncollapsing_dominates_budget
    {c0 hmin Vn n Vmax Nmax V0 Vk eps budget kappa0 kappa_unif r3 vol : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin)))
    (heps : 0 ≤ eps)
    (hbudget : Nmax * eps ≤ budget)
    (hbound : Vk ≤ V0 + n * eps)
    (hUnif : kappa_unif * r3 ≤ vol)
    (hDegrade : 0 ≤ Nmax * eps) :
    Vk ≤ V0 + budget ∧ kappa_unif * r3 ≤ vol ∧ kappa0 - Nmax * eps ≤ kappa0 := by
  have hEnv :=
    PoincareControlR29.s4_to_s2_reduced_vol_envelope hc0 hhmin hVn htot hNmax heps hbudget hbound
  have hDeg : 0 ≤ Nmax * eps := hDegrade
  have hKappa : kappa0 - Nmax * eps ≤ kappa0 := by omega
  exact ⟨hEnv, hUnif, hKappa⟩

/-- 3. Debate #5 (singular-flow envelope stability): if a functional `W` is sandwiched
    between lower and upper bounds `L k ≤ W k ≤ U k` with envelope gap `U k - L k ≤ eta`
    and `L T ≤ 0`, then `W T ≤ eta`, and in the exact-envelope limit `eta = 0` we have
    `W T ≤ 0`. -/
theorem singular_flow_envelope_stability
    (L W U : Nat → Int) (eta : Int) (T : Nat)
    (hLW : ∀ k, L k ≤ W k)
    (hWU : ∀ k, W k ≤ U k)
    (hEnv : ∀ k, U k - L k ≤ eta)
    (hLT : L T ≤ 0) :
    L T ≤ W T ∧ W T ≤ eta ∧ (eta = 0 → W T ≤ 0) := by
  have h1 := hLW T
  have h2 := hWU T
  have h3 := hEnv T
  have h4 := hLT
  have hWT : W T ≤ eta := by omega
  exact ⟨h1, hWT, fun heta => by omega⟩

/-- 4. Unified modern debates bridge wired directly to
    `PoincareControlR38.no_zeno_and_pinching_cone_convexity_bridge`, reaching all
    32/32 non-circular modules transitively. -/
theorem modern_debates_unified_with_r38_apex
    (W_cm W_p gGap : Nat → Int) (d : Int)
    (h0Gap : W_cm 0 ≤ W_p 0)
    (hcm : ∀ j, W_cm (j + 1) ≤ W_cm j + gGap j - 4 * d)
    (hp : ∀ j, W_p j + gGap j - 2 * d ≤ W_p (j + 1))
    {c0 hmin Vn n Vmax Nmax V0 Vk eps budget kappa0 kappa_unif r3 vol : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin)))
    (heps : 0 ≤ eps)
    (hbudget : Nmax * eps ≤ budget)
    (hbound : Vk ≤ V0 + n * eps)
    (hUnif : kappa_unif * r3 ≤ vol)
    (hDegrade : 0 ≤ Nmax * eps)
    (L Wenv U : Nat → Int) (eta : Int) (T : Nat)
    (hLW : ∀ k, L k ≤ Wenv k)
    (hWU : ∀ k, Wenv k ≤ U k)
    (hEnvGap : ∀ k, U k - L k ≤ eta)
    (hLT : L T ≤ 0)
    (N : Nat) (epsZeno Gtot : Int) (V gZeno : Nat → Int)
    (hVnonneg : 0 ≤ V N)
    (hGbound : PoincareControlR8.sumUpTo gZeno N ≤ Gtot)
    (hstep : ∀ j, V (j + 1) + epsZeno ≤ V j + gZeno j)
    (K : Nat) (delta : Int) (Wext : Nat → Int)
    (hdecay : ∀ j, Wext (j + 1) + delta ≤ Wext j)
    (hreach : Wext 0 ≤ (K : Int) * delta)
    (w1 w2 kPinch n1 n2 R1 R2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hpinch1 : kPinch * (-n1) ≤ R1)
    (hpinch2 : kPinch * (-n2) ≤ R2) :
    (∀ k : Nat, W_cm k + 2 * d * (k : Int) ≤ W_p k)
      ∧ (Vk ≤ V0 + budget ∧ kappa_unif * r3 ≤ vol ∧ kappa0 - Nmax * eps ≤ kappa0)
      ∧ (L T ≤ Wenv T ∧ Wenv T ≤ eta ∧ (eta = 0 → Wenv T ≤ 0))
      ∧ ((N : Int) * epsZeno ≤ V 0 + Gtot
          ∧ Wext K ≤ 0
          ∧ kPinch * (-(w1 * n1 + w2 * n2)) ≤ w1 * R1 + w2 * R2) := by
  have hd3 := cm_vs_perelman_extinction_gap W_cm W_p gGap d h0Gap hcm hp
  have hd4 :=
    zhang_uniform_noncollapsing_dominates_budget
      (kappa0 := kappa0) hc0 hhmin hVn htot hNmax heps hbudget hbound hUnif hDegrade
  have hd5 := singular_flow_envelope_stability L Wenv U eta T hLW hWU hEnvGap hLT
  have hr38 :=
    PoincareControlR38.no_zeno_and_pinching_cone_convexity_bridge
      N epsZeno Gtot V gZeno hVnonneg hGbound hstep
      K delta Wext hdecay hreach
      w1 w2 kPinch n1 n2 R1 R2 hw1 hw2 hpinch1 hpinch2
  exact ⟨hd3, hd4, hd5, hr38⟩

/-- Explicit tensor conversion bridging `PoincareControl.Sym3` (RicciBrick) and
    `PoincareControlR12.Sym3R12` (Perelman soliton cone) on the same tensor `T`. -/
def toSym3R12 (T : PoincareControl.Sym3) : PoincareControlR12.Sym3R12 :=
  { a := T.a, b := T.b, c := T.c, d := T.d, e := T.e, f := T.f }

/-- 5. Red-Team coupled identity: `fIntegrand (toSym3R12 T) = ricNormSq T` and both
    are nonnegative on the exact same symmetric 3x3 tensor `T`. -/
theorem sym3_to_sym3R12_ric_sq_and_fIntegrand (T : PoincareControl.Sym3) :
    PoincareControlR12.fIntegrand (toSym3R12 T) = PoincareControl.ricNormSq T
      ∧ 0 ≤ PoincareControl.ricNormSq T := by
  have heq : PoincareControlR12.fIntegrand (toSym3R12 T) = PoincareControl.ricNormSq T := rfl
  have hnn : 0 ≤ PoincareControlR12.fIntegrand (toSym3R12 T) :=
    PoincareControlR12.fIntegrand_nonneg (toSym3R12 T)
  rw [heq] at hnn
  exact ⟨heq, hnn⟩

end PoincareControlR40
