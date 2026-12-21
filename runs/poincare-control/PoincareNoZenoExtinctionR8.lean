/-
  [CONTROL] PoincareNoZenoExtinctionR8.lean (R8 Stage S4 No-Zeno Surgery Bound & S5 Extinction)
  Honesty Gate: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  Target: Pure Lean 4.36.0 (Core `Init` only — zero Mathlib4, zero custom axioms,
          strictly standard axioms {propext, Classical.choice, Quot.sound}).
  Contents:
    1. `volume_drop_with_growth_induction`: tracks V(k) + k·ε ≤ V(0) + ∑_{j<k} g(j)
       across surgeries with per-surgery volume quantum ε > 0 and inter-surgery growth g(j).
    2. `no_zeno_with_inter_surgery_growth`: proves N·ε ≤ V(0) + G_tot whenever V(N) ≥ 0
       and total inter-surgery volume growth ≤ G_tot (ruling out Zeno surgery accumulation).
    3. `colding_minicozzi_width_decay`: proves W(k) + k·δ ≤ W(0) under uniform width decay δ > 0.
    4. `colding_minicozzi_finite_extinction`: proves W(K) ≤ 0 for any K with W(0) ≤ K·δ,
       and specifically W(W0_bound) ≤ 0 whenever δ ≥ 1 and W(0) ≤ W0_bound.
-/

namespace PoincareControlR8

/-- Cumulative inter-surgery volume growth ∑_{j=0}^{k-1} g(j). -/
def sumUpTo (g : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumUpTo g k + g k

private theorem nat_succ_mul (k : Nat) (x : Int) :
    ((k + 1 : Nat) : Int) * x = (k : Int) * x + x := by
  have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [hcast, Int.add_mul, Int.one_mul]

/-- Inductive volume accounting across k surgeries with per-surgery volume drop ≥ ε
    and inter-surgery volume growth ≤ g(j). -/
theorem volume_drop_with_growth_induction (eps : Int) (V g : Nat → Int)
    (hstep : ∀ j, V (j + 1) + eps ≤ V j + g j) :
    ∀ k : Nat, V k + (k : Int) * eps ≤ V 0 + sumUpTo g k := by
  intro k
  induction k with
  | zero =>
    unfold sumUpTo
    have h0 : ((0 : Nat) : Int) * eps = 0 := by
      change (0 : Int) * eps = 0
      exact Int.zero_mul eps
    omega
  | succ k ih =>
    unfold sumUpTo
    have hs := hstep k
    have hm := nat_succ_mul k eps
    omega

/-- Stage S4 No-Zeno Surgery Finiteness Bound:
    Even with bounded inter-surgery volume growth (∑ g(j) ≤ G_tot), each surgery
    removing volume ≥ ε forces N · ε ≤ V(0) + G_tot. -/
theorem no_zeno_with_inter_surgery_growth (N : Nat) (eps Gtot : Int) (V g : Nat → Int)
    (hVnonneg : 0 ≤ V N)
    (hGbound : sumUpTo g N ≤ Gtot)
    (hstep : ∀ j, V (j + 1) + eps ≤ V j + g j) :
    (N : Int) * eps ≤ V 0 + Gtot := by
  have hind := volume_drop_with_growth_induction eps V g hstep N
  omega

/-- Stage S5 Discrete Colding–Minicozzi Width Decay:
    If W(j + 1) + δ ≤ W(j) at every step, then W(k) + k · δ ≤ W(0). -/
theorem colding_minicozzi_width_decay (delta : Int) (W : Nat → Int)
    (hdecay : ∀ j, W (j + 1) + delta ≤ W j) :
    ∀ k : Nat, W k + (k : Int) * delta ≤ W 0 := by
  intro k
  induction k with
  | zero =>
    have h0 : ((0 : Nat) : Int) * delta = 0 := by
      change (0 : Int) * delta = 0
      exact Int.zero_mul delta
    omega
  | succ k ih =>
    have hs := hdecay k
    have hm := nat_succ_mul k delta
    omega

/-- Finite-step extinction threshold: once K · δ ≥ W(0), width must satisfy W(K) ≤ 0. -/
theorem colding_minicozzi_finite_extinction (K : Nat) (delta : Int) (W : Nat → Int)
    (hdecay : ∀ j, W (j + 1) + delta ≤ W j)
    (hreach : W 0 ≤ (K : Int) * delta) :
    W K ≤ 0 := by
  have hd := colding_minicozzi_width_decay delta W hdecay K
  omega

/-- Explicit finite extinction witness when δ ≥ 1 and W(0) ≤ B (for B : Nat):
    extinction occurs by step B (W B ≤ 0). -/
theorem colding_minicozzi_extinction_by_bound (B : Nat) (delta : Int) (W : Nat → Int)
    (hdelta : 1 ≤ delta)
    (hW0 : W 0 ≤ (B : Int))
    (hdecay : ∀ j, W (j + 1) + delta ≤ W j) :
    W B ≤ 0 := by
  have hBnonneg : 0 ≤ (B : Int) := by omega
  have hdiff : 0 ≤ delta - 1 := by omega
  have hprod : 0 ≤ (B : Int) * (delta - 1) := Int.mul_nonneg hBnonneg hdiff
  have hexp : (B : Int) * (delta - 1) = (B : Int) * delta - (B : Int) * 1 :=
    Int.mul_sub (B : Int) delta 1
  have hone : (B : Int) * 1 = (B : Int) := Int.mul_one (B : Int)
  have hreach : W 0 ≤ (B : Int) * delta := by omega
  exact colding_minicozzi_finite_extinction B delta W hdecay hreach

end PoincareControlR8
