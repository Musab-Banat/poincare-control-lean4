/-
  هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  [CONTROL] PoincarePrimeExtinctionR15.lean — Round R15 (Path B, 11th standalone brick)
  Project: [CONTROL] Poincaré Conjecture Glass-Box (`runs/poincare-control/`)
  Target: Lean 4.36.0, pure `Init`-only (zero Mathlib4, zero `sorry`,
  zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom axioms).
  Axiom target: subset of {propext, Classical.choice, Quot.sound}.
-/

namespace PoincareControlR15

/-! ## 1. Discrete Kneser–Milnor Prime Decomposition Collapse -/

structure PrimeSummand where
  isHandle : Bool
  pi1Order : Nat

def isS3 (p : PrimeSummand) : Bool :=
  (!p.isHandle) && (p.pi1Order == 1)

def allSimplyConnected (ps : List PrimeSummand) : Prop :=
  ∀ p, p ∈ ps → p.isHandle = false ∧ p.pi1Order = 1

theorem prime_simply_connected_is_S3
    (p : PrimeSummand) (hH : p.isHandle = false) (hPi : p.pi1Order = 1) :
    isS3 p = true := by
  simp [isS3, hH, hPi]

theorem all_simply_connected_all_S3
    (ps : List PrimeSummand) (h : allSimplyConnected ps) :
    ∀ p, p ∈ ps → isS3 p = true := by
  intro p hmem
  have hp := h p hmem
  exact prime_simply_connected_is_S3 p hp.1 hp.2

theorem handle_blocks_simply_connected
    (p : PrimeSummand) (ps : List PrimeSummand)
    (hmem : p ∈ ps) (hH : p.isHandle = true) :
    ¬ allSimplyConnected ps := by
  intro h
  have hp := h p hmem
  rw [hH] at hp
  cases hp.1

theorem nontrivial_quotient_blocks_simply_connected
    (p : PrimeSummand) (ps : List PrimeSummand)
    (hmem : p ∈ ps) (hPi : 2 ≤ p.pi1Order) :
    ¬ allSimplyConnected ps := by
  intro h
  have hp := h p hmem
  have hEq : p.pi1Order = 1 := hp.2
  omega

theorem append_simply_connected
    (ps1 ps2 : List PrimeSummand)
    (h1 : allSimplyConnected ps1) (h2 : allSimplyConnected ps2) :
    allSimplyConnected (ps1 ++ ps2) := by
  intro p hmem
  rw [List.mem_append] at hmem
  cases hmem with
  | inl hm1 => exact h1 p hm1
  | inr hm2 => exact h2 p hm2

/-! ## 2. Discrete Forced Width Decay & Finite Extinction -/

theorem forced_width_decay
    (W : Nat → Int) (g d : Int)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - d) :
    ∀ k, W k + (k : Int) * (d - g) ≤ W 0 := by
  intro k
  induction k with
  | zero =>
    simp
  | succ n ih =>
    have hs := hstep n
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem forced_width_finite_extinction
    (W : Nat → Int) (g d : Int) (K : Nat)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - d)
    (hreach : W 0 ≤ (K : Int) * (d - g)) :
    W K ≤ 0 := by
  have hdec := forced_width_decay W g d hstep K
  omega

theorem forced_width_strict_drop
    (W : Nat → Int) (g d : Int)
    (hgd : g < d)
    (hstep : ∀ k, W (k + 1) ≤ W k + g - d)
    (k : Nat) :
    W (k + 1) < W k := by
  have hs := hstep k
  omega

end PoincareControlR15
