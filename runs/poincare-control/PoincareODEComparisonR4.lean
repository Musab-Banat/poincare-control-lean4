/-
  [CONTROL] PoincareODEComparisonR4.lean (R4 Discrete Hamilton Scalar Curvature ODE Brick)
  Honesty Gate: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  Target: Pure Lean 4.36.0 (Core `Init` only — zero Mathlib4, zero custom axioms,
          strictly standard axioms {propext, Classical.choice, Quot.sound}).
  Contents:
    Discrete Euler comparison & invariance lemmas for Hamilton's 3D scalar curvature
    evolution inequality ∂_t R ≥ ΔR + (2/3) R² (cleared of denominators via step h = p/q):
      1. `hamilton_step_monotone`: 3q R_{k+1} ≥ 3q R_k + 2p R_k²  ⇒  R_k ≤ R_{k+1} (for all R_k ∈ ℤ)
      2. `hamilton_lower_bound_preserved`: R_0 ≥ c  ⇒  ∀ k, R_k ≥ c (preserves positivity & negative barriers)
      3. `hamilton_discrete_comparison`: 0 ≤ y_0 ≤ R_0 and y satisfies exact Riccati step ⇒ ∀ k, 0 ≤ y_k ≤ R_k
      4. `hamilton_unit_step_unbounded`: for p = q = 1, R_0 ≥ 2 ⇒ ∀ k, R_k ≥ R_0 + 2*k (finite-step threshold crossing)
-/

namespace PoincareControlR4

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx => exact Int.mul_nonneg hx hx
  | inr hx =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem le_of_pos_mul_le (k a b : Int) (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Int.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · omega
    · have hlt : 0 < a - b := by omega
      have hpos : 0 < k * (a - b) := Int.mul_pos hk hlt
      have hexp : k * (a - b) = k * a - k * b := Int.mul_sub k a b
      omega

private theorem sq_mono_nonneg (y r : Int) (hy : 0 ≤ y) (hyr : y ≤ r) : y * y ≤ r * r := by
  have h1 : 0 ≤ r - y := by omega
  have h2 : 0 ≤ r + y := by omega
  have hmul : 0 ≤ (r - y) * (r + y) := Int.mul_nonneg h1 h2
  have e1 : (r - y) * (r + y) = r * (r + y) - y * (r + y) := Int.sub_mul r y (r + y)
  have e2 : r * (r + y) = r * r + r * y := Int.mul_add r r y
  have e3 : y * (r + y) = y * r + y * y := Int.mul_add y r y
  have c1 : y * r = r * y := Int.mul_comm y r
  omega

/-- Single-step monotonicity: regardless of the sign of R_k, the discrete Hamilton
    scalar curvature super-solution satisfies R_k ≤ R_{k+1}. -/
theorem hamilton_step_monotone (p q r rNext : Int) (hp : 0 ≤ p) (hq : 0 < q)
    (hstep : 3 * q * r + 2 * p * (r * r) ≤ 3 * q * rNext) : r ≤ rNext := by
  have hsq : 0 ≤ r * r := sq_nonneg r
  have h2p : 0 ≤ 2 * p := by omega
  have hterm : 0 ≤ (2 * p) * (r * r) := Int.mul_nonneg h2p hsq
  have hle : (3 * q) * r ≤ (3 * q) * rNext := by omega
  have h3q : 0 < 3 * q := by omega
  exact le_of_pos_mul_le (3 * q) r rNext h3q hle

/-- Invariance of any lower bound c (both positive curvature preservation R_0 > 0
    and negative scalar curvature lower barriers R_0 ≥ -C_0). -/
theorem hamilton_lower_bound_preserved (p q c : Int) (hp : 0 ≤ p) (hq : 0 < q)
    (R : Nat → Int)
    (h0 : c ≤ R 0)
    (hstep : ∀ k, 3 * q * R k + 2 * p * (R k * R k) ≤ 3 * q * R (k + 1)) :
    ∀ k, c ≤ R k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hmono := hamilton_step_monotone p q (R k) (R (k + 1)) hp hq (hstep k)
    omega

/-- Discrete Riccati comparison principle: if 0 ≤ y_0 ≤ R_0 and y evolves by the exact
    discrete Riccati equation while R is a super-solution, then 0 ≤ y_k ≤ R_k for all k. -/
theorem hamilton_discrete_comparison (p q : Int) (hp : 0 ≤ p) (hq : 0 < q)
    (y R : Nat → Int)
    (hy0 : 0 ≤ y 0)
    (h0 : y 0 ≤ R 0)
    (hy_step : ∀ k, 3 * q * y (k + 1) = 3 * q * y k + 2 * p * (y k * y k))
    (hR_step : ∀ k, 3 * q * R k + 2 * p * (R k * R k) ≤ 3 * q * R (k + 1)) :
    ∀ k, 0 ≤ y k ∧ y k ≤ R k := by
  intro k
  induction k with
  | zero => exact ⟨hy0, h0⟩
  | succ k ih =>
    have ⟨hyk, hle⟩ := ih
    have hy_mono : y k ≤ y (k + 1) := by
      have hsub : 3 * q * y k + 2 * p * (y k * y k) ≤ 3 * q * y (k + 1) := by
        have := hy_step k
        omega
      exact hamilton_step_monotone p q (y k) (y (k + 1)) hp hq hsub
    have hy_nonneg : 0 ≤ y (k + 1) := by omega
    have hsq_le : y k * y k ≤ R k * R k := sq_mono_nonneg (y k) (R k) hyk hle
    have h2p : 0 ≤ 2 * p := by omega
    have hdiff_sq : 0 ≤ R k * R k - y k * y k := by omega
    have hterm_diff : 0 ≤ (2 * p) * (R k * R k - y k * y k) := Int.mul_nonneg h2p hdiff_sq
    have hterm_exp : (2 * p) * (R k * R k - y k * y k) =
        (2 * p) * (R k * R k) - (2 * p) * (y k * y k) :=
      Int.mul_sub (2 * p) (R k * R k) (y k * y k)
    have h3q_pos : 0 < 3 * q := by omega
    have hdiff_lin : 0 ≤ R k - y k := by omega
    have hlin_diff : 0 ≤ (3 * q) * (R k - y k) := Int.mul_nonneg (by omega) hdiff_lin
    have hlin_exp : (3 * q) * (R k - y k) = (3 * q) * R k - (3 * q) * y k :=
      Int.mul_sub (3 * q) (R k) (y k)
    have hyk_eq := hy_step k
    have hRk_le := hR_step k
    have hmul_le : (3 * q) * y (k + 1) ≤ (3 * q) * R (k + 1) := by omega
    exact ⟨hy_nonneg, le_of_pos_mul_le (3 * q) (y (k + 1)) (R (k + 1)) h3q_pos hmul_le⟩

/-- Unit-step super-linear growth lower bound: for p = q = 1 and R_0 ≥ 2,
    R_{k+1} ≥ R_k + 2 at every step, hence R_k ≥ R_0 + 2*k (crossing any ceiling M in finitely many steps). -/
theorem hamilton_unit_step_unbounded (R : Nat → Int)
    (h0 : 2 ≤ R 0)
    (hstep : ∀ k, 3 * R k + 2 * (R k * R k) ≤ 3 * R (k + 1)) :
    ∀ k : Nat, R 0 + 2 * (k : Int) ≤ R k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have hge2 : 2 ≤ R k := by omega
    have hsq_ge4 : 4 ≤ R k * R k := by
      have := sq_mono_nonneg 2 (R k) (by omega) hge2
      omega
    have hs := hstep k
    have hnext : R k + 2 ≤ R (k + 1) := by omega
    omega

end PoincareControlR4
