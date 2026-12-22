/-
  هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  PoincareGaussianDensityR18.lean — Round R18 Brick ([CONTROL] Poincaré Conjecture Glass-Box)
  Lean 4.36.0, pure Init-only (zero Mathlib4, zero sorry/admit/native_decide/bv_decide).
-/

namespace PoincareControlR18

/-- 1. Scale invariance of the W-entropy integrand factor under parabolic rescaling. -/
theorem w_integrand_scale_invariant (s tau R_sc G_sc R_orig G_orig : Int)
    (hR : R_orig = s * s * R_sc) (hG : G_orig = s * s * G_sc) :
    (s * s * tau) * (R_sc + G_sc) = tau * (R_orig + G_orig) := by
  rw [hR, hG, ← Int.mul_add]
  rw [Int.mul_comm (s * s) tau, Int.mul_assoc]

/-- 2. Monotonicity from step-wise nondecreasing μ: μ(0) ≤ μ(k) for all k. -/
theorem mu_monotone_nondecreasing (mu : Nat → Int)
    (hstep : ∀ k, mu k ≤ mu (k + 1)) : ∀ k, mu 0 ≤ mu k := by
  intro k
  induction k with
  | zero => exact Int.le_refl (mu 0)
  | succ k ih => exact Int.le_trans ih (hstep k)

/-- 3. General monotonicity from step-wise nondecreasing μ: m ≤ n → μ(m) ≤ μ(n). -/
theorem mu_monotone_le (mu : Nat → Int)
    (hstep : ∀ k, mu k ≤ mu (k + 1)) (m n : Nat) (hmn : m ≤ n) :
    mu m ≤ mu n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
    exact Int.le_refl (mu 0)
  | succ k ih =>
    if h : m = k + 1 then
      rw [h]
      exact Int.le_refl (mu (k + 1))
    else
      have hmk : m ≤ k := by omega
      exact Int.le_trans (ih hmk) (hstep k)

/-- 4. Two-sided volume ratio bracket: κ r³ ≤ vol ≤ ω₃ r³ implies κ r³ ≤ ω₃ r³. -/
theorem volume_ratio_two_sided_bracket (vol r3 kappa omega3 : Int)
    (hlo : kappa * r3 ≤ vol) (hhi : vol ≤ omega3 * r3) :
    kappa * r3 ≤ omega3 * r3 :=
  Int.le_trans hlo hhi

/-- 5. Cancellation of positive r³ from the two-sided bracket gives κ ≤ ω₃. -/
theorem volume_ratio_kappa_le_omega (vol r3 kappa omega3 : Int)
    (hr3 : 0 < r3) (hlo : kappa * r3 ≤ vol) (hhi : vol ≤ omega3 * r3) :
    kappa ≤ omega3 := by
  have hbracket : kappa * r3 ≤ omega3 * r3 := Int.le_trans hlo hhi
  if h : kappa ≤ omega3 then
    exact h
  else
    have hdiff : 0 < kappa - omega3 := by omega
    have hpos : 0 < (kappa - omega3) * r3 := Int.mul_pos hdiff hr3
    rw [Int.sub_mul] at hpos
    omega

/-- 6. Bishop–Gromov monotonicity: step-wise antitone ratios satisfy ratio(k) ≤ ratio(0). -/
theorem bishop_gromov_ratio_antitone (ratio : Nat → Int)
    (hstep : ∀ k, ratio (k + 1) ≤ ratio k) : ∀ k, ratio k ≤ ratio 0 := by
  intro k
  induction k with
  | zero => exact Int.le_refl (ratio 0)
  | succ k ih => exact Int.le_trans (hstep k) ih

/-- 7. Lower κ-bound preserved under nondecreasing μ (k₀ ≤ k₁). -/
theorem kappa_lower_bound_preserved_by_mu (vol r3 k0 k1 : Int)
    (hr3 : 0 ≤ r3) (hmu : k0 ≤ k1) (hvol : k1 * r3 ≤ vol) :
    k0 * r3 ≤ vol :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hmu hr3) hvol

/-- 8. 3D κ-noncollapsing is scale-invariant under r ↦ s r, vol ↦ s³ vol for s ≥ 0. -/
theorem noncollapsing_3d_scale_invariant (s vol r kappa : Int)
    (hs : 0 ≤ s) (h : kappa * (r * r * r) ≤ vol) :
    kappa * ((s * r) * (s * r) * (s * r)) ≤ (s * s * s) * vol := by
  have hs2 : 0 ≤ s * s := Int.mul_nonneg hs hs
  have hs3 : 0 ≤ s * s * s := Int.mul_nonneg hs2 hs
  have hcube : (s * r) * (s * r) * (s * r) = (s * s * s) * (r * r * r) :=
    calc (s * r) * (s * r) * (s * r)
        = (s * (r * (s * r))) * (s * r) := by rw [Int.mul_assoc s r (s * r)]
      _ = (s * (s * (r * r))) * (s * r) := by rw [Int.mul_left_comm r s r]
      _ = ((s * s) * (r * r)) * (s * r) := by rw [← Int.mul_assoc s s (r * r)]
      _ = (s * s) * ((r * r) * (s * r)) := by rw [Int.mul_assoc (s * s) (r * r) (s * r)]
      _ = (s * s) * (s * ((r * r) * r)) := by rw [Int.mul_left_comm (r * r) s r]
      _ = ((s * s) * s) * (r * r * r)   := by rw [← Int.mul_assoc (s * s) s (r * r * r)]
  rw [hcube, Int.mul_left_comm kappa (s * s * s) (r * r * r)]
  exact Int.mul_le_mul_of_nonneg_left h hs3

end PoincareControlR18
