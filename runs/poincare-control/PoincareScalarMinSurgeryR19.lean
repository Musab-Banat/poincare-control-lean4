/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareScalarMinSurgeryR19.lean — Brick R19
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init only, zero Mathlib4)
-/

namespace PoincareControlR19

def surgeryMin (rmin rcap : Int) : Int :=
  if rmin ≤ rcap then rmin else rcap

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x :=
  if hx : 0 ≤ x then
    Int.mul_nonneg hx hx
  else
    have hneg : 0 < -x := by omega
    have hpos : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
    have hpos' : 0 < x * x := by
      rw [Int.neg_mul_neg] at hpos
      exact hpos
    Int.le_of_lt hpos'

theorem surgeryMin_ge_rmin (rmin rcap : Int) (h : rmin ≤ rcap) :
    rmin ≤ surgeryMin rmin rcap := by
  unfold surgeryMin
  split
  · exact Int.le_refl rmin
  · omega

theorem surgeryMin_nonneg_of_nonneg (rmin rcap : Int)
    (h1 : 0 ≤ rmin) (h2 : 0 ≤ rcap) :
    0 ≤ surgeryMin rmin rcap := by
  unfold surgeryMin
  split
  · exact h1
  · exact h2

theorem rmin_ricci_lower_step (r0 r1 : Int)
    (hstep : 3 * r0 + 2 * (r0 * r0) ≤ 3 * r1) : r0 ≤ r1 := by
  have hsq : 0 ≤ r0 * r0 := int_mul_self_nonneg r0
  omega

theorem rmin_chain_monotone (R : Nat → Int)
    (hstep : ∀ k, R k ≤ R (k + 1)) : ∀ k, R 0 ≤ R k
  | 0 => Int.le_refl (R 0)
  | k + 1 => Int.le_trans (rmin_chain_monotone R hstep k) (hstep k)

theorem vol_drop_across_surgery (v drop : Int) (hd : 0 < drop) :
    v - drop < v := by
  omega

theorem vol_upper_bound_preserved_by_surgery (v0 v1 drop B : Int)
    (hd : 0 ≤ drop) (hstep : v1 ≤ v0 - drop) (hb : v0 ≤ B) : v1 ≤ B := by
  omega

theorem normalized_vol_antitone (Vhat : Nat → Int)
    (hstep : ∀ k, Vhat (k + 1) ≤ Vhat k) : ∀ k, Vhat k ≤ Vhat 0
  | 0 => Int.le_refl (Vhat 0)
  | k + 1 => Int.le_trans (hstep k) (normalized_vol_antitone Vhat hstep k)

theorem normalized_vol_surgery_strict_drop (V drop S : Int)
    (hS : 0 < S) (hd : 0 < drop) : (V - drop) * S < V * S := by
  have hpos : 0 < drop * S := Int.mul_pos hd hS
  rw [Int.sub_mul]
  omega

end PoincareControlR19
