/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareExtinctionBoundsR21.lean — Brick R21
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init only, zero Mathlib4)
-/

namespace PoincareControlR21

theorem rate_dominates_step {w g b1 b2 : Int} (hb : b1 ≤ b2) :
    w - b2 + g ≤ w - b1 + g := by
  omega

theorem double_rate_strict_gap {w g b : Int} (hb : 0 < b) :
    w - 2 * b + g < w - b + g := by
  omega

theorem extinction_barrier_comparison
    (u v g : Nat → Int) {b1 b2 : Int}
    (hb : b1 ≤ b2)
    (h0 : u 0 ≤ v 0)
    (hu : ∀ k, u (k + 1) ≤ u k - b2 + g k)
    (hv : ∀ k, v k - b1 + g k ≤ v (k + 1)) :
    ∀ k, u k ≤ v k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hu_k := hu k
    have hv_k := hv k
    have hstep := rate_dominates_step (w := u k) (g := g k) hb
    omega

theorem sharper_rate_earlier_extinction
    (u v : Nat → Int) (huv : ∀ k, u k ≤ v k) (T : Nat) (hT : v T ≤ 0) :
    u T ≤ 0 := by
  exact Int.le_trans (huv T) hT

theorem pow4_mono_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a * a * a ≤ b * b * b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
  have h2 : a * a ≤ b * b :=
    Int.le_trans
      (Int.mul_le_mul_of_nonneg_right hab ha)
      (Int.mul_le_mul_of_nonneg_left hab hb)
  have hb3 : 0 ≤ b * b * b := Int.mul_nonneg hb2 hb
  have h3 : a * a * a ≤ b * b * b :=
    Int.le_trans
      (Int.mul_le_mul_of_nonneg_right h2 ha)
      (Int.mul_le_mul_of_nonneg_left hab hb2)
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_right h3 ha)
    (Int.mul_le_mul_of_nonneg_left hab hb3)

theorem double_base_pow4_eq_sixteen (x : Int) :
    (2 * x) * (2 * x) * (2 * x) * (2 * x) = 16 * (x * x * x * x) := by
  have hmul : ∀ (a b y z : Int), (a * y) * (b * z) = (a * b) * (y * z) := by
    intro a b y z
    rw [Int.mul_assoc a y (b * z)]
    rw [Int.mul_left_comm y b z]
    rw [← Int.mul_assoc a b (y * z)]
  have h2 : (2 * x) * (2 * x) = 4 * (x * x) := by
    rw [hmul 2 2 x x]
    rw [show (2 : Int) * 2 = 4 by omega]
  rw [Int.mul_assoc ((2 * x) * (2 * x)) (2 * x) (2 * x)]
  rw [h2]
  rw [hmul 4 4 (x * x) (x * x)]
  rw [show (4 : Int) * 4 = 16 by omega]
  rw [← Int.mul_assoc (x * x) x x]

theorem double_rate_sixteen_bound {x T1 T2 : Int}
    (h1 : T1 ≤ (2 * x) * (2 * x) * (2 * x) * (2 * x))
    (h2 : x * x * x * x ≤ T2) :
    T1 ≤ 16 * T2 := by
  rw [double_base_pow4_eq_sixteen x] at h1
  omega

theorem sweepout_pos_requires_nontrivial_pi3 {pi3_trivial : Prop} {W : Int}
    (htriv : pi3_trivial → W = 0) (hpos : 0 < W) :
    ¬ pi3_trivial := by
  intro hp
  have hw : W = 0 := htriv hp
  omega

end PoincareControlR21
