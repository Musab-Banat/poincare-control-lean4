/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareSurgeryParamsR20.lean — Brick R20
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init only, zero Mathlib4)
-/

namespace PoincareControlR20

def natMul (n : Nat) (x : Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => natMul k x + x

theorem param_hierarchy_trans
    {h d r : Int} (hh : 0 < h) (hhd : h ≤ d) (hdr : d ≤ r) :
    0 < r ∧ h ≤ r := by
  constructor
  · omega
  · omega

theorem cutoff_scale_order
    {h d r : Int} (_hh : 0 < h) (hd : 0 < d) (_hr : 0 < r)
    (hhd : h ≤ d) (hr1 : 1 ≤ r) :
    h ≤ d * r := by
  have hd_nonneg : 0 ≤ d := by omega
  have h_mul : d * 1 ≤ d * r := Int.mul_le_mul_of_nonneg_left hr1 hd_nonneg
  rw [Int.mul_one] at h_mul
  exact Int.le_trans hhd h_mul

theorem cube_mono_nonneg
    {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a * a ≤ b * b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hab hb
  have hsq : a * a ≤ b * b := Int.le_trans h1 h2
  have h3 : a * a * a ≤ b * b * a := Int.mul_le_mul_of_nonneg_right hsq ha
  have h4 : b * b * a ≤ b * b * b := Int.mul_le_mul_of_nonneg_left hab hb2
  exact Int.le_trans h3 h4

theorem neck_vol_floor_pos
    {c0 hmin : Int} (hc0 : 0 < c0) (hhmin : 0 < hmin) :
    0 < c0 * (hmin * hmin * hmin) := by
  have hsq : 0 < hmin * hmin := Int.mul_pos hhmin hhmin
  have hcube : 0 < hmin * hmin * hmin := Int.mul_pos hsq hhmin
  exact Int.mul_pos hc0 hcube

theorem neck_vol_drop_ge_floor
    {c0 hmin h : Int} (hc0 : 0 ≤ c0) (hhmin : 0 ≤ hmin) (hle : hmin ≤ h) :
    c0 * (hmin * hmin * hmin) ≤ c0 * (h * h * h) := by
  have hcube : hmin * hmin * hmin ≤ h * h * h := cube_mono_nonneg hhmin hle
  exact Int.mul_le_mul_of_nonneg_left hcube hc0

theorem piecewise_floor_preserved
    (h : Nat → Int) {c0 hmin : Int}
    (hc0 : 0 ≤ c0) (hhmin : 0 ≤ hmin) (hbound : ∀ k, hmin ≤ h k) :
    ∀ k, c0 * (hmin * hmin * hmin) ≤ c0 * (h k * h k * h k) := by
  intro k
  exact neck_vol_drop_ge_floor hc0 hhmin (hbound k)

theorem surgery_total_drop_ge_linear
    (V : Nat → Int) {dv : Int} (_hdv : 0 ≤ dv)
    (hstep : ∀ k, V (k + 1) ≤ V k - dv) (n : Nat) :
    V n + natMul n dv ≤ V 0 := by
  induction n with
  | zero =>
    change V 0 + 0 ≤ V 0
    omega
  | succ k ih =>
    have hs : V (k + 1) ≤ V k - dv := hstep k
    have hdef : natMul (k + 1) dv = natMul k dv + dv := rfl
    rw [hdef]
    omega

theorem finite_surgery_count_bound
    {Vn n dv Vmax Nmax : Int}
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * dv ≤ Vmax)
    (hdv : 0 < dv)
    (hNmax : Vmax < (Nmax + 1) * dv) :
    n ≤ Nmax := by
  if h : n ≤ Nmax then
    exact h
  else
    have hgt : Nmax + 1 ≤ n := by omega
    have hdv_nonneg : 0 ≤ dv := by omega
    have hmul : (Nmax + 1) * dv ≤ n * dv :=
      Int.mul_le_mul_of_nonneg_right hgt hdv_nonneg
    have hndv : n * dv ≤ Vmax := by omega
    have hcontra : (Nmax + 1) * dv ≤ Vmax := Int.le_trans hmul hndv
    omega

end PoincareControlR20
