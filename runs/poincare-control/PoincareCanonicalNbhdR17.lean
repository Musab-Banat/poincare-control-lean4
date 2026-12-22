/-!
# Poincaré Conjecture Glass-Box Project — Canonical Neighborhood Brick (R17)

هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

This module formalizes elementary integer algebraic bounds used in the R17
canonical neighborhood control brick (pure `Init`, zero Mathlib4 imports,
zero `sorry`/`admit`/`native_decide`/`bv_decide`, zero custom axioms).
-/

namespace PoincareControlR17

private theorem sq_scale (a x : Int) : (a * x) * (a * x) = (a * a) * (x * x) := by
  rw [Int.mul_assoc, Int.mul_left_comm x a x, ← Int.mul_assoc]

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem inv_sqrt_grad_upper_bound (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (h : 2 * u ≤ 3 * u0) : 4 * (u * u) ≤ 9 * (u0 * u0) := by
  have h2u : 0 ≤ 2 * u := Int.mul_nonneg (by omega : (0 : Int) ≤ 2) hu
  have h3u0 : 0 ≤ 3 * u0 := Int.mul_nonneg (by omega : (0 : Int) ≤ 3) hu0
  have h1 : (2 * u) * (2 * u) ≤ (3 * u0) * (2 * u) :=
    Int.mul_le_mul_of_nonneg_right h h2u
  have h2 : (3 * u0) * (2 * u) ≤ (3 * u0) * (3 * u0) :=
    Int.mul_le_mul_of_nonneg_left h h3u0
  have hsq : (2 * u) * (2 * u) ≤ (3 * u0) * (3 * u0) :=
    Int.le_trans h1 h2
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h33 : (3 : Int) * 3 = 9 := rfl
  rw [sq_scale 2 u, sq_scale 3 u0, h22, h33] at hsq
  exact hsq

theorem inv_sqrt_grad_lower_bound (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (h : u0 ≤ 2 * u) : u0 * u0 ≤ 4 * (u * u) := by
  have h2u : 0 ≤ 2 * u := Int.mul_nonneg (by omega : (0 : Int) ≤ 2) hu
  have h1 : u0 * u0 ≤ (2 * u) * u0 :=
    Int.mul_le_mul_of_nonneg_right h hu0
  have h2 : (2 * u) * u0 ≤ (2 * u) * (2 * u) :=
    Int.mul_le_mul_of_nonneg_left h h2u
  have hsq : u0 * u0 ≤ (2 * u) * (2 * u) :=
    Int.le_trans h1 h2
  have h22 : (2 : Int) * 2 = 4 := rfl
  rw [sq_scale 2 u, h22] at hsq
  exact hsq

theorem inv_sqrt_two_sided_harnack (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0)
    (hlo : u0 ≤ 2 * u) (hhi : 2 * u ≤ 3 * u0) :
    u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0) :=
  ⟨inv_sqrt_grad_lower_bound u u0 hu hu0 hlo,
   inv_sqrt_grad_upper_bound u u0 hu hu0 hhi⟩

theorem inv_sqrt_from_lipschitz (u u0 d : Int)
    (hlo : u0 - u ≤ d) (hhi : u - u0 ≤ d) (hd : 2 * d ≤ u0) :
    u0 ≤ 2 * u ∧ 2 * u ≤ 3 * u0 := by
  omega

theorem time_derivative_comparison (t t0 dt : Int)
    (hlo : t0 - t ≤ dt) (hhi : t - t0 ≤ dt) (hdt : 2 * dt ≤ t0) :
    t0 ≤ 2 * t ∧ 2 * t ≤ 3 * t0 :=
  inv_sqrt_from_lipschitz t t0 dt hlo hhi hdt

theorem neck_radius_scale_invariant (s R r : Int) :
    (s * s * R) * (r * r) = R * ((s * r) * (s * r)) := by
  rw [sq_scale s r]
  rw [Int.mul_assoc (s * s) R (r * r)]
  rw [Int.mul_left_comm (s * s) R (r * r)]

theorem grad_bound_scale_invariant (s C g R : Int)
    (h : g * g ≤ C * (R * R * R)) :
    (s * s * s * g) * (s * s * s * g) ≤
      C * ((s * s * R) * (s * s * R) * (s * s * R)) := by
  have hlhs : (s * s * s * g) * (s * s * s * g) =
      ((s * s * s) * (s * s * s)) * (g * g) :=
    sq_scale (s * s * s) g
  have hrhs_inner : (s * s * R) * (s * s * R) * (s * s * R) =
      ((s * s * s) * (s * s * s)) * (R * R * R) := by
    rw [sq_scale (s * s) R]
    rw [Int.mul_assoc ((s * s) * (s * s)) (R * R) ((s * s) * R)]
    rw [Int.mul_left_comm (R * R) (s * s) R]
    rw [← Int.mul_assoc ((s * s) * (s * s)) (s * s) ((R * R) * R)]
    rw [← sq_scale (s * s) s]
  have hrhs : C * ((s * s * R) * (s * s * R) * (s * s * R)) =
      ((s * s * s) * (s * s * s)) * (C * (R * R * R)) := by
    rw [hrhs_inner, Int.mul_left_comm]
  have hnonneg : 0 ≤ (s * s * s) * (s * s * s) :=
    int_mul_self_nonneg (s * s * s)
  rw [hlhs, hrhs]
  exact Int.mul_le_mul_of_nonneg_left h hnonneg

theorem dt_bound_scale_invariant (s C dtR R : Int)
    (h : dtR ≤ C * (R * R)) :
    s * s * s * s * dtR ≤ C * ((s * s * R) * (s * s * R)) := by
  have hs4 : s * s * s * s = (s * s) * (s * s) :=
    Int.mul_assoc (s * s) s s
  have hrhs : C * ((s * s * R) * (s * s * R)) =
      ((s * s) * (s * s)) * (C * (R * R)) := by
    rw [sq_scale (s * s) R, Int.mul_left_comm]
  have hnonneg : 0 ≤ (s * s) * (s * s) :=
    int_mul_self_nonneg (s * s)
  rw [hs4, hrhs]
  exact Int.mul_le_mul_of_nonneg_left h hnonneg

end PoincareControlR17
