/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareShiEstimatesR24.lean — Brick R24 (20-Library Milestone)
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init only, zero Mathlib4)
-/

namespace PoincareControlR24

theorem shi_aux_nonneg
    {t G beta R2 : Int}
    (ht : 0 ≤ t) (hG : 0 ≤ G) (hb : 0 ≤ beta) (hR : 0 ≤ R2) :
    0 ≤ t * G + beta * R2 := by
  have h1 : 0 ≤ t * G := Int.mul_nonneg ht hG
  have h2 : 0 ≤ beta * R2 := Int.mul_nonneg hb hR
  omega

theorem shi_aux_controls_gradient
    {t G beta R2 B : Int}
    (hb : 0 ≤ beta) (hR : 0 ≤ R2) (hF : t * G + beta * R2 ≤ B) :
    t * G ≤ B := by
  have h2 : 0 ≤ beta * R2 := Int.mul_nonneg hb hR
  omega

theorem shi_damping_coeff_nonpos
    {c1 Kt beta : Int}
    (h : 1 + c1 * Kt ≤ 2 * beta) :
    1 + c1 * Kt - 2 * beta ≤ 0 := by
  omega

theorem shi_damping_term_nonpos
    {c1 Kt beta G : Int}
    (hG : 0 ≤ G) (h : 1 + c1 * Kt ≤ 2 * beta) :
    (1 + c1 * Kt - 2 * beta) * G ≤ 0 := by
  have hc : 1 + c1 * Kt - 2 * beta ≤ 0 := by omega
  have hm := Int.mul_le_mul_of_nonneg_right hc hG
  rw [Int.zero_mul] at hm
  exact hm

theorem shi_heat_rhs_bound
    {D c1 Kt beta G M : Int}
    (hD : D ≤ (1 + c1 * Kt - 2 * beta) * G + M)
    (hG : 0 ≤ G) (h : 1 + c1 * Kt ≤ 2 * beta) :
    D ≤ M := by
  have hdamp : (1 + c1 * Kt - 2 * beta) * G ≤ 0 := shi_damping_term_nonpos hG h
  omega

theorem shi_local_scale_mono
    {K invR1 invR2 invT1 invT2 K1 K2 : Int}
    (hK : 0 ≤ K) (hr : invR1 ≤ invR2) (ht : invT1 ≤ invT2) (hk : K1 ≤ K2) :
    K * (invR1 + invT1 + K1) ≤ K * (invR2 + invT2 + K2) := by
  have hsum : invR1 + invT1 + K1 ≤ invR2 + invT2 + K2 := by omega
  exact Int.mul_le_mul_of_nonneg_left hsum hK

theorem shi_earlier_time_control
    {t1 t2 G B : Int}
    (ht : t1 ≤ t2) (hG : 0 ≤ G) (hB : t2 * G ≤ B) :
    t1 * G ≤ B := by
  have hm : t1 * G ≤ t2 * G := Int.mul_le_mul_of_nonneg_right ht hG
  exact Int.le_trans hm hB

theorem shi_higher_order_scaling_step
    {A B S : Int}
    (hS : 0 ≤ S) (hAB : A ≤ B) :
    A * S ≤ B * S := by
  exact Int.mul_le_mul_of_nonneg_right hAB hS

end PoincareControlR24
