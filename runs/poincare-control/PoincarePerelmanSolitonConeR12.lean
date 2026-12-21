/-
  هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  [CONTROL] PoincarePerelmanSolitonConeR12.lean (Round R12)
  Project: [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
  Lean version: 4.36.0 (pure Init only; zero Mathlib4 imports)
  Scope:
    1. Symmetric 3x3 integer tensor Sym3R12, Perelman F-integrand and W-integrand
       nonnegativity and zero-locus characterizations (steady and shrinking solitons).
    2. Stage S1 Hamilton cone convexity under nonnegative weighted averages
       (nonneg curvature, Ricci-nonneg, pinching cone) and 3D Einstein scaling invariance.
  Exclusions:
    Zero sorry, zero admit, zero native_decide, zero bv_decide, zero custom axiom.
    Not a proof of the analytic Ricci flow / Poincaré Conjecture; discrete algebraic
    cone and soliton-integrand brick only.
  Axiom target: subset of {propext, Classical.choice, Quot.sound}.
-/

namespace PoincareControlR12

/-! ### Private arithmetic helpers (pure Init) -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x :=
  if h : 0 ≤ x then
    Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    by
      rw [Int.neg_mul_neg] at hm
      exact hm

private theorem sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h
    rw [h]
    rfl

private theorem mul_neg_mul_comm (k w n : Int) :
    k * (-(w * n)) = w * (k * (-n)) := by
  calc
    k * (-(w * n)) = -(k * (w * n)) := Int.mul_neg k (w * n)
    _ = -(w * (k * n)) := by rw [Int.mul_left_comm k w n]
    _ = w * (-(k * n)) := (Int.mul_neg w (k * n)).symm
    _ = w * (k * (-n)) := by rw [← Int.mul_neg k n]

/-! ### 1. Symmetric 3x3 tensor and Perelman F/W integrands -/

structure Sym3R12 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def fIntegrand (S : Sym3R12) : Int :=
  S.a * S.a + S.b * S.b + S.c * S.c + 2 * (S.d * S.d + S.e * S.e + S.f * S.f)

def wIntegrand (s : Int) (S : Sym3R12) : Int :=
  (s * S.a - 1) * (s * S.a - 1) +
  (s * S.b - 1) * (s * S.b - 1) +
  (s * S.c - 1) * (s * S.c - 1) +
  2 * ((s * S.d) * (s * S.d) + (s * S.e) * (s * S.e) + (s * S.f) * (s * S.f))

theorem fIntegrand_nonneg (S : Sym3R12) : 0 ≤ fIntegrand S := by
  unfold fIntegrand
  have ha : 0 ≤ S.a * S.a := sq_nonneg S.a
  have hb : 0 ≤ S.b * S.b := sq_nonneg S.b
  have hc : 0 ≤ S.c * S.c := sq_nonneg S.c
  have hd : 0 ≤ S.d * S.d := sq_nonneg S.d
  have he : 0 ≤ S.e * S.e := sq_nonneg S.e
  have hf : 0 ≤ S.f * S.f := sq_nonneg S.f
  omega

theorem fIntegrand_eq_zero_iff_steady_soliton (S : Sym3R12) :
    fIntegrand S = 0 ↔
      (S.a = 0 ∧ S.b = 0 ∧ S.c = 0 ∧ S.d = 0 ∧ S.e = 0 ∧ S.f = 0) := by
  unfold fIntegrand
  constructor
  · intro h
    have ha : 0 ≤ S.a * S.a := sq_nonneg S.a
    have hb : 0 ≤ S.b * S.b := sq_nonneg S.b
    have hc : 0 ≤ S.c * S.c := sq_nonneg S.c
    have hd : 0 ≤ S.d * S.d := sq_nonneg S.d
    have he : 0 ≤ S.e * S.e := sq_nonneg S.e
    have hf : 0 ≤ S.f * S.f := sq_nonneg S.f
    have hza : S.a * S.a = 0 := by omega
    have hzb : S.b * S.b = 0 := by omega
    have hzc : S.c * S.c = 0 := by omega
    have hzd : S.d * S.d = 0 := by omega
    have hze : S.e * S.e = 0 := by omega
    have hzf : S.f * S.f = 0 := by omega
    exact ⟨(sq_eq_zero_iff S.a).mp hza,
           (sq_eq_zero_iff S.b).mp hzb,
           (sq_eq_zero_iff S.c).mp hzc,
           (sq_eq_zero_iff S.d).mp hzd,
           (sq_eq_zero_iff S.e).mp hze,
           (sq_eq_zero_iff S.f).mp hzf⟩
  · intro ⟨ha, hb, hc, hd, he, hf⟩
    rw [ha, hb, hc, hd, he, hf]
    rfl

theorem wIntegrand_nonneg (s : Int) (S : Sym3R12) : 0 ≤ wIntegrand s S := by
  unfold wIntegrand
  have ha : 0 ≤ (s * S.a - 1) * (s * S.a - 1) := sq_nonneg (s * S.a - 1)
  have hb : 0 ≤ (s * S.b - 1) * (s * S.b - 1) := sq_nonneg (s * S.b - 1)
  have hc : 0 ≤ (s * S.c - 1) * (s * S.c - 1) := sq_nonneg (s * S.c - 1)
  have hd : 0 ≤ (s * S.d) * (s * S.d) := sq_nonneg (s * S.d)
  have he : 0 ≤ (s * S.e) * (s * S.e) := sq_nonneg (s * S.e)
  have hf : 0 ≤ (s * S.f) * (s * S.f) := sq_nonneg (s * S.f)
  omega

theorem wIntegrand_eq_zero_iff_shrinking_soliton (s : Int) (S : Sym3R12) :
    wIntegrand s S = 0 ↔
      (s * S.a = 1 ∧ s * S.b = 1 ∧ s * S.c = 1 ∧
       s * S.d = 0 ∧ s * S.e = 0 ∧ s * S.f = 0) := by
  unfold wIntegrand
  constructor
  · intro h
    have ha : 0 ≤ (s * S.a - 1) * (s * S.a - 1) := sq_nonneg (s * S.a - 1)
    have hb : 0 ≤ (s * S.b - 1) * (s * S.b - 1) := sq_nonneg (s * S.b - 1)
    have hc : 0 ≤ (s * S.c - 1) * (s * S.c - 1) := sq_nonneg (s * S.c - 1)
    have hd : 0 ≤ (s * S.d) * (s * S.d) := sq_nonneg (s * S.d)
    have he : 0 ≤ (s * S.e) * (s * S.e) := sq_nonneg (s * S.e)
    have hf : 0 ≤ (s * S.f) * (s * S.f) := sq_nonneg (s * S.f)
    have hza : (s * S.a - 1) * (s * S.a - 1) = 0 := by omega
    have hzb : (s * S.b - 1) * (s * S.b - 1) = 0 := by omega
    have hzc : (s * S.c - 1) * (s * S.c - 1) = 0 := by omega
    have hzd : (s * S.d) * (s * S.d) = 0 := by omega
    have hze : (s * S.e) * (s * S.e) = 0 := by omega
    have hzf : (s * S.f) * (s * S.f) = 0 := by omega
    have hda : s * S.a - 1 = 0 := (sq_eq_zero_iff (s * S.a - 1)).mp hza
    have hdb : s * S.b - 1 = 0 := (sq_eq_zero_iff (s * S.b - 1)).mp hzb
    have hdc : s * S.c - 1 = 0 := (sq_eq_zero_iff (s * S.c - 1)).mp hzc
    exact ⟨by omega,
           by omega,
           by omega,
           (sq_eq_zero_iff (s * S.d)).mp hzd,
           (sq_eq_zero_iff (s * S.e)).mp hze,
           (sq_eq_zero_iff (s * S.f)).mp hzf⟩
  · intro ⟨ha, hb, hc, hd, he, hf⟩
    rw [ha, hb, hc, hd, he, hf]
    rfl

/-! ### 2. Stage S1 Hamilton cone convexity -/

theorem nonneg_curvature_cone_convex
    (w1 w2 l1 m1 n1 l2 m2 n2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hl1 : 0 ≤ l1) (hm1 : 0 ≤ m1) (hn1 : 0 ≤ n1)
    (hl2 : 0 ≤ l2) (hm2 : 0 ≤ m2) (hn2 : 0 ≤ n2) :
    0 ≤ w1 * l1 + w2 * l2 ∧
    0 ≤ w1 * m1 + w2 * m2 ∧
    0 ≤ w1 * n1 + w2 * n2 := by
  have h1 : 0 ≤ w1 * l1 := Int.mul_nonneg hw1 hl1
  have h2 : 0 ≤ w2 * l2 := Int.mul_nonneg hw2 hl2
  have h3 : 0 ≤ w1 * m1 := Int.mul_nonneg hw1 hm1
  have h4 : 0 ≤ w2 * m2 := Int.mul_nonneg hw2 hm2
  have h5 : 0 ≤ w1 * n1 := Int.mul_nonneg hw1 hn1
  have h6 : 0 ≤ w2 * n2 := Int.mul_nonneg hw2 hn2
  exact ⟨by omega, by omega, by omega⟩

theorem ricci_nonneg_cone_convex
    (w1 w2 l1 m1 n1 l2 m2 n2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hmn1 : 0 ≤ m1 + n1) (hln1 : 0 ≤ l1 + n1) (hlm1 : 0 ≤ l1 + m1)
    (hmn2 : 0 ≤ m2 + n2) (hln2 : 0 ≤ l2 + n2) (hlm2 : 0 ≤ l2 + m2) :
    0 ≤ (w1 * m1 + w2 * m2) + (w1 * n1 + w2 * n2) ∧
    0 ≤ (w1 * l1 + w2 * l2) + (w1 * n1 + w2 * n2) ∧
    0 ≤ (w1 * l1 + w2 * l2) + (w1 * m1 + w2 * m2) := by
  have h1a : 0 ≤ w1 * (m1 + n1) := Int.mul_nonneg hw1 hmn1
  have h1b : 0 ≤ w2 * (m2 + n2) := Int.mul_nonneg hw2 hmn2
  have h2a : 0 ≤ w1 * (l1 + n1) := Int.mul_nonneg hw1 hln1
  have h2b : 0 ≤ w2 * (l2 + n2) := Int.mul_nonneg hw2 hln2
  have h3a : 0 ≤ w1 * (l1 + m1) := Int.mul_nonneg hw1 hlm1
  have h3b : 0 ≤ w2 * (l2 + m2) := Int.mul_nonneg hw2 hlm2
  rw [Int.mul_add] at h1a
  rw [Int.mul_add] at h1b
  rw [Int.mul_add] at h2a
  rw [Int.mul_add] at h2b
  rw [Int.mul_add] at h3a
  rw [Int.mul_add] at h3b
  exact ⟨by omega, by omega, by omega⟩

theorem pinching_cone_convex
    (w1 w2 k n1 n2 R1 R2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (h1 : k * (-n1) ≤ R1) (h2 : k * (-n2) ≤ R2) :
    k * (-(w1 * n1 + w2 * n2)) ≤ w1 * R1 + w2 * R2 := by
  have hm1 : w1 * (k * (-n1)) ≤ w1 * R1 := Int.mul_le_mul_of_nonneg_left h1 hw1
  have hm2 : w2 * (k * (-n2)) ≤ w2 * R2 := Int.mul_le_mul_of_nonneg_left h2 hw2
  have hsum : w1 * (k * (-n1)) + w2 * (k * (-n2)) ≤ w1 * R1 + w2 * R2 :=
    Int.add_le_add hm1 hm2
  have heq : k * (-(w1 * n1 + w2 * n2)) = w1 * (k * (-n1)) + w2 * (k * (-n2)) := by
    rw [Int.neg_add, Int.mul_add, mul_neg_mul_comm k w1 n1, mul_neg_mul_comm k w2 n2]
  rw [heq]
  exact hsum

theorem einstein_3d_preserved_under_scaling
    (c r1 r2 r3 : Int)
    (h : r1 = r2 ∧ r2 = r3) :
    c * r1 = c * r2 ∧ c * r2 = c * r3 :=
  ⟨congrArg (fun x => c * x) h.1, congrArg (fun x => c * x) h.2⟩

end PoincareControlR12
