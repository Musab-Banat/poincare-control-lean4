/-
  [CONTROL] PoincareHamiltonReactionR7.lean (R7 Hamilton 1982 3D Curvature Reaction ODE)
  Honesty Gate: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  Target: Pure Lean 4.36.0 (Core `Init` only — zero Mathlib4, zero custom axioms,
          strictly standard axioms {propext, Classical.choice, Quot.sound}).
  Contents:
    Algebraic invariants of Hamilton's 3D curvature operator reaction ODE:
      λ̇ = λ² + μν,   μ̇ = μ² + λν,   ν̇ = ν² + λμ
    1. `nonneg_curvature_cone_inward`: λ, μ, ν ≥ 0 ⇒ λ̇, μ̇, ν̇ ≥ 0 (Rm ≥ 0 cone invariant).
    2. `ricci_nonneg_ordered_inward`: λ ≥ μ ≥ ν ∧ μ + ν ≥ 0 ⇒ μ̇ + ν̇ ≥ 0 (Ric ≥ 0 cone invariant).
    3. `gap_mu_nu_identity` & `gap_lam_nu_identity`: exact pinching factorizations
         μ̇ - ν̇ = (μ - ν)(μ + ν - λ),  λ̇ - ν̇ = (λ - ν)(λ + ν - μ).
    4. `scalar_reaction_bridge_identity` & `scalar_reaction_lower_bound`:
         6(λ̇ + μ̇ + ν̇) - 4(λ + μ + ν)² = (λ - μ)² + (μ - ν)² + (ν - λ)² ≥ 0,
       bridging Hamilton's 3D operator ODE directly to R1 (3|Ric|² ≥ R²) and R4 (ODE comparison).
-/

namespace PoincareControlR7

def dLam (l m n : Int) : Int := l * l + m * n
def dMu  (l m n : Int) : Int := m * m + l * n
def dNu  (l m n : Int) : Int := n * n + l * m

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx => exact Int.mul_nonneg hx hx
  | inr hx =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem expand_sub_sq (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  have h1 : (x - y) * (x - y) = x * (x - y) - y * (x - y) := Int.sub_mul x y (x - y)
  have h2 : x * (x - y) = x * x - x * y := Int.mul_sub x x y
  have h3 : y * (x - y) = y * x - y * y := Int.mul_sub y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  omega

private theorem expand_sum3_sq (a b c : Int) :
    (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b) + 2 * (b * c) + 2 * (c * a) := by
  have h1 : (a + b + c) * (a + b + c) = (a + b) * (a + b + c) + c * (a + b + c) :=
    Int.add_mul (a + b) c (a + b + c)
  have h2 : (a + b) * (a + b + c) = a * (a + b + c) + b * (a + b + c) :=
    Int.add_mul a b (a + b + c)
  have h3 : a * (a + b + c) = a * (a + b) + a * c := Int.mul_add a (a + b) c
  have h4 : a * (a + b) = a * a + a * b := Int.mul_add a a b
  have h5 : b * (a + b + c) = b * (a + b) + b * c := Int.mul_add b (a + b) c
  have h6 : b * (a + b) = b * a + b * b := Int.mul_add b a b
  have h7 : c * (a + b + c) = c * (a + b) + c * c := Int.mul_add c (a + b) c
  have h8 : c * (a + b) = c * a + c * b := Int.mul_add c a b
  have c1 : b * a = a * b := Int.mul_comm b a
  have c2 : c * b = b * c := Int.mul_comm c b
  have c3 : a * c = c * a := Int.mul_comm a c
  omega

/-- Positive invariance of the nonnegative curvature operator cone (Rm ≥ 0). -/
theorem nonneg_curvature_cone_inward (l m n : Int)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    0 ≤ dLam l m n ∧ 0 ≤ dMu l m n ∧ 0 ≤ dNu l m n := by
  unfold dLam dMu dNu
  have hll := sq_nonneg l
  have hmm := sq_nonneg m
  have hnn := sq_nonneg n
  have hmn := Int.mul_nonneg hm hn
  have hln := Int.mul_nonneg hl hn
  have hlm := Int.mul_nonneg hl hm
  exact ⟨by omega, by omega, by omega⟩

/-- Hamilton (1982) positive invariance of the nonnegative Ricci cone (Ric ≥ 0):
    when λ ≥ μ ≥ ν and the smallest Ricci eigenvalue μ + ν ≥ 0, its reaction derivative
    μ̇ + ν̇ = μ² + ν² + λ(μ + ν) is nonnegative. -/
theorem ricci_nonneg_ordered_inward (l m n : Int)
    (hlm : m ≤ l) (hmn : n ≤ m) (hric : 0 ≤ m + n) :
    0 ≤ dMu l m n + dNu l m n := by
  unfold dMu dNu
  have hl : 0 ≤ l := by omega
  have hmm := sq_nonneg m
  have hnn := sq_nonneg n
  have hprod : 0 ≤ l * (m + n) := Int.mul_nonneg hl hric
  have hexp : l * (m + n) = l * m + l * n := Int.mul_add l m n
  omega

/-- Exact pinching gap factorization: μ̇ - ν̇ = (μ - ν)(μ + ν - λ). -/
theorem gap_mu_nu_identity (l m n : Int) :
    dMu l m n - dNu l m n = (m - n) * (m + n - l) := by
  unfold dMu dNu
  have e1 : (m - n) * (m + n - l) = m * (m + n - l) - n * (m + n - l) := Int.sub_mul m n (m + n - l)
  have e2 : m * (m + n - l) = m * (m + n) - m * l := Int.mul_sub m (m + n) l
  have e3 : m * (m + n) = m * m + m * n := Int.mul_add m m n
  have e4 : n * (m + n - l) = n * (m + n) - n * l := Int.mul_sub n (m + n) l
  have e5 : n * (m + n) = n * m + n * n := Int.mul_add n m n
  have c1 : n * m = m * n := Int.mul_comm n m
  have c2 : m * l = l * m := Int.mul_comm m l
  have c3 : n * l = l * n := Int.mul_comm n l
  omega

/-- Exact pinching gap factorization: λ̇ - ν̇ = (λ - ν)(λ + ν - μ). -/
theorem gap_lam_nu_identity (l m n : Int) :
    dLam l m n - dNu l m n = (l - n) * (l + n - m) := by
  unfold dLam dNu
  have e1 : (l - n) * (l + n - m) = l * (l + n - m) - n * (l + n - m) := Int.sub_mul l n (l + n - m)
  have e2 : l * (l + n - m) = l * (l + n) - l * m := Int.mul_sub l (l + n) m
  have e3 : l * (l + n) = l * l + l * n := Int.mul_add l l n
  have e4 : n * (l + n - m) = n * (l + n) - n * m := Int.mul_sub n (l + n) m
  have e5 : n * (l + n) = n * l + n * n := Int.mul_add n l n
  have c1 : n * l = l * n := Int.mul_comm n l
  have c2 : n * m = m * n := Int.mul_comm n m
  omega

/-- Exact scalar curvature reaction bridge identity:
    6(λ̇ + μ̇ + ν̇) - 4(λ + μ + ν)² = (λ - μ)² + (μ - ν)² + (ν - λ)². -/
theorem scalar_reaction_bridge_identity (l m n : Int) :
    6 * (dLam l m n + dMu l m n + dNu l m n) - 4 * ((l + m + n) * (l + m + n)) =
      (l - m) * (l - m) + (m - n) * (m - n) + (n - l) * (n - l) := by
  unfold dLam dMu dNu
  have hs := expand_sum3_sq l m n
  have hlm := expand_sub_sq l m
  have hmn := expand_sub_sq m n
  have hnl := expand_sub_sq n l
  have c1 : l * n = n * l := Int.mul_comm l n
  omega

/-- Consequence: 4(λ + μ + ν)² ≤ 6(λ̇ + μ̇ + ν̇), linking 3D curvature-operator reaction
    directly to ∂_t R ≥ ΔR + (2/3)R² (since R = 2(λ + μ + ν)). -/
theorem scalar_reaction_lower_bound (l m n : Int) :
    4 * ((l + m + n) * (l + m + n)) ≤ 6 * (dLam l m n + dMu l m n + dNu l m n) := by
  have hid := scalar_reaction_bridge_identity l m n
  have h1 := sq_nonneg (l - m)
  have h2 := sq_nonneg (m - n)
  have h3 := sq_nonneg (n - l)
  omega

end PoincareControlR7
