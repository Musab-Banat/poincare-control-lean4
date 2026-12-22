/-
  PoincareKappaSolutionR16.lean — Round R16 ([CONTROL] Glass-Box)
  Honesty Gate: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  Pure Lean 4.36.0 Init only. Zero Mathlib4. Zero sorry/admit/native_decide/bv_decide/axiom.
-/

namespace PoincareControlR16

structure Curv3 where
  lam : Int
  mu : Int
  nu : Int

def sphereModel (K : Int) : Curv3 := { lam := K, mu := K, nu := K }
def cylinderModel (K : Int) : Curv3 := { lam := K, mu := 0, nu := 0 }
def rotSymModel (ks kr : Int) : Curv3 := { lam := ks, mu := kr, nu := kr }

def ric1 (c : Curv3) : Int := c.mu + c.nu
def ric2 (c : Curv3) : Int := c.lam + c.nu
def ric3 (c : Curv3) : Int := c.lam + c.mu
def scal (c : Curv3) : Int := 2 * (c.lam + c.mu + c.nu)
def ricNormSq (c : Curv3) : Int := ric1 c * ric1 c + ric2 c * ric2 c + ric3 c * ric3 c

theorem sphere_is_einstein_ratio (K : Int) :
    3 * ricNormSq (sphereModel K) = scal (sphereModel K) * scal (sphereModel K) := by
  simp only [ricNormSq, ric1, ric2, ric3, scal, sphereModel]
  have hK : K * (K + K) = K * K + K * K := Int.mul_add K K K
  have h1 : (K + K) * (K + K) = 4 * (K * K) := by
    rw [Int.add_mul]
    simp only [hK]
    omega
  have h2 : 2 * (K + K + K) = 6 * K := by omega
  have h3 : 6 * K * (6 * K) = 36 * (K * K) := by
    calc 6 * K * (6 * K)
        = 6 * (K * (6 * K)) := Int.mul_assoc 6 K (6 * K)
      _ = 6 * (6 * (K * K)) := by rw [Int.mul_left_comm K 6 K]
      _ = 6 * 6 * (K * K) := (Int.mul_assoc 6 6 (K * K)).symm
      _ = 36 * (K * K) := rfl
  simp only [h1, h2]
  rw [h3]
  omega

theorem cylinder_scal (K : Int) :
    scal (cylinderModel K) = 2 * K := by
  simp only [scal, cylinderModel]
  omega

theorem cylinder_ricNormSq_ratio (K : Int) :
    2 * ricNormSq (cylinderModel K) = scal (cylinderModel K) * scal (cylinderModel K) := by
  simp only [ricNormSq, ric1, ric2, ric3, scal, cylinderModel]
  have h0 : (0 + 0 : Int) * (0 + 0) = 0 := rfl
  have h1 : (K + 0 : Int) = K := Int.add_zero K
  have h2 : (K + 0 + 0 : Int) = K := by omega
  have h3 : 2 * K * (2 * K) = 4 * (K * K) := by
    calc 2 * K * (2 * K)
        = 2 * (K * (2 * K)) := Int.mul_assoc 2 K (2 * K)
      _ = 2 * (2 * (K * K)) := by rw [Int.mul_left_comm K 2 K]
      _ = 2 * 2 * (K * K) := (Int.mul_assoc 2 2 (K * K)).symm
      _ = 4 * (K * K) := rfl
  simp only [h0, h1, h2]
  rw [h3]
  omega

theorem cylinder_strictly_non_einstein (K : Int) (hK : K ≠ 0) :
    scal (cylinderModel K) * scal (cylinderModel K) < 3 * ricNormSq (cylinderModel K) := by
  have hratio : 2 * ricNormSq (cylinderModel K) = scal (cylinderModel K) * scal (cylinderModel K) :=
    cylinder_ricNormSq_ratio K
  have hric : ricNormSq (cylinderModel K) = 2 * (K * K) := by
    simp only [ricNormSq, ric1, ric2, ric3, cylinderModel]
    have h0 : (0 + 0 : Int) * (0 + 0) = 0 := rfl
    have h1 : (K + 0 : Int) = K := Int.add_zero K
    simp only [h0, h1]
    omega
  have hsq : 0 < K * K := by
    if hpos : 0 < K then
      exact Int.mul_pos hpos hpos
    else
      have hneg : 0 < -K := by omega
      have hneg_sq : 0 < (-K) * (-K) := Int.mul_pos hneg hneg
      have heq : (-K) * (-K) = K * K := Int.neg_mul_neg K K
      omega
  omega

theorem rotSym_ric_equal_radial (ks kr : Int) :
    ric2 (rotSymModel ks kr) = ric3 (rotSymModel ks kr) := by
  rfl

theorem rotSym_nonneg_curvature_gives_nonneg_ric (ks kr : Int) (hks : 0 ≤ ks) (hkr : 0 ≤ kr) :
    0 ≤ ric1 (rotSymModel ks kr) ∧ 0 ≤ ric2 (rotSymModel ks kr) ∧ 0 ≤ ric3 (rotSymModel ks kr) := by
  simp only [ric1, ric2, ric3, rotSymModel]
  omega

theorem rotSym_tip_isotropic_iff_sphere (ks kr : Int) :
    rotSymModel ks kr = sphereModel ks ↔ kr = ks := by
  constructor
  · intro h
    exact congrArg Curv3.mu h
  · intro h
    rw [h]
    rfl

theorem rotSym_traceless_gap (ks kr : Int) :
    3 * ricNormSq (rotSymModel ks kr) - scal (rotSymModel ks kr) * scal (rotSymModel ks kr) =
      2 * (ks - kr) * (ks - kr) := by
  have hsq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul]
    have ha : a * (a + b) = a * a + a * b := Int.mul_add a a b
    have hb : b * (a + b) = b * a + b * b := Int.mul_add b a b
    rw [ha, hb, Int.mul_comm b a]
    omega
  have hsq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul]
    have ha : a * (a - b) = a * a - a * b := Int.mul_sub a a b
    have hb : b * (a - b) = b * a - b * b := Int.mul_sub b a b
    rw [ha, hb, Int.mul_comm b a]
    omega
  have hmul_two_two (a b : Int) : 2 * a * (2 * b) = 4 * (a * b) := by
    calc 2 * a * (2 * b)
        = 2 * (a * (2 * b)) := Int.mul_assoc 2 a (2 * b)
      _ = 2 * (2 * (a * b)) := by rw [Int.mul_left_comm a 2 b]
      _ = 2 * 2 * (a * b) := (Int.mul_assoc 2 2 (a * b)).symm
      _ = 4 * (a * b) := rfl
  have h1 : ricNormSq (rotSymModel ks kr) =
      2 * (ks * ks) + 4 * (ks * kr) + 6 * (kr * kr) := by
    simp only [ricNormSq, ric1, ric2, ric3, rotSymModel]
    rw [hsq_add kr kr, hsq_add ks kr]
    omega
  have h2 : scal (rotSymModel ks kr) * scal (rotSymModel ks kr) =
      4 * (ks * ks) + 16 * (ks * kr) + 16 * (kr * kr) := by
    simp only [scal, rotSymModel]
    have hsum : ks + kr + kr = ks + 2 * kr := by omega
    rw [hsum, hmul_two_two (ks + 2 * kr) (ks + 2 * kr), hsq_add ks (2 * kr)]
    rw [Int.mul_left_comm ks 2 kr, hmul_two_two kr kr]
    omega
  rw [h1, h2, Int.mul_assoc 2 (ks - kr) (ks - kr), hsq_sub ks kr]
  omega

end PoincareControlR16
