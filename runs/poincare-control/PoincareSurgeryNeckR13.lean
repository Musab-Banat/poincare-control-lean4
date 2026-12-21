/-
  هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  [CONTROL] PoincareSurgeryNeckR13.lean — Round R13 (Path B, 9th standalone brick)
  Project: [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
  Pure Lean 4.36.0 `Init`-only formalization (zero Mathlib4, zero `sorry`,
  zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom axioms).
  Axiom target: subset of {propext, Classical.choice, Quot.sound}.
-/

namespace PoincareControlR13

-- ============================================================
-- 1. Discrete 3D S²-Surgery Topology
-- ============================================================

/-- Discrete state of a 3-manifold undergoing S²-surgery. -/
structure SurgeryState where
  components : Nat
  handles : Nat
  badPi1 : Nat

/-- Elementary discrete 3D S²-surgery operations. -/
inductive SurgeryOp where
  | sep
  | handle
  | extinct

/-- Apply a single surgery operation to a state. -/
def applyOp (op : SurgeryOp) (s : SurgeryState) : SurgeryState :=
  match op with
  | .sep => { components := s.components + 1, handles := s.handles, badPi1 := s.badPi1 }
  | .handle => { components := s.components, handles := s.handles - 1, badPi1 := s.badPi1 }
  | .extinct => { components := s.components - 1, handles := s.handles, badPi1 := s.badPi1 }

/-- Apply a sequence of surgery operations left-to-right. -/
def applyOps : List SurgeryOp → SurgeryState → SurgeryState
  | [], s => s
  | op :: ops, s => applyOps ops (applyOp op s)

/-- 1. Separating surgery preserves simple connectedness. -/
theorem sep_preserves_simply_connected (s : SurgeryState) (h : s.badPi1 = 0) :
    (applyOp .sep s).badPi1 = 0 := by
  exact h

/-- 2. Handle surgery strictly decreases a positive handle count by 1. -/
theorem handle_decreases_handles (s : SurgeryState) (h : 1 ≤ s.handles) :
    (applyOp .handle s).handles + 1 = s.handles := by
  dsimp [applyOp]
  omega

/-- 3. Every elementary surgery operation preserves `badPi1`. -/
theorem applyOp_preserves_badPi1 (op : SurgeryOp) (s : SurgeryState) :
    (applyOp op s).badPi1 = s.badPi1 := by
  cases op <;> rfl

/-- 4. Any sequence of surgery operations preserves simple connectedness. -/
theorem applyOps_preserves_simply_connected (ops : List SurgeryOp) (s : SurgeryState)
    (h : s.badPi1 = 0) : (applyOps ops s).badPi1 = 0 := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    apply ih (applyOp op s)
    rw [applyOp_preserves_badPi1 op s]
    exact h

/-- 5. Any sequence of surgery operations preserves zero handles. -/
theorem applyOps_preserves_zero_handles (ops : List SurgeryOp) (s : SurgeryState)
    (h : s.handles = 0) : (applyOps ops s).handles = 0 := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    apply ih (applyOp op s)
    cases op <;> dsimp [applyOp] <;> omega

-- ============================================================
-- 2. Discrete ε-Neck Volume Drop & Cap-Gluing Pinching Preservation
-- ============================================================

/-- Discrete volume removed by excising an ε-neck: (3/π)ΔV = (24L - 8)r³ with L = ε⁻¹. -/
def neckVolRemoved (L r : Int) : Int :=
  (24 * L - 8) * (r * r * r)

/-- 6. For L ≥ 1 and r ≥ 1, each excised ε-neck removes at least 16 discrete units. -/
theorem neckVolRemoved_pos (L r : Int) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    16 ≤ neckVolRemoved L r := by
  have hcoeff : 16 ≤ 24 * L - 8 := by omega
  have hr0 : 0 ≤ r := by omega
  have hr2 : 1 ≤ r * r := by
    have h1 : r * 1 ≤ r * r := Int.mul_le_mul_of_nonneg_left hr hr0
    rw [Int.mul_one] at h1
    exact Int.le_trans hr h1
  have hr2_0 : 0 ≤ r * r := Int.mul_nonneg hr0 hr0
  have hr3 : 1 ≤ r * r * r := by
    have h1 : (r * r) * 1 ≤ (r * r) * r := Int.mul_le_mul_of_nonneg_left hr hr2_0
    rw [Int.mul_one] at h1
    exact Int.le_trans hr2 h1
  have hr3_0 : 0 ≤ r * r * r := Int.mul_nonneg hr2_0 hr0
  have h16 : (0 : Int) ≤ 16 := by omega
  have hstep1 : 16 * 1 ≤ 16 * (r * r * r) :=
    Int.mul_le_mul_of_nonneg_left hr3 h16
  rw [Int.mul_one] at hstep1
  have hstep2 : 16 * (r * r * r) ≤ (24 * L - 8) * (r * r * r) :=
    Int.mul_le_mul_of_nonneg_right hcoeff hr3_0
  unfold neckVolRemoved
  exact Int.le_trans hstep1 hstep2

/-- 7. Excised ε-neck volume is monotone in the neck length parameter L. -/
theorem neckVolRemoved_mono_length (L1 L2 r : Int) (hr : 1 ≤ r) (hL : L1 ≤ L2) :
    neckVolRemoved L1 r ≤ neckVolRemoved L2 r := by
  have hr0 : 0 ≤ r := by omega
  have hr3_0 : 0 ≤ r * r * r := Int.mul_nonneg (Int.mul_nonneg hr0 hr0) hr0
  have hcoeff : 24 * L1 - 8 ≤ 24 * L2 - 8 := by omega
  unfold neckVolRemoved
  exact Int.mul_le_mul_of_nonneg_right hcoeff hr3_0

/-- 8. Convex/nonnegative cap-gluing preserves the linear curvature pinching bound. -/
theorem cap_glue_preserves_pinching (w1 w2 k n nc R Rc : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hk : 0 ≤ k) (hnc : 0 ≤ nc) (hRc : 0 ≤ Rc)
    (hpinch : k * (-n) ≤ R) :
    k * (-(w1 * n + w2 * nc)) ≤ w1 * R + w2 * Rc := by
  rw [Int.neg_add, Int.mul_add]
  have hleft_eq : k * -(w1 * n) = w1 * (k * (-n)) := by
    calc
      k * -(w1 * n) = -(k * (w1 * n)) := Int.mul_neg k (w1 * n)
      _ = -(w1 * (k * n)) := by rw [Int.mul_left_comm k w1 n]
      _ = w1 * -(k * n) := (Int.mul_neg w1 (k * n)).symm
      _ = w1 * (k * (-n)) := by rw [← Int.mul_neg k n]
  have hleft : k * -(w1 * n) ≤ w1 * R := by
    rw [hleft_eq]
    exact Int.mul_le_mul_of_nonneg_left hpinch hw1
  have hright : k * -(w2 * nc) ≤ w2 * Rc := by
    have hnonneg1 : 0 ≤ k * (w2 * nc) := Int.mul_nonneg hk (Int.mul_nonneg hw2 hnc)
    have hnonneg2 : 0 ≤ w2 * Rc := Int.mul_nonneg hw2 hRc
    rw [Int.mul_neg]
    omega
  exact Int.add_le_add hleft hright

/-- 9. Volume-budget bound on the number of excised ε-necks. -/
theorem surgery_count_bound_from_neck (N L r budget : Int)
    (hN : 0 ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hbud : N * neckVolRemoved L r ≤ budget) :
    16 * N ≤ budget := by
  have hvol : 16 ≤ neckVolRemoved L r := neckVolRemoved_pos L r hL hr
  have hmul : N * 16 ≤ N * neckVolRemoved L r := Int.mul_le_mul_of_nonneg_left hvol hN
  have hcomm : 16 * N = N * 16 := Int.mul_comm 16 N
  rw [hcomm]
  exact Int.le_trans hmul hbud

end PoincareControlR13
