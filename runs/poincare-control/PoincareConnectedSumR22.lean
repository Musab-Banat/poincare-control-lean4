/-
هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

PoincareConnectedSumR22.lean — Brick R22
Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
Lean version: 4.36.0 (pure Init only, zero Mathlib4)
-/

namespace PoincareControlR22

structure ExtinctDecomp where
  sphericalOrders : List Nat
  s2xs1Count : Nat

def allOnes : List Nat → Prop
  | [] => True
  | g :: gs => g = 1 ∧ allOnes gs

def pi1Trivial (d : ExtinctDecomp) : Prop :=
  allOnes d.sphericalOrders ∧ d.s2xs1Count = 0

def isS3 (d : ExtinctDecomp) : Prop :=
  allOnes d.sphericalOrders ∧ d.s2xs1Count = 0

def connSum (d1 d2 : ExtinctDecomp) : ExtinctDecomp :=
  { sphericalOrders := d1.sphericalOrders ++ d2.sphericalOrders
    s2xs1Count := d1.s2xs1Count + d2.s2xs1Count }

def addHandle (d : ExtinctDecomp) : ExtinctDecomp :=
  { sphericalOrders := d.sphericalOrders
    s2xs1Count := d.s2xs1Count + 1 }

def s3Unit : ExtinctDecomp :=
  { sphericalOrders := [1]
    s2xs1Count := 0 }

def totalSummands (d : ExtinctDecomp) : Nat :=
  d.sphericalOrders.length + d.s2xs1Count

private theorem length_append_local (L1 L2 : List Nat) :
    (L1 ++ L2).length = L1.length + L2.length := by
  induction L1 with
  | nil =>
    change L2.length = 0 + L2.length
    exact (Nat.zero_add L2.length).symm
  | cons _ xs ih =>
    change (xs ++ L2).length + 1 = (xs.length + 1) + L2.length
    rw [ih]
    exact (Nat.succ_add xs.length L2.length).symm

private theorem add_eq_zero_local (a b : Nat) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  cases b with
  | zero =>
    exact ⟨fun h => ⟨h, rfl⟩, fun ⟨ha, _⟩ => ha⟩
  | succ _ =>
    exact ⟨fun h => Nat.noConfusion h, fun ⟨_, hb⟩ => Nat.noConfusion hb⟩

private theorem add_interchange_local (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← Nat.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [Nat.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Nat.add_assoc c b d]
    _ = (a + c) + (b + d) := (Nat.add_assoc a c (b + d)).symm

theorem s3Unit_pi1Trivial : pi1Trivial s3Unit :=
  ⟨⟨rfl, trivial⟩, rfl⟩

theorem allOnes_append (L1 L2 : List Nat) :
    allOnes (L1 ++ L2) ↔ allOnes L1 ∧ allOnes L2 := by
  induction L1 with
  | nil =>
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons _ _ ih =>
    exact ⟨fun ⟨hx, hxs⟩ =>
             let ⟨h1, h2⟩ := ih.mp hxs
             ⟨⟨hx, h1⟩, h2⟩,
           fun ⟨⟨hx, h1⟩, h2⟩ =>
             ⟨hx, ih.mpr ⟨h1, h2⟩⟩⟩

theorem connSum_pi1Trivial_iff (d1 d2 : ExtinctDecomp) :
    pi1Trivial (connSum d1 d2) ↔ pi1Trivial d1 ∧ pi1Trivial d2 :=
  ⟨fun ⟨hL, hk⟩ =>
     let ⟨hL1, hL2⟩ := (allOnes_append d1.sphericalOrders d2.sphericalOrders).mp hL
     let ⟨hk1, hk2⟩ := (add_eq_zero_local d1.s2xs1Count d2.s2xs1Count).mp hk
     ⟨⟨hL1, hk1⟩, ⟨hL2, hk2⟩⟩,
   fun ⟨⟨hL1, hk1⟩, ⟨hL2, hk2⟩⟩ =>
     ⟨(allOnes_append d1.sphericalOrders d2.sphericalOrders).mpr ⟨hL1, hL2⟩,
      (add_eq_zero_local d1.s2xs1Count d2.s2xs1Count).mpr ⟨hk1, hk2⟩⟩⟩

theorem connSum_s3_preserves (d1 d2 : ExtinctDecomp) (h1 : isS3 d1) (h2 : isS3 d2) :
    isS3 (connSum d1 d2) :=
  (connSum_pi1Trivial_iff d1 d2).mpr ⟨h1, h2⟩

theorem addHandle_breaks_pi1Trivial (d : ExtinctDecomp) :
    ¬ pi1Trivial (addHandle d) :=
  fun ⟨_, hk⟩ => Nat.noConfusion hk

theorem nontrivial_quotient_breaks_pi1Trivial (g : Nat) (gs : List Nat) (k : Nat) (hg : g ≠ 1) :
    ¬ pi1Trivial { sphericalOrders := g :: gs, s2xs1Count := k } :=
  fun ⟨⟨hg1, _⟩, _⟩ => hg hg1

theorem totalSummands_connSum (d1 d2 : ExtinctDecomp) :
    totalSummands (connSum d1 d2) = totalSummands d1 + totalSummands d2 := by
  change (d1.sphericalOrders ++ d2.sphericalOrders).length + (d1.s2xs1Count + d2.s2xs1Count) =
    (d1.sphericalOrders.length + d1.s2xs1Count) + (d2.sphericalOrders.length + d2.s2xs1Count)
  rw [length_append_local d1.sphericalOrders d2.sphericalOrders]
  exact add_interchange_local
    d1.sphericalOrders.length d2.sphericalOrders.length d1.s2xs1Count d2.s2xs1Count

theorem pi1Trivial_collapse_to_s3 (d : ExtinctDecomp) (h : pi1Trivial d) :
    d.s2xs1Count = 0 ∧ allOnes d.sphericalOrders ∧ isS3 d :=
  ⟨h.2, h.1, h⟩

end PoincareControlR22
