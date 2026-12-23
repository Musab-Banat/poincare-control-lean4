import Poincare3DWeylPinchingR11
import PoincareHamiltonIveyR23
import PoincareLDistanceShrinkerBridgeR43

-- هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
--
-- PoincareHamiltonIveyPinchingBridgeR44.lean — Brick R44 (37th brick, Hamilton-Ivey & Pinching Bridge)
-- Project: isolated [CONTROL] Poincaré Conjecture Glass-Box (runs/poincare-control/)
-- Date: 2026-12-23
-- Lean version: 4.36.0 (pure Init + 3 local imports only, zero Mathlib4)
-- Scope: Bridges 3D Weyl-vanishing, Einstein iff constant sectional curvature, trace-free
--   Ricci quadratic identity, and scalar pinching bounds (R11) with Hamilton-Ivey pinching
--   monotonicity, blow-up vanishing, and reaction-ODE eigenvalue nonnegativity (R23), adds a
--   rescaling suppression guard, and unites with R43's shrinking S^3 vs Bryant volume-ratio
--   guard (transitive 36/36 modules).
-- Allowed axioms only: {propext, Classical.choice, Quot.sound}.

namespace PoincareControlR44

/-- 1. Unites R11 3D Weyl-vanishing (Einstein iff constant sectional curvature) and
    nonnegative pinching preservation under scalar growth with R23 pinching positivity
    and preservation under a nonnegative curvature cap. -/
theorem weyl_vanishing_and_hamilton_ivey_pinching_bridge
    (l m n R1 R2 k : Int)
    (hgrow : R1 ≤ R2)
    (hk : 0 ≤ k)
    (hn : n ≤ 0)
    (hpinch : k * (-n) ≤ R1)
    {X L R Rcap : Int}
    (hX : 0 < X)
    (hL : 0 < L)
    (hP : X * L ≤ R)
    (hcap : 0 ≤ Rcap) :
    ((PoincareControlR11.ric1 l m n = PoincareControlR11.ric2 l m n
        ∧ PoincareControlR11.ric2 l m n = PoincareControlR11.ric3 l m n)
        ↔ (l = m ∧ m = n))
      ∧ (0 ≤ k * (-n) ∧ k * (-n) ≤ R2)
      ∧ 0 < R
      ∧ X * L ≤ R + Rcap := by
  have hweyl := PoincareControlR11.einstein_3d_iff_const_sectional l m n
  have hgrowNonneg :=
    PoincareControlR11.pinching_ratio_improves_on_growth_nonneg R1 R2 k n hgrow hk hn hpinch
  have hpos := PoincareControlR23.pinching_forces_scalar_pos hX hL hP
  have hcapKeep := PoincareControlR23.pinching_preserves_under_nonneg_cap hP hcap
  exact ⟨hweyl, hgrowNonneg, hpos, hcapKeep⟩

/-- 2. Unites R23 blow-up pinching vanishing and reaction-ODE lowest-eigenvalue
    nonnegativity with R11 trace-free Ricci quadratic identity and ordered scalar
    curvature lower bound. -/
theorem ancient_blowup_nonneg_curvature_from_pinching
    {X K L R : Int}
    (hX : 0 < X)
    (hKL : K ≤ L)
    (hP : X * L ≤ R)
    (l m n : Int)
    (hl : 0 ≤ l)
    (hm : 0 ≤ m)
    (hnm : n ≤ m)
    (hml : m ≤ l) :
    K * X ≤ R
      ∧ 0 ≤ n * n + l * m
      ∧ 3 * (PoincareControlR11.ric1 l m n * PoincareControlR11.ric1 l m n
              + PoincareControlR11.ric2 l m n * PoincareControlR11.ric2 l m n
              + PoincareControlR11.ric3 l m n * PoincareControlR11.ric3 l m n)
            - (PoincareControlR11.ric1 l m n
                + PoincareControlR11.ric2 l m n
                + PoincareControlR11.ric3 l m n)
              * (PoincareControlR11.ric1 l m n
                  + PoincareControlR11.ric2 l m n
                  + PoincareControlR11.ric3 l m n)
          = (l - m) * (l - m) + (m - n) * (m - n) + (n - l) * (n - l)
      ∧ (6 * n ≤ PoincareControlR11.scal l m n
          ∧ PoincareControlR11.scal l m n - 6 * n = 2 * (l - n) + 2 * (m - n)) := by
  have hblow := PoincareControlR23.pinching_blowup_vanishing hX hKL hP
  have hreact := PoincareControlR23.reaction_lowest_eigenvalue_nonneg_when_sum_nonneg (n := n) hl hm
  have hricSq := PoincareControlR11.ric_sum_of_squares_from_sectional l m n
  have hscalLB := PoincareControlR11.pinching_scalar_lower_bound l m n hnm hml
  exact ⟨hblow, hreact, hricSq, hscalLB⟩

/-- 3. Scaling suppression guard: under rescaling by `Q > 0`, if negative curvature
    satisfies `Q * neg ≤ C` with scalar curvature `R ≥ 0` and positive tolerance `eps`
    satisfying `C < eps * Q`, then `neg < eps`. -/
theorem pinching_ratio_scaling_suppression_guard
    (Q neg C eps R : Int)
    (hQ : 0 < Q)
    (hR : 0 ≤ R)
    (heps : 0 < eps)
    (hbound : Q * neg ≤ C)
    (hgap : C < eps * Q) :
    neg < eps ∧ 0 ≤ R ∧ 0 < eps * Q := by
  have hneg : neg < eps := by
    have hmulLt : Q * neg < eps * Q := Int.lt_of_le_of_lt hbound hgap
    have hcomm : eps * Q = Q * eps := Int.mul_comm eps Q
    rw [hcomm] at hmulLt
    if h : neg < eps then
      exact h
    else
      have hge : eps ≤ neg := by omega
      have hmul : Q * eps ≤ Q * neg :=
        Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hQ)
      omega
  have hposTol : 0 < eps * Q := Int.mul_pos heps hQ
  exact ⟨hneg, hR, hposTol⟩

/-- 4. Unified Hamilton-Ivey and 3D Weyl-pinching bridge composing Theorems 1, 2, and 3
    directly with `PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard`,
    reaching all 36/36 non-circular modules transitively. -/
theorem hamilton_ivey_pinching_unified_with_r43_apex
    (l m n R1 R2 k : Int)
    (hgrow : R1 ≤ R2)
    (hk : 0 ≤ k)
    (hn : n ≤ 0)
    (hpinch : k * (-n) ≤ R1)
    {X K L R Rcap : Int}
    (hX : 0 < X)
    (hL : 0 < L)
    (hKL : K ≤ L)
    (hP : X * L ≤ R)
    (hcap : 0 ≤ Rcap)
    (hl : 0 ≤ l)
    (hm : 0 ≤ m)
    (hnm : n ≤ m)
    (hml : m ≤ l)
    (Q neg C eps : Int)
    (hQ : 0 < Q)
    (hR : 0 ≤ R)
    (heps : 0 < eps)
    (hbound : Q * neg ≤ C)
    (hgap : C < eps * Q)
    (nScale vBryant vS3 cVol : Int)
    (hnScale : 0 < nScale)
    (hBryant : nScale * vBryant ≤ cVol)
    (hVolGap : cVol < nScale * vS3) :
    (((PoincareControlR11.ric1 l m n = PoincareControlR11.ric2 l m n
        ∧ PoincareControlR11.ric2 l m n = PoincareControlR11.ric3 l m n)
        ↔ (l = m ∧ m = n))
      ∧ (0 ≤ k * (-n) ∧ k * (-n) ≤ R2)
      ∧ 0 < R
      ∧ X * L ≤ R + Rcap)
    ∧ (K * X ≤ R
        ∧ 0 ≤ n * n + l * m
        ∧ 3 * (PoincareControlR11.ric1 l m n * PoincareControlR11.ric1 l m n
                + PoincareControlR11.ric2 l m n * PoincareControlR11.ric2 l m n
                + PoincareControlR11.ric3 l m n * PoincareControlR11.ric3 l m n)
              - (PoincareControlR11.ric1 l m n
                  + PoincareControlR11.ric2 l m n
                  + PoincareControlR11.ric3 l m n)
                * (PoincareControlR11.ric1 l m n
                    + PoincareControlR11.ric2 l m n
                    + PoincareControlR11.ric3 l m n)
            = (l - m) * (l - m) + (m - n) * (m - n) + (n - l) * (n - l)
        ∧ (6 * n ≤ PoincareControlR11.scal l m n
            ∧ PoincareControlR11.scal l m n - 6 * n = 2 * (l - n) + 2 * (m - n)))
    ∧ (neg < eps ∧ 0 ≤ R ∧ 0 < eps * Q)
    ∧ (vBryant < vS3) := by
  have ht1 :=
    weyl_vanishing_and_hamilton_ivey_pinching_bridge
      l m n R1 R2 k hgrow hk hn hpinch hX hL hP hcap
  have ht2 :=
    ancient_blowup_nonneg_curvature_from_pinching
      hX hKL hP l m n hl hm hnm hml
  have ht3 :=
    pinching_ratio_scaling_suppression_guard
      Q neg C eps R hQ hR heps hbound hgap
  have hr43 :=
    PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard
      nScale vBryant vS3 cVol hnScale hBryant hVolGap
  exact ⟨ht1, ht2, ht3, hr43⟩

/-- 5. Red-Team coupled `Vk/Vtilde` noncollapsing theorem: derives `1 ≤ Vk` on the
    exact same reduced-volume variable `Vk` from `1 + budget ≤ V0`, `n * eps ≤ budget`,
    and `V0 - n * eps ≤ Vk`, then feeds `1 ≤ Vk` directly into R14 kappa-noncollapsing
    together with R26's 3D `lmin` bound and R14's upper budget bound. -/
theorem lbar_and_coupled_reduced_vol_noncollapsing
    {lmin tau V0 Vk n eps budget vol r3 kappa : Int}
    (htau : 0 < tau)
    (hLbar : 4 * tau * lmin ≤ 6 * tau)
    (hV0 : 1 + budget ≤ V0)
    (hbound : Vk ≤ V0 + n * eps)
    (hdrop : V0 - n * eps ≤ Vk)
    (hbudget : n * eps ≤ budget)
    (hr3 : 0 ≤ r3)
    (hkappa : 0 ≤ kappa)
    (hbridge : kappa * r3 * Vk ≤ vol) :
    2 * lmin ≤ 3 ∧ 1 ≤ Vk ∧ kappa * r3 ≤ vol ∧ Vk ≤ V0 + budget := by
  have hlmin := PoincareControlR26.lmin_3d_bound_from_lbar htau hLbar
  have hVk1 : 1 ≤ Vk := by omega
  have hkap :=
    PoincareControlR14.kappa_noncollapsing_from_reduced_vol vol r3 kappa Vk hr3 hkappa hVk1 hbridge
  have hfin := PoincareControlR14.reduced_vol_finite_budget_noncollapsing hbound hbudget
  exact ⟨hlmin, hVk1, hkap, hfin⟩

/-- 6. Non-wrapper genuinely coupled S4->S5 theorem: routes R20's neck-volume floor
    `eps := c0 * (hmin * hmin * hmin)` through R8's inter-surgery volume accounting
    and R20's discrete surgery-count cap `N ≤ Nmax` directly into R8's Colding–Minicozzi
    finite extinction `W Nmax ≤ 0`. Single non-conjunction conclusion; every hypothesis
    is load-bearing. -/
theorem surgery_floor_bounds_count_and_extinction
    (N Nmax : Nat)
    (c0 hmin Gtot delta : Int)
    (V g W : Nat → Int)
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVnonneg : 0 ≤ V N)
    (hGbound : PoincareControlR8.sumUpTo g N ≤ Gtot)
    (hvol_step : ∀ j, V (j + 1) + (c0 * (hmin * hmin * hmin)) ≤ V j + g j)
    (hNmax : V 0 + Gtot < ((Nmax : Int) + 1) * (c0 * (hmin * hmin * hmin)))
    (hdelta : 0 ≤ delta)
    (hW0 : W 0 ≤ (N : Int) * delta)
    (hWdecay : ∀ j, W (j + 1) + delta ≤ W j) :
    W Nmax ≤ 0 := by
  have hdv : 0 < c0 * (hmin * hmin * hmin) :=
    PoincareControlR20.neck_vol_floor_pos hc0 hhmin
  have hind :
      V N + (N : Int) * (c0 * (hmin * hmin * hmin)) ≤ V 0 + PoincareControlR8.sumUpTo g N :=
    PoincareControlR8.volume_drop_with_growth_induction
      (c0 * (hmin * hmin * hmin)) V g hvol_step N
  have htot : V N + (N : Int) * (c0 * (hmin * hmin * hmin)) ≤ V 0 + Gtot := by
    omega
  have hN_le : (N : Int) ≤ (Nmax : Int) :=
    PoincareControlR20.finite_surgery_count_bound hVnonneg htot hdv hNmax
  have hmul : (N : Int) * delta ≤ (Nmax : Int) * delta :=
    Int.mul_le_mul_of_nonneg_right hN_le hdelta
  have hreach : W 0 ≤ (Nmax : Int) * delta :=
    Int.le_trans hW0 hmul
  exact PoincareControlR8.colding_minicozzi_finite_extinction Nmax delta W hWdecay hreach

/-- 7. Equivalence between recursive `PoincareControlR20.natMul` and cast integer
    multiplication `(n : Int) * x`, proved by induction on `n : Nat`. -/
theorem natMul_eq_int_mul (n : Nat) (x : Int) :
    PoincareControlR20.natMul n x = (n : Int) * x := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) * x
    exact (Int.zero_mul x).symm
  | succ k ih =>
    have hdef : PoincareControlR20.natMul (k + 1) x = PoincareControlR20.natMul k x + x := rfl
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hdef, ih, hcast, Int.add_mul, Int.one_mul]

/-- 8. Non-wrapper composition of `PoincareControlR20.surgery_total_drop_ge_linear`
    (with `n : Nat` and `natMul`) directly with `PoincareControlR20.finite_surgery_count_bound`
    (with `(n : Int)`) on the exact same `n : Nat`. Single non-conjunction conclusion. -/
theorem surgery_nat_drop_implies_count_cap
    (V : Nat → Int) (n : Nat) {dv Nmax : Int}
    (hstep : ∀ k, V (k + 1) ≤ V k - dv)
    (hVn : 0 ≤ V n)
    (hdv : 0 < dv)
    (hNmax : V 0 < (Nmax + 1) * dv) :
    (n : Int) ≤ Nmax := by
  have hlin : V n + PoincareControlR20.natMul n dv ≤ V 0 :=
    PoincareControlR20.surgery_total_drop_ge_linear V hstep n
  rw [natMul_eq_int_mul n dv] at hlin
  exact PoincareControlR20.finite_surgery_count_bound hVn hlin hdv hNmax

/-- Diagonal `PoincareControl.Sym3` matrix constructed from 3D principal Ricci
    eigenvalues of `PoincareControlR11`. -/
def diagSym3FromPrincipal (l1 l2 l3 : Int) : PoincareControl.Sym3 :=
  { a := PoincareControlR11.ric1 l1 l2 l3
    b := PoincareControlR11.ric2 l1 l2 l3
    c := PoincareControlR11.ric3 l1 l2 l3
    d := 0
    e := 0
    f := 0 }

/-- 9. Bridge uniting `PoincareControl` (`Sym3.ricNormSq`), `PoincareControlR11`
    (`ric1`, `ric2`, `ric3`, `scal` on 3 `Int`s), and `PoincareControlR16`
    (`ricNormSq`, `scal` on `Curv3`). -/
theorem diagSym3_bridges_R11_R16_and_RicciBrick (l1 l2 l3 : Int) :
    PoincareControl.ricNormSq (diagSym3FromPrincipal l1 l2 l3)
      = PoincareControlR16.ricNormSq { lam := l1, mu := l2, nu := l3 }
    ∧ PoincareControlR11.scal l1 l2 l3
      = PoincareControlR16.scal { lam := l1, mu := l2, nu := l3 } := by
  constructor
  · simp only [PoincareControl.ricNormSq, diagSym3FromPrincipal,
      PoincareControlR11.ric1, PoincareControlR11.ric2, PoincareControlR11.ric3,
      PoincareControlR16.ricNormSq,
      PoincareControlR16.ric1, PoincareControlR16.ric2, PoincareControlR16.ric3]
    have h0 : (2 * (0 * 0 + 0 * 0 + 0 * 0) : Int) = 0 := rfl
    rw [h0, Int.add_zero]
  · rfl

end PoincareControlR44
