import Poincare3DWeylPinchingR11
import PoincareHamiltonIveyR23
import PoincareLDistanceShrinkerBridgeR43
import PoincareConnectedSumR22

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
  
/-- Convert a list of spherical quotient orders into R15 prime summands. -/
def sphericalSummands : List Nat → List PoincareControlR15.PrimeSummand
  | [] => []
  | g :: gs => { isHandle := false, pi1Order := g } :: sphericalSummands gs

/-- Create `k` handle (`S² × S¹`) summands in R15 representation. -/
def handleSummands : Nat → List PoincareControlR15.PrimeSummand
  | 0 => []
  | k + 1 => { isHandle := true, pi1Order := 0 } :: handleSummands k

/-- Translate an R22 `ExtinctDecomp` into a list of R15 `PrimeSummand` factors. -/
def extinctDecompToR15 (d : PoincareControlR22.ExtinctDecomp) :
    List PoincareControlR15.PrimeSummand :=
  sphericalSummands d.sphericalOrders ++ handleSummands d.s2xs1Count

private theorem mem_sphericalSummands_allOnes :
    ∀ (L : List Nat), PoincareControlR22.allOnes L →
      ∀ p, p ∈ sphericalSummands L → p.isHandle = false ∧ p.pi1Order = 1
  | [], _, _, hm => by simp [sphericalSummands] at hm
  | g :: gs, hOnes, p, hm => by
    simp only [sphericalSummands, List.mem_cons] at hm
    cases hm with
    | inl heq =>
      subst heq
      exact ⟨rfl, hOnes.1⟩
    | inr htail =>
      exact mem_sphericalSummands_allOnes gs hOnes.2 p htail

private theorem all_isS3_sphericalSummands_allOnes :
    ∀ (L : List Nat),
      (∀ p, p ∈ sphericalSummands L → PoincareControlR15.isS3 p = true) →
      PoincareControlR22.allOnes L
  | [], _ => trivial
  | g :: gs, hSph => by
    have hg : PoincareControlR15.isS3 { isHandle := false, pi1Order := g } = true :=
      hSph { isHandle := false, pi1Order := g } (by simp [sphericalSummands])
    have hg1 : g = 1 := by
      simp [PoincareControlR15.isS3] at hg
      exact hg
    exact ⟨hg1, all_isS3_sphericalSummands_allOnes gs
      (fun p hp => hSph p (by simp [sphericalSummands, hp]))⟩

/-- 10. Unified S³ predicate bridge: R22's decomposition-level `isS3` (`Prop`)
    holds iff every prime factor in `extinctDecompToR15 d` satisfies R15's
    factor-level `isS3` (`Bool`). -/
theorem r22_isS3_iff_r15_all_isS3 (d : PoincareControlR22.ExtinctDecomp) :
    PoincareControlR22.isS3 d ↔
      ∀ p, p ∈ extinctDecompToR15 d → PoincareControlR15.isS3 p = true := by
  cases d with
  | mk L k =>
    constructor
    · intro ⟨hOnes, hk0⟩
      have hSC : PoincareControlR15.allSimplyConnected (extinctDecompToR15 ⟨L, k⟩) := by
        intro p hmem
        simp only [extinctDecompToR15, List.mem_append] at hmem
        cases hmem with
        | inl hm =>
          exact mem_sphericalSummands_allOnes L hOnes p hm
        | inr hm =>
          have hk0' : k = 0 := hk0
          rw [hk0'] at hm
          simp [handleSummands] at hm
      exact PoincareControlR15.all_simply_connected_all_S3 (extinctDecompToR15 ⟨L, k⟩) hSC
    · intro hAll
      constructor
      · exact all_isS3_sphericalSummands_allOnes L
          (fun p hp => hAll p (by simp [extinctDecompToR15, hp]))
      · cases k with
        | zero => rfl
        | succ k' =>
          have hBad : PoincareControlR15.isS3 { isHandle := true, pi1Order := 0 } = true :=
            hAll { isHandle := true, pi1Order := 0 } (by simp [extinctDecompToR15, handleSummands])
          have hFalse : false = true := hBad
          exact Bool.noConfusion hFalse

/-- 11. Coupled non-conjunction S4->S5->S6 theorem: routes R13's excised neck
    volume floor through R8's inter-surgery no-Zeno accounting and R13's surgery
    count cap to bound `N ≤ K`, feeds `K` into R15's forced-width finite extinction,
    bridges extinction collapse via `r22_isS3_iff_r15_all_isS3`, and closes with
    R22's connected-sum S³ preservation. Every hypothesis is load-bearing. -/
theorem neck_budget_extinction_implies_connSum_s3
    (N K : Nat)
    (L r Gtot g drop : Int)
    (V gvol W : Nat → Int)
    (d1 d2 : PoincareControlR22.ExtinctDecomp)
    (hL : 1 ≤ L)
    (hr : 1 ≤ r)
    (hVnonneg : 0 ≤ V N)
    (hGbound : PoincareControlR8.sumUpTo gvol N ≤ Gtot)
    (hvol_step : ∀ j, V (j + 1) + PoincareControlR13.neckVolRemoved L r ≤ V j + gvol j)
    (hbudget_cap : V 0 + Gtot < 16 * ((K : Int) + 1))
    (hgd : g ≤ drop)
    (hW0 : W 0 ≤ (N : Int) * (drop - g))
    (hWstep : ∀ j, W (j + 1) ≤ W j + g - drop)
    (hcol : W K ≤ 0 →
      ∀ p, p ∈ extinctDecompToR15 d1 → PoincareControlR15.isS3 p = true)
    (hd2 : PoincareControlR22.isS3 d2) :
    PoincareControlR22.isS3 (PoincareControlR22.connSum d1 d2) := by
  have hnozeno : (N : Int) * PoincareControlR13.neckVolRemoved L r ≤ V 0 + Gtot :=
    PoincareControlR8.no_zeno_with_inter_surgery_growth
      N (PoincareControlR13.neckVolRemoved L r) Gtot V gvol hVnonneg hGbound hvol_step
  have hN_nonneg : (0 : Int) ≤ (N : Int) := by omega
  have h16N : 16 * (N : Int) ≤ V 0 + Gtot :=
    PoincareControlR13.surgery_count_bound_from_neck
      (N : Int) L r (V 0 + Gtot) hN_nonneg hL hr hnozeno
  have hN_le_K : (N : Int) ≤ (K : Int) := by omega
  have hdg_nonneg : 0 ≤ drop - g := by omega
  have hmul : (N : Int) * (drop - g) ≤ (K : Int) * (drop - g) :=
    Int.mul_le_mul_of_nonneg_right hN_le_K hdg_nonneg
  have hreach : W 0 ≤ (K : Int) * (drop - g) :=
    Int.le_trans hW0 hmul
  have hExt : W K ≤ 0 :=
    PoincareControlR15.forced_width_finite_extinction W g drop K hWstep hreach
  have hd1 : PoincareControlR22.isS3 d1 :=
    (r22_isS3_iff_r15_all_isS3 d1).mpr (hcol hExt)
  exact PoincareControlR22.connSum_s3_preserves d1 d2 hd1 hd2

/-- Translate an R22 `ExtinctDecomp` into an R5/R27 `ConnectedSumDecomp`. -/
def extinctDecompToR5 (d : PoincareControlR22.ExtinctDecomp) :
    PoincareControlR5.ConnectedSumDecomp :=
  { sphericalOrders := d.sphericalOrders, handleCount := d.s2xs1Count }

private theorem allOnes_iff_forall_eq_one :
    ∀ (L : List Nat), PoincareControlR22.allOnes L ↔ ∀ n, n ∈ L → n = 1
  | [] => ⟨fun _ _ h => by simp at h, fun _ => trivial⟩
  | g :: gs =>
    let ih := allOnes_iff_forall_eq_one gs
    ⟨fun ⟨hg, hgs⟩ n hn => by
        simp only [List.mem_cons] at hn
        cases hn with
        | inl heq => subst heq; exact hg
        | inr htail => exact ih.mp hgs n htail,
     fun hall =>
        ⟨hall g (by simp), ih.mpr (fun n hn => hall n (by simp [hn]))⟩⟩

/-- 12. R22 <-> R27 S³ predicate bridge: R22's `isS3 d` holds iff R5/R27's
    `allSummandsAreS3 (extinctDecompToR5 d)` holds, closing S4 -> S5 -> S6 directly
    into `PoincareControlR27.noncircular_s6_collapse`. -/
theorem r22_isS3_iff_r27_allSummandsAreS3 (d : PoincareControlR22.ExtinctDecomp) :
    PoincareControlR22.isS3 d ↔
      PoincareControlR5.allSummandsAreS3 (extinctDecompToR5 d) := by
  cases d with
  | mk L k =>
    constructor
    · intro ⟨hOnes, hk0⟩
      exact ⟨hk0, (allOnes_iff_forall_eq_one L).mp hOnes⟩
    · intro ⟨hk0, hall⟩
      exact ⟨(allOnes_iff_forall_eq_one L).mpr hall, hk0⟩

end PoincareControlR44
