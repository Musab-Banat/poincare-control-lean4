# [CONTROL] سجل الليّمات والمبرهنات الموثّقة رسميًا — `LEMMAS_VERIFIED.md`

> **بوابة الصدق:** هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
> **المستودع / الفرع:** `Musab-Banat/poincare-control-lean4` (`exp/poincare-control` @ `c99fd5f`)
> **بوابة Lean 4.36.0:** `COMPILED & AXIOM-VERIFIED` (`CI #36 PASS`، **9/9 مكتبات، 60/60 مبرهنة**، `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، المسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`).

**قاعدة العمل الملزمة (إعادة الاستخدام أولًا):** قبل بدء أي جولة أو صياغة لبنة جديدة، تُراجع هذه القائمة لبناء المسارات المتوازية فوق الليّمات المصرّفة هنا بدل إعادة اكتشافها، وتُعزل أي ليمّا مفيدة من أي محاولة فاشلة فورًا بعد التحقق النظيف.

---

## 1. سجل المبرهنات الـ 60 الموثّقة في CI (`Lean v4.36.0`, `Init`-only)

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتماديات / المسلمات |
|---|---|---|---|---|---|
| 1 | `PoincareControl.ric_traceless_identity` | `(T : Sym3) : 3 * ricNormSq T - scalarCurv T * scalarCurv T = (T.a - T.b)^2 + (T.b - T.c)^2 + (T.c - T.a)^2 + 6 * (T.d^2 + T.e^2 + T.f^2)` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 2 | `PoincareControl.ric_norm_sq_ge_third_R_sq` | `(T : Sym3) : scalarCurv T * scalarCurv T ≤ 3 * ricNormSq T` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `#1`, `int_sq_nonneg`؛ `[propext, Quot.sound]` |
| 3 | `PoincareControl.ric_equality_iff_einstein` | `(T : Sym3) : 3 * ricNormSq T = scalarCurv T * scalarCurv T ↔ isEinstein T` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `#1`, `int_sq_nonneg`, `int_sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 4 | `PoincareControl.d1_comp_d2` | `(x : Chain2) : d1 (d2 x) = Chain0.zero` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `Chain0..2`, `d1`, `d2`؛ `[propext, Quot.sound]` |
| 5 | `PoincareControl.d2_comp_d3` | `(x : Chain3) : d2 (d3 x) = Chain1.zero` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `Chain1..3`, `d2`, `d3`؛ `[propext, Quot.sound]` |
| 6 | `PoincareControl.im_d1_iff_aug_zero` | `(v : Chain0) : (∃ e : Chain1, d1 e = v) ↔ aug v = 0` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `d1`, `aug`؛ `[propext, Classical.choice, Quot.sound]` |
| 7 | `PoincareControl.h1_trivial` | `(e : Chain1) (h : d1 e = Chain0.zero) : ∃ f : Chain2, d2 f = e` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `d1`, `d2`؛ `[propext, Classical.choice, Quot.sound]` |
| 8 | `PoincareControl.h2_trivial` | `(f : Chain2) (h : d2 f = Chain1.zero) : ∃ t : Chain3, d3 t = f` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `d2`, `d3`؛ `[propext, Classical.choice, Quot.sound]` |
| 9 | `PoincareControl.ker_d3_iff_multiple_of_fundamental` | `(y : Chain3) : d3 y = Chain2.zero ↔ ∃ k : Int, y = scale3 k fundamentalCycle3` | `PoincareRicciBrick.lean` | `PASS (CI #36)` | `d3`, `scale3`, `fundamentalCycle3`؛ `[propext, Classical.choice, Quot.sound]` |
| 10 | `PoincareControlR4.hamilton_step_monotone` | `(p q r rNext : Int) (hp : 0 ≤ p) (hq : 0 < q) (hstep : 3*q*r + 2*p*r^2 ≤ 3*q*rNext) : r ≤ rNext` | `PoincareODEComparisonR4.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 11 | `PoincareControlR4.hamilton_lower_bound_preserved` | `(p q c : Int) ... (h0 : c ≤ R 0) (hstep) : ∀ k, c ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #36)` | `#10`؛ `[propext, Quot.sound]` |
| 12 | `PoincareControlR4.hamilton_discrete_comparison` | `(p q : Int) ... (hy0 : 0 ≤ y 0) (h0 : y 0 ≤ R 0) (hy_step) (hR_step) : ∀ k, 0 ≤ y k ∧ y k ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 13 | `PoincareControlR4.hamilton_unit_step_unbounded` | `(R : Nat → Int) (h0 : 2 ≤ R 0) (hstep : ∀ k, 3*R k + 2*(R k)^2 ≤ 3*R (k+1)) : ∀ k : Nat, R 0 + 2*k ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 14 | `PoincareControlR5.trivial_of_retraction_from_trivial` | `{A P : SimpleGroup} (hP : IsTrivialGroup P) (hR : HasRetraction A P) : IsTrivialGroup A` | `PoincareS6FreeProductR5.lean` | `PASS (CI #36)` | بلا أي مسلمات (`0 axioms`) |
| 15 | `PoincareControlR5.no_retraction_Z_from_trivial` | `{P : SimpleGroup} (hP : IsTrivialGroup P) : ¬ Nonempty (HasRetraction ZGroup P)` | `PoincareS6FreeProductR5.lean` | `PASS (CI #36)` | `#14`, `ZGroup_not_trivial`؛ `[propext, Quot.sound]` |
| 16 | `PoincareControlR5.no_retraction_ZMod_from_trivial` | `{P : SimpleGroup} (p : Nat) (hp : 2 ≤ p) (hP : IsTrivialGroup P) : ¬ Nonempty (HasRetraction (ZModGroup p hp) P)` | `PoincareS6FreeProductR5.lean` | `PASS (CI #36)` | `#14`, `ZModGroup_not_trivial`؛ `[propext, Quot.sound]` |
| 17 | `PoincareControlR5.poincareHomologySphere_separates_H1_from_pi1` | `poincareHomologySphere.orderH1 = 1 ∧ poincareHomologySphere.orderPi1 ≠ 1` | `PoincareS6FreeProductR5.lean` | `PASS (CI #36)` | بلا أي مسلمات (`0 axioms`) |
| 18 | `PoincareControlR5.poincare_s6_summand_collapse` | `(d : ConnectedSumDecomp) (hHandles : d.handleCount = 0) (hSpherical) : allSummandsAreS3 d` | `PoincareS6FreeProductR5.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 19 | `PoincareControlR6.hom_kills_commutator` | `{H : AbelianGroup} (φ : P5Hom H) (u uInv v vInv : P5) (hu) (hv) : φ.toFun (comp (comp u v) (comp uInv vInv)) = H.one` | `PoincareA5PerfectR6.lean` | `PASS (CI #36)` | `Init`؛ `[propext]` |
| 20 | `PoincareControlR6.hom_kills_A5_generated` | `{H : AbelianGroup} (φ : P5Hom H) : ∀ g, InA5Gen g → φ.toFun g = H.one` | `PoincareA5PerfectR6.lean` | `PASS (CI #36)` | `#19`, `hom_kills_s5`, `hom_kills_t5`؛ `[propext]` |
| 21 | `PoincareControlR6.A5_nontrivial_and_perfect` | `(∃ g, InA5Gen g ∧ g ≠ id5) ∧ (∀ H φ g, InA5Gen g → φ.toFun g = H.one)` | `PoincareA5PerfectR6.lean` | `PASS (CI #36)` | `#20`, `s5_ne_id5`؛ `[propext]` |
| 22 | `PoincareControlR7.nonneg_curvature_cone_inward` | `(l m n : Int) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) : 0 ≤ dLam ∧ 0 ≤ dMu ∧ 0 ≤ dNu` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 23 | `PoincareControlR7.ricci_nonneg_ordered_inward` | `(l m n : Int) (hlm : m ≤ l) (hmn : n ≤ m) (hric : 0 ≤ m + n) : 0 ≤ dMu + dNu` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 24 | `PoincareControlR7.gap_mu_nu_identity` | `(l m n : Int) : dMu l m n - dNu l m n = (m - n) * (m + n - l)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 25 | `PoincareControlR7.gap_lam_nu_identity` | `(l m n : Int) : dLam l m n - dNu l m n = (l - n) * (l + n - m)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 26 | `PoincareControlR7.scalar_reaction_bridge_identity` | `(l m n : Int) : 6*(dLam + dMu + dNu) - 4*(l + m + n)^2 = (l-m)^2 + (m-n)^2 + (n-l)^2` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 27 | `PoincareControlR7.scalar_reaction_lower_bound` | `(l m n : Int) : 4*(l + m + n)^2 ≤ 6*(dLam + dMu + dNu)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #36)` | `#26`؛ `[propext, Quot.sound]` |
| 28 | `PoincareControlR8.no_zeno_with_inter_surgery_growth` | `(N : Nat) (eps Gtot : Int) (V g : Nat → Int) (hVnonneg) (hGbound) (hstep) : N * eps ≤ V 0 + Gtot` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #36)` | `volume_drop_with_growth_induction`؛ `[propext, Quot.sound]` |
| 29 | `PoincareControlR8.colding_minicozzi_width_decay` | `(delta : Int) (W : Nat → Int) (hdecay : ∀ j, W (j+1) + delta ≤ W j) : ∀ k, W k + k * delta ≤ W 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #36)` | `nat_succ_mul`؛ `[propext, Quot.sound]` |
| 30 | `PoincareControlR8.colding_minicozzi_finite_extinction` | `(K : Nat) (delta : Int) (W : Nat → Int) (hdecay) (hreach : W 0 ≤ K * delta) : W K ≤ 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #36)` | `#29`؛ `[propext, Quot.sound]` |
| 31 | `PoincareControlR8.colding_minicozzi_extinction_by_bound` | `(B : Nat) (delta : Int) (W : Nat → Int) (hdelta : 1 ≤ delta) (hW0 : W 0 ≤ B) (hdecay) : W B ≤ 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #36)` | `#30`؛ `[propext, Quot.sound]` |
| 32 | `PoincareControlR11.sum_ric_eq_scal` | `(l m n : Int) : ric1 l m n + ric2 l m n + ric3 l m n = scal l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 33 | `PoincareControlR11.two_lam_from_ric` | `(l m n : Int) : 2 * l = scal l m n - 2 * ric1 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 34 | `PoincareControlR11.two_mu_from_ric` | `(l m n : Int) : 2 * m = scal l m n - 2 * ric2 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 35 | `PoincareControlR11.two_nu_from_ric` | `(l m n : Int) : 2 * n = scal l m n - 2 * ric3 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 36 | `PoincareControlR11.two_lam_from_ric_only` | `(l m n : Int) : 2 * l = ric2 l m n + ric3 l m n - ric1 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 37 | `PoincareControlR11.two_mu_from_ric_only` | `(l m n : Int) : 2 * m = ric1 l m n + ric3 l m n - ric2 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 38 | `PoincareControlR11.two_nu_from_ric_only` | `(l m n : Int) : 2 * n = ric1 l m n + ric2 l m n - ric3 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 39 | `PoincareControlR11.einstein_3d_iff_const_sectional` | `(l m n : Int) : (ric1 = ric2 ∧ ric2 = ric3) ↔ (l = m ∧ m = n)` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | يجسّر `#3`؛ `[propext, Classical.choice, Quot.sound]` |
| 40 | `PoincareControlR11.ric_sum_of_squares_from_sectional` | `(l m n : Int) : 3*(r1^2 + r2^2 + r3^2) - (r1 + r2 + r3)^2 = (l-m)^2 + (m-n)^2 + (n-l)^2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `sq_add`, `sq_sub`, `sq_two_mul`, `sq_add3`؛ `[propext, Quot.sound]` |
| 41 | `PoincareControlR11.pinching_scalar_lower_bound` | `(l m n : Int) (hnm : n ≤ m) (hml : m ≤ l) : 6 * n ≤ scal l m n ∧ scal l m n - 6 * n = 2*(l - n) + 2*(m - n)` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 42 | `PoincareControlR11.pinching_ratio_improves_on_growth` | `(R1 R2 k n : Int) ... (hgrow : R1 ≤ R2) (hpinch : k * (-n) ≤ R1) : k * (-n) ≤ R2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Int.le_trans`؛ `[propext]` |
| 43 | `PoincareControlR11.pinching_ratio_improves_on_growth_nonneg` | `(R1 R2 k n : Int) ... (hk : 0 ≤ k) (hn : n ≤ 0) (hpinch) : 0 ≤ k * (-n) ∧ k * (-n) ≤ R2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #36)` | `Int.mul_nonneg`, `Int.le_trans`؛ `[propext, Quot.sound]` |
| 44 | `PoincareControlR12.fIntegrand_nonneg` | `(S : Sym3R12) : 0 ≤ fIntegrand S` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `sq_nonneg`؛ `[propext, Quot.sound]` |
| 45 | `PoincareControlR12.fIntegrand_eq_zero_iff_steady_soliton` | `(S : Sym3R12) : fIntegrand S = 0 ↔ (S.a = 0 ∧ ... ∧ S.f = 0)` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `sq_nonneg`, `sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 46 | `PoincareControlR12.wIntegrand_nonneg` | `(s : Int) (S : Sym3R12) : 0 ≤ wIntegrand s S` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `sq_nonneg`؛ `[propext, Quot.sound]` |
| 47 | `PoincareControlR12.wIntegrand_eq_zero_iff_shrinking_soliton` | `(s : Int) (S : Sym3R12) : wIntegrand s S = 0 ↔ (s*S.a = 1 ∧ s*S.b = 1 ∧ s*S.c = 1 ∧ s*S.d = 0 ∧ s*S.e = 0 ∧ s*S.f = 0)` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `sq_nonneg`, `sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 48 | `PoincareControlR12.nonneg_curvature_cone_convex` | `(w1 w2 l1 m1 n1 l2 m2 n2 : Int) (hw1 hw2 hl1 hm1 hn1 hl2 hm2 hn2) : 0 ≤ w1*l1 + w2*l2 ∧ ...` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `Int.mul_nonneg`؛ `[propext, Quot.sound]` |
| 49 | `PoincareControlR12.ricci_nonneg_cone_convex` | `(w1 w2 l1 m1 n1 l2 m2 n2 : Int) (hw1 hw2 hmn1 hln1 hlm1 hmn2 hln2 hlm2) : 0 ≤ (w1*m1 + w2*m2) + (w1*n1 + w2*n2) ∧ ...` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `Int.mul_nonneg`, `Int.mul_add`؛ `[propext, Quot.sound]` |
| 50 | `PoincareControlR12.pinching_cone_convex` | `(w1 w2 k n1 n2 R1 R2 : Int) (hw1 hw2) (h1 : k*(-n1) ≤ R1) (h2 : k*(-n2) ≤ R2) : k*(-(w1*n1 + w2*n2)) ≤ w1*R1 + w2*R2` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | `mul_neg_mul_comm`, `Int.mul_le_mul_of_nonneg_left`؛ `[propext]` |
| 51 | `PoincareControlR12.einstein_3d_preserved_under_scaling` | `(c r1 r2 r3 : Int) (h : r1 = r2 ∧ r2 = r3) : c * r1 = c * r2 ∧ c * r2 = c * r3` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #36)` | بلا أي مسلمات (`0 axioms`) |
| 52 | `PoincareControlR13.sep_preserves_simply_connected` | `(s : SurgeryState) (h : s.badPi1 = 0) : (applyOp .sep s).badPi1 = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | بلا أي مسلمات (`0 axioms`) |
| 53 | `PoincareControlR13.handle_decreases_handles` | `(s : SurgeryState) (h : 1 ≤ s.handles) : (applyOp .handle s).handles + 1 = s.handles` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 54 | `PoincareControlR13.applyOp_preserves_badPi1` | `(op : SurgeryOp) (s : SurgeryState) : (applyOp op s).badPi1 = s.badPi1` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | بلا أي مسلمات (`0 axioms`) |
| 55 | `PoincareControlR13.applyOps_preserves_simply_connected` | `(ops : List SurgeryOp) (s : SurgeryState) (h : s.badPi1 = 0) : (applyOps ops s).badPi1 = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `#54`؛ بلا أي مسلمات (`0 axioms`) |
| 56 | `PoincareControlR13.applyOps_preserves_zero_handles` | `(ops : List SurgeryOp) (s : SurgeryState) (h : s.handles = 0) : (applyOps ops s).handles = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `Init`؛ `[propext, Quot.sound]` |
| 57 | `PoincareControlR13.neckVolRemoved_pos` | `(L r : Int) (hL : 1 ≤ L) (hr : 1 ≤ r) : 16 ≤ neckVolRemoved L r` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `Int.mul_le_mul_of_nonneg_left/right`؛ `[propext, Quot.sound]` |
| 58 | `PoincareControlR13.neckVolRemoved_mono_length` | `(L1 L2 r : Int) (hr : 1 ≤ r) (hL : L1 ≤ L2) : neckVolRemoved L1 r ≤ neckVolRemoved L2 r` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `Int.mul_le_mul_of_nonneg_right`؛ `[propext, Quot.sound]` |
| 59 | `PoincareControlR13.cap_glue_preserves_pinching` | `(w1 w2 k n nc R Rc : Int) (hw1 hw2 hk hnc hRc) (hpinch : k*(-n) ≤ R) : k*(-(w1*n + w2*nc)) ≤ w1*R + w2*Rc` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `Int.mul_neg`, `Int.add_le_add`؛ `[propext, Quot.sound]` |
| 60 | `PoincareControlR13.surgery_count_bound_from_neck` | `(N L r budget : Int) (hN hL hr) (hbud : N * neckVolRemoved L r ≤ budget) : 16 * N ≤ budget` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #36)` | `#57`؛ `[propext, Quot.sound]` |

---

## 2. العوائق المرفوضة وحدود النطاق (كي لا تُكرَّر في الجولات القادمة)

- **فصل حقول `structure` بـ `;` على سطر واحد في Lean 4.36.0** ← مرفوض (`unexpected token ';'` في CI #3). الحل: كل حقل في سطر مستقل.
- **تمرير عدد مجرّد `1` لدالة تتوقع `ZGroup.carrier` أو استخدام `dif_pos`/`dif_neg` مع `simp`** ← مرفوض في Lean 4.36.0 (CI #3/#4). الحل: `(1 : Int)` و`simp [hx]`.
- **تكرار `Int.mul_add` مرتين داخل `rw` عند تطابق النمطين معًا** ← مرفوض (`Did not find an occurrence` في CI #21 داخل `sq_two_mul`). الحل: استدعاء `Int.mul_add` مرة واحدة فقط.
- **رفع ملفات `.toml` و`.sh` عبر واجهة GitHub Upload** ← مرفوض بسبب فلتر MIME. الحل: التعديل المباشر في محرر GitHub (`Edit this file`).
- **إسقاط فرضية $\pi_1(M)=1$ والاكتفاء بـ $H_*(M) \cong H_*(S^3)$** ← مرفوض (المثال المضاد: كرة بوانكاريه التماثلية $S^3/I^*$).
- **الخلط بين حدّ عرض الحلقات $-2\pi$ (Perelman III) وحدّ عرض مسح الكرات $-4\pi$ (Colding–Minicozzi 2008)** ← مرفوض؛ يجب فصلهما مع ذكر تصحيح Morgan–Tian (2015) للفصل 19.
- **`[SCOPE-BOUNDARY | S1]` تعميم «أينشتاين $\implies$ انحناء مقطعي ثابت» إلى $n \ge 4$** ← مرفوض؛ مثال مضاد صريح في $n=4$: $S^2(1) \times S^2(1)$ يحقق $\mathrm{Ric}=g$ لكن $K_{12}=1 \neq 0=K_{13}$ بسبب 10 درجات حرية لموتر فايل ($\dim W = 10$).
- **`[SCOPE-BOUNDARY | S5]` تطبيق فناء Colding–Minicozzi على متعددات 3D لاكروية ($T^3$ أو الزائدية $M^3$)** ← مرفوض؛ لأن $\pi_3(M)=0$ فتكون عمليات المسح تافهة ($W=0$).
- **`[MATHLIB4-TRAP]` الخلط بين `Mathlib.CategoryTheory.Limits.VanKampen` ومبرهنة Seifert–van Kampen الطوبولوجية** ← مرفوض؛ الوحدة التصنيفية لا تعطي pushout لـ `FundamentalGroupoid` لغطاء مفتوح $U \cup V$.
- **`[DEAD-END | S2]` الاكتفاء برتابة دالة $\mathcal{F}$ لاستبعاد الانهيار المحلي ($\kappa$-collapsing)** ← مرفوض بمثال سوليتون السيجار المستقر $\Sigma^2\times\mathbb{R}$ ($\mathrm{Ric}+\nabla^2 f=0 \implies \frac{d\mathcal{F}}{dt}=0$، ومع ذلك $\mathrm{Vol}(B(x,R))/R^3 \sim \pi^2/R \to 0$). يجب الاعتماد على $\mathcal{W}$-إنتروبي / الحجم المختزل $\tilde{V}(\tau)$.
- **`[DEAD-END | S1]` استخدام حدود انحناء أو مناطق قرص غير محدبة في مبدأ القيمة العظمى المؤتري لهاملتون** ← مرفوض لأن حد الانتشار $\Delta\mathrm{Rm}$ لا يحافظ على ثبات المجموعات غير المحدبة؛ الشرط الجبري اللازم هو التحدّب (المتحقق خطيًا في المخاريط الثلاثة وغير خطيًا في منحنى هاملتون–آيفي عبر $h''(x)=1/x>0$).
- **`[DEAD-END | S3]` إجراء الجراحة عند مقياس اعتباطي $\delta$ دون مبرهنة الجوار المعياري والتسلسل $\delta(t) \ll r(t)$** ← مرفوض؛ يكسر شرط Hamilton–Ivey أو يفقد الحدّ الأدنى المنتظم لانخفاض الحجم $\varepsilon_{\text{vol}}(r,\delta)>0$، ما يهدد بتراكم زينو لجراحات لانهائية في زمن منتهٍ.
- **`[DEAD-END | S4]` الخلط بين جراحة $S^2$ (بُعد مرافق $1$، $\pi_1(S^2)=1$، تحفظ الترابط البسيط) وجراحة $S^1$ (بُعد مرافق $2$، Dehn surgery)** ← مرفوض؛ جراحة $S^1$ تُدخل مولّدات وعلاقات جديدة في $\pi_1$ وتُغيّر التماثل جذريًا فلا تحفظ $\pi_1=1$.
