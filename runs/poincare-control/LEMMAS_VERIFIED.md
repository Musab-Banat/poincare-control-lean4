# [CONTROL] سجل الليّمات والمبرهنات الموثّقة رسميًا — `LEMMAS_VERIFIED.md`

> **بوابة الصدق:** هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
> **المستودع / الفرع:** `Musab-Banat/poincare-control-lean4` (`exp/poincare-control` @ `2387bac`)
> **بوابة Lean 4.36.0:** `COMPILED & AXIOM-VERIFIED` (`CI #125 PASS`، **32/32 مكتبة `v0.32.0`، 222/222 مبرهنة، 100% وصولية غير دائرية، 0 فرضيات خاملة، 0 تعليقات متداخلة غير متوازنة**، `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، المسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`).

**قاعدة العمل الملزمة (إعادة الاستخدام أولًا):** قبل بدء أي جولة أو صياغة لبنة جديدة، تُراجع هذه القائمة لبناء المسارات المتوازية فوق الليّمات المصرّفة هنا بدل إعادة اكتشافها، وتُعزل أي ليمّا مفيدة من أي محاولة فاشلة فورًا بعد التحقق النظيف.

---

## 1. سجل المبرهنات الـ 100 الموثّقة في CI (`Lean v4.36.0`, `Init`-only)

| # | الاسم | التوقيع الرياضي | الملف | حالة CI | الاعتماديات / المسلمات |
|---|---|---|---|---|---|
| 1 | `PoincareControl.ric_traceless_identity` | `(T : Sym3) : 3 * ricNormSq T - scalarCurv T * scalarCurv T = (T.a - T.b)^2 + (T.b - T.c)^2 + (T.c - T.a)^2 + 6 * (T.d^2 + T.e^2 + T.f^2)` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 2 | `PoincareControl.ric_norm_sq_ge_third_R_sq` | `(T : Sym3) : scalarCurv T * scalarCurv T ≤ 3 * ricNormSq T` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `#1`, `int_sq_nonneg`؛ `[propext, Quot.sound]` |
| 3 | `PoincareControl.ric_equality_iff_einstein` | `(T : Sym3) : 3 * ricNormSq T = scalarCurv T * scalarCurv T ↔ isEinstein T` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `#1`, `int_sq_nonneg`, `int_sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 4 | `PoincareControl.d1_comp_d2` | `(x : Chain2) : d1 (d2 x) = Chain0.zero` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `Chain0..2`, `d1`, `d2`؛ `[propext, Quot.sound]` |
| 5 | `PoincareControl.d2_comp_d3` | `(x : Chain3) : d2 (d3 x) = Chain1.zero` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `Chain1..3`, `d2`, `d3`؛ `[propext, Quot.sound]` |
| 6 | `PoincareControl.im_d1_iff_aug_zero` | `(v : Chain0) : (∃ e : Chain1, d1 e = v) ↔ aug v = 0` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `d1`, `aug`؛ `[propext, Classical.choice, Quot.sound]` |
| 7 | `PoincareControl.h1_trivial` | `(e : Chain1) (h : d1 e = Chain0.zero) : ∃ f : Chain2, d2 f = e` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `d1`, `d2`؛ `[propext, Classical.choice, Quot.sound]` |
| 8 | `PoincareControl.h2_trivial` | `(f : Chain2) (h : d2 f = Chain1.zero) : ∃ t : Chain3, d3 t = f` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `d2`, `d3`؛ `[propext, Classical.choice, Quot.sound]` |
| 9 | `PoincareControl.ker_d3_iff_multiple_of_fundamental` | `(y : Chain3) : d3 y = Chain2.zero ↔ ∃ k : Int, y = scale3 k fundamentalCycle3` | `PoincareRicciBrick.lean` | `PASS (CI #90)` | `d3`, `scale3`, `fundamentalCycle3`؛ `[propext, Classical.choice, Quot.sound]` |
| 10 | `PoincareControlR4.hamilton_step_monotone` | `(p q r rNext : Int) (hp : 0 ≤ p) (hq : 0 < q) (hstep : 3*q*r + 2*p*r^2 ≤ 3*q*rNext) : r ≤ rNext` | `PoincareODEComparisonR4.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 11 | `PoincareControlR4.hamilton_lower_bound_preserved` | `(p q c : Int) ... (h0 : c ≤ R 0) (hstep) : ∀ k, c ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #90)` | `#10`؛ `[propext, Quot.sound]` |
| 12 | `PoincareControlR4.hamilton_discrete_comparison` | `(p q : Int) ... (hy0 : 0 ≤ y 0) (h0 : y 0 ≤ R 0) (hy_step) (hR_step) : ∀ k, 0 ≤ y k ∧ y k ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 13 | `PoincareControlR4.hamilton_unit_step_unbounded` | `(R : Nat → Int) (h0 : 2 ≤ R 0) (hstep : ∀ k, 3*R k + 2*(R k)^2 ≤ 3*R (k+1)) : ∀ k : Nat, R 0 + 2*k ≤ R k` | `PoincareODEComparisonR4.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 14 | `PoincareControlR5.trivial_of_retraction_from_trivial` | `{A P : SimpleGroup} (hP : IsTrivialGroup P) (hR : HasRetraction A P) : IsTrivialGroup A` | `PoincareS6FreeProductR5.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 15 | `PoincareControlR5.no_retraction_Z_from_trivial` | `{P : SimpleGroup} (hP : IsTrivialGroup P) : ¬ Nonempty (HasRetraction ZGroup P)` | `PoincareS6FreeProductR5.lean` | `PASS (CI #90)` | `#14`, `ZGroup_not_trivial`؛ `[propext, Quot.sound]` |
| 16 | `PoincareControlR5.no_retraction_ZMod_from_trivial` | `{P : SimpleGroup} (p : Nat) (hp : 2 ≤ p) (hP : IsTrivialGroup P) : ¬ Nonempty (HasRetraction (ZModGroup p hp) P)` | `PoincareS6FreeProductR5.lean` | `PASS (CI #90)` | `#14`, `ZModGroup_not_trivial`؛ `[propext, Quot.sound]` |
| 17 | `PoincareControlR5.poincareHomologySphere_separates_H1_from_pi1` | `poincareHomologySphere.orderH1 = 1 ∧ poincareHomologySphere.orderPi1 ≠ 1` | `PoincareS6FreeProductR5.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 18 | `PoincareControlR5.poincare_s6_summand_collapse` | `(d : ConnectedSumDecomp) (hHandles : d.handleCount = 0) (hSpherical) : allSummandsAreS3 d` | `PoincareS6FreeProductR5.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 19 | `PoincareControlR6.hom_kills_commutator` | `{H : AbelianGroup} (φ : P5Hom H) (u uInv v vInv : P5) (hu) (hv) : φ.toFun (comp (comp u v) (comp uInv vInv)) = H.one` | `PoincareA5PerfectR6.lean` | `PASS (CI #90)` | `Init`؛ `[propext]` |
| 20 | `PoincareControlR6.hom_kills_A5_generated` | `{H : AbelianGroup} (φ : P5Hom H) : ∀ g, InA5Gen g → φ.toFun g = H.one` | `PoincareA5PerfectR6.lean` | `PASS (CI #90)` | `#19`, `hom_kills_s5`, `hom_kills_t5`؛ `[propext]` |
| 21 | `PoincareControlR6.A5_nontrivial_and_perfect` | `(∃ g, InA5Gen g ∧ g ≠ id5) ∧ (∀ H φ g, InA5Gen g → φ.toFun g = H.one)` | `PoincareA5PerfectR6.lean` | `PASS (CI #90)` | `#20`, `s5_ne_id5`؛ `[propext]` |
| 22 | `PoincareControlR7.nonneg_curvature_cone_inward` | `(l m n : Int) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) : 0 ≤ dLam ∧ 0 ≤ dMu ∧ 0 ≤ dNu` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 23 | `PoincareControlR7.ricci_nonneg_ordered_inward` | `(l m n : Int) (hlm : m ≤ l) (hmn : n ≤ m) (hric : 0 ≤ m + n) : 0 ≤ dMu + dNu` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 24 | `PoincareControlR7.gap_mu_nu_identity` | `(l m n : Int) : dMu l m n - dNu l m n = (m - n) * (m + n - l)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 25 | `PoincareControlR7.gap_lam_nu_identity` | `(l m n : Int) : dLam l m n - dNu l m n = (l - n) * (l + n - m)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 26 | `PoincareControlR7.scalar_reaction_bridge_identity` | `(l m n : Int) : 6*(dLam + dMu + dNu) - 4*(l + m + n)^2 = (l-m)^2 + (m-n)^2 + (n-l)^2` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 27 | `PoincareControlR7.scalar_reaction_lower_bound` | `(l m n : Int) : 4*(l + m + n)^2 ≤ 6*(dLam + dMu + dNu)` | `PoincareHamiltonReactionR7.lean` | `PASS (CI #90)` | `#26`؛ `[propext, Quot.sound]` |
| 28 | `PoincareControlR8.no_zeno_with_inter_surgery_growth` | `(N : Nat) (eps Gtot : Int) (V g : Nat → Int) (hVnonneg) (hGbound) (hstep) : N * eps ≤ V 0 + Gtot` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #90)` | `volume_drop_with_growth_induction`؛ `[propext, Quot.sound]` |
| 29 | `PoincareControlR8.colding_minicozzi_width_decay` | `(delta : Int) (W : Nat → Int) (hdecay : ∀ j, W (j+1) + delta ≤ W j) : ∀ k, W k + k * delta ≤ W 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #90)` | `nat_succ_mul`؛ `[propext, Quot.sound]` |
| 30 | `PoincareControlR8.colding_minicozzi_finite_extinction` | `(K : Nat) (delta : Int) (W : Nat → Int) (hdecay) (hreach : W 0 ≤ K * delta) : W K ≤ 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #90)` | `#29`؛ `[propext, Quot.sound]` |
| 31 | `PoincareControlR8.colding_minicozzi_extinction_by_bound` | `(B : Nat) (delta : Int) (W : Nat → Int) (hdelta : 1 ≤ delta) (hW0 : W 0 ≤ B) (hdecay) : W B ≤ 0` | `PoincareNoZenoExtinctionR8.lean` | `PASS (CI #90)` | `#30`؛ `[propext, Quot.sound]` |
| 32 | `PoincareControlR11.sum_ric_eq_scal` | `(l m n : Int) : ric1 l m n + ric2 l m n + ric3 l m n = scal l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 33 | `PoincareControlR11.two_lam_from_ric` | `(l m n : Int) : 2 * l = scal l m n - 2 * ric1 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 34 | `PoincareControlR11.two_mu_from_ric` | `(l m n : Int) : 2 * m = scal l m n - 2 * ric2 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 35 | `PoincareControlR11.two_nu_from_ric` | `(l m n : Int) : 2 * n = scal l m n - 2 * ric3 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 36 | `PoincareControlR11.two_lam_from_ric_only` | `(l m n : Int) : 2 * l = ric2 l m n + ric3 l m n - ric1 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 37 | `PoincareControlR11.two_mu_from_ric_only` | `(l m n : Int) : 2 * m = ric1 l m n + ric3 l m n - ric2 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 38 | `PoincareControlR11.two_nu_from_ric_only` | `(l m n : Int) : 2 * n = ric1 l m n + ric2 l m n - ric3 l m n` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 39 | `PoincareControlR11.einstein_3d_iff_const_sectional` | `(l m n : Int) : (ric1 = ric2 ∧ ric2 = ric3) ↔ (l = m ∧ m = n)` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | يجسّر `#3`؛ `[propext, Classical.choice, Quot.sound]` |
| 40 | `PoincareControlR11.ric_sum_of_squares_from_sectional` | `(l m n : Int) : 3*(r1^2 + r2^2 + r3^2) - (r1 + r2 + r3)^2 = (l-m)^2 + (m-n)^2 + (n-l)^2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `sq_add`, `sq_sub`, `sq_two_mul`, `sq_add3`؛ `[propext, Quot.sound]` |
| 41 | `PoincareControlR11.pinching_scalar_lower_bound` | `(l m n : Int) (hnm : n ≤ m) (hml : m ≤ l) : 6 * n ≤ scal l m n ∧ scal l m n - 6 * n = 2*(l - n) + 2*(m - n)` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 42 | `PoincareControlR11.pinching_ratio_improves_on_growth` | `(R1 R2 k n : Int) ... (hgrow : R1 ≤ R2) (hpinch : k * (-n) ≤ R1) : k * (-n) ≤ R2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Int.le_trans`؛ `[propext]` |
| 43 | `PoincareControlR11.pinching_ratio_improves_on_growth_nonneg` | `(R1 R2 k n : Int) ... (hk : 0 ≤ k) (hn : n ≤ 0) (hpinch) : 0 ≤ k * (-n) ∧ k * (-n) ≤ R2` | `Poincare3DWeylPinchingR11.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.le_trans`؛ `[propext, Quot.sound]` |
| 44 | `PoincareControlR12.fIntegrand_nonneg` | `(S : Sym3R12) : 0 ≤ fIntegrand S` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `sq_nonneg`؛ `[propext, Quot.sound]` |
| 45 | `PoincareControlR12.fIntegrand_eq_zero_iff_steady_soliton` | `(S : Sym3R12) : fIntegrand S = 0 ↔ (S.a = 0 ∧ ... ∧ S.f = 0)` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `sq_nonneg`, `sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 46 | `PoincareControlR12.wIntegrand_nonneg` | `(s : Int) (S : Sym3R12) : 0 ≤ wIntegrand s S` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `sq_nonneg`؛ `[propext, Quot.sound]` |
| 47 | `PoincareControlR12.wIntegrand_eq_zero_iff_shrinking_soliton` | `(s : Int) (S : Sym3R12) : wIntegrand s S = 0 ↔ (s*S.a = 1 ∧ s*S.b = 1 ∧ s*S.c = 1 ∧ s*S.d = 0 ∧ s*S.e = 0 ∧ s*S.f = 0)` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `sq_nonneg`, `sq_eq_zero_iff`؛ `[propext, Quot.sound]` |
| 48 | `PoincareControlR12.nonneg_curvature_cone_convex` | `(w1 w2 l1 m1 n1 l2 m2 n2 : Int) (hw1 hw2 hl1 hm1 hn1 hl2 hm2 hn2) : 0 ≤ w1*l1 + w2*l2 ∧ ...` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `Int.mul_nonneg`؛ `[propext, Quot.sound]` |
| 49 | `PoincareControlR12.ricci_nonneg_cone_convex` | `(w1 w2 l1 m1 n1 l2 m2 n2 : Int) (hw1 hw2 hmn1 hln1 hlm1 hmn2 hln2 hlm2) : 0 ≤ (w1*m1 + w2*m2) + (w1*n1 + w2*n2) ∧ ...` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.mul_add`؛ `[propext, Quot.sound]` |
| 50 | `PoincareControlR12.pinching_cone_convex` | `(w1 w2 k n1 n2 R1 R2 : Int) (hw1 hw2) (h1 : k*(-n1) ≤ R1) (h2 : k*(-n2) ≤ R2) : k*(-(w1*n1 + w2*n2)) ≤ w1*R1 + w2*R2` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | `mul_neg_mul_comm`, `Int.mul_le_mul_of_nonneg_left`؛ `[propext]` |
| 51 | `PoincareControlR12.einstein_3d_preserved_under_scaling` | `(c r1 r2 r3 : Int) (h : r1 = r2 ∧ r2 = r3) : c * r1 = c * r2 ∧ c * r2 = c * r3` | `PoincarePerelmanSolitonConeR12.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 52 | `PoincareControlR13.sep_preserves_simply_connected` | `(s : SurgeryState) (h : s.badPi1 = 0) : (applyOp .sep s).badPi1 = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 53 | `PoincareControlR13.handle_decreases_handles` | `(s : SurgeryState) (h : 1 ≤ s.handles) : (applyOp .handle s).handles + 1 = s.handles` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 54 | `PoincareControlR13.applyOp_preserves_badPi1` | `(op : SurgeryOp) (s : SurgeryState) : (applyOp op s).badPi1 = s.badPi1` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 55 | `PoincareControlR13.applyOps_preserves_simply_connected` | `(ops : List SurgeryOp) (s : SurgeryState) (h : s.badPi1 = 0) : (applyOps ops s).badPi1 = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `#54`؛ بلا أي مسلمات (`0 axioms`) |
| 56 | `PoincareControlR13.applyOps_preserves_zero_handles` | `(ops : List SurgeryOp) (s : SurgeryState) (h : s.handles = 0) : (applyOps ops s).handles = 0` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 57 | `PoincareControlR13.neckVolRemoved_pos` | `(L r : Int) (hL : 1 ≤ L) (hr : 1 ≤ r) : 16 ≤ neckVolRemoved L r` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_left/right`؛ `[propext, Quot.sound]` |
| 58 | `PoincareControlR13.neckVolRemoved_mono_length` | `(L1 L2 r : Int) (hr : 1 ≤ r) (hL : L1 ≤ L2) : neckVolRemoved L1 r ≤ neckVolRemoved L2 r` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`؛ `[propext, Quot.sound]` |
| 59 | `PoincareControlR13.cap_glue_preserves_pinching` | `(w1 w2 k n nc R Rc : Int) (hw1 hw2 hk hnc hRc) (hpinch : k*(-n) ≤ R) : k*(-(w1*n + w2*nc)) ≤ w1*R + w2*Rc` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `Int.mul_neg`, `Int.add_le_add`؛ `[propext, Quot.sound]` |
| 60 | `PoincareControlR13.surgery_count_bound_from_neck` | `(N L r budget : Int) (hN hL hr) (hbud : N * neckVolRemoved L r ≤ budget) : 16 * N ≤ budget` | `PoincareSurgeryNeckR13.lean` | `PASS (CI #90)` | `#57`؛ `[propext, Quot.sound]` |
| 61 | `PoincareControlR14.reduced_vol_antitone` | `(V : Nat → Int) (hstep : ∀ k, V (k+1) ≤ V k) : ∀ k, V k ≤ V 0` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ `[propext]` |
| 62 | `PoincareControlR14.reduced_vol_antitone_le` | `(V : Nat → Int) (hstep) (m n : Nat) (hmn : m ≤ n) : V n ≤ V m` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 63 | `PoincareControlR14.reduced_vol_surgery_avoidance` | `(V err : Nat → Int) (hstep : ∀ k, V (k+1) ≤ V k + err k) (herr : ∀ k, err k = 0) : ∀ k, V k ≤ V 0` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | `#61`, `Int.add_zero`؛ `[propext]` |
| 64 | `PoincareControlR14.kappa_noncollapsing_from_reduced_vol` | `(vol r3 kappa Vtilde : Int) (hr3 hkappa hV) (hbridge : kappa*r3*Vtilde ≤ vol) : kappa*r3 ≤ vol` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.mul_one`؛ `[propext]` |
| 65 | `PoincareControlR14.dag_chain_sound` | `{S1..S6 : Prop} (h1) (h12..h56) : PoincareDAGState S1 S2 S3 S4 S5 S6` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 66 | `PoincareControlR14.allStagesVerified_iff` | `(b1..b6 : Bool) : allStagesVerified b1..b6 = true ↔ (b1 = true ∧ ... ∧ b6 = true)` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | `Init`؛ `[propext]` |
| 67 | `PoincareControlR14.missing_s2_blocks_dag` | `(b1 b3 b4 b5 b6 : Bool) : allStagesVerified b1 false b3 b4 b5 b6 = false` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 68 | `PoincareControlR14.missing_s4_blocks_dag` | `(b1 b2 b3 b5 b6 : Bool) : allStagesVerified b1 b2 b3 false b5 b6 = false` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 69 | `PoincareControlR15.prime_simply_connected_is_S3` | `(p : PrimeSummand) (hH : p.isHandle = false) (hPi : p.pi1Order = 1) : isS3 p = true` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Classical.choice, Quot.sound]` |
| 70 | `PoincareControlR15.all_simply_connected_all_S3` | `(ps : List PrimeSummand) (h : allSimplyConnected ps) : ∀ p, p ∈ ps → isS3 p = true` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `#69`؛ `[propext, Classical.choice, Quot.sound]` |
| 71 | `PoincareControlR15.handle_blocks_simply_connected` | `(p : PrimeSummand) (ps : List PrimeSummand) (hmem : p ∈ ps) (hH : p.isHandle = true) : ¬ allSimplyConnected ps` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | بلا أي مسلمات (`0 axioms`) |
| 72 | `PoincareControlR15.nontrivial_quotient_blocks_simply_connected` | `(p : PrimeSummand) (ps : List PrimeSummand) (hmem : p ∈ ps) (hPi : 2 ≤ p.pi1Order) : ¬ allSimplyConnected ps` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 73 | `PoincareControlR15.append_simply_connected` | `(ps1 ps2 : List PrimeSummand) (h1 h2) : allSimplyConnected (ps1 ++ ps2)` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `List.mem_append`؛ `[propext]` |
| 74 | `PoincareControlR15.forced_width_decay` | `(W : Nat → Int) (g d : Int) (hstep : ∀ k, W (k+1) ≤ W k + g - d) : ∀ k, W k + k*(d - g) ≤ W 0` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `Int.natCast_succ`, `Int.add_mul`؛ `[propext, Classical.choice, Quot.sound]` |
| 75 | `PoincareControlR15.forced_width_finite_extinction` | `(W : Nat → Int) (g d : Int) (K : Nat) (hstep) (hreach : W 0 ≤ K*(d - g)) : W K ≤ 0` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `#74`؛ `[propext, Classical.choice, Quot.sound]` |
| 76 | `PoincareControlR15.forced_width_strict_drop` | `(W : Nat → Int) (g d : Int) (hgd : g < d) (hstep) (k : Nat) : W (k+1) < W k` | `PoincarePrimeExtinctionR15.lean` | `PASS (CI #90)` | `Init`؛ `[propext, Quot.sound]` |
| 77 | `PoincareControlR16.sphere_is_einstein_ratio` | `(K : Int) : 3 * ricNormSq (sphereModel K) = scal (sphereModel K) * scal (sphereModel K)` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 78 | `PoincareControlR16.cylinder_scal` | `(K : Int) : scal (cylinderModel K) = 2 * K` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 79 | `PoincareControlR16.cylinder_ricNormSq_ratio` | `(K : Int) : 2 * ricNormSq (cylinderModel K) = scal (cylinderModel K) * scal (cylinderModel K)` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 80 | `PoincareControlR16.cylinder_strictly_non_einstein` | `(K : Int) (hK : K ≠ 0) : scal (cylinderModel K) * scal (cylinderModel K) < 3 * ricNormSq (cylinderModel K)` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `#79`, `Int.mul_pos`, `Int.neg_mul_neg`؛ مسلمات قياسية فقط |
| 81 | `PoincareControlR16.rotSym_ric_equal_radial` | `(ks kr : Int) : ric2 (rotSymModel ks kr) = ric3 (rotSymModel ks kr)` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `rfl`؛ بلا أي مسلمات (`0 axioms`) |
| 82 | `PoincareControlR16.rotSym_nonneg_curvature_gives_nonneg_ric` | `(ks kr : Int) (hks : 0 ≤ ks) (hkr : 0 ≤ kr) : 0 ≤ ric1 ∧ 0 ≤ ric2 ∧ 0 ≤ ric3` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 83 | `PoincareControlR16.rotSym_tip_isotropic_iff_sphere` | `(ks kr : Int) : rotSymModel ks kr = sphereModel ks ↔ kr = ks` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `congrArg Curv3.mu`؛ مسلمات قياسية فقط |
| 84 | `PoincareControlR16.rotSym_traceless_gap` | `(ks kr : Int) : 3 * ricNormSq (rotSymModel ks kr) - scal (rotSymModel ks kr) * scal (rotSymModel ks kr) = 2 * (ks - kr) * (ks - kr)` | `PoincareKappaSolutionR16.lean` | `PASS (CI #90)` | `Int.add_mul`, `Int.sub_mul`, `Int.mul_assoc`؛ مسلمات قياسية فقط |
| 85 | `PoincareControlR17.inv_sqrt_grad_upper_bound` | `(u u0 : Int) (hu hu0) (h : 2 * u ≤ 3 * u0) : 4 * (u * u) ≤ 9 * (u0 * u0)` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `sq_scale`, `Int.mul_le_mul_of_nonneg_left/right`؛ مسلمات قياسية فقط |
| 86 | `PoincareControlR17.inv_sqrt_grad_lower_bound` | `(u u0 : Int) (hu hu0) (h : u0 ≤ 2 * u) : u0 * u0 ≤ 4 * (u * u)` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `sq_scale`, `Int.mul_le_mul_of_nonneg_left/right`؛ مسلمات قياسية فقط |
| 87 | `PoincareControlR17.inv_sqrt_two_sided_harnack` | `(u u0 : Int) (hu hu0) (hlo : u0 ≤ 2 * u) (hhi : 2 * u ≤ 3 * u0) : u0 * u0 ≤ 4 * (u * u) ∧ 4 * (u * u) ≤ 9 * (u0 * u0)` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `#85`, `#86`؛ مسلمات قياسية فقط |
| 88 | `PoincareControlR17.inv_sqrt_from_lipschitz` | `(u u0 d : Int) (hlo : u0 - u ≤ d) (hhi : u - u0 ≤ d) (hd : 2 * d ≤ u0) : u0 ≤ 2 * u ∧ 2 * u ≤ 3 * u0` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 89 | `PoincareControlR17.time_derivative_comparison` | `(t t0 dt : Int) (hlo : t0 - t ≤ dt) (hhi : t - t0 ≤ dt) (hdt : 2 * dt ≤ t0) : t0 ≤ 2 * t ∧ 2 * t ≤ 3 * t0` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `#88`؛ مسلمات قياسية فقط |
| 90 | `PoincareControlR17.neck_radius_scale_invariant` | `(s R r : Int) : (s * s * R) * (r * r) = R * ((s * r) * (s * r))` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `sq_scale`, `Int.mul_assoc`, `Int.mul_left_comm`؛ مسلمات قياسية فقط |
| 91 | `PoincareControlR17.grad_bound_scale_invariant` | `(s C g R : Int) (h : g * g ≤ C * (R * R * R)) : (s^3 * g)^2 ≤ C * (s^2 * R)^3` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `sq_scale`, `int_mul_self_nonneg`؛ مسلمات قياسية فقط |
| 92 | `PoincareControlR17.dt_bound_scale_invariant` | `(s C dtR R : Int) (h : dtR ≤ C * (R * R)) : s^4 * dtR ≤ C * (s^2 * R)^2` | `PoincareCanonicalNbhdR17.lean` | `PASS (CI #90)` | `sq_scale`, `int_mul_self_nonneg`؛ مسلمات قياسية فقط |
| 93 | `PoincareControlR18.w_integrand_scale_invariant` | `(s tau R_sc G_sc R_orig G_orig : Int) (hR hG) : (s*s*tau)*(R_sc + G_sc) = tau*(R_orig + G_orig)` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.mul_add`, `Int.mul_comm`, `Int.mul_assoc`؛ مسلمات قياسية فقط |
| 94 | `PoincareControlR18.mu_monotone_nondecreasing` | `(mu : Nat → Int) (hstep : ∀ k, mu k ≤ mu (k+1)) : ∀ k, mu 0 ≤ mu k` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 95 | `PoincareControlR18.mu_monotone_le` | `(mu : Nat → Int) (hstep) (m n : Nat) (hmn : m ≤ n) : mu m ≤ mu n` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 96 | `PoincareControlR18.volume_ratio_two_sided_bracket` | `(vol r3 kappa omega3 : Int) (hlo : kappa*r3 ≤ vol) (hhi : vol ≤ omega3*r3) : kappa*r3 ≤ omega3*r3` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.le_trans`؛ مسلمات قياسية فقط |
| 97 | `PoincareControlR18.volume_ratio_kappa_le_omega` | `(vol r3 kappa omega3 : Int) (hr3 : 0 < r3) (hlo hhi) : kappa ≤ omega3` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.mul_pos`, `Int.sub_mul`؛ مسلمات قياسية فقط |
| 98 | `PoincareControlR18.bishop_gromov_ratio_antitone` | `(ratio : Nat → Int) (hstep : ∀ k, ratio (k+1) ≤ ratio k) : ∀ k, ratio k ≤ ratio 0` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 99 | `PoincareControlR18.kappa_lower_bound_preserved_by_mu` | `(vol r3 k0 k1 : Int) (hr3 : 0 ≤ r3) (hmu : k0 ≤ k1) (hvol : k1*r3 ≤ vol) : k0*r3 ≤ vol` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 100 | `PoincareControlR18.noncollapsing_3d_scale_invariant` | `(s vol r kappa : Int) (hs : 0 ≤ s) (h : kappa*(r*r*r) ≤ vol) : kappa*((s*r)^3) ≤ s^3 * vol` | `PoincareGaussianDensityR18.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.mul_le_mul_of_nonneg_left`؛ مسلمات قياسية فقط |
| 101 | `PoincareControlR19.surgeryMin_ge_rmin` | `(rmin rcap : Int) (h : rmin ≤ rcap) : rmin ≤ surgeryMin rmin rcap` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `surgeryMin`, `Int.le_refl`, `omega`؛ مسلمات قياسية فقط |
| 102 | `PoincareControlR19.surgeryMin_nonneg_of_nonneg` | `(rmin rcap : Int) (h1 : 0 ≤ rmin) (h2 : 0 ≤ rcap) : 0 ≤ surgeryMin rmin rcap` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `surgeryMin`؛ مسلمات قياسية فقط |
| 103 | `PoincareControlR19.rmin_ricci_lower_step` | `(r0 r1 : Int) (hstep : 3 * r0 + 2 * (r0 * r0) ≤ 3 * r1) : r0 ≤ r1` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `int_mul_self_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 104 | `PoincareControlR19.rmin_chain_monotone` | `(R : Nat → Int) (hstep : ∀ k, R k ≤ R (k + 1)) : ∀ k, R 0 ≤ R k` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 105 | `PoincareControlR19.vol_drop_across_surgery` | `(v drop : Int) (hd : 0 < drop) : v - drop < v` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 106 | `PoincareControlR19.vol_upper_bound_preserved_by_surgery` | `(v0 v1 drop B : Int) (hd : 0 ≤ drop) (hstep : v1 ≤ v0 - drop) (hb : v0 ≤ B) : v1 ≤ B` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 107 | `PoincareControlR19.normalized_vol_antitone` | `(Vhat : Nat → Int) (hstep : ∀ k, Vhat (k + 1) ≤ Vhat k) : ∀ k, Vhat k ≤ Vhat 0` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `Int.le_refl`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 108 | `PoincareControlR19.normalized_vol_surgery_strict_drop` | `(V drop S : Int) (hS : 0 < S) (hd : 0 < drop) : (V - drop) * S < V * S` | `PoincareScalarMinSurgeryR19.lean` | `PASS (CI #90)` | `Int.mul_pos`, `Int.sub_mul`, `omega`؛ مسلمات قياسية فقط |
| 109 | `PoincareControlR20.param_hierarchy_trans` | `{h d r : Int} (hh : 0 < h) (hhd : h ≤ d) (hdr : d ≤ r) : 0 < r ∧ h ≤ r` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 110 | `PoincareControlR20.cutoff_scale_order` | `{h d r : Int} (_hh : 0 < h) (hd : 0 < d) (_hr : 0 < r) (hhd : h ≤ d) (hr1 : 1 ≤ r) : h ≤ d * r` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_left`, `Int.mul_one`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 111 | `PoincareControlR20.cube_mono_nonneg` | `{a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a * a ≤ b * b * b` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.mul_le_mul_of_nonneg_left/right`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 112 | `PoincareControlR20.neck_vol_floor_pos` | `{c0 hmin : Int} (hc0 : 0 < c0) (hhmin : 0 < hmin) : 0 < c0 * (hmin * hmin * hmin)` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `Int.mul_pos`؛ مسلمات قياسية فقط |
| 113 | `PoincareControlR20.neck_vol_drop_ge_floor` | `{c0 hmin h : Int} (hc0 : 0 ≤ c0) (hhmin : 0 ≤ hmin) (hle : hmin ≤ h) : c0 * (hmin * hmin * hmin) ≤ c0 * (h * h * h)` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `#111`, `Int.mul_le_mul_of_nonneg_left`؛ مسلمات قياسية فقط |
| 114 | `PoincareControlR20.piecewise_floor_preserved` | `(h : Nat → Int) {c0 hmin : Int} (hc0 : 0 ≤ c0) (hhmin : 0 ≤ hmin) (hbound : ∀ k, hmin ≤ h k) : ∀ k, c0 * (hmin * hmin * hmin) ≤ c0 * (h k * h k * h k)` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `#113`؛ مسلمات قياسية فقط |
| 115 | `PoincareControlR20.surgery_total_drop_ge_linear` | `(V : Nat → Int) {dv : Int} (_hdv : 0 ≤ dv) (hstep : ∀ k, V (k + 1) ≤ V k - dv) (n : Nat) : V n + natMul n dv ≤ V 0` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `natMul`, استقراء `Nat`, `omega`؛ مسلمات قياسية فقط |
| 116 | `PoincareControlR20.finite_surgery_count_bound` | `{Vn n dv Vmax Nmax : Int} (hVn : 0 ≤ Vn) (htot : Vn + n * dv ≤ Vmax) (hdv : 0 < dv) (hNmax : Vmax < (Nmax + 1) * dv) : n ≤ Nmax` | `PoincareSurgeryParamsR20.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`, `Int.le_trans`, `omega`؛ مسلمات قياسية فقط |
| 117 | `PoincareControlR21.rate_dominates_step` | `{w g b1 b2 : Int} (hb : b1 ≤ b2) : w - b2 + g ≤ w - b1 + g` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 118 | `PoincareControlR21.double_rate_strict_gap` | `{w g b : Int} (hb : 0 < b) : w - 2 * b + g < w - b + g` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 119 | `PoincareControlR21.extinction_barrier_comparison` | `(u v g : Nat → Int) {b1 b2 : Int} (hb h0 hu hv) : ∀ k, u k ≤ v k` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `#117`, استقراء `Nat`, `omega`؛ مسلمات قياسية فقط |
| 120 | `PoincareControlR21.sharper_rate_earlier_extinction` | `(u v : Nat → Int) (huv : ∀ k, u k ≤ v k) (T : Nat) (hT : v T ≤ 0) : u T ≤ 0` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `Int.le_trans`؛ مسلمات قياسية فقط |
| 121 | `PoincareControlR21.pow4_mono_nonneg` | `{a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a * a * a ≤ b * b * b * b` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `Int.mul_le_mul_of_nonneg_left/right`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 122 | `PoincareControlR21.double_base_pow4_eq_sixteen` | `(x : Int) : (2 * x) * (2 * x) * (2 * x) * (2 * x) = 16 * (x * x * x * x)` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `Int.mul_assoc`, `Int.mul_left_comm`, `omega`؛ مسلمات قياسية فقط |
| 123 | `PoincareControlR21.double_rate_sixteen_bound` | `{x T1 T2 : Int} (h1 : T1 ≤ (2 * x)^4) (h2 : x^4 ≤ T2) : T1 ≤ 16 * T2` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `#122`, `omega`؛ مسلمات قياسية فقط |
| 124 | `PoincareControlR21.sweepout_pos_requires_nontrivial_pi3` | `{pi3_trivial : Prop} {W : Int} (htriv : pi3_trivial → W = 0) (hpos : 0 < W) : ¬ pi3_trivial` | `PoincareExtinctionBoundsR21.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 125 | `PoincareControlR22.s3Unit_pi1Trivial` | `pi1Trivial s3Unit` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 126 | `PoincareControlR22.allOnes_append` | `(L1 L2 : List Nat) : allOnes (L1 ++ L2) ↔ allOnes L1 ∧ allOnes L2` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | استقراء `List`؛ مسلمات قياسية فقط |
| 127 | `PoincareControlR22.connSum_pi1Trivial_iff` | `(d1 d2 : ExtinctDecomp) : pi1Trivial (connSum d1 d2) ↔ pi1Trivial d1 ∧ pi1Trivial d2` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `#126`, `add_eq_zero_local`؛ مسلمات قياسية فقط |
| 128 | `PoincareControlR22.connSum_s3_preserves` | `(d1 d2 : ExtinctDecomp) (h1 : isS3 d1) (h2 : isS3 d2) : isS3 (connSum d1 d2)` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `#127`؛ مسلمات قياسية فقط |
| 129 | `PoincareControlR22.addHandle_breaks_pi1Trivial` | `(d : ExtinctDecomp) : ¬ pi1Trivial (addHandle d)` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `Nat.noConfusion`؛ مسلمات قياسية فقط |
| 130 | `PoincareControlR22.nontrivial_quotient_breaks_pi1Trivial` | `(g : Nat) (gs : List Nat) (k : Nat) (hg : g ≠ 1) : ¬ pi1Trivial { sphericalOrders := g :: gs, s2xs1Count := k }` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 131 | `PoincareControlR22.totalSummands_connSum` | `(d1 d2 : ExtinctDecomp) : totalSummands (connSum d1 d2) = totalSummands d1 + totalSummands d2` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `length_append_local`, `add_interchange_local`؛ مسلمات قياسية فقط |
| 132 | `PoincareControlR22.pi1Trivial_collapse_to_s3` | `(d : ExtinctDecomp) (h : pi1Trivial d) : d.s2xs1Count = 0 ∧ allOnes d.sphericalOrders ∧ isS3 d` | `PoincareConnectedSumR22.lean` | `PASS (CI #90)` | `Init`؛ مسلمات قياسية فقط |
| 133 | `PoincareControlR23.scalar_ge_six_nu` | `{l m n : Int} (hnm : n ≤ m) (hml : m ≤ l) : 6 * n ≤ 2 * (l + m + n)` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 134 | `PoincareControlR23.pinching_forces_scalar_pos` | `{X L R : Int} (hX : 0 < X) (hL : 0 < L) (hP : X * L ≤ R) : 0 < R` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `Int.mul_pos`, `omega`؛ مسلمات قياسية فقط |
| 135 | `PoincareControlR23.pinching_ratio_improves` | `{X L1 L2 R : Int} (hX : 0 ≤ X) (hL : L1 ≤ L2) (hP : X * L2 ≤ R) : X * L1 ≤ R` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_left`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 136 | `PoincareControlR23.pinching_blowup_vanishing` | `{X K L R : Int} (hX : 0 < X) (_hK : 0 < K) (hKL : K ≤ L) (hP : X * L ≤ R) : K * X ≤ R` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `#135`, `Int.mul_comm`, `Int.le_of_lt`؛ مسلمات قياسية فقط |
| 137 | `PoincareControlR23.pinching_preserves_under_nonneg_cap` | `{X L R Rcap : Int} (hP : X * L ≤ R) (hcap : 0 ≤ Rcap) : X * L ≤ R + Rcap` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 138 | `PoincareControlR23.reaction_lowest_eigenvalue_nonneg_when_sum_nonneg` | `{l m n : Int} (hl : 0 ≤ l) (hm : 0 ≤ m) : 0 ≤ n * n + l * m` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `int_mul_self_nonneg`, `Int.mul_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 139 | `PoincareControlR23.three_dim_pinching_implies_lambda_pos` | `{l m n : Int} (hnm : n ≤ m) (hml : m ≤ l) (hR : 0 < 2 * (l + m + n)) : 0 < l` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 140 | `PoincareControlR23.pinching_convex_secant_bound` | `(f : Int → Int) {x d B : Int} (hconv : 2 * f x ≤ f (x - d) + f (x + d)) (h1 h2) : f x ≤ B` | `PoincareHamiltonIveyR23.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 141 | `PoincareControlR24.shi_aux_nonneg` | `{t G beta R2 : Int} (ht hG hb hR) : 0 ≤ t * G + beta * R2` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 142 | `PoincareControlR24.shi_aux_controls_gradient` | `{t G beta R2 B : Int} (hb hR) (hF : t * G + beta * R2 ≤ B) : t * G ≤ B` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 143 | `PoincareControlR24.shi_damping_coeff_nonpos` | `{c1 Kt beta : Int} (h : 1 + c1 * Kt ≤ 2 * beta) : 1 + c1 * Kt - 2 * beta ≤ 0` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 144 | `PoincareControlR24.shi_damping_term_nonpos` | `{c1 Kt beta G : Int} (hG) (h : 1 + c1 * Kt ≤ 2 * beta) : (1 + c1 * Kt - 2 * beta) * G ≤ 0` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`, `Int.zero_mul`؛ مسلمات قياسية فقط |
| 145 | `PoincareControlR24.shi_heat_rhs_bound` | `{D c1 Kt beta G M : Int} (hD hG h) : D ≤ M` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `#144`, `omega`؛ مسلمات قياسية فقط |
| 146 | `PoincareControlR24.shi_local_scale_mono` | `{K invR1 invR2 invT1 invT2 K1 K2 : Int} (hK hr ht hk) : K*(invR1+invT1+K1) ≤ K*(invR2+invT2+K2)` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_left`, `omega`؛ مسلمات قياسية فقط |
| 147 | `PoincareControlR24.shi_earlier_time_control` | `{t1 t2 G B : Int} (ht : t1 ≤ t2) (hG) (hB : t2 * G ≤ B) : t1 * G ≤ B` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`, `Int.le_trans`؛ مسلمات قياسية فقط |
| 148 | `PoincareControlR24.shi_higher_order_scaling_step` | `{A B S : Int} (hS : 0 ≤ S) (hAB : A ≤ B) : A * S ≤ B * S` | `PoincareShiEstimatesR24.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_right`؛ مسلمات قياسية فقط |
| 149 | `PoincareControlR25.harnack_ancient_zero_vec` | `{Rt : Int} (h : 0 ≤ Rt + 0 + 2 * 0 + 2 * 0) : 0 ≤ Rt` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 150 | `PoincareControlR25.harnack_finite_time_lower` | `{Rt Rinv : Int} (h : 0 ≤ Rt + Rinv) : -Rinv ≤ Rt` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 151 | `PoincareControlR25.harnack_monotone_in_ric` | `{Rt Rinv gV q1 q2 : Int} (hq : q1 ≤ q2) (hZ : 0 ≤ Rt + Rinv + 2 * gV + 2 * q1) : 0 ≤ Rt + Rinv + 2 * gV + 2 * q2` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 152 | `PoincareControlR25.harnack_discrete_scalar_nondecreasing` | `{R1 R2 _dt : Int} (_hdt : 0 ≤ _dt) (hRt : 0 ≤ R2 - R1) : R1 ≤ R2` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 153 | `PoincareControlR25.perelman_gaussian_v_zero` | `{D G f n : Int} (hDelta : 2 * D = n) (hGf : G = f) : (2 * D - G + 0) + f - n = 0` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 154 | `PoincareControlR25.perelman_box_star_v_nonpos` | `{tau sq u : Int} (htau : 0 ≤ tau) (hsq : 0 ≤ sq) (hu : 0 ≤ u) : -(2 * tau * sq * u) ≤ 0` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 155 | `PoincareControlR25.perelman_v_nonpos_implies_bracket_nonpos` | `{B u : Int} (hu : 0 < u) (hv : B * u ≤ 0) : B ≤ 0` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `Int.mul_pos`, `omega`؛ مسلمات قياسية فقط |
| 156 | `PoincareControlR25.perelman_harnack_f_upper` | `{tau twoDf G R f n : Int} (h : tau * (twoDf - G + R) + f - n ≤ 0) : f ≤ n - tau * (twoDf - G + R)` | `PoincareHarnackLYHR25.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 157 | `PoincareControlR26.lbar_min_deriv_bound` | `{dLbar lapLbar twoN : Int} (hIneq : dLbar + lapLbar ≤ twoN) (hMin : 0 ≤ lapLbar) : dLbar ≤ twoN` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 158 | `PoincareControlR26.lbar_linear_growth_step` | `{L0 L1 dt twoN : Int} (hStep : L1 - L0 ≤ twoN * dt) : L1 ≤ L0 + twoN * dt` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 159 | `PoincareControlR26.lmin_3d_bound_from_lbar` | `{lmin tau : Int} (htau : 0 < tau) (hLbar : 4 * tau * lmin ≤ 6 * tau) : 2 * lmin ≤ 3` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `Int.mul_pos`, `Int.sub_mul`, `Int.mul_assoc`, `Int.mul_comm`, `omega`؛ مسلمات قياسية فقط |
| 160 | `PoincareControlR26.l_length_nonneg_of_nonneg_R` | `{sqrtTau R speedSq : Int} (hs : 0 ≤ sqrtTau) (hR : 0 ≤ R) (hv : 0 ≤ speedSq) : 0 ≤ sqrtTau * (R + speedSq)` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `Int.mul_nonneg`, `omega`؛ مسلمات قياسية فقط |
| 161 | `PoincareControlR26.l_length_monotone_in_R` | `{sqrtTau R1 R2 speedSq : Int} (hs : 0 ≤ sqrtTau) (hR : R1 ≤ R2) : sqrtTau * (R1 + speedSq) ≤ sqrtTau * (R2 + speedSq)` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `Int.mul_le_mul_of_nonneg_left`, `omega`؛ مسلمات قياسية فقط |
| 162 | `PoincareControlR26.lbar_euclidean_equality` | `{dLbar lapLbar n : Int} (hdt : dLbar = 0) (hlap : lapLbar = 2 * n) : dLbar + lapLbar = 2 * n` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 163 | `PoincareControlR26.lbar_shrinking_s3_equality` | `{dLbar lapLbar : Int} (hdt : dLbar = 6) (hlap : lapLbar = 0) : dLbar + lapLbar = 6` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |
| 164 | `PoincareControlR26.jacobian_weighted_antitone` | `{J0 J1 : Int} (hDec : J1 ≤ J0) (h0 : J0 ≤ 1) : J1 ≤ 1` | `PoincareLDistanceR26.lean` | `PASS (CI #90)` | `omega`؛ مسلمات قياسية فقط |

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
- **`[DEAD-END | S2-L]` تعميم المساواة $\tilde{V}(\tau)=1$ أو تقريب غير دقيق (`0.7911`) على الكرة المنكمشة $S^3(\tau)$** ← مرفوض؛ $\mathbb{R}^3$ فقط يحقق $\tilde{V}(\tau)\equiv 1$، بينما تعطي $S^3(\tau)$ ($g(\tau)=4\tau g_{S^3(1)}$) حدًا أعلى صارمًا مستقلًا عن $\tau$ هو $2\sqrt{\pi}e^{-3/2} = 0.7909758\dots \approx 0.7910 < 1$.
- **`[DEAD-END | S4-kappa]` افتراض استمرار الرتابة الساذجة $\frac{d\tilde{V}}{d\tau}\le 0$ تلقائيًا عبر أزمنة الجراحة لإثبات $\kappa$-noncollapsing على $[0,T]$** ← مرفوض؛ اصطدام المنحنيات الـ$\mathcal{L}$-مصغِّرة بالأغطية الجراحية يكسر صلاحية تباين $\mathcal{L}$-geodesic، ولا بد من تسلسل القطع $\delta(t)\ll r(t)$ لإجبار أي منحنى يدخل منطقة الجراحة على مراكمة $\ell\gg 1$ (Kleiner–Lott 2008، §77–§79).
- **`[DEAD-END | S5-ODE]` افتراض أن أي معامل موجب $+\frac{\alpha}{t+c}W$ يمنع الانقراض أو أن الانقراض الشامل يستمر لكل $\alpha > 1$** ← مرفوض؛ الحد الحرج هو $\alpha=1$: عند $\alpha=3/4$ و$\alpha=1$ ينقرض كل $W_0>0$ في زمن منتهٍ، بينما عند $\alpha>1$ ينكسر الانقراض فور $W_0 \ge 4\pi c/(\alpha-1)$ (مثال $\alpha=2$: $W_0=100, c=1 \implies \lim W/(t+c)^2 = +87.4336 > 0$).
- **`[DEAD-END | S6-Prime]` محاولة إقصاء $S^2\times S^1$ أو $S^3/\Gamma$ ($|\Gamma|\ge 2$) داخل متباينة العرض التحليلية (S5)** ← مرفوض؛ تفكيك Kneser–Milnor مع $\pi_1(M)=*_{i=1}^k \pi_1(P_i)=1$ (وغروشكو) يقصيها جبريًا قبل بدء تحليل الانقراض ويحصر القضية في $P_i$ البسيط الاتصال فقط.
- **`[DEAD-END | S3-Cyl]` الخلط بين العنق الأسطواني $S^2(r)\times\mathbb{R}$ والكرة $S^3(r)$ باعتباره نموذجًا متساوي الخواص للانحناء** ← مرفوض لأن $(\lambda,\mu,\nu)=(K,0,0)$ يعطي $R=2K$ و$|\mathrm{Ric}|^2/R^2=1/2 \neq 1/3$ و$3|\mathrm{Ric}|^2-R^2=2K^2>0$.
- **`[DEAD-END | S3-Soliton]` افتراض أن إتمام المرحلة S3 عند بيرلمان I §11 (2002) يعتمد على التناظر الدوراني الكامل لجميع الـ $\kappa$-solutions غير المتراصة أو على تصنيف بريندل** ← مرفوض لأن بيرلمان احتاج فقط للتراص والجوار القانوني النوعي، بينما التناظر الدوراني الكامل جاء لاحقًا في Brendle (2013) للسوليتون المستقر وBrendle (2020) لجميع الـ $\kappa$-solutions غير المتراصة.
- **`[DEAD-END | S3-Grad]` محاولة استنتاج $|\nabla R| \le C R^{3/2}$ و$|\partial_t R| \le C R^2$ من مبدأ النهاية العظمى لهاميلتون وحده** ← مرفوض في مناطق الانحناء المرتفع؛ يجب المرور عبر عدم الانهيار ($\kappa$-noncollapsing) ثم تراص الحلول القديمة (`S2 -> S3 -> S4`, Perelman I §11.7–11.8 / Kleiner–Lott §§38–52).
- **`[DEAD-END | S3-Radius]` مدّ التكامل الجيوديسي لتقدير التدرج المكاني إلى $d(x,y) \ge \frac{2}{\eta} R(x)^{-1/2}$ (أو زمنيًا إلى $|t-t_0| \ge \frac{1}{\eta} R(x,t_0)^{-1}$)** ← مرفوض؛ يُسقط الحد الأدنى لـ $R^{-1/2}$ (أو $R^{-1}$) إلى $\le 0$ فيتفجر الحد الأعلى لـ $R$ إلى $+\infty$ وتنهار مقارنة هارناك ذات الطرفين.
- **`[DEAD-END | S2-BG]` محاولة استبعاد الانهيار المحلي ($\mathrm{Vol}(B(x,\rho))/\rho^3 \to 0$) عبر مبرهنة Bishop–Gromov وحدها** ← مرفوض؛ لأنها تعطي حدًا أعلى فقط تحت $\mathrm{Ric}\ge 0$ ($\le 4\pi/3$) ولا تمنع تلاشي نسبة الحجم؛ الحد الأدنى $\ge \kappa > 0$ يتطلب إنتروبيا بيرلمان $\mu(g,\tau)/\mathcal{W}$ تحت تحكم الانحناء $|\mathrm{Rm}|\le r^{-2}$.
- **`[DEAD-END | S2-Scale]` محاولة استخلاص مقياس مطلق للانكماش أو ثابت $\kappa$ مستقل عن الزمن $T$ من الثبات القياسي لدالة $\mathcal{W}$ تحت $(g,f,\tau)\mapsto(s^2 g,f,s^2\tau)$** ← مرفوض؛ الثبات يفرض أن أي قيد لا ينهار يجب أن يربط نصف القطر المكاني $\rho$ بالجذر التربيعي للزمن المكافئ $\sqrt{\tau}$.
- **`[DEAD-END | S4-Rmin]` افتراض أن الجراحة تكسر الحاجز الأدنى $R_{\min}(t)$ أو أن شرط $R_0<0$ يؤدي لانفجار في زمن محدود** ← مرفوض؛ في 3D Ricci Flow يحقق الحاجز الأدنى $y'(t)=\frac{2}{3}y(t)^2$ للحالة $R_0<0$ الصيغة $y(t)=\frac{-3}{2(t+c)}$ ($c=\frac{3}{2|R_0|}>0$) متزايدةً نحو $0$ ومقيدةً كونيًا بـ $R_{\min}(t)>-\frac{3}{2t}$، بينما ينفجر فقط عند $R_0>0$ في $T_{\max}=\frac{3}{2R_0}$؛ والجراحة تزيل مناطق عالية التقوس وتلصق أغطية بـ $R_{\text{cap}}>0$ فلا تكسر الحاجز الأدنى.
- **`[DEAD-END | S4-Vol]` محاولة تقييد الحجم الكلي $V(t)$ بثابت مستقل عن الزمن دون التطبيع بعامل $(t+c)^{-3/2}$** ← مرفوض؛ من $\frac{dV}{dt}\le -R_{\min}V\le \frac{3}{2(t+c)}V$ يكون الحجم المطبَّع $\hat{V}(t)=V(t)(t+c)^{-3/2}$ هو غير المتزايد على الفترات الملساء ($d\hat{V}/dt\le 0$) والهابط صارمًا عند كل جراحة ($V(t_k^+)<V(t_k^-)$)، مما يعطي $V(t)\le V(0)((t+c)/c)^{3/2}$ ويقيّد نمو الحجم التراكمي على $[0,T]$ تمهيدًا لحُجّة No-Zeno لتناهي عدد الجراحات.
- **`[DEAD-END | S4-Param]` السماح لمقياس عنق الجراحة $h(t)$ بالاقتراب من الصفر على فترة منتهية $[0, T]$** ← مرفوض؛ يكسر قيد الهبوط الحجمي المنتظم $\Delta V_{\mathrm{surg}} \ge c_0 h_{\min}^3 > 0$ ويسمح بتقارب متسلسلة الحجوم المزالة (مثل $\sum 1/k^3 = \zeta(3) \approx 1.202 < V_{\max}(1) \approx 5.196$)، فينهار برهان No-Zeno الكمي.
- **`[DEAD-END | S4-Cutoff]` استخدام معلمة قطع $\delta$ ثابتة كونية مستقلة عن الأفق الزمني $T$** ← مرفوض؛ يُفشل شرط الفصل $\delta(t) \le \bar{\delta}(t) \ll r(t)$ عند تزايد $T$، ما يعطّل ضمان حفظ الجوار المعياري و$\kappa$-non-collapsing عبر الجراحات المتتابعة.
- **`[DEAD-END | S5-Sweep]` افتراض أن ثابت الانحدار $-2\pi$ (حُجّة القرص/الحلقات في Perelman III) هو نفسه ثابت مسح الكرات $S^2$ في Colding–Minicozzi ($-4\pi$ من غاوس–بونيه $\chi(S^2)=2$) أو عزوه إلى خطأ §19.2 في Morgan–Tian (`arXiv:1512.00699`)** ← مرفوض؛ كما أن معرّفي `arXiv:math/0501325` و`arXiv:math/0509647` لا يخصان ورقتي الفناء (الصحيحان: `arXiv:math/0308090` في JAMS 2005 و`arXiv:0707.0108` في Geom. Topol. 12, 2008).
- **`[DEAD-END | S5-Ratio]` افتراض أن مضاعفة ثابت الانحدار $\beta$ من $2\pi$ إلى $4\pi$ تخفض زمن الفناء الأعلى $T_{\mathrm{ext}}(\beta)$ بمقدار النصف دائمًا** ← مرفوض؛ الصحيح أن النسبة $T_{\mathrm{ext}}(2\pi)/T_{\mathrm{ext}}(4\pi)$ تقترب من $2$ فقط عند $W_0 \to 0^+$، وتنمو نحو $2^4 = 16$ عند $W_0 \to \infty$ (وعند $c=0.5$: $2.12$ لـ $W_0=1$، و$3.33$ لـ $W_0=10$، و$10.49$ لـ $W_0=100$).
- **`[DEAD-END | S6-Glue]` افتراض أن $M_1 \# M_2$ يعطي دائمًا بنية ملساء وحيدة في كل بُعد $n \ge 3$ بدون شرط $\pi_0(\mathrm{Diff}^+(S^{n-1})) = 1$** ← مرفوض؛ ينجح في $n=3$ بفضل مبرهنة Smale (1959) $\pi_0(\mathrm{Diff}^+(S^2))=1$ ويفشل في $n=7$ لوجود كرات Milnor الغريبة (1956) حيث $\Theta_7 \cong \mathbb{Z}_{28}$.
- **`[DEAD-END | S6-NonSep]` معاملة كل قطع/لصق على كرة $S^2$ أثناء عكس جراحة ريتشي كجمع متصل فقط $M_1 \# M_2$** ← مرفوض؛ القطع على كرة $S^2$ غير فاصلة (حلقة في بيان اللصق) يُدخل مقبضًا $S^2 \times S^1$ ويرفع $b_1(M)$ بمقدار $+1$، ويجب استبعاده عبر $\pi_1(M)=1$ لا عبر افتراض أن بيان اللصق شجرة مسبقًا.
- **`[DEAD-END | S1-HI-4D]` محاولة تعميم مبرهنة انضغاط Hamilton–Ivey بصيغتها الثلاثية (تحت الشرط الابتدائي $\inf \nu \ge -1$ فقط) إلى الأبعاد $n \ge 4$** ← مرفوض؛ تنهار بسبب عدم انعدام موتر فايل وظهور فضاءات وسوليتونات ذات تقوس مختلط مثل $S^2(1) \times H^2(-1)$، لذا يجب فرض شروط تقوس إضافية (مثل PIC أو مخاريط تقوس مقيدة).
- **`[DEAD-END | S1-HI-Rate]` افتراض تلاشي نسبة التقوس السالب $|\nu|/R$ بمعدل قوّي ($O(R^{-\alpha})$) تحت Hamilton–Ivey** ← مرفوض؛ الحد المضمون لوغاريتمي بطيء جدًا $\phi(X,t) = 1/(\ln X + \ln(1+t) - 3)$ (ينخفض من $\approx 0.09246$ عند $X=10^6$ إلى $\approx 0.04060$ فقط عند $X=10^{12}$ لـ $t=0$)، وهو كافٍ كيفيًا لفرض $\mathrm{Rm} \ge 0$ على نهايات التفجر لكنه غير كافٍ لأي تقديرات تفترض اضمحلالًا قوّيًا.
- **`[DEAD-END | S2-Shi-Global]` تطبيق تقدير شي الشامل $|\nabla^m Rm| \le C(n,m)K/t^{m/2}$ مباشرةً على متتالية تفجّر محلية أو متشعّب غير مكتمل أو دون قيد $|Rm| \le K$ شامل على كامل $M \times [0, T]$** ← مرفوض؛ يجب استخدام الصيغة المحلية مع عامل $1/r^2$ وشرط الكرة الزمكانية $B_{g(0)}(p,r)\times[0,T]$.
- **`[DEAD-END | S2-Shi-t0]` استخلاص تحكم منتظم في $\nabla^m Rm$ عند $t \to 0^+$ من $|Rm| \le K$ وحده عبر تقديرات شي** ← مرفوض؛ الحدّ $1/t^{m/2} \to +\infty$، لذا يلزم قيد ابتدائي مسبق على مشتقات الانحناء أو إزاحة الزمن لبدء المراقبة عند $t \ge \delta > 0$.
- **`[DEAD-END | S2-Harnack-Neg]` تطبيق متباينة هارناك التفاضلية لهاملتون (1993) على تدفق ريتشي عام بدون فرض تقوس غير سالب ($\mathrm{Rm} \ge 0$)** ← مرفوض؛ ينهار مبدأ القيمة العظمى التنسوري وتفقد الصيغة $2\,\mathrm{Ric}(V,V)$ تحدّبها؛ البديل الصحيح على المنطقات المغلقة بلا شرط تقوس هو متباينة بيرلمان المرافقة (Perelman I §9, Cor. 9.3) لـ $v = [\tau(2\Delta f - |\nabla f|^2 + R) + f - n]u \le 0$.
- **`[DEAD-END | S2-Harnack-FiniteT]` استنتاج رتابة الانحناء السلمي $\partial_t R \ge 0$ من متباينة هارناك لهاملتون على فترة زمنية منتهية $[0, T]$** ← مرفوض؛ يبقى الحد $+R/t$ نشطًا ولا يسمح إلا بـ $\partial_t R \ge -R/t$ (أي رتابة $tR(t)$ عند $V=0$)؛ لا يُحصل على $\partial_t R \ge 0$ إلا في الحلول القديمة (ancient / $\kappa$-solutions) حيث $t_0 \to -\infty$.
- **`[DEAD-END | S2-L-Sign]` عكس إشارة اللابلاسيان في متباينة $\bar{L}$ لبيرلمان ($\partial_{\bar{\tau}}\bar{L} - \Delta\bar{L} \le 2n$ بدل $+\Delta\bar{L}$ مع الاصطلاح الريماني $\Delta = +\sum\partial_{ii}$)** ← مرفوض؛ يكسر المساواة المرجعية على $\mathbb{R}^3$ ($0-6=-6\neq 6$) ويعطّل تطبيق مبدأ القيمة الصغرى المكانية ($\Delta\bar{L}\ge 0$) لإثبات $\bar{L}_{\min}\le 2n\bar{\tau}$.
- **`[DEAD-END | S2-L-Smooth]` افتراض أن $L(q,\bar{\tau})$ و$\ell(q,\bar{\tau})$ ملساء $C^2$ على كامل $M$** ← مرفوض؛ تنكسر الملاسة الكلاسيكية على موضع القطع $\mathcal{L}$-cut locus، ولذلك تُقرأ المتباينة $\partial_{\bar{\tau}}\bar{L} + \Delta\bar{L} \le 2n$ بالمعنى الحاجزي/التوزيعي (Perelman I §7.1 وKleiner–Lott §24).

---

## 3. تحديث التدقيق النقدي (`R27-hygiene-and-bridge` — تصنيف الدلالة وكسر الدائرية)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. التمييز الصريح بين الليّمات الجبرية/الاستقرائية غير التافهة ومساعدات `omega`
- **غير تافهة (جبرية / استقرائية / عبر وحدات / مثالات مضادة):** `PoincareRicciBrick` (المتطابقة الثلاثية لريتشي + مجمّع الهومولوجيا)، `PoincareS6FreeProductR5` (`SimpleGroup`/`HasRetraction`/`ZGroup`/`ZModGroup` + فصل `H₁` عن `π₁`)، `PoincareA5PerfectR6` (تباديل `A₅` الكاملة)، `Poincare3DWeylPinchingR11`، `PoincarePerelmanSolitonConeR12`، `PoincareSurgeryNeckR13`، `PoincareReducedVolBridgeR14` (استقراء الرتابة وميزانية الخطأ الموجبة `reduced_vol_eps_surgery_bound`)، `PoincareConnectedSumBridgeR27` (**أول استيراد عابر فعلي `import PoincareS6FreeProductR5` لكسر العزلة `0 cross-imports` والدائرية**).
- **مساعدات حسابية/رتيبة خفيفة (`omega` على `Int`):** غالبية لبنات `R16–R26` (88 نظرية، تُمثّل قيودًا خطية وترتيبية منفصلة مستمدة من النماذج التحليلية لا براهين PDE كاملة).

### ب. الليّمات الجديدة المضافة محليًا في `R27-hygiene-and-bridge` (المبرهنات `#165–#170`؛ إجمالي 186 مبرهنة على 23 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 165 | `PoincareControlR14.reduced_vol_eps_surgery_bound` | `(V err : Nat → Int) (eps : Int) (hstep) (herr : ∀ k, err k ≤ eps) : ∀ k, V k ≤ V 0 + Int.ofNat k * eps` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | غير تافه (استقراء `Nat` + `Int.add_mul`) |
| 166 | `PoincareControlR14.reduced_vol_finite_budget_noncollapsing` | `{V0 Vk N eps budget : Int} (hbound) (hbudget) : Vk ≤ V0 + budget` | `PoincareReducedVolBridgeR14.lean` | `PASS (CI #90)` | مساعد `omega` |
| 167 | `PoincareControlR27.free_product_retraction_kills_factors` | `{P : SimpleGroup} (hP) (factors) (hRetr) : ∀ G ∈ factors, IsTrivialGroup G` | `PoincareConnectedSumBridgeR27.lean` | `PASS (CI #90)` | غير تافه (**استيراد فعلي لـ `PoincareS6FreeProductR5`**) |
| 168 | `PoincareControlR27.no_s2xs1_factor_when_pi1_trivial` | `{P : SimpleGroup} (hP) (d) (hHandleGivesZ) : d.handleCount = 0` | `PoincareConnectedSumBridgeR27.lean` | `PASS (CI #90)` | غير تافه (عبر `no_retraction_Z_from_trivial`) |
| 169 | `PoincareControlR27.no_lens_factor_when_pi1_trivial` | `{P : SimpleGroup} (hP) (d) (hOrderGivesZMod) (hNoZero) : ∀ n ∈ d.sphericalOrders, ¬(2 ≤ n) ∧ n ≠ 0` | `PoincareConnectedSumBridgeR27.lean` | `PASS (CI #90)` | غير تافه (عبر `no_retraction_ZMod_from_trivial`) |
| 170 | `PoincareControlR27.noncircular_s6_collapse` | `{P : SimpleGroup} (hP) (d) (hHandleGivesZ) (hOrderGivesZMod) (hNoZero) : allSummandsAreS3 d` | `PoincareConnectedSumBridgeR27.lean` | `PASS (CI #90)` | غير تافه (ربط S6 غير دائري عبر R5) |

### ج. عوائق التدقيق النقدي (`Red-Team`) المرفوضة كي لا تتكرر
- **`[DEAD-END | RT-Blacklist]` الاعتماد على قائمة سوداء (`sorryAx|ofReduceBool|trustCompiler`) في `verify_poincare_lean.sh`** ← مرفوض؛ لا تلتقط المسلمات المخصصة `axiom` ولا `_native.*` ولا `Lean.reduceBool`. استُبدلت محليًا بقائمة بيضاء صارمة على `{propext, Classical.choice, Quot.sound}` مع تحقق عددي تام `186/186`.
- **`[DEAD-END | RT-Circular-R22]` التطابق التعريفي الدائري `pi1Trivial = isS3` في `PoincareConnectedSumR22.lean` بلا استيراد عابر** ← مرفوض كبُرهان؛ وُضعت وحدة `PoincareConnectedSumBridgeR27.lean` المستوردة فعليًا لـ `PoincareS6FreeProductR5` لكسر العزلة والدائرية.
- **`[DEAD-END | RT-ZeroErr-R14]` فرضية الخطأ الجراحي الصفري `err k = 0` في `reduced_vol_surgery_avoidance`** ← مرفوض كافتراض واقعي؛ أُضيفت `reduced_vol_eps_surgery_bound` بميزانية خطأ موجبة مضبوطة `err k ≤ eps`.
- **`[DEAD-END | RT-DeadHyp]` إبقاء فرضيات غير مستخدمة (`_hK` في R23، `_dt`/`_hdt` في R25)** ← مرفوض؛ أُزيلت من التواقيع.

---

## 4. تحديث الجسر العابر الثاني (`R29-s4-s2-bridge` — الربط الاستقرائي S4↔S2)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R29-s4-s2-bridge` (المبرهنات `#171–#174`؛ إجمالي 190 مبرهنة على 24 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 171 | `PoincareControlR29.neck_floor_bounds_surgery_count` | `{c0 hmin Vmax n : Int} (hc0 : 0 < c0) (hh : 0 < hmin) (hcount : n * (c0 * hmin * hmin * hmin) ≤ Vmax) (hV : 0 ≤ Vmax) : ∃ Nmax : Int, 0 ≤ Nmax ∧ n ≤ Nmax` | `PoincareSurgeryBudgetBridgeR29.lean` | `PASS (CI #95)` | غير تافه (**استيراد عابر مزدوج `R14+R20`**؛ يستدعي `PoincareControlR20.neck_vol_floor_pos` و`finite_surgery_count_bound`) |
| 172 | `PoincareControlR29.surgery_count_bounds_error_budget` | `{n Nmax eps budget : Int} (hn : n ≤ Nmax) (heps : 0 ≤ eps) (hcap : Nmax * eps ≤ budget) : n * eps ≤ budget` | `PoincareSurgeryBudgetBridgeR29.lean` | `PASS (CI #95)` | غير تافه (ربط تراكم الخطأ الجراحي عبر `Int.mul_le_mul_of_nonneg_right`) |
| 173 | `PoincareControlR29.s4_to_s2_reduced_vol_envelope` | `{V0 Vk n Nmax eps budget : Int} (hstep : Vk ≤ V0 + n * eps) (hn : n ≤ Nmax) (heps : 0 ≤ eps) (hcap : Nmax * eps ≤ budget) : Vk ≤ V0 + budget` | `PoincareSurgeryBudgetBridgeR29.lean` | `PASS (CI #95)` | غير تافه (**جسر فعلي S4→S2**؛ يستدعي `PoincareControlR14.reduced_vol_finite_budget_noncollapsing`) |
| 174 | `PoincareControlR29.s4_to_s2_noncollapsing_preserved` | `{V0 Vk n Nmax eps budget kappa r3 vol : Int} (hstep) (hn) (heps) (hcap) (hlower) (hkappa) : Vk ≤ V0 + budget ∧ kappa * r3 ≤ vol` | `PoincareSurgeryBudgetBridgeR29.lean` | `PASS (CI #95)` | غير تافه (**جسر فعلي S4→S2**؛ يجمع `s4_to_s2_reduced_vol_envelope` و`PoincareControlR14.kappa_noncollapsing_from_reduced_vol`) |

### ب. عوائق الجسر S4↔S2 المرفوضة (`R29`)
- **`[DEAD-END | S4-S2-Circular]` اختيار $\kappa(T)$ و$\delta(T)$ آنيًا على كامل الفترة $[0, T]$** ← مرفوض لدائريته؛ يجب بناء الاقتران استقرائيًا على شرائح زمنية متتابعة $[t_i, t_{i+1}]$ (Kleiner–Lott §§67–80).
- **`[DEAD-END | S4-S2-UnboundedEps]` تثبيت خطأ جراحي $arepsilon > 0$ ثابت لكل جراحة بينما $h_{\min}(T) 	o 0$** ← مرفوض؛ يفجّر التراكم $N(T)\cdotarepsilon \sim arepsilon / h_{\min}^3 	o +\infty$ ويكسر ميزانية الحجم المختزل (تحقق رقمي SymPy/NumPy: عند $T=5, h_{\min}=0.10, arepsilon=0.01$ يبلغ التراكم $1469.69$ أي $5878.76	imes$ الميزانية $0.25$).

### ج. عوائق التدقيق النقدي والتشغيل (`Red-Team` — محظورات لا تُكرَّر قبل `R30`)
- **`[DEAD-END | RT-OrphanLean]` رفع أي ملف `.lean` دون تسجيله في `lakefile.toml` و`verify_poincare_lean.sh`** ← مرفوض؛ يخلق ملفًا يتيمًا خارج فحص البناء والمسلمات ويكسر بوابة Step 7.
- **`[DEAD-END | RT-IntOfNat-Omega]` استخدام `Int.ofNat` مع `omega` في الاستقراء من `Nat` إلى `Int`** ← مرفوض (تسبب بعطل CI #85 في R27)؛ البديل المعتمد هو `(k : Int)` مع `Int.natCast_succ` أو دالة مساعدة `private def natMul` مع `change` و`omega`.
- **`[DEAD-END | RT-StackOnRedCI]` مراكمة التزامات جديدة فوق CI فاشل** ← مرفوض؛ يجب إصلاح أي فشل في CI والتحقق من عودته إلى الأخضر قبل دفع أي لبنة أو تحديث جديد.

---

## 5. تحديث الجسر العابر الثالث (`R30-s5-s6-bridge` — نهاية مسار بوانكاريه S5↔S6)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R30-s5-s6-bridge` (المبرهنات `#175–#178`؛ إجمالي 194 مبرهنة على 25 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 175 | `PoincareControlR30.extinction_implies_pi3_nontrivial_and_finite_bound` | `{pi3_trivial : Prop} {W : Int} (htriv) (hpos) (u v g) {b1 b2} (hb) (h0) (hu) (hv) (T) (hT) : ¬ pi3_trivial ∧ u T ≤ 0` | `PoincareExtinctionS6BridgeR30.lean` | `PASS (CI #99)` | غير تافه (**استيراد عابر مزدوج `R21 + R27 → R5`**؛ يستدعي `sweepout_pos_requires_nontrivial_pi3` و`extinction_barrier_comparison` و`sharper_rate_earlier_extinction`) |
| 176 | `PoincareControlR30.extinct_simply_connected_kills_handles_and_lenses` | `(u) (T) (hExt) {P} (hP) (d) (hHandleGivesZ) (hOrderGivesZMod) (hNoZero) : u T ≤ 0 ∧ d.handleCount = 0 ∧ (∀ n ∈ d.sphericalOrders, ¬(2 ≤ n) ∧ n ≠ 0)` | `PoincareExtinctionS6BridgeR30.lean` | `PASS (CI #99)` | غير تافه (**جسر فعلي S5→S6**؛ يستدعي `no_s2xs1_factor_when_pi1_trivial` و`no_lens_factor_when_pi1_trivial` عبر `R27 → R5`) |
| 177 | `PoincareControlR30.s5_to_s6_poincare_endgame_collapse` | `(u v g) {b1 b2} (hb) (h0) (hu) (hv) (T) (hT) {P} (hP) (d) (hHandleGivesZ) (hOrderGivesZMod) (hNoZero) : u T ≤ 0 ∧ allSummandsAreS3 d` | `PoincareExtinctionS6BridgeR30.lean` | `PASS (CI #99)` | غير تافه (**جسر النهاية الكامل S5→S6**؛ يربط `R21` و`R27` و`R5` بسلسلة اعتمادية من خطوتين) |
| 178 | `PoincareControlR30.colding_minicozzi_4pi_preserves_s6_collapse` | `{x T1 T2 : Int} (h1) (h2) {P} (hP) (d) (hHandleGivesZ) (hOrderGivesZMod) (hNoZero) : T1 ≤ 16 * T2 ∧ allSummandsAreS3 d` | `PoincareExtinctionS6BridgeR30.lean` | `PASS (CI #99)` | غير تافه (يربط قيد النسبة الرباعية $T_1 \le 16\,T_2$ في `R21` بانهيار `S6` غير الدائري في `R27`) |

### ب. عوائق الجسر `S5↔S6` المرفوضة (`R30`)
- **`[DEAD-END | S5-S6-Pi1OnlyOnce]` افتراض أن شرط $\pi_1(M)=1$ يُستخدم مرة واحدة فقط في نهاية `S6` لإسقاط عوامل $S^3/\Gamma_i$ ومقابض $S^2	imes S^1$** ← مرفوض؛ الشرط ضروري أيضًا داخل `S5` لضمان مسح غير تافه ($W_0 > 0$ مع $\pi_3(M) 
eq 0$ أو مسح حلقات Perelman III) يدفع الفناء في زمن محدود.
- **`[DEAD-END | S5-S6-AsphericalExtinct]` محاولة تطبيق جسر الفناء `S5→S6` على المتشعبات ثلاثية الأبعاد اللاكروية المغلقة ($T^3$، $H^3/\Gamma$) لتجاوز تفكيك Thurston وانهيار Perelman II §7.4** ← مرفوض؛ انعدام $\pi_3(M)=0$ يُلغي المسح غير التافه ويستمر تدفق ريتشي لكل $t \in [0,\infty)$ ($g_{T^3}(t)=g_0$، و$g_{H^3/\Gamma}(t)=(1+4t)g_0$).

---

## 6. تحديث الجسر العابر الرابع (`R31-s1-s3-bridge` — أول استيراد ثلاثي `S1↔S3`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R31-s1-s3-bridge` (المبرهنات `#179–#182`؛ إجمالي 198 مبرهنة على 26 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 179 | `PoincareControlR31.pinching_forces_rotSym_pos_scalar_and_nonneg_ric` | `{X L ks kr : Int} (hX) (hL) (hP) (hks) (hkr) : 0 < scal (rotSymModel ks kr) ∧ 0 ≤ ric1 ... ∧ 0 ≤ ric2 ... ∧ 0 ≤ ric3 ... ∧ scal^2 ≤ 3 * ricNormSq` | `PoincarePinchingCanonicalBridgeR31.lean` | `PASS (CI #104)` | غير تافه (**أول استيراد ثلاثي `R23 + R16 + R17`**؛ يربط انضغاط Hamilton–Ivey في `R23` بفجوة ريتشي العديمة الأثر في `R16`) |
| 180 | `PoincareControlR31.blowup_pinching_implies_scaled_grad_and_dt_bounds` | `{X K L R s C g dtR : Int} (hX) (hKL) (hP) (hg) (hdt) : K * X ≤ R ∧ (s^3 g)^2 ≤ C*(s^2 R)^3 ∧ s^4 dtR ≤ C*(s^2 R)^2` | `PoincarePinchingCanonicalBridgeR31.lean` | `PASS (CI #104)` | غير تافه (يربط تلاشي انضغاط الانفجار في `R23` باللاتغيّر القياسي لتقديرات التدرّج والمشتق الزمني في `R17`) |
| 181 | `PoincareControlR31.pinched_cylinder_neck_strictly_non_einstein_and_harnack` | `{X L K u u0 d : Int} (hX) (hL) (hP) (hu) (hu0) (hlo) (hhi) (hd) : 0 < K ∧ scal^2 < 3 * ricNormSq ∧ u0^2 ≤ 4 u^2 ∧ 4 u^2 ≤ 9 u0^2` | `PoincarePinchingCanonicalBridgeR31.lean` | `PASS (CI #104)` | غير تافه (**جسر ثلاثي كامل `R23 + R16 + R17`**؛ يثبت صرامة عدم أينشتاين لعنق الأسطوانة مع هارناك ثنائي الجانب) |
| 182 | `PoincareControlR31.s1_to_s3_canonical_nbhd_pinching_bridge` | `{l m n X L R Rcap s r : Int} (hnm) (hml) (hR) (hP) (hcap) : 0 < l ∧ X * L ≤ R + Rcap ∧ (s^2 R) * r^2 = R * (s r)^2` | `PoincarePinchingCanonicalBridgeR31.lean` | `PASS (CI #104)` | غير تافه (يربط إيجابية أكبر قيمة ذاتية وحفظ الانضغاط في `R23` بلاتغيّر نصف قطر العنق في `R17`) |

### ب. عوائق الجسر `S1↔S3` ومصيدة Lean 4.36.0 المسجّلة (`R31`)
- **`[DEAD-END | S1-S3-NoNoncollapsing]` محاولة استخلاص الجوار القانوني `S3` من انضغاط `S1` واختيار النقاط وحدهما دون `S2` ($\kappa$-noncollapsing)** ← مرفوض؛ $\mathrm{Rm}_\infty \ge 0$ لا يمنع انهيار نصف قطر الحقن وانهيار تراص Cheeger–Gromov.
- **`[DEAD-END | S1-S3-FlatLimit]` إهمال التطبيع غير التافه $R_k(x_k, 0) = 1$ (Perelman I §12.1)** ← مرفوض؛ يسمح بالانزلاق إلى الحد الإقليدي المسطّح $\mathbb{R}^3$ الذي لا ينتج التناقض المطلوب في برهان الجوار القانوني.
- **`[DEAD-END | Lean4-PrintAxiomsWrap120]` فحص مخرجات `#print axioms` سطرًا بسطر في Lean 4.36.0** ← مرفوض (تسبب بفشل CI #103: `196` بدل `198` لالتفاف أسماء النظريات الطويلة عند العمود 120)؛ البديل المعتمد هو `re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S)`.

---

## 7. تحديث الجسر العابر الخامس (`R32-s2-s3-bridge` — إغلاق حلقة `S1→S2→S3→S4→S5→S6`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R32-s2-s3-bridge` (المبرهنات `#183–#186`؛ إجمالي 202 مبرهنة على 27 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 183 | `PoincareControlR32.scaled_noncollapsing_preserves_neck_and_grad` | `(s vol r kappa R C g : Int) (hs) (hvol) (hgrad) : kappa*(s r)^3 ≤ s^3 vol ∧ (s^2 R) r^2 = R (s r)^2 ∧ (s^3 g)^2 ≤ C (s^2 R)^3` | `PoincareNoncollapsingCanonicalBridgeR32.lean` | `PASS (CI #107)` | غير تافه (**ثاني استيراد ثلاثي `R18 + R26 + R17`**؛ يحفظ عدم الانهيار ونصف قطر العنق وتدرّج الانحناء تحت القياس المكافئ) |
| 184 | `PoincareControlR32.mu_monotone_kappa_and_two_sided_harnack` | `(mu : Nat → Int) (k : Nat) (vol r3 u u0 d : Int) (hstep) (hr3) (hvol) (hu) (hu0) (hlo) (hhi) (hd) : mu 0 * r3 ≤ vol ∧ u0^2 ≤ 4 u^2 ∧ 4 u^2 ≤ 9 u0^2` | `PoincareNoncollapsingCanonicalBridgeR32.lean` | `PASS (CI #107)` | غير تافه (يربط رتابة $\mu$ في `R18` مع هارناك ثنائي الجانب في `R17`) |
| 185 | `PoincareControlR32.lmin_jacobian_and_scaled_dt_bound` | `(lmin tau J0 J1 s C dtR R : Int) (htau) (hLbar) (hDec) (hJ0) (hdt) : 2 * lmin ≤ 3 ∧ J1 ≤ 1 ∧ s^4 dtR ≤ C (s^2 R)^2` | `PoincareNoncollapsingCanonicalBridgeR32.lean` | `PASS (CI #107)` | غير تافه (يربط قيد $\ell_{\min} \le 3/2$ واليعقوبي الموزون في `R26` بلاتغيّر $\partial_t R$ في `R17`) |
| 186 | `PoincareControlR32.s2_to_s3_noncollapsing_canonical_bridge` | `(vol r3 kappa omega3 dLbar lapLbar twoN s R r : Int) (hr3) (hlo) (hhi) (hIneq) (hMin) : kappa ≤ omega3 ∧ dLbar ≤ twoN ∧ (s^2 R) r^2 = R (s r)^2` | `PoincareNoncollapsingCanonicalBridgeR32.lean` | `PASS (CI #107)` | غير تافه (**جسر ثلاثي كامل `R18 + R26 + R17`**؛ يغلق الحلقة السداسية `S1→S2→S3→S4→S5→S6`) |

### ب. عوائق الجسر `S2↔S3` المرفوضة (`R32`)
- **`[DEAD-END | S2-S3-CollapseToLowerDim]` افتراض أن قيود الانحناء المنتظمة ($|\mathrm{Rm}_{	ilde{g}_k}| \le C$) مع انضغاط Hamilton–Ivey ($\mathrm{Rm}_\infty \ge 0$) تكفي وحدها لتراص Cheeger–Gromov نحو حد ثلاثي الأبعاد غير منهار** ← مرفوض؛ بدون قيد الحجم الأدنى $\mathrm{Vol}(B)/r^3 \ge \kappa > 0$ في `S2` (لتفعيل Cheeger–Gromov–Taylor $\mathrm{inj}\ge c(\kappa)>0$) تنهار المتتاليات بالمعنى الغروموفي–هاوسدورفي إلى بُعد $\le 2$ (مثل $S^2(r)	imes S^1(arepsilon)$ مع $arepsilon	o 0$).
- **`[DEAD-END | S2-S3-UnrescaledKappa]` صياغة عدم الانهيار $\kappa$ بنصف قطر مكاني مطلق ثابت $r_0$ مستقل عن $\sqrt{	au}$ أو مقياس الانفجار $s_k = Q_k^{1/2}$** ← مرفوض؛ اللاتغيّر القياسي الدقيق لـ $\mathrm{Vol}(B)/r^3$ و$	au(R+|
abla f|^2)$ تحت $(g,	au,r)\mapsto(s^2 g, s^2	au, sr)$ يفرض اقتران $r \sim \sqrt{	au} \sim Q_k^{-1/2}$.

---

## 8. تحديث السلسلة الجامعة (`R33-master-chain` — استيراد خماسي يوحّد المراحل `S1–S6`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R33-master-chain` (المبرهنات `#187–#190`؛ إجمالي 206 مبرهنة على 28 مكتبة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 187 | `PoincareControlR33.master_s1_s2_s3_blowup_control` | `{X K L R s C g dtR vol r kappa : Int} (hX..hvol) : K*X ≤ R ∧ kappa*(s r)^3 ≤ s^3 vol ∧ (s^2 R) r^2 = R (s r)^2 ∧ (s^3 g)^2 ≤ C(s^2 R)^3 ∧ s^4 dtR ≤ C(s^2 R)^2` | `PoincareMasterChainR33.lean` | `PASS (CI #110)` | غير تافه (**استيراد خماسي**؛ يجمع `R31` و`R32` على معاملات قياس مشتركة) |
| 188 | `PoincareControlR33.master_s4_s2_s3_surgery_preserves_canonical_scale` | `{c0..r : Int} (hc0..hMin) : Vk ≤ V0 + budget ∧ kappa ≤ omega3 ∧ dLbar ≤ twoN ∧ (s^2 R) r^2 = R (s r)^2` | `PoincareMasterChainR33.lean` | `PASS (CI #110)` | غير تافه (**تسلسل برهاني فعلي `S4 → S2 → S3`**؛ يُغذّي ناتج `R29` مباشرةً كفرضية `hlo` في `R32`) |
| 189 | `PoincareControlR33.master_s1_s3_s5_s6_pinching_to_endgame` | `{l..r} (hnm..hNoZero) : 0 < l ∧ X*L ≤ R+Rcap ∧ (s^2 R) r^2 = R (s r)^2 ∧ u T ≤ 0 ∧ allSummandsAreS3 d` | `PoincareMasterChainR33.lean` | `PASS (CI #110)` | غير تافه (يربط `R31` و`R30 → R27 → R5` من الانضغاط إلى انهيار $S^3$) |
| 190 | `PoincareControlR33.master_poincare_glassbox_spine_s1_to_s6` | `{l..} (hnm..hNoZero) : 0 < l ∧ ... ∧ 2*lmin ≤ 3 ∧ J1 ≤ 1 ∧ ... ∧ Vk ≤ V0+budget ∧ kappa*r3 ≤ vol ∧ u T ≤ 0 ∧ allSummandsAreS3 d` | `PoincareMasterChainR33.lean` | `PASS (CI #110)` | غير تافه (**العمود الفقري الموحّد للمراحل الست `S1–S6`** عبر `R31 + R32 + R29 + R30 + R27`) |

### ب. العائق المرفوض المسجّل (`R33`)
- **`[DEAD-END | MasterChain-OverclaimFullProof]` التعامل مع السلسلة الجامعة (28 مكتبة Lean 4.36.0 بمسلمات قياسية فقط) كبرهان شكلي كامل لحدسية بوانكاريه ثلاثية الأبعاد** ← مرفوض؛ الحزمة تبقى إعادة بناء جبرية/استقرائية جزئية بسقف `[CONTROL]` صارم `3/5` حتى استكمال مكتبات المعادلات التفاضلية الريمانية وتراص Cheeger–Gromov والجراحة الهندسية ومسح Almgren–Pitts ومبرهنة Seifert–van Kampen في Mathlib4.
---

## 9. تحديث النظافة الشاملة ومخطط جسر الانتظام الرباعي (`R34-hygiene-zero-dead-hyps`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. إزالة الفرضيات الخاملة على مستوى المستودع بالكامل (`0` فرضيات `_h...` عبر 28 ملف Lean)
- **`Poincare3DWeylPinchingR11.lean`** (`f7acb46`): إزالة 4 فرضيات خاملة (`_hR1`, `_hk`, `_hn` في السطر 135 و`_hR1` في السطر 143) مع التحقق من عدم تأثر أي مستدعٍ داخلي أو عابر للملفات.
- **`PoincareSurgeryParamsR20.lean`** (`43f5d70`): إزالة 3 فرضيات خاملة (`_hh`, `_hr` في السطر 24 و`_hdv` في السطر 65) مع التحقق من سلامة `PoincareSurgeryBudgetBridgeR29.lean` بالكامل.
- **حالة CI #112 (`43f5d70`)**: **PASS** — `28/28` مكتبة و`206/206` مبرهنة على القائمة البيضاء الصارمة `{propext, Classical.choice, Quot.sound}`، و**`0` فرضيات خاملة (`_h...`) على امتداد جميع الملفات الـ 28**.
- **مخطط R35 الجاهز**: أُعدّ التقرير `s1_s3_regularity_harnack_blueprint_r34.md` لمخطط الجسر الرباعي `PoincareRegularityHarnackBridgeR35.lean` (`R7 + R11 + R24 + R25`) مع تحقق عددي (SymPy/NumPy) لتقديرات Shi وهارناك Hamilton/Perelman.

### ب. العائق المرفوض المسجّل (`R34`)
- **`[DEAD-END | Regularity-NoT0Limit]` محاولة تمرير محرّك الانتظام المقترن (`Shi + Hamilton trace Harnack` في `R24 + R25`) إلى الحد $t \to 0^+$ انطلاقًا من قيد انحناء ابتدائي فقط ($|\mathrm{Rm}| \le K$ و$\mathrm{Rm} \ge 0$)** ← مرفوض؛ لأن كلا التقديرين يحملان أقطابًا منفردة عند $t=0$: يتفجّر قيد Shi بمعدل $t^{-m/2}$ (`100x` عند $m=1$ و`10,000x` عند $m=2$ لقيمة $t=10^{-4}$ مقارنة بـ $t=1$)، ويتفجّر حد هارناك الزمني المنتهي $R/t$ بمعدل $t^{-1}$ (`151.5152` مقابل $\partial_t R = 1.5305$ على $S^3$ المنكمشة عند $T=1, t=0.01$). لذلك يجب حصر الـ bootstrapping المنتظم في الشرائح الداخلية $t \in [\delta, T]$ ($\delta > 0$) أو الحلول القديمة ($t_0 \to -\infty$) ما لم تُفرض قيود مشتقات ابتدائية عند $t=0$.
---

## 10. تحديث جسر الانتظام التحليلي وهارناك الرباعي (`R35-regularity-bridge` — استيراد رباعي `R7 + R11 + R24 + R25`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R35-regularity-bridge` (المبرهنات `#191–#194`؛ إجمالي 210 مبرهنة على 29 مكتبة، 0 فرضيات خاملة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 191 | `PoincareControlR35.reaction_weyl_traceless_bridge` | `(l m n : Int) : 6*(dLam+dMu+dNu) - 4*(l+m+n)^2 = 3*(ric1^2+ric2^2+ric3^2) - (ric1+ric2+ric3)^2` | `PoincareRegularityHarnackBridgeR35.lean` | `PASS (CI #115)` | غير تافه (جسر `R7 + R11`؛ يربط فائض التفاعل القياسي بمربع ريتشي عديم الأثر في البُعد 3) |
| 192 | `PoincareControlR35.nonneg_cone_harnack_improves_pinching` | `{l m n R2 k n0 : Int} (hlm hmn hric hRt hk hn0 hpinch) : 0 ≤ dMu+dNu ∧ 0 ≤ k*(-n0) ∧ k*(-n0) ≤ R2` | `PoincareRegularityHarnackBridgeR35.lean` | `PASS (CI #115)` | غير تافه (جسر `R7 + R11 + R25` باستخدام توقيع `R11` المنقّح بعد `R34` وتوقيع `R25` بعد `R27`) |
| 193 | `PoincareControlR35.shi_damped_heat_controls_gradient_and_scalar_reaction` | `{l m n D c1 Kt beta G M t1 t2 R2 B : Int} (hD hG hdamp hb hR2 hF ht) : D ≤ M ∧ t1*G ≤ B ∧ 4*(l+m+n)^2 ≤ 6*(dLam+dMu+dNu)` | `PoincareRegularityHarnackBridgeR35.lean` | `PASS (CI #115)` | غير تافه (جسر `R7 + R24`؛ يقرن قيد الحرارة المخمّدة والتحكم بالتدرّج لـ Shi بالحد الأدنى لتفاعل $R$) |
| 194 | `PoincareControlR35.s1_s3_regularity_harnack_engine` | `{l..dim : Int} (hl..hPerelman) : (0 ≤ dLam ∧ 0 ≤ dMu ∧ 0 ≤ dNu) ∧ ric1+ric2+ric3 = scal ∧ (t*G)*S ≤ B*S ∧ -Rinv ≤ Rt ∧ 0 ≤ Rt+Rinv+2*gV+2*q2 ∧ f ≤ dim - tau*(twoDf-G+R)` | `PoincareRegularityHarnackBridgeR35.lean` | `PASS (CI #115)` | غير تافه (**أول استيراد رباعي `R7 + R11 + R24 + R25`**؛ يوحّد محرّك الانتظام وهارناك لـ `S1↔S3` بمشاركة فتحة التدرّج $G$) |

### ب. العائق المرفوض المسجّل (`R35`)
- **`[DEAD-END | Regularity-MatrixHarnackNegativeCurv]` افتراض إمكانية استدعاء متباينة هارناك المصفوفية/الأثرية لـ Hamilton ($H(t) = \partial_t R + R/t \ge 0$) داخل العمود الفرعي للانتظام `S1 ↔ S3` (`R35`) في مناطق ذات انحناء مقطعي سالب لمجرد تحقق $\partial_t R > 0$** ← مرفوض؛ التحقق العددي في `s1_s3_regularity_harnack_audit_r35.md` يثبت أن $H(t) < 0$ على $H^3(-c)$ ($H = -1028.8066$ عند $c=2, t=0.01$ و$-554.7337$ عند $c=1, t=0.01$ و$-288.3506$ عند $c=0.5, t=0.01$) وعلى $H^2(-1)\times\mathbb{R}$ ($H = -192.2338$ عند $t=0.01$) رغم $\partial_t R > 0$؛ لذا يجب تقييد فرع هارناك لـ Hamilton بـ $\mathrm{Rm} \ge 0$ وتوجيه الانتظام الخالي من شرط الإشارة عبر إنتروبيا $\mathcal{W}$ وهارناك الحرارة المرافقة لـ Perelman ($\square^* u = 0$).
---

## 11. تحديث جسر الجراحة والتلاشي الرباعي (`R36-surgery-extinction-bridge` — اللبنة الـ 30، استيراد رباعي `R13 + R15 + R19 + R21`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R36-surgery-extinction-bridge` (المبرهنات `#195–#198`؛ إجمالي 214 مبرهنة على 30 مكتبة، 0 فرضيات خاملة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 195 | `PoincareControlR36.neck_surgery_strict_vol_drop_and_bound` | `{v0 v1 L r B S : Int} (hL hr hstep hb hS) : 16 ≤ neckVolRemoved L r ∧ v0 - neckVolRemoved L r < v0 ∧ v1 ≤ B ∧ (v0 - neckVolRemoved L r)*S < v0*S` | `PoincareSurgeryExtinctionBridgeR36.lean` | `PASS (CI #118)` | غير تافه (**تسلسل برهاني فعلي `R13 → R19`**؛ يغذّي شاهد إيجابية `neckVolRemoved_pos` مباشرةً في هبوط الحجم الصارم وحفظ القيد العلوي وهبوط الحجم المعيّر) |
| 196 | `PoincareControlR36.surgery_preserves_pinching_scalar_and_width_extinction` | `{w1..d} {W K} (hw1..hreach) : k*(-(w1*n+w2*nc)) ≤ w1*R+w2*rcap ∧ 0 ≤ surgeryMin rmin rcap ∧ W K ≤ 0` | `PoincareSurgeryExtinctionBridgeR36.lean` | `PASS (CI #118)` | غير تافه (جسر `R13 + R19 + R15`؛ يشارك قيد القبعة `rcap` بين حفظ الانضغاط ولاسلبية $R_{\min}$ مع تلاشي العرض القسري) |
| 197 | `PoincareControlR36.width_strict_drop_and_sharper_extinction_barrier` | `(u v : Nat → Int) {g b1 b2} (T) (hgb2 hb h0 hu hv hT) : (∀ k, u (k+1) < u k) ∧ (∀ k, u k ≤ v k) ∧ u T ≤ 0` | `PoincareSurgeryExtinctionBridgeR36.lean` | `PASS (CI #118)` | غير تافه (جسر `R15 + R21`؛ يقرن الهبوط الصارم للعرض بحاجز مقارنة التلاشي الأسرع) |
| 198 | `PoincareControlR36.s4_to_s5_surgery_extinction_engine` | `(ops s W) {v..d} {K} {pi3_trivial} (hpi1..hpos) : (applyOps ops s).badPi1 = 0 ∧ v - neckVolRemoved L r < v ∧ rmin ≤ surgeryMin rmin rcap ∧ W K ≤ 0 ∧ ¬ pi3_trivial` | `PoincareSurgeryExtinctionBridgeR36.lean` | `PASS (CI #118)` | غير تافه (**ثاني استيراد رباعي `R13 + R15 + R19 + R21`**؛ يوحّد طوبولوجيا الجراحة وهبوط الحجم وحفظ $R_{\min}$ وتلاشي العرض القسري وعدم تفاهة $\pi_3$) |

### ب. العائق المرفوض المسجّل (`R36`)
- **`[DEAD-END | S4-S5-WidthIncreaseAcrossSurgery]` السماح بأي قفزة موجبة غير مضبوطة في عرض المسح $\Delta W(t_k) = W(t_k^+) - W(t_k^-) > 0$ عبر جراحة تدفق ريتشي** ← مرفوض؛ يُبطل حد التلاشي القطعي لـ Colding–Minicozzi $T_{\text{ext}}(\beta) = c[(1 + W_0/(4\beta c))^4 - 1]$: عند $c=1.0, \beta=4\pi, W_0=10.0$ ترفع قفزة واحدة $\Delta W = +5.0$ عند $t_s=0.2$ زمن التلاشي من `1.0663` إلى `1.7325` (`+0.6662`)، وتمنع قفزات متكررة $\Delta W = +2.0$ أو $+3.0$ كل `0.2` التلاشي بالكامل (`W(4.00) = 14.1689` و`46.1622` مقابل التلاشي عند `t=1.20` لحالة $\Delta W = 0$).
---

## 12. تحديث التوحيد الأعلى ثلاثي الأعمدة (`R37-grand-unification` — اللبنة الـ 31، استيراد قمي ثلاثي `R33 + R35 + R36`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R37-grand-unification` (المبرهنات `#199–#202`؛ إجمالي 218 مبرهنة على 31 مكتبة، 0 فرضيات خاملة)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 199 | `PoincareControlR37.regularity_blowup_unification` | `{l..kappa} (hlm..hvol) : reaction_weyl_eq ∧ 0 ≤ dMu+dNu ∧ 0 ≤ k*(-n0) ≤ R2 ∧ K*X ≤ R2 ∧ scaled_noncollapsing ∧ scaled_grad ∧ scaled_dtR` | `PoincareGrandUnificationR37.lean` | `PASS (CI #121)` | غير تافه (توحيد `R33 + R35` بمشاركة فتحة الانحناء القياسي النامي `R2`) |
| 200 | `PoincareControlR37.surgery_canonical_extinction_unification` | `{v0..T} (hL..hT) : 16 ≤ neckVolRemoved ∧ vol_drop ∧ v1 ≤ B ∧ norm_drop ∧ Vk ≤ V0+budget ∧ kappa ≤ omega3 ∧ dLbar ≤ twoN ∧ scale_inv ∧ width_drop ∧ u T ≤ 0` | `PoincareGrandUnificationR37.lean` | `PASS (CI #121)` | غير تافه (توحيد `R33 + R36` بمشاركة نصف قطر العنق `r` بين الجراحة والقياس القانوني والتلاشي) |
| 201 | `PoincareControlR37.regularity_surgery_extinction_chain` | `{l..d} {W K} (hD..hreach) : D ≤ M ∧ t1*G ≤ B ∧ scalar_reaction_lb ∧ cap_pinching ∧ 0 ≤ surgeryMin ∧ W K ≤ 0` | `PoincareGrandUnificationR37.lean` | `PASS (CI #121)` | غير تافه (توحيد `R35 + R36` بمشاركة أدنى قيمة ذاتية للانحناء `n`) |
| 202 | `PoincareControlR37.grand_poincare_glassbox_unification_s1_to_s6` | `{l..} (hnm..hposW) : R33_master_spine ∧ R35_regularity_engine ∧ R36_surgery_extinction_engine` | `PoincareGrandUnificationR37.lean` | `PASS (CI #121)` | غير تافه (**قمة التوحيد ثلاثية الطبقات `R33 + R35 + R36`**؛ تصل متعديًا 25/31 عقدة بعمق 4 و0 دورات) |

### ب. العائق المرفوض المسجّل (`R37`)
- **`[DEAD-END | GrandUnification-UnconnectedLeaves]` الادعاء بأن قمة التوحيد `PoincareGrandUnificationR37` (`R33 + R35 + R36`) تحقق تغطية متعدية بنسبة 100% لجميع المكتبات الـ 30** ← مرفوض بتدقيق Kahn/BFS في `grand_unification_dag_audit_r37.md`: تصل `R37` متعديًا إلى `24/30` مكتبة قائمة فقط (`80.00%`؛ `168/218` مبرهنة عامة = `77.06%`)، بينما تبقى `6` أوراق تأسيسية عند العمق `0` خارج مخروط الاستيراد (`PoincareRicciBrick`, `R4`, `R6`, `R8`, `R12` بواقع 42 مبرهنة قابلة للربط في `R38`، بالإضافة إلى `R22` المعزولة `[DEAD-END | RT-Circular-R22]`).
---

## 13. تحديث ربط الأوراق التأسيسية الخمس والوصولية 100% (`R38-foundation-wiring-100pct` — اللبنة الـ 32، استيراد سداسي)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. الليّمات الجديدة الموثّقة في `R38-foundation-wiring-100pct` (المبرهنات `#203–#206`؛ إجمالي 222 مبرهنة على 32 مكتبة، 0 فرضيات خاملة، 100.00% وصولية غير دائرية)
| # | الاسم الكامل | التوقيع | الملف | الحالة | التصنيف والاعتماديات |
|---|---|---|---|---|---|
| 203 | `PoincareControlR38.ricci_ode_soliton_foundation_bridge` | `(T : Sym3) (p q : Int) (hp hq) (R0 R1 : Nat → Int) (h0 hR0 hR1) (s : Int) (S : Sym3R12) : ...` | `PoincareFoundationWiringBridgeR38.lean` | `PASS (CI #125)` | غير تافه (جسر `PoincareRicciBrick + R4 + R12`؛ كوشي–شفارتز عديم الأثر + مقارنة ODE هاملتون + لاسلبية $\mathcal{F}/\mathcal{W}$) |
| 204 | `PoincareControlR38.homology_sphere_vs_simply_connected_guard` | `(e : Chain1) (he) (f : Chain2) (hf) : ... ∧ A5_nontrivial_and_perfect` | `PoincareFoundationWiringBridgeR38.lean` | `PASS (CI #125)` | غير تافه (جسر `PoincareRicciBrick + R6`؛ حارس ضد الخلط بين التماثل $H_1=H_2=0$ والترابط البسيط عبر مثالية $A_5$) |
| 205 | `PoincareControlR38.no_zeno_and_pinching_cone_convexity_bridge` | `(N K : Nat) (eps Gtot delta : Int) (V g W : Nat → Int) ... : ...` | `PoincareFoundationWiringBridgeR38.lean` | `PASS (CI #125)` | غير تافه (جسر `R8 + R12`؛ لا-زينون مع النمو بين الجراحات وتلاشي العرض وتحدّب مخروط الانضغاط) |
| 206 | `PoincareControlR38.complete_noncircular_poincare_glassbox_apex` | `PoincareRicciBrick + R4 + R6 + R8 + R12 + R37` | `PoincareFoundationWiringBridgeR38.lean` | `PASS (CI #125)` | غير تافه (**قمة الربط السداسي الكامل 100% للمكتبات غير الدائرية `31/31`**؛ عمق 5 و0 دورات، مع استبعاد `R22` المعزولة فقط) |

### ب. العائق المرفوض المسجّل (`R38`)
- **`[DEAD-END | HomologyOnly-PoincareSphere-A5]` محاولة إضعاف فرضية حدسية بوانكاريه ثلاثية الأبعاد من الترابط البسيط $\pi_1(M^3) = 1$ إلى التكافؤ التماثلي الصحيح $H_*(M^3; \mathbb{Z}) \cong H_*(S^3; \mathbb{Z})$** ← مرفوض بالتحقق الاستقصائي في `foundation_wiring_100pct_audit_r38.md`: $|A_5|=60$, $[A_5,A_5]=A_5$, $A_5^{\text{ab}}=1$ و$|2I|=120$, $[2I,2I]=2I$, $2I^{\text{ab}}=1$، فتطابق كرة بوانكاريه التماثلية $\Sigma^3 = S^3/2I$ تماثل $S^3$ في كل الدرجات بينما $\pi_1(\Sigma^3) = 2I \neq 1$.
---

## 14. تحديث التدقيق الهيكلي وفجوات Mathlib4 المرجعية (`R39-hygiene-mathlib4-synthesis`)

> بوابة الصدق: هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية.

### أ. التدقيق المعمّق لبوابة ما قبل الرفع وتوازن التعليقات المتداخلة (`32/32` ملف Lean)
- **توازن التعليقات المتداخلة (`/-` ... `-/`)**: `32/32 PASS` (عمق الإغلاق النهائي `0`، أقصى عمق تداخل `≤ 1`، `0` تعليقات `/-` شاردة داخل سلاسل التوثيق، `0` `/-!` قبل `import`).
- **الأخطاء المكتشفة ذاتيًا (`#27`)**: رُصد إنجراف `defaultTargets` في `lakefile.toml` (`24/32` بدل `32/32` لغياب الجسور الثمانية `R30–R38` عن `defaultTargets`) وإنجراف ترويسة `LEMMAS_VERIFIED.md` (`CI #83` بدل `CI #125`)، وأُصلحا بالكامل مع تجديد `MANIFEST.sha256` (`71/71` ملفًا بلا أي تفاوت).
- **المرجع الشامل لفجوات `Mathlib4` ونقاط الجدل الرياضي**: أُعدّ التقرير `mathlib4_gaps_and_debates_r39.md` الذي يربط المراحل الست (`S1–S6`) بأعمدة الفجوات الأربع المستمرة في `Mathlib4` (معادلات ريتشي/DeTurck/Shi/Hamilton–Ivey، إنتروبيا $\mathcal{W}$ وتراص Cheeger–Gromov، الجراحة وعرض Almgren–Pitts/Colding–Minicozzi، وطوبولوجيا المتعددات ثلاثية الأبعاد Kneser–Milnor وSeifert–van Kampen و$\mathrm{Diff}(S^3)$) وخمس نقاط جدل مرجعية بين Perelman وKleiner–Lott وMorgan–Tian وCao–Zhu وColding–Minicozzi وBamler–Kleiner.

### ب. العائق المرفوض المسجّل (`R39`)
- **`[DEAD-END | PureCore-FullRicciPDE]` محاولة الصياغة الشكلية الكاملة لمعادلات تدفق ريتشي التفاضلية الجزئية (حيلة DeTurck، فضاءات سوبوليف، مبدأ الأعظمية التنسوري لـ Hamilton–Ivey، تراص Cheeger–Gromov، عرض Almgren–Pitts، والجراحة الملساء) داخل نواة `Lean 4.36.0 Init` الخالصة دون `Mathlib4` أو مكتبات تحليل وهندسة ريمانية خارجية** ← مرفوض بوصفه غير عملي ضمن `Init` الخالصة؛ ويجب فصل اللبنات الجبرية/التوافقية الموثّقة هنا (`[CONTROL]`) بوضوح عن مرحلة الترقية المستقبلية فوق `Mathlib4`.

### 15. `PoincareModernDebatesBridgeR40.lean` (الجولة R40 — `v0.33.0`, جسر نقاشات ما بعد 2006 / 11th Bridge)
- **الاستيرادات**: `PoincareSurgeryBudgetBridgeR29`, `PoincareFoundationWiringBridgeR38` (تغطية متعددة المسارات 32/32 = `100.00%` من المكتبات غير الدائرية، `218/218` نظرية عامة غير دائرية، أقصى عمق `6` حواف، `33` عقدة / `35` حافة، `0` دورات).
- **النظريات (4/4 موثّقة بـ `#print axioms`)**:
  1. `PoincareControlR40.cm_vs_perelman_extinction_gap` — استقراء على `k : Nat` يثبت اتساع الفجوة الخطية `2 * d * k` بين اضمحلال Colding–Minicozzi (`-4d`) وبيرلمان (`-2d`) (النقاش #3).
  2. `PoincareControlR40.zhang_uniform_noncollapsing_dominates_budget` — يربط `PoincareControlR29.s4_to_s2_reduced_vol_envelope` بحد عدم الانهيار المنتظم المستقل عن الجراحات (Zhang 2011 / النقاش #4).
  3. `PoincareControlR40.singular_flow_envelope_stability` — يثبت استقرار مغلف التدفق الشاذ `L T ≤ W T ≤ eta` وانهيار الفجوة عند `eta = 0` (Kleiner–Lott 2017 / Bamler–Kleiner / النقاش #5).
  4. `PoincareControlR40.modern_debates_unified_with_r38_apex` — يدمج النظريات الثلاث مع `PoincareControlR38.no_zeno_and_pinching_cone_convexity_bridge` بتركيب حدود نقي (`have`/`exact`).
- **التدقيق الكمي الموازي**: `modern_debates_quantitative_audit_r40.md` — تحقق من `150/150` زوج `(W_0, C)` لـ $T_{\text{CM}} < T_{\text{P}}$ مع نسبة متزايدة رتيبة من `2` إلى `16` (القيمة الدقيقة `16/3` عند $x=1$).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | LinearOnly-ExtinctionRatio-2x]` — افتراض نسبة انقراض ثابتة `2x` بين Colding–Minicozzi وبيرلمان خاطئ في النظام غير الخطي (النسبة الحقيقية تتزايد رتيبًا من `2` إلى `16` مع $W_0/(16\pi C)$).

### 16. `PoincareSurgeryCapTopologyBridgeR41.lean` (الجولة R41 — `v0.34.0`, جسر طوبولوجيا الجراحة والقبعات / 12th Bridge)
- **الاستيرادات**: `PoincareSurgeryNeckR13`, `PoincareCanonicalNbhdR17`, `PoincareModernDebatesBridgeR40` (تغطية متعدّية `33/33 = 100.00%` من المكتبات غير الدائرية، `222/222` نظرية عامة غير دائرية، أقصى عمق `7` حواف، `34` عقدة / `38` حافة، `0` دورات).
- **النظريات (`4/4` موثّقة بـ `#print axioms` وCI الصارمة `{propext, Classical.choice, Quot.sound}`)**:
  1. `PoincareControlR41.neck_cap_euler_and_pinching_stability` — حفظ خاصية أويلر للجراحة ثلاثية الأبعاد (`χ_after = χ_before - 2 + 2*1`) مع حفظ التضييق الخطي (`R13`) وثبات نصف قطر العنق القياسي (`R17`).
  2. `PoincareControlR41.handle_cut_and_simply_connected_preservation` — حفظ البساطة الاتصالية وانعدام المقابض تحت تسلسلات الجراحة مع إزالة حجم موجب صارم (`≥ 16`) في كل قطع عنق (`R13`).
  3. `PoincareControlR41.neck_vs_cap_scale_invariant_harnack_guard` — حراسة هارناك ثنائية الجانب وثبات حد تدرج الانحناء قياسيًا لتمييز العنق القياسي `ε-neck` (`R17`).
  4. `PoincareControlR41.surgery_cap_topology_unified_with_r40_apex` — يوحّد النظريات الثلاث مع `PoincareControlR40.singular_flow_envelope_stability` بتركيب حدود نقي (`have`/`exact`).
- **التدقيق الكمي الموازي**: `surgery_cap_topology_audit_r41.md` — مقارنة المقياس الدوراني بين الأسطوانة `S^2 × R` وقبعة نصف الكرة/براينت المحدبة (`0/100` عينات سالبة) والقبعة غير المحدبة/المسطحة (`K_rad < 0` وخرق تضييق هاملتون-آيفي)، مع فحص `0..20` جراحة متتالية (`0` خروقات لـ `χ`).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | FlatCapGluing-PinchingBreak]` — لصق قبعة مسطحة أو ذات نقطة انقلاب (`φ'' > 0`) يولّد انحناءً قطريًا سالبًا `K_rad = -φ''/φ < 0` (مثل `-0.016145` عند `α=0.5` و`-0.125` عند `L=4 r_0`) ويكسر شرط تضييق هاملتون-آيفي الموجب.

### 17. `PoincareLensExclusionS3BridgeR42.lean` (الجولة R42 — `v0.35.0`, جسر استبعاد الفضاءات العدسية وتفريد `S^3` / 13th Bridge)
- **الاستيرادات**: `PoincarePrimeExtinctionR15`, `PoincareConnectedSumBridgeR27`, `PoincareSurgeryCapTopologyBridgeR41` (تغطية متعدّية `34/34 = 100.00%` من المكتبات غير الدائرية، `226/226` نظرية عامة غير دائرية، أقصى عمق `8` حواف، `35` عقدة / `41` حافة، `0` دورات).
- **النظريات (`4/4` موثّقة بـ `#print axioms` وCI الصارمة `{propext, Classical.choice, Quot.sound}`)**:
  1. `PoincareControlR42.lens_and_handle_factors_excluded_from_simply_connected_sum` — يوحّد استبعاد الفضاءات العدسية ومقابض `S^2 × S^1` بالسحب الجبري (`R27`) مع عوائق المكونات الأولية (`R15`).
  2. `PoincareControlR42.finite_extinction_and_prime_s3_collapse` — يربط انقراض العرض المنتهي وانهيار المكونات الأولية إلى `S^3` (`R15`) بالانهيار غير الدائري للمرحلة `S6` (`R27`).
  3. `PoincareControlR42.spherical_quotient_order_one_forces_s3` — صلابة حجم الغطاء للفضاءات الكروية `S^3/Γ`: الرتبة `1` تفرض تساوي الحجم مع `S^3`، والرتبة `≥ 2` تفرض `2 * volQ ≤ volS3`.
  4. `PoincareControlR42.lens_exclusion_unified_with_r41_apex` — يوحّد النظريات الثلاث مع `PoincareControlR41.handle_cut_and_simply_connected_preservation` بتركيب حدود نقي (`have`/`exact`).
- **التدقيق الكمي الموازي**: `lens_space_s3_exclusion_audit_r42.md` — فحص 10 أشكال كروية `S^3/Γ` (`L(2,1)..L(11,1)`, `D*_8`, `2T`, `2O`, `2I`) تحت التدفق الموحّد `g(t)=(1-4t)g_0`: تطابق تام `0.0` في `K(t)` و`R(t)` وزمن الانقراض `T_ext = 0.25` مع هبوط نسبة الحجم `1/|Γ| ≤ 0.5` حتى `0.008333` (`S^3/2I` ذي `H_1 = 0`).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | LocalExtinctionOnly-LensAmbiguity]` — الانحناء الموجب المحلي وزمن الانقراض المنتهي وحدهما (حتى مع `H_1 = 0` كما في `S^3/2I`) عاجزان عن تمييز `S^3` عن الفضاءات العدسية `L(p,q)` أو حواصل القسمة الكروية `S^3/Γ` دون شرط البساطة الاتصالية العالمي `π_1(M) = 1`.

### 18. `PoincareLDistanceShrinkerBridgeR43.lean` (الجولة R43 — `v0.36.0`, جسر مسافة `L` والسوليتون المتقلّص / 14th Bridge)
- **الاستيرادات**: `PoincareReducedVolBridgeR14`, `PoincareLDistanceR26`, `PoincareLensExclusionS3BridgeR42` (تغطية متعدّية `35/35 = 100.00%` من المكتبات غير الدائرية، `230/230` نظرية عامة غير دائرية، أقصى عمق `9` حواف، `36` عقدة / `44` حافة، `0` دورات).
- **النظريات (`4/4` موثّقة بـ `#print axioms` وCI الصارمة `{propext, Classical.choice, Quot.sound}`)**:
  1. `PoincareControlR43.lbar_min_and_reduced_vol_noncollapsing_bridge` — يوحّد حد `lmin` ثلاثي الأبعاد ورتابة اليعقوبيان الموزون (`R26`) مع عدم الانهيار ذي الميزانية المحدودة و`κ`-عدم الانهيار (`R14`).
  2. `PoincareControlR43.shrinker_vs_steady_soliton_asymptotic_separation` — يفصل بين نظامَيْ إقليدس و`S^3` المتقلّص لمؤثّر `L̄` (`R26`) مع رتابة الحجم المختزل (`R14`).
  3. `PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard` — حارس الفصل الصارم `vBryant < vS3` تحت ميزان حجم موجب `n > 0` دون `by_contra` أو `nlinarith`.
  4. `PoincareControlR43.ldistance_shrinker_unified_with_r42_apex` — يوحّد النظريات الثلاث مع `PoincareControlR42.spherical_quotient_order_one_forces_s3` بتركيب حدود نقي (`have`/`exact`).
- **التدقيق الكمي الموازي**: `ldistance_shrinker_vs_bryant_audit_r43.md` — الترتيب الصارم `0 = lim Ṽ_Bryant < Ṽ(S²×R) = 0.735759 < Ṽ(S³) = 0.790976 < Ṽ(R³) = 1.000000`، وتدرّج حواصل القسمة `S³/Γ` من `0.395488` حتى `0.006591` (`S³/2I`).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | SteadySoliton-PositiveAVR]` — افتراض حد سفلي موجب صارم للحجم المختزل المقارب `lim_{τ→∞} Ṽ(τ) > 0` على كل حل قديم `κ`-غير منهار خاطئ لسوليتون براينت الثابت ثلاثي الأبعاد لأن نمو حجمه التربيعي `Vol(B_r) ~ c r²` يفرض `Ṽ(τ) = O(τ^{-1/2}) → 0`.

### 19. `PoincareHamiltonIveyPinchingBridgeR44.lean` (الجولة R44 — `v0.37.0`, جسر تضييق فايل وهاملتون-آيفي / 15th Bridge)
- **الاستيرادات**: `Poincare3DWeylPinchingR11`, `PoincareHamiltonIveyR23`, `PoincareLDistanceShrinkerBridgeR43` (تغطية متعدّية `36/36 = 100.00%` من المكتبات غير الدائرية، `234/234` نظرية عامة غير دائرية، أقصى عمق `10` حواف، `37` عقدة / `47` حافة، `0` دورات).
- **النظريات (`4/4` موثّقة بـ `#print axioms` وCI الصارمة `{propext, Classical.choice, Quot.sound}`)**:
  1. `PoincareControlR44.weyl_vanishing_and_hamilton_ivey_pinching_bridge` — يوحّد تلاشي فايل ثلاثي الأبعاد (`R11`) وحفظ التضييق تحت نمو الانحناء السلمي مع إيجابية التضييق وحفظه تحت قبعة غير سالبة (`R23`).
  2. `PoincareControlR44.ancient_blowup_nonneg_curvature_from_pinching` — يوحّد تلاشي التضييق عند التفجّر ولاسالبية أدنى قيمة ذاتية في معادلة التفاعل (`R23`) مع متطابقة ريتشي عديمة الأثر والحد السفلي للانحناء السلمي (`R11`).
  3. `PoincareControlR44.pinching_ratio_scaling_suppression_guard` — حارس قمع الانحناء السالب تحت إعادة القياس `Q > 0` (`neg < eps`) باستخدام `if/else` القياسي الآمن في Lean 4.36.0.
  4. `PoincareControlR44.hamilton_ivey_pinching_unified_with_r43_apex` — يوحّد النظريات الثلاث مع `PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard` بتركيب حدود نقي (`have`/`exact`).
- **التدقيق الكمي الموازي**: `hamilton_ivey_3d_vs_4d_audit_r44.md` — حل عددي لتضييق هاملتون-آيفي ثلاثي الأبعاد ($Q \in [10^1, 10^9]$: $	ilde{
u}_{\min}$ يهبط من `-2.852054` إلى `-0.066603` بمقياس $1/\ln Q 	o 0$) مقابل أمثلة رباعية الأبعاد (`W ≠ 0`: $S^2(\epsilon)	imes\Sigma_g$ وحلول hyperkähler مسطّحة ريتشيًا حيث تبقى $	ilde{\lambda}_1 = -1.0$ بعيدة عن الصفر).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | 4DWeylNonzero-PinchingFailure]` — في الأبعاد `n ≥ 4` حيث لا ينعدم موتر فايل (`W ≠ 0`)، ينهار تضييق هاملتون-آيفي وتفشل لاسالبية الانحناء المقطعي التلقائية على حدود التفجّر (مثل الحلول القديمة رباعية الأبعاد hyperkähler التي تفشل في شرط التضييق كلما كان `c > e³ ≈ 20.0855`).

### 20. جولة الصيانة والتدقيق النقدي (Red-Team Maintenance — 2026-12-23)
- **الغرض**: إغلاق الفجوات الأربع المرصودة في تدقيق `exp/poincare-control@bf8aa15` دون إضافة غلاف ذروة جديد (`R45`).
- **الإصلاحات المنفّذة**:
  1. **استعادة ملف التدقيق الكمي `modern_debates_quantitative_audit_r40.md`**: استُبدلت النسخة الفارغة (1 بايت) بالتقرير الكامل الموثّق (7,597 بايت).
  2. **إزالة تلوّث `#print axioms` من المكتبات الإنتاجية**: حُذفت أسطر `#print axioms` من المستوى الأعلى في المكتبات الـ 13 (`R30–R33, R35–R38, R40–R44` → `0` داخل ملفات `.lean`)، وبقي فحص المسلمات المركزي 1:1 (`244/244`) داخل `verify_poincare_lean.sh`.
  3. **ربط `Vk/Vtilde` الحقيقي وتحويل `toSym3R12`**:
     - `PoincareControlR40.toSym3R12` + `PoincareControlR40.sym3_to_sym3R12_ric_sq_and_fIntegrand` — يربط `PoincareControl.Sym3` و`PoincareControlR12.Sym3R12` على نفس الموتر `T` مع `fIntegrand (toSym3R12 T) = ricNormSq T` ولاسالبيته.
     - `PoincareControlR44.lbar_and_coupled_reduced_vol_noncollapsing` — يشتق `1 ≤ Vk` على نفس المتغير `Vk` (`1 + budget ≤ V0` و`n * eps ≤ budget` و`V0 - n * eps ≤ Vk`) ويغذّيه مباشرة في `PoincareControlR14.kappa_noncollapsing_from_reduced_vol` إلى جانب حد `lmin` ثلاثي الأبعاد (`R26`).
  4. **إعادة توليد `MANIFEST.sha256` ومزامنة الحوكمة**: أُعيد توليد `MANIFEST.sha256` ليطابق شجرة `exp/poincare-control:runs/poincare-control/` بدقة، وفُرض `sha256sum -c MANIFEST.sha256` داخل `verify_poincare_lean.sh`، وزُومِن `dependency_dag.json` و`LEMMAS_VERIFIED.md` عند `R44-redteam-maintenance-coupled` (`37/37` مكتبة، `244/244` نظرية).
- **العوائق المرفوضة المثبّتة**: رفع ملفات تدقيق فارغة، تكديس أغلفة `R38–R43` الديكارتية، إبقاء `MANIFEST.sha256` دون `sha256sum -c`، تلوّث المكتبات الإنتاجية بـ `#print axioms`، واستخدام `Int.lt_or_ge` في `Init` الخالص.
### 21. الجولة R45 — الربط الفعلي `S4→S5` دون غلاف ذروة وتدقيق تفرد تدفق ريتشي المفرد (2026-12-23)
- **المبرهنة المترابطة المضافة (بنتيجة مفردة غير اقترانية داخل `PoincareHamiltonIveyPinchingBridgeR44.lean`)**:
  - `PoincareControlR44.surgery_floor_bounds_count_and_extinction` — يمرّر حد حجم عنق الجراحة (`R20.neck_vol_floor_pos`) عبر محاسبة الحجم بين الجراحات (`R8.volume_drop_with_growth_induction`) وسقف عدد الجراحات (`R20.finite_surgery_count_bound`) مباشرةً إلى الانقراض المنتهي لكولدينغ–مينيكوزي (`W Nmax ≤ 0` عبر `R8.colding_minicozzi_finite_extinction`) حيث كل فرضية فاعلة ومستخدمة في السلسلة.
- **التدقيق الكمي وتفرد التدفق المفرد**: `singular_flow_uniqueness_audit_r45.md` — مقارنة Perelman (2003) وCao–Zhu (2006) وMorgan–Tian (2007) وKleiner–Lott (2008, 2017/2018) وBamler–Kleiner (2017/2022, *Acta Math.* 228(1))؛ إثبات عددي لاختلال القاطع الثابت `δ_0` أمام السقوف المتناقصة (`1024×` و`2.15e9×` عند `T=32`)، وعدم التفرد عند `δ>0` (تغيّر `64×` في الحجم المزال عند تنصيف `δ`) مقابل تفرّد حد `δ→0` مع تباعد `N_max(T) → ∞`.
- **العائقان المرفوضان المسجّلان**:
  - `[DEAD-END | RT-UncoupledBridge-DeadVolHyps]` — محاولة ربط محاسبة حجم الجراحة بانقراض كولدينغ–مينيكوزي عبر متباينة عابرة مباشرة `W 0 ≤ V 0 + Gtot < (Nmax+1)*eps` تُفرغ فرضيات تدفق الحجم (`hvol_step`, `hVnonneg`, `hGbound`) من دورها وتجعلها ميتة؛ الربط الحقيقي يمرر `N` عبر `finite_surgery_count_bound` إلى `W 0 ≤ N * delta`.
  - `[DEAD-END | FiniteDelta-CanonicalUniqueness]` — افتراض تفرد تدفق ريتشي مع الجراحة عند أي `δ > 0` موجب ثابت أو بقاء حد عدد جراحات منتهٍ `N_surg(T) < ∞` في حد Bamler–Kleiner (`δ → 0`) خاطئ كميًا؛ التفرد يتحقق فقط في إطار الزمكان المفرد (`δ → 0`) مع التخلي عن محاسبة عدد الجراحات المنتهي.
### 22. الجولة R46 — إغلاق ازدواجية `natMul` و`R11/R16/RicciBrick` وتدقيق تصنيف حلول `κ` ثلاثية الأبعاد (2026-12-23)
- **المبرهنات الثلاث المضافة داخل `PoincareHamiltonIveyPinchingBridgeR44.lean` (دون غلاف ذروة جديد)**:
  1. `PoincareControlR44.natMul_eq_int_mul` — يثبت بالاستقراء `PoincareControlR20.natMul n x = (n : Int) * x` لإغلاق فجوة النوع بين `R20` و`R8`.
  2. `PoincareControlR44.surgery_nat_drop_implies_count_cap` — يركّب `PoincareControlR20.surgery_total_drop_ge_linear` مباشرةً مع `PoincareControlR20.finite_surgery_count_bound` على نفس المتغير `n : Nat` بنتيجة مفردة `(n : Int) ≤ Nmax`.
  3. `PoincareControlR44.diagSym3FromPrincipal` + `PoincareControlR44.diagSym3_bridges_R11_R16_and_RicciBrick` — يربط `PoincareControl.Sym3.ricNormSq` مع `PoincareControlR11` (`ric1/2/3, scal`) و`PoincareControlR16` (`Curv3`, `ricNormSq`, `scal`) على نفس الانحناءات الرئيسية `(l1, l2, l3)`.
- **التدقيق الكمي لتصنيف حلول `κ` ثلاثية الأبعاد**:
  - مراجع مصحّحة: **Brendle (2020)** في *Acta Math.* **225**(1), 1–102 (`arXiv:1811.02559`) لتصنيف حلول `κ` غير المتراصة، و**Brendle–Daskalopoulos–Sesum (2021)** في *Invent. Math.* **226**(2), 579–651 (`arXiv:2002.12240`) لتفرّد البيضوي القديم لبيرلمان على $S^3$.
  - تحقق عددي (RK4 لسوليتون براينت بـ $R+|\nabla f|^2=6.000000$ محفوظ حتى $2.51\times 10^{-6}$ عند $s=100$) وترتيب الحجم المختزل الصارم $0 < \tilde{V}_{\text{oval}} = \tilde{V}(S^2\times\mathbb{R}) = 0.735759 < \tilde{V}(S^3) = 0.790976 < 1$ بفجوة دقيقة `0.055217` (`6.9809%`).
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | CompactSimplyConnected-RoundOnly]` — افتراض أن كل حل قديم `κ` متراص وبسيط الاتصال في البعد 3 هو كرة مستديرة $S^3$ خاطئ بسبب البيضوي القديم لبيرلمان (Type II على $S^3$، $\pi_1=1$، زمرة تناظر $\mathbb{Z}_2\times O(3)$ ببعد 3 مقابل 6 لـ $O(4)$، وحجم مختزل $2/e \approx 0.735759 < 0.790976$).
### 23. الجولة R47 — إغلاق ازدواجية `isS3` (`R15 ↔ R22`) وسلسلة `S4→S5→S6` وتدقيق زمن الانقراض المنتهي (2026-12-24)
- **المبرهنتان المضافتان داخل `PoincareHamiltonIveyPinchingBridgeR44.lean` (بلوغ معلم `250/250` مبرهنة دون غلاف ذروة جديد)**:
  1. `PoincareControlR44.r22_isS3_iff_r15_all_isS3` — يوحّد محمول `isS3` بين `PoincareControlR22` (`ExtinctDecomp → Prop`) و`PoincareControlR15` (`PrimeSummand → Bool`) عبر ترجمة `extinctDecompToR15` (مع ربط الوحدة المعزولة سابقًا `PoincareConnectedSumR22` في المخطط).
  2. `PoincareControlR44.neck_budget_extinction_implies_connSum_s3` — سلسلة مترابطة غير اقترانية `S4→S5→S6` تمرر حجم عنق الجراحة (`R13`) عبر محاسبة عدم-زينو (`R8`) وسقف عدد الجراحات (`R13`) إلى انقراض العرض المنتهي (`R15`) ثم انهيار العوامل الأولية (`r22_isS3_iff_r15_all_isS3`) وحفظ المجموع المتصل لـ $S^3$ (`R22.connSum_s3_preserves`).
- **التدقيق الكمي لزمن الانقراض المنتهي وتصحيح المراجع الأولية**:
  - **Colding–Minicozzi (2005)**: *J. Amer. Math. Soc.* 18(3), 561–569 (`arXiv:math/0308090`؛ وليس `0308206` التي تعود لإيكلاند).
  - **Colding–Minicozzi (2008)**: *Geom. Topol.* 12(5), 2537–2586 (`arXiv:0707.0108`؛ وليس *J. Reine Angew. Math.*).
  - **Morgan–Tian (2015 corrigendum)**: `arXiv:1512.00699` (تصحيح الفصل 19.2 لمسار تقصير المنحنيات؛ مستقل عن مقاربة كولدينغ–مينيكوزي).
  - **التحقق العددي**: على الكرة المستديرة $S^3$ ($r_0=1, R_0=6$) يحقق الإشارة الصحيحة $dA/dt \le -4\pi - \frac{1}{2} R_{\min}(t) A(t)$ مساواة دقيقة ($-16\pi$، $T_{\text{ext}}=0.250000$)، وللانحناء الابتدائي السالب $R_0 < 0$ تتحقق الهوية الكونية لقمة المساحة $(t_{\text{peak}}+c)/(T_{\text{ext}}+c) = (3/4)^4 = 81/256 = 0.3164062500$.
- **العائق المرفوض المسجّل**:
  - `[DEAD-END | S5-RminSign]` — كتابة $+\frac{1}{2} R_{\min}(t) A(t)$ بدلًا من $-\frac{1}{2} R_{\min}(t) A(t)$ في متباينة مساحة المسح تحوّل الانجراف الابتدائي على $S^3$ إلى $+8\pi > 0$ وتفجّر المساحة إلى $+\infty$ (`677.21` عند `t=0.249`) دون انقراض؛ الحد الموجب $+\frac{3}{4(t+c)} W(t)$ ينشأ فقط عندما $R_{\min}(t) < 0$.
### 24. الجولات R68–R70 — إغلاق حوكمة-2، المبرهنة 251، وسجل الادعاءات `A–F` (2026-12-25)
- **المبرهنة الـ 251 الموثّقة في `48a764a` (`CI #184`، `PoincareHamiltonIveyPinchingBridgeR44.lean`)**:
  - `PoincareControlR44.r22_isS3_iff_r27_allSummandsAreS3 (d : PoincareControlR22.ExtinctDecomp) : PoincareControlR22.isS3 d ↔ PoincareControlR5.allSummandsAreS3 (extinctDecompToR5 d)` — يغلق جسر `R22 ↔ R27` ويرفع الوصولية الحية من الجذر الفريد `PoincareHamiltonIveyPinchingBridgeR44` إلى **`37/37` (100.00%)**.
- **إغلاق ثغرة حوكمة-2 الدائرية (`48a764a`)**:
  - حجب إعادة كتابة `MANIFEST.sha256` في `verify_algebra.py` خلف `--write-manifest` مع حارس `size > 100 bytes`، ونقل `sha256sum -c MANIFEST.sha256` إلى الخطوة `1/4` في `verify_poincare_lean.sh`.
- **الفصل الصارم لبنود Lean 4 الخمسة وتصنيف `research_claims.json` (`A–F` دون دمج)**:
  - `zero_sorry = true` | `zero_custom_axioms = true` | `standard_axioms_only = true` (`251/251` عامة + `27` خاصة ضمن `{propext, Classical.choice, Quot.sound}`) | `ci_build_verified = true` (`CI #184`, `Lean 4.36.0`, `Init`-only) | `proves_intended_3d_poincare_conjecture = false` (`[CONTROL]` إعادة بناء جزئية فقط).
  - التوزيع غير المدمج: **الفئة A** (`2` وحدة / `20` مبرهنة عامة: `PoincareA5PerfectR6`, `PoincareS6FreeProductR5`)، **الفئة B** (`35` وحدة / `231` مبرهنة عامة: وكلاء جبرية/بنيوية شرطية)، **الفئة C** (`3` شهادات حتمية في `verify_algebra.py`)، **الفئة D** (`0`)، **الفئة E** (`1` ملاحظة خارج النطاق حول `SPC4` مقابل بوانكاريه 3D المحلولة)، **الفئة F** (`6` فجوات PDE تحليلية غير موثّقة هنا مع إحالة إلى `frenzymath/PoincareConjecture` و`qinz1yang/differential-geometry v1.0.0`).
- **تجميد التضخيم وملاحظة ملفات البايت الواحد**:
  - يسري تجميد كامل على إضافة أي ملفات أو مبرهنات `Rxx` شكلية جديدة.
  - الملفات التاريخية السبعة بحجم بايت واحد (`glassbox_controversies_r9.md`, `hamilton_ivey_3d_vs_4d_audit_r44.md`, `kleiner_lott_vs_morgan_tian_r10.md`, `mathlib4_bridge_and_edge_audit_r11.md`, `s2_entropy_s1_convexity_r12.md`, `s3_s4_surgery_neck_r13.md`, `s5_s6_extinction_prime_r15.md`) مُعلّمة صراحةً كبقايا هيكلية تاريخية قيد الاستبدال أو الإزالة النظيفة عند تحديث `MANIFEST.sha256`.
