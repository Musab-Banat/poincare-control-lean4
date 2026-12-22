/-
  PoincareSurgeryBudgetBridgeR29.lean
  تاريخ الجولة: 2026-12-22
  المسار: Lean 4.36.0 (Path B) — الجولة R29
  المشروع: الصندوق الزجاجي [CONTROL] لحدسية بوانكاريه ثلاثية الأبعاد

  بوابة الصدق:
  هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية
  في صورة وحدة ربط عابرة حقيقية (Pure `Init` + استيرادان فعليان)
  تربط حدّ عدد الجراحات المستمد من أرضية حجم العنق (`PoincareControlR20`)
  بميزانية الخطأ وحفظ عدم الانهيار (`PoincareControlR14`).
  المسلمات المسموحة فقط: `{propext, Classical.choice, Quot.sound}`.
-/

import PoincareReducedVolBridgeR14
import PoincareSurgeryParamsR20

namespace PoincareControlR29

/-- (1) أرضية حجم العنق الموجبة تقيّد عدد الجراحات `n ≤ Nmax`. -/
theorem neck_floor_bounds_surgery_count
    {c0 hmin Vn n Vmax Nmax : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin))) :
    n ≤ Nmax := by
  have hdv : 0 < c0 * (hmin * hmin * hmin) :=
    PoincareControlR20.neck_vol_floor_pos hc0 hhmin
  exact PoincareControlR20.finite_surgery_count_bound hVn htot hdv hNmax

/-- (2) قيد عدد الجراحات `n ≤ Nmax` يقيّد الخطأ التراكمي `n * eps ≤ budget`. -/
theorem surgery_count_bounds_error_budget
    {c0 hmin Vn n Vmax Nmax eps budget : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin)))
    (heps : 0 ≤ eps)
    (hbudget : Nmax * eps ≤ budget) :
    n * eps ≤ budget := by
  have hn : n ≤ Nmax :=
    neck_floor_bounds_surgery_count hc0 hhmin hVn htot hNmax
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hn heps) hbudget

/-- (3) غلاف الحجم المختزل من S4 إلى S2: `Vk ≤ V0 + budget`. -/
theorem s4_to_s2_reduced_vol_envelope
    {c0 hmin Vn n Vmax Nmax V0 Vk eps budget : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin)))
    (heps : 0 ≤ eps)
    (hbudget : Nmax * eps ≤ budget)
    (hbound : Vk ≤ V0 + n * eps) :
    Vk ≤ V0 + budget := by
  have hneps : n * eps ≤ budget :=
    surgery_count_bounds_error_budget hc0 hhmin hVn htot hNmax heps hbudget
  exact PoincareControlR14.reduced_vol_finite_budget_noncollapsing hbound hneps

/-- (4) حفظ عدم الانهيار من S4 إلى S2 في اقتران واحد مع غلاف الحجم المختزل. -/
theorem s4_to_s2_noncollapsing_preserved
    {c0 hmin Vn n Vmax Nmax V0 Vk eps budget vol r3 kappa Vtilde : Int}
    (hc0 : 0 < c0)
    (hhmin : 0 < hmin)
    (hVn : 0 ≤ Vn)
    (htot : Vn + n * (c0 * (hmin * hmin * hmin)) ≤ Vmax)
    (hNmax : Vmax < (Nmax + 1) * (c0 * (hmin * hmin * hmin)))
    (heps : 0 ≤ eps)
    (hbudget : Nmax * eps ≤ budget)
    (hbound : Vk ≤ V0 + n * eps)
    (hr3 : 0 ≤ r3)
    (hkappa : 0 ≤ kappa)
    (hV : 1 ≤ Vtilde)
    (hbridge : kappa * r3 * Vtilde ≤ vol) :
    Vk ≤ V0 + budget ∧ kappa * r3 ≤ vol := by
  exact And.intro
    (s4_to_s2_reduced_vol_envelope hc0 hhmin hVn htot hNmax heps hbudget hbound)
    (PoincareControlR14.kappa_noncollapsing_from_reduced_vol vol r3 kappa Vtilde hr3 hkappa hV hbridge)

end PoincareControlR29
