هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# [CONTROL] تدقيق جسر المرحلة S2 ↔ S3 (الجولة R32 — Path A): من عدم الانهيار $\kappa$-noncollapsing إلى مبرهنة الجوار القانوني

- **النطاق المعزول:** `runs/poincare-control/` (الفرع `exp/poincare-control`).
- **تاريخ الجولة:** 2026-12-23 (Round R32 — Path A).
- **المراجع الأولية:** Perelman I (`arXiv:math/0211159`, §§4–7 & §§11–12)، Kleiner–Lott (`arXiv:math/0605667`, §§13–29 & §§46–55).
- **الاعتماديات المقروءة مسبقًا:** `s2_gaussian_density_bg_r18.md`، `s2_l_distance_reduced_vol_r26.md`، `s3_canonical_nbhd_grad_r17.md`، وسجل العوائق في `LEMMAS_VERIFIED.md`.

---

## 1. التحقق الرمزي والعددي للّاتغيّر القياسي (Scale Invariance) عبر $s \in \{10, 10^3, 10^6\}$

تحت التحويل المكافئ الثلاثي الأبعاد ($n=3$, $s>0$):
$$\tilde{g} = s^2 g,\qquad \tilde{\tau} = s^2 \tau,\qquad \tilde{r} = s r,\qquad \tilde{f} = f$$
تتحول الكميات الهندسية وفق:
$$\mathrm{Vol}_{\tilde{g}}(B_{\tilde{g}}(x,\tilde{r})) = s^3\,\mathrm{Vol}_g(B_g(x,r)),\qquad \tilde{R} = s^{-2}R,\qquad |\tilde{\nabla}\tilde{f}|_{\tilde{g}}^2 = s^{-2}|\nabla f|_g^2.$$

### أ. نتائج التحقق الرمزي (SymPy)
| الكمية | التعبير قبل التحويل | التعبير بعد التحويل | الفرق الرمزي (`simplify`) |
|---|---|---|---|
| نسبة الحجم ثلاثية الأبعاد | $\dfrac{\mathrm{Vol}(B(x,r))}{r^3}$ | $\dfrac{s^3\,\mathrm{Vol}(B(x,r))}{(sr)^3}$ | `0` |
| عامل متكامل إنتروبيا $\mathcal{W}$ | $\tau\bigl(R + |\nabla f|_g^2\bigr)$ | $(s^2\tau)\bigl(s^{-2}R + s^{-2}|\nabla f|_g^2\bigr)$ | `0` |
| عنصر القياس الغوسي | $(4\pi\tau)^{-3/2}\,dV_g$ | $(4\pi s^2\tau)^{-3/2} s^3\,dV_g$ | `0` |
| متكامل $\mathcal{W}$ الكامل | $[\tau(R+|\nabla f|^2)+f-3](4\pi\tau)^{-3/2}e^{-f}\,dV$ | مطابقة تامة | `0` |

### ب. نتائج التحقق العددي (NumPy)
باستخدام معاملات الاختبار الأساسية $\tau_0 = 2.5$، $r_0 = 0.7$، $R_0 = 1.8$، $|\nabla f|_0^2 = 0.45$، و$\mathrm{Vol}_0 = 0.85 \cdot \frac{4}{3}\pi r_0^3$:

| عامل القياس $s$ | $\mathrm{Vol}(B)/r^3$ | الخطأ المطلق | $\tau(R+|\nabla f|^2)$ | الخطأ المطلق | $(4\pi\tau)^{-3/2}\mathrm{Vol}$ | الخطأ المطلق |
|---:|---:|---:|---:|---:|---:|---:|
| $1$ (الأساس) | `3.560471674068431` | `0.000e+00` | `5.625000000000000` | `0.000e+00` | `0.006935485147525` | `0.000e+00` |
| $10^{1}$ | `3.560471674068431` | `8.882e-16` | `5.625000000000001` | `8.882e-16` | `0.006935485147525` | `8.674e-19` |
| $10^{3}$ | `3.560471674068431` | `8.882e-16` | `5.625000000000000` | `0.000e+00` | `0.006935485147525` | `8.674e-19` |
| $10^{6}$ | `3.560471674068431` | `8.882e-16` | `5.625000000000000` | `0.000e+00` | `0.006935485147525` | `8.674e-19` |

يتطابق الثبات القياسي حتى دقة الآلة ($\le 8.882\times 10^{-16}$)، ما يؤكد أن خاصية $\kappa$-noncollapsing لا تتأثر بتفجير المقياس المكافئ $s_k = Q_k^{1/2} \to +\infty$ أثناء أخذ نهايات Cheeger–Gromov.

---

## 2. الحدّ الأدنى لمسافة $\mathcal{L}$ ($\ell_{\min} \le 3/2$) ومقارنة الحجم المختزل $\tilde{V}(\bar{\tau})$

### أ. اشتقاق الحدّ الأدنى ثلاثي الأبعاد
من متباينة بيرلمان (بالاصطلاح الريماني $\Delta = +\sum_i \partial_{ii}$ وبالمعنى الحاجزي خارج موضع القطع $\mathcal{L}$-cut locus، `Perelman I §7.1`؛ `Kleiner–Lott §24`):
$$\partial_{\bar{\tau}}\bar{L} + \Delta\bar{L} \le 2n,\qquad \bar{L}(q,\bar{\tau}) := 2\sqrt{\bar{\tau}}\,L(q,\bar{\tau}) = 4\bar{\tau}\,\ell(q,\bar{\tau}).$$
عند نقطة الصغرى المكانية يكون $\Delta\bar{L}\ge 0$ حاجزيًا، فينتج:
$$\partial_{\bar{\tau}}\bar{L}_{\min}(\bar{\tau}) \le 2n \implies \bar{L}_{\min}(\bar{\tau}) \le 2n\bar{\tau} \implies \exists\,q\in M:\ \ell(q,\bar{\tau}) \le \frac{n}{2}.$$
وفي الأبعاد:
- $n=2 \implies \ell_{\min} \le 1.0$،
- **$n=3 \implies \ell_{\min} \le 3/2 = 1.5$**،
- $n=4 \implies \ell_{\min} \le 2.0$.

### ب. مقارنة الحجم المختزل: الفضاء الإقليدي $\mathbb{R}^3$ مقابل الكرة المنكمشة $S^3$
| النموذج الهندسي | $L$ | $\ell$ | $\bar{L}$ | فحص $\partial_{\bar{\tau}}\bar{L}+\Delta\bar{L}$ | الصيغة المغلقة لـ $\tilde{V}(\bar{\tau})$ | القيمة العددية (SymPy/NumPy) |
|---|---|---|---|---:|---|---:|
| $\mathbb{R}^3$ المسطّح ($R=0$, $\gamma(\tau)=\sqrt{\tau/\bar{\tau}}\,x$) | $\dfrac{\|x\|^2}{2\sqrt{\bar{\tau}}}$ | $\dfrac{\|x\|^2}{4\bar{\tau}}$ | $\|x\|^2$ | `0 + 6 = 6` | $1$ | `1.000000000000` |
| $S^3$ المنكمشة ($g(\tau)=4\tau g_{S^3(1)}$, $R(\tau)=\frac{3}{2\tau}$, $\gamma(\tau)\equiv p$) | $3\sqrt{\bar{\tau}}$ | $\dfrac{3}{2}$ | $6\bar{\tau}$ | `6 + 0 = 6` | $2\sqrt{\pi}\,e^{-3/2}$ | `0.7909758232164979` |

- **فحص الاستقلال عن $\bar{\tau} \in \{0.25, 1.0, 2.5, 10.0\}$ (بالتعويض $u=\sqrt{\tau}$):**
  - على $\mathbb{R}^3$: `V_tilde = 1.000000000000` بخطأ مطلق `3.33e-16` عند جميع القيم.
  - على $S^3$: `ell_const = 1.500000000000`، و`V_tilde = 0.790975823216` بخطأ مطلق `2.22e-16` عند $\bar{\tau}\in\{0.25, 1.0\}$ و`1.11e-16` عند $\bar{\tau}\in\{2.5, 10.0\}$.
- **الفجوة الصارمة مقارنةً بالفضاء الإقليدي:**
  $$1 - 2\sqrt{\pi}\,e^{-3/2} = 0.2090241768 > 0.$$
  *(ملاحظة دقة: $2\sqrt{\pi}\,e^{-3/2}$ هي القيمة الدقيقة لتكامل الحجم المختزل باستخدام المنحنى الثابت $\ell_{\mathrm{const}}=3/2$ على $S^3$ المنكمشة، وهي مستقلّة عن $\bar{\tau}$ وتمثّل حدًا أعلى صارمًا أقل من $1$ مقارنةً بـ $\mathbb{R}^3$.)*

---

## 3. كيف يُغلق جسر `S2 ↔ S3` حلقة الاعتماديات السداسية (`S1 → S2 → S3 → S4 → S5 → S6`)؟

يُمثّل هذا الجسر المفصل التحليلي الذي يمنع انفصال التراص عن الجراحة:

1. **المدخل من `S1` (Hamilton–Ivey Pinching):**
   تحت شرط تقوس ابتدائي محصور على $M^3$، يضمن انضغاط Hamilton–Ivey (`Perelman I §12.1`) أن أي نهاية تفجّر معاد تطبيعها $\bigl(M_k, g_k(t), x_k\bigr)$ حيث $Q_k = R(x_k, t_k) \to +\infty$ و$\tilde{g}_k(\tilde{t}) = Q_k g(t_k + Q_k^{-1}\tilde{t})$ تحقّق $\mathrm{Rm}_\infty \ge 0$ في الحد. لكن هذا الشرط وحده لا يمنع انهيار نصف قطر الحقن.
2. **المدخل من `S2` ($\kappa$-noncollapsing عبر $\mathcal{W}$ و$\tilde{V}$):**
   - تضمن رتابة إنتروبيا بيرلمان $\mu(g,\tau)/\mathcal{W}$ (`Perelman I §4`) ورتابة الحجم المختزل $\tilde{V}(\bar{\tau})$ مع القيد $\ell_{\min}\le 3/2$ (`Perelman I §7`) بقاءَ شرط $\kappa$-noncollapsing محفوظًا بعد إعادة التطبيع (بفضل الثبات القياسي المثبت في القسم 1):
     $$\frac{\mathrm{Vol}_{\tilde{g}_k}(B_{\tilde{g}_k}(x, r))}{r^3} \ge \kappa > 0$$
     كلما تحقق $|\mathrm{Rm}_{\tilde{g}_k}| \le r^{-2}$ على الكرة المكافئة.
   - بالجمع مع تقديرات شي المحلية (`Shi` bounds) لحصر $|\nabla^m \mathrm{Rm}|$، تفرض مبرهنة **Cheeger–Gromov–Taylor** حدًا أدنى موحّدًا لنصف قطر الحقن عند نقطة الأساس:
     $$\mathrm{inj}_{\tilde{g}_k}(x_k) \ge c(\kappa)\,r_0 > 0.$$
3. **العبور إلى `S3` (اختيار النقاط + تراص Cheeger–Gromov + الجوار القانوني):**
   - عبر **انتقاء النقاط (Perelman's Point-Picking, `Perelman I §12.1`)** نحصل على تطبيع غير تافه $R_{\tilde{g}_k}(x_k, 0) = 1$ مع تحكم منتظم في الانحناء على كرات مكافئة آخذة في الاتساع نحو $(-\infty, 0]$.
   - يعطي **تراص Cheeger–Gromov** (الممكَّن بفضل الحد الأدنى لـ $\mathrm{inj}$ من `S2` وحدود المشتقات من `Shi`) نهايةً ملساء تامة قديمة غير مسطّحة $\bigl(M_\infty, g_\infty(t), x_\infty\bigr)$ هي **$\kappa$-solution** بتقوس غير سالب ($\mathrm{Rm}_\infty \ge 0$ من `S1`)، ومن ثمّ تثبت **مبرهنة الجوار القانوني (Canonical Neighborhood Theorem)** بتكوينات $\varepsilon$-neck أو $\varepsilon$-cap أو مكوّنات $C$-component، مع حدود المشتقات الموحّدة $|\nabla R|\le \eta R^{3/2}$ و$|\partial_t R|\le \eta R^2$.
4. **إغلاق الحلقة `S1 → S2 → S3 → S4 → S5 → S6`:**
   - **`S3 → S4`:** تُتيح الجوارات القانونية تنفيذ جراحات الأعناق عند المقياس الهرمي $\delta(t)\ll r(t)$ مع هبوط حجمي منتظم $\Delta V_{\mathrm{surg}}\ge c_0 h_{\min}^3 > 0$ (No-Zeno).
   - **`S4 → S2`:** يضبط تسلسل القطع $\delta(t)$ تراكم الخطأ الجراحي في $\tilde{V}$ (`R29`)، مما يحفظ $\kappa$-noncollapsing استقرائيًا عبر أزمنة الجراحة.
   - **`S4 → S5 → S6`:** بعد تناهي الجراحات يدفع مسح الكرات $S^2$ (Colding–Minicozzi / Perelman III) مع $\pi_1(M)=1$ التدفق إلى فناء في زمن محدود (`S5`)، ويُقصي تفكيك Kneser–Milnor مع غروشكو وجراحة $S^2$ الفاصلة جميع المقابض والعوامل الكروية غير التافهة ليُبقي فقط $M \cong S^3$ (`S6`).

---

## 4. العائقان المرفوضان الجديدان (Non-Duplicate Dead-Ends)

- **`[DEAD-END | S2-S3-CollapseToLowerDim]`**: افتراض أن حدود الانحناء المنتظمة ($|\mathrm{Rm}_{\tilde{g}_k}| \le C$) مع انضغاط Hamilton–Ivey ($\mathrm{Rm}_\infty \ge 0$) وحدها كافية لمنح تراص Cheeger–Gromov إلى متشعّب ثلاثي الأبعاد كامل غير منهار (Non-collapsed 3D limit) ← **مرفوض**؛ فدون الحدّ الأدنى للحجم $\mathrm{Vol}(B)/r^3 \ge \kappa > 0$ من `S2` (الذي يفعّل Cheeger–Gromov–Taylor لإعطاء $\mathrm{inj}_{\tilde{g}_k}(x_k) \ge c(\kappa) > 0$)، قد تنهار المتتالية بنمط Gromov–Hausdorff إلى فضاء بعده أقل ($n' \le 2$، مثل انهيار الألياف الدائرية على $T^3$ أو $S^2(r)\times S^1(\varepsilon)$ عندما $\varepsilon \to 0$) فيفشل استخلاص $\kappa$-solution ثلاثي الأبعاد وإثبات مبرهنة الجوار القانوني.
- **`[DEAD-END | S2-S3-UnrescaledKappa]`**: صياغة شرط $\kappa$-noncollapsing باستخدام نصف قطر مكاني مطلق ثابت $r_0$ مستقل عن زمن التراجع $\sqrt{\tau}$ أو عن مقياس التفجير $s_k = Q_k^{1/2}$ عند الانتقال إلى متتالية الجوار القانوني ← **مرفوض**؛ فالثبات القياسي التام لـ $\mathrm{Vol}(B(x,r))/r^3$ و$\tau(R+|\nabla f|^2)$ تحت $(g, \tau, r) \mapsto (s^2 g, s^2 \tau, sr)$ يفرض أن يُقرن شرط عدم الانهيار بالمقياس المكافئ الموحّد $r \sim \sqrt{\tau} \sim Q_k^{-1/2}$، وإلا فإنه يتدهور أو يفقد تناسقه عند تمرير $\tilde{g}_k = Q_k g(t_k + Q_k^{-1}\tilde{t})$ إلى النهاية $Q_k \to +\infty$.

---

## 5. ملخص عدم التكرار وضبط النطاق

- لا يُكرّر هذا التقرير العوائق السابقة: `[DEAD-END | S2-BG]` و`[DEAD-END | S2-Scale]` (`R18`)، أو `[DEAD-END | S2-L-Sign]` و`[DEAD-END | S2-L-Smooth]` (`R26`)، أو `[DEAD-END | S3-Grad]` و`[DEAD-END | S3-Radius]` (`R17`)، أو `[DEAD-END | S1-S3-NoNoncollapsing]` و`[DEAD-END | S1-S3-FlatLimit]` (`R31`).
- لم يتم تعديل `LEMMAS_VERIFIED.md` أو `lakefile.toml` أو الدفع إلى GitHub وفق قيود هذه الجولة.
