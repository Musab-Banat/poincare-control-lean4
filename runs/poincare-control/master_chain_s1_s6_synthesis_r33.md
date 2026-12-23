هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# التوليف المرجعي الشامل وتدقيق الجدل الرياضي لسلسلة الاعتماديات `S1 → S6` (الجولة R33 — المسار A)

- **المشروع / النطاق المعزول:** `[CONTROL]` — Glass-Box 3D Poincaré (`runs/poincare-control/`, الفرع `exp/poincare-control`).
- **التاريخ:** 2026-12-23 | **بوابة Lean 4.36.0 المرجعية:** `CI #107 PASS` (**27 مكتبة `Init`-only، 202 مبرهنة**، `0 sorry`، `0 admit`، `0 native_decide`، `0 bv_decide`، قائمة بيضاء للمسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`).
- **السلم الأحمر الصارم:** `3/5` (مخطط هندسي كامل + لبنات جبرية واستقرائية وجسور استيراد عابرة مصرّفة في Lean 4.36.0؛ يُحظر الادّعاء بأنه برهان شكلي كامل لحدسية بوانكاريه).
- **عدم تعديل السجلات المحمية:** لم تُعدَّل `LEMMAS_VERIFIED.md` ولا `lakefile.toml` ولم يُرفع أي التزام إلى GitHub في هذه الجولة.

---

## 1. مصفوفة الاعتماديات الكاملة `S1 → S2 → S3 → S4 → S5 → S6`

| المرحلة | الدور الرياضي والمدخلات / المخرجات | المراجع القانونية الأولية | لبنات Lean 4.36.0 الموثّقة (`Init`-only) | الجسور العابرة (`R27`, `R29`, `R30`, `R31`, `R32`, `R33`) | فجوة الشكلنة الصادقة (Unformalized in pure `Init`) |
|---|---|---|---|---|---|
| **`S1`** | **وجود وتفرّد تدفق Ricci قصير المدى + انضغاط Hamilton–Ivey:** من متعددة ثلاثية ملساء مغلقة متصلة بسيطة الاتصال $(M^3, g_0)$ (وجود وتفرّد البنية الملساء عبر Moise 1952 / Munkres 1960) إلى حل أملس وحيد $\partial_t g = -2\mathrm{Ric}(g)$ على $[0, T_{\max})$، معيار التفجر $\sup|\mathrm{Rm}|\to\infty$، وتقدير الانضغاط الثلاثي $R \ge X(\ln X + \ln(1+t) - 3)$. | Hamilton (1982, 1995); DeTurck (1983); Moise (1952) & Munkres (1960); Perelman I ([arXiv:math/0211159](https://arxiv.org/abs/math/0211159)); Kleiner–Lott (2008, [arXiv:math/0605667](https://arxiv.org/abs/math/0605667)); Morgan–Tian (2007). | `PoincareRicciBrick.lean` (12 thms)، `PoincareODEComparisonR4.lean` (4 thms)، `PoincareHamiltonReactionR7.lean` (6 thms)، `Poincare3DWeylPinchingR11.lean` (12 thms)، `PoincareHamiltonIveyR23.lean` (8 thms). | **`R31`** (`PoincarePinchingCanonicalBridgeR31.lean`, 4 thms — استيراد ثلاثي `R23+R16+R17`)؛ **`R33`** (توليف الاعتمادية الكاملة + تدقيق DAG). | لا يوجد في `Init` أي إثبات للمعادلات التفاضلية الجزئية المكافئة (**DeTurck trick**، الوجود والتفرّد قصير المدى، وتجانس $C^\infty$) ولا لمبدأ النهاية العظمى التنسوري لهاملتون في البعد 3. |
| **`S2`** | **رتابة $\mathcal{W}$-entropy وتقديرات Shi وهارناك ومسافة $\mathcal{L}$ وعدم الانهيار $\kappa$:** إثبات رتابة $\mu(g,\tau)/\mathcal{W}$ والحجم المختزل $\tilde{V}(\bar{\tau})$ مع $\ell_{\min}\le 3/2$، حدود المشتقات المحلية لشي، هارناك لـ Hamilton/Perelman، واستنتاج $\kappa$-noncollapsing عند المقياس المكافئ $r \sim \sqrt{\tau}$. | Perelman I (§§4–7, [arXiv:math/0211159](https://arxiv.org/abs/math/0211159)); Shi (1989); Hamilton (1993); Kleiner–Lott (2008, §§13–29); Morgan–Tian (2007); Qi S. Zhang (2009). | `PoincarePerelmanSolitonConeR12.lean` (8 thms)، `PoincareReducedVolBridgeR14.lean` (10 thms — شاملاً `#165–#166` لميزانية الخطأ الموجبة `eps`)، `PoincareGaussianDensityR18.lean` (8 thms)، `PoincareShiEstimatesR24.lean` (8 thms)، `PoincareHarnackLYHR25.lean` (8 thms)، `PoincareLDistanceR26.lean` (8 thms). | **`R29`** (`PoincareSurgeryBudgetBridgeR29.lean`, 4 thms — استيراد مزدوج `R14+R20` للربط `S4→S2`)؛ **`R32`** (`PoincareNoncollapsingCanonicalBridgeR32.lean`, 4 thms — استيراد ثلاثي `R18+R26+R17` للربط `S2→S3`)؛ **`R33`**. | غياب شكلنة تحليل معادلة الحرارة العكسية المرافقة، متباينة Sobolev اللوغاريتمية، اشتقاقات $\mathcal{W}$-entropy و$\tilde{V}(\tau)$، مبدأ النهاية العظمى لـ Shi وHarnack، وتحليل موضع القطع الحاجزي $\mathcal{L}$-cut locus. |
| **`S3`** | **الجوارات القانونية وتصنيف حلول $\kappa$ القديمة ثلاثية الأبعاد:** دمج $\mathrm{Rm}_\infty \ge 0$ (`S1`) مع $\kappa$-noncollapsing (`S2`) وانتقاء النقاط (`Point-Picking`) وتراص Cheeger–Gromov لإثبات مبرهنة الجوار القانوني ($\varepsilon$-neck، $\varepsilon$-cap، أو $S^3/\Gamma$) وتصنيف الحلول القديمة غير المتراصة (سوليتون Bryant). | Perelman I (§§11–12); Perelman II (§1, [arXiv:math/0303109](https://arxiv.org/abs/math/0303109)); Kleiner–Lott (§§38–55); Morgan–Tian (Ch. 9–12); Brendle (2013, 2020) لتناظر الدوران الكامل وتفرّد سوليتون Bryant. | `PoincareKappaSolutionR16.lean` (8 thms)، `PoincareCanonicalNbhdR17.lean` (8 thms). | **`R31`** (`R23+R16+R17`)؛ **`R32`** (`R18+R26+R17`)؛ **`R33`** (دمج مساري `S1→S3` و`S2→S3` داخل التوليف الكلي). | غياب **تراص Cheeger–Gromov / Hamilton** (ومبرهنة Cheeger–Gromov–Taylor لنصف قطر الحقن)، ونظرية التصنيف التحليلي للحلول القديمة $\kappa$-solutions (بما في ذلك برهان Brendle 2020). |
| **`S4`** | **تدفق Ricci مع الجراحة بمعاملات مضبوطة استقرائيًا:** قصّ الأعناق بمقياس هرمي $0 < h(t) \ll \delta(t)r(t)$ وإلصاق أغطية الحل القياسي، مع حفظ حاجز $R_{\min}(t)$، تناقص الحجم المطبَّع $\hat{V}(t)$، وامتناع تراكم زينو $N(T) \le \lfloor V_{\max}(T)/(c_0 h_{\min}^3)\rfloor < \infty$. | Perelman II (§§2–5, [arXiv:math/0303109](https://arxiv.org/abs/math/0303109)); Kleiner–Lott (§§67–81); Morgan–Tian (Ch. 13–17); **Bamler–Kleiner (2017–2022)** كبديل قانوني وحيد عبر التفردات. | `PoincareNoZenoExtinctionR8.lean` (5 thms)، `PoincareSurgeryNeckR13.lean` (9 thms)، `PoincareScalarMinSurgeryR19.lean` (8 thms)، `PoincareSurgeryParamsR20.lean` (8 thms). | **`R29`** (`PoincareSurgeryBudgetBridgeR29.lean`, 4 thms — `R14+R20`: ربط سقف عدد الجراحات `Nmax` بميزانية خطأ $\tilde{V}$ لحفظ $\kappa$)؛ **`R33`**. | غياب **اللصق الهندسي للجراحة** بالحل القياسي الأملس، والبرهان الاستقرائي غير الدائري الكامل لانتقاء $(r(t), \delta(t), \kappa(t))$ على شرائح $[t_i, t_{i+1}]$، وهندسة تجنّب $\mathcal{L}$-geodesics للأغطية الجراحية. |
| **`S5`** | **الانقراض في الزمن المنتهي (اختصار بوانكاريه فقط):** لمتعددة مغلقة موجهة أولية غير لاكروية (تحديدًا $\pi_1(M)=1 \implies \pi_3(M)\neq 0$)، تتجاوز متباينة العرض تفكيك السميك–الرقيق وانهيار Perelman II §7.4 بالكامل عبر $d^+W/dt \le -\beta + \frac{3}{4(t+c)}W$ ($\beta = 2\pi$ في Perelman III أو $4\pi$ في Colding–Minicozzi) وصولًا إلى $T_{\mathrm{ext}} < \infty$. | Perelman III ([arXiv:math/0307245](https://arxiv.org/abs/math/0307245)); Colding–Minicozzi (2005, [arXiv:math/0308090](https://arxiv.org/abs/math/0308090); 2008, [arXiv:0707.0108](https://arxiv.org/abs/0707.0108)); Morgan–Tian (2007, Ch. 18–19 + erratum 2015 [arXiv:1512.00699](https://arxiv.org/abs/1512.00699)). | `PoincarePrimeExtinctionR15.lean` (8 thms)، `PoincareExtinctionBoundsR21.lean` (8 thms). | **`R30`** (`PoincareExtinctionS6BridgeR30.lean`, 4 thms — استيراد بعمق `2`: `R21 + R27 → R5`)؛ **`R33`**. | غياب نظرية **مسح Min-Max لـ Almgren–Pitts / Birkhoff** واستبدال الخرائط التوافقية، وبرهان Gauss–Bonnet التكاملي لعرض $S^2$، وبرهان عدم ارتفاع العرض $W(g(t))$ عند أزمنة الجراحة. |
| **`S6`** | **إعادة البناء الطوبولوجي والتشاكل التفاضلي مع $S^3$:** عكس الجراحات على كرات $S^2$ ينتج جمعًا متصلًا $\bigl(\#_{i=1}^k S^3/\Gamma_i\bigr) \# \bigl(\#_{j=1}^r S^2\times S^1\bigr)$؛ ثم $\pi_1(M)=1$ عبر الارتدادات في الجداء الحر (Seifert–van Kampen / Grushko) تُسقط $r=0$ و$|\Gamma_i|=1$، وتُغلق Smale (1959) التشاكل التفاضلي $M \cong_{\mathrm{diff}} S^3$. | Perelman II & III; Milnor (1962) / Kneser (1929); Smale (1959) ($\pi_0(\mathrm{Diff}^+(S^2))=1$); Morgan–Tian (Ch. 18–19). | `PoincareS6FreeProductR5.lean` (7 thms)، `PoincareA5PerfectR6.lean` (13 thms)، `PoincareConnectedSumR22.lean` (8 thms — مساعد تعريفي). | **`R27`** (`PoincareConnectedSumBridgeR27.lean`, 4 thms — استيراد فعلي لـ `R5` كاسرًا دائرية `R22`)؛ **`R30`** (`R21 + R27 → R5`)؛ **`R33`**. | غياب مبرهنة **Seifert–van Kampen الطوبولوجية** العامة للغطاء المفتوح والجمع المتصل في Lean، وبرهان تفكيك Kneser–Milnor، وبرهان عكس الجراحة السلس مع مبرهنة Smale ($\pi_0(\mathrm{Diff}^+(S^2))=1$). |

---

## 2. توليف نقاط الجدل التاريخية والتقنية الخمس للرياضيين

### 1) استمرار عدم الانهيار $\kappa$-noncollapsing عبر أزمنة الجراحة
- **المقابلة المرجعية:** [Perelman II §5](https://arxiv.org/abs/math/0303109) مقابل [Kleiner–Lott §§77–81](https://arxiv.org/abs/math/0605667) وMorgan–Tian (Ch. 16).
- **لبّ الجدل:** اختزل بيريلمان آلية حفظ $\kappa(t)$ عبر الجراحات المتتابعة في فقرات مكثّفة، مما أثار سؤالًا جوهريًا حول احتمال اصطدام الجيوديسيات المُقلِّلة لـ $\mathcal{L}$ بالأغطية الجراحية (`surgery caps`)، فتنهار رتابة الحجم المختزل $\tilde{V}(\tau)$ وتتدهور $\kappa(t) \to 0$ على أفق منتهٍ $[0, T]$.
- **الحل التقني المستقر:** فصّل Kleiner–Lott (§§77–81) وMorgan–Tian (Ch. 16) الاختيار الاستقرائي للقطع $\delta(t) \ll r(t)$ على شرائح زمنية متعاقبة $[t_i, t_{i+1}]$؛ هذا يُجبر أي منحنى $\mathcal{L}$-geodesic يدخل منطقة جراحة على مراكمة مسافة مختزلة ضخمة ($\ell \gg 1$)، بحيث تبقى المنحنيات المُقلِّلة الفعلية خارج الأغطية الجراحية، وتُحفظ ميزانية الخطأ الجراحي $\sum_{k=1}^{N(T)} \varepsilon_k \le \text{budget} \ll \tilde{V}_0$. (وكبديل لاحق يقلل الاعتماد على عدد الجراحات، أثبت Qi S. Zhang 2009 متباينة Sobolev موحّدة).
- **ما عكسناه في المشروع:** `R29` (`PoincareSurgeryBudgetBridgeR29.lean`) + إثبات تفجّر الخطأ الثابت رقميًا عند $T=5, h_{\min}=0.10, \varepsilon=0.01$ إلى $1469.69$ ($5878.76\times$ الميزانية $0.25$)، وعزل العائقين `[DEAD-END | S4-S2-Circular]` و`[DEAD-END | S4-S2-UnboundedEps]`.

### 2) عدم تفرّد تدفق Ricci مع الجراحة مقابل التدفق القانوني لـ Bamler–Kleiner (2017–2022)
- **المقابلة المرجعية:** Perelman II / Kleiner–Lott (2008) / Morgan–Tian (2007) مقابل Kleiner–Lott (2017) وBamler–Kleiner (2022).
- **لبّ الجدل:** في تدفق Ricci مع الجراحة الكلاسيكي، يعتمد المسار على اختيارات غير قانونية لمعاملات القطع $(r(t), \delta(t))$ ومواضع القصّ داخل $\delta$-necks؛ وبالتالي فإن الحل ليس فريدًا هندسيًا حتى وإن بقي كافيًا لإنتاج نفس النتيجة الطوبولوجية.
- **الحل التقني الحديث:** بنى **Kleiner–Lott (2017)** ثم **Bamler–Kleiner (2022)** نظرية **التدفق القانوني الفريد لـ Ricci عبر التفردات** (`singular Ricci flow` / canonical Ricci flow through singularities) في البعد 3 بدون أي اختيارات جراحة اعتباطية، ما أثبت أن الجراحة الكلاسيكية تتقارب في الحد $\delta \to 0$ إلى تدفق قانوني وحيد ومستمر مع البيانات الابتدائية (ويُستخدم كذلك في إثبات التعايش الملس لـ diffeomorphism groups ثلاثية الأبعاد).
- **دلالة الصندوق الزجاجي:** لبرهان بوانكاريه نفسه يكفي أي تدفق مع جراحة مُتحكَّم في معاملاته (`S4`)، لكن أي استخدام حديث للتدفق كأداة تصنيف تفاضلي يفضّل إطار Bamler–Kleiner لتفادي عدم التفرّد.

### 3) الانقراض في الزمن المنتهي: Perelman III ($\pi_3$ sweepout) مقابل Colding–Minicozzi (2005, 2008)
- **المقابلة المرجعية:** [Perelman III](https://arxiv.org/abs/math/0307245) مقابل [Colding–Minicozzi (2005, `arXiv:math/0308090`)](https://arxiv.org/abs/math/0308090) و[Colding–Minicozzi (2008, `arXiv:0707.0108`)](https://arxiv.org/abs/0707.0108) وتصحيح [Morgan–Tian (2015, `arXiv:1512.00699`)](https://arxiv.org/abs/1512.00699).
- **لبّ الجدل:** استخدم Perelman III عائلات مسح أحادية المعامل ومقارنات الأقراص الصغرى مع تدفق تقصير المنحنيات (ثابت الانحدار $\beta = 2\pi$، وتنظيم Altschuler–Grayson)، وقد خضعت تفاصيل §19.2 في Morgan–Tian لتصحيح منشور عام 2015 (`arXiv:1512.00699`). في المقابل، استخدم Colding–Minicozzi مسح Min-Max لكرات $S^2$ عبر استبدال Birkhoff التوافقي، فحصلا على الثابت الأشدّ **$\beta = 4\pi$** (المستمد من Gauss–Bonnet: $\int_{S^2} K = 2\pi\chi(S^2) = 4\pi$).
- **العلاقة الدقيقة المثبتة (`R21` + `R30`):** لا يعني مضاعفة $\beta$ من $2\pi$ إلى $4\pi$ تنصيف زمن الانقراض الأعلى دائمًا؛ بل يحقق:
  $$2 < \frac{T_{\mathrm{ext}}(2\pi)}{T_{\mathrm{ext}}(4\pi)} = \frac{(1+2u)^4 - 1}{(1+u)^4 - 1} < 16 \qquad \left(u = \frac{W_0}{16\pi c} > 0\right).$$
- **شرط جوهري مشترك:** فرضية $\pi_1(M)=1$ مطلوبة **داخل `S5` نفسها** (وليس فقط في `S6`) لتوفير صف غير تافه في $\pi_3(M)\neq 0$ يفعّل الحد المدمّر $-\beta$؛ ولهذا تفشل آلية الفناء على المتعددات اللاكروية ($T^3$، $H^3/\Gamma$) ويبقى تفكيك السميك–الرقيق وانهيار §7.4 لازمين لحدسية التهنديس الكاملة.

### 4) تصنيف حلول $\kappa$ القديمة ثلاثية الأبعاد وتفرّد سوليتون Bryant
- **المقابلة المرجعية:** Perelman I §11 ([arXiv:math/0211159](https://arxiv.org/abs/math/0211159)) مقابل **Brendle (2013, 2020)**.
- **لبّ الجدل:** احتاج بيرلمان في ورقته الأولى إلى تصنيف **كيفي/تراصي** للحلول القديمة ثلاثية الأبعاد ($\kappa$-solutions) لإنتاج الجوار القانوني (`S3`)، دون الحاجة لإثبات التناظر الدوراني الكامل لجميع الحلول غير المتراصة. أُثير الجدل حول ما إذا كان التصنيف الكامل وتفرّد سوليتون Bryant شرطًا مسبقًا لـ `S3` أم نتيجةً تكميليةً متأخرة.
- **النتيجة المستقرة:** برهان بوانكاريه في Perelman I–III لا يتطلّب مبرهنة Brendle؛ أمّا إغلاق التصنيف الهندسي الكامل فقد أُنجز لاحقًا على يد **Brendle (2013)** (التناظر الدوراني للسوليتون المستقر) ثم **Brendle (2020)** (التناظر الدوراني لجميع حلول $\kappa$ القديمة ثلاثية الأبعاد غير المتراصة غير المنقسمة). وفي Lean لدينا (`R16` + `R31`)، التمايز الجبري بين النماذج القانونية الثلاثة مضبوط بالهوية:
  $$3|\mathrm{Ric}|^2 - R^2 = 2(k_s - k_r)^2,$$
  حيث تتطابق $S^3$ مع الصفر والأسطوانة $S^2\times\mathbb{R}$ مع $2K^2 > 0$.

### 5) إعادة البناء الطوبولوجي غير الدائري (Kneser–Milnor + van Kampen + الفضاءات الكروية)
- **المقابلة المرجعية:** Kneser (1929) / Milnor (1962) / Smale (1959) / Morgan–Tian (Ch. 18–19).
- **لبّ الجدل:** كيف نضمن أن عكس الجراحات على كرات $S^2$ (الفاصلة وغير الفاصلة) لا يدخل دائرية منطقية من نوع «$\pi_1(M)=1 \iff M \cong S^3$»، وكيف نميّز بين $\pi_1(M)=1$ وشرط أضعف مثل $H_*(M) \cong H_*(S^3)$ (كرة بوانكاريه التماثلية $S^3/I^*$)؟
- **المسار غير الدائري:** يعيد عكس الجراحات بناء $M$ كجمع متصل منتهٍ من فضاءات كروية ومقابض $S^2\times S^1$. ثم تُطبَّق **Seifert–van Kampen** لإعطاء الجداء الحر $\pi_1(M) \cong (*_i \Gamma_i) * (*_j \mathbb{Z})$؛ وتوفر كل قطعة **ارتدادًا** (`retraction`) $\pi_1(M) \twoheadrightarrow G$. ومن $\pi_1(M)=1$ تسقط جميع عوامل $\mathbb{Z}$ (بيان اللصق شجرة، فلا مقابض) وجميع عوامل $\Gamma_i \neq 1$ (بما فيها $I^*$ التامة المثبتة في `PoincareA5PerfectR6.lean`). وتُغلق **Smale (1959)** ($\pi_0(\mathrm{Diff}^+(S^2))=1$) وحدانية البنية الملساء $M \cong_{\mathrm{diff}} S^3$ (بخلاف البعد 7 حيث تظهر كرات Milnor الغريبة).
- **ما أنجزناه وما بقي:** استبدل `PoincareConnectedSumBridgeR27.lean` التطابق الدائري في `R22` باستيراد فعلي لـ `PoincareS6FreeProductR5.lean` (ومدّته `R30` إلى سلسلة بعمق 2 من `R21 + R27 → R5`)، لكن **Seifert–van Kampen الطوبولوجية العامة** وتفكيك Kneser–Milnor وعكس الجراحة السلس تظل خارج نطاق التوثيق في `Init`.

---

## 3. التحقق البرمجي من رسم الاستيرادات (`Lean 4.36.0` Import DAG Audit)

أُجري فحص Python مباشر على جميع ملفات `*.lean` داخل `/working_dir/c_4ac66b4f1f5d38d6/runs/poincare-control/` (بتجريد التعليقات `--` و`/- ... -/` واستخراج عبارات `import` المحلية والخارجية ثم تطبيق خوارزمية Kahn للترتيب الطوبولوجي وكشف الدورات):

| المقياس | القيمة المتحقَّق منها |
|---|---|
| إجمالي العقد (`NODE_COUNT`) | **`27`** ملف `.lean` |
| إجمالي حواف الاستيراد المباشرة (`DIRECT_IMPORT_EDGE_COUNT`) | **`11`** حافة محلية |
| الاستيرادات الخارجية (`EXTERNAL_IMPORTS`) | **`0`** (`{}` — نقاء تام لـ `Init`) |
| **حالة الرسم الموجه اللا دوري (`IS_DAG`, 0 cycles)** | **`True` (0 دورات)** |
| أقصى عمق طوبولوجي (`MAX_DEPTH`) | **`2`** |
| العقد المعزولة (`ISOLATED_NODES`) | **`13`** عقدة (بعمق `0` ولا يستوردها أي جسر) |
| مجموع النظريات المعلنة (`theorem`/`lemma` regex) | **`202`** مبرهنة |

### الطبقات الطوبولوجية (`Topological Layers`)
- **Depth 0 (`22` عقدة أساس):**
  `Poincare3DWeylPinchingR11`, `PoincareA5PerfectR6`, `PoincareCanonicalNbhdR17`, `PoincareConnectedSumR22`, `PoincareExtinctionBoundsR21`, `PoincareGaussianDensityR18`, `PoincareHamiltonIveyR23`, `PoincareHamiltonReactionR7`, `PoincareHarnackLYHR25`, `PoincareKappaSolutionR16`, `PoincareLDistanceR26`, `PoincareNoZenoExtinctionR8`, `PoincareODEComparisonR4`, `PoincarePerelmanSolitonConeR12`, `PoincarePrimeExtinctionR15`, `PoincareReducedVolBridgeR14`, `PoincareRicciBrick`, `PoincareS6FreeProductR5`, `PoincareScalarMinSurgeryR19`, `PoincareShiEstimatesR24`, `PoincareSurgeryNeckR13`, `PoincareSurgeryParamsR20`.
- **Depth 1 (`4` جسور مباشرة):**
  `PoincareConnectedSumBridgeR27`, `PoincareNoncollapsingCanonicalBridgeR32`, `PoincarePinchingCanonicalBridgeR31`, `PoincareSurgeryBudgetBridgeR29`.
- **Depth 2 (`1` جسر متسلسل من خطوتين):**
  `PoincareExtinctionS6BridgeR30`.

### الحواف المباشرة ومجموعات الاعتماد المتعدّية للجسور (`Transitive Dependencies`)

| الجسر | الاستيرادات المباشرة | مجموعة الاعتماد المتعدّية الكاملة (`transitive`) | الحجم | العمق |
|---|---|---|---:|---:|
| `PoincareConnectedSumBridgeR27` | `[PoincareS6FreeProductR5]` | `[PoincareS6FreeProductR5]` | 1 | 1 |
| `PoincareSurgeryBudgetBridgeR29` | `[PoincareReducedVolBridgeR14, PoincareSurgeryParamsR20]` | `[PoincareReducedVolBridgeR14, PoincareSurgeryParamsR20]` | 2 | 1 |
| `PoincareExtinctionS6BridgeR30` | `[PoincareConnectedSumBridgeR27, PoincareExtinctionBoundsR21]` | `[PoincareConnectedSumBridgeR27, PoincareExtinctionBoundsR21, PoincareS6FreeProductR5]` | 3 | 2 |
| `PoincarePinchingCanonicalBridgeR31` | `[PoincareCanonicalNbhdR17, PoincareHamiltonIveyR23, PoincareKappaSolutionR16]` | `[PoincareCanonicalNbhdR17, PoincareHamiltonIveyR23, PoincareKappaSolutionR16]` | 3 | 1 |
| `PoincareNoncollapsingCanonicalBridgeR32` | `[PoincareCanonicalNbhdR17, PoincareGaussianDensityR18, PoincareLDistanceR26]` | `[PoincareCanonicalNbhdR17, PoincareGaussianDensityR18, PoincareLDistanceR26]` | 3 | 1 |

- **اتحاد الاعتماديات المتعدّية لكل الجسور (`10` وحدات مستورَدة فريدة):**
  `PoincareCanonicalNbhdR17`, `PoincareConnectedSumBridgeR27`, `PoincareExtinctionBoundsR21`, `PoincareGaussianDensityR18`, `PoincareHamiltonIveyR23`, `PoincareKappaSolutionR16`, `PoincareLDistanceR26`, `PoincareReducedVolBridgeR14`, `PoincareS6FreeProductR5`, `PoincareSurgeryParamsR20`.
- **اتحاد المكونات المتصلة بالجسور (`14` وحدة إجمالًا بما فيها الجسور الخمسة):**
  الوحدات الـ 10 أعلاه + `PoincareSurgeryBudgetBridgeR29`, `PoincareExtinctionS6BridgeR30`, `PoincarePinchingCanonicalBridgeR31`, `PoincareNoncollapsingCanonicalBridgeR32`.

---

## 4. العائق المرفوض الجديد (غير مكرّر مع السجل السابق)

- **`[DEAD-END | MasterChain-OverclaimFullProof]`**: الادّعاء بأن اجتماع `27` مكتبة Lean 4.36.0 (`202` مبرهنة في `Init` فقط، ورسم استيرادات لا دوري DAG بـ `11` حافة و`0` دورات) يشكّل «برهانًا شكليًا كاملًا» لحدسية بوانكاريه ثلاثية الأبعاد ← **مرفوض**؛ فهذه الحزمة تمثّل **مخططًا هندسيًا وإعادة بناء جزئية جبرية/استقرائية موثّقة (`3/5` على السلم الأحمر)**، وتظلّ الطبقات التحليلية والطوبولوجية الثقيلة غير موثّقة في `Init` (معادلات PDE لتدفق ريتشي وDeTurck، رتابة $\mathcal{W}$-entropy و$\tilde{V}$، تقديرات Shi وHarnack وموضع القطع $\mathcal{L}$، تراص Cheeger–Gromov، اللصق الهندسي للجراحة، مسح Almgren–Pitts / Birkhoff لـ Colding–Minicozzi، وSeifert–van Kampen الطوبولوجية العامة).

---

## 5. `UNVERIFIED / GAPS`
- `UNVERIFIED / GAPS:` لا توجد فجوات في التحقق البرمجي من رسم الاستيرادات (`27` عقدة، `11` حافة، `0` دورات، `202` مبرهنة). أما فجوات الشكلنة الكاملة في Lean فتبقى موثّقة بصراحة في عمود «فجوة الشكلنة الصادقة» أعلاه (PDEs، Cheeger–Gromov، اللصق الهندسي للجراحة، Almgren–Pitts / Birkhoff، وSeifert–van Kampen الطوبولوجية).
