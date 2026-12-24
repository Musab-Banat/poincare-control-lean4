# الدليل البشري المبسّط لبرهان حدسية بوانكاريه ثلاثية الأبعاد وحدسية التهنديس
### (خريطة هاميلتون–بيرلمان، مقارنات التصويل الكامل في Lean 4 حتى ديسمبر 2026، ونقاط الجدل الرياضي)

> **بوابة الصدق (`[CONTROL]`):** هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

---

## بطاقة الوثيقة والمرجعيات

| البند | التفاصيل الموثّقة |
| :--- | :--- |
| **نطاق المشروع** | `Musab-Banat/poincare-control-lean4` — فرع `exp/poincare-control` (`[CONTROL]`) |
| **حالة خط الأساس البرمجي** | `CI #181` (الإيداع `7492796`) `PASS` — `37/37` مكتبة، `250/250` نظرية على Lean 4.36.0 النقي دون Mathlib، مسلّمات قياسية فقط `{propext, Classical.choice, Quot.sound}` |
| **المرجع الكامل الأول** | [`frenzymath/PoincareConjecture`](https://github.com/frenzymath/PoincareConjecture) و[`Blueprint`](https://github.com/frenzymath/Poincare-Conjecture) — [`arXiv:2610.08329`](https://arxiv.org/abs/2610.08329) (بوانكاريه فقط، مسار مورغان–تيان) |
| **المرجع الكامل الثاني** | [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry) (`v0.1.3` / `v1.0.0`) — بوانكاريه [`arXiv:2609.33842v1`](https://arxiv.org/html/2609.33842v1) + **حدسية التهنديس لثورستون** [`arXiv:2610.13897v1`](https://arxiv.org/html/2610.13897v1) (`GC.Endpoint.geometrization`، خالٍ من `sorry`) |
| **دور `poincare-control-lean4`** | إعادة بناء جبرية وهيكلية تعليمية (`[CONTROL]`) لربط منطق المراحل، لا بديلًا عن التصويل التحليلي لـ PDEs في المرجعين الكاملين |

---

## 1. مدخل مبسّط: ما هي حدسية بوانكاريه ولماذا حيّرت العالم قرنًا كاملًا؟

تطرح حدسية بوانكاريه (1904) سؤالًا جوهريًا في الطوبولوجيا: **هل كل فضاء ثلاثي الأبعاد مغلق، محدود بلا حدود، وبسيط الاتصال (أي يمكن سحب أي حلقة مغلقة فيه إلى نقطة دون قطع) مكافئ طوبولوجيًا للكرة الثلاثية $S^3$؟**

في البعد الثاني ($S^2$) الإجابة بديهية نسبيًا (تصنيف السطوح المغلقة)، وفي الأبعاد العليا ($n \ge 5$ لدى سميل 1961، و$n = 4$ لدى فريدمان 1982) أتاحت «حرية الحركة» الفضائية فكّ العقد والتقاطعات. أما **البعد الثالث** فكان «البرّزخ الأصعب»: مساحة ضيقة جدًا فلا تكفي لتفكيك العقد بأساليب الأبعاد العليا، ومعقدة جدًا فلا تكفي فيها أدوات السطوح الثنائية.

جاء التحول الحاسم على يد **ريتشارد هاميلتون** (1982) حين اقترح فكرة هندسية عبقرية: بدلًا من دراسة الشكل الخام جامدًا، نُلبِس الفضاء مترية ريمانية $g(t)$ ونُشغّل عليه **تدفق ريتشي** (معادلة شبيهة بانتشار الحرارة للمترية):
$$\frac{\partial g}{\partial t} = -2\operatorname{Ric}(g)$$
تعمل المعادلة كـ«مكواة هندسية» تُسوّي التجاعيد وتُوزّع الانحناء بالتساوي حتى يصبح الفضاء كرةً مستديرة. لكن العقبة الكبرى كانت ظهور **التفردات** (singularities): مناطق يضيق فيها الشكل كعنق ساعة رملية وينفجر فيها الانحناء قبل اكتمال التسوية. في ثلاث أوراق تاريخية (2002–2003)، حلّ **غريغوري بيرلمان** هذه العقبة بالكامل عبر أربع أفكار كبرى: منع الانهيار المحلي، تصنيف الجوار المعياري، الجراحة المتحكَّم بها، والانقراض في زمن منتهٍ (أو تفكيك السميك–الرقيق في حالة التهنديس الأعمّ).

---

## 2. البوابة المسبقة: من الطوبولوجيا إلى الهندسة الملساء (Smoothing)

تدفق ريتشي معادلة تفاضلية جزئية تتطلب بنية **ملساء** ($C^\infty$)، بينما تنص حدسية بوانكاريه الأصلية على متعدد شُعب **طوبولوجي** فقط. لذلك تبدأ السلسلة بضمان وجود بنية ملساء وحيدة في البعد الثالث:

- في **`DifferentialGeometry`** ([`arXiv:2609.33842v1`](https://arxiv.org/html/2609.33842v1)): يُصوَّل ذلك عبر **مبرهنة Moise** للتثليث متعدد الخطية (`PiecewiseLinear.exists_isManifold_three`) قبل تشغيل التدفق.
- في **`frenzymath/PoincareConjecture`** ([`arXiv:2610.08329`](https://arxiv.org/abs/2610.08329)): تُصوَّل عبر مسار **Hamilton–Cairns** للتنعيم المتوافق (الفصول 15–18: `dehn-surfaces.tex` إلى `smoothing.tex`، الإعلان `m76CompatibleSmoothing`).

---

## 3. المرحلة `S1`: الوجود المحلي، اختفاء تنسور فايل، وانكماش هاميلتون–آيفي

1. **خدعة DeTurck والوجود قصير الزمن:** معادلة تدفق ريتشي غير قطعية التماثل تمامًا بسبب تناظر الديفيومورفيزمات؛ تُكسر هذه الحرية مؤقتًا عبر «خدعة DeTurck» لتحويلها إلى نظام قطعي مكافئ يضمن وجود حل أملس وحيد على فترة زمنية قصيرة $[0, T)$.
2. **معجزة البعد الثالث (تنسور فايل يساوي صفرًا):** في أي بعد $n \ge 4$، ينقسم انحناء ريمان إلى جزء ريتشي وجزء **فايل** ($W$) الحر الذي قد يُفسد الانكماش. أما في البعد $n = 3$ فيختفي تنسور فايل تطابقيًا ($W \equiv 0$)، فيتحدد كامل مؤثر الانحناء $\operatorname{Rm}$ بثلاث قيم ذاتية فقط: $\lambda_1 \le \lambda_2 \le \lambda_3$، مع $R = 2(\lambda_1 + \lambda_2 + \lambda_3)$.
3. **انكماش هاميلتون–آيفي (Hamilton–Ivey Pinching):** يُظهر تحليل التطور الجبري لهذه القيم الذاتية أن الانحناء السالب لا يستطيع مجاراة الانحناء الموجب عند انفجار التفرد؛ فكلما كان $\lambda_1 < 0$، تحقق القيد:
   $$R \ge (-\lambda_1)\bigl(\ln(-\lambda_1) + \ln(1 + t) - 3\bigr)$$
   وهذا يعني أن أي منطقة عالية الانحناء تصبح **شبه غير سالبة الانحناء** مجهريًا.

**مقارنة التصويل (`S1`):**
- `frenzymath`: `PoincareLib/Geometry/RicciFlow/Local/` و`Pinching/`.
- `DifferentialGeometry`: `Geometry/Flow/RicciFlow/DimensionThree/` و`HamiltonIvey/`.
- `poincare-control-lean4`: نماذج جبرية لمخروط الانحناء (`Poincare3DWeylPinchingR11`، `PoincareHamiltonIveyR23`، `PoincareHamiltonIveyPinchingBridgeR44`).

---

## 4. المرحلة `S2`: منع الانهيار المحلي وطرد سوليتون السيجار

لو كان مسموحًا للفضاء أن ينهار حجميًا (كأن يتسطّح دون أن ينفجر انحناؤه)، لأنتج التكبير المجهري أشكالًا مرضية مثل **سوليتون السيجار** ($\Sigma^2 \times \mathbb{R}$) الذي يمتلك محيطًا مقاربًا ثابتًا $4\pi$ ونموًا خطيًا للمساحة بدل النمو التربيعي $\pi r^2$، مما يبطل تصنيف التفردات.

أغلق بيرلمان ([`arXiv:math/0211159`](https://arxiv.org/abs/math/0211159)) هذا الباب عبر أداتين رتيبتين:
- **إنتروبيا $\mathcal{F}$ و$\mathcal{W}$:** دالتا طاقة تتزايدان رتيبًا على طول التدفق وتقيدان نسبة الحجم إلى نصف القطر (مبرهنة **عدم الانهيار المحلي $\kappa$-noncollapsing**).
- **مسافة $\mathcal{L}$ والحجم المختزل $\tilde{V}(\tau)$:** هندسة زمكانية عكسية تعطي برهانًا مباشرًا لعدم الانهيار يتكامل بسلاسة مع الجراحة لاحقًا.

**اختلاف معماري مهم بين التصويلين الكاملين (`S2`):**
- اختار `frenzymath` **مسار $\mathcal{L}$ المباشر** (`ReducedGeometry/`) لتوحيد معالجة عدم الانهيار قبل الجراحة وبعدها.
- بينما صوّل `DifferentialGeometry` **المسارين معًا**: إنتروبيا $\mathcal{F}/\mathcal{W}$ إضافة إلى `LGeometry/`.

---

## 5. المرحلة `S3`: حلول $\kappa$ والجوار المعياري (Canonical Neighborhoods)

بدمج `S1` (لا انحناء سالبًا مجهريًا) مع `S2` (لا انهيار حجميًا)، ينتج أن التكبير حول أي نقطة عالية الانحناء يؤول إلى **حلّ $\kappa$ قديم** ($\kappa$-solution): تدفق كامل على $(-\infty, 0]$ غير منهار وغير سالب الانحناء.

بفضل تراصّ فضاء حلول $\kappa$ المطبّعة، تثبت **مبرهنة الجوار المعياري** أن كل نقطة عالية الانحناء تقع حتمًا داخل أحد ثلاثة أشكال فقط:
1. **عنق أسطواني ($\varepsilon$-neck):** قريب هندسيًا من $S^2 \times \mathbb{R}$.
2. **قبعة ($\varepsilon$-cap):** كرة ثلاثية مغلقة تتصل بعنق أسطواني.
3. **مكوّن متراص موجب الانحناء:** كرة $S^3$ أو فضاء كروي $S^3/\Gamma$ ينكمش كليًا.

**لماذا لم يحتج بيرلمان إلى التصنيف الكامل لـ 2020–2021؟**
لم يكتمل التصنيف التام لحلول $\kappa$ إلا بعد قرابة عقدين: أثبت **Brendle (2020)** (*Acta Math.* 225(1)، [`arXiv:1811.02559`](https://arxiv.org/abs/1811.02559)) أن كل حل غير متراص هو أسطوانة منكمشة أو **سوليتون براينت**، ثم أثبت **Brendle–Daskalopoulos–Sesum (2021)** (*Invent. Math.* 226(2)، [`arXiv:2002.12240`](https://arxiv.org/abs/2002.12240)) أن كل حل متراص على $S^3$ هو الكرة المستديرة أو **بيضوي بيرلمان القديم**. غير أن بيرلمان (ومعه كل من `frenzymath` و`DifferentialGeometry`) لم يحتج إلا إلى التراصّ وثنائية العنق/القبعة لاختيار مواضع الجراحة.

**مقارنة التصويل (`S3`):**
- `frenzymath`: فصلَا `ancient-models.tex` و`neck-cap-topology.tex`؛ `AncientKappa/` (`AncientKappaSolution`) و`CanonicalNeighborhood/` (`EpsilonNeck`، `CapCertificate`، `RepairedKappaAlternativeTheory`).
- `DifferentialGeometry`: `Perelman/KappaSolutions/` (295 ملفًا: `KappaSolution`، `exists_ancientKappa_fixed_kappa_compactness`) و`Perelman/CanonicalNeighborhood/` (396 ملفًا: `kappa_canonical_neighborhood_of_buffered_canonical_pullback`).

---

## 6. المرحلة `S4`: تدفق ريتشي مع الجراحة وتناهي عدد الجراحات

النموذج المرجعي للاختناق هو **الأسطوانة المنكمشة** $S^2(r(t)) \times \mathbb{R}$ تحت $\partial_t g = -2\operatorname{Ric}$:
$$r(t) = \sqrt{r_0^2 - 2t}, \qquad R(t) = \frac{2}{r(t)^2} = \frac{1}{T - t}, \qquad T = \frac{r_0^2}{2}$$

عند $r_0 = 1$ (زمن الانقباض $T = 0.5$):

| الزمن $t$ | المتبقي $T - t$ | نصف القطر $r(t)$ | الانحناء القياسي $R(t)$ | مساحة المقطع $4\pi r(t)^2$ |
| :---: | :---: | :---: | :---: | :---: |
| $0$ | $0.5000$ | $1.0000$ | $2$ | $12.5664$ |
| $0.25$ | $0.2500$ | $0.7071$ | $4$ | $6.2832$ |
| $0.45$ | $0.0500$ | $0.3162$ | $20$ | $1.2566$ |
| $0.495$ | $0.0050$ | $0.1000$ | $200$ | $0.1257$ |
| $0.4995$ | $0.0005$ | $0.0316$ | $2000$ | $0.0126$ |

**آلية الجراحة وتناهيها:** قبل الانقباض التام يظهر «قرن عميق» يحتوي على عنق دقيق ($\delta$-neck بمقياس $h(t)$). يُقصّ العنق، وتُحذف المكوّنات عالية الانحناء المعروفة طوبولوجيًا، وتُلصق **قبعة معيارية** (Standard Cap) على طرفَي القطع. ولا يمكن أن تتراكم الجراحات إلى ما لا نهاية على أي فترة محدودة $[0, T]$ لأن كل جراحة تقتطع حجمًا لا يقل عن $\Delta V \ge c\,h_{\min}^3$ (فعنق بطول $L = 2\varepsilon^{-1}h$ يحمل حجمًا $V_{\text{neck}} = 8\pi\varepsilon^{-1}h^3 \approx 251.3\,h^3$ عند $\varepsilon = 0.1$)، بينما يظل الحجم الكلي محصورًا علويًا بـ $V_{\max}(T) \le V(0)\exp\bigl(\max(0, -R_{\min}(0))T\bigr)$، ومن ثم:
$$N \le \frac{V_{\max}(T)}{c\,h_{\min}^3} < \infty$$

**مقارنة التصويل (`S4`):**
- `frenzymath`: فصول `singular-limits.tex`، `surgery.tex`، `global-surgery.tex`؛ `Surgery/StandardCap/` (`StandardCapSpace`) و`Surgery/GlobalSchedule/` (`repairedGlobalSchedule`، جدولة ديكادية للمعاملات $(r_i, \kappa_i, \Delta_i)$، وقيد الحجم $e^{-6B}\sigma \sum n_T \le V_0$).
- `DifferentialGeometry`: `Perelman/StandardSolution/` (145 ملفًا)، `Surgery/StandardCap/` (`exists_uniform_terminal_cut_cap_events`، `exists_finiteFullPreparedMetric_volume_debit`)، و`Surgery/History/` (`RawSurgery.finite_events`).

---

## 7. المرحلة `S5`: الانقراض في زمن منتهٍ وتصحيح Morgan–Tian (2015)

هنا يدخل شرط الاتصال البسيط ($\pi_1(M) = 1$) للمرة الأولى. على الكرة المستديرة $S^3(r(t))$، تنكمش الكرة وفق $r(t) = \sqrt{r_0^2 - 4t}$ وتنقرض عند $T_{\text{ext}} = r_0^2/4$ بمعدل تناقص لمساحة خط الاستواء قدره $-16\pi$. على متعدد شُعب عام بسيط الاتصال، نعرّف **عرض المسح بالمساحة الدنيا** $W(g(t))$ عبر عائلة غير تافهة من الكرات الثنائية (أو الحلقات القابلة للانكماش).

أثبت **Colding–Minicozzi** ([`arXiv:math/0308090`](https://arxiv.org/abs/math/0308090)، [`arXiv:0707.0108`](https://arxiv.org/abs/0707.0108)) باستعمال غاوس–بونيه ($-4\pi$) وقيد هاميلتون السفلي للانحناء $R_{\min}(t) \ge -\frac{3}{2(t+C)}$ المتباينة التفاضلية:
$$\frac{dW}{dt} \le -4\pi + \frac{3}{4(t + C)} W(t) \implies T_{\max} = \left(C^{1/4} + \frac{W(0)}{16\pi C^{3/4}}\right)^4 - C$$
ففي حالة $r_0 = 1$ ($W(0) = 4\pi$، $C = 1/4$)، يكون $T_{\text{exact}} = 0.25 \le 3.75 = T_{\max}$، مما يضمن الانقراض الحتمي في زمن منتهٍ.

**تصحيح Morgan–Tian (2015) (`arXiv:1512.00699`):** في القسم `19.2` من كتاب مورغان–تيان (2007)، أغفلت الليما `19.7` حدودًا إضافية في تطور الانحناء الجيوديسي $k^2$ أثناء تقصير المنحنيات المرافق لتدفق ريتشي؛ فأصلح التصحيح ([`arXiv:1512.00699`](https://arxiv.org/abs/1512.00699)) ذلك بتعويض $h_\epsilon = \sqrt{k^2 + \epsilon^2}$ لضبط `Claim 19.8` و`Lemma 19.9` و`Lemma 19.14`. وقد أدرج **كلا التصويلين الكاملين** هذا التصحيح صراحةً في مسار مساحة الملء وتقصير المنحنيات:
- `frenzymath`: الفصول 9–12 (`filling-width.tex`، `ramps.tex`، `annular-comparison.tex`، `extinction.tex`؛ `m62CorrectedCurveEvolution_from_predecessors`، `m71GlobalFiniteExtinction`، ومرجع `MT2015Correction` في `refs.bib`).
- `DifferentialGeometry`: `Extinction/Families/` (66 ملفًا) و`Extinction/CurveShortening/` عبر متباينة ديني $D^+W(t) \le -2\pi + \frac{3}{4(t+c)}W(t)$ وسقف $T_* = (c^{1/4} + W_0/(8\pi c^{3/4}))^4 - c$ و`exists_poincare_controlled_extinction`.

---

## 8. المرحلة `S6`: إعادة البناء الطوبولوجي إلى الكرة $S^3$

بعد الانقراض التام في زمن منتهٍ، نعكس الجراحات المنتهية (إلغاء كل قصّ على عنق $S^2$ وإعادة اللصق)، فيُعاد بناء متعدد الشُعب الابتدائي بوصفه **جمعًا متصلًا**:
$$M \cong M_1 \# \dots \# M_k \# (S^2 \times S^1)^{\# m}$$
حيث كل $M_i \cong S^3/\Gamma_i$ مكوّن كروي منقرض، و$m \ge 0$ عدد المقابض من الأعناق غير الفاصلة. وبمبرهنة **زايفرت–فان كامبن** (لأن $\pi_1(S^2) = 1$):
$$\pi_1(M) \cong \Gamma_1 * \dots * \Gamma_k * F_m$$
ولأن $\pi_1(M) = 1$ بالفرض، يجب أن يكون $m = 0$ وكل $\Gamma_i = 1$، فتكون كل $M_i \cong S^3$، ومن ثم $M \cong S^3 \# \dots \# S^3 \cong S^3$.

**مقارنة التصويل (`S6`):**
- `frenzymath`: الفصلان 13–14 (`finite-history.tex`، `sphere-reduction.tex`؛ `SmoothFiniteConnectedSumAssembly`، `m74ConnectedSumReduction`، `m75SmoothPoincare`، وصولًا إلى `smoothPoincareSkeleton` و`topologicalPoincareSkeleton`).
- `DifferentialGeometry`: `Topology/ThreeManifold/` و`Surgery/FiniteCap/` (92 ملفًا؛ `CutCapPoincareStandard.lean`، `smoothPoincareConjecture_holds`، و`DifferentialGeometry.Topology.poincare_conjecture`).

---

## 9. الامتداد الأعمّ: حدسية التهنديس لثورستون (ماذا بعد `S4` عندما $\pi_1(M) \neq 1$؟)

عندما لا يكون متعدد الشُعب بسيط الاتصال ($\pi_1(M) \neq 1$)، قد لا ينقرض التدفق في زمن منتهٍ بل يستمر إلى $t \to \infty$. تحت تدفق ريتشي $\partial_t g = -2\operatorname{Ric}(g)$، تسلك الفضاءات ثلاثية الأبعاد ثابتة الانحناء ثلاثة مصائر متقابلة:

| الهندسة | الانحناء المقطعي $K(t)$ | معادلة نصف القطر | الانحناء القياسي $R(t)$ | السلوك طويل الزمن ($\tilde{g}(t) = \frac{1}{t}g(t)$) |
| :--- | :---: | :---: | :---: | :--- |
| **$S^3$** | $+1/r^2$ | $r(t) = \sqrt{r_0^2 - 4t}$ | $+\frac{6}{r_0^2 - 4t}$ | انقراض في زمن منتهٍ عند $T = r_0^2/4$ |
| **$\mathbb{E}^3$** | $0$ | $r(t) = r_0$ | $0$ | نقطة ثابتة لا تتغير |
| **$\mathbb{H}^3$** | $-1/r^2$ | $r(t) = \sqrt{r_0^2 + 4t}$ | $-\frac{6}{r_0^2 + 4t} \sim -\frac{3}{2t}$ | تمدد دائم؛ $\tilde{r}^2 \to 4$ و$\tilde{K} \to -\frac{1}{4}$ و$\tilde{R} \to -\frac{3}{2}$ |

للأزمنة الكبيرة $t \gg 1$، ينقسم متعدد الشُعب إلى **تفكيك السميك–الرقيق** $M(t) = M_{\mathrm{thick}}(t) \cup M_{\mathrm{thin}}(t)$ ([بيرلمان II](https://arxiv.org/abs/math/0303109)، [Kleiner–Lott](https://arxiv.org/abs/math/0605667)، [Morgan–Tian](https://arxiv.org/abs/0809.4040)، [BBBMP](https://arxiv.org/abs/0706.2065))، فتتوزع **الهندسات الثماني لثورستون** كالتالي:
- **انقراض في زمن منتهٍ (2):** $S^3$ و$S^2 \times \mathbb{R}$.
- **الجزء السميك $M_{\mathrm{thick}}$ عند $t \to \infty$ (1):** $\mathbb{H}^3$ (قطع زائدية تامة محدودة الحجم تفصلها طارات $T^2$ غير قابلة للانضغاط).
- **الجزء الرقيق $M_{\mathrm{thin}}$ المنهار بانحناء محدود (5):** $\mathbb{E}^3$، $\mathbb{H}^2 \times \mathbb{R}$، $\widetilde{\mathrm{SL}_2(\mathbb{R})}$، $\mathrm{Nil}$، و$\mathrm{Sol}$ (قطع زايفرت الليفية وحزم الطارات).

**حالة التصويل الكامل لحدسية التهنديس في Lean 4 (ديسمبر 2026):**
- يقتصر [`frenzymath/PoincareConjecture`](https://github.com/frenzymath/PoincareConjecture) ([`arXiv:2610.08329`](https://arxiv.org/abs/2610.08329)) على حدسية بوانكاريه وحدها.
- بينما أتمّ [`qinz1yang/differential-geometry` (`v1.0.0`)](https://github.com/qinz1yang/differential-geometry) ([الورقة اللاحقة `arXiv:2610.13897v1`](https://arxiv.org/html/2610.13897v1)) **تصويل حدسية التهنديس لثورستون بالكامل** دون `sorry` وبالمسلّمات القياسية `{propext, Classical.choice, Quot.sound}` عبر الإعلان `GC.Endpoint.geometrization` في `DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Geometrization`.

---

## 10. نقاط الجدل الرياضي الحقيقية بعد بيرلمان

1. **لا وحدانية الجراحة عند $\delta > 0$ مقابل التدفق الشاذ القانوني عند $\delta \to 0$:**
   يعتمد كلا التصويلين الكاملين على جراحة بيرلمان المحدودة ($\delta > 0$) لأنها كافية لبوانكاريه والتهنديس، لكنها تفتقر إلى الوحدانية والاعتماد المتصل على $g_0$. وقد حُسم هذا السؤال بعمل **Kleiner–Lott (2017)** (*Acta Math.* 219(1)، [`arXiv:1408.2271`](https://arxiv.org/abs/1408.2271)) حول «زمكان تدفق ريتشي شاذ»، ثم إثبات **Bamler–Kleiner (2017/2018)** ([`arXiv:1709.04122`](https://arxiv.org/abs/1709.04122)) للوحدانية والاستقرار القوي (مستندين إلى تصنيف Brendle 2020 وBDS 2021)، وصولًا إلى إثبات **حدسية سميل المعمّمة** عام 2019 ([`arXiv:1909.08710`](https://arxiv.org/abs/1909.08710)).
2. **التدقيق الدقيق لمعادلات تقصير المنحنيات:** أظهر تصحيح Morgan–Tian (2015) ([`arXiv:1512.00699`](https://arxiv.org/abs/1512.00699)) أن أكثر الحلقات حساسيةً هي تقديرات المشتقات العليا على المنحنيات المتحركة تحت مترية متغيرة بالزمن — وهو ما جعل التصويل الرسمي في Lean 4 ذا قيمة فائقة.

---

## 11. الخريطة الموحّدة الكاملة للسلسلة (`Moise + S1–S6 + Geometrization`)

| المرحلة | الجوهر الرياضي | `frenzymath` (`arXiv:2610.08329`) | `DifferentialGeometry` (`arXiv:2609.33842v1` / `2610.13897v1`) | `poincare-control-lean4` (`[CONTROL]`) |
| :--- | :--- | :--- | :--- | :--- |
| **التنعيم** | طوبولوجي $\leftarrow$ أملس في 3D | Hamilton–Cairns (`m76CompatibleSmoothing`) | Moise PL (`exists_isManifold_three`) | افتراض هيكلي (غير مصوّل تحليليًا) |
| **`S1`** | DeTurck + فايل $=0$ + هاميلتون–آيفي | `Local/` + `Pinching/` | `DimensionThree/` + `HamiltonIvey/` | لبنات جبرية (`R11`، `R23`، `R44`) |
| **`S2`** | منع الانهيار وطرد سوليتون السيجار | مسار $\mathcal{L}$ المباشر (`ReducedGeometry/`) | إنتروبيا $\mathcal{F}/\mathcal{W}$ + `LGeometry/` | نماذج رتابة (`R12`، `R26`، `R43`) |
| **`S3`** | حلول $\kappa$ والجوار المعياري | `AncientKappa/` + `CanonicalNeighborhood/` | `KappaSolutions/` + `CanonicalNeighborhood/` | جسور هيكلية (`R31`، `R35`) |
| **`S4`** | الجراحة عند $\delta > 0$ وتناهيها | `StandardCap/` + `GlobalSchedule/` | `StandardSolution/` + `Surgery/History/` | سقوف الحجم والعد (`R13`، `R44`) |
| **`S5–S6`** | الانقراض بالعرض + الجمع المتصل $S^3$ | `Extinction/` + `sphere-reduction.tex` | `Extinction/Families/` + `ThreeManifold/` | ربط عدّي–طوبولوجي (`R21`، `R22`، `R44`) |
| **التهنديس** | السميك–الرقيق + 8 هندسات ($t \to \infty$) | خارج النطاق (بوانكاريه فقط) | **`GC.Endpoint.geometrization`** (`v1.0.0`، خالٍ من `sorry`) | ملحق توثيقي (`R53–R54`) |

---

## 12. مسرد مصطلحات موجز (عربي–إنجليزي)

- **تدفق ريتشي (Ricci Flow):** معادلة التطور الهندسي $\partial_t g = -2\operatorname{Ric}(g)$.
- **انكماش هاميلتون–آيفي (Hamilton–Ivey Pinching):** هيمنة الانحناء الموجب على السالب قرب التفردات في البعد الثالث.
- **عدم الانهيار المحلي ($\kappa$-Noncollapsing):** ضمان بقاء حجم الكرات الهندسية متناسبًا مع مكعب نصف قطرها.
- **حلّ $\kappa$ قديم (Ancient $\kappa$-Solution):** نموذج تكبير مجهري موجود على $(-\infty, 0]$ غير منهار وغير سالب الانحناء.
- **الجوار المعياري (Canonical Neighborhood):** توصيف كل نقطة عالية الانحناء بعنق أسطواني أو قبعة أو مكوّن كروي.
- **عرض المسح (Sweepout Width $W(g)$):** أصغر مساحة قصوى تلزم لمسح متعدد الشُعب بعائلة غير تافهة من الكرات/الحلقات.
- **تفكيك السميك–الرقيق (Thick–Thin Decomposition):** انقسام متعدد الشُعب عند $t \to \infty$ إلى قلب زائدي $\mathbb{H}^3$ وقطع رقيقة منهارة بانحناء محدود.
- **التدفق الشاذ القانوني (Canonical Singular Ricci Flow):** نهاية تدفقات الجراحة عند $\delta \to 0$ (Kleiner–Lott وBamler–Kleiner).

---

## 13. المراجع الأولية الموثّقة

1. G. Perelman, *The entropy formula for the Ricci flow and its geometric applications* (2002), [`arXiv:math/0211159`](https://arxiv.org/abs/math/0211159).
2. G. Perelman, *Ricci flow with surgery on three-manifolds* (2003), [`arXiv:math/0303109`](https://arxiv.org/abs/math/0303109).
3. G. Perelman, *Finite extinction time for the solutions to the Ricci flow on certain three-manifolds* (2003), [`arXiv:math/0307245`](https://arxiv.org/abs/math/0307245).
4. T. H. Colding & W. P. Minicozzi II, *Estimates for the extinction time for the Ricci flow on certain 3-manifolds and a question of Perelman*, *JAMS* 18 (2005), [`arXiv:math/0308090`](https://arxiv.org/abs/math/0308090); *Width and finite extinction time of Ricci flow*, *Geom. Topol.* 12 (2008), [`arXiv:0707.0108`](https://arxiv.org/abs/0707.0108).
5. B. Kleiner & J. Lott, *Notes on Perelman's papers*, *Geom. Topol.* 12 (2008), [`arXiv:math/0605667`](https://arxiv.org/abs/math/0605667).
6. L. Bessières, G. Besson, M. Boileau, S. Maillot & J. Porti, *Weak collapsing and geometrisation of aspherical 3-manifolds* (2007/2008; *EMS Tracts* 13, 2010), [`arXiv:0706.2065`](https://arxiv.org/abs/0706.2065).
7. J. W. Morgan & G. Tian, *Completion of the Proof of the Geometrization Conjecture* (2008; *Clay Math. Monographs* 5, 2014), [`arXiv:0809.4040`](https://arxiv.org/abs/0809.4040); *Correction to Section 19.2 of Ricci Flow and the Poincaré Conjecture* (2015), [`arXiv:1512.00699`](https://arxiv.org/abs/1512.00699).
8. B. Kleiner & J. Lott, *Singular Ricci flows I*, *Acta Math.* 219(1) (2017), [`arXiv:1408.2271`](https://arxiv.org/abs/1408.2271).
9. R. H. Bamler & B. Kleiner, *Uniqueness and stability of Ricci flow through singularities* (2017/2018), [`arXiv:1709.04122`](https://arxiv.org/abs/1709.04122); *Ricci flow and contractibility of spaces of metrics* (2019), [`arXiv:1909.08710`](https://arxiv.org/abs/1909.08710).
10. S. Brendle, *Ancient solutions to the Ricci flow in dimension 3*, *Acta Math.* 225(1) (2020), [`arXiv:1811.02559`](https://arxiv.org/abs/1811.02559).
11. S. Brendle, P. Daskalopoulos & N. Sesum, *Uniqueness of compact ancient solutions to three-dimensional Ricci flow*, *Invent. Math.* 226(2) (2021), [`arXiv:2002.12240`](https://arxiv.org/abs/2002.12240).
12. Z. Qin, Y. Liao, A. Khaitan & B. Chow, *A Lean Formalization of the Hamilton–Perelman Proof of the Three-Dimensional Poincaré Conjecture* (2026), [`arXiv:2609.33842v1`](https://arxiv.org/html/2609.33842v1); Geometrization follow-up (`v1.0.0`), [`arXiv:2610.13897v1`](https://arxiv.org/html/2610.13897v1).
13. Z. Zhang et al. (PKU@AI4Math), *An AI-Assisted Formalization of the Poincaré Conjecture* (2026), [`arXiv:2610.08329`](https://arxiv.org/abs/2610.08329).
