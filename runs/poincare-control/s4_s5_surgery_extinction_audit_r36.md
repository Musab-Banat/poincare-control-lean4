هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# S4 ↔ S5 Surgery-to-Extinction Bridge Audit — Round R36 (Path B)

- **Scope:** Isolated `[CONTROL]` Poincaré Conjecture Glass-Box project (`/working_dir/c_4ac66b4f1f5d38d6/runs/poincare-control/`, baseline `R35-regularity-bridge`, `CI #115 PASS`, `29` Lean libraries, `210` theorems, `0` dead `_h...` hypotheses).
- **Artifact under design:** `PoincareSurgeryExtinctionBridgeR36.lean` (**30th** Lean library, **8th** cross-module bridge after `R27, R29, R30, R31, R32, R33, R35`, and **2nd** quadruple cross-import bridge after `PoincareRegularityHarnackBridgeR35.lean`).
- **Four imported modules:**
  1. `PoincareSurgeryNeckR13.lean` (9 theorems) — discrete $S^2$-surgery topology (`applyOps_preserves_simply_connected`, `handle_decreases_handles`), $\varepsilon$-neck volume floor (`neckVolRemoved_pos`, `surgery_count_bound_from_neck`), and convex cap-gluing pinching preservation (`cap_glue_preserves_pinching`).
  2. `PoincarePrimeExtinctionR15.lean` (8 theorems) — Kneser–Milnor prime collapse (`prime_simply_connected_is_S3`, `handle_blocks_simply_connected`, `nontrivial_quotient_blocks_simply_connected`) and discrete forced width decay/extinction (`forced_width_decay`, `forced_width_finite_extinction`, `forced_width_strict_drop`).
  3. `PoincareScalarMinSurgeryR19.lean` (8 theorems) — scalar curvature minimum barrier across surgery (`surgeryMin_ge_rmin`, `rmin_ricci_lower_step`, `rmin_chain_monotone`) and normalized volume monotonicity/strict drop (`vol_drop_across_surgery`, `normalized_vol_antitone`, `normalized_vol_surgery_strict_drop`).
  4. `PoincareExtinctionBoundsR21.lean` (8 theorems) — extinction rate dominance and barrier comparison (`rate_dominates_step`, `extinction_barrier_comparison`, `sharper_rate_earlier_extinction`), quartic scaling (`double_base_pow4_eq_sixteen`, `double_rate_sixteen_bound`), and sweepout positivity prerequisite (`sweepout_pos_requires_nontrivial_pi3`).

---

## 1. Role & Scope Boundary of `PoincareSurgeryExtinctionBridgeR36.lean`

- **Structural closure (`S4 ↔ S5`):** Prior to `R36`, `S4` (`R13, R19, R20`) and `S5` (`R15, R21`) had bridges to `S2` (`R29`) and `S6` (`R30`), respectively, and were chained in `R33` via `R29` and `R30`, but lacked a direct **surgery-state → width-extinction** bridge connecting:
  - preservation of $\pi_1(M)=1$ and handle elimination (`R13`) $\longrightarrow$ absence of blocking handle/quotient summands (`R15`);
  - preservation of $R_{\min}(t)$ across caps $R_{\text{cap}} \ge R_{\min}$ (`R19`) $\longrightarrow$ validity of the $+\frac{3}{4(t+c)} W(t)$ upper ODE coefficient (`R15`, `R21`);
  - neck-volume lower bound `16 * N ≤ budget` (`R13`) + strict surgery volume drop (`R19`) $\longrightarrow$ finite surgery count ruling out Zeno accumulation (`R15` finite step bound $K$);
  - non-increasing width across surgery ($\Delta W \le 0$) + sharper slope comparison ($\beta_2 = 2\beta_1$, `R21`) $\longrightarrow$ earlier finite-time extinction $u(T) \le v(T) \le 0$ and the quartic $T_1 \le 16\,T_2$ scaling bound.
- **Explicit non-overclaim:** `PoincareSurgeryExtinctionBridgeR36.lean` is an **algebraic/order-theoretic discrete bridge** in pure Lean 4.36.0 `Init` (no Mathlib4). It does **not** formalize:
  - Almgren–Pitts / Birkhoff min-max existence or harmonic replacement of $S^2$-sweepouts;
  - smooth parabolic PDE Ricci flow evolution $\partial_t g = -2\operatorname{Ric}(g)$ or Hamilton–DeTurck uniqueness;
  - geometric surgery gluing of standard capped cylinders or non-circular choice of inductive cutoff parameters $(r(t),\delta(t),\kappa(t))$.

---

## 2. Three Mathematician Debate Points (Perelman III / Colding–Minicozzi / Kleiner–Lott–Morgan–Tian)

1. **Why Ricci-flow surgery can only *decrease* (never increase) the min-max width $W(t)$ (cap re-routing of $S^2$-sweepouts):**
   - At a singular time $t_s$, surgery excises high-curvature $\varepsilon$-neck/capped-neck regions and glues in standard caps of tiny area/volume. Given any admissible $S^2$-sweepout $\{\Sigma_s\}_{s\in[0,1]}$ of $(M(t_s^-), g(t_s^-))$ with $\max_s \operatorname{Area}(\Sigma_s)$ close to $W(t_s^-)$, the debate center (Colding–Minicozzi 2005/2008; Morgan–Tian 2007/2015 Ch. 19; Kleiner–Lott 2008) is how to re-route sweepout slices passing through the excised regions so they lie on the glued-in caps/spheres **without** raising the supremum area.
   - Because each surgery sphere has tiny area ($\sim 4\pi \delta^2 r^2 \ll W(t_s^-)$) and caps can be swept out by shrinking 2-spheres of area bounded by the cut sphere area, one gets $W(g(t_s^+)) \le W(g(t_s^-)) + o(1)$ (and in fact strictly non-increasing in the ideal limit when the discarded region carries positive area/components). As Table 2 & Table 3(b) below show, if a surgery procedure ever allowed $\Delta W > 0$ repeatedly, the ODE extinction guarantee breaks completely.

2. **Perelman's $\pi_3(M)$ sweepout argument vs. Colding–Minicozzi's 1-parameter $S^2$-sweepout width $W(g(t))$ for homotopy 3-spheres:**
   - **Perelman III** (`arXiv:math/0307245`) uses a 1-parameter family of *loops* / curve-shortening (or $S^2$ sweepout via $\pi_3(M) \neq 0$ in the refined exposition) yielding a weaker linear slope constant ($-2\pi$ in the curve/disk length setting, or the corresponding lower-decay barrier).
   - **Colding–Minicozzi** (`arXiv:math/0308090`, JAMS 2005; `arXiv:0707.0108`, Geom. Topol. 12, 2008) work directly with the **1-parameter $S^2$-sweepout width** $W(g(t)) = \inf_{\{\Sigma_s\}} \sup_{s\in[0,1]} \operatorname{Area}_{g(t)}(\Sigma_s)$ on a closed orientable prime non-aspherical 3-manifold (where $\pi_3(M) \neq 0$ or $\pi_2(M) \neq 0$, guaranteeing $W(g(t)) > 0$). Using Gauss–Bonnet ($\chi(S^2) = 2$), they obtain the sharper slope $-4\pi$:
     $$\frac{d^+}{dt} W(t) \le -4\pi + \frac{3}{4(t+c)} W(t).$$
   - The subtle debate tracked in the literature (including Morgan–Tian's 2015 erratum `arXiv:1512.00699`) is keeping the $-2\pi$ and $-4\pi$ bounds cleanly separated, noting that doubling $\beta_1 \mapsto \beta_2 = 2\beta_1$ cuts the upper extinction bound by a factor approaching $2$ as $W_0 \to 0^+$ and **$2^4 = 16$** as $W_0 \to \infty$ (verified in `R21.double_rate_sixteen_bound`).

3. **Interaction between finite surgery count (no Zeno accumulation) and the finite extinction bound $T_{\text{ext}} < \infty$:**
   - On any bounded interval $[0, T]$, Ricci flow with surgery satisfies $d\hat{V}/dt \le 0$ for $\hat{V}(t) = V(t)(t+c)^{-3/2}$ (`R19`), giving $V(t) \le V(0)((t+c)/c)^{3/2}$. Each surgery removes at least $\Delta V_{\text{surg}} \ge c_0 h_{\min}^3 > 0$ (`R13`, `R20`).
   - Thus, **finite extinction and finite surgery count are mutually reinforcing**: No-Zeno prevents infinitely many surgeries accumulating at some $t_* < T_{\text{ext}}$ (which would halt the flow before reaching $W=0$ and destroy the piecewise-smooth ODE integration), while $T_{\text{ext}} < \infty$ ensures we only need the piecewise-constant parameter floor $h_{\min}(T) > 0$ on a single compact interval $[0, T_{\text{ext}}]$ (avoiding the unbounded $T \to \infty$ breakdown of fixed $\delta$).

---

## 3. Python (SymPy / NumPy) Edge-Case Numerical Audit

Executed via `/working_dir/c_1c510c23d3ba62a9/audit_r36.py` (Python 3, SymPy + NumPy).

### Exact Symbolic Solution
For $\dfrac{dW}{dt} \le -\beta + \dfrac{3}{4(t+c)} W(t)$ with $W(0) = W_0 > 0$, $c > 0$, $\beta > 0$:
$$W(t) \le (t+c)^{3/4}\left[c^{-3/4} W_0 + 4\beta c^{1/4}\right] - 4\beta(t+c),$$
$$T_{\text{ext}}(\beta) = c\left[\left(1 + \frac{W_0}{4\beta c}\right)^4 - 1\right],$$
with exact limits $\lim_{W_0\to 0^+} \dfrac{T_{\text{ext}}(\beta)}{T_{\text{ext}}(2\beta)} = 2$ and $\lim_{W_0\to\infty} \dfrac{T_{\text{ext}}(\beta)}{T_{\text{ext}}(2\beta)} = 16$.

### Table 1: No-Surgery Extinction Times & `R21` $16\times$ Scaling Ratio
| $c$ | $W_0$ | $T_{\text{ext}}(\beta_1 = 2\pi)$ | $T_{\text{ext}}(\beta_2 = 4\pi)$ | Ratio $T(2\pi)/T(4\pi)$ | $T_1 \le 16\,T_2$? |
|---:|---:|---:|---:|---:|:---:|
| 0.25 | 1.0 | 0.201342 | 0.089590 | 2.247367 | YES |
| 0.25 | 10.0 | 11.026595 | 2.349845 | 4.692478 | YES |
| 0.25 | 50.0 | 1609.413912 | 153.375887 | 10.493266 | YES |
| 0.25 | 100.0 | 20467.909010 | 1609.413912 | 12.717617 | YES |
| 0.25 | 500.0 | 10538881.959547 | 691991.613142 | 15.229783 | YES |
| 0.25 | 5000.0 | 100758613863.291840 | 6329087457.345221 | 15.919928 | YES |
| 1.00 | 1.0 | 0.168908 | 0.081984 | 2.060263 | YES |
| 1.00 | 10.0 | 2.818464 | 1.066308 | 2.643198 | YES |
| 1.00 | 50.0 | 78.865184 | 14.831657 | 5.317355 | YES |
| 1.00 | 100.0 | 613.503549 | 78.865184 | 7.779143 | YES |
| 1.00 | 500.0 | 190596.389552 | 14360.826042 | 13.271966 | YES |
| 1.00 | 5000.0 | 1598198483.829763 | 101900756.745011 | 15.683873 | YES |

### Table 2: Single Surgery Jump $\Delta W$ at $t_s = 0.2$
| $c$ | $W_0$ | $\beta$ | $\Delta W$ | $W(t_s^-)$ | $W(t_s^+)$ | $T_{\text{no-surg}}$ | $T_{\text{surg}}$ | $\Delta T = T_{\text{surg}} - T_{\text{no-surg}}$ |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| 0.25 | 10.0 | $2\pi$ | $0.0$ | 13.9945 | 13.9945 | 11.026595 | 11.026595 | $+0.000000$ |
| 0.25 | 10.0 | $2\pi$ | $-2.0$ | 13.9945 | 11.9945 | 11.026595 | 7.862314 | $-3.164282$ |
| 0.25 | 10.0 | $2\pi$ | $-5.0$ | 13.9945 | 8.9945 | 11.026595 | 4.424683 | $-6.601912$ |
| 0.25 | 10.0 | $2\pi$ | $+5.0$ | 13.9945 | 18.9945 | 11.026595 | 22.946267 | $+11.919672$ |
| 0.25 | 10.0 | $4\pi$ | $0.0$ | 12.4489 | 12.4489 | 2.349845 | 2.349845 | $+0.000000$ |
| 0.25 | 10.0 | $4\pi$ | $-2.0$ | 12.4489 | 10.4489 | 2.349845 | 1.805589 | $-0.544255$ |
| 0.25 | 10.0 | $4\pi$ | $-5.0$ | 12.4489 | 7.4489 | 2.349845 | 1.155157 | $-1.194687$ |
| 0.25 | 10.0 | $4\pi$ | $+5.0$ | 12.4489 | 17.4489 | 2.349845 | 4.180896 | $+1.831051$ |
| 0.25 | 100.0 | $4\pi$ | $-2.0$ | 152.3100 | 150.3100 | 1609.413912 | 1537.052491 | $-72.361421$ |
| 0.25 | 100.0 | $4\pi$ | $+5.0$ | 152.3100 | 157.3100 | 1609.413912 | 1801.491501 | $+192.077589$ |
| 1.00 | 10.0 | $2\pi$ | $0.0$ | 10.1215 | 10.1215 | 2.818464 | 2.818464 | $+0.000000$ |
| 1.00 | 10.0 | $2\pi$ | $-2.0$ | 10.1215 | 8.1215 | 2.818464 | 2.114730 | $-0.703734$ |
| 1.00 | 10.0 | $2\pi$ | $-5.0$ | 10.1215 | 5.1215 | 2.818464 | 1.247243 | $-1.571221$ |
| 1.00 | 10.0 | $2\pi$ | $+5.0$ | 10.1215 | 15.1215 | 2.818464 | 5.097514 | $+2.279049$ |
| 1.00 | 10.0 | $4\pi$ | $0.0$ | 8.7777 | 8.7777 | 1.066308 | 1.066308 | $+0.000000$ |
| 1.00 | 10.0 | $4\pi$ | $-2.0$ | 8.7777 | 6.7777 | 1.066308 | 0.837258 | $-0.229050$ |
| 1.00 | 10.0 | $4\pi$ | $-5.0$ | 8.7777 | 3.7777 | 1.066308 | 0.530057 | $-0.536251$ |
| 1.00 | 10.0 | $4\pi$ | $+5.0$ | 8.7777 | 13.7777 | 1.066308 | 1.732512 | $+0.666204$ |
| 1.00 | 100.0 | $4\pi$ | $-2.0$ | 111.9655 | 109.9655 | 78.865184 | 75.220729 | $-3.644456$ |
| 1.00 | 100.0 | $4\pi$ | $+5.0$ | 111.9655 | 116.9655 | 78.865184 | 88.547993 | $+9.682809$ |

### Table 3: Joint Necessity of `R13` ($\pi_1=1$) + `R19` ($R_{\min}$ preserved) + $\Delta W \le 0$
- **(a) Bad surgery cap ($R_{\text{cap}} < R_{\min}$, `R19` failure):** With $R_0 = -1.5$, $c = 1.0$, at $t_s = 0.2$ the lower barrier is $R_{\min}(0.2) = -1.25$.
  - $R_{\text{cap}} = -0.50$ or $-1.25$ or $+100.0$: `surgeryMin = -1.25` (preserved), 1s $V_{\max}$ growth factor $= 2.4823$.
  - $R_{\text{cap}} = -2.00$: `surgeryMin = -2.00` (broken), 1s $V_{\max}$ growth factor jumps to $3.5642$.
  - $R_{\text{cap}} = -5.00$: `surgeryMin = -5.00` (broken), 1s $V_{\max}$ growth factor jumps to $9.0206$.
- **(b) Repeated positive width jumps ($\Delta W > 0$) every $\Delta t_s = 0.2$ ($c=1.0, \beta=4\pi, W_0=10.0$):**
  - $\Delta W = -1.0/\text{step}$: extinct at step $k=4$ ($t=0.80, W=-1.4798$).
  - $\Delta W = 0.0/\text{step}$: extinct at step $k=6$ ($t=1.20, W=-1.7197$).
  - $\Delta W = +2.0/\text{step}$: **not extinct** by $k=20$ ($t=4.00, W=14.1689$).
  - $\Delta W = +3.0/\text{step}$: **not extinct** by $k=20$ ($t=4.00, W=46.1622$).
- **(c) Non-simply-connected handle $S^2 \times S^1$ ($\pi_1 \cong \mathbb{Z} \neq 1$) vs. $S^3$ ($\pi_1 = 1$):**
  - Under Ricci flow on $S^2(r_0=1) \times S^1(L_0)$, the $S^2$ factor pinches off at $T_{\text{pinch}} = r_0^2/2 = 0.5000$ while $L(t) \equiv L_0$ never shrinks. Only after `R13` handle surgery on the essential $S^2$ does handle count drop ($k \mapsto k-1$) and $\pi_1$ collapse $\mathbb{Z} \to 1$. If a handle or non-separating $S^2$ persists, `R15.handle_blocks_simply_connected` blocks the $S^3$ conclusion ($b_1 \ge 1$). For aspherical 3-manifolds ($\pi_3 = 0$), $T^3$ ($R=0$) and $H^3/\Gamma$ ($R = -6/(1+4t)$) have $T_{\text{ext}} = +\infty$.
- **(d) Zeno accumulation check:** With non-uniform drops $\Delta W_k = -1/k^2$ at $t_k = 1 - 2^{-k}$, $\sum_{k=1}^\infty 1/k^2 = \pi^2/6 \approx 1.644934$ (partial sum to $10{,}000$: $1.644834$). Starting from $W_0 = 10.0$, even infinitely many surgeries fail to exhaust $W_0$ ($8.3551 > 0$). Thus the uniform neck volume floor $\Delta V \ge c_0 h_{\min}^3 > 0$ (`R13` + `R20`) is strictly necessary to eliminate Zeno accumulation.

---

## 4. Non-Duplicate Dead-End

`[DEAD-END | S4-S5-WidthIncreaseAcrossSurgery]` Allowing any uncontrolled positive width jump $\Delta W(t_k) = W(t_k^+) - W(t_k^-) > 0$ across Ricci-flow surgery invalidates the piecewise Colding–Minicozzi ODE extinction bound $T_{\text{ext}}(\beta) = c[(1 + W_0/(4\beta c))^4 - 1]$: for $c=1.0, \beta=4\pi, W_0=10.0$, a single jump $\Delta W = +5.0$ at $t_s = 0.2$ increases $T_{\text{ext}}$ from $1.0663$ to $1.7325$ ($+0.6662$), and repeated jumps $\Delta W = +2.0$ or $+3.0$ every $\Delta t_s = 0.2$ prevent extinction entirely ($W(4.00) = 14.1689$ and $46.1622$ vs. extinction at $t=1.20$ for $\Delta W = 0$).

---

UNVERIFIED / GAPS:
- Full continuous PDE derivation of $\frac{d^+}{dt} W(t) \le -4\pi + \frac{3}{4(t+c)} W(t)$ via Almgren–Pitts / Birkhoff min-max sweepouts and harmonic replacement is not formalized in Lean 4.36.0 `Init` (external analytic input).
- Geometric cap-gluing re-routing proof that $W(t_s^+) \le W(t_s^-)$ in Ricci flow with surgery is verified only at the discrete/ODE level here, not in Mathlib4 Riemannian geometry.
- `PoincareSurgeryExtinctionBridgeR36.lean` has not yet been written or CI-compiled; this audit serves as the Path B design & numerical verification artifact for R36.
