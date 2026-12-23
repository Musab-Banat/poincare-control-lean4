هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# Round R45 — Quantitative Audit: Uniqueness of 3D Ricci Flow Through Singularities ($\delta > 0$ Surgery Hierarchy vs. Bamler–Kleiner $\delta \to 0$ Limit)

**Date:** 2026-12-23  
**Project:** Isolated `[CONTROL]` 3D Poincaré Conjecture Glass-Box  
**Scope:** Comparative audit of Perelman (2002–2003) surgery-parameter dependence $(\delta(t), r(t), h(t))$, Kleiner–Lott (2008) vs. Morgan–Tian (2007) vs. Cao–Zhu (2006) surgery-parameter hierarchy proofs, and Kleiner–Lott (2017/2018) + Bamler–Kleiner (2017/2022) uniqueness of 3D singular Ricci flow ($\delta \to 0$ limit).

## 1. Comparative Controversy Matrix: Surgery-Parameter Hierarchy & Uniqueness

| Framework / Source | Surgery-Parameter Hierarchy | How $\kappa$-Noncollapsing & Canonical Neighborhoods Are Maintained | Uniqueness Status | Key Controversy / Caveat |
|---|---|---|---|---|
| **Perelman (2003)**, `arXiv:math/0303109`, §§4–5 | Non-increasing $r(t) > 0$, decreasing cutoff $\delta(t) \le \bar{\delta}(t) \ll r(t)$, neck/cap scale $h(t) \ll \delta(t) r(t)$ (e.g., $h \le \delta^2 r$). | Inductive slab-by-slab choice forcing any $\mathcal{L}$-minimizing curve entering a surgery cap to accumulate large reduced length $\ell \gg 1$. | **Non-unique** for fixed admissible $(\delta(t), r(t), h(t)) > 0$; Perelman conjectured a canonical $\delta \to 0$ limit. | Concise exposition left numerous $\mathcal{L}$-geodesic and surgery-cap gluing details implicit. |
| **Cao–Zhu (2006)**, *Asian J. Math.* 10(2), 165–492; Erratum *Asian J. Math.* 10, 663–664 | Follows Perelman's $(r(t), \delta(t), h(t))$ hierarchy for full geometrization & Poincaré. | Reconstructs inductive noncollapsing and canonical neighborhood preservation across surgery times. | **Non-unique** at finite $\delta > 0$. | 2006 Erratum corrected attribution/exposition issues noted relative to Kleiner–Lott's earlier notes. |
| **Morgan–Tian (2007)**, Clay Math. Monogr. 3, `arXiv:math/0607607` | Self-contained Poincaré-only monograph; glues standard capped cylinders inside $\delta$-necks at scale $h \le \delta^2 r$. | Rigorous inductive proof preserving Hamilton–Ivey pinching and $\kappa$-noncollapsing on each finite slab $[t_i, t_{i+1}]$. | **Non-unique** at finite $\delta > 0$. | 2015 corrigendum (`arXiv:1512.00699`) refined Ch. 19.2 curve-shortening regularization. |
| **Kleiner–Lott (2008)**, *Geom. Topol.* 12(5), 2587–2855 (`arXiv:math.DG/0605667`) | Annotated companion to Perelman I–II; inductive $(r(t), \delta(t))$ with Definition 77.9 for $\kappa$-noncollapsing with surgery. | Explicitly decouples $\kappa(T)$ from $\delta(T)$ via finite-time-slab induction (§§67–80) so $\mathcal{L}$-geodesics avoid caps. | **Non-unique** at finite $\delta > 0$. | Qi S. Zhang (2009) later removed surgery-count dependence of $\kappa$ via uniform Sobolev inequalities. |
| **Kleiner–Lott (2017/2018)**, *Singular Ricci flows I*, `arXiv:1408.2271` | Introduces **Ricci flow spacetimes** $(\mathcal{M}, t, \partial_t, g)$; passes surgery scale $\delta_i \to 0$ to obtain a subconvergent limit. | Replaces positive-scale surgery by asymptotic $\varepsilon$-canonical neighborhood condition at all small scales $< r(t)$. | **Existence** via subsequential limit $\delta_i \to 0$; uniqueness still open there. | Singular times could a priori form an infinite or Cantor-like set; finite $N_{\mathrm{surg}}$ no longer applies. |
| **Bamler–Kleiner (2017/2022)**, `arXiv:1709.04122`; *Acta Math.* 228(1), 1–215 (Mar 2022) | Zero-surgery-parameter limit ($\delta \to 0$) on complete 3D Ricci flow spacetimes satisfying the canonical neighborhood assumption. | Strong stability comparing two truncated flows (removing almost-singular regions) using $\kappa$-solution classification. | **Unique & stable** — canonically determined by $(M_0, g_0)$ up to isometry. | Verified publication date is **March 2022** (*Acta Math.* 228(1), `doi:10.4310/ACTA.2022.v228.n1.a1`). |

## 2. Python Quantitative Verification Summary

Parameters (matching `R20`): $V_0 = 1.0$, $R_0 = -3.0$ ($c = 0.5$), $c_0 = 1.0$, $r_0 = 0.1$, $\delta_0 = 0.01$, dyadic horizons $T_k = 2^k$, $r_k = r_0 \cdot 0.5^k$, $\delta_k = \delta_0 \cdot 0.25^k$, $h_k = \delta_k^2 r_k$, $V_{\max}(T) = V_0 ((T+c)/c)^{3/2}$.

- **Constant cutoff failure:** Constant $\delta_0 = 0.01$ violates $\bar{\delta}_{\mathrm{poly}}(T) = \delta_0 / T^2$ by `4×` at $T=2$ and `1,024×` at $T=32$, and violates $\bar{\delta}_{\mathrm{exp}}(T) = \delta_0 \cdot 0.5^{T-1}$ by `2.1475e+09×` at $T=32$.
- **Finite-$\delta$ non-uniqueness ($T=1, r=0.1, V_{\max}(1)=5.196152$):** Halving $\delta$ from $10^{-2}$ to $5\times 10^{-3}$ scales $h = \delta^2 r$ by `4.00×` and $\Delta V_{\min} = c_0 h^3$ by `64.00×` (100-surgery cumulative drop drops from `1.0000e-13` to `1.5625e-15`).
- **Bamler–Kleiner $\delta \to 0$ scaling:** As $\delta$ drops from $10^{-2}$ to $10^{-6}$, $\Delta V_{\min}$ shrinks from `1.0000e-15` to `1.0000e-39` and $N_{\max}(1)$ diverges from `5.1962e+15` to `5.1962e+39`.

## 3. New Non-Duplicate Dead-End Tag

- **`[DEAD-END | FiniteDelta-CanonicalUniqueness]`** — Do not assume that a Perelman Ricci flow with surgery at any fixed admissible positive parameter sequence $(\delta_k, r_k, h_k) > 0$ is canonically unique, or that the Bamler–Kleiner $\delta \to 0$ singular Ricci flow limit preserves a finite surgery-count bound $N_{\mathrm{surg}}(T) < \infty$. Uniqueness holds only in the zero-surgery-parameter spacetime framework of Kleiner–Lott (2017) and Bamler–Kleiner (2022), abandoning finite-surgery-count bookkeeping.
