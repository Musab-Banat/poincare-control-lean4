هذه المسألة محلولة، وأنا أقدّم مخططًا/إعادة بناء جزئية

# Round R41 (Path B) — 3D Surgery-Cap Rotational Curvature & 34-Module DAG Audit (`surgery_cap_topology_audit_r41.md`)

- **Date:** 2026-12-23
- **Project:** `[CONTROL]` Poincaré Conjecture Glass-Box Lean 4.36.0 (`Init`-only)
- **Audited directory:** `runs/poincare-control/`
- **CI Verification:** `CI #136 PASS @ cc894f7` (`34/34` libraries, `230/230` strict-whitelist theorems)

## 1. 34-Module Import DAG Audit (Kahn Topological Sort + BFS Reachability)

| Metric | At `R40` (33 `.lean` Files) | At `R41` (34-Module DAG) | Change |
|---|---:|---:|---:|
| **Total nodes (modules)** | `33` | **`34`** | `+1` |
| **Total edges (`importer → imported`)** | `35` | **`38`** | `+3` |
| **Kahn topological sort** | `33 / 33` (`0` cycles) | **`34 / 34` (`0` cycles)** | Acyclic confirmed |
| **Max DAG depth (edges / nodes)** | `6` edges (`7` nodes) | **`7` edges (`8` nodes)** | `+1` tier |
| **Longest import chain** | `R40 → R38 → R37 → R33 → R30 → R27 → R5` | **`R41 → R40 → R38 → R37 → R33 → R30 → R27 → R5`** | Prepends `R41` |
| **Non-circular libraries reached (excl. `R22`)** | `32 / 32` (`100.00%`) | **`33 / 33` (`100.00%`)** | Full non-circular |
| **Total transitive reachability** | `32 / 33` (`96.97%`) | **`33 / 34` (`97.06%`)** | `+1` module |
| **Non-circular public theorems reached** | `218 / 218` (`100.00%`) | **`222 / 222` (`100.00%`)** | `+4` in `R41` |
| **Total public theorems reached** | `218 / 226` (`96.46%`) | **`222 / 230` (`96.52%`)** | `+4` in `R41` |
| **Quarantined / unreachable module** | `PoincareConnectedSumR22` (`8` thms) | **`PoincareConnectedSumR22` (`8` thms)** | Unchanged |

## 2. Rotational Metric Curvature Audit ($ds^2 + \phi(s)^2 g_{S^2}$, $r_0 = 1$)

| Profile $\phi(s)$ | Negative $K_{\text{rad}}$ Samples | $\min K_{\text{rad}}$ | $K_{\text{sph}}$ at $\min K_{\text{rad}}$ | $R$ at $\min K_{\text{rad}}$ | $\min(\lambda_1 / R)$ | Pinching Preserved? |
|---|---:|---:|---:|---:|---:|---|
| **(a) Round cylinder** $\phi = 1$ | `0 / 100` | `0.000000` | `1.000000` | `2.000000` | `0.000000` | Boundary ($\ge 0$) |
| **(b1) Round hemisphere cap** $\sin(s)$ | `0 / 100` | `+1.000000` | `+1.000000` | `+6.000000` | `+0.166667` | Yes (`1/6`) |
| **(b2) Bryant-like convex cap** $\tanh(s)$ | `0 / 100` | `+0.000363` | `+1.000182` | `+2.001816` | `+0.000181` | Yes (strictly $> 0$) |
| **(c1) Inflected cap** $\alpha = 0.5$ | `60 / 140` | `-0.016145` | `+0.880150` | `+1.695720` | `-0.009568` | **NO (broken)** |
| **(c1) Inflected cap** $\alpha = 1.0$ | `71 / 140` | `-14.924375` | — | — | `-2.118089` | **NO (broken)** |
| **(c2) Cubic Hermite spline** $L = 3 r_0$ | `0 / 60` | `0.000000` | `+1.000000` | `+2.000000` | `0.000000` | Critical boundary |
| **(c2) Cubic Hermite spline** $L = 4 r_0$ | `14 / 80` | `-0.125000` | `+1.000000` | `+1.500000` | `-0.083333` | **NO (broken)** |

## 3. Discrete 3D Surgery Topological Invariants (`k = 0..20` Cuts)
- **Euler characteristic conservation:** `0` violations across all `0..20` sequential $S^2$-neck cuts + $2 B^3$ cap gluings ($\Delta\chi = -\chi(S^2) + 2\chi(B^3) = -2 + 2 = 0$, so $\chi(M) \equiv 0$).
- **Scenario 1 (`20` separating cuts on $S^3$):** component count increases `1 → 21` (`c_after = c_before + 1`), $b_1 \equiv 0$.
- **Scenario 2 (`10` non-separating handle cuts + `10` separating cuts on $\#^{10}(S^2 \times S^1)$):** non-separating cuts preserve `c = 1` and strictly decrease $b_1$ by `1` per cut (`10 → 0`); subsequent separating cuts raise `c` from `1 → 11` with $b_1 = 0$.

## 4. Non-Duplicate Dead-End Registered
- **`[DEAD-END | FlatCapGluing-PinchingBreak]`** Naive/flat or inflected cap gluing ($\phi''(s) > 0$ anywhere along the neck-to-cap transition, such as $\phi(s) = r_0(1 - e^{-s/r_0} + \alpha (s/r_0)^2 e^{-s/r_0})$ or a cubic Hermite spline with $L > 3 r_0$) produces strictly negative radial sectional curvature $K_{\text{rad}} = -\phi''/\phi < 0$ (e.g., `-0.016145` at $\alpha = 0.5$ and `-0.125000` at $L = 4 r_0$), breaking nonnegative sectional curvature and Hamilton–Ivey pinching preservation; Perelman's convex Bryant-like cap ($\phi'' \le 0$) is strictly required.
