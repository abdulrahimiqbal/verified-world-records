# Constant `13b` Upper Bound Breakthrough — Lebesgue's Universal Covering Problem (1914)

**New Rigorous Upper Bound (`teorth/optimizationproblems` Constant `13b`):**
$$\operatorname{area}(\Omega^*) \;\in\; [0.844091748598,\; 0.844091758134] \;<\; \mathbf{0.84409176} \;<\; 0.8440935944\;\text{(Philip Gibbs, 2018)}$$

Strict certified reduction: **$> 1.835 \times 10^{-6}$** (true cap shaved $\approx 1.841 \times 10^{-6}$), shattering an **8-year-old *Quanta Magazine* record** via the first rigorous non-$D_6$ continuous-rotation reduction (Exact 1D Chord Reduction + 12-Orbit $D_6$ Root Identity + Continuous-Angle IVT Escape + Monotone Circular-Arc Staircase Area Proof), verified with **zero floating-point arithmetic**, **zero external dependencies**, and **zero axioms** in Lean 4.36.0.

---

## Bundle Contents & SHA-256 Checksums

Total uncompressed size: **$< 450\,\text{KB}$** (zero heavy dependencies, zero Mathlib, zero compiled binaries).

| File | Role | Size | SHA-256 |
|---|---|---:|---|
| [`cert_13b_tree.txt`](./cert_13b_tree.txt) | Complete 5D dyadic partition certificate (`8,913` nodes: `4,456` splits, `2,812` empty, `1,645` IVT) | 188 KB | `edf9f8026d74b09581acf099f6413e2944de9f44c1a341cd318571aa90e3e761` |
| [`verify_13b_exact.py`](./verify_13b_exact.py) | Standalone pure Python 3 stdlib zero-float verifier (scale $2^{64}$, zero `float`, zero `math`) + 12-test tamper suite | 83 KB | `0e441c198d1c938e15682e31ec5f82ecc4cef8ada9f83bc0db27039d42625de2` |
| [`verify_13b_exact.c`](./verify_13b_exact.c) | Standalone C11 zero-float verifier (`-O2 -std=c11 -Wall -Wextra -Werror`, `__int128` scale $2^{54}$, zero `<math.h>`) + 12-test tamper suite | 72 KB | `4cb43b57fa41ad82b7ff617eeb8783c3f0d3023bab0ca44e8e0a2e1f39099acc` |
| [`Lebesgue13bCore.lean`](./Lebesgue13bCore.lean) | Standalone zero-Mathlib Lean 4.36.0 formalization of 21 core theorems (`0 sorry`, `0 native_decide`, `0 axioms`) | 40 KB | `dcdc6daec42c5b8d1926bf87e4a2956bc8bdbb0c224023d720c3023320dae901` |
| [`PROOF.md`](./PROOF.md) | Self-contained, referee-grade proof (cover definition, staircase area proof, Gibbs Lemmas 1–7 & Prop 8–10 audit, 1D Chord Reduction, 12-Orbit $D_6$ IVT) | 32 KB | `2bb53245db1a2e6ccda7d85f9fc88e68b67354a5408d62505936f4fd227505bf` |
| [`paper.tex`](./paper.tex) | Publication-ready LaTeX manuscript | 19 KB | `586b15b120721bb86aa30f746c3badb23a2e8b566ef686c4aaac5fe326902c4a` |

---

## Exact Reproduction Commands

All verification steps run locally in seconds with zero external downloads:

### 1. Standalone C11 Zero-Float Verifier (`< 1.1s`, ZERO `<math.h>`, ZERO floats)
```bash
clang -O2 -std=c11 -Wall -Wextra -Werror verify_13b_exact.c -o /tmp/verify_13b_exact
/tmp/verify_13b_exact cert_13b_tree.txt --tamper
rm -f /tmp/verify_13b_exact
```

### 2. Pure Python 3 Stdlib Zero-Float Verifier (`~50s`, ZERO `float`, ZERO `math`)
```bash
python3 -B verify_13b_exact.py cert_13b_tree.txt --tamper
```

### 3. Standalone Zero-Mathlib Lean 4.36.0 Kernel Check (`~11s`, ZERO axioms)
```bash
lean Lebesgue13bCore.lean
```

---

## Certified Results Summary

### Exact Geometric Parameters
- **Pythagorean rational slant angle:** $\sigma = 2\arctan(1/74) \approx 1.54844033^\circ$, with exact $\sin\sigma = 148/5477$, $\cos\sigma = 5475/5477$ ($148^2 + 5475^2 = 5477^2$).
- **Exact rational chord parameter:** $\lambda_R = 27/100$, $P_R = \frac{73}{100} X_{00} + \frac{27}{100} T_{\text{tan}}$, $P_L = X(\operatorname{dual}(x_R), -t_R)$.
- **Strict $\mathcal{R}$-inclusion clearance:** $\min_{u \in \mathbb{R}} |p(u) - L(x_{+\theta})|^2 \in [1.0005384390,\; 1.0005384391] > 1$.
- **Exact root-box strict containment:**
  - $t_R \in [0.019693858905,\; 0.019693858906] < 196941 / 10^7$,
  - $4981118 / 10^7 < x_R \in [0.498112070397,\; 0.498112070398]$,
  - $x_{L,\max} \in [0.501866782583,\; 0.501866782584] < 5018670 / 10^7$.

### Exact Calibrations & Zero-Discretization-Error Area Bounds
- **Pál (1920):** $2 - 2/\sqrt{3} \in [0.845299461620,\; 0.845299461621]$.
- **Sprague (1936):** $S(0) \in [0.844137708435,\; 0.844137708436]$.
- **Gibbs (2018) at $\sigma = 2\arctan(1/74)$:** $H(\sigma) \in [0.844093574911,\; 0.844093613865]$.
- **New Universal Cover $\Omega^*$ (Monotone Circular-Arc Staircase, $M_1 = 1024$):**
  - Pure Python ($2^{64}$): $\operatorname{area}(\Omega^*) \in [0.844091748598,\; 0.844091758134] < 0.84409176$.
  - Standalone C11 ($2^{54}$): $\operatorname{area}(\Omega^*) \in [0.844091747418,\; 0.844091759330] < 0.84409176$.

### Certificate Tree & Margin Diagnostics (Bit-for-Bit Identical Across Python & C11)
- **Total nodes:** `8,913` (`4,456` exact dyadic splits, `2,812` empty leaves, `1,645` continuous-angle IVT escape leaves; `4456 + 1 = 2812 + 1645`).
- **Empty-leaf breakdown:** `327` exact quadratic diameter $> 1$ (`E 0`), `1,959` explicit integer Cauchy–Schwarz separating vectors (`L1=953`, `N2=105`, `L2=901`), `526` support-function contradictions (`E 5`).
- **Worst IVT 4-half-plane escape margin:** `[-0.00005212, -0.00005211]` (strictly `< 0` everywhere!).
- **Minimum IVT endpoint sign margin:** `[+0.00002002, +0.00002003]` (strictly `> 0` everywhere!).
- **Timings:** C11 `999 ms` (`1,021 ms` total); Pure Python `47.50s` (`49.02s` total).
- **Adversarial Tamper Suite (`--tamper`):** **12 / 12 rejected** in BOTH Python and C11 (bad magic header, shrinking each of the 3 root-box bounds, dropping final leaf, appending spurious leaf, corrupting node count, flipping Cauchy–Schwarz separator sign, forging `E 0` on feasible box, flipping IVT endpoint sign, corrupting winning $D_6$ shift to failing shift `0`, forging fake `-1` sub-interval pruning across root).

### Lean 4.36.0 `#print axioms` Output (All 21 Theorems — ZERO Axioms!)
```text
'Lebesgue13b.convex_comb_support_bound' does not depend on any axioms
'Lebesgue13b.secant_interval_upper_bound' does not depend on any axioms
'Lebesgue13b.origin_in_orbiform' does not depend on any axioms
'Lebesgue13b.d6_antiperiodicity' does not depend on any axioms
'Lebesgue13b.d6_reflection_root' does not depend on any axioms
'Lebesgue13b.d6_full_orbit_roots' does not depend on any axioms
'Lebesgue13b.mu_cancellation_exact' does not depend on any axioms
'Lebesgue13b.beta_cancellation_sub' does not depend on any axioms
'Lebesgue13b.beta_cancellation_add' does not depend on any axioms
'Lebesgue13b.cauchy_schwarz_segment_emptiness' does not depend on any axioms
'Lebesgue13b.quadratic_diameter_emptiness' does not depend on any axioms
'Lebesgue13b.chord_monotonicity_quadratic' does not depend on any axioms
'Lebesgue13b.binTree_leaf_count' does not depend on any axioms
'Lebesgue13b.binTree_node_count' does not depend on any axioms
'Lebesgue13b.cert_13b_tree_accounting' does not depend on any axioms
'Lebesgue13b.pythagorean_sigma_exact' does not depend on any axioms
'Lebesgue13b.sqrt3_bounds_exact' does not depend on any axioms
'Lebesgue13b.origin_radius_strictly_positive' does not depend on any axioms
'Lebesgue13b.root_box_strict_containment' does not depend on any axioms
'Lebesgue13b.certified_area_beats_gibbs' does not depend on any axioms
'Lebesgue13b.representative_e0_leaf_verified' does not depend on any axioms
```
