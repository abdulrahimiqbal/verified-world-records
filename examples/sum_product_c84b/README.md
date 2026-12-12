# Real Sum-Product Exponent: $C_{84b} \le 1.94828$

Standalone, self-contained proof, Lean 4.36.0 formalization, and 80-digit outward-rounded interval certificate establishing the unconditional real sum-product upper bound:

$$C_{84b} \le \frac{48707}{25000} = 1.94828 \qquad (c = 2 - C_{84b} \ge 0.051723547679).$$

That is, there exist arbitrarily large finite sets $A \subset \mathbb{R}$ with $\max(|A + A|, |A \cdot A|) \le |A|^{1.94828}$.

## Progression of Upper Bounds on $C_{84b}$

| Bound | Saving $c = 2 - C_{84b}$ | Reference | Notes |
| :--- | :--- | :--- | :--- |
| $2$ | $0$ | [ErSz83] | Erdős–Szemerédi (conjectured sharp) |
| $1.99999913$ | $8.7 \times 10^{-7}$ | [BSSZ2026] | Bloom–Sawin–Schildkraut–Zhelezov (May 2026), disproof of the real sum-product conjecture |
| $1.9993^*$ | $0.0007$ | [Al26] | Althoefer (28 May 2026); [T2026] proved universal ceiling $c \le 0.000713944$ inside the [Al26] parameter chain |
| **$1.94828$** | **$0.0517235$** | **This bundle** | **73.9× larger saving than [Al26]**, **59,452× larger than [BSSZ2026]**, unconditional |

## Contents

- [`PROOF.md`](PROOF.md): Complete self-contained mathematical proof relying solely on two unconditional peer-reviewed results ([HMR2021] *Ann. Math. Québec* 45(2):321–345, §4.3.2; [TV2002] *Moscow Math. J.* 2(2):329–402, Prop. 3.1 & Thm. 7.1), plus a short GRH remark resolving the [BSSZ2026, §5] $S$-unit question via Odlyzko's lower bound.
- [`C84bSumProduct.lean`](C84bSumProduct.lean): Standalone zero-Mathlib Lean 4.36.0 formalization (19 exported theorems across 8 parts: hyperbolic-cosine product identity, totally positive unit separation at $\varepsilon = 2/5$, simultaneous torus averaging, sum-product balancing and monotonicity, finite-support LP dual soundness, 4-fold B-spline packing algebra, and pure-kernel modular / $p$-adic Newton-polygon certificates for $f_{\text{HMR}}$). Zero `sorry`, zero warnings, zero `native_decide` (`Lean.ofReduceBool`).
- [`verify_c84b.py`](verify_c84b.py): Zero-dependency Python 3 stdlib (`decimal` with `ROUND_FLOOR`/`ROUND_CEILING`, `fractions`) 80-digit outward-rounded interval verifier covering the exact prime audit of $K_0$ for all $p < 10{,}000$, strict monotonicity of the dual slack across all $1{,}280$ prime powers $q < 10{,}000$, zero-truncation-error infinite tail bound ($\lambda = 543/10000 > 0.05429767$), Gamma/digamma Stirling–Binet bounds, Poisson dual margin $\Lambda_0 \ge 20.7916 > 16 > 4$, and 6 planted negative controls.
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests of all verification files.

## Quick Verification

### 1. 80-Digit Outward-Rounded Interval Certificate + 6 Negative Controls
```bash
python3 verify_c84b.py --self-test
```
Expected summary:
- `log(h_K R_K)/d <= 2.811298774098  ==>  R_0 <= 16.6315047653`
- `Dual slack monotone: strictly decreasing across all 1280 prime powers q < 10000`
- `Poisson dual Lambda_0: >= 20.7916 > 16 > 4  (dual sum <= (16/Lambda_0^2)^d -> 0)`
- `Certified saving c: >= 0.051723547679`
- `Certified C_{84b}: <= 1.948276452321 < 48707/25000 = 1.94828` (margin `3.5477e-6`)
- `All 6/6 negative controls properly rejected!`

### 2. Standalone Lean 4.36.0 Formalization (Zero Mathlib)
```bash
lean C84bSumProduct.lean
```
Expected output: exit code `0`, zero warnings, zero `sorry`, zero `Lean.ofReduceBool` across all 19 audited theorems (8 modular / $p$-adic Newton-polygon certificates use zero axioms; remaining algebraic/averaging/LP/packing theorems depend only on `[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`).

### 3. Checksums
```bash
shasum -a 256 -c SHA256SUMS.txt
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (proof discovery, standalone Lean 4.36.0 formalization, and 80-digit outward-rounded verifier); all proofs, formalizations, certificates, and references were reviewed and verified by the author.
