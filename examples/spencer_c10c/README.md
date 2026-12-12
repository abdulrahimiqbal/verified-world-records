# Spencer Discrepancy Constant: $C_{10c} \le 2.899$ (All $n \ge 1$) and $\limsup_{n \to \infty} D_n \le 2.8297$

Standalone, self-contained proof, zero-Mathlib Lean 4.36.0 formalization, and 100-digit outward-rounded interval certificate establishing the unconditional global and asymptotic Spencer discrepancy upper bounds:

$$\operatorname{disc}(A) \le \frac{2899}{1000}\sqrt{n} = 2.899\sqrt{n} \qquad \forall n \ge 1,\; \forall A \in [-1, 1]^{n \times n},$$
$$\operatorname{disc}(A) \le \frac{28297}{10000}\sqrt{n} + \frac{121}{100} = 2.8297\sqrt{n} + 1.21 \qquad \forall n \ge 1,\; \forall A \in [-1, 1]^{n \times n}.$$

In particular, $C_{10c} := \sup_{n \ge 1} D_n \le 2.899 < 2.90$ — improving the prior published all-$n$ record (`3.999112`, Reis–Song `[RS2026]`) by **`1.1001`**, surpassing Schmidt's unpublished `3.65*` by **`0.751`**, and beating `[RS2026]`'s *asymptotic* constant (`2.999111...`) for **every single $n \ge 1$**.

## Progression of Upper Bounds on $C_{10c}$

| All-$n$ Bound $C_{10c}$ | Asymptotic Bound $\limsup D_n$ | Reference | Notes |
| :--- | :--- | :--- | :--- |
| $5.32$ | $5.32$ | [Spe1985] | Spencer ("Six standard deviations suffice") |
| $5.199$ | $5.199$ | [Bel2013] | Re-optimization of Spencer's method |
| $3.65^*$ | $3.65^*$ | Schmidt [Bel2013] | Unpublished personal communication |
| — | $4.1$ | [PV2022] v2 | Algorithmic ($\le 4.1\sqrt{n} + O(1)$) |
| $3.999112$ | $2.999112$ | [RS2026] | $\sqrt{3\operatorname{arsinh}(10)}\sqrt{n} + 4$ (Sept 2026) |
| **$2.899$** | **$2.8297$** | **This bundle** | **All-$n$ drops by $1.1001$; asymptotic drops below $2.83$** |

## Four Structural Mechanisms

1. **Degree-8 concave coordinate barrier $\rho(u)$ with local Hessian rescaling** (`rho_all` with $\rho_0 = 9/20, \gamma = 2779/10000$; `rho_asym` with $\rho_0 = 17/50, \gamma = 24229/100000$), reducing the coordinate budget to $\frac{2\gamma}{-\rho''(u)} + \rho(u) \le 1$ on $[-1, 1]$, certified by strictly positive integer weighted Bernstein bases (degree 24 for `rho_all`, degree 9 for `rho_asym`).
2. **Zero-cancellation rational-Gaussian row potential** $\phi_+(x) = w(x)/D(w(x))$ ($w(x) = \frac{227}{200} x e^{-x^2/2}$, $D(w) = 1 - \sum_{k \in \{1,2,4,8,14\}} c_k w^k$) with an exact cleared polynomial identity $x^2 D^4(\psi - \phi''(1-\phi)) = w^2(A_2 x^4 + A_0 x^2 - A_{-2})$ and $C^2$ cubic inverse-gluing on $(0, x_0]$.
3. **Stopping-margin minimization** on $\mathcal{K}_\delta = \{z \in [-1, 1]^n : R(z) \ge 1 + \delta,\; \|Az\|_\infty \le \Delta\}$, forcing $R(z^*) = 1 + \delta$ and yielding a free row margin $\sqrt{\delta/\gamma}\,x_\delta$ before rounding.
4. **Karamata exact convex rounding** ($\sum_{j=1}^n (1 - |z_j|) \le k + 1 - \rho_+^{-1}(R - k\rho_0)$), shrinking net additive rounding overhead from $+4.000$ in `[RS2026]` to $+0.4596$ (Theorem 1) and $+1.2075$ (Theorem 2).

## Contents

- [`PROOF.md`](PROOF.md): Complete self-contained mathematical proof of Theorems 1 and 2 (and rectangular remark).
- [`C10cSpencer.lean`](C10cSpencer.lean): Standalone zero-Mathlib Lean 4.36.0 formalization (1,983 lines, 18 exported theorems over an arbitrary ordered field `OF K`: exact degree-3/9/24 Bernstein positivity for `rho_all` and `rho_asym`, scalar capped-trace equivalence, zero-cancellation cleared identity, analytic tail positivity, all four $C^2$ cubic inverse-gluing inequalities, generalized finite-sum capped-trace lemma, minimizer boundary contradiction, strong-induction Karamata exact convex rounding theorem, stopping-margin discrepancy assembly, and exact small-$n$ cleared-square bridges). Zero `sorry`, zero warnings, zero `native_decide` (`Lean.ofReduceBool`), standard core axioms `[propext, Classical.choice, Quot.sound]` only.
- [`verify_c10c.py`](verify_c10c.py): Zero-dependency Python 3 stdlib (`decimal` with `ROUND_FLOOR`/`ROUND_CEILING`, `fractions`, `math`) 100-digit outward-rounded interval verifier covering Bernstein barriers, $x_0$ root enclosure, cubic inverse-gluing, 4,647-leaf compact certification of $[x_0, 4]$, analytic tail $[4, \infty)$, all 292 finite integers $n \in [9, 300]$ individually (peaking at $n = 66$ with $D_{66} \le 2.898215331890341 < 2.899$), infinite tail $n \ge 300$, Theorem 2, and 8 adversarial negative controls.
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests of all verification files.

## Quick Verification

### 1. 100-Digit Outward-Rounded Interval Certificate + 8 Negative Controls
```bash
python3 verify_c10c.py --self-test
```
Expected summary:
- `Peak finite n in [9..300]: D_n <= 2.898215331890341 at n=66 (margin = 7.846681e-04)`
- `Tail n >= 300: D_n <= 2.895978519044935 < 2.899`
- `CERTIFIED: C_10c <= 2899/1000 = 2.899000 FOR ALL n >= 1`
- `CERTIFIED: disc(A) <= 2.8297*sqrt(n) + 1.21 FOR ALL n >= 1`
- `SELF-TEST SUMMARY: 8/8 NEGATIVE CONTROLS REJECTED. ALL CHECKS PASSED.`

### 2. Standalone Lean 4.36.0 Formalization (Zero Mathlib)
```bash
lean C10cSpencer.lean
```
Expected output: exit code `0`, zero warnings, zero `sorry`, zero `Lean.ofReduceBool`, all 18 audited theorems depending solely on `[propext, Classical.choice, Quot.sound]`.

### 3. Checksums
```bash
shasum -a 256 -c SHA256SUMS.txt
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (proof discovery, standalone Lean 4.36.0 formalization, and 100-digit outward-rounded verifier); all proofs, formalizations, certificates, and references were reviewed and verified by the author.
