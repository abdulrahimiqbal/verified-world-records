# Constant `20c` (KLS Constant): Sharp Cheeger–Buser Transfer Bundle

Self-contained, zero-float, triple-verified breakthrough bundle improving the universal Cheeger–Buser transfer constant for log-concave measures (and $\mathrm{RCD}(0,\infty)$ probability metric measure spaces) and slashing the explicit upper bound on the Kannan–Lovász–Simonovits (KLS) constant $C_{20c}$ in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).

---

## Headline Results

For every log-concave probability measure $\mu$ on $\mathbb{R}^n$ (and every $\mathrm{RCD}(0,\infty)$ probability space):

- **Theorem 1 (Closed-form, 4-line elementary proof, zero spectral theory):**
  $$\psi_\mu^2 \;\le\; \frac{8}{\pi}\,C_P(\mu) \;\approx\; 2.54647909\,C_P(\mu) \;<\; 2.5465\,C_P(\mu).$$
- **Theorem 2 ($K=5$ spectral-weighted exact rational certificate):**
  $$\psi_\mu^2 \;\le\; \frac{I(w)^2}{\pi}\,C_P(\mu) \;\approx\; 2.51947159\,C_P(\mu) \;<\; 2.5195\,C_P(\mu), \qquad I(w) \le \frac{2813388248674}{10^{12}}.$$

Both sharpen De Ponti–Mondino `[DM2021]` ($\frac{4}{\pi}\inf_{T>0}\frac{T}{(1-e^{-T})^2} \approx 3.126322 < \pi \approx 3.141593$, cited in Klartag `[K2023]` eq. (1.4)) and lie within **2.11%** of the sharp 1D Uniform lower bound $\pi^2/4 \approx 2.467401$ (**1.05%** on $\psi_\mu/\sqrt{C_P(\mu)}$).

### Frontier Comparison for $C_{20c}$

| Method | Transfer $\psi_\mu^2 / C_P(\mu)$ | $C_P(\mu)$ input | Upper bound on $C_{20c}$ | Reduction vs `20c.md` ($5\sqrt{\pi}$) |
| :--- | :---: | :--- | :---: | :---: |
| `20c.md` current record (`[BK2026]` + `[DM2021]`) | $\pi \approx 3.141593$ | $25$ (`[BK2026]`) | $5\sqrt{\pi} \approx 8.86227$ | baseline |
| **Theorem 1 + `[BK2026]`** *(closed-form)* | $8/\pi < 2.5465$ | $25$ (`[BK2026]`) | $10\sqrt{2/\pi} < \mathbf{7.9789}$ | **$-9.97\%$** |
| **Theorem 2 + `[BK2026]`** *(certified)* | $< \mathbf{2.5195}$ | $25$ (`[BK2026]`) | $< \mathbf{7.9365}$ | **$-10.45\%$** |
| Unrecorded baseline (`KLS14` + `[DM2021]`) | $\pi \approx 3.141593$ | $13.810833$ (`KLS14`*) | $6.57093$ | $-25.85\%$ |
| **Theorem 1 + `KLS14`*** *(closed-form)* | $8/\pi < 2.5465$ | $13.810833$ (`KLS14`*) | $< \mathbf{5.9304}$ | **$-33.08\%$** |
| **Theorem 2 + `KLS14`*** *(certified)* | $< \mathbf{2.5195}$ | $13.810833$ (`KLS14`*) | $< \mathbf{5.8989}$ | **$-33.44\%$** |

*\*`KLS14` = Hongru Zhao, `HongruZhao/KLS15` (`lean_14/KLS14.lean`), Zenodo v3.0.0, DOI `10.5281/zenodo.23516248` (20 Oct 2026); see [PROOF.md](PROOF.md) Section 7 for exact scope and verification notes.*

---

## Bundle Contents & SHA-256 Hashes

| File | Description | SHA-256 |
| :--- | :--- | :--- |
| [PROOF.md](PROOF.md) | Complete, self-contained referee-grade mathematical proof (Bakry–Ledoux, Theorems 1–2, smooth convolution, Borel Minkowski transfer, $\mathrm{RCD}(0,\infty)$, $C_{20c}$ corollaries) | `00910f03148c3dccdb275ec6cad6ae7fb36ee30023c0b39234765417e42326bf` |
| [paper.tex](paper.tex) | Publication-ready standalone `amsart` LaTeX manuscript | `579eb38ed2073bc64da0aed1f84b8b61905fb57d400162090d9f3a636ddc6e7a` |
| [cert_20c_buser.json](cert_20c_buser.json) | Exact rational $K=5$ spectral certificate (96 subintervals on $[1, 2029]$, scale $S=10^{12}$, square-root witnesses) | `e3a4073feba93ed3a95d84fa253ffbaf374e6d657d703d78c1aba2d6c4fce547` |
| [verify_20c_exact.py](verify_20c_exact.py) | Zero-float pure-stdlib Python verifier (`int`/`Fraction` only) + calibration + 12 adversarial tamper tests | `caf89b62592d23b5ff5bd92b2a3f747e4144387bfa73518c5ffa1ecd7371e614` |
| [verify_20c_exact.c](verify_20c_exact.c) | Zero-float standalone C11 verifier (`-O2 -Wall -Wextra -Werror`, pure `u128`/`u256`) + 12 adversarial tamper tests | `9d213ece1d0841cc0056378dac1c6a8c2a37849fa8c6ce7040a36f6fa0c94d1b` |
| [KlsBuserCore.lean](KlsBuserCore.lean) | Standalone zero-Mathlib Lean 4.36.0 formalization (`0 sorry`, `0 native_decide`, `0` custom axioms) proving soundness + kernel `by rfl` verification | `acfd8719bd7d63f9d65b3d43147f3eb23de33def2e74763495062fb528fd0c5b` |

---

## Independent Reproduction Commands & Observed Timings

All three verifiers agree bit-for-bit on every fixed-point integer quantity (`tail = 1000001819040 / 10^12`, `min LB = 1000000333789 / 10^12` at interval 70, `I_ub = 2813388248674 / 10^12`, Machin `pi_lo = 3141592653589793124 / 10^18`):

### 1. Pure-Stdlib Zero-Float Python Verifier (`0.025s` internal / `0.098s` wall)
```bash
python3 verify_20c_exact.py
```
- Certifies Machin's $\pi$ enclosure in exact $\mathbb{Q}$, all 6 square-root witnesses, infinite tail $u \ge 2029$, all 96 intervals on $[1, 2029]$, all 6 headline bounds, calibration hierarchy (`Gauss pi/2 < 1D Unif pi^2/4 < Thm2 < Thm1 8/pi < pi`), and rejects **12/12** adversarial tamper tests.

### 2. Standalone Zero-Float C11 Verifier (`0.01s` user / `0.258s` wall)
```bash
clang -O2 -Wall -Wextra -Werror -std=c11 verify_20c_exact.c -o /tmp/verify_20c_exact
/tmp/verify_20c_exact cert_20c_buser.json
```
- Compiles with zero warnings, zero `<math.h>`, zero floating-point types, pure `unsigned __int128` + exact 256-bit cross-multiplication, and rejects **12/12** adversarial tamper tests.

### 3. Standalone Zero-Mathlib Lean 4.36.0 Formalization (`3.63s` user / `8.62s` wall)
```bash
lean KlsBuserCore.lean
```
- Tested with `Lean (version 4.36.0, arm64-apple-darwin24.6.0)`.
- `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `0` custom axioms.
- `#print axioms` output:
  - **Zero axioms** (`does not depend on any axioms`): `pi_machin_lo_gt_piLb`, `pi_machin_hi_lt_piUb`, `cert_grid0_ok`, `cert_grid1_ok`, `cert_grid2_ok`, `cert_grid3_ok`, `cert_tail_ok`, `cert_I_ub_val`, `thm1_C_buser_lt_25465_nat`, `thm1_C_20c_BK2026_lt_79789_nat`, `thm1_C_20c_KLS14_lt_59304_nat`, `calibration_unif_lt_thm2_nat`, `calibration_thm2_lt_thm1_nat`, `calibration_thm1_lt_pi_nat`.
  - **Standard Lean axioms only** (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`): `cheeger_variance_nat`, `am_gm_buser_identity`, `am_gm_buser_ineq`, `expNegLbFp_sound`, `expNegUbFp_sound`, `phiSecantLbFpFrom_sound`, `cert_phi_ge_one`, `sqrt_a_sound`, `inv_sqrt_sound`, `cert_integral_sound`, `thm2_C_buser_lt_25195`, `thm2_C_20c_BK2026_lt_79365`, `thm2_C_20c_KLS14_lt_58989`.

### 4. Integrity Check
```bash
shasum -a 256 -c SHA256SUMS.txt
```
