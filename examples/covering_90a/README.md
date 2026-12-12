# Erdős Distinct Covering Systems Minimum Modulus: `C_90 <= 13199`

Standalone, zero-float dual-certified proof (128-bit C + pure Python stdlib + standalone zero-Mathlib Lean 4.36.0) establishing that every distinct covering system of the integers has minimum modulus $d_1 \le 13199$ (equivalently $C_{90} < 13200$):

- Beats `[DLLY2026]` (`arXiv:2611.15110v1`, Theorem 1.3(i)) certified bound **`13999`** by **800**.
- Beats `[DLLY2026]` Remark 1.4 unverified bound **`13278`** by **79**.

## Mathematical Strengthenings (see [`PROOF.md`](PROOF.md))

1. **Theorem 1 (Shearer-Weighted Conditional Convex Comparison):** Retains per-support Shearer weights $Q_{\mathcal{P}_0 \setminus \operatorname{supp}(R_0)}$ inside subsequent prime expectations, enabling an 11-prime initial Shearer block $\mathcal{P}_0 = \{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ ($p_0 = 37$).
2. **Theorem 2 (Exact Convex-Envelope Joint Comparison):** Replaces the fixed cap $\vartheta_p = 1 - \delta_p$ with the optimal state-dependent cap $\vartheta_p(a) = 1 - a$, giving local gain $\Delta_p(a)\min(B_p, 1 - a)$ (jointly supermodular and convex in $a$).
3. **Theorem 3 (Zero-Mass-Loss Affine-Minimum Bellman Difference Propagation):** Propagates the exact zero-mass-loss affine minimum $\min(K_{\kappa_p^-}(f - g), K_{c_p}(f - g))$ backward across $37 \le p \le 119993$ via exact integer-table recursion (zero interpolation, zero extrapolation), paired with a 3-tier exact Part 5C reduction.

## Certified Integer Totals ($W = 2^{60} = 1{,}152{,}921{,}504{,}606{,}846{,}976$)

| Term | `cert_fast_int.c` ($W = 2^{60}$) | `verify_c90a.py` ($W = 2^{60}$) | $\Delta$ (ULPs of $2^{-60}$) | Decimal |
| :--- | ---: | ---: | ---: | ---: |
| $I_0^+$ | `186620946973155129` | `186620946973155129` | `0` | `0.161867868` |
| $L_{\mathrm{fin}}^+$ | `1940174615592839389` | `1940174615592839389` | `0` | `1.682833226` |
| $L_{\mathrm{mid}}^+$ | `3079898462978075` | `3079898462978075` | `0` | `0.002671386` |
| $L_{\mathrm{tail}}^+$ | `184487851906288` | `184487851906288` | `0` | `0.000160017` |
| $G_p^-$ | `924533060172520221` | `924533060172914704` | `+394483` | `0.801904601` |
| $\Lambda^-$ | `30904478379515399` | `30904478379515399` | `0` | `0.026805362` |
| $R_{\mathrm{thm3}}^-$ | `21866267367524539` | `21866267367524539` | `0` | `0.018965963` |
| **$U_{\mathrm{tot}}^+$** | **`1152756142961318722`** | **`1152756142960924239`** | **`-394483`** | **`0.999856571`** |
| **Margin ($2^{60} - U_{\mathrm{tot}}^+$)** | **`165361645528254`** | **`165361645922737`** | **`+394483`** | **`0.000143429`** |

## Quick Verification

```bash
# 1. Verify file checksums
shasum -a 256 -c SHA256SUMS.txt

# 2. Standalone zero-Mathlib Lean 4.36.0 proof (20 theorems, zero sorry, zero native_decide)
lean -DwarningAsError=true C90aCovering.lean

# 3. Pure Python stdlib zero-float verifier: 10/10 adversarial negative controls (~2s)
python3 verify_c90a.py --self-test

# 4. Independent 128-bit C zero-float verifier (~52s single-core)
clang -O3 -Wall -Wextra -Werror cert_fast_int.c -o cert_fast_int
./cert_fast_int deltas_final.txt 13200 10000000000 50000 120000 119993 0 12000 4096 256 1000000

# 5. Independent pure Python arbitrary-precision zero-float full replay (~27m single-core, faster with --workers)
python3 verify_c90a.py --workers 1
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini); all mathematical proofs, Lean 4 theorems, axioms, and zero-float C/Python verifiers were independently audited and verified by the author.
