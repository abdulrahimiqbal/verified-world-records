# Constant 18a — Marton's Conjecture / Polynomial Freiman–Ruzsa Upper Bound (`C_18 <= 4.982289831*`)

## Result

$$
c_{\mathrm{KL}} \le \frac{3982289831}{1000000000} = 3.982289831,
\qquad
C_{18} = 1 + c_{\mathrm{KL}} \le \frac{4982289831}{1000000000} = 4.982289831^*
$$

- **Exact unrounded rational certificate fraction:** `C_18 = 4.98228982999999... < 4982289831/1000000000`
- **First certified sub-`4.983`, sub-`4.9825`, and sub-`4.9823` upper bound** for Marton's conjecture (PFR) over $\mathbb{F}_2^n$.
- **Improvement over live record `[Tir2026-18a-v2]`** (`498396287/100000000 = 4.983962870*`): **`-0.001673039`**.
- **Improvement over Lean baseline `[U2026]`** (`312380397/62500000 = 4.998086352*`): **`-0.015796521`** (**`9.25x` deeper below `5`**).

## Mathematical & Certificate Architecture

This certificate operates **100% inside the native `[U2026]` / `[Iqb2026h]` `r5_cert.py` / `Diagram` row semantics** — **zero** `general`, **zero** uniform-only `klplus`, **zero** infinitesimal `tmix`, and **zero** common bootstrap:

- **172-ray cyclic-envelope `klbranch` identities** at trial constant $B = 3982037/1000000 = 3.982037$, with exact rational maximum contraction ratio `0.999987393633 < 1`, constructed by expanding the native `inner` and `kl` menus with high-order parity chains $P_k$ and multi-hub star chains $S_{1,m}, S_{2,m}, S_{3,m}$ (max GF(2) bit-width `253 < 256` in `inner` mode, `77 < 256` in `kl` mode) plus anchor-compressed exact-$\mathbb{Q}$ Markowitz nullspace-projection sealing.
- **312 strictly descending `klstep` contractions** descending directly from the elementary start $b_0 = 16$ (`484` identities total — *fewer* identities than `[Tir2026-18a-v2]`'s `495` and `[Tir2026-18a]`'s `507`), carrying **`189,210` strictly positive exact integer multipliers** with exact zero coordinate residual in every identity.

## Independent Triple Verification (+ Cross-Check)

1. **AST-Audited Zero-Float, Zero-Assert Pure-Stdlib Python (`c18a_verify_exact.py`):**
   ```bash
   python3 -B -O -I -S c18a_verify_exact.py --data c18a_cert.json.gz --self-test --ast-audit --quiet
   ```
   - `0` float literals, `0` float calls, `0` `assert` statements (`-O` safe).
   - Verifies all `484` identities (`172 klbranch` + `312 klstep`, `189,210` positive integer multipliers, exact zero residual in every coordinate) and rejects `14/14` adversarial negative controls.
2. **Independent Zero-Dependency ISO C99 Arbitrary-Precision 256-bit GF(2) Verifier (`c18a_verify_c99.c`):**
   ```bash
   cc -O3 -std=c99 -Wall -Wextra -Werror c18a_verify_c99.c -o c18a_verify_c99
   gunzip -c c18a_cert.json.gz > c18a_cert.json
   ./c18a_verify_c99 c18a_cert.json --self-test
   ```
   - Compiles cleanly under `-Wall -Wextra -Werror` (and verified clean under `-fsanitize=address,undefined`).
   - Replays all `312` `klstep` contractions (`95,118` exact positive integer multipliers, zero coordinate residual), checks all `172` `klbranch` contraction ratios (`< 1`), and rejects `10/10` adversarial negative controls.
3. **Standalone Zero-Mathlib (`Init`-Only) Lean 4 Proof (`C18aPFRUpper.lean`):**
   ```bash
   lean -DwarningAsError=true C18aPFRUpper.lean
   ```
   - Tested on Lean 4.37.1 (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`, standard/zero axioms only: `[propext, Classical.choice, Quot.sound]`).
   - Proves constructive finite-step geometric contraction, elementary initialization (`14/16 < 1`), `tri_mix` identity, KL cyclic scaling transfer, `312`-step `klstep` chain soundness, dense-slice covering conversion `C_18 = 1 + c_KL`, and kernel-checked `klBranchMax_lt_one`, `klStepCaps_strictly_descending`, `exactFinalKL_lt_reported`, `c18a_beats_tir2026_v2`, `c18a_exact_beats_tir2026_v2`, and `c18a_master_theorem`.
4. **Cross-Check Through Unmodified `[Iqb2026h]` Verifier:** Also independently passed `verify_c18a_ub.verify_certificate_dict` with zero modification (`484/484` identities exact).

## Integrity Verification

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## Provenance & AI-Assistance Disclosure

Prepared by Abdul Rahim Iqbal (`@abdulrahimiqbal`), 20 Dec 2026, with AI assistance for LP menu expansion, exact-$\mathbb{Q}$ Markowitz nullspace-projection sealing, verifier/Lean authoring, and documentation, under the author's direction, audit, and full local triple verification.
