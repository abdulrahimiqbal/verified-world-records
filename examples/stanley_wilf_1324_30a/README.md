# Constant `30a` — Stanley–Wilf Limit for $\mathrm{Av}(1324)$: Double-Sided Breakthrough Bundle

Zero-float, independently dual-verified proofs and Lean 4.36.0 core formalization establishing **simultaneous improvements on BOTH sides** of Constant `30a` ($\mathrm{gr}(\mathrm{Av}(1324))$) in `teorth/optimizationproblems`:

| Direction | Previous Frontier | New Certified Bound | Exact Rational Certificate | Improvement |
| :--- | :--- | :--- | :--- | :--- |
| **Upper Bound** | `13.167248` (`[Bri2026]`, arXiv:2610.02535) | **`<= 13.12446179`** (`< 13.12447 < 13.1245`) | $\dfrac{112501049}{8571860}$ | **`-0.042786`** (also beats `[Bri2026]` unverified `k=5` `13.1498` & §6 `13.143`) |
| **Lower Bound** | `10.412263` (`[N2026]`, arXiv:2608.20292v3; `[RP2026]` candidate `10.42`) | **`>= 10.4561`** | $\dfrac{104561}{10000}$ | **`+0.043837`** over `[N2026]` (`+0.0361` over `[RP2026]`) |

Total bundle size: **~304 KB** (zero external dependencies, zero Mathlib, zero hardware floating-point arithmetic in verification).

---

## Files in This Bundle

- [`PROOF.md`](PROOF.md) — Complete, self-contained referee-grade proofs of Theorem 1 (Upper Bound) and Theorem 2 (Lower Bound, including the full two-axis relaxation, Harris separation, Rouché root selection, finite-support tail-borrowing reduction, and deterministic finite-$m$ local CLT transfer).
- [`paper.tex`](paper.tex) — Publication-ready LaTeX manuscript of both theorems.
- [`cert_30a_ub.json`](cert_30a_ub.json) (`44.3 KB`) — Exact UB certificate: rational weights $(x_1, x_2, y) = (843/1000, 4/5, 4/5)$, strictly positive integer Collatz–Wielandt vector $v \in \mathbb{Z}_{>0}^{3332}$ certifying $\lambda_{\mathrm{hi}} = 112501049/50000000$, and $39$ rational Krawczyk analytic-continuation boxes on $[0, 428593/2500000]$ certifying $\mu < 2500000/428593$.
- [`cert_30a_lb.json`](cert_30a_lb.json) (`7.0 KB`) — Exact LB certificate: $z_0 = 10000/104561$, $\kappa = 511/1000$, $K = 13$, $K_{\mathrm{split}} = 18$, $J_{\max} = 36$, Rouché-certified root bracket for $r(0)$, secant-deficit weights $w_2, \dots, w_{12}$, $W_{\mathrm{cap}} = 129277/10^7$, and $16$ tangent-endpoint weak-LP dual intervals covering $[1/2, 9]$ with left/right analytic tails.
- [`verify_30a_exact.py`](verify_30a_exact.py) — Pure Python 3 stdlib zero-float verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY): independently rebuilds the $3{,}332$-state automaton, checks all $19{,}393$ Collatz–Wielandt inequalities and $39$ Krawczyk boxes, checks the full LB Rouché + $\mu_1\dots\mu_{12}$ + $16$-interval weak-LP proof, exhaustively checks all $3{,}410$ permutations of $\mathrm{Av}_n(1324)$ and all $12{,}081$ dominoes of $\mathcal{D}_n$ ($n = 1 \dots 7$), and runs $12$ adversarial tamper tests.
- [`verify_30a_exact.c`](verify_30a_exact.c) — Standalone C11 (`-O2 -Wall -Wextra -Werror -std=c11`) zero-float verifier using custom 192-bit integer-mantissa software dyadic intervals (ZERO `float`/`double`, ZERO external libraries) + exact `__int128` arithmetic, verifying both certificates and running $10$ adversarial tamper tests in **`0.312s`**.
- [`StanleyWilf1324Core.lean`](StanleyWilf1324Core.lean) — Standalone zero-Mathlib Lean 4.36.0 formalization (`0 sorry`, `0 native_decide`, standard axioms only, compiles in **`7.56s`** wall / `0.67s` user).

---

## Reproduction Commands & Verified Timings

Run from this directory:

### 1. Pure Python 3 Stdlib Zero-Float Verifier (`10.75s`)
```bash
/opt/homebrew/bin/python3 verify_30a_exact.py
```
Verified output summary:
- **Part I (UB):** `0.75s` — `3,332` states, `19,393` exact integer Collatz–Wielandt inequalities, `39` Krawczyk boxes on `[0, 428593/2500000]` (max contraction norm `0.621081 < 1`), certifying `C_30a <= 112501049/8571860 = 13.1244617854 < 1312447/100000 = 13.12447 < 13.1245`.
- **Part II (LB):** `3.66s` — Rouché ratio in `[15.27054139, 15.27054139] < 16`, `W_bar = 0.0129276771 < W_cap = 129277/10000000`, left tail + `16` tangent-endpoint weak-LP intervals + right tail certifying `min Phi(z0) >= 0.0000077134 > 0`, hence `C_30a >= 104561/10000 = 10.4561`.
- **Part III (Exhaustive Combinatorics $n = 1 \dots 7$):** `0.18s` — All `3,410` permutations in $\mathrm{Av}_n(1324)$ verified 100% injective, $\Delta$-window valid, legal-word valid, and automaton accepted (`0` missed); all `12,081` dominoes in $\mathcal{D}_n$ verified with exact rational equality against $D(z; x_1, x_2, y)$ and exact integer equality against $P_0(z, u)$.
- **Part IV (Adversarial Tamper Suite):** `6.15s` — **12/12 tampers rejected** (6 UB + 6 LB).

### 2. Standalone C11 Zero-Float Verifier (`0.312s`)
```bash
clang -O2 -Wall -Wextra -Werror -std=c11 verify_30a_exact.c -o /tmp/verify_30a_exact
/tmp/verify_30a_exact
rm -f /tmp/verify_30a_exact
```
Verified output summary:
- **Part I (UB):** `15 ms` — `3,332` states, `19,393` exact `__int128` inequalities, `39` Krawczyk boxes, `C_30a <= 13.1244617854 < 1312447/100000 < 13.1245`.
- **Part II (LB):** `149 ms` — Rouché + `r(0)` + `mu_1..mu_12` + left/right tails + `16` weak-LP intervals, `min Phi(z0) >= 0.0000077134 > 0`, `C_30a >= 104561/10000 = 10.4561`.
- **Part III (Adversarial Tamper Suite):** **10/10 tampers rejected** (5 UB + 5 LB), total runtime **`312 ms`**.

### 3. Standalone Zero-Mathlib Lean 4.36.0 Formalization (`7.56s` wall / `0.67s` user)
```bash
lean StanleyWilf1324Core.lean
```
Verified `#print axioms` output (`0 sorry`, `0 native_decide`, zero `Classical.choice`):
```text
'StanleyWilf1324.delta_window_excludes_1324' does not depend on any axioms
'StanleyWilf1324.blue_legal_word_step' depends on axioms: [propext, Quot.sound]
'StanleyWilf1324.red_legal_word_step' depends on axioms: [propext, Quot.sound]
'StanleyWilf1324.collatz_wielandt_induction' depends on axioms: [propext]
'StanleyWilf1324.ub_endpoint_product_bound' does not depend on any axioms
'StanleyWilf1324.ub_common_denom_weights' does not depend on any axioms
'StanleyWilf1324.calibration_2state_cw_certificate' does not depend on any axioms
'StanleyWilf1324.tail_borrowing_step_invariants' depends on axioms: [propext, Quot.sound]
'StanleyWilf1324.weak_lp_duality_sum' depends on axioms: [propext]
'StanleyWilf1324.affine_endpoint_min_bound' depends on axioms: [propext, Quot.sound]
'StanleyWilf1324.lb_parameters_and_frontier_beat' does not depend on any axioms
'StanleyWilf1324.constant_30a_double_improvement' does not depend on any axioms
```

---

## Adversarial Tamper Suite Results

### Python Zero-Float Verifier (12/12 Rejected)
| ID | Tamper Mutation | Result & Exact Rejection Reason |
| :--- | :--- | :--- |
| `UB-1` | Tighten `lam_hi` below spectral radius (`22500209/10^7`) | **REJECTED** — `Collatz-Wielandt inequality violated at state 0` |
| `UB-2` | Non-positive eigenvector entry `v[42] = 0` | **REJECTED** — `Eigenvector entry must be strictly positive integer` |
| `UB-3` | Introduce $10^{-9}$ gap between Krawczyk boxes 5 and 6 | **REJECTED** — `Gap or mismatch between box 5 and box 6` |
| `UB-4` | Shift box 11 center `Ac` breaking endpoint overlap | **REJECTED** — `Endpoint overlap containment failed at box 11` |
| `UB-5` | Push `z0` past singularity (`0.171438`) | **REJECTED** — `Krawczyk strict interior containment failed at box 38` |
| `UB-6` | Claim fake tighter UB `131244/10000` (`13.1244`) | **REJECTED** — `lam_hi * mu_hi exceeds claimed_bound` |
| `LB-1` | Set `W_cap` below `W_bar` (`129276/10^7`) | **REJECTED** — `W_cap <= W_bar.hi (Markov family cannot have positive density)` |
| `LB-2` | Perturb dual `a` upward by $+10^{-4}$ on interval 5 | **REJECTED** — `Dual LP inequality violated at j=0` |
| `LB-3` | Negative dual multiplier `s0 = -1/1000 < 0` | **REJECTED** — `Dual multipliers s0, lam must be nonnegative` |
| `LB-4` | Delete interval 4 leaving gap in `[q_min, q_max]` | **REJECTED** — `Interval tiling/center mismatch at interval 4` |
| `LB-5` | Shift `r0_bracket` to `[380/1000, 385/1000]` | **REJECTED** — `r0_bracket does not strictly bracket sign change of KA - R` |
| `LB-6` | Claim fake uncertified LB `10.46` (`z0 = 10000/104600`) | **REJECTED** — `Dual LP inequality violated at j=0` |

### C11 Zero-Float Verifier (10/10 Rejected)
All 5 UB tampers (`UB-1`..`UB-5`) and 5 LB tampers (`LB-1`..`LB-5`) independently rejected with identical diagnostic checks.

---

## SHA-256 Checksums

```text
afc8c6539c302a2d890031319a3d83f41b87b4c4e16c842d8b1d1932f3f21613  cert_30a_ub.json
932fe75cee22010f2a478d5edfbe04a44d237d95b7a22b10984f7c2b2cc440e5  cert_30a_lb.json
e897371c89373dba7182ebcc217343f7d15096b9ee13d62748b0d677d733e6d4  verify_30a_exact.py
30eb6b3e0ee813edd587e5e0181d569868200f74953c5cef3f892197ae4a9e82  verify_30a_exact.c
195872cecf32611878f208450bbdb8549306dbfe27ae37be072bdd7f674ef736  StanleyWilf1324Core.lean
0492007bd96216ccef2f73dcc92f220a23e3d08b4b2f9d4336c8bf4e9b14ebc2  PROOF.md
ac48341aa5d11099d98f245b6fa0f2fc948da00b69f44a60ffec611eb0d40f46  paper.tex
```
