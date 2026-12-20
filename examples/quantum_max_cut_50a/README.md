# Exact Certified Lower Bound `C_50a >= 3129/5000 = 0.62580` for Quantum Max Cut (`50a`)

**Author:** Abdul Rahim Iqbal (`@abdulrahimiqbal`)  
**Target Constant:** `teorth/optimizationproblems` `50a` — Approximation Ratio for Quantum Max Cut ($C_{50a}$)  
**Breakthroughs Library Entry:** `verified-world-records/examples/quantum_max_cut_50a`

## Main Theorem

On all general graphs $G = (V, E)$, there is a polynomial-time quantum approximation algorithm achieving:

$$C_{50a} \;\ge\; \frac{3129}{5000} \;=\; \mathbf{0.62580} \;>\; \frac{5}{8}$$

- **Improvement over prior record:** Strictly improves `[Son2026-50a]` ($62573/100000 = 0.62573^*$) by **`+0.000070`** (`+7.0 \times 10^{-5}`; true curve infimum `0.625803448` at $s \approx -0.3373339$, margin `+3.45 \times 10^{-6}` above `3129/5000`).
- **Zero extra SDP assumptions:** Uses the exact same polynomial-time Level-2 Quantum Lasserre SDP inputs as `[Son2026-50a]` (star monogamy `[PT21, Eri50a2026b]` and degree-2 triangle positivity `[NW2026-50a]`) — **zero** `[BBKL26]` matching bound, **zero** odd-set polytopes, and **zero** Kikuchi hierarchy.

## Mathematical Innovations (`CITED` / `COMPUTED`)

Building on the oblate 3D Gaussian rounding + depth-1 commuting Pauli-rotation circuit framework of `[Eri50a2026b]`, `[TirC50a2026]`, `[NW2026-50a]`, and `[Son2026-50a]`, we introduce four structural strengthenings:

1. **Continuous Piecewise-Uniform Threshold Density on $(0, 1/2]$ (`COMPUTED`):**
   Instead of a discrete point-mass threshold schedule on $(0, 1/4]$ (which suffers a staircase left-limit drop at every threshold knot $z = z_{0,m}^-$), we draw the threshold $z_0$ from a finite mixture of continuous uniform bins $U \sim \mathrm{Uniform}[a_m, b_m]$ with $0 < a_m < b_m \le 1/2$, eliminating all discrete jump losses.
   - *Exact polynomial-time realizability:* On any finite graph $G = (V, E)$ with $m = |E|$ edges, the set $\{z_e : e \in E\} \cup \{1 - z_e : e \in E\} \cup \{(1 + 3 s_e)/4 : e \in E\}$ partitions $[a_m, b_m]$ into at most $3m + 1$ subintervals on each of which the active edge set $\{e : z_e > z_0\}$ is constant. Sampling a subinterval with its exact rational length $(t_{j+1} - t_j)/(b_m - a_m)$ (or deterministically picking the best of the $\le 3m + 1$ active edge sets) executes in exact polynomial time with zero continuous-number sampling.
2. **Star-Monogamy Zero-Decoherence Window on $(1/4, 1/2]$ (`PROVED` in Lean 4):**
   For any edge $(i, j)$ with $z = z_{ij} = \max(0, (-1 - 3 s_{ij})/2)$, star monogamy $\sum_{k \ne i} z_{ik} \le 1$ implies $z_{ik} \le 1 - z$ for every neighbor $k \ne j$. Consequently, whenever $1 - z \le z_0$ (which occurs on $z_0 \in (1/4, 1/2]$ when $z > 1/2$), **every** other neighbor $k \ne j$ has $z_{ik} \le z_0$ and hence $\theta_{ik} = 0$, giving $C_{i \setminus j} = C_{j \setminus i} = 1$ identically (zero star decoherence!).
   - For $U \sim \mathrm{Uniform}[a, b]$ in Region I ($s \le -1/3$), with $p_{\mathrm{act}} = \mathbb{P}(U < z)$, $p_{<1-z} = \mathbb{P}(U < 1-z)$, $p_{\mathrm{free}} = 1 - p_{<1-z} = \mathbb{P}(U \ge 1-z)$, $p_{\mathrm{both}} = \max(0, p_{\mathrm{act}} - p_{<1-z})$, and $p_{\mathrm{act\_only}} = p_{\mathrm{act}} - p_{\mathrm{both}}$, the exact expected energy lower bound is:
     $$E_{\mathrm{I}}(s) \ge \frac{1}{2}\Big(1 + \big(p_{\mathrm{free}} + (1 - p_{\mathrm{free}})e^{-2\lambda(1-z)}\big) f_0(-s) + \big(p_{\mathrm{both}} + p_{\mathrm{act\_only}} e^{-\lambda(1-z)}\big)\sqrt{1 - e^{-2\lambda z}}\sin(2\phi)\big(f_\theta(-s) + f_\phi(-s)\big)\Big).$$
   - In Region II ($s \in (-1/3, 0]$) and Region III ($s \in (0, 1/3]$), degree-2 triangle positivity $s_{ij} + s_{ik} + s_{jk} \ge -1$ (proved via $D = 3I + T_{12} + T_{13} + T_{23}$ satisfying $D^* = D$ and $D^2 = 6D$) implies $4 z_0 < 2(z_{ik} + z_{jk}) \le 1 + 3 s_{ij}$ for any common active neighbor $k$, so the $YY$-vulnerable probability is exactly $p_{\mathrm{yy}}(s) = \mathbb{P}(U < (1 + 3s)/4)$.
3. **Coupled Multi-$(\kappa, \phi, \lambda)$ Pythagorean-Frame Mixture (`COMPUTED`):**
   Because $\sin(2\phi)$ is stationary at $\phi = \pi/4$ (second-order $O(\delta^2)$ cost in Region I) while the Region-II $YY$ term $-\sin^2\phi\, f_\theta(-s) + \cos^2\phi\, f_\phi(-s)$ responds linearly ($O(\delta)$ gain) to decreasing $\phi < \pi/4$, pairing bulk components at $(\kappa = 17/25, (4059, 4060, 5741), \lambda \in \{61/1000, 62/1000, 63/1000, 70/1000\})$ with small-threshold components at $(\kappa \in \{7/10, 3/4\}, (20, 21, 29) \text{ and } (48, 55, 73), \lambda \in \{56/1000, 58/1000\})$ lifts the worst-case approximation ratio decisively past `0.62580`.
4. **Zero-Matching Automatic Bell-Singlet Swap (`PROVED` in Lean 4):**
   With tiny mixture weight ($w = 1861/10^7$), let $M = \{e \in E : z_e > 1/2\}$. By star monogamy, no vertex can be incident to two edges in $M$ ($z_1 > 1/2 \land z_2 > 1/2 \implies z_1 + z_2 > 1$, contradiction), so $M$ is **automatically** a vertex-disjoint matching with zero matching algorithm. Placing every matched edge $(i, j) \in M$ in the Bell singlet $|\psi^-\rangle$ and every unmatched vertex in the maximally mixed state $I/2$ (independent uniform computational-basis state) achieves exact energy $2$ on every edge with $z > 1/2$ ($s < -2/3$) and exact energy $1/2$ on every edge with $z \le 1/2$ ($s \in [-2/3, 1/3]$).

## Directory Contents & Verification Scope

| File | Role |
|---|---|
| [`cert_50a_062580.json`](./cert_50a_062580.json) | Exact rational 33-component certificate (`claimed_lb = [3129, 5000]`, `weight_den = 10000000`, `k_max = 36`, `r_wallis = 72`, 3 kappas `{3/4, 7/10, 17/25}`, 3 exact Pythagorean frames `{(20,21,29), (48,55,73), (4059,4060,5741)}`, plus automatic `z > 1/2` singlet swap) |
| [`c50a_verify_exact.py`](./c50a_verify_exact.py) | Standalone AST-audited **zero-float** pure Python 3 stdlib verifier (`int` + `Fraction` only, `0` float literals/calls/numeric imports): checks exact `8x8` $\mathbb{Z}[i]$ $D^* = D$ and $D^2 = 6D$, exact Machin $\pi$, exact `K_max = 36, R_wallis = 72` Mehler–Hermite + Parseval tail, gap-free rational interval cover of `[-1, 1/3]` (`8,727` leaves: `R1a=4,080, R1b=3,857, R2=785, R3=5`, min margin `>= 1.24e-10`), and `8/8` planted-error negative controls |
| [`c50a_verify_c99.c`](./c50a_verify_c99.c) | Independent zero-dependency ISO C99 verifier (`-Wall -Wextra -Werror`, passes both `-O3` and `-fsanitize=address,undefined`): exact `8x8` $\mathbb{Z}[i]$ $D^2 = 6D$, exact `768-bit` (`320` fractional bits) fixed-point interval Machin $\pi$ and Mehler–Hermite projections, outward-rounded IEEE-754 interval cover (`8,727` leaves, min margin `+1.241e-10`), and `8/8` planted-error negative controls |
| [`C50aContinuousQMC.lean`](./C50aContinuousQMC.lean) | Standalone Pure-`Init` Lean 4 formalization (`lean -DwarningAsError=true`, zero Mathlib, zero `sorry`, zero `native_decide`, standard/zero axioms only): formally proves `pauli_D_hermitian`, `pauli_D_sq_eq_6D`, `triangle_yy_exclusion`, `auto_matching_disjoint`, `zero_decoherence_window`, `pythagorean_frames_exact`, `bound_beats_prior_record` (`3129/5000 > 62573/100000 > 5/8`), `weights_all_positive`, `weights_sum_exact`, and `all_component_params_valid` |
| [`SHA256SUMS.txt`](./SHA256SUMS.txt) | SHA-256 checksums for every file in this bundle |

*Scope disclosure:* As in `[Son2026-50a]`, the Level-2 Lasserre star monogamy (`[PT21, Eri50a2026b]`) and `[Eri50a2026b]` Lemma 4.1 / Theorem 3.1 correlation formulas are cited inputs; the Lean 4 file formalizes the exact algebraic, structural, and certificate-validity core (not the Mehler–Hermite series or interval sweep, which are independently certified by both `c50a_verify_exact.py` and `c50a_verify_c99.c`).

## Quick Independent Replay (~60 seconds total)

```bash
sha256sum -c SHA256SUMS.txt

# 1. Pure-stdlib AST-audited zero-float Python verifier + 8/8 negative controls
python3 -B -O -I -S c50a_verify_exact.py --cert cert_50a_062580.json --neg-controls

# 2. Independent ISO C99 verifier (-O3 and ASan/UBSan) + 8/8 negative controls
cc -O3 -std=c99 -Wall -Wextra -Werror c50a_verify_c99.c -lm -o c50a_verify_c99
./c50a_verify_c99 --cert cert_50a_062580.json --neg-controls

cc -O1 -g -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined c50a_verify_c99.c -lm -o c50a_verify_c99_asan
./c50a_verify_c99_asan --cert cert_50a_062580.json --neg-controls

# 3. Standalone Pure-Init Lean 4 proof (zero Mathlib, zero sorry, zero native_decide)
lean -DwarningAsError=true C50aContinuousQMC.lean
```

## Credits & Attribution

Prepared with AI assistance under Abdul Rahim Iqbal's direction, mathematical audit, and independent triple verification. Builds directly on `[Eri50a2026b]` (oblate 3D Gaussian rounding, Lemma 4.1, Theorem 3.1), `[TirC50a2026]` (zero-float adaptive rational verifier structure), `[NW2026-50a]` (degree-2 triangle positivity $D^2 = 6D$), `[Son2026-50a]` (randomized threshold scheduling), and `[PT21]` (Level-2 Lasserre star monogamy).
