# Average Edit Distance Upper Bound: $C_{91} \le 0.2993752$

**Result:** Unconditional computer-assisted upper bound
$$C_{91} \;\le\; \frac{11{,}975{,}008}{40{,}000{,}000} \;=\; \frac{1{,}496{,}876}{5{,}000{,}000} \;=\; 0.2993752,$$
improving both Matthieu Rosenfeld's 2024 published record $0.315514$ (`[R2024]`, Lueker horizon $h=17$, $8.59 \times 10^9$ states) and Will Kirschenman's 6 Dec 2026 record $0.2995553^*$ (`[Kir2026]`, width-$9$ 1-step `strict_lex` L-frontier, $2.43 \times 10^9$ states).

Computed via 64-bit GPU BFS, fused transition-graph construction, and exact zero-float `int64` supermartingale certification (`91.55s` on an A100 80GB GPU for the final 3.01-billion-state $W=9$ certification).

## Core Algorithmic Idea: Recentered L-Boundary DP with Simultaneous Diagonal Steps

At moving corner $(i, j)$ ($i, j \ge W$), maintain an upper-bound DP frontier on the $2W + 1$ L-boundary cells $(i, j - W), \dots, (i, j), \dots, (i - W, j)$ recentered by subtracting $D(i, j)$, encoded as 1-Lipschitz difference trits $d_b[0..W-1], d_r[0..W-1]$ together with the $W$ most recent bits $x_b, y_b$ of $X$ and $Y$ ($6W$ bits total, $54$ bits at $W = 9$), quotiented $4\times$ by Klein-4 symmetry (stream swap $X \leftrightarrow Y$ and simultaneous bitwise complement).

Unlike 1-step policies (which always discard one outer arm endpoint $d_b[0]$ or $d_r[0]$ on ties), our mixed 1-step/2-step policies use a **simultaneous diagonal transition** `adv_XY`: $(i, j) \to (i+1, j+1)$, reading one fresh bit from both streams and computing both new arms plus the diagonal corner $\min(D(i,j)+\mathbf{1}_{x\neq y},\, D(i+1,j)+1,\, D(i,j+1)+1)$ before shifting off both endpoints.

We study two clean deterministic policies:
- **`end_or_XY`**: advance $X$ if $d_b[0] < d_r[0]$, advance $Y$ if $d_b[0] > d_r[0]$, and take the simultaneous diagonal step `adv_XY` whenever $d_b[0] = d_r[0]$.
- **`end_sum_T` (compact diagonal policy, $T = 4$ at $W = 9$)**: advance $X$ if $d_b[0] < d_r[0]$, advance $Y$ if $d_b[0] > d_r[0]$; on endpoint ties $d_b[0] = d_r[0]$, take `adv_XY` whenever $\bigl|\sum_{k=0}^{W-1} d_b[k] - \sum_{k=0}^{W-1} d_r[k]\bigr| \le T$, and otherwise advance the stream with smaller arm sum $\sum_k d[k]$.

## Summary of Certified Results (100% Zero-Float `int64` Certificates)

| Width $W$ | Policy | Canonical States $N$ | 1-Step $N_1$ | 2-Step $N_2$ | State Checksum (`sum mod 10^9+7`) | Exact Rational Bound $M_4 / (4S)$ | Decimal | Hardware & Time |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| 4 | `end_sum_T4` | 17,751 | 11,229 | 6,522 | `164573000` | `12480156 / 40000000` | `0.3120039000` | C99 CPU (`0.07s`) |
| 4 | `end_or_XY` | 18,360 | 10,654 | 7,706 | `252683393` | `1246394672 / 4000000000` | `0.3115986680` | C99 CPU (`0.06s`) |
| 5 | `end_sum_T4` | 209,388 | 145,462 | 63,926 | `783822706` | `12316092 / 40000000` | `0.3079023000` | C99 CPU (`1.49s`) |
| 5 | `end_or_XY` | 237,045 | 136,550 | 100,495 | `400702596` | `1228989888 / 4000000000` | `0.3072474720` | C99 CPU (`3.31s`) |
| 6 | `end_or_XY` | 2,882,658 | 1,646,449 | 1,236,209 | `495762838` | `1216813568 / 4000000000` | `0.3042033920` | L4 (`10.42s`) & C99 CPU |
| 7 | `end_sum_T3` | 25,585,572 | 21,473,750 | 4,111,822 | `750455519` | `12109112 / 40000000` | `0.3027278000` | L4 (`17.87s`) |
| 7 | `end_or_XY` | 33,184,643 | 18,816,172 | 14,368,471 | — | `1207844832 / 4000000000` | `0.3019612080` | L4 (`19.36s`) |
| 8 | `end_or_XY` | 364,012,911 | 205,144,738 | 158,868,173 | `646063476` | `1200955908 / 4000000000` | `0.3002389770` | A100 80GB (`42.95s`) |
| **9** | **`end_sum_T4`** | **3,009,579,174** | **2,589,658,154** | **419,921,020** | **`92311063`** | **`11975008 / 40000000`** | **`0.2993752000`** | **A100 80GB (`91.55s`)** |

For the $W=9$, `end_sum_T4` certificate:
- Scale $S = 10^7$, denominator $4S = 40{,}000{,}000$, exact integer potential $V_{\text{int}} \in [-7{,}415{,}181,\; 75{,}285{,}072]$.
- Exact `int64` supermartingale range: $\min_s \mathrm{rhs}_4(s) / (4S) = 11{,}974{,}692 / 40{,}000{,}000 = 0.2993673$, $\max_s \mathrm{rhs}_4(s) / (4S) = 11{,}975{,}008 / 40{,}000{,}000 = 0.2993752$.
- Zero violations at $M_4 = 11{,}975{,}008$; explicit negative control confirms $4$ states violate $M_4 - 1 = 11{,}975{,}007$.

## Formal Verification & Independent Zero-Float Replay

1. **Standalone Pure Lean 4.36.0 Universal Bridges (`C91SupermartingaleBridge.lean`):**
   Zero Mathlib dependencies, zero `sorry`, zero warnings, constructive axioms `[propext, Quot.sound]` only:
   - `rowUpdate_sound`, `diagCorner_sound`, `base_case_sound`: universal soundness of the 1-step (`adv_X`, `adv_Y`) and 2-step (`adv_XY`) L-boundary upper-bound DP recurrences for every width $W$.
   - `editDist_symm`, `editDist_comp`: Klein-4 stream-swap and bitwise-complement invariance of Levenshtein edit distance.
   - `supermartingale_exact_bound`: exact integer telescoping theorem showing that for any finite-state mixed 1-step/2-step online machine satisfying the exact `int64` inequalities with bounded integer potential $V \ge V_{\min}$, every total-bit horizon $T \ge 0$ satisfies $8 S \cdot 2^T \mathbb{E}[D_T] \le 2^T (M_4 T + 8(V(s_0) - V_{\min}))$.
   - The final equal-length bridge $\mathbb{E}[|i_T - j_T|] = O(\sqrt{T}) \implies C_{91} \le 2 \limsup_{T \to \infty} \mathbb{E}[D_T]/T \le M_4 / (4S)$ follows from swap-symmetry of the policy and bounded-step martingale concentration (proved in prose, as in `[L2009]`, `[R2024]`, `[Kir2026]`).

   ```bash
   lean C91SupermartingaleBridge.lean
   # Exit code 0, zero warnings; all 5 theorems depend only on [propext, Quot.sound].
   ```

2. **Independent Standalone C99 Zero-Float Verifier (`verify_c91.c`):**
   Zero Python/PyTorch/Triton/GPU dependencies. Includes a Wagner–Fischer exact DP soundness test across all $2W+1$ arm cells, independent open-addressing hash-table BFS, graph-closure check, `int64_t` supermartingale certification, and negative control (`M4 - 1` fails):
   ```bash
   cc -O3 -std=c99 verify_c91.c -lm -o verify_c91
   ./verify_c91 4 4     # 0.07s -> 17,751 states, C_91 <= 12480156 / 40000000 = 0.3120039
   ./verify_c91 5 4     # 1.49s -> 209,388 states, C_91 <= 12316092 / 40000000 = 0.3079023
   ./verify_c91 4       # 0.06s -> 18,360 states, C_91 <= 1246394672 / 4000000000 = 0.3115986680
   ```

## Author & Attribution

- **Author:** Rahim Iqbal (`@abdulrahimiqbal`)
- **AI Assistance:** Algorithmic search, GPU solvers, C99 verifier, and Lean 4.36.0 universal bridge formalization were prepared with AI assistance and independently reviewed and verified by Rahim Iqbal.
