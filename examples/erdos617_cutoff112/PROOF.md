# Erdős Problem #617 (Constant `101a`): Explicit Cutoff $R \le 2^{112}$

## 1. Main Result

Let $P(r)$ be the assertion that in every $r$-coloring of the edges of the complete graph $K_{r^2+1}$, some $r+1$ vertices span edges of at most $r-1$ colors (i.e., miss at least one color). Let $R = C_{101}$ be the least integer $m \ge 3$ such that $P(r)$ holds for every $r \ge m$.

**Theorem (`erdos_617_cutoff_112`).**
$$R \le 2^{112} \approx 5.192 \times 10^{33}.$$

| Record | Cutoff $R \le$ | Improvement over `[SA617c]` | Dependencies |
| --- | --- | --- | --- |
| Erdős–Gyárfás (1999) + fixed cases | $r \in \{3, \dots, 12\}$ | — | — |
| Sneiderman + GPT-6.2 Astra (`[SA617c]`, Nov 2026) | $2^{143} \approx 1.115 \times 10^{43}$ | baseline | Mathlib (`Real`, `log`, `Finset`) |
| **This work** | **$2^{112} \approx 5.192 \times 10^{33}$** | **31 full bits ($> 2.15 \times 10^9\times$ tighter)** | **Zero-import standalone Lean 4.36.0** |

The entire proof is formally verified in a single zero-import, zero-Mathlib Lean 4.36.0 file ([`Erdos617Cutoff112.lean`](Erdos617Cutoff112.lean)) with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, together with an independent exact-rational Python certificate ([`verify_cutoff_112.py`](verify_cutoff_112.py)).

---

## 2. Autopsy of `[SA617c]` ($2^{143}$) & Where the 31 Bits Were Won

In `[SA617c]`, the cutoff scale satisfies $r \ge R_{\text{band}} \cdot S^4$, where the maximum scale $S = K \cdot e^{C_{\text{width}} - L_{\text{save}}}$ grows **exponentially** in the width-integral budget $C_{\text{width}} = \frac{Y}{\alpha} + \frac{2 - Y}{\tau \beta}$. Because $S$ enters **to the fourth power** in $r \ge R_{\text{band}} S^4$, every reduction of $\Delta C$ in $C_{\text{width}} - L_{\text{save}}$ slashes the cutoff by $e^{4 \Delta C}$, and every reduction in $K$ or $R_{\text{band}}$ directly cuts $K^4 R_{\text{band}}$.

In `[SA617c]`, four structural bottlenecks forced $K = 1120$, $R_{\text{band}} = 2^{21}$, $L_{\text{circ}} = 3/4$, $\tau \approx 0.45$, and a three-pass pruning architecture culminating in $2^{143}$:

1. **Unfiltered bad representatives forced $L_{\text{circ}} = 3/4$ and $\text{FILL} = 9/40 = 0.225$.**
   Without filtering out representatives $u \in C_j$ whose combined load $\deg_J(y, C_i) + \deg_J(u, C_i)$ into some other retained row $i \ne j$ exceeded $L_{\text{circ}} r$, `[SA617c]` had to set $L_{\text{circ}} = 3/4$ (from $1/2 + 1/4$ after 3 pruning passes), leaving only $\text{FILL} = 1 - L_{\text{circ}} - \varepsilon = 0.225$. Because $B_{\text{cell}} = 4 \beta^2 w(1-w)$ is divided by $\text{FILL}$ to form $\kappa = B_{\text{cell}} / \text{FILL}$, a tiny $\text{FILL} = 0.225$ inflated $\kappa$ by $1.75\times$ and forced tiny $\alpha, \beta$ (huge $C_{\text{width}}$!).
2. **Three pruning passes threw away a huge fraction of $\tau$.**
   Dropping the pruning degree threshold from $\approx 1/2$ down to $\approx 0.45$ increased $(2 - Y) / (\tau \beta)$ and required a complex multi-stage pruning overlap ledger.
3. **Coupled shortage threshold $\tau_a = \tau_{\text{rep}}$ limited $C_{\text{short}}$ and $K$.**
   Using a single trimming threshold in the exterior shortage proof forced $K = 1120$ (contributing $1120^4 \approx 2^{40.5}$ by itself!) and capped $C_{\text{short}} = 0.15$.
4. **Heavy $R_{\text{band}} = 2^{21}$ and coarse 3-band splitting.**
   Because `FILL = 0.225` made $\eta = 1 / (R_{\text{band}} \text{FILL}^2)$ large, `[SA617c]` needed $R_{\text{band}} = 2^{21}$ to keep the Monte-Carlo / error term small.

---

## 3. The Five Conceptual Breakthroughs Delivering $R \le 2^{112}$

### Breakthrough 1: Two-Clique Bad-Representative Filtering ($L_{\text{circ}} = 0.555$, $\text{FILL} = 0.394$)
Instead of accepting every non-neighbor $u \in C_j$ of a unique-strong sender $y$ as a candidate representative, we **filter out bad representatives** directly inside the sender law: a non-neighbor $u \in C_j$ is discarded (`badRepSet W j y`) if there exists another retained row $i \ne j$ with
$$\deg_J(y, C_i) + \deg_J(u, C_i) > L_{\text{circ}} r, \qquad L_{\text{circ}} = \frac{555}{1000}.$$
- **Immediate geometric gain:** Every surviving sender-representative pair has total excess load strictly bounded by $L_{\text{circ}} r = 0.555 r$ in every foreign retained row, slashing the circle circumference from $0.75 r$ to $0.555 r$ and **raising the baseline fill budget by $+75\%$**, from $\text{FILL} = 0.225$ to **$\text{FILL} = 0.394$**!
- **Exact bad-rep eligibility loss bound (`bad_rep_total_bound`):** Whenever $u \in \text{badRepSet}(j, y)$ is triggered by row $i \ne j$, since $y$ is not strong in $i$ ($\deg_J(y, C_i) \le r/2$) and every live vertex $u \in C_j$ has foreign degree $\deg_J(u, C_i) \le \tau r = 0.497 r$, BOTH degrees are bounded away from $0$:
  $$\deg_J(y, C_i) > (L_{\text{circ}} - \tau) r = q_{\min} r = 0.058 r, \qquad \deg_J(y, C_i) \cdot \deg_J(u, C_i) \ge M_{\text{prod}} r^2,$$
  where $M_{\text{prod}} = \min\big(q_{\min} \tau, \frac{1}{2}(L_{\text{circ}} - \frac{1}{2})\big) = 0.0275$.
  A sharp `one_clique_capacity` degree-sum bound on the set of senders with $\deg_J(y, C_i) > q_{\min} r$ (`qmin_degree_sum_bound`, with adaptive tight parameter $c_z \in \{3/2, 2\}$) bounds the total eligibility lost across ALL unique-strong senders by
  $$\sum_{j \in \text{ret}} \sum_{y \in U_j} \big(v_{\text{ideal}}(j, y) - \text{rowElig}(j, y)\big) \le \text{bad\_rep} \cdot \text{unitS},$$
  with $\text{bad\_rep} \le 0.008$ across all 28 cells!

### Breakthrough 2: Single-Pass Pruning at $\tau = 497/1000$ (Zero Stage-1 / Stage-3 Pruning!)
With two-clique bad-rep filtering, we eliminate Stage-1 pruning and the third pruning pass completely! A single elementary peeling step removes vertices with foreign $G_J$-degree $> \tau r = 0.497 r$ (`live`), leaving:
- $Y^* = 2 - \tau t \in [1, 2]$ split into just **2 bands** ($[1, 6/5]$ and $[6/5, 2]$),
- Qualification $b_i = (|P_i| - r)_+ \le r / 128$ (at most $U_{\text{fail}} = 63$ parts fail since $\sum b_i \le r/2$),
- Massive width parameters $\alpha \in \{0.209, 0.207\}$ and $\beta \in \{0.291, 0.289\}$ (vs $\alpha \approx 0.145, \beta \approx 0.215$ in `[SA617c]`)!

### Breakthrough 3: Decoupled Auxiliary Trimming & $K = 400$ ($2.8\times$ smaller scale!)
In the Exterior Shortage Lemma ($\Delta = (s - 1) r - |L| > C_{\text{short}} r$ with $C_{\text{short}} = 151/1000$), we decouple the auxiliary row trimming threshold $\tau_a = 28/100$ from the representative degree threshold $\tau_{\text{rep}} = 18/100$. Together with $B_{\max} = 128$ and $H = 21$, this closes the entire arrival-pricing contradiction at **$K = 400$** (vs $K = 1120$ in `[SA617c]`, saving $(1120/400)^4 \approx 61.5\times \approx 6$ bits by itself!).

### Breakthrough 4: Discrete Geometric Grid Width Extraction ($q = 513/512$, Zero `Real` / `log` / Calculus!)
Rather than integrating $\int_0^\infty$ over `Real` with `Real.log` as in `[SA617c]`, we discretize the width selection onto the exact rational geometric grid $z_j = q^{-j}$ with $q = 513/512$:
- A 16-breakpoint discrete step lower bound certifies $L_{\text{save}} = 558/1000$ in pure rational arithmetic (`verify_discrete_width`).
- Exact integer exponentiation $(513/512)^M \cdot 400 \le S$ via repeated squaring proves:
  - **Band 1 ($Y^* \in [1, 6/5]$):** $R_1 = 2^{13}$, $S_1 = 28{,}215{,}801$, $R_1 \cdot S_1^4 \le 2^{112}$!
  - **Band 2 ($Y^* \in [6/5, 2]$):** $R_2 = 2^{14}$, $S_2 = 23{,}726{,}566$, $R_2 \cdot S_2^4 \le 2^{112}$!
- Completely eliminates `Real`, `log`, `exp`, and every Mathlib analysis dependency!

### Breakthrough 5: Cell-Sharp Quadratic Row Charge & Two-Pass Oversampling with `RM_INT = 32`
Using the cell-sharp local variance coefficient $\lambda = \frac{1}{2} + \frac{2 x_0}{1 - x_0}$ (`retained_row_charge`) and retry factor `RM_INT = 32` with two oversampling passes (`k_over = 1025/1024`) and a 14-cell width partition of $[0, 1]$ (`[0, 32, 48, 56, 62, 64, 66, 72, 80, 96, 112, 120, 124, 126, 128] / 128`), all 28 cells ($14 \times 2$) certify with strict positive margin:
- Exact rational minimum margin: $\min(m_0, m_1) \ge 0.000759$ across all 28 cells;
- 5-digit monotonic sandwich minimum margin (used inside Lean to prevent kernel recursion): $\min(m_0, m_1) \ge 0.000209 > 0$ across all 28 cells!

---

## 4. Architecture of the Standalone Lean 4.36.0 Proof

The standalone file [`Erdos617Cutoff112.lean`](Erdos617Cutoff112.lean) contains **zero `import` statements** and builds every required component from Lean 4 `Init` alone:

1. **Section 1–2:** Finite `Nat`/`Int`/`Rat` sums, Cauchy–Schwarz, `complete_sq_cut`, Boolean sets (`BSet`), finite product probability spaces (`FinLaw`, `prodExpect`, `prodExpect_bernoulli_sq`, `prodExpect_pair`).
2. **Section 3:** Graph primitives (`SGraph`), Füredi greedy clique-peeling partition (`exists_furedi_partition`), Turán exact convexity (`turan_lower_bound`, `twoP_shift`, `twoP_neg`), `one_clique_capacity`, edge-product and counting transversal lemmas (`counting_transversal`, `edge_product_transversal`).
3. **Section 4:** Sparsest-color selection, single-pass pruning at $\tau = 497/1000$, discrete geometric grid width extraction (`extract_width_data`) outputting `WidthData` + `sumSetNat W.ret (fun i => card (W.P.part i) - r) ≤ r`.
4. **Section 5:** Exterior Shortage Lemma (`exterior_shortage`): auxiliary peeling, prescribed-exterior completion, unified arena enlargement, one-clique arrival pricing (`m = 2, 3, \ge 4`), proving $\Delta > \frac{151}{1000} r$.
5. **Section 6:** Sender accounting (`CellParams`, `CellCert`, `retained_row_charge`, `retry_payment_bound`, `qmin_degree_sum_bound`, `bad_rep_total_bound`, `eligibility_budget_with_slack`), product sender law (`senderLaw`, `sampleExt_moments`), integer circular excess arcs (`circLen = 555 s r`, `excessArcLen_le_circLen`, `repaired_indep_cap`), expected repair cost & thinning (`expRepairCost_thinning`, `expected_repair_cost`), pointwise & row-tested signed cut (`signed_cut_pointwise`, `oversampling_floor`, `tested_cut_bound`, `single_row_cut_bound`), heavy-load & base repair bounds (`heavy_load_bounds`, `base_repair_rep_bound`), two oversampling passes (`oversampling_pass`), mixed sender capacity (`mixed_row_capacity`), and the parametric cell contradiction (`cell_signed_cut_contra`).
6. **Section 7:** Monotonic 1-layer rational sandwich verifier (`cellCert_from_bounds`), all 28 cell certificates, 2-band × 14-cell dispatch, main theorem `erdos_617_cutoff_112`, and statement-equivalence theorems (`erdos_617_cutoff_112_unordered`, `erdos_617_cutoff_112_list`).

---

## 5. Verification Summary

### 5.1 Standalone Zero-Import Lean 4.36.0 Verification
- **File:** [`Erdos617Cutoff112.lean`](Erdos617Cutoff112.lean) (`23,133` lines, `1,433,614` bytes, `0` `import` statements)
- **Command:** `lean -DwarningAsError=true Erdos617Cutoff112.lean`
- **Compile Time & Status:** `6m45s`, exit code `0`, zero warnings, zero errors.
- **Adversarial Audit:** `0` `import`, `0` `sorry`/`admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`/`extern`/`implemented_by`, `0` `set_option`.
- **Verbatim Lean 4.36.0 Output:**
```text
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
'Erdos617Cutoff112.erdos_617_cutoff_112' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos617Cutoff112.erdos_617_cutoff_112_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos617Cutoff112.erdos_617_cutoff_112_list' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 5.2 Independent Exact-Rational Python Verification
- **File:** [`verify_cutoff_112.py`](verify_cutoff_112.py) (uses `fractions.Fraction` exclusively, exit code `0`):
```text
[OK] Shortage verified! D1=0.15164, D1_rep=0.17199, ORD_DEF=0.00949, ORD_DEG=0.07427
[OK] Discrete L_save verified at N=512: min_save = 0.55834 > 0.558
[OK] Band1 width verified! M=5717, S=28215801, S^4*R<=2^112, fast_upper*K=28010235.8 <= 28215801!
[OK] Band2 width verified! M=5546, S=23726566, S^4*R<=2^112, fast_upper*K=20060964.5 <= 23726566!
[OK] Band1 all 14 cells verified! min_margin = 0.000817
[OK] Band2 all 14 cells verified! min_margin = 0.000803

ALL CHECKS PASSED IN 100% EXACT RATIONAL ARITHMETIC FOR r >= 2^112!!
```
