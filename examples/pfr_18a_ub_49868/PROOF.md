# New World-Record Upper Bound for Constant `18a` (Marton's Conjecture / Polynomial Freiman–Ruzsa over $\mathbb{F}_2^n$)

## 1. Main Theorem

**Theorem (Polynomial Freiman–Ruzsa Covering Exponent $C_{18}$).**
Let $G = \mathbb{F}_2^n$ and let $A \subseteq G$ be a nonempty finite subset with $|A + A| \le K |A|$. Then $A$ can be covered by at most $2 K^{C_{18}}$ translates of a single subspace $V \le G$ of size $|V| \le |A|$, with:
$$c_{\mathrm{KL}} \le \frac{3{,}986{,}800{,}651}{1{,}000{,}000{,}000} = 3.986800651, \qquad C_{18} = 1 + c_{\mathrm{KL}} \le \frac{4{,}986{,}800{,}651}{1{,}000{,}000{,}000} = 4.986800651^*.$$

More generally, for every finitely supported probability distribution $P$ on any finite binary vector space $G$,
$$\mathcal{K}(P) := \min_{V \le G}\Big[\log_2 |V| - H(P) - 2\log_2 \max_{t \in G} P(t + V)\Big] \le \frac{3{,}986{,}800{,}651}{1{,}000{,}000{,}000}\, d(P, P),$$
where $d(P, Q) = H(P + Q) - \frac{1}{2}[H(P) + H(Q)]$ is the entropic Ruzsa distance in bits.

### Record Progression for Constant `18a` ($C_{18}$)

| Reference | Upper Bound on $C_{18}$ | Exact Rational | Margin Below $5$ | Gain vs. Prior |
|---|---:|---|---:|---:|
| `[GGMT25]` (Gowers–Green–Manners–Tao) | $11$ | $11$ | — | — |
| `[Lia24]` (Liao) | $9$ | $9$ | — | $-2.000$ |
| `[SY26]` (Song–Yue) | $5.286816985^*$ | $1057363397 / 200000000$ | — | $-3.713$ |
| `[U2026]` (Ali Uyar, Round 5) | $4.998086352^*$ | $312380397 / 62500000$ | $0.001913648$ | $-0.288731$ |
| **This work (exact rational certificate)** | **$4.986800651^*$** | **$4986800651 / 1000000000$** | **$0.013199349$** | **$-0.011285701$** |

- **Improvement over `[U2026]`:** $-0.011285701$ (nearly **$6.90\times$** `[U2026]`'s margin below $5$).
- Combined with the merged world-record lower bound $C_{18} \ge 2^*$ (`[Iqb2026b]`, PR #616), this establishes $2^* \le C_{18} \le 4.986800651^*$.
- Exact unrounded certificate values:
  - $c_{\mathrm{KL}} = 3.986800650446859\ldots$ (787-digit exact rational in `c18a_cert.json`, strictly $< 3986800651/1000000000$).
  - $C_{18} = 4.986800650446859\ldots$ (strictly $< 4986800651/1000000000$).

---

## 2. Proof Architecture (Zero Common Bootstrap, Zero `general`, Zero `klplus`)

Our certificate is strictly simpler and cleaner than `[U2026]`'s 182-identity multi-stage architecture:
- **100% native `[U2026]` `r5_cert.py` row semantics ONLY** (maximum bit width across all active rows is $77 < 256$; verified independently by both our standalone verifier and `[U2026]`'s original `Diagram` class).
- **Zero `common` bootstrap** (`outer`, `genboot`, `branch0..47` are completely eliminated — the universal KL descent starts directly from elementary initialization $b_0 = 16$).
- **Zero `general` rows** in any `klbranch` or `klstep` identity.
- **Zero `klplus` (uniform-only) rows** anywhere — every identity holds universally for arbitrary probability laws $P$.
- **Zero infinitesimal limits** (`tmix` is NOT used; every `klself_mix` row uses an explicit finite rational weight $p \in [1/512, 3/4]$).

### Step-by-Step Logical Chain

1. **Elementary Initialization ($b_0 = 16$ and cyclic $(16, 16)$):**
   For any admissible translation-invariant penalty $\tau$ satisfying $|\tau(P \mid D) - \tau(P)| \le \frac{1}{2} I(P:D)$ (in particular $\tau_P(Q) = J_P(Q) + \frac{1}{2}[H(Q) - H(P)]$ where $J_P(Q) = \inf_T D_{\mathrm{KL}}(Q \| P * T)$), minimizing $d(X,Y) + \frac{1}{16}[\tau(X) + \tau(Y)]$ over pairs yields $k \le i + 2j + \frac{4}{16} k \le \frac{14}{16} k$ (`C18aPFRUpper.elementary_init_contraction`), forcing $k = 0$ and proving both $\mathcal{K}(P) \le 16\, d(P, P)$ and the initial cyclic bound $(16, 16)$ on every finite binary vector space.

2. **Zero-Trimming Ensemble Transfer (8-Line Joint-Convexity Proof):**
   Suppose $\mathcal{K}(P) \le b\, d(P, P)$ holds universally across all finite binary vector spaces $G$ and laws $P$. For any finite rational-weight ensemble $\mathcal{F} = (p_i, F_i)$ with common denominator $m$, choose a periodic index word $(i_1, \dots, i_m)$ with frequencies $p_i$, let $S \sim \mathrm{Unif}(\{0, \dots, m-1\})$, and define $Z$ on $G^N$ by $Z \mid (S=s) \sim \bigotimes_{k=1}^N F_{i_{k+s}}$. For any comparison shifts $T_i$ with $D_{\mathrm{KL}}(F_i \| P * T_i) \le J_P(F_i) + \varepsilon$, set
   $$R = \frac{1}{m}\sum_{s=0}^{m-1} \bigotimes_{k=1}^N (P * T_{i_{k+s}}) = P^{\otimes N} * \left(\frac{1}{m}\sum_{s=0}^{m-1} \bigotimes_{k=1}^N T_{i_{k+s}}\right).$$
   By joint convexity and tensorization of $D_{\mathrm{KL}}$ (with **no trimming** needed):
   $$J_{P^{\otimes N}}(Z) \le D_{\mathrm{KL}}(Z \| R) \le \frac{1}{m}\sum_{s=0}^{m-1}\sum_{k=1}^N D_{\mathrm{KL}}(F_{i_{k+s}} \| P * T_{i_{k+s}}) = N\sum_i p_i D_{\mathrm{KL}}(F_i \| P * T_i) \le N(\mathbb{E}_i J_P(F_i) + \varepsilon).$$
   Combining $N h_{\mathcal{F}} \le H(Z) \le N h_{\mathcal{F}} + \log_2 m$ and $d(Z, Z) \le N D(\mathcal{F}, \mathcal{F}) + 2\log_2 m$ with $\mathcal{K}(P^{\otimes N}) = N \mathcal{K}(P)$, dividing by $N \to \infty$ and letting $\varepsilon \to 0^+$ yields $\mathcal{K}(P) \le 2\tau_P(\mathcal{F}) + b\, D(\mathcal{F}, \mathcal{F})$. (The exact same 8-line argument with two independent shifts $(S_1, S_2)$ also transfers general pair bounds $\mathcal{K}(P) \le \tau_P(\mathcal{F}) + \tau_P(\mathcal{G}) + g\, D(\mathcal{F}, \mathcal{G})$ without trimming.)

3. **KL Cyclic Bootstrap at $B = 1993/500 = 3.986$ (`klbranch0..111`):**
   At trial diagonal cap $B = 1993/500$ and 112 exact rational cyclic directions $\{(a_j, b_j)\}_{j=0}^{111}$, we certify 112 exact `inner`-mode identities `klbranch0 .. klbranch111` (all using strictly positive integer multipliers and zero coordinate residual) with maximum contraction ratio:
   $$\rho_{\max} = \max_{0 \le j < 112} \rho_j \approx 0.999996504118 < \frac{199{,}999{,}301}{200{,}000{,}000} < 1.$$
   For any already-proved universal KL diagonal bound $b_0 > 0$, let $s_0 = \max(1, b_0 / B) \ge 1$. Then for every $t \ge 1$, the rescaled penalty $\sigma = \tau_P / (t s_0)$ is admissible and satisfies the ensemble diagonal bound with cap $B$. Starting from the finite elementary cyclic scale $t_{\mathrm{init}}$ supplied by $(16, 16)$, iterating $t \mapsto \max(1, \rho_{\max} t)$ reaches $1$ in finitely many steps (`C18aPFRUpper.kl_cyclic_scaling_transfer`), unconditionally proving all 112 scaled cyclic bounds $s_0 (a_j, b_j)$ for $\tau_P$.

4. **95-Step Monotone Universal KL Descent (`klstep0..94`):**
   Starting from $b_0 = 16$, we certify 95 exact `kl`-mode identities `klstep0 .. klstep94` (zero `klplus`, zero `general`), where step $k$ uses a rational cap $\mathrm{cap}_k \ge b_{k-1}$ and the scaled 112-ray cyclic curve $\max(1, \mathrm{cap}_k / B) \cdot \{(a_j, b_j)\}$, strictly descending:
   $$16 \to 13.58631 \to 11.66517 \to \dots \to 4.01983 \to \dots \to 3.986800650447\ldots < \frac{3{,}986{,}800{,}651}{1{,}000{,}000{,}000}.$$

5. **Dense-Slice Covering Conversion (`C18aPFRUpper.dense_slice_covering_conversion`):**
   Setting $P = U_A$ gives $d(U_A, U_A) \le \log_2 K$ and $2\tau_A(U_V) = \log_2(|A|/m) + \log_2(|V|/m) \le c_{\mathrm{KL}} \log_2 K$ for a subgroup $V$ with densest slice mass $m = \max_t |A \cap (t + V)|$. Disjoint translates of the densest slice in $A + A$ cover $A$ by at most $K|A|/m$ cosets of $V$ (and passing to a subspace of size $2^{\lfloor \log_2 |A|\rfloor}$ when $|V| > |A|$ pays at most $2|V|/|A|$), giving at most $2 K \max(|A|, |V|)/m \le 2 K^{1 + c_{\mathrm{KL}}}$ translates of a subspace of size $\le |A|$.

---

## 3. Structural Discoveries Driving the $-0.0112857$ Improvement

1. **Simultaneous Self-Consistent KL Fixed Point $(B_{\mathrm{KL}}, \{(a_j, b_j)\})$:**
   `[U2026]` froze `kl_trial` near $4.000$ and evaluated `klbranch` only once. Solving the joint Newton fixed point $(B_{\mathrm{KL}}, \text{kl\_curve})$ with exact Jacobians and bumping via the $M$-matrix direction $(I - J)^{-1} a$ eliminated the fixed-trial bottleneck and removed the need for any common bootstrap.
2. **Asymmetric Star Surfaces & Fresh-Reference Stars (`star(i) + star(j) + parity(m)`, `X_0 + star(k)`):**
   `[U2026]` restricted `star_surface` to symmetric stars ($i = j$, size $\le 32$). Adding asymmetric stars and `X_0 + star(k)` ($J=0$ via `cond`) into both `kl` and `inner` strengthened the LP substantially.
3. **`marked_grid`, `hub_star`, and `parity_post` in `inner` Mode:**
   `[U2026]` never lifted `marked_grid` into `inner` mode. Adding `marked_grid`, `hub_star`, and `parity_post` into `inner` slashed previously active inner rays by up to $-0.25\%$.
4. **`tri_mix` (`klself_mix + triangle`) Algebraic Cancellation:**
   Pairing `klself_mix(f, X, p)` (with fine finite rational $p$ down to $1/512$) with the entropic Ruzsa triangle inequality `triangle(f, X, f)` ($d(f, f) \le 2 d(f, X)$) cancels the $p^2 d(f, f)$ term identically via $2p^2 + 2p(1-p) = 2p$ (`C18aPFRUpper.tri_mix_exact_identity`), lowering the universal KL asymptote by over $-0.0016$ with 100% standard `r5_cert.py` rows.
5. **112 Dual-Guided `tangent5` Supporting Cyclic Rays:**
   Expanding the cyclic envelope from 64 to 112 exact supporting tangents targeted directly at the primal-active slopes of the `kl` optimum tightened the cyclic boundary across the active spectrum.

### Documented Structural Negative Controls (Modal Exploration Phases 1–10)
- **4-variable Non-Shannon / 6-variable Copy-Lemma cones (Matúš & DFZ / Zhang–Yeung):** Primal extremizers of `kl`, `outer`, and `gen` violate Ingleton (by up to $-0.11$, just as real Bernoulli laws do) but have $0.0$ slack inside both 6-variable Copy-Lemma cones and $0$ Zhang–Yeung violations.
- **Uniform-only `klplus`:** $0.0$ improvement at the universal KL optimum.
- **Same-label conditional copies on `parity(2/3)`, `star(3)`, 2-label 2-copy `cluster_R`, and $S_\infty$ stabilizer limit:** $0.0$ additional improvement beyond our final menus.

---

## 4. Zero-Trust Verification & Artifacts

All files reside in this directory:

1. **Exact Rational Certificate (`c18a_cert.json`, 72.73 MB):**
   - 207 exact identities (`112 klbranch` + `95 klstep`), `74,459` strictly positive exact integer multipliers with per-identity integer denominators and zero coordinate residual.
2. **Standalone Pure-Python-Stdlib Zero-Float Verifier (`verify_c18a_ub.py`):**
   ```sh
   /usr/bin/python3 verify_c18a_ub.py --data c18a_cert.json --self-test --quiet
   ```
   - **Result:** Exit code `0` (~9s on Python 3.9.6 stdlib, zero third-party packages, zero floats). All 207 identities verified to exact `0` residual, and all **14 adversarial negative controls** (multiplier perturbation, zero/negative multiplier, float string, `klplus` uniform leak, `general` injection, circular `kl_cap`, non-contracting `klbranch`, unscaled `kl_curve`, trivial self-match tautology, DAG reordering, bad headline / dishonest rounding / inconsistent cover formula) rejected cleanly.
   - **Independent Cross-Check:** All 207 identities also replayed cleanly (`exit 0`) directly through `[U2026]`'s unmodified `cert_compat.Diagram` (`verify_identity`).
3. **Standalone Zero-Mathlib Lean 4.36.0 Proof (`C18aPFRUpper.lean`):**
   ```sh
   lean -DwarningAsError=true C18aPFRUpper.lean
   ```
   - **Result:** Exit code `0`, ZERO warnings, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO Mathlib imports (`#print axioms` shows only `[propext, Quot.sound]` or empty on all 10 main theorems).

---

## 5. Modal Cloud Compute & Budget Log

All LP sweeps, Newton bootstraps, and FLINT Dixon $p$-adic exact rational recoveries ran exclusively on Modal CPU-only containers (`gpu=None`, hard cap $\$0.50$):

| Modal Run | Purpose | Est. Cost (`$`) | Cumulative (`$`) |
|---|---|---:|---:|
| Phases 1–10 | Menu discovery, non-Shannon checks, Newton bootstraps, `tri_mix` & `tangent5` | `$0.1228` | `$0.1228` |
| Phase 11 | Track 1 vs. Track 2 certificate design benchmark | `$0.0184` | `$0.1412` |
| Phase 12 | Fast 112-ray & 88-ray standard-row design + direct-from-16 validation | `$0.0150` | `$0.1562` |
| Phase 13 | Initial FLINT parallel extraction (caught replay symbol ID + $M$-matrix bump size) | `$0.0128` | `$0.1690` |
| Phase 14 | Final parallel FLINT extraction & exact verification of all 207 identities (`1,363.6 vCPU-sec`) | `$0.0209` | **`$0.1899`** |

**Total Modal Spend:** **`~$0.1899` / `$0.50` cap** (`62%` under budget; zero heavy local Mac CPU).
