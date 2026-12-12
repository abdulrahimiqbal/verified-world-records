# Constant `17a` Breakthrough Bundle: Asymmetric Higher-Moment Book Potentials for Diagonal Ramsey Numbers

**Problem (`teorth/optimizationproblems` Constant `17a` / Erdős Problem #77):**
Upper bound on the diagonal Ramsey exponential growth constant
$$C_{17a} := \limsup_{k \to \infty} R(k,k)^{1/k}.$$

---

## Certified Results

Replacing the symmetric potential $(d(X,Y)+\delta_{k+t}-p)^r |X||Y|$ in `[GNNW2024]` v2 (`arXiv:2407.19026v2`, Section 3) with the **Asymmetric Higher-Moment Book Potential** $(d(X,Y)+\delta_{k+t}-p)^r |X||Y|^{\Theta(\lambda)}$ ($\theta > 0$) breaks through the exact infinite-iteration theoretical wall of `[GNNW2024]` v2 (`3.76876`) non-circularly from `F_{0.03}`:

| Track / Reference | Certified Bound on $C_{17a}$ | Exact Certified Interval for $e^{F_5(1)}$ | Margin vs Prior Art |
|---|---:|---|---|
| **Track A — Smooth Continuous $\Theta(\lambda)$ (5 stages)** | **`<= 37589/10000 = 3.7589`** (`< 3.759`) | **`[3.758865085526, 3.758865085527]`** | **`-0.04030`** vs `[GNNW2024]` (`3.7992027`); **`-0.01186`** vs `[Son2026]` (`3.7707557*`); **`-0.00986`** past GNNW v2 $\infty$-wall (`3.76876`) |
| **Track B — Constant Rational $\Theta \equiv 3/4$ (5 stages)** | **`<= 37604/10000 = 3.7604`** (`< 3.7605`) | **`[3.760378563271, 3.760378563272]`** | **`-0.03880`** vs `[GNNW2024]`; **`-0.01036`** vs `[Son2026]`; **`-0.00836`** past GNNW v2 $\infty$-wall (`3.76876`) |
| `[GNNW2024]` v2 Baseline (`F_{0.03}`, published) | `3.7992027396` | `[3.799202739615, 3.799202739616]` | Calibrated identically in C11, Python, and Lean 4 |
| `[Gri26]` (`3.792*`) | **Refuted** | — | Relied on retracted GNNW v1 Lemma 14 (sign reversal proved in Lean 4 + C11 + Python) |
| `[WMR2026]` (`3.6960839*`) | **Invalid** | — | One-sided `OR` verifier bug + retracted v1 Lemma 14; `(0.25, 0.9988)` unconditionally violates Erdős (1947) (pure-integer proof in Lean 4) |

---

## Bundle Inventory & SHA-256 Checksums

Total directory size: **21 MB** (`< 40 MB`, zero Mathlib / `.olean` bloat).

| File | Size | Purpose | SHA-256 |
|---|---:|---|---|
| [`cert_17a_asym.json`](cert_17a_asym.json) | 21 MB | Complete 5-stage smooth $C^\infty$ certificates for Track A (101,327 cells) & Track B (110,750 cells) | `3cae6180e1f5cd52ccd8b9c9ca6eae68251ae40f8369b1380a3a9f127aa22fa5` |
| [`verify_17a_exact.c`](verify_17a_exact.c) | 56 KB | Standalone C11 zero-float 80-bit `__int128` verifier (`-Werror`, no `-lm`) + 10 tamper tests | `e368a88b4e588f78757fb7368bf9f3fe628d97db6e34c3b7685b0c0c88f38b80` |
| [`verify_17a_exact.py`](verify_17a_exact.py) | 51 KB | Pure Python 3 stdlib zero-float 160-bit interval verifier (AST-audited) + 14 tamper tests | `f5c95364a40d74d6ec9a213b11f3a599436a9117ff86c0efc54b3c8747097a64` |
| [`RamseyAsymCore.lean`](RamseyAsymCore.lean) | 56 KB | Zero-Mathlib Lean 4.36.0 formalization (`0 sorry`, `0 native_decide`, kernel-checked bounds) | `4f6850ec4b152e01ad31665b8c8297ef9d46338d6c89a409f18f4da893596b36` |
| [`PROOF.md`](PROOF.md) | 46 KB | Line-by-line referee audit of GNNW v2 Sec. 3–4 under $|X||Y|^\theta$ + tail, concavity, 8-corner, & `[WMR2026]` appendix | `9b43ddd8cc1f0ba8986cdee89b261fae75d39a13d7fe4cb8e1498fc19dc1593a` |
| [`paper.tex`](paper.tex) | 24 KB | Publication-ready LaTeX manuscript | `3b0ea993689992e172219e92e32e6dab2e1ee1ce85ce6f41f8abd0f2347c14a7` |
| [`ramsey_lean_mathlib/RamseyLean/AsymBook.lean`](ramsey_lean_mathlib/RamseyLean/AsymBook.lean) | 74 KB | Lean 4.32.1 + Mathlib formalization of Generalized `t:bookmain` (`|X||Y|^\theta`, all $\theta > 0$) from `SimpleGraph` | `79142c16963af0374589b1a3adbcb73280b625e119c05ec7413b3bb38ab31aa2` |
| [`ramsey_lean_mathlib/RamseyLean/AsymDescent.lean`](ramsey_lean_mathlib/RamseyLean/AsymDescent.lean) | 59 KB | Lean 4.32.1 + Mathlib balanced-cut `t:bookCor`, `c:gen`, `t:general` (arbitrary $\Theta > 0$ & constant $\theta = 3/4$), and `limsup` bridge | `74fd0e9c3be41f4ec1f4750fb1fd858186817da867e70462ccf1622e885d0a67` |
| [`ramsey_lean_mathlib/RamseyLean/AsymCertBridge.lean`](ramsey_lean_mathlib/RamseyLean/AsymCertBridge.lean) | 41 KB | Lean 4.32.1 + Mathlib proofs of Lemma 3.1, Lemma 3.2, Analytic Tail Theorem 4.1, and 8-Corner Theorem 5.1 over `ℝ` | `6e4c1e290f2a850bfc3abcf4885cd12b63a2d28d064005e6b08416f642840b9c` |
| [`ramsey_lean_mathlib/AxiomAudit.lean`](ramsey_lean_mathlib/AxiomAudit.lean) | 1.5 KB | `#print axioms` audit across all 19 public Mathlib theorems (`[propext, Classical.choice, Quot.sound]` only) | `99d8b93e44160c7410b6db17a6801d8a91c690fa22b29685cc344b023cb8938c` |
| [`ramsey_lean_mathlib/modal_build_transcript.txt`](ramsey_lean_mathlib/modal_build_transcript.txt) | 2.8 KB | Verbatim Lean 4.32.1 + Mathlib build log (`exit=0`, 55.35s) & `#print axioms` output | `04dd407ca404456d78602d8fa9d72f81ba176a27a86d1ce633f887211ee22317` |
| [`ramsey_lean_mathlib/README.md`](ramsey_lean_mathlib/README.md) | 5.2 KB | Reproduction guide, theorem inventory, and pinned upstream `snorin239/RamseyLean` commit metadata | `665950fe4045503fa5c75ae0f50617adc1b0b6b2181cf9c1e4cbea8439f1611c` |

---

## Independent Zero-Trust Reproduction Commands & Timings

### 1. Standalone C11 Zero-Float Exact Verifier (`verify_17a_exact.c`)

Uses **ZERO** `double`/`float` types and **ZERO** external libraries (`-lm` NOT linked!). Implements exact 256-bit schoolbook multiplication and exact 208-by-128 restoring division at scale $2^{80}$ with proved alternating-Taylor $\exp(-x)$, positive-Taylor $\exp(+x)$, and 16-table $\operatorname{atanh}$ $\ln(x)$.

```bash
cc -O2 -Wall -Wextra -Werror -std=c11 -o /tmp/verify_17a_exact verify_17a_exact.c
/tmp/verify_17a_exact cert_17a_asym.json
```

**Observed timings (Apple Silicon macOS, clang 17.0.0):**
- Parse `cert_17a_asym.json` (21.6 MB): **204 ms**
- Track A (5 stages, 101,327 cells): **21.32 s** (`PASS`)
- Track B (5 stages, 110,750 cells): **27.93 s** (`PASS`)
- Literature calibration (`[GNNW2024]`, `[WMR2026]`, `[Gri26]`) + 10 in-memory tamper controls: **13.9 s** (`10/10 REJECTED`)
- **Total wall time:** **63.16 s** (exit code `0`)

### 2. Pure Python 3 Stdlib Zero-Float Exact Verifier (`verify_17a_exact.py`)

Uses **ONLY** Python 3 standard library (`int`/`Fraction`, ZERO `numpy`, ZERO `scipy`, ZERO `math`, ZERO `float` literals or calls — verified by an internal AST self-audit at startup). Implements 160-bit outward-rounded integer intervals (`IBall`, `1 ULP ≈ 6.8e-49`).

```bash
python3 verify_17a_exact.py cert_17a_asym.json
```

**Observed timings (Homebrew pure-stdlib Python 3.14.5, zero third-party packages installed):**
- AST self-audit + 160-bit transcendental self-checks + baseline `F_{0.03}` concavity + literature refutations: **`PASS`**
- Track A (5 stages, 101,327 cells): **367.71 s** (`PASS`)
- Track B (5 stages, 110,750 cells): **394.41 s** (`PASS`)
- 14 adversarial tamper / negative-control tests: **317.3 s** (`14/14 REJECTED`)
- **Total wall time:** **1079.48 s** (exit code `0`)

### 3. Standalone Zero-Mathlib Lean 4.36.0 Formalization (`RamseyAsymCore.lean`)

Compiles with Lean 4.36.0 core `Init` ONLY — **0 `sorry`**, **0 `axiom`**, **0 `native_decide`**, **0 warnings**.

```bash
lean RamseyAsymCore.lean
```

**Observed timing & memory (`/usr/bin/time -l lean RamseyAsymCore.lean`):**
- **Wall time:** **5.96 s** (`3.53 s` user, `0.78 s` sys)
- **Peak memory footprint:** **149.7 MB** (`< 200 MB`)
- **Exit code:** `0` (zero warnings, zero errors)

#### Verbatim `#print axioms` Output

```text
'RamseyAsymCore.IBall.mem_add' depends on axioms: [propext]
'RamseyAsymCore.IBall.lt_of_hi_lt_rat' depends on axioms: [propext]
'RamseyAsymCore.asym_weights_sum_one' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.asym_tail_log_cancellation' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.asym_degreg_excess_increases' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.asym_A_plus_mu_lt_one' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.asym_bookCor_scaling' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.log_region_symmetric' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.log_region_downward_closed' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.log_region_convex' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.one_sided_or_does_not_imply_and' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.convex_tangent_interior' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.convex_tangent_endpoint_one' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.eight_corner_concavity_reduction' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.beta_nonneg_coeff_guard' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.tail_log1m_order' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.mesh_cover_sound' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.alternating_series_bracket' depends on axioms: [propext, Quot.sound]
'RamseyAsymCore.wmr2026_erdos1947_branch1' does not depend on any axioms
'RamseyAsymCore.wmr2026_erdos1947_branch2' does not depend on any axioms
'RamseyAsymCore.gnnw_v1_lemma14_sign_reversal' depends on axioms: [propext]
'RamseyAsymCore.cert_gnnw2024_baseline' does not depend on any axioms
'RamseyAsymCore.cert_trackA_stage5_bound' does not depend on any axioms
'RamseyAsymCore.cert_trackB_stage5_bound' does not depend on any axioms
'RamseyAsymCore.cert_strict_improvement_chain' depends on axioms: [propext, Quot.sound]
```

### 4. Full Lean 4.32.1 + Mathlib v4.32.1 Formalization from `SimpleGraph` (`ramsey_lean_mathlib/`)

Extends pinned [`snorin239/RamseyLean`](https://github.com/snorin239/RamseyLean) commit `90e87da214701dd6eb3d56a2c7121839d8269d14` (Lean `v4.32.1` + Mathlib `v4.32.1`) with **3,547 lines** of zero-`sorry`, zero-`native_decide`, zero-warning proofs establishing the **entire theoretical and analytic pipeline** directly from Mathlib's `SimpleGraph`:
- `RamseyLean/AsymBook.lean` (1,520 lines, 15s): `exists_redDegreeRegularized_asym`, `asymBookMoment_child_ge`, `exists_asymBookSlack`, `Candidate.isGood_of_density_asym_card_product` (Generalized Theorem `t:bookmain` for all $\theta > 0$).
- `RamseyLean/AsymDescent.lean` (1,165 lines, 19s): `exists_balanced_cut_density_ge`, `asymRamseyBound_of_redDensity` (Generalized `t:bookCor`), `asym_dense_case_uniform` (Generalized `c:gen`), `uniformRamseyExpBound_of_asymDescent` (Generalized `t:general` for arbitrary $\Theta > 0$), `uniformRamseyExpBound_of_constTheta_asymDescent` (Track B $\theta = 3/4$), `ramsey_diag_root_eventually_le`, `limsup_ramsey_root_le_exp_F1`.
- `RamseyLean/AsymCertBridge.lean` (829 lines, 12s): `InTwoSidedLogRegion.{mem_asymptoticRegion, convex, lower}` (Lemma 3.1), `convex_tangent_cert_interior` & `convex_tangent_cert_one` (Lemma 3.2), `analytic_tail_asymDescent` (Analytic Tail Theorem 4.1), `logAffineChord_eightCorner_cert` (Exact 8-Corner Concavity Theorem 5.1), and `bootstrap_stage_of_tail_and_body`.

```bash
git clone https://github.com/snorin239/RamseyLean.git && cd RamseyLean
git checkout 90e87da214701dd6eb3d56a2c7121839d8269d14
cp /path/to/ramsey_lean_mathlib/RamseyLean/Asym*.lean RamseyLean/
cp /path/to/ramsey_lean_mathlib/AxiomAudit.lean .
lake exe cache get
lake build RamseyLean.AsymBook RamseyLean.AsymDescent RamseyLean.AsymCertBridge
lake env lean AxiomAudit.lean
```

**Observed cloud build (Modal Linux x86_64, 8 vCPU, 16 GiB RAM, verbatim log in `ramsey_lean_mathlib/modal_build_transcript.txt`):**
- `lake build RamseyLean.AsymBook RamseyLean.AsymDescent RamseyLean.AsymCertBridge`: **55.35 s** (`✔ 3418/3418`, exit code `0`, 0 errors, 0 warnings)
- `lake env lean AxiomAudit.lean`: **5.23 s** (exit code `0`)
- **Axioms verified across all 19/19 public theorems:** strictly `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 `native_decide`, 0 custom axioms).

---

## Certified Five-Stage Tables (Identical in C11 & Python to 12 Digits)

### Track A — Smooth Continuous $\Theta(\lambda)$ (101,327 cells total)

| Stage | Reg Base | Cells | Certified $e^{F_s(1)}$ | Min $\psi$ margin | Min two-sided reg margin | C11 time | Python time |
|---:|---|---:|---|---:|---:|---:|---:|
| 1 | $F_{0.03}$ | 26,213 | `[3.7713449866, 3.7713449867]` | `3.3e-9` | `2.00e-8` | 3.22 s | 74.02 s |
| 2 | $F_1^{(A)}$ | 12,816 | `[3.7604695161, 3.7604695162]` | `8.4e-9` | `2.00e-8` | 2.74 s | 48.83 s |
| 3 | $F_2^{(A)}$ | 17,162 | `[3.7591797545, 3.7591797546]` | `7.6e-9` | `2.00e-8` | 4.54 s | 73.32 s |
| 4 | $F_3^{(A)}$ | 17,777 | `[3.7589307333, 3.7589307334]` | `8.1e-9` | `2.00e-8` | 4.57 s | 64.34 s |
| **5** | $F_4^{(A)}$ | **27,359** | **`[3.758865085526, 3.758865085527]`** | **`5.7e-9`** | **`2.44e-8`** | **6.25 s** | **107.07 s** |

### Track B — Constant Rational $\Theta \equiv \frac{3}{4}$ (110,750 cells total)

| Stage | Reg Base | Cells | Certified $e^{F_s(1)}$ | Min $\psi$ margin | Min two-sided reg margin | C11 time | Python time |
|---:|---|---:|---|---:|---:|---:|---:|
| 1 | $F_{0.03}$ | 26,656 | `[3.7720983963, 3.7720983964]` | `3.7e-9` | `2.00e-8` | 4.29 s | 54.97 s |
| 2 | $F_1^{(B)}$ | 21,511 | `[3.7617221156, 3.7617221157]` | `5.3e-9` | `2.01e-8` | 4.62 s | 87.24 s |
| 3 | $F_2^{(B)}$ | 21,424 | `[3.7606259490, 3.7606259491]` | `3.4e-9` | `2.00e-8` | 9.63 s | 87.25 s |
| 4 | $F_3^{(B)}$ | 21,723 | `[3.7604006506, 3.7604006507]` | `3.5e-9` | `2.01e-8` | 5.57 s | 86.59 s |
| **5** | $F_4^{(B)}$ | **19,436** | **`[3.760378563271, 3.760378563272]`** | **`6.0e-9`** | **`3.14e-8`** | **3.82 s** | **78.31 s** |

---

## Adversarial Tamper & Negative-Control Summary

| Test ID | Attack / Mutation | Python (14/14) | C11 (10/10) |
|---|---|---:|---:|
| T01 | Lower claimed bound below truth (`3758/1000`) | REJECTED | REJECTED |
| T02 | One-sided `[WMR2026]` pair `(0.25, 0.9988)` (`OR` vs `AND`) | REJECTED | REJECTED (Lit) |
| T03 | Single cell `alpha` inflated `+0.005` (region violation) | REJECTED | REJECTED |
| T04 | Single cell `alpha` deflated `-0.005` | REJECTED | REJECTED |
| T05 | Single cell `beta = -1.0001` violating $1 + \lambda_b \beta \ge 0$ | REJECTED | REJECTED |
| T06 | Single cell positive `beta = +0.0001` | REJECTED | — |
| T07 | Duplicate / non-increasing mesh node (`nodes[50] = nodes[49]`) | REJECTED | REJECTED |
| T08 | Incomplete mesh failing to reach $\lambda = 1$ (`0.999999`) | REJECTED | — |
| T09 | Broken $M$ continuity seam at $\lambda_0$ | REJECTED | REJECTED |
| T10 | Broken $\Theta$ continuity seam at $\lambda_0$ | REJECTED | REJECTED |
| T11 | Global concavity violation ($p_2 \leftarrow p_2 + 2$) | REJECTED | REJECTED |
| T12 | Analytic tail $\gamma_Y$ inflated (`6.0`, $\mathrm{sideA}_{\mathrm{sm}} < 0$) | REJECTED | REJECTED |
| T13 | Analytic tail $\gamma_Y$ shrunk (`1.0`, $K_{\mathrm{tail}} < 0$) | REJECTED | — |
| T14 | Corrupted Orientation-B witness `mB2 = 0.01` | REJECTED | REJECTED |
