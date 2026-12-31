# Verified Mathematical Bounds & World Records

> **Rolu Labs Research** · Formal Mathematics Catalog: [rolulabs.xyz/research/formal-math](https://rolulabs.xyz/research/formal-math) · Backing 21 merged PRs in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems/pulls?q=is%3Apr+author%3Aabdulrahimiqbal+is%3Amerged)

[![Verify Certificates & Lean 4 Proofs](https://github.com/abdulrahimiqbal/verified-world-records/actions/workflows/verify.yml/badge.svg)](https://github.com/abdulrahimiqbal/verified-world-records/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Standalone **Lean 4** formalizations, exact rational/integer certificates, and zero-float independent verifiers for verified mathematical bounds by Rahim Iqbal (`@abdulrahimiqbal`).

Every bundle under [`examples/`](examples/) is self-contained and preserves its exact directory name (`examples/<bundle>/`) so references from [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems) map 1-to-1. All bundled Lean 4 files compile with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 0. Resolved Open Erdős Problems (End-to-End Lean 4 + Mathlib)

| Problem | Theorem Resolved | Verified Result | Verification Stack | Bundle |
| :--- | :--- | :--- | :--- | :--- |
| **Erdős #338** ([`erdosproblems.com/338`](https://www.erdosproblems.com/338), [`formal-conjectures#10456`](https://github.com/google-deepmind/formal-conjectures/pull/10456)) | `erdos_338.variants.bounded_by_order` + HHP (2007) Conjecture 1 | **PROVED FOR ALL $h \in \mathbb{N}$:** $\exists f : \mathbb{N} \to \mathbb{N}$ bounding $\operatorname{ord}_R(A) \le f(h)$ whenever $\operatorname{ord}(A) \le h$ and $\operatorname{ord}_R(A) < \infty$; plus $k(h) < \infty$ ($\forall h \ge 2$), quantitative Erdős #339 ($\underline{d}(R_h(A)) \ge 2^{-h}$), and lower-bound records $f(3) \ge 7$, $f(4) \ge 16$ | **Lean 4.32.1 + Mathlib v4.32.1** (`7,175` lines across 8 modules incl. self-contained Finite & Infinite Kneser 1953, `0` `sorry`, standard axioms only) + `paper.tex` + `verify_all.py` | [`examples/erdos_338_solved`](examples/erdos_338_solved) |

---

## 1. Merged `teorth/optimizationproblems` Bounds (20 PRs across 18 Constants)

*Note: Catalog entries in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems) carry `*` pending independent third-party peer review. Several bundles below have independent clean-room replays on record (`89a`, `18a` LB, `17a`, `20c`, `87a`, `84b`, `33a`), and four constants (`10c`, `13b`, `73a`, `101a`) were subsequently tightened further by other contributors.*

| Constant | Problem | Verified Bound | Merged PR | Verification Stack | Bundle |
| :--- | :--- | :--- | :---: | :--- | :--- |
| **`30a`** | Stanley–Wilf Limit for $\mathrm{Av}(1324)$ (Double-Sided) | $\frac{104561}{10000} = 10.4561 \le C_{30} \le \frac{112501049}{8571860} < 13.12447$ | [#752](https://github.com/teorth/optimizationproblems/pull/752) | Zero-import Lean 4 (`StanleyWilf1324Core.lean`) + zero-float 192-bit C11 & Python (`39` Krawczyk boxes, `19,393` integer CW ineqs, `16` weak-LP intervals, exhaustive $n \le 7$) + `paper.tex` | [`examples/stanley_wilf_1324_30a`](examples/stanley_wilf_1324_30a) |
| **`13b`** | Lebesgue's 1914 Universal Covering Problem UB | $C_{13b} \le \frac{844091759331}{10^{12}} < 0.84409176$ (non-$D_6$ continuous-rotation reduction, $\sigma=2\arctan(1/74)$) | [#751](https://github.com/teorth/optimizationproblems/pull/751) | Zero-import Lean 4 (`Lebesgue13bCore.lean`, `21/21` zero-axiom theorems) + zero-float C11 `__int128` & Python (`8,913` nodes, `12/12` tampers) + `paper.tex` | [`examples/lebesgue_13b_ub`](examples/lebesgue_13b_ub) |
| **`20c`** | KLS Constant (Sharp Cheeger–Buser Transfer) | $\psi_\mu^2 \le \frac{8}{\pi} C_P(\mu)$ & $< 2.5195\, C_P(\mu)$ $\implies$ $C_{20c} < 7.9365$ (`[BK2026]`), $< 6.1085$ (`[Du2026-20c]`), $< 5.8989$ (`KLS14`) | [#750](https://github.com/teorth/optimizationproblems/pull/750) | Zero-import Lean 4 (`KlsBuserCore.lean`, $\forall u \ge 1, \Phi_w(u) \ge 1$) + zero-float C11 & Python (`12/12` tampers) + `paper.tex` | [`examples/kls_buser_20c`](examples/kls_buser_20c) |
| **`17a`** | Diagonal Ramsey Exponential Constant (Erdős #77) | $C_{17} \le \frac{37589}{10000} = 3.7589$ (Track A smooth $\Theta$) & $\le \frac{37604}{10000} = 3.7604$ (Track B $\theta=3/4$) | [#749](https://github.com/teorth/optimizationproblems/pull/749) | **Lean 4.32.1 + Mathlib** (`3,547` lines on `snorin239/RamseyLean`, `19/19` theorems from `SimpleGraph`) + zero-import Lean 4.36.0 (`RamseyAsymCore.lean`) + zero-float C11 & Python + `paper.tex` | [`examples/ramsey_17a_asymmetric`](examples/ramsey_17a_asymmetric) |
| **`52a`** | Random 3-SAT Satisfiability Threshold LB | $C_{52} \ge \frac{711}{200} = 3.555$ (beats 23-year `3.52` record via 1-Split 2-Pool exact collapse) | [#748](https://github.com/teorth/optimizationproblems/pull/748) | Zero-import Lean 4 (`Sat52aCore.lean`, `561` Perron certs) + directed-rounding C11 ODE + pure-Python stdlib + $n=10^6$ MC + `paper.tex` | [`examples/sat3_52a_pool_split`](examples/sat3_52a_pool_split) |
| **`101a`** | Erdős Problem #617 (rainbow-avoiding cutoff $R$) | $R \le 2^{112}$ | [#673](https://github.com/teorth/optimizationproblems/pull/673) | Zero-import Lean 4 (`23,133` lines) + exact `Fraction` Python | [`examples/erdos617_cutoff112`](examples/erdos617_cutoff112) |
| **`5b`** | Erdős Problem #757 ($(4,5)$-set Sidon subset ratio) | $C_{5b} \ge \frac{7}{13} \approx 0.53846$ | [#706](https://github.com/teorth/optimizationproblems/pull/706) | End-to-end Lean 4 project (`lake build`) + exact Python + `paper.tex` | [`examples/erdos757_5b_seven_thirteenths`](examples/erdos757_5b_seven_thirteenths) |
| **`73a`** | 3D Flatness Constant $\mathrm{Flt}(3)$ & $\mathrm{Flt}_0(3)$ | $\mathrm{Flt}_0(3) \le 3.35$, $\mathrm{Flt}(3) \le \frac{107}{40} + \frac{2}{\sqrt{3}} < 3.82971$ | [#707](https://github.com/teorth/optimizationproblems/pull/707) | Zero-import Lean 4 + exact C & Python verifiers + 15 compressed certificates | [`examples/flatness_3d_73a`](examples/flatness_3d_73a) |
| **`33a`** | Ihara Constant $A(2)$ | $A(2) \ge \frac{49152}{154187} \approx 0.318781739$ | [#699](https://github.com/teorth/optimizationproblems/pull/699) | Zero-import Lean 4 + 2 independent exact Python verifiers | [`examples/ihara_33a`](examples/ihara_33a) |
| **`87a`** | Totally Real Martinet Constant $C_{87}$ | $C_{87} \le 770.643156$ (unconditional) | [#683](https://github.com/teorth/optimizationproblems/pull/683) | Zero-import Lean 4 + exact Python & PARI/GP verifiers | [`examples/martinet_87a`](examples/martinet_87a) |
| **`84b`** | Real Sum-Product Exponent (via $K_H$) | $C_{84b} \le \frac{194573}{100000} = 1.94573$ | [#684](https://github.com/teorth/optimizationproblems/pull/684) | Exact verifier [`verify_c84b_bonus.py`](examples/martinet_87a/verify_c84b_bonus.py) + `C87aMartinet.lean` | [`examples/martinet_87a`](examples/martinet_87a) |
| **`84b`** | Real Sum-Product Exponent (prior step) | $C_{84b} \le \frac{48707}{25000} = 1.94828$ | [#619](https://github.com/teorth/optimizationproblems/pull/619) | Zero-import Lean 4 + 80-digit outward-rounded Python verifier | [`examples/sum_product_c84b`](examples/sum_product_c84b) |
| **`90a`** | Erdős Distinct Covering Systems Min Modulus | $C_{90} \le 13199$ | [#679](https://github.com/teorth/optimizationproblems/pull/679) | Zero-import Lean 4 + 128-bit C & pure-Python exact verifiers | [`examples/covering_90a`](examples/covering_90a) |
| **`18a`** | Marton's Conjecture / PFR Upper Bound | $C_{18} \le \frac{4986800651}{1000000000} = 4.986800651$ | [#676](https://github.com/teorth/optimizationproblems/pull/676) | Zero-import Lean 4 + exact `Fraction` verifier + 207-identity certificate | [`examples/pfr_18a_ub_49868`](examples/pfr_18a_ub_49868) |
| **`18a`** | Marton's Conjecture / PFR Lower Bound | $C_{18} \ge 2$ | [#616](https://github.com/teorth/optimizationproblems/pull/616) | Zero-import Lean 4 (`C18LowerBound.lean`, end-to-end) | [`examples/pfr_c18`](examples/pfr_c18) |
| **`99a`** | Levine's Two-Player Hat Game | $C_{99} \le \frac{1189}{3360} \approx 0.35386905$ | [#675](https://github.com/teorth/optimizationproblems/pull/675) | Zero-import Lean 4 + exact C++20/Python verifiers & shard logs | [`examples/levine_hat_99a`](examples/levine_hat_99a) |
| **`3b`** | Katz–Tao 3-Slope Additive Entropy Constant | $C_{3b} \le C_{\mathrm{all}} \le \frac{122}{67} \approx 1.82089552$ | [#663](https://github.com/teorth/optimizationproblems/pull/663) | Zero-import Lean 4 + exact Python verifier & JSON certificate | [`examples/c3b_katz_tao`](examples/c3b_katz_tao) |
| **`10c`** | Spencer Discrepancy Constant (all $n \ge 1$) | $C_{10c} \le 2.899$ ($\limsup D_n \le 2.8297$) | [#640](https://github.com/teorth/optimizationproblems/pull/640) | Zero-import Lean 4 + 100-digit outward-rounded Python verifier | [`examples/spencer_c10c`](examples/spencer_c10c) |
| **`91a`** | Average Binary Edit Distance Constant | $C_{91} \le \frac{11975008}{40000000} = 0.2993752$ | [#617](https://github.com/teorth/optimizationproblems/pull/617) | Zero-import Lean 4 universal bridge + standalone C99 verifier | [`examples/edit_distance_c91`](examples/edit_distance_c91) |
| **`89a`** | Erdős $K_4$ Ramsey Multiplicity Constant | $C_{89a} \le 0.0301388356$ (`3,840` blocks, $D = 2^{20}$) | [#558](https://github.com/teorth/optimizationproblems/pull/558) | 3 independent exact verifiers (`int128`, 8-prime CRT, symmetry-free CRT) | [`examples/erdos_c89a`](examples/erdos_c89a) |

---

## 2. Additional Standalone Verified Proofs & Certificates

| Problem | Verified Result | Verification Stack | Bundle |
| :--- | :--- | :--- | :--- |
| **Komlós Discrepancy (`24a`)** | $C_{24} \le 6.9012575 < 6.9013$ (elementary finite-sum proof) | Zero-import Lean 4 (`C24aKomlos.lean`) + exact outward-rounded Python | [`examples/komlos_24a`](examples/komlos_24a) |
| **Equational Theories (`E9663` / `E36487`, [#1542](https://github.com/teorth/equational_theories/issues/1542))** | Countably infinite magma model (proving both are Austin laws) | Zero-import Lean 4 (`E9663_E36487_InfiniteModel.lean`, `5,290` lines) | [`examples/equational_e9663`](examples/equational_e9663) |
| **Equational Theories (`E23357` / `E23653`, [#1546](https://github.com/teorth/equational_theories/issues/1546))** | Countably infinite magma model (final open order-5 Austin pair) | Zero-import Lean 4 (`E23357_E23653_InfiniteModel.lean`, `3,229` lines) | [`examples/equational_e23357`](examples/equational_e23357) |
| **Equational Theories (Order-5 Finite Obstructions)** | Finite-status structural obstructions for `E23357`, `E20911`, `E17260`, `E23354` | 4 zero-import Lean 4 files (`4,739` lines total) + SAT/Vampire report | [`examples/equational_order5_finite_obstructions`](examples/equational_order5_finite_obstructions) |
| **Erdős #500 / Turán Tetrahedron $\pi(K_4^{(3)})$** | `M7+`: $\le \frac{44979608298718469}{80640000000000000} \approx 0.55778284$; `M7++`: $\le \frac{780895472174385553481899}{1400000000000000000000000} \approx 0.55778248$ | Exact `__int128` C++ oracle + pure-Python `Fraction` verifiers | [`examples/erdos_500`](examples/erdos_500) |

---

## 3. Quick Independent Verification

### Check File Integrity (`SHA256SUMS.txt`)
```bash
for f in examples/*/SHA256SUMS.txt; do
  (cd "$(dirname "$f")" && shasum -a 256 -c SHA256SUMS.txt)
done
```

### Verify Standalone Zero-Import Lean 4 Proofs
All standalone `.lean` files were verified with Lean `4.36.0` using `-DwarningAsError=true` and zero external packages:
```bash
lean -DwarningAsError=true examples/erdos617_cutoff112/Erdos617Cutoff112.lean
lean -DwarningAsError=true examples/pfr_c18/C18LowerBound.lean
lean -DwarningAsError=true examples/ihara_33a/C33aIhara.lean
lean -DwarningAsError=true examples/c3b_katz_tao/C3bKatzTao.lean
```
For the Lake-managed Erdős #757 (`5b`) project:
```bash
cd examples/erdos757_5b_seven_thirteenths/lean && lake build
```

### Run Pure-Python / C Zero-Float Verifiers
Each subdirectory includes its own `README.md` (and `PROOF.md` or `paper.tex`) with exact replay commands. Examples:
```bash
python3 examples/erdos617_cutoff112/verify_cutoff_112.py
python3 examples/ihara_33a/verify_ihara_33a.py
python3 examples/ihara_33a/verify_ihara_33a_independent.py
python3 examples/pfr_18a_ub_49868/verify_c18a_ub.py --data examples/pfr_18a_ub_49868/c18a_cert.json.gz --self-test --quiet
python3 examples/erdos_500/verify_certificate.py
python3 examples/erdos_500/verify_m7pp_certificate.py
```

---

## Author & Disclosure

- **Author:** Rahim Iqbal (`@abdulrahimiqbal` · [rahimiqbal.com](https://rahimiqbal.com))
- **AI Assistance:** Proof search, certificate extraction, standalone verifiers, and Lean 4 formalizations were developed with AI assistance and independently verified and audited by the author.
- **License:** MIT (see individual directory `LICENSE` / attribution notes where upstream datasets such as `examples/erdos_c89a/automorphisms.json` are preserved verbatim).
