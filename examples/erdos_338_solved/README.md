# Erdős Problem #338 (`bounded_by_order`) — Complete Proof & Lean 4 + Mathlib Formalization

**Author:** Rahim Iqbal (`@abdulrahimiqbal`)  
**Target Theorem:** `Erdos338.erdos_338.variants.bounded_by_order` from [`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/338.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/338.lean) ([`erdosproblems.com/338`](https://www.erdosproblems.com/338))  
**Verification:** 7,175 lines of self-contained **Lean 4.32.1 + Mathlib v4.32.1** (`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) + independent Python verification (`verify_all.py`).

---

## Summary of Machine-Checked Results

Let $A \subseteq \mathbb{N}$. Write $S_h(A)$ for sums of at most $h$ elements of $A$ (repetition allowed) and $R_t(A)$ for sums of at most $t$ *distinct* elements of $A$. An asymptotic basis $A$ has order $\operatorname{ord}(A) \le h$ (`HasOrder A h`) if $S_h(A)$ contains all sufficiently large integers, and restricted order $\operatorname{ord}_R(A) \le t$ (`HasRestrictedOrder A t`) if $R_t(A)$ contains all sufficiently large integers.

1. **Main Theorem — Resolution of Erdős Problem #338 (`bounded_by_order`) for ALL $h \in \mathbb{N}$** (`Erdos338.erdos_338.variants.bounded_by_order`):
   > There exists an explicit function $f : \mathbb{N} \to \mathbb{N}$ such that every asymptotic additive basis $A \subseteq \mathbb{N}$ of order at most $h$ which possesses a finite restricted order satisfies $\operatorname{ord}_R(A) \le f(h)$.

   ```lean
   theorem erdos_338.variants.bounded_by_order :
       ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
         (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)
   ```

2. **Lemma 1 — Support-Peeling Inequality & Quantitative Erdős #339** (`Erdos338.card_ordSumset_Icc_le`, `Erdos338.eventually_two_pow_mul_resSumset_ge`):
   > For *every* $A \subseteq \mathbb{N}$ and *every* $h, N \in \mathbb{N}$,
   > $$|S_h(A) \cap [0, N]| \le \sum_{r=0}^h \binom{h}{r} |R_r(A) \cap [0, N]| \le 2^h |R_h(A) \cap [0, N]|.$$
   > In particular, every asymptotic basis $A$ of order $h \ge 1$ satisfies $\underline{d}(R_h(A)) \ge 2^{-h}$ — a 6-line elementary quantitative proof of Erdős Problem #339 for $R_h(A)$.

3. **Lemma 4 — Uniform Finite-Group Completeness** (`Erdos338.uniform_finite_group_completeness`):
   > Replaces the non-effective $\widehat{\mathbb{Z}}$-compactness step (Theorem 3) of Chen–Yang–Zhao (`arXiv:2611.33191`) with an explicit constant $H(h)$ depending *only* on $h$ (independent of $A$ and the modulus $M$) via a downward collision-vs-density cascade and Finite Kneser's Addition Theorem directly in $\mathbb{Z}/M\mathbb{Z}$.

4. **Bonus Theorem 2 — Resolution of Hegyvári–Hennecart–Plagne (2007) Conjecture 1** (`Erdos338.hhp_2007_conjecture_1`):
   > For every $h \ge 2$, there exists $K_0(h) < \infty$ depending only on $h$ such that every asymptotic basis $A \subseteq \mathbb{N}$ of order $h$ has bounded gaps in its exact $K_0(h)$-fold restricted sumset $K_0(h) \times A$ (proving $k(h) < \infty$ for all $h \ge 2$, resolving Conjecture 1 of [HHP07]).

5. **Bonus Theorems 3 & 4 — New Lower-Bound Records $f(3) \ge 7$ and $f(4) \ge 16$** (`Erdos338.record_f3_ge_7`, `Erdos338.record_f4_ge_16`):
   - $A_3 = \{3, 10\} \cup \{12q : q \ge 1\} \cup \{12q + 1 : q \ge 1\}$ has exact order $3$ and exact restricted order $7$ (improving the prior record $6$ of P. White, July 2026).
   - $A_4 = \{3, 10, 28\} \cup \{30q : q \ge 1\} \cup \{30q + 1 : q \ge 1\}$ has exact order $4$ and exact restricted order $16$ (improving the prior record $9$ of Bitter Lemma, August 2026).

---

## Literature Context & Attribution

- **1953 (M. Kneser):** Addition theorem for lower asymptotic density in $\mathbb{N}$ (*Math. Z.* 58, 459–484) and finite abelian groups (*Math. Z.* 61/66). Both finite Kneser (via M. DeVos's short proof, `arXiv:1303.3539`) and Kneser's 1953 infinite addition theorem in $\mathbb{N}$ (specialized to $p > q$) are formalized from scratch with zero `sorry` in `lean/Erdos338/FiniteKneser.lean` and `lean/Erdos338/InfiniteKneser.lean`.
- **1957 (J. B. Kelly) & 2005 (F. Hennecart):** Proved $f(2) = 4$.
- **1980 (P. Erdős & R. L. Graham):** Posed Problem #338 (*Acta Arith.* 37, 201–207), including boundedness of restricted order in terms of ordinary order (`bounded_by_order`) and finite-deletion robustness.
- **2003 & 2007 (N. Hegyvári, F. Hennecart, A. Plagne):** Proved $\underline{d}(R_h(A)) > 0$ qualitatively ([HHP03]), proved $f(h) \ge 2^{h-2} + h - 1$ ([HHP07]), and posed Conjecture 1 ($k(h) < \infty$).
- **Nov 15, 2026 (S.-Q. Chen, Q.-H. Yang, L. Zhao, `arXiv:2611.33191`):** Resolved the finite-deletion questions (`basis_after_finite_removal`, `same_order_after_finite_removal`) and the local-to-global characterization of finite restricted order. Their bound $K + H$ depended on $A$ because they invoked [HHP03] qualitatively and used an ineffective $\widehat{\mathbb{Z}}$-diagonalization for local completeness. Our Support-Peeling Inequality (Lemma 1) and Uniform Finite-Group Completeness (Lemma 4) remove both dependencies on $A$, combining with their Lemma 4 (our Lemma 5) to establish `bounded_by_order` and HHP Conjecture 1 uniformly for all $h$.

---

## Repository Layout

| File | Description | Lines |
| :--- | :--- | ---: |
| [`PROOF.md`](PROOF.md) | Complete human-readable proof | — |
| [`paper.tex`](paper.tex) | Publication-ready LaTeX preprint | — |
| [`verify_all.py`](verify_all.py) | Independent Python verifier (peeling, finite-group density, DP check of $A_3, A_4$) | — |
| [`FORUM_POST_DRAFT.md`](FORUM_POST_DRAFT.md) | Clean summary draft for `erdosproblems.com/338` and `formal-conjectures` | — |
| [`lean/Erdos338/Defs.lean`](lean/Erdos338/Defs.lean) | Verbatim `HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder` | 50 |
| [`lean/Erdos338/SupportPeeling.lean`](lean/Erdos338/SupportPeeling.lean) | Lemma 1 (Support-Peeling), Corollary 1, Lemma 2 (Finite-Group Density) | 575 |
| [`lean/Erdos338/FiniteKneser.lean`](lean/Erdos338/FiniteKneser.lean) | Self-contained Finite Kneser (2-set & $s$-fold) in finite abelian groups | 1,164 |
| [`lean/Erdos338/UniformLocal.lean`](lean/Erdos338/UniformLocal.lean) | Lemma 3 (Disjoint Pairs), Minimal Coset Rep, Lemma 4 (Uniform Completeness) | 977 |
| [`lean/Erdos338/MainCore.lean`](lean/Erdos338/MainCore.lean) | Lemma 5 (Uniform AP avoiding $F$), `bounded_by_order_of_kneser`, `hhp_2007_conjecture_1_of_kneser` | 1,241 |
| [`lean/Erdos338/InfiniteKneser.lean`](lean/Erdos338/InfiniteKneser.lean) | Self-contained Kneser (1953) Infinite Addition Theorem in $\mathbb{N}$ (`kneser_infinite_ap`) | 2,338 |
| [`lean/Erdos338/Records.lean`](lean/Erdos338/Records.lean) | Machine-checked exact order & restricted order of $A_3$ ($3, 7$) and $A_4$ ($4, 16$) | 775 |
| [`lean/Erdos338/Main.lean`](lean/Erdos338/Main.lean) | Unconditional exports (`erdos_338.variants.bounded_by_order`, `hhp_2007_conjecture_1`) | 40 |
| [`lean/CheckAxiomsAll.lean`](lean/CheckAxiomsAll.lean) | Verbatim signature check & `#print axioms` audit | 15 |
| [`lean/BUILD_TRANSCRIPT.txt`](lean/BUILD_TRANSCRIPT.txt) | Full Lean 4.32.1 + Mathlib v4.32.1 build & axiom audit log | — |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | SHA-256 checksums for all files | — |

---

## Independent Reproduction

### 1. Lean 4 + Mathlib Build & Axiom Audit
```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxiomsAll.lean
```
Expected axiom audit output:
```text
'Erdos338.erdos_338.variants.bounded_by_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.hhp_2007_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.card_ordSumset_Icc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.uniform_finite_group_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.kneser_infinite_ap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.record_f3_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos338.record_f4_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Independent Python Verification & Checksums
```bash
python3 verify_all.py
shasum -a 256 -c SHA256SUMS.txt
```
