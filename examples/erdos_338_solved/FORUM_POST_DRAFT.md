# Draft Forum Post / Proof Claim for `erdosproblems.com/338` & `formal-conjectures`

**Target:** `erdos_338.variants.bounded_by_order` on [`erdosproblems.com/338`](https://www.erdosproblems.com/338) (`FormalConjectures/ErdosProblems/338.lean`)

---

## Summary (for `erdosproblems.com/forum/thread/338/proof-claims`)

We prove affirmatively that the restricted order of an asymptotic additive basis $A \subseteq \mathbb{N}$ (when it exists) can be bounded solely in terms of its ordinary order $h$:

$$\exists f : \mathbb{N} \to \mathbb{N},\quad \forall A \subseteq \mathbb{N},\; \forall h \in \mathbb{N},\quad \operatorname{ord}(A) \le h \;\wedge\; \operatorname{ord}_R(A) < \infty \;\implies\; \operatorname{ord}_R(A) \le f(h).$$

The entire proof—including self-contained formalizations of both finite Kneser's theorem and Kneser's 1953 infinite addition theorem in $\mathbb{N}$—has been formally verified end-to-end in **Lean 4.32.1 + Mathlib v4.32.1** (7,175 lines, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), matching the verbatim statement of `Erdos338.erdos_338.variants.bounded_by_order` in `google-deepmind/formal-conjectures`.

### Proof Outline (building on Chen–Yang–Zhao, `arXiv:2611.33191`)

Recently, Chen, Yang, and Zhao (`arXiv:2611.33191`, Nov 2026) resolved the finite-deletion questions on `#338` and established the local-to-global principle. Their bound $K + H$ depended on $A$ in two places: (i) invoking [HHP03] qualitatively for $\underline{d}(R_h(A)) > 0$, and (ii) using a non-effective $\widehat{\mathbb{Z}}$-diagonalization (`Theorem 3`) to obtain uniform local completeness $H$. We replace both with uniform arguments depending only on $h$:

1. **Support-Peeling Inequality (Lemma 1, 6 lines):** For every $A \subseteq \mathbb{N}$ and all $h, N \in \mathbb{N}$,
   $$|S_h(A) \cap [0, N]| \le \sum_{r=0}^h \binom{h}{r} |R_r(A) \cap [0, N]| \le 2^h |R_h(A) \cap [0, N]|.$$
   In particular, every asymptotic basis $A$ of order $h \ge 1$ satisfies $\underline{d}(R_h(A)) \ge 2^{-h}$ uniformly in $A$.
2. **Uniform Finite-Group Completeness (Lemma 4):** In any single finite cyclic group $\mathbb{Z}/M\mathbb{Z}$ with infinite residue classes $S \ne \emptyset$ and finite exception tokens $\mathcal{E}$, lifting to an eventually periodic basis and applying Lemma 1 gives $|\mathcal{R}_h(S, \mathcal{E})| \ge 2^{-h} M$. Because there is no scale oscillation in a single finite group, a downward density-vs-collision cascade paired with finite Kneser's addition theorem and minimal coset representatives yields an explicit universal bound $H(h)$ (independent of $M$ and $A$) such that $\mathcal{R}_{H(h)}(S, \mathcal{E}) = \mathbb{Z}/M\mathbb{Z}$.
3. **Assembly (via Chen–Yang–Zhao Lemma 4):** Tracking parameter dependence in Lemma 4 of `arXiv:2611.33191` with $\alpha_h = 2^{-(h+1)}$ and $b = H(h)$ gives $K = K(h, H(h))$ depending only on $h$, hence $\operatorname{ord}_R(A) \le K(h, H(h)) + H(h) =: f(h)$.

### Bonus Corollaries Also Formally Verified in Lean 4

- **Hegyvári–Hennecart–Plagne (2007) Conjecture 1:** Applying Step 3 with $b = 0$ immediately proves $k(h) \le K(h, 0) < \infty$ for all $h \ge 2$ (`Erdos338.hhp_2007_conjecture_1`).
- **Improved Explicit Lower Bounds:**
  - $f(3) \ge 7$ via $A_3 = \{3, 10\} \cup \{12q : q \ge 1\} \cup \{12q + 1 : q \ge 1\}$ (`Erdos338.record_f3_ge_7`, improving Patrick White's July 2026 record of $6$ at $M = 10$).
  - $f(4) \ge 16$ via $A_4 = \{3, 10, 28\} \cup \{30q : q \ge 1\} \cup \{30q + 1 : q \ge 1\}$ (`Erdos338.record_f4_ge_16`, improving Bitter Lemma's August 2026 record of $9$).

### Public Verification Repository
- Complete Lean 4 + Mathlib source, LaTeX preprint (`paper.tex`), human proof (`PROOF.md`), build transcript, and independent Python verifier:
  `https://github.com/abdulrahimiqbal/verified-world-records/tree/main/examples/erdos_338_solved`

*AI-usage disclosure:* AI assistance was used during proof exploration and Lean 4 formalization; every claim is fully machine-checked by the Lean 4 kernel with zero `sorry` and standard axioms only.
