# Erdős Problem #757 (`5b`): New World-Record Lower Bound `7/13 ≈ 0.53846`

**Author:** Rahim Iqbal  
**Date:** December 2026  
**Theorem:** Every finite $(4,5)$-set $A \subset \mathbb{R}$ contains a Sidon subset of cardinality at least $\frac{7}{13}|A|$ (improving the prior record $\frac{8}{15} \approx 0.53333$ by `[Ou2026]` and closing **23.1%** of the remaining gap to the upper bound $\frac{5}{9} \approx 0.55556$).

## Summary of Results

We prove the sharp transversal inequality
$$13\,\tau(H) \le 3n(H) + 3m(H) + c(H)$$
for every hypergraph $H$ in the class $\mathcal{K}$ of finite, linear, $3$-uniform, $F_7$-free hypergraphs with **no nonempty $3$-regular subhypergraph** (`No3Reg`). Because the $3$-term arithmetic progression hypergraph $H_A$ of any $(4,5)$-set $A$ lies in $\mathcal{K}$ (a 5-line consequence of Ma–Tang's sparsity bound $m(Q) \le n(Q) - 2c(Q)$) and satisfies $m(H_A) \le n(H_A) - 2c(H_A)$, we obtain:
$$13\,\tau(H_A) \le 6n(H_A) - 5c(H_A) \implies h(A) = |A| - \tau(H_A) \ge \frac{7}{13}|A| + \frac{5}{13}c(H_A) \ge \frac{7}{13}|A|.$$

### Key Highlights
- **100% Pure-Math Leafy Branch (Zero Case Tables in Claim 4.6):** Using two new structural lemmas in class $\mathcal{K}$ — the **Cut-Vertex Lemma for Light Components** (`no_light_cut_vertex`) and the **Adjacent-Pair Compatibility Lemma** (`adj_pair_compat`) — the entire leafy minimum-counterexample elimination (`Claim4Base.lean` + `Claim46.lean`) is closed purely mathematically with zero local configuration search.
- **Minimal Finite Kernel Check:** The only finite enumeration in the entire proof is the elementary Type-III $(10,7,1,4)$ classification (`816 = 720 + 96` linear $7$-edge hypergraphs in `4` orbits, covering all `420` disjoint-pair triples), checked both by Lean 4's pure kernel (`decide` in `TypeIIITable.lean`, zero `native_decide`) and by the standalone Python verifier `verify_typeIII.py`.
- **Complete Lean 4 Verification:** Verified in Lean `v4.37.0-rc2` + Mathlib against the verbatim `google-deepmind/formal-conjectures` statement of Erdős Problem #757 (`Erdos757SevenThirteenths.seven_thirteenths_le_sSup`), with **zero `sorry`**, **zero `native_decide`**, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Repository Contents

| File | Description |
| ---- | ----------- |
| `paper.tex` | Self-contained mathematical paper proving Theorem 1 ($13\tau \le 3n + 3m + c$ on $\mathcal{K}$) and Corollary 2 ($C_{5b} \ge 7/13$). |
| `verify_typeIII.py` | Independent <1s Python verifier checking all 816 Type-III hypergraphs, 4 orbits, and $4 \times 420$ disjoint-pair transversal covers. |
| `lean/Challenge.lean` | Verbatim `google-deepmind/formal-conjectures` definitions (`IsSidon`, `IsAdmissible`) and target theorem `seven_thirteenths_le_sSup`. |
| `lean/Solution.lean` | Complete machine-verified proof of `Erdos757SevenThirteenths.seven_thirteenths_le_sSup`. |
| `lean/E757SevenThirteenths/Basic.lean` | Core class $\mathcal{K}$, potential $\varphi = 3n + 3m + c - 13\tau$, Lemmas 1a–1c, Lemma 2, `no_light_bridge`, `no_light_cut_vertex`, `adj_pair_compat`. |
| `lean/E757SevenThirteenths/Bridge.lean` | Ma–Tang `(4,5)`-set bridge, `apEdges_no3Reg`, `apEdges_inK`, `seven_thirteenths_le_sSup_of_main`. |
| `lean/E757SevenThirteenths/Claim4Base.lean` | Claims 4.1–4.5 (including pure-math `H₃_no3Reg`). |
| `lean/E757SevenThirteenths/Claim46.lean` | Pure-math proof of Claim 4.6 and `no_leaf`. |
| `lean/E757SevenThirteenths/TypeIIITable.lean` | Pure-kernel `decide` verification of all 816 Type-III candidates and $4 \times 420$ covers. |
| `lean/E757SevenThirteenths/TypeA.lean` | Complete elimination of leafless minimum counterexamples (`typeA_impossible`). |

## How to Verify

```bash
# 1. Independent Python check of the Type-III table (< 1 second)
python3 verify_typeIII.py

# 2. Full Lean 4 verification (Lean v4.37.0-rc2 + Mathlib)
cd lean
lake exe cache get
lake build Solution
```

## AI Disclosure

The discovery of the class-$\mathcal{K}$ tightening ($13\tau \le 3n + 3m + c$), the pure-math Cut-Vertex and Adjacent-Pair Compatibility proofs (including the table-free Claim 4.6 closure), the Type-III certificate search, the Lean 4 formalization, and the write-up were developed with AI assistance (Google Antigravity / Gemini) under the direction of Rahim Iqbal. Every claim of the main theorem is machine-checked end-to-end by the Lean 4 kernel with zero `sorry` and zero `native_decide`.
