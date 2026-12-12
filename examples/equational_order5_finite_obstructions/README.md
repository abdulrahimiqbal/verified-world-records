# Finite & Universal Structural Obstructions for the 4 Remaining Order-5 Dual Pairs in `teorth/equational_theories`

Standalone, zero-Mathlib Lean 4.36.0 formalizations proving **114+ certified structural and obstruction theorems** (nearly all depending on **zero axioms**, zero `sorry`, zero `native_decide`, zero Mathlib) for the **4 remaining finite-open Order-5 dual pairs** in `blueprint/src/chapter/order_5.tex` (Table 3):

1. **`E23357 / E23653`** ([`E23357_Structure.lean`](E23357_Structure.lean), **70 theorems**, 66 zero-axiom):
   - Exact duality, universal idempotent impossibility (`e ◇ e = e ⇒ Equation2`), universal no left- or right-fixed elements (`a ◇ b ≠ a, b`), pairwise disjointness `{y} ⊔ R(y) ⊔ Q_y`, universal `|R(u)|, |C(u)|, |Q_u| ≥ 3`, pure algebraic finite lower bound **`|G| ≥ 7`** (`e23357_fin_card_ge_7`), universal abelian 1-orbit TI impossibility, universal unique-fixed-point automorphism exclusion, mixed cyclic exclusion, and 1-orbit `1 ∉ Im(f)`.
   - Companion Modal SAT sweep ruled out **all 87 finite groups of order `2 ≤ n ≤ 29`**, all `C_{m,m}` up to `m = 8`, 100+ coset/affine actions up to `N = 122`, and all 1,192 twisted-affine rules up to `n = 19`.
2. **`E20911 / E25087`** ([`E20911_FiniteStructure.lean`](E20911_FiniteStructure.lean)):
   - Exact finite loop equivalence `R_{J⁻¹(x)} = L_x^{-2}`, zero-axiom proofs that `J` has no 1–4 cycles (`m ≥ 5`) and `L_x` has no 2-cycles, impossibility of **all 1-orbit abelian `H ∪ {c}` models for every finite abelian group `H`**, and a general `J`-automorphism equal-cycle congruence ruling out `k ∈ {1, 2, 4}` for all `m` and forcing `(k = 3 ⇒ m = 6)` (which SAT rules out at `n = 19`; exhaustive general SAT also pushed to `n ≤ 17`).
3. **`E17260 / E28740`** ([`E17260_Structure.lean`](E17260_Structure.lean), 16 theorems):
   - Exact duality, universal no-idempotent, universal no squaring 2-cycles, `C_4`-free directed graph `G_W` (no 1- or 2-cycles), and finite abelian 1-orbit TI impossibility for all `n ≥ 2`.
4. **`E23337 / E23354`** ([`E23354_Structure.lean`](E23354_Structure.lean), **18 zero-axiom theorems**):
   - Exact duality, left-fixed cube & idempotent collapse, unique idempotent & sandwich collapse, singleton-`R_2` collapse & universal `r_2 = 1` triviality, stepping lemma & `R_2`-disjointness, and **universal (finite AND infinite) abelian TI impossibility**.

## Quick Verification

```bash
lean -DwarningAsError=true E23357_Structure.lean
lean -DwarningAsError=true E20911_FiniteStructure.lean
lean -DwarningAsError=true E17260_Structure.lean
lean -DwarningAsError=true E23354_Structure.lean
```

All four files compile with exit code `0`, zero warnings, zero imports, zero `sorry`, and zero `native_decide`.

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini); all statements, axioms, and builds were independently audited and verified by the author.
