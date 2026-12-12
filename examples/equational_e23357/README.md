# Countably Infinite Magma Model for Order-5 Equations 23357 & 23653

Standalone, zero-Mathlib Lean 4.36.0 formalization proving that the order-5 dual pair **Equation 23357** and **Equation 23653** admits a countably infinite (hence nontrivial) magma model:

$$\text{Equation 23357}: \qquad x = \bigl((y \diamond x) \diamond y\bigr) \diamond \bigl(x \diamond (y \diamond z)\bigr)$$
$$\text{Equation 23653}: \qquad x = \bigl((y \diamond z) \diamond x\bigr) \diamond \bigl(z \diamond (x \diamond z)\bigr)$$

In `teorth/equational_theories` (`blueprint/src/chapter/order_5.tex`, Table 3, lines 50–59), **E23357 / E23653** was the **sole remaining order-5 dual pair** for which neither a nontrivial finite model nor a nontrivial infinite model was known. With this proof, **nontrivial infinite models are now known for all 8 equations of Table 3**, completing the **infinite-model classification of all 57,882 equations of order 5 (57,882 / 57,882)** (only the existence of nontrivial *finite* models remains open for the 4 dual pairs in Table 3).

## Construction Overview

- **Carrier**: Free binary trees with unary spine `inductive T | e | k : T → T | p : T → T → T`, carrying an explicit injection `tower : Nat → T` (`tower_injective`, zero axioms) and nontriviality witness `T.e ≠ T.k T.e`.
- **Stratified relational decoding**: `CodeN : Nat → T → T → T → Prop` with `StepN n a b o := o = T.p a b ∨ CodeN n a b o`, `Code q s x := ∃ n, CodeN n q s x`, and total magma operation `op a b := if h : ∃ o, Code a b o then Classical.choose h else T.p a b` (and exact dual `opDual a b := op b a`, for which `equation23653 x y z` is definitionally `equation23357 x z y`).
- **Core invariants**: Non-circular stage induction `inv_all` establishing 18 unary structural invariants (including the 3-way exclusive `raw_sand` / `u_hit` / `q_hit` decomposition `struct3`), pairwise row exclusions (`no_row_L1`, `no_row_L2`, `no_sh_same_out_M`), `q_hit` witness characterization (`CoaProp`, `qh_sh` exclusion), and the closed `UhShProp` dichotomy — yielding global determinism `code_unique` and single-step verification of `equation23357` and `equation23653`.

## Contents

- [`E23357_E23653_InfiniteModel.lean`](E23357_E23653_InfiniteModel.lean): Standalone zero-Mathlib Lean 4.36.0 proof (3,229 lines, zero imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests.

## Quick Verification

```bash
lean -DwarningAsError=true E23357_E23653_InfiniteModel.lean
```

And to verify exact theorem types and axioms against the compiled `.olean`:

```bash
lean -o E23357_E23653_InfiniteModel.olean -DwarningAsError=true E23357_E23653_InfiniteModel.lean
LEAN_PATH=. lean --stdin <<'EOF'
import E23357_E23653_InfiniteModel
#check @E23357_has_nontrivial_model
#check @E23653_has_nontrivial_model
#check @exists_infinite_model_Equation23357
#check @exists_infinite_model_Equation23653
#print axioms E23357_has_nontrivial_model
#print axioms E23653_has_nontrivial_model
#print axioms exists_infinite_model_Equation23357
#print axioms exists_infinite_model_Equation23653
EOF
```

Expected output: exit code `0`, zero warnings, and all four exported theorems depend only on `[propext, Classical.choice, Quot.sound]`:
- `E23357_has_nontrivial_model : ∃ M op, (∃ a b, a ≠ b) ∧ ∀ x y z, x = op (op (op y x) y) (op x (op y z))`
- `E23653_has_nontrivial_model : ∃ M op, (∃ a b, a ≠ b) ∧ ∀ x y z, x = op (op (op y z) x) (op z (op x z))`
- `exists_infinite_model_Equation23357 : ∃ M op f, (∀ m n, f m = f n → m = n) ∧ ∀ x y z, x = op (op (op y x) y) (op x (op y z))`
- `exists_infinite_model_Equation23653 : ∃ M op f, (∀ m n, f m = f n → m = n) ∧ ∀ x y z, x = op (op (op y z) x) (op z (op x z))`

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (model discovery, invariant synthesis, and standalone Lean 4.36.0 formalization); all statements, axioms, and builds were independently checked and verified by the author.
