# Countably Infinite Magma Model for Order-5 Equations 9663 & 36487

Standalone, zero-Mathlib Lean 4.36.0 formalization proving that the order-5 dual pair **Equation 9663** and **Equation 36487** admits a countably infinite (hence nontrivial) magma model:

$$\text{Equation 9663}: \qquad x = y \diamond \bigl((z \diamond y) \diamond (x \diamond (x \diamond y))\bigr)$$
$$\text{Equation 36487}: \qquad x = \bigl(((y \diamond x) \diamond x) \diamond (y \diamond z)\bigr) \diamond y$$

Combined with the previously established finite triviality of E9663 / E36487, this proves both equations are **Austin laws** and completes the classification of **Table 20.2** of `teorth/equational_theories` (`blueprint/src/chapter/order_5.tex`, line 72) — the last open dual pair of Table 20.2 (96/96 equations now classified: 94 Austin laws + 2 universally trivial).

## Construction Overview

- **Carrier**: Free binary trees with unary spine `inductive T | e | k : T → T | p : T → T → T`, carrying an explicit injection `iterK : Nat → T` (`iterK_inj`, zero axioms) and nontriviality witness `T.e ≠ T.k T.e`.
- **Stratified relational decoding**: `CodeN : Nat → T → T → T → Prop` with `StepN n a b o := o = p a b ∨ CodeN n a b o`, `Code y d x := ∃ n, CodeN n y d x`, and total magma operation `op a b := if h : ∃ o, Code a b o then Classical.choose h else p a b` (and exact dual `dualOp a b := op b a`).
- **Core invariants**: 7-part strong induction `inv_all` (`sz_bound`, `no_selfR`, `no_sym`, `dbl_raw`, `step_R_props`, `no_hh_dblR`, `zeus`), followed by `super_zeus`, determinism `code_unique`, and exhaustive conflict-freedom `no_d_hit` establishing `T.eq9663` and `T.eq36487` identically for all `x y z : T`.

## Contents

- [`E9663_E36487_InfiniteModel.lean`](E9663_E36487_InfiniteModel.lean): Standalone zero-Mathlib Lean 4.36.0 proof (5,290 lines, zero imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests.

## Quick Verification

```bash
lean -DwarningAsError=true E9663_E36487_InfiniteModel.lean
```

And to verify exact theorem types and axioms against the compiled `.olean`:

```bash
lean -o E9663_E36487_InfiniteModel.olean -DwarningAsError=true E9663_E36487_InfiniteModel.lean
LEAN_PATH=. lean --stdin <<'EOF'
import E9663_E36487_InfiniteModel
#check @E9663Model.exists_infinite_model_Equation9663
#check @E9663Model.exists_infinite_model_Equation36487
#print axioms E9663Model.exists_infinite_model_Equation9663
#print axioms E9663Model.exists_infinite_model_Equation36487
EOF
```

Expected output: exit code `0`, zero warnings, and:
- `E9663Model.exists_infinite_model_Equation9663 : ∃ G mul f, (∀ (m n : Nat), f m = f n → m = n) ∧ ∀ (x y z : G), x = mul y (mul (mul z y) (mul x (mul x y)))` — axioms: `[propext, Classical.choice, Quot.sound]`
- `E9663Model.exists_infinite_model_Equation36487 : ∃ G mul f, (∀ (m n : Nat), f m = f n → m = n) ∧ ∀ (x y z : G), x = mul (mul (mul (mul y x) x) (mul y z)) y` — axioms: `[propext, Classical.choice, Quot.sound]`

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (model discovery, invariant synthesis, and standalone Lean 4.36.0 formalization); all statements, axioms, and builds were independently checked and verified by the author.
