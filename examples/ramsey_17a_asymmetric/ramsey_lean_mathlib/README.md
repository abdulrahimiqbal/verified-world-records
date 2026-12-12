# Lean 4 + Mathlib Formalization of the Asymmetric Higher-Moment Book Theorem

This directory contains a complete, zero-`sorry`, zero-`native_decide`, standard-axioms-only Lean 4 + Mathlib extension on top of [`snorin239/RamseyLean`](https://github.com/snorin239/RamseyLean) proving the **Generalized Asymmetric Higher-Moment Book Potential (`|X| |Y|^\theta` for all `\theta > 0`)** directly from Mathlib's `SimpleGraph`, together with the full balanced-cut corollary, smooth descent theorem for arbitrary positive profiles `\Theta(\lambda) > 0`, diagonal Ramsey `limsup` bound, and every analytic certification lemma in `../PROOF.md` §§2–5.

## Pinned Upstream Environment

- **Upstream repository:** `https://github.com/snorin239/RamseyLean.git`
- **Pinned commit SHA:** `90e87da214701dd6eb3d56a2c7121839d8269d14`
- **Lean toolchain:** `leanprover/lean4:v4.32.1`
- **Mathlib version:** `v4.32.1`

## Module Architecture & Proved Theorems

| Module | Lines | Build Time (8 vCPU) | Key Public Theorems Proved (`0 sorry`, `0 native_decide`) |
| --- | ---: | ---: | --- |
| `RamseyLean/AsymBook.lean` | 1,520 | 15s | `exists_redDegreeRegularized_asym`, `asymBookMoment_child_ge`, `exists_asymBookSlack`, `Candidate.isGood_of_density_asym_card_product` (Generalized Theorem `t:bookmain` for all `θ > 0`) |
| `RamseyLean/AsymDescent.lean` | 1,165 | 19s | `exists_balanced_cut_density_ge` (elementary `Finset.powersetCard` double counting), `asymRamseyBound_of_redDensity` (Generalized Theorem `t:bookCor`), `asym_dense_case_uniform` (Generalized Claim `c:gen`), `uniformRamseyExpBound_of_asymDescent` (Generalized Theorem `t:general` for arbitrary `Θ > 0`), `uniformRamseyExpBound_of_constTheta_asymDescent` (Track B constant `θ = 3/4`), `ramsey_diag_root_eventually_le`, `limsup_ramsey_root_le_exp_F1` |
| `RamseyLean/AsymCertBridge.lean` | 829 | 12s | `InTwoSidedLogRegion.{mem_asymptoticRegion, convex, lower}` (Lemma 3.1), `convex_tangent_cert_interior`, `convex_tangent_cert_one` (Lemma 3.2), `analytic_tail_asymDescent` (Theorem 4.1 on `(0, r₀]`), `logAffineChord_eightCorner_cert` (Theorem 5.1 exact 8-corner concavity), `bootstrap_stage_of_tail_and_body` |
| `AxiomAudit.lean` | 33 | 5.2s | Verifies `#print axioms` on all 19 public theorems: `[propext, Classical.choice, Quot.sound]` only |

## Reproduction Commands

> **Note:** Upstream `snorin239/RamseyLean`'s root target compiles ~550 generated `Numerics/` files (taking several hours on CI). Build only the core + asymmetric targets explicitly as shown below (~1 minute with cached Mathlib `.olean`s):

```bash
git clone https://github.com/snorin239/RamseyLean.git
cd RamseyLean
git checkout 90e87da214701dd6eb3d56a2c7121839d8269d14

# Copy our extension modules into the repository root
cp /path/to/ramsey_lean_mathlib/RamseyLean/AsymBook.lean RamseyLean/
cp /path/to/ramsey_lean_mathlib/RamseyLean/AsymDescent.lean RamseyLean/
cp /path/to/ramsey_lean_mathlib/RamseyLean/AsymCertBridge.lean RamseyLean/
cp /path/to/ramsey_lean_mathlib/AxiomAudit.lean .

# Fetch prebuilt Mathlib v4.32.1 .olean cache and build our targets
lake exe cache get
lake build RamseyLean.AsymBook RamseyLean.AsymDescent RamseyLean.AsymCertBridge
lake env lean AxiomAudit.lean
```

## Verbatim `#print axioms` Output

From `modal_build_transcript.txt` (`lake build` exit 0 in 55.35s; `lake env lean AxiomAudit.lean` exit 0 in 5.23s):

```text
'RamseyLean.exists_redDegreeRegularized_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.asymBookMoment_child_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.exists_asymBookSlack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.Candidate.isGood_of_density_asym_card_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.exists_balanced_cut_density_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.asymRamseyBound_of_redDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.asym_dense_case_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.uniformRamseyExpBound_of_asymDescent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.uniformRamseyExpBound_of_constTheta_asymDescent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.ramsey_diag_root_eventually_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.limsup_ramsey_root_le_exp_F1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.InTwoSidedLogRegion.mem_asymptoticRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.InTwoSidedLogRegion.convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.InTwoSidedLogRegion.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.convex_tangent_cert_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.convex_tangent_cert_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.analytic_tail_asymDescent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.logAffineChord_eightCorner_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyLean.bootstrap_stage_of_tail_and_body' depends on axioms: [propext, Classical.choice, Quot.sound]
```
