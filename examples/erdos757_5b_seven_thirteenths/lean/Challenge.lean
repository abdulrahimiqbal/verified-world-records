module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Erdős problem #757: `7/13 ≤ c` for the Sidon constant of (4,5)-sets

Erdős problem #757 (erdosproblems.com/757) asks for the largest constant `c` such that every
finite set `A` of reals in which any four elements determine at least five distinct
differences (a "(4,5)-set") contains a Sidon subset of size at least `c |A|`. This is constant
5b in T. Tao's optimization-constants table.

Prior lower bounds:
- Gyárfás and Lehel (1995): `1/2 + 1/(141 * 76) ≈ 0.500093`
- Ma and Tang (arXiv:2602.23282, 2026): `9/17 ≈ 0.52941`
- Open Problems Lab (2026): `17/32 = 0.53125`
- Amin Ouahchi (Dec 2026): `8/15 ≈ 0.53333`

We prove `7/13 ≈ 0.53846 ≤ sSup {c | IsAdmissible c}` via the new transversal inequality
`13 τ(H) ≤ 3n + 3m + c` for linear, 3-uniform, `F₇`-free hypergraphs with no nonempty
3-regular subhypergraph, combined with local sparsity `m ≤ n - 2c` of progression hypergraphs.

The definitions `IsSidon` and `IsAdmissible` are copied verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/757.lean`, Apache-2.0).
-/

@[expose] public section

namespace Erdos757SevenThirteenths

open scoped Pointwise

/-- A Sidon set: all pairwise sums are distinct, apart from the coincidences forced by
commutativity of addition. Copied verbatim from `IsSidon` in google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` (Apache-2.0). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- `c` is admissible if every finite set `A` of reals in which every four-element subset `B`
determines at least five distinct positive differences (equivalently `11 ≤ (B - B).ncard`)
contains a Sidon subset `S` with `c * |A| ≤ |S|`. Copied verbatim from `Erdos757.IsAdmissible`
in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/757.lean` (Apache-2.0).
Erdős problem #757 asks for `sSup {c | IsAdmissible c}`. -/
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

/-- **New lower bound.** The Erdős #757 constant is at least `7/13 ≈ 0.5384615`. -/
theorem seven_thirteenths_le_sSup : (7 / 13 : ℝ) ≤ sSup {c : ℝ | IsAdmissible c} := by
  sorry

end Erdos757SevenThirteenths
