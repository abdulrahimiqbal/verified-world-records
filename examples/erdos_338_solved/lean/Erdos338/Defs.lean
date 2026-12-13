import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem #338 — Shared Definitions

Definitions of `HasOrder`, `HasRestrictedOrder`, `basisOrder`, and `restrictedOrder`
matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/338.lean`
verbatim.
-/

namespace Erdos338

open Filter

/-- `HasOrder A h` means that every sufficiently large natural number is a sum of at most
`h` elements of `A`, with repetition allowed. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- `HasRestrictedOrder A t` means that every sufficiently large natural number is a sum of
at most `t` distinct elements of `A`. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- The order of `A`: the least `h` with `HasOrder A h`, or `⊤` if `A` is not a basis. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- The restricted order of `A`: the least `t` with `HasRestrictedOrder A t`, or `⊤` if none. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- Ordinary `r`-fold sumset (at most `r` summands from `A`, repetition allowed). -/
def ordSumset (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ r ∧ S.sum = m}

/-- Restricted `r`-fold sumset (at most `r` distinct summands from `A`). -/
def resSumset (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ r ∧ ∑ x ∈ S, x = m}

/-- Iterated sumset of a list of subsets of `ℕ`. -/
def listSumset : List (Set ℕ) → Set ℕ
  | [] => {0}
  | X :: Xs => {z : ℕ | ∃ x ∈ X, ∃ y ∈ listSumset Xs, z = x + y}

end Erdos338
