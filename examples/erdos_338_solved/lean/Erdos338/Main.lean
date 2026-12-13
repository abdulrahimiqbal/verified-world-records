import Erdos338.MainCore
import Erdos338.InfiniteKneser
import Erdos338.Records

/-!
# Complete Machine-Checked Proof of Erdős Problem #338 (`bounded_by_order`)

This module assembles the unconditional end-to-end Lean 4 + Mathlib proofs of:

1. **`Erdos338.erdos_338.variants.bounded_by_order`** (matching
   `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/338.lean` verbatim):
   there exists `f : ℕ → ℕ` such that every asymptotic additive basis `A ⊆ ℕ` of order at
   most `h` that possesses a finite restricted order has restricted order at most `f h`.
2. **`Erdos338.hhp_2007_conjecture_1`**: resolution of Conjecture 1 of
   Hegyvári–Hennecart–Plagne (*Combin. Probab. Comput.* 16 (2007), 747–756), proving
   `k(h) < ∞` for every `h ≥ 2`.
3. **`Erdos338.record_f3_ge_7`** and **`Erdos338.record_f4_ge_16`**: explicit
   deletion-robust bases setting new lower bounds `f(3) ≥ 7` and `f(4) ≥ 16`.
-/

namespace Erdos338

/-- **Main Theorem (`erdos_338.variants.bounded_by_order`).**
The restricted order of an asymptotic additive basis `A ⊆ ℕ` (when it exists) is bounded
by a function `f(h)` depending only on the ordinary order `h`. -/
theorem erdos_338.variants.bounded_by_order :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h) :=
  bounded_by_order_of_kneser kneser_infinite_ap

/-- **Bonus Theorem 2 (Hegyvári–Hennecart–Plagne 2007, Conjecture 1).**
For every `h ≥ 2`, there exists `K₀` depending only on `h` such that for every asymptotic
basis `A ⊆ ℕ` of order `h`, the exact `K₀`-fold restricted sumset `K₀ × A` has bounded gaps. -/
theorem hhp_2007_conjecture_1 :
    ∀ h ≥ 2, ∃ K₀ : ℕ, ∀ A : Set ℕ, HasOrder A h →
      ∃ G N₀ : ℕ, ∀ n ≥ N₀, ∃ m, n ≤ m ∧ m ≤ n + G ∧
        ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card = K₀ ∧ ∑ x ∈ S, x = m :=
  hhp_2007_conjecture_1_of_kneser kneser_infinite_ap

end Erdos338
