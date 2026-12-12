import E757SevenThirteenths.Basic
import E757SevenThirteenths.Bridge
import E757SevenThirteenths.Claim46
import E757SevenThirteenths.TypeA

/-!
# Erdős Problem #757: `7/13 ≤ c` — Complete Machine-Verified Proof

Proves `Erdos757SevenThirteenths.seven_thirteenths_le_sSup`, matching `Challenge.lean`
and the verbatim `google-deepmind/formal-conjectures` statement of Erdős Problem #757.

Architecture:
1. `E757SevenThirteenths.Basic`: Class `𝒦` (linear, 3-uniform, `F₇`-free, `No3Reg`),
   potential `φ(E) = 3n + 3m + c - 13τ`, `Good`, `MinCounter`, Lemmas 1a–1c, Lemma 2,
   Super-Lemma 3 (`no_light_bridge`), Cut-Vertex Lemma (`no_light_cut_vertex`), and
   Adjacent-Pair Compatibility Lemma (`adj_pair_compat`).
2. `E757SevenThirteenths.Claim4Base` + `Claim46`: 100% pure-math proof of `no_leaf`
   (no minimum counterexample has a leaf; zero case tables).
3. `E757SevenThirteenths.TypeIIITable` + `TypeA`: Elimination of leafless minimum
   counterexamples (`typeA_impossible`), using pure-kernel `decide` for the 816 Type-III
   7-edge configurations and Gallai + `No3Reg` walk contradiction.
4. `E757SevenThirteenths.Bridge`: Ma–Tang reduction from `(4,5)`-sets to `𝒦` (`apEdges_no3Reg`,
   `apEdges_inK`, `seven_thirteenths_le_sSup_of_main`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace E757SevenThirteenths

variable {α : Type*} [DecidableEq α]

/-- No minimum counterexample to `Good` exists in `𝒦`. -/
theorem no_minCounter [Infinite α] (H : Finset (Finset α)) : ¬ MinCounter H :=
  fun hH => typeA_impossible hH (no_leaf hH)

/-- Every hypergraph `E ∈ 𝒦` satisfies `Good E`. -/
theorem good_of_inK [Infinite α] (E : Finset (Finset α)) (hE : InK E) : Good E := by
  induction h : E.card using Nat.strong_induction_on generalizing E with
  | _ m ih =>
    by_contra hnot
    exact no_minCounter E ⟨hE, hnot, fun K hK hlt => ih K.card (h ▸ hlt) K hK rfl⟩

/-- **Main Theorem**: `0 ≤ 3n + 3m + c - 13τ` for every hypergraph in `𝒦`. -/
theorem main_theorem [Infinite α] (E : Finset (Finset α)) (hE : InK E) : 0 ≤ phi E :=
  (good_of_inK E hE).1

/-- **Main Transversal Inequality**: `13 τ(E) ≤ 3n + 3m + c` for every hypergraph in `𝒦`. -/
theorem main_ineq [Infinite α] (E : Finset (Finset α)) (hE : InK E) :
    13 * tau E ≤ 3 * (verts E).card + 3 * E.card + ncomp E := by
  have h := main_theorem E hE
  unfold phi at h
  omega

end E757SevenThirteenths

namespace Erdos757SevenThirteenths

/-- **New lower bound for Erdős Problem #757**: the Sidon density constant of `(4,5)`-sets
is at least `7/13 ≈ 0.5384615`. Matches `Challenge.lean` verbatim. -/
theorem seven_thirteenths_le_sSup : (7 / 13 : ℝ) ≤ sSup {c : ℝ | IsAdmissible c} := by
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  exact seven_thirteenths_le_sSup_of_main (fun E hE => E757SevenThirteenths.main_theorem E hE)

end Erdos757SevenThirteenths
