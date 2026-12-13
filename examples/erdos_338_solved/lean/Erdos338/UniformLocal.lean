import Erdos338.SupportPeeling
import Erdos338.FiniteKneser
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Erdős Problem #338 — Uniform Finite-Group Completeness (Lemmas 3 & 4)

This file proves:
1. `finite_group_disjoint_pairs` (Lemma 3): Pure-`ℕ` counting inequality for `D_{r, Q} ⊆ ZMod M`:
   `m ^ 2 ≤ M * D.card + r * (4 * Q - 3) * e * M`.
2. `minimal_coset_rep`: Every element of `ZMod M` has a coset representative modulo `H` of
   length at most `Fintype.card (ZMod M ⧸ H) - 1`.
3. `uniform_finite_group_completeness` (Lemma 4): Explicit pure-`ℕ` universal constant
   `H_local h` depending ONLY on `h` such that `grpRes S val (H_local h) = Finset.univ`.
-/

namespace Erdos338

open scoped BigOperators Pointwise

/-! ### Section 0: Small Indexing & Pigeonhole Helpers -/

/-- Concatenate two `Fin`-indexed functions without extra imports. -/
private def concatFin {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
    Fin (a + b) → α :=
  fun i => if h : (i : ℕ) < a then f ⟨i, h⟩ else g ⟨(i : ℕ) - a, by omega⟩

private lemma concatFin_mem {α : Type*} {a b : ℕ} {P : α → Prop}
    {f : Fin a → α} {g : Fin b → α}
    (hf : ∀ i, P (f i)) (hg : ∀ j, P (g j)) :
    ∀ k, P (concatFin f g k) := by
  intro k
  dsimp [concatFin]
  split_ifs
  · exact hf _
  · exact hg _

private lemma sum_concatFin {G : Type*} [AddCommMonoid G] {a b : ℕ}
    (f : Fin a → G) (g : Fin b → G) :
    ∑ k : Fin (a + b), concatFin f g k = (∑ i : Fin a, f i) + (∑ j : Fin b, g j) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [concatFin]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [concatFin]

/-- If `P 0` holds and `¬ P Q`, there exists a maximal `t < Q` with `P t ∧ ¬ P (t + 1)`. -/
lemma exists_maximal_step {P : ℕ → Prop} {Q : ℕ} (h0 : P 0) (hQ : ¬ P Q) :
    ∃ t < Q, P t ∧ ¬ P (t + 1) := by
  induction Q with
  | zero => exact absurd h0 hQ
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hQ⟩
    · rcases ih hm with ⟨t, ht, hPt, hPnot⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, hPt, hPnot⟩

/-- Pigeonhole for pairwise disjoint finsets: if `G : Fin Q → Finset ι` are pairwise disjoint
and `W.card < Q`, then some `G k` is disjoint from `W`. -/
lemma exists_disjoint_of_pairwise_disjoint {ι : Type*} [DecidableEq ι] {Q : ℕ}
    (G : Fin Q → Finset ι) (hpair : Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂)))
    (W : Finset ι) (hW : W.card < Q) :
    ∃ k : Fin Q, Disjoint (G k) W := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∀ k : Fin Q, ∃ u : ι, u ∈ G k ∧ u ∈ W := by
    intro k
    exact Finset.not_disjoint_iff.mp (hall k)
  choose u huG huW using hex
  have hinj : Function.Injective u := by
    intro k₁ k₂ heq
    by_contra hne
    have hdisj := hpair hne
    exact Finset.disjoint_left.mp hdisj (huG k₁) (heq ▸ huG k₂)
  have hsub : Finset.univ.image u ⊆ W := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact huW k
  have hle : Q ≤ W.card := by
    calc Q = (Finset.univ : Finset (Fin Q)).card := by simp
      _ = (Finset.univ.image u).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ W.card := Finset.card_le_card hsub
  omega

/-- Unpack membership in `nsum s D` into an explicit `Fin s`-indexed sum. -/
private lemma mem_nsum_iff_exists_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) :
    ∀ (s : ℕ) (y : G), y ∈ nsum s D →
      ∃ d : Fin s → G, (∀ i, d i ∈ D) ∧ ∑ i : Fin s, d i = y := by
  intro s
  induction s with
  | zero =>
    intro y hy
    rw [nsum_zero, Finset.mem_singleton] at hy
    subst hy
    exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k ih =>
    intro y hy
    rcases Finset.mem_add.mp hy with ⟨x, hxD, z, hz, rfl⟩
    rcases ih z hz with ⟨d, hdD, hdsum⟩
    refine ⟨Fin.cons x d, ?_, ?_⟩
    · intro i
      refine Fin.cases hxD (fun j => hdD j) i
    · rw [Fin.sum_univ_succ]
      simp [hdsum]

/-! ### Section 1: Lemma 3 (Finite-Group Disjoint-Pairs Lemma) -/

/-- `grpDisjointReps S val r Q` (`D_{r, Q} ⊆ ZMod M`) is the set of elements admitting `Q`
representations `(a_k, s_k, G_k)` of length `a_k + G_k.card ≤ 2 * r` whose token sets
`G_1, ..., G_Q : Finset ι` are pairwise disjoint. -/
noncomputable def grpDisjointReps {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r Q : ℕ) : Finset (ZMod M) := by
  classical
  exact Finset.univ.filter fun n =>
    ∃ (a : Fin Q → ℕ) (s : ∀ k : Fin Q, Fin (a k) → ZMod M) (G : Fin Q → Finset ι),
      (∀ k i, s k i ∈ S) ∧
      (∀ k, a k + (G k).card ≤ 2 * r) ∧
      (∀ k, (∑ i, s k i) + ∑ u ∈ G k, val u = n) ∧
      Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂))

lemma mem_grpDisjointReps {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    {S : Finset (ZMod M)} {val : ι → ZMod M} {r Q : ℕ} {n : ZMod M} :
    n ∈ grpDisjointReps S val r Q ↔
      ∃ (a : Fin Q → ℕ) (s : ∀ k : Fin Q, Fin (a k) → ZMod M) (G : Fin Q → Finset ι),
        (∀ k i, s k i ∈ S) ∧
        (∀ k, a k + (G k).card ≤ 2 * r) ∧
        (∀ k, (∑ i, s k i) + ∑ u ∈ G k, val u = n) ∧
        Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂)) := by
  classical
  simp [grpDisjointReps]

lemma zero_mem_grpDisjointReps {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r Q : ℕ) :
    (0 : ZMod M) ∈ grpDisjointReps S val r Q := by
  rw [mem_grpDisjointReps]
  exact ⟨fun _ => 0, fun _ => Fin.elim0, fun _ => ∅,
    fun _ i => i.elim0, fun _ => by simp, fun _ => by simp,
    fun _ _ _ => Finset.disjoint_empty_left ∅⟩

/-- **Lemma 3 (Finite-Group Disjoint-Pairs Lemma):**
For `1 ≤ r` and `1 ≤ Q`, putting `m = (grpRes S val r).card`,
`e = (grpRes S val (r - 1)).card`, and `D = grpDisjointReps S val r Q`,
`m ^ 2 ≤ M * D.card + r * (4 * Q - 3) * e * M`. -/
theorem finite_group_disjoint_pairs {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r Q : ℕ) (_hr : 1 ≤ r) (hQ : 1 ≤ Q) :
    (grpRes S val r).card ^ 2 ≤
      M * (grpDisjointReps S val r Q).card +
      r * (4 * Q - 3) * (grpRes S val (r - 1)).card * M := by
  classical
  set X := grpRes S val r
  set m := X.card
  set e := (grpRes S val (r - 1)).card
  set D := grpDisjointReps S val r Q
  have hM_card : Fintype.card (ZMod M) = M := ZMod.card M
  have hm_le_M : m ≤ M := by
    calc m = X.card := rfl
      _ ≤ Fintype.card (ZMod M) := Finset.card_le_univ X
      _ = M := hM_card
  -- Fix a representation (ax x, sx x, Fx x) for each x ∈ X
  have hex_rep : ∀ x : ZMod M, ∃ (a : ℕ) (s : Fin a → ZMod M) (F : Finset ι),
      x ∈ X → (∀ i, s i ∈ S) ∧ a + F.card ≤ r ∧ (∑ i, s i) + ∑ u ∈ F, val u = x := by
    intro x
    by_cases hx : x ∈ X
    · rcases mem_grpRes.mp hx with ⟨a, s, F, hs, hlen, hsum⟩
      exact ⟨a, s, F, fun _ => ⟨hs, hlen, hsum⟩⟩
    · exact ⟨0, Fin.elim0, ∅, fun h => absurd h hx⟩
  choose ax sx Fx hrep using hex_rep
  -- Step 1: Incidence bound: for each token u : ι, at most e elements y ∈ X have u ∈ Fx y
  have hinc : ∀ u : ι, (X.filter (fun y => u ∈ Fx y)).card ≤ e := by
    intro u
    let Tu := X.filter (fun y => u ∈ Fx y)
    have hsub : Tu.image (fun y => y - val u) ⊆ grpRes S val (r - 1) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
      have huFy : u ∈ Fx y := (Finset.mem_filter.mp hy).2
      rcases hrep y hyX with ⟨hs, hlen, hsum⟩
      rw [mem_grpRes]
      refine ⟨ax y, sx y, (Fx y).erase u, hs, ?_, ?_⟩
      · have hcard : ((Fx y).erase u).card = (Fx y).card - 1 := Finset.card_erase_of_mem huFy
        have hpos : 1 ≤ (Fx y).card := Finset.card_pos.mpr ⟨u, huFy⟩
        omega
      · have hsum_erase : (∑ v ∈ (Fx y).erase u, val v) + val u = ∑ v ∈ Fx y, val v :=
          Finset.sum_erase_add (Fx y) val huFy
        calc (∑ i, sx y i) + ∑ v ∈ (Fx y).erase u, val v
            = ((∑ i, sx y i) + ((∑ v ∈ (Fx y).erase u, val v) + val u)) - val u := by abel
          _ = ((∑ i, sx y i) + ∑ v ∈ Fx y, val v) - val u := by rw [hsum_erase]
          _ = y - val u := by rw [hsum]
    calc Tu.card
        = (Tu.image (fun y => y - val u)).card :=
          (Finset.card_image_of_injective Tu (sub_left_injective)).symm
      _ ≤ e := Finset.card_le_card hsub
  -- Step 2: Disjoint pairs P vs colliding pairs Bad
  let P : Finset (ZMod M × ZMod M) := (X ×ˢ X).filter (fun p => Disjoint (Fx p.1) (Fx p.2))
  let Bad : Finset (ZMod M × ZMod M) := (X ×ˢ X).filter (fun p => ¬ Disjoint (Fx p.1) (Fx p.2))
  have hP_add_Bad : P.card + Bad.card = m ^ 2 := by
    have hdisj : Disjoint P Bad := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : P ∪ Bad = X ×ˢ X := Finset.filter_union_filter_not_eq _ (X ×ˢ X)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product, sq]
  have hBad_le : Bad.card ≤ r * m * e := by
    have hsub : Bad ⊆ X.biUnion (fun x => (Fx x).biUnion
        (fun u => (X.filter (fun y => u ∈ Fx y)).image (fun y => (x, y)))) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases Finset.not_disjoint_iff.mp hp.2 with ⟨u, hu1, hu2⟩
      refine Finset.mem_biUnion.mpr ⟨p.1, hp.1.1, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨u, hu1, ?_⟩
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.2, hu2⟩, rfl⟩
    calc Bad.card
        ≤ (X.biUnion (fun x => (Fx x).biUnion
            (fun u => (X.filter (fun y => u ∈ Fx y)).image (fun y => (x, y))))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ X, ((Fx x).biUnion
            (fun u => (X.filter (fun y => u ∈ Fx y)).image (fun y => (x, y)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, ∑ u ∈ Fx x, ((X.filter (fun y => u ∈ Fx y)).image (fun y => (x, y))).card :=
          Finset.sum_le_sum (fun x _ => Finset.card_biUnion_le)
      _ ≤ ∑ x ∈ X, ∑ _u ∈ Fx x, e :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun u _ =>
            le_trans Finset.card_image_le (hinc u)))
      _ = ∑ x ∈ X, (Fx x).card * e := by
          refine Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ ∑ x ∈ X, r * e := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have := (hrep x hx).2.1
          exact Nat.mul_le_mul_right e (by omega)
      _ = m * (r * e) := by rw [Finset.sum_const, smul_eq_mul]
      _ = r * m * e := by ring
  -- Step 3: Fiber counts Pn n = {p ∈ P | p.1 + p.2 = n}
  let Pn : ZMod M → Finset (ZMod M × ZMod M) := fun n => P.filter (fun p => p.1 + p.2 = n)
  have hP_sum : P.card = ∑ n : ZMod M, (Pn n).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hPn_fst_inj : ∀ n : ZMod M, Set.InjOn Prod.fst (Pn n : Set (ZMod M × ZMod M)) := by
    intro n p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 + p₁.2 = n := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 + p₂.2 = n := (Finset.mem_filter.mp hp₂).2
    have h2eq : p₁.2 = p₂.2 := by
      have : p₁.1 + p₁.2 = p₁.1 + p₂.2 := by rw [h1, ← h2, heq]
      exact add_left_cancel this
    exact Prod.ext heq h2eq
  have hPn_snd_inj : ∀ n : ZMod M, Set.InjOn Prod.snd (Pn n : Set (ZMod M × ZMod M)) := by
    intro n p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 + p₁.2 = n := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 + p₂.2 = n := (Finset.mem_filter.mp hp₂).2
    have h1eq : p₁.1 = p₂.1 := by
      have : p₁.1 + p₁.2 = p₂.1 + p₁.2 := by rw [h1, ← h2, heq]
      exact add_right_cancel this
    exact Prod.ext h1eq heq
  have hPn_le_M : ∀ n : ZMod M, (Pn n).card ≤ M := by
    intro n
    have hsub : (Pn n).image Prod.fst ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    calc (Pn n).card
        = ((Pn n).image Prod.fst).card := (Finset.card_image_of_injOn (hPn_fst_inj n)).symm
      _ ≤ X.card := Finset.card_le_card hsub
      _ ≤ M := hm_le_M
  -- Step 4: For n ∉ D, bound (Pn n).card ≤ 4 * r * (Q - 1) * e via maximal disjoint family
  have hPn_notD : ∀ n : ZMod M, n ∉ D → (Pn n).card ≤ 4 * r * (Q - 1) * e := by
    intro n hnD
    let ValidFam : ℕ → Prop := fun t =>
      ∃ f : Fin t → ZMod M × ZMod M,
        (∀ k, f k ∈ Pn n) ∧
        Pairwise (fun k₁ k₂ => Disjoint (Fx (f k₁).1 ∪ Fx (f k₁).2) (Fx (f k₂).1 ∪ Fx (f k₂).2))
    have hV0 : ValidFam 0 := ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩
    have hVQ : ¬ ValidFam Q := by
      rintro ⟨f, hfPn, hfpair⟩
      apply hnD
      rw [mem_grpDisjointReps]
      refine ⟨fun k => ax (f k).1 + ax (f k).2,
              fun k => concatFin (sx (f k).1) (sx (f k).2),
              fun k => Fx (f k).1 ∪ Fx (f k).2,
              ?_, ?_, ?_, hfpair⟩
      · intro k i
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        exact concatFin_mem (hrep _ hfkX.1).1 (hrep _ hfkX.2).1 i
      · intro k
        dsimp only
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        have h1 := (hrep _ hfkX.1).2.1
        have h2 := (hrep _ hfkX.2).2.1
        have hu : (Fx (f k).1 ∪ Fx (f k).2).card ≤ (Fx (f k).1).card + (Fx (f k).2).card :=
          Finset.card_union_le _ _
        omega
      · intro k
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkSum : (f k).1 + (f k).2 = n := (Finset.mem_filter.mp (hfPn k)).2
        have hfkDisj : Disjoint (Fx (f k).1) (Fx (f k).2) := (Finset.mem_filter.mp hfkP).2
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        rw [sum_concatFin, Finset.sum_union hfkDisj]
        have hs1 := (hrep _ hfkX.1).2.2
        have hs2 := (hrep _ hfkX.2).2.2
        calc ((∑ i, sx (f k).1 i) + ∑ i, sx (f k).2 i) +
              ((∑ u ∈ Fx (f k).1, val u) + ∑ u ∈ Fx (f k).2, val u)
            = ((∑ i, sx (f k).1 i) + ∑ u ∈ Fx (f k).1, val u) +
              ((∑ i, sx (f k).2 i) + ∑ u ∈ Fx (f k).2, val u) := by abel
          _ = (f k).1 + (f k).2 := by rw [hs1, hs2]
          _ = n := hfkSum
    rcases exists_maximal_step hV0 hVQ with ⟨t, htQ, ⟨f, hfPn, hfpair⟩, hnot_succ⟩
    let V : Finset ι := Finset.univ.biUnion (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
    have hV_card : V.card ≤ 2 * r * (Q - 1) := by
      calc V.card
          ≤ ∑ k : Fin t, (Fx (f k).1 ∪ Fx (f k).2).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin t, (2 * r) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            have hfkP := (Finset.mem_filter.mp (hfPn k)).1
            have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
            have h1 := (hrep _ hfkX.1).2.1
            have h2 := (hrep _ hfkX.2).2.1
            have hu := Finset.card_union_le (Fx (f k).1) (Fx (f k).2)
            omega
        _ = t * (2 * r) := by simp
        _ ≤ (Q - 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * r * (Q - 1) := by ring
    -- Maximality: every p ∈ Pn n has some token in V
    have hPn_sub : Pn n ⊆ V.biUnion (fun u =>
        (Pn n).filter (fun p => u ∈ Fx p.1) ∪ (Pn n).filter (fun p => u ∈ Fx p.2)) := by
      intro p hp
      have hnot_disj : ¬ Disjoint (Fx p.1 ∪ Fx p.2) V := by
        intro hdisjV
        apply hnot_succ
        let f' : Fin (t + 1) → ZMod M × ZMod M :=
          fun k => if hk : (k : ℕ) < t then f ⟨k, hk⟩ else p
        refine ⟨f', ?_, ?_⟩
        · intro k
          dsimp [f']
          split_ifs
          · exact hfPn _
          · exact hp
        · intro k₁ k₂ hne
          dsimp [f']
          split_ifs with h1 h2 h3
          · exact hfpair (fun heq => hne (Fin.ext (congrArg (Fin.val (n := t)) heq)))
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
                (Finset.mem_univ (⟨(k₁ : ℕ), h1⟩ : Fin t))) hdisjV).symm
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
                (Finset.mem_univ (⟨(k₂ : ℕ), h3⟩ : Fin t))) hdisjV
          · exfalso
            apply hne
            exact Fin.ext (by omega)
      rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨u, hup, huV⟩
      refine Finset.mem_biUnion.mpr ⟨u, huV, ?_⟩
      rcases Finset.mem_union.mp hup with hu1 | hu2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hu1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hu2⟩)
    -- Bound each fiber by e + e
    have hcard_u1 : ∀ u : ι, ((Pn n).filter (fun p => u ∈ Fx p.1)).card ≤ e := by
      intro u
      have hsub : ((Pn n).filter (fun p => u ∈ Fx p.1)).image Prod.fst ⊆ X.filter (fun y => u ∈ Fx y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        have hpPn := (Finset.mem_filter.mp hp).1
        have hu1 := (Finset.mem_filter.mp hp).2
        have hpX := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpPn).1).1).1
        exact Finset.mem_filter.mpr ⟨hpX, hu1⟩
      have hinj : Set.InjOn Prod.fst (((Pn n).filter (fun p => u ∈ Fx p.1)) : Set (ZMod M × ZMod M)) :=
        (hPn_fst_inj n).mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
      calc ((Pn n).filter (fun p => u ∈ Fx p.1)).card
          = (((Pn n).filter (fun p => u ∈ Fx p.1)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (X.filter (fun y => u ∈ Fx y)).card := Finset.card_le_card hsub
        _ ≤ e := hinc u
    have hcard_u2 : ∀ u : ι, ((Pn n).filter (fun p => u ∈ Fx p.2)).card ≤ e := by
      intro u
      have hsub : ((Pn n).filter (fun p => u ∈ Fx p.2)).image Prod.snd ⊆ X.filter (fun y => u ∈ Fx y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        have hpPn := (Finset.mem_filter.mp hp).1
        have hu2 := (Finset.mem_filter.mp hp).2
        have hpX := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpPn).1).1).2
        exact Finset.mem_filter.mpr ⟨hpX, hu2⟩
      have hinj : Set.InjOn Prod.snd (((Pn n).filter (fun p => u ∈ Fx p.2)) : Set (ZMod M × ZMod M)) :=
        (hPn_snd_inj n).mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
      calc ((Pn n).filter (fun p => u ∈ Fx p.2)).card
          = (((Pn n).filter (fun p => u ∈ Fx p.2)).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (X.filter (fun y => u ∈ Fx y)).card := Finset.card_le_card hsub
        _ ≤ e := hinc u
    calc (Pn n).card
        ≤ (V.biUnion (fun u =>
            (Pn n).filter (fun p => u ∈ Fx p.1) ∪ (Pn n).filter (fun p => u ∈ Fx p.2))).card :=
          Finset.card_le_card hPn_sub
      _ ≤ ∑ u ∈ V, ((Pn n).filter (fun p => u ∈ Fx p.1) ∪ (Pn n).filter (fun p => u ∈ Fx p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ V, (e + e) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hcard_u1 u) (hcard_u2 u))
      _ = V.card * (e + e) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * r * (Q - 1)) * (e + e) := Nat.mul_le_mul_right _ hV_card
      _ = 4 * r * (Q - 1) * e := by ring
  -- Step 5: Sum over n ∈ D and n ∉ D
  have hP_le : P.card ≤ M * D.card + 4 * r * (Q - 1) * e * M := by
    have hsplit : ∑ n : ZMod M, (Pn n).card =
        (∑ n ∈ D, (Pn n).card) + (∑ n ∈ Finset.univ \ D, (Pn n).card) := by
      have hdisj : Disjoint D (Finset.univ \ D) := Finset.disjoint_sdiff
      have hunion : D ∪ (Finset.univ \ D) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ D)
      rw [← Finset.sum_union hdisj, hunion]
    rw [hP_sum, hsplit]
    have h1 : ∑ n ∈ D, (Pn n).card ≤ D.card * M := by
      calc ∑ n ∈ D, (Pn n).card
          ≤ ∑ _n ∈ D, M := Finset.sum_le_sum (fun n _ => hPn_le_M n)
        _ = D.card * M := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ n ∈ Finset.univ \ D, (Pn n).card ≤ M * (4 * r * (Q - 1) * e) := by
      calc ∑ n ∈ Finset.univ \ D, (Pn n).card
          ≤ ∑ _n ∈ Finset.univ \ D, (4 * r * (Q - 1) * e) :=
            Finset.sum_le_sum (fun n hn => hPn_notD n (Finset.mem_sdiff.mp hn).2)
        _ = (Finset.univ \ D).card * (4 * r * (Q - 1) * e) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ M * (4 * r * (Q - 1) * e) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (Finset.univ \ D).card ≤ Fintype.card (ZMod M) := Finset.card_le_univ _
              _ = M := hM_card
    calc (∑ n ∈ D, (Pn n).card) + (∑ n ∈ Finset.univ \ D, (Pn n).card)
        ≤ D.card * M + M * (4 * r * (Q - 1) * e) := Nat.add_le_add h1 h2
      _ = M * D.card + 4 * r * (Q - 1) * e * M := by ring
  have hBad_M : Bad.card ≤ r * e * M := by
    calc Bad.card ≤ r * m * e := hBad_le
      _ ≤ r * M * e := by
          have := Nat.mul_le_mul_left r hm_le_M
          exact Nat.mul_le_mul_right e this
      _ = r * e * M := by ring
  have hQ_eq : 4 * (Q - 1) + 1 = 4 * Q - 3 := by omega
  have hcomb : 4 * r * (Q - 1) * e * M + r * e * M = r * (4 * Q - 3) * e * M := by
    calc 4 * r * (Q - 1) * e * M + r * e * M
        = r * (4 * (Q - 1) + 1) * e * M := by ring
      _ = r * (4 * Q - 3) * e * M := by rw [hQ_eq]
  linarith

/-! ### Section 2: Minimal Coset Representative Principle -/

/-- In `ZMod M`, the subsemigroup generated by `S` is already an `AddSubgroup`,
so `AddSubgroup.closure S + Σ(val) = ZMod M` yields nonnegative-length representations. -/
lemma gen_of_closure_add_subsetSums {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M)
    (hcomp : ∀ x : ZMod M, ∃ y ∈ AddSubgroup.closure (S : Set (ZMod M)),
      ∃ U : Finset ι, y + ∑ u ∈ U, val u = x) :
    ∀ x : ZMod M, ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧ (∑ i, s i) + ∑ u ∈ U, val u = x := by
  have hMpos : 1 ≤ M := NeZero.pos M
  let P : ZMod M → Prop := fun y =>
    ∃ (a : ℕ) (s : Fin a → ZMod M), (∀ i, s i ∈ S) ∧ ∑ i, s i = y
  have hP_zero : P 0 := ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
  have hP_add : ∀ {y₁ y₂}, P y₁ → P y₂ → P (y₁ + y₂) := by
    rintro y₁ y₂ ⟨a₁, s₁, hs₁, rfl⟩ ⟨a₂, s₂, hs₂, rfl⟩
    exact ⟨a₁ + a₂, concatFin s₁ s₂, concatFin_mem hs₁ hs₂, sum_concatFin s₁ s₂⟩
  have hP_nsmul : ∀ (k : ℕ) {y}, P y → P (k • y) := by
    intro k
    induction k with
    | zero => intro y _; simpa using hP_zero
    | succ m ih =>
      intro y hy
      rw [succ_nsmul]
      exact hP_add (ih hy) hy
  have hP_neg : ∀ {y}, P y → P (-y) := by
    intro y hy
    have hneg : -y = (M - 1) • y := by
      symm
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, Nat.sub_add_cancel hMpos, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hneg]
    exact hP_nsmul (M - 1) hy
  let Ssub : AddSubgroup (ZMod M) := {
    carrier := {y | P y}
    zero_mem' := hP_zero
    add_mem' := hP_add
    neg_mem' := hP_neg
  }
  have hS_le : AddSubgroup.closure (S : Set (ZMod M)) ≤ Ssub := by
    rw [AddSubgroup.closure_le]
    intro s hs
    exact ⟨1, fun _ => s, fun _ => hs, by simp⟩
  intro x
  rcases hcomp x with ⟨y, hy, U, hsum⟩
  rcases hS_le hy with ⟨a, s, hs, hysum⟩
  exact ⟨a, s, U, hs, by rw [hysum, hsum]⟩

/-- **Minimal Coset Representative Principle:** For any subgroup `H : AddSubgroup (ZMod M)`,
every `x : ZMod M` admits a representative `e₀ ∈ x + H` of length `a + U.card ≤ [G : H] - 1`. -/
theorem minimal_coset_rep {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M)
    (H : AddSubgroup (ZMod M)) [Fintype (ZMod M ⧸ H)]
    (hgen : ∀ x : ZMod M, ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧ (∑ i, s i) + ∑ u ∈ U, val u = x)
    (x : ZMod M) :
    ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧
      a + U.card ≤ Fintype.card (ZMod M ⧸ H) - 1 ∧
      ((∑ i, s i) + ∑ u ∈ U, val u) - x ∈ H := by
  classical
  let g : ℕ := Fintype.card (ZMod M ⧸ H)
  have hg_pos : 1 ≤ g := Fintype.card_pos
  let Rep : ℕ → Prop := fun m =>
    ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧ a + U.card = m ∧ ((∑ i, s i) + ∑ u ∈ U, val u) - x ∈ H
  have hex : ∃ m, Rep m := by
    rcases hgen x with ⟨a, s, U, hs, hsum⟩
    exact ⟨a + U.card, a, s, U, hs, rfl, by rw [hsum, sub_self]; exact H.zero_mem⟩
  let m : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨a, s, U, hs, hlen, hmemH⟩
  suffices hm_le : m ≤ g - 1 by
    exact ⟨a, s, U, hs, by omega, hmemH⟩
  by_contra hgt
  have hgm : g ≤ m := by omega
  -- Pack all m summands into v : Fin m → ZMod M
  let eU : Fin U.card ≃ U := U.equivFin.symm
  let v : Fin m → ZMod M := fun i =>
    if hi : (i : ℕ) < a then s ⟨i, hi⟩ else val (eU ⟨(i : ℕ) - a, by omega⟩)
  let π : ZMod M →+ ZMod M ⧸ H := QuotientAddGroup.mk' H
  let P : Fin (m + 1) → ZMod M ⧸ H := fun k =>
    π (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < (k : ℕ)), v i)
  have hcard_lt : Fintype.card (ZMod M ⧸ H) < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le hgm
  rcases Fintype.exists_ne_map_eq_of_card_lt P hcard_lt with ⟨k₁, k₂, hne, hPk⟩
  -- Ensure k₁ < k₂
  have hex_lt : ∃ p₁ p₂ : Fin (m + 1), (p₁ : ℕ) < (p₂ : ℕ) ∧ P p₁ = P p₂ := by
    by_cases hlt : (k₁ : ℕ) < (k₂ : ℕ)
    · exact ⟨k₁, k₂, hlt, hPk⟩
    · have hgt' : (k₂ : ℕ) < (k₁ : ℕ) := by
        have : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h => hne (Fin.ext h)
        omega
      exact ⟨k₂, k₁, hgt', hPk.symm⟩
  rcases hex_lt with ⟨p₁, p₂, hp_lt, hPp⟩
  -- Partition Fin m into Keep and Drop = [p₁, p₂)
  let Drop : Finset (Fin m) :=
    Finset.univ.filter (fun i => (p₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (p₂ : ℕ))
  let Keep : Finset (Fin m) :=
    Finset.univ.filter (fun i => (i : ℕ) < (p₁ : ℕ) ∨ (p₂ : ℕ) ≤ (i : ℕ))
  have hKD_disj : Disjoint Keep Drop := by
    rw [Finset.disjoint_left]
    intro i hiK hiD
    rw [Finset.mem_filter] at hiK hiD
    omega
  have hKD_union : Keep ∪ Drop = Finset.univ := by
    ext i
    simp only [Keep, Drop, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hDrop_ne : Drop.Nonempty := by
    have hp1_lt_m : (p₁ : ℕ) < m := by
      have := p₂.isLt
      omega
    exact ⟨⟨(p₁ : ℕ), hp1_lt_m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hp_lt⟩⟩
  have hKeep_lt : Keep.card < m := by
    have hsum_card : Keep.card + Drop.card = m := by
      rw [← Finset.card_union_of_disjoint hKD_disj, hKD_union, Finset.card_univ, Fintype.card_fin]
    have hpos := hDrop_ne.card_pos
    omega
  -- Show ∑ i ∈ Drop, v i ∈ H
  have hDrop_memH : (∑ i ∈ Drop, v i) ∈ H := by
    let Pref1 : Finset (Fin m) := Finset.univ.filter (fun i => (i : ℕ) < (p₁ : ℕ))
    let Pref2 : Finset (Fin m) := Finset.univ.filter (fun i => (i : ℕ) < (p₂ : ℕ))
    have hPD_disj : Disjoint Pref1 Drop := by
      rw [Finset.disjoint_left]
      intro i hi1 hiD
      rw [Finset.mem_filter] at hi1 hiD
      omega
    have hPD_union : Pref1 ∪ Drop = Pref2 := by
      ext i
      simp only [Pref1, Pref2, Drop, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsum_add : (∑ i ∈ Pref1, v i) + (∑ i ∈ Drop, v i) = ∑ i ∈ Pref2, v i := by
      rw [← Finset.sum_union hPD_disj, hPD_union]
    have hπ0 : π (∑ i ∈ Drop, v i) = 0 := by
      have h1 : π (∑ i ∈ Pref1, v i) + π (∑ i ∈ Drop, v i) = π (∑ i ∈ Pref2, v i) := by
        rw [← map_add, hsum_add]
      have h2 : π (∑ i ∈ Pref1, v i) = π (∑ i ∈ Pref2, v i) := hPp
      rw [h2] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    exact (QuotientAddGroup.eq_zero_iff _).mp hπ0
  -- Split Keep into S-indices and U-indices
  let KeepS : Finset (Fin a) :=
    Finset.univ.filter (fun i => (i : ℕ) < (p₁ : ℕ) ∨ (p₂ : ℕ) ≤ (i : ℕ))
  let KeepU : Finset (Fin U.card) :=
    Finset.univ.filter (fun j => a + (j : ℕ) < (p₁ : ℕ) ∨ (p₂ : ℕ) ≤ a + (j : ℕ))
  let embS : Fin a → Fin m := fun i => ⟨(i : ℕ), by omega⟩
  let embU : Fin U.card → Fin m := fun j => ⟨a + (j : ℕ), by omega⟩
  have hembS_inj : Function.Injective embS := fun i₁ i₂ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [embS] at this; exact this)
  have hembU_inj : Function.Injective embU := fun j₁ j₂ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [embU] at this; omega)
  have hKeep_split : Keep = KeepS.image embS ∪ KeepU.image embU := by
    ext i
    simp only [Keep, KeepS, KeepU, embS, embU, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hlt : (i : ℕ) < a
      · left; exact ⟨⟨(i : ℕ), hlt⟩, hi, Fin.ext rfl⟩
      · right
        refine ⟨⟨(i : ℕ) - a, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : a + ((i : ℕ) - a) = (i : ℕ) := by omega
        rwa [this]
    · rintro (⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩)
      · exact hi'
      · exact hj'
  have hKeep_disj_img : Disjoint (KeepS.image embS) (KeepU.image embU) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi1 with ⟨i', _, rfl⟩
    rcases Finset.mem_image.mp hi2 with ⟨j', _, heq⟩
    have := congrArg Fin.val heq
    dsimp [embS, embU] at this
    omega
  have hKeep_card_eq : KeepS.card + KeepU.card = Keep.card := by
    rw [hKeep_split, Finset.card_union_of_disjoint hKeep_disj_img,
        Finset.card_image_of_injective _ hembS_inj,
        Finset.card_image_of_injective _ hembU_inj]
  have hKeep_sum_eq : ∑ i ∈ Keep, v i = (∑ i ∈ KeepS, s i) + (∑ j ∈ KeepU, val (eU j)) := by
    rw [hKeep_split, Finset.sum_union hKeep_disj_img,
        Finset.sum_image (fun _ _ _ _ h => hembS_inj h),
        Finset.sum_image (fun _ _ _ _ h => hembU_inj h)]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hlt : ((embS i : Fin m) : ℕ) < a := i.isLt
      simp [v, embS, hlt]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ ((embU j : Fin m) : ℕ) < a := by dsimp [embU]; omega
      have hsub : ((embU j : Fin m) : ℕ) - a = (j : ℕ) := by dsimp [embU]; omega
      simp [v, embU, hnot, hsub]
  -- Also compute ∑ i : Fin m, v i = (∑ i, s i) + ∑ u ∈ U, val u
  have hAll_sum_eq : ∑ i : Fin m, v i = (∑ i : Fin a, s i) + ∑ u ∈ U, val u := by
    have hsplit_all : (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin a)).image embS ∪ (Finset.univ : Finset (Fin U.card)).image embU := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hlt : (i : ℕ) < a
      · left; exact ⟨⟨(i : ℕ), hlt⟩, Fin.ext rfl⟩
      · right; exact ⟨⟨(i : ℕ) - a, by omega⟩, Fin.ext (by dsimp [embU]; omega)⟩
    have hdisj_all : Disjoint ((Finset.univ : Finset (Fin a)).image embS)
        ((Finset.univ : Finset (Fin U.card)).image embU) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_image.mp hi1 with ⟨i', _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨j', _, heq⟩
      have := congrArg Fin.val heq
      dsimp [embS, embU] at this
      omega
    rw [hsplit_all, Finset.sum_union hdisj_all,
        Finset.sum_image (fun _ _ _ _ h => hembS_inj h),
        Finset.sum_image (fun _ _ _ _ h => hembU_inj h)]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hlt : ((embS i : Fin m) : ℕ) < a := i.isLt
      simp [v, embS, hlt]
    · have h1 : ∑ j : Fin U.card, v (embU j) = ∑ j : Fin U.card, val (eU j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hnot : ¬ ((embU j : Fin m) : ℕ) < a := by dsimp [embU]; omega
        have hsub : ((embU j : Fin m) : ℕ) - a = (j : ℕ) := by dsimp [embU]; omega
        simp [v, embU, hnot, hsub]
      rw [h1, ← Finset.sum_coe_sort U val]
      exact Fintype.sum_equiv eU (fun j => val (eU j)) (fun u : U => val u) (fun _ => rfl)
  -- Reindex KeepS and KeepU into s' and U' to contradict Nat.find_min
  let eqS : KeepS ≃ Fin KeepS.card := KeepS.equivFin
  let s' : Fin KeepS.card → ZMod M := fun i => s (eqS.symm i).1
  let U' : Finset ι := KeepU.image (fun j => (eU j : ι))
  have hU'_inj : Function.Injective (fun j : Fin U.card => (eU j : ι)) :=
    Subtype.val_injective.comp eU.injective
  have hU'_card : U'.card = KeepU.card := Finset.card_image_of_injective KeepU hU'_inj
  have hU'_sum : ∑ u ∈ U', val u = ∑ j ∈ KeepU, val (eU j) :=
    Finset.sum_image (fun _ _ _ _ h => hU'_inj h)
  have hs'_sum : ∑ i : Fin KeepS.card, s' i = ∑ i ∈ KeepS, s i := by
    symm
    rw [← Finset.sum_coe_sort KeepS s]
    exact Fintype.sum_equiv eqS (fun i : KeepS => s i.1) s' (fun i => by
      dsimp [s']; rw [Equiv.symm_apply_apply])
  have hKeep_memH : ((∑ i, s' i) + ∑ u ∈ U', val u) - x ∈ H := by
    rw [hs'_sum, hU'_sum, ← hKeep_sum_eq]
    have htot : (∑ i ∈ Keep, v i) + (∑ i ∈ Drop, v i) = (∑ i, s i) + ∑ u ∈ U, val u := by
      rw [← Finset.sum_union hKD_disj, hKD_union, hAll_sum_eq]
    have heq : (∑ i ∈ Keep, v i) - x = (((∑ i, s i) + ∑ u ∈ U, val u) - x) - (∑ i ∈ Drop, v i) := by
      rw [← htot]; abel
    rw [heq]
    exact H.sub_mem hmemH hDrop_memH
  exact Nat.find_min hex hKeep_lt ⟨KeepS.card, s', U', fun i => hs _, by omega, hKeep_memH⟩

/-! ### Section 3: Lemma 4 (Uniform Finite-Group Completeness) -/

/-- Pure-`ℕ` inverse-density cascade `localInvD h step` (where `step = h - r`), starting from
`2 ^ h` at `r = h` (`step = 0`) and stepping down to `r - 1`. -/
def localInvD (h : ℕ) : ℕ → ℕ
  | 0 => 2 ^ h
  | step + 1 =>
    let r := h - step
    let D := localInvD h step
    let s := 4 * D ^ 2
    let Q := (s - 2) + 2 * r * (s - 1) + 1
    2 * r * (4 * Q - 3) * D ^ 2

/-- Inverse density parameter `D_r` (`α_r = 1 / D_r`) for `1 ≤ r ≤ h`. -/
def localD (h r : ℕ) : ℕ := localInvD h (h - r)

/-- Number of summands `s_r = 4 * D_r ^ 2` for Kneser's theorem at level `r`. -/
def localS (h r : ℕ) : ℕ := 4 * (localD h r) ^ 2

/-- Disjoint-representation multiplicity `Q_r = (s_r - 2) + 2 * r * (s_r - 1) + 1`. -/
def localQ (h r : ℕ) : ℕ := (localS h r - 2) + 2 * r * (localS h r - 1) + 1

/-- Universal local completeness bound `H(h)` depending ONLY on `h`. -/
def H_local (h : ℕ) : ℕ :=
  max ((Finset.Icc 1 h).sup (fun r => (2 * r + 1) * localS h r))
      (2 * (4 * localQ h 1 - 3) * (localD h 1) ^ 2)

private lemma localInvD_pos (h : ℕ) : ∀ step < h, 1 ≤ localInvD h step := by
  intro step
  induction step with
  | zero =>
    intro _
    simp [localInvD]
    exact Nat.one_le_two_pow
  | succ k ih =>
    intro hk
    have hDk : 1 ≤ localInvD h k := ih (by omega)
    have hr : 1 ≤ h - k := by omega
    dsimp [localInvD]
    set D := localInvD h k
    set s := 4 * D ^ 2
    set Q := (s - 2) + 2 * (h - k) * (s - 1) + 1
    have hs : 4 ≤ s := by
      have : 1 ≤ D ^ 2 := by nlinarith
      omega
    have hQ : 1 ≤ Q := by omega
    have h4Q : 1 ≤ 4 * Q - 3 := by omega
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    have h1 : 1 ≤ 2 * (h - k) := by omega
    have h2 : 1 ≤ 2 * (h - k) * (4 * Q - 3) := Nat.mul_pos h1 h4Q
    exact Nat.mul_pos h2 hD2

lemma localD_pos {h r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) : 1 ≤ localD h r :=
  localInvD_pos h (h - r) (by omega)

lemma localD_top (h : ℕ) : localD h h = 2 ^ h := by
  simp [localD, localInvD]

lemma localD_step {h r : ℕ} (hr2 : 2 ≤ r) (hrh : r ≤ h) :
    localD h (r - 1) = 2 * r * (4 * localQ h r - 3) * (localD h r) ^ 2 := by
  unfold localQ localS localD
  have hsub1 : h - (r - 1) = (h - r) + 1 := by omega
  have hsub2 : h - (h - r) = r := by omega
  rw [hsub1]
  simp only [localInvD, hsub2]

lemma localS_ge_four {h r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) : 4 ≤ localS h r := by
  have hD := localD_pos hr1 hrh
  dsimp [localS]
  nlinarith

lemma localQ_pos (h r : ℕ) : 1 ≤ localQ h r := by
  dsimp [localQ]
  omega

/-- Greedy disjoint token selection: given `k` elements `d : Fin k → ZMod M` in
`grpDisjointReps S val r Q` and a forbidden token set `W` with `W.card + 2 * r * (k - 1) < Q`
(when `k ≥ 1`), we can pick pairwise disjoint representations avoiding `W` whose sum is `∑ d`. -/
private lemma greedy_disjoint_select {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r Q : ℕ) :
    ∀ (k : ℕ) (d : Fin k → ZMod M) (W : Finset ι),
      (∀ i, d i ∈ grpDisjointReps S val r Q) →
      (1 ≤ k → W.card + 2 * r * (k - 1) < Q) →
      ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
        (∀ i, s i ∈ S) ∧
        Disjoint U W ∧
        a + U.card ≤ 2 * r * k ∧
        (∑ i, s i) + ∑ u ∈ U, val u = ∑ i, d i := by
  intro k
  induction k with
  | zero =>
    intro d W _ _
    exact ⟨0, Fin.elim0, ∅, fun i => i.elim0, Finset.disjoint_empty_left W, by simp, by simp⟩
  | succ m ih =>
    intro d W hd hW
    have hWm : W.card + 2 * r * m < Q := by
      have := hW (by omega)
      simpa using this
    rcases ih (fun i : Fin m => d i.castSucc) W (fun i => hd i.castSucc)
      (fun hm => by
        have hle : 2 * r * (m - 1) ≤ 2 * r * m := Nat.mul_le_mul_left _ (by omega)
        omega) with ⟨a₁, s₁, U₁, hs₁, hU₁W, hlen₁, hsum₁⟩
    let W' : Finset ι := W ∪ U₁
    have hW'_card : W'.card < Q := by
      have hu := Finset.card_union_le W U₁
      dsimp only [W']
      omega
    rcases mem_grpDisjointReps.mp (hd (Fin.last m)) with ⟨aG, sG, G, hsG, hlenG, hsumG, hpairG⟩
    rcases exists_disjoint_of_pairwise_disjoint G hpairG W' hW'_card with ⟨k₀, hdisjW'⟩
    have hdisjW : Disjoint (G k₀) W := Finset.disjoint_of_subset_right Finset.subset_union_left hdisjW'
    have hdisjU₁ : Disjoint U₁ (G k₀) :=
      (Finset.disjoint_of_subset_right Finset.subset_union_right hdisjW').symm
    refine ⟨a₁ + aG k₀, concatFin s₁ (sG k₀), U₁ ∪ G k₀,
      concatFin_mem hs₁ (hsG k₀), Finset.disjoint_union_left.mpr ⟨hU₁W, hdisjW⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjU₁]
      have hk₀ := hlenG k₀
      have hmul : 2 * r * (m + 1) = 2 * r * m + 2 * r := by ring
      omega
    · rw [sum_concatFin, Finset.sum_union hdisjU₁, Fin.sum_univ_castSucc]
      calc ((∑ i, s₁ i) + ∑ i, sG k₀ i) + ((∑ u ∈ U₁, val u) + ∑ u ∈ G k₀, val u)
          = ((∑ i, s₁ i) + ∑ u ∈ U₁, val u) + ((∑ i, sG k₀ i) + ∑ u ∈ G k₀, val u) := by abel
        _ = (∑ i : Fin m, d i.castSucc) + d (Fin.last m) := by rw [hsum₁, hsumG k₀]

/-- **Lemma 4 (Uniform Finite-Group Completeness):** For every `h ≥ 1`, every `M ≥ 1`
(`[NeZero M]`), every finite token type `ι`, every `S : Finset (ZMod M)`, and `val : ι → ZMod M`,
if `S` and `val` satisfy the ordinary `h`-cover condition and generate `ZMod M`, then
`grpRes S val (H_local h) = Finset.univ`. -/
theorem uniform_finite_group_completeness {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (h : ℕ) (hh : 1 ≤ h)
    (hcover : ∀ x : ZMod M, ∃ (s : ZMod M) (j : ℕ) (y : Fin j → ZMod M),
      s ∈ S ∧ j ≤ h - 1 ∧
      (∀ i, y i ∈ S ∨ ∃ u : ι, val u = y i) ∧
      s + ∑ i, y i = x)
    (hgen : ∀ x : ZMod M, ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧ (∑ i, s i) + ∑ u ∈ U, val u = x) :
    grpRes S val (H_local h) = Finset.univ := by
  classical
  have hMpos : 0 < M := NeZero.pos M
  -- Step 1: Lemma 2 gives M ≤ localD h h * (grpRes S val h).card
  have hbase : 1 ≤ h ∧ M ≤ localD h h * (grpRes S val h).card := by
    refine ⟨hh, ?_⟩
    rw [localD_top]
    exact finite_group_resSumset_card_ge S val h hh hcover
  -- Choose least r ≥ 1 with M ≤ localD h r * (grpRes S val r).card
  let Good : ℕ → Prop := fun r => 1 ≤ r ∧ M ≤ localD h r * (grpRes S val r).card
  have hex_good : ∃ r, Good r := ⟨h, hbase⟩
  let r : ℕ := Nat.find hex_good
  have hr_spec : Good r := Nat.find_spec hex_good
  have hr1 : 1 ≤ r := hr_spec.1
  have hrh : r ≤ h := Nat.find_min' hex_good hbase
  have hrm : M ≤ localD h r * (grpRes S val r).card := hr_spec.2
  set Dr := localD h r
  set sr := localS h r
  set Qr := localQ h r
  set m := (grpRes S val r).card
  set e := (grpRes S val (r - 1)).card
  have hDr_pos : 1 ≤ Dr := localD_pos hr1 hrh
  have hsr_ge4 : 4 ≤ sr := localS_ge_four hr1 hrh
  have hQr_pos : 1 ≤ Qr := localQ_pos h r
  -- Split into Subcase A and Subcase B
  by_cases hSubA : 2 ≤ r ∨ 2 * (4 * localQ h 1 - 3) * (localD h 1) ^ 2 ≤ M
  · -- Subcase A: prove 2 * r * (4 * Qr - 3) * e * Dr ^ 2 ≤ M
    have herr_le : 2 * r * (4 * Qr - 3) * e * Dr ^ 2 ≤ M := by
      rcases hSubA with hr2 | hMlarge
      · have hnot : ¬ Good (r - 1) := Nat.find_min hex_good (by omega : r - 1 < r)
        have hlt : localD h (r - 1) * e < M := by
          by_contra hge
          push Not at hge
          exact hnot ⟨by omega, hge⟩
        rw [localD_step hr2 hrh] at hlt
        dsimp only [Dr, Qr]
        have heq : 2 * r * (4 * localQ h r - 3) * e * (localD h r) ^ 2 =
            2 * r * (4 * localQ h r - 3) * (localD h r) ^ 2 * e := by ring
        omega
      · by_cases hr2 : 2 ≤ r
        · have hnot : ¬ Good (r - 1) := Nat.find_min hex_good (by omega : r - 1 < r)
          have hlt : localD h (r - 1) * e < M := by
            by_contra hge
            push Not at hge
            exact hnot ⟨by omega, hge⟩
          rw [localD_step hr2 hrh] at hlt
          dsimp only [Dr, Qr]
          have heq : 2 * r * (4 * localQ h r - 3) * e * (localD h r) ^ 2 =
              2 * r * (4 * localQ h r - 3) * (localD h r) ^ 2 * e := by ring
          omega
        · have hr_eq1 : r = 1 := by omega
          have he_eq1 : e = 1 := by
            change (grpRes S val (r - 1)).card = 1
            rw [hr_eq1, Nat.sub_self, grpRes_zero, Finset.card_singleton]
          have hQr_eq : Qr = localQ h 1 := by dsimp [Qr]; rw [hr_eq1]
          have hDr_eq : Dr = localD h 1 := by dsimp [Dr]; rw [hr_eq1]
          rw [hr_eq1, he_eq1, hQr_eq, hDr_eq]
          linarith
    -- Apply Lemma 3 to get 2 * M ≤ sr * D.card
    set D := grpDisjointReps S val r Qr
    have hL3 : m ^ 2 ≤ M * D.card + r * (4 * Qr - 3) * e * M :=
      finite_group_disjoint_pairs S val r Qr hr1 hQr_pos
    have hM2_le : M ^ 2 ≤ Dr ^ 2 * m ^ 2 := by
      have : M ^ 2 ≤ (Dr * m) ^ 2 := Nat.pow_le_pow_left hrm 2
      linarith [show (Dr * m) ^ 2 = Dr ^ 2 * m ^ 2 by ring]
    have h2M2 : 2 * M ^ 2 ≤ 2 * Dr ^ 2 * M * D.card + M ^ 2 := by
      have hmul := Nat.mul_le_mul_left (2 * Dr ^ 2) hL3
      have hterm2 : 2 * Dr ^ 2 * (r * (4 * Qr - 3) * e * M) ≤ M ^ 2 := by
        have h1 : 2 * Dr ^ 2 * (r * (4 * Qr - 3) * e * M) =
            (2 * r * (4 * Qr - 3) * e * Dr ^ 2) * M := by ring
        have h2 : M ^ 2 = M * M := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right M herr_le
      have hLHS : 2 * M ^ 2 ≤ 2 * Dr ^ 2 * m ^ 2 := by nlinarith
      have hRHS : 2 * Dr ^ 2 * (M * D.card + r * (4 * Qr - 3) * e * M) =
          2 * Dr ^ 2 * M * D.card + 2 * Dr ^ 2 * (r * (4 * Qr - 3) * e * M) := by ring
      linarith
    have hM_le_2D : M ≤ 2 * Dr ^ 2 * D.card := by
      have h1 : M * M ≤ M * (2 * Dr ^ 2 * D.card) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hMpos
    have hdens : 2 * Fintype.card (ZMod M) ≤ sr * D.card := by
      rw [ZMod.card M]
      have hsr_def : sr = 4 * Dr ^ 2 := rfl
      rw [hsr_def]
      linarith
    -- Apply Kneser's subgroup-index corollary
    rcases kneser_subgroup_index_le D sr (zero_mem_grpDisjointReps S val r Qr) (by omega) hdens with
      ⟨hH_sub, hH_idx⟩
    set H := addStab (nsum sr D)
    set H_fin := addStabFinset (nsum sr D)
    have hcard_q : Fintype.card (ZMod M ⧸ H) ≤ sr - 1 := by
      have hLag := card_quotient_mul_card_subgroupFinset H
      have hposH : 0 < H_fin.card := subgroupFinset_card_pos H
      have h1 : Fintype.card (ZMod M ⧸ H) * H_fin.card ≤ (sr - 1) * H_fin.card := by
        change Fintype.card (ZMod M ⧸ H) * (subgroupFinset H).card ≤ _
        rw [hLag]
        exact hH_idx
      exact Nat.le_of_mul_le_mul_right h1 hposH
    -- Bound H_local h ≥ (2 * r + 1) * sr
    have hHloc_ge : (2 * r + 1) * sr ≤ H_local h := by
      unfold H_local
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun j => (2 * j + 1) * localS h j)
        (Finset.mem_Icc.mpr ⟨hr1, hrh⟩)
    -- Show every x : ZMod M belongs to grpRes S val (H_local h)
    ext x
    simp only [Finset.mem_univ, iff_true]
    rcases minimal_coset_rep S val H hgen x with ⟨a₀, s₀, U₀, hs₀, hlen₀, hdiff_mem⟩
    have hU₀_le : U₀.card ≤ sr - 2 := by omega
    have hneg_diff : x - ((∑ i, s₀ i) + ∑ u ∈ U₀, val u) ∈ H := by
      have := H.neg_mem hdiff_mem
      simpa [neg_sub] using this
    have hmem_nsum : x - ((∑ i, s₀ i) + ∑ u ∈ U₀, val u) ∈ nsum sr D := hH_sub _ hneg_diff
    rcases mem_nsum_iff_exists_sum D sr _ hmem_nsum with ⟨d, hdD, hdsum⟩
    have hQr_lt : 1 ≤ sr → U₀.card + 2 * r * (sr - 1) < Qr := by
      intro _
      dsimp only [Qr, sr, localQ] at hU₀_le ⊢
      omega
    rcases greedy_disjoint_select S val r Qr sr d U₀ hdD hQr_lt with
      ⟨a₁, s₁, U₁, hs₁, hdisjU, hlen₁, hsum₁⟩
    rw [mem_grpRes]
    refine ⟨a₀ + a₁, concatFin s₀ s₁, U₀ ∪ U₁, concatFin_mem hs₀ hs₁, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjU.symm]
      have htot : (sr - 2) + 2 * r * sr ≤ (2 * r + 1) * sr := by
        have : (2 * r + 1) * sr = sr + 2 * r * sr := by ring
        omega
      omega
    · rw [sum_concatFin, Finset.sum_union hdisjU.symm]
      calc ((∑ i, s₀ i) + ∑ i, s₁ i) + ((∑ u ∈ U₀, val u) + ∑ u ∈ U₁, val u)
          = ((∑ i, s₀ i) + ∑ u ∈ U₀, val u) + ((∑ i, s₁ i) + ∑ u ∈ U₁, val u) := by abel
        _ = ((∑ i, s₀ i) + ∑ u ∈ U₀, val u) + ∑ i, d i := by rw [hsum₁]
        _ = ((∑ i, s₀ i) + ∑ u ∈ U₀, val u) + (x - ((∑ i, s₀ i) + ∑ u ∈ U₀, val u)) := by rw [hdsum]
        _ = x := by abel
  · -- Subcase B: r = 1 and M < 2 * (4 * localQ h 1 - 3) * (localD h 1) ^ 2
    push Not at hSubA
    have hMlt : M < 2 * (4 * localQ h 1 - 3) * (localD h 1) ^ 2 := hSubA.2
    have hHloc_ge : M - 1 ≤ H_local h := by
      unfold H_local
      have hle : M - 1 ≤ 2 * (4 * localQ h 1 - 3) * (localD h 1) ^ 2 := by omega
      exact le_trans hle (le_max_right _ _)
    have hcard_bot : Fintype.card (ZMod M ⧸ (⊥ : AddSubgroup (ZMod M))) = M := by
      have hLag := card_quotient_mul_card_subgroupFinset (⊥ : AddSubgroup (ZMod M))
      rw [subgroupFinset_bot, Finset.card_singleton, mul_one, ZMod.card M] at hLag
      exact hLag
    ext x
    simp only [Finset.mem_univ, iff_true]
    rcases minimal_coset_rep S val ⊥ hgen x with ⟨a₀, s₀, U₀, hs₀, hlen₀, hdiff_mem⟩
    rw [hcard_bot] at hlen₀
    rw [AddSubgroup.mem_bot, sub_eq_zero] at hdiff_mem
    rw [mem_grpRes]
    exact ⟨a₀, s₀, U₀, hs₀, le_trans hlen₀ hHloc_ge, hdiff_mem⟩

end Erdos338
