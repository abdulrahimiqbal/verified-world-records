import Erdos338.Defs
import Erdos338.SupportPeeling
import Erdos338.UniformLocal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #338 — Main Theorem & HHP (2007) Conjecture 1

This file proves:
1. `uniform_ap_avoiding_F` (Lemma 5): Assuming `KneserInfiniteAP`, for every `h ≥ 1`, `b : ℕ`,
   and `A : Set ℕ` with `HasOrder A h` and `0 ∉ A`, there is an infinite arithmetic progression
   contained in `resSumset (A \ F) (K_bound h b)` uniformly for ALL `F : Finset ℕ` (`F ⊆ A`,
   `F.card ≤ b`).
2. `bounded_by_order_of_kneser` (Theorem 1 — `erdos_338.variants.bounded_by_order`):
   Assuming `KneserInfiniteAP`, there exists `f : ℕ → ℕ` such that for every `A : Set ℕ` and
   `h : ℕ`, `HasOrder A h → (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)`.
3. `hhp_2007_conjecture_1_of_kneser` (Bonus Theorem 2 — HHP 2007 Conjecture 1):
   Assuming `KneserInfiniteAP`, for every `h ≥ 2` there exists `K₀ : ℕ` such that for every
   asymptotic basis `A` of order `h`, the exact `K₀`-fold restricted sumset has bounded gaps.
-/

namespace Erdos338

open scoped BigOperators
open Filter

/-- Exact interface for Kneser's Addition Theorem for infinite subsets of `ℕ`
(proved in `Erdos338.InfiniteKneser`). -/
def KneserInfiniteAP : Prop :=
  ∀ (Xs : List (Set ℕ)),
    (∀ X ∈ Xs, (0 : ℕ) ∈ X) →
    (∀ X ∈ Xs, X.Infinite) →
    (∃ N₁ : ℕ, ∀ N ≥ N₁, 3 * N ≤ (Xs.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum) →
    ∃ g N₀ a : ℕ, 0 < g ∧ a < g ∧ ∀ n ≥ N₀, n % g = a → n ∈ listSumset Xs

/-! ### Section 1: Natural-Number Disjoint-Pairs Lemma (`[1, N]` → `[1, 2N]`) -/

/-- `natDisjointReps A r Q` is the set of positive integers `n ≥ 1` admitting `Q` pairwise
disjoint finite subsets `G_1, ..., G_Q ⊆ A` of cardinality `≤ 2 * r` each summing to `n`. -/
def natDisjointReps (A : Set ℕ) (r Q : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ G : Fin Q → Finset ℕ,
    (∀ k x, x ∈ G k → x ∈ A) ∧
    (∀ k, (G k).card ≤ 2 * r) ∧
    (∀ k, ∑ x ∈ G k, x = n) ∧
    Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂))}

/-- Pure-`ℕ` disjoint-pairs counting inequality on `[1, N]` → `[1, 2N]`:
`|R_r(A) ∩ [1, N]| ^ 2 ≤ N * |D_{r, Q} ∩ [1, 2N]| + r * (8 * Q - 7) * |R_{r-1}(A) ∩ [0, N]| * N`. -/
theorem nat_disjoint_pairs (A : Set ℕ) (r Q N : ℕ) (_hr : 1 ≤ r) (hQ : 1 ≤ Q) :
    (Set.ncard (resSumset A r ∩ Set.Icc 1 N)) ^ 2 ≤
      N * Set.ncard (natDisjointReps A r Q ∩ Set.Icc 1 (2 * N)) +
      r * (8 * Q - 7) * Set.ncard (resSumset A (r - 1) ∩ Set.Icc 0 N) * N := by
  classical
  rw [ncard_inter_Icc_eq, ncard_inter_Icc_eq, ncard_inter_Icc_eq]
  set X : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ resSumset A r)
  set m : ℕ := X.card
  set Eprev : Finset ℕ := (Finset.Icc 0 N).filter (· ∈ resSumset A (r - 1))
  set e : ℕ := Eprev.card
  set D : Finset ℕ := (Finset.Icc 1 (2 * N)).filter (· ∈ natDisjointReps A r Q)
  have hm_le_N : m ≤ N := by
    calc m = X.card := rfl
      _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by rw [Nat.card_Icc]; omega
  -- Fix a representation Fx x ⊆ A of card ≤ r and sum x for each x ∈ X
  have hex_rep : ∀ x : ℕ, ∃ F : Finset ℕ,
      x ∈ X → (∀ u ∈ F, u ∈ A) ∧ F.card ≤ r ∧ ∑ u ∈ F, u = x := by
    intro x
    by_cases hx : x ∈ X
    · rcases (Finset.mem_filter.mp hx).2 with ⟨F, hFA, hFc, hFs⟩
      exact ⟨F, fun _ => ⟨hFA, hFc, hFs⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose Fx hrep using hex_rep
  -- Step 1: Token incidence bound: for every u : ℕ, |(X.filter (u ∈ Fx ·))| ≤ e
  have hinc : ∀ u : ℕ, (X.filter (fun y => u ∈ Fx y)).card ≤ e := by
    intro u
    let Tu := X.filter (fun y => u ∈ Fx y)
    have hu_le : ∀ y ∈ Tu, u ≤ y := by
      intro y hy
      have hyX := (Finset.mem_filter.mp hy).1
      have huF := (Finset.mem_filter.mp hy).2
      have hsum := (hrep y hyX).2.2
      calc u ≤ ∑ v ∈ Fx y, v := Finset.single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _) huF
        _ = y := hsum
    have hinj : Set.InjOn (fun y : ℕ => y - u) (Tu : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp at heq
      have h1 := hu_le y₁ hy₁
      have h2 := hu_le y₂ hy₂
      omega
    have hsub : Tu.image (fun y => y - u) ⊆ Eprev := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hyX := (Finset.mem_filter.mp hy).1
      have huF := (Finset.mem_filter.mp hy).2
      have hyN : y ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyX).1).2
      rcases hrep y hyX with ⟨hFA, hFc, hFs⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      refine ⟨(Fx y).erase u, fun v hv => hFA v (Finset.mem_of_mem_erase hv), ?_, ?_⟩
      · have hc := Finset.card_erase_of_mem huF
        have hpos : 1 ≤ (Fx y).card := Finset.card_pos.mpr ⟨u, huF⟩
        omega
      · have hse := Finset.sum_erase_add (Fx y) (fun v => v) huF
        omega
    calc Tu.card
        = (Tu.image (fun y => y - u)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ e := Finset.card_le_card hsub
  -- Step 2: Disjoint pairs P vs colliding pairs Bad
  let P : Finset (ℕ × ℕ) := (X ×ˢ X).filter (fun p => Disjoint (Fx p.1) (Fx p.2))
  let Bad : Finset (ℕ × ℕ) := (X ×ˢ X).filter (fun p => ¬ Disjoint (Fx p.1) (Fx p.2))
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
      _ = ∑ x ∈ X, (Fx x).card * e :=
          Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ ∑ x ∈ X, r * e :=
          Finset.sum_le_sum (fun x hx => Nat.mul_le_mul_right e (hrep x hx).2.1)
      _ = m * (r * e) := by rw [Finset.sum_const, smul_eq_mul]
      _ = r * m * e := by ring
  -- Step 3: Fibers Pn n = {p ∈ P | p.1 + p.2 = n} over Icc 1 (2 * N)
  let Pn : ℕ → Finset (ℕ × ℕ) := fun n => P.filter (fun p => p.1 + p.2 = n)
  have hmap : ∀ p ∈ P, p.1 + p.2 ∈ Finset.Icc 1 (2 * N) := by
    intro p hp
    have hpX := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hpX.1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hpX.2).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP_sum : P.card = ∑ n ∈ Finset.Icc 1 (2 * N), (Pn n).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hPn_fst_inj : ∀ n : ℕ, Set.InjOn Prod.fst (Pn n : Set (ℕ × ℕ)) := by
    intro n p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 + p₁.2 = n := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 + p₂.2 = n := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext heq (by omega)
  have hPn_snd_inj : ∀ n : ℕ, Set.InjOn Prod.snd (Pn n : Set (ℕ × ℕ)) := by
    intro n p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 + p₁.2 = n := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 + p₂.2 = n := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (by omega) heq
  have hPn_le_N : ∀ n : ℕ, (Pn n).card ≤ N := by
    intro n
    have hsub : (Pn n).image Prod.fst ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    calc (Pn n).card
        = ((Pn n).image Prod.fst).card := (Finset.card_image_of_injOn (hPn_fst_inj n)).symm
      _ ≤ X.card := Finset.card_le_card hsub
      _ ≤ N := hm_le_N
  -- Step 4: For n ∈ Icc 1 (2*N) \ D, bound (Pn n).card ≤ 4 * r * (Q - 1) * e
  have hPn_notD : ∀ n ∈ Finset.Icc 1 (2 * N) \ D, (Pn n).card ≤ 4 * r * (Q - 1) * e := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
    have hnNotD : n ∉ natDisjointReps A r Q := by
      intro hmem
      exact hn.2 (Finset.mem_filter.mpr ⟨hn.1, hmem⟩)
    let ValidFam : ℕ → Prop := fun t =>
      ∃ f : Fin t → ℕ × ℕ,
        (∀ k, f k ∈ Pn n) ∧
        Pairwise (fun k₁ k₂ => Disjoint (Fx (f k₁).1 ∪ Fx (f k₁).2) (Fx (f k₂).1 ∪ Fx (f k₂).2))
    have hV0 : ValidFam 0 := ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩
    have hVQ : ¬ ValidFam Q := by
      rintro ⟨f, hfPn, hfpair⟩
      apply hnNotD
      refine ⟨hn1, fun k => Fx (f k).1 ∪ Fx (f k).2, ?_, ?_, ?_, hfpair⟩
      · intro k x hx
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (hrep _ hfkX.1).1 x hx1
        · exact (hrep _ hfkX.2).1 x hx2
      · intro k
        dsimp only
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        have h1 := (hrep _ hfkX.1).2.1
        have h2 := (hrep _ hfkX.2).2.1
        have hu := Finset.card_union_le (Fx (f k).1) (Fx (f k).2)
        omega
      · intro k
        have hfkP := (Finset.mem_filter.mp (hfPn k)).1
        have hfkSum : (f k).1 + (f k).2 = n := (Finset.mem_filter.mp (hfPn k)).2
        have hfkDisj : Disjoint (Fx (f k).1) (Fx (f k).2) := (Finset.mem_filter.mp hfkP).2
        have hfkX := Finset.mem_product.mp (Finset.mem_filter.mp hfkP).1
        rw [Finset.sum_union hfkDisj, (hrep _ hfkX.1).2.2, (hrep _ hfkX.2).2.2, hfkSum]
    rcases exists_maximal_step hV0 hVQ with ⟨t, htQ, ⟨f, hfPn, hfpair⟩, hnot_succ⟩
    let V : Finset ℕ := Finset.univ.biUnion (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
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
    have hPn_sub : Pn n ⊆ V.biUnion (fun u =>
        (Pn n).filter (fun p => u ∈ Fx p.1) ∪ (Pn n).filter (fun p => u ∈ Fx p.2)) := by
      intro p hp
      have hnot_disj : ¬ Disjoint (Fx p.1 ∪ Fx p.2) V := by
        intro hdisjV
        apply hnot_succ
        let f' : Fin (t + 1) → ℕ × ℕ :=
          fun k => if hk : (k : ℕ) < t then f ⟨k, hk⟩ else p
        refine ⟨f', ?_, ?_⟩
        · intro k
          dsimp [f']; split_ifs
          · exact hfPn _
          · exact hp
        · intro k₁ k₂ hne
          dsimp [f']; split_ifs with h1 h2 h3
          · exact hfpair (fun heq => hne (Fin.ext (congrArg (Fin.val (n := t)) heq)))
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
                (Finset.mem_univ (⟨(k₁ : ℕ), h1⟩ : Fin t))) hdisjV).symm
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem (fun k : Fin t => Fx (f k).1 ∪ Fx (f k).2)
                (Finset.mem_univ (⟨(k₂ : ℕ), h3⟩ : Fin t))) hdisjV
          · exfalso; exact hne (Fin.ext (by omega))
      rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨u, hup, huV⟩
      refine Finset.mem_biUnion.mpr ⟨u, huV, ?_⟩
      rcases Finset.mem_union.mp hup with hu1 | hu2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hu1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hu2⟩)
    have hcard_u1 : ∀ u : ℕ, ((Pn n).filter (fun p => u ∈ Fx p.1)).card ≤ e := by
      intro u
      have hsub : ((Pn n).filter (fun p => u ∈ Fx p.1)).image Prod.fst ⊆ X.filter (fun y => u ∈ Fx y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        have hpPn := (Finset.mem_filter.mp hp).1
        have hu1 := (Finset.mem_filter.mp hp).2
        have hpX := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpPn).1).1).1
        exact Finset.mem_filter.mpr ⟨hpX, hu1⟩
      have hinj : Set.InjOn Prod.fst (((Pn n).filter (fun p => u ∈ Fx p.1)) : Set (ℕ × ℕ)) :=
        (hPn_fst_inj n).mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
      calc ((Pn n).filter (fun p => u ∈ Fx p.1)).card
          = (((Pn n).filter (fun p => u ∈ Fx p.1)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (X.filter (fun y => u ∈ Fx y)).card := Finset.card_le_card hsub
        _ ≤ e := hinc u
    have hcard_u2 : ∀ u : ℕ, ((Pn n).filter (fun p => u ∈ Fx p.2)).card ≤ e := by
      intro u
      have hsub : ((Pn n).filter (fun p => u ∈ Fx p.2)).image Prod.snd ⊆ X.filter (fun y => u ∈ Fx y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        have hpPn := (Finset.mem_filter.mp hp).1
        have hu2 := (Finset.mem_filter.mp hp).2
        have hpX := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpPn).1).1).2
        exact Finset.mem_filter.mpr ⟨hpX, hu2⟩
      have hinj : Set.InjOn Prod.snd (((Pn n).filter (fun p => u ∈ Fx p.2)) : Set (ℕ × ℕ)) :=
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
      _ ≤ ∑ _u ∈ V, (e + e) :=
          Finset.sum_le_sum (fun u _ => le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add (hcard_u1 u) (hcard_u2 u)))
      _ = V.card * (e + e) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * r * (Q - 1)) * (e + e) := Nat.mul_le_mul_right _ hV_card
      _ = 4 * r * (Q - 1) * e := by ring
  -- Step 5: Sum over n ∈ D and n ∈ Icc 1 (2 * N) \ D
  have hD_sub : D ⊆ Finset.Icc 1 (2 * N) := Finset.filter_subset _ _
  have hP_le : P.card ≤ N * D.card + 8 * r * (Q - 1) * e * N := by
    have hsplit : ∑ n ∈ Finset.Icc 1 (2 * N), (Pn n).card =
        (∑ n ∈ D, (Pn n).card) + (∑ n ∈ Finset.Icc 1 (2 * N) \ D, (Pn n).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD_sub]
    rw [hP_sum, hsplit]
    have h1 : ∑ n ∈ D, (Pn n).card ≤ D.card * N := by
      calc ∑ n ∈ D, (Pn n).card
          ≤ ∑ _n ∈ D, N := Finset.sum_le_sum (fun n _ => hPn_le_N n)
        _ = D.card * N := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ n ∈ Finset.Icc 1 (2 * N) \ D, (Pn n).card ≤ (2 * N) * (4 * r * (Q - 1) * e) := by
      calc ∑ n ∈ Finset.Icc 1 (2 * N) \ D, (Pn n).card
          ≤ ∑ _n ∈ Finset.Icc 1 (2 * N) \ D, (4 * r * (Q - 1) * e) :=
            Finset.sum_le_sum (fun n hn => hPn_notD n hn)
        _ = (Finset.Icc 1 (2 * N) \ D).card * (4 * r * (Q - 1) * e) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * N) * (4 * r * (Q - 1) * e) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (Finset.Icc 1 (2 * N) \ D).card ≤ (Finset.Icc 1 (2 * N)).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = 2 * N := by rw [Nat.card_Icc]; omega
    calc (∑ n ∈ D, (Pn n).card) + (∑ n ∈ Finset.Icc 1 (2 * N) \ D, (Pn n).card)
        ≤ D.card * N + (2 * N) * (4 * r * (Q - 1) * e) := Nat.add_le_add h1 h2
      _ = N * D.card + 8 * r * (Q - 1) * e * N := by ring
  have hBad_N : Bad.card ≤ r * e * N := by
    calc Bad.card ≤ r * m * e := hBad_le
      _ ≤ r * N * e := Nat.mul_le_mul_right e (Nat.mul_le_mul_left r hm_le_N)
      _ = r * e * N := by ring
  have hQ_eq : 8 * (Q - 1) + 1 = 8 * Q - 7 := by omega
  have hcomb : 8 * r * (Q - 1) * e * N + r * e * N = r * (8 * Q - 7) * e * N := by
    calc 8 * r * (Q - 1) * e * N + r * e * N
        = r * (8 * (Q - 1) + 1) * e * N := by ring
      _ = r * (8 * Q - 7) * e * N := by rw [hQ_eq]
  linarith

/-! ### Section 2: Lemma 5 (Uniform AP Avoiding Any Finite Set `F` of Size `≤ b`) -/

/-- Pure-`ℕ` downward recursion for Lemma 5: `globalState h b step` (where `step = h - r`)
returns `(D_r, acc_r)` with `acc_r = ∑_{j = r + 1}^h 2 * j * L_j`. -/
def globalState (h b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 ^ (h + 1), 0)
  | step + 1 =>
    let r := h - step
    let st := globalState h b step
    let D := st.1
    let acc := st.2
    let L := 16 * D ^ 2
    let Q := b + acc + 2 * r * (L - 1) + 1
    let D_prev := 8 * r * (8 * Q - 7) * D ^ 2
    let acc_prev := acc + 2 * r * L
    (D_prev, acc_prev)

def globalD (h b r : ℕ) : ℕ := (globalState h b (h - r)).1
def globalAcc (h b r : ℕ) : ℕ := (globalState h b (h - r)).2
def globalL (h b r : ℕ) : ℕ := 16 * (globalD h b r) ^ 2
def globalQ (h b r : ℕ) : ℕ := b + globalAcc h b r + 2 * r * (globalL h b r - 1) + 1

/-- Explicit universal restricted-sumset length `K(h, b)` depending ONLY on `h` and `b`. -/
def K_bound (h b : ℕ) : ℕ := ∑ r ∈ Finset.Icc 1 h, 2 * r * globalL h b r

private lemma globalState_pos (h b : ℕ) : ∀ step < h, 1 ≤ (globalState h b step).1 := by
  intro step
  induction step with
  | zero =>
    intro _
    simp [globalState]
    exact Nat.one_le_two_pow
  | succ k ih =>
    intro hk
    have hDk : 1 ≤ (globalState h b k).1 := ih (by omega)
    have hr : 1 ≤ h - k := by omega
    dsimp [globalState]
    set D := (globalState h b k).1
    set acc := (globalState h b k).2
    set L := 16 * D ^ 2
    set Q := b + acc + 2 * (h - k) * (L - 1) + 1
    have hQ : 1 ≤ Q := by omega
    have h8Q : 1 ≤ 8 * Q - 7 := by omega
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    have h1 : 1 ≤ 8 * (h - k) := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h8Q) hD2

lemma globalD_pos {h b r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) : 1 ≤ globalD h b r :=
  globalState_pos h b (h - r) (by omega)

lemma globalD_top (h b : ℕ) : globalD h b h = 2 ^ (h + 1) := by
  simp [globalD, globalState]

lemma globalAcc_top (h b : ℕ) : globalAcc h b h = 0 := by
  simp [globalAcc, globalState]

lemma globalD_step {h b r : ℕ} (hr2 : 2 ≤ r) (hrh : r ≤ h) :
    globalD h b (r - 1) = 8 * r * (8 * globalQ h b r - 7) * (globalD h b r) ^ 2 := by
  unfold globalQ globalL globalAcc globalD
  have h1 : h - (r - 1) = (h - r) + 1 := by omega
  have h2 : h - (h - r) = r := by omega
  rw [h1]
  simp only [globalState, h2]

lemma globalAcc_step {h b r : ℕ} (hr2 : 2 ≤ r) (hrh : r ≤ h) :
    globalAcc h b (r - 1) = globalAcc h b r + 2 * r * globalL h b r := by
  unfold globalL globalD globalAcc
  have h1 : h - (r - 1) = (h - r) + 1 := by omega
  have h2 : h - (h - r) = r := by omega
  rw [h1]
  simp only [globalState, h2]

lemma globalL_pos {h b r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) : 1 ≤ globalL h b r := by
  have hD := globalD_pos hr1 hrh (b := b)
  dsimp [globalL]
  nlinarith

lemma globalQ_pos (h b r : ℕ) : 1 ≤ globalQ h b r := by
  dsimp [globalQ]
  omega

/-- Helper: `listSumset` distributes over `List.append`. -/
private lemma mem_listSumset_append {L₁ L₂ : List (Set ℕ)} {n : ℕ} :
    n ∈ listSumset (L₁ ++ L₂) ↔
      ∃ n₁ ∈ listSumset L₁, ∃ n₂ ∈ listSumset L₂, n = n₁ + n₂ := by
  induction L₁ generalizing n with
  | nil =>
    simp only [List.nil_append, listSumset, Set.mem_singleton_iff]
    constructor
    · intro hn; exact ⟨0, rfl, n, hn, (zero_add n).symm⟩
    · rintro ⟨_, rfl, n₂, hn₂, rfl⟩; simpa using hn₂
  | cons X Xs ih =>
    simp only [List.cons_append, listSumset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases ih.mp hy with ⟨n₁, hn₁, n₂, hn₂, rfl⟩
      exact ⟨x + n₁, ⟨x, hx, n₁, hn₁, rfl⟩, n₂, hn₂, (add_assoc x n₁ n₂).symm⟩
    · rintro ⟨_, ⟨x, hx, n₁, hn₁, rfl⟩, n₂, hn₂, rfl⟩
      exact ⟨x, hx, n₁ + n₂, ih.mpr ⟨n₁, hn₁, n₂, hn₂, rfl⟩, add_assoc x n₁ n₂⟩

private lemma list_sum_map_replicate {α : Type*} (k : ℕ) (x : α) (f : α → ℕ) :
    ((List.replicate k x).map f).sum = k * f x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
    ring

/-- Greedy disjoint selection from `List.replicate k (insert 0 (natDisjointReps A r Q))`
avoiding any forbidden finite set `W`. -/
private lemma greedy_nat_replicate (A : Set ℕ) (r Q : ℕ) :
    ∀ (k : ℕ) (W : Finset ℕ) (n : ℕ),
      n ∈ listSumset (List.replicate k (insert 0 (natDisjointReps A r Q))) →
      (1 ≤ k → W.card + 2 * r * (k - 1) < Q) →
      ∃ U : Finset ℕ,
        (∀ x ∈ U, x ∈ A) ∧
        Disjoint U W ∧
        U.card ≤ 2 * r * k ∧
        ∑ x ∈ U, x = n := by
  intro k
  induction k with
  | zero =>
    intro W n hn _
    simp only [List.replicate_zero, listSumset, Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨∅, by simp, Finset.disjoint_empty_left W, by simp, by simp⟩
  | succ m ih =>
    intro W n hn hW
    rw [List.replicate_succ] at hn
    rcases hn with ⟨d, hd, n', hn', rfl⟩
    have hWm : W.card + 2 * r * m < Q := by
      have := hW (by omega)
      simpa using this
    -- Pick a representation U₁ of d disjoint from W of card ≤ 2 * r
    have hU₁ : ∃ U₁ : Finset ℕ,
        (∀ x ∈ U₁, x ∈ A) ∧ Disjoint U₁ W ∧ U₁.card ≤ 2 * r ∧ ∑ x ∈ U₁, x = d := by
      rcases Set.mem_insert_iff.mp hd with rfl | hdD
      · exact ⟨∅, by simp, Finset.disjoint_empty_left W, by simp, by simp⟩
      · rcases hdD with ⟨_, G, hGA, hGc, hGs, hpair⟩
        have hWlt : W.card < Q := by omega
        rcases exists_disjoint_of_pairwise_disjoint G hpair W hWlt with ⟨k₀, hdisj⟩
        exact ⟨G k₀, hGA k₀, hdisj, hGc k₀, hGs k₀⟩
    rcases hU₁ with ⟨U₁, hU₁A, hU₁W, hU₁c, hU₁s⟩
    let W' : Finset ℕ := W ∪ U₁
    have hW'_bound : 1 ≤ m → W'.card + 2 * r * (m - 1) < Q := by
      intro hm
      have hu := Finset.card_union_le W U₁
      have hmul : 2 * r + 2 * r * (m - 1) = 2 * r * m := by
        cases m with
        | zero => omega
        | succ t => simp [Nat.mul_succ]; ring
      dsimp only [W']
      omega
    rcases ih W' n' hn' hW'_bound with ⟨U₂, hU₂A, hU₂W', hU₂c, hU₂s⟩
    have hU₂W : Disjoint U₂ W := Finset.disjoint_of_subset_right Finset.subset_union_left hU₂W'
    have hU₁U₂ : Disjoint U₁ U₂ :=
      (Finset.disjoint_of_subset_right Finset.subset_union_right hU₂W').symm
    refine ⟨U₁ ∪ U₂, ?_, Finset.disjoint_union_left.mpr ⟨hU₁W, hU₂W⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hU₁A x hx1
      · exact hU₂A x hx2
    · rw [Finset.card_union_of_disjoint hU₁U₂]
      have hmul : 2 * r * (m + 1) = 2 * r + 2 * r * m := by ring
      omega
    · rw [Finset.sum_union hU₁U₂, hU₁s, hU₂s]

/-- **Lemma 5 (Uniform AP Avoiding Any Finite Set `F` of Size `≤ b`):**
Assuming `KneserInfiniteAP`, if `HasOrder A h` (`1 ≤ h`) and `0 ∉ A`, then there exist
`g, N₀, a` (`0 < g, a < g`) such that for EVERY finite set `F : Finset ℕ` with `F ⊆ A` and
`F.card ≤ b`, every `n ≥ N₀` with `n % g = a` belongs to `resSumset (A \ F) (K_bound h b)`. -/
theorem uniform_ap_avoiding_F (hkneser : KneserInfiniteAP)
    {A : Set ℕ} {h : ℕ} (hh : 1 ≤ h) (hA : HasOrder A h) (_h0 : (0 : ℕ) ∉ A) (b : ℕ) :
    ∃ g N₀ a : ℕ, 0 < g ∧ a < g ∧
      ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ A) → F.card ≤ b →
        ∀ n ≥ N₀, n % g = a → n ∈ resSumset (A \ (F : Set ℕ)) (K_bound h b) := by
  classical
  -- Step 1: Corollary 1 gives N_base such that N ≤ globalD h b h * |R_h(A) ∩ [1, N]|
  rcases eventually_two_pow_mul_resSumset_ge hh hA with ⟨N_base, hN_base⟩
  -- Define C r = insert 0 (natDisjointReps A r (globalQ h b r))
  let Dr : ℕ → Set ℕ := fun r => natDisjointReps A r (globalQ h b r)
  let Cr : ℕ → Set ℕ := fun r => insert 0 (Dr r)
  let InfIdx : Finset ℕ := (Finset.Icc 1 h).filter (fun r => (Dr r).Infinite)
  let FinIdx : Finset ℕ := (Finset.Icc 1 h).filter (fun r => ¬ (Dr r).Infinite)
  -- Upper bound on finite D_r contributions
  let B_fin : ℕ := ∑ r ∈ FinIdx, globalL h b r * Set.ncard (Dr r)
  let B_D : ℕ := (Finset.Icc 1 h).sup (fun r => globalD h b r)
  let B_1 : ℕ := 4 * (8 * globalQ h b 1 - 7) * (globalD h b 1) ^ 2
  let N_start : ℕ := max (max N_base 1) (max (max B_D B_1) (B_fin + 1))
  -- Step 2: For every N ≥ N_start, some r ∈ InfIdx satisfies 12 * N ≤ L_r * |Dr r ∩ [1, 2N]|
  have hlevel : ∀ N ≥ N_start,
      ∃ r ∈ InfIdx, 12 * N ≤ globalL h b r * Set.ncard (Dr r ∩ Set.Icc 1 (2 * N)) := by
    intro N hN
    have hN_pos : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN_base_le : N_base ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_BD : B_D ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hN)
    have hN_B1 : B_1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hN)
    have hN_Bfin : B_fin + 1 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    let Good : ℕ → Prop := fun r =>
      1 ≤ r ∧ N ≤ globalD h b r * Set.ncard (resSumset A r ∩ Set.Icc 1 N)
    have hbase : Good h := by
      refine ⟨hh, ?_⟩
      rw [globalD_top]
      exact hN_base N hN_base_le
    have hex_good : ∃ r, Good r := ⟨h, hbase⟩
    let r : ℕ := Nat.find hex_good
    have hr_spec : Good r := Nat.find_spec hex_good
    have hr1 : 1 ≤ r := hr_spec.1
    have hrh : r ≤ h := Nat.find_min' hex_good hbase
    have hrm : N ≤ globalD h b r * Set.ncard (resSumset A r ∩ Set.Icc 1 N) := hr_spec.2
    set Dval := globalD h b r
    set Lval := globalL h b r
    set Qval := globalQ h b r
    set m := Set.ncard (resSumset A r ∩ Set.Icc 1 N)
    set e := Set.ncard (resSumset A (r - 1) ∩ Set.Icc 0 N)
    have hQpos : 1 ≤ Qval := globalQ_pos h b r
    -- Prove 4 * r * (8 * Qval - 7) * e * Dval ^ 2 ≤ N
    have herr : 4 * r * (8 * Qval - 7) * e * Dval ^ 2 ≤ N := by
      by_cases hr2 : 2 ≤ r
      · have hnot : ¬ Good (r - 1) := Nat.find_min hex_good (by omega : r - 1 < r)
        have hlt : globalD h b (r - 1) * Set.ncard (resSumset A (r - 1) ∩ Set.Icc 1 N) < N := by
          by_contra hge
          push Not at hge
          exact hnot ⟨by omega, hge⟩
        -- Bound e ≤ |R_{r-1}(A) ∩ [1, N]| + 1
        have he_le : e ≤ Set.ncard (resSumset A (r - 1) ∩ Set.Icc 1 N) + 1 := by
          change Set.ncard (resSumset A (r - 1) ∩ Set.Icc 0 N) ≤ _
          rw [ncard_inter_Icc_eq, ncard_inter_Icc_eq]
          have hsub : (Finset.Icc 0 N).filter (· ∈ resSumset A (r - 1)) ⊆
              insert 0 ((Finset.Icc 1 N).filter (· ∈ resSumset A (r - 1))) := by
            intro x hx
            rw [Finset.mem_filter, Finset.mem_Icc] at hx
            by_cases hx0 : x = 0
            · simp [hx0]
            · exact Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hx.1.2⟩, hx.2⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        have hDprev_le_N : globalD h b (r - 1) ≤ N := by
          refine le_trans ?_ hN_BD
          exact Finset.le_sup (f := fun j => globalD h b j)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have h2N : globalD h b (r - 1) * e ≤ 2 * N := by
          have hmul := Nat.mul_le_mul_left (globalD h b (r - 1)) he_le
          linarith
        rw [globalD_step hr2 hrh] at h2N
        dsimp only [Dval, Qval]
        have hEq : 2 * (4 * r * (8 * globalQ h b r - 7) * e * (globalD h b r) ^ 2) =
            8 * r * (8 * globalQ h b r - 7) * (globalD h b r) ^ 2 * e := by ring
        omega
      · have hr_eq1 : r = 1 := by omega
        have he_eq1 : e = 1 := by
          change Set.ncard (resSumset A (r - 1) ∩ Set.Icc 0 N) = 1
          rw [hr_eq1, Nat.sub_self, ncard_inter_Icc_eq]
          have hfilt : (Finset.Icc 0 N).filter (· ∈ resSumset A 0) = {0} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.zero_le,
              true_and]
            constructor
            · rintro ⟨_, ⟨S, _, hSc, hSs⟩⟩
              have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
              subst hS0; simp at hSs; exact hSs.symm
            · rintro rfl
              exact ⟨Nat.zero_le N, zero_mem_resSumset A 0⟩
          rw [hfilt, Finset.card_singleton]
        have hQ1 : Qval = globalQ h b 1 := by dsimp [Qval]; rw [hr_eq1]
        have hD1 : Dval = globalD h b 1 := by dsimp [Dval]; rw [hr_eq1]
        rw [hr_eq1, he_eq1, hQ1, hD1]
        dsimp [B_1] at hN_B1
        linarith
    -- Plug into nat_disjoint_pairs
    have hDP := nat_disjoint_pairs A r Qval N hr1 hQpos
    set c := Set.ncard (Dr r ∩ Set.Icc 1 (2 * N))
    have h4N2 : 4 * N ^ 2 ≤ 4 * Dval ^ 2 * N * c + N ^ 2 := by
      have hN2_le : N ^ 2 ≤ Dval ^ 2 * m ^ 2 := by
        have : N ^ 2 ≤ (Dval * m) ^ 2 := Nat.pow_le_pow_left hrm 2
        linarith [show (Dval * m) ^ 2 = Dval ^ 2 * m ^ 2 by ring]
      have hmul := Nat.mul_le_mul_left (4 * Dval ^ 2) hDP
      have hterm2 : 4 * Dval ^ 2 * (r * (8 * Qval - 7) * e * N) ≤ N ^ 2 := by
        have h1 : 4 * Dval ^ 2 * (r * (8 * Qval - 7) * e * N) =
            (4 * r * (8 * Qval - 7) * e * Dval ^ 2) * N := by ring
        have h2 : N ^ 2 = N * N := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right N herr
      have hRHS : 4 * Dval ^ 2 * (N * c + r * (8 * Qval - 7) * e * N) =
          4 * Dval ^ 2 * N * c + 4 * Dval ^ 2 * (r * (8 * Qval - 7) * e * N) := by ring
      linarith
    have h3N : 3 * N ≤ 4 * Dval ^ 2 * c := by
      have h1 : N * (3 * N) ≤ N * (4 * Dval ^ 2 * c) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have h12N : 12 * N ≤ Lval * c := by
      have hLdef : Lval = 16 * Dval ^ 2 := rfl
      rw [hLdef]
      linarith
    -- Show r must lie in InfIdx (cannot be in FinIdx since B_fin < N)
    have hr_inf : (Dr r).Infinite := by
      by_contra hfin
      have hrFin : r ∈ FinIdx := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrh⟩, hfin⟩
      have hDr_fin : (Dr r).Finite := Set.not_infinite.mp hfin
      have hc_le : c ≤ Set.ncard (Dr r) := Set.ncard_le_ncard Set.inter_subset_left hDr_fin
      have hL_le : Lval * c ≤ B_fin := by
        calc Lval * c ≤ globalL h b r * Set.ncard (Dr r) := Nat.mul_le_mul_left _ hc_le
          _ ≤ ∑ j ∈ FinIdx, globalL h b j * Set.ncard (Dr j) :=
              Finset.single_le_sum (f := fun j => globalL h b j * Set.ncard (Dr j))
                (fun _ _ => Nat.zero_le _) hrFin
      omega
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrh⟩, hr_inf⟩, h12N⟩
  -- Step 3: Build the list Xs in decreasing order of r ∈ InfIdx (from h down to 1)
  let buildList : ℕ → List (Set ℕ) :=
    Nat.rec [] (fun k acc =>
      (if k + 1 ∈ InfIdx then List.replicate (globalL h b (k + 1)) (Cr (k + 1)) else []) ++ acc)
  let Xs : List (Set ℕ) := buildList h
  -- Check all 3 hypotheses of KneserInfiniteAP for Xs
  have hbuild_mem : ∀ (k : ℕ) (X : Set ℕ), X ∈ buildList k →
      ∃ r ∈ InfIdx, X = Cr r := by
    intro k
    induction k with
    | zero => intro X hX; simp [buildList] at hX
    | succ m ih =>
      intro X hX
      change X ∈ (if m + 1 ∈ InfIdx then List.replicate (globalL h b (m + 1)) (Cr (m + 1)) else []) ++
        buildList m at hX
      rw [List.mem_append] at hX
      rcases hX with hleft | hright
      · split_ifs at hleft with hm
        · rw [List.mem_replicate] at hleft
          exact ⟨m + 1, hm, hleft.2⟩
        · simp at hleft
      · exact ih X hright
  have hXs_zero : ∀ X ∈ Xs, (0 : ℕ) ∈ X := by
    intro X hX
    rcases hbuild_mem h X hX with ⟨r, _, rfl⟩
    exact Set.mem_insert 0 (Dr r)
  have hXs_inf : ∀ X ∈ Xs, X.Infinite := by
    intro X hX
    rcases hbuild_mem h X hX with ⟨r, hr, rfl⟩
    have hrinf : (Dr r).Infinite := (Finset.mem_filter.mp hr).2
    exact hrinf.mono (Set.subset_insert 0 (Dr r))
  -- Compute the sum of counts along buildList k
  have hbuild_sum : ∀ (k : ℕ) (f : Set ℕ → ℕ),
      ((buildList k).map f).sum =
        ∑ r ∈ (Finset.Icc 1 k).filter (· ∈ InfIdx), globalL h b r * f (Cr r) := by
    intro k f
    induction k with
    | zero =>
      simp [buildList]
    | succ m ih =>
      change (((if m + 1 ∈ InfIdx then List.replicate (globalL h b (m + 1)) (Cr (m + 1)) else []) ++
        buildList m).map f).sum = _
      rw [List.map_append, List.sum_append, ih]
      have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc_split, Finset.filter_insert]
      split_ifs with hm
      · rw [list_sum_map_replicate, Finset.sum_insert (by simp [hnot])]
      · simp
  have hXs_dens : ∃ N₁ : ℕ, ∀ X ≥ N₁,
      3 * X ≤ (Xs.map fun Y => Set.ncard (Y ∩ Set.Icc 0 X)).sum := by
    refine ⟨2 * N_start + 2, fun X hX => ?_⟩
    set N := X / 2
    have hN_ge : N ≥ N_start := by omega
    have hN_pos : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
    have h2N_le_X : 2 * N ≤ X := by omega
    have h3X_le : 3 * X ≤ 12 * N := by omega
    rcases hlevel N hN_ge with ⟨r, hrInf, h12N⟩
    have hfilt_eq : (Finset.Icc 1 h).filter (· ∈ InfIdx) = InfIdx := by
      ext j
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hj; exact (Finset.mem_filter.mp hj).1
    dsimp [Xs]
    rw [hbuild_sum h (fun Y => Set.ncard (Y ∩ Set.Icc 0 X)), hfilt_eq]
    have hmono : Set.ncard (Dr r ∩ Set.Icc 1 (2 * N)) ≤ Set.ncard (Cr r ∩ Set.Icc 0 X) := by
      apply Set.ncard_le_ncard
      · intro x hx
        exact ⟨Set.mem_insert_of_mem 0 hx.1, ⟨Nat.zero_le x, le_trans hx.2.2 h2N_le_X⟩⟩
      · exact (Set.finite_Icc 0 X).subset Set.inter_subset_right
    calc 3 * X
        ≤ 12 * N := h3X_le
      _ ≤ globalL h b r * Set.ncard (Dr r ∩ Set.Icc 1 (2 * N)) := h12N
      _ ≤ globalL h b r * Set.ncard (Cr r ∩ Set.Icc 0 X) := Nat.mul_le_mul_left _ hmono
      _ ≤ ∑ j ∈ InfIdx, globalL h b j * Set.ncard (Cr j ∩ Set.Icc 0 X) :=
          Finset.single_le_sum (f := fun j => globalL h b j * Set.ncard (Cr j ∩ Set.Icc 0 X))
            (fun _ _ => Nat.zero_le _) hrInf
  -- Step 4: Invoke KneserInfiniteAP
  rcases hkneser Xs hXs_zero hXs_inf hXs_dens with ⟨g, N₀, a, hg, ha, hap⟩
  -- Step 5: Greedy disjoint selection along buildList k avoiding any F of size ≤ b
  have hgreedy_build : ∀ (k : ℕ), k ≤ h →
      ∀ (W : Finset ℕ) (n : ℕ),
        n ∈ listSumset (buildList k) →
        (1 ≤ k → W.card ≤ b + globalAcc h b k) →
        ∃ U : Finset ℕ,
          (∀ x ∈ U, x ∈ A) ∧
          Disjoint U W ∧
          U.card ≤ ∑ j ∈ Finset.Icc 1 k, 2 * j * globalL h b j ∧
          ∑ x ∈ U, x = n := by
    intro k
    induction k with
    | zero =>
      intro _ W n hn _
      simp only [buildList, listSumset, Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨∅, by simp, Finset.disjoint_empty_left W, by simp, by simp⟩
    | succ m ih =>
      intro hmh W n hn hW
      have hWm : W.card ≤ b + globalAcc h b (m + 1) := hW (by omega)
      change n ∈ listSumset
        ((if m + 1 ∈ InfIdx then List.replicate (globalL h b (m + 1)) (Cr (m + 1)) else []) ++
          buildList m) at hn
      rcases mem_listSumset_append.mp hn with ⟨n₁, hn₁, n₂, hn₂, rfl⟩
      -- Pick U₁ for level m + 1 avoiding W
      have hU₁ : ∃ U₁ : Finset ℕ,
          (∀ x ∈ U₁, x ∈ A) ∧ Disjoint U₁ W ∧
          U₁.card ≤ 2 * (m + 1) * globalL h b (m + 1) ∧ ∑ x ∈ U₁, x = n₁ := by
        split_ifs at hn₁ with hm
        · have hQbound : 1 ≤ globalL h b (m + 1) →
              W.card + 2 * (m + 1) * (globalL h b (m + 1) - 1) < globalQ h b (m + 1) := by
            intro _
            dsimp [globalQ]
            omega
          exact greedy_nat_replicate A (m + 1) (globalQ h b (m + 1))
            (globalL h b (m + 1)) W n₁ hn₁ hQbound
        · simp only [listSumset, Set.mem_singleton_iff] at hn₁
          subst hn₁
          exact ⟨∅, by simp, Finset.disjoint_empty_left W, by simp, by simp⟩
      rcases hU₁ with ⟨U₁, hU₁A, hU₁W, hU₁c, hU₁s⟩
      let W' : Finset ℕ := W ∪ U₁
      have hW'_bound : 1 ≤ m → W'.card ≤ b + globalAcc h b m := by
        intro hm1
        have hu := Finset.card_union_le W U₁
        have hstep := globalAcc_step (h := h) (b := b) (r := m + 1) (by omega) hmh
        simp only [Nat.add_sub_cancel] at hstep
        dsimp only [W']
        omega
      rcases ih (by omega) W' n₂ hn₂ hW'_bound with ⟨U₂, hU₂A, hU₂W', hU₂c, hU₂s⟩
      have hU₂W : Disjoint U₂ W := Finset.disjoint_of_subset_right Finset.subset_union_left hU₂W'
      have hU₁U₂ : Disjoint U₁ U₂ :=
        (Finset.disjoint_of_subset_right Finset.subset_union_right hU₂W').symm
      refine ⟨U₁ ∪ U₂, ?_, Finset.disjoint_union_left.mpr ⟨hU₁W, hU₂W⟩, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hU₁A x hx1
        · exact hU₂A x hx2
      · rw [Finset.card_union_of_disjoint hU₁U₂]
        have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_split, Finset.sum_insert (by simp)]
        omega
      · rw [Finset.sum_union hU₁U₂, hU₁s, hU₂s]
  -- Finish Lemma 5
  refine ⟨g, N₀, a, hg, ha, fun F _hFA hFb n hn hmod => ?_⟩
  have hnXs : n ∈ listSumset (buildList h) := hap n hn hmod
  have hFbound : 1 ≤ h → F.card ≤ b + globalAcc h b h := by
    intro _
    rw [globalAcc_top]
    omega
  rcases hgreedy_build h le_rfl F n hnXs hFbound with ⟨U, hUA, hUF, hUc, hUs⟩
  refine ⟨U, fun x hx => ⟨hUA x hx, Finset.disjoint_left.mp hUF hx⟩, hUc, hUs⟩

/-! ### Section 3: Helper Lemmas for Theorem 1 & Bonus Theorem 2 -/

/-- Filtering out `0` from a multiset of naturals does not change its sum. -/
private lemma multiset_sum_filter_ne_zero (T : Multiset ℕ) :
    (T.filter (· ≠ 0)).sum = T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.sum_cons]
    by_cases ha : a = 0
    · simp [ha, ih]
    · simp [ha, ih]

lemma hasOrder_diff_zero {A : Set ℕ} {h : ℕ} (hA : HasOrder A h) :
    HasOrder (A \ {0}) h := by
  filter_upwards [hA] with m ⟨T, hTA, hTc, hTs⟩
  refine ⟨T.filter (· ≠ 0), ?_, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_filter] at hx
    exact ⟨hTA x hx.1, hx.2⟩
  · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hTc
  · rw [multiset_sum_filter_ne_zero, hTs]

lemma hasRestrictedOrder_diff_zero {A : Set ℕ} {t : ℕ} (hA : HasRestrictedOrder A t) :
    HasRestrictedOrder (A \ {0}) t := by
  filter_upwards [hA] with m ⟨S, hSA, hSc, hSs⟩
  refine ⟨S.erase 0, ?_, le_trans Finset.card_erase_le hSc, ?_⟩
  · intro x hx
    rw [Finset.mem_erase] at hx
    exact ⟨hSA x hx.2, hx.1⟩
  · by_cases h0 : (0 : ℕ) ∈ S
    · have := Finset.sum_erase_add S (fun x => x) h0
      omega
    · rw [Finset.erase_eq_of_notMem h0, hSs]

lemma hasRestrictedOrder_mono_set {A B : Set ℕ} {t : ℕ} (hAB : A ⊆ B)
    (hA : HasRestrictedOrder A t) : HasRestrictedOrder B t := by
  filter_upwards [hA] with m ⟨S, hSA, hSc, hSs⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hSc, hSs⟩

/-- Any asymptotic basis of order `h ≥ 1` is infinite. -/
lemma infinite_of_hasOrder {A : Set ℕ} {h : ℕ} (_hh : 1 ≤ h) (hA : HasOrder A h) :
    A.Infinite := by
  by_contra hfin
  have hAfin : A.Finite := Set.not_infinite.mp hfin
  let Afin : Finset ℕ := hAfin.toFinset
  let B : ℕ := Afin.sup id
  have hleB : ∀ x ∈ A, x ≤ B := fun x hx =>
    Finset.le_sup (f := id) (hAfin.mem_toFinset.mpr hx)
  have hsum_le : ∀ T : Multiset ℕ, (∀ x ∈ T, x ∈ A) → T.sum ≤ T.card * B := by
    intro T
    induction T using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hT
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      have ha : a ≤ B := hleB a (hT a (Multiset.mem_cons_self a s))
      have hs : s.sum ≤ s.card * B := ih (fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      omega
  rw [HasOrder, Filter.eventually_atTop] at hA
  rcases hA with ⟨N₁, hN₁⟩
  rcases hN₁ (max N₁ (h * B + 1)) (le_max_left _ _) with ⟨T, hTA, hTc, hTs⟩
  have h1 : T.sum ≤ h * B := le_trans (hsum_le T hTA) (Nat.mul_le_mul_right B hTc)
  have h2 : h * B + 1 ≤ max N₁ (h * B + 1) := le_max_right _ _
  omega

/-- Pick `a` pairwise distinct elements from infinite residue classes of `A'` avoiding `F`. -/
private lemma exists_distinct_lift_of_infinite {g : ℕ} [NeZero g] {A' : Set ℕ}
    {S : Finset (ZMod g)}
    (hS : ∀ r ∈ S, {x ∈ A' | (x : ZMod g) = r}.Infinite) :
    ∀ (a : ℕ) (s : Fin a → ZMod g) (F : Finset ℕ),
      (∀ i, s i ∈ S) →
      ∃ Y : Finset ℕ,
        (∀ x ∈ Y, x ∈ A') ∧
        Disjoint Y F ∧
        Y.card = a ∧
        ((∑ x ∈ Y, x : ℕ) : ZMod g) = ∑ i : Fin a, s i := by
  intro a
  induction a with
  | zero =>
    intro s F _
    exact ⟨∅, by simp, Finset.disjoint_empty_left F, by simp, by simp⟩
  | succ m ih =>
    intro s F hs
    rcases ih (fun i : Fin m => s i.castSucc) F (fun i => hs i.castSucc) with
      ⟨Y₁, hY₁A, hY₁F, hY₁c, hY₁s⟩
    have hinf : ({x ∈ A' | (x : ZMod g) = s (Fin.last m)} \ ((F ∪ Y₁ : Finset ℕ) : Set ℕ)).Infinite :=
      (hS _ (hs (Fin.last m))).sdiff (F ∪ Y₁).finite_toSet
    rcases hinf.nonempty with ⟨y, ⟨hyA, hyCast⟩, hyNot⟩
    have hyNotF : y ∉ F := fun h => hyNot (Finset.mem_coe.mpr (Finset.mem_union_left Y₁ h))
    have hyNotY₁ : y ∉ Y₁ := fun h => hyNot (Finset.mem_coe.mpr (Finset.mem_union_right F h))
    refine ⟨insert y Y₁, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hyA
      · exact hY₁A x hx'
    · exact Finset.disjoint_insert_left.mpr ⟨hyNotF, hY₁F⟩
    · rw [Finset.card_insert_of_notMem hyNotY₁, hY₁c]
    · rw [Finset.sum_insert hyNotY₁, Nat.cast_add, hyCast, hY₁s, Fin.sum_univ_castSucc, add_comm]

/-! ### Section 4: Theorem 1 (`erdos_338.variants.bounded_by_order`) -/

/-- Explicit universal bound `f : ℕ → ℕ` for Erdős Problem #338 (`bounded_by_order`). -/
def f_erdos338 (h : ℕ) : ℕ :=
  match h with
  | 0 => 0
  | 1 => 1
  | h => K_bound h (H_local h) + H_local h

/-- **Theorem 1 (`erdos_338.variants.bounded_by_order`):**
Assuming `KneserInfiniteAP`, there exists a universal function `f : ℕ → ℕ` such that every
asymptotic basis `A : Set ℕ` of order `h` that has *some* finite restricted order satisfies
`HasRestrictedOrder A (f h)`. -/
theorem bounded_by_order_of_kneser (hkneser : KneserInfiniteAP) :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h) := by
  classical
  refine ⟨f_erdos338, fun A h hA hres => ?_⟩
  -- Handle h = 0 and h = 1 directly
  match h with
  | 0 =>
    exfalso
    rw [HasOrder, Filter.eventually_atTop] at hA
    rcases hA with ⟨N₁, hN₁⟩
    rcases hN₁ (max N₁ 1) (le_max_left _ _) with ⟨T, _, hTc, hTs⟩
    have hT0 : T = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTc)
    subst hT0
    simp at hTs
    have : 1 ≤ max N₁ 1 := le_max_right _ _
    omega
  | 1 =>
    dsimp [f_erdos338]
    rw [HasOrder, Filter.eventually_atTop] at hA
    rw [HasRestrictedOrder, Filter.eventually_atTop]
    rcases hA with ⟨N₁, hN₁⟩
    refine ⟨max N₁ 1, fun m hm => ?_⟩
    rcases hN₁ m (le_trans (le_max_left _ _) hm) with ⟨T, hTA, hTc, hTs⟩
    have hm_pos : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hT_ne : T ≠ 0 := by
      intro h0; subst h0; simp at hTs; omega
    have hT_card1 : T.card = 1 := by
      have : 0 < T.card := Multiset.card_pos.mpr hT_ne
      omega
    rcases Multiset.card_eq_one.mp hT_card1 with ⟨x, rfl⟩
    simp at hTs
    subst hTs
    exact ⟨{x}, fun y hy => by simp only [Finset.mem_singleton] at hy; rw [hy]; exact hTA x (by simp),
      by simp, by simp⟩
  | h' + 2 =>
    set h := h' + 2
    have hh : 1 ≤ h := by omega
    have hf_eq : f_erdos338 h = K_bound h (H_local h) + H_local h := rfl
    rw [hf_eq]
    -- Reduce to A' = A \ {0}
    let A' : Set ℕ := A \ {0}
    have hA'_ord : HasOrder A' h := hasOrder_diff_zero hA
    have h0_not : (0 : ℕ) ∉ A' := fun hmem => hmem.2 rfl
    rcases hres with ⟨t, ht⟩
    have hA'_res : HasRestrictedOrder A' t := hasRestrictedOrder_diff_zero ht
    suffices hgoal : HasRestrictedOrder A' (K_bound h (H_local h) + H_local h) by
      exact hasRestrictedOrder_mono_set Set.sdiff_subset hgoal
    -- Step 1: Apply Lemma 5 with b = H_local h
    rcases uniform_ap_avoiding_F hkneser hh hA'_ord h0_not (H_local h) with
      ⟨g, N₀, a, hg_pos, ha_lt, hAP⟩
    haveI : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
    -- Step 2: Reduce A' mod g into infinite classes S and finite exceptional set E
    let S : Finset (ZMod g) :=
      Finset.univ.filter (fun r => {x ∈ A' | (x : ZMod g) = r}.Infinite)
    let Eset : Set ℕ := {x ∈ A' | (x : ZMod g) ∉ S}
    have hEfin : Eset.Finite := by
      have hsub : Eset ⊆ ⋃ r ∈ (Finset.univ.filter (· ∉ S) : Finset (ZMod g)),
          {x ∈ A' | (x : ZMod g) = r} := by
        intro x hx
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩) ⟨hx.1, rfl⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.biUnion (Finset.finite_toSet _) (fun r hr => ?_)
      have hrNotS : r ∉ S := (Finset.mem_filter.mp hr).2
      have hnotInf : ¬ {x ∈ A' | (x : ZMod g) = r}.Infinite := by
        intro hinf
        exact hrNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf⟩)
      exact Set.not_infinite.mp hnotInf
    let Efin : Finset ℕ := hEfin.toFinset
    let ι := {x : ℕ // x ∈ Efin}
    let val : ι → ZMod g := fun u => ((u.1 : ℕ) : ZMod g)
    have hE_iff : ∀ x : ℕ, x ∈ Efin ↔ x ∈ A' ∧ (x : ZMod g) ∉ S := fun x => hEfin.mem_toFinset
    -- Verify ordinary h-cover hypothesis for Lemma 4
    have hcover : ∀ r : ZMod g, ∃ (s : ZMod g) (j : ℕ) (y : Fin j → ZMod g),
        s ∈ S ∧ j ≤ h - 1 ∧
        (∀ i, y i ∈ S ∨ ∃ u : ι, val u = y i) ∧
        s + ∑ i, y i = r := by
      rw [HasOrder, Filter.eventually_atTop] at hA'_ord
      rcases hA'_ord with ⟨N₁, hN₁⟩
      let B₀ : ℕ := Efin.sup id
      intro r
      let m : ℕ := (max N₁ (h * B₀ + 1) / g + 1) * g + r.val
      have hm_ge1 : N₁ ≤ m := by
        have h1 : max N₁ (h * B₀ + 1) < (max N₁ (h * B₀ + 1) / g + 1) * g := by
          have := Nat.div_add_mod (max N₁ (h * B₀ + 1)) g
          have := Nat.mod_lt (max N₁ (h * B₀ + 1)) hg_pos
          nlinarith
        have h2 : N₁ ≤ max N₁ (h * B₀ + 1) := le_max_left _ _
        omega
      have hm_gtB : h * B₀ < m := by
        have h1 : max N₁ (h * B₀ + 1) < (max N₁ (h * B₀ + 1) / g + 1) * g := by
          have := Nat.div_add_mod (max N₁ (h * B₀ + 1)) g
          have := Nat.mod_lt (max N₁ (h * B₀ + 1)) hg_pos
          nlinarith
        have h2 : h * B₀ + 1 ≤ max N₁ (h * B₀ + 1) := le_max_right _ _
        omega
      have hm_cast : ((m : ℕ) : ZMod g) = r := by
        dsimp [m]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      rcases hN₁ m hm_ge1 with ⟨T, hTA', hTc, hTs⟩
      -- Not every element of T can lie in Efin (else T.sum ≤ h * B₀ < m)
      have hex_notE : ∃ x₀ ∈ T, x₀ ∉ Efin := by
        by_contra hall
        push Not at hall
        have hTle : ∀ U : Multiset ℕ, (∀ x ∈ U, x ∈ Efin) → U.sum ≤ U.card * B₀ := by
          intro U
          induction U using Multiset.induction_on with
          | empty => intro _; simp
          | cons a u ih =>
            intro hU
            rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
            have ha : a ≤ B₀ := Finset.le_sup (f := id) (hU a (Multiset.mem_cons_self a u))
            have hu : u.sum ≤ u.card * B₀ := ih (fun x hx => hU x (Multiset.mem_cons_of_mem hx))
            omega
        have hle := le_trans (hTle T hall) (Nat.mul_le_mul_right B₀ hTc)
        omega
      rcases hex_notE with ⟨x₀, hx₀T, hx₀notE⟩
      have hx₀S : ((x₀ : ℕ) : ZMod g) ∈ S := by
        by_contra hnotS
        exact hx₀notE ((hE_iff x₀).mpr ⟨hTA' x₀ hx₀T, hnotS⟩)
      let T' : Multiset ℕ := T.erase x₀
      have hcons : x₀ ::ₘ T' = T := Multiset.cons_erase hx₀T
      have hT'c : T'.card ≤ h - 1 := by
        have h1 : (x₀ ::ₘ T').card = T.card := congrArg Multiset.card hcons
        rw [Multiset.card_cons] at h1
        omega
      let L : List ℕ := T'.toList
      have hLcoe : (L : Multiset ℕ) = T' := Multiset.coe_toList T'
      have hLlen : L.length = T'.card := by rw [← Multiset.coe_card, hLcoe]
      have hLsum : L.sum = T'.sum := by rw [← hLcoe, Multiset.sum_coe]
      have hsum_fin_list : ∀ xs : List ℕ, (∑ i : Fin xs.length, xs.get i) = xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs' ih =>
          change ∑ i : Fin (xs'.length + 1), (x :: xs').get i = (x :: xs').sum
          rw [Fin.sum_univ_succ, List.sum_cons, ← ih]
          rfl
      refine ⟨((x₀ : ℕ) : ZMod g), L.length, fun i => ((L.get i : ℕ) : ZMod g),
        hx₀S, by omega, ?_, ?_⟩
      · intro i
        have hmemT' : L.get i ∈ T' := by
          rw [← hLcoe, Multiset.mem_coe]
          exact List.get_mem L i
        have hmemA' : L.get i ∈ A' := hTA' _ (Multiset.mem_of_mem_erase hmemT')
        by_cases hS : ((L.get i : ℕ) : ZMod g) ∈ S
        · exact Or.inl hS
        · exact Or.inr ⟨⟨L.get i, (hE_iff _).mpr ⟨hmemA', hS⟩⟩, rfl⟩
      · have hsum_list : (∑ i : Fin L.length, ((L.get i : ℕ) : ZMod g)) = ((L.sum : ℕ) : ZMod g) := by
          rw [← Nat.cast_sum, hsum_fin_list L]
        rw [hsum_list, hLsum, ← Nat.cast_add]
        have hTsum_eq : x₀ + T'.sum = m := by
          rw [← Multiset.sum_cons, hcons, hTs]
        rw [hTsum_eq, hm_cast]
    -- Verify generating hypothesis hgen for Lemma 4 (directly from HasRestrictedOrder A' t!)
    have hgen : ∀ r : ZMod g, ∃ (a : ℕ) (s : Fin a → ZMod g) (U : Finset ι),
        (∀ i, s i ∈ S) ∧ (∑ i, s i) + ∑ u ∈ U, val u = r := by
      rw [HasRestrictedOrder, Filter.eventually_atTop] at hA'_res
      rcases hA'_res with ⟨N₂, hN₂⟩
      intro r
      let m : ℕ := (N₂ / g + 1) * g + r.val
      have hm_ge : N₂ ≤ m := by
        have h1 : N₂ < (N₂ / g + 1) * g := by
          have := Nat.div_add_mod N₂ g
          have := Nat.mod_lt N₂ hg_pos
          nlinarith
        omega
      have hm_cast : ((m : ℕ) : ZMod g) = r := by
        dsimp [m]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      rcases hN₂ m hm_ge with ⟨F, hFA', _, hFs⟩
      let FE : Finset ℕ := F.filter (· ∈ Efin)
      let FS : Finset ℕ := F.filter (· ∉ Efin)
      have hdisj : Disjoint FE FS := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : FE ∪ FS = F := Finset.filter_union_filter_not_eq _ F
      let U : Finset ι := Finset.univ.filter (fun u => u.1 ∈ FE)
      have hFE_eq : FE = U.image Subtype.val := by
        ext x
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, hx, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact hu
      have hU_sum : ((∑ x ∈ FE, x : ℕ) : ZMod g) = ∑ u ∈ U, val u := by
        rw [hFE_eq, Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h), Nat.cast_sum]
      let eqS : FS ≃ Fin FS.card := FS.equivFin
      let svec : Fin FS.card → ZMod g := fun i => (((eqS.symm i : ℕ)) : ZMod g)
      have hsvec_mem : ∀ i, svec i ∈ S := by
        intro i
        have hmem := (eqS.symm i).property
        have hmemA' := hFA' _ (Finset.mem_filter.mp hmem).1
        have hnotE := (Finset.mem_filter.mp hmem).2
        by_contra hnotS
        exact hnotE ((hE_iff _).mpr ⟨hmemA', hnotS⟩)
      have hsvec_sum : ∑ i : Fin FS.card, svec i = ((∑ x ∈ FS, x : ℕ) : ZMod g) := by
        rw [Nat.cast_sum]
        symm
        rw [← Finset.sum_coe_sort FS (fun x => ((x : ℕ) : ZMod g))]
        exact Fintype.sum_equiv eqS (fun x : FS => ((x : ℕ) : ZMod g)) svec (fun x => by
          dsimp [svec]; rw [Equiv.symm_apply_apply])
      refine ⟨FS.card, svec, U, hsvec_mem, ?_⟩
      rw [hsvec_sum, ← hU_sum, ← Nat.cast_add, add_comm, ← Finset.sum_union hdisj, hunion, hFs, hm_cast]
    -- Step 3: Apply Lemma 4 (Uniform Finite-Group Completeness)!
    have hcomp : grpRes S val (H_local h) = Finset.univ :=
      uniform_finite_group_completeness S val h hh hcover hgen
    -- Step 4: Lift a representative finset Ev v ⊆ A' of size ≤ H_local h for every v : ZMod g
    have hS_inf : ∀ r ∈ S, {x ∈ A' | (x : ZMod g) = r}.Infinite :=
      fun r hr => (Finset.mem_filter.mp hr).2
    have hex_Ev : ∀ v : ZMod g, ∃ E : Finset ℕ,
        (∀ x ∈ E, x ∈ A') ∧ E.card ≤ H_local h ∧
        ((∑ x ∈ E, x : ℕ) : ZMod g) = v - ((a : ℕ) : ZMod g) := by
      intro v
      have hmem : v - ((a : ℕ) : ZMod g) ∈ grpRes S val (H_local h) := by
        rw [hcomp]; exact Finset.mem_univ _
      rcases mem_grpRes.mp hmem with ⟨av, sv, Uv, hsv, hlen, hsum⟩
      let UE : Finset ℕ := Uv.image Subtype.val
      have hUE_card : UE.card = Uv.card := Finset.card_image_of_injective Uv Subtype.val_injective
      have hUE_sum : ((∑ x ∈ UE, x : ℕ) : ZMod g) = ∑ u ∈ Uv, val u := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h), Nat.cast_sum]
      rcases exists_distinct_lift_of_infinite hS_inf av sv UE hsv with
        ⟨Yv, hYvA', hdisjY, hYvc, hYvs⟩
      refine ⟨Yv ∪ UE, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hxY | hxU
        · exact hYvA' x hxY
        · rcases Finset.mem_image.mp hxU with ⟨u, _, rfl⟩
          exact ((hE_iff u.1).mp u.2).1
      · rw [Finset.card_union_of_disjoint hdisjY, hYvc, hUE_card]
        exact hlen
      · rw [Finset.sum_union hdisjY, Nat.cast_add, hYvs, hUE_sum, hsum]
    choose Ev hEvA' hEvCard hEvSum using hex_Ev
    -- Step 5: Assemble for all sufficiently large n ≥ M₀
    let M₀ : ℕ := N₀ + (Finset.univ : Finset (ZMod g)).sup (fun v => ∑ x ∈ Ev v, x)
    rw [HasRestrictedOrder, Filter.eventually_atTop]
    refine ⟨M₀, fun n hn => ?_⟩
    set v : ZMod g := (n : ZMod g)
    set ev : ℕ := ∑ x ∈ Ev v, x
    have hev_le : ev ≤ (Finset.univ : Finset (ZMod g)).sup (fun w => ∑ x ∈ Ev w, x) :=
      Finset.le_sup (f := fun w => ∑ x ∈ Ev w, x) (Finset.mem_univ v)
    have hn_sub_ge : N₀ ≤ n - ev := by omega
    have hn_sub_add : (n - ev) + ev = n := Nat.sub_add_cancel (by omega)
    have hn_sub_cast : (((n - ev : ℕ)) : ZMod g) = ((a : ℕ) : ZMod g) := by
      have h1 : (((n - ev : ℕ)) : ZMod g) + ((ev : ℕ) : ZMod g) = v := by
        rw [← Nat.cast_add, hn_sub_add]
      have h2 : ((ev : ℕ) : ZMod g) = v - ((a : ℕ) : ZMod g) := hEvSum v
      rw [h2] at h1
      calc (((n - ev : ℕ)) : ZMod g)
          = ((((n - ev : ℕ)) : ZMod g) + (v - ((a : ℕ) : ZMod g))) - (v - ((a : ℕ) : ZMod g)) := by
            abel
        _ = v - (v - ((a : ℕ) : ZMod g)) := by rw [h1]
        _ = ((a : ℕ) : ZMod g) := by abel
    have hn_sub_mod : (n - ev) % g = a := by
      have hval := congrArg ZMod.val hn_sub_cast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt] at hval
      exact hval
    rcases hAP (Ev v) (hEvA' v) (hEvCard v) (n - ev) hn_sub_ge hn_sub_mod with
      ⟨Un, hUnA', hUnc, hUns⟩
    have hdisj_Un_Ev : Disjoint Un (Ev v) := by
      rw [Finset.disjoint_left]
      intro x hxU hxE
      exact (hUnA' x hxU).2 hxE
    refine ⟨Un ∪ Ev v, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxE
      · exact (hUnA' x hxU).1
      · exact hEvA' v x hxE
    · rw [Finset.card_union_of_disjoint hdisj_Un_Ev]
      have := hEvCard v
      omega
    · rw [Finset.sum_union hdisj_Un_Ev, hUns]
      exact hn_sub_add

/-! ### Section 5: Bonus Theorem 2 (HHP 2007 Conjecture 1) -/

/-- **Bonus Theorem 2 (Resolution of Hegyvári–Hennecart–Plagne 2007, Conjecture 1):**
Assuming `KneserInfiniteAP`, for every `h ≥ 2`, there exists `K₀ : ℕ` (depending ONLY on `h`)
such that for every asymptotic basis `A : Set ℕ` of order `h`, the exact `K₀`-fold restricted
sumset `{∑ x ∈ S, x | S ⊆ A, S.card = K₀}` has bounded gaps. -/
theorem hhp_2007_conjecture_1_of_kneser (hkneser : KneserInfiniteAP) :
    ∀ h ≥ 2, ∃ K₀ : ℕ, ∀ A : Set ℕ, HasOrder A h →
      ∃ G N₀ : ℕ, ∀ n ≥ N₀, ∃ m, n ≤ m ∧ m ≤ n + G ∧
        ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card = K₀ ∧ ∑ x ∈ S, x = m := by
  classical
  intro h hh
  refine ⟨K_bound h 0, fun A hA => ?_⟩
  let A' : Set ℕ := A \ {0}
  have hA'_ord : HasOrder A' h := hasOrder_diff_zero hA
  have h0_not : (0 : ℕ) ∉ A' := fun hmem => hmem.2 rfl
  rcases uniform_ap_avoiding_F hkneser (by omega) hA'_ord h0_not 0 with
    ⟨g, N₀, a, hg_pos, ha_lt, hAP⟩
  have hA'_inf : A'.Infinite := infinite_of_hasOrder (by omega) hA'_ord
  rcases hA'_inf.exists_subset_card_eq (2 * K_bound h 0) with ⟨Cset, hCsub, hCcard⟩
  let C : ℕ := ∑ x ∈ Cset, x
  refine ⟨g + C, N₀, fun n hn => ?_⟩
  -- Find q ∈ [n, n + g - 1] with q % g = a
  let δ : ℕ := (a + g - n % g) % g
  let q : ℕ := n + δ
  have hδ_lt : δ < g := Nat.mod_lt _ hg_pos
  have hq_ge : N₀ ≤ q := by omega
  have hq_mod : q % g = a := by
    have hmod_n : n % g < g := Nat.mod_lt n hg_pos
    have h1 : (n % g + (a + g - n % g)) = a + g := by omega
    calc (n + (a + g - n % g) % g) % g
        = (n + (a + g - n % g)) % g := Nat.add_mod_mod _ _ _
      _ = (n % g + (a + g - n % g) % g) % g := Nat.add_mod _ _ _
      _ = (n % g + (a + g - n % g)) % g := Nat.add_mod_mod _ _ _
      _ = (a + g) % g := by rw [h1]
      _ = a % g := Nat.add_mod_right a g
      _ = a := Nat.mod_eq_of_lt ha_lt
  rcases hAP ∅ (by simp) (by simp) q hq_ge hq_mod with ⟨U, hUA', hUc, hUs⟩
  -- Pad U with K₀ - U.card elements from Cset \ U
  have hdiff_ge : K_bound h 0 - U.card ≤ (Cset \ U).card := by
    have h1 : Cset.card - U.card ≤ (Cset \ U).card := Finset.le_card_sdiff U Cset
    omega
  rcases Finset.exists_subset_card_eq hdiff_ge with ⟨V, hVsub, hVcard⟩
  have hUV_disj : Disjoint U V :=
    Finset.disjoint_of_subset_right hVsub Finset.disjoint_sdiff
  have hV_sum_le : ∑ x ∈ V, x ≤ C :=
    Finset.sum_le_sum_of_subset (Finset.Subset.trans hVsub Finset.sdiff_subset)
  refine ⟨q + ∑ x ∈ V, x, by omega, by omega, U ∪ V, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxV
    · exact (hUA' x hxU).1.1
    · exact (hCsub (Finset.sdiff_subset (hVsub hxV))).1
  · rw [Finset.card_union_of_disjoint hUV_disj, hVcard]
    omega
  · rw [Finset.sum_union hUV_disj, hUs]

end Erdos338
