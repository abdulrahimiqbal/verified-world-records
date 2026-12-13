import Erdos338.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem #338 — Support-Peeling Lemma and Uniform Density Bounds

This file proves:
1. `card_ordSumset_Icc_le` (Lemma 1): For every `A : Set ℕ` and `h, N : ℕ`,
   `Set.ncard (ordSumset A h ∩ Set.Icc 0 N) ≤ 2 ^ h * Set.ncard (resSumset A h ∩ Set.Icc 0 N)`.
2. `eventually_two_pow_mul_resSumset_ge` (Corollary 1): Every asymptotic basis of order `h ≥ 1`
   has `N ≤ 2 ^ (h + 1) * Set.ncard (resSumset A h ∩ Set.Icc 1 N)` for all sufficiently large `N`.
3. `finite_group_resSumset_card_ge` (Lemma 2): Uniform lower bound `M ≤ 2 ^ h * (grpRes S val h).card`
   in `ZMod M`.
-/

namespace Erdos338

open scoped BigOperators
open Filter

/-! ### Section 1: Support-Peeling Lemma (Lemma 1) -/

/-- Monotonicity of `resSumset` in the number of summands. -/
lemma resSumset_mono {A : Set ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    resSumset A r₁ ⊆ resSumset A r₂ := by
  rintro m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, hSA, le_trans hScard hr, hSsum⟩

/-- Monotonicity of `ordSumset` in the number of summands. -/
lemma ordSumset_mono {A : Set ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    ordSumset A r₁ ⊆ ordSumset A r₂ := by
  rintro m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, hSA, le_trans hScard hr, hSsum⟩

/-- `0` is always in `resSumset A r` (via the empty finset). -/
lemma zero_mem_resSumset (A : Set ℕ) (r : ℕ) : (0 : ℕ) ∈ resSumset A r :=
  ⟨∅, by simp, by simp, by simp⟩

/-- A fixed representative subset `F_{r, s} ⊆ A` of cardinality `≤ r` and sum `s`,
whenever `s ∈ resSumset A r`. -/
noncomputable def repSet (A : Set ℕ) (r s : ℕ) : Finset ℕ := by
  classical
  exact if hs : s ∈ resSumset A r then Classical.choose hs else ∅

lemma repSet_subset {A : Set ℕ} {r s : ℕ} (hs : s ∈ resSumset A r) :
    ∀ x ∈ repSet A r s, x ∈ A := by
  classical
  rw [repSet, dif_pos hs]
  exact (Classical.choose_spec hs).1

lemma repSet_card_le {A : Set ℕ} {r s : ℕ} (hs : s ∈ resSumset A r) :
    (repSet A r s).card ≤ r := by
  classical
  rw [repSet, dif_pos hs]
  exact (Classical.choose_spec hs).2.1

lemma repSet_sum {A : Set ℕ} {r s : ℕ} (hs : s ∈ resSumset A r) :
    ∑ x ∈ repSet A r s, x = s := by
  classical
  rw [repSet, dif_pos hs]
  exact (Classical.choose_spec hs).2.2

/-- Terminating support-peeling iteration: starting from any triple `(r, s, U)` with
`s ∈ resSumset A r`, `U` a multiset in `A`, and `r + U.card ≤ h`, we can absorb elements of `U`
not lying in `repSet A r s` until every remaining element of `U'` lies in `repSet A r' s'`. -/
private lemma support_peeling_aux (A : Set ℕ) (h : ℕ) :
    ∀ (k r s : ℕ) (U : Multiset ℕ),
      U.card = k →
      r + U.card ≤ h →
      s ∈ resSumset A r →
      (∀ x ∈ U, x ∈ A) →
      ∃ (r' s' : ℕ) (U' : Multiset ℕ),
        r' ≤ h ∧
        s' ∈ resSumset A r' ∧
        r' + U'.card ≤ h ∧
        (∀ x ∈ U', x ∈ repSet A r' s') ∧
        s' + U'.sum = s + U.sum := by
  intro k
  induction k with
  | zero =>
    intro r s U hcard hrU hs hUA
    have hU0 : U = 0 := Multiset.card_eq_zero.mp hcard
    subst hU0
    exact ⟨r, s, 0, by omega, hs, hrU, by simp, rfl⟩
  | succ m ih =>
    intro r s U hcard hrU hs hUA
    by_cases hsub : ∀ x ∈ U, x ∈ repSet A r s
    · exact ⟨r, s, U, by omega, hs, hrU, hsub, rfl⟩
    · push Not at hsub
      rcases hsub with ⟨x, hxU, hxnot⟩
      let U₁ : Multiset ℕ := U.erase x
      have hcons : x ::ₘ U₁ = U := Multiset.cons_erase hxU
      have hcard₁ : U₁.card = m := by
        have h1 : (x ::ₘ U₁).card = U.card := congrArg Multiset.card hcons
        rw [Multiset.card_cons, hcard] at h1
        omega
      have hs₁ : s + x ∈ resSumset A (r + 1) := by
        refine ⟨insert x (repSet A r s), ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with hyx | hy'
          · rw [hyx]; exact hUA x hxU
          · exact repSet_subset hs y hy'
        · rw [Finset.card_insert_of_notMem hxnot]
          have := repSet_card_le hs
          omega
        · rw [Finset.sum_insert hxnot, repSet_sum hs, add_comm]
      have hU₁A : ∀ y ∈ U₁, y ∈ A := fun y hy => hUA y (Multiset.mem_of_mem_erase hy)
      have hsum_eq : (s + x) + U₁.sum = s + U.sum := by
        rw [← hcons, Multiset.sum_cons, add_assoc]
      rcases ih (r + 1) (s + x) U₁ hcard₁ (by omega) hs₁ hU₁A with
        ⟨r', s', U', hr', hs', hrU', hsub', hsum'⟩
      exact ⟨r', s', U', hr', hs', hrU', hsub', hsum'.trans hsum_eq⟩

/-- Stars-and-bars hockey-stick bound: the multisets of cardinality `≤ k` supported in a finite
set `F : Finset ℕ` are contained in a finset of cardinality at most `Nat.choose (F.card + k) k`. -/
private lemma exists_finset_multisets_le_choose (F : Finset ℕ) :
    ∀ k : ℕ, ∃ M : Finset (Multiset ℕ),
      (∀ U : Multiset ℕ, (∀ x ∈ U, x ∈ F) → U.card ≤ k → U ∈ M) ∧
      M.card ≤ Nat.choose (F.card + k) k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro k
    refine ⟨{0}, ?_, ?_⟩
    · intro U hUF _
      have hU0 : U = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx => by
        have := hUF x hx
        simp at this)
      simp [hU0]
    · simp
  | insert a F ha ihF =>
    intro k
    induction k with
    | zero =>
      refine ⟨{0}, ?_, ?_⟩
      · intro U _ hcard
        have hU0 : U = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        simp [hU0]
      · simp
    | succ k ihk =>
      rcases ihF (k + 1) with ⟨M₁, hM₁cov, hM₁card⟩
      rcases ihk with ⟨M₂, hM₂cov, hM₂card⟩
      refine ⟨M₁ ∪ M₂.image (a ::ₘ ·), ?_, ?_⟩
      · intro U hUF hcard
        by_cases haU : a ∈ U
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨U.erase a, hM₂cov (U.erase a) ?_ ?_, Multiset.cons_erase haU⟩
          · intro x hx
            exact hUF x (Multiset.mem_of_mem_erase hx)
          · have h1 : (a ::ₘ U.erase a).card = U.card :=
              congrArg Multiset.card (Multiset.cons_erase haU)
            rw [Multiset.card_cons] at h1
            omega
        · apply Finset.mem_union_left
          refine hM₁cov U ?_ hcard
          intro x hx
          have hmem := hUF x hx
          rcases Finset.mem_insert.mp hmem with rfl | hxF
          · exact absurd hx haU
          · exact hxF
      · have hcard_ins : (insert a F).card = F.card + 1 := Finset.card_insert_of_notMem ha
        have hstep1 : (M₁ ∪ M₂.image (a ::ₘ ·)).card ≤ M₁.card + M₂.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
        have hchoose :
            Nat.choose (F.card + (k + 1)) (k + 1) + Nat.choose ((insert a F).card + k) k =
              Nat.choose ((insert a F).card + (k + 1)) (k + 1) := by
          rw [hcard_ins]
          have h1 : F.card + (k + 1) = F.card + k + 1 := by omega
          have h2 : F.card + 1 + k = F.card + k + 1 := by omega
          have h3 : F.card + 1 + (k + 1) = F.card + k + 2 := by omega
          rw [h1, h2, h3, add_comm, Nat.choose_succ_succ (F.card + k + 1) k]
        omega

/-- Helper relating `Set.ncard (X ∩ Set.Icc a b)` to the cardinality of a filtered `Finset.Icc`. -/
lemma ncard_inter_Icc_eq (X : Set ℕ) (a b : ℕ) [DecidablePred (· ∈ X)] :
    Set.ncard (X ∩ Set.Icc a b) = ((Finset.Icc a b).filter (· ∈ X)).card := by
  have hEq : X ∩ Set.Icc a b = (((Finset.Icc a b).filter (· ∈ X) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [hEq, Set.ncard_coe_finset]

/-- **Lemma 1 (Support-Peeling Inequality):** For every `A : Set ℕ` and `h, N : ℕ`,
`|S_h(A) ∩ [0, N]| ≤ 2 ^ h * |R_h(A) ∩ [0, N]|`. -/
theorem card_ordSumset_Icc_le (A : Set ℕ) (h N : ℕ) :
    Set.ncard (ordSumset A h ∩ Set.Icc 0 N) ≤ 2 ^ h * Set.ncard (resSumset A h ∩ Set.Icc 0 N) := by
  classical
  rw [ncard_inter_Icc_eq, ncard_inter_Icc_eq]
  let R : ℕ → Finset ℕ := fun r => (Finset.Icc 0 N).filter (· ∈ resSumset A r)
  let S : Finset ℕ := (Finset.Icc 0 N).filter (· ∈ ordSumset A h)
  change S.card ≤ 2 ^ h * (R h).card
  -- For each r and s, choose a finset M r s of multisets supported in repSet A r s of card ≤ h - r
  let M : ℕ → ℕ → Finset (Multiset ℕ) := fun r s =>
    Classical.choose (exists_finset_multisets_le_choose (repSet A r s) (h - r))
  have hM_spec : ∀ r s,
      (∀ U : Multiset ℕ, (∀ x ∈ U, x ∈ repSet A r s) → U.card ≤ h - r → U ∈ M r s) ∧
      (M r s).card ≤ Nat.choose ((repSet A r s).card + (h - r)) (h - r) :=
    fun r s => Classical.choose_spec (exists_finset_multisets_le_choose (repSet A r s) (h - r))
  -- Cover S by the biUnion over r ≤ h and s ∈ R r
  have hS_sub : S ⊆ (Finset.range (h + 1)).biUnion
      (fun r => (R r).biUnion (fun s => (M r s).image (fun U => s + U.sum))) := by
    intro n hn
    have hnIcc : n ∈ Finset.Icc 0 N := (Finset.mem_filter.mp hn).1
    have hnOrd : n ∈ ordSumset A h := (Finset.mem_filter.mp hn).2
    rcases hnOrd with ⟨T, hTA, hTcard, hTsum⟩
    rcases support_peeling_aux A h T.card 0 0 T rfl (by omega) (zero_mem_resSumset A 0) hTA with
      ⟨r', s', U', hr', hs', hrU', hsub', hsum'⟩
    have hs'N : s' ≤ N := by
      have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
      omega
    have hs'R : s' ∈ R r' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs'N⟩, hs'⟩
    refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_range.mpr (Nat.lt_succ_of_le hr'), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨s', hs'R, ?_⟩
    refine Finset.mem_image.mpr ⟨U', (hM_spec r' s').1 U' hsub' (by omega), ?_⟩
    omega
  -- Estimate cardinalities
  have hcard_le : S.card ≤ ∑ r ∈ Finset.range (h + 1), (R r).card * Nat.choose h r := by
    calc S.card
        ≤ ((Finset.range (h + 1)).biUnion
            (fun r => (R r).biUnion (fun s => (M r s).image (fun U => s + U.sum)))).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ r ∈ Finset.range (h + 1),
            ((R r).biUnion (fun s => (M r s).image (fun U => s + U.sum))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.range (h + 1),
            ∑ s ∈ R r, ((M r s).image (fun U => s + U.sum)).card :=
          Finset.sum_le_sum (fun r _ => Finset.card_biUnion_le)
      _ ≤ ∑ r ∈ Finset.range (h + 1), ∑ s ∈ R r, Nat.choose h r := by
          refine Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun s hs => ?_))
          have hr_le : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hs_res : s ∈ resSumset A r := (Finset.mem_filter.mp hs).2
          have hrep : (repSet A r s).card ≤ r := repSet_card_le hs_res
          calc ((M r s).image (fun U => s + U.sum)).card
              ≤ (M r s).card := Finset.card_image_le
            _ ≤ Nat.choose ((repSet A r s).card + (h - r)) (h - r) := (hM_spec r s).2
            _ ≤ Nat.choose (r + (h - r)) (h - r) :=
                Nat.choose_le_choose (h - r) (Nat.add_le_add_right hrep (h - r))
            _ = Nat.choose h (h - r) := by rw [Nat.add_sub_of_le hr_le]
            _ = Nat.choose h r := Nat.choose_symm hr_le
      _ = ∑ r ∈ Finset.range (h + 1), (R r).card * Nat.choose h r := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_const, smul_eq_mul]
  calc S.card
      ≤ ∑ r ∈ Finset.range (h + 1), (R r).card * Nat.choose h r := hcard_le
    _ ≤ ∑ r ∈ Finset.range (h + 1), (R h).card * Nat.choose h r := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hr_le : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hRsub : R r ⊆ R h := by
          intro s hs
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hs).1, resSumset_mono hr_le (Finset.mem_filter.mp hs).2⟩
        exact Nat.mul_le_mul_right _ (Finset.card_le_card hRsub)
    _ = (R h).card * ∑ r ∈ Finset.range (h + 1), Nat.choose h r := by
        rw [← Finset.mul_sum]
    _ = (R h).card * 2 ^ h := by rw [Nat.sum_range_choose]
    _ = 2 ^ h * (R h).card := mul_comm _ _

/-! ### Section 2: Corollary 1 (Uniform Lower Density) -/

/-- **Corollary 1:** If `HasOrder A h` (`1 ≤ h`), then eventually
`N ≤ 2 ^ (h + 1) * Set.ncard (resSumset A h ∩ Set.Icc 1 N)`. -/
theorem eventually_two_pow_mul_resSumset_ge {A : Set ℕ} {h : ℕ} (_hh : 1 ≤ h)
    (hA : HasOrder A h) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N ≤ 2 ^ (h + 1) * Set.ncard (resSumset A h ∩ Set.Icc 1 N) := by
  classical
  rw [HasOrder, Filter.eventually_atTop] at hA
  rcases hA with ⟨N₁, hN₁⟩
  refine ⟨2 * N₁ + 2 ^ (h + 1), fun N hN => ?_⟩
  have hpow_pos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hN₁le : N₁ ≤ N := by omega
  have h1 : N + 1 - N₁ ≤ Set.ncard (ordSumset A h ∩ Set.Icc 0 N) := by
    rw [ncard_inter_Icc_eq]
    have hsub : Finset.Icc N₁ N ⊆ (Finset.Icc 0 N).filter (· ∈ ordSumset A h) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm.2⟩, hN₁ m hm.1⟩
    calc N + 1 - N₁ = (Finset.Icc N₁ N).card := by rw [Nat.card_Icc]
      _ ≤ ((Finset.Icc 0 N).filter (· ∈ ordSumset A h)).card := Finset.card_le_card hsub
  have h2 : Set.ncard (ordSumset A h ∩ Set.Icc 0 N) ≤
      2 ^ h * Set.ncard (resSumset A h ∩ Set.Icc 0 N) :=
    card_ordSumset_Icc_le A h N
  have h3 : Set.ncard (resSumset A h ∩ Set.Icc 0 N) ≤
      Set.ncard (resSumset A h ∩ Set.Icc 1 N) + 1 := by
    rw [ncard_inter_Icc_eq, ncard_inter_Icc_eq]
    have hsub : (Finset.Icc 0 N).filter (· ∈ resSumset A h) ⊆
        insert 0 ((Finset.Icc 1 N).filter (· ∈ resSumset A h)) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      by_cases hm0 : m = 0
      · simp [hm0]
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hm.1.2⟩, hm.2⟩)
        omega
    calc ((Finset.Icc 0 N).filter (· ∈ resSumset A h)).card
        ≤ (insert 0 ((Finset.Icc 1 N).filter (· ∈ resSumset A h))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 N).filter (· ∈ resSumset A h)).card + 1 :=
          Finset.card_insert_le _ _
  set c := Set.ncard (resSumset A h ∩ Set.Icc 1 N)
  have hcomb : N + 1 - N₁ ≤ 2 ^ h * (c + 1) := le_trans (le_trans h1 h2) (Nat.mul_le_mul_left _ h3)
  have hcomb2 : 2 * (N + 1 - N₁) ≤ 2 ^ (h + 1) * c + 2 ^ (h + 1) := by
    have : 2 * (2 ^ h * (c + 1)) = 2 ^ (h + 1) * c + 2 ^ (h + 1) := by rw [hpow]; ring
    omega
  omega

/-! ### Section 3: Lemma 2 (Uniform Density in `ZMod M`) -/

/-- `grpRes S val r` is the subset of `ZMod M` formed by sums of `a` elements of `S`
(with repetition) plus a subset `U : Finset ι` of tokens evaluated via `val`, with `a + U.card ≤ r`. -/
noncomputable def grpRes {M : ℕ} [NeZero M] {ι : Type*}
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r : ℕ) : Finset (ZMod M) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
      (∀ i, s i ∈ S) ∧ a + U.card ≤ r ∧ (∑ i, s i) + ∑ u ∈ U, val u = x

lemma mem_grpRes {M : ℕ} [NeZero M] {ι : Type*}
    {S : Finset (ZMod M)} {val : ι → ZMod M} {r : ℕ} {x : ZMod M} :
    x ∈ grpRes S val r ↔
      ∃ (a : ℕ) (s : Fin a → ZMod M) (U : Finset ι),
        (∀ i, s i ∈ S) ∧ a + U.card ≤ r ∧ (∑ i, s i) + ∑ u ∈ U, val u = x := by
  classical
  simp [grpRes]

lemma zero_mem_grpRes {M : ℕ} [NeZero M] {ι : Type*}
    (S : Finset (ZMod M)) (val : ι → ZMod M) (r : ℕ) :
    (0 : ZMod M) ∈ grpRes S val r := by
  rw [mem_grpRes]
  exact ⟨0, Fin.elim0, ∅, fun i => i.elim0, by simp, by simp⟩

lemma grpRes_zero {M : ℕ} [NeZero M] {ι : Type*}
    (S : Finset (ZMod M)) (val : ι → ZMod M) :
    grpRes S val 0 = {0} := by
  ext x
  rw [mem_grpRes, Finset.mem_singleton]
  constructor
  · rintro ⟨a, s, U, _, hlen, hsum⟩
    have ha : a = 0 := by omega
    have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst ha hU
    simp at hsum
    exact hsum.symm
  · rintro rfl
    exact ⟨0, Fin.elim0, ∅, fun i => i.elim0, by simp, by simp⟩

lemma grpRes_mono {M : ℕ} [NeZero M] {ι : Type*}
    (S : Finset (ZMod M)) (val : ι → ZMod M) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    grpRes S val r₁ ⊆ grpRes S val r₂ := by
  intro x hx
  rw [mem_grpRes] at hx ⊢
  rcases hx with ⟨a, s, U, hs, hlen, hsum⟩
  exact ⟨a, s, U, hs, le_trans hlen hr, hsum⟩

/-- Count of integers in `[0, K * M)` whose residue mod `M` falls in `R : Finset (ZMod M)`. -/
private lemma card_Ico_mul_filter_zmod_le {M : ℕ} [NeZero M] (R : Finset (ZMod M)) (K : ℕ) :
    ((Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R)).card ≤ K * R.card := by
  have hMpos : 0 < M := NeZero.pos M
  let f : ℕ × ZMod M → ℕ := fun p => p.1 * M + p.2.val
  have hsub : (Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R) ⊆
      (Finset.range K ×ˢ R).image f := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    refine Finset.mem_image.mpr ⟨(n / M, (n : ZMod M)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hn.2⟩
      exact (Nat.div_lt_iff_lt_mul hMpos).mpr hn.1.2
    · dsimp [f]
      rw [ZMod.val_natCast, mul_comm]
      exact Nat.div_add_mod n M
  calc ((Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R)).card
      ≤ ((Finset.range K ×ˢ R).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.range K ×ˢ R).card := Finset.card_image_le
    _ = K * R.card := by rw [Finset.card_product, Finset.card_range]

/-- **Lemma 2 (Uniform Density in `ZMod M`):** Under an ordinary `h`-cover condition with `1 ≤ h`,
`M ≤ 2 ^ h * (grpRes S val h).card`. -/
theorem finite_group_resSumset_card_ge {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ZMod M)) (val : ι → ZMod M) (h : ℕ) (hh : 1 ≤ h)
    (hcover : ∀ x : ZMod M, ∃ (s : ZMod M) (j : ℕ) (y : Fin j → ZMod M),
      s ∈ S ∧ j ≤ h - 1 ∧
      (∀ i, y i ∈ S ∨ ∃ u : ι, val u = y i) ∧
      s + ∑ i, y i = x) :
    M ≤ 2 ^ h * (grpRes S val h).card := by
  classical
  have hMpos : 0 < M := NeZero.pos M
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : ι → ℕ := fun u => (val u).val + ((e u : ℕ) + 1) * M
  have hφ_cast : ∀ u : ι, ((φ u : ℕ) : ZMod M) = val u := by
    intro u
    dsimp [φ]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have hdiv : φ u₁ / M = φ u₂ / M := congrArg (· / M) heq
    have hd : ∀ u : ι, φ u / M = (e u : ℕ) + 1 := by
      intro u
      dsimp [φ]
      rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt (ZMod.val_lt (val u)), zero_add]
    rw [hd u₁, hd u₂] at hdiv
    have hefin : (e u₁ : ℕ) = (e u₂ : ℕ) := by omega
    exact e.injective (Fin.ext hefin)
  let B : ℕ := (Fintype.card ι + 2) * M
  have hφ_lt_B : ∀ u : ι, φ u < B := by
    intro u
    have hval : (val u).val < M := ZMod.val_lt (val u)
    have heu : (e u : ℕ) < Fintype.card ι := (e u).isLt
    dsimp [φ, B]
    nlinarith
  have hB_cast : ((B : ℕ) : ZMod M) = 0 := by
    dsimp [B]
    push_cast
    rw [ZMod.natCast_self, mul_zero]
  let A : Set ℕ := Set.range φ ∪ {n : ℕ | B ≤ n ∧ (n : ZMod M) ∈ S}
  -- Step 1: A has ordinary order h
  let N₁ : ℕ := B + h * (B + M)
  have hOrd : ∀ n ≥ N₁, n ∈ ordSumset A h := by
    intro n hn
    rcases hcover (n : ZMod M) with ⟨s, j, y, hsS, hj, hy, hysum⟩
    -- Choose natural representatives a i ∈ A for each y i, with a i < B + M
    have hex_rep : ∀ i : Fin j, ∃ a : ℕ, a ∈ A ∧ a < B + M ∧ ((a : ℕ) : ZMod M) = y i := by
      intro i
      rcases hy i with hyS | ⟨u, hu⟩
      · refine ⟨B + (y i).val, ?_, ?_, ?_⟩
        · right
          refine ⟨Nat.le_add_right B _, ?_⟩
          push_cast
          rw [hB_cast, zero_add, ZMod.natCast_zmod_val]
          exact hyS
        · have := ZMod.val_lt (y i)
          omega
        · push_cast
          rw [hB_cast, zero_add, ZMod.natCast_zmod_val]
      · refine ⟨φ u, Or.inl ⟨u, rfl⟩, lt_trans (hφ_lt_B u) (by omega), ?_⟩
        rw [hφ_cast, hu]
    choose a haA haLt haCast using hex_rep
    let sum_a : ℕ := ∑ i : Fin j, a i
    have hsum_a_le : sum_a ≤ h * (B + M) := by
      calc sum_a = ∑ i : Fin j, a i := rfl
        _ ≤ ∑ _i : Fin j, (B + M) := Finset.sum_le_sum (fun i _ => le_of_lt (haLt i))
        _ = j * (B + M) := by simp
        _ ≤ h * (B + M) := Nat.mul_le_mul_right _ (by omega)
    let a₀ : ℕ := n - sum_a
    have ha₀_ge : B ≤ a₀ := by omega
    have ha₀_add : a₀ + sum_a = n := Nat.sub_add_cancel (by omega)
    have ha₀_cast : ((a₀ : ℕ) : ZMod M) = s := by
      have h1 : ((a₀ : ℕ) : ZMod M) + ((sum_a : ℕ) : ZMod M) = (n : ZMod M) := by
        rw [← Nat.cast_add, ha₀_add]
      have h2 : ((sum_a : ℕ) : ZMod M) = ∑ i : Fin j, y i := by
        dsimp [sum_a]
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => haCast i)
      rw [h2, ← hysum] at h1
      exact add_right_cancel h1
    have ha₀A : a₀ ∈ A := Or.inr ⟨ha₀_ge, by rw [ha₀_cast]; exact hsS⟩
    let T : Multiset ℕ := a₀ ::ₘ (Finset.univ : Finset (Fin j)).val.map a
    refine ⟨T, ?_, ?_, ?_⟩
    · intro x hx
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha₀A
      · rw [Multiset.mem_map] at hx'
        rcases hx' with ⟨i, _, rfl⟩
        exact haA i
    · dsimp [T]
      rw [Multiset.card_cons, Multiset.card_map]
      have : (Finset.univ : Finset (Fin j)).val.card = j := by simp
      omega
    · dsimp [T]
      rw [Multiset.sum_cons]
      have hmsum : ((Finset.univ : Finset (Fin j)).val.map a).sum = sum_a := rfl
      rw [hmsum, ha₀_add]
  -- Step 2: Every n ∈ resSumset A h reduces mod M into grpRes S val h
  have hRes_mod : ∀ n ∈ resSumset A h, ((n : ℕ) : ZMod M) ∈ grpRes S val h := by
    rintro n ⟨F, hFA, hFcard, rfl⟩
    let F_E : Finset ℕ := F.filter (· < B)
    let F_S : Finset ℕ := F.filter (fun x => ¬ x < B)
    have hF_disj : Disjoint F_E F_S :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hF_union : F_E ∪ F_S = F := Finset.filter_union_filter_not_eq _ F
    have hF_card_eq : F_E.card + F_S.card = F.card := by
      rw [← Finset.card_union_of_disjoint hF_disj, hF_union]
    have hF_sum_eq : (∑ x ∈ F, x) = (∑ x ∈ F_E, x) + (∑ x ∈ F_S, x) := by
      rw [← hF_union, Finset.sum_union hF_disj]
    let U : Finset ι := Finset.univ.filter (fun u => φ u ∈ F_E)
    have hFE_eq : F_E = U.image φ := by
      ext x
      constructor
      · intro hx
        have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
        have hxlt : x < B := (Finset.mem_filter.mp hx).2
        rcases hFA x hxF with ⟨u, rfl⟩ | ⟨hBx, _⟩
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        · omega
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
    have hU_card : U.card = F_E.card := by
      rw [hFE_eq, Finset.card_image_of_injective U hφ_inj]
    have hU_sum : ((∑ x ∈ F_E, x : ℕ) : ZMod M) = ∑ u ∈ U, val u := by
      rw [hFE_eq, Finset.sum_image (fun u₁ _ u₂ _ heq => hφ_inj heq), Nat.cast_sum]
      exact Finset.sum_congr rfl (fun u _ => hφ_cast u)
    let eqS : F_S ≃ Fin F_S.card := F_S.equivFin
    let svec : Fin F_S.card → ZMod M := fun i => ((eqS.symm i : ℕ) : ZMod M)
    have hsvec_mem : ∀ i, svec i ∈ S := by
      intro i
      have hmem : (eqS.symm i : ℕ) ∈ F_S := (eqS.symm i).property
      have hmemF : (eqS.symm i : ℕ) ∈ F := (Finset.mem_filter.mp hmem).1
      have hnotlt : ¬ (eqS.symm i : ℕ) < B := (Finset.mem_filter.mp hmem).2
      rcases hFA _ hmemF with ⟨u, hu⟩ | ⟨_, hS⟩
      · exfalso
        have := hφ_lt_B u
        omega
      · exact hS
    have hsvec_sum : (∑ i : Fin F_S.card, svec i) = ((∑ x ∈ F_S, x : ℕ) : ZMod M) := by
      rw [Nat.cast_sum]
      symm
      rw [← Finset.sum_coe_sort F_S (fun x => ((x : ℕ) : ZMod M))]
      exact Fintype.sum_equiv eqS (fun x : F_S => ((x : ℕ) : ZMod M)) svec (fun x => by
        dsimp [svec]
        rw [Equiv.symm_apply_apply])
    rw [mem_grpRes]
    refine ⟨F_S.card, svec, U, hsvec_mem, by omega, ?_⟩
    rw [hsvec_sum, ← hU_sum, ← Nat.cast_add, add_comm, ← hF_sum_eq]
  -- Step 3: Apply Lemma 1 at N = K * M for large K
  let R := grpRes S val h
  let K : ℕ := N₁ + 2 ^ h + 1
  have hKM_ge : N₁ ≤ K * M := by
    have hK_le : K ≤ K * M := Nat.le_mul_of_pos_right K hMpos
    have hN1_le_K : N₁ ≤ K := by
      dsimp [K]
      exact le_trans (Nat.le_add_right N₁ (2 ^ h)) (Nat.le_add_right _ 1)
    exact le_trans hN1_le_K hK_le
  have hOrd_card : K * M + 1 - N₁ ≤ Set.ncard (ordSumset A h ∩ Set.Icc 0 (K * M)) := by
    rw [ncard_inter_Icc_eq]
    have hsub : Finset.Icc N₁ (K * M) ⊆ (Finset.Icc 0 (K * M)).filter (· ∈ ordSumset A h) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn.2⟩, hOrd n hn.1⟩
    calc K * M + 1 - N₁ = (Finset.Icc N₁ (K * M)).card := by rw [Nat.card_Icc]
      _ ≤ ((Finset.Icc 0 (K * M)).filter (· ∈ ordSumset A h)).card := Finset.card_le_card hsub
  have hRes_card : Set.ncard (resSumset A h ∩ Set.Icc 0 (K * M)) ≤ K * R.card + 1 := by
    rw [ncard_inter_Icc_eq]
    have hsub : (Finset.Icc 0 (K * M)).filter (· ∈ resSumset A h) ⊆
        insert (K * M) ((Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases heq : n = K * M
      · simp [heq]
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn.1.1, ?_⟩, ?_⟩)
        · omega
        · exact hRes_mod n hn.2
    calc ((Finset.Icc 0 (K * M)).filter (· ∈ resSumset A h)).card
        ≤ (insert (K * M) ((Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Ico 0 (K * M)).filter (fun n : ℕ => (n : ZMod M) ∈ R)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ K * R.card + 1 := Nat.add_le_add_right (card_Ico_mul_filter_zmod_le R K) 1
  have hPeel := card_ordSumset_Icc_le A h (K * M)
  have hIneq : K * M + 1 - N₁ ≤ 2 ^ h * (K * R.card + 1) :=
    le_trans (le_trans hOrd_card hPeel) (Nat.mul_le_mul_left _ hRes_card)
  by_contra hlt
  push Not at hlt
  have hle : 2 ^ h * R.card + 1 ≤ M := hlt
  have h1 : K * (2 ^ h * R.card) + K ≤ K * M := by
    have : K * (2 ^ h * R.card + 1) ≤ K * M := Nat.mul_le_mul_left K hle
    linarith
  have h2 : 2 ^ h * (K * R.card + 1) = K * (2 ^ h * R.card) + 2 ^ h := by ring
  omega

end Erdos338
