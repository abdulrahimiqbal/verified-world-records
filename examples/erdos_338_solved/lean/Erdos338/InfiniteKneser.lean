import Erdos338.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kneser's Addition Theorem in `ℕ` (Kneser 1953, Satz 1)

Self-contained elementary formalization of Martin Kneser's 1953 proof
(*Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953), 459–484,
§§1–3, pp. 468–480) specialized to the super-unit joint density regime `p > q` (in particular
`3 * N ≤ ∑ X ∈ Xs, |X ∩ [0, N]|`), yielding an infinite arithmetic progression inside
`listSumset Xs`.

Main exported theorem: `Erdos338.kneser_infinite_ap`.
-/

namespace Erdos338

namespace InfiniteKneser

open scoped BigOperators

/-! ## Section 1: Finite Interval Counting and `sysSum` -/

/-- Cardinality of `S ∩ [a, b]` computed via `Finset.Icc`. -/
noncomputable def finCnt (S : Set ℕ) (a b : ℕ) : ℕ := by
  classical exact ((Finset.Icc a b).filter (fun x => x ∈ S)).card

lemma ncard_Icc_eq_finCnt (S : Set ℕ) (a b : ℕ) :
    Set.ncard (S ∩ Set.Icc a b) = finCnt S a b := by
  classical
  have h : S ∩ Set.Icc a b = ↑((Finset.Icc a b).filter (fun x => x ∈ S)) := by
    ext x
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]
  rfl

lemma finCnt_eq_zero_of_gt {S : Set ℕ} {a b : ℕ} (h : b < a) : finCnt S a b = 0 := by
  classical
  simp [finCnt, Finset.Icc_eq_empty_of_lt h]

lemma finCnt_mono_set {S T : Set ℕ} (hST : S ⊆ T) (a b : ℕ) :
    finCnt S a b ≤ finCnt T a b := by
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hST hx.2⟩

lemma finCnt_mono_right (S : Set ℕ) (a : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    finCnt S a b₁ ≤ finCnt S a b₂ := by
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, le_trans hx.1.2 hb⟩, hx.2⟩

lemma finCnt_le_card_Icc (S : Set ℕ) (a b : ℕ) : finCnt S a b ≤ b + 1 - a := by
  classical
  calc
    finCnt S a b ≤ (Finset.Icc a b).card := Finset.card_filter_le _ _
    _ = b + 1 - a := Nat.card_Icc a b

lemma finCnt_zero_le (S : Set ℕ) (b : ℕ) : finCnt S 0 b ≤ b + 1 := by
  simpa using finCnt_le_card_Icc S 0 b

lemma finCnt_split (S : Set ℕ) {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    finCnt S a b = finCnt S a m + finCnt S (m + 1) b := by
  classical
  have hunion :
      (Finset.Icc a b).filter (fun x => x ∈ S) =
        (Finset.Icc a m).filter (fun x => x ∈ S) ∪
          (Finset.Icc (m + 1) b).filter (fun x => x ∈ S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    by_cases hx : x ∈ S
    · simp [hx]; omega
    · simp [hx]
  have hdisj :
      Disjoint ((Finset.Icc a m).filter (fun x => x ∈ S))
        ((Finset.Icc (m + 1) b).filter (fun x => x ∈ S)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    omega
  unfold finCnt
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma finCnt_self_of_mem {S : Set ℕ} {a : ℕ} (h : a ∈ S) : finCnt S a a = 1 := by
  classical
  unfold finCnt
  rw [Finset.Icc_self]
  have hEq : ({a} : Finset ℕ).filter (fun x => x ∈ S) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact h
  rw [hEq, Finset.card_singleton]

lemma finCnt_self_of_notMem {S : Set ℕ} {a : ℕ} (h : a ∉ S) : finCnt S a a = 0 := by
  classical
  unfold finCnt
  rw [Finset.Icc_self]
  have hEq : ({a} : Finset ℕ).filter (fun x => x ∈ S) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact h
  rw [hEq, Finset.card_empty]

lemma finCnt_succ_of_mem {S : Set ℕ} {a b : ℕ} (hab : a ≤ b + 1) (hm : b + 1 ∈ S) :
    finCnt S a (b + 1) = finCnt S a b + 1 := by
  by_cases h : a ≤ b
  · rw [finCnt_split S h (Nat.lt_succ_self b), finCnt_self_of_mem hm]
  · have ha : a = b + 1 := by omega
    subst ha
    rw [finCnt_eq_zero_of_gt (Nat.lt_succ_self b), zero_add, finCnt_self_of_mem hm]

lemma finCnt_succ_of_notMem {S : Set ℕ} {a b : ℕ} (hab : a ≤ b + 1) (hm : b + 1 ∉ S) :
    finCnt S a (b + 1) = finCnt S a b := by
  by_cases h : a ≤ b
  · rw [finCnt_split S h (Nat.lt_succ_self b), finCnt_self_of_notMem hm, add_zero]
  · have ha : a = b + 1 := by omega
    subst ha
    rw [finCnt_eq_zero_of_gt (Nat.lt_succ_self b), finCnt_self_of_notMem hm]

lemma finCnt_zero_eq_one_add {S : Set ℕ} (h0 : 0 ∈ S) (b : ℕ) :
    finCnt S 0 b = 1 + finCnt S 1 b := by
  by_cases hb : b = 0
  · subst hb
    rw [finCnt_eq_zero_of_gt (by omega : 0 < 1), finCnt_self_of_mem h0]
  · rw [finCnt_split S (le_refl 0) (by omega : 0 < b), finCnt_self_of_mem h0]

lemma finCnt_shift (S : Set ℕ) (d a b : ℕ) :
    finCnt {t : ℕ | t + d ∈ S} a b = finCnt S (a + d) (b + d) := by
  classical
  unfold finCnt
  refine Finset.card_bij (fun t _ => t + d) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro t₁ _ t₂ _ h
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨x - d, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : x - d + d = x := by omega
    rw [this]
    exact hx.2

lemma finCnt_shift_left (S : Set ℕ) (d a b : ℕ) :
    finCnt {t : ℕ | d + t ∈ S} a b = finCnt S (d + a) (d + b) := by
  have hset : {t : ℕ | d + t ∈ S} = {t : ℕ | t + d ∈ S} := by
    ext t; simp [add_comm]
  rw [hset, finCnt_shift, add_comm a d, add_comm b d]

lemma finCnt_eq_full_of_subset {S : Set ℕ} {a b : ℕ} (_ : a ≤ b)
    (hsub : ∀ x, a ≤ x → x ≤ b → x ∈ S) :
    finCnt S a b = b + 1 - a := by
  classical
  unfold finCnt
  have hEq : (Finset.Icc a b).filter (fun x => x ∈ S) = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact hsub x hx.1 hx.2
  rw [hEq, Nat.card_Icc]

lemma mem_of_finCnt_ge_full {S : Set ℕ} {k : ℕ} (h : k + 1 ≤ finCnt S 0 k) :
    ∀ x ≤ k, x ∈ S := by
  classical
  have hsub : (Finset.Icc 0 k).filter (fun x => x ∈ S) ⊆ Finset.Icc 0 k :=
    Finset.filter_subset _ _
  have hcard : (Finset.Icc 0 k).card ≤ ((Finset.Icc 0 k).filter (fun x => x ∈ S)).card := by
    rw [Nat.card_Icc]
    simpa [finCnt] using h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x hx
  have hx' : x ∈ (Finset.Icc 0 k).filter (fun x => x ∈ S) := by
    rw [heq, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, hx⟩
  exact (Finset.mem_filter.mp hx').2

lemma finCnt_sub_le (S : Set ℕ) (N e : ℕ) :
    finCnt S 0 N ≤ finCnt S 0 (N - e) + e := by
  by_cases h : e = 0
  · subst h; simp
  by_cases hNe : N ≤ e
  · have h1 : finCnt S 0 N ≤ N + 1 := finCnt_zero_le S N
    by_cases h0 : 0 ∈ S
    · have h2 : 1 ≤ finCnt S 0 (N - e) := by
        rw [finCnt_zero_eq_one_add h0]; omega
      omega
    · have h1' : finCnt S 0 N ≤ N := by
        classical
        have hsub : (Finset.Icc 0 N).filter (fun x => x ∈ S) ⊆ Finset.Icc 1 N := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          have hx0 : x ≠ 0 := fun h' => h0 (h' ▸ hx.2)
          exact ⟨by omega, hx.1.2⟩
        calc
          finCnt S 0 N ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
          _ = N := by rw [Nat.card_Icc]; omega
      omega
  · have hlt : N - e < N := by omega
    rw [finCnt_split S (Nat.zero_le (N - e)) hlt]
    have htail : finCnt S (N - e + 1) N ≤ e := by
      have := finCnt_le_card_Icc S (N - e + 1) N
      omega
    omega

/-- Sumset of a head set `A₀` and a family `As : Fin n → Set ℕ`. -/
def sysSum {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) : Set ℕ :=
  {z | ∃ a₀ ∈ A₀, ∃ f : Fin n → ℕ, (∀ i, f i ∈ As i) ∧ z = a₀ + ∑ i : Fin n, f i}

lemma mem_listSumset_iff_fin (Ls : List (Set ℕ)) (z : ℕ) :
    z ∈ listSumset Ls ↔
      ∃ f : Fin Ls.length → ℕ, (∀ i, f i ∈ Ls.get i) ∧ z = ∑ i : Fin Ls.length, f i := by
  induction Ls generalizing z with
  | nil =>
    simp only [listSumset, Set.mem_singleton_iff, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    constructor
    · intro hz
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, hz⟩
    · rintro ⟨_, _, hz⟩
      exact hz
  | cons X Xs ih =>
    simp only [listSumset, Set.mem_setOf_eq, List.length_cons]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases (ih y).mp hy with ⟨f, hf, rfl⟩
      refine ⟨Fin.cons x f, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hx
        · intro j
          simpa using hf j
      · rw [Fin.sum_univ_succ]
        simp
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, ?_, ∑ i : Fin Xs.length, f i.succ, ?_, ?_⟩
      · simpa using hf 0
      · rw [ih]
        exact ⟨fun i => f i.succ, fun i => by simpa using hf i.succ, rfl⟩
      · rw [Fin.sum_univ_succ]

lemma listSumset_cons_eq_sysSum (A₀ : Set ℕ) (tail : List (Set ℕ)) :
    listSumset (A₀ :: tail) = sysSum A₀ (fun i : Fin tail.length => tail.get i) := by
  ext z
  simp only [listSumset, sysSum, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a₀, ha₀, y, hy, rfl⟩
    rcases (mem_listSumset_iff_fin tail y).mp hy with ⟨f, hf, rfl⟩
    exact ⟨a₀, ha₀, f, hf, rfl⟩
  · rintro ⟨a₀, ha₀, f, hf, rfl⟩
    exact ⟨a₀, ha₀, ∑ i, f i, (mem_listSumset_iff_fin tail _).mpr ⟨f, hf, rfl⟩, rfl⟩

/-! ## Section 2: Dyson `e`-Transforms and Derived Systems (Kneser pp. 468–470) -/

/-- One-step Dyson `e`-transform on `(A₀, As)` at index `i₀` with shift `e ∈ A₀`. -/
def eStepA₀ {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (i₀ : Fin n) (e : ℕ) : Set ℕ :=
  A₀ ∪ {x : ℕ | ∃ b ∈ As i₀, x = b + e}

def eStepAs {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (i₀ : Fin n) (e : ℕ) : Fin n → Set ℕ :=
  Function.update As i₀ (As i₀ ∩ {b : ℕ | b + e ∈ A₀})

/-- Reflexive-transitive closure of Dyson `e`-transforms (Kneser's *abgeleitete Mengensysteme*). -/
inductive Derived {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) : Set ℕ → (Fin n → Set ℕ) → Prop
  | refl : Derived A₀ As A₀ As
  | step {A₀' : Set ℕ} {As' : Fin n → Set ℕ} (h : Derived A₀ As A₀' As')
      (i₀ : Fin n) {e : ℕ} (he : e ∈ A₀') :
      Derived A₀ As (eStepA₀ A₀' As' i₀ e) (eStepAs A₀' As' i₀ e)

lemma Derived.trans {n : ℕ} {A₀ A₁ A₂ : Set ℕ} {As Bs Cs : Fin n → Set ℕ}
    (h1 : Derived A₀ As A₁ Bs) (h2 : Derived A₁ Bs A₂ Cs) : Derived A₀ As A₂ Cs := by
  induction h2 with
  | refl => exact h1
  | step _ i₀ he ih => exact Derived.step ih i₀ he

lemma eStep_sum_subset {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (i₀ : Fin n) (e : ℕ) :
    sysSum (eStepA₀ A₀ As i₀ e) (eStepAs A₀ As i₀ e) ⊆ sysSum A₀ As := by
  classical
  rintro z ⟨a₀', ha₀', f, hf, rfl⟩
  have hfi : ∀ i, f i ∈ As i := by
    intro i
    have h := hf i
    unfold eStepAs at h
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self, Set.mem_inter_iff] at h; exact h.1
    · simp only [Function.update_of_ne hi] at h; exact h
  rcases ha₀' with ha₀ | ⟨b, hb, rfl⟩
  · exact ⟨a₀', ha₀, f, hfi, rfl⟩
  · have hfi₀ : f i₀ + e ∈ A₀ := by
      have h := hf i₀
      simp only [eStepAs, Function.update_self, Set.mem_inter_iff, Set.mem_setOf_eq] at h
      exact h.2
    let g : Fin n → ℕ := Function.update f i₀ b
    refine ⟨f i₀ + e, hfi₀, g, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀
      · subst hi; simp [g, hb]
      · simp [g, hi, hfi i]
    · have hsum_f := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
      have hsum_g := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)
      have herase : ∑ i ∈ Finset.univ.erase i₀, g i = ∑ i ∈ Finset.univ.erase i₀, f i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [g, hne]
      have hgi₀ : g i₀ = b := by simp [g]
      linarith

lemma Derived.sum_subset {n : ℕ} {A₀ A₀' : Set ℕ} {As As' : Fin n → Set ℕ}
    (h : Derived A₀ As A₀' As') : sysSum A₀' As' ⊆ sysSum A₀ As := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ i₀ _ ih => exact Set.Subset.trans (eStep_sum_subset _ _ i₀ _) ih

lemma Derived.mono {n : ℕ} {A₀ A₀' : Set ℕ} {As As' : Fin n → Set ℕ}
    (h : Derived A₀ As A₀' As') : A₀ ⊆ A₀' ∧ ∀ i, As' i ⊆ As i := by
  induction h with
  | refl => exact ⟨Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
  | step _ i₀ _ ih =>
    refine ⟨Set.Subset.trans ih.1 Set.subset_union_left, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [eStepAs, Function.update_self]
      exact Set.Subset.trans Set.inter_subset_left (ih.2 i)
    · simp only [eStepAs, Function.update_of_ne hi]
      exact ih.2 i

lemma Derived.zero_mem_As {n : ℕ} {A₀ A₀' : Set ℕ} {As As' : Fin n → Set ℕ}
    (h : Derived A₀ As A₀' As') (h0 : ∀ i, 0 ∈ As i) : ∀ i, 0 ∈ As' i := by
  induction h with
  | refl => exact h0
  | step _ i₀ he ih =>
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [eStepAs, Function.update_self, Set.mem_inter_iff, Set.mem_setOf_eq, zero_add]
      exact ⟨ih i, he⟩
    · simp only [eStepAs, Function.update_of_ne hi]
      exact ih i

/-- Exact `ℕ` counting identity for a single `e`-transform on `[0, N]` (Kneser eq. (12)). -/
lemma finCnt_etransform_exact (A B : Set ℕ) (e N : ℕ) (heN : e ≤ N) :
    finCnt (A ∪ {x : ℕ | ∃ b ∈ B, x = b + e}) 0 N +
      finCnt (B ∩ {b : ℕ | b + e ∈ A}) 0 (N - e) =
    finCnt A 0 N + finCnt B 0 (N - e) := by
  classical
  set A' : Set ℕ := A ∪ {x : ℕ | ∃ b ∈ B, x = b + e}
  set B' : Set ℕ := B ∩ {b : ℕ | b + e ∈ A}
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le heN
  have hsub : e + d - e = d := Nat.add_sub_cancel_left e d
  rw [hsub]
  induction d with
  | zero =>
    simp only [add_zero]
    by_cases he0 : e = 0
    · subst he0
      have hmemA' : 0 ∈ A' ↔ 0 ∈ A ∨ 0 ∈ B := by
        simp [A']
      have hmemB' : 0 ∈ B' ↔ 0 ∈ B ∧ 0 ∈ A := by
        simp [B']
      by_cases h1 : 0 ∈ A <;> by_cases h2 : 0 ∈ B
      · rw [finCnt_self_of_mem (hmemA'.mpr (Or.inl h1)),
            finCnt_self_of_mem (hmemB'.mpr ⟨h2, h1⟩),
            finCnt_self_of_mem h1, finCnt_self_of_mem h2]
      · rw [finCnt_self_of_mem (hmemA'.mpr (Or.inl h1)),
            finCnt_self_of_notMem (by simp [hmemB', h2]),
            finCnt_self_of_mem h1, finCnt_self_of_notMem h2]
      · rw [finCnt_self_of_mem (hmemA'.mpr (Or.inr h2)),
            finCnt_self_of_notMem (by simp [hmemB', h1]),
            finCnt_self_of_notMem h1, finCnt_self_of_mem h2]
      · rw [finCnt_self_of_notMem (by simp [hmemA', h1, h2]),
            finCnt_self_of_notMem (by simp [hmemB', h1]),
            finCnt_self_of_notMem h1, finCnt_self_of_notMem h2]
    · have hpre : finCnt A' 0 (e - 1) = finCnt A 0 (e - 1) := by
        unfold finCnt
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, A', Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hx, hAx | ⟨b, _, rfl⟩⟩
          · exact ⟨hx, hAx⟩
          · omega
        · rintro ⟨hx, hAx⟩
          exact ⟨hx, Or.inl hAx⟩
      have hmemA' : e ∈ A' ↔ e ∈ A ∨ 0 ∈ B := by
        simp only [A', Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (h | ⟨b, hb, hbe⟩)
          · exact Or.inl h
          · have : b = 0 := by omega
            exact Or.inr (this ▸ hb)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨0, h, by omega⟩
      have hmemB' : 0 ∈ B' ↔ 0 ∈ B ∧ e ∈ A := by
        simp [B']
      have he_eq : e - 1 + 1 = e := by omega
      by_cases h1 : e ∈ A <;> by_cases h2 : 0 ∈ B
      · have s1 := finCnt_succ_of_mem (S := A') (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ hmemA'.mpr (Or.inl h1))
        have s2 := finCnt_succ_of_mem (S := A) (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ h1)
        rw [he_eq] at s1 s2
        rw [s1, s2, hpre, finCnt_self_of_mem (hmemB'.mpr ⟨h2, h1⟩), finCnt_self_of_mem h2]
      · have s1 := finCnt_succ_of_mem (S := A') (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ hmemA'.mpr (Or.inl h1))
        have s2 := finCnt_succ_of_mem (S := A) (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ h1)
        rw [he_eq] at s1 s2
        rw [s1, s2, hpre, finCnt_self_of_notMem (by simp [hmemB', h2]), finCnt_self_of_notMem h2]
      · have s1 := finCnt_succ_of_mem (S := A') (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ hmemA'.mpr (Or.inr h2))
        have s2 := finCnt_succ_of_notMem (S := A) (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ h1)
        rw [he_eq] at s1 s2
        rw [s1, s2, hpre, finCnt_self_of_notMem (by simp [hmemB', h1]), finCnt_self_of_mem h2]
      · have s1 := finCnt_succ_of_notMem (S := A') (a := 0) (b := e - 1) (Nat.zero_le _)
          (by rw [he_eq]; simp [hmemA', h1, h2])
        have s2 := finCnt_succ_of_notMem (S := A) (a := 0) (b := e - 1) (Nat.zero_le _)
          (he_eq.symm ▸ h1)
        rw [he_eq] at s1 s2
        rw [s1, s2, hpre, finCnt_self_of_notMem (by simp [hmemB', h1]), finCnt_self_of_notMem h2]
  | succ d ih =>
    have hadd : e + (d + 1) = e + d + 1 := by omega
    rw [hadd]
    have hmemA' : e + d + 1 ∈ A' ↔ e + d + 1 ∈ A ∨ d + 1 ∈ B := by
      simp only [A', Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (h | ⟨b, hb, hbe⟩)
        · exact Or.inl h
        · have : b = d + 1 := by omega
          exact Or.inr (this ▸ hb)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨d + 1, h, by omega⟩
    have hmemB' : d + 1 ∈ B' ↔ d + 1 ∈ B ∧ e + d + 1 ∈ A := by
      simp only [B', Set.mem_inter_iff, Set.mem_setOf_eq]
      have : d + 1 + e = e + d + 1 := by omega
      rw [this]
    by_cases ha : e + d + 1 ∈ A <;> by_cases hb : d + 1 ∈ B
    · rw [finCnt_succ_of_mem (Nat.zero_le _) (hmemA'.mpr (Or.inl ha)),
          finCnt_succ_of_mem (Nat.zero_le _) (hmemB'.mpr ⟨hb, ha⟩),
          finCnt_succ_of_mem (Nat.zero_le _) ha,
          finCnt_succ_of_mem (Nat.zero_le _) hb]; omega
    · rw [finCnt_succ_of_mem (Nat.zero_le _) (hmemA'.mpr (Or.inl ha)),
          finCnt_succ_of_notMem (Nat.zero_le _) (by simp [hmemB', hb]),
          finCnt_succ_of_mem (Nat.zero_le _) ha,
          finCnt_succ_of_notMem (Nat.zero_le _) hb]; omega
    · rw [finCnt_succ_of_mem (Nat.zero_le _) (hmemA'.mpr (Or.inr hb)),
          finCnt_succ_of_notMem (Nat.zero_le _) (by simp [hmemB', ha]),
          finCnt_succ_of_notMem (Nat.zero_le _) ha,
          finCnt_succ_of_mem (Nat.zero_le _) hb]; omega
    · rw [finCnt_succ_of_notMem (Nat.zero_le _) (by simp [hmemA', ha, hb]),
          finCnt_succ_of_notMem (Nat.zero_le _) (by simp [hmemB', ha]),
          finCnt_succ_of_notMem (Nat.zero_le _) ha,
          finCnt_succ_of_notMem (Nat.zero_le _) hb]; omega

lemma finCnt_etransform_le (A B : Set ℕ) (e N : ℕ) :
    finCnt A 0 N + finCnt B 0 N ≤
      finCnt (A ∪ {x : ℕ | ∃ b ∈ B, x = b + e}) 0 N +
        finCnt (B ∩ {b : ℕ | b + e ∈ A}) 0 N + e := by
  by_cases h : e ≤ N
  · have hex := finCnt_etransform_exact A B e N h
    have h1 : finCnt B 0 N ≤ finCnt B 0 (N - e) + e := finCnt_sub_le B N e
    have h2 : finCnt (B ∩ {b : ℕ | b + e ∈ A}) 0 (N - e) ≤
        finCnt (B ∩ {b : ℕ | b + e ∈ A}) 0 N :=
      finCnt_mono_right _ 0 (Nat.sub_le N e)
    omega
  · have hA : finCnt A 0 N ≤ finCnt (A ∪ {x : ℕ | ∃ b ∈ B, x = b + e}) 0 N :=
      finCnt_mono_set Set.subset_union_left 0 N
    have hB : finCnt B 0 N ≤ finCnt B 0 (N - e) + e := finCnt_sub_le B N e
    have hN0 : N - e = 0 := by omega
    by_cases h0 : 0 ∈ B
    · have hlt : N < e := by omega
      have hB0 : finCnt B 0 N ≤ N + 1 := finCnt_zero_le B N
      omega
    · have hB0 : finCnt B 0 0 = 0 := by
        classical
        unfold finCnt
        simp [h0]
      rw [hN0, hB0, zero_add] at hB
      omega

lemma eStep_sum_cnt_le {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (i₀ : Fin n) (e N : ℕ) :
    finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N ≤
      finCnt (eStepA₀ A₀ As i₀ e) 0 N + ∑ i : Fin n, finCnt (eStepAs A₀ As i₀ e i) 0 N + e := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (fun i => finCnt (As i) 0 N) (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i => finCnt (eStepAs A₀ As i₀ e i) 0 N) (Finset.mem_univ i₀)
  have herase :
      ∑ i ∈ Finset.univ.erase i₀, finCnt (eStepAs A₀ As i₀ e i) 0 N =
        ∑ i ∈ Finset.univ.erase i₀, finCnt (As i) 0 N := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [eStepAs, hne]
  have hstep : finCnt A₀ 0 N + finCnt (As i₀) 0 N ≤
      finCnt (eStepA₀ A₀ As i₀ e) 0 N + finCnt (As i₀ ∩ {b : ℕ | b + e ∈ A₀}) 0 N + e :=
    finCnt_etransform_le A₀ (As i₀) e N
  have hupd : eStepAs A₀ As i₀ e i₀ = As i₀ ∩ {b : ℕ | b + e ∈ A₀} := by
    simp [eStepAs]
  rw [hupd] at h2
  linarith

lemma Derived.exists_cnt_loss {n : ℕ} {A₀ A₀' : Set ℕ} {As As' : Fin n → Set ℕ}
    (h : Derived A₀ As A₀' As') :
    ∃ E : ℕ, ∀ N : ℕ,
      finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N ≤
        finCnt A₀' 0 N + ∑ i : Fin n, finCnt (As' i) 0 N + E := by
  induction h with
  | refl => exact ⟨0, fun _ => by omega⟩
  | @step A₀' As' _ i₀ e _ ih =>
    rcases ih with ⟨E, hE⟩
    refine ⟨E + e, fun N => ?_⟩
    have h1 := hE N
    have h2 := eStep_sum_cnt_le A₀' As' i₀ e N
    omega

/-- Joint density predicate: `p * N ≤ q * (|A₀ ∩ [0, N]| + ∑ i, |As i ∩ [0, N]|) + C`. -/
def HasJointDens {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (p q : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, p * N ≤ q * (finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N) + C

lemma Derived.hasJointDens {n : ℕ} {A₀ A₀' : Set ℕ} {As As' : Fin n → Set ℕ} {p q : ℕ}
    (h : Derived A₀ As A₀' As') (hd : HasJointDens A₀ As p q) : HasJointDens A₀' As' p q := by
  rcases hd with ⟨C, hC⟩
  rcases h.exists_cnt_loss with ⟨E, hE⟩
  refine ⟨C + q * E, fun N => ?_⟩
  have h1 := hC N
  have h2 := hE N
  have h3 : q * (finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N) ≤
      q * (finCnt A₀' 0 N + ∑ i : Fin n, finCnt (As' i) 0 N) + q * E := by
    calc
      q * (finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N)
          ≤ q * (finCnt A₀' 0 N + ∑ i : Fin n, finCnt (As' i) 0 N + E) :=
        Nat.mul_le_mul_left q h2
      _ = q * (finCnt A₀' 0 N + ∑ i : Fin n, finCnt (As' i) 0 N) + q * E := Nat.mul_add _ _ _
  omega

/-- Single-index finite absorption (Kneser p. 469, property (f)). -/
lemma derived_absorb_one {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ) (i₀ : Fin n)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e ∈ A₀) :
    ∃ A₀' As', Derived A₀ As A₀' As' ∧
      (∀ i ≠ i₀, As' i = As i) ∧
      ∀ b ∈ As' i₀, ∀ e ∈ E, b + e ∈ A₀' := by
  classical
  induction E using Finset.induction with
  | empty =>
    exact ⟨A₀, As, Derived.refl, fun _ _ => rfl, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert e E₀ _ ih =>
    rcases ih (fun x hx => hE x (Finset.mem_insert_of_mem hx)) with
      ⟨A₀', As', hder, hother, habs⟩
    have heA₀' : e ∈ A₀' := hder.mono.1 (hE e (Finset.mem_insert_self e E₀))
    refine ⟨eStepA₀ A₀' As' i₀ e, eStepAs A₀' As' i₀ e, Derived.step hder i₀ heA₀', ?_, ?_⟩
    · intro i hi
      simp [eStepAs, hi, hother i hi]
    · intro b hb x hx
      simp only [eStepAs, Function.update_self, Set.mem_inter_iff, Set.mem_setOf_eq] at hb
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact Or.inl hb.2
      · exact Or.inl (habs b hb.1 x hx₀)

/-- Full finite absorption (Kneser p. 470, eq. (17)):
For any finite `E ⊆ A₀`, there exists a derived `(A₀', As')` with `As' i + E ⊆ A₀'` for all `i`. -/
lemma derived_absorb {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e ∈ A₀) :
    ∃ A₀' As', Derived A₀ As A₀' As' ∧
      ∀ i : Fin n, ∀ b ∈ As' i, ∀ e ∈ E, b + e ∈ A₀' := by
  have haux : ∀ m (hm : m ≤ n),
      ∃ A₀' As', Derived A₀ As A₀' As' ∧
        ∀ i : Fin n, i.val < m → ∀ b ∈ As' i, ∀ e ∈ E, b + e ∈ A₀' := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨A₀, As, Derived.refl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨A₀', As', hder1, habs1⟩
      let i₀ : Fin n := ⟨m, hm⟩
      rcases derived_absorb_one A₀' As' i₀ E (fun e he => hder1.mono.1 (hE e he)) with
        ⟨A₀'', As'', hder2, hother, habs2⟩
      refine ⟨A₀'', As'', hder1.trans hder2, fun i hi b hb e he => ?_⟩
      by_cases him : i.val = m
      · have hieq : i = i₀ := Fin.ext him
        subst hieq
        exact habs2 b hb e he
      · have hlt : i.val < m := by omega
        have hne : i ≠ i₀ := fun h => him (congrArg Fin.val h)
        rw [hother i hne] at hb
        exact hder2.mono.1 (habs1 i hlt b hb e he)
  rcases haux n (le_refl n) with ⟨A₀', As', hder, habs⟩
  exact ⟨A₀', As', hder, fun i => habs i i.isLt⟩

/-! ## Section 3: `listGcd`, `setGcd`, `minDiff`, and Boundedness for `p > q` -/

def listGcd : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

lemma listGcd_dvd_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) : listGcd L ∣ x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listGcd]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hx')

lemma dvd_listGcd {L : List ℕ} {d : ℕ} (h : ∀ x ∈ L, d ∣ x) : d ∣ listGcd L := by
  induction L with
  | nil => exact dvd_zero d
  | cons y ys ih =>
    exact Nat.dvd_gcd (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma listGcd_map_mul (L : List ℕ) (k : ℕ) : listGcd (L.map (· * k)) = listGcd L * k := by
  induction L with
  | nil => simp [listGcd]
  | cons y ys ih =>
    simp only [List.map_cons, listGcd, ih, Nat.gcd_mul_right]

/-- Bézout identity modulo `f > 0`: `listGcd L % f` is congruent mod `f` to a sum of a list of
residues `x % f` (`x ∈ L`). -/
lemma listGcd_mod_comb (L : List ℕ) {f : ℕ} (hf : 0 < f) :
    ∃ cs : List ℕ, (∀ c ∈ cs, ∃ x ∈ L, c = x % f) ∧ cs.sum % f = listGcd L % f := by
  induction L with
  | nil => exact ⟨[], (fun _ h => by cases h), by simp [listGcd]⟩
  | cons x xs ih =>
    rcases ih with ⟨cs', hcs', hsum'⟩
    set g' := listGcd xs
    have hbez : (Nat.gcd x g' : ℤ) = (x : ℤ) * Nat.gcdA x g' + (g' : ℤ) * Nat.gcdB x g' :=
      Nat.gcd_eq_gcd_ab x g'
    have hfZ : (f : ℤ) ≠ 0 := by omega
    have ha_nonneg : 0 ≤ Nat.gcdA x g' % (f : ℤ) := Int.emod_nonneg _ hfZ
    have hb_nonneg : 0 ≤ Nat.gcdB x g' % (f : ℤ) := Int.emod_nonneg _ hfZ
    set a : ℕ := (Nat.gcdA x g' % (f : ℤ)).toNat
    set b : ℕ := (Nat.gcdB x g' % (f : ℤ)).toNat
    have ha_eq : (a : ℤ) = Nat.gcdA x g' % (f : ℤ) := Int.toNat_of_nonneg ha_nonneg
    have hb_eq : (b : ℤ) = Nat.gcdB x g' % (f : ℤ) := Int.toNat_of_nonneg hb_nonneg
    let cs : List ℕ := List.replicate a (x % f) ++ (List.replicate b cs').flatten
    refine ⟨cs, ?_, ?_⟩
    · intro c hc
      simp only [cs, List.mem_append, List.mem_replicate, List.mem_flatten] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨l, hl, hcl⟩
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · rcases hcs' c (hl.2 ▸ hcl) with ⟨y, hy, rfl⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    · have hcs_sum : cs.sum = a * (x % f) + b * cs'.sum := by
        simp [cs, List.sum_append, List.sum_replicate, List.sum_flatten,
          List.map_replicate, smul_eq_mul]
      rw [hcs_sum]
      have hcs'_Z : ((cs'.sum : ℕ) : ℤ) % (f : ℤ) = (g' : ℤ) % (f : ℤ) := by
        exact_mod_cast hsum'
      have hxmod_Z : ((x % f : ℕ) : ℤ) = (x : ℤ) % (f : ℤ) := by push_cast; rfl
      have hZ : ((a * (x % f) + b * cs'.sum : ℕ) : ℤ) % (f : ℤ) =
          ((Nat.gcd x g' : ℕ) : ℤ) % (f : ℤ) := by
        rw [hbez, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hxmod_Z, ha_eq, hb_eq]
        rw [Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod,
          Int.mul_emod (Nat.gcdB x g' % (f : ℤ)), Int.emod_emod, hcs'_Z,
          ← Int.mul_emod (Nat.gcdA x g') (x : ℤ), ← Int.mul_emod (Nat.gcdB x g') (g' : ℤ),
          ← Int.add_emod]
        congr 1
        ring
      exact_mod_cast hZ

/-- Greatest common divisor of an arbitrary subset `U : Set ℕ` (nonzero iff `∃ u ∈ U, 0 < u`). -/
noncomputable def setGcd (U : Set ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ L : List ℕ, (∀ x ∈ L, x ∈ U) ∧ d = listGcd L}

lemma setGcd_spec {U : Set ℕ} (hpos : ∃ u ∈ U, 0 < u) :
    0 < setGcd U ∧ ∃ L : List ℕ, (∀ x ∈ L, x ∈ U) ∧ setGcd U = listGcd L := by
  rcases hpos with ⟨u, hu, hupos⟩
  have hne : {d : ℕ | 0 < d ∧ ∃ L : List ℕ, (∀ x ∈ L, x ∈ U) ∧ d = listGcd L}.Nonempty :=
    ⟨u, hupos, [u], fun x hx => by simp at hx; exact hx ▸ hu, by simp [listGcd]⟩
  exact Nat.sInf_mem hne

lemma setGcd_pos {U : Set ℕ} (hpos : ∃ u ∈ U, 0 < u) : 0 < setGcd U :=
  (setGcd_spec hpos).1

lemma setGcd_dvd {U : Set ℕ} (hpos : ∃ u ∈ U, 0 < u) {u : ℕ} (hu : u ∈ U) : setGcd U ∣ u := by
  rcases setGcd_spec hpos with ⟨hgpos, L, hL, hgeq⟩
  have hmem : Nat.gcd u (setGcd U) ∈
      {d : ℕ | 0 < d ∧ ∃ L' : List ℕ, (∀ x ∈ L', x ∈ U) ∧ d = listGcd L'} := by
    refine ⟨Nat.gcd_pos_of_pos_right u hgpos, u :: L, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact hL x hx'
    · simp [listGcd, hgeq]
  have hle1 : setGcd U ≤ Nat.gcd u (setGcd U) := Nat.sInf_le hmem
  have hle2 : Nat.gcd u (setGcd U) ≤ setGcd U := Nat.le_of_dvd hgpos (Nat.gcd_dvd_right _ _)
  have heq : Nat.gcd u (setGcd U) = setGcd U := le_antisymm hle2 hle1
  rw [← heq]
  exact Nat.gcd_dvd_left _ _

lemma dvd_setGcd {U : Set ℕ} (hpos : ∃ u ∈ U, 0 < u) {d : ℕ} (h : ∀ u ∈ U, d ∣ u) :
    d ∣ setGcd U := by
  rcases setGcd_spec hpos with ⟨_, L, hL, hgeq⟩
  rw [hgeq]
  exact dvd_listGcd fun x hx => h x (hL x hx)

lemma setGcd_dvd_of_subset {V U : Set ℕ} (hVU : V ⊆ U) (hV : ∃ v ∈ V, 0 < v) :
    setGcd U ∣ setGcd V := by
  rcases hV with ⟨v, hv, hvpos⟩
  have hU : ∃ u ∈ U, 0 < u := ⟨v, hVU hv, hvpos⟩
  exact dvd_setGcd ⟨v, hv, hvpos⟩ fun x hx => setGcd_dvd hU (hVU hx)

lemma setGcd_mul {D : Set ℕ} {k : ℕ} (hk : 0 < k) (hpos : ∃ d ∈ D, 0 < d) :
    setGcd {x : ℕ | ∃ d ∈ D, x = d * k} = setGcd D * k := by
  set U := {x : ℕ | ∃ d ∈ D, x = d * k}
  rcases hpos with ⟨d₀, hd₀, hd₀pos⟩
  have hUpos : ∃ u ∈ U, 0 < u := ⟨d₀ * k, ⟨d₀, hd₀, rfl⟩, Nat.mul_pos hd₀pos hk⟩
  have hdvd1 : setGcd D * k ∣ setGcd U := by
    apply dvd_setGcd hUpos
    rintro x ⟨d, hd, rfl⟩
    exact mul_dvd_mul_right (setGcd_dvd ⟨d₀, hd₀, hd₀pos⟩ hd) k
  rcases setGcd_spec ⟨d₀, hd₀, hd₀pos⟩ with ⟨hgpos, L, hL, hgeq⟩
  have hmem : setGcd D * k ∈
      {d : ℕ | 0 < d ∧ ∃ L' : List ℕ, (∀ x ∈ L', x ∈ U) ∧ d = listGcd L'} := by
    refine ⟨Nat.mul_pos hgpos hk, L.map (· * k), ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      exact ⟨d, hL d hd, rfl⟩
    · rw [listGcd_map_mul, hgeq]
  have hle1 : setGcd U ≤ setGcd D * k := Nat.sInf_le hmem
  have hle2 : setGcd D * k ≤ setGcd U := Nat.le_of_dvd (setGcd_pos hUpos) hdvd1
  exact le_antisymm hle1 hle2

/-- Minimum positive difference `f(U)` between two elements of `U : Set ℕ`. -/
noncomputable def minDiff (U : Set ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ c ∈ U, c + d ∈ U}

lemma minDiff_spec {U : Set ℕ} (h0 : 0 ∈ U) (hpos : ∃ u ∈ U, 0 < u) :
    0 < minDiff U ∧ ∃ c ∈ U, c + minDiff U ∈ U := by
  rcases hpos with ⟨u, hu, hupos⟩
  have hne : {d : ℕ | 0 < d ∧ ∃ c ∈ U, c + d ∈ U}.Nonempty :=
    ⟨u, hupos, 0, h0, by simpa using hu⟩
  exact Nat.sInf_mem hne

lemma minDiff_le_sub {U : Set ℕ} {c c' : ℕ} (hc : c ∈ U) (hc' : c' ∈ U) (hlt : c < c') :
    minDiff U ≤ c' - c := by
  apply Nat.sInf_le
  refine ⟨by omega, c, hc, ?_⟩
  have : c + (c' - c) = c' := by omega
  rw [this]
  exact hc'

lemma setGcd_dvd_minDiff {U : Set ℕ} (h0 : 0 ∈ U) (hpos : ∃ u ∈ U, 0 < u) :
    setGcd U ∣ minDiff U := by
  rcases minDiff_spec h0 hpos with ⟨_, c, hc, hcd⟩
  have h1 := setGcd_dvd hpos hc
  have h2 := setGcd_dvd hpos hcd
  exact (Nat.dvd_add_right h1).mp h2

lemma minDiff_mono {V U : Set ℕ} (hVU : V ⊆ U) (h0 : 0 ∈ V) (hpos : ∃ v ∈ V, 0 < v) :
    minDiff U ≤ minDiff V := by
  rcases minDiff_spec h0 hpos with ⟨hdpos, c, hc, hcd⟩
  apply Nat.sInf_le
  exact ⟨hdpos, c, hVU hc, hVU hcd⟩

/-- If every positive difference in `U` (with `0 ∈ U`) is at least `f`, then `f * |U ∩ [1, N]| ≤ N`. -/
lemma mul_finCnt_le_of_gap {U : Set ℕ} {f : ℕ} (hf : 0 < f) (h0 : 0 ∈ U)
    (hgap : ∀ c ∈ U, ∀ c' ∈ U, c < c' → f ≤ c' - c) :
    ∀ N : ℕ, f * finCnt U 1 N ≤ N := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    set S := (Finset.Icc 1 N).filter (fun x => x ∈ U)
    change f * S.card ≤ N
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hmS : m ∈ S := Finset.max'_mem S hne
      have hmU : m ∈ U := (Finset.mem_filter.mp hmS).2
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2
      have hfm : f ≤ m := by
        have := hgap 0 h0 m hmU (by omega)
        omega
      set S' := (Finset.Icc 1 (m - f)).filter (fun x => x ∈ U)
      have hsub : S ⊆ insert m S' := by
        intro x hx
        by_cases hxm : x = m
        · exact Finset.mem_insert.mpr (Or.inl hxm)
        · have hxle : x ≤ m := Finset.le_max' S x hx
          have hxlt : x < m := lt_of_le_of_ne hxle hxm
          have hxU : x ∈ U := (Finset.mem_filter.mp hx).2
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
          have hxf : f ≤ m - x := hgap x hxU m hmU hxlt
          refine Finset.mem_insert_of_mem ?_
          simp only [S', Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hx1, by omega⟩, hxU⟩
      have hcard : S.card ≤ S'.card + 1 := by
        calc
          S.card ≤ (insert m S').card := Finset.card_le_card hsub
          _ ≤ S'.card + 1 := Finset.card_insert_le m S'
      have hltN : m - f < N := by omega
      have hih : f * S'.card ≤ m - f := ih (m - f) hltN
      calc
        f * S.card ≤ f * (S'.card + 1) := Nat.mul_le_mul_left f hcard
        _ = f * S'.card + f := by ring
        _ ≤ (m - f) + f := by omega
        _ = m := by omega
        _ ≤ N := hmN
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Union of the secondary sets `As 0, ..., As (n - 1)`. -/
def unionAs {n : ℕ} (As : Fin n → Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ i : Fin n, x ∈ As i}

/-- Kneser p. 471 (eq. (18)–(19)): when `p > q` and `n > 0`, `unionAs As` ALWAYS contains a
positive element and `setGcd (unionAs As) ≤ minDiff (unionAs As) ≤ (q * n) / (p - q)`. -/
lemma jointDens_pos_and_minDiff_le {n p q : ℕ} (hn : 0 < n) (_ : 0 < q) (hqp : q < p)
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0As : ∀ i, 0 ∈ As i) (hd : HasJointDens A₀ As p q) :
    (∃ u ∈ unionAs As, 0 < u) ∧
      setGcd (unionAs As) ≤ minDiff (unionAs As) ∧
      minDiff (unionAs As) * (p - q) ≤ q * n := by
  have h0U : 0 ∈ unionAs As := ⟨⟨0, hn⟩, h0As ⟨0, hn⟩⟩
  have hgap_bound : ∀ f : ℕ, 0 < f →
      (∀ c ∈ unionAs As, ∀ c' ∈ unionAs As, c < c' → f ≤ c' - c) →
      f * (p - q) ≤ q * n := by
    intro f hf hgap
    rcases hd with ⟨C, hC⟩
    by_contra hgt
    push Not at hgt
    set M := f * q + q * n * f + f * C + 1
    have hM := hC M
    have hA0 : finCnt A₀ 0 M ≤ M + 1 := finCnt_zero_le A₀ M
    have hU : f * finCnt (unionAs As) 1 M ≤ M := mul_finCnt_le_of_gap hf h0U hgap M
    have hAs_sum : f * ∑ i : Fin n, finCnt (As i) 0 M ≤ n * M + n * f := by
      have hterm : ∀ i : Fin n, f * finCnt (As i) 0 M ≤ M + f := by
        intro i
        rw [finCnt_zero_eq_one_add (h0As i)]
        have hsub : As i ⊆ unionAs As := fun x hx => ⟨i, hx⟩
        have h1 : finCnt (As i) 1 M ≤ finCnt (unionAs As) 1 M := finCnt_mono_set hsub 1 M
        have h2 : f * finCnt (As i) 1 M ≤ M := le_trans (Nat.mul_le_mul_left f h1) hU
        calc
          f * (1 + finCnt (As i) 1 M) = f + f * finCnt (As i) 1 M := by ring
          _ ≤ M + f := by omega
      calc
        f * ∑ i : Fin n, finCnt (As i) 0 M = ∑ i : Fin n, f * finCnt (As i) 0 M :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _i : Fin n, (M + f) := Finset.sum_le_sum fun i _ => hterm i
        _ = n * (M + f) := by simp
        _ = n * M + n * f := by ring
    have hmul : f * (p * M) ≤
        f * (q * (finCnt A₀ 0 M + ∑ i : Fin n, finCnt (As i) 0 M) + C) :=
      Nat.mul_le_mul_left f hM
    have hmul2 : f * (q * (finCnt A₀ 0 M + ∑ i : Fin n, finCnt (As i) 0 M) + C) =
        q * (f * finCnt A₀ 0 M) + q * (f * ∑ i : Fin n, finCnt (As i) 0 M) + f * C := by ring
    rw [hmul2] at hmul
    have h1 : f * finCnt A₀ 0 M ≤ f * M + f := by
      calc
        f * finCnt A₀ 0 M ≤ f * (M + 1) := Nat.mul_le_mul_left f hA0
        _ = f * M + f := by ring
    have h2 : q * (f * finCnt A₀ 0 M) ≤ q * (f * M + f) := Nat.mul_le_mul_left q h1
    have h3 : q * (f * ∑ i : Fin n, finCnt (As i) 0 M) ≤ q * (n * M + n * f) :=
      Nat.mul_le_mul_left q hAs_sum
    have h4 : f * (p * M) ≤ q * (f * M + f) + q * (n * M + n * f) + f * C := by omega
    have h5 : (f * p) * M ≤ (f * q + q * n) * M + (f * q + q * n * f + f * C) := by
      nlinarith
    have h6 : f * p = f * q + f * (p - q) := by
      have : p = q + (p - q) := by omega
      calc
        f * p = f * (q + (p - q)) := by rw [← this]
        _ = f * q + f * (p - q) := by ring
    have h7 : f * q + q * n + 1 ≤ f * p := by omega
    have hMgt : f * q + q * n * f + f * C < M := by dsimp [M]; omega
    have h8 : (f * q + q * n) * M + M ≤ (f * p) * M := by nlinarith
    omega
  have hpos : ∃ u ∈ unionAs As, 0 < u := by
    by_contra hno
    push Not at hno
    have hvac : ∀ c ∈ unionAs As, ∀ c' ∈ unionAs As, c < c' → q * n + 1 ≤ c' - c := by
      intro c _ c' hc' hlt
      have := hno c' hc'
      omega
    have hbd := hgap_bound (q * n + 1) (by omega) hvac
    have hpq : 1 ≤ p - q := by omega
    have : (q * n + 1) * 1 ≤ (q * n + 1) * (p - q) := Nat.mul_le_mul_left _ hpq
    omega
  refine ⟨hpos, ?_, ?_⟩
  · exact Nat.le_of_dvd (minDiff_spec h0U hpos).1 (setGcd_dvd_minDiff h0U hpos)
  · exact hgap_bound (minDiff (unionAs As)) (minDiff_spec h0U hpos).1
      (fun c hc c' hc' hlt => minDiff_le_sub hc hc' hlt)

/-! ## Section 4: Kneser's Hilfssatz 3 and Theorem VII (`α = 1`, pp. 474–476) -/

/-- Kneser's Hilfssatz 3 (pp. 474–476) specialized to `α = 1`. -/
lemma hilfssatz3 {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ)
    (h0As : ∀ i, 0 ∈ As i)
    (hhyp : ∀ x : ℕ, x + 1 ≤ finCnt A₀ 0 x + ∑ i : Fin n, finCnt (As i) 1 x) :
    ∀ k l : ℕ, l ≤ n →
      ∃ A₀' As', Derived A₀ As A₀' As' ∧
        (∀ x : ℕ, x + 1 ≤ finCnt A₀' 0 x +
          ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l then x - k - 1 else x - k)) ∧
        (∀ i : Fin n, ∀ b ∈ As' i, ∀ a ∈ A₀',
          (i.val < l → a ≤ k → b + a ∈ A₀') ∧ (l ≤ i.val → a < k → b + a ∈ A₀')) := by
  -- Helper: given (25) and (26) for `(k, l+1)`, deduce (24) for `(k, l+1)`.
  have step_deduce :
      ∀ (k l : ℕ) (hl : l < n) (A₀' : Set ℕ) (As' : Fin n → Set ℕ),
        (∀ x : ℕ, x + 1 ≤ finCnt A₀' 0 x +
          ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l then x - k - 1 else x - k)) →
        (∀ i : Fin n, ∀ b ∈ As' i, ∀ a ∈ A₀',
          (i.val < l + 1 → a ≤ k → b + a ∈ A₀') ∧ (l + 1 ≤ i.val → a < k → b + a ∈ A₀')) →
        ∀ x : ℕ, x + 1 ≤ finCnt A₀' 0 x +
          ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l + 1 then x - k - 1 else x - k) := by
    classical
    intro k l hl A₀' As' h26 h25 x
    let i₀ : Fin n := ⟨l, hl⟩
    by_cases hxk : k < x ∧ x - k ∈ As' i₀
    · -- Case `x > k` and `x - k ∈ As' i₀` (Kneser p. 475 bottom)
      rcases hxk with ⟨hkltx, hmem⟩
      -- (1) `finCnt A₀' 0 k ≥ k + 1` from `h26 k`
      have hA0k : k + 1 ≤ finCnt A₀' 0 k := by
        have hk := h26 k
        have hzero :
            ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l then k - k - 1 else k - k) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          split_ifs <;> exact finCnt_eq_zero_of_gt (by omega)
        omega
      -- (2) Injection `a ↦ (x - k) + a` maps `A₀' ∩ [0, k]` into `A₀' ∩ [x - k, x]`
      have hinj : finCnt A₀' 0 k ≤ finCnt A₀' (x - k) x := by
        unfold finCnt
        refine Finset.card_le_card_of_injOn (fun a => (x - k) + a) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ha ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact (h25 i₀ (x - k) hmem a ha.2).1 (Nat.lt_succ_self l) ha.1.2
        · intro a₁ _ a₂ _ h
          dsimp only at h
          omega
      -- (3) Split `finCnt A₀' 0 x = finCnt A₀' 0 (x - k - 1) + finCnt A₀' (x - k) x`
      have hsplit : finCnt A₀' 0 x = finCnt A₀' 0 (x - k - 1) + finCnt A₀' (x - k) x := by
        have h1 := finCnt_split A₀' (a := 0) (m := x - k - 1) (b := x) (Nat.zero_le _) (by omega)
        have h2 : x - k - 1 + 1 = x - k := by omega
        rw [h2] at h1
        exact h1
      -- (4) Apply `h26` at `y = x - k - 1`
      have hy := h26 (x - k - 1)
      have hsum_le :
          ∑ i : Fin n,
              finCnt (As' i) 1 (if i.val < l then (x - k - 1) - k - 1 else (x - k - 1) - k) ≤
            ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l + 1 then x - k - 1 else x - k) := by
        apply Finset.sum_le_sum
        intro i _
        apply finCnt_mono_right
        split_ifs <;> omega
      omega
    · -- Case `x ≤ k` or `x - k ∉ As' i₀`: the sums in (24) and (26) are equal!
      have heq_sum :
          ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l + 1 then x - k - 1 else x - k) =
            ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l then x - k - 1 else x - k) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hil : i.val = l
        · have hi_eq : i = i₀ := Fin.ext hil
          subst hi_eq
          simp only [i₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false]
          by_cases hle : x ≤ k
          · have h1 : x - k - 1 = 0 := by omega
            have h2 : x - k = 0 := by omega
            rw [h1, h2]
          · have hkltx : k < x := by omega
            have hnotmem : x - k ∉ As' i₀ := fun hm => hxk ⟨hkltx, hm⟩
            have hsucc := finCnt_succ_of_notMem (S := As' i₀) (a := 1) (b := x - k - 1) (by omega)
              (by
                have hadd : x - k - 1 + 1 = x - k := by omega
                rwa [hadd])
            have hadd : x - k - 1 + 1 = x - k := by omega
            rw [hadd] at hsucc
            exact hsucc.symm
        · have hiff : i.val < l + 1 ↔ i.val < l := by omega
          simp [hiff]
      rw [heq_sum]
      exact h26 x
  -- Main induction on `k` (outer) and `l ≤ n` (inner)
  intro k
  induction k with
  | zero =>
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨A₀, As, Derived.refl, ?_, ?_⟩
      · intro x
        simpa using hhyp x
      · intro i b _ a _
        exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ l ih =>
      intro hln
      rcases ih (Nat.le_of_succ_le hln) with ⟨A₀'', As'', hder, h24, h25⟩
      let i₀ : Fin n := ⟨l, hln⟩
      by_cases h0A : 0 ∈ A₀''
      · -- Case (b): `0 ∈ A₀''`, perform `e`-transform at `e = 0`, index `i₀`
        let A₀' := eStepA₀ A₀'' As'' i₀ 0
        let As' := eStepAs A₀'' As'' i₀ 0
        have hder' : Derived A₀ As A₀' As' := Derived.step hder i₀ h0A
        have h25' : ∀ i : Fin n, ∀ b ∈ As' i, ∀ a ∈ A₀',
            (i.val < l + 1 → a ≤ 0 → b + a ∈ A₀') ∧ (l + 1 ≤ i.val → a < 0 → b + a ∈ A₀') := by
          intro i b hb a ha
          refine ⟨fun hilt ha0 => ?_, fun _ ha0 => (Nat.not_lt_zero _ ha0).elim⟩
          have ha_eq : a = 0 := Nat.eq_zero_of_le_zero ha0
          subst ha_eq
          by_cases hil : i = i₀
          · subst hil
            simp only [As', eStepAs, Function.update_self, Set.mem_inter_iff,
              Set.mem_setOf_eq, add_zero] at hb ⊢
            exact Or.inl hb.2
          · have hlt : i.val < l := by
              have hne : i.val ≠ l := fun h => hil (Fin.ext h)
              omega
            have hb'' : b ∈ As'' i := by
              simp only [As', eStepAs, Function.update_of_ne hil] at hb
              exact hb
            exact Or.inl ((h25 i b hb'' 0 h0A).1 hlt (le_refl 0))
        have h26' : ∀ x : ℕ, x + 1 ≤ finCnt A₀' 0 x +
            ∑ i : Fin n, finCnt (As' i) 1 (if i.val < l then x - 0 - 1 else x - 0) := by
          classical
          intro x
          have h0As'' := hder.zero_mem_As h0As i₀
          have h0As' := hder'.zero_mem_As h0As i₀
          have hex := finCnt_etransform_exact A₀'' (As'' i₀) 0 x (Nat.zero_le x)
          simp only [Nat.sub_zero] at hex
          have h1 : finCnt (As' i₀) 0 x = 1 + finCnt (As' i₀) 1 x :=
            finCnt_zero_eq_one_add h0As' x
          have h2 : finCnt (As'' i₀) 0 x = 1 + finCnt (As'' i₀) 1 x :=
            finCnt_zero_eq_one_add h0As'' x
          have hupd : As' i₀ = As'' i₀ ∩ {b : ℕ | b + 0 ∈ A₀''} := by simp [As', eStepAs]
          have hsum_eq :
              finCnt A₀' 0 x + finCnt (As' i₀) 1 x = finCnt A₀'' 0 x + finCnt (As'' i₀) 1 x := by
            change finCnt A₀' 0 x + finCnt (As'' i₀ ∩ {b : ℕ | b + 0 ∈ A₀''}) 0 x =
              finCnt A₀'' 0 x + finCnt (As'' i₀) 0 x at hex
            rw [← hupd] at hex
            omega
          have hE1 := Finset.add_sum_erase Finset.univ
            (fun i : Fin n => finCnt (As' i) 1 (if i.val < l then x - 0 - 1 else x - 0))
            (Finset.mem_univ i₀)
          have hE2 := Finset.add_sum_erase Finset.univ
            (fun i : Fin n => finCnt (As'' i) 1 (if i.val < l then x - 0 - 1 else x - 0))
            (Finset.mem_univ i₀)
          have hrest :
              ∑ i ∈ Finset.univ.erase i₀,
                  finCnt (As' i) 1 (if i.val < l then x - 0 - 1 else x - 0) =
                ∑ i ∈ Finset.univ.erase i₀,
                  finCnt (As'' i) 1 (if i.val < l then x - 0 - 1 else x - 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [As', eStepAs, hne]
          have hi₀val : (if i₀.val < l then x - 0 - 1 else x - 0) = x := by
            simp [i₀]
          rw [hi₀val] at hE1 hE2
          have hx := h24 x
          linarith
        exact ⟨A₀', As', hder', step_deduce 0 l hln A₀' As' h26' h25', h25'⟩
      · -- Case (a): `0 ∉ A₀''`, keep `(A₀'', As'')`
        have h25' : ∀ i : Fin n, ∀ b ∈ As'' i, ∀ a ∈ A₀'',
            (i.val < l + 1 → a ≤ 0 → b + a ∈ A₀'') ∧ (l + 1 ≤ i.val → a < 0 → b + a ∈ A₀'') := by
          intro i b _ a ha
          refine ⟨fun _ ha0 => ?_, fun _ ha0 => (Nat.not_lt_zero _ ha0).elim⟩
          have : a = 0 := Nat.eq_zero_of_le_zero ha0
          exact (h0A (this ▸ ha)).elim
        exact ⟨A₀'', As'', hder, step_deduce 0 l hln A₀'' As'' h24 h25', h25'⟩
  | succ k ihk =>
    intro l
    induction l with
    | zero =>
      intro _
      rcases ihk n (le_refl n) with ⟨A₀', As', hder, h24, h25⟩
      refine ⟨A₀', As', hder, ?_, ?_⟩
      · intro x
        have hx := h24 x
        have hsum :
            ∑ i : Fin n, finCnt (As' i) 1 (if i.val < n then x - k - 1 else x - k) =
              ∑ i : Fin n, finCnt (As' i) 1 (if i.val < 0 then x - (k + 1) - 1 else x - (k + 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [i.isLt, ↓reduceIte, Nat.not_lt_zero]
          rfl
        omega
      · intro i b hb a ha
        exact ⟨fun h => (Nat.not_lt_zero _ h).elim,
          fun _ ha' => (h25 i b hb a ha).1 i.isLt (by omega)⟩
    | succ l ihl =>
      intro hln
      rcases ihl (Nat.le_of_succ_le hln) with ⟨A₀'', As'', hder, h24, h25⟩
      let i₀ : Fin n := ⟨l, hln⟩
      by_cases hkA : k + 1 ∈ A₀''
      · -- Case (b): `k + 1 ∈ A₀''`, perform `e`-transform with `e = k + 1`, index `i₀`
        let A₀' := eStepA₀ A₀'' As'' i₀ (k + 1)
        let As' := eStepAs A₀'' As'' i₀ (k + 1)
        have hder' : Derived A₀ As A₀' As' := Derived.step hder i₀ hkA
        have hA0_le : ∀ a, a ≤ k + 1 → (a ∈ A₀' ↔ a ∈ A₀'') := by
          intro a ha
          simp only [A₀', eStepA₀, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | ⟨b, _, rfl⟩)
            · exact h
            · have hb0 : b = 0 := by omega
              subst hb0; simpa using hkA
          · exact Or.inl
        have h25' : ∀ i : Fin n, ∀ b ∈ As' i, ∀ a ∈ A₀',
            (i.val < l + 1 → a ≤ k + 1 → b + a ∈ A₀') ∧
            (l + 1 ≤ i.val → a < k + 1 → b + a ∈ A₀') := by
          intro i b hb a ha
          constructor
          · intro hilt hale
            have ha'' : a ∈ A₀'' := (hA0_le a hale).mp ha
            by_cases hil : i = i₀
            · subst hil
              simp only [As', eStepAs, Function.update_self, Set.mem_inter_iff,
                Set.mem_setOf_eq] at hb
              by_cases hak : a = k + 1
              · subst hak; exact Or.inl hb.2
              · exact Or.inl ((h25 i₀ b hb.1 a ha'').2 (le_refl l) (by omega))
            · have hlt : i.val < l := by
                have hne : i.val ≠ l := fun h => hil (Fin.ext h)
                omega
              have hb'' : b ∈ As'' i := by
                simp only [As', eStepAs, Function.update_of_ne hil] at hb
                exact hb
              exact Or.inl ((h25 i b hb'' a ha'').1 hlt hale)
          · intro hige halt
            have ha'' : a ∈ A₀'' := (hA0_le a (le_of_lt halt)).mp ha
            have hne : i ≠ i₀ := fun h => by
              have := congrArg Fin.val h; simp [i₀] at this; omega
            have hb'' : b ∈ As'' i := by
              simp only [As', eStepAs, Function.update_of_ne hne] at hb
              exact hb
            exact Or.inl ((h25 i b hb'' a ha'').2 (by omega) halt)
        have h26' : ∀ x : ℕ, x + 1 ≤ finCnt A₀' 0 x +
            ∑ i : Fin n,
              finCnt (As' i) 1 (if i.val < l then x - (k + 1) - 1 else x - (k + 1)) := by
          classical
          intro x
          have hsum_eq :
              finCnt A₀' 0 x + finCnt (As' i₀) 1 (x - (k + 1)) =
                finCnt A₀'' 0 x + finCnt (As'' i₀) 1 (x - (k + 1)) := by
            by_cases hkx : k + 1 ≤ x
            · have h0As'' := hder.zero_mem_As h0As i₀
              have h0As' := hder'.zero_mem_As h0As i₀
              have hex := finCnt_etransform_exact A₀'' (As'' i₀) (k + 1) x hkx
              have h1 := finCnt_zero_eq_one_add h0As' (x - (k + 1))
              have h2 := finCnt_zero_eq_one_add h0As'' (x - (k + 1))
              have hupd : As' i₀ = As'' i₀ ∩ {b : ℕ | b + (k + 1) ∈ A₀''} := by
                simp [As', eStepAs]
              change finCnt A₀' 0 x + finCnt (As'' i₀ ∩ {b : ℕ | b + (k + 1) ∈ A₀''}) 0 (x - (k + 1)) =
                finCnt A₀'' 0 x + finCnt (As'' i₀) 0 (x - (k + 1)) at hex
              rw [← hupd] at hex
              omega
            · have hsub0 : x - (k + 1) = 0 := by omega
              rw [hsub0, finCnt_eq_zero_of_gt (by omega : 0 < 1),
                finCnt_eq_zero_of_gt (by omega : 0 < 1), add_zero, add_zero]
              unfold finCnt
              congr 1
              ext a
              simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨ha, ha'⟩
                exact ⟨ha, (hA0_le a (by omega)).mp ha'⟩
              · rintro ⟨ha, ha''⟩
                exact ⟨ha, (hA0_le a (by omega)).mpr ha''⟩
          have hE1 := Finset.add_sum_erase Finset.univ
            (fun i : Fin n =>
              finCnt (As' i) 1 (if i.val < l then x - (k + 1) - 1 else x - (k + 1)))
            (Finset.mem_univ i₀)
          have hE2 := Finset.add_sum_erase Finset.univ
            (fun i : Fin n =>
              finCnt (As'' i) 1 (if i.val < l then x - (k + 1) - 1 else x - (k + 1)))
            (Finset.mem_univ i₀)
          have hrest :
              ∑ i ∈ Finset.univ.erase i₀,
                  finCnt (As' i) 1 (if i.val < l then x - (k + 1) - 1 else x - (k + 1)) =
                ∑ i ∈ Finset.univ.erase i₀,
                  finCnt (As'' i) 1 (if i.val < l then x - (k + 1) - 1 else x - (k + 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [As', eStepAs, hne]
          have hi₀val : (if i₀.val < l then x - (k + 1) - 1 else x - (k + 1)) = x - (k + 1) := by
            simp [i₀]
          rw [hi₀val] at hE1 hE2
          have hx := h24 x
          linarith
        exact ⟨A₀', As', hder', step_deduce (k + 1) l hln A₀' As' h26' h25', h25'⟩
      · -- Case (a): `k + 1 ∉ A₀''`
        have h25' : ∀ i : Fin n, ∀ b ∈ As'' i, ∀ a ∈ A₀'',
            (i.val < l + 1 → a ≤ k + 1 → b + a ∈ A₀'') ∧
            (l + 1 ≤ i.val → a < k + 1 → b + a ∈ A₀'') := by
          intro i b hb a ha
          refine ⟨fun hilt hale => ?_, fun hige halt => (h25 i b hb a ha).2 (by omega) halt⟩
          by_cases hil : i.val < l
          · exact (h25 i b hb a ha).1 hil hale
          · have halt : a < k + 1 := by
              have hne : a ≠ k + 1 := fun h => hkA (h ▸ ha)
              omega
            exact (h25 i b hb a ha).2 (by omega) halt
        exact ⟨A₀'', As'', hder, step_deduce (k + 1) l hln A₀'' As'' h24 h25', h25'⟩

/-- Kneser's Theorem VII (`α = 1`, p. 474): if `|A₀ ∩ [0, x]| + ∑ |As i ∩ [1, x]| ≥ x + 1`
for all `x`, then `sysSum A₀ As = Set.univ`. -/
lemma theorem_VII {n : ℕ} (A₀ : Set ℕ) (As : Fin n → Set ℕ)
    (h0As : ∀ i, 0 ∈ As i)
    (hhyp : ∀ x : ℕ, x + 1 ≤ finCnt A₀ 0 x + ∑ i : Fin n, finCnt (As i) 1 x) :
    ∀ x : ℕ, x ∈ sysSum A₀ As := by
  intro x
  rcases hilfssatz3 A₀ As h0As hhyp x 0 (Nat.zero_le n) with ⟨A₀', As', hder, h24, _⟩
  have hx := h24 x
  have hzero :
      ∑ i : Fin n, finCnt (As' i) 1 (if i.val < 0 then x - x - 1 else x - x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_self]
    exact finCnt_eq_zero_of_gt (by omega)
  have hfull : x + 1 ≤ finCnt A₀' 0 x := by omega
  have hxA0' : x ∈ A₀' := mem_of_finCnt_ge_full hfull x (le_refl x)
  have hxsum : x ∈ sysSum A₀' As' :=
    ⟨x, hxA0', fun _ => 0, fun i => hder.zero_mem_As h0As i, by simp⟩
  exact hder.sum_subset hxsum

/-! ## Section 5: Kneser's Theorem VIII for `p > q` (pp. 476–478) -/

/-- Kneser's Theorem VIII (pp. 476–478) in the super-unit regime `p > q`:
if `A₀` contains `k` consecutive integers with `k * (p - q) > q * n`, then `sysSum A₀ As`
contains all sufficiently large natural numbers. -/
lemma theorem_VIII {n p q k : ℕ} (hq : 0 < q) (hqp : q < p) (hk : 0 < k)
    (hkn : q * n < k * (p - q))
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0As : ∀ i, 0 ∈ As i)
    (hd : HasJointDens A₀ As p q)
    (hblock : ∃ a₀ : ℕ, ∀ r < k, a₀ + r ∈ A₀) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, m ∈ sysSum A₀ As := by
  classical
  -- Step 1: Shift `A₀` left by `a₀` so `{0, ..., k - 1} ⊆ A₀s`
  rcases hblock with ⟨a₀, ha₀⟩
  let A₀s : Set ℕ := {t : ℕ | a₀ + t ∈ A₀}
  have h0_range : ∀ r < k, r ∈ A₀s := ha₀
  have h0A₀s : 0 ∈ A₀s := by simpa using h0_range 0 hk
  have hds : HasJointDens A₀s As p q := by
    rcases hd with ⟨C, hC⟩
    refine ⟨C + q * a₀, fun N => ?_⟩
    have h1 := hC N
    have hshift : finCnt A₀s 0 N = finCnt A₀ a₀ (a₀ + N) := by
      simpa [A₀s] using finCnt_shift_left A₀ a₀ 0 N
    have hA0_le : finCnt A₀ 0 N ≤ finCnt A₀s 0 N + a₀ := by
      rw [hshift]
      by_cases ha0 : a₀ = 0
      · subst ha0; simp
      by_cases hNa : N < a₀
      · have hle : finCnt A₀ 0 N ≤ N + 1 := finCnt_zero_le A₀ N
        omega
      · have hlt : a₀ - 1 < N := by omega
        rw [finCnt_split A₀ (Nat.zero_le (a₀ - 1)) hlt]
        have hadd : a₀ - 1 + 1 = a₀ := by omega
        rw [hadd]
        have hhead : finCnt A₀ 0 (a₀ - 1) ≤ a₀ := by
          have := finCnt_zero_le A₀ (a₀ - 1); omega
        have htail : finCnt A₀ a₀ N ≤ finCnt A₀ a₀ (a₀ + N) :=
          finCnt_mono_right A₀ a₀ (by omega)
        omega
    have hmul : q * (finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N) ≤
        q * (finCnt A₀s 0 N + ∑ i : Fin n, finCnt (As i) 0 N) + q * a₀ := by
      calc
        q * (finCnt A₀ 0 N + ∑ i : Fin n, finCnt (As i) 0 N)
            ≤ q * (finCnt A₀s 0 N + ∑ i : Fin n, finCnt (As i) 0 N + a₀) :=
          Nat.mul_le_mul_left q (by omega)
        _ = q * (finCnt A₀s 0 N + ∑ i : Fin n, finCnt (As i) 0 N) + q * a₀ :=
          Nat.mul_add _ _ _
    omega
  -- Step 2: Apply finite absorption (17) to `Finset.range k ⊆ A₀s`
  rcases derived_absorb A₀s As (Finset.range k) (fun r hr => h0_range r (Finset.mem_range.mp hr))
    with ⟨B₀, Bs, hder, habs⟩
  have h0B₀ : 0 ∈ B₀ := hder.mono.1 h0A₀s
  have h0Bs : ∀ i, 0 ∈ Bs i := hder.zero_mem_As h0As
  rcases hder.hasJointDens hds with ⟨C₁, hC₁⟩
  -- Step 3: Deduce `(k + n) * N ≤ k * S_tot(N)` for all large `N`
  let Stot : ℕ → ℕ := fun N => finCnt B₀ 1 N + ∑ i : Fin n, finCnt (Bs i) 1 N
  have hStot_large : ∀ N ≥ k * (C₁ + q * (n + 1)), (k + n) * N ≤ k * Stot N := by
    intro N hN
    have h1 := hC₁ N
    have hB0 : finCnt B₀ 0 N = 1 + finCnt B₀ 1 N := finCnt_zero_eq_one_add h0B₀ N
    have hBs : ∑ i : Fin n, finCnt (Bs i) 0 N = n + ∑ i : Fin n, finCnt (Bs i) 1 N := by
      calc
        ∑ i : Fin n, finCnt (Bs i) 0 N = ∑ i : Fin n, (1 + finCnt (Bs i) 1 N) :=
          Finset.sum_congr rfl fun i _ => finCnt_zero_eq_one_add (h0Bs i) N
        _ = (∑ _i : Fin n, 1) + ∑ i : Fin n, finCnt (Bs i) 1 N := Finset.sum_add_distrib
        _ = n + ∑ i : Fin n, finCnt (Bs i) 1 N := by simp
    have h2 : p * N ≤ q * Stot N + (C₁ + q * (n + 1)) := by
      have : finCnt B₀ 0 N + ∑ i : Fin n, finCnt (Bs i) 0 N = Stot N + (n + 1) := by
        dsimp [Stot]; omega
      rw [this] at h1
      nlinarith
    have hpk : q * (k + n) + 1 ≤ p * k := by
      have : p = q + (p - q) := by omega
      nlinarith
    have h3 : q * (k + n) * N + k * (C₁ + q * (n + 1)) ≤ p * k * N := by nlinarith
    have h4 : p * k * N ≤ k * (q * Stot N) + k * (C₁ + q * (n + 1)) := by nlinarith
    have h5 : q * ((k + n) * N) ≤ q * (k * Stot N) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h5 hq
  -- Step 4: Choose minimal `x₀ ≥ 1` with `∀ x ≥ x₀, (k + n) * x ≤ k * Stot x`
  have hPex : ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, (k + n) * x ≤ k * Stot x :=
    ⟨max 1 (k * (C₁ + q * (n + 1))), le_max_left _ _,
      fun x hx => hStot_large x (le_trans (le_max_right _ _) hx)⟩
  let x₀ : ℕ := Nat.find hPex
  have hx₀_spec := Nat.find_spec hPex
  have hx₀_pos : 1 ≤ x₀ := hx₀_spec.1
  have hx₀_all : ∀ x ≥ x₀, (k + n) * x ≤ k * Stot x := hx₀_spec.2
  have hx₀_prev : k * Stot (x₀ - 1) ≤ (k + n) * (x₀ - 1) := by
    by_cases h1 : x₀ = 1
    · have hS0 : Stot 0 = 0 := by
        dsimp [Stot]
        rw [finCnt_eq_zero_of_gt (by omega : 0 < 1)]
        simp [finCnt_eq_zero_of_gt (by omega : 0 < 1)]
      rw [h1]; simp [hS0]
    · have hmin := Nat.find_min hPex (by omega : x₀ - 1 < x₀)
      push Not at hmin
      rcases hmin (by omega) with ⟨x, hge, hlt⟩
      have hxeq : x = x₀ - 1 := by
        by_contra hne
        have : x ≥ x₀ := by omega
        exact absurd (hx₀_all x this) (not_le.mpr hlt)
      rw [← hxeq]
      exact le_of_lt hlt
  -- Equation (27): for all `y : ℕ`, `(k + n) * (y + 1) ≤ k * (|B₀ ∩ [x₀, x₀+y]| + ∑ |Bs i ∩ [x₀, x₀+y]|)`
  have h27 : ∀ y : ℕ,
      (k + n) * (y + 1) ≤
        k * (finCnt B₀ x₀ (x₀ + y) + ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y)) := by
    intro y
    have hsplit_set : ∀ S : Set ℕ, finCnt S 1 (x₀ + y) = finCnt S 1 (x₀ - 1) + finCnt S x₀ (x₀ + y) := by
      intro S
      by_cases h1 : x₀ = 1
      · rw [h1, finCnt_eq_zero_of_gt (by omega : 1 - 1 < 1), zero_add]
      · have h := finCnt_split S (a := 1) (m := x₀ - 1) (b := x₀ + y) (by omega) (by omega)
        have hadd : x₀ - 1 + 1 = x₀ := by omega
        rw [hadd] at h
        exact h
    have hStot_split :
        Stot (x₀ + y) =
          Stot (x₀ - 1) + (finCnt B₀ x₀ (x₀ + y) + ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y)) := by
      dsimp [Stot]
      rw [hsplit_set B₀]
      have hsum :
          ∑ i : Fin n, finCnt (Bs i) 1 (x₀ + y) =
            ∑ i : Fin n, finCnt (Bs i) 1 (x₀ - 1) + ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hsplit_set (Bs i)
      omega
    have hge := hx₀_all (x₀ + y) (by omega)
    have h1 : (k + n) * (x₀ + y) = (k + n) * (x₀ - 1) + (k + n) * (y + 1) := by
      have hxadd : x₀ + y = (x₀ - 1) + (y + 1) := by omega
      rw [hxadd, Nat.mul_add]
    have h2 : k * Stot (x₀ + y) = k * Stot (x₀ - 1) +
        k * (finCnt B₀ x₀ (x₀ + y) + ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y)) := by
      rw [hStot_split, Nat.mul_add]
    omega
  -- Step 5: Split on whether any `Bs i` meets `[x₀, ∞)`
  by_cases hJ : ∃ i : Fin n, ∃ z ∈ Bs i, x₀ ≤ z
  · -- Define `x₁ = min (⋃ i, Bs i ∩ [x₀, ∞))`
    have hne1 : {z : ℕ | x₀ ≤ z ∧ ∃ i : Fin n, z ∈ Bs i}.Nonempty := by
      rcases hJ with ⟨i, z, hz, hzx⟩
      exact ⟨z, hzx, i, hz⟩
    let x₁ : ℕ := sInf {z : ℕ | x₀ ≤ z ∧ ∃ i : Fin n, z ∈ Bs i}
    have hx₁_mem := Nat.sInf_mem hne1
    have hx₀_le_x₁ : x₀ ≤ x₁ := hx₁_mem.1
    rcases hx₁_mem.2 with ⟨i₁, hx₁_in⟩
    have hx₁_min : ∀ i : Fin n, ∀ z ∈ Bs i, x₀ ≤ z → x₁ ≤ z :=
      fun i z hz hzx => Nat.sInf_le ⟨hzx, i, hz⟩
    -- Define `x_i` and shifted sets `Bbar₀, Bbar`
    let Bbar₀ : Set ℕ := {t : ℕ | x₀ + t ∈ B₀}
    let xi : Fin n → ℕ := fun i =>
      if h : ∃ z ∈ Bs i, x₀ ≤ z then Nat.find h else 0
    let Bbar : Fin n → Set ℕ := fun i =>
      if ∃ z ∈ Bs i, x₀ ≤ z then {t : ℕ | xi i + t ∈ Bs i} else {0}
    have h0Bbar : ∀ i, 0 ∈ Bbar i := by
      intro i
      dsimp [Bbar, xi]
      split_ifs with h
      · simpa using (Nat.find_spec h).1
      · exact Set.mem_singleton 0
    have hBbar_shift : ∀ i, ∀ t ∈ Bbar i, xi i + t ∈ Bs i := by
      intro i t ht
      dsimp [Bbar, xi] at ht ⊢
      split_ifs at ht ⊢ with h
      · exact ht
      · simp only [Set.mem_singleton_iff] at ht
        subst ht
        simpa using h0Bs i
    have hBbar_cnt : ∀ i : Fin n, ∀ y : ℕ,
        finCnt (Bs i) x₀ (x₀ + y) ≤ finCnt (Bbar i) 1 y + 1 := by
      intro i y
      dsimp [Bbar, xi]
      split_ifs with h
      · set x_i := Nat.find h
        have hx_i_ge : x₀ ≤ x_i := (Nat.find_spec h).2
        have hx_i_min : ∀ z ∈ Bs i, x₀ ≤ z → x_i ≤ z := fun z hz hzx => Nat.find_min' h ⟨hz, hzx⟩
        unfold finCnt
        let target := insert x_i (((Finset.Icc 1 y).filter (fun t => x_i + t ∈ Bs i)).image (x_i + ·))
        have hsub : (Finset.Icc x₀ (x₀ + y)).filter (fun z => z ∈ Bs i) ⊆ target := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_Icc] at hz
          have hge : x_i ≤ z := hx_i_min z hz.2 hz.1.1
          by_cases heq : z = x_i
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · refine Finset.mem_insert_of_mem ?_
            rw [Finset.mem_image]
            refine ⟨z - x_i, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have : x_i + (z - x_i) = z := by omega
            rw [this]
            exact hz.2
        calc
          ((Finset.Icc x₀ (x₀ + y)).filter (fun z => z ∈ Bs i)).card
              ≤ target.card := Finset.card_le_card hsub
          _ ≤ (((Finset.Icc 1 y).filter (fun t => x_i + t ∈ Bs i)).image (x_i + ·)).card + 1 :=
            Finset.card_insert_le _ _
          _ ≤ ((Finset.Icc 1 y).filter (fun t => x_i + t ∈ Bs i)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
      · have hzero : finCnt (Bs i) x₀ (x₀ + y) = 0 := by
          unfold finCnt
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz hzm
          exact h ⟨z, hzm, (Finset.mem_Icc.mp hz).1⟩
        omega
    -- Verify the hypothesis of Theorem VII for `(Bbar₀, Bbar)` in 3 cases (a), (b), (c)!
    have hcase_a : ∀ y : ℕ, x₀ + y < x₁ → y + 1 ≤ finCnt B₀ x₀ (x₀ + y) := by
      intro y hlt
      have hzero : ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        unfold finCnt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hzm
        have := hx₁_min i z hzm (Finset.mem_Icc.mp hz).1
        have := (Finset.mem_Icc.mp hz).2
        omega
      have h := h27 y
      rw [hzero, add_zero] at h
      have : k * (y + 1) ≤ k * finCnt B₀ x₀ (x₀ + y) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hk
    have hcase_b : ∀ y : ℕ, x₁ ≤ x₀ + y → x₀ + y < x₁ + k → y + 1 ≤ finCnt B₀ x₀ (x₀ + y) := by
      intro y hge hlt
      have hfull : finCnt B₀ x₁ (x₀ + y) = x₀ + y + 1 - x₁ := by
        apply finCnt_eq_full_of_subset hge
        intro z hz1 hz2
        have hmem := habs i₁ x₁ hx₁_in (z - x₁) (Finset.mem_range.mpr (by omega))
        have : x₁ + (z - x₁) = z := by omega
        rwa [this] at hmem
      by_cases heq : x₀ = x₁
      · rw [heq] at hfull
        rw [heq, hfull]
        omega
      · have hlt' : x₀ < x₁ := by omega
        have hsp := finCnt_split B₀ (a := x₀) (m := x₁ - 1) (b := x₀ + y) (by omega) (by omega)
        have hadd : x₁ - 1 + 1 = x₁ := by omega
        rw [hadd, hfull] at hsp
        have ha := hcase_a (x₁ - 1 - x₀) (by omega)
        have hadd2 : x₀ + (x₁ - 1 - x₀) = x₁ - 1 := by omega
        rw [hadd2] at ha
        omega
    have hVII_hyp : ∀ y : ℕ, y + 1 ≤ finCnt Bbar₀ 0 y + ∑ i : Fin n, finCnt (Bbar i) 1 y := by
      intro y
      have hBbar0 : finCnt Bbar₀ 0 y = finCnt B₀ x₀ (x₀ + y) := by
        simpa [Bbar₀] using finCnt_shift_left B₀ x₀ 0 y
      rw [hBbar0]
      by_cases ha : x₀ + y < x₁
      · have := hcase_a y ha; omega
      · by_cases hb : x₀ + y < x₁ + k
        · have := hcase_b y (by omega) hb; omega
        · -- Case (c): `x₁ + k ≤ x₀ + y`
          have hge_k : k ≤ finCnt B₀ x₀ (x₀ + y) := by
            have h1 := hcase_b (x₁ + k - 1 - x₀) (by omega) (by omega)
            have h2 : x₀ + (x₁ + k - 1 - x₀) = x₁ + k - 1 := by omega
            rw [h2] at h1
            have h3 := finCnt_mono_right B₀ x₀ (b₁ := x₁ + k - 1) (b₂ := x₀ + y) (by omega)
            omega
          set Sy := finCnt B₀ x₀ (x₀ + y) + ∑ i : Fin n, finCnt (Bbar i) 1 y
          have hSy_k : k ≤ Sy := by omega
          have hsum_le : ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y) ≤
              (∑ i : Fin n, finCnt (Bbar i) 1 y) + n := by
            calc
              ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y)
                  ≤ ∑ i : Fin n, (finCnt (Bbar i) 1 y + 1) :=
                Finset.sum_le_sum fun i _ => hBbar_cnt i y
              _ = (∑ i : Fin n, finCnt (Bbar i) 1 y) + n := by
                rw [Finset.sum_add_distrib]; simp
          have h27y := h27 y
          have hkSy : (k + n) * (y + 1) ≤ k * (Sy + n) := by
            calc
              (k + n) * (y + 1) ≤ k * (finCnt B₀ x₀ (x₀ + y) + ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y)) := h27y
              _ ≤ k * (Sy + n) := Nat.mul_le_mul_left k (by omega)
          by_cases hyk : y + 1 ≤ k
          · omega
          · have hky : k ≤ y + 1 := by omega
            have hnk : k * n ≤ n * (y + 1) := by nlinarith
            have : k * (y + 1) ≤ k * Sy := by nlinarith
            exact Nat.le_of_mul_le_mul_left this hk
    -- Apply Theorem VII to `(Bbar₀, Bbar)` and translate back to `(A₀, As)`!
    have hVII := theorem_VII Bbar₀ Bbar h0Bbar hVII_hyp
    refine ⟨a₀ + x₀ + ∑ i : Fin n, xi i, fun m hm => ?_⟩
    set y := m - (a₀ + x₀ + ∑ i : Fin n, xi i)
    rcases hVII y with ⟨t₀, ht₀, f, hf, hy⟩
    have hmB : x₀ + ∑ i : Fin n, xi i + y ∈ sysSum B₀ Bs := by
      refine ⟨x₀ + t₀, ht₀, fun i => xi i + f i, fun i => hBbar_shift i (f i) (hf i), ?_⟩
      rw [Finset.sum_add_distrib]
      omega
    rcases hder.sum_subset hmB with ⟨s₀, hs₀, g, hg, hsum⟩
    refine ⟨a₀ + s₀, hs₀, g, hg, ?_⟩
    omega
  · -- None of `Bs i` meets `[x₀, ∞)`, so `B₀` already covers `[x₀, ∞)`!
    refine ⟨a₀ + x₀, fun m hm => ?_⟩
    set y := m - (a₀ + x₀)
    have hzero : ∑ i : Fin n, finCnt (Bs i) x₀ (x₀ + y) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      unfold finCnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hzm
      exact hJ ⟨i, z, hzm, (Finset.mem_Icc.mp hz).1⟩
    have h := h27 y
    rw [hzero, add_zero] at h
    have hfull : y + 1 ≤ finCnt {t : ℕ | x₀ + t ∈ B₀} 0 y := by
      rw [finCnt_shift_left B₀ x₀ 0 y]
      have : k * (y + 1) ≤ k * finCnt B₀ x₀ (x₀ + y) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hk
    have hyB₀ : x₀ + y ∈ B₀ := mem_of_finCnt_ge_full hfull y (le_refl y)
    have hmB : x₀ + y ∈ sysSum B₀ Bs := ⟨x₀ + y, hyB₀, fun _ => 0, h0Bs, by simp⟩
    rcases hder.sum_subset hmB with ⟨s₀, hs₀, g, hg, hsum⟩
    refine ⟨a₀ + s₀, hs₀, g, hg, ?_⟩
    omega

/-! ## Section 6: Hilfssatz 5, Hilfssatz 4, and Theorem VI (Kneser pp. 478–480) -/

/-- Kneser's Hilfssatz 5 (pp. 479–480):
Under the hypotheses of Theorem VI (in the `p > q` regime), for any finite `E ⊆ A₀`, there exist
a derived system `(A₀', As')` and `z : ℕ` such that `E + z ⊆ A₀'` and `E + z + g ⊆ A₀'`. -/
lemma hilfssatz5 {n p q g : ℕ} (hn : 0 < n) (hq : 0 < q) (hqp : q < p) (_ : 0 < g)
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0As : ∀ i, 0 ∈ As i)
    (hd : HasJointDens A₀ As p q)
    (hg_inv : ∀ A₀' As', Derived A₀ As A₀' As' → setGcd (unionAs As') = g)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e ∈ A₀) :
    ∃ A₀' As' z, Derived A₀ As A₀' As' ∧ ∀ e ∈ E, e + z ∈ A₀' ∧ e + z + g ∈ A₀' := by
  classical
  -- Step 1: Choose a derived system `(A₀¹, As¹)` maximizing `f := minDiff (unionAs As')`
  have hfbdd : ∀ A₀' As', Derived A₀ As A₀' As' →
      (∃ u ∈ unionAs As', 0 < u) ∧ minDiff (unionAs As') ≤ q * n := by
    intro A₀' As' hder
    have h0' := hder.zero_mem_As h0As
    have hd' := hder.hasJointDens hd
    rcases jointDens_pos_and_minDiff_le hn hq hqp h0' hd' with ⟨hpos, _, hmul⟩
    have hpq : 1 ≤ p - q := by omega
    have hle : minDiff (unionAs As') * 1 ≤ minDiff (unionAs As') * (p - q) :=
      Nat.mul_le_mul_left _ hpq
    exact ⟨hpos, by omega⟩
  let fSet : Finset ℕ := (Finset.range (q * n + 1)).filter
    (fun m => ∃ A₀' As', Derived A₀ As A₀' As' ∧ minDiff (unionAs As') = m)
  have hfSet_ne : fSet.Nonempty := by
    refine ⟨minDiff (unionAs As), ?_⟩
    simp only [fSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := (hfbdd A₀ As Derived.refl).2; omega, A₀, As, Derived.refl, rfl⟩
  set f : ℕ := fSet.max' hfSet_ne
  have hf_mem := Finset.mem_filter.mp (Finset.max'_mem fSet hfSet_ne)
  rcases hf_mem.2 with ⟨A₀1, As1, hder1, hf_eq⟩
  change minDiff (unionAs As1) = f at hf_eq
  have hf_max : ∀ A₀' As', Derived A₀1 As1 A₀' As' → minDiff (unionAs As') = f := by
    intro A₀' As' hder'
    have hder_tot := hder1.trans hder'
    have h0' : 0 ∈ unionAs As' := ⟨⟨0, hn⟩, hder_tot.zero_mem_As h0As ⟨0, hn⟩⟩
    have hpos' := (hfbdd A₀' As' hder_tot).1
    have hsub : unionAs As' ⊆ unionAs As1 := by
      rintro x ⟨i, hx⟩; exact ⟨i, hder'.mono.2 i hx⟩
    have hge : f ≤ minDiff (unionAs As') := by
      rw [← hf_eq]
      exact minDiff_mono hsub h0' hpos'
    have hle : minDiff (unionAs As') ≤ f := by
      apply Finset.le_max' fSet
      simp only [fSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := (hfbdd A₀' As' hder_tot).2; omega, A₀', As', hder_tot, rfl⟩
    exact le_antisymm hle hge
  have hf_pos : 0 < f := by
    rw [← hf_eq]
    have h01 : 0 ∈ unionAs As1 := ⟨⟨0, hn⟩, hder1.zero_mem_As h0As ⟨0, hn⟩⟩
    exact (minDiff_spec h01 (hfbdd A₀1 As1 hder1).1).1
  have hgf_le : g ≤ f := by
    have h01 : 0 ∈ unionAs As1 := ⟨⟨0, hn⟩, hder1.zero_mem_As h0As ⟨0, hn⟩⟩
    have hdvd := setGcd_dvd_minDiff h01 (hfbdd A₀1 As1 hder1).1
    rw [hg_inv A₀1 As1 hder1, hf_eq] at hdvd
    exact Nat.le_of_dvd hf_pos hdvd
  -- Every derived system from `(A₀1, As1)` contains a pair `y, y + f ∈ unionAs As'`
  have hex_pair : ∀ A₀' As', Derived A₀1 As1 A₀' As' →
      ∃ y : ℕ, y ∈ unionAs As' ∧ y + f ∈ unionAs As' := by
    intro A₀' As' hder'
    have h0' : 0 ∈ unionAs As' := ⟨⟨0, hn⟩, (hder1.trans hder').zero_mem_As h0As ⟨0, hn⟩⟩
    have hspec := minDiff_spec h0' (hfbdd A₀' As' (hder1.trans hder')).1
    rw [hf_max A₀' As' hder'] at hspec
    exact hspec.2
  -- Descent lemma on `k : ℕ` (Kneser p. 480 bottom)
  have hdescent : ∀ k : ℕ, ∀ A₀' As', Derived A₀1 As1 A₀' As' →
      ∀ F : Finset ℕ, (∀ e ∈ F, e ∈ A₀' ∧ e + g + k * f ∈ A₀') →
      ∃ A₀'' As'' z, Derived A₀' As' A₀'' As'' ∧
        ∀ e ∈ F, e + z ∈ A₀'' ∧ e + z + g ∈ A₀'' := by
    intro k
    induction k with
    | zero =>
      intro A₀' As' _ F hF
      refine ⟨A₀', As', 0, Derived.refl, fun e he => ?_⟩
      simpa using hF e he
    | succ k ihk =>
      intro A₀' As' hder' F hF
      let Fbig : Finset ℕ := F ∪ F.image (fun e => e + g + (k + 1) * f)
      have hFbig : ∀ u ∈ Fbig, u ∈ A₀' := by
        intro u hu
        rcases Finset.mem_union.mp hu with huF | huIm
        · exact (hF u huF).1
        · rcases Finset.mem_image.mp huIm with ⟨e, heF, rfl⟩
          exact (hF e heF).2
      rcases derived_absorb A₀' As' Fbig hFbig with ⟨A₀b, Asb, hderb, habsb⟩
      rcases hex_pair A₀b Asb (hder'.trans hderb) with ⟨y, ⟨iy, hy⟩, ⟨iyf, hyf⟩⟩
      let F' : Finset ℕ := F.image (fun e => e + (y + f))
      have hF' : ∀ e' ∈ F', e' ∈ A₀b ∧ e' + g + k * f ∈ A₀b := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, heF, rfl⟩
        constructor
        · have h1 := habsb iyf (y + f) hyf e (Finset.mem_union_left _ heF)
          have hadd : y + f + e = e + (y + f) := by omega
          rwa [hadd] at h1
        · have h2 := habsb iy y hy (e + g + (k + 1) * f)
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heF, rfl⟩))
          have hadd : y + (e + g + (k + 1) * f) = e + (y + f) + g + k * f := by ring
          rwa [hadd] at h2
      rcases ihk A₀b Asb (hder'.trans hderb) F' hF' with ⟨A₀'', As'', z', hder'', hz'⟩
      refine ⟨A₀'', As'', y + f + z', hderb.trans hder'', fun e he => ?_⟩
      have h := hz' (e + (y + f)) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      have h1 : e + (y + f) + z' = e + (y + f + z') := by omega
      rw [h1] at h
      exact h
  -- Quick shortcut if `g = f`: apply finite absorption once and use `y, y + f` directly!
  by_cases hgf_eq : g = f
  · rcases derived_absorb A₀1 As1 E (fun e he => hder1.mono.1 (hE e he)) with
      ⟨A₀b, Asb, hderb, habsb⟩
    rcases hex_pair A₀b Asb hderb with ⟨y, ⟨iy, hy⟩, ⟨iyf, hyf⟩⟩
    refine ⟨A₀b, Asb, y, hder1.trans hderb, fun e he => ?_⟩
    constructor
    · have h := habsb iy y hy e he; rwa [add_comm] at h
    · have h := habsb iyf (y + f) hyf e he
      have hadd : y + f + e = e + y + g := by omega
      rwa [hadd] at h
  -- Now `g < f`! Step 2: Minimize the number of residue classes mod `f` hit by `unionAs As'`
  have hgf_lt : g < f := lt_of_le_of_ne hgf_le hgf_eq
  let resMod : (Fin n → Set ℕ) → Finset ℕ := fun Bs =>
    (Finset.range f).filter (fun r => ∃ x ∈ unionAs Bs, x % f = r)
  have hR_ex : ∃ m : ℕ, ∃ A₀' As', Derived A₀1 As1 A₀' As' ∧ (resMod As').card = m :=
    ⟨(resMod As1).card, A₀1, As1, Derived.refl, rfl⟩
  let mMin := Nat.find hR_ex
  rcases Nat.find_spec hR_ex with ⟨A₀2, As2, hder2, hcard2⟩
  have hres_inv : ∀ A₀' As', Derived A₀2 As2 A₀' As' → resMod As' = resMod As2 := by
    intro A₀' As' hder'
    have hsub : resMod As' ⊆ resMod As2 := by
      intro r hr
      simp only [resMod, Finset.mem_filter] at hr ⊢
      rcases hr.2 with ⟨x, ⟨i, hx⟩, hxr⟩
      exact ⟨hr.1, x, ⟨i, hder'.mono.2 i hx⟩, hxr⟩
    have hle : (resMod As2).card ≤ (resMod As').card := by
      rw [hcard2]
      exact Nat.find_min' hR_ex ⟨A₀', As', hder2.trans hder', rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub hle
  -- Step 3: Express `g % f` as a sum of a list `cs` of residues in `resMod As2`
  have hg2 := hg_inv A₀2 As2 (hder1.trans hder2)
  rcases setGcd_spec (hfbdd A₀2 As2 (hder1.trans hder2)).1 with ⟨_, L, hL, hLg⟩
  rw [hg2] at hLg
  rcases listGcd_mod_comb L hf_pos with ⟨cs, hcs_mem, hcs_sum⟩
  rw [← hLg] at hcs_sum
  have hcs_in_res : ∀ c ∈ cs, c ∈ resMod As2 := by
    intro c hc
    rcases hcs_mem c hc with ⟨x, hxL, rfl⟩
    simp only [resMod, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt x hf_pos, x, hL x hxL, rfl⟩
  -- Step 4: Iterated finite absorption along `cs` to get `X` with `X % f = cs.sum % f`
  -- and `E + X ⊆ A₀*`
  have hiter : ∀ (Lcs : List ℕ), (∀ c ∈ Lcs, c ∈ resMod As2) →
      ∃ A₀s Ass X, Derived A₀2 As2 A₀s Ass ∧
        X % f = Lcs.sum % f ∧ ∀ e ∈ E, e + X ∈ A₀s := by
    intro Lcs
    induction Lcs with
    | nil =>
      intro _
      refine ⟨A₀2, As2, 0, Derived.refl, by simp, fun e he => ?_⟩
      simpa using (hder1.trans hder2).mono.1 (hE e he)
    | cons c cs' ih =>
      intro hmem
      rcases ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) with
        ⟨A₀s, Ass, X', hders, hXmod, hEX⟩
      let E' : Finset ℕ := E.image (fun e => e + X')
      have hE' : ∀ u ∈ E', u ∈ A₀s := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
        exact hEX e he
      rcases derived_absorb A₀s Ass E' hE' with ⟨A₀s2, Ass2, hders2, habs2⟩
      have hc_res : c ∈ resMod Ass2 := by
        rw [hres_inv A₀s2 Ass2 (hders.trans hders2)]
        exact hmem c List.mem_cons_self
      rcases (Finset.mem_filter.mp hc_res).2 with ⟨x, ⟨ix, hx⟩, hxf⟩
      refine ⟨A₀s2, Ass2, X' + x, hders.trans hders2, ?_, ?_⟩
      · have hc_lt : c < f :=
          Finset.mem_range.mp (Finset.mem_filter.mp (hmem c List.mem_cons_self)).1
        have hc_mod : c % f = c := Nat.mod_eq_of_lt hc_lt
        simp only [List.sum_cons]
        rw [Nat.add_mod, hXmod, hxf, ← hc_mod, ← Nat.add_mod, add_comm, hc_mod]
      · intro e he
        have h := habs2 ix x hx (e + X') (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        have hadd : x + (e + X') = e + (X' + x) := by omega
        rwa [hadd] at h
  rcases hiter cs hcs_in_res with ⟨A₀s, Ass, X, hders, hXmod, hEX⟩
  -- Step 5: Since `X % f = g % f = g` (as `g < f`), `X = g + (X / f) * f`!
  have hXeq : X = g + (X / f) * f := by
    have h1 : X % f = g := by
      rw [hXmod, hcs_sum, Nat.mod_eq_of_lt hgf_lt]
    have h2 := Nat.div_add_mod X f
    rw [Nat.mul_comm] at h2
    omega
  -- Apply `hdescent` with `k = X / f`!
  have hEF : ∀ e ∈ E, e ∈ A₀s ∧ e + g + (X / f) * f ∈ A₀s := by
    intro e he
    refine ⟨(hder1.trans (hder2.trans hders)).mono.1 (hE e he), ?_⟩
    have h := hEX e he
    have hadd : e + X = e + g + (X / f) * f := by omega
    rwa [hadd] at h
  rcases hdescent (X / f) A₀s Ass (hder2.trans hders) E hEF with ⟨A₀', As', z, hder', hz⟩
  exact ⟨A₀', As', z, hder1.trans (hder2.trans (hders.trans hder')), hz⟩

/-- Kneser's Hilfssatz 4 (pp. 478–479): for every `l : ℕ`, there is a derived `(A₀', As')`
such that `A₀'` contains `(l + 1) * g` consecutive integers. -/
lemma hilfssatz4 {n p q g : ℕ} (hn : 0 < n) (hq : 0 < q) (hqp : q < p) (hg : 0 < g)
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0As : ∀ i, 0 ∈ As i)
    (hinit : ∀ r < g, r ∈ A₀)
    (hd : HasJointDens A₀ As p q)
    (hg_inv : ∀ A₀' As', Derived A₀ As A₀' As' → setGcd (unionAs As') = g) :
    ∀ l : ℕ, ∃ A₀' As' x, Derived A₀ As A₀' As' ∧ ∀ r < (l + 1) * g, x + r ∈ A₀' := by
  classical
  intro l
  induction l with
  | zero =>
    exact ⟨A₀, As, 0, Derived.refl, fun r hr => by simpa using hinit r (by simpa using hr)⟩
  | succ l ih =>
    rcases ih with ⟨A₀', As', x, hder', hblock⟩
    let E : Finset ℕ := (Finset.range ((l + 1) * g)).image (fun r => x + r)
    have hE : ∀ e ∈ E, e ∈ A₀' := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
      exact hblock r (Finset.mem_range.mp hr)
    rcases hilfssatz5 hn hq hqp hg (hder'.zero_mem_As h0As) (hder'.hasJointDens hd)
      (fun A₀'' As'' hder'' => hg_inv A₀'' As'' (hder'.trans hder'')) E hE with
      ⟨A₀'', As'', z, hder'', hz⟩
    refine ⟨A₀'', As'', x + z, hder'.trans hder'', fun r hr => ?_⟩
    by_cases hlt : r < (l + 1) * g
    · have h := (hz (x + r) (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hlt, rfl⟩)).1
      have hadd : x + r + z = x + z + r := by omega
      rwa [hadd] at h
    · have hrge : g ≤ r := by
        have : g ≤ (l + 1) * g := Nat.le_mul_of_pos_left g (Nat.succ_pos l)
        omega
      have hrsub : r - g < (l + 1) * g := by
        have : (l + 1 + 1) * g = (l + 1) * g + g := by ring
        omega
      have h := (hz (x + (r - g)) (Finset.mem_image.mpr ⟨r - g, Finset.mem_range.mpr hrsub, rfl⟩)).2
      have hadd : x + (r - g) + z + g = x + z + r := by omega
      rwa [hadd] at h

/-- Kneser's Statement VI (pp. 474, 478–479) in the `p > q` regime. -/
lemma theorem_VI {n p q g : ℕ} (hn : 0 < n) (hq : 0 < q) (hqp : q < p) (hg : 0 < g)
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0As : ∀ i, 0 ∈ As i)
    (hinit : ∀ r < g, r ∈ A₀)
    (hd : HasJointDens A₀ As p q)
    (hg_inv : ∀ A₀' As', Derived A₀ As A₀' As' → setGcd (unionAs As') = g) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, m ∈ sysSum A₀ As := by
  let l := q * n
  let k := (l + 1) * g
  have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos l) hg
  have hkn : q * n < k * (p - q) := by
    have hpq : 1 ≤ p - q := by omega
    have h1 : l + 1 ≤ k := Nat.le_mul_of_pos_right (l + 1) hg
    have h2 : k * 1 ≤ k * (p - q) := Nat.mul_le_mul_left k hpq
    omega
  rcases hilfssatz4 hn hq hqp hg h0As hinit hd hg_inv l with ⟨A₀', As', x, hder', hblock⟩
  rcases theorem_VIII hq hqp hk_pos hkn (hder'.zero_mem_As h0As) (hder'.hasJointDens hd) ⟨x, hblock⟩
    with ⟨M₀, hM₀⟩
  exact ⟨M₀, fun m hm => hder'.sum_subset (hM₀ m hm)⟩

/-! ## Section 7: Modulo-`g` Compression (V → VI) and Main Theorem (Kneser pp. 471–474) -/

/-- Kneser's Statement V (pp. 471–474) in the `p > q` regime:
if `setGcd (unionAs As') = g` for every derived `(A₀', As')`, then `sysSum A₀ As` contains
an infinite arithmetic progression modulo `g`. -/
lemma theorem_V {n p q g : ℕ} (hn : 0 < n) (hq : 0 < q) (hqp : q < p) (hg : 0 < g)
    {A₀ : Set ℕ} {As : Fin n → Set ℕ}
    (h0A₀ : 0 ∈ A₀) (h0As : ∀ i, 0 ∈ As i)
    (hd : HasJointDens A₀ As p q)
    (hg_inv : ∀ A₀' As', Derived A₀ As A₀' As' → setGcd (unionAs As') = g) :
    ∃ N₀ a : ℕ, a < g ∧ ∀ m ≥ N₀, m % g = a → m ∈ sysSum A₀ As := by
  classical
  -- Step 1: Extract the nonempty residue classes of `A₀` modulo `g`
  let R : Finset ℕ := (Finset.range g).filter (fun r => ∃ a ∈ A₀, a % g = r)
  let RL : List ℕ := R.toList
  let h : ℕ := RL.length
  have h0R : 0 ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_range]
    exact ⟨hg, 0, h0A₀, Nat.zero_mod g⟩
  have hh_pos : 0 < h := by
    have : 0 ∈ RL := Finset.mem_toList.mpr h0R
    exact List.length_pos_of_mem this
  have hh_le_g : h ≤ g := by
    calc
      h = R.card := Finset.length_toList R
      _ ≤ (Finset.range g).card := Finset.card_filter_le _ _
      _ = g := Finset.card_range g
  have hRL_nodup : RL.Nodup := Finset.nodup_toList R
  have hRL_lt : ∀ μ : Fin h, RL.get μ < g := by
    intro μ
    have hm : RL.get μ ∈ R := Finset.mem_toList.mp (List.get_mem RL μ)
    exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hRL_ex : ∀ μ : Fin h, ∃ a ∈ A₀, a % g = RL.get μ := by
    intro μ
    have hm : RL.get μ ∈ R := Finset.mem_toList.mp (List.get_mem RL μ)
    exact (Finset.mem_filter.mp hm).2
  -- Choose `r μ` = smallest element of `A₀` in residue class `RL.get μ (mod g)`
  let r : Fin h → ℕ := fun μ => Nat.find (hRL_ex μ)
  have hr_mem : ∀ μ : Fin h, r μ ∈ A₀ := fun μ => (Nat.find_spec (hRL_ex μ)).1
  have hr_mod : ∀ μ : Fin h, r μ % g = RL.get μ := fun μ => (Nat.find_spec (hRL_ex μ)).2
  have hr_min : ∀ μ : Fin h, ∀ a ∈ A₀, a % g = RL.get μ → r μ ≤ a :=
    fun μ a ha hmod => Nat.find_min' (hRL_ex μ) ⟨ha, hmod⟩
  have hr_mod_inj : ∀ μ₁ μ₂ : Fin h, r μ₁ % g = r μ₂ % g → μ₁ = μ₂ := by
    intro μ₁ μ₂ hmod
    rw [hr_mod, hr_mod] at hmod
    exact (List.Nodup.get_inj_iff hRL_nodup).mp hmod
  -- Define `C μ` and `D i` (Kneser eq. (20))
  let C : Fin h → Set ℕ := fun μ => {c : ℕ | c * g + r μ ∈ A₀}
  let D : Fin n → Set ℕ := fun i => {d : ℕ | d * g ∈ As i}
  have h0C : ∀ μ, 0 ∈ C μ := fun μ => by simpa [C] using hr_mem μ
  have h0D : ∀ i, 0 ∈ D i := fun i => by simpa [D] using h0As i
  -- Helper builders for `(A₀, As)` and `(B₀, Bs)` from arbitrary `(C', D')`
  let mkA₀ : (Fin h → Set ℕ) → Set ℕ := fun C' =>
    {x : ℕ | ∃ μ : Fin h, ∃ c ∈ C' μ, x = c * g + r μ}
  let mkAs : (Fin n → Set ℕ) → Fin n → Set ℕ := fun D' i =>
    {x : ℕ | ∃ d ∈ D' i, x = d * g}
  let mkB₀ : (Fin h → Set ℕ) → Set ℕ := fun C' =>
    {x : ℕ | ∃ μ : Fin h, ∃ c ∈ C' μ, x = c * h + μ.val}
  let mkBs : (Fin n → Set ℕ) → Fin n → Set ℕ := fun D' i =>
    {x : ℕ | ∃ d ∈ D' i, x = d * h}
  -- Verify `A₀ = mkA₀ C` and `As = mkAs D`
  have hA₀_eq : A₀ = mkA₀ C := by
    ext a
    constructor
    · intro ha
      have hmodR : a % g ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt a hg, a, ha, rfl⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hmodR) with ⟨μ, hμ⟩
      have hle : r μ ≤ a := hr_min μ a ha hμ.symm
      have hdvd : g ∣ (a - r μ) := by
        have h1 : a % g = r μ % g := by rw [hr_mod, hμ]
        have h2 := Nat.div_add_mod a g
        have h3 := Nat.div_add_mod (r μ) g
        refine ⟨a / g - r μ / g, ?_⟩
        have hdiv : r μ / g ≤ a / g := Nat.div_le_div_right hle
        calc
          a - r μ = (g * (a / g) + a % g) - (g * (r μ / g) + r μ % g) := by omega
          _ = g * (a / g) - g * (r μ / g) := by omega
          _ = g * (a / g - r μ / g) := (Nat.mul_sub_left_distrib g _ _).symm
      rcases hdvd with ⟨c, hc⟩
      rw [Nat.mul_comm] at hc
      refine ⟨μ, c, ?_, ?_⟩
      · change c * g + r μ ∈ A₀
        have heq : c * g + r μ = a := by omega
        rwa [heq]
      · omega
    · rintro ⟨μ, c, hc, rfl⟩
      exact hc
  have hAs_eq : As = mkAs D := by
    funext i
    ext x
    constructor
    · intro hx
      have hpos := (jointDens_pos_and_minDiff_le hn hq hqp h0As hd).1
      have hdvd : g ∣ x := by
        rw [← hg_inv A₀ As Derived.refl]
        exact setGcd_dvd hpos ⟨i, hx⟩
      rcases hdvd with ⟨d, hd⟩
      rw [Nat.mul_comm] at hd
      refine ⟨d, ?_, by omega⟩
      change d * g ∈ As i
      have : d * g = x := by omega
      rwa [this]
    · rintro ⟨d, hd, rfl⟩
      exact hd
  -- Define compressed system `(B₀, Bs)` (Kneser eq. (21))
  let B₀ : Set ℕ := mkB₀ C
  let Bs : Fin n → Set ℕ := mkBs D
  have hB₀_init : ∀ μ < h, μ ∈ B₀ := by
    intro μ hμ
    exact ⟨⟨μ, hμ⟩, 0, h0C ⟨μ, hμ⟩, by simp⟩
  have h0Bs : ∀ i, 0 ∈ Bs i := fun i => ⟨0, h0D i, by simp⟩
  -- Step 2: Density bound for `(B₀, Bs)` with `p' = p * g`, `q' = q * h` (`q' < p'`)
  have hqp' : q * h < p * g := by
    have h1 : q * h ≤ q * g := Nat.mul_le_mul_left q hh_le_g
    have h2 : q * g < p * g := Nat.mul_lt_mul_of_pos_right hqp hg
    exact lt_of_le_of_lt h1 h2
  have hq' : 0 < q * h := Nat.mul_pos hq hh_pos
  have hdB : HasJointDens B₀ Bs (p * g) (q * h) := by
    rcases hd with ⟨C0, hC0⟩
    refine ⟨h * (C0 + q * h) + p * g * h, fun N => ?_⟩
    set x := N / h
    -- Compare `finCnt A₀ 0 (x * g) ≤ finCnt B₀ 0 (x * h) + h`
    have hA0_B0 : finCnt A₀ 0 (x * g) ≤ finCnt B₀ 0 (x * h + h - 1) := by
      unfold finCnt
      -- Map each `a ∈ A₀ ∩ [0, x*g]` to `c * h + μ.val ∈ B₀ ∩ [0, x*h + h - 1]`
      let phi : ℕ → ℕ := fun a =>
        if ha : a ∈ A₀ then
          let h1 : a ∈ mkA₀ C := by rw [← hA₀_eq]; exact ha
          let μ := Classical.choose h1
          let c := Classical.choose (Classical.choose_spec h1)
          c * h + μ.val
        else 0
      refine Finset.card_le_card_of_injOn phi ?_ ?_
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ha ⊢
        have haA : a ∈ A₀ := ha.2
        have h1 : a ∈ mkA₀ C := by rw [← hA₀_eq]; exact haA
        let μ := Classical.choose h1
        let c := Classical.choose (Classical.choose_spec h1)
        have hc : c ∈ C μ ∧ a = c * g + r μ := Classical.choose_spec (Classical.choose_spec h1)
        have hphi : phi a = c * h + μ.val := by simp [phi, haA, μ, c]
        rw [hphi]
        have hcx : c ≤ x := by
          have hle : c * g ≤ x * g := by omega
          exact Nat.le_of_mul_le_mul_right hle hg
        refine ⟨⟨Nat.zero_le _, ?_⟩, ⟨μ, c, hc.1, rfl⟩⟩
        have : c * h ≤ x * h := Nat.mul_le_mul_right h hcx
        have := μ.isLt
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        have ha₁A : a₁ ∈ A₀ := (Finset.mem_filter.mp ha₁).2
        have ha₂A : a₂ ∈ A₀ := (Finset.mem_filter.mp ha₂).2
        have h1 : a₁ ∈ mkA₀ C := by rw [← hA₀_eq]; exact ha₁A
        have h2 : a₂ ∈ mkA₀ C := by rw [← hA₀_eq]; exact ha₂A
        let μ₁ := Classical.choose h1
        let c₁ := Classical.choose (Classical.choose_spec h1)
        have hc₁ : c₁ ∈ C μ₁ ∧ a₁ = c₁ * g + r μ₁ := Classical.choose_spec (Classical.choose_spec h1)
        let μ₂ := Classical.choose h2
        let c₂ := Classical.choose (Classical.choose_spec h2)
        have hc₂ : c₂ ∈ C μ₂ ∧ a₂ = c₂ * g + r μ₂ := Classical.choose_spec (Classical.choose_spec h2)
        have hp1 : phi a₁ = c₁ * h + μ₁.val := by simp [phi, ha₁A, μ₁, c₁]
        have hp2 : phi a₂ = c₂ * h + μ₂.val := by simp [phi, ha₂A, μ₂, c₂]
        rw [hp1, hp2] at heq
        have hμ_val : μ₁.val = μ₂.val := by
          have hmod1 : (c₁ * h + μ₁.val) % h = μ₁.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ₁.isLt]
          have hmod2 : (c₂ * h + μ₂.val) % h = μ₂.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ₂.isLt]
          rw [← hmod1, ← hmod2, heq]
        have hμ : μ₁ = μ₂ := Fin.ext hμ_val
        have hc_eq : c₁ = c₂ := by
          have : c₁ * h = c₂ * h := by omega
          exact Nat.eq_of_mul_eq_mul_right hh_pos this
        rw [hc₁.2, hc₂.2, hμ, hc_eq]
    have hB0_tail : finCnt B₀ 0 (x * h + h - 1) ≤ finCnt B₀ 0 (x * h) + h := by
      have hsub := finCnt_sub_le B₀ (x * h + h - 1) (h - 1)
      have h1 : x * h + h - 1 - (h - 1) = x * h := by omega
      rw [h1] at hsub
      omega
    have hAs_Bs : ∀ i : Fin n, finCnt (As i) 0 (x * g) ≤ finCnt (Bs i) 0 (x * h) := by
      intro i
      unfold finCnt
      refine Finset.card_le_card_of_injOn (fun a => (a / g) * h) ?_ ?_
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ha ⊢
        have haAs : a ∈ mkAs D i := by rw [← hAs_eq]; exact ha.2
        rcases haAs with ⟨d, hd, rfl⟩
        have hdiv : d * g / g = d := Nat.mul_div_cancel d hg
        rw [hdiv]
        have hdx : d ≤ x := Nat.le_of_mul_le_mul_right ha.1.2 hg
        exact ⟨⟨Nat.zero_le _, Nat.mul_le_mul_right h hdx⟩, ⟨d, hd, rfl⟩⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ ∈ mkAs D i := by rw [← hAs_eq]; exact (Finset.mem_filter.mp ha₁).2
        have h2 : a₂ ∈ mkAs D i := by rw [← hAs_eq]; exact (Finset.mem_filter.mp ha₂).2
        rcases h1 with ⟨d₁, _, rfl⟩
        rcases h2 with ⟨d₂, _, rfl⟩
        dsimp only at heq
        rw [Nat.mul_div_cancel d₁ hg, Nat.mul_div_cancel d₂ hg] at heq
        have hd : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hh_pos heq
        rw [hd]
    have hxh_le_N : x * h ≤ N := Nat.div_mul_le_self N h
    have hN_lt : N < x * h + h := by
      have h1 := Nat.div_add_mod N h
      have h2 := Nat.mod_lt N hh_pos
      have h3 : h * (N / h) = x * h := Nat.mul_comm h x
      omega
    have hxg := hC0 (x * g)
    have hsum_le :
        finCnt A₀ 0 (x * g) + ∑ i : Fin n, finCnt (As i) 0 (x * g) ≤
          finCnt B₀ 0 N + ∑ i : Fin n, finCnt (Bs i) 0 N + h := by
      have h1 : finCnt B₀ 0 (x * h) ≤ finCnt B₀ 0 N := finCnt_mono_right B₀ 0 hxh_le_N
      have h2 : ∑ i : Fin n, finCnt (As i) 0 (x * g) ≤ ∑ i : Fin n, finCnt (Bs i) 0 N :=
        Finset.sum_le_sum fun i _ =>
          le_trans (hAs_Bs i) (finCnt_mono_right (Bs i) 0 hxh_le_N)
      omega
    nlinarith
  -- Step 3: Exact correspondence of `Derived` systems between `(B₀, Bs)` and `(A₀, As)`!
  have hcorr : ∀ B₀' Bs', Derived B₀ Bs B₀' Bs' →
      ∃ (C' : Fin h → Set ℕ) (D' : Fin n → Set ℕ),
        B₀' = mkB₀ C' ∧ Bs' = mkBs D' ∧ Derived A₀ As (mkA₀ C') (mkAs D') := by
    intro B₀' Bs' hder
    induction hder with
    | refl =>
      refine ⟨C, D, rfl, rfl, ?_⟩
      rw [← hA₀_eq, ← hAs_eq]
      exact Derived.refl
    | @step B₀' Bs' _ i₀ e he ih =>
      rcases ih with ⟨C', D', hB0', hBs', hderA⟩
      have he' : e ∈ mkB₀ C' := hB0' ▸ he
      rcases he' with ⟨μ₁, c₁, hc₁, rfl⟩
      let C'' : Fin h → Set ℕ := Function.update C' μ₁ (C' μ₁ ∪ {c : ℕ | ∃ d ∈ D' i₀, c = d + c₁})
      let D'' : Fin n → Set ℕ := Function.update D' i₀ (D' i₀ ∩ {d : ℕ | d + c₁ ∈ C' μ₁})
      refine ⟨C'', D'', ?_, ?_, ?_⟩
      · -- `eStepA₀ B₀' Bs' i₀ (c₁ * h + μ₁.val) = mkB₀ C''`
        ext x
        rw [hB0', hBs']
        simp only [eStepA₀, mkB₀, mkBs, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (⟨μ, c, hc, rfl⟩ | ⟨b, ⟨d, hd, rfl⟩, rfl⟩)
          · refine ⟨μ, c, ?_, rfl⟩
            by_cases hμ : μ = μ₁
            · subst hμ; simp [C'', Or.inl hc]
            · simp [C'', hμ, hc]
          · refine ⟨μ₁, d + c₁, ?_, by ring⟩
            simp only [C'', Function.update_self, Set.mem_union, Set.mem_setOf_eq]
            exact Or.inr ⟨d, hd, rfl⟩
        · rintro ⟨μ, c, hc, rfl⟩
          by_cases hμ : μ = μ₁
          · subst hμ
            simp only [C'', Function.update_self, Set.mem_union, Set.mem_setOf_eq] at hc
            rcases hc with hc | ⟨d, hd, rfl⟩
            · exact Or.inl ⟨μ, c, hc, rfl⟩
            · exact Or.inr ⟨d * h, ⟨d, hd, rfl⟩, by ring⟩
          · simp only [C'', Function.update_of_ne hμ] at hc
            exact Or.inl ⟨μ, c, hc, rfl⟩
      · -- `eStepAs B₀' Bs' i₀ (c₁ * h + μ₁.val) = mkBs D''`
        funext i
        ext x
        rw [hB0', hBs']
        by_cases hi : i = i₀
        · subst hi
          simp only [eStepAs, mkBs, D'', Function.update_self, Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨d, hd, rfl⟩, hmem⟩
            refine ⟨d, ⟨hd, ?_⟩, rfl⟩
            rcases hmem with ⟨μ, c, hc, heq⟩
            have hμ_val : μ₁.val = μ.val := by
              have h1 : (d * h + (c₁ * h + μ₁.val)) % h = μ₁.val := by
                have : d * h + (c₁ * h + μ₁.val) = (d + c₁) * h + μ₁.val := by ring
                rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ₁.isLt]
              have h2 : (c * h + μ.val) % h = μ.val := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ.isLt]
              rw [← h1, ← h2, heq]
            have hμ : μ = μ₁ := Fin.ext hμ_val.symm
            subst hμ
            have hceq : c = d + c₁ := by
              have : c * h = (d + c₁) * h := by linarith
              exact Nat.eq_of_mul_eq_mul_right hh_pos this
            rwa [← hceq]
          · rintro ⟨d, ⟨hd, hdc⟩, rfl⟩
            exact ⟨⟨d, hd, rfl⟩, ⟨μ₁, d + c₁, hdc, by ring⟩⟩
        · simp [eStepAs, mkBs, D'', hi]
      · -- `Derived A₀ As (mkA₀ C'') (mkAs D'')` via `e_A = c₁ * g + r μ₁ ∈ mkA₀ C'`
        have heA : c₁ * g + r μ₁ ∈ mkA₀ C' := ⟨μ₁, c₁, hc₁, rfl⟩
        have hstep := Derived.step hderA i₀ heA
        have hA0_eq' : eStepA₀ (mkA₀ C') (mkAs D') i₀ (c₁ * g + r μ₁) = mkA₀ C'' := by
          ext x
          simp only [eStepA₀, mkA₀, mkAs, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (⟨μ, c, hc, rfl⟩ | ⟨b, ⟨d, hd, rfl⟩, rfl⟩)
            · refine ⟨μ, c, ?_, rfl⟩
              by_cases hμ : μ = μ₁
              · subst hμ; simp [C'', Or.inl hc]
              · simp [C'', hμ, hc]
            · refine ⟨μ₁, d + c₁, ?_, by ring⟩
              simp only [C'', Function.update_self, Set.mem_union, Set.mem_setOf_eq]
              exact Or.inr ⟨d, hd, rfl⟩
          · rintro ⟨μ, c, hc, rfl⟩
            by_cases hμ : μ = μ₁
            · subst hμ
              simp only [C'', Function.update_self, Set.mem_union, Set.mem_setOf_eq] at hc
              rcases hc with hc | ⟨d, hd, rfl⟩
              · exact Or.inl ⟨μ, c, hc, rfl⟩
              · exact Or.inr ⟨d * g, ⟨d, hd, rfl⟩, by ring⟩
            · simp only [C'', Function.update_of_ne hμ] at hc
              exact Or.inl ⟨μ, c, hc, rfl⟩
        have hAs_eq' : eStepAs (mkA₀ C') (mkAs D') i₀ (c₁ * g + r μ₁) = mkAs D'' := by
          funext i
          ext x
          by_cases hi : i = i₀
          · subst hi
            simp only [eStepAs, mkAs, D'', Function.update_self, Set.mem_inter_iff, Set.mem_setOf_eq]
            constructor
            · rintro ⟨⟨d, hd, rfl⟩, hmem⟩
              refine ⟨d, ⟨hd, ?_⟩, rfl⟩
              rcases hmem with ⟨μ, c, hc, heq⟩
              have hmod : r μ₁ % g = r μ % g := by
                have h1 : (d * g + (c₁ * g + r μ₁)) % g = r μ₁ % g := by
                  have : d * g + (c₁ * g + r μ₁) = (d + c₁) * g + r μ₁ := by ring
                  rw [this, Nat.mul_add_mod_self_right]
                have h2 : (c * g + r μ) % g = r μ % g := Nat.mul_add_mod_self_right _ _ _
                rw [← h1, ← h2, heq]
              have hμ : μ = μ₁ := (hr_mod_inj μ₁ μ hmod).symm
              subst hμ
              have hceq : c = d + c₁ := by
                have : c * g = (d + c₁) * g := by linarith
                exact Nat.eq_of_mul_eq_mul_right hg this
              rwa [← hceq]
            · rintro ⟨d, ⟨hd, hdc⟩, rfl⟩
              exact ⟨⟨d, hd, rfl⟩, ⟨μ₁, d + c₁, hdc, by ring⟩⟩
          · simp [eStepAs, mkAs, D'', hi]
        rwa [hA0_eq', hAs_eq'] at hstep
  -- Step 4: Deduce `setGcd (unionAs Bs') = h` for every `(B₀', Bs')` derived from `(B₀, Bs)`
  have hh_inv : ∀ B₀' Bs', Derived B₀ Bs B₀' Bs' → setGcd (unionAs Bs') = h := by
    intro B₀' Bs' hder'
    rcases hcorr B₀' Bs' hder' with ⟨C', D', _, hBs', hderA⟩
    have hposA := (jointDens_pos_and_minDiff_le hn hq hqp
      (hderA.zero_mem_As h0As) (hderA.hasJointDens hd)).1
    have hU_A : unionAs (mkAs D') = {x : ℕ | ∃ d ∈ unionAs D', x = d * g} := by
      ext x
      simp only [unionAs, mkAs, Set.mem_setOf_eq]
      exact ⟨fun ⟨i, d, hd, hx⟩ => ⟨d, ⟨i, hd⟩, hx⟩, fun ⟨d, ⟨i, hd⟩, hx⟩ => ⟨i, d, hd, hx⟩⟩
    have hU_B : unionAs (mkBs D') = {x : ℕ | ∃ d ∈ unionAs D', x = d * h} := by
      ext x
      simp only [unionAs, mkBs, Set.mem_setOf_eq]
      exact ⟨fun ⟨i, d, hd, hx⟩ => ⟨d, ⟨i, hd⟩, hx⟩, fun ⟨d, ⟨i, hd⟩, hx⟩ => ⟨i, d, hd, hx⟩⟩
    have hposD : ∃ d ∈ unionAs D', 0 < d := by
      rcases hposA with ⟨x, hx, hxpos⟩
      rw [hU_A] at hx
      rcases hx with ⟨d, hd, rfl⟩
      exact ⟨d, hd, Nat.pos_of_mul_pos_right hxpos⟩
    have hg_eq : setGcd (unionAs D') * g = g := by
      rw [← setGcd_mul hg hposD, ← hU_A, hg_inv _ _ hderA]
    have hD1 : setGcd (unionAs D') = 1 := by
      have : setGcd (unionAs D') * g = 1 * g := by simpa using hg_eq
      exact Nat.eq_of_mul_eq_mul_right hg this
    rw [hBs', hU_B, setGcd_mul hh_pos hposD, hD1, one_mul]
  -- Step 5: Apply Theorem VI to `(B₀, Bs)` and transfer back to `(A₀, As)`!
  rcases theorem_VI hn hq' hqp' hh_pos h0Bs hB₀_init hdB hh_inv with ⟨M₀, hM₀⟩
  let μ₀ : Fin h := ⟨0, hh_pos⟩
  refine ⟨M₀ * g + r μ₀, r μ₀ % g, Nat.mod_lt _ hg, fun m hm hmod => ?_⟩
  have hle : r μ₀ ≤ m := by omega
  have hdvd : g ∣ (m - r μ₀) := by
    have h1 := Nat.div_add_mod m g
    have h2 := Nat.div_add_mod (r μ₀) g
    refine ⟨m / g - r μ₀ / g, ?_⟩
    have hdiv : r μ₀ / g ≤ m / g := Nat.div_le_div_right hle
    calc
      m - r μ₀ = (g * (m / g) + m % g) - (g * (r μ₀ / g) + r μ₀ % g) := by omega
      _ = g * (m / g) - g * (r μ₀ / g) := by omega
      _ = g * (m / g - r μ₀ / g) := (Nat.mul_sub_left_distrib g _ _).symm
  rcases hdvd with ⟨q₀, hq₀⟩
  rw [Nat.mul_comm] at hq₀
  have hq₀_ge : M₀ ≤ q₀ := by
    have : M₀ * g ≤ q₀ * g := by omega
    exact Nat.le_of_mul_le_mul_right this hg
  have hmemB : q₀ * h + μ₀.val ∈ sysSum B₀ Bs := by
    apply hM₀
    have : M₀ ≤ q₀ * h := le_trans hq₀_ge (Nat.le_mul_of_pos_right q₀ hh_pos)
    omega
  rcases hmemB with ⟨b₀, ⟨μ, c₀, hc₀, rfl⟩, fb, hfb, hsumB⟩
  -- Each `fb i = d i * h` for some `d i ∈ D i`
  have hd_ex : ∀ i : Fin n, ∃ d ∈ D i, fb i = d * h := hfb
  let df : Fin n → ℕ := fun i => Classical.choose (hd_ex i)
  have hdf_mem : ∀ i, df i ∈ D i := fun i => (Classical.choose_spec (hd_ex i)).1
  have hdf_eq : ∀ i, fb i = df i * h := fun i => (Classical.choose_spec (hd_ex i)).2
  have hsum_fb : ∑ i : Fin n, fb i = (∑ i : Fin n, df i) * h := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hdf_eq i
  rw [hsum_fb] at hsumB
  have hμ_val : μ₀.val = μ.val := by
    have h1 : (q₀ * h + μ₀.val) % h = μ₀.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ₀.isLt]
    have h2 : (c₀ * h + μ.val + (∑ i : Fin n, df i) * h) % h = μ.val := by
      have : c₀ * h + μ.val + (∑ i : Fin n, df i) * h = (c₀ + ∑ i : Fin n, df i) * h + μ.val := by
        ring
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt μ.isLt]
    rw [← h1, ← h2, hsumB]
  have hμ_eq : μ = μ₀ := Fin.ext hμ_val.symm
  subst hμ_eq
  have hq0_eq : q₀ = c₀ + ∑ i : Fin n, df i := by
    have : q₀ * h = (c₀ + ∑ i : Fin n, df i) * h := by linarith
    exact Nat.eq_of_mul_eq_mul_right hh_pos this
  refine ⟨c₀ * g + r μ₀, hc₀, fun i => df i * g, fun i => hdf_mem i, ?_⟩
  have hsum_df : ∑ i : Fin n, df i * g = (∑ i : Fin n, df i) * g := (Finset.sum_mul _ _ _).symm
  rw [hsum_df]
  have : m = q₀ * g + r μ₀ := by omega
  rw [this, hq0_eq]
  ring

end InfiniteKneser

open InfiniteKneser

/-- Kneser's Addition Theorem in `ℕ` (special case `γ ≥ 3 > 1` with `0 ∈ X_i`):
If `Xs` is a list of infinite subsets of `ℕ`, each containing `0`, such that for all
sufficiently large `N`, `∑ X ∈ Xs, |X ∩ [0, N]| ≥ 3 * N`, then `listSumset Xs` contains
an infinite arithmetic progression `{n | N₀ ≤ n ∧ n % g = a}` for some `g > 0`, `a < g`. -/
theorem kneser_infinite_ap
    (Xs : List (Set ℕ))
    (h0 : ∀ X ∈ Xs, (0 : ℕ) ∈ X)
    (hinf : ∀ X ∈ Xs, X.Infinite)
    (hdens : ∃ N₁ : ℕ, ∀ N ≥ N₁,
      3 * N ≤ (Xs.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum) :
    ∃ g N₀ a : ℕ, 0 < g ∧ a < g ∧
      ∀ n ≥ N₀, n % g = a → n ∈ listSumset Xs := by
  classical
  have _ := hinf
  rcases hdens with ⟨N₁, hN₁⟩
  -- First check `Xs.length ≥ 3`, so `Xs = A₀ :: tail` with `tail.length ≥ 1`.
  have hlen_ge : 3 ≤ Xs.length := by
    by_contra hlt
    set N := max N₁ 3
    have h1 := hN₁ N (le_max_left _ _)
    have h2 : (Xs.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum ≤ Xs.length * (N + 1) := by
      have haux : ∀ L : List (Set ℕ),
          (L.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum ≤ L.length * (N + 1) := by
        intro L
        induction L with
        | nil => simp
        | cons X L' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hX : Set.ncard (X ∩ Set.Icc 0 N) ≤ N + 1 := by
            rw [ncard_Icc_eq_finCnt]; exact finCnt_zero_le X N
          nlinarith
      exact haux Xs
    have hN3 : 3 ≤ N := le_max_right _ _
    have hlen2 : Xs.length ≤ 2 := by omega
    nlinarith
  cases Xs with
  | nil => simp at hlen_ge
  | cons A₀ tail =>
    let n : ℕ := tail.length
    have hn : 0 < n := by simp [n] at hlen_ge ⊢; omega
    let As : Fin n → Set ℕ := fun i => tail.get i
    have h0A₀ : 0 ∈ A₀ := h0 A₀ List.mem_cons_self
    have h0As : ∀ i : Fin n, 0 ∈ As i := fun i =>
      h0 (tail.get i) (List.mem_cons_of_mem _ (List.get_mem tail i))
    -- Convert `hdens` into `HasJointDens A₀ As 3 1`
    have hlist_sum : ∀ N : ℕ,
        (tail.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum =
          ∑ i : Fin n, finCnt (As i) 0 N := by
      intro N
      have haux : ∀ L : List (Set ℕ),
          (L.map fun X => Set.ncard (X ∩ Set.Icc 0 N)).sum =
            ∑ i : Fin L.length, finCnt (L.get i) 0 N := by
        intro L
        induction L with
        | nil => simp
        | cons X L' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
          rw [ncard_Icc_eq_finCnt, ih]
          rfl
      exact haux tail
    have hd : HasJointDens A₀ As 3 1 := by
      refine ⟨3 * N₁, fun N => ?_⟩
      by_cases hN : N₁ ≤ N
      · have h1 := hN₁ N hN
        simp only [List.map_cons, List.sum_cons] at h1
        rw [ncard_Icc_eq_finCnt, hlist_sum N] at h1
        omega
      · omega
    -- Maximize `setGcd (unionAs As')` over all derived systems `(A₀', As')` (bounded by `n`)
    have hgbdd : ∀ A₀' As', Derived A₀ As A₀' As' →
        (∃ u ∈ unionAs As', 0 < u) ∧ setGcd (unionAs As') ≤ n := by
      intro A₀' As' hder
      rcases jointDens_pos_and_minDiff_le hn (by omega : 0 < 1) (by omega : 1 < 3)
        (hder.zero_mem_As h0As) (hder.hasJointDens hd) with ⟨hpos, hle, hmul⟩
      exact ⟨hpos, by omega⟩
    let gSet : Finset ℕ := (Finset.range (n + 1)).filter
      (fun m => ∃ A₀' As', Derived A₀ As A₀' As' ∧ setGcd (unionAs As') = m)
    have hgSet_ne : gSet.Nonempty := by
      refine ⟨setGcd (unionAs As), ?_⟩
      simp only [gSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := (hgbdd A₀ As Derived.refl).2; omega, A₀, As, Derived.refl, rfl⟩
    set g : ℕ := gSet.max' hgSet_ne
    have hg_mem := Finset.mem_filter.mp (Finset.max'_mem gSet hgSet_ne)
    rcases hg_mem.2 with ⟨A₀', As', hder', hg_eq⟩
    change setGcd (unionAs As') = g at hg_eq
    have hg_pos : 0 < g := by
      rw [← hg_eq]
      exact setGcd_pos (hgbdd A₀' As' hder').1
    have hg_inv : ∀ A₀'' As'', Derived A₀' As' A₀'' As'' → setGcd (unionAs As'') = g := by
      intro A₀'' As'' hder''
      have htot := hder'.trans hder''
      have hpos'' := (hgbdd A₀'' As'' htot).1
      have hsub : unionAs As'' ⊆ unionAs As' := by
        rintro x ⟨i, hx⟩; exact ⟨i, hder''.mono.2 i hx⟩
      have hdvd : setGcd (unionAs As') ∣ setGcd (unionAs As'') :=
        setGcd_dvd_of_subset hsub hpos''
      have hge : g ≤ setGcd (unionAs As'') := by
        rw [← hg_eq]
        exact Nat.le_of_dvd (setGcd_pos hpos'') hdvd
      have hle : setGcd (unionAs As'') ≤ g := by
        apply Finset.le_max' gSet
        simp only [gSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := (hgbdd A₀'' As'' htot).2; omega, A₀'', As'', htot, rfl⟩
      exact le_antisymm hle hge
    -- Apply Statement V to `(A₀', As')`!
    rcases theorem_V hn (by omega : 0 < 1) (by omega : 1 < 3) hg_pos
      (hder'.mono.1 h0A₀) (hder'.zero_mem_As h0As) (hder'.hasJointDens hd) hg_inv with
      ⟨N₀, a, ha, hAP⟩
    refine ⟨g, N₀, a, hg_pos, ha, fun m hm hmod => ?_⟩
    rw [listSumset_cons_eq_sysSum]
    exact hder'.sum_subset (hAP m hm hmod)

end Erdos338
