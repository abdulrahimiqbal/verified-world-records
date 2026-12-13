import Erdos338.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem #338 — Record Lower Bounds (`f(3) ≥ 7` and `f(4) ≥ 16`)

This file formally proves two new world-record lower bounds for the maximum restricted order
of an asymptotic basis of given ordinary order:
1. `record_f3_ge_7`: For `A3 = {3, 10} ∪ {12*q | q ≥ 1} ∪ {12*q + 1 | q ≥ 1}`,
   `HasOrder A3 3 ∧ ¬ HasOrder A3 2 ∧ HasRestrictedOrder A3 7 ∧ ¬ HasRestrictedOrder A3 6`,
   and `basisOrder A3 = 3 ∧ restrictedOrder A3 = 7`.
2. `record_f4_ge_16`: For `A4 = {3, 10, 28} ∪ {30*q | q ≥ 1} ∪ {30*q + 1 | q ≥ 1}`,
   `HasOrder A4 4 ∧ ¬ HasOrder A4 3 ∧ HasRestrictedOrder A4 16 ∧ ¬ HasRestrictedOrder A4 15`,
   and `basisOrder A4 = 4 ∧ restrictedOrder A4 = 16`.
-/

namespace Erdos338

open scoped BigOperators
open Filter

/-! ### General Helpers -/

lemma hasOrder_mono {A : Set ℕ} {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) (hA : HasOrder A h₁) :
    HasOrder A h₂ := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, hSA, le_trans hScard h, hSsum⟩

lemma hasRestrictedOrder_mono {A : Set ℕ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (hA : HasRestrictedOrder A t₁) :
    HasRestrictedOrder A t₂ := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, hSA, le_trans hScard h, hSsum⟩

lemma basisOrder_eq_of_exact {A : Set ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hpos : HasOrder A h) (hneg : ¬ HasOrder A (h - 1)) :
    basisOrder A = (h : ℕ∞) := by
  unfold basisOrder
  apply le_antisymm
  · exact iInf₂_le h hpos
  · refine le_iInf₂ fun h' hh' => ?_
    by_contra hlt
    have hlt' : h' < h := by
      have : ¬ (h : ℕ∞) ≤ (h' : ℕ∞) := hlt
      exact_mod_cast lt_of_not_ge this
    exact hneg (hasOrder_mono (by omega) hh')

lemma restrictedOrder_eq_of_exact {A : Set ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hpos : HasRestrictedOrder A t) (hneg : ¬ HasRestrictedOrder A (t - 1)) :
    restrictedOrder A = (t : ℕ∞) := by
  unfold restrictedOrder
  apply le_antisymm
  · exact iInf₂_le t hpos
  · refine le_iInf₂ fun t' ht' => ?_
    by_contra hlt
    have hlt' : t' < t := by
      have : ¬ (t : ℕ∞) ≤ (t' : ℕ∞) := hlt
      exact_mod_cast lt_of_not_ge this
    exact hneg (hasRestrictedOrder_mono (by omega) ht')

/-- Sum of `1 + 2 + ... + n` satisfies `(∑ i ∈ Icc 1 n, i) * 2 = n * (n + 1)`. -/
private lemma sum_Icc_one (n : ℕ) : (∑ i ∈ Finset.Icc 1 n, i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [h1, Finset.sum_insert hnot, add_mul, ih]
    ring

/-- For `M ≥ 2`, `c ≥ 1`, and `k > c * c`, there exists a finset `T` of `c` distinct integers
of the form `M * q + 1` (`q ≥ 1`) whose sum is `M * k + c`. -/
private lemma exists_tail_ones (M c k : ℕ) (hM : 2 ≤ M) (hc : 1 ≤ c) (hk : c * c < k) :
    ∃ T : Finset ℕ,
      (∀ x ∈ T, ∃ q ≥ 1, x = M * q + 1) ∧
      T.card = c ∧
      ∑ x ∈ T, x = M * k + c := by
  let s : ℕ := ∑ i ∈ Finset.Icc 1 (c - 1), i
  have hs2 : s * 2 = (c - 1) * c := by
    have := sum_Icc_one (c - 1)
    have hsub : c - 1 + 1 = c := by omega
    rw [hsub] at this
    exact this
  have hs_le : s ≤ c * c := by
    have h1 : (c - 1) * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
    omega
  let lastq : ℕ := k - s
  have hlastq_gt : c - 1 < lastq := by
    have h2 : s + (c - 1) < k := by
      have h3 : (c - 1) * c + 2 * (c - 1) ≤ 2 * (c * c) := by
        cases c with
        | zero => omega
        | succ d =>
          have hd : d + 1 - 1 = d := by omega
          rw [hd]
          nlinarith
      omega
    omega
  have hlastq_ge1 : 1 ≤ lastq := by omega
  have hinj : Function.Injective (fun i : ℕ => M * i + 1) := by
    intro i j heq
    dsimp at heq
    have hmul : M * i = M * j := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  let head : Finset ℕ := (Finset.Icc 1 (c - 1)).image (fun i => M * i + 1)
  let tail : ℕ := M * lastq + 1
  have hnotmem : tail ∉ head := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    rw [Finset.mem_Icc] at hi
    dsimp [tail] at heq
    have : M * i = M * lastq := by omega
    have hiq : i = lastq := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  refine ⟨insert tail head, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨lastq, hlastq_ge1, rfl⟩
    · rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
      exact ⟨i, (Finset.mem_Icc.mp hi).1, rfl⟩
  · rw [Finset.card_insert_of_notMem hnotmem]
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  · rw [Finset.sum_insert hnotmem]
    rw [Finset.sum_image (fun i _ j _ h => hinj h), Finset.sum_add_distrib, ← Finset.mul_sum]
    have hones : ∑ _i ∈ Finset.Icc 1 (c - 1), (1 : ℕ) = c - 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    rw [hones]
    change (M * lastq + 1) + (M * s + (c - 1)) = M * k + c
    have hadd : lastq + s = k := Nat.sub_add_cancel (by omega)
    calc (M * lastq + 1) + (M * s + (c - 1))
        = M * (lastq + s) + (1 + (c - 1)) := by ring
      _ = M * k + c := by rw [hadd]; omega

/-- Modular congruence for a finset sum: `(∑ x ∈ S, x) % M = (∑ x ∈ S, x % M) % M`. -/
private lemma sum_mod_eq_sum_mod (S : Finset ℕ) (M : ℕ) :
    (∑ x ∈ S, x) % M = (∑ x ∈ S, x % M) % M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih, Nat.add_mod_mod]

/-- Decompose a multiset of cardinality `≤ 2` into explicit cases. -/
private lemma multiset_card_le_two {α : Type*} {S : Multiset α} (h : S.card ≤ 2) :
    S = 0 ∨ (∃ a, S = {a}) ∨ (∃ a b, S = {a, b}) := by
  induction S using Multiset.induction_on with
  | empty => left; rfl
  | cons x s _ =>
    rw [Multiset.card_cons] at h
    induction s using Multiset.induction_on with
    | empty => right; left; exact ⟨x, rfl⟩
    | cons y t _ =>
      rw [Multiset.card_cons] at h
      have ht : t = 0 := Multiset.card_eq_zero.mp (by omega)
      subst ht
      right; right; exact ⟨x, y, rfl⟩

/-- Decompose a multiset of cardinality `≤ 3` into explicit cases. -/
private lemma multiset_card_le_three {α : Type*} {S : Multiset α} (h : S.card ≤ 3) :
    S = 0 ∨ (∃ a, S = {a}) ∨ (∃ a b, S = {a, b}) ∨ (∃ a b c, S = {a, b, c}) := by
  induction S using Multiset.induction_on with
  | empty => left; rfl
  | cons x s _ =>
    rw [Multiset.card_cons] at h
    rcases multiset_card_le_two (by omega : s.card ≤ 2) with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · right; left; exact ⟨x, rfl⟩
    · right; right; left; exact ⟨x, a, rfl⟩
    · right; right; right; exact ⟨x, a, b, rfl⟩

private lemma disjoint_inter_sdiff (S E : Finset ℕ) : Disjoint (S ∩ E) (S \ E) :=
  Finset.disjoint_left.mpr (fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)

private lemma inter_union_sdiff_eq (S E : Finset ℕ) : (S ∩ E) ∪ (S \ E) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases h : x ∈ E <;> simp [h]

/-! ### Record 1: `f(3) ≥ 7` via `A3` -/

/-- Record basis of order `3` and restricted order `7`:
`A3 = {3, 10} ∪ {12*q | q ≥ 1} ∪ {12*q + 1 | q ≥ 1}`. -/
def A3 : Set ℕ :=
  ({3, 10} : Set ℕ) ∪ {n : ℕ | ∃ q ≥ 1, n = 12 * q} ∪ {n : ℕ | ∃ q ≥ 1, n = 12 * q + 1}

private lemma mem_A3_of_mul12 {q : ℕ} (hq : 1 ≤ q) : 12 * q ∈ A3 :=
  Or.inl (Or.inr ⟨q, hq, rfl⟩)

private lemma mem_A3_of_mul12_add1 {q : ℕ} (hq : 1 ≤ q) : 12 * q + 1 ∈ A3 :=
  Or.inr ⟨q, hq, rfl⟩

private lemma three_mem_A3 : (3 : ℕ) ∈ A3 := Or.inl (Or.inl (Or.inl rfl))
private lemma ten_mem_A3 : (10 : ℕ) ∈ A3 := Or.inl (Or.inl (Or.inr rfl))

private lemma A3_mod12 {x : ℕ} (hx : x ∈ A3) :
    x % 12 = 0 ∨ x % 12 = 1 ∨ x % 12 = 3 ∨ x % 12 = 10 := by
  rcases hx with (h | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
  · rcases h with rfl | rfl <;> omega
  · omega
  · omega

private lemma A3_tail_mod12 {x : ℕ} (hx : x ∈ A3) (h3 : x ≠ 3) (h10 : x ≠ 10) :
    x % 12 ≤ 1 := by
  rcases hx with (h | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
  · rcases h with rfl | rfl
    · exact absurd rfl h3
    · exact absurd rfl h10
  · omega
  · omega

lemma hasOrder_A3_three : HasOrder A3 3 := by
  rw [HasOrder, Filter.eventually_atTop]
  refine ⟨48, fun m hm => ?_⟩
  set k := m / 12
  set r := m % 12
  have hk : 4 ≤ k := by omega
  have hmr : 12 * k + r = m := Nat.div_add_mod m 12
  have hrlt : r < 12 := Nat.mod_lt m (by omega)
  by_cases h0 : r = 0
  · exact ⟨{12 * k}, by intro x hx; simp at hx; subst hx; exact mem_A3_of_mul12 (by omega),
      by simp, by simp; omega⟩
  by_cases h1 : r = 1
  · exact ⟨{12 * k + 1}, by intro x hx; simp at hx; subst hx; exact mem_A3_of_mul12_add1 (by omega),
      by simp, by simp; omega⟩
  by_cases h2 : r = 2
  · refine ⟨{13, 12 * (k - 1) + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact mem_A3_of_mul12_add1 (q := 1) (by omega)
    · exact mem_A3_of_mul12_add1 (by omega)
  by_cases h3 : r = 3
  · refine ⟨{3, 12 * k}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact three_mem_A3
    · exact mem_A3_of_mul12 (by omega)
  by_cases h4 : r = 4
  · refine ⟨{3, 12 * k + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact three_mem_A3
    · exact mem_A3_of_mul12_add1 (by omega)
  by_cases h5 : r = 5
  · refine ⟨{3, 13, 12 * (k - 1) + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
    · exact three_mem_A3
    · exact mem_A3_of_mul12_add1 (q := 1) (by omega)
    · exact mem_A3_of_mul12_add1 (by omega)
  by_cases h6 : r = 6
  · refine ⟨{3, 3, 12 * k}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact three_mem_A3
    · exact mem_A3_of_mul12 (by omega)
  by_cases h7 : r = 7
  · refine ⟨{3, 3, 12 * k + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact three_mem_A3
    · exact mem_A3_of_mul12_add1 (by omega)
  by_cases h8 : r = 8
  · refine ⟨{10, 10, 12 * (k - 1)}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ten_mem_A3
    · exact mem_A3_of_mul12 (by omega)
  by_cases h9 : r = 9
  · refine ⟨{10, 10, 12 * (k - 1) + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ten_mem_A3
    · exact mem_A3_of_mul12_add1 (by omega)
  by_cases h10 : r = 10
  · refine ⟨{10, 12 * k}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ten_mem_A3
    · exact mem_A3_of_mul12 (by omega)
  · have h11 : r = 11 := by omega
    refine ⟨{10, 12 * k + 1}, ?_, by simp, by simp; omega⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ten_mem_A3
    · exact mem_A3_of_mul12_add1 (by omega)

lemma not_hasOrder_A3_two : ¬ HasOrder A3 2 := by
  intro h
  rw [HasOrder, Filter.eventually_atTop] at h
  rcases h with ⟨N, hN⟩
  let m := 12 * (N + 1) + 5
  rcases hN m (by omega) with ⟨S, hSA, hScard, hSsum⟩
  have hmod : S.sum % 12 = 5 := by omega
  rcases multiset_card_le_two hScard with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simp at hmod
  · have ha := A3_mod12 (hSA a (by simp))
    simp at hmod
    omega
  · have ha := A3_mod12 (hSA a (by simp))
    have hb := A3_mod12 (hSA b (by simp))
    simp at hmod
    omega

lemma hasRestrictedOrder_A3_seven : HasRestrictedOrder A3 7 := by
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨600, fun m hm => ?_⟩
  set k := m / 12
  set r := m % 12
  have hk : 50 ≤ k := by omega
  have hmr : 12 * k + r = m := Nat.div_add_mod m 12
  have hrlt : r < 12 := Nat.mod_lt m (by omega)
  by_cases h0 : r = 0
  · refine ⟨{12 * k}, by intro x hx; simp at hx; subst hx; exact mem_A3_of_mul12 (by omega),
      by simp, by simp; omega⟩
  by_cases h12 : r = 1 ∨ r = 2
  · have hsq : r * r < k := by
      have : r * r ≤ 4 := Nat.mul_le_mul (by omega : r ≤ 2) (by omega : r ≤ 2)
      omega
    rcases exists_tail_ones 12 r k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    refine ⟨T, ?_, by omega, by omega⟩
    intro x hx
    rcases hT x hx with ⟨q, hq, rfl⟩
    exact mem_A3_of_mul12_add1 hq
  by_cases h3 : r = 3
  · refine ⟨{3, 12 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact three_mem_A3
      · exact mem_A3_of_mul12 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega
  by_cases h49 : 4 ≤ r ∧ r ≤ 9
  · have hsq : (r - 3) * (r - 3) < k := by
      have hle : r - 3 ≤ 6 := by omega
      have : (r - 3) * (r - 3) ≤ 36 := Nat.mul_le_mul hle hle
      omega
    rcases exists_tail_ones 12 (r - 3) k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    have h3not : (3 : ℕ) ∉ T := by
      intro hmem
      rcases hT 3 hmem with ⟨q, hq, heq⟩
      omega
    refine ⟨insert 3 T, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact three_mem_A3
      · rcases hT x hx' with ⟨q, hq, rfl⟩
        exact mem_A3_of_mul12_add1 hq
    · rw [Finset.card_insert_of_notMem h3not, hTc]; omega
    · rw [Finset.sum_insert h3not, hTs]; omega
  by_cases h10 : r = 10
  · refine ⟨{10, 12 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact ten_mem_A3
      · exact mem_A3_of_mul12 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega
  · have h11 : r = 11 := by omega
    refine ⟨{10, 12 * k + 1}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact ten_mem_A3
      · exact mem_A3_of_mul12_add1 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega

lemma not_hasRestrictedOrder_A3_six : ¬ HasRestrictedOrder A3 6 := by
  intro h
  rw [HasRestrictedOrder, Filter.eventually_atTop] at h
  rcases h with ⟨N, hN⟩
  let m := 12 * (N + 1) + 9
  rcases hN m (by omega) with ⟨S, hSA, hScard, hSsum⟩
  let E : Finset ℕ := {3, 10}
  let SE : Finset ℕ := S ∩ E
  let ST : Finset ℕ := S \ E
  have hdisj : Disjoint SE ST := disjoint_inter_sdiff S E
  have hunion : SE ∪ ST = S := inter_union_sdiff_eq S E
  have hcard_eq : SE.card + ST.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_eq : (∑ x ∈ SE, x) + (∑ x ∈ ST, x) = m := by
    rw [← Finset.sum_union hdisj, hunion, hSsum]
  let t : ℕ := ∑ x ∈ ST, x % 12
  have ht_le : t ≤ ST.card := by
    calc t = ∑ x ∈ ST, x % 12 := rfl
      _ ≤ ∑ _x ∈ ST, 1 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [Finset.mem_sdiff] at hx
          have hxE : x ≠ 3 ∧ x ≠ 10 := by
            have := hx.2
            simp [E] at this
            exact this
          exact A3_tail_mod12 (hSA x hx.1) hxE.1 hxE.2
      _ = ST.card := by simp
  have hmod_eq : ((∑ x ∈ SE, x) + t) % 12 = 9 := by
    have h1 : ((∑ x ∈ SE, x) + (∑ x ∈ ST, x)) % 12 = 9 := by
      rw [hsum_eq]; dsimp [m]; omega
    rw [Nat.add_mod, sum_mod_eq_sum_mod ST 12, ← Nat.add_mod] at h1
    exact h1
  have hfilt : SE = E.filter (· ∈ S) := by
    ext x; simp [SE, and_comm]
  have hSE_card : SE.card = (if (3 : ℕ) ∈ S then 1 else 0) + (if (10 : ℕ) ∈ S then 1 else 0) := by
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp [E]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hSE_sum : ∑ x ∈ SE, x = (if (3 : ℕ) ∈ S then 3 else 0) + (if (10 : ℕ) ∈ S then 10 else 0) := by
    rw [hfilt, Finset.sum_filter]
    dsimp [E]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hSE_card] at hcard_eq
  rw [hSE_sum] at hmod_eq
  split_ifs at hcard_eq hmod_eq <;> omega

/-- **Bonus Theorem 3 (`f(3) ≥ 7`):** `A3` has basis order exactly `3` and restricted order exactly `7`. -/
theorem record_f3_ge_7 :
    HasOrder A3 3 ∧ ¬ HasOrder A3 2 ∧ HasRestrictedOrder A3 7 ∧ ¬ HasRestrictedOrder A3 6 ∧
    basisOrder A3 = 3 ∧ restrictedOrder A3 = 7 :=
  ⟨hasOrder_A3_three, not_hasOrder_A3_two, hasRestrictedOrder_A3_seven,
   not_hasRestrictedOrder_A3_six,
   basisOrder_eq_of_exact (h := 3) (by omega) hasOrder_A3_three not_hasOrder_A3_two,
   restrictedOrder_eq_of_exact (t := 7) (by omega) hasRestrictedOrder_A3_seven not_hasRestrictedOrder_A3_six⟩

/-! ### Record 2: `f(4) ≥ 16` via `A4` -/

/-- Record basis of order `4` and restricted order `16`:
`A4 = {3, 10, 28} ∪ {30*q | q ≥ 1} ∪ {30*q + 1 | q ≥ 1}`. -/
def A4 : Set ℕ :=
  ({3, 10, 28} : Set ℕ) ∪ {n : ℕ | ∃ q ≥ 1, n = 30 * q} ∪ {n : ℕ | ∃ q ≥ 1, n = 30 * q + 1}

private lemma mem_A4_of_mul30 {q : ℕ} (hq : 1 ≤ q) : 30 * q ∈ A4 :=
  Or.inl (Or.inr ⟨q, hq, rfl⟩)

private lemma mem_A4_of_mul30_add1 {q : ℕ} (hq : 1 ≤ q) : 30 * q + 1 ∈ A4 :=
  Or.inr ⟨q, hq, rfl⟩

private lemma three_mem_A4 : (3 : ℕ) ∈ A4 := Or.inl (Or.inl (Or.inl rfl))
private lemma ten_mem_A4 : (10 : ℕ) ∈ A4 := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
private lemma twentyeight_mem_A4 : (28 : ℕ) ∈ A4 := Or.inl (Or.inl (Or.inr (Or.inr rfl)))

private lemma A4_mod30 {x : ℕ} (hx : x ∈ A4) :
    x % 30 = 0 ∨ x % 30 = 1 ∨ x % 30 = 3 ∨ x % 30 = 10 ∨ x % 30 = 28 := by
  rcases hx with (h | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
  · rcases h with rfl | rfl | rfl <;> omega
  · omega
  · omega

private lemma A4_tail_mod30 {x : ℕ} (hx : x ∈ A4) (h3 : x ≠ 3) (h10 : x ≠ 10) (h28 : x ≠ 28) :
    x % 30 ≤ 1 := by
  rcases hx with (h | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
  · rcases h with rfl | rfl | rfl
    · exact absurd rfl h3
    · exact absurd rfl h10
    · exact absurd rfl h28
  · omega
  · omega

lemma hasOrder_A4_four : HasOrder A4 4 := by
  rw [HasOrder, Filter.eventually_atTop]
  refine ⟨150, fun m hm => ?_⟩
  set k := m / 30
  set r := m % 30
  have hk : 5 ≤ k := by omega
  have hmr : 30 * k + r = m := Nat.div_add_mod m 30
  have hrlt : r < 30 := Nat.mod_lt m (by omega)
  have h31 : (31 : ℕ) ∈ A4 := mem_A4_of_mul30_add1 (q := 1) (by omega)
  match hr : r with
  | 0 => exact ⟨{30 * k}, by intro x hx; simp at hx; subst hx; exact mem_A4_of_mul30 (by omega),
          by simp, by simp; omega⟩
  | 1 => exact ⟨{30 * k + 1}, by intro x hx; simp at hx; subst hx; exact mem_A4_of_mul30_add1 (by omega),
          by simp, by simp; omega⟩
  | 2 => exact ⟨{31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 3 => exact ⟨{3, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact three_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 4 => exact ⟨{3, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact three_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 5 => exact ⟨{3, 31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 6 => exact ⟨{3, 3, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact three_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 7 => exact ⟨{3, 3, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact three_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 8 => exact ⟨{3, 3, 31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 9 => exact ⟨{3, 3, 3, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact three_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 10 => exact ⟨{10, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ten_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 11 => exact ⟨{10, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ten_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 12 => exact ⟨{10, 31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ten_mem_A4
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 13 => exact ⟨{3, 10, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 14 => exact ⟨{3, 10, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 15 => exact ⟨{3, 10, 31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 16 => exact ⟨{3, 3, 10, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 17 => exact ⟨{3, 3, 10, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 18 => exact ⟨{10, 10, 28, 30 * (k - 1)}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ten_mem_A4
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 19 => exact ⟨{10, 10, 28, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ten_mem_A4
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 20 => exact ⟨{10, 10, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ten_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 21 => exact ⟨{10, 10, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ten_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 22 => exact ⟨{10, 10, 31, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ten_mem_A4
          · exact h31
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 23 => exact ⟨{3, 10, 10, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 24 => exact ⟨{3, 10, 10, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact three_mem_A4
          · exact ten_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 25 => exact ⟨{28, 28, 28, 30 * (k - 2) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 26 => exact ⟨{28, 28, 30 * (k - 1)}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 27 => exact ⟨{28, 28, 30 * (k - 1) + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | 28 => exact ⟨{28, 30 * k}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30 (by omega), by simp, by simp; omega⟩
  | 29 => exact ⟨{28, 30 * k + 1}, by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact twentyeight_mem_A4
          · exact mem_A4_of_mul30_add1 (by omega), by simp, by simp; omega⟩
  | _ + 30 => omega

lemma not_hasOrder_A4_three : ¬ HasOrder A4 3 := by
  intro h
  rw [HasOrder, Filter.eventually_atTop] at h
  rcases h with ⟨N, hN⟩
  let m := 30 * (N + 1) + 17
  rcases hN m (by omega) with ⟨S, hSA, hScard, hSsum⟩
  have hmod : S.sum % 30 = 17 := by omega
  rcases multiset_card_le_three hScard with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩
  · simp at hmod
  · have ha := A4_mod30 (hSA a (by simp))
    simp at hmod
    omega
  · have ha := A4_mod30 (hSA a (by simp))
    have hb := A4_mod30 (hSA b (by simp))
    simp at hmod
    omega
  · have ha := A4_mod30 (hSA a (by simp))
    have hb := A4_mod30 (hSA b (by simp))
    have hc := A4_mod30 (hSA c (by simp))
    simp at hmod
    omega

lemma hasRestrictedOrder_A4_sixteen : HasRestrictedOrder A4 16 := by
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨7500, fun m hm => ?_⟩
  set k := m / 30
  set r := m % 30
  have hk : 250 ≤ k := by omega
  have hmr : 30 * k + r = m := Nat.div_add_mod m 30
  have hrlt : r < 30 := Nat.mod_lt m (by omega)
  by_cases h0 : r = 0
  · refine ⟨{30 * k}, by intro x hx; simp at hx; subst hx; exact mem_A4_of_mul30 (by omega),
      by simp, by simp; omega⟩
  by_cases h12 : r = 1 ∨ r = 2
  · have hsq : r * r < k := by
      have : r * r ≤ 4 := Nat.mul_le_mul (by omega : r ≤ 2) (by omega : r ≤ 2)
      omega
    rcases exists_tail_ones 30 r k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    refine ⟨T, ?_, by omega, by omega⟩
    intro x hx; rcases hT x hx with ⟨q, hq, rfl⟩; exact mem_A4_of_mul30_add1 hq
  by_cases h3 : r = 3
  · refine ⟨{3, 30 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact three_mem_A4
      · exact mem_A4_of_mul30 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega
  by_cases h49 : 4 ≤ r ∧ r ≤ 9
  · have hsq : (r - 3) * (r - 3) < k := by
      have hle : r - 3 ≤ 6 := by omega
      have : (r - 3) * (r - 3) ≤ 36 := Nat.mul_le_mul hle hle
      omega
    rcases exists_tail_ones 30 (r - 3) k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    have h3not : (3 : ℕ) ∉ T := fun hm => by rcases hT 3 hm with ⟨q, hq, heq⟩; omega
    refine ⟨insert 3 T, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact three_mem_A4
      · rcases hT x hx' with ⟨q, hq, rfl⟩; exact mem_A4_of_mul30_add1 hq
    · rw [Finset.card_insert_of_notMem h3not, hTc]; omega
    · rw [Finset.sum_insert h3not, hTs]; omega
  by_cases h10 : r = 10
  · refine ⟨{10, 30 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact ten_mem_A4
      · exact mem_A4_of_mul30 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega
  by_cases h1112 : r = 11 ∨ r = 12
  · have hsq : (r - 10) * (r - 10) < k := by
      have hle : r - 10 ≤ 2 := by omega
      have : (r - 10) * (r - 10) ≤ 4 := Nat.mul_le_mul hle hle
      omega
    rcases exists_tail_ones 30 (r - 10) k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    have h10not : (10 : ℕ) ∉ T := fun hm => by rcases hT 10 hm with ⟨q, hq, heq⟩; omega
    refine ⟨insert 10 T, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ten_mem_A4
      · rcases hT x hx' with ⟨q, hq, rfl⟩; exact mem_A4_of_mul30_add1 hq
    · rw [Finset.card_insert_of_notMem h10not, hTc]; omega
    · rw [Finset.sum_insert h10not, hTs]; omega
  by_cases h13 : r = 13
  · refine ⟨{3, 10, 30 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · exact three_mem_A4
      · exact ten_mem_A4
      · exact mem_A4_of_mul30 (by omega)
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; omega
  by_cases h1427 : 14 ≤ r ∧ r ≤ 27
  · have hsq : (r - 13) * (r - 13) < k := by
      have hle : r - 13 ≤ 14 := by omega
      have : (r - 13) * (r - 13) ≤ 196 := Nat.mul_le_mul hle hle
      omega
    rcases exists_tail_ones 30 (r - 13) k (by omega) (by omega) hsq with ⟨T, hT, hTc, hTs⟩
    have h3not : (3 : ℕ) ∉ T := fun hm => by rcases hT 3 hm with ⟨q, hq, heq⟩; omega
    have h10not : (10 : ℕ) ∉ T := fun hm => by rcases hT 10 hm with ⟨q, hq, heq⟩; omega
    have h3not' : (3 : ℕ) ∉ insert 10 T := by simp [h3not]
    refine ⟨insert 3 (insert 10 T), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact three_mem_A4
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact ten_mem_A4
        · rcases hT x hx2 with ⟨q, hq, rfl⟩; exact mem_A4_of_mul30_add1 hq
    · rw [Finset.card_insert_of_notMem h3not', Finset.card_insert_of_notMem h10not, hTc]; omega
    · rw [Finset.sum_insert h3not', Finset.sum_insert h10not, hTs]; omega
  by_cases h28 : r = 28
  · refine ⟨{28, 30 * k}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact twentyeight_mem_A4
      · exact mem_A4_of_mul30 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega
  · have h29 : r = 29 := by omega
    refine ⟨{28, 30 * k + 1}, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact twentyeight_mem_A4
      · exact mem_A4_of_mul30_add1 (by omega)
    · rw [Finset.card_pair (by omega)]; omega
    · rw [Finset.sum_pair (by omega)]; omega

lemma not_hasRestrictedOrder_A4_fifteen : ¬ HasRestrictedOrder A4 15 := by
  intro h
  rw [HasRestrictedOrder, Filter.eventually_atTop] at h
  rcases h with ⟨N, hN⟩
  let m := 30 * (N + 1) + 27
  rcases hN m (by omega) with ⟨S, hSA, hScard, hSsum⟩
  let E : Finset ℕ := {3, 10, 28}
  let SE : Finset ℕ := S ∩ E
  let ST : Finset ℕ := S \ E
  have hdisj : Disjoint SE ST := disjoint_inter_sdiff S E
  have hunion : SE ∪ ST = S := inter_union_sdiff_eq S E
  have hcard_eq : SE.card + ST.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_eq : (∑ x ∈ SE, x) + (∑ x ∈ ST, x) = m := by
    rw [← Finset.sum_union hdisj, hunion, hSsum]
  let t : ℕ := ∑ x ∈ ST, x % 30
  have ht_le : t ≤ ST.card := by
    calc t = ∑ x ∈ ST, x % 30 := rfl
      _ ≤ ∑ _x ∈ ST, 1 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [Finset.mem_sdiff] at hx
          have hxE : x ≠ 3 ∧ x ≠ 10 ∧ x ≠ 28 := by
            have := hx.2
            simp [E] at this
            exact ⟨this.1, this.2.1, this.2.2⟩
          exact A4_tail_mod30 (hSA x hx.1) hxE.1 hxE.2.1 hxE.2.2
      _ = ST.card := by simp
  have hmod_eq : ((∑ x ∈ SE, x) + t) % 30 = 27 := by
    have h1 : ((∑ x ∈ SE, x) + (∑ x ∈ ST, x)) % 30 = 27 := by
      rw [hsum_eq]; dsimp [m]; omega
    rw [Nat.add_mod, sum_mod_eq_sum_mod ST 30, ← Nat.add_mod] at h1
    exact h1
  have hfilt : SE = E.filter (· ∈ S) := by
    ext x; simp [SE, and_comm]
  have hSE_card : SE.card = (if (3 : ℕ) ∈ S then 1 else 0) +
      (if (10 : ℕ) ∈ S then 1 else 0) + (if (28 : ℕ) ∈ S then 1 else 0) := by
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp [E]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hSE_sum : ∑ x ∈ SE, x = (if (3 : ℕ) ∈ S then 3 else 0) +
      (if (10 : ℕ) ∈ S then 10 else 0) + (if (28 : ℕ) ∈ S then 28 else 0) := by
    rw [hfilt, Finset.sum_filter]
    dsimp [E]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  rw [hSE_card] at hcard_eq
  rw [hSE_sum] at hmod_eq
  split_ifs at hcard_eq hmod_eq <;> omega

/-- **Bonus Theorem 4 (`f(4) ≥ 16`):** `A4` has basis order exactly `4` and restricted order exactly `16`. -/
theorem record_f4_ge_16 :
    HasOrder A4 4 ∧ ¬ HasOrder A4 3 ∧ HasRestrictedOrder A4 16 ∧ ¬ HasRestrictedOrder A4 15 ∧
    basisOrder A4 = 4 ∧ restrictedOrder A4 = 16 :=
  ⟨hasOrder_A4_four, not_hasOrder_A4_three, hasRestrictedOrder_A4_sixteen,
   not_hasRestrictedOrder_A4_fifteen,
   basisOrder_eq_of_exact (h := 4) (by omega) hasOrder_A4_four not_hasOrder_A4_three,
   restrictedOrder_eq_of_exact (t := 16) (by omega) hasRestrictedOrder_A4_sixteen not_hasRestrictedOrder_A4_fifteen⟩

end Erdos338
