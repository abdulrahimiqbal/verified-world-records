import E757SevenThirteenths.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Ma–Tang `(4,5)`-Set Bridge to Erdős #757 (`7/13`)

Connects `13 τ(H) ≤ 3n + 3m + c` on `InK` (`E757SevenThirteenths`) to the verbatim
`google-deepmind/formal-conjectures` statement `7/13 ≤ sSup {c | IsAdmissible c}`.

Progression-hypergraph lemmas follow C. Gilson / open-problems-lab / A. Ouahchi (Apache-2.0),
extended with `apEdges_no3Reg` (every nonempty subhypergraph satisfies `m + 2 ≤ n`, ruling out
3-regularity in 5 lines).
-/

namespace E757SevenThirteenths

variable {α : Type*} [DecidableEq α]

theorem comp_card_add_two_le {E : Finset (Finset α)} (h3 : ∀ e ∈ E, e.card = 3)
    (hsp : Sparse E) {C : Finset (Finset α)} (hC : C ∈ comps E) : C.card + 2 ≤ (verts C).card := by
  have hCE : C ⊆ E := (isClosedIn_of_mem_comps hC).1
  obtain ⟨e, he⟩ := nonempty_of_mem_comps hC
  have hev : e ⊆ verts C := fun v hv => mem_verts_of_mem he hv
  have h3C : 3 ≤ (verts C).card := by
    have := Finset.card_le_card hev
    rw [h3 e (hCE he)] at this
    exact this
  have hs := hsp (verts C) (by omega)
  have hsub : C ⊆ E.filter (· ⊆ verts C) := fun g hg =>
    Finset.mem_filter.mpr ⟨hCE hg, fun v hv => mem_verts_of_mem hg hv⟩
  have := Finset.card_le_card hsub
  omega

theorem sum_card_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∑ C ∈ comps E, C.card = E.card := by
  have hdisj : ∀ C₁ ∈ comps E, ∀ C₂ ∈ comps E, C₁ ≠ C₂ → Disjoint (id C₁) (id C₂) := by
    intro C₁ h₁ C₂ h₂ hne12
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have hgE : g ∈ E := (isClosedIn_of_mem_comps h₁).1 hg₁
    obtain ⟨v, hv⟩ := hne g hgE
    have hd := comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne12
    exact Finset.disjoint_left.mp hd (mem_verts_of_mem hg₁ hv) (mem_verts_of_mem hg₂ hv)
  have h := Finset.card_biUnion hdisj
  rw [biUnion_comps hne] at h
  simpa using h.symm

theorem sum_card_verts_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∑ C ∈ comps E, (verts C).card = (verts E).card := by
  have hv : verts E = (comps E).biUnion verts := by
    conv_lhs => rw [← biUnion_comps hne]
    simp only [verts, Finset.biUnion_biUnion, id]
    rfl
  rw [hv, Finset.card_biUnion]
  intro C₁ h₁ C₂ h₂ hne12
  exact comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne12

/-- Sparsity gives `m ≤ n − 2c`. -/
theorem card_add_two_ncomp_le {E : Finset (Finset α)} (h3 : ∀ e ∈ E, e.card = 3)
    (hsp : Sparse E) : E.card + 2 * ncomp E ≤ (verts E).card := by
  have hne : ∀ e ∈ E, e.Nonempty := fun e he => Finset.card_pos.mp (by rw [h3 e he]; norm_num)
  have h1 := sum_card_comps hne
  have h2 := sum_card_verts_comps hne
  have h3' : ∑ C ∈ comps E, (C.card + 2) ≤ ∑ C ∈ comps E, (verts C).card :=
    Finset.sum_le_sum fun C hC => comp_card_add_two_le h3 hsp hC
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h3'
  rw [ncomp_eq_card_comps]
  omega

/-- From the main theorem (`0 ≤ φ` on the class) and sparsity: `15τ + 6c ≤ 7n`. -/
theorem sum_deg_eq {H : Finset (Finset α)} (hL : IsL3 H) :
    ∑ v ∈ verts H, deg H v = 3 * H.card := by
  classical
  have h : ∑ v ∈ verts H, deg H v = ∑ e ∈ H, e.card := by
    unfold deg
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_verts_of_mem he h, h⟩⟩
  rw [h, Finset.sum_congr rfl (fun e he => hL.card3 e he), Finset.sum_const, smul_eq_mul, mul_comm]

/-- With all degrees at most 2: `n + n₂ = 3m`, where `n₂` counts the vertices of degree 2. -/

theorem tau_bound_of_sparse (hmain : ∀ K : Finset (Finset α), InK K → 0 ≤ phi K)
    {E : Finset (Finset α)} (hE : InK E) (hsp : Sparse E) :
    13 * tau E ≤ 6 * (verts E).card := by
  have h1 := hmain E hE
  have h2 := card_add_two_ncomp_le hE.1.card3 hsp
  unfold phi at h1
  omega

theorem exists_small_transversal (hmain : ∀ K : Finset (Finset α), InK K → 0 ≤ phi K)
    {E : Finset (Finset α)} (hE : InK E) (hsp : Sparse E) :
    ∃ T : Finset α, IsTransversal E T ∧ T ⊆ verts E ∧ 13 * T.card ≤ 6 * (verts E).card := by
  obtain ⟨T, hT, hTv⟩ := exists_tauSet (InK.edges_nonempty hE)
  have h1 := tau_bound_of_sparse hmain hE hsp
  refine ⟨T, hT.1, hTv, ?_⟩
  rw [hT.2]
  exact h1

end E757SevenThirteenths

namespace Erdos757SevenThirteenths

open scoped Pointwise
open E757SevenThirteenths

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
lemma mem_verts {E : Finset (Finset ℝ)} {x : ℝ} : x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by
  simp [verts]

/-- The upstream `(4,5)` condition on a set of reals. -/
def Is45 (A : Set ℝ) : Prop := ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard

/-- Tries each disjunct of a goal `P₁ ∨ P₂ ∨ ... ∨ Pₖ` with `linarith`. -/
syntax "solve_disj" : tactic
macro_rules
  | `(tactic| solve_disj) =>
    `(tactic| first
      | (apply Or.inl; linarith)
      | (apply Or.inr; solve_disj)
      | linarith)

/-- Four distinct points of a `(4,5)`-set whose pairwise differences all lie in a list of at
most ten numbers give a contradiction. -/
lemma not45 {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (L : List ℝ) (hL : L.length ≤ 10)
    (hdiff : ∀ x ∈ [a, b, c, d], ∀ y ∈ [a, b, c, d], x - y ∈ L) : False := by
  have hB : ({a, b, c, d} : Set ℝ) ⊆ A := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    simp [Finset.card_insert_of_notMem, *]
  have h11 := h _ hB hcard
  have hsub : ({a, b, c, d} : Set ℝ) - {a, b, c, d} ⊆ ((L.toFinset : Finset ℝ) : Set ℝ) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.1 hz
    have hx' : x ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have hy' : y ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    simpa using hdiff x hx' y hy'
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  have := L.toFinset_card_le
  omega

/-- Every `(4,5)`-set is weak Sidon (Ma–Tang, Prop. 2.2). -/
lemma weakSidon {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hcd : c ≠ d) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_contra hne
  push Not at hne
  have hac : a ≠ c := fun e => hne.1 e (by linarith)
  have had : a ≠ d := fun e => hne.2 e (by linarith)
  have hbc : b ≠ c := fun e => hne.2 (by linarith) e
  have hbd : b ≠ d := fun e => hne.1 (by linarith) e
  exact not45 h ha hb hc hd hab hac had hbc hbd hcd
    [0, a - b, b - a, a - c, c - a, a - d, d - a, c - d, d - c] (by simp)
    (by intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl <;> solve_disj)


/- ## The A.P.-hypergraph of a finite set of reals -/

/-- Three-term arithmetic progressions `x < y < z`, `x + z = 2y`, inside `F`. -/
noncomputable def apTriples (F : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (F ×ˢ F ×ˢ F).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1)

/-- Edges of the A.P.-hypergraph `H(F)`: the 3-element sets that are arithmetic progressions. -/
noncomputable def apEdges (F : Finset ℝ) : Finset (Finset ℝ) :=
  (apTriples F).image (fun t => {t.1, t.2.1, t.2.2})

lemma mem_apTriples {F : Finset ℝ} {t : ℝ × ℝ × ℝ} : t ∈ apTriples F ↔
    t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1 := by
  simp [apTriples, and_assoc]

lemma mem_apEdges {F : Finset ℝ} {e : Finset ℝ} : e ∈ apEdges F ↔
    ∃ x y z, x ∈ F ∧ y ∈ F ∧ z ∈ F ∧ x < y ∧ y < z ∧ x + z = 2 * y ∧ e = {x, y, z} := by
  constructor
  · intro he
    obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := Finset.mem_image.1 he
    rw [mem_apTriples] at ht
    exact ⟨x, y, z, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩
    exact Finset.mem_image.2 ⟨(x, y, z), mem_apTriples.2 ⟨hx, hy, hz, hxy, hyz, hs⟩, rfl⟩

lemma apEdges_spec {F : Finset ℝ} {e : Finset ℝ} (he : e ∈ apEdges F) : e ⊆ F ∧ e.card = 3 := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, -, rfl⟩ := mem_apEdges.1 he
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩

/-- A subset of a weak Sidon set that contains no three-term progression is Sidon
(Ma–Tang, Lemma 2.3). -/
lemma isSidon_of_free {F S : Finset ℝ} (h : Is45 (F : Set ℝ)) (hSF : S ⊆ F)
    (hfree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → x + z = 2 * y → False) :
    IsSidon (S : Set ℝ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs
  simp only [Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  have mid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2 * a = b + c → False := by
    intro a ha b hb c hc hbc habc
    rcases lt_or_gt_of_ne hbc with hlt | hlt
    · exact hfree b hb a ha c hc (by linarith) (by linarith) (by linarith)
    · exact hfree c hc a ha b hb (by linarith) (by linarith) (by linarith)
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj
    left; constructor <;> linarith
  · subst hi; exact (mid i₁ hi₁ j₁ hj₁ j₂ hj₂ hj (by linarith)).elim
  · subst hj; exact (mid j₁ hj₁ i₁ hi₁ i₂ hi₂ hi (by linarith)).elim
  · exact weakSidon h (hSF hi₁) (hSF hi₂) (hSF hj₁) (hSF hj₂) hi hj hs

/- ## Linearity (Ma–Tang, Lemma 2.5) -/

/-- An A.P. `x < y < z` containing `p < q` is one of three progressions. -/
lemma ap_through {x y z p q : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) (hpq : p < q)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z) :
    (x = p ∧ y = q ∧ z = 2 * q - p) ∨ (x = p ∧ y = (p + q) / 2 ∧ z = q) ∨
      (x = 2 * p - q ∧ y = p ∧ z = q) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by linarith)
    | (left; refine ⟨rfl, rfl, by linarith⟩)
    | (right; left; refine ⟨rfl, by linarith, rfl⟩)
    | (right; right; refine ⟨by linarith, rfl, rfl⟩)

/-- Two different progressions through the same two points `p < q` violate `(4,5)`. -/
lemma two_aps {A : Set ℝ} (h : Is45 A) {p q r s : ℝ} (hpq : p < q) (hp : p ∈ A) (hq : q ∈ A)
    (hr : r ∈ A) (hs : s ∈ A)
    (hrs : (r = 2 * q - p ∧ s = (p + q) / 2) ∨ (r = 2 * p - q ∧ s = (p + q) / 2) ∨
      (r = 2 * p - q ∧ s = 2 * q - p)) : False := by
  rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, q - p, p - q, 2 * (q - p), -(2 * (q - p)), 3 * (q - p), -(3 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj

/-- Two progressions in `F` that share two points `p < q` are the same progression. -/
lemma triple_unique {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {x y z x' y' z' p q : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y)
    (hx' : x' ∈ F) (hy' : y' ∈ F) (hz' : z' ∈ F) (hxy' : x' < y') (hyz' : y' < z')
    (hs' : x' + z' = 2 * y') (hpq : p < q) (hpF : p ∈ F) (hqF : q ∈ F)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z)
    (hp' : p = x' ∨ p = y' ∨ p = z') (hq' : q = x' ∨ q = y' ∨ q = z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 := ap_through hxy hyz hs hpq hp hq
  have h2 := ap_through hxy' hyz' hs' hpq hp' hq'
  have two := fun {r s : ℝ} (hr : r ∈ F) (hs : s ∈ F) => @two_aps _ h p q r s hpq hpF hqF hr hs
  rcases h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rcases h2 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
  all_goals first
    | exact ⟨by linarith, by linarith, by linarith⟩
    | exact (two hz hy' (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hz' hy (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hx' hz (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hz' (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx' hy (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hy' (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim

lemma apEdges_linear_aux {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {e f : Finset ℝ}
    (he : e ∈ apEdges F) (hf : f ∈ apEdges F) {p q : ℝ} (hpq : p < q) (hpe : p ∈ e)
    (hqe : q ∈ e) (hpf : p ∈ f) (hqf : q ∈ f) : e = f := by
  have hpF := (apEdges_spec he).1 hpe
  have hqF := (apEdges_spec he).1 hqe
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpe hqe hpf hqf
  obtain ⟨rfl, rfl, rfl⟩ := triple_unique h hx hy hz hxy hyz hs hx' hy' hz' hxy' hyz' hs' hpq
    hpF hqF hpe hqe hpf hqf
  rfl

/-- The A.P.-hypergraph of a `(4,5)`-set is linear (Ma–Tang, Lemma 2.5). -/
lemma apEdges_linear {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∀ e ∈ apEdges F, ∀ f ∈ apEdges F, e ≠ f → (e ∩ f).card ≤ 1 := by
  intro e he f hf hef
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  rw [Finset.mem_inter] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hef (apEdges_linear_aux h he hf hlt ha.1 hb.1 ha.2 hb.2)
  · exact hef (apEdges_linear_aux h he hf hlt hb.1 ha.1 hb.2 ha.2)

/- ## The excluded configuration `F₇` (Ma–Tang, Lemma 5.2, cited there from Gyárfás–Lehel 1995) -/

/-- A 3-element edge `{a, b, c}` of `H(F)`: one of its points is the average of the others. -/
lemma ap3 {F : Finset ℝ} {a b c : ℝ} (he : ({a, b, c} : Finset ℝ) ∈ apEdges F) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (2 * a = b + c ∨ 2 * b = a + c ∨ 2 * c = a + b) ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  have hsub := (apEdges_spec he).1
  refine ⟨?_, hsub (by simp), hsub (by simp), hsub (by simp)⟩
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, heq⟩ := mem_apEdges.1 he
  have hy : y ∈ ({a, b, c} : Finset ℝ) := by rw [heq]; simp
  have hsum := congrArg (fun s : Finset ℝ => s.sum id) heq
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    Finset.sum_insert (by simp [hxy.ne, (hxy.trans hyz).ne]), Finset.sum_pair hyz.ne] at hsum
  simp only [id] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- The A.P.-hypergraph of a `(4,5)`-set contains no copy of `F₇`. Every one of the
`3⁵ = 243` ways to place the middle terms forces two of the seven points to coincide or
four of them to violate the weak Sidon property. -/
lemma apEdges_F7Free {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : F7Free (apEdges F) := by
  intro g hg ⟨e1, e2, e3, e4, e5⟩
  obtain ⟨h1, m0, m1, m2⟩ := ap3 e1 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h2, -, m3, m4⟩ := ap3 e2 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h3, -, m5, m6⟩ := ap3 e3 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h4, -, -, -⟩ := ap3 e4 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h5, -, -, -⟩ := ap3 e5 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  have hmem : ∀ i, g i ∈ F := fun i => match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5 | 6 => m6
  have hws : ∀ a b c d : Fin 7, a ≠ b → c ≠ d → a ≠ c → a ≠ d → g a + g b = g c + g d →
      False := by
    intro a b c d hab hcd hac had hs
    rcases weakSidon h (hmem a) (hmem b) (hmem c) (hmem d) (hg.ne hab) (hg.ne hcd) hs with
      ⟨e, -⟩ | ⟨e, -⟩
    · exact hac (hg e)
    · exact had (hg e)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    rcases h5 with h5 | h5 | h5
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 5 1 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact hws 0 6 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 6) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linarith : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 3 2 6 (by decide) (by decide) (by decide) (by decide) (by linarith)
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linarith : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by linarith)

/-- The middle point of a three-term progression `{x, y, z}` is `(x + y + z) / 3`. -/
noncomputable def mid (e : Finset ℝ) : ℝ := (∑ x ∈ e, x) / 3

lemma mid_eq {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) :
    mid {x, y, z} = y := by
  unfold mid
  have hx : x ∉ ({y, z} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_insert hx, Finset.sum_pair (by linarith)]
  linarith

lemma mid_mem {F e : Finset ℝ} (he : e ∈ apEdges F) : mid e ∈ e := by
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  rw [mid_eq hxy hyz hs]
  simp

/-- A nonempty family of progressions of a `(4,5)`-set misses at least two points of its
vertex set as middles, so `|E| + 2 ≤ |V(E)|`. -/
lemma card_add_two_le {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {E : Finset (Finset ℝ)}
    (hE : E ⊆ apEdges F) (hne : E.Nonempty) : E.card + 2 ≤ (verts E).card := by
  obtain ⟨e₀, he₀⟩ := hne
  have hVne : (verts E).Nonempty := by
    obtain ⟨x, y, z, -, -, -, -, -, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    exact ⟨x, mem_verts.2 ⟨_, he₀, by simp⟩⟩
  set V := verts E
  set lo := V.min' hVne
  set hi := V.max' hVne
  -- every edge has a point strictly below and strictly above its middle
  have key : ∀ e ∈ E, mid e ∈ V ∧ mid e ≠ lo ∧ mid e ≠ hi := by
    intro e he
    obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
    rw [mid_eq hxy hyz hs]
    have hx : x ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hy : y ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    refine ⟨hy, fun h' => ?_, fun h' => ?_⟩
    · have := V.min'_le x hx; linarith
    · have := V.le_max' z hz; linarith
  have hlohi : lo ≠ hi := by
    obtain ⟨x, y, z, -, -, -, hxy, hyz, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    have hx : x ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have := V.min'_le x hx
    have := V.le_max' z hz
    intro h'; linarith
  have hsub : E.card ≤ ((V.erase lo).erase hi).card := by
    refine Finset.card_le_card_of_injOn mid ?_ ?_
    · intro e he
      obtain ⟨h1, h2, h3⟩ := key e he
      exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
    · intro e he f hf hef
      obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
      obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 (hE hf)
      have hyy : y = y' := by
        have := hef; simp only [mid_eq hxy hyz hs, mid_eq hxy' hyz' hs'] at this; exact this
      subst hyy
      rcases weakSidon h hx hz hx' hz' (by linarith) (by linarith) (by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · exact absurd h1 (by linarith)
  have hlo : lo ∈ V := V.min'_mem hVne
  have hhi : hi ∈ V.erase lo := Finset.mem_erase.2 ⟨hlohi.symm, V.max'_mem hVne⟩
  rw [Finset.card_erase_of_mem hhi, Finset.card_erase_of_mem hlo] at hsub
  have : 2 ≤ V.card := by
    have := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hlo, Finset.singleton_subset_iff.2 (V.max'_mem hVne)⟩)
    rwa [Finset.card_pair hlohi] at this
  omega

/-- The progression hypergraph of a `(4,5)`-set is sparse. -/
lemma apEdges_sparse {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : Sparse (apEdges F) := by
  intro S hS
  set ES := (apEdges F).filter (· ⊆ S)
  rcases ES.eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using hS
  · have h1 : ES.card + 2 ≤ (verts ES).card := card_add_two_le h (Finset.filter_subset _ _) hne
    have h2 : verts ES ⊆ S := by
      intro x hx
      obtain ⟨_, he, hxe⟩ := mem_verts.1 hx
      exact (Finset.mem_filter.1 he).2 hxe
    have := Finset.card_le_card h2
    omega


/-- Every progression hypergraph of a `(4,5)`-set has no nonempty 3-regular subhypergraph:
by `card_add_two_le`, every nonempty `Q ⊆ apEdges F` satisfies `|Q| + 2 ≤ |V(Q)|`, whereas
3-regularity would force `3|V(Q)| = ∑ deg = 3|Q|`. -/
lemma apEdges_no3Reg {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : No3Reg (apEdges F) := by
  intro Q hQ hQne
  by_contra hreg
  push Not at hreg
  have h1 : Q.card + 2 ≤ (verts Q).card := card_add_two_le h hQ hQne
  have hL : IsL3 Q := ⟨fun _ he => (apEdges_spec (hQ he)).2,
    fun e he f hf hef => apEdges_linear h e (hQ he) f (hQ hf) hef⟩
  have h2 : ∑ v ∈ verts Q, deg Q v = 3 * Q.card := sum_deg_eq hL
  have h3 : ∑ v ∈ verts Q, deg Q v = 3 * (verts Q).card := by
    rw [Finset.sum_congr rfl (fun v hv => hreg v hv), Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- The progression hypergraph of a `(4,5)`-set lies in class `𝒦`. -/
lemma apEdges_inK {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : InK (apEdges F) :=
  ⟨⟨fun e he => (apEdges_spec he).2, apEdges_linear h⟩, apEdges_F7Free h, apEdges_no3Reg h⟩

/-- Every `(4,5)`-set has a Sidon subset of size at least `7|A|/13`, given the main theorem on `𝒦`. -/
theorem isAdmissible_seven_thirteenths_of_main
    (hmain : ∀ E : Finset (Finset ℝ), InK E → 0 ≤ phi E) :
    IsAdmissible (7 / 13) := by
  intro A hA h45
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨hA.toFinset, hA.coe_toFinset⟩
  have h : Is45 (F : Set ℝ) := h45
  obtain ⟨T, hT, hTv, hbound⟩ := exists_small_transversal hmain (apEdges_inK h) (apEdges_sparse h)
  have hvF : verts (apEdges F) ⊆ F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
    exact (apEdges_spec he).1 hxe
  have hTF : T ⊆ F := Finset.Subset.trans hTv hvF
  have hbound' : 13 * T.card ≤ 6 * F.card := by
    have := Finset.card_le_card hvF
    omega
  refine ⟨((F \ T : Finset ℝ) : Set ℝ), Finset.coe_subset.2 Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    have hxF := Finset.sdiff_subset hx
    have hyF := Finset.sdiff_subset hy
    have hzF := Finset.sdiff_subset hz
    obtain ⟨w, hw⟩ := hT {x, y, z} (mem_apEdges.2 ⟨x, y, z, hxF, hyF, hzF, hxy, hyz, hs, rfl⟩)
    obtain ⟨hwe, hwT⟩ := Finset.mem_inter.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
    rcases hwe with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hwT
    · exact (Finset.mem_sdiff.1 hy).2 hwT
    · exact (Finset.mem_sdiff.1 hz).2 hwT
  · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTF]
    have hT' : T.card ≤ F.card := Finset.card_le_card hTF
    rw [Nat.cast_sub hT']
    have h8 : ((13 * T.card : ℕ) : ℝ) ≤ ((6 * F.card : ℕ) : ℝ) := by exact_mod_cast hbound'
    push_cast at h8
    linarith

lemma admissible_le_one {c : ℝ} (hc : IsAdmissible c) : c ≤ 1 := by
  have hfin : ({0} : Set ℝ).Finite := Set.finite_singleton 0
  obtain ⟨S, hS, -, hcS⟩ := hc hfin (fun B hB hB4 => by
    have := Set.ncard_le_ncard hB hfin
    rw [Set.ncard_singleton] at this
    omega)
  have hS1 : S.ncard ≤ 1 := by
    have := Set.ncard_le_ncard hS hfin
    rwa [Set.ncard_singleton] at this
  simp only [Set.ncard_singleton, Nat.cast_one, mul_one] at hcS
  have hS1' : (S.ncard : ℝ) ≤ 1 := by exact_mod_cast hS1
  linarith

theorem seven_thirteenths_le_sSup_of_main
    (hmain : ∀ E : Finset (Finset ℝ), InK E → 0 ≤ phi E) :
    (7 / 13 : ℝ) ≤ sSup {c : ℝ | IsAdmissible c} :=
  le_csSup ⟨1, fun _ hc => admissible_le_one hc⟩ (isAdmissible_seven_thirteenths_of_main hmain)

end Erdos757SevenThirteenths
