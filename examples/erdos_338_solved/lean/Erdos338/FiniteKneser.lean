import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Erdős Problem #338 — Finite Kneser Addition Theorem

This file gives a completely self-contained proof of Kneser's Addition Theorem for finite
abelian groups, following Matt DeVos's short proof (arXiv:1303.3539), together with its
`s`-fold sumset generalization and subgroup-index corollary:
1. `finset_add_kneser`: For any finite `AddCommGroup G` and nonempty `A B : Finset G`,
   letting `H := addStabFinset (A + B)`,
   `(A + H).card + (B + H).card ≤ (A + B).card + H.card`.
2. `finset_nsum_kneser`: For nonempty `D : Finset G` and `s ≥ 1`, letting
   `H := addStabFinset (nsum s D)`,
   `s * (D + H).card ≤ (nsum s D).card + (s - 1) * H.card`.
3. `kneser_subgroup_index_le`: If `0 ∈ D`, `s ≥ 1`, and `2 * Fintype.card G ≤ s * D.card`,
   then `H := addStab (nsum s D)` satisfies `(H : Set G) ⊆ (nsum s D : Set G)` and
   `Fintype.card G ≤ (s - 1) * (addStabFinset (nsum s D)).card`.
-/

namespace Erdos338

open scoped Pointwise BigOperators

/-! ### Section 1: Additive Stabilizer and Subgroup Finsets -/

/-- The additive stabilizer of a finset `X : Finset G`. -/
def addStab {G : Type*} [AddCommGroup G] (X : Finset G) : AddSubgroup G where
  carrier := {g : G | ∀ x, g + x ∈ X ↔ x ∈ X}
  zero_mem' := by simp
  add_mem' {a b} ha hb x := by rw [add_assoc, ha, hb]
  neg_mem' {a} ha x := by
    have := ha (-a + x)
    simpa [add_assoc] using this.symm

/-- The finset of elements of an `AddSubgroup G` in a finite group `G`. -/
noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => g ∈ H)

/-- The additive stabilizer of `X : Finset G` as a `Finset G`. -/
noncomputable abbrev addStabFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (X : Finset G) : Finset G :=
  subgroupFinset (addStab X)

lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} {g : G} :
    g ∈ subgroupFinset H ↔ g ∈ H := by
  classical
  simp [subgroupFinset]

lemma mem_addStabFinset {G : Type*} [AddCommGroup G] [Fintype G]
    {X : Finset G} {g : G} :
    g ∈ addStabFinset X ↔ g ∈ addStab X :=
  mem_subgroupFinset

lemma zero_mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (0 : G) ∈ subgroupFinset H := by
  rw [mem_subgroupFinset]
  exact H.zero_mem

lemma subgroupFinset_card_pos {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : 0 < (subgroupFinset H).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_subgroupFinset H⟩

lemma subgroupFinset_bot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    subgroupFinset (⊥ : AddSubgroup G) = {0} := by
  ext g
  simp [mem_subgroupFinset]

lemma subset_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (H : AddSubgroup G) : X ⊆ X + subgroupFinset H := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_subgroupFinset H, add_zero x⟩

lemma card_le_card_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (H : AddSubgroup G) : X.card ≤ (X + subgroupFinset H).card :=
  Finset.card_le_card (subset_add_subgroupFinset X H)

lemma subgroupFinset_add_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : subgroupFinset H + subgroupFinset H = subgroupFinset H := by
  ext g
  simp only [Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact H.add_mem ha hb
  · intro hg
    exact ⟨g, hg, 0, H.zero_mem, add_zero g⟩

lemma subgroupFinset_mono {G : Type*} [AddCommGroup G] [Fintype G]
    {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    subgroupFinset H₁ ⊆ subgroupFinset H₂ := by
  intro g hg
  rw [mem_subgroupFinset] at hg ⊢
  exact h hg

lemma add_subgroupFinset_eq_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} {H : AddSubgroup G} (hH : H ≤ addStab X) :
    X + subgroupFinset H = X := by
  apply Finset.Subset.antisymm _ (subset_add_subgroupFinset X H)
  intro y hy
  rcases Finset.mem_add.mp hy with ⟨x, hx, h, hh, rfl⟩
  rw [mem_subgroupFinset] at hh
  rw [add_comm]
  exact (hH hh x).mpr hx

lemma add_addStabFinset_eq_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) : X + addStabFinset X = X :=
  add_subgroupFinset_eq_self le_rfl

lemma le_addStab_of_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} {H : AddSubgroup G} (h : X + subgroupFinset H = X) :
    H ≤ addStab X := by
  intro g hg x
  constructor
  · intro hgx
    have hmem : (-g) + (g + x) ∈ X + subgroupFinset H := by
      rw [add_comm (-g)]
      exact Finset.mem_add.mpr ⟨g + x, hgx, -g, mem_subgroupFinset.mpr (H.neg_mem hg), rfl⟩
    rw [h] at hmem
    simpa [add_assoc] using hmem
  · intro hx
    have hmem : x + g ∈ X + subgroupFinset H :=
      Finset.mem_add.mpr ⟨x, hx, g, mem_subgroupFinset.mpr hg, rfl⟩
    rw [h, add_comm] at hmem
    exact hmem

lemma addStab_le_addStab_add_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : addStab A ≤ addStab (A + B) := by
  intro g hg x
  constructor
  · intro hgx
    rcases Finset.mem_add.mp hgx with ⟨a, ha, b, hb, hab⟩
    have h1 : -g + a ∈ A := ((addStab A).neg_mem hg a).mpr ha
    refine Finset.mem_add.mpr ⟨-g + a, h1, b, hb, ?_⟩
    calc (-g + a) + b = -g + (a + b) := add_assoc _ _ _
      _ = -g + (g + x) := by rw [hab]
      _ = x := by simp
  · intro hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have h1 : g + a ∈ A := (hg a).mpr ha
    exact Finset.mem_add.mpr ⟨g + a, h1, b, hb, by rw [add_assoc]⟩

lemma addStab_le_addStab_add_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : addStab B ≤ addStab (A + B) := by
  rw [add_comm]
  exact addStab_le_addStab_add_left B A

lemma add_singleton_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    A + {0} = A := by
  ext x
  simp only [Finset.mem_add, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, rfl, rfl⟩; simpa using ha
  · intro hx; exact ⟨x, hx, 0, rfl, add_zero x⟩

lemma card_add_singleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) : (A + {g}).card = A.card := by
  have hEq : A + {g} = A.image (· + g) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, rfl, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, g, rfl, rfl⟩
  rw [hEq, Finset.card_image_of_injective A (add_left_injective g)]

lemma card_singleton_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : G) (A : Finset G) : ({g} + A).card = A.card := by
  rw [add_comm, card_add_singleton]

private lemma finset_nonempty_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) : (A + B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  exact ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩⟩

lemma addStab_add_singleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) : addStab (A + {g}) = addStab A := by
  ext h
  change (∀ x, h + x ∈ A + {g} ↔ x ∈ A + {g}) ↔ (∀ x, h + x ∈ A ↔ x ∈ A)
  have hmem : ∀ y, y ∈ A + {g} ↔ y - g ∈ A := by
    intro y
    simp only [Finset.mem_add, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, rfl, rfl⟩; simpa using ha
    · intro hy; exact ⟨y - g, hy, g, rfl, sub_add_cancel y g⟩
  simp_rw [hmem]
  constructor
  · intro H x
    have := H (x + g)
    simpa [add_sub_assoc, add_sub_cancel_right] using this
  · intro H x
    have := H (x - g)
    simpa [add_sub_assoc] using this

/-! ### Section 2: Quotient Coset Counting Lemmas -/

/-- Every `H`-saturated finset `X + H` has cardinality equal to `(X.image π).card * #H`. -/
lemma card_add_subgroupFinset_eq_card_image_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (X + subgroupFinset H).card =
      (X.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hmap : ∀ y ∈ X + subgroupFinset H, π y ∈ X.image π := by
    intro y hy
    rcases Finset.mem_add.mp hy with ⟨x, hx, h, hh, rfl⟩
    rw [mem_subgroupFinset] at hh
    have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    exact Finset.mem_image.mpr ⟨x, hx, by simp [map_add, hπh]⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber : ∀ c ∈ X.image π,
      ((X + subgroupFinset H).filter (fun y => π y = c)).card = (subgroupFinset H).card := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    have hEq : (X + subgroupFinset H).filter (fun y => π y = π x) =
        (subgroupFinset H).image (x + ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, mem_subgroupFinset]
      constructor
      · rintro ⟨_, hπy⟩
        have hdiff : -x + y ∈ H := by
          have : π (-x + y) = 0 := by simp [map_add, map_neg, hπy]
          exact (QuotientAddGroup.eq_zero_iff _).mp this
        exact ⟨-x + y, hdiff, add_neg_cancel_left x y⟩
      · rintro ⟨h, hh, rfl⟩
        have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
        exact ⟨Finset.mem_add.mpr ⟨x, hx, h, mem_subgroupFinset.mpr hh, rfl⟩,
          by simp [map_add, hπh]⟩
    rw [hEq, Finset.card_image_of_injective _ (add_right_injective x)]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

lemma card_subgroupFinset_dvd_card_add {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (H : AddSubgroup G) :
    (subgroupFinset H).card ∣ (X + subgroupFinset H).card := by
  classical
  rw [card_add_subgroupFinset_eq_card_image_mul]
  exact dvd_mul_left _ _

lemma card_subgroupFinset_dvd_of_le_addStab {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {X : Finset G} {H : AddSubgroup G} (hH : H ≤ addStab X) :
    (subgroupFinset H).card ∣ X.card := by
  rw [← add_subgroupFinset_eq_self hH]
  exact card_subgroupFinset_dvd_card_add X H

lemma card_subgroupFinset_dvd_of_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    (subgroupFinset H₁).card ∣ (subgroupFinset H₂).card := by
  apply card_subgroupFinset_dvd_of_le_addStab
  intro g hg x
  simp only [mem_subgroupFinset]
  have hg₂ : g ∈ H₂ := h hg
  constructor
  · intro hgx
    have : -g + (g + x) ∈ H₂ := H₂.add_mem (H₂.neg_mem hg₂) hgx
    simpa [add_assoc] using this
  · intro hx
    exact H₂.add_mem hg₂ hx

/-- The stabilizer of the projection of `X` modulo `K = addStab X` is trivial. -/
lemma addStab_image_quotient_eq_bot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) [DecidableEq (G ⧸ addStab X)] :
    addStab (X.image (QuotientAddGroup.mk' (addStab X))) = ⊥ := by
  let K := addStab X
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  have hiff : ∀ x : G, x ∈ X ↔ π x ∈ X.image π := by
    intro x
    constructor
    · intro hx; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨x', hx', hπ⟩
      have hdiff : x - x' ∈ K := by
        have : π (x - x') = 0 := by simp [map_sub, hπ]
        exact (QuotientAddGroup.eq_zero_iff _).mp this
      have := (hdiff x').mpr hx'
      simpa [sub_add_cancel] using this
  ext q
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hq
    rcases QuotientAddGroup.mk'_surjective K q with ⟨g, rfl⟩
    have hg : g ∈ K := by
      intro x
      rw [hiff (g + x), hiff x, map_add]
      exact hq (π x)
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  · rintro rfl
    exact (addStab _).zero_mem

lemma image_add_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (A B : Finset G) :
    (A + B).image f = A.image f + B.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add f a b⟩

/-- Helper: if `d ∣ x`, `d ∣ y`, `d ∣ z`, and `x + y < z`, then `x + y + d ≤ z`. -/
private lemma add_add_le_of_dvd_of_lt {d x y z : ℕ}
    (hdx : d ∣ x) (hdy : d ∣ y) (hdz : d ∣ z) (hlt : x + y < z) :
    x + y + d ≤ z := by
  rcases hdx with ⟨a, rfl⟩
  rcases hdy with ⟨b, rfl⟩
  rcases hdz with ⟨c, rfl⟩
  have h1 : d * (a + b) < d * c := by linarith
  have h2 : a + b < c := lt_of_mul_lt_mul_left h1 (Nat.zero_le d)
  have h3 : a + b + 1 ≤ c := h2
  have h4 : d * (a + b + 1) ≤ d * c := Nat.mul_le_mul_left d h3
  linarith

/-! ### Section 3: DeVos's Short Proof of 2-Set Finite Kneser -/

/-- Core stabilizer-exactness lemma for DeVos's proof: if `C` has stabilizer `H`, `D` is a
nonempty proper subset of a single coset `z + H` disjoint from `C`, then `addStab (C ∪ D) = addStab D`
and `addStab D < H`. -/
private lemma addStab_union_coset_subset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C D : Finset G} {z : G}
    (hDne : D.Nonempty)
    (hDsub : D ⊆ {z} + subgroupFinset (addStab C))
    (hDstrict : ¬ ({z} + subgroupFinset (addStab C) ⊆ D))
    (hdisj : Disjoint C ({z} + subgroupFinset (addStab C))) :
    addStab D ≤ addStab C ∧
    (subgroupFinset (addStab D)).card < (subgroupFinset (addStab C)).card ∧
    addStab (C ∪ D) = addStab D := by
  let H := addStab C
  let HD := addStab D
  -- Step 1: HD ≤ H
  have hHD_le_H : HD ≤ H := by
    rcases hDne with ⟨d₀, hd₀⟩
    intro g hg
    have hgd₀ : g + d₀ ∈ D := (hg d₀).mpr hd₀
    rcases Finset.mem_add.mp (hDsub hd₀) with ⟨z1, hz1, h1, hh1, hd1⟩
    rcases Finset.mem_add.mp (hDsub hgd₀) with ⟨z2, hz2, h2, hh2, hd2⟩
    rw [Finset.mem_singleton] at hz1 hz2
    subst z1 z2
    rw [mem_subgroupFinset] at hh1 hh2
    have hg_eq : g = h2 - h1 := by
      have : g + (z + h1) = z + h2 := by rw [hd1, hd2]
      calc g = (g + (z + h1)) - (z + h1) := (add_sub_cancel_right g (z + h1)).symm
        _ = (z + h2) - (z + h1) := by rw [this]
        _ = h2 - h1 := by abel
    rw [hg_eq]
    exact H.sub_mem hh2 hh1
  -- Step 2: |HD| < |H|
  have hHD_lt : (subgroupFinset HD).card < (subgroupFinset H).card := by
    have hsub : subgroupFinset HD ⊆ subgroupFinset H := subgroupFinset_mono hHD_le_H
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    apply hDstrict
    rcases hDne with ⟨d₀, hd₀⟩
    rcases Finset.mem_add.mp (hDsub hd₀) with ⟨z1, hz1, h1, hh1, hd1⟩
    rw [Finset.mem_singleton] at hz1; subst z1
    rw [mem_subgroupFinset] at hh1
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨z2, hz2, h2, hh2, rfl⟩
    rw [Finset.mem_singleton] at hz2; subst z2
    rw [mem_subgroupFinset] at hh2
    have hdiff_H : h2 - h1 ∈ subgroupFinset H := mem_subgroupFinset.mpr (H.sub_mem hh2 hh1)
    rw [← heq] at hdiff_H
    have hdiff_HD : h2 - h1 ∈ HD := mem_subgroupFinset.mp hdiff_H
    have hmem : (h2 - h1) + d₀ ∈ D := (hdiff_HD d₀).mpr hd₀
    have hEqx : (h2 - h1) + d₀ = z + h2 := by rw [← hd1]; abel
    rwa [hEqx] at hmem
  -- Step 3: addStab (C ∪ D) = HD
  have hStab_eq : addStab (C ∪ D) = HD := by
    apply le_antisymm
    · intro g hg
      have hD_card_pos : 0 < D.card := hDne.card_pos
      have hD_card_lt : D.card < (subgroupFinset H).card := by
        have h1 : D.card < ({z} + subgroupFinset H).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hDsub, fun heq => hDstrict heq.symm.subset⟩)
        rwa [card_singleton_add] at h1
      have hinter_eq : (C ∪ D) ∩ ({z} + subgroupFinset H) = D := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxC | hxD, hxcos⟩
          · exact absurd hxcos (Finset.disjoint_left.mp hdisj hxC)
          · exact hxD
        · intro hxD
          exact ⟨Or.inr hxD, hDsub hxD⟩
      have hshift_eq : ((C ∪ D) ∩ ({g + z} + subgroupFinset H)) =
          ((C ∪ D) ∩ ({z} + subgroupFinset H)).image (g + ·) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨hyCD, hycos⟩
          refine ⟨-g + y, ⟨?_, ?_⟩, add_neg_cancel_left g y⟩
          · exact ((addStab (C ∪ D)).neg_mem hg y).mpr hyCD
          · rcases Finset.mem_add.mp hycos with ⟨w, hw, h, hh, rfl⟩
            rw [Finset.mem_singleton] at hw; subst w
            exact Finset.mem_add.mpr ⟨z, Finset.mem_singleton_self z, h, hh, by abel⟩
        · rintro ⟨x, ⟨hxCD, hxcos⟩, rfl⟩
          refine ⟨(hg x).mpr hxCD, ?_⟩
          rcases Finset.mem_add.mp hxcos with ⟨w, hw, h, hh, rfl⟩
          rw [Finset.mem_singleton] at hw; subst w
          exact Finset.mem_add.mpr ⟨g + z, Finset.mem_singleton_self _, h, hh, by abel⟩
      have hshift_card : ((C ∪ D) ∩ ({g + z} + subgroupFinset H)).card = D.card := by
        rw [hshift_eq, hinter_eq, Finset.card_image_of_injective _ (add_right_injective g)]
      -- Prove g ∈ H
      have hgH : g ∈ H := by
        by_contra hgnotH
        have hcos_disj : Disjoint ({g + z} + subgroupFinset H) ({z} + subgroupFinset H) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_add.mp hy1 with ⟨w1, hw1, h1, hh1, rfl⟩
          rcases Finset.mem_add.mp hy2 with ⟨w2, hw2, h2, hh2, heq⟩
          rw [Finset.mem_singleton] at hw1 hw2; subst w1 w2
          rw [mem_subgroupFinset] at hh1 hh2
          have hg_eq : g = h2 - h1 := by
            calc g = (g + z + h1) - (z + h1) := by abel
              _ = (z + h2) - (z + h1) := by rw [heq]
              _ = h2 - h1 := by abel
          exact hgnotH (hg_eq ▸ H.sub_mem hh2 hh1)
        have hinter_C : (C ∪ D) ∩ ({g + z} + subgroupFinset H) = C ∩ ({g + z} + subgroupFinset H) := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hyC | hyD, hycos⟩
            · exact ⟨hyC, hycos⟩
            · exact absurd (hDsub hyD) (Finset.disjoint_left.mp hcos_disj hycos)
          · rintro ⟨hyC, hycos⟩
            exact ⟨Or.inl hyC, hycos⟩
        rw [hinter_C] at hshift_card
        by_cases hne : (C ∩ ({g + z} + subgroupFinset H)).Nonempty
        · rcases hne with ⟨y₀, hy₀⟩
          have hy₀C : y₀ ∈ C := (Finset.mem_inter.mp hy₀).1
          have hy₀cos : y₀ ∈ {g + z} + subgroupFinset H := (Finset.mem_inter.mp hy₀).2
          rcases Finset.mem_add.mp hy₀cos with ⟨w1, hw1, h1, hh1, hy₀eq⟩
          rw [Finset.mem_singleton] at hw1; subst w1
          rw [mem_subgroupFinset] at hh1
          have hfull : {g + z} + subgroupFinset H ⊆ C := by
            intro y hy
            rcases Finset.mem_add.mp hy with ⟨w2, hw2, h2, hh2, rfl⟩
            rw [Finset.mem_singleton] at hw2; subst w2
            rw [mem_subgroupFinset] at hh2
            have hmem : (h2 - h1) + y₀ ∈ C := (H.sub_mem hh2 hh1 y₀).mpr hy₀C
            have hEqy : (h2 - h1) + y₀ = g + z + h2 := by rw [← hy₀eq]; abel
            rwa [hEqy] at hmem
          have hfull_inter : C ∩ ({g + z} + subgroupFinset H) = {g + z} + subgroupFinset H :=
            Finset.inter_eq_right.mpr hfull
          rw [hfull_inter, card_singleton_add] at hshift_card
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hshift_card
          omega
      -- g ∈ H implies g stabilizes D
      intro x
      by_cases hxcos : x ∈ {z} + subgroupFinset H
      · have hgxcos : g + x ∈ {z} + subgroupFinset H := by
          rcases Finset.mem_add.mp hxcos with ⟨w1, hw1, h1, hh1, rfl⟩
          rw [Finset.mem_singleton] at hw1; subst w1
          rw [mem_subgroupFinset] at hh1
          exact Finset.mem_add.mpr ⟨z, Finset.mem_singleton_self z, g + h1,
            mem_subgroupFinset.mpr (H.add_mem hgH hh1), by abel⟩
        have h1 : x ∈ C ∪ D ↔ x ∈ D := by
          simp only [Finset.mem_union]
          exact ⟨fun hx => hx.resolve_left (fun hxC => Finset.disjoint_left.mp hdisj hxC hxcos), Or.inr⟩
        have h2 : g + x ∈ C ∪ D ↔ g + x ∈ D := by
          simp only [Finset.mem_union]
          exact ⟨fun hx => hx.resolve_left (fun hxC => Finset.disjoint_left.mp hdisj hxC hgxcos), Or.inr⟩
        rw [← h2, ← h1]
        exact hg x
      · have hgxnot : g + x ∉ {z} + subgroupFinset H := by
          intro hmem
          apply hxcos
          rcases Finset.mem_add.mp hmem with ⟨w1, hw1, h1, hh1, heq⟩
          rw [Finset.mem_singleton] at hw1; subst w1
          rw [mem_subgroupFinset] at hh1
          refine Finset.mem_add.mpr ⟨z, Finset.mem_singleton_self z, h1 - g,
            mem_subgroupFinset.mpr (H.sub_mem hh1 hgH), ?_⟩
          calc z + (h1 - g) = (z + h1) - g := by abel
            _ = (g + x) - g := by rw [heq]
            _ = x := by abel
        constructor
        · intro h; exact absurd (hDsub h) hgxnot
        · intro h; exact absurd (hDsub h) hxcos
    · intro g hg x
      have hgH : g ∈ H := hHD_le_H hg
      simp only [Finset.mem_union, hgH x, hg x]
  exact ⟨hHD_le_H, hHD_lt, hStab_eq⟩

/-- Main strong induction for 2-set Finite Kneser's Addition Theorem (DeVos's short proof). -/
private lemma finset_add_kneser_aux :
    ∀ (n : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card = n →
      (A + subgroupFinset (addStab (A + B))).card + (B + subgroupFinset (addStab (A + B))).card ≤
        (A + B).card + (subgroupFinset (addStab (A + B))).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ A B hAne hBne hn
    classical
    let K := addStab (A + B)
    -- Step 1: If K ≠ ⊥, pass to quotient G ⧸ K
    by_cases hK : K ≠ ⊥
    · have hK_gt1 : 1 < (subgroupFinset K).card := by
        have hex : ∃ g ∈ K, g ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hK
          ext g
          simp only [AddSubgroup.mem_bot]
          exact ⟨hall g, fun hg => hg ▸ K.zero_mem⟩
        rcases hex with ⟨g, hg, hg0⟩
        have hsub : ({0, g} : Finset G) ⊆ subgroupFinset K := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact zero_mem_subgroupFinset K
          · exact mem_subgroupFinset.mpr hg
        have h2 : 2 ≤ (subgroupFinset K).card := by
          calc 2 = ({0, g} : Finset G).card := (Finset.card_pair hg0.symm).symm
            _ ≤ (subgroupFinset K).card := Finset.card_le_card hsub
        omega
      let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
      letI : Fintype (G ⧸ K) := Fintype.ofSurjective π (QuotientAddGroup.mk'_surjective K)
      let Aq : Finset (G ⧸ K) := A.image π
      let Bq : Finset (G ⧸ K) := B.image π
      have hAq_ne : Aq.Nonempty := hAne.image π
      have hBq_ne : Bq.Nonempty := hBne.image π
      have hABq : Aq + Bq = (A + B).image π := (image_add_hom π A B).symm
      have hAB_card : (A + B).card = (Aq + Bq).card * (subgroupFinset K).card := by
        have h1 := card_add_subgroupFinset_eq_card_image_mul (A + B) K
        rw [add_subgroupFinset_eq_self (le_rfl : K ≤ addStab (A + B)), ← hABq] at h1
        exact h1
      have hA_card : (A + subgroupFinset K).card = Aq.card * (subgroupFinset K).card :=
        card_add_subgroupFinset_eq_card_image_mul A K
      have hB_card : (B + subgroupFinset K).card = Bq.card * (subgroupFinset K).card :=
        card_add_subgroupFinset_eq_card_image_mul B K
      have hABq_pos : 0 < (Aq + Bq).card := (finset_nonempty_add hAq_ne hBq_ne).card_pos
      have hlt : (Aq + Bq).card + Aq.card < n := by
        have h1 : (Aq + Bq).card < (A + B).card := by
          rw [hAB_card]
          nlinarith
        have h2 : Aq.card ≤ A.card := Finset.card_image_le
        omega
      have hStab_q : addStab (Aq + Bq) = ⊥ := by
        rw [hABq]
        exact addStab_image_quotient_eq_bot (A + B)
      have hIH := ih ((Aq + Bq).card + Aq.card) hlt Aq Bq hAq_ne hBq_ne rfl
      rw [hStab_q, subgroupFinset_bot, card_add_singleton, card_add_singleton,
          Finset.card_singleton] at hIH
      change (A + subgroupFinset K).card + (B + subgroupFinset K).card ≤
        (A + B).card + (subgroupFinset K).card
      rw [hA_card, hB_card, hAB_card]
      have hmul := Nat.mul_le_mul_right (subgroupFinset K).card hIH
      linarith
    -- Step 2: K = ⊥
    · push Not at hK
      change (A + subgroupFinset K).card + (B + subgroupFinset K).card ≤
        (A + B).card + (subgroupFinset K).card
      rw [hK, subgroupFinset_bot, card_add_singleton, card_add_singleton, Finset.card_singleton]
      by_cases hA1 : A.card = 1
      · rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
        rw [Finset.card_singleton, card_singleton_add]
        omega
      have hA_gt1 : 1 < A.card := by
        have := hAne.card_pos
        omega
      rcases Finset.one_lt_card.mp hA_gt1 with ⟨a₀, ha₀, a', ha', hne_aa⟩
      have hnot_stabB : a' - a₀ ∉ addStab B := by
        intro hmem
        have hmemK : a' - a₀ ∈ K := addStab_le_addStab_add_right A B hmem
        rw [hK, AddSubgroup.mem_bot] at hmemK
        exact hne_aa (sub_eq_zero.mp hmemK).symm
      have hex_b₀ : ∃ b₀ ∈ B, (a' - a₀) + b₀ ∉ B := by
        by_contra hall
        push Not at hall
        apply hnot_stabB
        have himg_sub : B.image ((a' - a₀) + ·) ⊆ B := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
          exact hall b hb
        have himg_eq : B.image ((a' - a₀) + ·) = B :=
          Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_of_injective _ (add_right_injective _)])
        intro x
        constructor
        · intro hx
          have hmem : (a' - a₀) + x ∈ B.image ((a' - a₀) + ·) := by rwa [himg_eq]
          rcases Finset.mem_image.mp hmem with ⟨b, hb, heq⟩
          rw [← add_left_cancel heq]
          exact hb
        · intro hx
          exact hall x hx
      rcases hex_b₀ with ⟨b₀, hb₀, hb₀_not⟩
      let t : G := a₀ - b₀
      let B' : Finset G := B + {t}
      have hB'_card : B'.card = B.card := card_add_singleton B t
      have hAB'_eq : A + B' = (A + B) + {t} := by dsimp [B']; rw [add_assoc]
      have hAB'_card : (A + B').card = (A + B).card := by rw [hAB'_eq, card_add_singleton]
      have hStab_AB' : addStab (A + B') = ⊥ := by
        rw [hAB'_eq, addStab_add_singleton]; exact hK
      have ha₀_inter : a₀ ∈ A ∩ B' := by
        refine Finset.mem_inter.mpr ⟨ha₀, ?_⟩
        exact Finset.mem_add.mpr ⟨b₀, hb₀, t, Finset.mem_singleton_self t, by dsimp [t]; abel⟩
      have ha'_notB' : a' ∉ B' := by
        intro hmem
        rcases Finset.mem_add.mp hmem with ⟨b, hb, w, hw, heq⟩
        rw [Finset.mem_singleton] at hw; subst w
        have : (a' - a₀) + b₀ = b := by dsimp [t] at heq; rw [← heq]; abel
        exact hb₀_not (this ▸ hb)
      have hAB'_inter_ne : (A ∩ B').Nonempty := ⟨a₀, ha₀_inter⟩
      have hAB'_union_ne : (A ∪ B').Nonempty := hAne.mono Finset.subset_union_left
      have hAB'_inter_lt : (A ∩ B').card < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro heq
        have ha'_in : a' ∈ A ∩ B' := by rw [heq]; exact ha'
        exact ha'_notB' (Finset.mem_inter.mp ha'_in).2
      rw [← hB'_card, ← hAB'_card]
      -- Step 3: Convergents
      let IsConv : Finset G → Prop := fun C =>
        C ⊆ A + B' ∧
        (A ∩ B').card + ((A ∪ B') + subgroupFinset (addStab C)).card ≤
          C.card + (subgroupFinset (addStab C)).card
      let C₀ : Finset G := (A ∩ B') + (A ∪ B')
      have hC₀_sub : C₀ ⊆ A + B' := by
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
        rw [Finset.mem_inter] at hu
        rw [Finset.mem_union] at hv
        rcases hv with hvA | hvB'
        · exact Finset.mem_add.mpr ⟨v, hvA, u, hu.2, add_comm v u⟩
        · exact Finset.mem_add.mpr ⟨u, hu.1, v, hvB', rfl⟩
      have hC₀_lt : C₀.card + (A ∩ B').card < n := by
        have h1 : C₀.card ≤ (A + B').card := Finset.card_le_card hC₀_sub
        omega
      have hC₀_conv : IsConv C₀ := by
        refine ⟨hC₀_sub, ?_⟩
        have hIH0 := ih (C₀.card + (A ∩ B').card) hC₀_lt (A ∩ B') (A ∪ B')
          hAB'_inter_ne hAB'_union_ne rfl
        have h1 : (A ∩ B').card ≤ ((A ∩ B') + subgroupFinset (addStab C₀)).card :=
          card_le_card_add_subgroupFinset _ _
        dsimp only [C₀] at h1 ⊢
        omega
      have hex_conv : ∃ k : ℕ, ∃ C : Finset G, IsConv C ∧ (subgroupFinset (addStab C)).card = k :=
        ⟨(subgroupFinset (addStab C₀)).card, C₀, hC₀_conv, rfl⟩
      let k_min := Nat.find hex_conv
      rcases Nat.find_spec hex_conv with ⟨C, ⟨hC_sub, hC_ineq⟩, hC_stab_card⟩
      let H := addStab C
      -- If H = ⊥, done immediately
      by_cases hH : H = ⊥
      · have hC_ineq' : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_ineq
        rw [hH, subgroupFinset_bot, card_add_singleton, Finset.card_singleton] at hC_ineq'
        have h1 : C.card ≤ (A + B').card := Finset.card_le_card hC_sub
        have h2 : (A ∪ B').card + (A ∩ B').card = A.card + B'.card :=
          Finset.card_union_add_card_inter A B'
        omega
      -- Step 4: H ≠ ⊥ — derive contradiction
      exfalso
      have hH_gt1 : 1 < (subgroupFinset H).card := by
        have hex : ∃ g ∈ H, g ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hH
          ext g
          simp only [AddSubgroup.mem_bot]
          exact ⟨hall g, fun hg => hg ▸ H.zero_mem⟩
        rcases hex with ⟨g, hg, hg0⟩
        have hsub : ({0, g} : Finset G) ⊆ subgroupFinset H := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact zero_mem_subgroupFinset H
          · exact mem_subgroupFinset.mpr hg
        have h2 : 2 ≤ (subgroupFinset H).card := by
          calc 2 = ({0, g} : Finset G).card := (Finset.card_pair hg0.symm).symm
            _ ≤ (subgroupFinset H).card := Finset.card_le_card hsub
        omega
      have hC_pos : 0 < C.card := by
        have h1 : 0 < (A ∩ B').card := hAB'_inter_ne.card_pos
        have h2 : (subgroupFinset H).card ≤ ((A ∪ B') + subgroupFinset H).card := by
          rcases hAB'_union_ne with ⟨u, hu⟩
          calc (subgroupFinset H).card = ({u} + subgroupFinset H).card :=
                (card_singleton_add u _).symm
            _ ≤ ((A ∪ B') + subgroupFinset H).card :=
                Finset.card_le_card (Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hu))
        have hC_ineq' : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_ineq
        omega
      have hAB'_not_conv : (A + B').card + 1 < (A ∩ B').card + (A ∪ B').card := by
        have h1_lt_kmin : 1 < k_min := by
          dsimp only [k_min]
          rw [← hC_stab_card]
          exact hH_gt1
        have hnot : ¬ (∃ D : Finset G, IsConv D ∧ (subgroupFinset (addStab D)).card = 1) :=
          Nat.find_min hex_conv h1_lt_kmin
        by_contra hle
        push Not at hle
        apply hnot
        refine ⟨A + B', ⟨Finset.Subset.rfl, ?_⟩, ?_⟩
        · rw [hStab_AB', subgroupFinset_bot, card_add_singleton, Finset.card_singleton]
          exact hle
        · rw [hStab_AB', subgroupFinset_bot, Finset.card_singleton]
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ¬ ({a + b} + subgroupFinset H ⊆ A + B') := by
        by_contra hall
        push Not at hall
        have hH_le : H ≤ addStab (A + B') := by
          apply le_addStab_of_add_subgroupFinset
          apply Finset.Subset.antisymm _ (subset_add_subgroupFinset (A + B') H)
          intro y hy
          rcases Finset.mem_add.mp hy with ⟨z, hz, h, hh, rfl⟩
          rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
          exact hall a ha b hb (Finset.mem_add.mpr ⟨a + b, Finset.mem_singleton_self _, h, hh, rfl⟩)
        rw [hStab_AB'] at hH_le
        exact hH (le_antisymm hH_le bot_le)
      rcases hex_ab with ⟨a, haA, b, hbB', hab_not_sub⟩
      have hdisj_C_ab : Disjoint C ({a + b} + subgroupFinset H) := by
        rw [Finset.disjoint_left]
        intro x hxC hxcos
        apply hab_not_sub
        rcases Finset.mem_add.mp hxcos with ⟨w1, hw1, h1, hh1, hxeq⟩
        rw [Finset.mem_singleton] at hw1; subst w1
        rw [mem_subgroupFinset] at hh1
        intro y hy
        rcases Finset.mem_add.mp hy with ⟨w2, hw2, h2, hh2, rfl⟩
        rw [Finset.mem_singleton] at hw2; subst w2
        rw [mem_subgroupFinset] at hh2
        have hmemC : (h2 - h1) + x ∈ C := (H.sub_mem hh2 hh1 x).mpr hxC
        have hEqy : (h2 - h1) + x = a + b + h2 := by rw [← hxeq]; abel
        exact hC_sub (hEqy ▸ hmemC)
      let A₁ : Finset G := A ∩ ({a} + subgroupFinset H)
      let B₁ : Finset G := B' ∩ ({b} + subgroupFinset H)
      let A₂ : Finset G := A ∩ ({b} + subgroupFinset H)
      let B₂ : Finset G := B' ∩ ({a} + subgroupFinset H)
      have hA₁_ne : A₁.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haA,
        Finset.mem_add.mpr ⟨a, Finset.mem_singleton_self a, 0, zero_mem_subgroupFinset H, add_zero a⟩⟩⟩
      have hB₁_ne : B₁.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hbB',
        Finset.mem_add.mpr ⟨b, Finset.mem_singleton_self b, 0, zero_mem_subgroupFinset H, add_zero b⟩⟩⟩
      -- Reusable key block for (X, Y) = (A₁, B₁) and (A₂, B₂)
      have hKey : ∀ (X Y : Finset G),
          X.Nonempty → Y.Nonempty →
          X ⊆ A → Y ⊆ B' →
          X + Y ⊆ {a + b} + subgroupFinset H →
          addStab (X + Y) ≤ H ∧
          ((A ∪ B') + subgroupFinset H).card + (X + subgroupFinset (addStab (X + Y))).card +
              (Y + subgroupFinset (addStab (X + Y))).card <
            ((A ∪ B') + subgroupFinset (addStab (X + Y))).card + (subgroupFinset H).card ∧
          X.card + Y.card + (subgroupFinset (addStab (X + Y))).card ≤ (subgroupFinset H).card ∧
          (∀ (S T : Finset G),
            S.card + T.card + (A ∪ B').card ≤ ((A ∪ B') + subgroupFinset H).card →
            S.card + T.card + X.card + Y.card <
              (subgroupFinset H).card + (subgroupFinset (addStab (X + Y))).card) := by
        intro X Y hXne hYne hXA hYB' hXY_cos
        have hXY_ne : (X + Y).Nonempty := finset_nonempty_add hXne hYne
        have hXY_sub : X + Y ⊆ A + B' := Finset.add_subset_add hXA hYB'
        have hXY_strict : ¬ ({a + b} + subgroupFinset H ⊆ X + Y) :=
          fun h => hab_not_sub (Finset.Subset.trans h hXY_sub)
        have hdisj_C_XY : Disjoint C (X + Y) :=
          Finset.disjoint_of_subset_right hXY_cos hdisj_C_ab
        rcases addStab_union_coset_subset hXY_ne hXY_cos hXY_strict hdisj_C_ab with
          ⟨hHXY_le_H, hHXY_lt, hStab_union⟩
        have hXY_lt_n : (X + Y).card + X.card < n := by
          have h1 : C.card + (X + Y).card ≤ (A + B').card := by
            rw [← Finset.card_union_of_disjoint hdisj_C_XY]
            exact Finset.card_le_card (Finset.union_subset hC_sub hXY_sub)
          have h2 : X.card ≤ A.card := Finset.card_le_card hXA
          omega
        have hIH_XY := ih ((X + Y).card + X.card) hXY_lt_n X Y hXne hYne rfl
        have hnot_conv_union :
            C.card + (X + Y).card + (subgroupFinset (addStab (X + Y))).card <
              (A ∩ B').card + ((A ∪ B') + subgroupFinset (addStab (X + Y))).card := by
          have hlt_kmin : (subgroupFinset (addStab (X + Y))).card < k_min := by
            have : (subgroupFinset H).card = k_min := hC_stab_card
            omega
          have hnot : ¬ (∃ D : Finset G, IsConv D ∧
              (subgroupFinset (addStab D)).card = (subgroupFinset (addStab (X + Y))).card) :=
            Nat.find_min hex_conv hlt_kmin
          by_contra hge
          push Not at hge
          apply hnot
          refine ⟨C ∪ (X + Y), ⟨Finset.union_subset hC_sub hXY_sub, ?_⟩, ?_⟩
          · rw [hStab_union, Finset.card_union_of_disjoint hdisj_C_XY]
            exact hge
          · rw [hStab_union]
        have hC_ineq' : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_ineq
        have hEq1 : ((A ∪ B') + subgroupFinset H).card +
              (X + subgroupFinset (addStab (X + Y))).card +
              (Y + subgroupFinset (addStab (X + Y))).card <
            ((A ∪ B') + subgroupFinset (addStab (X + Y))).card + (subgroupFinset H).card := by
          omega
        have hEq2 : X.card + Y.card + (subgroupFinset (addStab (X + Y))).card ≤
            (subgroupFinset H).card := by
          have hsub_AB : (A ∪ B') + subgroupFinset (addStab (X + Y)) ⊆ (A ∪ B') + subgroupFinset H :=
            Finset.add_subset_add_left (subgroupFinset_mono hHXY_le_H)
          have hcard_AB : ((A ∪ B') + subgroupFinset (addStab (X + Y))).card ≤
              ((A ∪ B') + subgroupFinset H).card := Finset.card_le_card hsub_AB
          have hlt_sum : (X + subgroupFinset (addStab (X + Y))).card +
              (Y + subgroupFinset (addStab (X + Y))).card < (subgroupFinset H).card := by omega
          have hdvdX := card_subgroupFinset_dvd_card_add X (addStab (X + Y))
          have hdvdY := card_subgroupFinset_dvd_card_add Y (addStab (X + Y))
          have hdvdH := card_subgroupFinset_dvd_of_le hHXY_le_H
          have hstep : (X + subgroupFinset (addStab (X + Y))).card +
              (Y + subgroupFinset (addStab (X + Y))).card +
              (subgroupFinset (addStab (X + Y))).card ≤ (subgroupFinset H).card :=
            add_add_le_of_dvd_of_lt hdvdX hdvdY hdvdH hlt_sum
          have hXle := card_le_card_add_subgroupFinset X (addStab (X + Y))
          have hYle := card_le_card_add_subgroupFinset Y (addStab (X + Y))
          omega
        have hEq3 : ∀ (S T : Finset G),
            S.card + T.card + (A ∪ B').card ≤ ((A ∪ B') + subgroupFinset H).card →
            S.card + T.card + X.card + Y.card <
              (subgroupFinset H).card + (subgroupFinset (addStab (X + Y))).card := by
          intro S T hST
          have hCXY : C.card + (X + Y).card ≤ (A + B').card := by
            rw [← Finset.card_union_of_disjoint hdisj_C_XY]
            exact Finset.card_le_card (Finset.union_subset hC_sub hXY_sub)
          have hXle := card_le_card_add_subgroupFinset X (addStab (X + Y))
          have hYle := card_le_card_add_subgroupFinset Y (addStab (X + Y))
          omega
        exact ⟨hHXY_le_H, hEq1, hEq2, hEq3⟩
      have hA₁B₁_cos : A₁ + B₁ ⊆ {a + b} + subgroupFinset H := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Finset.mem_add.mp (Finset.mem_inter.mp hx).2 with ⟨w1, hw1, h1, hh1, rfl⟩
        rcases Finset.mem_add.mp (Finset.mem_inter.mp hy).2 with ⟨w2, hw2, h2, hh2, rfl⟩
        rw [Finset.mem_singleton] at hw1 hw2; subst w1 w2
        rw [mem_subgroupFinset] at hh1 hh2
        exact Finset.mem_add.mpr ⟨a + b, Finset.mem_singleton_self _, h1 + h2,
          mem_subgroupFinset.mpr (H.add_mem hh1 hh2), by abel⟩
      rcases hKey A₁ B₁ hA₁_ne hB₁_ne Finset.inter_subset_left Finset.inter_subset_left hA₁B₁_cos with
        ⟨hH1_le_H, hEq1_1, hEq2_1, hEq3_1⟩
      let H₁ := addStab (A₁ + B₁)
      have hcos_diff : ∀ x ∈ A ∪ B',
          (subgroupFinset H).card + ((A ∪ B') + subgroupFinset H₁).card ≤
            (((A ∪ B') ∩ ({x} + subgroupFinset H)) + subgroupFinset H₁).card +
            ((A ∪ B') + subgroupFinset H).card := by
        intro x hx
        let U : Finset G := ((A ∪ B') ∩ ({x} + subgroupFinset H)) + subgroupFinset H₁
        have hU_sub : U ⊆ {x} + subgroupFinset H := by
          intro y hy
          rcases Finset.mem_add.mp hy with ⟨u, hu, h1, hh1, rfl⟩
          rcases Finset.mem_add.mp (Finset.mem_inter.mp hu).2 with ⟨w1, hw1, h2, hh2, rfl⟩
          rw [Finset.mem_singleton] at hw1; subst w1
          rw [mem_subgroupFinset] at hh1 hh2
          exact Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self x, h2 + h1,
            mem_subgroupFinset.mpr (H.add_mem hh2 (hH1_le_H hh1)), by abel⟩
        have hdiff_sub : ({x} + subgroupFinset H) \ U ⊆
            ((A ∪ B') + subgroupFinset H) \ ((A ∪ B') + subgroupFinset H₁) := by
          intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨?_, ?_⟩
          · exact Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hx) hy.1
          · intro hy_in
            apply hy.2
            rcases Finset.mem_add.mp hy_in with ⟨u, hu, h1, hh1, rfl⟩
            rw [mem_subgroupFinset] at hh1
            have hu_cos : u ∈ {x} + subgroupFinset H := by
              rcases Finset.mem_add.mp hy.1 with ⟨w1, hw1, h2, hh2, heq⟩
              rw [Finset.mem_singleton] at hw1; subst w1
              rw [mem_subgroupFinset] at hh2
              refine Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self x, h2 - h1,
                mem_subgroupFinset.mpr (H.sub_mem hh2 (hH1_le_H hh1)), ?_⟩
              calc x + (h2 - h1) = (x + h2) - h1 := by abel
                _ = (u + h1) - h1 := by rw [heq]
                _ = u := by abel
            exact Finset.mem_add.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, hu_cos⟩, h1,
              mem_subgroupFinset.mpr hh1, rfl⟩
        have hsub_AB : (A ∪ B') + subgroupFinset H₁ ⊆ (A ∪ B') + subgroupFinset H :=
          Finset.add_subset_add_left (subgroupFinset_mono hH1_le_H)
        have hc1 := Finset.card_le_card hdiff_sub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub,
            Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_AB, card_singleton_add] at hc1
        have hle1 : U.card ≤ (subgroupFinset H).card := by
          calc U.card ≤ ({x} + subgroupFinset H).card := Finset.card_le_card hU_sub
            _ = (subgroupFinset H).card := card_singleton_add x _
        have hle2 : ((A ∪ B') + subgroupFinset H₁).card ≤ ((A ∪ B') + subgroupFinset H).card :=
          Finset.card_le_card hsub_AB
        dsimp only [U] at hc1 hle1
        omega
      have ha_union : a ∈ A ∪ B' := Finset.mem_union_left B' haA
      have hb_union : b ∈ A ∪ B' := Finset.mem_union_right A hbB'
      have hinter_a : (A ∪ B') ∩ ({a} + subgroupFinset H) = A₁ ∪ B₂ :=
        Finset.union_inter_distrib_right A B' _
      have hinter_b : (A ∪ B') ∩ ({b} + subgroupFinset H) = A₂ ∪ B₁ :=
        Finset.union_inter_distrib_right A B' _
      have hB₂_ne : B₂.Nonempty := by
        by_contra hB₂_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hB₂_empty
        have h := hcos_diff a ha_union
        rw [hinter_a, hB₂_empty, Finset.union_empty] at h
        have hpos : 0 < (B₁ + subgroupFinset H₁).card :=
          (finset_nonempty_add hB₁_ne ⟨0, zero_mem_subgroupFinset H₁⟩).card_pos
        dsimp only [H₁] at h hpos
        omega
      have hA₂_ne : A₂.Nonempty := by
        by_contra hA₂_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hA₂_empty
        have h := hcos_diff b hb_union
        rw [hinter_b, hA₂_empty, Finset.empty_union] at h
        have hpos : 0 < (A₁ + subgroupFinset H₁).card :=
          (finset_nonempty_add hA₁_ne ⟨0, zero_mem_subgroupFinset H₁⟩).card_pos
        dsimp only [H₁] at h hpos
        omega
      have hcos_ne : ({a} + subgroupFinset H) ≠ ({b} + subgroupFinset H) := by
        intro heq
        have h := hcos_diff a ha_union
        rw [hinter_a] at h
        have hB2_eq : B₂ = B₁ := by dsimp [B₂, B₁]; rw [heq]
        have hUeq : (A₁ ∪ B₁) + subgroupFinset H₁ =
            (A₁ + subgroupFinset H₁) ∪ (B₁ + subgroupFinset H₁) :=
          Finset.union_add
        rw [hB2_eq, hUeq] at h
        have hunion_le : ((A₁ + subgroupFinset H₁) ∪ (B₁ + subgroupFinset H₁)).card ≤
            (A₁ + subgroupFinset H₁).card + (B₁ + subgroupFinset H₁).card :=
          Finset.card_union_le _ _
        dsimp only [H₁] at h hunion_le
        omega
      have hcos_disj : Disjoint ({a} + subgroupFinset H) ({b} + subgroupFinset H) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        apply hcos_ne
        rcases Finset.mem_add.mp hy1 with ⟨w1, hw1, h1, hh1, rfl⟩
        rcases Finset.mem_add.mp hy2 with ⟨w2, hw2, h2, hh2, heq⟩
        rw [Finset.mem_singleton] at hw1 hw2; subst w1 w2
        rw [mem_subgroupFinset] at hh1 hh2
        have hab_H : a - b ∈ H := by
          have : a - b = h2 - h1 := by
            calc a - b = (a + h1) - (b + h1) := by abel
              _ = (b + h2) - (b + h1) := by rw [heq]
              _ = h2 - h1 := by abel
          exact this ▸ H.sub_mem hh2 hh1
        ext z
        simp only [Finset.mem_add, Finset.mem_singleton, mem_subgroupFinset]
        constructor
        · rintro ⟨w, hw, h, hh, rfl⟩
          rw [hw]
          exact ⟨b, rfl, (a - b) + h, H.add_mem hab_H hh, by abel⟩
        · rintro ⟨w, hw, h, hh, rfl⟩
          rw [hw]
          exact ⟨a, rfl, h - (a - b), H.sub_mem hh hab_H, by abel⟩
      have hA₂B₂_cos : A₂ + B₂ ⊆ {a + b} + subgroupFinset H := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Finset.mem_add.mp (Finset.mem_inter.mp hx).2 with ⟨w1, hw1, h1, hh1, rfl⟩
        rcases Finset.mem_add.mp (Finset.mem_inter.mp hy).2 with ⟨w2, hw2, h2, hh2, rfl⟩
        rw [Finset.mem_singleton] at hw1 hw2; subst w1 w2
        rw [mem_subgroupFinset] at hh1 hh2
        exact Finset.mem_add.mpr ⟨a + b, Finset.mem_singleton_self _, h1 + h2,
          mem_subgroupFinset.mpr (H.add_mem hh1 hh2), by abel⟩
      rcases hKey A₂ B₂ hA₂_ne hB₂_ne Finset.inter_subset_left Finset.inter_subset_left hA₂B₂_cos with
        ⟨_, _, hEq2_2, hEq3_2⟩
      let S : Finset G := ({a} + subgroupFinset H) \ (A₁ ∪ B₂)
      let T : Finset G := ({b} + subgroupFinset H) \ (A₂ ∪ B₁)
      have hST_disj : Disjoint S T := hcos_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      have hS_disj_AB : Disjoint S (A ∪ B') := by
        rw [Finset.disjoint_left]
        intro x hxS hxAB
        rw [Finset.mem_sdiff] at hxS
        exact hxS.2 (hinter_a ▸ Finset.mem_inter.mpr ⟨hxAB, hxS.1⟩)
      have hT_disj_AB : Disjoint T (A ∪ B') := by
        rw [Finset.disjoint_left]
        intro x hxT hxAB
        rw [Finset.mem_sdiff] at hxT
        exact hxT.2 (hinter_b ▸ Finset.mem_inter.mpr ⟨hxAB, hxT.1⟩)
      have hST_union_sub : (S ∪ T) ∪ (A ∪ B') ⊆ (A ∪ B') + subgroupFinset H := by
        refine Finset.union_subset (Finset.union_subset ?_ ?_) (subset_add_subgroupFinset _ H)
        · exact Finset.Subset.trans Finset.sdiff_subset
            (Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr ha_union))
        · exact Finset.Subset.trans Finset.sdiff_subset
            (Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hb_union))
      have hST_card : S.card + T.card + (A ∪ B').card ≤ ((A ∪ B') + subgroupFinset H).card := by
        have hdisj_all : Disjoint (S ∪ T) (A ∪ B') :=
          Finset.disjoint_union_left.mpr ⟨hS_disj_AB, hT_disj_AB⟩
        calc S.card + T.card + (A ∪ B').card
            = (S ∪ T).card + (A ∪ B').card := by rw [Finset.card_union_of_disjoint hST_disj]
          _ = ((S ∪ T) ∪ (A ∪ B')).card := (Finset.card_union_of_disjoint hdisj_all).symm
          _ ≤ ((A ∪ B') + subgroupFinset H).card := Finset.card_le_card hST_union_sub
      have h3_1 := hEq3_1 S T hST_card
      have h3_2 := hEq3_2 S T hST_card
      have hcover_a : (subgroupFinset H).card ≤ S.card + A₁.card + B₂.card := by
        have hsub : {a} + subgroupFinset H ⊆ S ∪ (A₁ ∪ B₂) := by
          intro x hx
          by_cases hmem : x ∈ A₁ ∪ B₂
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
        calc (subgroupFinset H).card = ({a} + subgroupFinset H).card :=
              (card_singleton_add a _).symm
          _ ≤ (S ∪ (A₁ ∪ B₂)).card := Finset.card_le_card hsub
          _ ≤ S.card + (A₁ ∪ B₂).card := Finset.card_union_le _ _
          _ ≤ S.card + (A₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = S.card + A₁.card + B₂.card := by omega
      have hcover_b : (subgroupFinset H).card ≤ T.card + A₂.card + B₁.card := by
        have hsub : {b} + subgroupFinset H ⊆ T ∪ (A₂ ∪ B₁) := by
          intro x hx
          by_cases hmem : x ∈ A₂ ∪ B₁
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
        calc (subgroupFinset H).card = ({b} + subgroupFinset H).card :=
              (card_singleton_add b _).symm
          _ ≤ (T ∪ (A₂ ∪ B₁)).card := Finset.card_le_card hsub
          _ ≤ T.card + (A₂ ∪ B₁).card := Finset.card_union_le _ _
          _ ≤ T.card + (A₂.card + B₁.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = T.card + A₂.card + B₁.card := by omega
      omega

/-- **2-Set Finite Kneser Addition Theorem:** For any finite abelian group `G` and nonempty
`A, B : Finset G`, letting `H := addStabFinset (A + B)`,
`#(A + H) + #(B + H) ≤ #(A + B) + #H`. -/
theorem finset_add_kneser {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + addStabFinset (A + B)).card + (B + addStabFinset (A + B)).card ≤
      (A + B).card + (addStabFinset (A + B)).card :=
  finset_add_kneser_aux ((A + B).card + A.card) A B hA hB rfl

/-! ### Section 4: `s`-Fold Kneser Theorem and Subgroup-Index Corollary -/

/-- `nsum s D` is the `s`-fold pointwise sumset `D + D + ... + D` (`nsum 0 D = {0}`). -/
def nsum {G : Type*} [AddCommGroup G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | k + 1, D => D + nsum k D

lemma nsum_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) :
    nsum 0 D = {0} := rfl

lemma nsum_one {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) :
    nsum 1 D = D := by
  change D + {0} = D
  exact add_singleton_zero D

lemma nsum_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} (hD : D.Nonempty) (s : ℕ) : (nsum s D).Nonempty := by
  induction s with
  | zero => exact ⟨0, Finset.mem_singleton_self 0⟩
  | succ k ih => exact finset_nonempty_add hD ih

lemma zero_mem_nsum {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} (h0 : (0 : G) ∈ D) (s : ℕ) : (0 : G) ∈ nsum s D := by
  induction s with
  | zero => exact Finset.mem_singleton_self 0
  | succ k ih => exact Finset.mem_add.mpr ⟨0, h0, 0, ih, add_zero 0⟩

lemma nsum_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (H : AddSubgroup G) :
    ∀ s ≥ 1, nsum s (D + subgroupFinset H) = nsum s D + subgroupFinset H := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change nsum 1 (D + subgroupFinset H) = nsum 1 D + subgroupFinset H
      rw [nsum_one, nsum_one]
    | succ m =>
      have ihm := ih (by omega)
      change (D + subgroupFinset H) + nsum (m + 1) (D + subgroupFinset H) =
        (D + nsum (m + 1) D) + subgroupFinset H
      rw [ihm]
      calc (D + subgroupFinset H) + (nsum (m + 1) D + subgroupFinset H)
          = (D + nsum (m + 1) D) + (subgroupFinset H + subgroupFinset H) := by ac_rfl
        _ = (D + nsum (m + 1) D) + subgroupFinset H := by rw [subgroupFinset_add_self]

/-- **`s`-Fold Finite Kneser Theorem:** For nonempty `D : Finset G` and `s ≥ 1`,
`s * #(D + H) ≤ #(nsum s D) + (s - 1) * #H` where `H := addStabFinset (nsum s D)`. -/
theorem finset_nsum_kneser {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : ℕ) (hs : 1 ≤ s) :
    ∀ (D : Finset G), D.Nonempty →
      s * (D + addStabFinset (nsum s D)).card ≤
        (nsum s D).card + (s - 1) * (addStabFinset (nsum s D)).card := by
  induction s with
  | zero => omega
  | succ k ih =>
    intro D hD
    cases k with
    | zero =>
      change 1 * (D + addStabFinset (nsum 1 D)).card ≤
        (nsum 1 D).card + 0 * (addStabFinset (nsum 1 D)).card
      rw [nsum_one, one_mul, zero_mul, add_zero, add_addStabFinset_eq_self]
    | succ m =>
      set s := m + 1
      let H := addStab (nsum (s + 1) D)
      have hnsum_eq : nsum s (D + subgroupFinset H) = nsum s D + subgroupFinset H :=
        nsum_add_subgroupFinset D H s (by omega)
      have hStab_s : addStab (nsum s (D + subgroupFinset H)) = H := by
        rw [hnsum_eq]
        apply le_antisymm
        · have h1 : addStab (nsum s D + subgroupFinset H) ≤
              addStab (D + (nsum s D + subgroupFinset H)) :=
            addStab_le_addStab_add_right D (nsum s D + subgroupFinset H)
          have h2 : D + (nsum s D + subgroupFinset H) = nsum (s + 1) D := by
            change D + (nsum s D + subgroupFinset (addStab (D + nsum s D))) = D + nsum s D
            rw [← add_assoc]
            exact add_addStabFinset_eq_self (D + nsum s D)
          rwa [h2] at h1
        · apply le_addStab_of_add_subgroupFinset
          rw [add_assoc, subgroupFinset_add_self]
      have hDH_ne : (D + subgroupFinset H).Nonempty :=
        finset_nonempty_add hD ⟨0, zero_mem_subgroupFinset H⟩
      have hIH := ih (by omega) (D + subgroupFinset H) hDH_ne
      change s * ((D + subgroupFinset H) + subgroupFinset (addStab (nsum s (D + subgroupFinset H)))).card ≤
        (nsum s (D + subgroupFinset H)).card +
        (s - 1) * (subgroupFinset (addStab (nsum s (D + subgroupFinset H)))).card at hIH
      rw [hStab_s, hnsum_eq, add_assoc, subgroupFinset_add_self] at hIH
      have h2 : (D + subgroupFinset H).card + (nsum s D + subgroupFinset H).card ≤
          (nsum (s + 1) D).card + (subgroupFinset H).card :=
        finset_add_kneser D (nsum s D) hD (nsum_nonempty hD s)
      have hstep : (s + 1) * (D + subgroupFinset H).card =
          s * (D + subgroupFinset H).card + (D + subgroupFinset H).card := by ring
      have hstep2 : s * (subgroupFinset H).card =
          (s - 1) * (subgroupFinset H).card + (subgroupFinset H).card := by
        dsimp only [s]; simp [Nat.succ_mul]
      change (s + 1) * (D + subgroupFinset H).card ≤
        (nsum (s + 1) D).card + s * (subgroupFinset H).card
      linarith

/-- **Corollary (Subgroup-Index Bound):** If `0 ∈ D`, `s ≥ 1`, and
`2 * Fintype.card G ≤ s * D.card`, then `H := addStab (nsum s D)` satisfies:
(i) every element of `H` lies in `nsum s D`, and
(ii) `Fintype.card G ≤ (s - 1) * (addStabFinset (nsum s D)).card`. -/
theorem kneser_subgroup_index_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (s : ℕ) (h0 : (0 : G) ∈ D) (hs : 1 ≤ s)
    (hdens : 2 * Fintype.card G ≤ s * D.card) :
    (∀ g ∈ addStab (nsum s D), g ∈ nsum s D) ∧
    Fintype.card G ≤ (s - 1) * (addStabFinset (nsum s D)).card := by
  have hDne : D.Nonempty := ⟨0, h0⟩
  constructor
  · intro g hg
    have h0s : (0 : G) ∈ nsum s D := zero_mem_nsum h0 s
    have := (hg 0).mpr h0s
    simpa using this
  · have hK := finset_nsum_kneser s hs D hDne
    have hDle : D.card ≤ (D + addStabFinset (nsum s D)).card :=
      card_le_card_add_subgroupFinset D (addStab (nsum s D))
    have hsD_le : s * D.card ≤ s * (D + addStabFinset (nsum s D)).card :=
      Nat.mul_le_mul_left s hDle
    have hnsum_le : (nsum s D).card ≤ Fintype.card G := Finset.card_le_univ _
    omega

/-- In a finite abelian group `G`,
`Fintype.card (G ⧸ H) * (subgroupFinset H).card = Fintype.card G`. -/
lemma card_quotient_mul_card_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [Fintype (G ⧸ H)] :
    Fintype.card (G ⧸ H) * (subgroupFinset H).card = Fintype.card G := by
  classical
  have h1 := card_add_subgroupFinset_eq_card_image_mul (Finset.univ : Finset G) H
  have h_univ : (Finset.univ : Finset G) + subgroupFinset H = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    exact subset_add_subgroupFinset Finset.univ H
  have h_img : (Finset.univ : Finset G).image (QuotientAddGroup.mk' H) = Finset.univ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact QuotientAddGroup.mk'_surjective H q
  rw [h_univ, h_img, Finset.card_univ, Finset.card_univ] at h1
  convert h1.symm using 2

end Erdos338
