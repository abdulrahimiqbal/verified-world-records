import E757SevenThirteenths.Basic
import E757SevenThirteenths.TypeIIITable

/-!
# Type-A Elimination for Erdős #757 (`7/13`, `13τ ≤ 3n + 3m + c`)

Proves `E757SevenThirteenths.typeA_impossible`: a minimal counterexample `H ∈ 𝒦`
cannot be leafless (`¬ HasLeaf H`), hence every minimal counterexample must have a leaf.

Structure:
1. Lemmas 3 and 4(a, b) (adapted to `InK` via `no_light_bridge`, `No3Reg_insert_of_fresh`,
   and `No3Reg_insert_of_deg_lt_three`).
2. Self-contained 2-to-2 matching lemma and Lemma 5 (`deg H x ≤ 3`).
3. Type-III elimination (`lemma5_three_adj2`): at any deg-3 vertex `u` adjacent to a deg-2
   vertex `y`, `del H {u}` cannot be a single `(10, 7, 1, 4)` leafy-exceptional component
   (bridged to the kernel-verified `TypeIIICert` tables).
4. Lemma 6 (`lemma6_adj2`): every deg-3 vertex adjacent to a deg-2 vertex is Type II.
5. Lemma 8 (`lemma8`): no Type II vertex exists.
6. Lemma 9 (`lemma9_core`, `lemma9`) + `No3Reg` connectivity walk endgame → `False`.
-/

namespace E757SevenThirteenths

namespace TypeA

variable {α : Type*} [DecidableEq α]

/-! ### Private copies of basic helper lemmas from `Basic.lean` -/

lemma mem_verts_iff_exists {E : Finset (Finset α)} {x : α} :
    x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by
  simp [verts]

omit [DecidableEq α] in
lemma adjGraph_adj_iff {E : Finset (Finset α)} {x y : α} :
    (adjGraph E).Adj x y ↔ x ≠ y ∧ ∃ e ∈ E, x ∈ e ∧ y ∈ e := by
  rw [adjGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨e, he, hy, hx⟩ := h
      exact ⟨hne, e, he, hx, hy⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma all_edges_nonempty_insert {K : Finset (Finset α)} {f : Finset α}
    (hf : f.Nonempty) (hK : ∀ e ∈ K, e.Nonempty) : ∀ e ∈ insert f K, e.Nonempty := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · exact hf
  · exact hK e he

lemma tauSet_nonempty_of_edges_nonempty {K : Finset (Finset α)}
    (hne : ∀ e ∈ K, e.Nonempty) : ∃ T : Finset α, IsTauSet K T := by
  obtain ⟨T, hT, -⟩ := exists_tauSet hne
  exact ⟨T, hT⟩

lemma mem_nbrs {E : Finset (Finset α)} {y v : α} :
    v ∈ nbrs E y ↔ v ≠ y ∧ ∃ e ∈ E, y ∈ e ∧ v ∈ e := by
  unfold nbrs
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨hvy, e, he, hve⟩
    exact ⟨hvy, e, he.1, he.2, hve⟩
  · rintro ⟨hvy, e, he, hye, hve⟩
    exact ⟨hvy, e, ⟨he, hye⟩, hve⟩

lemma eq_of_two_common {H : Finset (Finset α)} (hL : IsL3 H) {e₁ e₂ : Finset α}
    (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) {a b : α} (hab : a ≠ b) (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁)
    (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra h
  have h1 := hL.linear e₁ h₁ e₂ h₂ h
  have hsub : ({a, b} : Finset α) ⊆ e₁ ∩ e₂ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ha₁, ha₂⟩
    · exact Finset.mem_inter.mpr ⟨hb₁, hb₂⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at h2
  omega

lemma triple_ne {H : Finset (Finset α)} (hL : IsL3 H) {a b c : α}
    (he : ({a, b, c} : Finset α) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h := hL.card3 _ he
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h2 : ({a, a, c} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, a} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, b} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]
      exact Finset.card_le_two
    omega

lemma exists_eq_triple {e : Finset α} {u : α} (he : e.card = 3) (hu : u ∈ e) :
    ∃ a b : α, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ e = {u, a, b} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨y, z, hxy, hxz, hyz, rfl⟩
  · refine ⟨x, z, Ne.symm hxy, hyz, hxz, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨x, y, Ne.symm hxz, Ne.symm hyz, hxy, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma exists_third {H : Finset (Finset α)} (hL : IsL3 H) {e : Finset α} (he : e ∈ H)
    {u v : α} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : ∃ w : α, u ≠ w ∧ v ≠ w ∧ e = {u, v, w} := by
  obtain ⟨a, b, hua, hub, hab, rfl⟩ := exists_eq_triple (hL.card3 e he) hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b, hub, hab, rfl⟩
  · refine ⟨a, hua, Ne.symm hab, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma sum_deg_eq {H : Finset (Finset α)} (hL : IsL3 H) :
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

lemma mem_verts_of_deg_pos {H : Finset (Finset α)} {u : α} (hu : 0 < deg H u) :
    u ∈ verts H := by
  have h : 0 < (H.filter (u ∈ ·)).card := hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  obtain ⟨heH, hue⟩ := Finset.mem_filter.mp he
  exact mem_verts_of_mem heH hue

/-! ### Section 1: Lemma 3 and Lemma 4(a, b) -/

lemma comp_subset {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) : C ⊆ H := by
  intro g hg
  exact (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).1

lemma x_not_mem_of_mem_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ C) : x ∉ g := by
  intro hxg
  have hd : Disjoint g ({x} : Finset α) :=
    (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).2
  exact Finset.disjoint_left.mp hd hxg (Finset.mem_singleton_self x)

lemma x_not_mem_verts_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    x ∉ verts C := by
  intro hx
  obtain ⟨g, hg, hxg⟩ := mem_verts_iff_exists.mp hx
  exact x_not_mem_of_mem_comp hC hg hxg

lemma comp_or_x {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ H) (hgC : ¬ Disjoint g (verts C)) : g ∈ C ∨ x ∈ g := by
  by_cases hxg : x ∈ g
  · exact Or.inr hxg
  · left
    exact (isClosedIn_of_mem_comps hC).2 g
      (Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩) hgC

lemma mem_comp_of_nonterm {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ H) {u : α} (hug : u ∈ g) (huC : u ∈ verts C)
    (hu : u ∉ terms H C x) : g ∈ C := by
  by_contra hgC
  rcases comp_or_x hC hg (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
  · exact hgC h
  · apply hu
    have hux : u ≠ x := fun h' => x_not_mem_verts_comp hC (h' ▸ huC)
    exact Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hg, h, hug⟩⟩

lemma lemma3_zero {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x}))
    (hnone : ∀ g ∈ H, x ∈ g → Disjoint g (verts C)) : False := by
  have hne := InK.edges_nonempty hH.1
  have hcl := isClosedIn_of_mem_comps hC
  have hCH : C ⊆ H := comp_subset hC
  have hclH : IsClosedIn H C := by
    refine ⟨hCH, fun g hg hmeet => ?_⟩
    have hxg : x ∉ g := fun hxg => hmeet (hnone g hg hxg)
    exact hcl.2 g (Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩) hmeet
  have hdisj : Disjoint (verts C) (verts (H \ C)) := by
    rw [Finset.disjoint_left]
    intro w hwC hwR
    obtain ⟨g, hgR, hwg⟩ := mem_verts_iff_exists.mp hwR
    exact (Finset.mem_sdiff.mp hgR).2
      (hclH.2 g (Finset.mem_sdiff.mp hgR).1 (Finset.not_disjoint_iff.mpr ⟨w, hwg, hwC⟩))
  obtain ⟨g₀, hg₀, hxg₀⟩ := mem_verts_iff_exists.mp hx
  have hg₀R : g₀ ∈ H \ C := Finset.mem_sdiff.mpr ⟨hg₀, fun h => x_not_mem_of_mem_comp hC h hxg₀⟩
  have hnc := ncomp_union_of_disjoint hdisj
  rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hC] at hnc
  have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg)) ⟨g₀, hg₀R⟩
  omega

lemma lemma3_one {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) (hmeet : ¬ Disjoint e (verts C))
    (honly : ∀ g ∈ H, x ∈ g → ¬ Disjoint g (verts C) → g = e) : False := by
  have heC : e ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe
  refine no_light_bridge hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero
    (comp_subset hC) (ncomp_of_mem_comps hC) hCl he heC hmeet ?_
  intro g hg hgm
  rcases comp_or_x hC hg hgm with h | h
  · exact Or.inl h
  · exact Or.inr (honly g hg h hgm)

/-- Lemma 3: a light component of `H - x` meets at least two edges through `x`. -/
lemma lemma3 {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) :
    2 ≤ (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card := by
  by_contra hlt
  have hle : (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · apply lemma3_zero hH hx hC
    intro g hg hxg
    by_contra hgm
    have hmem : g ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) :=
      Finset.mem_filter.mpr ⟨hg, hxg, hgm⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    simp at hmem
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hemem : e ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) := by
      rw [he]
      exact Finset.mem_singleton_self e
    obtain ⟨heH, hxe, hmeet⟩ := Finset.mem_filter.mp hemem
    apply lemma3_one hH hC hCl heH hxe hmeet
    intro g hg hxg hgm
    have hmem : g ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) :=
      Finset.mem_filter.mpr ⟨hg, hxg, hgm⟩
    rw [he] at hmem
    exact Finset.mem_singleton.mp hmem

lemma terms_subset_verts_sdiff {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    terms H C x ⊆ verts (H \ C) := by
  intro p hp
  obtain ⟨-, e, he, hxe, hpe⟩ := mem_nbrs.mp (Finset.mem_inter.mp hp).2
  have heC : e ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe
  exact mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨he, heC⟩) hpe

lemma inter_verts_sdiff_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    verts (H \ C) ∩ verts C = terms H C x := by
  ext u
  constructor
  · intro hu
    obtain ⟨huD, huC⟩ := Finset.mem_inter.mp hu
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp huD
    obtain ⟨hgH, hgC⟩ := Finset.mem_sdiff.mp hg
    rcases comp_or_x hC hgH (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
    · exact absurd h hgC
    · have hux : u ≠ x := fun h' => x_not_mem_verts_comp hC (h' ▸ huC)
      exact Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hgH, h, hug⟩⟩
  · intro hu
    exact Finset.mem_inter.mpr ⟨terms_subset_verts_sdiff hC hu, (Finset.mem_inter.mp hu).1⟩

lemma card_verts_sdiff_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    (verts (H \ C)).card + (verts C).card = (verts H).card + (terms H C x).card := by
  have hU : verts (H \ C) ∪ verts C = verts H := by
    rw [← verts_union, Finset.sdiff_union_of_subset (comp_subset hC)]
  have h := Finset.card_union_add_card_inter (verts (H \ C)) (verts C)
  rw [hU, inter_verts_sdiff_comp hC] at h
  omega

lemma ncomp_sdiff_comp {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hC : C ∈ comps (del H {x})) : ncomp (H \ C) = 1 := by
  have hc := MinCounter.ncomp_eq_one hH
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀C : e₀ ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe₀
  have hxD : x ∈ verts (H \ C) := mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨he₀, he₀C⟩) hxe₀
  apply ncomp_eq_one_of_reachable hxD
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
  have hvH : v ∈ verts H := mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hve
  have hsep : ∀ g ∈ H, ∀ u ∈ g, u ∈ verts (H \ C) → u ∉ insert x (terms H C x) →
      g ∈ H \ C := by
    intro g hg u hug hu hnot
    refine Finset.mem_sdiff.mpr ⟨hg, fun hgC => hnot ?_⟩
    have huC : u ∈ verts C := mem_verts_of_mem hgC hug
    have hu2 : u ∈ verts (H \ C) ∩ verts C := Finset.mem_inter.mpr ⟨hu, huC⟩
    rw [inter_verts_sdiff_comp hC] at hu2
    exact Finset.mem_insert_of_mem hu2
  obtain ⟨s, hs, -, hvs⟩ := exists_reach_of_sep hsep hv (Finset.mem_insert_self x _)
    (reachable_of_ncomp_one hc hvH hx)
  rcases Finset.mem_insert.mp hs with rfl | hsT
  · exact hvs.symm
  · obtain ⟨-, e', he', hxe', hse'⟩ := mem_nbrs.mp (Finset.mem_inter.mp hsT).2
    have he'C : e' ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe'
    have hD : e' ∈ H \ C := Finset.mem_sdiff.mpr ⟨he', he'C⟩
    exact (hvs.trans (reachable_of_mem_edge hD hse' hxe')).symm

lemma tau_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {f : Finset α} (hfne : f.Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    tau H + 1 ≤ tau (insert f (H \ C)) + tau C := by
  have hCH : C ⊆ H := comp_subset hC
  have hCL : IsLight C := ⟨InK.mono hH.1 hCH, ncomp_of_mem_comps hC, hCl⟩
  have hm : C.card ≤ H.card := Finset.card_le_card hCH
  have hneH := InK.edges_nonempty hH.1
  have hne' : ∀ e ∈ insert f (H \ C), e.Nonempty := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hfne
    · exact hneH e (Finset.mem_sdiff.mp he').1
  obtain ⟨T', hT', -⟩ := exists_tauSet hne'
  have hTf : (f ∩ T').Nonempty := hT'.1 f (Finset.mem_insert_self f _)
  have hTg : ∀ g ∈ H, g ∉ C → (g ∩ T').Nonempty := fun g hg hgC =>
    hT'.1 g (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hg, hgC⟩))
  by_cases hS : (T' ∩ terms H C x).Nonempty
  · obtain ⟨TS, hTS, hSTS, hTScard⟩ := IsLight.exists_transversal_superset hH hCL hm
      (fun v hv => (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1) hS
    have htr : IsTransversal H ((T' \ terms H C x) ∪ TS) := by
      intro g hg
      by_cases hgC : g ∈ C
      · obtain ⟨u, hu⟩ := hTS g hgC
        rw [Finset.mem_inter] at hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _ hu.2⟩⟩
      · obtain ⟨u, hu⟩ := hTg g hg hgC
        rw [Finset.mem_inter] at hu
        by_cases huP : u ∈ terms H C x
        · exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _
            (hSTS (Finset.mem_inter.mpr ⟨hu.2, huP⟩))⟩⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hu.2, huP⟩)⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_union_le (T' \ terms H C x) TS
    have h3 := Finset.card_sdiff_add_card_inter T' (terms H C x)
    rw [hT'.2] at h3
    change TS.card + 1 ≤ tau C + (T' ∩ terms H C x).card at hTScard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨t, ht⟩ := hTf
    rw [Finset.mem_inter] at ht
    have htP : t ∉ terms H C x := fun h => by
      have h' : t ∈ T' ∩ terms H C x := Finset.mem_inter.mpr ⟨ht.2, h⟩
      rw [hS] at h'
      simp at h'
    have htH : t ∉ verts H := hfresh t ht.1 htP
    obtain ⟨TC, hTC, -⟩ := exists_tauSet (fun e he => hneH e (hCH he))
    have htr : IsTransversal H (T'.erase t ∪ TC) := by
      intro g hg
      by_cases hgC : g ∈ C
      · obtain ⟨u, hu⟩ := hTC.1 g hgC
        rw [Finset.mem_inter] at hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _ hu.2⟩⟩
      · obtain ⟨u, hu⟩ := hTg g hg hgC
        rw [Finset.mem_inter] at hu
        have hut : u ≠ t := fun h => htH (h ▸ mem_verts_of_mem hg hu.1)
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hut, hu.2⟩)⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_union_le (T'.erase t) TC
    have h3 := Finset.card_erase_of_mem ht.2
    have h4 : 0 < T'.card := Finset.card_pos.mpr ⟨t, ht.2⟩
    rw [hT'.2] at h3 h4
    rw [hTC.2] at h2
    omega

lemma card_verts_glue {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) {f : Finset α}
    (hPf : terms H C x ⊆ f) (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    (verts (insert f (H \ C))).card + (terms H C x).card = (verts (H \ C)).card + f.card := by
  have hI : f ∩ verts (H \ C) = terms H C x := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvf, hvD⟩ := Finset.mem_inter.mp hv
      by_contra hvT
      apply hfresh v hvf hvT
      obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvD
      exact mem_verts_of_mem (Finset.mem_sdiff.mp hg).1 hvg
    · intro hv
      exact Finset.mem_inter.mpr ⟨hPf hv, terms_subset_verts_sdiff hC hv⟩
  rw [verts_insert]
  have h := Finset.card_union_add_card_inter f (verts (H \ C))
  rw [hI] at h
  omega

lemma glue_not_mem {H C : Finset (Finset α)} {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) {f : Finset α} (hPne : (terms H C x).Nonempty)
    (hPf : terms H C x ⊆ f) (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) : f ∉ H \ C := by
  intro hf
  obtain ⟨hfH, hfC⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨p, hp⟩ := hPne
  have hpC : p ∈ verts C := (Finset.mem_inter.mp hp).1
  rcases comp_or_x hC hfH (Finset.not_disjoint_iff.mpr ⟨p, hPf hp, hpC⟩) with h | h
  · exact hfC h
  · have hxT : x ∉ terms H C x := fun h' =>
      x_not_mem_verts_comp hC (Finset.mem_inter.mp h').1
    exact hfresh x h hxT hx

lemma phi_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {f : Finset α} (hfc : f.card = 3)
    (hPf : terms H C x ⊆ f) (hPne : (terms H C x).Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    phi (insert f (H \ C)) ≤ phi H - phi C := by
  have hfne : f.Nonempty := Finset.card_pos.mp (by omega)
  have hCH := comp_subset hC
  have htau := tau_glue hH hC hCl hfne hfresh
  have hv1 := card_verts_glue hC hPf hfresh
  have hv2 := card_verts_sdiff_comp hC
  have hm1 : (insert f (H \ C)).card = (H \ C).card + 1 :=
    Finset.card_insert_of_notMem (glue_not_mem hx hC hPne hPf hfresh)
  have hm2 := Finset.card_sdiff_add_card_eq_card hCH
  obtain ⟨p, hp⟩ := hPne
  have hc1 : ncomp (insert f (H \ C)) = 1 :=
    ncomp_insert_of_meets (ncomp_sdiff_comp hH hx hC)
      ⟨p, Finset.mem_inter.mpr ⟨hPf hp, terms_subset_verts_sdiff hC hp⟩⟩
  have hc2 := ncomp_of_mem_comps hC
  have hc3 := MinCounter.ncomp_eq_one hH
  unfold phi
  omega

lemma glue_not_InK {H C : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    {x : α} (hx : x ∈ verts H) (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {f : Finset α} (hfc : f.card = 3) (hPf : terms H C x ⊆ f) (hPne : (terms H C x).Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) (h2 : 2 ≤ C.card) :
    ¬ InK (insert f (H \ C)) := by
  intro hK
  have hCH := comp_subset hC
  have hm1 : (insert f (H \ C)).card = (H \ C).card + 1 :=
    Finset.card_insert_of_notMem (glue_not_mem hx hC hPne hPf hfresh)
  have hm2 := Finset.card_sdiff_add_card_eq_card hCH
  have h0 := hH.phi_nonneg_lt hK (by omega)
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀D : e₀ ∈ H \ C :=
    Finset.mem_sdiff.mpr ⟨he₀, fun h => x_not_mem_of_mem_comp hC h hxe₀⟩
  have hDpos : 0 < (H \ C).card := Finset.card_pos.mpr ⟨e₀, he₀D⟩
  have hC0 := hH.phi_nonneg_lt (InK.mono hH.1 hCH) (by omega)
  have hle := phi_glue hH hx hC hCl hfc hPf hPne hfresh
  linarith

lemma IsL3_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {f : Finset α} (hfc : f.card = 3)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H)
    (hone : ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1) : IsL3 (insert f (H \ C)) := by
  have hL : IsL3 (H \ C) := (InK.mono hH.1 Finset.sdiff_subset).1
  refine IsL3_insert hL hfc ?_
  intro e he
  obtain ⟨heH, heC⟩ := Finset.mem_sdiff.mp he
  have hsub : e ∩ f ⊆ e ∩ terms H C x := by
    intro v hv
    obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_inter.mpr ⟨hve, ?_⟩
    by_contra hvT
    exact hfresh v hvf hvT (mem_verts_of_mem heH hve)
  refine (Finset.card_le_card hsub).trans ?_
  by_cases hne : (e ∩ terms H C x).Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨hve, hvT⟩ := Finset.mem_inter.mp hv
    rcases comp_or_x hC heH
        (Finset.not_disjoint_iff.mpr ⟨v, hve, (Finset.mem_inter.mp hvT).1⟩) with h | h
    · exact absurd h heC
    · exact hone e heH h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma lemma4_sep {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {p p' : α}
    (hP : terms H C x = {p, p'}) {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) :
    ¬ (p ∈ e ∧ p' ∈ e) := by
  rintro ⟨hpe, hp'e⟩
  have h3 := lemma3 hH hx hC hCl
  have hsub : H.filter (fun e' => x ∈ e' ∧ ¬ Disjoint e' (verts C)) ⊆ {e} := by
    intro g hg
    obtain ⟨hgH, hxg, hgC⟩ := Finset.mem_filter.mp hg
    obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hgC
    have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
    have huT : u ∈ terms H C x :=
      Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hgH, hxg, hug⟩⟩
    rw [hP] at huT
    have hue : u ∈ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with h | h
      · rw [h]; exact hpe
      · rw [h]; exact hp'e
    exact Finset.mem_singleton.mpr
      (eq_of_two_common hH.1.1 hgH he (Ne.symm hux) hxg hug hxe hue)
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h4
  omega

/-- Lemma 4(a): a light component with exactly two terminals is a single edge. -/
lemma lemma4a [Infinite α] {H C : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    {x : α} (hx : x ∈ verts H) (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {p p' : α} (hpp' : p ≠ p') (hP : terms H C x = {p, p'}) :
    ∃ c ∈ H, C = {c} ∧ p ∈ c ∧ p' ∈ c := by
  have hCH : C ⊆ H := comp_subset hC
  have hpT : p ∈ terms H C x := by rw [hP]; simp
  have hp'T : p' ∈ terms H C x := by rw [hP]; simp
  by_cases h2 : 2 ≤ C.card
  · exfalso
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (verts H)
    have hvH : ∀ v ∈ terms H C x, v ∈ verts H := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp (Finset.mem_inter.mp hv).1
      exact mem_verts_of_mem (hCH he) hve
    have hzp : z ≠ p := fun h => hz (h ▸ hvH p hpT)
    have hzp' : z ≠ p' := fun h => hz (h ▸ hvH p' hp'T)
    have hcard : ({p, p', z} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, p', z, hpp', hzp.symm, hzp'.symm, rfl⟩
    have hPf : terms H C x ⊆ {p, p', z} := by
      rw [hP]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    have hPne : (terms H C x).Nonempty := ⟨p, hpT⟩
    have hfresh : ∀ v ∈ ({p, p', z} : Finset α), v ∉ terms H C x → v ∉ verts H := by
      intro v hv hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd hpT hvT
      · exact absurd hp'T hvT
      · exact hz
    have hone : ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1 := by
      intro e he hxe
      have hsep := lemma4_sep hH hx hC hCl hP he hxe
      rw [hP]
      by_cases hpe : p ∈ e
      · have hp'e : p' ∉ e := fun h => hsep ⟨hpe, h⟩
        calc (e ∩ {p, p'}).card ≤ ({p} : Finset α).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with ⟨hve, rfl | rfl⟩
              · rfl
              · exact absurd hve hp'e
          _ = 1 := Finset.card_singleton p
      · calc (e ∩ {p, p'}).card ≤ ({p'} : Finset α).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with ⟨hve, rfl | rfl⟩
              · exact absurd hve hpe
              · rfl
          _ = 1 := Finset.card_singleton p'
    have hzD : z ∉ verts (H \ C) := fun h => by
      obtain ⟨e, he, hze⟩ := mem_verts_iff_exists.mp h
      exact hz (mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hze)
    have hF : F7Free (insert {p, p', z} (H \ C)) :=
      F7Free_insert_of_fresh (InK.mono hH.1 Finset.sdiff_subset).2.1 (by simp) hzD
    have hR : No3Reg (insert {p, p', z} (H \ C)) :=
      No3Reg_insert_of_fresh (InK.mono hH.1 Finset.sdiff_subset).2.2 (by simp) hzD
    exact glue_not_InK hH hneg hx hC hCl hcard hPf hPne hfresh h2
      ⟨IsL3_glue hH hC hcard hfresh hone, hF, hR⟩
  · have hC1 : C.card = 1 := by
      have := Finset.card_pos.mpr (nonempty_of_mem_comps hC)
      omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
    have hcv : ∀ v ∈ terms H {c} x, v ∈ c := by
      intro v hv
      have hv' := (Finset.mem_inter.mp hv).1
      simpa [verts] using hv'
    exact ⟨c, hCH (Finset.mem_singleton_self c), rfl, hcv p hpT, hcv p' hp'T⟩

lemma deg_eq_one_of_single {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {c : Finset α} (hc : C = {c}) {z : α} (hzc : z ∈ c) (hz : z ∉ terms H C x) : deg H z = 1 := by
  have hcC : c ∈ C := by rw [hc]; exact Finset.mem_singleton_self c
  have hzC : z ∈ verts C := mem_verts_of_mem hcC hzc
  unfold deg
  have hfil : H.filter (z ∈ ·) = {c} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hzg⟩
      have h := mem_comp_of_nonterm hC hg hzg hzC hz
      rw [hc] at h
      exact Finset.mem_singleton.mp h
    · rintro rfl
      exact ⟨comp_subset hC hcC, hzc⟩
  rw [hfil, Finset.card_singleton]

lemma deg_eq_two_of_single {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {c : Finset α} (hc : C = {c}) {p : α}
    (hp : p ∈ terms H C x) : deg H p = 2 := by
  have hL := hH.1.1
  have hcC : c ∈ C := by rw [hc]; exact Finset.mem_singleton_self c
  have hcH : c ∈ H := comp_subset hC hcC
  obtain ⟨hpC, hpN⟩ := Finset.mem_inter.mp hp
  obtain ⟨hpx, ep, hep, hxep, hpep⟩ := mem_nbrs.mp hpN
  have hpc : p ∈ c := by
    have h := hpC
    rw [hc] at h
    simpa [verts] using h
  have hcep : c ≠ ep := fun h => x_not_mem_of_mem_comp hC hcC (h ▸ hxep)
  unfold deg
  have hfil : H.filter (p ∈ ·) = {c, ep} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hpg⟩
      rcases comp_or_x hC hg (Finset.not_disjoint_iff.mpr ⟨p, hpg, hpC⟩) with h | h
      · rw [hc] at h
        exact Or.inl (Finset.mem_singleton.mp h)
      · exact Or.inr (eq_of_two_common hL hg hep (Ne.symm hpx) h hpg hxep hpep)
    · rintro (rfl | rfl)
      · exact ⟨hcH, hpc⟩
      · exact ⟨hep, hpep⟩
  rw [hfil, Finset.card_pair hcep]

lemma f7_two_edges {g : Fin 7 → α} (hg : Function.Injective g) {E : Finset α}
    (hE : E ∈ f7edges g) {v : α} (hv : v ∈ E) : ∃ E' ∈ f7edges g, E' ≠ E ∧ v ∈ E' := by
  have key : ∀ {E E' : Finset α} {w : α}, w ∈ E' → w ∉ E → E' ≠ E :=
    fun hw hwE h => hwE (h ▸ hw)
  simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 3) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 3) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 4) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 2) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 2) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 5, g 6}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 5, g 6}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩

lemma f7_card_le (g : Fin 7 → α) : (f7edges g).card ≤ 5 := by
  unfold f7edges
  have h1 := Finset.card_insert_le ({g 0, g 1, g 2} : Finset α)
    {{g 0, g 3, g 4}, {g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h2 := Finset.card_insert_le ({g 0, g 3, g 4} : Finset α)
    {{g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h3 := Finset.card_insert_le ({g 0, g 5, g 6} : Finset α)
    {{g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h4 := Finset.card_insert_le ({g 1, g 3, g 5} : Finset α) {{g 2, g 4, g 6}}
  have h5 := Finset.card_singleton ({g 2, g 4, g 6} : Finset α)
  omega

lemma exists_copy_of_not_F7Free {K : Finset (Finset α)} (h : ¬ F7Free K) :
    ∃ g : Fin 7 → α, Function.Injective g ∧ f7edges g ⊆ K := by
  by_contra hno
  apply h
  intro g hg hall
  apply hno
  refine ⟨g, hg, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hall
  intro E hE
  simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma not_subset_of_F7Free {K : Finset (Finset α)} (hK : F7Free K) {g : Fin 7 → α}
    (hg : Function.Injective g) : ¬ f7edges g ⊆ K := by
  intro h
  exact hK g hg ⟨h (by simp [f7edges]), h (by simp [f7edges]), h (by simp [f7edges]),
    h (by simp [f7edges]), h (by simp [f7edges])⟩

lemma fifth_edge {A : Finset (Finset α)} (hA5 : A.card ≤ 5)
    (hA2 : ∀ E ∈ A, ∀ v ∈ E, ∃ E' ∈ A, E' ≠ E ∧ v ∈ E')
    {P e₁ e₂ e₃ : Finset α} (hP : P ∈ A) (h₁ : e₁ ∈ A) (h₂ : e₂ ∈ A) (h₃ : e₃ ∈ A)
    (hP₁ : P ≠ e₁) (hP₂ : P ≠ e₂) (hP₃ : P ≠ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) {r₁ r₂ r₃ : α} (hr₁ : r₁ ∈ e₁) (hr₂ : r₂ ∈ e₂) (hr₃ : r₃ ∈ e₃)
    (hr₁' : r₁ ∉ P ∧ r₁ ∉ e₂ ∧ r₁ ∉ e₃) (hr₂' : r₂ ∉ P ∧ r₂ ∉ e₁ ∧ r₂ ∉ e₃)
    (hr₃' : r₃ ∉ P ∧ r₃ ∉ e₁ ∧ r₃ ∉ e₂) :
    ∃ q ∈ A, r₁ ∈ q ∧ r₂ ∈ q ∧ r₃ ∈ q := by
  obtain ⟨q₁, hq₁A, hq₁e, hrq₁⟩ := hA2 e₁ h₁ r₁ hr₁
  obtain ⟨q₂, hq₂A, hq₂e, hrq₂⟩ := hA2 e₂ h₂ r₂ hr₂
  obtain ⟨q₃, hq₃A, hq₃e, hrq₃⟩ := hA2 e₃ h₃ r₃ hr₃
  have hSA : ({P, e₁, e₂, e₃} : Finset (Finset α)) ⊆ A := by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption
  have hS4 : ({P, e₁, e₂, e₃} : Finset (Finset α)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hP₁, hP₂, hP₃]),
      Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
  have hle : (A \ {P, e₁, e₂, e₃}).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    omega
  have hout : ∀ q ∈ A, q ≠ P → q ≠ e₁ → q ≠ e₂ → q ≠ e₃ → q ∈ A \ {P, e₁, e₂, e₃} := by
    intro q hq h0 h1 h2 h3
    refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0, h1, h2, h3⟩
  have hq₁ := hout q₁ hq₁A (fun h => hr₁'.1 (h ▸ hrq₁)) hq₁e
    (fun h => hr₁'.2.1 (h ▸ hrq₁)) (fun h => hr₁'.2.2 (h ▸ hrq₁))
  have hq₂ := hout q₂ hq₂A (fun h => hr₂'.1 (h ▸ hrq₂)) (fun h => hr₂'.2.1 (h ▸ hrq₂))
    hq₂e (fun h => hr₂'.2.2 (h ▸ hrq₂))
  have hq₃ := hout q₃ hq₃A (fun h => hr₃'.1 (h ▸ hrq₃)) (fun h => hr₃'.2.1 (h ▸ hrq₃))
    (fun h => hr₃'.2.2 (h ▸ hrq₃)) hq₃e
  have e12 : q₁ = q₂ := Finset.card_le_one.mp hle q₁ hq₁ q₂ hq₂
  have e13 : q₁ = q₃ := Finset.card_le_one.mp hle q₁ hq₁ q₃ hq₃
  exact ⟨q₁, hq₁A, hrq₁, e12 ▸ hrq₂, e13 ▸ hrq₃⟩

lemma terms_le_one_of_three {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {p₁ p₂ p₃ r₁ r₂ r₃ : α}
    (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃}) :
    ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1 := by
  have hL := hH.1.1
  have hTx : ∀ v ∈ terms H C x, v ≠ x := fun v hv => (mem_nbrs.mp (Finset.mem_inter.mp hv).2).1
  have hp₁ : p₁ ≠ x := hTx p₁ (by rw [hP]; simp)
  have hp₂ : p₂ ≠ x := hTx p₂ (by rw [hP]; simp)
  have hp₃ : p₃ ≠ x := hTx p₃ (by rw [hP]; simp)
  intro e he hxe
  have hu₁ : p₁ ∈ e → e = {x, p₁, r₁} := fun h =>
    eq_of_two_common hL he he₁ (Ne.symm hp₁) hxe h (by simp) (by simp)
  have hu₂ : p₂ ∈ e → e = {x, p₂, r₂} := fun h =>
    eq_of_two_common hL he he₂ (Ne.symm hp₂) hxe h (by simp) (by simp)
  have hu₃ : p₃ ∈ e → e = {x, p₃, r₃} := fun h =>
    eq_of_two_common hL he he₃ (Ne.symm hp₃) hxe h (by simp) (by simp)
  rw [hP]
  by_contra hlt
  have htwo : 1 < (e ∩ ({p₁, p₂, p₃} : Finset α)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  obtain ⟨hae, ha'⟩ := ha
  obtain ⟨hbe, hb'⟩ := hb
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  all_goals first
    | exact hab rfl
    | exact h₁₂ ((hu₁ hae).symm.trans (hu₂ hbe))
    | exact h₁₂ ((hu₁ hbe).symm.trans (hu₂ hae))
    | exact h₁₃ ((hu₁ hae).symm.trans (hu₃ hbe))
    | exact h₁₃ ((hu₁ hbe).symm.trans (hu₃ hae))
    | exact h₂₃ ((hu₂ hae).symm.trans (hu₃ hbe))
    | exact h₂₃ ((hu₂ hbe).symm.trans (hu₃ hae))

lemma lemma4b_r {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {p₁ p₂ p₃ r₁ r₂ r₃ : α}
    (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃})
    (hnF : ¬ F7Free (insert {p₁, p₂, p₃} (H \ C))) : ({r₁, r₂, r₃} : Finset α) ∈ H := by
  have hL : IsL3 H := hH.1.1
  have hPC : ∀ v ∈ ({p₁, p₂, p₃} : Finset α), v ∈ verts C := by
    intro v hv
    rw [← hP] at hv
    exact (Finset.mem_inter.mp hv).1
  obtain ⟨hxp₁, hxr₁, hpr₁⟩ := triple_ne hL he₁
  obtain ⟨hxp₂, hxr₂, hpr₂⟩ := triple_ne hL he₂
  obtain ⟨hxp₃, hxr₃, hpr₃⟩ := triple_ne hL he₃
  have hu₁ : ∀ g ∈ H, x ∈ g → p₁ ∈ g → g = {x, p₁, r₁} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₁ hxp₁ hxg hpg (by simp) (by simp)
  have hu₂ : ∀ g ∈ H, x ∈ g → p₂ ∈ g → g = {x, p₂, r₂} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₂ hxp₂ hxg hpg (by simp) (by simp)
  have hu₃ : ∀ g ∈ H, x ∈ g → p₃ ∈ g → g = {x, p₃, r₃} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₃ hxp₃ hxg hpg (by simp) (by simp)
  obtain ⟨g, hg, hA⟩ := exists_copy_of_not_F7Free hnF
  have hPA : ({p₁, p₂, p₃} : Finset α) ∈ f7edges g := by
    by_contra hPA
    apply not_subset_of_F7Free hH.1.2.1 hg
    intro E hE
    rcases Finset.mem_insert.mp (hA hE) with h | h
    · exact absurd (h ▸ hE) hPA
    · exact (Finset.mem_sdiff.mp h).1
  have hek : ∀ p ∈ ({p₁, p₂, p₃} : Finset α), ∃ E ∈ f7edges g, E ∈ H ∧ x ∈ E ∧ p ∈ E := by
    intro p hp
    obtain ⟨E, hE, hEP, hpE⟩ := f7_two_edges hg hPA hp
    rcases Finset.mem_insert.mp (hA hE) with h | h
    · exact absurd h hEP
    · have hEH := (Finset.mem_sdiff.mp h).1
      rcases comp_or_x hC hEH (Finset.not_disjoint_iff.mpr ⟨p, hpE, hPC p hp⟩) with h' | h'
      · exact absurd h' (Finset.mem_sdiff.mp h).2
      · exact ⟨E, hE, hEH, h', hpE⟩
  obtain ⟨E₁, hE₁, hE₁H, hxE₁, hpE₁⟩ := hek p₁ (by simp)
  obtain ⟨E₂, hE₂, hE₂H, hxE₂, hpE₂⟩ := hek p₂ (by simp)
  obtain ⟨E₃, hE₃, hE₃H, hxE₃, hpE₃⟩ := hek p₃ (by simp)
  rw [hu₁ E₁ hE₁H hxE₁ hpE₁] at hE₁
  rw [hu₂ E₂ hE₂H hxE₂ hpE₂] at hE₂
  rw [hu₃ E₃ hE₃H hxE₃ hpE₃] at hE₃
  have hxP : x ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxp₁, hxp₂, hxp₃⟩
  have hP₁ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₁, r₁} := fun h => hxP (h ▸ by simp)
  have hP₂ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₂, r₂} := fun h => hxP (h ▸ by simp)
  have hP₃ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₃, r₃} := fun h => hxP (h ▸ by simp)
  have hsame : ∀ {e e' : Finset α}, e ∈ H → e' ∈ H → x ∈ e → x ∈ e' → ∀ {v : α}, v ≠ x →
      v ∈ e → v ∈ e' → e = e' := by
    intro e e' he he' hxe hxe' v hv hve hve'
    exact eq_of_two_common hL he he' (Ne.symm hv) hxe hve hxe' hve'
  have n₁₂ : r₁ ∉ ({x, p₂, r₂} : Finset α) := fun h =>
    h₁₂ (hsame he₁ he₂ (by simp) (by simp) (Ne.symm hxr₁) (by simp) h)
  have n₁₃ : r₁ ∉ ({x, p₃, r₃} : Finset α) := fun h =>
    h₁₃ (hsame he₁ he₃ (by simp) (by simp) (Ne.symm hxr₁) (by simp) h)
  have n₂₁ : r₂ ∉ ({x, p₁, r₁} : Finset α) := fun h =>
    h₁₂ (hsame he₁ he₂ (by simp) (by simp) (Ne.symm hxr₂) h (by simp))
  have n₂₃ : r₂ ∉ ({x, p₃, r₃} : Finset α) := fun h =>
    h₂₃ (hsame he₂ he₃ (by simp) (by simp) (Ne.symm hxr₂) (by simp) h)
  have n₃₁ : r₃ ∉ ({x, p₁, r₁} : Finset α) := fun h =>
    h₁₃ (hsame he₁ he₃ (by simp) (by simp) (Ne.symm hxr₃) h (by simp))
  have n₃₂ : r₃ ∉ ({x, p₂, r₂} : Finset α) := fun h =>
    h₂₃ (hsame he₂ he₃ (by simp) (by simp) (Ne.symm hxr₃) h (by simp))
  have m₁ : r₁ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hpr₁ h.symm, fun h => h₁₂ ?_, fun h => h₁₃ ?_⟩
    · exact hu₂ _ he₁ (by simp) (by rw [← h]; simp)
    · exact hu₃ _ he₁ (by simp) (by rw [← h]; simp)
  have m₂ : r₂ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h₁₂ ?_, fun h => hpr₂ h.symm, fun h => h₂₃ ?_⟩
    · exact (hu₁ _ he₂ (by simp) (by rw [← h]; simp)).symm
    · exact hu₃ _ he₂ (by simp) (by rw [← h]; simp)
  have m₃ : r₃ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h₁₃ ?_, fun h => h₂₃ ?_, fun h => hpr₃ h.symm⟩
    · exact (hu₁ _ he₃ (by simp) (by rw [← h]; simp)).symm
    · exact (hu₂ _ he₃ (by simp) (by rw [← h]; simp)).symm
  obtain ⟨q, hqA, hr₁q, hr₂q, hr₃q⟩ := fifth_edge (f7_card_le g)
    (fun E hE v hv => f7_two_edges hg hE hv) hPA hE₁ hE₂ hE₃ hP₁ hP₂ hP₃ h₁₂ h₁₃ h₂₃
    (by simp) (by simp) (by simp) ⟨m₁, n₁₂, n₁₃⟩ ⟨m₂, n₂₁, n₂₃⟩ ⟨m₃, n₃₁, n₃₂⟩
  have hqH : q ∈ H := by
    rcases Finset.mem_insert.mp (hA hqA) with h | h
    · exact absurd (h ▸ hr₁q) m₁
    · exact (Finset.mem_sdiff.mp h).1
  have hr12 : r₁ ≠ r₂ := fun h => n₁₂ (by rw [h]; simp)
  have hr13 : r₁ ≠ r₃ := fun h => n₁₃ (by rw [h]; simp)
  have hr23 : r₂ ≠ r₃ := fun h => n₂₃ (by rw [h]; simp)
  have hsub : ({r₁, r₂, r₃} : Finset α) ⊆ q := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hc3 : ({r₁, r₂, r₃} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨r₁, r₂, r₃, hr12, hr13, hr23, rfl⟩
  have heq : ({r₁, r₂, r₃} : Finset α) = q :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hL.card3 q hqH, hc3])
  rw [heq]
  exact hqH

/-- Lemma 4(b): three terminals on three different edges `{x, pₖ, rₖ}`. -/
lemma lemma4b {H C : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    {x : α} (hx : x ∈ verts H) (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {p₁ p₂ p₃ r₁ r₂ r₃ : α} (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃}) :
    C = {{p₁, p₂, p₃}} ∨ ({r₁, r₂, r₃} : Finset α) ∈ H := by
  have hL : IsL3 H := hH.1.1
  have hCH : C ⊆ H := comp_subset hC
  obtain ⟨hxp₁, -, -⟩ := triple_ne hL he₁
  obtain ⟨hxp₂, -, -⟩ := triple_ne hL he₂
  have hp12 : p₁ ≠ p₂ := fun h => h₁₂ (eq_of_two_common hL he₁ he₂ hxp₁ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hp13 : p₁ ≠ p₃ := fun h => h₁₃ (eq_of_two_common hL he₁ he₃ hxp₁ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hp23 : p₂ ≠ p₃ := fun h => h₂₃ (eq_of_two_common hL he₂ he₃ hxp₂ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hcard : ({p₁, p₂, p₃} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨p₁, p₂, p₃, hp12, hp13, hp23, rfl⟩
  by_cases h2 : 2 ≤ C.card
  · right
    have hPf : terms H C x ⊆ {p₁, p₂, p₃} := by rw [hP]
    have hPne : (terms H C x).Nonempty := by rw [hP]; simp
    have hfresh : ∀ v ∈ ({p₁, p₂, p₃} : Finset α), v ∉ terms H C x → v ∉ verts H := by
      intro v hv hvP
      rw [hP] at hvP
      exact absurd hv hvP
    have hnK := glue_not_InK hH hneg hx hC hCl hcard hPf hPne hfresh h2
    have hL' := IsL3_glue hH hC hcard hfresh
      (terms_le_one_of_three hH hP he₁ he₂ he₃ h₁₂ h₁₃ h₂₃)
    have hp₁C : p₁ ∈ verts C := by
      have hp₁T : p₁ ∈ terms H C x := by rw [hP]; simp
      exact (Finset.mem_inter.mp hp₁T).1
    have hdeg_p₁ : deg (insert {p₁, p₂, p₃} (H \ C)) p₁ < 3 := by
      have hsub : (insert {p₁, p₂, p₃} (H \ C)).filter (p₁ ∈ ·) ⊆
          {{p₁, p₂, p₃}, {x, p₁, r₁}} := by
        intro g hg
        obtain ⟨hgI, hp₁g⟩ := Finset.mem_filter.mp hg
        rcases Finset.mem_insert.mp hgI with rfl | hgD
        · simp
        · obtain ⟨hgH, hgC⟩ := Finset.mem_sdiff.mp hgD
          rcases comp_or_x hC hgH (Finset.not_disjoint_iff.mpr ⟨p₁, hp₁g, hp₁C⟩) with h | h
          · exact absurd h hgC
          · have hgeq : g = {x, p₁, r₁} :=
              eq_of_two_common hL hgH he₁ hxp₁ h hp₁g (by simp) (by simp)
            simp [hgeq]
      have hle : deg (insert {p₁, p₂, p₃} (H \ C)) p₁ ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    have hR' : No3Reg (insert {p₁, p₂, p₃} (H \ C)) :=
      No3Reg_insert_of_deg_lt_three (InK.mono hH.1 Finset.sdiff_subset).2.2 (by simp) hdeg_p₁
    exact lemma4b_r hH hC hP he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ (fun hF => hnK ⟨hL', hF, hR'⟩)
  · left
    have hC1 : C.card = 1 := by
      have := Finset.card_pos.mpr (nonempty_of_mem_comps hC)
      omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
    have hcH : c ∈ H := hCH (Finset.mem_singleton_self c)
    have hsub : ({p₁, p₂, p₃} : Finset α) ⊆ c := by
      intro v hv
      rw [← hP] at hv
      have hv' := (Finset.mem_inter.mp hv).1
      simpa [verts] using hv'
    have hceq : ({p₁, p₂, p₃} : Finset α) = c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hL.card3 c hcH, hcard])
    rw [hceq]

/-! ### Section 2: Self-contained 2-to-2 matching and Lemma 5 (`deg H x ≤ 3`) -/

lemma card_comps_le_tau {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    (comps E).card ≤ tau E := by
  rw [tau_eq_sum_comps hne]
  have h : ∀ C ∈ comps E, 1 ≤ tau C := fun C hC =>
    one_le_tau (fun e he => hne e ((isClosedIn_of_mem_comps hC).1 he)) (nonempty_of_mem_comps hC)
  calc (comps E).card = ∑ _C ∈ comps E, 1 := by simp
    _ ≤ ∑ C ∈ comps E, tau C := Finset.sum_le_sum h

lemma card_comps_add_one_le_tau {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) : (comps (del H {x})).card + 1 ≤ tau H := by
  have hne := InK.edges_nonempty hH.1
  have hneD : ∀ e ∈ del H {x}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have h1 := card_comps_le_tau hneD
  have h2 := MinCounter.tau_del hH hx
  omega

lemma phi_nonneg_of_mem_comps {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) : 0 ≤ phi C := by
  have hCH := comp_subset hC
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀C : e₀ ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe₀
  exact hH.phi_nonneg_lt (InK.mono hH.1 hCH) (Finset.card_lt_card ⟨hCH, fun h => he₀C (h he₀)⟩)

lemma terms_nonempty {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) : (terms H C x).Nonempty := by
  by_contra hT
  apply lemma3_zero hH hx hC
  intro g hg hxg
  by_contra hgm
  obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hgm
  have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
  exact hT ⟨u, Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hg, hxg, hug⟩⟩⟩

lemma two_le_card_terms {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) :
    2 ≤ (terms H C x).card := by
  by_contra hlt
  have h1 : (terms H C x).card = 1 := by
    have := Finset.card_pos.mpr (terms_nonempty hH hx hC)
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have h3 := lemma3 hH hx hC hCl
  have hpx : p ≠ x := by
    have hpT : p ∈ terms H C x := by rw [hp]; exact Finset.mem_singleton_self p
    exact (mem_nbrs.mp (Finset.mem_inter.mp hpT).2).1
  have key : ∀ f ∈ H, x ∈ f → ¬ Disjoint f (verts C) → p ∈ f := by
    intro f hf hxf hfm
    obtain ⟨u, huf, huC⟩ := Finset.not_disjoint_iff.mp hfm
    have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
    have huT : u ∈ terms H C x :=
      Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, f, hf, hxf, huf⟩⟩
    rw [hp, Finset.mem_singleton] at huT
    exact huT ▸ huf
  have hle : (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg g' hg'
    obtain ⟨hgH, hxg, hgm⟩ := Finset.mem_filter.mp hg
    obtain ⟨hg'H, hxg', hgm'⟩ := Finset.mem_filter.mp hg'
    exact eq_of_two_common hH.1.1 hgH hg'H (Ne.symm hpx) hxg (key g hgH hxg hgm) hxg'
      (key g' hg'H hxg' hgm')
  omega

lemma sum_card_terms_add_lost_le {H : Finset (Finset α)} (hH : MinCounter H) {x : α} :
    (∑ C ∈ comps (del H {x}), (terms H C x).card) +
      ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x := by
  have hdisj : ∀ C₁ ∈ comps (del H {x}), ∀ C₂ ∈ comps (del H {x}), C₁ ≠ C₂ →
      Disjoint (terms H C₁ x) (terms H C₂ x) := by
    intro C₁ h₁ C₂ h₂ hne
    have hd := comps_pairwiseDisjoint (del H {x}) (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv₁).1 (Finset.mem_inter.mp hv₂).1
  have hU : (comps (del H {x})).biUnion (fun C => terms H C x) ⊆ nbrs H x ∩ verts (del H {x}) := by
    intro v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvC', hvN⟩ := Finset.mem_inter.mp hvC
    obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvC'
    exact Finset.mem_inter.mpr ⟨hvN, mem_verts_of_mem ((isClosedIn_of_mem_comps hC).1 hg) hvg⟩
  have hL : (verts H \ verts (del H {x})).erase x ⊆ nbrs H x \ verts (del H {x}) := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨lost_subset_nbrs H x hv, ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2
  have h1 := Finset.card_biUnion hdisj
  have h2 := Finset.card_le_card hU
  have h3 := Finset.card_le_card hL
  have h4 := Finset.card_inter_add_card_sdiff (nbrs H x) (verts (del H {x}))
  have h5 := card_nbrs_le hH.1.1 x
  omega

lemma card_heavy_add_light (P : Finset (Finset (Finset α))) :
    (P.filter (fun C => 4 < phi C)).card + (P.filter (fun C => phi C ≤ 4)).card = P.card := by
  simpa [not_lt] using
    Finset.sum_filter_add_sum_filter_not P (fun C => 4 < phi C) (fun _ => (1 : ℕ))

/-- Lemma 5, inequality (i) under `φ = 3n + 3m + c − 13τ` with `φ(H) < 0`:
`4h + 3i + 3d ≤ 8 + ℓ`. -/
lemma lemma5_ineq_i {H : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    {x : α} (hx : x ∈ verts H) :
    4 * ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      3 * ((verts H \ verts (del H {x})).erase x).card + 3 * deg H x ≤
      8 + ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card := by
  have h2 := lemma2_sum hH hx
  have hkl : (((comps (del H {x})).filter (fun C => 4 < phi C)).card : ℤ) +
      (((comps (del H {x})).filter (fun C => phi C ≤ 4)).card : ℤ) =
      ((comps (del H {x})).card : ℤ) := by
    exact_mod_cast card_heavy_add_light (comps (del H {x}))
  have hsplit := Finset.sum_filter_add_sum_filter_not (comps (del H {x})) (fun C => 4 < phi C) phi
  have hheavy : 5 * (((comps (del H {x})).filter (fun C => 4 < phi C)).card : ℤ) ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => 4 < phi C), phi C := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => 4 < phi C)) phi 5
      (fun C hC => by have := (Finset.mem_filter.mp hC).2; omega)
    simpa [nsmul_eq_mul, mul_comm] using this
  have hlight : 0 ≤ ∑ C ∈ (comps (del H {x})).filter (fun C => ¬ 4 < phi C), phi C :=
    Finset.sum_nonneg (fun C hC => phi_nonneg_of_mem_comps hH hx (Finset.mem_filter.mp hC).1)
  have key : (4 * ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      3 * ((verts H \ verts (del H {x})).erase x).card + 3 * deg H x : ℤ) ≤
      8 + ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card := by
    linarith
  exact_mod_cast key

/-- Lemma 5, inequality (ii): `2ℓ + h + i ≤ 2d`. -/
lemma lemma5_ineq_ii {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H) :
    2 * ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card +
      ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x := by
  have h1 := sum_card_terms_add_lost_le hH (x := x)
  have hsplit := Finset.sum_filter_add_sum_filter_not (comps (del H {x})) (fun C => phi C ≤ 4)
    (fun C => (terms H C x).card)
  have hl : 2 * ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => phi C ≤ 4), (terms H C x).card := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => phi C ≤ 4))
      (fun C => (terms H C x).card) 2
      (fun C hC => two_le_card_terms hH hx (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2)
    simpa [smul_eq_mul, mul_comm] using this
  have hh : ((comps (del H {x})).filter (fun C => ¬ phi C ≤ 4)).card ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => ¬ phi C ≤ 4), (terms H C x).card := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => ¬ phi C ≤ 4))
      (fun C => (terms H C x).card) 1
      (fun C hC => Finset.card_pos.mpr (terms_nonempty hH hx (Finset.mem_filter.mp hC).1))
    simpa using this
  have hfe : (comps (del H {x})).filter (fun C => ¬ phi C ≤ 4) =
      (comps (del H {x})).filter (fun C => 4 < phi C) := by
    apply Finset.filter_congr
    intro C _
    exact not_le
  rw [hfe] at hh hsplit
  omega

lemma eq_two_of_sum_le {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hge : ∀ i ∈ s, 2 ≤ f i)
    (hsum : ∑ i ∈ s, f i ≤ 2 * s.card) : ∀ i ∈ s, f i = 2 := by
  classical
  intro i hi
  by_contra hne
  have h3 : 3 ≤ f i := by have := hge i hi; omega
  have hrest : (s.erase i).card • 2 ≤ ∑ j ∈ s.erase i, f j :=
    Finset.card_nsmul_le_sum (s.erase i) f 2 (fun j hj => hge j (Finset.mem_of_mem_erase hj))
  rw [smul_eq_mul] at hrest
  have hsplit := Finset.add_sum_erase s f hi
  have hcard := Finset.card_erase_add_one hi
  omega

lemma card_comps_meeting_le_two {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) :
    ((comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C))).card ≤ 2 := by
  have : Nonempty α := ⟨x⟩
  have hpick : ∀ C ∈ (comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C)),
      ∃ v ∈ e.erase x, v ∈ verts C := by
    intro C hC
    obtain ⟨hC', hmeet⟩ := Finset.mem_filter.mp hC
    obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hmeet
    have hvx : v ≠ x := fun h => x_not_mem_verts_comp hC' (h ▸ hvC)
    exact ⟨v, Finset.mem_erase.mpr ⟨hvx, hve⟩, hvC⟩
  choose! f hf hfC using hpick
  have hinj : Set.InjOn f ((comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C)) :
      Set (Finset (Finset α))) := by
    intro C₁ h₁ C₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    by_contra hne
    have hd := comps_pairwiseDisjoint (del H {x}) (Finset.mem_coe.mpr (Finset.mem_filter.mp h₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp h₂).1) hne
    exact Finset.disjoint_left.mp hd (hfC C₁ h₁) (heq ▸ hfC C₂ h₂)
  have hle := Finset.card_le_card_of_injOn f (fun C hC => hf C hC) hinj
  have h3 : (e.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hxe, hH.1.1.card3 e he]
  omega

/-- Self-contained 2-to-2 matching lemma (avoids importing `Mathlib.Combinatorics.Hall.Finite`):
if every `C ∈ P` has `|t C| ≥ 1`, at most one `C ∈ P` has `|t C| = 1`, and every element `e`
belongs to at most two `t C` (`C ∈ P`), then there is an injective transversal `f` on `P`. -/
lemma exists_injOn_two_to_two {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Inhabited β]
    (n : ℕ) : ∀ (P : Finset ι) (t : ι → Finset β),
    P.card = n →
    (∀ C ∈ P, 1 ≤ (t C).card) →
    (P.filter (fun C => (t C).card < 2)).card ≤ 1 →
    (∀ e : β, (P.filter (fun C => e ∈ t C)).card ≤ 2) →
    ∃ f : ι → β, (∀ C ∈ P, f C ∈ t C) ∧ Set.InjOn f (P : Set ι) := by
  induction n with
  | zero =>
    intro P t hcard _ _ _
    have hP : P = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨fun _ => default, fun C hC => by simp [hP] at hC, fun C hC => by simp [hP] at hC⟩
  | succ k ih =>
    intro P t hcard hpos hone hdeg
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    -- Choose C₀ ∈ P: prefer the unique one with |t C₀| < 2 if it exists
    have hpick : ∃ C₀ ∈ P, ∀ C ∈ P, C ≠ C₀ → 2 ≤ (t C).card := by
      by_cases h1 : (P.filter (fun C => (t C).card < 2)).Nonempty
      · obtain ⟨C₀, hC₀⟩ := h1
        refine ⟨C₀, (Finset.mem_filter.mp hC₀).1, fun C hCP hne => ?_⟩
        by_contra hlt
        have hC' : C ∈ P.filter (fun C => (t C).card < 2) :=
          Finset.mem_filter.mpr ⟨hCP, by omega⟩
        exact hne (Finset.card_le_one.mp hone C hC' C₀ hC₀)
      · obtain ⟨C₀, hC₀⟩ := hPne
        refine ⟨C₀, hC₀, fun C hCP _ => ?_⟩
        by_contra hlt
        exact h1 ⟨C, Finset.mem_filter.mpr ⟨hCP, by omega⟩⟩
    obtain ⟨C₀, hC₀P, hrest2⟩ := hpick
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hpos C₀ hC₀P)
    let P' := P.erase C₀
    let t' : ι → Finset β := fun C => (t C).erase e₀
    have hcard' : P'.card = k := by
      have := Finset.card_erase_add_one hC₀P; dsimp [P']; omega
    have hpos' : ∀ C ∈ P', 1 ≤ (t' C).card := by
      intro C hC
      obtain ⟨hneq, hCP⟩ := Finset.mem_erase.mp hC
      have h2 := hrest2 C hCP hneq
      by_cases hm : e₀ ∈ t C
      · have := Finset.card_erase_add_one hm; dsimp [t']; omega
      · rw [show t' C = t C from Finset.erase_eq_of_notMem hm]; omega
    have hone' : (P'.filter (fun C => (t' C).card < 2)).card ≤ 1 := by
      have hsub : P'.filter (fun C => (t' C).card < 2) ⊆
          (P.filter (fun C => e₀ ∈ t C)).erase C₀ := by
        intro C hC
        obtain ⟨hCP', hlt⟩ := Finset.mem_filter.mp hC
        obtain ⟨hneq, hCP⟩ := Finset.mem_erase.mp hCP'
        have h2 := hrest2 C hCP hneq
        have hm : e₀ ∈ t C := by
          by_contra hm
          have heq : t' C = t C := Finset.erase_eq_of_notMem hm
          rw [heq] at hlt
          omega
        exact Finset.mem_erase.mpr ⟨hneq, Finset.mem_filter.mpr ⟨hCP, hm⟩⟩
      have h1 := Finset.card_le_card hsub
      have hmem0 : C₀ ∈ P.filter (fun C => e₀ ∈ t C) := Finset.mem_filter.mpr ⟨hC₀P, he₀⟩
      have h2 := Finset.card_erase_add_one hmem0
      have h3 := hdeg e₀
      omega
    have hdeg' : ∀ e : β, (P'.filter (fun C => e ∈ t' C)).card ≤ 2 := by
      intro e
      have hsub : P'.filter (fun C => e ∈ t' C) ⊆ P.filter (fun C => e ∈ t C) := by
        intro C hC
        obtain ⟨hCP', he⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hCP', Finset.mem_of_mem_erase he⟩
      exact (Finset.card_le_card hsub).trans (hdeg e)
    obtain ⟨f', hf'mem, hf'inj⟩ := ih P' t' hcard' hpos' hone' hdeg'
    refine ⟨fun C => if C = C₀ then e₀ else f' C, ?_, ?_⟩
    · intro C hC
      by_cases hEq : C = C₀
      · subst hEq; simp [he₀]
      · simp only [hEq, ↓reduceIte]
        exact Finset.mem_of_mem_erase (hf'mem C (Finset.mem_erase.mpr ⟨hEq, hC⟩))
    · intro C₁ h₁ C₂ h₂ hfeq
      rw [Finset.mem_coe] at h₁ h₂
      by_cases hc1 : C₁ = C₀ <;> by_cases hc2 : C₂ = C₀
      · exact hc1.trans hc2.symm
      · simp only [hc1, hc2, ↓reduceIte] at hfeq
        have hmem := hf'mem C₂ (Finset.mem_erase.mpr ⟨hc2, h₂⟩)
        exact ((Finset.mem_erase.mp hmem).1 hfeq.symm).elim
      · simp only [hc1, hc2, ↓reduceIte] at hfeq
        have hmem := hf'mem C₁ (Finset.mem_erase.mpr ⟨hc1, h₁⟩)
        exact ((Finset.mem_erase.mp hmem).1 hfeq).elim
      · simp only [hc1, hc2, ↓reduceIte] at hfeq
        exact hf'inj (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hc1, h₁⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hc2, h₂⟩)) hfeq

lemma exists_xedge_injOn {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4) :
    ∃ f : Finset (Finset α) → Finset α,
      (∀ C ∈ comps (del H {x}), f C ∈ H ∧ x ∈ f C ∧ ¬ Disjoint (f C) (verts C)) ∧
      Set.InjOn f (comps (del H {x}) : Set (Finset (Finset α))) := by
  classical
  let P := comps (del H {x})
  let t : Finset (Finset α) → Finset (Finset α) :=
    fun C => H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))
  have h2 : ∀ C ∈ P, 2 ≤ (t C).card := fun C hC => lemma3 hH hx hC (hlight C hC)
  have h0 : (P.filter (fun C => (t C).card < 2)).card ≤ 1 := by
    have hemp : P.filter (fun C => (t C).card < 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro C hC; have := h2 C hC; omega
    rw [hemp]; simp
  have hdeg : ∀ e : Finset α, (P.filter (fun C => e ∈ t C)).card ≤ 2 := by
    intro e
    by_cases he : e ∈ H ∧ x ∈ e
    · have hsub : P.filter (fun C => e ∈ t C) ⊆ P.filter (fun C => ¬ Disjoint e (verts C)) := by
        intro C hC
        obtain ⟨hCP, het⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hCP, (Finset.mem_filter.mp het).2.2⟩
      exact (Finset.card_le_card hsub).trans (card_comps_meeting_le_two hH he.1 he.2)
    · have hemp : P.filter (fun C => e ∈ t C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C _ het
        obtain ⟨heH, hxe, -⟩ := Finset.mem_filter.mp het
        exact he ⟨heH, hxe⟩
      simp [hemp]
  obtain ⟨f, hfmem, hfinj⟩ := exists_injOn_two_to_two (ι := Finset (Finset α)) (β := Finset α)
    P.card P t rfl (fun C hC => by have := h2 C hC; omega) h0 hdeg
  exact ⟨f, fun C hC => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (hfmem C hC)
    exact ⟨h1, h2, h3⟩, hfinj⟩

lemma tau_le_deg_of_critical [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hneg : phi H < 0) {x : α} (hx : x ∈ verts H)
    (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4)
    (htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2)
    (hk : (comps (del H {x})).card = deg H x) : tau H ≤ deg H x := by
  classical
  obtain ⟨f, hf, hfinj⟩ := exists_xedge_injOn hH hx hlight
  have hsingle : ∀ C ∈ comps (del H {x}), ∃ c ∈ H, C = {c} := by
    intro C hC
    obtain ⟨p, p', hpp', hP⟩ := Finset.card_eq_two.mp (htwo C hC)
    obtain ⟨c, hc, hCc, -, -⟩ := lemma4a hH hneg hx hC (hlight C hC) hpp' hP
    exact ⟨c, hc, hCc⟩
  have himg : (comps (del H {x})).image f = H.filter (x ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(hf C hC).1, (hf C hC).2.1⟩
    · rw [Finset.card_image_of_injOn hfinj, hk]
      exact le_rfl
  have hpick : ∀ C ∈ comps (del H {x}), ∃ v, v ∈ f C ∧ v ∈ verts C := fun C hC =>
    Finset.not_disjoint_iff.mp (hf C hC).2.2
  have : Nonempty α := ⟨x⟩
  choose! v hvf hvC using hpick
  have htr : IsTransversal H ((comps (del H {x})).image v) := by
    intro g hg
    by_cases hxg : x ∈ g
    · have hgimg : g ∈ (comps (del H {x})).image f := by
        rw [himg]
        exact Finset.mem_filter.mpr ⟨hg, hxg⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hgimg
      exact ⟨v C, Finset.mem_inter.mpr ⟨hvf C hC, Finset.mem_image_of_mem v hC⟩⟩
    · have hgD : g ∈ del H {x} :=
        Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩
      have hneD : ∀ e ∈ del H {x}, e.Nonempty :=
        fun e he => InK.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
      have hgU : g ∈ (comps (del H {x})).biUnion id := by
        rw [biUnion_comps hneD]
        exact hgD
      obtain ⟨C, hC, hgC⟩ := Finset.mem_biUnion.mp hgU
      obtain ⟨c, -, hCc⟩ := hsingle C hC
      have hverts : verts C = c := by simp [hCc, verts]
      have hvc : v C ∈ c := hverts ▸ hvC C hC
      have hgc : g = c := by
        rw [hCc] at hgC
        simpa using hgC
      exact ⟨v C, Finset.mem_inter.mpr ⟨hgc ▸ hvc, Finset.mem_image_of_mem v hC⟩⟩
  calc tau H ≤ ((comps (del H {x})).image v).card := tau_le_card htr
    _ ≤ (comps (del H {x})).card := Finset.card_image_le
    _ = deg H x := hk

lemma not_critical [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    {x : α} (hx : x ∈ verts H) (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4)
    (htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2)
    (hk : (comps (del H {x})).card = deg H x) : False := by
  have h1 := tau_le_deg_of_critical hH hneg hx hlight htwo hk
  have h2 := card_comps_add_one_le_tau hH hx
  omega

/-- Lemma 5: every vertex of a Type-A minimal counterexample has degree at most 3. -/
lemma lemma5 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hneg : phi H < 0)
    (x : α) : deg H x ≤ 3 := by
  by_cases hx : x ∈ verts H
  · have hi := lemma5_ineq_i hH hneg hx
    have hii := lemma5_ineq_ii hH hx
    have hkl := card_heavy_add_light (comps (del H {x}))
    by_contra h4
    have hd : deg H x = 4 := by omega
    have hh0 : ((comps (del H {x})).filter (fun C => 4 < phi C)).card = 0 := by omega
    have hl : ∀ C ∈ comps (del H {x}), phi C ≤ 4 := by
      intro C hC
      by_contra hC4
      have hmem : C ∈ (comps (del H {x})).filter (fun C => 4 < phi C) :=
        Finset.mem_filter.mpr ⟨hC, not_le.mp hC4⟩
      rw [Finset.card_eq_zero.mp hh0] at hmem
      simp at hmem
    have hsum := sum_card_terms_add_lost_le hH (x := x)
    have htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2 :=
      eq_two_of_sum_le (fun C hC => two_le_card_terms hH hx hC (hl C hC)) (by omega)
    exact not_critical hH hneg hx hl htwo (by omega)
  · have hfil : H.filter (x ∈ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hxe
      exact hx (mem_verts_of_mem he hxe)
    unfold deg
    rw [hfil]
    simp

/-! ### Section 3: Type-III Elimination via `TypeIIICert` -/

/-- `u` has exactly the three edges `{u, aₖ, bₖ}` (`k = 1, 2, 3`), and they are different. -/
structure Star3 (H : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ : α) : Prop where
  mem₁ : ({u, a₁, b₁} : Finset α) ∈ H
  mem₂ : ({u, a₂, b₂} : Finset α) ∈ H
  mem₃ : ({u, a₃, b₃} : Finset α) ∈ H
  ne₁₂ : ({u, a₁, b₁} : Finset α) ≠ {u, a₂, b₂}
  ne₁₃ : ({u, a₁, b₁} : Finset α) ≠ {u, a₃, b₃}
  ne₂₃ : ({u, a₂, b₂} : Finset α) ≠ {u, a₃, b₃}
  eq_of_mem : ∀ e ∈ H, u ∈ e → e = {u, a₁, b₁} ∨ e = {u, a₂, b₂} ∨ e = {u, a₃, b₃}

lemma star3_of_edges {H : Finset (Finset α)} {u : α} (hu3 : deg H u = 3)
    {a₁ b₁ a₂ b₂ a₃ b₃ : α} (h₁ : ({u, a₁, b₁} : Finset α) ∈ H)
    (h₂ : ({u, a₂, b₂} : Finset α) ∈ H) (h₃ : ({u, a₃, b₃} : Finset α) ∈ H)
    (h₁₂ : ({u, a₁, b₁} : Finset α) ≠ {u, a₂, b₂}) (h₁₃ : ({u, a₁, b₁} : Finset α) ≠ {u, a₃, b₃})
    (h₂₃ : ({u, a₂, b₂} : Finset α) ≠ {u, a₃, b₃}) : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ := by
  refine ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, ?_⟩
  intro e he hue
  have hsub : ({{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} : Finset (Finset α)) ⊆
      H.filter (u ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, by simp⟩
    · exact Finset.mem_filter.mpr ⟨h₂, by simp⟩
    · exact Finset.mem_filter.mpr ⟨h₃, by simp⟩
  have h3 : ({{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩
  have hd : (H.filter (u ∈ ·)).card = 3 := hu3
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : e ∈ H.filter (u ∈ ·) := Finset.mem_filter.mpr ⟨he, hue⟩
  rw [← heq] at hmem
  simpa using hmem

lemma exists_star3 {H : Finset (Finset α)} (hL : IsL3 H) {u : α} (hu3 : deg H u = 3) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ := by
  have h3 : (H.filter (u ∈ ·)).card = 3 := hu3
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hE⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ e ∈ ({e₁, e₂, e₃} : Finset (Finset α)), e ∈ H ∧ u ∈ e := by
    intro e he
    rw [← hE] at he
    exact Finset.mem_filter.mp he
  obtain ⟨he₁, hu₁⟩ := hmem e₁ (by simp)
  obtain ⟨he₂, hu₂⟩ := hmem e₂ (by simp)
  obtain ⟨he₃, hu₃⟩ := hmem e₃ (by simp)
  obtain ⟨a₁, b₁, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₁ he₁) hu₁
  obtain ⟨a₂, b₂, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₂ he₂) hu₂
  obtain ⟨a₃, b₃, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₃ he₃) hu₃
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, star3_of_edges hu3 he₁ he₂ he₃ h12 h13 h23⟩

lemma Star3.distinct {H : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) :
    (u ≠ a₁ ∧ u ≠ b₁ ∧ u ≠ a₂ ∧ u ≠ b₂ ∧ u ≠ a₃ ∧ u ≠ b₃) ∧
      (a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ b₃) ∧
      (b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃) ∧
      (a₂ ≠ b₂ ∧ a₂ ≠ a₃ ∧ a₂ ≠ b₃) ∧ (b₂ ≠ a₃ ∧ b₂ ≠ b₃) ∧ a₃ ≠ b₃ := by
  obtain ⟨hua₁, hub₁, hab₁⟩ := triple_ne hL hs.mem₁
  obtain ⟨hua₂, hub₂, hab₂⟩ := triple_ne hL hs.mem₂
  obtain ⟨hua₃, hub₃, hab₃⟩ := triple_ne hL hs.mem₃
  have key : ∀ {p q r s : α}, ({u, p, q} : Finset α) ∈ H → ({u, r, s} : Finset α) ∈ H →
      ({u, p, q} : Finset α) ≠ {u, r, s} → u ≠ p → u ≠ q →
      p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
    intro p q r s h₁ h₂ hne hup huq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> apply hne
    · exact eq_of_two_common hL h₁ h₂ hup (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ hup (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ huq (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ huq (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h1, h2, h3, h4⟩ := key hs.mem₁ hs.mem₂ hs.ne₁₂ hua₁ hub₁
  obtain ⟨h5, h6, h7, h8⟩ := key hs.mem₁ hs.mem₃ hs.ne₁₃ hua₁ hub₁
  obtain ⟨h9, h10, h11, h12⟩ := key hs.mem₂ hs.mem₃ hs.ne₂₃ hua₂ hub₂
  exact ⟨⟨hua₁, hub₁, hua₂, hub₂, hua₃, hub₃⟩, ⟨hab₁, h1, h2, h5, h6⟩, ⟨h3, h4, h7, h8⟩,
    ⟨hab₂, h9, h10⟩, ⟨h11, h12⟩, hab₃⟩

lemma nbrs_eq_of_star3 {H : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : nbrs H u = {a₁, b₁, a₂, b₂, a₃, b₃} := by
  obtain ⟨hua₁, hub₁, -⟩ := triple_ne hL hs.mem₁
  obtain ⟨hua₂, hub₂, -⟩ := triple_ne hL hs.mem₂
  obtain ⟨hua₃, hub₃, -⟩ := triple_ne hL hs.mem₃
  ext v
  rw [mem_nbrs]
  constructor
  · rintro ⟨hvu, e, he, hue, hve⟩
    rcases hs.eq_of_mem e he hue with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve ⊢ <;> tauto
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ne.symm hua₁, _, hs.mem₁, by simp, by simp⟩
    · exact ⟨Ne.symm hub₁, _, hs.mem₁, by simp, by simp⟩
    · exact ⟨Ne.symm hua₂, _, hs.mem₂, by simp, by simp⟩
    · exact ⟨Ne.symm hub₂, _, hs.mem₂, by simp, by simp⟩
    · exact ⟨Ne.symm hua₃, _, hs.mem₃, by simp, by simp⟩
    · exact ⟨Ne.symm hub₃, _, hs.mem₃, by simp, by simp⟩

/-! #### Bitmask & `TypeIIICert` bridge helpers -/

private lemma bit_eq_one_iff_testBit (m i : Nat) :
    (((m >>> i) &&& 1) == 1) = m.testBit i := by
  rw [Nat.testBit, Nat.and_comm 1 (m >>> i), Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h | h <;> simp [h]

private lemma bit_val_eq_if (m i : Nat) :
    ((m >>> i) &&& 1) = if m.testBit i then 1 else 0 := by
  have h := bit_eq_one_iff_testBit m i
  have hmod : (m >>> i) &&& 1 = (m >>> i) % 2 := Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h0 | h1
  · rw [hmod, h0] at h ⊢; simp at h; simp [← h]
  · rw [hmod, h1] at h ⊢; simp at h; simp [← h]

private lemma testBit_one_shiftLeft (j k : Nat) :
    (1 <<< j).testBit k = decide (j = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hle : j ≤ k
    · obtain ⟨n, hn⟩ : ∃ n, k - j = n + 1 := ⟨k - j - 1, by omega⟩
      simp only [hle, decide_true, Bool.true_and, hjk, decide_false, hn, Nat.testBit,
        Nat.shiftRight_succ]
      have h1 : 1 >>> n ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have h0 : (1 >>> n) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      simp [h0]
    · simp [hle, hjk]

private lemma testBit_foldl_or_list {γ : Type*} (f : γ → Bool) (g : γ → Nat)
    (l : List γ) (acc k : Nat) :
    (l.foldl (fun a x => if f x then a ||| (1 <<< g x) else a) acc).testBit k =
      (acc.testBit k || l.any (fun x => f x && decide (g x = k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases hfx : f x
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]

private lemma testBit_applyPermEdge (mp : Array Nat) (e k : Nat) :
    (TypeIIICert.applyPermEdge mp e).testBit k =
      ([0,1,2,3,4,5,6,7,8,9].any fun v => e.testBit v && decide (mp[v]! = k)) := by
  unfold TypeIIICert.applyPermEdge
  rw [testBit_foldl_or_list (fun v => ((e >>> v) &&& 1) == 1) (fun v => mp[v]!)]
  simp only [Nat.zero_testBit, Bool.false_or, bit_eq_one_iff_testBit]

private def maskOfFinset (φ : Fin 10 → α) (S : Finset α) : Nat :=
  (List.finRange 10).foldl (fun acc i => if decide (φ i ∈ S) then acc ||| (1 <<< i.val) else acc) 0

private lemma testBit_maskOfFinset (φ : Fin 10 → α) (S : Finset α) (k : Nat) :
    (maskOfFinset φ S).testBit k =
      if h : k < 10 then decide (φ ⟨k, h⟩ ∈ S) else false := by
  unfold maskOfFinset
  rw [testBit_foldl_or_list (fun i : Fin 10 => decide (φ i ∈ S)) (fun i : Fin 10 => i.val)]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hk : k < 10
  · simp only [hk, ↓reduceDIte]
    cases hmem : decide (φ ⟨k, hk⟩ ∈ S)
    · rw [List.any_eq_false]
      intro i _
      by_cases hik : i.val = k
      · have hi : i = ⟨k, hk⟩ := Fin.ext hik
        subst hi
        simp [hmem]
      · simp [hik]
    · rw [List.any_eq_true]
      exact ⟨⟨k, hk⟩, List.mem_finRange _, by simp [hmem]⟩
  · simp only [hk, ↓reduceDIte]
    rw [List.any_eq_false]
    intro i _
    have hne : i.val ≠ k := by omega
    simp [hne]

private lemma maskOfFinset_lt1024 (φ : Fin 10 → α) (S : Finset α) :
    maskOfFinset φ S < 1024 := by
  have h : ∀ (l : List (Fin 10)) (acc : Nat), acc < 2 ^ 10 →
      l.foldl (fun a i => if decide (φ i ∈ S) then a ||| (1 <<< i.val) else a) acc < 2 ^ 10 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons i xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) i.isLt
      · exact hacc
  exact h (List.finRange 10) 0 (by decide)

private lemma maskOfFinset_inter (φ : Fin 10 → α) (S T : Finset α) :
    maskOfFinset φ (S ∩ T) = maskOfFinset φ S &&& maskOfFinset φ T := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_maskOfFinset, testBit_maskOfFinset, testBit_maskOfFinset]
  by_cases hk : k < 10 <;> simp [hk, Finset.mem_inter]

private lemma maskOfFinset_eq_zero_iff (φ : Fin 10 → α) {S : Finset α}
    (hS : S ⊆ Finset.univ.image φ) : maskOfFinset φ S = 0 ↔ S = ∅ := by
  constructor
  · intro h0
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hxS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hxS)
    have hb := congrArg (fun n => n.testBit i.val) h0
    rw [testBit_maskOfFinset] at hb
    simp [i.isLt, hxS] at hb
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_maskOfFinset]
    by_cases hk : k < 10 <;> simp [hk]

private lemma popcount10_eq_card_filter (m : Nat) :
    TypeIIICert.popcount10 m = (Finset.univ.filter fun i : Fin 10 => m.testBit i.val).card := by
  rw [Finset.card_filter]
  have huniv : (Finset.univ : Finset (Fin 10)) = (List.finRange 10).toFinset := by decide
  have hsum : (∑ i : Fin 10, if m.testBit i.val then 1 else 0) =
      (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
      (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
      (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
      (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
      (if m.testBit 8 then 1 else 0) + (if m.testBit 9 then 1 else 0) := by
    rw [huniv, List.sum_toFinset _ (List.nodup_finRange 10)]
    have hfr : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    rw [hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change (if m.testBit 0 then 1 else 0) + ((if m.testBit 1 then 1 else 0) +
      ((if m.testBit 2 then 1 else 0) + ((if m.testBit 3 then 1 else 0) +
      ((if m.testBit 4 then 1 else 0) + ((if m.testBit 5 then 1 else 0) +
      ((if m.testBit 6 then 1 else 0) + ((if m.testBit 7 then 1 else 0) +
      ((if m.testBit 8 then 1 else 0) + ((if m.testBit 9 then 1 else 0) + 0))))))))) = _
    omega
  rw [hsum]
  unfold TypeIIICert.popcount10
  have h0 := bit_val_eq_if m 0
  have h1 := bit_val_eq_if m 1
  have h2 := bit_val_eq_if m 2
  have h3 := bit_val_eq_if m 3
  have h4 := bit_val_eq_if m 4
  have h5 := bit_val_eq_if m 5
  have h6 := bit_val_eq_if m 6
  have h7 := bit_val_eq_if m 7
  have h8 := bit_val_eq_if m 8
  have h9 := bit_val_eq_if m 9
  simp only [Nat.shiftRight_zero] at h0
  omega

private lemma popcount10_maskOfFinset (φ : Fin 10 → α) (hφ : Function.Injective φ)
    {S : Finset α} (hS : S ⊆ Finset.univ.image φ) :
    TypeIIICert.popcount10 (maskOfFinset φ S) = S.card := by
  rw [popcount10_eq_card_filter]
  have himg : (Finset.univ.filter fun i : Fin 10 => (maskOfFinset φ S).testBit i.val).image φ = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOfFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [i.isLt] at hi
      exact hi
    · intro hxS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hxS)
      exact ⟨i, by simp [i.isLt, hxS], rfl⟩
  conv_rhs => rw [← himg]
  rw [Finset.card_image_of_injective _ hφ]

private lemma maskOfFinset_injOn (φ : Fin 10 → α) {S T : Finset α}
    (hS : S ⊆ Finset.univ.image φ) (hT : T ⊆ Finset.univ.image φ)
    (heq : maskOfFinset φ S = maskOfFinset φ T) : S = T := by
  ext x
  constructor
  · intro hxS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hxS)
    have hb := congrArg (fun n => n.testBit i.val) heq
    rw [testBit_maskOfFinset, testBit_maskOfFinset] at hb
    simp [i.isLt, hxS] at hb
    exact hb
  · intro hxT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hT hxT)
    have hb := congrArg (fun n => n.testBit i.val) heq
    rw [testBit_maskOfFinset, testBit_maskOfFinset] at hb
    simp [i.isLt, hxT] at hb
    exact hb

private lemma maskOfFinset_triple (φ : Fin 10 → α) (hφ : Function.Injective φ) (i j k : Fin 10) :
    maskOfFinset φ {φ i, φ j, φ k} = (1 <<< i.val) ||| (1 <<< j.val) ||| (1 <<< k.val) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [testBit_maskOfFinset, Nat.testBit_or, Nat.testBit_or,
    testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft]
  by_cases hn : n < 10
  · simp only [hn, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, hφ.eq_iff]
    by_cases h1 : i.val = n <;> by_cases h2 : j.val = n <;> by_cases h3 : k.val = n <;>
      simp [Fin.ext_iff, h1, h2, h3, eq_comm]
  · simp only [hn, ↓reduceDIte]
    have h1 : i.val ≠ n := by omega
    have h2 : j.val ≠ n := by omega
    have h3 : k.val ≠ n := by omega
    simp [h1, h2, h3]

private lemma exists_bit_lt10_of_and_ne_zero {a b : Nat} (ha : a < 1024) (hne : (a &&& b) ≠ 0) :
    ∃ i : Fin 10, a.testBit i.val = true ∧ b.testBit i.val = true := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 10
  · specialize hall ⟨k, hk⟩
    cases hak : a.testBit k
    · simp
    · simp [hall hak]
  · have ha0 : a.testBit k = false := by
      have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : a < 2 ^ k := lt_of_lt_of_le ha hpow
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      rfl
    simp [ha0]

private lemma mem_pairs1_of_fin10 (i j : Fin 10)
    (hi : 3 ≤ i.val) (hij : i.val < j.val)
    (h34 : ¬ (i.val = 3 ∧ j.val = 4)) (h56 : ¬ (i.val = 5 ∧ j.val = 6)) :
    ((1 <<< 1) ||| (1 <<< i.val) ||| (1 <<< j.val)) ∈ TypeIIICert.pairs1 := by
  revert i j; decide

private lemma mem_triples29E_of_fin10 (i j k : Fin 10)
    (hi : 2 ≤ i.val) (hij : i.val < j.val) (hjk : j.val < k.val)
    (h34a : ¬ (i.val = 3 ∧ j.val = 4)) (h34b : ¬ (j.val = 3 ∧ k.val = 4))
    (h56a : ¬ (i.val = 5 ∧ j.val = 6)) (h56b : ¬ (j.val = 5 ∧ k.val = 6)) :
    ((1 <<< i.val) ||| (1 <<< j.val) ||| (1 <<< k.val)) ∈ TypeIIICert.triples29E := by
  revert i j k; decide

private lemma mem_pairs29_of_fin10 (i j : Fin 10)
    (hi : 2 ≤ i.val) (hij : i.val < j.val) :
    ((1 <<< i.val) ||| (1 <<< j.val)) ∈ TypeIIICert.pairs29 := by
  revert i j; decide

private lemma all_pairs1_checkE3 : ∀ e3 ∈ TypeIIICert.pairs1, TypeIIICert.checkE3 e3 = true := by
  intro e3 he3
  simp only [TypeIIICert.pairs1, List.mem_cons, List.not_mem_nil, or_false] at he3
  rcases he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TypeIIICert.classify_e3_0
  · exact TypeIIICert.classify_e3_1
  · exact TypeIIICert.classify_e3_2
  · exact TypeIIICert.classify_e3_3
  · exact TypeIIICert.classify_e3_4
  · exact TypeIIICert.classify_e3_5
  · exact TypeIIICert.classify_e3_6
  · exact TypeIIICert.classify_e3_7
  · exact TypeIIICert.classify_e3_8
  · exact TypeIIICert.classify_e3_9
  · exact TypeIIICert.classify_e3_10
  · exact TypeIIICert.classify_e3_11
  · exact TypeIIICert.classify_e3_12
  · exact TypeIIICert.classify_e3_13
  · exact TypeIIICert.classify_e3_14
  · exact TypeIIICert.classify_e3_15
  · exact TypeIIICert.classify_e3_16
  · exact TypeIIICert.classify_e3_17
  · exact TypeIIICert.classify_e3_18

private lemma all_reps_cover (ri : Fin 4) :
    TypeIIICert.checkRepCoversAllTriples ri.val = true := by
  rcases ri with ⟨ri, hri⟩
  match ri, hri with
  | 0, _ => exact TypeIIICert.rep0_covers_420
  | 1, _ => exact TypeIIICert.rep1_covers_420
  | 2, _ => exact TypeIIICert.rep2_covers_420
  | 3, _ => exact TypeIIICert.rep3_covers_420

private lemma baseAuts_lt10 :
    (List.finRange 48).all (fun ai =>
      let mp := TypeIIICert.baseAuts[ai.val]!
      mp.size == 10 &&
      (List.finRange 10).all (fun x => mp[x.val]! < 10) &&
      mp[0]! == 0 && mp[1]! == 1 && mp[2]! == 2) = true := by decide

private lemma reps_edges_lt1024 :
    (List.finRange 4).all (fun ri =>
      (TypeIIICert.reps[ri.val]!).all (fun e => e < 1024)) = true := by decide

private lemma reps_empty_perm_no_7 :
    (List.finRange 4).all (fun ri =>
      !((TypeIIICert.reps[ri.val]!).map (TypeIIICert.applyPermEdge #[])).contains 7) = true := by
  decide

private lemma checkCandCert_rep_bounds (e3 e4 e5 e6 ri ai : Nat)
    (h : TypeIIICert.checkCandCert e3 e4 e5 e6 (.rep ri ai) = true) :
    ri < 4 ∧ ai < 48 := by
  unfold TypeIIICert.checkCandCert TypeIIICert.sameEdgeSet at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true] at h
  have hri : ri < 4 := by
    by_contra hge
    have hsz : TypeIIICert.reps.size = 4 := by decide
    have hdef : TypeIIICert.reps[ri]! = [] := by
      simp [hsz, show ¬ ri < 4 from hge]; rfl
    rw [hdef] at h
    simp at h
  have hai : ai < 48 := by
    by_contra hge
    have hsz : TypeIIICert.baseAuts.size = 48 := by decide
    have hdef : TypeIIICert.baseAuts[ai]! = #[] := by
      simp [hsz, show ¬ ai < 48 from hge]; rfl
    rw [hdef] at h
    have h7 : ((TypeIIICert.reps[ri]!).map (TypeIIICert.applyPermEdge #[])).contains 7 = true :=
      h.2 7 (by simp)
    have hno := List.all_eq_true.mp reps_empty_perm_no_7 ⟨ri, hri⟩ (List.mem_finRange _)
    simp only [Bool.not_eq_true'] at hno
    rw [h7] at hno
    cases hno
  exact ⟨hri, hai⟩

private lemma degIn_foldl (L : List Nat) (v acc : Nat) :
    L.foldl (fun a e => if ((e >>> v) &&& 1) == 1 then a + 1 else a) acc =
      acc + (L.filter fun e => e.testBit v).length := by
  induction L generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, List.filter_cons, bit_eq_one_iff_testBit]
    cases he : e.testBit v
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.length_cons, ih]; omega

private lemma degIn_eq_deg (φ : Fin 10 → α) {K : Finset (Finset α)}
    {e₀ e₁ e₂ e₃ e₄ e₅ e₆ : Finset α}
    (hK : K = {e₀, e₁, e₂, e₃, e₄, e₅, e₆})
    (hnd : [e₀, e₁, e₂, e₃, e₄, e₅, e₆].Nodup) (i : Fin 10) :
    TypeIIICert.degIn ([e₀, e₁, e₂, e₃, e₄, e₅, e₆].map (maskOfFinset φ)) i.val =
      deg K (φ i) := by
  unfold TypeIIICert.degIn deg
  rw [degIn_foldl, Nat.zero_add, List.filter_map, List.length_map]
  have hEq : ([e₀, e₁, e₂, e₃, e₄, e₅, e₆].filter
      ((fun e => Nat.testBit e i.val) ∘ maskOfFinset φ)) =
      ([e₀, e₁, e₂, e₃, e₄, e₅, e₆].filter (fun e => decide (φ i ∈ e))) := by
    apply List.filter_congr
    intro e _
    simp [testBit_maskOfFinset, i.isLt]
  rw [hEq]
  have htoFinset : ([e₀, e₁, e₂, e₃, e₄, e₅, e₆].filter (fun e => decide (φ i ∈ e))).toFinset =
      K.filter (φ i ∈ ·) := by
    rw [hK]
    ext e
    simp
  rw [← htoFinset, List.toFinset_card_of_nodup (hnd.filter _)]

private lemma rep_covers_unordered (ri : Fin 4) {p1 p2 p3 : Nat}
    (h1 : p1 ∈ TypeIIICert.pairs29) (h2 : p2 ∈ TypeIIICert.pairs29) (h3 : p3 ∈ TypeIIICert.pairs29)
    (h12 : (p1 &&& p2) = 0) (h13 : (p1 &&& p3) = 0) (h23 : (p2 &&& p3) = 0)
    (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0) (hp3 : p3 ≠ 0) :
    ∃ t ∈ TypeIIICert.repT4s[ri.val]!,
      (t &&& p1) ≠ 0 ∧ (t &&& p2) ≠ 0 ∧ (t &&& p3) ≠ 0 := by
  have hord : ∀ q1 q2 q3 : Nat,
      q1 ∈ TypeIIICert.pairs29 → q2 ∈ TypeIIICert.pairs29 → q3 ∈ TypeIIICert.pairs29 →
      q1 < q2 → q2 < q3 → (q1 &&& q2) = 0 → (q1 &&& q3) = 0 → (q2 &&& q3) = 0 →
      ∃ t ∈ TypeIIICert.repT4s[ri.val]!,
        (t &&& q1) ≠ 0 ∧ (t &&& q2) ≠ 0 ∧ (t &&& q3) ≠ 0 := by
    intro q1 q2 q3 hq1 hq2 hq3 hlt12 hlt23 hd12 hd13 hd23
    have hcov := all_reps_cover ri
    unfold TypeIIICert.checkRepCoversAllTriples at hcov
    have step1 := List.all_eq_true.mp hcov q1 hq1
    have step2 := List.all_eq_true.mp step1 q2 hq2
    have hcond12 : (q1 < q2 && (q1 &&& q2) == 0) = true := by simp [hlt12, hd12]
    simp only [hcond12, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step2
    have step3 := List.all_eq_true.mp step2 q3 hq3
    have hd123 : ((q1 ||| q2) &&& q3) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have b13 := congrArg (fun n => n.testBit k) hd13
      have b23 := congrArg (fun n => n.testBit k) hd23
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at b13 b23 ⊢
      cases hq3k : q3.testBit k <;> simp_all
    have hcond23 : (q2 < q3 && ((q1 ||| q2) &&& q3) == 0) = true := by simp [hlt23, hd123]
    simp only [hcond23, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step3
    obtain ⟨t, htmem, hthit⟩ := List.any_eq_true.mp step3
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hthit
    exact ⟨t, htmem, hthit.1.1, hthit.1.2, hthit.2⟩
  have hne12 : p1 ≠ p2 := by
    rintro rfl; rw [Nat.and_self] at h12; exact hp1 h12
  have hne13 : p1 ≠ p3 := by
    rintro rfl; rw [Nat.and_self] at h13; exact hp1 h13
  have hne23 : p2 ≠ p3 := by
    rintro rfl; rw [Nat.and_self] at h23; exact hp2 h23
  have h21 : (p2 &&& p1) = 0 := by rw [Nat.and_comm]; exact h12
  have h31 : (p3 &&& p1) = 0 := by rw [Nat.and_comm]; exact h13
  have h32 : (p3 &&& p2) = 0 := by rw [Nat.and_comm]; exact h23
  rcases lt_or_gt_of_ne hne12 with h12lt | h21lt <;>
    rcases lt_or_gt_of_ne hne13 with h13lt | h31lt <;>
    rcases lt_or_gt_of_ne hne23 with h23lt | h32lt
  · exact hord p1 p2 p3 h1 h2 h3 h12lt h23lt h12 h13 h23
  · obtain ⟨t, ht, a, b, c⟩ := hord p1 p3 p2 h1 h3 h2 h13lt h32lt h13 h12 h32
    exact ⟨t, ht, a, c, b⟩
  · omega
  · obtain ⟨t, ht, a, b, c⟩ := hord p3 p1 p2 h3 h1 h2 h31lt h12lt h31 h32 h12
    exact ⟨t, ht, b, c, a⟩
  · obtain ⟨t, ht, a, b, c⟩ := hord p2 p1 p3 h2 h1 h3 h21lt h13lt h21 h23 h13
    exact ⟨t, ht, b, a, c⟩
  · omega
  · obtain ⟨t, ht, a, b, c⟩ := hord p2 p3 p1 h2 h3 h1 h23lt h31lt h23 h21 h31
    exact ⟨t, ht, c, a, b⟩
  · obtain ⟨t, ht, a, b, c⟩ := hord p3 p2 p1 h3 h2 h1 h32lt h21lt h32 h31 h21
    exact ⟨t, ht, c, b, a⟩

private lemma fin10_mem_list (i : Fin 10) : i.val ∈ [0,1,2,3,4,5,6,7,8,9] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have := i.isLt
  omega

private lemma triple_swap23 {a b c : α} : ({a, b, c} : Finset α) = {a, c, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma no_typeIII_cert_elim {H K : Finset (Finset α)} (hL : IsL3 H) (hKL : IsL3 K)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hK_del : K = del H {u})
    {φ : Fin 10 → α} (hφ_inj : Function.Injective φ) (hφ_img : Finset.univ.image φ = verts K)
    (hnbr_in_K : ∀ v ∈ nbrs H u, v ∈ verts K)
    (hd₀_not_nbr : φ 0 ∉ nbrs H u) (hd₁_not_nbr : φ 1 ∉ nbrs H u)
    {f₃ f₄ f₅ f₆ : Finset α}
    (hK_eq7 : K = {{φ 0, φ 1, φ 2}, {φ 0, φ 3, φ 4}, {φ 0, φ 5, φ 6}, f₃, f₄, f₅, f₆})
    (hnd7 : ([{φ 0, φ 1, φ 2}, {φ 0, φ 3, φ 4}, {φ 0, φ 5, φ 6}, f₃, f₄, f₅, f₆] : List (Finset α)).Nodup)
    (hd₁f₃ : φ 1 ∈ f₃) (hd₁f₄ : φ 1 ∈ f₄)
    (hd₀nf₃ : φ 0 ∉ f₃) (hv₂nf₃ : φ 2 ∉ f₃) (hd₀nf₄ : φ 0 ∉ f₄) (hv₂nf₄ : φ 2 ∉ f₄)
    (hd₀nf₅ : φ 0 ∉ f₅) (hd₁nf₅ : φ 1 ∉ f₅) (hd₀nf₆ : φ 0 ∉ f₆) (hd₁nf₆ : φ 1 ∉ f₆)
    (hm34_lt : maskOfFinset φ f₃ < maskOfFinset φ f₄)
    (hm56_lt : maskOfFinset φ f₅ < maskOfFinset φ f₆)
    (hf56_disj : Disjoint f₅ f₆)
    (hS₁_card : ((verts K).filter (fun v => deg K v = 1)).card = 1)
    (hS₂_card : ((verts K).filter (fun v => deg K v = 2)).card = 7)
    (hS₃_card : ((verts K).filter (fun v => deg K v = 3)).card = 2)
    (htau4 : tau K = 4) (htauH_eq5 : tau H = 5) : False := by
  classical
  have hsub_img : ∀ e ∈ K, e ⊆ Finset.univ.image φ := fun e he v hv =>
    hφ_img.symm ▸ mem_verts_of_mem he hv
  have he₁K : ({φ 0, φ 3, φ 4} : Finset α) ∈ K := by rw [hK_eq7]; simp
  have he₂K : ({φ 0, φ 5, φ 6} : Finset α) ∈ K := by rw [hK_eq7]; simp
  have hf₃K : f₃ ∈ K := by rw [hK_eq7]; simp
  have hf₄K : f₄ ∈ K := by rw [hK_eq7]; simp
  have hf₅K : f₅ ∈ K := by rw [hK_eq7]; simp
  have hf₆K : f₆ ∈ K := by rw [hK_eq7]; simp
  have hv₃v₄ : φ 3 ≠ φ 4 := hφ_inj.ne (by decide)
  have hv₅v₆ : φ 5 ≠ φ 6 := hφ_inj.ne (by decide)
  have hnd7' := hnd7
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd7'
  have hf34 : f₃ ≠ f₄ := hnd7'.2.2.2.1.1
  have hf53 : f₅ ≠ f₃ := Ne.symm hnd7'.2.2.2.1.2.1
  have hf54 : f₅ ≠ f₄ := Ne.symm hnd7'.2.2.2.2.1.1
  have hf63 : f₆ ≠ f₃ := Ne.symm hnd7'.2.2.2.1.2.2
  have hf64 : f₆ ≠ f₄ := Ne.symm hnd7'.2.2.2.2.1.2
  set m3 := maskOfFinset φ f₃
  set m4 := maskOfFinset φ f₄
  set m5 := maskOfFinset φ f₅
  set m6 := maskOfFinset φ f₆
  have hm0 : maskOfFinset φ {φ 0, φ 1, φ 2} = 7 := by
    rw [maskOfFinset_triple φ hφ_inj 0 1 2]; decide
  have hm1 : maskOfFinset φ {φ 0, φ 3, φ 4} = 25 := by
    rw [maskOfFinset_triple φ hφ_inj 0 3 4]; decide
  have hm2 : maskOfFinset φ {φ 0, φ 5, φ 6} = 97 := by
    rw [maskOfFinset_triple φ hφ_inj 0 5 6]; decide
  -- Show m3, m4 ∈ pairs1
  have hmem_pairs1 : ∀ f ∈ K, φ 1 ∈ f → φ 0 ∉ f → φ 2 ∉ f →
      maskOfFinset φ f ∈ TypeIIICert.pairs1 := by
    intro f hf hd1f hd0f hv2f
    obtain ⟨x, y, hd1x, hd1y, hxy, rfl⟩ := exists_eq_triple (hKL.card3 f hf) hd1f
    obtain ⟨ix, -, rfl⟩ := Finset.mem_image.mp (hsub_img _ hf (by simp : x ∈ ({φ 1, x, y} : Finset α)))
    obtain ⟨iy, -, rfl⟩ := Finset.mem_image.mp (hsub_img _ hf (by simp : y ∈ ({φ 1, φ ix, y} : Finset α)))
    have hix_ge3 : 3 ≤ ix.val := by
      by_contra hlt
      have hcases : ix = 0 ∨ ix = 1 ∨ ix = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hd0f (by simp)
      · exact hd1x rfl
      · exact hv2f (by simp)
    have hiy_ge3 : 3 ≤ iy.val := by
      by_contra hlt
      have hcases : iy = 0 ∨ iy = 1 ∨ iy = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hd0f (by simp)
      · exact hd1y rfl
      · exact hv2f (by simp)
    have hixy : ix ≠ iy := fun h => hxy (congrArg φ h)
    have hlin34 : ¬ (φ 3 ∈ ({φ 1, φ ix, φ iy} : Finset α) ∧ φ 4 ∈ ({φ 1, φ ix, φ iy} : Finset α)) := by
      rintro ⟨h3, h4⟩
      have hne : ({φ 1, φ ix, φ iy} : Finset α) ≠ {φ 0, φ 3, φ 4} := fun h => hd0f (by rw [h]; simp)
      exact hne (eq_of_two_common hKL hf he₁K hv₃v₄ h3 h4 (by simp) (by simp))
    have hlin56 : ¬ (φ 5 ∈ ({φ 1, φ ix, φ iy} : Finset α) ∧ φ 6 ∈ ({φ 1, φ ix, φ iy} : Finset α)) := by
      rintro ⟨h5, h6⟩
      have hne : ({φ 1, φ ix, φ iy} : Finset α) ≠ {φ 0, φ 5, φ 6} := fun h => hd0f (by rw [h]; simp)
      exact hne (eq_of_two_common hKL hf he₂K hv₅v₆ h5 h6 (by simp) (by simp))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hixy) with hlt | hlt
    · rw [maskOfFinset_triple φ hφ_inj 1 ix iy]
      refine mem_pairs1_of_fin10 ix iy hix_ge3 hlt ?_ ?_
      · rintro ⟨h3, h4⟩
        exact hlin34 ⟨by rw [show (3 : Fin 10) = ix from Fin.ext h3.symm]; simp,
          by rw [show (4 : Fin 10) = iy from Fin.ext h4.symm]; simp⟩
      · rintro ⟨h5, h6⟩
        exact hlin56 ⟨by rw [show (5 : Fin 10) = ix from Fin.ext h5.symm]; simp,
          by rw [show (6 : Fin 10) = iy from Fin.ext h6.symm]; simp⟩
    · rw [triple_swap23, maskOfFinset_triple φ hφ_inj 1 iy ix]
      refine mem_pairs1_of_fin10 iy ix hiy_ge3 hlt ?_ ?_
      · rintro ⟨h3, h4⟩
        exact hlin34 ⟨by rw [show (3 : Fin 10) = iy from Fin.ext h3.symm]; simp,
          by rw [show (4 : Fin 10) = ix from Fin.ext h4.symm]; simp⟩
      · rintro ⟨h5, h6⟩
        exact hlin56 ⟨by rw [show (5 : Fin 10) = iy from Fin.ext h5.symm]; simp,
          by rw [show (6 : Fin 10) = ix from Fin.ext h6.symm]; simp⟩
  have hm3_p1 : m3 ∈ TypeIIICert.pairs1 := hmem_pairs1 f₃ hf₃K hd₁f₃ hd₀nf₃ hv₂nf₃
  have hm4_p1 : m4 ∈ TypeIIICert.pairs1 := hmem_pairs1 f₄ hf₄K hd₁f₄ hd₀nf₄ hv₂nf₄
  -- Show m5, m6 ∈ triples29E
  have hmem_tri29 : ∀ f ∈ K, φ 0 ∉ f → φ 1 ∉ f → maskOfFinset φ f ∈ TypeIIICert.triples29E := by
    intro f hf hd0f hd1f
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (hKL.card3 f hf)
    obtain ⟨ix, -, rfl⟩ := Finset.mem_image.mp (hsub_img _ hf (by simp : x ∈ ({x, y, z} : Finset α)))
    obtain ⟨iy, -, rfl⟩ := Finset.mem_image.mp (hsub_img _ hf (by simp : y ∈ ({φ ix, y, z} : Finset α)))
    obtain ⟨iz, -, rfl⟩ := Finset.mem_image.mp (hsub_img _ hf (by simp : z ∈ ({φ ix, φ iy, z} : Finset α)))
    have hge2 : ∀ i : Fin 10, φ i ∈ ({φ ix, φ iy, φ iz} : Finset α) → 2 ≤ i.val := by
      intro i hi
      by_contra hlt
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl
      · exact hd0f hi
      · exact hd1f hi
    have hix2 : 2 ≤ ix.val := hge2 ix (by simp)
    have hiy2 : 2 ≤ iy.val := hge2 iy (by simp)
    have hiz2 : 2 ≤ iz.val := hge2 iz (by simp)
    have hixy : ix ≠ iy := fun h => hxy (congrArg φ h)
    have hixz : ix ≠ iz := fun h => hxz (congrArg φ h)
    have hiyz : iy ≠ iz := fun h => hyz (congrArg φ h)
    have hlin34 : ¬ (φ 3 ∈ ({φ ix, φ iy, φ iz} : Finset α) ∧ φ 4 ∈ ({φ ix, φ iy, φ iz} : Finset α)) := by
      rintro ⟨h3, h4⟩
      have hne : ({φ ix, φ iy, φ iz} : Finset α) ≠ {φ 0, φ 3, φ 4} := fun h => hd0f (by rw [h]; simp)
      exact hne (eq_of_two_common hKL hf he₁K hv₃v₄ h3 h4 (by simp) (by simp))
    have hlin56 : ¬ (φ 5 ∈ ({φ ix, φ iy, φ iz} : Finset α) ∧ φ 6 ∈ ({φ ix, φ iy, φ iz} : Finset α)) := by
      rintro ⟨h5, h6⟩
      have hne : ({φ ix, φ iy, φ iz} : Finset α) ≠ {φ 0, φ 5, φ 6} := fun h => hd0f (by rw [h]; simp)
      exact hne (eq_of_two_common hKL hf he₂K hv₅v₆ h5 h6 (by simp) (by simp))
    have hgo : ∀ a b c : Fin 10, ({φ ix, φ iy, φ iz} : Finset α) = {φ a, φ b, φ c} →
        2 ≤ a.val → a.val < b.val → b.val < c.val →
        maskOfFinset φ {φ ix, φ iy, φ iz} ∈ TypeIIICert.triples29E := by
      intro a b c heq ha hab hbc
      rw [heq, maskOfFinset_triple φ hφ_inj a b c]
      refine mem_triples29E_of_fin10 a b c ha hab hbc ?_ ?_ ?_ ?_
      · rintro ⟨h3, h4⟩
        exact hlin34 ⟨by rw [heq, show (3 : Fin 10) = a from Fin.ext h3.symm]; simp,
          by rw [heq, show (4 : Fin 10) = b from Fin.ext h4.symm]; simp⟩
      · rintro ⟨h3, h4⟩
        exact hlin34 ⟨by rw [heq, show (3 : Fin 10) = b from Fin.ext h3.symm]; simp,
          by rw [heq, show (4 : Fin 10) = c from Fin.ext h4.symm]; simp⟩
      · rintro ⟨h5, h6⟩
        exact hlin56 ⟨by rw [heq, show (5 : Fin 10) = a from Fin.ext h5.symm]; simp,
          by rw [heq, show (6 : Fin 10) = b from Fin.ext h6.symm]; simp⟩
      · rintro ⟨h5, h6⟩
        exact hlin56 ⟨by rw [heq, show (5 : Fin 10) = b from Fin.ext h5.symm]; simp,
          by rw [heq, show (6 : Fin 10) = c from Fin.ext h6.symm]; simp⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hixy) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hixz) with h2 | h2 <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hiyz) with h3 | h3
    · exact hgo ix iy iz rfl hix2 h1 h3
    · exact hgo ix iz iy triple_swap23 hix2 h2 h3
    · omega
    · exact hgo iz ix iy (triple_swap23.trans (Finset.insert_comm _ _ _)) hiz2 h2 h1
    · exact hgo iy ix iz (Finset.insert_comm _ _ _) hiy2 h1 h2
    · omega
    · exact hgo iy iz ix ((Finset.insert_comm _ _ _).trans triple_swap23) hiy2 h3 h2
    · exact hgo iz iy ix (((Finset.insert_comm _ _ _).trans triple_swap23).trans (Finset.insert_comm _ _ _)) hiz2 h3 h1
  have hm5_t : m5 ∈ TypeIIICert.triples29E := hmem_tri29 f₅ hf₅K hd₀nf₅ hd₁nf₅
  have hm6_t : m6 ∈ TypeIIICert.triples29E := hmem_tri29 f₆ hf₆K hd₀nf₆ hd₁nf₆
  have hpop_lin : ∀ e₁' e₂' : Finset α, e₁' ∈ K → e₂' ∈ K → e₁' ≠ e₂' →
      TypeIIICert.popcount10 (maskOfFinset φ e₁' &&& maskOfFinset φ e₂') < 2 := by
    intro e₁' e₂' h1 h2 hne
    rw [← maskOfFinset_inter, popcount10_maskOfFinset φ hφ_inj
      (Finset.inter_subset_left.trans (hsub_img e₁' h1))]
    have := hKL.linear e₁' h1 e₂' h2 hne
    omega
  have hp34 : TypeIIICert.popcount10 (m3 &&& m4) < 2 := hpop_lin f₃ f₄ hf₃K hf₄K hf34
  have hp53 : TypeIIICert.popcount10 (m5 &&& m3) < 2 := hpop_lin f₅ f₃ hf₅K hf₃K hf53
  have hp54 : TypeIIICert.popcount10 (m5 &&& m4) < 2 := hpop_lin f₅ f₄ hf₅K hf₄K hf54
  have hp63 : TypeIIICert.popcount10 (m6 &&& m3) < 2 := hpop_lin f₆ f₃ hf₆K hf₃K hf63
  have hp64 : TypeIIICert.popcount10 (m6 &&& m4) < 2 := hpop_lin f₆ f₄ hf₆K hf₄K hf64
  have hm56_disj : (m5 &&& m6) = 0 := by
    rw [← maskOfFinset_inter, maskOfFinset_eq_zero_iff φ (Finset.inter_subset_left.trans (hsub_img f₅ hf₅K))]
    exact Finset.disjoint_iff_inter_eq_empty.mp hf56_disj
  -- Check hasDegSeq33271
  have hmap7 : ([{φ 0, φ 1, φ 2}, {φ 0, φ 3, φ 4}, {φ 0, φ 5, φ 6}, f₃, f₄, f₅, f₆] : List (Finset α)).map
      (maskOfFinset φ) = [7, 25, 97, m3, m4, m5, m6] := by
    simp [hm0, hm1, hm2, m3, m4, m5, m6]
  have hdeg_match : ∀ i : Fin 10,
      TypeIIICert.degIn [7, 25, 97, m3, m4, m5, m6] i.val = deg K (φ i) := by
    intro i
    rw [← hmap7]
    exact degIn_eq_deg φ hK_eq7 hnd7 i
  have hds_count : ∀ c : Nat,
      (([0,1,2,3,4,5,6,7,8,9].map (TypeIIICert.degIn [7, 25, 97, m3, m4, m5, m6])).filter
        (· == c)).length = ((verts K).filter (fun v => deg K v = c)).card := by
    intro c
    have hlist : ([0,1,2,3,4,5,6,7,8,9] : List Nat) = (List.finRange 10).map Fin.val := by decide
    rw [hlist, List.map_map]
    have hcongr : (List.finRange 10).map (TypeIIICert.degIn [7, 25, 97, m3, m4, m5, m6] ∘ Fin.val) =
        (List.finRange 10).map (fun i => deg K (φ i)) := by
      apply List.map_congr_left
      intro i _; exact hdeg_match i
    rw [hcongr, List.filter_map, List.length_map]
    have htoF : (((List.finRange 10).filter (fun i => (deg K (φ i) == c))).map φ).toFinset =
        (verts K).filter (fun v => deg K v = c) := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hφ_img ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i), hi⟩
      · rintro ⟨hv, hvc⟩
        rw [← hφ_img] at hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨i, hvc, rfl⟩
    rw [← htoF, List.toFinset_card_of_nodup (((List.nodup_finRange 10).filter _).map hφ_inj),
      List.length_map]
    rfl
  have hdegseq : TypeIIICert.hasDegSeq33271 [7, 25, 97, m3, m4, m5, m6] = true := by
    unfold TypeIIICert.hasDegSeq33271
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [hds_count 1, hds_count 2, hds_count 3]
    exact ⟨⟨hS₁_card, hS₂_card⟩, hS₃_card⟩
  -- Apply TypeIIICert classification!
  have hvalid : TypeIIICert.validCand m3 m4 m5 m6 = true := by
    unfold TypeIIICert.validCand
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hm34_lt, hp34⟩, hm56_lt⟩, hm56_disj⟩, hp53⟩, hp54⟩, hp63⟩, hp64⟩, hdegseq⟩
  have hce3 := all_pairs1_checkE3 m3 hm3_p1
  unfold TypeIIICert.checkE3 at hce3
  have hstep1 := List.all_eq_true.mp hce3 m4 hm4_p1
  have hc34 : (m3 < m4 && TypeIIICert.popcount10 (m3 &&& m4) < 2) = true := by
    simp [hm34_lt, hp34]
  simp only [hc34, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep1
  have hm5_tr : m5 ∈ TypeIIICert.triples29E.filter
      (fun t => TypeIIICert.popcount10 (t &&& m3) < 2 && TypeIIICert.popcount10 (t &&& m4) < 2) :=
    List.mem_filter.mpr ⟨hm5_t, by simp [hp53, hp54]⟩
  have hm6_tr : m6 ∈ TypeIIICert.triples29E.filter
      (fun t => TypeIIICert.popcount10 (t &&& m3) < 2 && TypeIIICert.popcount10 (t &&& m4) < 2) :=
    List.mem_filter.mpr ⟨hm6_t, by simp [hp63, hp64]⟩
  have hcert : TypeIIICert.checkCandCert m3 m4 m5 m6 (TypeIIICert.certFor m3 m4 m5 m6) = true := by
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp hstep1 m5 hm5_tr) m6 hm6_tr
    simpa [hvalid] using h2
  -- Case split on the certificate
  cases hcf : TypeIIICert.certFor m3 m4 m5 m6 with
  | none =>
    rw [hcf] at hcert
    simp [TypeIIICert.checkCandCert] at hcert
  | t3 tm =>
    rw [hcf] at hcert
    unfold TypeIIICert.checkCandCert TypeIIICert.isTransversal at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨hpop3, hhit⟩ := hcert
    let T := (Finset.univ.filter fun i : Fin 10 => tm.testBit i.val).image φ
    have hTcard : T.card ≤ 3 := by
      calc T.card ≤ (Finset.univ.filter fun i : Fin 10 => tm.testBit i.val).card := Finset.card_image_le
        _ = TypeIIICert.popcount10 tm := (popcount10_eq_card_filter tm).symm
        _ ≤ 3 := hpop3
    have hTtr : IsTransversal K T := by
      intro e he
      have hmemL : maskOfFinset φ e ∈ [7, 25, 97, m3, m4, m5, m6] := by
        rw [hK_eq7] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hm0, hm1, hm2, m3, m4, m5, m6]
      have hne0 := hhit (maskOfFinset φ e) hmemL
      obtain ⟨i, hi_e, hi_t⟩ := exists_bit_lt10_of_and_ne_zero (maskOfFinset_lt1024 φ e) hne0
      rw [testBit_maskOfFinset] at hi_e
      simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq] at hi_e
      exact ⟨φ i, Finset.mem_inter.mpr ⟨hi_e,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_t⟩, rfl⟩⟩⟩
    have hle := tau_le_card hTtr
    omega
  | rep ri ai =>
    rw [hcf] at hcert
    obtain ⟨hri, hai⟩ := checkCandCert_rep_bounds m3 m4 m5 m6 ri ai hcert
    unfold TypeIIICert.checkCandCert TypeIIICert.sameEdgeSet at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
    set mp := TypeIIICert.baseAuts[ai]!
    have hmp_p := List.all_eq_true.mp baseAuts_lt10 ⟨ai, hai⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hmp_p
    have hmp_lt : ∀ x : Fin 10, mp[x.val]! < 10 := fun x => hmp_p.1.1.1.2 x (List.mem_finRange _)
    have hmp0 : mp[0]! = 0 := hmp_p.1.1.2
    have hmp1 : mp[1]! = 1 := hmp_p.1.2
    have hmp_bij := List.all_eq_true.mp TypeIIICert.base_auts_bijective ai (List.mem_range.mpr hai)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hmp_bij
    have hmp_surj : ∀ y : Fin 10, ∃ x : Fin 10, mp[x.val]! = y.val := by
      intro y
      obtain ⟨x, hxL, hxy⟩ := hmp_bij.2 y.val (fin10_mem_list y)
      have hxlt : x < 10 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL; omega
      exact ⟨⟨x, hxlt⟩, hxy⟩
    have hpull : ∀ v ∈ nbrs H u, ∃ x : Fin 10, 2 ≤ x.val ∧ φ ⟨mp[x.val]!, hmp_lt x⟩ = v := by
      intro v hv
      have hvK : v ∈ Finset.univ.image φ := hφ_img.symm ▸ hnbr_in_K v hv
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hvK
      obtain ⟨x, hxy⟩ := hmp_surj y
      have hx2 : 2 ≤ x.val := by
        by_contra hlt
        have hc : x.val = 0 ∨ x.val = 1 := by omega
        rcases hc with h0 | h1
        · have hy0 : y = 0 := Fin.ext (by rw [← hxy, h0, hmp0]; rfl)
          subst hy0; exact hd₀_not_nbr hv
        · have hy1 : y = 1 := Fin.ext (by rw [← hxy, h1, hmp1]; rfl)
          subst hy1; exact hd₁_not_nbr hv
      exact ⟨x, hx2, congrArg φ (Fin.ext hxy)⟩
    have hN_eq : nbrs H u = {a₁, b₁, a₂, b₂, a₃, b₃} := nbrs_eq_of_star3 hL hs
    obtain ⟨-, ⟨ha₁b₁, ha₁a₂, ha₁b₂, ha₁a₃, ha₁b₃⟩, ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩,
      ⟨ha₂b₂, ha₂a₃, ha₂b₃⟩, ⟨hb₂a₃, hb₂b₃⟩, ha₃b₃⟩ := hs.distinct hL
    obtain ⟨xa₁, hxa₁2, hxa₁⟩ := hpull a₁ (by rw [hN_eq]; simp)
    obtain ⟨xb₁, hxb₁2, hxb₁⟩ := hpull b₁ (by rw [hN_eq]; simp)
    obtain ⟨xa₂, hxa₂2, hxa₂⟩ := hpull a₂ (by rw [hN_eq]; simp)
    obtain ⟨xb₂, hxb₂2, hxb₂⟩ := hpull b₂ (by rw [hN_eq]; simp)
    obtain ⟨xa₃, hxa₃2, hxa₃⟩ := hpull a₃ (by rw [hN_eq]; simp)
    obtain ⟨xb₃, hxb₃2, hxb₃⟩ := hpull b₃ (by rw [hN_eq]; simp)
    have hne_of_img : ∀ {x y : Fin 10}, φ ⟨mp[x.val]!, hmp_lt x⟩ ≠ φ ⟨mp[y.val]!, hmp_lt y⟩ → x ≠ y := by
      intro x y hne hxy; subst hxy; exact hne rfl
    have mk_pair29 : ∀ x y : Fin 10, 2 ≤ x.val → 2 ≤ y.val → x ≠ y →
        ((1 <<< x.val) ||| (1 <<< y.val)) ∈ TypeIIICert.pairs29 ∧
        ((1 <<< x.val) ||| (1 <<< y.val)) ≠ 0 := by
      intro x y hx2 hy2 hxy
      constructor
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
        · exact mem_pairs29_of_fin10 x y hx2 hlt
        · rw [Nat.or_comm]; exact mem_pairs29_of_fin10 y x hy2 hlt
      · intro h0
        have hb := congrArg (fun n => n.testBit x.val) h0
        simp [Nat.testBit_or] at hb
    let p1 := (1 <<< xa₁.val) ||| (1 <<< xb₁.val)
    let p2 := (1 <<< xa₂.val) ||| (1 <<< xb₂.val)
    let p3 := (1 <<< xa₃.val) ||| (1 <<< xb₃.val)
    obtain ⟨hp1m, hp1ne⟩ := mk_pair29 xa₁ xb₁ hxa₁2 hxb₁2 (hne_of_img (by rw [hxa₁, hxb₁]; exact ha₁b₁))
    obtain ⟨hp2m, hp2ne⟩ := mk_pair29 xa₂ xb₂ hxa₂2 hxb₂2 (hne_of_img (by rw [hxa₂, hxb₂]; exact ha₂b₂))
    obtain ⟨hp3m, hp3ne⟩ := mk_pair29 xa₃ xb₃ hxa₃2 hxb₃2 (hne_of_img (by rw [hxa₃, hxb₃]; exact ha₃b₃))
    have pair_disj : ∀ x1 y1 x2 y2 : Fin 10,
        x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 →
        (((1 <<< x1.val) ||| (1 <<< y1.val)) &&& ((1 <<< x2.val) ||| (1 <<< y2.val))) = 0 := by
      intro x1 y1 x2 y2 h1 h2 h3 h4
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft, Nat.zero_testBit]
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hL | hL, hR | hR⟩
      · exact h1 (Fin.ext (hL.trans hR.symm))
      · exact h2 (Fin.ext (hL.trans hR.symm))
      · exact h3 (Fin.ext (hL.trans hR.symm))
      · exact h4 (Fin.ext (hL.trans hR.symm))
    have hp12 : (p1 &&& p2) = 0 := pair_disj xa₁ xb₁ xa₂ xb₂
      (hne_of_img (by rw [hxa₁, hxa₂]; exact ha₁a₂))
      (hne_of_img (by rw [hxa₁, hxb₂]; exact ha₁b₂))
      (hne_of_img (by rw [hxb₁, hxa₂]; exact hb₁a₂))
      (hne_of_img (by rw [hxb₁, hxb₂]; exact hb₁b₂))
    have hp13 : (p1 &&& p3) = 0 := pair_disj xa₁ xb₁ xa₃ xb₃
      (hne_of_img (by rw [hxa₁, hxa₃]; exact ha₁a₃))
      (hne_of_img (by rw [hxa₁, hxb₃]; exact ha₁b₃))
      (hne_of_img (by rw [hxb₁, hxa₃]; exact hb₁a₃))
      (hne_of_img (by rw [hxb₁, hxb₃]; exact hb₁b₃))
    have hp23 : (p2 &&& p3) = 0 := pair_disj xa₂ xb₂ xa₃ xb₃
      (hne_of_img (by rw [hxa₂, hxa₃]; exact ha₂a₃))
      (hne_of_img (by rw [hxa₂, hxb₃]; exact ha₂b₃))
      (hne_of_img (by rw [hxb₂, hxa₃]; exact hb₂a₃))
      (hne_of_img (by rw [hxb₂, hxb₃]; exact hb₂b₃))
    obtain ⟨t, htmem, htp1, htp2, htp3⟩ :=
      rep_covers_unordered ⟨ri, hri⟩ hp1m hp2m hp3m hp12 hp13 hp23 hp1ne hp2ne hp3ne
    have htvalid := List.all_eq_true.mp TypeIIICert.rep_t4s_valid ri (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have htvalid' := List.all_eq_true.mp htvalid t htmem
    simp only [Bool.and_eq_true, beq_iff_eq] at htvalid'
    obtain ⟨htpop4, httrans⟩ := htvalid'
    let T := (Finset.univ.filter fun x : Fin 10 => t.testBit x.val).image
      (fun x : Fin 10 => φ ⟨mp[x.val]!, hmp_lt x⟩)
    have hTcard : T.card ≤ 4 := by
      calc T.card ≤ (Finset.univ.filter fun x : Fin 10 => t.testBit x.val).card := Finset.card_image_le
        _ = TypeIIICert.popcount10 t := (popcount10_eq_card_filter t).symm
        _ = 4 := htpop4
    have hit_pair : ∀ (x y : Fin 10), (t &&& ((1 <<< x.val) ||| (1 <<< y.val))) ≠ 0 →
        φ ⟨mp[x.val]!, hmp_lt x⟩ ∈ T ∨ φ ⟨mp[y.val]!, hmp_lt y⟩ ∈ T := by
      intro x y hne0
      have hlt : ((1 <<< x.val) ||| (1 <<< y.val)) < 1024 := by
        change ((1 <<< x.val) ||| (1 <<< y.val)) < 2 ^ 10
        apply Nat.or_lt_two_pow
        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) x.isLt
        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) y.isLt
      rw [Nat.and_comm] at hne0
      obtain ⟨z, hz_p, hz_t⟩ := exists_bit_lt10_of_and_ne_zero hlt hne0
      simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hz_p
      rcases hz_p with hzx | hzy
      · have hEq : x = z := Fin.ext hzx
        subst hEq
        exact Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_t⟩, rfl⟩)
      · have hEq : y = z := Fin.ext hzy
        subst hEq
        exact Or.inr (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_t⟩, rfl⟩)
    have hT_hits_H : IsTransversal H T := by
      intro e heH
      by_cases hue : u ∈ e
      · rcases hs.eq_of_mem e heH hue with rfl | rfl | rfl
        · rcases hit_pair xa₁ xb₁ htp1 with h | h
          · rw [hxa₁] at h; exact ⟨a₁, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
          · rw [hxb₁] at h; exact ⟨b₁, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
        · rcases hit_pair xa₂ xb₂ htp2 with h | h
          · rw [hxa₂] at h; exact ⟨a₂, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
          · rw [hxb₂] at h; exact ⟨b₂, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
        · rcases hit_pair xa₃ xb₃ htp3 with h | h
          · rw [hxa₃] at h; exact ⟨a₃, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
          · rw [hxb₃] at h; exact ⟨b₃, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
      · have heK : e ∈ K := by
          rw [hK_del]; exact Finset.mem_filter.mpr ⟨heH, Finset.disjoint_singleton_right.mpr hue⟩
        have hmemL : maskOfFinset φ e ∈ [7, 25, 97, m3, m4, m5, m6] := by
          rw [hK_eq7] at heK
          simp only [Finset.mem_insert, Finset.mem_singleton] at heK
          rcases heK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hm0, hm1, hm2, m3, m4, m5, m6]
        have hcont := hcert.2 (maskOfFinset φ e) hmemL
        rw [List.contains_iff_exists_mem_beq] at hcont
        obtain ⟨e', he'map, he'eq⟩ := hcont
        simp only [beq_iff_eq] at he'eq
        obtain ⟨er, her, rfl⟩ := List.mem_map.mp he'map
        have her_lt : er < 1024 :=
          of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp reps_edges_lt1024 ⟨ri, hri⟩
            (List.mem_finRange _)) er her)
        unfold TypeIIICert.isTransversal at httrans
        have hhit_er : (er &&& t) ≠ 0 := by
          have := List.all_eq_true.mp httrans er her
          simpa [bne_iff_ne] using this
        obtain ⟨x, hx_er, hx_t⟩ := exists_bit_lt10_of_and_ne_zero her_lt hhit_er
        have hbit_e : (maskOfFinset φ e).testBit (mp[x.val]!) = true := by
          rw [he'eq, testBit_applyPermEdge]
          rw [List.any_eq_true]
          exact ⟨x.val, fin10_mem_list x, by simp [hx_er]⟩
        rw [testBit_maskOfFinset] at hbit_e
        simp only [hmp_lt x, ↓reduceDIte, decide_eq_true_eq] at hbit_e
        exact ⟨φ ⟨mp[x.val]!, hmp_lt x⟩, Finset.mem_inter.mpr ⟨hbit_e,
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_t⟩, rfl⟩⟩⟩
    have htauH_le4 : tau H ≤ 4 := (tau_le_card hT_hits_H).trans hTcard
    omega

/-- Type-III Elimination: a deg-3 vertex `u` adjacent to a deg-2 vertex `y` cannot have
`(comps (del H {u})).card = 1`. -/
lemma no_typeIII [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u y : α} (hu3 : deg H u = 3) (hy : y ∈ nbrs H u) (hy2 : deg H y = 2)
    (h1comp : (comps (del H {u})).card = 1) : False := by
  classical
  have hneg : phi H < 0 := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  set K := del H {u} with hKdef
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hK_inK : InK K := InK.mono hH.1 hKH
  have hKL : IsL3 K := hK_inK.1
  have hK_card_eq : H.card = K.card + 3 := by
    have := card_eq_card_del_add_deg H u
    rw [← hKdef] at this; omega
  have hK_lt : K.card < H.card := by omega
  have hKc : ncomp K = 1 := by rw [ncomp_eq_card_comps]; exact h1comp
  have hneK : ∀ e ∈ K, e.Nonempty := InK.edges_nonempty hK_inK
  -- Lost vertices count = 0 and phi K = 0
  have hi := lemma5_ineq_i hH hneg hu
  have hii := lemma5_ineq_ii hH hu
  rw [← hKdef] at hi hii
  have hkl := card_heavy_add_light (comps K)
  have hi0 : ((verts H \ verts K).erase u).card = 0 := by omega
  have hlost : (verts H \ verts K).erase u = ∅ := Finset.card_eq_zero.mp hi0
  have h2sum := lemma2_sum hH hu
  rw [← phi_eq_sum_comps hneK, h1comp, hu3, hi0] at h2sum
  have hK_good : Good K := hH.2.2 K hK_inK hK_lt
  have hKphi0 : phi K = 0 := by
    have hnn := hK_good.1
    push_cast at h2sum
    omega
  -- Every neighbor of u lies in verts K and has deg K v ≤ 2
  have hnbr_in_K : ∀ v ∈ nbrs H u, v ∈ verts K := by
    intro v hv
    obtain ⟨hvu, e, he, -, hve⟩ := mem_nbrs.mp hv
    by_contra hvK
    have hm : v ∈ (verts H \ verts K).erase u :=
      Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨mem_verts_of_mem he hve, hvK⟩⟩
    rw [hlost] at hm; simp at hm
  have hnbr_degK : ∀ v ∈ nbrs H u, deg K v + 1 = deg H v := by
    intro v hv
    obtain ⟨hvu, e₀, he₀, hue₀, hve₀⟩ := mem_nbrs.mp hv
    have hfil : K.filter (v ∈ ·) = (H.filter (v ∈ ·)).erase e₀ := by
      ext g
      simp only [K, del, Finset.mem_filter, Finset.mem_erase, Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨⟨hgH, hug⟩, hvg⟩
        exact ⟨fun h => hug (h ▸ hue₀), hgH, hvg⟩
      · rintro ⟨hge, hgH, hvg⟩
        refine ⟨⟨hgH, fun hug => hge ?_⟩, hvg⟩
        exact eq_of_two_common hL hgH he₀ (Ne.symm hvu) hug hvg hue₀ hve₀
    unfold deg
    rw [hfil]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he₀, hve₀⟩)
  -- y is a leaf of K
  have hyK : y ∈ verts K := hnbr_in_K y hy
  have hy_deg1 : deg K y = 1 := by have := hnbr_degK y hy; omega
  have hK_leaf : HasLeaf K := ⟨y, hyK, hy_deg1⟩
  -- Since phi K = 0 and Good K, we must have IsLeafyEx K
  have hEx : IsLeafyEx K := by
    by_contra hnEx
    have := hK_good.2 hKc hK_leaf hnEx
    omega
  -- Obtain the 3 edges at u and their 6 distinct neighbors
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, hs⟩ := exists_star3 hL hu3
  have hdist := hs.distinct hL
  obtain ⟨⟨hua₁, hub₁, hua₂, hub₂, hua₃, hub₃⟩,
    ⟨ha₁b₁, ha₁a₂, ha₁b₂, ha₁a₃, ha₁b₃⟩,
    ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩,
    ⟨ha₂b₂, ha₂a₃, ha₂b₃⟩, ⟨hb₂a₃, hb₂b₃⟩, ha₃b₃⟩ := hdist
  have hN_eq : nbrs H u = {a₁, b₁, a₂, b₂, a₃, b₃} := nbrs_eq_of_star3 hL hs
  have hN_card : (nbrs H u).card = 6 := by
    rw [hN_eq, Finset.card_insert_of_notMem (by simp [ha₁b₁, ha₁a₂, ha₁b₂, ha₁a₃, ha₁b₃]),
      Finset.card_insert_of_notMem (by simp [hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃]),
      Finset.card_insert_of_notMem (by simp [ha₂b₂, ha₂a₃, ha₂b₃]),
      Finset.card_insert_of_notMem (by simp [hb₂a₃, hb₂b₃]),
      Finset.card_pair ha₃b₃]
  -- Rule out K.card = 1 (since |verts K| ≥ |nbrs H u| = 6 > 3)
  rcases hEx with hK1 | ⟨hK7, hV10, htau4, z₀, hz₀K, hz₀1, hz₀uniq⟩
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hK1
    have hV3 : (verts K).card = 3 := by
      rw [hc, show verts ({c} : Finset (Finset α)) = c by simp [verts]]
      exact hKL.card3 c (by rw [hc]; simp)
    have h6le := Finset.card_le_card hnbr_in_K
    omega
  -- Degree sequence of K is [3, 3, 2^7, 1]
  have hdegK_le3 : ∀ v ∈ verts K, deg K v ≤ 3 := fun v _ =>
    (deg_mono hKH v).trans (lemma5 hH hneg v)
  let S₁ := (verts K).filter (fun v => deg K v = 1)
  let S₂ := (verts K).filter (fun v => deg K v = 2)
  let S₃ := (verts K).filter (fun v => deg K v = 3)
  have hS₁ : S₁ = {z₀} := by
    ext v
    simp only [S₁, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hv, h1⟩ => hz₀uniq v hv h1, fun hv => hv ▸ ⟨hz₀K, hz₀1⟩⟩
  have hS₁_card : S₁.card = 1 := by rw [hS₁, Finset.card_singleton]
  have hS_part : S₁.card + S₂.card + S₃.card = 10 := by
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]; intro v h12 h3
      have c := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have a := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
    have hu : (S₁ ∪ S₂) ∪ S₃ = verts K := by
      ext v
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have h1 := one_le_deg hv
        have h3 := hdegK_le3 v hv
        have hcases : deg K v = 1 ∨ deg K v = 2 ∨ deg K v = 3 := by omega
        rcases hcases with h | h | h <;> simp [hv, h]
    have hcard := Finset.card_union_of_disjoint hdisj123
    rw [Finset.card_union_of_disjoint hdisj12, hu, hV10] at hcard
    omega
  have hS_sum : 1 * S₁.card + 2 * S₂.card + 3 * S₃.card = 21 := by
    have hsum := sum_deg_eq hKL
    rw [hK7] at hsum
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]; intro v h12 h3
      have c := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have a := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
    have hu : (S₁ ∪ S₂) ∪ S₃ = verts K := by
      ext v
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have h1 := one_le_deg hv
        have h3 := hdegK_le3 v hv
        have hcases : deg K v = 1 ∨ deg K v = 2 ∨ deg K v = 3 := by omega
        rcases hcases with h | h | h <;> simp [hv, h]
    rw [← hu, Finset.sum_union hdisj123, Finset.sum_union hdisj12] at hsum
    have hs1 : ∑ v ∈ S₁, deg K v = 1 * S₁.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs2 : ∑ v ∈ S₂, deg K v = 2 * S₂.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs3 : ∑ v ∈ S₃, deg K v = 3 * S₃.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hS₃_card : S₃.card = 2 := by omega
  have hS₂_card : S₂.card = 7 := by omega
  obtain ⟨d₀, d₁, hd01, hS₃_eq⟩ := Finset.card_eq_two.mp hS₃_card
  have hd₀_mem : d₀ ∈ S₃ := by rw [hS₃_eq]; simp
  have hd₁_mem : d₁ ∈ S₃ := by rw [hS₃_eq]; simp
  obtain ⟨hd₀V, hd₀3⟩ := Finset.mem_filter.mp hd₀_mem
  obtain ⟨hd₁V, hd₁3⟩ := Finset.mem_filter.mp hd₁_mem
  -- d₀ and d₁ are NOT neighbors of u
  have hd₀_not_nbr : d₀ ∉ nbrs H u := by
    intro h; have := hnbr_degK d₀ h; have := lemma5 hH hneg d₀; omega
  have hd₁_not_nbr : d₁ ∉ nbrs H u := by
    intro h; have := hnbr_degK d₁ h; have := lemma5 hH hneg d₁; omega
  -- d₀ and d₁ MUST share an edge e₀ ∈ K (otherwise tau K ≤ 3)
  have hd01_adj : ∃ e₀ ∈ K, d₀ ∈ e₀ ∧ d₁ ∈ e₀ := by
    by_contra hno
    push Not at hno
    let E₀ := K.filter (d₀ ∈ ·)
    let E₁ := K.filter (d₁ ∈ ·)
    have hdisjE : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]
      intro e he₀ he₁
      exact hno e (Finset.mem_filter.mp he₀).1 (Finset.mem_filter.mp he₀).2 (Finset.mem_filter.mp he₁).2
    have hU6 : (E₀ ∪ E₁).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisjE]; exact congrArg₂ (· + ·) hd₀3 hd₁3
    have hsubU : E₀ ∪ E₁ ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdiff1 : (K \ (E₀ ∪ E₁)).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsubU; omega
    obtain ⟨erem, herem⟩ := Finset.card_eq_one.mp hdiff1
    have herem_mem : erem ∈ K \ (E₀ ∪ E₁) := by rw [herem]; simp
    obtain ⟨w, hw⟩ := hneK erem (Finset.mem_sdiff.mp herem_mem).1
    have htr : IsTransversal K {d₀, d₁, w} := by
      intro e he
      by_cases h0 : d₀ ∈ e
      · exact ⟨d₀, Finset.mem_inter.mpr ⟨h0, by simp⟩⟩
      · by_cases h1 : d₁ ∈ e
        · exact ⟨d₁, Finset.mem_inter.mpr ⟨h1, by simp⟩⟩
        · have hmem : e ∈ K \ (E₀ ∪ E₁) := by
            refine Finset.mem_sdiff.mpr ⟨he, fun hu' => ?_⟩
            rcases Finset.mem_union.mp hu' with h' | h'
            · exact h0 (Finset.mem_filter.mp h').2
            · exact h1 (Finset.mem_filter.mp h').2
          rw [herem, Finset.mem_singleton] at hmem
          subst hmem
          exact ⟨w, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
    have hle := tau_le_card htr
    have hc3 : ({d₀, d₁, w} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  obtain ⟨e₀, he₀K, hd₀e₀, hd₁e₀⟩ := hd01_adj
  -- Build the 3 edges through d₀: e₀ = {d₀, d₁, v₂}, e₁ = {d₀, v₃, v₄}, e₂ = {d₀, v₅, v₆}
  have he₀_fil : e₀ ∈ K.filter (d₀ ∈ ·) := Finset.mem_filter.mpr ⟨he₀K, hd₀e₀⟩
  have hE0_rem : ((K.filter (d₀ ∈ ·)).erase e₀).card = 2 := by
    have := Finset.card_erase_add_one he₀_fil
    change (K.filter (d₀ ∈ ·)).card = 3 at hd₀3
    omega
  obtain ⟨e₁, e₂, he12, hE0_rem_eq⟩ := Finset.card_eq_two.mp hE0_rem
  have he₁_fil : e₁ ∈ (K.filter (d₀ ∈ ·)).erase e₀ := by rw [hE0_rem_eq]; simp
  have he₂_fil : e₂ ∈ (K.filter (d₀ ∈ ·)).erase e₀ := by rw [hE0_rem_eq]; simp
  obtain ⟨he10, he₁_f⟩ := Finset.mem_erase.mp he₁_fil
  obtain ⟨he20, he₂_f⟩ := Finset.mem_erase.mp he₂_fil
  obtain ⟨he₁K, hd₀e₁⟩ := Finset.mem_filter.mp he₁_f
  obtain ⟨he₂K, hd₀e₂⟩ := Finset.mem_filter.mp he₂_f
  obtain ⟨v₂, hd₀v₂, hd₁v₂, rfl⟩ := exists_third hKL he₀K hd₀e₀ hd₁e₀ hd01
  obtain ⟨v₃, v₄, hd₀v₃, hd₀v₄, hv₃v₄, rfl⟩ := exists_eq_triple (hKL.card3 e₁ he₁K) hd₀e₁
  obtain ⟨v₅, v₆, hd₀v₅, hd₀v₆, hv₅v₆, rfl⟩ := exists_eq_triple (hKL.card3 e₂ he₂K) hd₀e₂
  have hs0 : Star3 K d₀ d₁ v₂ v₃ v₄ v₅ v₆ :=
    star3_of_edges hd₀3 he₀K he₁K he₂K (Ne.symm he10) (Ne.symm he20) he12
  have hdist0 := hs0.distinct hKL
  -- Complete to 10 vertices {d₀, d₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉}
  let V7 : Finset α := {d₀, d₁, v₂, v₃, v₄, v₅, v₆}
  have hV7_sub : V7 ⊆ verts K := by
    intro v hv
    simp only [V7, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_verts_of_mem he₀K (by simp)
    · exact mem_verts_of_mem he₀K (by simp)
    · exact mem_verts_of_mem he₀K (by simp)
    · exact mem_verts_of_mem he₁K (by simp)
    · exact mem_verts_of_mem he₁K (by simp)
    · exact mem_verts_of_mem he₂K (by simp)
    · exact mem_verts_of_mem he₂K (by simp)
  have hV7_card : V7.card = 7 := by
    obtain ⟨⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4⟩, ⟨c0, c1, c2, c3⟩,
      ⟨d0, d1, d2⟩, ⟨e0, e1⟩, f0⟩ := hdist0
    simp only [V7]
    rw [Finset.card_insert_of_notMem (by simp [a0, a1, a2, a3, a4, a5]),
      Finset.card_insert_of_notMem (by simp [b0, b1, b2, b3, b4]),
      Finset.card_insert_of_notMem (by simp [c0, c1, c2, c3]),
      Finset.card_insert_of_notMem (by simp [d0, d1, d2]),
      Finset.card_insert_of_notMem (by simp [e0, e1]),
      Finset.card_pair f0]
  have hV3_card : (verts K \ V7).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hV7_sub; omega
  obtain ⟨v₇, v₈, v₉, hv78, hv79, hv89, hV3_eq⟩ := Finset.card_eq_three.mp hV3_card
  have hnotV7 : ∀ v ∈ ({v₇, v₈, v₉} : Finset α), v ∈ verts K ∧ v ∉ V7 := by
    intro v hv
    rw [← hV3_eq] at hv
    exact Finset.mem_sdiff.mp hv
  obtain ⟨hv₇K, hv₇n⟩ := hnotV7 v₇ (by simp)
  obtain ⟨hv₈K, hv₈n⟩ := hnotV7 v₈ (by simp)
  obtain ⟨hv₉K, hv₉n⟩ := hnotV7 v₉ (by simp)
  let φ : Fin 10 → α := fun i => match i.val with
    | 0 => d₀ | 1 => d₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
    | 5 => v₅ | 6 => v₆ | 7 => v₇ | 8 => v₈ | _ => v₉
  have hφ_img : Finset.univ.image φ = verts K := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hx
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
        omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hV7_sub (by simp [φ, V7])
      · exact hv₇K
      · exact hv₈K
      · exact hv₉K
    · intro hx
      by_cases hx7 : x ∈ V7
      · simp only [V7, Finset.mem_insert, Finset.mem_singleton] at hx7
        rcases hx7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩
      · have hx3 : x ∈ verts K \ V7 := Finset.mem_sdiff.mpr ⟨hx, hx7⟩
        rw [hV3_eq] at hx3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
        rcases hx3 with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨7, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨8, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨9, Finset.mem_univ _, rfl⟩
  have hφ_inj : Function.Injective φ := by
    have hinj := Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset (Fin 10))) (f := φ)
      (by rw [hφ_img, hV10, Finset.card_fin])
    intro i j hij
    exact hinj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  -- Extract the 2 remaining edges through d₁: f₃, f₄
  have he₀_fil1 : ({d₀, d₁, v₂} : Finset α) ∈ K.filter (d₁ ∈ ·) :=
    Finset.mem_filter.mpr ⟨he₀K, by simp⟩
  have hE1_rem : ((K.filter (d₁ ∈ ·)).erase {d₀, d₁, v₂}).card = 2 := by
    have := Finset.card_erase_add_one he₀_fil1
    change (K.filter (d₁ ∈ ·)).card = 3 at hd₁3
    omega
  obtain ⟨g₃, g₄, hg34, hE1_eq⟩ := Finset.card_eq_two.mp hE1_rem
  have hg₃_mem : g₃ ∈ (K.filter (d₁ ∈ ·)).erase {d₀, d₁, v₂} := by rw [hE1_eq]; simp
  have hg₄_mem : g₄ ∈ (K.filter (d₁ ∈ ·)).erase {d₀, d₁, v₂} := by rw [hE1_eq]; simp
  obtain ⟨hg30, hg₃_f⟩ := Finset.mem_erase.mp hg₃_mem
  obtain ⟨hg40, hg₄_f⟩ := Finset.mem_erase.mp hg₄_mem
  obtain ⟨hg₃K, hd₁g₃⟩ := Finset.mem_filter.mp hg₃_f
  obtain ⟨hg₄K, hd₁g₄⟩ := Finset.mem_filter.mp hg₄_f
  -- Order f₃, f₄ so that maskOfFinset φ f₃ < maskOfFinset φ f₄
  have hsub_img : ∀ e ∈ K, e ⊆ Finset.univ.image φ := fun e he v hv =>
    hφ_img.symm ▸ mem_verts_of_mem he hv
  have hg34_mask_ne : maskOfFinset φ g₃ ≠ maskOfFinset φ g₄ := fun h =>
    hg34 (maskOfFinset_injOn φ (hsub_img g₃ hg₃K) (hsub_img g₄ hg₄K) h)
  obtain ⟨f₃, f₄, hf₃K, hf₄K, hd₁f₃, hd₁f₄, hf30, hf40, hf34, hm34_lt, hf34_eq⟩ :
      ∃ f₃ f₄ : Finset α, f₃ ∈ K ∧ f₄ ∈ K ∧ d₁ ∈ f₃ ∧ d₁ ∈ f₄ ∧
        f₃ ≠ {d₀, d₁, v₂} ∧ f₄ ≠ {d₀, d₁, v₂} ∧ f₃ ≠ f₄ ∧
        maskOfFinset φ f₃ < maskOfFinset φ f₄ ∧
        ({f₃, f₄} : Finset (Finset α)) = {g₃, g₄} := by
    rcases lt_or_gt_of_ne hg34_mask_ne with hlt | hlt
    · exact ⟨g₃, g₄, hg₃K, hg₄K, hd₁g₃, hd₁g₄, hg30, hg40, hg34, hlt, rfl⟩
    · exact ⟨g₄, g₃, hg₄K, hg₃K, hd₁g₄, hd₁g₃, hg40, hg30, Ne.symm hg34, hlt, Finset.pair_comm _ _⟩
  -- Neither f₃ nor f₄ contains d₀ or v₂
  have hf_nod0 : ∀ f ∈ K, d₁ ∈ f → f ≠ {d₀, d₁, v₂} → d₀ ∉ f ∧ v₂ ∉ f := by
    intro f hf hd1f hne
    refine ⟨fun hd0f => hne (eq_of_two_common hKL hf he₀K hd01 hd0f hd1f (by simp) (by simp)),
      fun hv2f => hne (eq_of_two_common hKL hf he₀K hd₁v₂ hd1f hv2f (by simp) (by simp))⟩
  obtain ⟨hd₀nf₃, hv₂nf₃⟩ := hf_nod0 f₃ hf₃K hd₁f₃ hf30
  obtain ⟨hd₀nf₄, hv₂nf₄⟩ := hf_nod0 f₄ hf₄K hd₁f₄ hf40
  -- The 5 edges {e₀, e₁, e₂, f₃, f₄} are pairwise distinct
  have h5_sub : ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)) ⊆ K := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hf31 : f₃ ≠ {d₀, v₃, v₄} := fun h => hd₀nf₃ (by rw [h]; simp)
  have hf32 : f₃ ≠ {d₀, v₅, v₆} := fun h => hd₀nf₃ (by rw [h]; simp)
  have hf41 : f₄ ≠ {d₀, v₃, v₄} := fun h => hd₀nf₄ (by rw [h]; simp)
  have hf42 : f₄ ≠ {d₀, v₅, v₆} := fun h => hd₀nf₄ (by rw [h]; simp)
  have h5_card : ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm he10, Ne.symm he20, Ne.symm hf30, Ne.symm hf40]),
      Finset.card_insert_of_notMem (by simp [he12, Ne.symm hf31, Ne.symm hf41]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hf32, Ne.symm hf42]),
      Finset.card_pair hf34]
  -- Extract the 2 remaining edges g₅, g₆ ∈ K \ {e₀, e₁, e₂, f₃, f₄}
  have hrem2 : (K \ {{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄}).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card h5_sub; omega
  obtain ⟨g₅, g₆, hg56, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hg₅_sd : g₅ ∈ K \ {{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} := by rw [hrem_eq]; simp
  have hg₆_sd : g₆ ∈ K \ {{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} := by rw [hrem_eq]; simp
  obtain ⟨hg₅K, hg₅n5⟩ := Finset.mem_sdiff.mp hg₅_sd
  obtain ⟨hg₆K, hg₆n5⟩ := Finset.mem_sdiff.mp hg₆_sd
  have hg56_mask_ne : maskOfFinset φ g₅ ≠ maskOfFinset φ g₆ := fun h =>
    hg56 (maskOfFinset_injOn φ (hsub_img g₅ hg₅K) (hsub_img g₆ hg₆K) h)
  obtain ⟨f₅, f₆, hf₅K, hf₆K, hf₅n5, hf₆n5, hf56, hm56_lt, hf56_eq⟩ :
      ∃ f₅ f₆ : Finset α, f₅ ∈ K ∧ f₆ ∈ K ∧
        f₅ ∉ ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)) ∧
        f₆ ∉ ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)) ∧
        f₅ ≠ f₆ ∧ maskOfFinset φ f₅ < maskOfFinset φ f₆ ∧
        ({f₅, f₆} : Finset (Finset α)) = {g₅, g₆} := by
    rcases lt_or_gt_of_ne hg56_mask_ne with hlt | hlt
    · exact ⟨g₅, g₆, hg₅K, hg₆K, hg₅n5, hg₆n5, hg56, hlt, rfl⟩
    · exact ⟨g₆, g₅, hg₆K, hg₅K, hg₆n5, hg₅n5, Ne.symm hg56, hlt, Finset.pair_comm _ _⟩
  -- Neither f₅ nor f₆ contains d₀ or d₁
  have hf_nod01 : ∀ f ∈ K, f ∉ ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)) →
      d₀ ∉ f ∧ d₁ ∉ f := by
    intro f hf hfn5
    refine ⟨fun hd0f => hfn5 ?_, fun hd1f => hfn5 ?_⟩
    · rcases hs0.eq_of_mem f hf hd0f with rfl | rfl | rfl <;> simp
    · by_cases h0 : f = {d₀, d₁, v₂}
      · simp [h0]
      · have hmem : f ∈ (K.filter (d₁ ∈ ·)).erase {d₀, d₁, v₂} :=
          Finset.mem_erase.mpr ⟨h0, Finset.mem_filter.mpr ⟨hf, hd1f⟩⟩
        rw [hE1_eq, ← hf34_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> simp
  obtain ⟨hd₀nf₅, hd₁nf₅⟩ := hf_nod01 f₅ hf₅K hf₅n5
  obtain ⟨hd₀nf₆, hd₁nf₆⟩ := hf_nod01 f₆ hf₆K hf₆n5
  -- K is exactly these 7 edges
  have hK_eq7 : K = {{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄, f₅, f₆} := by
    have hunion : K = ({{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄} : Finset (Finset α)) ∪
        (K \ {{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄}) :=
      (Finset.union_sdiff_of_subset h5_sub).symm
    rw [hunion, hrem_eq, ← hf56_eq]
    ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  -- Disjoint f₅ f₆ (otherwise {d₀, d₁, w} is a 3-transversal of K, contradicting tau K = 4)
  have hf56_disj : Disjoint f₅ f₆ := by
    rw [Finset.disjoint_left]
    intro w hw₅ hw₆
    have htr : IsTransversal K {d₀, d₁, w} := by
      intro e he
      rw [hK_eq7] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨d₀, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
      · exact ⟨d₀, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
      · exact ⟨d₀, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
      · exact ⟨d₁, Finset.mem_inter.mpr ⟨hd₁f₃, by simp⟩⟩
      · exact ⟨d₁, Finset.mem_inter.mpr ⟨hd₁f₄, by simp⟩⟩
      · exact ⟨w, Finset.mem_inter.mpr ⟨hw₅, by simp⟩⟩
      · exact ⟨w, Finset.mem_inter.mpr ⟨hw₆, by simp⟩⟩
    have hle := tau_le_card htr
    have hc3 : ({d₀, d₁, w} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  have hnd7 : ([{d₀, d₁, v₂}, {d₀, v₃, v₄}, {d₀, v₅, v₆}, f₃, f₄, f₅, f₆] : List (Finset α)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf₅n5 hf₆n5
    exact ⟨⟨Ne.symm he10, Ne.symm he20, Ne.symm hf30, Ne.symm hf40, Ne.symm hf₅n5.1, Ne.symm hf₆n5.1⟩,
      ⟨he12, Ne.symm hf31, Ne.symm hf41, Ne.symm hf₅n5.2.1, Ne.symm hf₆n5.2.1⟩,
      ⟨Ne.symm hf32, Ne.symm hf42, Ne.symm hf₅n5.2.2.1, Ne.symm hf₆n5.2.2.1⟩,
      ⟨hf34, Ne.symm hf₅n5.2.2.2.1, Ne.symm hf₆n5.2.2.2.1⟩,
      ⟨Ne.symm hf₅n5.2.2.2.2, Ne.symm hf₆n5.2.2.2.2⟩, ⟨hf56, not_false⟩⟩
  have htauH_eq5 : tau H = 5 := by
    have := MinCounter.tau_del hH hu
    change tau K + 1 = tau H at this
    omega
  exact no_typeIII_cert_elim hL hKL hs hKdef hφ_inj hφ_img hnbr_in_K
    hd₀_not_nbr hd₁_not_nbr hK_eq7 hnd7 hd₁f₃ hd₁f₄ hd₀nf₃ hv₂nf₃ hd₀nf₄ hv₂nf₄
    hd₀nf₅ hd₁nf₅ hd₀nf₆ hd₁nf₆ hm34_lt hm56_lt hf56_disj hS₁_card hS₂_card hS₃_card
    htau4 htauH_eq5

/-- Lemma 5 at degree 3 (with a deg-2 neighbor): `H - u` has exactly two components, both light,
no vertex is lost, `φ(C₁) + φ(C₂) = φ(H) + 2` and `τ(H) = τ(C₁) + τ(C₂) + 1`. -/
lemma lemma5_three_adj2 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2) :
    (comps (del H {u})).card = 2 ∧ (∀ C ∈ comps (del H {u}), phi C ≤ 4) ∧
      (verts H \ verts (del H {u})).erase u = ∅ ∧
      (∑ C ∈ comps (del H {u}), phi C) = phi H + 2 ∧
      tau H = (∑ C ∈ comps (del H {u}), tau C) + 1 := by
  have hneg : phi H < 0 := hH.typeA_of_no_leaf hnl
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  have hi := lemma5_ineq_i hH hneg hu
  have hii := lemma5_ineq_ii hH hu
  have hkl := card_heavy_add_light (comps (del H {u}))
  have hh0 : ((comps (del H {u})).filter (fun C => 4 < phi C)).card = 0 := by omega
  have hi0 : ((verts H \ verts (del H {u})).erase u).card = 0 := by omega
  have hl : ∀ C ∈ comps (del H {u}), phi C ≤ 4 := by
    intro C hC
    by_contra hC4
    have hmem : C ∈ (comps (del H {u})).filter (fun C => 4 < phi C) :=
      Finset.mem_filter.mpr ⟨hC, not_le.mp hC4⟩
    rw [Finset.card_eq_zero.mp hh0] at hmem
    simp at hmem
  have hk2 : (comps (del H {u})).card = 2 := by
    have hk_range : (comps (del H {u})).card = 1 ∨ (comps (del H {u})).card = 2 ∨
        (comps (del H {u})).card = 3 := by omega
    rcases hk_range with hk1 | hk2 | hk3
    · obtain ⟨y, hy, hy2⟩ := hadj2
      exact (no_typeIII hH hnl hu3 hy hy2 hk1).elim
    · exact hk2
    · have hsum := sum_card_terms_add_lost_le hH (x := u)
      have htwo : ∀ C ∈ comps (del H {u}), (terms H C u).card = 2 :=
        eq_two_of_sum_le (fun C hC => two_le_card_terms hH hu hC (hl C hC)) (by omega)
      exact (not_critical hH hneg hu hl htwo (by omega)).elim
  have hne := InK.edges_nonempty hH.1
  have hneD : ∀ e ∈ del H {u}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  refine ⟨hk2, hl, Finset.card_eq_zero.mp hi0, ?_, ?_⟩
  · have h2 := lemma2_sum hH hu
    rw [hk2, hu3, hi0] at h2
    push_cast at h2
    linarith
  · rw [← tau_eq_sum_comps hneD]
    exact (MinCounter.tau_del hH hu).symm

/-! ## Section 4: Lemma 6 (every deg-3 vertex adjacent to a deg-2 vertex is Type II) -/

/-- A 7-tuple function `Fin 7 → α` avoiding `VecNotation`. -/
def mk7 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α) : Fin 7 → α := fun i =>
  match i.val with
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | 5 => a₅
  | _ => a₆

omit [DecidableEq α] in
lemma injective_seven {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α}
    (h : (a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₀ ≠ a₄ ∧ a₀ ≠ a₅ ∧ a₀ ≠ a₆) ∧
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₁ ≠ a₅ ∧ a₁ ≠ a₆) ∧
      (a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₂ ≠ a₅ ∧ a₂ ≠ a₆) ∧
      (a₃ ≠ a₄ ∧ a₃ ≠ a₅ ∧ a₃ ≠ a₆) ∧ (a₄ ≠ a₅ ∧ a₄ ≠ a₆) ∧ a₅ ≠ a₆) :
    Function.Injective (mk7 a₀ a₁ a₂ a₃ a₄ a₅ a₆) := by
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
  intro i j hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 := by omega
  dsimp [mk7] at hij
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

omit [DecidableEq α] in
lemma distinct_of_injective_seven {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α}
    (h : Function.Injective (mk7 a₀ a₁ a₂ a₃ a₄ a₅ a₆)) :
    (a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₀ ≠ a₄ ∧ a₀ ≠ a₅ ∧ a₀ ≠ a₆) ∧
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₁ ≠ a₅ ∧ a₁ ≠ a₆) ∧
      (a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₂ ≠ a₅ ∧ a₂ ≠ a₆) ∧ (a₃ ≠ a₄ ∧ a₃ ≠ a₅ ∧ a₃ ≠ a₆) ∧
      (a₄ ≠ a₅ ∧ a₄ ≠ a₆) ∧ a₅ ≠ a₆ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · exact h.ne (show (0 : Fin 7) ≠ 1 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 2 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 2 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (4 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (4 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (5 : Fin 7) ≠ 6 by decide)

/-- `H - u` consists of the single edge `f` (the cap of `u`) and one more component `K`, with
`m(K) = m(H) - 4`, `τ(H) = τ(K) + 2` and `φ(K) = φ(H) + 2`; `K` is connected and in `𝒦`. -/
structure CapSplit (H : Finset (Finset α)) (u : α) (f : Finset α) (K : Finset (Finset α)) : Prop where
  comps_eq : comps (del H {u}) = {{f}, K}
  ne : ({f} : Finset (Finset α)) ≠ K
  mem : f ∈ H
  card_eq : K.card + 4 = H.card
  tau_eq : tau H = tau K + 2
  phi_eq : phi K = phi H + 2
  conn : ncomp K = 1
  inK : InK K

/-- Type II at `u`: the cap is `{a₁, a₂, a₃}`, `{b₁, b₂, b₃}` is not an edge, and
`b₁, b₂, b₃` lie in the other component `K` and are pairwise incompatible there. -/
def TypeII (H : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ : α) (K : Finset (Finset α)) : Prop :=
  Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ ∧ CapSplit H u {a₁, a₂, a₃} K ∧ ({b₁, b₂, b₃} : Finset α) ∉ H ∧
    b₁ ∈ verts K ∧ b₂ ∈ verts K ∧ b₃ ∈ verts K ∧
    Incomp K b₁ b₂ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ b₃

lemma tau_singleton {e : Finset α} (he : e.card = 3) : tau ({e} : Finset (Finset α)) = 1 := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have h1 : tau ({e} : Finset (Finset α)) ≤ 1 := by
    have h := tau_le_card (E := {e}) (T := {x}) (by
      intro f hf
      rw [Finset.mem_singleton] at hf
      subst hf
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton_self x⟩⟩)
    simpa using h
  have h2 := one_le_tau (E := {e}) (by
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    exact ⟨x, hx⟩) (Finset.singleton_nonempty e)
  omega

lemma phi_singleton {e : Finset α} (he : e.card = 3) : phi ({e} : Finset (Finset α)) = 0 := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  have hverts : verts ({e} : Finset (Finset α)) = e := by simp [verts]
  have hc : ncomp ({e} : Finset (Finset α)) = 1 := by
    obtain ⟨x, hx⟩ := hne
    apply ncomp_eq_one_of_reachable (a := x)
    · rw [hverts]; exact hx
    · intro y hy
      rw [hverts] at hy
      exact reachable_of_mem_edge (Finset.mem_singleton_self e) hx hy
  unfold phi
  rw [hverts, he, Finset.card_singleton, hc, tau_singleton he]
  norm_num

lemma del_eq_union {E C K : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (h : comps E = {C, K}) : E = C ∪ K := by
  have h1 := biUnion_comps hne
  rw [h] at h1
  rw [← h1]
  ext e
  simp

lemma disjoint_verts_of_comps {E C₁ C₂ : Finset (Finset α)} (h₁ : C₁ ∈ comps E)
    (h₂ : C₂ ∈ comps E) (hne : C₁ ≠ C₂) : Disjoint (verts C₁) (verts C₂) :=
  comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne

lemma disjoint_of_comps {E C₁ C₂ : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (h₁ : C₁ ∈ comps E) (h₂ : C₂ ∈ comps E) (h : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hd := disjoint_verts_of_comps h₁ h₂ h
  have heE : e ∈ E := (isClosedIn_of_mem_comps h₁).1 he₁
  obtain ⟨x, hx⟩ := hne e heE
  exact Finset.disjoint_left.mp hd (mem_verts_of_mem he₁ hx) (mem_verts_of_mem he₂ hx)

lemma isTransversal_mono {E : Finset (Finset α)} {T T' : Finset α} (hTT' : T ⊆ T')
    (hT : IsTransversal E T) : IsTransversal E T' := by
  intro e he
  obtain ⟨x, hx⟩ := hT e he
  exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hTT' (Finset.mem_inter.mp hx).2⟩⟩

lemma Star3.swap {H : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : Star3 H u b₁ a₁ b₂ a₂ b₃ a₃ := by
  have h : ∀ p q : α, ({u, q, p} : Finset α) = {u, p, q} := by
    intro p q; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h a₁ b₁]; exact m₁
  · rw [h a₂ b₂]; exact m₂
  · rw [h a₃ b₃]; exact m₃
  · rw [h a₁ b₁, h a₂ b₂]; exact n₁₂
  · rw [h a₁ b₁, h a₃ b₃]; exact n₁₃
  · rw [h a₂ b₂, h a₃ b₃]; exact n₂₃
  · intro e he hue
    rw [h a₁ b₁, h a₂ b₂, h a₃ b₃]
    exact ho e he hue

lemma not_both_triples {H : Finset (Finset α)} (hH : InK H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hA : ({a₁, a₂, a₃} : Finset α) ∈ H)
    (hB : ({b₁, b₂, b₃} : Finset α) ∈ H) : False := by
  have hinj := injective_seven (hs.distinct hH.1)
  exact hH.2.1 _ hinj ⟨hs.mem₁, hs.mem₂, hs.mem₃, hA, hB⟩

lemma exists_third_edge {H : Finset (Finset α)} (hL : IsL3 H) {u : α} (hu3 : deg H u = 3)
    {e e' : Finset α} (he : e ∈ H) (he' : e' ∈ H) (hue : u ∈ e) (hue' : u ∈ e') :
    ∃ r s : α, ({u, r, s} : Finset α) ∈ H ∧ ({u, r, s} : Finset α) ≠ e ∧
      ({u, r, s} : Finset α) ≠ e' := by
  have h3 : (H.filter (u ∈ ·)).card = 3 := hu3
  have h2 : ({e, e'} : Finset (Finset α)).card ≤ 2 := Finset.card_le_two
  have hsub : ({e, e'} : Finset (Finset α)) ⊆ H.filter (u ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hue⟩
    · exact Finset.mem_filter.mpr ⟨he', hue'⟩
  have hdiff : 0 < (H.filter (u ∈ ·) \ {e, e'}).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hdiff
  obtain ⟨hf, hfee'⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨hfH, huf⟩ := Finset.mem_filter.mp hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfee'
  obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 f hfH) huf
  exact ⟨r, s, hfH, hfee'.1, hfee'.2⟩

lemma mem_comps_of_nbr [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {v : α} (hv : v ∈ nbrs H u) :
    ∃ C ∈ comps (del H {u}), v ∈ verts C := by
  obtain ⟨-, -, hlost, -, -⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  obtain ⟨hvu, e, he, hue, hve⟩ := mem_nbrs.mp hv
  have hvH : v ∈ verts H := mem_verts_of_mem he hve
  have hvD : v ∈ verts (del H {u}) := by
    by_contra h
    have hl : v ∈ (verts H \ verts (del H {u})).erase u :=
      Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨hvH, h⟩⟩
    rw [hlost] at hl
    simp at hl
  obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvD
  have hne : ∀ f ∈ del H {u}, f.Nonempty := fun f hf =>
    InK.edges_nonempty hH.1 f (Finset.mem_filter.mp hf).1
  rw [← biUnion_comps hne] at hg
  obtain ⟨C, hC, hgC⟩ := Finset.mem_biUnion.mp hg
  exact ⟨C, hC, mem_verts_of_mem hgC hvg⟩

lemma mem_or_mem_of_nbr [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    {v : α} (hv : v ∈ nbrs H u) : v ∈ verts C ∨ v ∈ verts K := by
  obtain ⟨D, hD, hvD⟩ := mem_comps_of_nbr hH hnl hu3 hadj2 hv
  rw [hcomps] at hD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl
  · exact Or.inl hvD
  · exact Or.inr hvD

lemma mem_verts_other [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    {v : α} (hv : v ∈ nbrs H u) (hvC : v ∉ terms H C u) : v ∈ verts K := by
  rcases mem_or_mem_of_nbr hH hnl hu3 hadj2 hcomps hv with h | h
  · exact absurd (Finset.mem_inter.mpr ⟨h, hv⟩) hvC
  · exact h

lemma not_adj_in_comp {H K : Finset (Finset α)} (hL : IsL3 H) {u a b : α}
    (hK : K ∈ comps (del H {u})) (he : ({u, a, b} : Finset α) ∈ H) :
    ∀ g ∈ K, ¬ (a ∈ g ∧ b ∈ g) := by
  intro g hg hab
  obtain ⟨-, -, hne⟩ := triple_ne hL he
  have h1 : g = {u, a, b} :=
    eq_of_two_common hL (comp_subset hK hg) he hne hab.1 hab.2 (by simp) (by simp)
  exact x_not_mem_of_mem_comp hK hg (by rw [h1]; simp)

lemma capSplit_of [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {f : Finset α} {K : Finset (Finset α)}
    (hcomps : comps (del H {u}) = {{f}, K}) (hne : ({f} : Finset (Finset α)) ≠ K) :
    CapSplit H u f K := by
  have hL := hH.1.1
  obtain ⟨-, -, -, hsum, htau⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  have hfC : ({f} : Finset (Finset α)) ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hKC : K ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hfH : f ∈ H := comp_subset hfC (Finset.mem_singleton_self f)
  have hKH : K ⊆ H := comp_subset hKC
  have hf3 : f.card = 3 := hL.card3 f hfH
  have hne' : ∀ e ∈ del H {u}, e.Nonempty := fun e he =>
    InK.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
  have hdel : del H {u} = {f} ∪ K := del_eq_union hne' hcomps
  have hdisj : Disjoint ({f} : Finset (Finset α)) K := disjoint_of_comps hne' hfC hKC hne
  have hcard : H.card = (del H {u}).card + deg H u := card_eq_card_del_add_deg H u
  rw [hdel, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hu3] at hcard
  rw [hcomps, Finset.sum_pair hne] at hsum htau
  rw [phi_singleton hf3] at hsum
  rw [tau_singleton hf3] at htau
  exact ⟨hcomps, hne, hfH, by omega, by omega, by omega, ncomp_of_mem_comps hKC,
    InK.mono hH.1 hKH⟩

lemma CapSplit.isLight {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} {f : Finset α} (hcs : CapSplit H u f K) : IsLight K ∧ phi K ≤ 1 := by
  have h := hH.typeA_of_no_leaf hnl
  have h2 := hcs.phi_eq
  exact ⟨⟨hcs.inK, hcs.conn, by omega⟩, by omega⟩

lemma CapSplit.deg_eq_two {H K : Finset (Finset α)} (hH : MinCounter H) {u : α} {f : Finset α}
    (hcs : CapSplit H u f K) {p : α} (hpf : p ∈ f) (hp : p ∈ nbrs H u) : deg H p = 2 := by
  have hC : ({f} : Finset (Finset α)) ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  exact deg_eq_two_of_single hH hC rfl
    (Finset.mem_inter.mpr ⟨mem_verts_of_mem (Finset.mem_singleton_self f) hpf, hp⟩)

lemma isTransversal_of_star {H C K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    {T : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hdel : del H {u} = C ∪ K)
    (hC : IsTransversal C T) (hK : IsTransversal K T) (h₁ : a₁ ∈ T ∨ b₁ ∈ T)
    (h₂ : a₂ ∈ T ∨ b₂ ∈ T) (h₃ : a₃ ∈ T ∨ b₃ ∈ T) : IsTransversal H T := by
  intro e he
  by_cases hue : u ∈ e
  · have key : ∀ p q : α, (p ∈ T ∨ q ∈ T) → (({u, p, q} : Finset α) ∩ T).Nonempty := by
      rintro p q (h | h)
      · exact ⟨p, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
      · exact ⟨q, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
    rcases hs.eq_of_mem e he hue with rfl | rfl | rfl
    · exact key a₁ b₁ h₁
    · exact key a₂ b₂ h₂
    · exact key a₃ b₃ h₃
  · have hed : e ∈ del H {u} :=
      Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hue⟩
    rw [hdel] at hed
    rcases Finset.mem_union.mp hed with h | h
    · exact hC e h
    · exact hK e h

lemma isTransversal_of_capSplit {H K : Finset (Finset α)} (hL : IsL3 H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {f T : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    (hcs : CapSplit H u f K) (hf : (f ∩ T).Nonempty) (hK : IsTransversal K T)
    (h₁ : a₁ ∈ T ∨ b₁ ∈ T) (h₂ : a₂ ∈ T ∨ b₂ ∈ T) (h₃ : a₃ ∈ T ∨ b₃ ∈ T) :
    IsTransversal H T := by
  have hne : ∀ e ∈ del H {u}, e.Nonempty := by
    intro e he
    have h3 := hL.card3 e (Finset.mem_filter.mp he).1
    exact Finset.card_pos.mp (by omega)
  have hdel : del H {u} = {f} ∪ K := del_eq_union hne hcs.comps_eq
  have hC : IsTransversal {f} T := by
    intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact hf
  exact isTransversal_of_star hs hdel hC hK h₁ h₂ h₃

lemma incomp_of_extend {H K : Finset (Finset α)} {u : α} {f : Finset α}
    (hcs : CapSplit H u f K) {p q w : α}
    (hext : ∀ T : Finset α, IsTransversal K T → p ∈ T → q ∈ T → IsTransversal H (insert w T)) :
    Incomp K p q := by
  intro T hT hpq
  have h1 := tau_le_card (hext T hT.1 hpq.1 hpq.2)
  have h2 := Finset.card_insert_le w T
  have h3 := hcs.tau_eq
  have h4 := hT.2
  omega

lemma incomp_of_cover {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    {f : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hcs : CapSplit H u f K) {p q w : α}
    (hw : w ∈ f) (hcov : ∀ T : Finset α, p ∈ T → q ∈ T → w ∈ T →
      (a₁ ∈ T ∨ b₁ ∈ T) ∧ (a₂ ∈ T ∨ b₂ ∈ T) ∧ (a₃ ∈ T ∨ b₃ ∈ T)) : Incomp K p q := by
  apply incomp_of_extend hcs (w := w)
  intro T hT hp hq
  have hwT : w ∈ insert w T := Finset.mem_insert_self w T
  obtain ⟨c₁, c₂, c₃⟩ :=
    hcov (insert w T) (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq) hwT
  exact isTransversal_of_capSplit hL hs hcs ⟨w, Finset.mem_inter.mpr ⟨hw, hwT⟩⟩
    (isTransversal_mono (Finset.subset_insert w T) hT) c₁ c₂ c₃

lemma typeII_incomp {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hcs : CapSplit H u {a₁, a₂, a₃} K) :
    Incomp K b₁ b₂ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ b₃ := by
  refine ⟨incomp_of_cover hL hs hcs (w := a₃) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₂) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₁) (by simp) ?_⟩ <;> intro T hp hq hw
  · exact ⟨Or.inr hp, Or.inr hq, Or.inl hw⟩
  · exact ⟨Or.inr hp, Or.inl hw, Or.inr hq⟩
  · exact ⟨Or.inl hw, Or.inr hp, Or.inr hq⟩

/-- Case 6.1 is impossible when `H` has no leaf: a light component with 2 terminals gives a leaf. -/
lemma not_two_terms [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {u})) (htwo : (terms H C u).card = 2) :
    False := by
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨-, hlight, -, -, -⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  obtain ⟨p, p', hpp', hP⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨c, hcH, hCc, hpc, hp'c⟩ := lemma4a hH hneg hu hC (hlight C hC) hpp' hP
  obtain ⟨z, hpz, hp'z, rfl⟩ := exists_third hL hcH hpc hp'c hpp'
  have hzT : z ∉ terms H C u := by
    rw [hP]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hpz, Ne.symm hp'z⟩
  have hz1 : deg H z = 1 := deg_eq_one_of_single hC hCc (by simp) hzT
  exact hnl ⟨z, mem_verts_of_mem hcH (by simp), hz1⟩

lemma terms_eq_of_split {H C₁ C₂ : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hdisj : Disjoint (verts C₁) (verts C₂))
    (ha₁ : a₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁) (ha₃ : a₃ ∈ verts C₁)
    (hb₁ : b₁ ∈ verts C₂) (hb₂ : b₂ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) :
    terms H C₁ u = {a₁, a₂, a₃} := by
  have hN := nbrs_eq_of_star3 hL hs
  ext v
  unfold terms
  rw [Finset.mem_inter, hN]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₁)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₂)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₃)
  · rintro (rfl | rfl | rfl)
    · exact ⟨ha₁, Or.inl rfl⟩
    · exact ⟨ha₂, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨ha₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

lemma typeII_of_cap [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    {K : Finset (Finset α)} (hcomps : comps (del H {u}) = {{{a₁, a₂, a₃}}, K})
    (hne : ({{a₁, a₂, a₃}} : Finset (Finset α)) ≠ K) (hB : ({b₁, b₂, b₃} : Finset α) ∉ H)
    (hb₁ : b₁ ∈ verts K) (hb₂ : b₂ ∈ verts K) (hb₃ : b₃ ∈ verts K) :
    TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K := by
  have hcs := capSplit_of hH hnl hu3 hadj2 hcomps hne
  obtain ⟨i₁, i₂, i₃⟩ := typeII_incomp hH.1.1 hs hcs
  exact ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁, i₂, i₃⟩

lemma typeII_of_split [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {C₁ C₂ : Finset (Finset α)} (hcomps : comps (del H {u}) = {C₁, C₂})
    (hne : C₁ ≠ C₂) {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    (ha₁ : a₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁) (ha₃ : a₃ ∈ verts C₁)
    (hb₁ : b₁ ∈ verts C₂) (hb₂ : b₂ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, ∃ K : Finset (Finset α), TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K := by
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨-, hlight, -, -, -⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hdisj := disjoint_verts_of_comps hC₁ hC₂ hne
  have hs' := hs.swap
  have hT₁ : terms H C₁ u = {a₁, a₂, a₃} :=
    terms_eq_of_split hL hs hdisj ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
  have hT₂ : terms H C₂ u = {b₁, b₂, b₃} :=
    terms_eq_of_split hL hs' hdisj.symm hb₁ hb₂ hb₃ ha₁ ha₂ ha₃
  have h₁ := lemma4b hH hneg hu hC₁ (hlight C₁ hC₁) hT₁ hs.mem₁ hs.mem₂ hs.mem₃ hs.ne₁₂ hs.ne₁₃
    hs.ne₂₃
  have h₂ := lemma4b hH hneg hu hC₂ (hlight C₂ hC₂) hT₂ hs'.mem₁ hs'.mem₂ hs'.mem₃ hs'.ne₁₂
    hs'.ne₁₃ hs'.ne₂₃
  rcases h₁ with hcap | hB
  · have hA : ({a₁, a₂, a₃} : Finset α) ∈ H := comp_subset hC₁ (by rw [hcap]; simp)
    have hB : ({b₁, b₂, b₃} : Finset α) ∉ H := fun hB => not_both_triples hH.1 hs hA hB
    refine ⟨a₁, b₁, a₂, b₂, a₃, b₃, C₂, typeII_of_cap hH hnl hu3 hadj2 hs ?_ ?_ hB hb₁ hb₂ hb₃⟩
    · rw [hcomps, hcap]
    · rw [← hcap]; exact hne
  · rcases h₂ with hcap | hA
    · have hA : ({a₁, a₂, a₃} : Finset α) ∉ H := fun hA => not_both_triples hH.1 hs hA hB
      refine ⟨b₁, a₁, b₂, a₂, b₃, a₃, C₁,
        typeII_of_cap hH hnl hu3 hadj2 hs' ?_ ?_ hA ha₁ ha₂ ha₃⟩
      · rw [hcomps, hcap, Finset.pair_comm C₁]
      · rw [← hcap]; exact Ne.symm hne
    · exact (not_both_triples hH.1 hs hA hB).elim

lemma not_case3 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    {C₁ C₂ : Finset (Finset α)} (hcomps : comps (del H {u}) = {C₁, C₂}) (hne : C₁ ≠ C₂)
    (ha₁ : a₁ ∈ verts C₁) (hb₁ : b₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁)
    (hb₂ : b₂ ∈ verts C₂) (ha₃ : a₃ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) : False := by
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  obtain ⟨-, hlight, -, hsum, htau⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  rw [hcomps, Finset.sum_pair hne] at hsum htau
  have hne' : ∀ e ∈ del H {u}, e.Nonempty := fun e he =>
    InK.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
  have hdel : del H {u} = C₁ ∪ C₂ := del_eq_union hne' hcomps
  have hdisj : Disjoint C₁ C₂ := disjoint_of_comps hne' hC₁ hC₂ hne
  have hcard : H.card = (del H {u}).card + deg H u := card_eq_card_del_add_deg H u
  rw [hdel, Finset.card_union_of_disjoint hdisj, hu3] at hcard
  have hC₁H : C₁ ⊆ H := comp_subset hC₁
  have hC₂H : C₂ ⊆ H := comp_subset hC₂
  have hl₁ : IsLight C₁ := ⟨InK.mono hH.1 hC₁H, ncomp_of_mem_comps hC₁, hlight C₁ hC₁⟩
  have hl₂ : IsLight C₂ := ⟨InK.mono hH.1 hC₂H, ncomp_of_mem_comps hC₂, hlight C₂ hC₂⟩
  obtain ⟨-, ⟨hab₁, ha₁a₂, -, -, -⟩, ⟨hb₁a₂, -, -, -⟩, -, ⟨hb₂a₃, hb₂b₃⟩, hab₃⟩ :=
    hs.distinct hL
  have cover : ∀ T₁ T₂ : Finset α, IsTransversal C₁ T₁ → IsTransversal C₂ T₂ →
      (a₁ ∈ T₁ ∪ T₂ ∨ b₁ ∈ T₁ ∪ T₂) → (a₂ ∈ T₁ ∪ T₂ ∨ b₂ ∈ T₁ ∪ T₂) →
      (a₃ ∈ T₁ ∪ T₂ ∨ b₃ ∈ T₁ ∪ T₂) → tau H ≤ T₁.card + T₂.card := by
    intro T₁ T₂ hT₁ hT₂ h₁ h₂ h₃
    have hT : IsTransversal H (T₁ ∪ T₂) :=
      isTransversal_of_star hs hdel (isTransversal_mono Finset.subset_union_left hT₁)
        (isTransversal_mono Finset.subset_union_right hT₂) h₁ h₂ h₃
    exact (tau_le_card hT).trans (Finset.card_union_le T₁ T₂)
  obtain ⟨T₂, hT₂, ha₃T⟩ := IsLight.exists_tauSet_mem hH hl₂ (by omega) ha₃
  have i₁ : ∀ T : Finset α, IsTauSet C₁ T → ¬ (a₂ ∈ T ∧ a₁ ∈ T) := by
    intro T hT h
    have h' := cover T T₂ hT.1 hT₂.1 (Or.inl (Finset.mem_union_left _ h.2))
      (Or.inl (Finset.mem_union_left _ h.1)) (Or.inl (Finset.mem_union_right _ ha₃T))
    rw [hT.2, hT₂.2] at h'
    omega
  have i₂ : ∀ T : Finset α, IsTauSet C₁ T → ¬ (a₂ ∈ T ∧ b₁ ∈ T) := by
    intro T hT h
    have h' := cover T T₂ hT.1 hT₂.1 (Or.inr (Finset.mem_union_left _ h.2))
      (Or.inl (Finset.mem_union_left _ h.1)) (Or.inl (Finset.mem_union_right _ ha₃T))
    rw [hT.2, hT₂.2] at h'
    omega
  have hφ₁ : 1 ≤ phi C₁ := lemma1c hH hl₁.1 hl₁.2.1 (by omega) ha₂ ha₁ hb₁
    (Ne.symm ha₁a₂) (Ne.symm hb₁a₂) hab₁ (not_adj_in_comp hL hC₁ hs.mem₁) i₁ i₂
  obtain ⟨T₁, hT₁, ha₁T⟩ := IsLight.exists_tauSet_mem hH hl₁ (by omega) ha₁
  have j₁ : ∀ T : Finset α, IsTauSet C₂ T → ¬ (b₂ ∈ T ∧ a₃ ∈ T) := by
    intro T hT h
    have h' := cover T₁ T hT₁.1 hT.1 (Or.inl (Finset.mem_union_left _ ha₁T))
      (Or.inr (Finset.mem_union_right _ h.1)) (Or.inl (Finset.mem_union_right _ h.2))
    rw [hT₁.2, hT.2] at h'
    omega
  have j₂ : ∀ T : Finset α, IsTauSet C₂ T → ¬ (b₂ ∈ T ∧ b₃ ∈ T) := by
    intro T hT h
    have h' := cover T₁ T hT₁.1 hT.1 (Or.inl (Finset.mem_union_left _ ha₁T))
      (Or.inr (Finset.mem_union_right _ h.1)) (Or.inr (Finset.mem_union_right _ h.2))
    rw [hT₁.2, hT.2] at h'
    omega
  have hφ₂ : 1 ≤ phi C₂ := lemma1c hH hl₂.1 hl₂.2.1 (by omega) hb₂ ha₃ hb₃
    hb₂a₃ hb₂b₃ hab₃ (not_adj_in_comp hL hC₂ hs.mem₃) j₁ j₂
  omega

lemma case3_of_pair [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2)
    {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    (hCK : C ≠ K) (h3 : (terms H C u).card = 3) {a b : α}
    (he : ({u, a, b} : Finset α) ∈ H) (ha : a ∈ verts C) (hb : b ∈ verts C) : False := by
  have hL := hH.1.1
  obtain ⟨hua, hub, hab⟩ := triple_ne hL he
  have haT : a ∈ terms H C u :=
    Finset.mem_inter.mpr ⟨ha, mem_nbrs.mpr ⟨Ne.symm hua, _, he, by simp, by simp⟩⟩
  have hbT : b ∈ terms H C u :=
    Finset.mem_inter.mpr ⟨hb, mem_nbrs.mpr ⟨Ne.symm hub, _, he, by simp, by simp⟩⟩
  obtain ⟨p, hpT, hpab⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    rw [Finset.card_pair hab, h3]; omega :
      ({a, b} : Finset α).card < (terms H C u).card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpab
  obtain ⟨hpa, hpb⟩ := hpab
  have hpC : p ∈ verts C := (Finset.mem_inter.mp hpT).1
  obtain ⟨hpu, e', he', hue', hpe'⟩ := mem_nbrs.mp (Finset.mem_inter.mp hpT).2
  obtain ⟨q, -, -, rfl⟩ := exists_third hL he' hue' hpe' (Ne.symm hpu)
  have hne₁₂ : ({u, a, b} : Finset α) ≠ {u, p, q} := by
    intro h
    have hp' : p ∈ ({u, a, b} : Finset α) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with h' | h' | h'
    · exact hpu h'
    · exact hpa h'
    · exact hpb h'
  obtain ⟨r, s, hrs, hne₁₃, hne₂₃⟩ := exists_third_edge hL hu3 he he' (by simp) (by simp)
  have hs : Star3 H u a b p q r s :=
    star3_of_edges hu3 he he' hrs hne₁₂ (Ne.symm hne₁₃) (Ne.symm hne₂₃)
  obtain ⟨⟨-, -, -, huq, hur, hus⟩, ⟨-, -, haq, har, has⟩, ⟨-, hbq, hbr, hbs⟩,
    ⟨hpq, hpr, hps⟩, -, -⟩ := hs.distinct hL
  have hT : terms H C u = {a, b, p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact haT
      · exact hbT
      · exact hpT
    · have hc : ({a, b, p} : Finset α).card = 3 :=
        Finset.card_eq_three.mpr ⟨a, b, p, hab, Ne.symm hpa, Ne.symm hpb, rfl⟩
      omega
  have hout : ∀ v : α, v ∈ nbrs H u → v ≠ a → v ≠ b → v ≠ p → v ∈ verts K := by
    intro v hv hva hvb hvp
    apply mem_verts_other hH hnl hu3 hadj2 hcomps hv
    rw [hT]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hva, hvb, hvp⟩
  have hqK : q ∈ verts K := hout q (mem_nbrs.mpr ⟨Ne.symm huq, _, he', by simp, by simp⟩)
    (Ne.symm haq) (Ne.symm hbq) (Ne.symm hpq)
  have hrK : r ∈ verts K := hout r (mem_nbrs.mpr ⟨Ne.symm hur, _, hrs, by simp, by simp⟩)
    (Ne.symm har) (Ne.symm hbr) (Ne.symm hpr)
  have hsK : s ∈ verts K := hout s (mem_nbrs.mpr ⟨Ne.symm hus, _, hrs, by simp, by simp⟩)
    (Ne.symm has) (Ne.symm hbs) (Ne.symm hps)
  exact not_case3 hH hnl hu3 hadj2 hs hcomps hCK ha hb hpC hqK hrK hsK

/-- Lemma 6 (with no leaf): every deg-3 vertex adjacent to a deg-2 vertex is Type II. -/
lemma lemma6_adj2 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u : α} (hu3 : deg H u = 3) (hadj2 : ∃ y ∈ nbrs H u, deg H y = 2) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, ∃ K : Finset (Finset α), TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K := by
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨hc2, hlight, -, -, -⟩ := lemma5_three_adj2 hH hnl hu3 hadj2
  obtain ⟨C₁, C₂, hne, hcomps⟩ := Finset.card_eq_two.mp hc2
  have hcomps' : comps (del H {u}) = {C₂, C₁} := by rw [hcomps, Finset.pair_comm C₁ C₂]
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  by_cases h₁ : (terms H C₁ u).card = 2
  · exact (not_two_terms hH hnl hu3 hadj2 hC₁ h₁).elim
  by_cases h₂ : (terms H C₂ u).card = 2
  · exact (not_two_terms hH hnl hu3 hadj2 hC₂ h₂).elim
  have hge₁ := two_le_card_terms hH hu hC₁ (hlight C₁ hC₁)
  have hge₂ := two_le_card_terms hH hu hC₂ (hlight C₂ hC₂)
  have hsum := sum_card_terms_add_lost_le hH (x := u)
  rw [hcomps, Finset.sum_pair hne, hu3] at hsum
  have h3₁ : (terms H C₁ u).card = 3 := by omega
  have h3₂ : (terms H C₂ u).card = 3 := by omega
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, hs⟩ := exists_star3 hL hu3
  obtain ⟨⟨hua₁, hub₁, hua₂, hub₂, hua₃, hub₃⟩, -⟩ := hs.distinct hL
  have orient : ∀ {a b : α}, ({u, a, b} : Finset α) ∈ H → u ≠ a → u ≠ b →
      ∃ p q : α, ({u, p, q} : Finset α) = {u, a, b} ∧ p ∈ verts C₁ ∧ q ∈ verts C₂ := by
    intro a b he hua hub
    have haN : a ∈ nbrs H u := mem_nbrs.mpr ⟨Ne.symm hua, _, he, by simp, by simp⟩
    have hbN : b ∈ nbrs H u := mem_nbrs.mpr ⟨Ne.symm hub, _, he, by simp, by simp⟩
    rcases mem_or_mem_of_nbr hH hnl hu3 hadj2 hcomps haN with ha | ha <;>
      rcases mem_or_mem_of_nbr hH hnl hu3 hadj2 hcomps hbN with hb | hb
    · exact (case3_of_pair hH hnl hu3 hadj2 hcomps hne h3₁ he ha hb).elim
    · exact ⟨a, b, rfl, ha, hb⟩
    · refine ⟨b, a, ?_, hb, ha⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact (case3_of_pair hH hnl hu3 hadj2 hcomps' (Ne.symm hne) h3₂ he ha hb).elim
  obtain ⟨p₁, q₁, he₁, hp₁, hq₁⟩ := orient hs.mem₁ hua₁ hub₁
  obtain ⟨p₂, q₂, he₂, hp₂, hq₂⟩ := orient hs.mem₂ hua₂ hub₂
  obtain ⟨p₃, q₃, he₃, hp₃, hq₃⟩ := orient hs.mem₃ hua₃ hub₃
  have hs' : Star3 H u p₁ q₁ p₂ q₂ p₃ q₃ := by
    refine star3_of_edges hu3 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [he₁]; exact hs.mem₁
    · rw [he₂]; exact hs.mem₂
    · rw [he₃]; exact hs.mem₃
    · rw [he₁, he₂]; exact hs.ne₁₂
    · rw [he₁, he₃]; exact hs.ne₁₃
    · rw [he₂, he₃]; exact hs.ne₂₃
  exact typeII_of_split hH hnl hu3 hadj2 hcomps hne hs' hp₁ hp₂ hp₃ hq₁ hq₂ hq₃

lemma Incomp.symm {K : Finset (Finset α)} {p q : α} (h : Incomp K p q) : Incomp K q p :=
  fun T hT hqp => h T hT ⟨hqp.2, hqp.1⟩

lemma TypeII.deg_cap {H K : Finset (Finset α)} (hH : MinCounter H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : deg H a₁ = 2 ∧ deg H a₂ = 2 ∧ deg H a₃ = 2 := by
  obtain ⟨hs, hcs, -⟩ := h
  have hN := nbrs_eq_of_star3 hH.1.1 hs
  refine ⟨hcs.deg_eq_two hH (by simp) (by rw [hN]; simp),
    hcs.deg_eq_two hH (by simp) (by rw [hN]; simp),
    hcs.deg_eq_two hH (by simp) (by rw [hN]; simp)⟩

/-! ## Section 5: Lemma 8 (no Type II vertex) -/

lemma tri_eq_of_perm {a b c a' b' c' : α}
    (hp : ∀ v : α, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c)) :
    ({a', b', c'} : Finset α) = {a, b, c} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hp v

lemma mem_of_perm {E : Finset (Finset α)} {a b c a' b' c' : α}
    (h : ({a, b, c} : Finset α) ∈ E)
    (hp : ∀ v : α, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c)) :
    ({a', b', c'} : Finset α) ∈ E := by
  rw [tri_eq_of_perm hp]
  exact h

omit [DecidableEq α] in
lemma ne_of_mem_not_mem {s t : Finset α} {y : α} (hs : y ∈ s) (ht : y ∉ t) : s ≠ t := by
  rintro rfl
  exact ht hs

lemma verts_singleton (e : Finset α) : verts ({e} : Finset (Finset α)) = e := by
  simp [verts]

lemma verts_mono {E F : Finset (Finset α)} (h : E ⊆ F) : verts E ⊆ verts F := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hx
  exact mem_verts_of_mem (h he) hxe

lemma mem_del_of_not_mem {H : Finset (Finset α)} {e : Finset α} (he : e ∈ H) {v : α}
    (hv : v ∉ e) : e ∈ del H {v} :=
  Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hv⟩

lemma reach_del {H : Finset (Finset α)} {e : Finset α} (he : e ∈ H) {v : α} (hv : v ∉ e)
    {y y' : α} (hy : y ∈ e) (hy' : y' ∈ e) : (adjGraph (del H {v})).Reachable y y' :=
  reachable_of_mem_edge (mem_del_of_not_mem he hv) hy hy'

lemma mem_verts_of_reachable_ne {E : Finset (Finset α)} {a b : α}
    (h : (adjGraph E).Reachable a b) (hab : a ≠ b) : a ∈ verts E := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact adj_mem_verts hadj.symm

lemma mem_verts_compOf_of_reachable {E : Finset (Finset α)} {t y : α} (ht : t ∈ verts E)
    (h : (adjGraph E).Reachable t y) : y ∈ verts (compOf E t) := by
  have hy : y ∈ verts E := reachable_mem_verts h ht
  rw [(compOf_eq_compOf_iff ht hy).mpr h]
  exact mem_verts_compOf hy

lemma eq_of_two_of_deg {H : Finset (Finset α)} {v : α} (hdeg : deg H v ≤ 2)
    {e₁ e₂ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂)
    (h₁₂ : e₁ ≠ e₂) {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  by_contra hne
  simp only [not_or] at hne
  have hsub : ({g, e₁, e₂} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
  have h3 : ({g, e₁, e₂} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hne.1, hne.2, h₁₂, rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

lemma eq_of_three_of_deg {H : Finset (Finset α)} {v : α} (hdeg : deg H v ≤ 3)
    {e₁ e₂ e₃ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) (hv₁ : v ∈ e₁)
    (hv₂ : v ∈ e₂) (hv₃ : v ∈ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  by_contra hne
  simp only [not_or] at hne
  have hsub : ({g, e₁, e₂, e₃} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
    · exact Finset.mem_filter.mpr ⟨h₃, hv₃⟩
  have hg' : g ∉ ({e₁, e₂, e₃} : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne.1, hne.2.1, hne.2.2⟩
  have h4 : ({g, e₁, e₂, e₃} : Finset (Finset α)).card = 4 := by
    rw [Finset.card_insert_of_notMem hg',
      Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩]
  have h5 := Finset.card_le_card hsub
  have h6 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

lemma one_comp_false [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {v : α} (hv3 : deg H v = 3) (hadj2 : ∃ y ∈ nbrs H v, deg H y = 2)
    {e e' : Finset α} (he : e ∈ H) (he' : e' ∈ H) (hve : v ∈ e)
    (hve' : v ∈ e') (hee' : e ≠ e') {C : Finset (Finset α)} (hC : C ∈ comps (del H {v}))
    (hin : ∀ y ∈ e ∪ e', y ≠ v → y ∈ verts C) : False := by
  obtain ⟨hcard, hlight, -, -, -⟩ := lemma5_three_adj2 hH hnl hv3 hadj2
  have hv : v ∈ verts H := mem_verts_of_mem he hve
  obtain ⟨C₂, hC₂, hne⟩ : ∃ C₂ ∈ comps (del H {v}), C₂ ≠ C := by
    obtain ⟨X, Y, hXY, hXYeq⟩ := Finset.card_eq_two.mp hcard
    rw [hXYeq] at hC ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨Y, by simp, Ne.symm hXY⟩
    · exact ⟨X, by simp, hXY⟩
  have h2 := lemma3 hH hv hC₂ (hlight C₂ hC₂)
  have hd : Disjoint (verts C) (verts C₂) := disjoint_verts_of_comps hC hC₂ (Ne.symm hne)
  have hvC₂ : v ∉ verts C₂ := x_not_mem_verts_comp hC₂
  have hfar : ∀ f, f = e ∨ f = e' → Disjoint f (verts C₂) := by
    intro f hf
    rw [Finset.disjoint_left]
    intro y hyf hyC₂
    have hyv : y ≠ v := fun h => hvC₂ (h ▸ hyC₂)
    have hy : y ∈ e ∪ e' := by
      rcases hf with rfl | rfl
      · exact Finset.mem_union_left _ hyf
      · exact Finset.mem_union_right _ hyf
    exact Finset.disjoint_left.mp hd (hin y hy hyv) hyC₂
  have hsub : H.filter (fun g => v ∈ g ∧ ¬ Disjoint g (verts C₂)) ⊆
      ((H.filter (v ∈ ·)).erase e).erase e' := by
    intro g hg
    obtain ⟨hgH, hvg, hgd⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hgH, hvg⟩⟩⟩
    · rintro rfl
      exact hgd (hfar _ (Or.inr rfl))
    · rintro rfl
      exact hgd (hfar _ (Or.inl rfl))
  have hc := Finset.card_le_card hsub
  have he₁ : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
  have he₂ : e' ∈ (H.filter (v ∈ ·)).erase e :=
    Finset.mem_erase.mpr ⟨Ne.symm hee', Finset.mem_filter.mpr ⟨he', hve'⟩⟩
  rw [Finset.card_erase_of_mem he₂, Finset.card_erase_of_mem he₁] at hc
  have hd3 : (H.filter (v ∈ ·)).card = 3 := hv3
  omega

lemma only_two_edges [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {v p₁ q₁ p₂ q₂ : α} (hadj2 : ∃ y ∈ nbrs H v, deg H y = 2)
    (he : ({v, p₁, q₁} : Finset α) ∈ H) (he' : ({v, p₂, q₂} : Finset α) ∈ H)
    (hne : ({v, p₁, q₁} : Finset α) ≠ {v, p₂, q₂})
    (hq₁ : (adjGraph (del H {v})).Reachable p₁ q₁) (hp₂ : (adjGraph (del H {v})).Reachable p₁ p₂)
    (hq₂ : (adjGraph (del H {v})).Reachable p₁ q₂) {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) :
    g = {v, p₁, q₁} ∨ g = {v, p₂, q₂} := by
  by_contra hno
  simp only [not_or] at hno
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  have hge : 3 ≤ deg H v := by
    have hsub : ({g, {v, p₁, q₁}, {v, p₂, q₂}} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
      · exact Finset.mem_filter.mpr ⟨he, by simp⟩
      · exact Finset.mem_filter.mpr ⟨he', by simp⟩
    have h3 : ({g, {v, p₁, q₁}, {v, p₂, q₂}} : Finset (Finset α)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hno.1, hno.2, hne, rfl⟩
    have h4 := Finset.card_le_card hsub
    have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
    omega
  have h3 : deg H v = 3 := le_antisymm (lemma5 hH hneg v) hge
  obtain ⟨-, -, hpq⟩ := triple_ne hL he
  have hp₁ : p₁ ∈ verts (del H {v}) := mem_verts_of_reachable_ne hq₁ hpq
  have hC : compOf (del H {v}) p₁ ∈ comps (del H {v}) := mem_comps.mpr ⟨p₁, hp₁, rfl⟩
  refine one_comp_false hH hnl h3 hadj2 he he' (by simp) (by simp) hne hC ?_
  intro y hy hyv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact absurd rfl hyv
  · exact mem_verts_compOf hp₁
  · exact mem_verts_compOf_of_reachable hp₁ hq₁
  · exact absurd rfl hyv
  · exact mem_verts_compOf_of_reachable hp₁ hp₂
  · exact mem_verts_compOf_of_reachable hp₁ hq₂

lemma CapSplit.disj {H K : Finset (Finset α)} {v : α} {c : Finset α} (hcs : CapSplit H v c K) :
    Disjoint c (verts K) ∧ v ∉ c ∧ K ∈ comps (del H {v}) ∧
      ({c} : Finset (Finset α)) ∈ comps (del H {v}) := by
  have hc : ({c} : Finset (Finset α)) ∈ comps (del H {v}) := by rw [hcs.comps_eq]; simp
  have hK : K ∈ comps (del H {v}) := by rw [hcs.comps_eq]; simp
  have hd := disjoint_verts_of_comps hc hK hcs.ne
  rw [verts_singleton] at hd
  exact ⟨hd, x_not_mem_of_mem_comp hc (Finset.mem_singleton_self c), hK, hc⟩

lemma pair_of_tri_eq {a b c d w : α} (h : ({a, b, w} : Finset α) = {c, d, w}) (ha : a ≠ w)
    (hb : b ≠ w) (hab : a ≠ b) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha' : a ∈ ({c, d, w} : Finset α) := by rw [← h]; simp
  have hb' : b ∈ ({c, d, w} : Finset α) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl | rfl
  · rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hb
  · rcases hb' with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
    · exact absurd rfl hb
  · exact absurd rfl ha

lemma f7_noncentre {g : Fin 7 → α} (hg : Function.Injective g) {E : Finset α}
    (hE : E ∈ f7edges g) {w : α} (hwE : w ∈ E) (hw0 : w ≠ g 0) :
    ∃ x' y₁ y₂ s₁ s₂ : α, Function.Injective (mk7 (g 0) x' y₁ y₂ s₁ s₂ w) ∧
      ({g 0, x', w} : Finset α) ∈ f7edges g ∧ ({y₁, y₂, w} : Finset α) ∈ f7edges g ∧
      ({g 0, y₁, s₁} : Finset α) ∈ f7edges g ∧ ({g 0, y₂, s₂} : Finset α) ∈ f7edges g ∧
      ({x', s₁, s₂} : Finset α) ∈ f7edges g := by
  have e012 : ({g 0, g 1, g 2} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e034 : ({g 0, g 3, g 4} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e056 : ({g 0, g 5, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e135 : ({g 1, g 3, g 5} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e246 : ({g 2, g 4, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  have hw : w = g 1 ∨ w = g 2 ∨ w = g 3 ∨ w = g 4 ∨ w = g 5 ∨ w = g 6 := by
    simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwE <;>
      rcases hwE with hh | hh | hh <;>
      first
        | exact absurd hh hw0
        | simp only [hh, true_or, or_true]
  have I : ∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin 7,
      ((i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₀ ≠ i₄ ∧ i₀ ≠ i₅ ∧ i₀ ≠ i₆) ∧
        (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₁ ≠ i₅ ∧ i₁ ≠ i₆) ∧
        (i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧ i₂ ≠ i₆) ∧ (i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₃ ≠ i₆) ∧
        (i₄ ≠ i₅ ∧ i₄ ≠ i₆) ∧ i₅ ≠ i₆) →
      Function.Injective (mk7 (g i₀) (g i₁) (g i₂) (g i₃) (g i₄) (g i₅) (g i₆)) := by
    intro i₀ i₁ i₂ i₃ i₄ i₅ i₆ h
    obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
    exact injective_seven ⟨⟨hg.ne h01, hg.ne h02, hg.ne h03, hg.ne h04, hg.ne h05, hg.ne h06⟩,
      ⟨hg.ne h12, hg.ne h13, hg.ne h14, hg.ne h15, hg.ne h16⟩,
      ⟨hg.ne h23, hg.ne h24, hg.ne h25, hg.ne h26⟩, ⟨hg.ne h34, hg.ne h35, hg.ne h36⟩,
      ⟨hg.ne h45, hg.ne h46⟩, hg.ne h56⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨g 2, g 3, g 5, g 4, g 6, I 0 2 3 5 4 6 1 (by decide),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_assoc.symm.trans or_comm),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => Iff.rfl)⟩
  · exact ⟨g 1, g 4, g 6, g 3, g 5, I 0 1 4 6 3 5 2 (by decide),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_assoc.symm.trans or_comm),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => Iff.rfl)⟩
  · exact ⟨g 4, g 1, g 5, g 2, g 6, I 0 4 1 5 2 6 3 (by decide),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_left_comm)⟩
  · exact ⟨g 3, g 2, g 6, g 1, g 5, I 0 3 2 6 1 5 4 (by decide),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_left_comm)⟩
  · exact ⟨g 6, g 1, g 3, g 2, g 4, I 0 6 1 3 2 4 5 (by decide),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => Iff.rfl),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_comm.trans or_assoc)⟩
  · exact ⟨g 5, g 2, g 4, g 1, g 3, I 0 5 2 4 1 3 6 (by decide),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => Iff.rfl),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_comm.trans or_assoc)⟩

lemma gadget_copy {K : Finset (Finset α)} (hK : F7Free K) {p q r s w : α} (hw : w ∉ verts K)
    (hnot : ¬ F7Free (insert {r, s, w} (insert {p, q, w} K))) :
    ∃ x x' y₁ y₂ s₁ s₂ : α, Function.Injective (mk7 x x' y₁ y₂ s₁ s₂ w) ∧
      (({x, x', w} : Finset α) = {r, s, w} ∨ ({x, x', w} : Finset α) = {p, q, w}) ∧
      (({y₁, y₂, w} : Finset α) = {r, s, w} ∨ ({y₁, y₂, w} : Finset α) = {p, q, w}) ∧
      ({x, x', w} : Finset α) ≠ {y₁, y₂, w} ∧
      ({x, y₁, s₁} : Finset α) ∈ K ∧ ({x, y₂, s₂} : Finset α) ∈ K ∧
      ({x', s₁, s₂} : Finset α) ∈ K := by
  have hwK : ∀ e ∈ K, w ∉ e := fun e he h => hw (mem_verts_of_mem he h)
  have hthrough : ∀ e ∈ insert {r, s, w} (insert {p, q, w} K), w ∈ e →
      e = {r, s, w} ∨ e = {p, q, w} := by
    intro e he hwe
    rcases Finset.mem_insert.mp he with h | he
    · exact Or.inl h
    rcases Finset.mem_insert.mp he with h | he
    · exact Or.inr h
    exact absurd hwe (hwK e he)
  have hoff : ∀ e ∈ insert {r, s, w} (insert {p, q, w} K), w ∉ e → e ∈ K := by
    intro e he hwe
    rcases Finset.mem_insert.mp he with rfl | he
    · simp at hwe
    rcases Finset.mem_insert.mp he with rfl | he
    · simp at hwe
    exact he
  obtain ⟨g, hg, hsub⟩ := exists_copy_of_not_F7Free hnot
  obtain ⟨E, hE, hEK⟩ : ∃ E ∈ f7edges g, E ∉ K := by
    by_contra hno
    refine not_subset_of_F7Free hK hg ?_
    intro E hE
    by_contra hEK
    exact hno ⟨E, hE, hEK⟩
  have hwE : w ∈ E := by
    by_contra hwE
    exact hEK (hoff E (hsub hE) hwE)
  have hw0 : w ≠ g 0 := by
    intro h0
    have m1 : ({g 0, g 1, g 2} : Finset α) ∈ f7edges g := by simp [f7edges]
    have m2 : ({g 0, g 3, g 4} : Finset α) ∈ f7edges g := by simp [f7edges]
    have m3 : ({g 0, g 5, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
    have n12 : ({g 0, g 1, g 2} : Finset α) ≠ {g 0, g 3, g 4} :=
      ne_of_mem_not_mem (y := g 1) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    have n13 : ({g 0, g 1, g 2} : Finset α) ≠ {g 0, g 5, g 6} :=
      ne_of_mem_not_mem (y := g 1) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    have n23 : ({g 0, g 3, g 4} : Finset α) ≠ {g 0, g 5, g 6} :=
      ne_of_mem_not_mem (y := g 3) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    rcases hthrough _ (hsub m1) (by rw [h0]; simp) with h1 | h1 <;>
      rcases hthrough _ (hsub m2) (by rw [h0]; simp) with h2 | h2 <;>
      rcases hthrough _ (hsub m3) (by rw [h0]; simp) with h3 | h3
    all_goals first
      | exact n12 (h1.trans h2.symm)
      | exact n13 (h1.trans h3.symm)
      | exact n23 (h2.trans h3.symm)
  obtain ⟨x', y₁, y₂, s₁, s₂, hinj, hA, hB, hC₁, hC₂, hC₃⟩ := f7_noncentre hg hE hwE hw0
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := distinct_of_injective_seven hinj
  refine ⟨g 0, x', y₁, y₂, s₁, s₂, hinj, hthrough _ (hsub hA) (by simp),
    hthrough _ (hsub hB) (by simp), ?_, hoff _ (hsub hC₁) ?_, hoff _ (hsub hC₂) ?_,
    hoff _ (hsub hC₃) ?_⟩
  · exact ne_of_mem_not_mem (y := g 0) (by simp) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h02, h03, h06⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h06, Ne.symm h26, Ne.symm h46⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h06, Ne.symm h36, Ne.symm h56⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h16, Ne.symm h46, Ne.symm h56⟩

lemma gadget_cases {K : Finset (Finset α)} (hK : F7Free K) {p q r s w : α} (hw : w ∉ verts K)
    (hnot : ¬ F7Free (insert {r, s, w} (insert {p, q, w} K))) :
    (∃ x x' s₁ s₂ : α, ((x = r ∧ x' = s) ∨ (x = s ∧ x' = r)) ∧
        ({x, p, s₁} : Finset α) ∈ K ∧ ({x, q, s₂} : Finset α) ∈ K ∧
        ({x', s₁, s₂} : Finset α) ∈ K ∧
        s₁ ≠ p ∧ s₁ ≠ q ∧ s₂ ≠ p ∧ s₂ ≠ q ∧ s₁ ≠ s₂ ∧ s₁ ≠ r ∧ s₁ ≠ s ∧ s₂ ≠ r ∧ s₂ ≠ s) ∨
    (∃ x x' s₁ s₂ : α, ((x = p ∧ x' = q) ∨ (x = q ∧ x' = p)) ∧
        ({x, r, s₁} : Finset α) ∈ K ∧ ({x, s, s₂} : Finset α) ∈ K ∧
        ({x', s₁, s₂} : Finset α) ∈ K ∧
        s₁ ≠ p ∧ s₁ ≠ q ∧ s₂ ≠ p ∧ s₂ ≠ q ∧ s₁ ≠ s₂ ∧ s₁ ≠ r ∧ s₁ ≠ s ∧ s₂ ≠ r ∧ s₂ ≠ s) := by
  obtain ⟨x, x', y₁, y₂, s₁, s₂, hinj, hA, hB, hAB, hC₁, hC₂, hC₃⟩ := gadget_copy hK hw hnot
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := distinct_of_injective_seven hinj
  have swap : ({x', s₂, s₁} : Finset α) ∈ K := mem_of_perm hC₃ (by intro v; tauto)
  have h54 : s₂ ≠ s₁ := Ne.symm h45
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.trans hB.symm) hAB
  · left
    rcases pair_of_tri_eq hA h06 h16 h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_of_tri_eq hB h26 h36 h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, _, s₁, s₂, Or.inl ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inl ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₁, s₂, Or.inr ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inr ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
  · right
    rcases pair_of_tri_eq hA h06 h16 h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_of_tri_eq hB h26 h36 h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, _, s₁, s₂, Or.inl ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inl ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₁, s₂, Or.inr ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inr ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
  · exact absurd (hA.trans hB.symm) hAB

lemma eq_of_closed {E F : Finset (Finset α)} (hFE : F ⊆ E) (hF : F.Nonempty)
    (hne : ∀ e ∈ E, e.Nonempty) (hc : ncomp E = 1)
    (hcl : ∀ e ∈ E, ¬ Disjoint e (verts F) → e ∈ F) : F = E := by
  apply Finset.Subset.antisymm hFE
  intro e he
  by_contra heF
  obtain ⟨v, hv⟩ := hne e he
  have hvF : v ∉ verts F := fun h => heF (hcl e he (Finset.not_disjoint_iff.mpr ⟨v, hv, h⟩))
  obtain ⟨f, hf⟩ := hF
  obtain ⟨t, ht⟩ := hne f (hFE hf)
  have htF : t ∈ verts F := mem_verts_of_mem hf ht
  have hreach :=
    reachable_of_ncomp_one hc (mem_verts_of_mem (hFE hf) ht) (mem_verts_of_mem he hv)
  obtain ⟨y, hy, hyF, -⟩ := exists_reach_of_sep (F := F) (S := {v})
    (fun g hg u hug huF _ => hcl g hg (Finset.not_disjoint_iff.mpr ⟨u, hug, huF⟩)) htF
    (Finset.mem_singleton_self v) hreach
  rw [Finset.mem_singleton] at hy
  exact hvF (hy ▸ hyF)

lemma two_le_phi_tri {x x' y₁ y₂ s₁ s₂ : α} (hxx' : x ≠ x') (hxy₁ : x ≠ y₁) (hxy₂ : x ≠ y₂)
    (hxs₁ : x ≠ s₁) (hxs₂ : x ≠ s₂) (hx'y₁ : x' ≠ y₁) (hx'y₂ : x' ≠ y₂) (hx's₁ : x' ≠ s₁)
    (hx's₂ : x' ≠ s₂) (hy₁y₂ : y₁ ≠ y₂) (hy₁s₁ : y₁ ≠ s₁) (hy₁s₂ : y₁ ≠ s₂) (hy₂s₁ : y₂ ≠ s₁)
    (hy₂s₂ : y₂ ≠ s₂) (hs₁s₂ : s₁ ≠ s₂) :
    2 ≤ phi ({{x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) := by
  set K₀ : Finset (Finset α) := {{x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} with hK₀
  have hm1 : ({x, y₁, s₁} : Finset α) ∈ K₀ := by simp [hK₀]
  have hm2 : ({x, y₂, s₂} : Finset α) ∈ K₀ := by simp [hK₀]
  have hm3 : ({x', s₁, s₂} : Finset α) ∈ K₀ := by simp [hK₀]
  have hn : 6 ≤ (verts K₀).card := by
    have hsub : ({x, x', y₁, y₂, s₁, s₂} : Finset α) ⊆ verts K₀ := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm3 (by simp)
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm2 (by simp)
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm2 (by simp)
    have h6 : ({x, x', y₁, y₂, s₁, s₂} : Finset α).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxx', hxy₁, hxy₂, hxs₁, hxs₂]),
        Finset.card_insert_of_notMem (by simp [hx'y₁, hx'y₂, hx's₁, hx's₂]),
        Finset.card_insert_of_notMem (by simp [hy₁y₂, hy₁s₁, hy₁s₂]),
        Finset.card_insert_of_notMem (by simp [hy₂s₁, hy₂s₂]), Finset.card_pair hs₁s₂]
    rw [← h6]
    exact Finset.card_le_card hsub
  have hm : K₀.card = 3 := by
    refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact ne_of_mem_not_mem (y := y₁) (by simp) (by simp [Ne.symm hxy₁, hy₁y₂, hy₁s₂])
    · exact ne_of_mem_not_mem (y := x) (by simp) (by simp [hxx', hxs₁, hxs₂])
    · exact ne_of_mem_not_mem (y := x) (by simp) (by simp [hxx', hxs₁, hxs₂])
  have hc : 1 ≤ ncomp K₀ := by
    refine one_le_ncomp ?_ ⟨_, hm1⟩
    intro e he
    simp only [hK₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨_, Finset.mem_insert_self _ _⟩
  have ht : tau K₀ ≤ 2 := by
    have h := tau_le_card (E := K₀) (T := {x, s₁}) (by
      intro e he
      simp only [hK₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨x, by simp⟩
      · exact ⟨x, by simp⟩
      · exact ⟨s₁, by simp⟩)
    exact h.trans Finset.card_le_two
  unfold phi
  rw [hm]
  push_cast
  omega

lemma del_gadget_tau {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {v p q w : α}
    (hw : w ∉ verts K) (hvp : Incomp K v p) (hvq : Incomp K v q) :
    tau K ≤ tau (insert {p, q, w} (del K {v})) := by
  have hnD : ∀ e ∈ del K {v}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have hn := all_edges_nonempty_insert (f := ({p, q, w} : Finset α)) ⟨w, by simp⟩ hnD
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hlt
  have hcard : T.card = tau (insert {p, q, w} (del K {v})) := hT.2
  have hwe : ∀ e ∈ K, w ∉ e := fun e he h => hw (mem_verts_of_mem he h)
  have htrans : ∀ S : Finset α, (∀ e ∈ del K {v}, (e ∩ S).Nonempty) →
      IsTransversal K (insert v S) := by
    intro S hS e he
    by_cases hve : v ∈ e
    · exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_insert_self v S⟩⟩
    · obtain ⟨y, hy⟩ := hS e (mem_del_of_not_mem he hve)
      exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  by_cases hwT : w ∈ T
  · have h1 : IsTransversal K (insert v (T.erase w)) := htrans _ (by
      intro e he
      obtain ⟨y, hy⟩ := hT.1 e (Finset.mem_insert_of_mem he)
      obtain ⟨hye, hyT⟩ := Finset.mem_inter.mp hy
      have hyw : y ≠ w := fun h => hwe e (Finset.mem_filter.mp he).1 (h ▸ hye)
      exact ⟨y, Finset.mem_inter.mpr ⟨hye, Finset.mem_erase.mpr ⟨hyw, hyT⟩⟩⟩)
    have h2 := tau_le_card h1
    have h3 := Finset.card_insert_le v (T.erase w)
    have h4 := Finset.card_erase_add_one hwT
    omega
  · have hpq : p ∈ T ∨ q ∈ T := by
      obtain ⟨y, hy⟩ := hT.1 {p, q, w} (Finset.mem_insert_self _ _)
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with rfl | rfl | rfl
      · exact Or.inl hy2
      · exact Or.inr hy2
      · exact absurd hy2 hwT
    have h1 : IsTransversal K (insert v T) :=
      htrans T (fun e he => hT.1 e (Finset.mem_insert_of_mem he))
    have h2 := tau_le_card h1
    have h3 := Finset.card_insert_le v T
    have hτ : IsTauSet K (insert v T) := ⟨h1, by omega⟩
    rcases hpq with hp | hq
    · exact hvp _ hτ ⟨Finset.mem_insert_self v T, Finset.mem_insert_of_mem hp⟩
    · exact hvq _ hτ ⟨Finset.mem_insert_self v T, Finset.mem_insert_of_mem hq⟩

lemma del_gadget_verts {K : Finset (Finset α)} {v t p q w : α} (hvK : v ∈ verts K)
    (htK : t ∈ verts K) (hvt : v ≠ t) (ht : ∀ e ∈ K, t ∈ e → v ∈ e) (hp : p ∈ verts K)
    (hq : q ∈ verts K) (hpv : p ≠ v) (hqv : q ≠ v) (hpt : p ≠ t) (hqt : q ≠ t) :
    (verts (insert {p, q, w} (del K {v}))).card + 1 ≤ (verts K).card := by
  have hsub : verts (insert {p, q, w} (del K {v})) ⊆ insert w (((verts K).erase v).erase t) := by
    rw [verts_insert]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpt, Finset.mem_erase.mpr ⟨hpv, hp⟩⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqt, Finset.mem_erase.mpr ⟨hqv, hq⟩⟩)
      · exact Finset.mem_insert_self _ _
    · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
      obtain ⟨heK, hev⟩ := Finset.mem_filter.mp he
      have hve : v ∉ e := Finset.disjoint_singleton_right.mp hev
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        mem_verts_of_mem heK hye⟩⟩)
      · rintro rfl
        exact hve (ht e heK hye)
      · rintro rfl
        exact hve hye
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le w (((verts K).erase v).erase t)
  have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hvt, htK⟩)
  have h4 := Finset.card_erase_add_one hvK
  omega

lemma del_gadget_ncomp {K : Finset (Finset α)} (hK : IsL3 K) (hKc : ncomp K = 1)
    {v t p q w : α} (hvK : v ∈ verts K) (htv : t ∈ nbrs K v) (ht : ∀ e ∈ K, t ∈ e → v ∈ e)
    (hp : p ∈ verts K) (hpv : p ≠ v) (hqv : q ≠ v) (hwv : w ≠ v) (htp : t ≠ p) (htq : t ≠ q)
    (htw : t ≠ w) : ncomp (insert {p, q, w} (del K {v})) + 1 ≤ 2 * deg K v := by
  have hvN : v ∉ ({p, q, w} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hpv, Ne.symm hqv, Ne.symm hwv⟩
  have hK2 : ncomp (insert {p, q, w} K) = 1 :=
    ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
  have hdel : del (insert {p, q, w} K) {v} = insert {p, q, w} (del K {v}) := by
    ext e
    simp only [del, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | he, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨he, hd⟩
    · rintro (rfl | ⟨he, hd⟩)
      · exact ⟨Or.inl rfl, Finset.disjoint_singleton_right.mpr hvN⟩
      · exact ⟨Or.inr he, hd⟩
  have hnb : nbrs (insert {p, q, w} K) v = nbrs K v := by
    ext y
    simp only [mem_nbrs, Finset.mem_insert]
    constructor
    · rintro ⟨hyv, e, he | he, hve, hye⟩
      · subst he; exact absurd hve hvN
      · exact ⟨hyv, e, he, hve, hye⟩
    · rintro ⟨hyv, e, he, hve, hye⟩
      exact ⟨hyv, e, Or.inr he, hve, hye⟩
  have hvK2 : v ∈ verts (insert {p, q, w} K) := by
    rw [verts_insert]
    exact Finset.mem_union_right _ hvK
  have h1 := ncomp_del_le hK2 hvK2
  rw [hdel, hnb] at h1
  have htD : t ∉ verts (insert {p, q, w} (del K {v})) := by
    rw [verts_insert]
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact htp h
      · exact htq h
      · exact htw h
    · obtain ⟨e, he, hte⟩ := mem_verts_iff_exists.mp h
      obtain ⟨heK, hev⟩ := Finset.mem_filter.mp he
      exact Finset.disjoint_left.mp hev (ht e heK hte) (Finset.mem_singleton_self v)
  have h2 : nbrs K v ∩ verts (insert {p, q, w} (del K {v})) ⊆ (nbrs K v).erase t := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun h => htD (h ▸ hy2), hy1⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_erase_add_one htv
  have h5 := card_nbrs_le hK v
  omega

lemma del_gadget [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InK K)
    (hKc : ncomp K = 1) (hm : K.card < H.card) (hphi : phi K ≤ 1) {v t p q : α}
    (hvK : v ∈ verts K) (htv : t ∈ nbrs K v) (ht : ∀ e ∈ K, t ∈ e → v ∈ e)
    (hp : p ∈ verts K) (hq : q ∈ verts K) (hpq : p ≠ q) (hpv : p ≠ v) (hqv : q ≠ v)
    (hpt : p ≠ t) (hqt : q ≠ t) (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hvp : Incomp K v p) (hvq : Incomp K v q) : False := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  have hwp : w ≠ p := fun h => hw (h ▸ hp)
  have hwq : w ≠ q := fun h => hw (h ▸ hq)
  have hwv : w ≠ v := fun h => hw (h ▸ hvK)
  obtain ⟨htv', e₀, he₀, -, hte₀⟩ := mem_nbrs.mp htv
  have htK : t ∈ verts K := mem_verts_of_mem he₀ hte₀
  have htw : t ≠ w := fun h => hw (h ▸ htK)
  have hD : InK (del K {v}) := InK.mono hK (Finset.filter_subset _ _)
  have hwD : w ∉ verts (del K {v}) := fun h => hw (verts_mono (Finset.filter_subset _ _) h)
  have hcard3 : ({p, q, w} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, Ne.symm hwp]), Finset.card_pair (Ne.symm hwq)]
  have hL1 : IsL3 (insert {p, q, w} (del K {v})) := by
    apply IsL3_insert hD.1 hcard3
    intro e he
    have heK : e ∈ K := (Finset.mem_filter.mp he).1
    have hwe : w ∉ e := fun h => hw (mem_verts_of_mem heK h)
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hnadj e heK) ⟨hae, hbe⟩).elim
      | exact ((hnadj e heK) ⟨hbe, hae⟩).elim
  have hF1 : F7Free (insert {p, q, w} (del K {v})) :=
    F7Free_insert_of_fresh hD.2.1 (by simp) hwD
  have hR1 : No3Reg (insert {p, q, w} (del K {v})) :=
    No3Reg_insert_of_fresh hD.2.2 (by simp) hwD
  have hdeg : 1 ≤ deg K v := one_le_deg hvK
  have hcard : (insert {p, q, w} (del K {v})).card + deg K v ≤ K.card + 1 := by
    have h1 := card_eq_card_del_add_deg K v
    have h2 := Finset.card_insert_le ({p, q, w} : Finset α) (del K {v})
    omega
  have hn := del_gadget_verts (w := w) hvK htK (Ne.symm htv') ht hp hq hpv hqv hpt hqt
  have hc := del_gadget_ncomp hK.1 hKc hvK htv ht hp hpv hqv hwv (Ne.symm hpt) (Ne.symm hqt) htw
  have htau := del_gadget_tau (InK.edges_nonempty hK) hw hvp hvq
  have h0 := hH.phi_nonneg_lt ⟨hL1, hF1, hR1⟩ (by omega)
  unfold phi at h0 hphi
  rw [hKc] at hphi
  push_cast at h0 hphi
  omega

/-- Case 8.B after reading off a copy of `F₇`. -/
structure IdentCfg (H K : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α) : Prop where
  ty : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K
  g₁ : ({b₁, x, x'} : Finset α) ∈ K
  g₂ : ({b₂, y₁, y₂} : Finset α) ∈ K
  e₁ : ({x, y₁, s₁} : Finset α) ∈ K
  e₂ : ({x, y₂, s₂} : Finset α) ∈ K
  e₃ : ({x', s₁, s₂} : Finset α) ∈ K
  disj : Disjoint ({b₁, x, x'} : Finset α) {b₂, y₁, y₂}
  s₁g₁ : s₁ ∉ ({b₁, x, x'} : Finset α)
  s₁g₂ : s₁ ∉ ({b₂, y₁, y₂} : Finset α)
  s₂g₁ : s₂ ∉ ({b₁, x, x'} : Finset α)
  s₂g₂ : s₂ ∉ ({b₂, y₁, y₂} : Finset α)
  s₁₂ : s₁ ≠ s₂
  b₃g₁ : b₃ ∉ ({b₁, x, x'} : Finset α)
  b₃g₂ : b₃ ∉ ({b₂, y₁, y₂} : Finset α)

/-- The triangle of Lemma 8. -/
structure TriCfg (H K : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α) : Prop where
  ty : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K
  g₁ : ({b₁, t₂, t₃} : Finset α) ∈ K
  g₂ : ({b₂, t₃, t₁} : Finset α) ∈ K
  g₃ : ({b₃, t₁, t₂} : Finset α) ∈ K
  n₁ : t₁ ∉ ({b₁, t₂, t₃} : Finset α)
  n₂ : t₂ ∉ ({b₂, t₃, t₁} : Finset α)
  n₃ : t₃ ∉ ({b₃, t₁, t₂} : Finset α)

lemma m14aux28_mem₁ (a b c : α) : a ∈ ({a, b, c} : Finset α) := Finset.mem_insert_self _ _
lemma m14aux28_mem₂ (a b c : α) : b ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
lemma m14aux28_mem₃ (a b c : α) : c ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma m14aux28_sub {K : Finset (Finset α)} {A B C D E : Finset α} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) (hD : D ∈ K) (hE : E ∈ K) : ({A, B, C, D, E} : Finset (Finset α)) ⊆ K := by
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma m14aux28_vert {b₁ x x' b₂ y₁ y₂ s₁ s₂ y : α}
    (hy : y ∈ verts ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} :
      Finset (Finset α))) :
    y = b₁ ∨ y = x ∨ y = x' ∨ y = b₂ ∨ y = y₁ ∨ y = y₂ ∨ y = s₁ ∨ y = s₂ := by
  obtain ⟨f, hf, hyf⟩ := mem_verts_iff_exists.mp hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyf <;>
    rcases hyf with h | h | h <;> simp only [h, true_or, or_true]

lemma m14aux28_close {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α}
    (hKH : K ⊆ H) (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂})
    {e : Finset α} (he : e ∈ K) {y : α} (hye : y ∈ e)
    (hy : y = b₁ ∨ y = x ∨ y = x' ∨ y = b₂ ∨ y = y₁ ∨ y = y₂ ∨ y = s₁ ∨ y = s₂) :
    e = {b₁, x, x'} ∨ e = {b₂, y₁, y₂} ∨ e = {x, y₁, s₁} ∨ e = {x, y₂, s₂} ∨
      e = {x', s₁, s₂} := by
  have heH := hKH he
  rcases hy with h | h | h | h | h | h | h | h <;> rw [h] at hye
  · exact Or.inl (U₁ e he _ hg₁ hye (m14aux28_mem₁ _ _ _))
  · rcases eq_of_three_of_deg (le_of_eq dx) (hKH hg₁) (hKH hE₁) (hKH hE₂) (m14aux28_mem₂ _ _ _)
        (m14aux28_mem₁ _ _ _) (m14aux28_mem₁ _ _ _) n₁ n₂ n₃ heH hye with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases eq_of_two_of_deg (le_of_eq dx') (hKH hg₁) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₁ _ _ _) n₄ heH hye with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · exact Or.inr (Or.inl (U₂ e he _ hg₂ hye (m14aux28_mem₁ _ _ _)))
  · rcases eq_of_two_of_deg (le_of_eq dy₁) (hKH hg₂) (hKH hE₁) (m14aux28_mem₂ _ _ _)
        (m14aux28_mem₂ _ _ _) n₅ heH hye with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases eq_of_two_of_deg (le_of_eq dy₂) (hKH hg₂) (hKH hE₂) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₂ _ _ _) n₆ heH hye with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases eq_of_two_of_deg (le_of_eq ds₁) (hKH hE₁) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₂ _ _ _) n₇ heH hye with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rcases eq_of_two_of_deg (le_of_eq ds₂) (hKH hE₂) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₃ _ _ _) n₈ heH hye with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

lemma m14aux28_in₁ (A B C D E : Finset α) : A ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_self _ _
lemma m14aux28_in₂ (A B C D E : Finset α) : B ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
lemma m14aux28_in₃ (A B C D E : Finset α) : C ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
lemma m14aux28_in₄ (A B C D E : Finset α) : D ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _)))
lemma m14aux28_in₅ (A B C D E : Finset α) : E ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

lemma m14aux28_cl {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α} (hKH : K ⊆ H)
    (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂}) :
    ∀ e ∈ K, ¬ Disjoint e (verts ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α))) →
      e ∈ ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) := by
  intro e he hmeet
  obtain ⟨y, hye, hyV⟩ := Finset.not_disjoint_iff.mp hmeet
  rcases m14aux28_close hKH hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ he hye (m14aux28_vert hyV) with h | h | h | h | h <;>
    rw [h]
  · exact m14aux28_in₁ _ _ _ _ _
  · exact m14aux28_in₂ _ _ _ _ _
  · exact m14aux28_in₃ _ _ _ _ _
  · exact m14aux28_in₄ _ _ _ _ _
  · exact m14aux28_in₅ _ _ _ _ _

lemma m14aux28_main {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α} (hKH : K ⊆ H)
    (hne : ∀ e ∈ K, e.Nonempty) (hKc : ncomp K = 1)
    (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂}) :
    ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) = K :=
  eq_of_closed (m14aux28_sub hg₁ hg₂ hE₁ hE₂ hE₃) ⟨_, Finset.mem_insert_self _ _⟩ hne hKc
    (m14aux28_cl hKH hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈)

lemma three_le_deg {H : Finset (Finset α)} {v : α} {e₁ e₂ e₃ : Finset α} (h₁ : e₁ ∈ H)
    (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (hv₃ : v ∈ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : 3 ≤ deg H v := by
  have hsub : ({e₁, e₂, e₃} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
    · exact Finset.mem_filter.mpr ⟨h₃, hv₃⟩
  have h3 : ({e₁, e₂, e₃} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

lemma two_le_deg {H : Finset (Finset α)} {v : α} {e₁ e₂ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H)
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (h₁₂ : e₁ ≠ e₂) : 2 ≤ deg H v := by
  have hsub : ({e₁, e₂} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
  have h2 : ({e₁, e₂} : Finset (Finset α)).card = 2 := Finset.card_pair h₁₂
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

lemma Star3.deg_eq {H : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : deg H u = 3 := by
  have hE : H.filter (u ∈ ·) = {{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hue⟩
      exact hs.eq_of_mem e he hue
    · rintro (rfl | rfl | rfl)
      · exact ⟨hs.mem₁, by simp⟩
      · exact ⟨hs.mem₂, by simp⟩
      · exact ⟨hs.mem₃, by simp⟩
  unfold deg
  rw [hE]
  exact Finset.card_eq_three.mpr ⟨_, _, _, hs.ne₁₂, hs.ne₁₃, hs.ne₂₃, rfl⟩

lemma tri_eq_of_subset {e : Finset α} {a b c : α} (he : e.card = 3) (ha : a ∈ e) (hb : b ∈ e)
    (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α) = e := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · have h3 : ({a, b, c} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    omega

lemma TypeII.sub {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : K ∈ comps (del H {u}) ∧ K ⊆ H := by
  obtain ⟨-, hcs, -⟩ := h
  have hK : K ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  exact ⟨hK, comp_subset hK⟩

lemma TypeII.not_mem {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) :
    u ∉ verts K ∧ a₁ ∉ verts K ∧ a₂ ∉ verts K ∧ a₃ ∉ verts K ∧ (∀ e ∈ K, u ∉ e) := by
  obtain ⟨-, hcs, -⟩ := h
  obtain ⟨hd, -, hK, -⟩ := hcs.disj
  refine ⟨x_not_mem_verts_comp hK, Finset.disjoint_left.mp hd (by simp),
    Finset.disjoint_left.mp hd (by simp), Finset.disjoint_left.mp hd (by simp),
    fun e he => x_not_mem_of_mem_comp hK he⟩

lemma TypeII.swap12 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : TypeII H u a₂ b₂ a₁ b₁ a₃ b₃ K := by
  obtain ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁₂, i₁₃, i₂₃⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have hc : ({a₂, a₁, a₃} : Finset α) = {a₁, a₂, a₃} := Finset.insert_comm _ _ _
  have hb : ({b₂, b₁, b₃} : Finset α) = {b₁, b₂, b₃} := Finset.insert_comm _ _ _
  refine ⟨⟨m₂, m₁, m₃, Ne.symm n₁₂, n₂₃, n₁₃, ?_⟩, ?_, ?_, hb₂, hb₁, hb₃, Incomp.symm i₁₂, i₂₃, i₁₃⟩
  · intro e he hue
    rcases ho e he hue with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [hc]; exact hcs
  · rw [hb]; exact hB

lemma TypeII.swap23 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : TypeII H u a₁ b₁ a₃ b₃ a₂ b₂ K := by
  obtain ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁₂, i₁₃, i₂₃⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have hc : ({a₁, a₃, a₂} : Finset α) = {a₁, a₂, a₃} := tri_eq_of_perm (by intro v; tauto)
  have hb : ({b₁, b₃, b₂} : Finset α) = {b₁, b₂, b₃} := tri_eq_of_perm (by intro v; tauto)
  refine ⟨⟨m₁, m₃, m₂, n₁₃, n₁₂, Ne.symm n₂₃, ?_⟩, ?_, ?_, hb₁, hb₃, hb₂, i₁₃, i₁₂, Incomp.symm i₂₃⟩
  · intro e he hue
    rcases ho e he hue with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rw [hc]; exact hcs
  · rw [hb]; exact hB

lemma typeII_cap [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {v : α} (hv3 : deg H v = 3) (hadj2 : ∃ y ∈ nbrs H v, deg H y = 2) :
    ∃ c : Finset α, ∃ K₁ : Finset (Finset α), CapSplit H v c K₁ ∧
      (∀ e ∈ H, v ∈ e → ¬ Disjoint e c) ∧ ∀ y ∈ c, deg H y = 2 := by
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩ := lemma6_adj2 hH hnl hv3 hadj2
  obtain ⟨d₁, d₂, d₃⟩ := TypeII.deg_cap hH h
  obtain ⟨hs, hcs, -⟩ := h
  refine ⟨_, K, hcs, ?_, ?_⟩
  · intro e he hve
    rcases hs.eq_of_mem e he hve with rfl | rfl | rfl
    · exact Finset.not_disjoint_iff.mpr ⟨a₁, by simp, by simp⟩
    · exact Finset.not_disjoint_iff.mpr ⟨a₂, by simp, by simp⟩
    · exact Finset.not_disjoint_iff.mpr ⟨a₃, by simp, by simp⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h' | h' | h' <;> rw [h'] <;> assumption

lemma TypeII.deg_b [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : deg H b₁ = 2 := by
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  obtain ⟨da₁, -, -⟩ := TypeII.deg_cap hH h
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨-, ha₁K, ha₂K, ha₃K, huE⟩ := TypeII.not_mem h
  obtain ⟨hs, hcs, -, hb₁K, -⟩ := h
  obtain ⟨⟨hua₁, -, hua₂, -, hua₃, -⟩, ⟨ha₁b₁, -, -, -, -⟩, -⟩ := hs.distinct hL
  have hu3 : deg H u = 3 := hs.deg_eq
  obtain ⟨g, hgK, hb₁g⟩ := mem_verts_iff_exists.mp hb₁K
  have hge : 2 ≤ deg H b₁ := two_le_deg hs.mem₁ (hKH hgK) (by simp) hb₁g
    (ne_of_mem_not_mem (y := u) (by simp) (huE g hgK))
  have hle := lemma5 hH hneg b₁
  by_contra hne
  have h3 : deg H b₁ = 3 := by omega
  have hadj2_b₁ : ∃ y ∈ nbrs H b₁, deg H y = 2 :=
    ⟨a₁, mem_nbrs.mpr ⟨ha₁b₁, _, hs.mem₁, by simp, by simp⟩, da₁⟩
  obtain ⟨Γ, K₁, hcs₁, hmeet, hdeg2⟩ := typeII_cap hH hnl h3 hadj2_b₁
  obtain ⟨-, hb₁Γ, -, -⟩ := hcs₁.disj
  obtain ⟨y, hy, hyΓ⟩ := Finset.not_disjoint_iff.mp (hmeet _ hs.mem₁ (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h' | h' | h'
  · rw [h'] at hyΓ
    have := hdeg2 _ hyΓ
    omega
  · rw [h'] at hyΓ
    have hne₁ : ({u, a₁, b₁} : Finset α) ≠ {a₁, a₂, a₃} :=
      ne_of_mem_not_mem (y := u) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hua₁, hua₂, hua₃⟩)
    have hΓ : Γ = {a₁, a₂, a₃} := by
      rcases eq_of_two_of_deg (le_of_eq da₁) hs.mem₁ hcs.mem (by simp) (by simp) hne₁ hcs₁.mem hyΓ
        with h'' | h''
      · exact absurd (show b₁ ∈ Γ by rw [h'']; simp) hb₁Γ
      · exact h''
    obtain ⟨y', hy'g, hy'Γ⟩ := Finset.not_disjoint_iff.mp (hmeet g (hKH hgK) hb₁g)
    have hy'K : y' ∈ verts K := mem_verts_of_mem hgK hy'g
    rw [hΓ] at hy'Γ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'Γ
    rcases hy'Γ with h'' | h'' | h''
    · exact ha₁K (h'' ▸ hy'K)
    · exact ha₂K (h'' ▸ hy'K)
    · exact ha₃K (h'' ▸ hy'K)
  · rw [h'] at hyΓ
    exact hb₁Γ hyΓ

lemma TypeII.uniq₁ [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) :
    ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e' := by
  have d := TypeII.deg_b hH hnl h
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨-, -, -, -, huE⟩ := TypeII.not_mem h
  obtain ⟨hs, -⟩ := h
  intro e he e' he' hbe hbe'
  have hne : ({u, a₁, b₁} : Finset α) ≠ e := ne_of_mem_not_mem (y := u) (by simp) (huE e he)
  rcases eq_of_two_of_deg (le_of_eq d) hs.mem₁ (hKH he) (by simp) hbe hne (hKH he') hbe'
    with h' | h'
  · exact (huE e' he' (by rw [h']; simp)).elim
  · exact h'.symm

lemma nbr_deg2 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {v y : α} (hv3 : deg H v = 3) (hadj2 : ∃ w ∈ nbrs H v, deg H w = 2) (hy : y ∈ nbrs H v) :
    deg H y = 2 := by
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩ := lemma6_adj2 hH hnl hv3 hadj2
  have db₁ := TypeII.deg_b hH hnl h
  have db₂ := TypeII.deg_b hH hnl (TypeII.swap12 h)
  have db₃ := TypeII.deg_b hH hnl (TypeII.swap12 (TypeII.swap23 h))
  obtain ⟨d₁, d₂, d₃⟩ := TypeII.deg_cap hH h
  obtain ⟨hs, -⟩ := h
  rw [nbrs_eq_of_star3 hH.1.1 hs] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h' | h' | h' | h' | h' | h' <;> rw [h'] <;> assumption

lemma incomp_of_pendant {K : Finset (Finset α)} {b r : α} (hbr : b ≠ r)
    (h : ∀ e ∈ K, b ∈ e → r ∈ e) : Incomp K r b := by
  intro T hT hrb
  obtain ⟨hr, hb⟩ := hrb
  have htr : IsTransversal K (T.erase b) := by
    intro e he
    by_cases hbe : b ∈ e
    · exact ⟨r, Finset.mem_inter.mpr ⟨h e he hbe, Finset.mem_erase.mpr ⟨Ne.symm hbr, hr⟩⟩⟩
    · obtain ⟨y, hy⟩ := hT.1 e he
      obtain ⟨hye, hyT⟩ := Finset.mem_inter.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨hye, Finset.mem_erase.mpr ⟨fun h' => hbe (h' ▸ hye), hyT⟩⟩⟩
  have h1 := tau_le_card htr
  have h2 := Finset.card_erase_add_one hb
  have h3 := hT.2
  omega

lemma case8A [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g : Finset α} (hgK : g ∈ K) (hb₁g : b₁ ∈ g) (hb₂g : b₂ ∈ g) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH hnl h
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 h)
  have U₃ := TypeII.uniq₁ hH hnl (TypeII.swap12 (TypeII.swap23 h))
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨hs, hcs, hB, hb₁K, -, hb₃K, -, i₁₃, i₂₃⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  obtain ⟨r, hb₁r, hb₂r, rfl⟩ := exists_third hL (hKH hgK) hb₁g hb₂g hb₁b₂
  have hrK : r ∈ verts K := mem_verts_of_mem hgK (by simp)
  have hrb₃ : r ≠ b₃ := by
    rintro rfl
    exact hB (hKH hgK)
  obtain ⟨g₃, hg₃K, hb₃g₃⟩ := mem_verts_iff_exists.mp hb₃K
  have hphi : phi K ≤ 1 := (hcs.isLight hH hnl).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  by_cases hr : r ∈ g₃
  · have i₃r : Incomp K r b₃ := incomp_of_pendant (Ne.symm hrb₃) (fun e he hb₃e => by
      rw [U₃ e he g₃ hg₃K hb₃e hb₃g₃]
      exact hr)
    obtain ⟨T, hT, hb₃T⟩ := IsLight.exists_tauSet_mem hH (hcs.isLight hH hnl).1 (le_of_lt hm) hb₃K
    obtain ⟨y, hy⟩ := hT.1 _ hgK
    obtain ⟨hyg, hyT⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyg
    rcases hyg with h' | h' | h'
    · exact i₁₃ T hT ⟨h' ▸ hyT, hb₃T⟩
    · exact i₂₃ T hT ⟨h' ▸ hyT, hb₃T⟩
    · exact i₃r T hT ⟨h' ▸ hyT, hb₃T⟩
  · have i₁r : Incomp K b₁ r := Incomp.symm (incomp_of_pendant hb₁r (fun e he hb₁e => by
      rw [U₁ e he _ hgK hb₁e (by simp)]
      simp))
    refine del_gadget hH hcs.inK hcs.conn hm hphi (v := b₁) (t := b₂) (p := r) (q := b₃) hb₁K
      (mem_nbrs.mpr ⟨Ne.symm hb₁b₂, _, hgK, by simp, by simp⟩) ?_ hrK hb₃K hrb₃ (Ne.symm hb₁r)
      (Ne.symm hb₁b₃) (Ne.symm hb₂r) (Ne.symm hb₂b₃) ?_ i₁r i₁₃
    · intro e he hb₂e
      rw [U₂ e he _ hgK hb₂e (by simp)]
      simp
    · rintro e he ⟨hre, hb₃e⟩
      exact hr (by rw [← U₃ e he g₃ hg₃K hb₃e hb₃g₃]; exact hre)

lemma case8star [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : g₁ ≠ g₂) (h₁₃ : g₁ ≠ g₃) (h₂₃ : g₂ ≠ g₃) {x₀ : α}
    (hx₁ : x₀ ∈ g₁) (hx₂ : x₀ ∈ g₂) (hx₃ : x₀ ∈ g₃) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH hnl h
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 h)
  have U₃ := TypeII.uniq₁ hH hnl (TypeII.swap12 (TypeII.swap23 h))
  obtain ⟨hs, hcs, -, -, hb₂K, hb₃K, -⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  have hxb₁ : x₀ ≠ b₁ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ (h' ▸ hx₂))
  have hxb₂ : x₀ ≠ b₂ := fun h' => h₁₂ (U₂ _ hg₁ _ hg₂ (h' ▸ hx₁) hb₂)
  have hxb₃ : x₀ ≠ b₃ := fun h' => h₁₃ (U₃ _ hg₁ _ hg₃ (h' ▸ hx₁) hb₃)
  have hxK : x₀ ∈ verts K := mem_verts_of_mem hg₁ hx₁
  have hphi : phi K ≤ 1 := (hcs.isLight hH hnl).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  have i₂ : Incomp K x₀ b₂ := incomp_of_pendant (Ne.symm hxb₂) (fun e he hb₂e => by
    rw [U₂ e he g₂ hg₂ hb₂e hb₂]
    exact hx₂)
  have i₃ : Incomp K x₀ b₃ := incomp_of_pendant (Ne.symm hxb₃) (fun e he hb₃e => by
    rw [U₃ e he g₃ hg₃ hb₃e hb₃]
    exact hx₃)
  refine del_gadget hH hcs.inK hcs.conn hm hphi (v := x₀) (t := b₁) (p := b₂) (q := b₃) hxK
    (mem_nbrs.mpr ⟨Ne.symm hxb₁, g₁, hg₁, hx₁, hb₁⟩) ?_ hb₂K hb₃K hb₂b₃ (Ne.symm hxb₂)
    (Ne.symm hxb₃) (Ne.symm hb₁b₂) (Ne.symm hb₁b₃) ?_ i₂ i₃
  · intro e he hb₁e
    rw [U₁ e he g₁ hg₁ hb₁e hb₁]
    exact hx₁
  · rintro e he ⟨hb₂e, hb₃e⟩
    exact h₂₃ ((U₂ e he g₂ hg₂ hb₂e hb₂).symm.trans (U₃ e he g₃ hg₃ hb₃e hb₃))

lemma TriCfg.rot {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α}
    (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) : TriCfg H K u a₂ b₂ a₃ b₃ a₁ b₁ t₂ t₃ t₁ :=
  ⟨TypeII.swap23 (TypeII.swap12 c.ty), c.g₂, c.g₃, c.g₁, c.n₂, c.n₃, c.n₁⟩

lemma tri_close [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) :
    ∀ e ∈ K, t₁ ∈ e → e = {b₂, t₃, t₁} ∨ e = {b₃, t₁, t₂} := by
  obtain ⟨hty, hg₁, hg₂, hg₃, hn₁, hn₂, -⟩ := c
  have hL := hH.1.1
  have db₂ : deg H b₂ = 2 := TypeII.deg_b hH hnl (TypeII.swap12 hty)
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨huK, ha₁K, ha₂K, ha₃K, -⟩ := TypeII.not_mem hty
  obtain ⟨hs, -⟩ := hty
  obtain ⟨-, -, -, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  have ht₁K : t₁ ∈ verts K := mem_verts_of_mem hg₂ (by simp)
  obtain ⟨-, hb₂t₁, -⟩ := triple_ne hL (hKH hg₂)
  obtain ⟨hb₃t₁, -, -⟩ := triple_ne hL (hKH hg₃)
  have m₄ := hn₁
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₁ hn₂
  have nu : t₁ ≠ u := fun h' => huK (h' ▸ ht₁K)
  have na₁ : t₁ ≠ a₁ := fun h' => ha₁K (h' ▸ ht₁K)
  have na₂ : t₁ ≠ a₂ := fun h' => ha₂K (h' ▸ ht₁K)
  have na₃ : t₁ ≠ a₃ := fun h' => ha₃K (h' ▸ ht₁K)
  have m₁ : t₁ ∉ ({u, a₁, b₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₁, hn₁.1⟩
  have m₂ : t₁ ∉ ({u, a₂, b₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₂, Ne.symm hb₂t₁⟩
  have m₃ : t₁ ∉ ({u, a₃, b₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₃, Ne.symm hb₃t₁⟩
  have Rb₂u := reach_del hs.mem₂ m₂ (y := b₂) (y' := u) (by simp) (by simp)
  have Rub₁ := reach_del hs.mem₁ m₁ (y := u) (y' := b₁) (by simp) (by simp)
  have Rub₃ := reach_del hs.mem₃ m₃ (y := u) (y' := b₃) (by simp) (by simp)
  have Rb₁t₃ := reach_del (hKH hg₁) m₄ (y := b₁) (y' := t₃) (by simp) (by simp)
  have Rb₁t₂ := reach_del (hKH hg₁) m₄ (y := b₁) (y' := t₂) (by simp) (by simp)
  have he : ({t₁, b₂, t₃} : Finset α) ∈ H := mem_of_perm (hKH hg₂) (by intro v; tauto)
  have he' : ({t₁, b₃, t₂} : Finset α) ∈ H := mem_of_perm (hKH hg₃) (by intro v; tauto)
  have hne : ({t₁, b₂, t₃} : Finset α) ≠ {t₁, b₃, t₂} := ne_of_mem_not_mem (y := b₂) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₂t₁, hb₂b₃, Ne.symm hn₂.1⟩)
  have hadj2_t₁ : ∃ y ∈ nbrs H t₁, deg H y = 2 :=
    ⟨b₂, mem_nbrs.mpr ⟨hb₂t₁, _, hKH hg₂, by simp, by simp⟩, db₂⟩
  intro e he₀ ht₁e
  rcases only_two_edges hH hnl hadj2_t₁ he he' hne ((Rb₂u.trans Rub₁).trans Rb₁t₃)
      (Rb₂u.trans Rub₃) ((Rb₂u.trans Rub₁).trans Rb₁t₂) (hKH he₀) ht₁e with h' | h'
  · left
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)
  · right
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)

lemma tri_eq [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) :
    ({{t₃, b₁, t₂}, {t₃, b₂, t₁}, {b₃, t₂, t₁}} : Finset (Finset α)) = K := by
  have C₁ := tri_close hH hnl c
  have C₂ := tri_close hH hnl c.rot
  have C₃ := tri_close hH hnl c.rot.rot
  have U₁ := TypeII.uniq₁ hH hnl c.ty
  have U₂ := TypeII.uniq₁ hH hnl c.rot.ty
  have U₃ := TypeII.uniq₁ hH hnl c.rot.rot.ty
  obtain ⟨hty, hg₁, hg₂, hg₃, -, -, -⟩ := c
  obtain ⟨-, hcs, -⟩ := hty
  have q₁ : ({t₃, b₁, t₂} : Finset α) = {b₁, t₂, t₃} :=
    tri_eq_of_perm (fun _ => or_comm.trans or_assoc)
  have q₂ : ({t₃, b₂, t₁} : Finset α) = {b₂, t₃, t₁} :=
    tri_eq_of_perm (fun _ => or_left_comm)
  have q₃ : ({b₃, t₂, t₁} : Finset α) = {b₃, t₁, t₂} :=
    tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
  rw [q₁, q₂, q₃]
  refine eq_of_closed (E := K)
    (F := ({{b₁, t₂, t₃}, {b₂, t₃, t₁}, {b₃, t₁, t₂}} : Finset (Finset α)))
    ?_ ⟨_, Finset.mem_insert_self _ _⟩ (InK.edges_nonempty hcs.inK) hcs.conn ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro e he hmeet
    obtain ⟨y, hye, hyV⟩ := Finset.not_disjoint_iff.mp hmeet
    obtain ⟨f, hf, hyf⟩ := mem_verts_iff_exists.mp hyV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    have hy : y = b₁ ∨ y = b₂ ∨ y = b₃ ∨ y = t₁ ∨ y = t₂ ∨ y = t₃ := by
      rcases hf with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyf <;>
        rcases hyf with h | h | h <;> simp [h]
    have key : e = {b₁, t₂, t₃} ∨ e = {b₂, t₃, t₁} ∨ e = {b₃, t₁, t₂} := by
      rcases hy with h' | h' | h' | h' | h' | h' <;> rw [h'] at hye
      · exact Or.inl (U₁ e he _ hg₁ hye (by simp))
      · exact Or.inr (Or.inl (U₂ e he _ hg₂ hye (by simp)))
      · exact Or.inr (Or.inr (U₃ e he _ hg₃ hye (by simp)))
      · rcases C₁ e he hye with h'' | h''
        · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h'')
      · rcases C₂ e he hye with h'' | h''
        · exact Or.inr (Or.inr h'')
        · exact Or.inl h''
      · rcases C₃ e he hye with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inl h'')
    simpa only [Finset.mem_insert, Finset.mem_singleton] using key

lemma case8tri [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) : False := by
  have heq := tri_eq hH hnl c
  obtain ⟨hty, hg₁, hg₂, hg₃, hn₁, hn₂, hn₃⟩ := c
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨hs, hcs, -⟩ := hty
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  obtain ⟨hb₁t₂, hb₁t₃, -⟩ := triple_ne hL (hKH hg₁)
  obtain ⟨hb₂t₃, hb₂t₁, -⟩ := triple_ne hL (hKH hg₂)
  obtain ⟨hb₃t₁, hb₃t₂, ht₁t₂⟩ := triple_ne hL (hKH hg₃)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₁ hn₂ hn₃
  have h2 := two_le_phi_tri hn₃.1 (Ne.symm hb₁t₃) (Ne.symm hb₂t₃) hn₃.2.2 hn₃.2.1
    (Ne.symm hb₁b₃) (Ne.symm hb₂b₃) hb₃t₂ hb₃t₁ hb₁b₂ hb₁t₂ (Ne.symm hn₁.1) (Ne.symm hn₂.1)
    hb₂t₁ (Ne.symm ht₁t₂)
  rw [heq] at h2
  have := (hcs.isLight hH hnl).2
  omega

lemma join_isL3' {K : Finset (Finset α)} (hK : IsL3 K) {p q r s w : α} (hw : ∀ e ∈ K, w ∉ e)
    (hpq : p ≠ q) (hrs : r ≠ s) (hpw : p ≠ w) (hqw : q ≠ w) (hrw : r ≠ w) (hsw : s ≠ w)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hpqK : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e)) (hrsK : ∀ e ∈ K, ¬ (r ∈ e ∧ s ∈ e)) :
    IsL3 (insert {r, s, w} (insert {p, q, w} K)) := by
  have hcard₁ : ({p, q, w} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, w, hpq, hpw, hqw, rfl⟩
  have hcard₂ : ({r, s, w} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨r, s, w, hrs, hrw, hsw, rfl⟩
  have L1 : IsL3 (insert {p, q, w} K) := by
    apply IsL3_insert hK hcard₁
    intro e he
    have hwe := hw e he
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hpqK e he) ⟨hae, hbe⟩).elim
      | exact ((hpqK e he) ⟨hbe, hae⟩).elim
  apply IsL3_insert L1 hcard₂
  intro e he
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases Finset.mem_insert.mp he with rfl | he
  · have key : ∀ y ∈ ({p, q, w} : Finset α) ∩ {r, s, w}, y = w := by
      intro y hy
      obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hleft hright
      rcases hleft with hp | hq | hww
      · rcases hright with hr | hs | hww
        · exact (hpr (hp.symm.trans hr)).elim
        · exact (hps (hp.symm.trans hs)).elim
        · exact hww
      · rcases hright with hr | hs | hww
        · exact (hqr (hq.symm.trans hr)).elim
        · exact (hqs (hq.symm.trans hs)).elim
        · exact hww
      · exact hww
    exact (key a ha).trans (key b hb).symm
  · have hwe := hw e he
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hrsK e he) ⟨hae, hbe⟩).elim
      | exact ((hrsK e he) ⟨hbe, hae⟩).elim

lemma ident_tau {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {b₁ b₂ p q r s : α}
    (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q}) (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s})
    (hI : Incomp K b₁ b₂) : tau K ≤ tau (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
  have hnK₀ : ∀ e ∈ del K {b₁, b₂}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have hn := all_edges_nonempty_insert (f := ({r, s, b₁} : Finset α)) ⟨b₁, by simp⟩
    (all_edges_nonempty_insert (f := ({p, q, b₁} : Finset α)) ⟨b₁, by simp⟩ hnK₀)
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  have hcard : T.card = tau (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := hT.2
  have hsplit : ∀ e ∈ K, e ∈ del K {b₁, b₂} ∨ e = {b₁, p, q} ∨ e = {b₂, r, s} := by
    intro e he
    by_cases h₁ : b₁ ∈ e
    · exact Or.inr (Or.inl (hP₁ e he h₁))
    by_cases h₂ : b₂ ∈ e
    · exact Or.inr (Or.inr (hP₂ e he h₂))
    left
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [Finset.disjoint_right]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  have hT₀ : ∀ e ∈ del K {b₁, b₂}, (e ∩ T).Nonempty := fun e he =>
    hT.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  have hTpq : (({p, q, b₁} : Finset α) ∩ T).Nonempty :=
    hT.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hTrs : (({r, s, b₁} : Finset α) ∩ T).Nonempty := hT.1 _ (Finset.mem_insert_self _ _)
  by_cases hb₁T : b₁ ∈ T
  · have htr : IsTransversal K (insert b₂ T) := by
      intro e he
      rcases hsplit e he with h | rfl | rfl
      · obtain ⟨y, hy⟩ := hT₀ e h
        exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
      · exact ⟨b₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem hb₁T⟩⟩
      · exact ⟨b₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_insert_le b₂ T
    by_contra hlt
    have hτ : IsTauSet K (insert b₂ T) := ⟨htr, by omega⟩
    exact hI _ hτ ⟨Finset.mem_insert_of_mem hb₁T, Finset.mem_insert_self _ _⟩
  · have htr : IsTransversal K T := by
      intro e he
      rcases hsplit e he with h | rfl | rfl
      · exact hT₀ e h
      · obtain ⟨y, hy⟩ := hTpq
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h' | h' | h'
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact absurd (h' ▸ hy2) hb₁T
      · obtain ⟨y, hy⟩ := hTrs
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h' | h' | h'
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact absurd (h' ▸ hy2) hb₁T
    have h1 := tau_le_card htr
    omega

lemma ident_verts {K : Finset (Finset α)} (hK : IsL3 K) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) :
    (verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).card + 1 ≤
      (verts K).card := by
  obtain ⟨hb₂r, hb₂s, -⟩ := triple_ne hK hg₂
  have hd : ∀ y ∈ ({b₁, p, q} : Finset α), y ≠ b₂ := fun y hy h' =>
    Finset.disjoint_left.mp hdisj hy (by rw [h']; simp)
  have hsub : verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) ⊆
      (verts K).erase b₂ := by
    rw [verts_insert, verts_insert]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h' | h' | h' <;> rw [h']
      · exact Finset.mem_erase.mpr ⟨Ne.symm hb₂r, mem_verts_of_mem hg₂ (by simp)⟩
      · exact Finset.mem_erase.mpr ⟨Ne.symm hb₂s, mem_verts_of_mem hg₂ (by simp)⟩
      · exact Finset.mem_erase.mpr ⟨hd _ (by simp), mem_verts_of_mem hg₁ (by simp)⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · have hy' : y ∈ ({b₁, p, q} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h <;> simp [h]
      exact Finset.mem_erase.mpr ⟨hd y hy', mem_verts_of_mem hg₁ hy'⟩
    · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
      obtain ⟨heK, hed⟩ := Finset.mem_filter.mp he
      refine Finset.mem_erase.mpr ⟨?_, mem_verts_of_mem heK hye⟩
      intro h'
      exact Finset.disjoint_left.mp hed hye (by rw [h']; simp)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one (mem_verts_of_mem hg₂ (by simp) : b₂ ∈ verts K)
  omega

lemma ident_card {K : Finset (Finset α)} {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) :
    (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))).card ≤ K.card := by
  have hsub : del K {b₁, b₂} ⊆ (K.erase {b₁, p, q}).erase {b₂, r, s} := by
    intro e he
    obtain ⟨heK, hd⟩ := Finset.mem_filter.mp he
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heK⟩⟩
    · rintro rfl
      exact Finset.disjoint_left.mp hd (by simp : b₂ ∈ ({b₂, r, s} : Finset α)) (by simp)
    · rintro rfl
      exact Finset.disjoint_left.mp hd (by simp : b₁ ∈ ({b₁, p, q} : Finset α)) (by simp)
  have hne : ({b₁, p, q} : Finset α) ≠ {b₂, r, s} :=
    ne_of_mem_not_mem (y := b₁) (by simp) (Finset.disjoint_left.mp hdisj (by simp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hne, hg₂⟩)
  have h3 := Finset.card_erase_add_one hg₁
  have h4 := Finset.card_insert_le ({r, s, b₁} : Finset α) (insert {p, q, b₁} (del K {b₁, b₂}))
  have h5 := Finset.card_insert_le ({p, q, b₁} : Finset α) (del K {b₁, b₂})
  omega

lemma ident_ncomp {K : Finset (Finset α)} (hKc : ncomp K = 1) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q})
    (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s}) :
    ncomp (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) = 1 := by
  have hR₁ : ∀ y ∈ ({r, s, b₁} : Finset α),
      (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable b₁ y :=
    fun y hy => reachable_of_mem_edge (Finset.mem_insert_self _ _) (by simp) hy
  have hR₂ : ∀ y ∈ ({p, q, b₁} : Finset α),
      (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable b₁ y :=
    fun y hy => reachable_of_mem_edge (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by simp) hy
  have hb₁ : b₁ ∈ verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
    rw [verts_insert]
    exact Finset.mem_union_left _ (by simp)
  apply ncomp_eq_one_of_reachable hb₁
  intro v hv
  rw [verts_insert, verts_insert] at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hR₁ v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hR₂ v hv
  have hsep : ∀ g ∈ K, ∀ y ∈ g, y ∈ verts (del K {b₁, b₂}) →
      y ∉ ({p, q, r, s} : Finset α) → g ∈ del K {b₁, b₂} := by
    intro g hg y hyg hyD hyS
    obtain ⟨e', he', hye'⟩ := mem_verts_iff_exists.mp hyD
    have hd := (Finset.mem_filter.mp he').2
    have hyb₁ : y ≠ b₁ := fun h' => Finset.disjoint_left.mp hd hye' (by rw [h']; simp)
    have hyb₂ : y ≠ b₂ := fun h' => Finset.disjoint_left.mp hd hye' (by rw [h']; simp)
    by_cases h₁ : b₁ ∈ g
    · rw [hP₁ g hg h₁] at hyg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyg hyS
      rcases hyg with h | h | h
      · exact absurd h hyb₁
      · exact absurd (Or.inl h) hyS
      · exact absurd (Or.inr (Or.inl h)) hyS
    by_cases h₂ : b₂ ∈ g
    · rw [hP₂ g hg h₂] at hyg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyg hyS
      rcases hyg with h | h | h
      · exact absurd h hyb₂
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hyS
      · exact absurd (Or.inr (Or.inr (Or.inr h))) hyS
    refine Finset.mem_filter.mpr ⟨hg, ?_⟩
    rw [Finset.disjoint_right]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h₁
    · exact h₂
  have hsub₀ : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hvK : v ∈ verts K := verts_mono hsub₀ hv
  obtain ⟨z, hz, -, hvz⟩ := exists_reach_of_sep hsep hv
    (show p ∈ ({p, q, r, s} : Finset α) by simp)
    (reachable_of_ncomp_one hKc hvK (mem_verts_of_mem hg₁ (by simp)))
  have hzb : (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable
      b₁ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h' | h' | h' | h' <;> rw [h']
    · exact hR₂ _ (by simp)
    · exact hR₂ _ (by simp)
    · exact hR₁ _ (by simp)
    · exact hR₁ _ (by simp)
  have hvz' : (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable
      v z := reachable_insert_of_reachable (reachable_insert_of_reachable hvz)
  exact hzb.trans hvz'.symm

lemma ident_not_F7Free {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InK K)
    (hKc : ncomp K = 1) (hm : K.card < H.card) (hphi : phi K ≤ 1) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q}) (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s})
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) (hI : Incomp K b₁ b₂) :
    ¬ F7Free (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
  intro hfree
  have hL := hK.1
  obtain ⟨hb₁p, hb₁q, hpq⟩ := triple_ne hL hg₁
  obtain ⟨-, -, hrs⟩ := triple_ne hL hg₂
  have d₁ := Finset.disjoint_left.mp hdisj (show b₁ ∈ ({b₁, p, q} : Finset α) by simp)
  have d₂ := Finset.disjoint_left.mp hdisj (show p ∈ ({b₁, p, q} : Finset α) by simp)
  have d₃ := Finset.disjoint_left.mp hdisj (show q ∈ ({b₁, p, q} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at d₁ d₂ d₃
  have hsub₀ : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hK₀ : InK (del K {b₁, b₂}) := InK.mono hK hsub₀
  have hw : ∀ e ∈ del K {b₁, b₂}, b₁ ∉ e := fun e he hb =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hb (by simp)
  have hw₂ : ∀ e ∈ del K {b₁, b₂}, b₂ ∉ e := fun e he hb =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hb (by simp)
  have hpqK : ∀ e ∈ del K {b₁, b₂}, ¬ (p ∈ e ∧ q ∈ e) := by
    rintro e he ⟨hpe, hqe⟩
    have h' := eq_of_two_common hL (hsub₀ he) hg₁ hpq hpe hqe (by simp) (by simp)
    exact hw e he (by rw [h']; simp)
  have hrsK : ∀ e ∈ del K {b₁, b₂}, ¬ (r ∈ e ∧ s ∈ e) := by
    rintro e he ⟨hre, hse⟩
    have h' := eq_of_two_common hL (hsub₀ he) hg₂ hrs hre hse (by simp) (by simp)
    exact hw₂ e he (by rw [h']; simp)
  have hL' := join_isL3' hK₀.1 hw hpq hrs (Ne.symm hb₁p) (Ne.symm hb₁q) (Ne.symm d₁.2.1)
    (Ne.symm d₁.2.2) d₂.2.1 d₂.2.2 d₃.2.1 d₃.2.2 hpqK hrsK
  have hb₁D : b₁ ∉ verts (del K {b₁, b₂}) := by
    intro h
    obtain ⟨e, he, hbe⟩ := mem_verts_iff_exists.mp h
    exact hw e he hbe
  have hR₁ : No3Reg (insert {p, q, b₁} (del K {b₁, b₂})) :=
    No3Reg_insert_of_fresh hK₀.2.2 (by simp) hb₁D
  have hR' : No3Reg (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
    apply No3Reg_insert_of_deg_lt_three hR₁ (w := b₁) (by simp)
    have hsub_deg : (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))).filter (b₁ ∈ ·) ⊆
        {{r, s, b₁}, {p, q, b₁}} := by
      intro e he
      obtain ⟨heI, hb₁e⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_insert.mp heI with rfl | heI
      · simp
      rcases Finset.mem_insert.mp heI with rfl | he0
      · simp
      exact (hw e he0 hb₁e).elim
    have hle2 : deg (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) b₁ ≤ 2 :=
      (Finset.card_le_card hsub_deg).trans Finset.card_le_two
    omega
  have ht := ident_tau (InK.edges_nonempty hK) hP₁ hP₂ hI
  have hn := ident_verts hL hg₁ hg₂ hdisj
  have hc := ident_ncomp hKc hg₁ hP₁ hP₂
  have hcard := ident_card hg₁ hg₂ hdisj
  have h0 := hH.phi_nonneg_lt ⟨hL', hfree, hR'⟩ (by omega)
  unfold phi at h0 hphi
  rw [hc] at h0
  rw [hKc] at hphi
  push_cast at h0 hphi
  omega

lemma IdentCfg.edges_ne {H K : Finset (Finset α)} (hL : IsL3 H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁} ∧ ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂} ∧
      ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂} ∧ ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂} ∧
      ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁} ∧ ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂} ∧
      ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂} ∧ ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂} := by
  obtain ⟨hty, hg₁, hg₂, -, -, -, hdisj, hs₁₁, hs₁₂, hs₂₁, hs₂₂, -, -, -⟩ := c
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨hb₁x, hb₁x', hxx'⟩ := triple_ne hL (hKH hg₁)
  obtain ⟨hb₂y₁, hb₂y₂, hy₁y₂⟩ := triple_ne hL (hKH hg₂)
  have dx := Finset.disjoint_left.mp hdisj (show x ∈ ({b₁, x, x'} : Finset α) by simp)
  have db₁ := Finset.disjoint_left.mp hdisj (show b₁ ∈ ({b₁, x, x'} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dx db₁ hs₁₁ hs₁₂ hs₂₁ hs₂₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x, db₁.2.1, Ne.symm hs₁₁.1⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x, db₁.2.2, Ne.symm hs₂₁.1⟩
  · refine ne_of_mem_not_mem (y := y₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.2.1, hy₁y₂, Ne.symm hs₂₂.2.1⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x', Ne.symm hs₁₁.1, Ne.symm hs₂₁.1⟩
  · refine ne_of_mem_not_mem (y := b₂) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.1, hb₂y₁, Ne.symm hs₁₂.1⟩
  · refine ne_of_mem_not_mem (y := b₂) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.1, hb₂y₂, Ne.symm hs₂₂.1⟩
  · refine ne_of_mem_not_mem (y := x) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxx', Ne.symm hs₁₁.2.1, Ne.symm hs₂₁.2.1⟩
  · refine ne_of_mem_not_mem (y := x) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxx', Ne.symm hs₁₁.2.1, Ne.symm hs₂₁.2.1⟩

lemma ident_deg [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    deg H x = 3 ∧ deg H x' = 2 ∧ deg H y₁ = 2 ∧ deg H y₂ = 2 ∧ deg H s₁ = 2 ∧ deg H s₂ = 2 := by
  have hneg := hH.typeA_of_no_leaf hnl
  have hL := hH.1.1
  obtain ⟨n₁, n₂, n₃, -⟩ := c.edges_ne hL
  obtain ⟨hty, hg₁, -, hE₁, hE₂, -, hdisj, hs₁₁, -, hs₂₁, -, -, -, -⟩ := c
  have db₁ : deg H b₁ = 2 := TypeII.deg_b hH hnl hty
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨hb₁x, -, hxx'⟩ := triple_ne hL (hKH hg₁)
  have dx := Finset.disjoint_left.mp hdisj (show x ∈ ({b₁, x, x'} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dx hs₁₁ hs₂₁
  have hx3 : deg H x = 3 := le_antisymm (lemma5 hH hneg x)
    (three_le_deg (hKH hg₁) (hKH hE₁) (hKH hE₂) (by simp) (by simp) (by simp) n₁ n₂ n₃)
  have hadj2_x : ∃ w ∈ nbrs H x, deg H w = 2 :=
    ⟨b₁, mem_nbrs.mpr ⟨hb₁x, _, hKH hg₁, by simp, by simp⟩, db₁⟩
  refine ⟨hx3, ?_, ?_, ?_, ?_, ?_⟩
  · exact nbr_deg2 hH hnl hx3 hadj2_x (mem_nbrs.mpr ⟨Ne.symm hxx', _, hKH hg₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hnl hx3 hadj2_x (mem_nbrs.mpr ⟨Ne.symm dx.2.1, _, hKH hE₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hnl hx3 hadj2_x (mem_nbrs.mpr ⟨Ne.symm dx.2.2, _, hKH hE₂, by simp, by simp⟩)
  · exact nbr_deg2 hH hnl hx3 hadj2_x (mem_nbrs.mpr ⟨hs₁₁.2.1, _, hKH hE₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hnl hx3 hadj2_x (mem_nbrs.mpr ⟨hs₂₁.2.1, _, hKH hE₂, by simp, by simp⟩)

lemma ident_eq [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) = K := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := c.edges_ne hH.1.1
  obtain ⟨dx, dx', dy₁, dy₂, ds₁, ds₂⟩ := ident_deg hH hnl c
  have U₁ := TypeII.uniq₁ hH hnl c.ty
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 c.ty)
  obtain ⟨hty, hg₁, hg₂, hE₁, hE₂, hE₃, -, -, -, -, -, -, -, -⟩ := c
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨-, hcs, -⟩ := hty
  exact m14aux28_main hKH (InK.edges_nonempty hcs.inK) hcs.conn hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈

lemma ident_final [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) : False := by
  have heq := ident_eq hH hnl c
  obtain ⟨-, -, -, -, -, -, n₇, n₈⟩ := c.edges_ne hH.1.1
  have U₃ := TypeII.uniq₁ hH hnl (TypeII.swap12 (TypeII.swap23 c.ty))
  obtain ⟨hty, -, -, hE₁, hE₂, hE₃, -, -, -, -, -, -, hb₃₁, hb₃₂⟩ := c
  obtain ⟨-, -, -, -, -, hb₃K, -⟩ := hty
  rw [← heq] at hb₃K
  obtain ⟨f, hf, hb₃f⟩ := mem_verts_iff_exists.mp hb₃K
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₃₁ hb₃₂
  have hS₁ (hs : b₃ = s₁) : False :=
    n₇ (U₃ _ hE₁ _ hE₃ (by rw [hs]; simp) (by rw [hs]; simp))
  have hS₂ (hs : b₃ = s₂) : False :=
    n₈ (U₃ _ hE₂ _ hE₃ (by rw [hs]; simp) (by rw [hs]; simp))
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₃f
  · rcases hb₃f with h | h | h
    · exact hb₃₁.1 h
    · exact hb₃₁.2.1 h
    · exact hb₃₁.2.2 h
  · rcases hb₃f with h | h | h
    · exact hb₃₂.1 h
    · exact hb₃₂.2.1 h
    · exact hb₃₂.2.2 h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.1 h
    · exact hb₃₂.2.1 h
    · exact hS₁ h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.1 h
    · exact hb₃₂.2.2 h
    · exact hS₂ h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.2 h
    · exact hS₁ h
    · exact hS₂ h

lemma case8disj [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {p q r s : α} (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s})
    (hb₃₁ : b₃ ∉ ({b₁, p, q} : Finset α)) (hb₃₂ : b₃ ∉ ({b₂, r, s} : Finset α)) : False := by
  have U₁ := TypeII.uniq₁ hH hnl h
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 h)
  have h' := h
  obtain ⟨-, hcs, -, -, -, -, i₁₂, -, -⟩ := h'
  have hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q} := fun e he hb => U₁ e he _ hg₁ hb (by simp)
  have hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s} := fun e he hb => U₂ e he _ hg₂ hb (by simp)
  have hphi : phi K ≤ 1 := (hcs.isLight hH hnl).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  have hnot := ident_not_F7Free hH hcs.inK hcs.conn hm hphi hg₁ hg₂ hP₁ hP₂ hdisj i₁₂
  have hsub : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hF₀ : F7Free (del K {b₁, b₂}) := (InK.mono hcs.inK hsub).2.1
  have hw : b₁ ∉ verts (del K {b₁, b₂}) := by
    intro hb
    obtain ⟨e, he, hbe⟩ := mem_verts_iff_exists.mp hb
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hbe (by simp)
  have hw₂ : b₂ ∉ verts (del K {b₁, b₂}) := by
    intro hb
    obtain ⟨e, he, hbe⟩ := mem_verts_iff_exists.mp hb
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hbe (by simp)
  rcases gadget_cases hF₀ hw hnot with
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ |
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩
  · have hs₁ : s₁ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hA (by simp)
    have hs₂ : s₂ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hB (by simp)
    have hxe : ({b₂, x, x'} : Finset α) = {b₂, r, s} := by
      rcases hxx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
    have k₁ : ({b₂, x, x'} : Finset α) ∈ K := by rw [hxe]; exact hg₂
    have k₂ : Disjoint ({b₂, x, x'} : Finset α) {b₁, p, q} := by rw [hxe]; exact hdisj.symm
    have k₃ : s₁ ∉ ({b₂, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₁), n₆, n₇⟩
    have k₄ : s₁ ∉ ({b₁, p, q} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₁), n₁, n₂⟩
    have k₅ : s₂ ∉ ({b₂, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₂), n₈, n₉⟩
    have k₆ : s₂ ∉ ({b₁, p, q} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₂), n₃, n₄⟩
    have k₇ : b₃ ∉ ({b₂, x, x'} : Finset α) := by rw [hxe]; exact hb₃₂
    have c : IdentCfg H K u a₂ b₂ a₁ b₁ a₃ b₃ x x' p q s₁ s₂ :=
      ⟨TypeII.swap12 h, k₁, hg₁, hsub hA, hsub hB, hsub hC, k₂, k₃, k₄, k₅, k₆, n₅, k₇, hb₃₁⟩
    exact ident_final hH hnl c
  · have hs₁ : s₁ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hA (by simp)
    have hs₂ : s₂ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hB (by simp)
    have hxe : ({b₁, x, x'} : Finset α) = {b₁, p, q} := by
      rcases hxx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
    have k₁ : ({b₁, x, x'} : Finset α) ∈ K := by rw [hxe]; exact hg₁
    have k₂ : Disjoint ({b₁, x, x'} : Finset α) {b₂, r, s} := by rw [hxe]; exact hdisj
    have k₃ : s₁ ∉ ({b₁, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₁), n₁, n₂⟩
    have k₄ : s₁ ∉ ({b₂, r, s} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₁), n₆, n₇⟩
    have k₅ : s₂ ∉ ({b₁, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₂), n₃, n₄⟩
    have k₆ : s₂ ∉ ({b₂, r, s} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₂), n₈, n₉⟩
    have k₇ : b₃ ∉ ({b₁, x, x'} : Finset α) := by rw [hxe]; exact hb₃₁
    have c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' r s s₁ s₂ :=
      ⟨h, k₁, hg₂, hsub hA, hsub hB, hsub hC, k₂, k₃, k₄, k₅, k₆, n₅, k₇, hb₃₂⟩
    exact ident_final hH hnl c

lemma case8B_meet [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : b₂ ∉ g₁) (h₁₃ : b₃ ∉ g₁) (h₂₃ : b₃ ∉ g₂)
    {t₁ t₂ t₃ : α} (ht₃ : t₃ ∈ g₁ ∧ t₃ ∈ g₂) (ht₂ : t₂ ∈ g₁ ∧ t₂ ∈ g₃)
    (ht₁ : t₁ ∈ g₂ ∧ t₁ ∈ g₃) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH hnl h
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 h)
  obtain ⟨-, hKH⟩ := TypeII.sub h
  have hb₁₂ : b₁ ∉ g₂ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ h' ▸ hb₂)
  have hb₁₃ : b₁ ∉ g₃ := fun h' => h₁₃ (U₁ _ hg₁ _ hg₃ hb₁ h' ▸ hb₃)
  have hb₂₃ : b₂ ∉ g₃ := fun h' => h₂₃ (U₂ _ hg₂ _ hg₃ hb₂ h' ▸ hb₃)
  have e₁₂ : g₁ ≠ g₂ := ne_of_mem_not_mem hb₁ hb₁₂
  have e₁₃ : g₁ ≠ g₃ := ne_of_mem_not_mem hb₁ hb₁₃
  have e₂₃ : g₂ ≠ g₃ := ne_of_mem_not_mem hb₂ hb₂₃
  by_cases s₃ : t₃ ∈ g₃
  · exact case8star hH hnl h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ ht₃.1 ht₃.2 s₃
  by_cases s₂ : t₂ ∈ g₂
  · exact case8star hH hnl h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ ht₂.1 s₂ ht₂.2
  by_cases s₁ : t₁ ∈ g₁
  · exact case8star hH hnl h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ s₁ ht₁.1 ht₁.2
  have q₁ : ({b₁, t₂, t₃} : Finset α) = g₁ := tri_eq_of_subset (hL.card3 _ (hKH hg₁)) hb₁ ht₂.1
    ht₃.1 (fun h' => hb₁₃ (h' ▸ ht₂.2)) (fun h' => hb₁₂ (h' ▸ ht₃.2))
    (fun h' => s₃ (h' ▸ ht₂.2))
  have q₂ : ({b₂, t₃, t₁} : Finset α) = g₂ := tri_eq_of_subset (hL.card3 _ (hKH hg₂)) hb₂ ht₃.2
    ht₁.1 (fun h' => h₁₂ (h' ▸ ht₃.1)) (fun h' => hb₂₃ (h' ▸ ht₁.2))
    (fun h' => s₃ (h' ▸ ht₁.2))
  have q₃ : ({b₃, t₁, t₂} : Finset α) = g₃ := tri_eq_of_subset (hL.card3 _ (hKH hg₃)) hb₃ ht₁.2
    ht₂.2 (fun h' => h₂₃ (h' ▸ ht₁.1)) (fun h' => h₁₃ (h' ▸ ht₂.1))
    (fun h' => s₂ (h' ▸ ht₁.1))
  have k₁ : ({b₁, t₂, t₃} : Finset α) ∈ K := by rw [q₁]; exact hg₁
  have k₂ : ({b₂, t₃, t₁} : Finset α) ∈ K := by rw [q₂]; exact hg₂
  have k₃ : ({b₃, t₁, t₂} : Finset α) ∈ K := by rw [q₃]; exact hg₃
  have k₄ : t₁ ∉ ({b₁, t₂, t₃} : Finset α) := by rw [q₁]; exact s₁
  have k₅ : t₂ ∉ ({b₂, t₃, t₁} : Finset α) := by rw [q₂]; exact s₂
  have k₆ : t₃ ∉ ({b₃, t₁, t₂} : Finset α) := by rw [q₃]; exact s₃
  exact case8tri hH hnl (⟨h, k₁, k₂, k₃, k₄, k₅, k₆⟩ : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃)

lemma case8B [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : b₂ ∉ g₁) (h₁₃ : b₃ ∉ g₁) (h₂₃ : b₃ ∉ g₂) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH hnl h
  have U₂ := TypeII.uniq₁ hH hnl (TypeII.swap12 h)
  obtain ⟨-, hKH⟩ := TypeII.sub h
  have hb₁₂ : b₁ ∉ g₂ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ h' ▸ hb₂)
  have hb₁₃ : b₁ ∉ g₃ := fun h' => h₁₃ (U₁ _ hg₁ _ hg₃ hb₁ h' ▸ hb₃)
  have hb₂₃ : b₂ ∉ g₃ := fun h' => h₂₃ (U₂ _ hg₂ _ hg₃ hb₂ h' ▸ hb₃)
  by_cases d₁₂ : Disjoint g₁ g₂
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₁)) hb₁
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₂)) hb₂
    exact case8disj hH hnl h hg₁ hg₂ d₁₂ h₁₃ h₂₃
  by_cases d₁₃ : Disjoint g₁ g₃
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₁)) hb₁
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₃)) hb₃
    exact case8disj hH hnl (TypeII.swap23 h) hg₁ hg₃ d₁₃ h₁₂ hb₂₃
  by_cases d₂₃ : Disjoint g₂ g₃
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₂)) hb₂
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₃)) hb₃
    exact case8disj hH hnl (TypeII.swap23 (TypeII.swap12 h)) hg₂ hg₃ d₂₃ hb₁₂ hb₁₃
  obtain ⟨t₃, ht₃₁, ht₃₂⟩ := Finset.not_disjoint_iff.mp d₁₂
  obtain ⟨t₂, ht₂₁, ht₂₃⟩ := Finset.not_disjoint_iff.mp d₁₃
  obtain ⟨t₁, ht₁₂, ht₁₃⟩ := Finset.not_disjoint_iff.mp d₂₃
  exact case8B_meet hH hnl h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ h₁₂ h₁₃ h₂₃ ⟨ht₃₁, ht₃₂⟩ ⟨ht₂₁, ht₂₃⟩
    ⟨ht₁₂, ht₁₃⟩

/-- Lemma 8: a leafless `MinCounter` has no Type II vertex. -/
lemma lemma8 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : False := by
  have h' := h
  obtain ⟨-, -, -, hb₁K, hb₂K, hb₃K, -⟩ := h'
  obtain ⟨g₁, hg₁, hb₁⟩ := mem_verts_iff_exists.mp hb₁K
  obtain ⟨g₂, hg₂, hb₂⟩ := mem_verts_iff_exists.mp hb₂K
  obtain ⟨g₃, hg₃, hb₃⟩ := mem_verts_iff_exists.mp hb₃K
  by_cases c₁₂ : b₂ ∈ g₁
  · exact case8A hH hnl h hg₁ hb₁ c₁₂
  by_cases c₁₃ : b₃ ∈ g₁
  · exact case8A hH hnl (TypeII.swap23 h) hg₁ hb₁ c₁₃
  by_cases c₂₃ : b₃ ∈ g₂
  · exact case8A hH hnl (TypeII.swap23 (TypeII.swap12 h)) hg₂ hb₂ c₂₃
  exact case8B hH hnl h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ c₁₂ c₁₃ c₂₃

/-! ## Section 6: Lemma 9 (Gallai matching) and `No3Reg` Endgame -/

def IsMatching (H : Finset (Finset α)) (M : Finset α) : Prop :=
  (∀ v ∈ M, deg H v = 2) ∧ ∀ e ∈ H, (e ∩ M).card ≤ 1

def IsMaxMatching (H : Finset (Finset α)) (M : Finset α) : Prop :=
  IsMatching H M ∧ ∀ M' : Finset α, IsMatching H M' → M'.card ≤ M.card

def missed (H : Finset (Finset α)) (M : Finset α) : Finset (Finset α) :=
  H.filter (fun e => Disjoint e M)

def lineGraph (H : Finset (Finset α)) : SimpleGraph (Finset α) :=
  SimpleGraph.fromRel (fun f g => f ∈ H ∧ g ∈ H ∧ ¬ Disjoint f g)

lemma lineGraph_adj {H : Finset (Finset α)} {f g : Finset α} :
    (lineGraph H).Adj f g ↔ f ≠ g ∧ f ∈ H ∧ g ∈ H ∧ ¬ Disjoint f g := by
  unfold lineGraph
  rw [SimpleGraph.fromRel_adj]
  cases (inferInstance : Decidable (f = g)) with
  | isTrue heq => simp [heq]
  | isFalse hne =>
    constructor
    · rintro ⟨_, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, h.2.1, h.1, fun hd => h.2.2 hd.symm⟩
    · rintro ⟨_, h⟩
      exact ⟨hne, Or.inl h⟩

lemma deg_erase_add_one {H : Finset (Finset α)} {f : Finset α} (hf : f ∈ H) {v : α}
    (hv : v ∈ f) : deg (H.erase f) v + 1 = deg H v := by
  unfold deg
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hf, hv⟩)

lemma deg_erase_of_not_mem {H : Finset (Finset α)} {f : Finset α} {v : α} (hv : v ∉ f) :
    deg (H.erase f) v = deg H v := by
  unfold deg
  rw [Finset.filter_erase]
  apply congrArg Finset.card
  apply Finset.erase_eq_of_notMem
  intro h
  exact hv (Finset.mem_filter.mp h).2

lemma IsMatching.subset_verts {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) :
    M ⊆ verts H := by
  intro v hv
  have h := hM.1 v hv
  exact mem_verts_of_deg_pos (by omega)

lemma IsMatching.insert {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) {v : α}
    (hv : deg H v = 2) (hfree : ∀ e ∈ H, v ∈ e → Disjoint e M) : IsMatching H (insert v M) := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact hM.1 x hx
  · by_cases hve : v ∈ e
    · have hd := hfree e he hve
      have hsub : e ∩ Insert.insert v M ⊆ {v} := by
        intro x hx
        obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxM with rfl | hxM
        · exact Finset.mem_singleton_self _
        · exact absurd hxM (Finset.disjoint_left.mp hd hxe)
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
    · have hsub : e ∩ Insert.insert v M ⊆ e ∩ M := by
        intro x hx
        obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxM with rfl | hxM
        · exact absurd hxe hve
        · exact Finset.mem_inter.mpr ⟨hxe, hxM⟩
      exact (Finset.card_le_card hsub).trans (hM.2 e he)

lemma card_missed_add {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) :
    (missed H M).card + 2 * M.card = H.card := by
  classical
  have hcov : H.filter (fun e => ¬ Disjoint e M) = M.biUnion (fun v => H.filter (v ∈ ·)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨he, v, hve, hvM⟩
      exact ⟨v, hvM, he, hve⟩
    · rintro ⟨v, hvM, he, hve⟩
      exact ⟨he, v, hve, hvM⟩
  have hdisj : ∀ v ∈ M, ∀ v' ∈ M, v ≠ v' →
      Disjoint (H.filter (v ∈ ·)) (H.filter (v' ∈ ·)) := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨-, hv'e⟩ := Finset.mem_filter.mp he'
    have h2 : ({v, v'} : Finset α) ⊆ e ∩ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hve, hv⟩
      · exact Finset.mem_inter.mpr ⟨hv'e, hv'⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_pair hne] at h3
    have h4 := hM.2 e heH
    omega
  have hcard : (H.filter (fun e => ¬ Disjoint e M)).card = 2 * M.card := by
    rw [hcov, Finset.card_biUnion hdisj]
    have hsum : ∀ v ∈ M, (H.filter (v ∈ ·)).card = 2 := fun v hv => hM.1 v hv
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : missed H M ∪ H.filter (fun e => ¬ Disjoint e M) = H := by
    ext e
    by_cases hd : Disjoint e M <;> simp [missed, hd]
  have hsep : Disjoint (missed H M) (H.filter (fun e => ¬ Disjoint e M)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp he).2
  rw [← hcard, ← Finset.card_union_of_disjoint hsep, hsplit]

lemma exists_maxMatching (H : Finset (Finset α)) : ∃ M : Finset α, IsMaxMatching H M := by
  classical
  let S := (verts H).powerset.filter (IsMatching H)
  have h0 : IsMatching H ∅ := ⟨fun v hv => by simp at hv, fun e _ => by simp⟩
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, h0⟩⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨-, hM⟩ := Finset.mem_filter.mp hMS
  exact ⟨M, hM, fun M' hM' => hmax M' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM'), hM'⟩)⟩

lemma tau_add_card_le {H : Finset (Finset α)} (hne : ∀ e ∈ H, e.Nonempty) {M : Finset α}
    (hM : IsMatching H M) : tau H + M.card ≤ H.card := by
  classical
  by_cases hH : H = ∅
  · have h := card_missed_add hM
    rw [hH, Finset.card_empty] at h ⊢
    rw [tau_empty]
    omega
  obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hH
  obtain ⟨x, -⟩ := hne e he
  let : Nonempty α := ⟨x⟩
  have hpick : ∀ e ∈ missed H M, ∃ v, v ∈ e := fun e he => hne e (Finset.mem_filter.mp he).1
  choose! pick hpick using hpick
  have hT : IsTransversal H (M ∪ (missed H M).image pick) := by
    intro e he
    by_cases hd : Disjoint e M
    · have hem : e ∈ missed H M := Finset.mem_filter.mpr ⟨he, hd⟩
      exact ⟨pick e, Finset.mem_inter.mpr ⟨hpick e hem,
        Finset.mem_union_right _ (Finset.mem_image_of_mem pick hem)⟩⟩
    · obtain ⟨v, hve, hvM⟩ := Finset.not_disjoint_iff.mp hd
      exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_union_left _ hvM⟩⟩
  have h1 := tau_le_card hT
  have h2 := Finset.card_union_le M ((missed H M).image pick)
  have h3 : ((missed H M).image pick).card ≤ (missed H M).card := Finset.card_image_le
  have h4 := card_missed_add hM
  omega

lemma exists_matching_of_transversal {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    {T : Finset α} (hT : IsTransversal H T) :
    ∃ M : Finset α, IsMatching H M ∧ H.card ≤ T.card + M.card := by
  classical
  by_cases hH : H = ∅
  · refine ⟨∅, ⟨fun v hv => by simp at hv, ?_⟩, ?_⟩
    · intro e he; simp [hH] at he
    · simp [hH]
  obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hH
  obtain ⟨x, -⟩ := hT e₀ he₀
  let : Nonempty α := ⟨x⟩
  have hpick : ∀ e ∈ H, ∃ v, v ∈ e ∩ T := fun e he => hT e he
  choose! s hs using hpick
  have hfib_sub : ∀ t, H.filter (fun e => s e = t) ⊆ H.filter (t ∈ ·) := by
    intro t e he
    obtain ⟨heH, hst⟩ := Finset.mem_filter.mp he
    have hse := (Finset.mem_inter.mp (hs e heH)).1
    rw [hst] at hse
    exact Finset.mem_filter.mpr ⟨heH, hse⟩
  have hfib_le : ∀ t, (H.filter (fun e => s e = t)).card ≤ 2 := fun t =>
    (Finset.card_le_card (hfib_sub t)).trans (hdeg t)
  refine ⟨T.filter (fun t => 2 ≤ (H.filter (fun e => s e = t)).card), ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have h2 := (Finset.mem_filter.mp ht).2
    have h3 := Finset.card_le_card (hfib_sub t)
    have h4 := hdeg t
    unfold deg at h4 ⊢
    omega
  · intro e he
    by_contra hlt
    have hlt' : 1 < (e ∩ T.filter (fun t => 2 ≤ (H.filter (fun f => s f = t)).card)).card := by
      omega
    obtain ⟨t, ht, t', ht', htt'⟩ := Finset.one_lt_card.mp hlt'
    have own : ∀ x ∈ e ∩ T.filter (fun t => 2 ≤ (H.filter (fun f => s f = t)).card), s e = x := by
      intro x hx
      obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
      have h2 := (Finset.mem_filter.mp hxM).2
      have heq : H.filter (fun e => s e = x) = H.filter (x ∈ ·) :=
        Finset.eq_of_subset_of_card_le (hfib_sub x) (by have := hdeg x; unfold deg at this; omega)
      have hmem : e ∈ H.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨he, hxe⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    exact htt' ((own t ht).symm.trans (own t' ht'))
  · have hsum : H.card = ∑ t ∈ T, (H.filter (fun e => s e = t)).card :=
      Finset.card_eq_sum_card_fiberwise (s := H) (t := T) (f := s)
        (fun e he => (Finset.mem_inter.mp (hs e he)).2)
    have hle : ∀ t ∈ T, (H.filter (fun e => s e = t)).card ≤
        1 + (if 2 ≤ (H.filter (fun e => s e = t)).card then 1 else 0) := by
      intro t _
      have := hfib_le t
      split_ifs with h <;> omega
    calc H.card = ∑ t ∈ T, (H.filter (fun e => s e = t)).card := hsum
      _ ≤ ∑ t ∈ T, (1 + (if 2 ≤ (H.filter (fun e => s e = t)).card then 1 else 0)) :=
          Finset.sum_le_sum hle
      _ = T.card + (T.filter (fun t => 2 ≤ (H.filter (fun e => s e = t)).card)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          symm
          apply Finset.card_filter

lemma tau_add_card_maxMatching {H : Finset (Finset α)} (hne : ∀ e ∈ H, e.Nonempty)
    (hdeg : ∀ v, deg H v ≤ 2) {M : Finset α} (hM : IsMaxMatching H M) :
    tau H + M.card = H.card := by
  obtain ⟨T, hT, -⟩ := exists_tauSet hne
  obtain ⟨M', hM', hcard⟩ := exists_matching_of_transversal hdeg hT.1
  have h1 := tau_add_card_le hne hM.1
  have h2 := hM.2 M' hM'
  have h3 := hT.2
  omega

lemma IsMatching.of_erase {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2) {f : Finset α}
    (hf : f ∈ H) {M : Finset α} (hM : IsMatching (H.erase f) M) : IsMatching H M ∧ Disjoint f M := by
  have hfM : Disjoint f M := by
    rw [Finset.disjoint_left]
    intro v hvf hvM
    have h1 := deg_erase_add_one hf hvf
    have h2 := hM.1 v hvM
    have h3 := hdeg v
    omega
  refine ⟨⟨fun v hv => ?_, fun e he => ?_⟩, hfM⟩
  · have hvf : v ∉ f := fun h => Finset.disjoint_left.mp hfM h hv
    rw [← deg_erase_of_not_mem hvf]
    exact hM.1 v hv
  · by_cases hef : e = f
    · subst hef
      rw [Finset.disjoint_iff_inter_eq_empty.mp hfM]
      simp
    · exact hM.2 e (Finset.mem_erase.mpr ⟨hef, he⟩)

lemma exists_maxMatching_missing {H : Finset (Finset α)} (hH : MinCounter H)
    (hdeg : ∀ v, deg H v ≤ 2) {f : Finset α} (hf : f ∈ H) :
    ∃ M : Finset α, IsMaxMatching H M ∧ Disjoint f M := by
  have hne := InK.edges_nonempty hH.1
  have hne' : ∀ e ∈ H.erase f, e.Nonempty := fun e he => hne e (Finset.mem_of_mem_erase he)
  have hdeg' : ∀ v, deg (H.erase f) v ≤ 2 := fun v =>
    (deg_mono (Finset.erase_subset f H) v).trans (hdeg v)
  obtain ⟨T, hT, -⟩ := exists_tauSet hne'
  obtain ⟨M', hM', hcard⟩ := exists_matching_of_transversal hdeg' hT.1
  obtain ⟨hM'H, hfM'⟩ := hM'.of_erase hdeg hf
  obtain ⟨M₀, hM₀⟩ := exists_maxMatching H
  have h1 := tau_add_card_maxMatching hne hdeg hM₀
  have h2 := MinCounter.tau_erase hH hf
  have h3 := Finset.card_erase_add_one hf
  have h4 := hT.2
  refine ⟨M', ⟨hM'H, fun M'' hM'' => ?_⟩, hfM'⟩
  have := hM₀.2 M'' hM''
  omega

lemma filter_eq_pair_of_deg_two {H : Finset (Finset α)} {v : α} (hv : deg H v = 2)
    {e f : Finset α} (he : e ∈ H) (hf : f ∈ H) (hve : v ∈ e) (hvf : v ∈ f) (hef : e ≠ f) :
    H.filter (v ∈ ·) = {e, f} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hve⟩
    · exact Finset.mem_filter.mpr ⟨hf, hvf⟩
  · rw [Finset.card_pair hef]
    exact hv.le

lemma exists_other_edge {H : Finset (Finset α)} {v : α} (hv : deg H v = 2) {e : Finset α}
    (he : e ∈ H) (hve : v ∈ e) : ∃ f ∈ H, v ∈ f ∧ f ≠ e := by
  have he' : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
  have hcard := Finset.card_erase_add_one he'
  have hex : ((H.filter (v ∈ ·)).erase e).Nonempty := by
    rw [← Finset.card_pos]
    have h : (H.filter (v ∈ ·)).card = 2 := hv
    omega
  obtain ⟨f, hf⟩ := hex
  obtain ⟨hfe, hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨hfH, hvf⟩ := Finset.mem_filter.mp hf
  exact ⟨f, hfH, hvf, hfe⟩

lemma not_missed_adj {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2) {M : Finset α}
    (hM : IsMaxMatching H M) {a b : Finset α} (ha : a ∈ missed H M) (hb : b ∈ missed H M)
    (hab : (lineGraph H).Adj a b) : False := by
  obtain ⟨hne, haH, hbH, hmeet⟩ := lineGraph_adj.mp hab
  obtain ⟨v, hva, hvb⟩ := Finset.not_disjoint_iff.mp hmeet
  have hv2 : deg H v = 2 := by
    have h1 : ({a, b} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haH, hva⟩
      · exact Finset.mem_filter.mpr ⟨hbH, hvb⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hne] at h2
    have h3 := hdeg v
    unfold deg at h3 ⊢
    omega
  have hpair := filter_eq_pair_of_deg_two hv2 haH hbH hva hvb hne
  have hvM : v ∉ M := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp ha).2 hva h
  have hmat : IsMatching H (insert v M) := by
    apply hM.1.insert hv2
    intro e he hve
    have hmem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
    rw [hpair] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp hb).2
  have h := hM.2 _ hmat
  rw [Finset.card_insert_of_notMem hvM] at h
  omega

lemma exists_extra_missed {H : Finset (Finset α)} {M M' : Finset α} (hM : IsMaxMatching H M)
    (hM' : IsMaxMatching H M') {a b w : Finset α} (ha : a ∈ missed H M) (hb : b ∈ missed H M)
    (hab : a ≠ b) (haM' : a ∉ missed H M') (hbM' : b ∉ missed H M') (hw : w ∈ missed H M')
    (hwM : w ∉ missed H M) : ∃ y, y ∈ missed H M' ∧ y ∉ missed H M ∧ y ≠ w := by
  have hc : M.card = M'.card := le_antisymm (hM'.2 M hM.1) (hM.2 M' hM'.1)
  have h1 := card_missed_add hM.1
  have h2 := card_missed_add hM'.1
  have h3 := Finset.card_sdiff_add_card_inter (missed H M) (missed H M')
  have h4 := Finset.card_sdiff_add_card_inter (missed H M') (missed H M)
  rw [Finset.inter_comm] at h4
  have h5 : ({a, b} : Finset (Finset α)) ⊆ missed H M \ missed H M' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨ha, haM'⟩
    · exact Finset.mem_sdiff.mpr ⟨hb, hbM'⟩
  have h6 := Finset.card_le_card h5
  rw [Finset.card_pair hab] at h6
  have hwmem : w ∈ missed H M' \ missed H M := Finset.mem_sdiff.mpr ⟨hw, hwM⟩
  have h7 := Finset.card_erase_add_one hwmem
  obtain ⟨y, hy⟩ : ((missed H M' \ missed H M).erase w).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨hyw, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy'
  exact ⟨y, hy1, hy2, hyw⟩

lemma exchange {H : Finset (Finset α)} {M M' : Finset α} (hM : IsMaxMatching H M)
    (hM' : IsMaxMatching H M') {y w : Finset α} (hy : y ∈ missed H M') (hyM : y ∉ missed H M)
    (hyw : y ≠ w) (hw : w ∈ missed H M') :
    ∃ M'' : Finset α, IsMaxMatching H M'' ∧ Disjoint w M'' ∧
      (M ∩ M'').card = (M ∩ M').card + 1 := by
  obtain ⟨hyH, hyM'⟩ := Finset.mem_filter.mp hy
  obtain ⟨hwH, hwM'⟩ := Finset.mem_filter.mp hw
  have hyM2 : ¬ Disjoint y M := fun h => hyM (Finset.mem_filter.mpr ⟨hyH, h⟩)
  obtain ⟨v, hvy, hvM⟩ := Finset.not_disjoint_iff.mp hyM2
  have hv2 : deg H v = 2 := hM.1.1 v hvM
  have hvM' : v ∉ M' := fun h => Finset.disjoint_left.mp hyM' hvy h
  obtain ⟨z, hzH, hvz, hzy⟩ := exists_other_edge hv2 hyH hvy
  have hpair := filter_eq_pair_of_deg_two hv2 hyH hzH hvy hvz (Ne.symm hzy)
  have hzM' : ¬ Disjoint z M' := by
    intro hd
    have hmat : IsMatching H (insert v M') := by
      apply hM'.1.insert hv2
      intro e he hve
      have hmem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
      rw [hpair] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hyM'
      · exact hd
    have h := hM'.2 _ hmat
    rw [Finset.card_insert_of_notMem hvM'] at h
    omega
  obtain ⟨v', hv'z, hv'M'⟩ := Finset.not_disjoint_iff.mp hzM'
  have hvv' : v ≠ v' := fun h => hvM' (h ▸ hv'M')
  have hv'M : v' ∉ M := by
    intro h
    have hsub : ({v, v'} : Finset α) ⊆ z ∩ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvz, hvM⟩
      · exact Finset.mem_inter.mpr ⟨hv'z, h⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hvv'] at h1
    have h2 := hM.1.2 z hzH
    omega
  have hzM'1 : ∀ x ∈ z, x ∈ M' → x = v' := by
    intro x hxz hxM'
    by_contra hne
    have hsub : ({x, v'} : Finset α) ⊆ z ∩ M' := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxz, hxM'⟩
      · exact Finset.mem_inter.mpr ⟨hv'z, hv'M'⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at h1
    have h2 := hM'.1.2 z hzH
    omega
  have hvM'' : v ∉ M'.erase v' := fun h => hvM' (Finset.mem_of_mem_erase h)
  have hcard : (insert v (M'.erase v')).card = M'.card := by
    rw [Finset.card_insert_of_notMem hvM'']
    exact Finset.card_erase_add_one hv'M'
  have hmat : IsMatching H (insert v (M'.erase v')) := by
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv2
      · exact hM'.1.1 x (Finset.mem_of_mem_erase hx)
    · by_cases hve : v ∈ e
      · have hemem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hpair] at hemem
        have hsub : e ∩ insert v (M'.erase v') ⊆ {v} := by
          intro x hx
          obtain ⟨hxe, hxM''⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hxM'' with rfl | hxe'
          · exact Finset.mem_singleton_self _
          · exfalso
            obtain ⟨hxv', hxM'⟩ := Finset.mem_erase.mp hxe'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hemem
            rcases hemem with rfl | rfl
            · exact Finset.disjoint_left.mp hyM' hxe hxM'
            · exact hxv' (hzM'1 x hxe hxM')
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
      · have hsub : e ∩ insert v (M'.erase v') ⊆ e ∩ M' := by
          intro x hx
          obtain ⟨hxe, hxM''⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hxM'' with rfl | hxe'
          · exact absurd hxe hve
          · exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_of_mem_erase hxe'⟩
        exact (Finset.card_le_card hsub).trans (hM'.1.2 e he)
  refine ⟨insert v (M'.erase v'), ⟨hmat, fun N hN => hcard ▸ hM'.2 N hN⟩, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx hxw
    rcases Finset.mem_insert.mp hx with rfl | hxe'
    · have hwmem : w ∈ H.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hwH, hxw⟩
      rw [hpair] at hwmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with h | h
      · exact hyw h.symm
      · rw [h] at hwM'
        exact Finset.disjoint_left.mp hwM' hv'z hv'M'
    · exact Finset.disjoint_left.mp hwM' hxw (Finset.mem_of_mem_erase hxe')
  · have hint : M ∩ insert v (M'.erase v') = insert v (M ∩ M') := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxM, rfl | ⟨-, hxM'⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxM, hxM'⟩
      · rintro (rfl | ⟨hxM, hxM'⟩)
        · exact ⟨hvM, Or.inl rfl⟩
        · exact ⟨hxM, Or.inr ⟨fun h => hv'M (h ▸ hxM), hxM'⟩⟩
    rw [hint, Finset.card_insert_of_notMem (fun h => hvM' (Finset.mem_inter.mp h).2)]

lemma lineGraph_reachable_of_adjReach {H : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph H).Reachable x y) {f g : Finset α} (hf : f ∈ H) (hxf : x ∈ f)
    (hg : g ∈ H) (hyg : y ∈ g) : (lineGraph H).Reachable f g := by
  obtain ⟨p⟩ := hxy
  induction p generalizing f with
  | nil =>
    by_cases hfg : f = g
    · subst hfg
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        (lineGraph_adj.mpr ⟨hfg, hf, hg, Finset.not_disjoint_iff.mpr ⟨_, hxf, hyg⟩⟩)
  | cons hadj p ih =>
    obtain ⟨-, e, he, hue, hve⟩ := adjGraph_adj_iff.mp hadj
    have h1 : (lineGraph H).Reachable f e := by
      by_cases hfe : f = e
      · subst hfe
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          (lineGraph_adj.mpr ⟨hfe, hf, he, Finset.not_disjoint_iff.mpr ⟨_, hxf, hue⟩⟩)
    exact h1.trans (ih he hve hyg)

lemma lineGraph_reachable {H : Finset (Finset α)} (hc : ncomp H = 1) {f g : Finset α}
    (hf : f ∈ H) (hg : g ∈ H) (hfne : f.Nonempty) (hgne : g.Nonempty) :
    (lineGraph H).Reachable f g := by
  obtain ⟨x, hx⟩ := hfne
  obtain ⟨y, hy⟩ := hgne
  exact lineGraph_reachable_of_adjReach
    (reachable_of_ncomp_one hc (mem_verts_of_mem hf hx) (mem_verts_of_mem hg hy)) hf hx hg hy

/-- Gallai's lemma by strong induction on walk length (avoiding `SimpleGraph.Metric`). -/
lemma gallai_aux {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    (hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M) (d : ℕ) :
    ∀ (M : Finset α) (a b : Finset α) (p : (lineGraph H).Walk a b),
      IsMaxMatching H M → a ∈ missed H M → b ∈ missed H M → a ≠ b → p.length = d → False := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro M a b p hM ha hb hab hp
  cases p with
  | nil => exact hab rfl
  | @cons _ w _ hadj q =>
    have hql : q.length + 1 = d := by simpa using hp
    by_cases hwb : w = b
    · subst hwb
      exact not_missed_adj hdeg hM ha hb hadj
    · have hqpos : 1 ≤ q.length := by
        cases q with
        | nil => exact (hwb rfl).elim
        | cons _ _ => simp
      obtain ⟨haw_ne, -, hwH, -⟩ := lineGraph_adj.mp hadj
      have hlen1 : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).length < d := by
        simp; omega
      have hlenq : q.length < d := by omega
      have hwM : w ∉ missed H M := fun hw =>
        ih _ hlen1 M a w (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) hM ha hw haw_ne rfl
      classical
      let S := (verts H).powerset.filter (fun N => IsMaxMatching H N ∧ Disjoint w N)
      obtain ⟨M₁, hM₁, hwM₁⟩ := hcrit w hwH
      have hS : S.Nonempty := ⟨M₁, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM₁.1), hM₁, hwM₁⟩⟩
      obtain ⟨M', hM'S, hmax⟩ := Finset.exists_max_image S (fun N => (M ∩ N).card) hS
      obtain ⟨-, hM', hwM'⟩ := Finset.mem_filter.mp hM'S
      have hw' : w ∈ missed H M' := Finset.mem_filter.mpr ⟨hwH, hwM'⟩
      have haM' : a ∉ missed H M' := fun h =>
        ih _ hlen1 M' a w (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) hM' h hw' haw_ne rfl
      have hbM' : b ∉ missed H M' := fun h =>
        ih _ hlenq M' w b q hM' hw' h hwb rfl
      obtain ⟨y, hy, hyM, hyw⟩ := exists_extra_missed hM hM' ha hb hab haM' hbM' hw' hwM
      obtain ⟨M'', hM'', hwM'', hcard⟩ := exchange hM hM' hy hyM hyw hw'
      have := hmax M'' (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM''.1), hM'', hwM''⟩)
      omega

lemma card_missed_le_one {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    (hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M)
    (hconn : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g) {M : Finset α}
    (hM : IsMaxMatching H M) : (missed H M).card ≤ 1 := by
  by_contra h
  have h' : 1 < (missed H M).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h'
  obtain ⟨p⟩ := hconn a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  exact gallai_aux hdeg hcrit p.length M a b p hM ha hb hab rfl

lemma card_verts_add_deg2 {H : Finset (Finset α)} (hL : IsL3 H) (hdeg : ∀ v, deg H v ≤ 2) :
    (verts H).card + ((verts H).filter (fun v => deg H v = 2)).card = 3 * H.card := by
  classical
  rw [← sum_deg_eq hL, Finset.card_filter, Finset.card_eq_sum_ones (verts H), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have h1 := one_le_deg hv
  have h2 := hdeg v
  split_ifs with h <;> omega

lemma card_deg2_le_choose {H : Finset (Finset α)} (hL : IsL3 H) :
    ((verts H).filter (fun v => deg H v = 2)).card ≤ H.card.choose 2 := by
  classical
  have hmaps : ∀ v ∈ (verts H).filter (fun v => deg H v = 2),
      H.filter (v ∈ ·) ∈ H.powersetCard 2 := fun v hv =>
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hv).2⟩
  have hinj : Set.InjOn (fun v => H.filter (v ∈ ·))
      ((verts H).filter (fun v => deg H v = 2) : Set α) := by
    intro v hv v' hv' heq
    by_contra hne
    simp only at heq
    rw [Finset.mem_coe] at hv
    have hv2 : (H.filter (v ∈ ·)).card = 2 := (Finset.mem_filter.mp hv).2
    obtain ⟨e, f, hef, hEq⟩ := Finset.card_eq_two.mp hv2
    have he : e ∈ H.filter (v ∈ ·) := by rw [hEq]; simp
    have hf : f ∈ H.filter (v ∈ ·) := by rw [hEq]; simp
    have he' : e ∈ H.filter (v' ∈ ·) := by rw [← heq]; exact he
    have hf' : f ∈ H.filter (v' ∈ ·) := by rw [← heq]; exact hf
    exact hef (eq_of_two_common hL (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hne
      (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp hf).2
      (Finset.mem_filter.mp hf').2)
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_powersetCard] at h

lemma lemma9_core [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H)
    (hdeg : ∀ v, deg H v ≤ 2) : False := by
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  have hc := MinCounter.ncomp_eq_one hH
  have hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M :=
    fun f hf => exists_maxMatching_missing hH hdeg hf
  have hconn : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g :=
    fun f hf g hg => lineGraph_reachable hc hf hg (hne f hf) (hne g hg)
  obtain ⟨M, hM⟩ := exists_maxMatching H
  have h1 := card_missed_le_one hdeg hcrit hconn hM
  have h2 := card_missed_add hM.1
  have h3 := tau_add_card_maxMatching hne hdeg hM
  have h4 := card_verts_add_deg2 hL hdeg
  have h5 : ((verts H).filter (fun v => deg H v = 2)).card ≤ (verts H).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h6 := card_deg2_le_choose hL
  have hpos : 0 < H.card := Finset.card_pos.mpr (MinCounter.nonempty hH)
  have hneg := hH.typeA_of_no_leaf hnl
  unfold phi at hneg
  rw [hc] at hneg
  by_cases hm1 : H.card = 1
  · rw [hm1] at h6
    have h0 : Nat.choose 1 2 = 0 := by decide
    omega
  by_cases hm3 : H.card = 3
  · rw [hm3] at h6
    have h0 : Nat.choose 3 2 = 3 := by decide
    omega
  omega

/-- Lemma 9: a leafless `MinCounter` has a vertex of degree 3. -/
lemma lemma9 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (hnl : ¬ HasLeaf H) :
    ∃ u, deg H u = 3 := by
  have hneg := hH.typeA_of_no_leaf hnl
  by_contra h
  simp only [not_exists] at h
  exact lemma9_core hH hnl (fun v => by have h1 := lemma5 hH hneg v; have h2 := h v; omega)

/-- Along any walk in `adjGraph H` from a deg-3 vertex to a deg-2 vertex (when all vertex degrees
are in `{2, 3}`), there is an adjacent pair of degrees 3 and 2. -/
lemma exists_adj_deg3_deg2 {H : Finset (Finset α)}
    (hdeg : ∀ v ∈ verts H, deg H v = 2 ∨ deg H v = 3)
    {u w : α} (p : (adjGraph H).Walk u w) (hu3 : deg H u = 3) (hw2 : deg H w = 2) :
    ∃ v y : α, deg H v = 3 ∧ y ∈ nbrs H v ∧ deg H y = 2 := by
  induction p with
  | nil => omega
  | @cons a b c hab q ih =>
    have hbV : b ∈ verts H := adj_mem_verts hab
    rcases hdeg b hbV with hb2 | hb3
    · obtain ⟨hne, e, he, hae, hbe⟩ := adjGraph_adj_iff.mp hab
      exact ⟨a, b, hu3, mem_nbrs.mpr ⟨Ne.symm hne, e, he, hae, hbe⟩, hb2⟩
    · exact ih hb3 hw2

end TypeA

/-- **Main Type-A Theorem**: No smallest counterexample `H` to `Good` in `𝒦` can be leafless. -/
theorem typeA_impossible {α : Type*} [DecidableEq α] [Infinite α] {H : Finset (Finset α)}
    (hH : MinCounter H) (hnl : ¬ HasLeaf H) : False := by
  have hneg : phi H < 0 := hH.typeA_of_no_leaf hnl
  have hdeg23 : ∀ v ∈ verts H, deg H v = 2 ∨ deg H v = 3 := by
    intro v hv
    have h1 : 1 ≤ deg H v := one_le_deg hv
    have hne1 : deg H v ≠ 1 := fun h => hnl ⟨v, hv, h⟩
    have hle3 : deg H v ≤ 3 := TypeA.lemma5 hH hneg v
    omega
  obtain ⟨u, hu3⟩ := TypeA.lemma9 hH hnl
  have huV : u ∈ verts H := TypeA.mem_verts_of_deg_pos (by omega)
  obtain ⟨w, hwV, hwne3⟩ := hH.1.2.2 H Finset.Subset.rfl hH.nonempty
  have hw2 : deg H w = 2 := by
    rcases hdeg23 w hwV with h | h
    · exact h
    · exact (hwne3 h).elim
  obtain ⟨p⟩ := reachable_of_ncomp_one hH.ncomp_eq_one huV hwV
  obtain ⟨v, y, hv3, hy, hy2⟩ := TypeA.exists_adj_deg3_deg2 hdeg23 p hu3 hw2
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, hty⟩ := TypeA.lemma6_adj2 hH hnl hv3 ⟨y, hy, hy2⟩
  exact TypeA.lemma8 hH hnl hty

end E757SevenThirteenths
