import E757SevenThirteenths.Basic

/-!
# Claim 4 (Part 1): Leaf Configuration and Claims 4.1–4.5 for `13τ ≤ 3n + 3m + c` (`7/13`)

Proves that if `H` is a minimal counterexample (`MinCounter H`) containing a leaf `x`:
- **Claim 4.1 (`exists_leafCfg`)**: The two neighbors `v₁, v₂` of `x` both have degree `2`.
- **Claim 4.2 (`LeafCfg.s_subset_verts_H₁`)**: Deleting `{v₁, v₂}` leaves `H₁` connected (`ncomp H₁ = 1`),
  with all 3–4 attachment vertices `S = {a₁, b₁, a₂, b₂}` still in `verts H₁` and `tau H = tau H₁ + 2`.
- **Claim 4.3 (`LeafCfg.no_edge_two_in_S`)**: No edge of `H₁` meets `S` in `≥ 2` vertices.
- **Claim 4.4 (`LeafCfg.H₃_no3Reg`)**: Adding a 3-subset `S₀ ⊆ S` yields `H₃ = insert S₀ H₁` with
  `IsL3 H₃`, `ncomp H₃ = 1`, `No3Reg H₃`, and `φ(H₃) ≤ -2 < 0`, hence `¬ F7Free H₃`.
- **Claim 4.5 (`LeafCfg.f7_not_closed`)**: Any `F₇`-copy `R ⊆ H₃` contains `S₀` and is NOT closed
  in `H₃` (else `H₃ = R` forces `H ∈ IsLeafyEx` and `φ(H) = 0`, contradicting `¬ Good H`).
-/

namespace E757SevenThirteenths

variable {α : Type*} [DecidableEq α]

theorem edges_nonempty_of_l3 {E : Finset (Finset α)} (h : IsL3 E) : ∀ e ∈ E, e.Nonempty :=
  fun e he => Finset.card_pos.mp (by have := h.card3 e he; omega)

/-! ## Helper lemmas on triples, degrees, and `del H {x}` with `φ(H) ≤ 0` -/

theorem eq_of_two_common {H : Finset (Finset α)} (hL : IsL3 H) {e₁ e₂ : Finset α}
    (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) {u v : α} (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  have hsub : ({u, v} : Finset α) ⊆ e₁ ∩ e₂ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
    · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair huv] at h2
  have h1 := hL.linear e₁ h₁ e₂ h₂ hne
  omega

theorem triple_ne {H : Finset (Finset α)} (hL : IsL3 H) {a b c : α}
    (he : ({a, b, c} : Finset α) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h := hL.card3 _ he
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h2 : ({a, a, c} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})]; exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, a} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, b} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]; exact Finset.card_le_two
    omega

theorem exists_eq_triple {e : Finset α} {u : α} (he : e.card = 3) (hu : u ∈ e) :
    ∃ a b : α, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ e = {u, a, b} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨y, z, hxy, hxz, hyz, rfl⟩
  · refine ⟨x, z, Ne.symm hxy, hyz, hxz, ?_⟩
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨x, y, Ne.symm hxz, Ne.symm hyz, hxy, ?_⟩
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem mem_nbrs {E : Finset (Finset α)} {y v : α} :
    v ∈ nbrs E y ↔ v ≠ y ∧ ∃ e ∈ E, y ∈ e ∧ v ∈ e := by
  simp only [nbrs, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨hvy, e, ⟨he, hye⟩, hve⟩; exact ⟨hvy, e, he, hye, hve⟩
  · rintro ⟨hvy, e, he, hye, hve⟩; exact ⟨hvy, e, ⟨he, hye⟩, hve⟩

theorem verts_mono {E F : Finset (Finset α)} (h : E ⊆ F) : verts E ⊆ verts F := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e, h he, hxe⟩

theorem deg_del_x_ineq {H : Finset (Finset α)} (hH : MinCounter H) {v : α} (hv : v ∈ verts H) :
    9 * ((comps (del H {v})).filter (fun C => 4 < phi C)).card +
      7 * ((verts H \ verts (del H {v})).erase v).card + 4 * deg H v ≤ 18 := by
  classical
  let D := del H {v}
  have hDG : D ⊆ H := Finset.filter_subset _ _
  have hne := InK.edges_nonempty hH.1
  let Hc := (comps D).filter (fun C => 4 < phi C)
  let Lc := (comps D).filter (fun C => phi C ≤ 4)
  have hdisjLH : Disjoint Lc Hc := by
    rw [Finset.disjoint_left]; intro C h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have huLH : Lc ∪ Hc = comps D := by
    ext C; simp only [Lc, Hc, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hC; by_cases h : phi C ≤ 4
      · exact Or.inl ⟨hC, h⟩
      · exact Or.inr ⟨hC, by omega⟩
  have hcomp_split : (comps D).card = Lc.card + Hc.card := by
    rw [← huLH, Finset.card_union_of_disjoint hdisjLH]
  -- Every component meets nbrs H v in ≥ 1 vertex, and every light component in ≥ 2 vertices (by no_light_cut_vertex)!
  have hvD : v ∉ verts D := by
    intro h; obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hve (Finset.mem_singleton_self v)
  obtain ⟨ev, hevH, hvev⟩ := Finset.mem_biUnion.mp hv
  have hC_ge1 : ∀ C ∈ comps D, 1 ≤ (terms H C v).card := by
    intro C hC
    by_contra h0
    have hemp : terms H C v = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcl := isClosedIn_of_mem_comps hC
    have hCH : C ⊆ H := hcl.1.trans hDG
    have hCcl : IsClosedIn H C := by
      refine ⟨hCH, fun e he hmeet => ?_⟩
      by_cases hve : v ∈ e
      · obtain ⟨w, hwe, hwC⟩ := Finset.not_disjoint_iff.mp hmeet
        have hwv : w ≠ v := fun hw => hvD (hw ▸ verts_mono hcl.1 hwC)
        have hwT : w ∈ terms H C v := Finset.mem_inter.mpr ⟨hwC, mem_nbrs.mpr ⟨hwv, e, he, hve, hwe⟩⟩
        rw [hemp] at hwT; simp at hwT
      · exact hcl.2 e (Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hve⟩) hmeet
    have hdisj : Disjoint (verts C) (verts (H \ C)) := by
      rw [Finset.disjoint_left]; intro z hzC hzR
      obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
      exact (Finset.mem_sdiff.mp hgR).2 (hCcl.2 g (Finset.mem_sdiff.mp hgR).1
        (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))
    have hnc := ncomp_union_of_disjoint hdisj
    rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hC] at hnc
    have hevC : ev ∉ C := fun h => hvD (mem_verts_of_mem (hcl.1 h) hvev)
    have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg)) ⟨ev, Finset.mem_sdiff.mpr ⟨hevH, hevC⟩⟩
    omega
  have hC_ge2 : ∀ C ∈ comps D, phi C ≤ 4 → 2 ≤ (terms H C v).card := by
    intro C hC hCl
    have h1 := hC_ge1 C hC
    by_contra hlt
    have hcard1 : (terms H C v).card = 1 := by omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hwT : w ∈ terms H C v := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hcl := isClosedIn_of_mem_comps hC
    have hCH : C ⊆ H := hcl.1.trans hDG
    have hevC : ev ∉ C := fun h => hvD (mem_verts_of_mem (hcl.1 h) hvev)
    apply no_light_cut_vertex hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero hCH
      (nonempty_of_mem_comps hC) (ncomp_of_mem_comps hC) hCl (Finset.mem_inter.mp hwT).1 ?_
      ⟨ev, Finset.mem_sdiff.mpr ⟨hevH, hevC⟩⟩
    intro g hgR z hzg hzC
    obtain ⟨hgH, hgnotC⟩ := Finset.mem_sdiff.mp hgR
    by_cases hvg : v ∈ g
    · have hzv : z ≠ v := fun hz => hvD (hz ▸ verts_mono hcl.1 hzC)
      have hzT : z ∈ terms H C v := Finset.mem_inter.mpr ⟨hzC, mem_nbrs.mpr ⟨hzv, g, hgH, hvg, hzg⟩⟩
      rw [hw_eq] at hzT; exact Finset.mem_singleton.mp hzT
    · exact (hgnotC (hcl.2 g (Finset.mem_filter.mpr ⟨hgH, Finset.disjoint_singleton_right.mpr hvg⟩)
        (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))).elim
  -- Sum |terms H C v| + |lost| ≤ |nbrs H v| ≤ 2 * deg H v
  let I := (verts H \ verts D).erase v
  have hpw : (comps D : Set (Finset (Finset α))).PairwiseDisjoint (fun C => terms H C v) :=
    fun C₁ h₁ C₂ h₂ hne' => (comps_pairwiseDisjoint D h₁ h₂ hne').mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisjI : Disjoint ((comps D).biUnion (fun C => terms H C v)) I := by
    rw [Finset.disjoint_left]; intro z hz hzI
    obtain ⟨C, hC, hzT⟩ := Finset.mem_biUnion.mp hz
    have hzD : z ∈ verts D := verts_mono (isClosedIn_of_mem_comps hC).1 (Finset.mem_inter.mp hzT).1
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzI).2).2 hzD
  have hsubN : (comps D).biUnion (fun C => terms H C v) ∪ I ⊆ nbrs H v := by
    apply Finset.union_subset _ (lost_subset_nbrs H v)
    intro z hz; obtain ⟨C, _, hzT⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp hzT).2
  have hcount : 2 * Lc.card + Hc.card + I.card ≤ 2 * deg H v := by
    have h1 := (Finset.card_le_card hsubN).trans (card_nbrs_le hH.1.1 v)
    rw [Finset.card_union_of_disjoint hdisjI, Finset.card_biUnion hpw] at h1
    have h2 : 2 * Lc.card + Hc.card ≤ ∑ C ∈ comps D, (terms H C v).card := by
      rw [← huLH, Finset.sum_union hdisjLH]
      have hL : 2 * Lc.card ≤ ∑ C ∈ Lc, (terms H C v).card := by
        calc 2 * Lc.card = ∑ _C ∈ Lc, 2 := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun C hC => hC_ge2 C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
      have hH_ : Hc.card ≤ ∑ C ∈ Hc, (terms H C v).card := by
        calc Hc.card = ∑ _C ∈ Hc, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun C hC => hC_ge1 C (Finset.mem_filter.mp hC).1
      omega
    omega
  -- Phi sum inequality from lemma2_sum
  have hnn : ∀ C ∈ comps D, 0 ≤ phi C := fun C hC => by
    have hCH : C ⊆ H := (isClosedIn_of_mem_comps hC).1.trans hDG
    have hevC : ev ∉ C := fun h => hvD (mem_verts_of_mem ((isClosedIn_of_mem_comps hC).1 h) hvev)
    exact hH.phi_nonneg_lt (InK.mono hH.1 hCH) (Finset.card_lt_card ⟨hCH, fun h => hevC (h hevH)⟩)
  have hphi_lb : 5 * (Hc.card : ℤ) ≤ ∑ C ∈ comps D, phi C := by
    calc 5 * (Hc.card : ℤ) = ∑ _C ∈ Hc, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ Hc, phi C := Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
      _ ≤ ∑ C ∈ comps D, phi C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C hC _ => hnn C hC)
  have h2 := lemma2_sum hH hv
  have hphiH := hH.phi_le_zero
  dsimp [D, I, Hc] at hcomp_split hcount hphi_lb h2 ⊢
  omega

/-! ## Claim 4.1: Leaf Configuration (`deg v₁ = deg v₂ = 2`) -/

/-- A normalized leaf configuration at a leaf `x` of `H`. -/
structure LeafCfg (H : Finset (Finset α)) (x v₁ v₂ a₁ b₁ a₂ b₂ : α) : Prop where
  mem_e : ({x, v₁, v₂} : Finset α) ∈ H
  deg_x : deg H x = 1
  deg_v₁ : deg H v₁ = 2
  deg_v₂ : deg H v₂ = 2
  mem_e₁ : ({v₁, a₁, b₁} : Finset α) ∈ H
  mem_e₂ : ({v₂, a₂, b₂} : Finset α) ∈ H
  ne_e₁ : ({v₁, a₁, b₁} : Finset α) ≠ {x, v₁, v₂}
  ne_e₂ : ({v₂, a₂, b₂} : Finset α) ≠ {x, v₁, v₂}

/-- **Claim 4.1**: Every leaf `x` of a minimal counterexample `H` lies on an edge `{x, v₁, v₂}`
whose other two vertices both have degree `2`. -/
theorem exists_leafCfg {H : Finset (Finset α)} (hH : MinCounter H) (hleaf : HasLeaf H) :
    ∃ x v₁ v₂ a₁ b₁ a₂ b₂ : α, LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂ := by
  obtain ⟨x, hxV, hdx⟩ := hleaf
  have hL := hH.1.1
  have hx_pos : 0 < (H.filter (x ∈ ·)).card := by unfold deg at hdx; omega
  obtain ⟨e, heF⟩ := Finset.card_pos.mp hx_pos
  obtain ⟨heH, hxe⟩ := Finset.mem_filter.mp heF
  obtain ⟨v₁, v₂, hxv₁, hxv₂, hv₁v₂, rfl⟩ := exists_eq_triple (hL.card3 e heH) hxe
  have huniq_x : ∀ g ∈ H, x ∈ g → g = {x, v₁, v₂} := by
    intro g hg hxg
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hdx
    have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hxg⟩
    have h2 : ({x, v₁, v₂} : Finset α) ∈ ({f} : Finset (Finset α)) := by
      rw [← hf]; exact Finset.mem_filter.mpr ⟨heH, by simp⟩
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have hv₁V : v₁ ∈ verts H := mem_verts_of_mem heH (by simp)
  have hv₂V : v₂ ∈ verts H := mem_verts_of_mem heH (by simp)
  -- Deleting v₁ loses x, so lost ≥ 1, forcing deg H v₁ ≤ 2!
  have hx_lost_v₁ : x ∈ (verts H \ verts (del H {v₁})).erase v₁ := by
    refine Finset.mem_erase.mpr ⟨hxv₁, Finset.mem_sdiff.mpr ⟨hxV, fun h => ?_⟩⟩
    obtain ⟨g, hgD, hxg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hgH, hdisj⟩ := Finset.mem_filter.mp hgD
    have hge := huniq_x g hgH hxg
    rw [hge] at hdisj
    exact Finset.disjoint_left.mp hdisj (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
  have hx_lost_v₂ : x ∈ (verts H \ verts (del H {v₂})).erase v₂ := by
    refine Finset.mem_erase.mpr ⟨hxv₂, Finset.mem_sdiff.mpr ⟨hxV, fun h => ?_⟩⟩
    obtain ⟨g, hgD, hxg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hgH, hdisj⟩ := Finset.mem_filter.mp hgD
    have hge := huniq_x g hgH hxg
    rw [hge] at hdisj
    exact Finset.disjoint_left.mp hdisj (by simp : v₂ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
  have hdv₁_le : deg H v₁ ≤ 2 := by
    have h1 := deg_del_x_ineq hH hv₁V
    have h2 : 1 ≤ ((verts H \ verts (del H {v₁})).erase v₁).card := Finset.one_le_card.mpr ⟨x, hx_lost_v₁⟩
    omega
  have hdv₂_le : deg H v₂ ≤ 2 := by
    have h1 := deg_del_x_ineq hH hv₂V
    have h2 : 1 ≤ ((verts H \ verts (del H {v₂})).erase v₂).card := Finset.one_le_card.mpr ⟨x, hx_lost_v₂⟩
    omega
  have hdv₁_ge : 1 ≤ deg H v₁ := one_le_deg hv₁V
  have hdv₂_ge : 1 ≤ deg H v₂ := one_le_deg hv₂V
  -- Neither v₁ nor v₂ can have degree 1 (else deleting the other loses 2 vertices -> H = {e} ∈ ℰ_leaf!)
  have hno_one : ∀ u w : α, ({x, u, w} : Finset α) ∈ H → u ≠ w → x ≠ u → x ≠ w →
      u ∈ verts H → w ∈ verts H → deg H u = 1 → False := by
    intro u w he' huw hxu hxw huV hwV hdu1
    have huniq_u : ∀ g ∈ H, u ∈ g → g = {x, u, w} := by
      intro g hg hug
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hdu1
      have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hug⟩
      have h2 : ({x, u, w} : Finset α) ∈ ({f} : Finset (Finset α)) := by
        rw [← hf]; exact Finset.mem_filter.mpr ⟨he', by simp⟩
      exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
    have huniq_x' : ∀ g ∈ H, x ∈ g → g = {x, u, w} := by
      intro g hg hxg
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hdx
      have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hxg⟩
      have h2 : ({x, u, w} : Finset α) ∈ ({f} : Finset (Finset α)) := by
        rw [← hf]; exact Finset.mem_filter.mpr ⟨he', by simp⟩
      exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
    have hsub : ({x, u} : Finset α) ⊆ (verts H \ verts (del H {w})).erase w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine Finset.mem_erase.mpr ⟨hxw, Finset.mem_sdiff.mpr ⟨hxV, fun h => ?_⟩⟩
        obtain ⟨g, hgD, hxg⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hgH, hdisj⟩ := Finset.mem_filter.mp hgD
        rw [huniq_x' g hgH hxg] at hdisj
        exact Finset.disjoint_left.mp hdisj (by simp : w ∈ ({z, u, w} : Finset α)) (by simp)
      · rw [Finset.mem_singleton.mp hz]
        refine Finset.mem_erase.mpr ⟨huw, Finset.mem_sdiff.mpr ⟨huV, fun h => ?_⟩⟩
        obtain ⟨g, hgD, hug⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hgH, hdisj⟩ := Finset.mem_filter.mp hgD
        rw [huniq_u g hgH hug] at hdisj
        exact Finset.disjoint_left.mp hdisj (by simp : w ∈ ({x, u, w} : Finset α)) (by simp)
    have h2 : 2 ≤ ((verts H \ verts (del H {w})).erase w).card := by
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hxu] at this
    have hineq := deg_del_x_ineq hH hwV
    have hdw_ge : 1 ≤ deg H w := one_le_deg hwV
    have hdw1 : deg H w = 1 := by omega
    -- All three vertices of {x, u, w} have degree 1, so {x, u, w} is closed in connected H -> H = {{x, u, w}}!
    have huniq_w : ∀ g ∈ H, w ∈ g → g = {x, u, w} := by
      intro g hg hwg
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hdw1
      have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hwg⟩
      have h2 : ({x, u, w} : Finset α) ∈ ({f} : Finset (Finset α)) := by
        rw [← hf]; exact Finset.mem_filter.mpr ⟨he', by simp⟩
      exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
    have hHeq : H = {{x, u, w}} := by
      by_contra hne'
      have hsub' : ({{x, u, w}} : Finset (Finset α)) ⊆ H := Finset.singleton_subset_iff.mpr he'
      have hRne : (H \ {{x, u, w}}).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro h; exact hne' (Finset.Subset.antisymm h hsub')
      have hdisj : Disjoint (verts ({{x, u, w}} : Finset (Finset α))) (verts (H \ {{x, u, w}})) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hz2
        obtain ⟨hgH, hgne⟩ := Finset.mem_sdiff.mp hgR
        have hz' : z ∈ ({x, u, w} : Finset α) := by simpa [verts] using hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        · exact hgne (Finset.mem_singleton.mpr (huniq_x' g hgH hzg))
        · exact hgne (Finset.mem_singleton.mpr (huniq_u g hgH hzg))
        · exact hgne (Finset.mem_singleton.mpr (huniq_w g hgH hzg))
      have hnc := ncomp_union_of_disjoint hdisj
      rw [Finset.union_sdiff_of_subset hsub', hH.ncomp_eq_one] at hnc
      have h1 := one_le_ncomp (fun g hg => InK.edges_nonempty hH.1 g (hsub' hg)) (Finset.singleton_nonempty _)
      have h2' := one_le_ncomp (fun g hg => InK.edges_nonempty hH.1 g (Finset.sdiff_subset hg)) hRne
      omega
    have hgood : Good H := by
      refine ⟨?_, fun _ _ hnotex => ?_⟩
      · rw [hHeq, phi_singleton (hL.card3 _ he')]
      · exact (hnotex (Or.inl (by rw [hHeq, Finset.card_singleton]))).elim
    exact hH.2.1 hgood
  have hdv₁ : deg H v₁ = 2 := by
    by_contra hne
    exact hno_one v₁ v₂ heH hv₁v₂ hxv₁ hxv₂ hv₁V hv₂V (by omega)
  have hdv₂ : deg H v₂ = 2 := by
    by_contra hne
    have he' : ({x, v₂, v₁} : Finset α) ∈ H := by
      have : ({x, v₂, v₁} : Finset α) = {x, v₁, v₂} := by ext z; simp; tauto
      rw [this]; exact heH
    exact hno_one v₂ v₁ he' (Ne.symm hv₁v₂) hxv₂ hxv₁ hv₂V hv₁V (by omega)
  -- Pick the other edge at v₁ and at v₂
  have hne_other : ∀ v ∈ ({x, v₁, v₂} : Finset α), deg H v = 2 →
      ∃ e' ∈ H, v ∈ e' ∧ e' ≠ {x, v₁, v₂} := by
    intro v hv hd
    have hcard : ((H.filter (v ∈ ·)).erase {x, v₁, v₂}).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heH, hv⟩)]; unfold deg at hd; omega
    obtain ⟨e', he'⟩ := Finset.card_pos.mp (by omega : 0 < ((H.filter (v ∈ ·)).erase {x, v₁, v₂}).card)
    obtain ⟨hne', he'F⟩ := Finset.mem_erase.mp he'
    obtain ⟨he'H, hve'⟩ := Finset.mem_filter.mp he'F
    exact ⟨e', he'H, hve', hne'⟩
  obtain ⟨e₁, he₁H, hv₁e₁, hne₁⟩ := hne_other v₁ (by simp) hdv₁
  obtain ⟨e₂, he₂H, hv₂e₂, hne₂⟩ := hne_other v₂ (by simp) hdv₂
  obtain ⟨a₁, b₁, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₁ he₁H) hv₁e₁
  obtain ⟨a₂, b₂, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₂ he₂H) hv₂e₂
  exact ⟨x, v₁, v₂, a₁, b₁, a₂, b₂, ⟨heH, hdx, hdv₁, hdv₂, he₁H, he₂H, hne₁, hne₂⟩⟩

/-! ## Basic structural facts of `LeafCfg` + Claim 4.2 (`S ⊆ verts H₁`, `ncomp H₁ = 1`, `τ(H) = τ(H₁) + 2`) -/

namespace LeafCfg

variable {H : Finset (Finset α)} {x v₁ v₂ a₁ b₁ a₂ b₂ : α}

def H₁ (H : Finset (Finset α)) (v₁ v₂ : α) : Finset (Finset α) := del H {v₁, v₂}

def S (a₁ b₁ a₂ b₂ : α) : Finset α := {a₁, b₁, a₂, b₂}

theorem basic_facts (hL : IsL3 H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    x ≠ v₁ ∧ x ≠ v₂ ∧ v₁ ≠ v₂ ∧
    x ∉ ({v₁, a₁, b₁} : Finset α) ∧ x ∉ ({v₂, a₂, b₂} : Finset α) ∧
    v₂ ∉ ({v₁, a₁, b₁} : Finset α) ∧ v₁ ∉ ({v₂, a₂, b₂} : Finset α) ∧
    ({v₁, a₁, b₁} : Finset α) ≠ {v₂, a₂, b₂} ∧
    a₁ ≠ b₁ ∧ a₂ ≠ b₂ := by
  obtain ⟨hxv₁, hxv₂, hv₁v₂⟩ := triple_ne hL c.mem_e
  obtain ⟨hv₁a₁, hv₁b₁, ha₁b₁⟩ := triple_ne hL c.mem_e₁
  obtain ⟨hv₂a₂, hv₂b₂, ha₂b₂⟩ := triple_ne hL c.mem_e₂
  have huniq_x : ∀ g ∈ H, x ∈ g → g = {x, v₁, v₂} := by
    intro g hg hxg
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp c.deg_x
    have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hxg⟩
    have h2 : ({x, v₁, v₂} : Finset α) ∈ ({f} : Finset (Finset α)) := by
      rw [← hf]; exact Finset.mem_filter.mpr ⟨c.mem_e, by simp⟩
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have hxe₁ : x ∉ ({v₁, a₁, b₁} : Finset α) := fun h => c.ne_e₁ (huniq_x _ c.mem_e₁ h)
  have hxe₂ : x ∉ ({v₂, a₂, b₂} : Finset α) := fun h => c.ne_e₂ (huniq_x _ c.mem_e₂ h)
  have hv₂e₁ : v₂ ∉ ({v₁, a₁, b₁} : Finset α) := fun h =>
    c.ne_e₁ (eq_of_two_common hL c.mem_e₁ c.mem_e hv₁v₂ (by simp) h (by simp) (by simp))
  have hv₁e₂ : v₁ ∉ ({v₂, a₂, b₂} : Finset α) := fun h =>
    c.ne_e₂ (eq_of_two_common hL c.mem_e₂ c.mem_e hv₁v₂ h (by simp) (by simp) (by simp))
  have hne12 : ({v₁, a₁, b₁} : Finset α) ≠ {v₂, a₂, b₂} := fun h =>
    hv₁e₂ (h ▸ by simp)
  exact ⟨hxv₁, hxv₂, hv₁v₂, hxe₁, hxe₂, hv₂e₁, hv₁e₂, hne12, ha₁b₁, ha₂b₂⟩

theorem uniq_x (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) {g : Finset α} (hg : g ∈ H) (hxg : x ∈ g) :
    g = {x, v₁, v₂} := by
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp c.deg_x
  have h1 : g ∈ ({f} : Finset (Finset α)) := by rw [← hf]; exact Finset.mem_filter.mpr ⟨hg, hxg⟩
  have h2 : ({x, v₁, v₂} : Finset α) ∈ ({f} : Finset (Finset α)) := by
    rw [← hf]; exact Finset.mem_filter.mpr ⟨c.mem_e, by simp⟩
  exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm

theorem uniq_v₁ (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) {g : Finset α} (hg : g ∈ H) (hv : v₁ ∈ g) :
    g = {x, v₁, v₂} ∨ g = {v₁, a₁, b₁} := by
  have hsub : ({{x, v₁, v₂}, {v₁, a₁, b₁}} : Finset (Finset α)) ⊆ H.filter (v₁ ∈ ·) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact Finset.mem_filter.mpr ⟨c.mem_e, by simp⟩
    · rw [Finset.mem_singleton.mp hf]; exact Finset.mem_filter.mpr ⟨c.mem_e₁, by simp⟩
  have heq : ({{x, v₁, v₂}, {v₁, a₁, b₁}} : Finset (Finset α)) = H.filter (v₁ ∈ ·) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair c.ne_e₁.symm]; exact le_of_eq c.deg_v₁)
  have hmem : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}} : Finset (Finset α)) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨hg, hv⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

theorem uniq_v₂ (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) {g : Finset α} (hg : g ∈ H) (hv : v₂ ∈ g) :
    g = {x, v₁, v₂} ∨ g = {v₂, a₂, b₂} := by
  have hsub : ({{x, v₁, v₂}, {v₂, a₂, b₂}} : Finset (Finset α)) ⊆ H.filter (v₂ ∈ ·) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact Finset.mem_filter.mpr ⟨c.mem_e, by simp⟩
    · rw [Finset.mem_singleton.mp hf]; exact Finset.mem_filter.mpr ⟨c.mem_e₂, by simp⟩
  have heq : ({{x, v₁, v₂}, {v₂, a₂, b₂}} : Finset (Finset α)) = H.filter (v₂ ∈ ·) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair c.ne_e₂.symm]; exact le_of_eq c.deg_v₂)
  have hmem : g ∈ ({{x, v₁, v₂}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨hg, hv⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

theorem H₁_eq_sdiff (hL : IsL3 H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    H₁ H v₁ v₂ = H \ {{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} := by
  obtain ⟨-, -, -, -, -, hv₂e₁, hv₁e₂, -, -, -⟩ := c.basic_facts hL
  ext g
  simp only [H₁, del, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    Finset.disjoint_insert_right, Finset.disjoint_singleton_right, not_or]
  constructor
  · rintro ⟨hg, h1, h2⟩
    refine ⟨hg, ?_, ?_, ?_⟩
    · rintro rfl; exact h1 (by simp)
    · rintro rfl; exact h1 (by simp)
    · rintro rfl; exact h2 (by simp)
  · rintro ⟨hg, hn0, hn1, hn2⟩
    refine ⟨hg, ?_, ?_⟩
    · intro hv1; rcases c.uniq_v₁ hg hv1 with rfl | rfl; exact hn0 rfl; exact hn1 rfl
    · intro hv2; rcases c.uniq_v₂ hg hv2 with rfl | rfl; exact hn0 rfl; exact hn2 rfl

theorem card_H₁ (hL : IsL3 H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    (H₁ H v₁ v₂).card + 3 = H.card := by
  obtain ⟨-, -, -, -, -, -, -, hne12, -, -⟩ := c.basic_facts hL
  rw [c.H₁_eq_sdiff hL]
  have hsub : ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) ⊆ H := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl; exact c.mem_e; exact c.mem_e₁; exact c.mem_e₂
  have h3 : ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, c.ne_e₁.symm, c.ne_e₂.symm, hne12, rfl⟩
  have h := Finset.card_sdiff_add_card_eq_card hsub
  omega

theorem deg_S_ge_two (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂)
    {s : α} (hs : s ∈ S a₁ b₁ a₂ b₂) : 2 ≤ deg H s := by
  have hL := hH.1.1
  obtain ⟨hxv₁, hxv₂, hv₁v₂, hxe₁, hxe₂, hv₂e₁, hv₁e₂, -, -, -⟩ := c.basic_facts hL
  have hsV : s ∈ verts H := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact mem_verts_of_mem c.mem_e₁ (by simp)
    · exact mem_verts_of_mem c.mem_e₁ (by simp)
    · exact mem_verts_of_mem c.mem_e₂ (by simp)
    · exact mem_verts_of_mem c.mem_e₂ (by simp)
  have hge1 := one_le_deg hsV
  by_contra hlt
  have hds1 : deg H s = 1 := by omega
  -- If s ∈ e₁ has deg 1, deleting v₁ loses BOTH x and s -> 7*2 + 4*2 = 22 > 18!
  have kill : ∀ (v : α) (ev : Finset α), ev ∈ H → v ∈ ev → s ∈ ev → x ≠ v → s ≠ v → s ≠ x →
      x ∈ verts H → v ∈ verts H → (∀ g ∈ H, x ∈ g → v ∈ g) → deg H v = 2 → False := by
    intro v ev hev hvev hsev hxv hsv hsx hxV hvV hxv_all hdv2
    have huniq_s : ∀ g ∈ H, s ∈ g → g = ev := by
      intro g hg hsg
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hds1
      have h1 := Finset.mem_singleton.mp (hf ▸ Finset.mem_filter.mpr ⟨hg, hsg⟩)
      have h2 := Finset.mem_singleton.mp (hf ▸ Finset.mem_filter.mpr ⟨hev, hsev⟩)
      exact h1.trans h2.symm
    have hsub : ({x, s} : Finset α) ⊆ (verts H \ verts (del H {v})).erase v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine Finset.mem_erase.mpr ⟨hxv, Finset.mem_sdiff.mpr ⟨hxV, fun h => ?_⟩⟩
        obtain ⟨g, hgD, hxg⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hgH, hd⟩ := Finset.mem_filter.mp hgD
        exact Finset.disjoint_left.mp hd (hxv_all g hgH hxg) (by simp)
      · rw [Finset.mem_singleton.mp hz]
        refine Finset.mem_erase.mpr ⟨hsv, Finset.mem_sdiff.mpr ⟨hsV, fun h => ?_⟩⟩
        obtain ⟨g, hgD, hsg⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hgH, hd⟩ := Finset.mem_filter.mp hgD
        rw [huniq_s g hgH hsg] at hd
        exact Finset.disjoint_left.mp hd hvev (by simp)
    have h2 : 2 ≤ ((verts H \ verts (del H {v})).erase v).card := by
      have := Finset.card_le_card hsub; rwa [Finset.card_pair (Ne.symm hsx)] at this
    have hineq := deg_del_x_ineq hH hvV
    omega
  have hxV : x ∈ verts H := mem_verts_of_mem c.mem_e (by simp)
  have hv₁V : v₁ ∈ verts H := mem_verts_of_mem c.mem_e (by simp)
  have hv₂V : v₂ ∈ verts H := mem_verts_of_mem c.mem_e (by simp)
  obtain ⟨hv₁a₁, hv₁b₁, -⟩ := triple_ne hL c.mem_e₁
  obtain ⟨hv₂a₂, hv₂b₂, -⟩ := triple_ne hL c.mem_e₂
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact kill v₁ {v₁, s, b₁} c.mem_e₁ (by simp) (by simp) hxv₁ (Ne.symm hv₁a₁)
      (fun h => hxe₁ (h ▸ by simp)) hxV hv₁V (fun g hg hxg => by rw [c.uniq_x hg hxg]; simp) c.deg_v₁
  · exact kill v₁ {v₁, a₁, s} c.mem_e₁ (by simp) (by simp) hxv₁ (Ne.symm hv₁b₁)
      (fun h => hxe₁ (h ▸ by simp)) hxV hv₁V (fun g hg hxg => by rw [c.uniq_x hg hxg]; simp) c.deg_v₁
  · exact kill v₂ {v₂, s, b₂} c.mem_e₂ (by simp) (by simp) hxv₂ (Ne.symm hv₂a₂)
      (fun h => hxe₂ (h ▸ by simp)) hxV hv₂V (fun g hg hxg => by rw [c.uniq_x hg hxg]; simp) c.deg_v₂
  · exact kill v₂ {v₂, a₂, s} c.mem_e₂ (by simp) (by simp) hxv₂ (Ne.symm hv₂b₂)
      (fun h => hxe₂ (h ▸ by simp)) hxV hv₂V (fun g hg hxg => by rw [c.uniq_x hg hxg]; simp) c.deg_v₂

/-- **Claim 4.2**: Every attachment vertex in `S = {a₁, b₁, a₂, b₂}` still lies in `verts H₁`. -/
theorem s_subset_verts_H₁ [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    S a₁ b₁ a₂ b₂ ⊆ verts (H₁ H v₁ v₂) := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  obtain ⟨hxv₁, hxv₂, hv₁v₂, hxe₁, hxe₂, hv₂e₁, hv₁e₂, hne12, ha₁b₁, ha₂b₂⟩ := c.basic_facts hL
  obtain ⟨hv₁a₁, hv₁b₁, -⟩ := triple_ne hL c.mem_e₁
  obtain ⟨hv₂a₂, hv₂b₂, -⟩ := triple_ne hL c.mem_e₂
  intro s hs
  by_contra hsH₁
  have hds := c.deg_S_ge_two hH hs
  -- Since s ∉ verts H₁, every edge of H containing s must be in {{x,v₁,v₂}, {v₁,a₁,b₁}, {v₂,a₂,b₂}}!
  -- And s ∉ {x, v₁, v₂}, so s must lie in BOTH {v₁, a₁, b₁} AND {v₂, a₂, b₂}!
  have hs_not_e : s ∉ ({x, v₁, v₂} : Finset α) := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    push Not
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨fun h => hxe₁ (h ▸ by simp), Ne.symm hv₁a₁, fun h => hv₂e₁ (h ▸ by simp)⟩
    · exact ⟨fun h => hxe₁ (h ▸ by simp), Ne.symm hv₁b₁, fun h => hv₂e₁ (h ▸ by simp)⟩
    · exact ⟨fun h => hxe₂ (h ▸ by simp), fun h => hv₁e₂ (h ▸ by simp), Ne.symm hv₂a₂⟩
    · exact ⟨fun h => hxe₂ (h ▸ by simp), fun h => hv₁e₂ (h ▸ by simp), Ne.symm hv₂b₂⟩
  have hs_edges : H.filter (s ∈ ·) ⊆ {{v₁, a₁, b₁}, {v₂, a₂, b₂}} := by
    intro g hg
    obtain ⟨hgH, hsg⟩ := Finset.mem_filter.mp hg
    by_cases hgH₁ : g ∈ H₁ H v₁ v₂
    · exact (hsH₁ (mem_verts_of_mem hgH₁ hsg)).elim
    · rw [c.H₁_eq_sdiff hL] at hgH₁
      have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
        by_contra hnot; exact hgH₁ (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg3 ⊢
      rcases hg3 with rfl | rfl | rfl
      · exact (hs_not_e hsg).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hs_eq : H.filter (s ∈ ·) = {{v₁, a₁, b₁}, {v₂, a₂, b₂}} :=
    Finset.eq_of_subset_of_card_le hs_edges (by rw [Finset.card_pair hne12]; exact hds)
  have hse₁ : s ∈ ({v₁, a₁, b₁} : Finset α) := (Finset.mem_filter.mp (by rw [hs_eq]; simp : ({v₁, a₁, b₁} : Finset α) ∈ H.filter (s ∈ ·))).2
  have hse₂ : s ∈ ({v₂, a₂, b₂} : Finset α) := (Finset.mem_filter.mp (by rw [hs_eq]; simp : ({v₂, a₂, b₂} : Finset α) ∈ H.filter (s ∈ ·))).2
  -- Extract the other vertices p ∈ {a₁, b₁} \ {s} and q ∈ {a₂, b₂} \ {s}
  have hp_ex : ∃ p, ({v₁, a₁, b₁} : Finset α) = {v₁, s, p} ∧ p ∈ S a₁ b₁ a₂ b₂ ∧ p ≠ s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hse₁
    rcases hse₁ with rfl | rfl | rfl
    · exact (hs_not_e (by simp)).elim
    · exact ⟨b₁, rfl, by simp [S], Ne.symm ha₁b₁⟩
    · exact ⟨a₁, by ext w; simp; tauto, by simp [S], ha₁b₁⟩
  have hq_ex : ∃ q, ({v₂, a₂, b₂} : Finset α) = {v₂, s, q} ∧ q ∈ S a₁ b₁ a₂ b₂ ∧ q ≠ s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hse₂
    rcases hse₂ with rfl | rfl | rfl
    · exact (hs_not_e (by simp)).elim
    · exact ⟨b₂, rfl, by simp [S], Ne.symm ha₂b₂⟩
    · exact ⟨a₂, by ext w; simp; tauto, by simp [S], ha₂b₂⟩
  obtain ⟨p, he₁_eq, hpS, hps⟩ := hp_ex
  obtain ⟨q, he₂_eq, hqS, hqs⟩ := hq_ex
  have hpq : p ≠ q := by
    rintro rfl
    exact hne12 (eq_of_two_common hL c.mem_e₁ c.mem_e₂ hps (he₁_eq ▸ by simp) hse₁ (he₂_eq ▸ by simp) hse₂)
  -- Neither p nor q can be outside verts H₁ (since they are NOT in both e₁ and e₂, so deg ≥ 2 forces an edge in H₁!)
  have hpH₁ : p ∈ verts (H₁ H v₁ v₂) := by
    by_contra hp0
    have hdp := c.deg_S_ge_two hH hpS
    have hpe₂ : p ∉ ({v₂, a₂, b₂} : Finset α) := by
      rw [he₂_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hv₂e₁ (he₁_eq ▸ h ▸ by simp), hps, hpq⟩
    have hpe : p ∉ ({x, v₁, v₂} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxe₁ (he₁_eq ▸ h ▸ by simp),
        fun h => (triple_ne hL (he₁_eq ▸ c.mem_e₁)).2.1 h.symm,
        fun h => hv₂e₁ (he₁_eq ▸ h ▸ by simp)⟩
    have hsub : H.filter (p ∈ ·) ⊆ {{v₁, a₁, b₁}} := by
      intro g hg; obtain ⟨hgH, hpg⟩ := Finset.mem_filter.mp hg
      by_cases hgH₁ : g ∈ H₁ H v₁ v₂
      · exact (hp0 (mem_verts_of_mem hgH₁ hpg)).elim
      · rw [c.H₁_eq_sdiff hL] at hgH₁
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgH₁ (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3 ⊢
        rcases hg3 with rfl | rfl | rfl
        · exact (hpe hpg).elim
        · rfl
        · exact (hpe₂ hpg).elim
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; unfold deg at hdp; omega
  have hqH₁ : q ∈ verts (H₁ H v₁ v₂) := by
    by_contra hq0
    have hdq := c.deg_S_ge_two hH hqS
    have hqe₁ : q ∉ ({v₁, a₁, b₁} : Finset α) := by
      rw [he₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hv₁e₂ (he₂_eq ▸ h ▸ by simp), hqs, Ne.symm hpq⟩
    have hqe : q ∉ ({x, v₁, v₂} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxe₂ (he₂_eq ▸ h ▸ by simp),
        fun h => hv₁e₂ (he₂_eq ▸ h ▸ by simp),
        fun h => (triple_ne hL (he₂_eq ▸ c.mem_e₂)).2.1 h.symm⟩
    have hsub : H.filter (q ∈ ·) ⊆ {{v₂, a₂, b₂}} := by
      intro g hg; obtain ⟨hgH, hqg⟩ := Finset.mem_filter.mp hg
      by_cases hgH₁ : g ∈ H₁ H v₁ v₂
      · exact (hq0 (mem_verts_of_mem hgH₁ hqg)).elim
      · rw [c.H₁_eq_sdiff hL] at hgH₁
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgH₁ (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3 ⊢
        rcases hg3 with rfl | rfl | rfl
        · exact (hqe hqg).elim
        · exact (hqe₁ hqg).elim
        · rfl
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; unfold deg at hdq; omega
  -- Now H₁ has: verts H \ verts H₁ = {x, v₁, v₂, s} (size 4), m(H₁) = m(H) - 3, ncomp H₁ ≤ 2!
  set K := H₁ H v₁ v₂
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hKK : InK K := InK.mono hH.1 hKH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  have h4V : (verts K).card + 4 ≤ (verts H).card := by
    have hdisj4 : Disjoint (verts K) ({x, v₁, v₂, s} : Finset α) := by
      rw [Finset.disjoint_left]; intro z hzK hz4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
      rcases hz4 with rfl | rfl | rfl | rfl
      · obtain ⟨g, hgK, hzg⟩ := Finset.mem_biUnion.mp hzK
        rw [c.uniq_x (hKH hgK) hzg] at hgK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 (by simp : v₁ ∈ ({z, v₁, v₂} : Finset α)) (by simp)
      · obtain ⟨g, hgK, hzg⟩ := Finset.mem_biUnion.mp hzK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 hzg (by simp)
      · obtain ⟨g, hgK, hzg⟩ := Finset.mem_biUnion.mp hzK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 hzg (by simp)
      · exact hsH₁ hzK
    have hsub4 : verts K ∪ {x, v₁, v₂, s} ⊆ verts H := by
      apply Finset.union_subset (verts_mono hKH)
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_verts_of_mem c.mem_e (by simp)
      · exact mem_verts_of_mem c.mem_e (by simp)
      · exact mem_verts_of_mem c.mem_e (by simp)
      · exact mem_verts_of_mem c.mem_e₁ hse₁
    have hc4 : ({x, v₁, v₂, s} : Finset α).card = 4 := by
      have hxs : x ≠ s := fun h => hs_not_e (by rw [← h]; simp)
      have hv1s : v₁ ≠ s := fun h => hs_not_e (by rw [← h]; simp)
      have hv2s : v₂ ≠ s := fun h => hs_not_e (by rw [← h]; simp)
      rw [Finset.card_insert_of_notMem (by simp [hxv₁, hxv₂, hxs]),
        Finset.card_insert_of_notMem (by simp [hv₁v₂, hv1s]),
        Finset.card_pair hv2s]
    have := Finset.card_le_card hsub4
    rw [Finset.card_union_of_disjoint hdisj4, hc4] at this
    exact this
  have hsepK : ∀ g ∈ H, ∀ u ∈ g, u ∈ verts K → u ∉ ({p, q} : Finset α) → g ∈ K := by
    intro g hg u hug huK hupq
    by_contra hgK
    change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
    have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
      by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg3 hupq
    push Not at hupq
    rcases hg3 with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
      rcases hug with rfl | rfl | rfl
      · obtain ⟨f, hfK, hxf⟩ := Finset.mem_biUnion.mp huK
        rw [c.uniq_x (hKH hfK) hxf] at hfK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 (by simp : v₁ ∈ ({u, v₁, v₂} : Finset α)) (by simp)
      · obtain ⟨f, hfK, hvf⟩ := Finset.mem_biUnion.mp huK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 hvf (by simp)
      · obtain ⟨f, hfK, hvf⟩ := Finset.mem_biUnion.mp huK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 hvf (by simp)
    · rw [he₁_eq] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
      rcases hug with rfl | rfl | rfl
      · obtain ⟨f, hfK, hvf⟩ := Finset.mem_biUnion.mp huK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 hvf (by simp)
      · exact hsH₁ huK
      · exact hupq.1 rfl
    · rw [he₂_eq] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
      rcases hug with rfl | rfl | rfl
      · obtain ⟨f, hfK, hvf⟩ := Finset.mem_biUnion.mp huK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 hvf (by simp)
      · exact hsH₁ huK
      · exact hupq.2 rfl
  have hncK_le : ncomp K ≤ 2 := by
    have h1 := ncomp_le_of_sep hKH hsepK hH.ncomp_eq_one (z := p) (by simp) (verts_mono hKH hpH₁)
    have h2 : ({p, q} ∩ verts K).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
    omega
  have hKne : K.Nonempty := by
    obtain ⟨g, hg, -⟩ := Finset.mem_biUnion.mp hpH₁; exact ⟨g, hg⟩
  have hncK_ge : 1 ≤ ncomp K := one_le_ncomp (InK.edges_nonempty hKK) hKne
  -- tau H ≤ tau K + 2 (always: T_K ∪ {v₁, v₂} covers H!), and if tau H ≤ tau K + 1 then phi K < 0!
  have htau_le2 : tau H ≤ tau K + 2 := by
    obtain ⟨TK, hTK, -⟩ := exists_tauSet (InK.edges_nonempty hKK)
    have htr : IsTransversal H (insert v₁ (insert v₂ TK)) := by
      intro g hg
      by_cases hgK : g ∈ K
      · obtain ⟨z, hz⟩ := hTK.1 g hgK; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)⟩⟩
      · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
        rcases hg3 with rfl | rfl | rfl
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    calc tau H ≤ (insert v₁ (insert v₂ TK)).card := tau_le_card htr
      _ ≤ (insert v₂ TK).card + 1 := Finset.card_insert_le _ _
      _ ≤ TK.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = tau K + 2 := by rw [hTK.2]
  have hphiK_nn : 0 ≤ phi K := hH.phi_nonneg_lt hKK (by omega)
  have htau_ge2 : tau K + 2 ≤ tau H := by
    by_contra hlt
    have hphiH := hH.phi_le_zero
    have hncH := hH.ncomp_eq_one
    unfold phi at hphiH hphiK_nn
    omega
  -- Hence NO τ-set of K contains p or q!
  have hno_p : ∀ T : Finset α, IsTauSet K T → p ∉ T := by
    intro T hT hpT
    have htr : IsTransversal H (insert v₂ T) := by
      intro g hg
      by_cases hgK : g ∈ K
      · obtain ⟨z, hz⟩ := hT.1 g hgK; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
      · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
        rcases hg3 with rfl | rfl | rfl
        · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨p, Finset.mem_inter.mpr ⟨he₁_eq ▸ by simp, Finset.mem_insert_of_mem hpT⟩⟩
        · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
    have hle := (tau_le_card htr).trans (Finset.card_insert_le _ _)
    rw [hT.2] at hle; omega
  have hno_q : ∀ T : Finset α, IsTauSet K T → q ∉ T := by
    intro T hT hqT
    have htr : IsTransversal H (insert v₁ T) := by
      intro g hg
      by_cases hgK : g ∈ K
      · obtain ⟨z, hz⟩ := hT.1 g hgK; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
      · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
        rcases hg3 with rfl | rfl | rfl
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨q, Finset.mem_inter.mpr ⟨he₂_eq ▸ by simp, Finset.mem_insert_of_mem hqT⟩⟩
    have hle := (tau_le_card htr).trans (Finset.card_insert_le _ _)
    rw [hT.2] at hle; omega
  -- Every component C of K meets {p, q} (since ncomp H = 1 and hsepK) -> by lemma1a, phi C ≥ 5!
  have hphiK_le : phi K ≤ 4 + (ncomp K : ℤ) := by
    have hphiH := hH.phi_le_zero
    have hncH := hH.ncomp_eq_one
    unfold phi at hphiH ⊢
    omega
  have hcomp_ge5 : ∀ C ∈ comps K, 5 ≤ phi C := by
    intro C hC
    have hcl := isClosedIn_of_mem_comps hC
    have hCK : C ⊆ K := hcl.1
    have hCH : C ⊆ H := hCK.trans hKH
    -- C must contain p or q (else C is closed in H!)
    have hpqC : p ∈ verts C ∨ q ∈ verts C := by
      by_contra hnone
      push Not at hnone
      have hCclH : IsClosedIn H C := by
        refine ⟨hCH, fun g hg hmeet => ?_⟩
        obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hmeet
        have hupq : u ∉ ({p, q} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnone.1 (h ▸ huC), fun h => hnone.2 (h ▸ huC)⟩
        exact hcl.2 g (hsepK g hg u hug (verts_mono hCK huC) hupq) hmeet
      have hdisj : Disjoint (verts C) (verts (H \ C)) := by
        rw [Finset.disjoint_left]; intro z hzC hzR
        obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
        exact (Finset.mem_sdiff.mp hgR).2 (hCclH.2 g (Finset.mem_sdiff.mp hgR).1
          (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))
      have hnc := ncomp_union_of_disjoint hdisj
      rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hC] at hnc
      have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hCK h)).2 (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
      have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg))
        ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
      omega
    -- Any τ-set of C extends to a τ-set of K (by adding τ-sets of K \ C)!
    have hno_in_C : ∀ z ∈ verts C, (∀ T, IsTauSet K T → z ∉ T) → ∀ TC, IsTauSet C TC → z ∉ TC := by
      intro z _ hnoK TC hTC hzTC
      have hdisj : Disjoint (verts C) (verts (K \ C)) := by
        rw [Finset.disjoint_left]; intro u huC huR
        obtain ⟨g, hgR, hug⟩ := Finset.mem_biUnion.mp huR
        exact (Finset.mem_sdiff.mp hgR).2 (hcl.2 g (Finset.mem_sdiff.mp hgR).1
          (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩))
      obtain ⟨TR, hTR, -⟩ := exists_tauSet (fun g hg => hne g (hKH (Finset.sdiff_subset hg)))
      have htau_split := tau_union_of_disjoint (fun g hg => hne g (hCH hg))
        (fun g hg => hne g (hKH (Finset.sdiff_subset hg))) hdisj
      rw [Finset.union_sdiff_of_subset hCK] at htau_split
      have htrK : IsTransversal K (TC ∪ TR) := by
        intro g hg
        by_cases hgC : g ∈ C
        · obtain ⟨u, hu⟩ := hTC.1 g hgC; obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
          exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_left _ huT⟩⟩
        · obtain ⟨u, hu⟩ := hTR.1 g (Finset.mem_sdiff.mpr ⟨hg, hgC⟩); obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
          exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_right _ huT⟩⟩
      have hcard_le : (TC ∪ TR).card ≤ tau K := by
        calc (TC ∪ TR).card ≤ TC.card + TR.card := Finset.card_union_le _ _
          _ = tau C + tau (K \ C) := by rw [hTC.2, hTR.2]
          _ = tau K := htau_split.symm
      have hcard_eq : (TC ∪ TR).card = tau K := le_antisymm hcard_le (tau_le_card htrK)
      exact hnoK (TC ∪ TR) ⟨htrK, hcard_eq⟩ (Finset.mem_union_left _ hzTC)
    rcases hpqC with hpC | hqC
    · exact lemma1a hH (InK.mono hKK hCK) (ncomp_of_mem_comps hC)
        (le_trans (Finset.card_le_card hCK) (by omega)) hpC (hno_in_C p hpC hno_p)
    · exact lemma1a hH (InK.mono hKK hCK) (ncomp_of_mem_comps hC)
        (le_trans (Finset.card_le_card hCK) (by omega)) hqC (hno_in_C q hqC hno_q)
  have hncK1 : ncomp K = 1 := by
    have hsum : 5 * ((comps K).card : ℤ) ≤ phi K := by
      rw [phi_eq_sum_comps (InK.edges_nonempty hKK)]
      calc 5 * ((comps K).card : ℤ) = ∑ _C ∈ comps K, (5 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ C ∈ comps K, phi C := Finset.sum_le_sum fun C hC => hcomp_ge5 C hC
    rw [← ncomp_eq_card_comps] at hsum
    omega
  have hphiK5 : phi K ≤ 5 := by omega
  -- If p and q are non-adjacent in K, lemma1b gives 7 ≤ phi K ≤ 5, contradiction!
  by_cases hadj : ∃ f ∈ K, p ∈ f ∧ q ∈ f
  · obtain ⟨f, hfK, hpf, hqf⟩ := hadj
    -- Deleting p from K loses no τ (tau (del K {p}) = tau K), and Phi drops by ≥ 4 + deg K p + 4 * lost!
    have hdel_tight : ∀ y ∈ verts K, (∀ T, IsTauSet K T → y ∉ T) →
        deg K y = 1 ∧ ((verts K \ verts (del K {y})).erase y).card = 0 := by
      intro y hyK hnoy
      have htau_eq := tau_del_of_forced (InK.edges_nonempty hKK) hnoy
      have hdv := card_verts_del hyK
      have hde := card_eq_card_del_add_deg K y
      have hdn := ncomp_del_add_lost_le hncK1 hyK
      have hdb := card_nbrs_le hKK.1 y
      have hd1 := one_le_deg hyK
      have hlt' : (del K {y}).card < H.card := by omega
      have hsub : del K {y} ⊆ K := Finset.filter_subset _ _
      have hnn := hH.phi_nonneg_lt (InK.mono hKK hsub) hlt'
      unfold phi at hnn hphiK5
      rw [htau_eq] at hnn
      rw [hncK1] at hphiK5
      omega
    obtain ⟨hdp1, hlp0⟩ := hdel_tight p hpH₁ hno_p
    obtain ⟨hdq1, -⟩ := hdel_tight q hqH₁ hno_q
    -- Since deg K q = 1 and q ∈ f ∈ K, deleting p deletes f, so q is LOST in del K {p}!
    have hq_lost : q ∈ (verts K \ verts (del K {p})).erase p := by
      refine Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_sdiff.mpr ⟨hqH₁, fun h => ?_⟩⟩
      obtain ⟨g, hgD, hqg⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hgK, hd⟩ := Finset.mem_filter.mp hgD
      obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hdq1
      have h1 := Finset.mem_singleton.mp (hf₀ ▸ Finset.mem_filter.mpr ⟨hgK, hqg⟩)
      have h2 := Finset.mem_singleton.mp (hf₀ ▸ Finset.mem_filter.mpr ⟨hfK, hqf⟩)
      rw [h1.trans h2.symm] at hd
      exact Finset.disjoint_left.mp hd hpf (by simp)
    have hpos : 0 < ((verts K \ verts (del K {p})).erase p).card := Finset.card_pos.mpr ⟨q, hq_lost⟩
    omega
  · push Not at hadj
    have h7 := lemma1b hH hKK hncK1 (by omega) hpH₁ hqH₁ hpq (fun f hf ⟨hp, hq⟩ => hadj f hf hp hq) hno_p hno_q
    omega

theorem verts_H₁_eq [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    verts (H₁ H v₁ v₂) = verts H \ {x, v₁, v₂} ∧ (verts (H₁ H v₁ v₂)).card + 3 = (verts H).card := by
  have hL := hH.1.1
  obtain ⟨hxv₁, hxv₂, hv₁v₂, hxe₁, hxe₂, hv₂e₁, hv₁e₂, -, -, -⟩ := c.basic_facts hL
  have hS := c.s_subset_verts_H₁ hH
  have hKH : H₁ H v₁ v₂ ⊆ H := Finset.filter_subset _ _
  have heq : verts (H₁ H v₁ v₂) = verts H \ {x, v₁, v₂} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hu
      refine ⟨verts_mono hKH hu, ?_, ?_, ?_⟩
      · rintro rfl
        obtain ⟨g, hgK, hxg⟩ := Finset.mem_biUnion.mp hu
        rw [c.uniq_x (hKH hgK) hxg] at hgK
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 (by simp : v₁ ∈ ({u, v₁, v₂} : Finset α)) (by simp)
      · rintro rfl
        obtain ⟨g, hgK, hvg⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 hvg (by simp)
      · rintro rfl
        obtain ⟨g, hgK, hvg⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgK).2 hvg (by simp)
    · rintro ⟨huH, hux, huv₁, huv₂⟩
      obtain ⟨g, hgH, hug⟩ := Finset.mem_biUnion.mp huH
      by_cases hgK : g ∈ H₁ H v₁ v₂
      · exact mem_verts_of_mem hgK hug
      · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
        dsimp only [id] at hug
        rcases hg3 with h | h | h
        · rw [h] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
          rcases hug with rfl | rfl | rfl <;> contradiction
        · rw [h] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
          rcases hug with rfl | rfl | rfl
          · contradiction
          · exact hS (by simp [S])
          · exact hS (by simp [S])
        · rw [h] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
          rcases hug with rfl | rfl | rfl
          · contradiction
          · exact hS (by simp [S])
          · exact hS (by simp [S])
  have hsub3 : ({x, v₁, v₂} : Finset α) ⊆ verts H := by
    intro u hu; exact mem_verts_of_mem c.mem_e hu
  have hc3 : ({x, v₁, v₂} : Finset α).card = 3 := hL.card3 _ c.mem_e
  have hcard := Finset.card_sdiff_add_card_eq_card hsub3
  rw [← heq, hc3] at hcard
  exact ⟨heq, hcard⟩

theorem H₁_conn_and_tau [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    ncomp (H₁ H v₁ v₂) = 1 ∧ tau H = tau (H₁ H v₁ v₂) + 2 := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  set K := H₁ H v₁ v₂
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hKK : InK K := InK.mono hH.1 hKH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  obtain ⟨hVK_eq, hnK⟩ : verts K = verts H \ {x, v₁, v₂} ∧ (verts K).card + 3 = (verts H).card := c.verts_H₁_eq hH
  have hS : S a₁ b₁ a₂ b₂ ⊆ verts K := c.s_subset_verts_H₁ hH
  have hsepK : ∀ g ∈ H, ∀ u ∈ g, u ∈ verts K → u ∉ S a₁ b₁ a₂ b₂ → g ∈ K := by
    intro g hg u hug huK huS
    by_contra hgK
    change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
    have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
      by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
    rcases hg3 with rfl | rfl | rfl
    · rw [hVK_eq] at huK; exact (Finset.mem_sdiff.mp huK).2 hug
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
      rcases hug with rfl | rfl | rfl
      · rw [hVK_eq] at huK; exact (Finset.mem_sdiff.mp huK).2 (by simp)
      · exact huS (by simp [S])
      · exact huS (by simp [S])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
      rcases hug with rfl | rfl | rfl
      · rw [hVK_eq] at huK; exact (Finset.mem_sdiff.mp huK).2 (by simp)
      · exact huS (by simp [S])
      · exact huS (by simp [S])
  have hnc_le4 : ncomp K ≤ 4 := by
    have h1 := ncomp_le_of_sep hKH hsepK hH.ncomp_eq_one (z := a₁) (by simp [S])
      (mem_verts_of_mem c.mem_e₁ (by simp))
    have h2 : (S a₁ b₁ a₂ b₂ ∩ verts K).card ≤ 4 := by
      calc (S a₁ b₁ a₂ b₂ ∩ verts K).card ≤ (S a₁ b₁ a₂ b₂).card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ 4 := by
          unfold S
          calc ({a₁, b₁, a₂, b₂} : Finset α).card ≤ ({b₁, a₂, b₂} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({a₂, b₂} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
            _ = 4 := rfl
    omega
  have htau_le2 : tau H ≤ tau K + 2 := by
    obtain ⟨TK, hTK, -⟩ := exists_tauSet (InK.edges_nonempty hKK)
    have htr : IsTransversal H (insert v₁ (insert v₂ TK)) := by
      intro g hg
      by_cases hgK : g ∈ K
      · obtain ⟨z, hz⟩ := hTK.1 g hgK; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)⟩⟩
      · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
        have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
          by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
        rcases hg3 with rfl | rfl | rfl
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    calc tau H ≤ (insert v₁ (insert v₂ TK)).card := tau_le_card htr
      _ ≤ (insert v₂ TK).card + 1 := Finset.card_insert_le _ _
      _ ≤ TK.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = tau K + 2 := by rw [hTK.2]
  have hphiK_nn : 0 ≤ phi K := hH.phi_nonneg_lt hKK (by omega)
  have htau_eq : tau H = tau K + 2 := by
    by_contra hne'
    have hphiH := hH.phi_le_zero
    have hncH := hH.ncomp_eq_one
    unfold phi at hphiH hphiK_nn
    omega
  -- No vertex of S belongs to any τ-set of K
  have hno_S : ∀ s ∈ S a₁ b₁ a₂ b₂, ∀ T : Finset α, IsTauSet K T → s ∉ T := by
    intro s hs T hT hsT
    have cover : ∀ v_add : α, v_add ∈ ({x, v₁, v₂} : Finset α) →
        (v_add ∈ ({v₁, a₁, b₁} : Finset α) ∨ s ∈ ({v₁, a₁, b₁} : Finset α)) →
        (v_add ∈ ({v₂, a₂, b₂} : Finset α) ∨ s ∈ ({v₂, a₂, b₂} : Finset α)) → False := by
      intro v_add hv0 hv1 hv2
      have htr : IsTransversal H (insert v_add T) := by
        intro g hg
        by_cases hgK : g ∈ K
        · obtain ⟨z, hz⟩ := hT.1 g hgK; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
        · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact ⟨v_add, Finset.mem_inter.mpr ⟨hv0, Finset.mem_insert_self _ _⟩⟩
          · rcases hv1 with h | h
            · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
            · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsT⟩⟩
          · rcases hv2 with h | h
            · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
            · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsT⟩⟩
      have hle := (tau_le_card htr).trans (Finset.card_insert_le _ _)
      rw [hT.2] at hle; omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact cover v₂ (by simp) (Or.inr (by simp)) (Or.inl (by simp))
    · exact cover v₂ (by simp) (Or.inr (by simp)) (Or.inl (by simp))
    · exact cover v₁ (by simp) (Or.inl (by simp)) (Or.inr (by simp))
    · exact cover v₁ (by simp) (Or.inl (by simp)) (Or.inr (by simp))
  -- Every component C of K meets S -> by lemma1a, phi C ≥ 5!
  have hcomp_ge5 : ∀ C ∈ comps K, 5 ≤ phi C := by
    intro C hC
    have hcl := isClosedIn_of_mem_comps hC
    have hCK : C ⊆ K := hcl.1
    have hCH : C ⊆ H := hCK.trans hKH
    have hSC : ∃ s ∈ S a₁ b₁ a₂ b₂, s ∈ verts C := by
      by_contra hnone; push Not at hnone
      have hCclH : IsClosedIn H C := by
        refine ⟨hCH, fun g hg hmeet => ?_⟩
        obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hmeet
        exact hcl.2 g (hsepK g hg u hug (verts_mono hCK huC) (fun huS => hnone u huS huC)) hmeet
      have hdisj : Disjoint (verts C) (verts (H \ C)) := by
        rw [Finset.disjoint_left]; intro z hzC hzR
        obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
        exact (Finset.mem_sdiff.mp hgR).2 (hCclH.2 g (Finset.mem_sdiff.mp hgR).1
          (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))
      have hnc := ncomp_union_of_disjoint hdisj
      rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hC] at hnc
      have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hCK h)).2 (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
      have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg))
        ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
      omega
    obtain ⟨s, hsS, hsC⟩ := hSC
    refine lemma1a hH (InK.mono hKK hCK) (ncomp_of_mem_comps hC)
      (le_trans (Finset.card_le_card hCK) (by omega)) hsC ?_
    intro TC hTC hsTC
    have hdisj : Disjoint (verts C) (verts (K \ C)) := by
      rw [Finset.disjoint_left]; intro u huC huR
      obtain ⟨g, hgR, hug⟩ := Finset.mem_biUnion.mp huR
      exact (Finset.mem_sdiff.mp hgR).2 (hcl.2 g (Finset.mem_sdiff.mp hgR).1
        (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩))
    obtain ⟨TR, hTR, -⟩ := exists_tauSet (fun g hg => hne g (hKH (Finset.sdiff_subset hg)))
    have htau_split := tau_union_of_disjoint (fun g hg => hne g (hCH hg))
      (fun g hg => hne g (hKH (Finset.sdiff_subset hg))) hdisj
    rw [Finset.union_sdiff_of_subset hCK] at htau_split
    have htrK : IsTransversal K (TC ∪ TR) := by
      intro g hg
      by_cases hgC : g ∈ C
      · obtain ⟨u, hu⟩ := hTC.1 g hgC; obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_left _ huT⟩⟩
      · obtain ⟨u, hu⟩ := hTR.1 g (Finset.mem_sdiff.mpr ⟨hg, hgC⟩); obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_right _ huT⟩⟩
    have hcard_eq : (TC ∪ TR).card = tau K := le_antisymm
      ((Finset.card_union_le _ _).trans (by rw [hTC.2, hTR.2, htau_split])) (tau_le_card htrK)
    exact hno_S s hsS (TC ∪ TR) ⟨htrK, hcard_eq⟩ (Finset.mem_union_left _ hsTC)
  have hKne : K.Nonempty := by
    obtain ⟨g, hg, -⟩ := Finset.mem_biUnion.mp (hS (show a₁ ∈ S a₁ b₁ a₂ b₂ by simp [S])); exact ⟨g, hg⟩
  have hnc_ge1 : 1 ≤ ncomp K := one_le_ncomp (InK.edges_nonempty hKK) hKne
  have hsum : 5 * ((comps K).card : ℤ) ≤ phi K := by
    rw [phi_eq_sum_comps (InK.edges_nonempty hKK)]
    calc 5 * ((comps K).card : ℤ) = ∑ _C ∈ comps K, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ comps K, phi C := Finset.sum_le_sum fun C hC => hcomp_ge5 C hC
  rw [← ncomp_eq_card_comps] at hsum
  have hphiK_ub : phi K ≤ 7 + (ncomp K : ℤ) := by
    have hphiH := hH.phi_le_zero; have hncH := hH.ncomp_eq_one
    unfold phi at hphiH ⊢; omega
  exact ⟨by omega, htau_eq⟩

/-! ## Claim 4.3: No edge of `H₁` meets `S` in `≥ 2` vertices -/

theorem no_edge_two_in_S [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    ∀ f ∈ H₁ H v₁ v₂, (f ∩ S a₁ b₁ a₂ b₂).card ≤ 1 := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  set K := H₁ H v₁ v₂
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hKK : InK K := InK.mono hH.1 hKH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  obtain ⟨hVK_eq, hnK⟩ : verts K = verts H \ {x, v₁, v₂} ∧ (verts K).card + 3 = (verts H).card := c.verts_H₁_eq hH
  obtain ⟨-, -, -, -, -, -, -, -, ha₁b₁, ha₂b₂⟩ := c.basic_facts hL
  intro f hfK
  by_contra hgt
  have h2 : 1 < (f ∩ S a₁ b₁ a₂ b₂).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hpf, hpS⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqf, hqS⟩ := Finset.mem_inter.mp hq
  have hfH : f ∈ H := hKH hfK
  have hfe₁ : f ≠ {v₁, a₁, b₁} := fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 (h ▸ by simp : v₁ ∈ f) (by simp)
  have hfe₂ : f ≠ {v₂, a₂, b₂} := fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp hfK).2 (h ▸ by simp : v₂ ∈ f) (by simp)
  -- By linearity with e₁ and e₂, {p, q} cannot both be in {a₁, b₁} and cannot both be in {a₂, b₂}!
  have hnot_both1 : ¬ (p ∈ ({a₁, b₁} : Finset α) ∧ q ∈ ({a₁, b₁} : Finset α)) := by
    rintro ⟨hp1, hq1⟩
    exact hfe₁ (eq_of_two_common hL hfH c.mem_e₁ hpq hpf hqf
      (Finset.mem_insert_of_mem hp1) (Finset.mem_insert_of_mem hq1))
  have hnot_both2 : ¬ (p ∈ ({a₂, b₂} : Finset α) ∧ q ∈ ({a₂, b₂} : Finset α)) := by
    rintro ⟨hp2, hq2⟩
    exact hfe₂ (eq_of_two_common hL hfH c.mem_e₂ hpq hpf hqf
      (Finset.mem_insert_of_mem hp2) (Finset.mem_insert_of_mem hq2))
  -- Therefore one of {p, q} lies in {a₁, b₁} and the other lies in {a₂, b₂}!
  have hpq_cover : (p ∈ ({v₁, a₁, b₁} : Finset α) ∧ q ∈ ({v₂, a₂, b₂} : Finset α)) ∨
      (q ∈ ({v₁, a₁, b₁} : Finset α) ∧ p ∈ ({v₂, a₂, b₂} : Finset α)) := by
    have h1 : p ∈ ({a₁, b₁} : Finset α) ∨ p ∈ ({a₂, b₂} : Finset α) := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpS ⊢; tauto
    have h2 : q ∈ ({a₁, b₁} : Finset α) ∨ q ∈ ({a₂, b₂} : Finset α) := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS ⊢; tauto
    rcases h1 with hp1 | hp2 <;> rcases h2 with hq1 | hq2
    · exact (hnot_both1 ⟨hp1, hq1⟩).elim
    · exact Or.inl ⟨Finset.mem_insert_of_mem hp1, Finset.mem_insert_of_mem hq2⟩
    · exact Or.inr ⟨Finset.mem_insert_of_mem hq1, Finset.mem_insert_of_mem hp2⟩
    · exact (hnot_both2 ⟨hp2, hq2⟩).elim
  -- Build H' = insert {p, q, w} (K.erase f) with fresh w ∉ verts H!
  obtain ⟨w, hwH⟩ := Infinite.exists_notMem_finset (verts H)
  let D := K.erase f
  let fnew : Finset α := {p, q, w}
  let H' := insert fnew D
  have hDK : D ⊆ K := Finset.erase_subset f K
  have hDH : D ⊆ H := hDK.trans hKH
  have hDK_inK : InK D := InK.mono hKK hDK
  have hwD : w ∉ verts D := fun h => hwH (verts_mono hDH h)
  have hwp : w ≠ p := fun h => hwH (h ▸ mem_verts_of_mem hfH hpf)
  have hwq : w ≠ q := fun h => hwH (h ▸ mem_verts_of_mem hfH hqf)
  have hfnew_card : fnew.card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, w, hpq, Ne.symm hwp, Ne.symm hwq, rfl⟩
  have hfnew_not_D : fnew ∉ D := fun h => hwD (mem_verts_of_mem h (by simp [fnew]))
  have hL' : IsL3 H' := by
    apply IsL3_insert hDK_inK.1 hfnew_card
    intro g hgD
    obtain ⟨hgf, hgK⟩ := Finset.mem_erase.mp hgD
    have hwg : w ∉ g := fun h => hwD (mem_verts_of_mem hgD h)
    rw [Finset.card_le_one]
    intro u hu v hv
    obtain ⟨hug, huf⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvg, hvf⟩ := Finset.mem_inter.mp hv
    simp only [fnew, Finset.mem_insert, Finset.mem_singleton] at huf hvf
    rcases huf with rfl | rfl | rfl <;> rcases hvf with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact (hwg hug).elim
      | exact (hwg hvg).elim
      | exact (hgf (eq_of_two_common hL (hKH hgK) hfH hpq hug hvg hpf hqf)).elim
      | exact (hgf (eq_of_two_common hL (hKH hgK) hfH (Ne.symm hpq) hug hvg hqf hpf)).elim
  have hH'_inK : InK H' := ⟨hL',
    F7Free_insert_of_fresh hDK_inK.2.1 (by simp [fnew]) hwD,
    No3Reg_insert_of_fresh hDK_inK.2.2 (by simp [fnew]) hwD⟩
  -- Edge count: H'.card + 3 = H.card
  have hmH' : H'.card + 3 = H.card := by
    dsimp only [H', D]
    rw [Finset.card_insert_of_notMem hfnew_not_D, Finset.card_erase_add_one (show f ∈ K from hfK)]
    exact hmK
  -- Transversal bound: tau H ≤ tau H' + 1!
  have htau' : tau H ≤ tau H' + 1 := by
    obtain ⟨T', hT', -⟩ := exists_tauSet (InK.edges_nonempty hH'_inK)
    -- If w ∈ T', swap w for p; then T₀ hits D and contains p or q!
    let T₀ := if w ∈ T' then insert p (T'.erase w) else T'
    have hT₀_card : T₀.card ≤ T'.card := by
      dsimp [T₀]; split_ifs with hwT
      · calc (insert p (T'.erase w)).card ≤ (T'.erase w).card + 1 := Finset.card_insert_le _ _
          _ = T'.card := Finset.card_erase_add_one hwT
      · exact le_rfl
    have hT₀_D : IsTransversal D T₀ := by
      intro g hgD
      obtain ⟨z, hz⟩ := hT'.1 g (Finset.mem_insert_of_mem hgD)
      obtain ⟨hzg, hzT'⟩ := Finset.mem_inter.mp hz
      have hzw : z ≠ w := fun h => hwD (mem_verts_of_mem hgD (h ▸ hzg))
      refine ⟨z, Finset.mem_inter.mpr ⟨hzg, ?_⟩⟩
      dsimp [T₀]; split_ifs with hwT
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzw, hzT'⟩)
      · exact hzT'
    have hT₀_pq : p ∈ T₀ ∨ q ∈ T₀ := by
      obtain ⟨z, hz⟩ := hT'.1 fnew (Finset.mem_insert_self _ _)
      obtain ⟨hzf, hzT'⟩ := Finset.mem_inter.mp hz
      simp only [fnew, Finset.mem_insert, Finset.mem_singleton] at hzf
      dsimp [T₀]; split_ifs with hwT
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hzf with rfl | rfl | rfl
        · exact Or.inl hzT'
        · exact Or.inr hzT'
        · exact (hwT hzT').elim
    have hit_all : ∀ (v_add : α) (s : α), s ∈ T₀ → s ∈ f → v_add ∈ ({x, v₁, v₂} : Finset α) →
        (v_add ∈ ({v₁, a₁, b₁} : Finset α) ∨ s ∈ ({v₁, a₁, b₁} : Finset α)) →
        (v_add ∈ ({v₂, a₂, b₂} : Finset α) ∨ s ∈ ({v₂, a₂, b₂} : Finset α)) → tau H ≤ tau H' + 1 := by
      intro v_add s hsT hsf hv0 hv1 hv2
      have htr : IsTransversal H (insert v_add T₀) := by
        intro g hg
        by_cases hgD : g ∈ D
        · obtain ⟨z, hz⟩ := hT₀_D g hgD; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
        · by_cases hgf : g = f
          · rw [hgf]; exact ⟨s, Finset.mem_inter.mpr ⟨hsf, Finset.mem_insert_of_mem hsT⟩⟩
          · have hgnotK : g ∉ K := fun hgK => hgD (Finset.mem_erase.mpr ⟨hgf, hgK⟩)
            change g ∉ H₁ H v₁ v₂ at hgnotK; rw [c.H₁_eq_sdiff hL] at hgnotK
            have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
              by_contra hnot; exact hgnotK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
            rcases hg3 with rfl | rfl | rfl
            · exact ⟨v_add, Finset.mem_inter.mpr ⟨hv0, Finset.mem_insert_self _ _⟩⟩
            · rcases hv1 with h | h
              · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
              · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsT⟩⟩
            · rcases hv2 with h | h
              · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
              · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsT⟩⟩
      calc tau H ≤ (insert v_add T₀).card := tau_le_card htr
        _ ≤ T₀.card + 1 := Finset.card_insert_le _ _
        _ ≤ T'.card + 1 := Nat.add_le_add_right hT₀_card 1
        _ = tau H' + 1 := by rw [hT'.2]
    rcases hpq_cover with ⟨hp1, hq2⟩ | ⟨hq1, hp2⟩
    · rcases hT₀_pq with hpT | hqT
      · exact hit_all v₂ p hpT hpf (by simp) (Or.inr hp1) (Or.inl (by simp))
      · exact hit_all v₁ q hqT hqf (by simp) (Or.inl (by simp)) (Or.inr hq2)
    · rcases hT₀_pq with hpT | hqT
      · exact hit_all v₁ p hpT hpf (by simp) (Or.inl (by simp)) (Or.inr hp2)
      · exact hit_all v₂ q hqT hqf (by simp) (Or.inr hq1) (Or.inl (by simp))
  -- Vertex count: verts H' = insert w (verts D ∪ {p, q}), so (verts H').card + 2 ≤ (verts H).card!
  have hnH' : (verts H').card + 2 ≤ (verts H).card := by
    have hsub : verts H' ⊆ insert w (verts K) := by
      intro z hz
      rw [verts_insert] at hz
      rcases Finset.mem_union.mp hz with hzf | hzD
      · simp only [fnew, Finset.mem_insert, Finset.mem_singleton] at hzf
        rcases hzf with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (mem_verts_of_mem hfK hpf)
        · exact Finset.mem_insert_of_mem (mem_verts_of_mem hfK hqf)
        · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (verts_mono hDK hzD)
    have h1 := Finset.card_le_card hsub
    have hwK : w ∉ verts K := fun h => hwH (verts_mono hKH h)
    rw [Finset.card_insert_of_notMem hwK] at h1
    omega
  -- Count light components of H': at most 2! (C₀ = compOf H' w plus at most 1 other!)
  -- Every component C ∈ comps H' with C ≠ compOf H' w is a component of D whose boundary in H lies in B = (S \ {p, q}) ∪ (f \ {p, q}) of card ≤ 3!
  let C₀ := compOf H' w
  have hC₀_mem : C₀ ∈ comps H' := mem_comps.mpr ⟨w, mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp [fnew]), rfl⟩
  let B := (S a₁ b₁ a₂ b₂ \ {p, q}) ∪ (f \ {p, q})
  have hB_card : B.card ≤ 3 := by
    have hSpq : ({p, q} : Finset α) ⊆ S a₁ b₁ a₂ b₂ := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz; exact hpS; rw [Finset.mem_singleton.mp hz]; exact hqS
    have hfpq : ({p, q} : Finset α) ⊆ f := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz; exact hpf; rw [Finset.mem_singleton.mp hz]; exact hqf
    have hS4 : (S a₁ b₁ a₂ b₂).card ≤ 4 := by
      unfold S
      calc ({a₁, b₁, a₂, b₂} : Finset α).card ≤ ({b₁, a₂, b₂} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a₂, b₂} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        _ = 4 := rfl
    have h1 := Finset.card_sdiff_add_card_eq_card hSpq
    have h2 := Finset.card_sdiff_add_card_eq_card hfpq
    rw [Finset.card_pair hpq] at h1 h2
    rw [hL.card3 f hfH] at h2
    have h3 := Finset.card_union_le (S a₁ b₁ a₂ b₂ \ {p, q}) (f \ {p, q})
    dsimp [B]; omega
  -- Every light C ∈ (comps H').erase C₀ has ≥ 2 vertices in B!
  have hC_other_sub_D : ∀ C ∈ (comps H').erase C₀, C ⊆ D ∧ Disjoint (verts C) ({p, q, w} : Finset α) := by
    intro C hC
    obtain ⟨hCne, hCmem⟩ := Finset.mem_erase.mp hC
    have hd := comps_pairwiseDisjoint H' (Finset.mem_coe.mpr hCmem) (Finset.mem_coe.mpr hC₀_mem) hCne
    have hfnew_C₀ : fnew ∈ C₀ := mem_compOf.mpr ⟨Finset.mem_insert_self _ _, w, by simp [fnew], SimpleGraph.Reachable.refl w⟩
    have hfsub : ({p, q, w} : Finset α) ⊆ verts C₀ := fun z hz => mem_verts_of_mem hfnew_C₀ hz
    have hdisj : Disjoint (verts C) ({p, q, w} : Finset α) := hd.mono_right hfsub
    refine ⟨fun g hgC => ?_, hdisj⟩
    have hgH' : g ∈ H' := (isClosedIn_of_mem_comps hCmem).1 hgC
    rcases Finset.mem_insert.mp hgH' with rfl | hgD
    · exact (Finset.disjoint_left.mp hdisj (mem_verts_of_mem hgC (by simp [fnew] : p ∈ fnew)) (by simp)).elim
    · exact hgD
  have hC_light_B : ∀ C ∈ (comps H').erase C₀, phi C ≤ 4 → 2 ≤ (verts C ∩ B).card := by
    intro C hC hCl
    obtain ⟨hCne, hCmem⟩ := Finset.mem_erase.mp hC
    obtain ⟨hCD, hCdisj⟩ := hC_other_sub_D C hC
    have hCH : C ⊆ H := hCD.trans hDH
    have hcl := isClosedIn_of_mem_comps hCmem
    -- Every edge of H \ C meeting verts C must meet verts C inside B!
    have hcut_in_B : ∀ g ∈ H \ C, ∀ u ∈ g, u ∈ verts C → u ∈ B := by
      intro g hgR u hug huC
      obtain ⟨hgH, hgnotC⟩ := Finset.mem_sdiff.mp hgR
      have hupqw : u ∉ ({p, q, w} : Finset α) := fun h => Finset.disjoint_left.mp hCdisj huC h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hupqw
      by_cases hgD : g ∈ D
      · exact (hgnotC (hcl.2 g (Finset.mem_insert_of_mem hgD) (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩))).elim
      · by_cases hgf : g = f
        · rw [hgf] at hug
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hug, by simp [hupqw]⟩)
        · have hgnotK : g ∉ K := fun hgK => hgD (Finset.mem_erase.mpr ⟨hgf, hgK⟩)
          change g ∉ H₁ H v₁ v₂ at hgnotK; rw [c.H₁_eq_sdiff hL] at hgnotK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgnotK (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
          have huK : u ∈ verts K := verts_mono (hCD.trans hDK) huC
          rw [hVK_eq] at huK
          have huxv := (Finset.mem_sdiff.mp huK).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact (huxv hug).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
            rcases hug with rfl | rfl | rfl
            · exact (huxv (by simp)).elim
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [S], by simp [hupqw]⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [S], by simp [hupqw]⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
            rcases hug with rfl | rfl | rfl
            · exact (huxv (by simp)).elim
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [S], by simp [hupqw]⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [S], by simp [hupqw]⟩)
    -- Hence verts C ∩ B cannot have size 0 (else C closed in H) or size 1 (no_light_cut_vertex)!
    have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h => by
      have := hCD h; exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hDK this)).2 (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
    by_contra hlt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (verts C ∩ B).card ≤ 1) with h0 | h1
    · have hemp : verts C ∩ B = ∅ := Finset.card_eq_zero.mp h0
      have hdisj : Disjoint (verts C) (verts (H \ C)) := by
        rw [Finset.disjoint_left]; intro z hzC hzR
        obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
        have hzB : z ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨hzC, hcut_in_B g hgR z hzg hzC⟩
        rw [hemp] at hzB; simp at hzB
      have hnc := ncomp_union_of_disjoint hdisj
      rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hCmem] at hnc
      have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg))
        ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
      omega
    · obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp h1
      have hz₀CB : z₀ ∈ verts C ∩ B := by rw [hz₀]; exact Finset.mem_singleton_self _
      apply no_light_cut_vertex hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero hCH
        (nonempty_of_mem_comps hCmem) (ncomp_of_mem_comps hCmem) hCl (Finset.mem_inter.mp hz₀CB).1 ?_
        ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
      intro g hgR u hug huC
      have huCB : u ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨huC, hcut_in_B g hgR u hug huC⟩
      rw [hz₀] at huCB; exact Finset.mem_singleton.mp huCB
  -- Therefore the number of light components of H' is ≤ 2!
  let Lc := (comps H').filter (fun C => phi C ≤ 4)
  let Hc := (comps H').filter (fun C => 4 < phi C)
  have hLc_le2 : Lc.card ≤ 2 := by
    let Lother := Lc.erase C₀
    have hsub : Lother ⊆ (comps H').erase C₀ := fun C hC => by
      obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp hC
      exact Finset.mem_erase.mpr ⟨hne', (Finset.mem_filter.mp hmem).1⟩
    have hpw : (Lother : Set (Finset (Finset α))).PairwiseDisjoint (fun C => verts C ∩ B) := by
      intro C₁ h₁ C₂ h₂ hne'
      have hm1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₁)).1
      have hm2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₂)).1
      exact (comps_pairwiseDisjoint H' hm1 hm2 hne').mono Finset.inter_subset_left Finset.inter_subset_left
    have hsubB : Lother.biUnion (fun C => verts C ∩ B) ⊆ B := by
      intro z hz; obtain ⟨C, _, hzCB⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp hzCB).2
    have hcard := (Finset.card_le_card hsubB).trans hB_card
    rw [Finset.card_biUnion hpw] at hcard
    have h2 : 2 * Lother.card ≤ ∑ C ∈ Lother, (verts C ∩ B).card := by
      calc 2 * Lother.card = ∑ _C ∈ Lother, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun C hC =>
            hC_light_B C (hsub hC) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).2
    have hLother_le1 : Lother.card ≤ 1 := by omega
    by_cases hC₀L : C₀ ∈ Lc
    · have := Finset.card_erase_add_one hC₀L; dsimp [Lother] at hLother_le1; omega
    · dsimp [Lother] at hLother_le1; rw [Finset.erase_eq_of_notMem hC₀L] at hLother_le1; omega
  -- Final arithmetic contradiction: 5 * Hc.card ≤ phi H' ≤ Hc.card + Lc.card - 3 ≤ Hc.card - 1!
  have hcomp_split : (comps H').card = Lc.card + Hc.card := by
    have hd : Disjoint Lc Hc := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hu : Lc ∪ Hc = comps H' := by
      ext C; simp only [Lc, Hc, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h) <;> exact h.1
      · intro hC; by_cases h : phi C ≤ 4; exact Or.inl ⟨hC, h⟩; exact Or.inr ⟨hC, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hphi_lb : 5 * (Hc.card : ℤ) ≤ phi H' := by
    rw [phi_eq_sum_comps (InK.edges_nonempty hH'_inK)]
    have hnn : ∀ C ∈ comps H', 0 ≤ phi C := fun C hC => by
      have hCH' : C ⊆ H' := (isClosedIn_of_mem_comps hC).1
      exact hH.phi_nonneg_lt (InK.mono hH'_inK hCH') (by have := Finset.card_le_card hCH'; omega)
    calc 5 * (Hc.card : ℤ) = ∑ _C ∈ Hc, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ Hc, phi C := Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
      _ ≤ ∑ C ∈ comps H', phi C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C hC _ => hnn C hC)
  have hphiH := hH.phi_le_zero
  have hncH := hH.ncomp_eq_one
  have hncH' := ncomp_eq_card_comps H'
  unfold phi at hphiH hphi_lb
  omega

/-! ## Construction of `S₀` and `H₃ = insert S₀ H₁`, plus Claims 4.4 & 4.5 -/

/-- Canonical 3-subset `S₀ ⊆ S`: `{a₁, b₁, a₂}` if `a₂ ∉ {a₁, b₁}`, else `{a₁, b₁, b₂}`.
Always has cardinality `3`, contains `{a₁, b₁}` and at least one vertex of `{a₂, b₂}`. -/
def S₀ (a₁ b₁ a₂ b₂ : α) : Finset α :=
  if a₂ ∈ ({a₁, b₁} : Finset α) then {a₁, b₁, b₂} else {a₁, b₁, a₂}

def H₃ (H : Finset (Finset α)) (v₁ v₂ a₁ b₁ a₂ b₂ : α) : Finset (Finset α) :=
  insert (S₀ a₁ b₁ a₂ b₂) (H₁ H v₁ v₂)

theorem S₀_props (hL : IsL3 H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    (S₀ a₁ b₁ a₂ b₂).card = 3 ∧
    S₀ a₁ b₁ a₂ b₂ ⊆ S a₁ b₁ a₂ b₂ ∧
    a₁ ∈ S₀ a₁ b₁ a₂ b₂ ∧ b₁ ∈ S₀ a₁ b₁ a₂ b₂ ∧
    (a₂ ∈ S₀ a₁ b₁ a₂ b₂ ∨ b₂ ∈ S₀ a₁ b₁ a₂ b₂) := by
  obtain ⟨-, -, -, -, -, -, -, hne12, ha₁b₁, ha₂b₂⟩ := c.basic_facts hL
  unfold S₀
  split_ifs with ha₂
  · have hb₂ : b₂ ∉ ({a₁, b₁} : Finset α) := by
      intro hb₂
      exact hne12 (eq_of_two_common hL c.mem_e₁ c.mem_e₂ ha₂b₂
        (Finset.mem_insert_of_mem ha₂) (Finset.mem_insert_of_mem hb₂) (by simp) (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₂
    refine ⟨Finset.card_eq_three.mpr ⟨a₁, b₁, b₂, ha₁b₁, Ne.symm hb₂.1, Ne.symm hb₂.2, rfl⟩,
      by intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
      by simp, by simp, Or.inr (by simp)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₂
    refine ⟨Finset.card_eq_three.mpr ⟨a₁, b₁, a₂, ha₁b₁, Ne.symm ha₂.1, Ne.symm ha₂.2, rfl⟩,
      by intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
      by simp, by simp, Or.inl (by simp)⟩

theorem H₃_basic [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    IsL3 (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) ∧
    ncomp (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) = 1 ∧
    (H₃ H v₁ v₂ a₁ b₁ a₂ b₂).card + 2 = H.card ∧
    (verts (H₃ H v₁ v₂ a₁ b₁ a₂ b₂)).card + 3 = (verts H).card ∧
    tau H ≤ tau (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) + 1 ∧
    phi (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) < 0 ∧
    ¬ InK (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) := by
  have hL := hH.1.1
  set K := H₁ H v₁ v₂
  set s₀ := S₀ a₁ b₁ a₂ b₂
  set M := H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  obtain ⟨hs₀3, hs₀S, -, -, -⟩ : s₀.card = 3 ∧ s₀ ⊆ S a₁ b₁ a₂ b₂ ∧ a₁ ∈ s₀ ∧ b₁ ∈ s₀ ∧ (a₂ ∈ s₀ ∨ b₂ ∈ s₀) := c.S₀_props hL
  have hS : S a₁ b₁ a₂ b₂ ⊆ verts K := c.s_subset_verts_H₁ hH
  have hno2 : ∀ f ∈ K, (f ∩ S a₁ b₁ a₂ b₂).card ≤ 1 := c.no_edge_two_in_S hH
  obtain ⟨hncK, -⟩ : ncomp K = 1 ∧ tau H = tau K + 2 := c.H₁_conn_and_tau hH
  obtain ⟨-, hnK⟩ := c.verts_H₁_eq hH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  have hKK : InK K := InK.mono hH.1 (Finset.filter_subset _ _)
  have hLM : IsL3 M := by
    apply IsL3_insert hKK.1 hs₀3
    intro f hfK
    exact (Finset.card_le_card (Finset.inter_subset_inter_left hs₀S)).trans (hno2 f hfK)
  have hs₀_notK : s₀ ∉ K := by
    intro h
    have h1 := hno2 s₀ h
    rw [Finset.inter_eq_left.mpr hs₀S, hs₀3] at h1
    omega
  have hmM : M.card + 2 = H.card := by
    dsimp [M, H₃]; rw [Finset.card_insert_of_notMem hs₀_notK]; omega
  have hVM : verts M = verts K := by
    dsimp [M, H₃]; rw [verts_insert, Finset.union_eq_right.mpr (hs₀S.trans hS)]
  have hnM : (verts M).card + 3 = (verts H).card := by rw [hVM]; exact hnK
  have hncM : ncomp M = 1 :=
    ncomp_insert_of_meets hncK ⟨a₁, Finset.mem_inter.mpr ⟨(c.S₀_props hL).2.2.1, hS (by simp [S])⟩⟩
  have htauM : tau H ≤ tau M + 1 := by
    obtain ⟨TM, hTM, -⟩ := exists_tauSet (edges_nonempty_of_l3 hLM)
    obtain ⟨s, hs⟩ := hTM.1 s₀ (Finset.mem_insert_self _ _)
    obtain ⟨hss₀, hsTM⟩ := Finset.mem_inter.mp hs
    have hsS := hs₀S hss₀
    have hcover : ∀ v_add : α, v_add ∈ ({x, v₁, v₂} : Finset α) →
        (v_add ∈ ({v₁, a₁, b₁} : Finset α) ∨ s ∈ ({v₁, a₁, b₁} : Finset α)) →
        (v_add ∈ ({v₂, a₂, b₂} : Finset α) ∨ s ∈ ({v₂, a₂, b₂} : Finset α)) → tau H ≤ tau M + 1 := by
      intro v_add hv0 hv1 hv2
      have htr : IsTransversal H (insert v_add TM) := by
        intro g hg
        by_cases hgK : g ∈ K
        · obtain ⟨z, hz⟩ := hTM.1 g (Finset.mem_insert_of_mem hgK)
          obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
        · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact ⟨v_add, Finset.mem_inter.mpr ⟨hv0, Finset.mem_insert_self _ _⟩⟩
          · rcases hv1 with h | h
            · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
            · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsTM⟩⟩
          · rcases hv2 with h | h
            · exact ⟨v_add, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
            · exact ⟨s, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem hsTM⟩⟩
      calc tau H ≤ (insert v_add TM).card := tau_le_card htr
        _ ≤ TM.card + 1 := Finset.card_insert_le _ _
        _ = tau M + 1 := by rw [hTM.2]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hsS
    rcases hsS with rfl | rfl | rfl | rfl
    · exact hcover v₂ (by simp) (Or.inr (by simp)) (Or.inl (by simp))
    · exact hcover v₂ (by simp) (Or.inr (by simp)) (Or.inl (by simp))
    · exact hcover v₁ (by simp) (Or.inl (by simp)) (Or.inr (by simp))
    · exact hcover v₁ (by simp) (Or.inl (by simp)) (Or.inr (by simp))
  have hphiM : phi M < 0 := by
    have hphiH := hH.phi_le_zero; have hncH := hH.ncomp_eq_one
    unfold phi at hphiH ⊢; omega
  have hnotInK : ¬ InK M := fun hMK => by
    have h0 := hH.phi_nonneg_lt hMK (by omega); omega
  exact ⟨hLM, hncM, hmM, hnM, htauM, hphiM, hnotInK⟩

private def hallCheck : Bool :=
  [false, true].all fun p1 => [false, true].all fun p2 => [false, true].all fun p3 =>
  [false, true].all fun q1 => [false, true].all fun q2 => [false, true].all fun q3 =>
  [false, true].all fun r1 => [false, true].all fun r2 => [false, true].all fun r3 =>
    !((p1 || p2 || p3) && (q1 || q2 || q3) && (r1 || r2 || r3) &&
      (p1 || q1 || r1) && (p2 || q2 || r2) && (p3 || q3 || r3) &&
      !(p1 && q2 && r3) && !(p1 && q3 && r2) &&
      !(p2 && q1 && r3) && !(p2 && q3 && r1) &&
      !(p3 && q1 && r2) && !(p3 && q2 && r1) &&
      (q1 || q2 || r1 || r2) && (q1 || q3 || r1 || r3) && (q2 || q3 || r2 || r3) &&
      (p1 || p2 || r1 || r2) && (p1 || p3 || r1 || r3) && (p2 || p3 || r2 || r3) &&
      (p1 || p2 || q1 || q2) && (p1 || p3 || q1 || q3) && (p2 || p3 || q2 || q3))

private theorem hallCheck_true : hallCheck = true := by decide

private theorem hall_3x3_bool (p1 p2 p3 q1 q2 q3 r1 r2 r3 : Bool)
    (hp : (p1 || p2 || p3) = true) (hq : (q1 || q2 || q3) = true) (hr : (r1 || r2 || r3) = true)
    (h1 : (p1 || q1 || r1) = true) (h2 : (p2 || q2 || r2) = true) (h3 : (p3 || q3 || r3) = true)
    (m123 : (!(p1 && q2 && r3)) = true) (m132 : (!(p1 && q3 && r2)) = true)
    (m213 : (!(p2 && q1 && r3)) = true) (m231 : (!(p2 && q3 && r1)) = true)
    (m312 : (!(p3 && q1 && r2)) = true) (m321 : (!(p3 && q2 && r1)) = true)
    (fp12 : (q1 || q2 || r1 || r2) = true) (fp13 : (q1 || q3 || r1 || r3) = true) (fp23 : (q2 || q3 || r2 || r3) = true)
    (fq12 : (p1 || p2 || r1 || r2) = true) (fq13 : (p1 || p3 || r1 || r3) = true) (fq23 : (p2 || p3 || r2 || r3) = true)
    (fr12 : (p1 || p2 || q1 || q2) = true) (fr13 : (p1 || p3 || q1 || q3) = true) (fr23 : (p2 || p3 || q2 || q3) = true) :
    False := by
  have hmem : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  have h := hallCheck_true
  unfold hallCheck at h
  have h := List.all_eq_true.mp h p1 (hmem p1)
  have h := List.all_eq_true.mp h p2 (hmem p2)
  have h := List.all_eq_true.mp h p3 (hmem p3)
  have h := List.all_eq_true.mp h q1 (hmem q1)
  have h := List.all_eq_true.mp h q2 (hmem q2)
  have h := List.all_eq_true.mp h q3 (hmem q3)
  have h := List.all_eq_true.mp h r1 (hmem r1)
  have h := List.all_eq_true.mp h r2 (hmem r2)
  have h := List.all_eq_true.mp h r3 (hmem r3)
  simp [hp, hq, hr, h1, h2, h3, m123, m132, m213, m231, m312, m321,
    fp12, fp13, fp23, fq12, fq13, fq23, fr12, fr13, fr23] at h

private theorem hall_3x3 {p1 p2 p3 q1 q2 q3 r1 r2 r3 : Prop}
    (hp : p1 ∨ p2 ∨ p3) (hq : q1 ∨ q2 ∨ q3) (hr : r1 ∨ r2 ∨ r3)
    (h1 : p1 ∨ q1 ∨ r1) (h2 : p2 ∨ q2 ∨ r2) (h3 : p3 ∨ q3 ∨ r3)
    (m123 : ¬ (p1 ∧ q2 ∧ r3)) (m132 : ¬ (p1 ∧ q3 ∧ r2))
    (m213 : ¬ (p2 ∧ q1 ∧ r3)) (m231 : ¬ (p2 ∧ q3 ∧ r1))
    (m312 : ¬ (p3 ∧ q1 ∧ r2)) (m321 : ¬ (p3 ∧ q2 ∧ r1))
    (fp12 : ¬ q1 → ¬ q2 → ¬ r1 → ¬ r2 → False)
    (fp13 : ¬ q1 → ¬ q3 → ¬ r1 → ¬ r3 → False)
    (fp23 : ¬ q2 → ¬ q3 → ¬ r2 → ¬ r3 → False)
    (fq12 : ¬ p1 → ¬ p2 → ¬ r1 → ¬ r2 → False)
    (fq13 : ¬ p1 → ¬ p3 → ¬ r1 → ¬ r3 → False)
    (fq23 : ¬ p2 → ¬ p3 → ¬ r2 → ¬ r3 → False)
    (fr12 : ¬ p1 → ¬ p2 → ¬ q1 → ¬ q2 → False)
    (fr13 : ¬ p1 → ¬ p3 → ¬ q1 → ¬ q3 → False)
    (fr23 : ¬ p2 → ¬ p3 → ¬ q2 → ¬ q3 → False) : False := by
  classical
  have toB3 : ∀ {a b c : Prop}, (a ∨ b ∨ c) → (decide a || decide b || decide c) = true := by
    intro a b c h; rcases h with h | h | h <;> simp [h]
  have toBN3 : ∀ {a b c : Prop}, ¬ (a ∧ b ∧ c) → (!(decide a && decide b && decide c)) = true := by
    intro a b c h; by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all
  have toB4 : ∀ {a b c d : Prop}, (¬ a → ¬ b → ¬ c → ¬ d → False) →
      (decide a || decide b || decide c || decide d) = true := by
    intro a b c d h; by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all
  exact hall_3x3_bool (decide p1) (decide p2) (decide p3) (decide q1) (decide q2) (decide q3)
    (decide r1) (decide r2) (decide r3)
    (toB3 hp) (toB3 hq) (toB3 hr) (toB3 h1) (toB3 h2) (toB3 h3)
    (toBN3 m123) (toBN3 m132) (toBN3 m213) (toBN3 m231) (toBN3 m312) (toBN3 m321)
    (toB4 fp12) (toB4 fp13) (toB4 fp23) (toB4 fq12) (toB4 fq13) (toB4 fq23)
    (toB4 fr12) (toB4 fr13) (toB4 fr23)

private theorem triple_perm {β : Type*} [DecidableEq β] (a b c : β) :
    ({a, c, b} : Finset β) = {a, b, c} ∧ ({b, a, c} : Finset β) = {a, b, c} ∧
    ({b, c, a} : Finset β) = {a, b, c} ∧ ({c, a, b} : Finset β) = {a, b, c} ∧
    ({c, b, a} : Finset β) = {a, b, c} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

set_option maxHeartbeats 800000 in
/-- **Claim 4.4**: `H₃` has no nonempty 3-regular subhypergraph (`No3Reg H₃`). -/
theorem H₃_no3Reg [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    No3Reg (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  set K := H₁ H v₁ v₂
  set s₀ := S₀ a₁ b₁ a₂ b₂
  set M := H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hKK : InK K := InK.mono hH.1 hKH
  have hno2 : ∀ f ∈ K, (f ∩ S a₁ b₁ a₂ b₂).card ≤ 1 := c.no_edge_two_in_S hH
  obtain ⟨hs₀3, hs₀S, ha₁s₀, hb₁s₀, -⟩ : s₀.card = 3 ∧ s₀ ⊆ S a₁ b₁ a₂ b₂ ∧ a₁ ∈ s₀ ∧ b₁ ∈ s₀ ∧ (a₂ ∈ s₀ ∨ b₂ ∈ s₀) := c.S₀_props hL
  obtain ⟨hVK_eq, hnK⟩ : verts K = verts H \ {x, v₁, v₂} ∧ (verts K).card + 3 = (verts H).card := c.verts_H₁_eq hH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  obtain ⟨hxv₁, hxv₂, hv₁v₂, hxe₁, hxe₂, hv₂e₁, hv₁e₂, hne12, ha₁b₁, ha₂b₂⟩ := c.basic_facts hL
  -- Suppose Q ⊆ M is nonempty and 3-regular!
  intro Q hQM hQne
  by_contra hreg
  push Not at hreg
  have hs₀Q : s₀ ∈ Q := by
    by_contra hnot
    have hQK : Q ⊆ K := fun e he => (Finset.mem_insert.mp (show e ∈ insert s₀ K from hQM he)).resolve_left (fun h => hnot (h ▸ he))
    obtain ⟨v, hv, hdv⟩ := hKK.2.2 Q hQK hQne
    exact hdv (hreg v hv)
  -- Pick s₁ ∈ {a₁, b₁} \ {a₂, b₂} (exists since {a₁, b₁} ⊄ {a₂, b₂} by linearity of e₁ ≠ e₂!)
  have hs₁_ex : ∃ s₁ b₁', ({v₁, a₁, b₁} : Finset α) = {v₁, s₁, b₁'} ∧ s₁ ∈ s₀ ∧ s₁ ∉ ({a₂, b₂} : Finset α) ∧ s₁ ≠ b₁' := by
    by_cases ha₁2 : a₁ ∈ ({a₂, b₂} : Finset α)
    · have hb₁2 : b₁ ∉ ({a₂, b₂} : Finset α) := fun hb =>
        hne12 (eq_of_two_common hL c.mem_e₁ c.mem_e₂ ha₁b₁ (by simp) (by simp)
          (Finset.mem_insert_of_mem ha₁2) (Finset.mem_insert_of_mem hb))
      exact ⟨b₁, a₁, by ext w; simp; tauto, hb₁s₀, hb₁2, Ne.symm ha₁b₁⟩
    · exact ⟨a₁, b₁, rfl, ha₁s₀, ha₁2, ha₁b₁⟩
  obtain ⟨s₁, b₁', he₁_eq, hs₁s₀, hs₁_not2, hs₁b₁'⟩ := hs₁_ex
  have hs₁Q : s₁ ∈ verts Q := mem_verts_of_mem hs₀Q hs₁s₀
  have hdegQs₁ : deg Q s₁ = 3 := hreg s₁ hs₁Q
  -- Since s₀ ∈ Q contains s₁, Q \ {s₀} ⊆ K has 2 edges f₁, f₂ containing s₁!
  have hds_ge2 : 2 ≤ deg K s₁ := by
    have hsub : (Q.filter (s₁ ∈ ·)).erase s₀ ⊆ K.filter (s₁ ∈ ·) := by
      intro g hg
      obtain ⟨hgs₀, hgF⟩ := Finset.mem_erase.mp hg
      obtain ⟨hgQ, hs₁g⟩ := Finset.mem_filter.mp hgF
      exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (hQM hgQ)).resolve_left hgs₀, hs₁g⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs₀Q, hs₁s₀⟩)] at hc
    unfold deg at hdegQs₁ ⊢; omega
  -- Consider D = del K {s₁}!
  let D := del K {s₁}
  have hDK : D ⊆ K := Finset.filter_subset _ _
  have hDH : D ⊆ H := hDK.trans hKH
  have hneD : ∀ e ∈ D, e.Nonempty := fun e he => hne e (hDH he)
  have hs₁K : s₁ ∈ verts K := c.s_subset_verts_H₁ hH (hs₀S hs₁s₀)
  have hmD : K.card = D.card + deg K s₁ := card_eq_card_del_add_deg K s₁
  have hnD : (verts K).card = (verts D).card + 1 + ((verts K \ verts D).erase s₁).card := card_verts_del hs₁K
  let I := (verts K \ verts D).erase s₁
  let B := ({b₁', a₂, b₂} : Finset α) ∪ nbrs K s₁
  have hB_card : B.card ≤ 3 + 2 * deg K s₁ := by
    have h1 := Finset.card_union_le ({b₁', a₂, b₂} : Finset α) (nbrs K s₁)
    have h2 : ({b₁', a₂, b₂} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    have h3 := card_nbrs_le hKK.1 s₁
    dsimp only [B]; omega
  -- tau H ≤ tau D + 2 (always: T_D ∪ {s₁, v₂} covers H!)
  have htauD_le2 : tau H ≤ tau D + 2 := by
    obtain ⟨TD, hTD, -⟩ := exists_tauSet hneD
    have htr : IsTransversal H (insert s₁ (insert v₂ TD)) := by
      intro g hg
      by_cases hgD : g ∈ D
      · obtain ⟨z, hz⟩ := hTD.1 g hgD; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)⟩⟩
      · by_cases hgK : g ∈ K
        · have hs₁g : s₁ ∈ g := by
            by_contra hnot
            exact hgD (Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr hnot⟩)
          exact ⟨s₁, Finset.mem_inter.mpr ⟨hs₁g, Finset.mem_insert_self _ _⟩⟩
        · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
          · exact ⟨s₁, Finset.mem_inter.mpr ⟨he₁_eq ▸ by simp, Finset.mem_insert_self _ _⟩⟩
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    calc tau H ≤ (insert s₁ (insert v₂ TD)).card := tau_le_card htr
      _ ≤ (insert v₂ TD).card + 1 := Finset.card_insert_le _ _
      _ ≤ TD.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = tau D + 2 := by rw [hTD.2]
  -- Boundary of any C ∈ comps D in H lies in B; by no_light_cut_vertex, light C has |verts C ∩ B| ≥ 2!
  have hs₁D : s₁ ∉ verts D := fun h => by
    obtain ⟨g, hgD, hsg⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgD).2 hsg (by simp)
  have hcut_D : ∀ C ∈ comps D, ∀ g ∈ H \ C, ∀ u ∈ g, u ∈ verts C → u ∈ B := by
    intro C hC g hgR u hug huC
    obtain ⟨hgH, hgnotC⟩ := Finset.mem_sdiff.mp hgR
    have hcl := isClosedIn_of_mem_comps hC
    have huD : u ∈ verts D := verts_mono hcl.1 huC
    have huK : u ∈ verts K := verts_mono hDK huD
    have hus₁ : u ≠ s₁ := fun h => hs₁D (h ▸ huD)
    by_cases hgK : g ∈ K
    · by_cases hs₁g : s₁ ∈ g
      · exact Finset.mem_union_right _ (mem_nbrs.mpr ⟨hus₁, g, hgK, hs₁g, hug⟩)
      · exact (hgnotC (hcl.2 g (Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr hs₁g⟩)
          (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩))).elim
    · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
      have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
        by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
      rw [hVK_eq] at huK
      have huxv := (Finset.mem_sdiff.mp huK).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
      rcases hg3 with rfl | rfl | rfl
      · exact (huxv hug).elim
      · rw [he₁_eq] at hug; simp only [Finset.mem_insert, Finset.mem_singleton] at hug
        rcases hug with rfl | rfl | rfl
        · exact (huxv (by simp)).elim
        · exact (hus₁ rfl).elim
        · exact Finset.mem_union_left _ (by simp)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hug
        rcases hug with rfl | rfl | rfl
        · exact (huxv (by simp)).elim
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
  have hC_ge1 : ∀ C ∈ comps D, 1 ≤ (verts C ∩ B).card := by
    intro C hC
    by_contra h0
    have hemp : verts C ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hCH : C ⊆ H := (isClosedIn_of_mem_comps hC).1.trans hDH
    have hdisj : Disjoint (verts C) (verts (H \ C)) := by
      rw [Finset.disjoint_left]; intro z hzC hzR
      obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
      have hzB : z ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨hzC, hcut_D C hC g hgR z hzg hzC⟩
      rw [hemp] at hzB; simp at hzB
    have hnc := ncomp_union_of_disjoint hdisj
    rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one, ncomp_of_mem_comps hC] at hnc
    have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp (hDK ((isClosedIn_of_mem_comps hC).1 h))).2
        (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
    have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg))
      ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
    omega
  have hC_ge2 : ∀ C ∈ comps D, phi C ≤ 4 → 2 ≤ (verts C ∩ B).card := by
    intro C hC hCl
    have h1 := hC_ge1 C hC
    by_contra hlt2
    have hc1 : (verts C ∩ B).card = 1 := by omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hc1
    have hz₀CB : z₀ ∈ verts C ∩ B := by rw [hz₀]; exact Finset.mem_singleton_self _
    have hCH : C ⊆ H := (isClosedIn_of_mem_comps hC).1.trans hDH
    have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp (hDK ((isClosedIn_of_mem_comps hC).1 h))).2
        (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
    apply no_light_cut_vertex hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero hCH
      (nonempty_of_mem_comps hC) (ncomp_of_mem_comps hC) hCl (Finset.mem_inter.mp hz₀CB).1 ?_
      ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
    intro g hgR u hug huC
    have huCB : u ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨huC, hcut_D C hC g hgR u hug huC⟩
    rw [hz₀] at huCB; exact Finset.mem_singleton.mp huCB
  -- Also I ⊆ nbrs K s₁ ⊆ B and Disjoint I (verts D)
  have hI_sub : I ⊆ B := (lost_subset_nbrs K s₁).trans Finset.subset_union_right
  have hI_disj : Disjoint I (verts D) := by
    rw [Finset.disjoint_left]; intro z hzI hzD
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzI).2).2 hzD
  -- Count: 2*Lc + Hc + I ≤ |B| ≤ 3 + 2*d_s, and 5*Hc ≤ phi D ≤ 4 - 3*I - 3*d_s + Hc + Lc!
  let Lc := (comps D).filter (fun C => phi C ≤ 4)
  let Hc := (comps D).filter (fun C => 4 < phi C)
  have hdisjLH : Disjoint Lc Hc := by
    rw [Finset.disjoint_left]; intro C h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have huLH : Lc ∪ Hc = comps D := by
    ext C; simp only [Lc, Hc, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hC; by_cases h : phi C ≤ 4; exact Or.inl ⟨hC, h⟩; exact Or.inr ⟨hC, by omega⟩
  have hcomp_split : (comps D).card = Lc.card + Hc.card := by
    rw [← huLH, Finset.card_union_of_disjoint hdisjLH]
  have hcount : 2 * Lc.card + Hc.card + I.card ≤ 3 + 2 * deg K s₁ := by
    have hpw : (comps D : Set (Finset (Finset α))).PairwiseDisjoint (fun C => verts C ∩ B) :=
      fun C₁ h₁ C₂ h₂ hne' => (comps_pairwiseDisjoint D h₁ h₂ hne').mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisjIB : Disjoint ((comps D).biUnion (fun C => verts C ∩ B)) I := by
      rw [Finset.disjoint_left]; intro z hz hzI
      obtain ⟨C, hC, hzCB⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp hI_disj hzI (verts_mono (isClosedIn_of_mem_comps hC).1 (Finset.mem_inter.mp hzCB).1)
    have hsubB : (comps D).biUnion (fun C => verts C ∩ B) ∪ I ⊆ B := by
      apply Finset.union_subset _ hI_sub
      intro z hz; obtain ⟨C, _, hzCB⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp hzCB).2
    have h1 := (Finset.card_le_card hsubB).trans hB_card
    rw [Finset.card_union_of_disjoint hdisjIB, Finset.card_biUnion hpw] at h1
    have h2 : 2 * Lc.card + Hc.card ≤ ∑ C ∈ comps D, (verts C ∩ B).card := by
      rw [← huLH, Finset.sum_union hdisjLH]
      have hL_ : 2 * Lc.card ≤ ∑ C ∈ Lc, (verts C ∩ B).card := by
        calc 2 * Lc.card = ∑ _C ∈ Lc, 2 := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun C hC => hC_ge2 C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
      have hH_ : Hc.card ≤ ∑ C ∈ Hc, (verts C ∩ B).card := by
        calc Hc.card = ∑ _C ∈ Hc, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun C hC => hC_ge1 C (Finset.mem_filter.mp hC).1
      omega
    omega
  have hphiD_nn : ∀ C ∈ comps D, 0 ≤ phi C := fun C hC => by
    have hCH : C ⊆ H := (isClosedIn_of_mem_comps hC).1.trans hDH
    exact hH.phi_nonneg_lt (InK.mono hH.1 hCH) (by have := Finset.card_le_card (isClosedIn_of_mem_comps hC).1; omega)
  have hphi_lb : 5 * (Hc.card : ℤ) ≤ phi D := by
    rw [phi_eq_sum_comps hneD]
    calc 5 * (Hc.card : ℤ) = ∑ _C ∈ Hc, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ Hc, phi C := Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
      _ ≤ ∑ C ∈ comps D, phi C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C hC _ => hphiD_nn C hC)
  have hphiH := hH.phi_le_zero
  have hncH := hH.ncomp_eq_one
  have hncD := ncomp_eq_card_comps D
  -- Check tau H = tau D + 2 (if tau H ≤ tau D + 1 then phi D ≤ -9 < 0!)
  have htauD_eq : tau H = tau D + 2 := by
    by_contra hne'
    have h0 : 0 ≤ phi D := hH.phi_nonneg_lt (InK.mono hH.1 hDH) (by omega)
    unfold phi at hphiH h0; omega
  -- From 9*Hc + 7*I + 4*d_s ≤ 11 and d_s ≥ 2: d_s = 2, Hc = 0, I = 0, Lc ∈ {2, 3}!
  have hparams : deg K s₁ = 2 ∧ Hc.card = 0 ∧ I.card = 0 ∧ (Lc.card = 2 ∨ Lc.card = 3) := by
    have hphiD_ub : 5 * (Hc.card : ℤ) ≤ 4 - 3 * (I.card : ℤ) - 3 * (deg K s₁ : ℤ) + (Hc.card : ℤ) + (Lc.card : ℤ) := by
      have hnI : (verts K).card = (verts D).card + 1 + I.card := hnD
      unfold phi at hphiH hphi_lb; omega
    omega
  obtain ⟨hds2, hHc0, hI0, hLc23⟩ := hparams
  have hall_light : ∀ C ∈ comps D, phi C ≤ 4 := by
    intro C hC; by_contra hgt
    have hmem : C ∈ Hc := Finset.mem_filter.mpr ⟨hC, by omega⟩
    rw [Finset.card_eq_zero.mp hHc0] at hmem; simp at hmem
  have hvertsD_eq : verts D = (verts K).erase s₁ := by
    have hIemp : I = ∅ := Finset.card_eq_zero.mp hI0
    ext z; simp only [Finset.mem_erase]
    constructor
    · intro hz; exact ⟨fun h => hs₁D (h ▸ hz), verts_mono hDK hz⟩
    · rintro ⟨hzs, hzK⟩
      by_contra hzD
      have hzI : z ∈ I := Finset.mem_erase.mpr ⟨hzs, Finset.mem_sdiff.mpr ⟨hzK, hzD⟩⟩
      rw [hIemp] at hzI; simp at hzI
  -- Extract the exact 2 edges f₁ = {s₁, x₁, y₁} and f₂ = {s₁, x₂, y₂} of K (and Q!) through s₁!
  have hK_eq_Q : K.filter (s₁ ∈ ·) = (Q.filter (s₁ ∈ ·)).erase s₀ := by
    have hsub : (Q.filter (s₁ ∈ ·)).erase s₀ ⊆ K.filter (s₁ ∈ ·) := by
      intro g hg
      obtain ⟨hgs₀, hgF⟩ := Finset.mem_erase.mp hg
      obtain ⟨hgQ, hs₁g⟩ := Finset.mem_filter.mp hgF
      exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (hQM hgQ)).resolve_left hgs₀, hs₁g⟩
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs₀Q, hs₁s₀⟩)]
    unfold deg at hdegQs₁ hds2; omega
  obtain ⟨f₁, f₂, hf₁₂, hf_pair⟩ := Finset.card_eq_two.mp hds2
  have hf₁M : f₁ ∈ K.filter (s₁ ∈ ·) := by rw [hf_pair]; simp
  have hf₂M : f₂ ∈ K.filter (s₁ ∈ ·) := by rw [hf_pair]; simp
  have hf₁K : f₁ ∈ K ∧ s₁ ∈ f₁ := Finset.mem_filter.mp hf₁M
  have hf₂K : f₂ ∈ K ∧ s₁ ∈ f₂ := Finset.mem_filter.mp hf₂M
  have hf₁Q : f₁ ∈ Q := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hK_eq_Q ▸ hf₁M))).1
  have hf₂Q : f₂ ∈ Q := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hK_eq_Q ▸ hf₂M))).1
  obtain ⟨x₁, y₁, hs₁x₁, hs₁y₁, hx₁y₁, hf₁_eq⟩ := exists_eq_triple (hKK.1.card3 f₁ hf₁K.1) hf₁K.2
  obtain ⟨x₂, y₂, hs₁x₂, hs₁y₂, hx₂y₂, hf₂_eq⟩ := exists_eq_triple (hKK.1.card3 f₂ hf₂K.1) hf₂K.2
  -- By Claim 4.3, x₁, y₁, x₂, y₂ ∉ S (hence ∉ s₀)! And by linearity at s₁, {x₁, y₁} ∩ {x₂, y₂} = ∅!
  have hxy_notS : ∀ z ∈ ({x₁, y₁, x₂, y₂} : Finset α), z ∉ S a₁ b₁ a₂ b₂ := by
    intro z hz hzS
    have check_f : ∀ f ∈ K, s₁ ∈ f → z ∈ f → z ≠ s₁ → False := by
      intro f hf hs₁f hzf hzs₁
      have hsub : ({s₁, z} : Finset α) ⊆ f ∩ S a₁ b₁ a₂ b₂ := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_inter.mpr ⟨hs₁f, hs₀S hs₁s₀⟩
        · rw [Finset.mem_singleton.mp hu]; exact Finset.mem_inter.mpr ⟨hzf, hzS⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hzs₁)] at h2
      have h1 := hno2 f hf; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact check_f f₁ hf₁K.1 hf₁K.2 (hf₁_eq ▸ by simp) (Ne.symm hs₁x₁)
    · exact check_f f₁ hf₁K.1 hf₁K.2 (hf₁_eq ▸ by simp) (Ne.symm hs₁y₁)
    · exact check_f f₂ hf₂K.1 hf₂K.2 (hf₂_eq ▸ by simp) (Ne.symm hs₁x₂)
    · exact check_f f₂ hf₂K.1 hf₂K.2 (hf₂_eq ▸ by simp) (Ne.symm hs₁y₂)
  have hxy_disj : Disjoint ({x₁, y₁} : Finset α) {x₂, y₂} := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzs₁ : z ≠ s₁ := by
      rcases Finset.mem_insert.mp hz1 with rfl | hz1
      · exact Ne.symm hs₁x₁
      · rw [Finset.mem_singleton.mp hz1]; exact Ne.symm hs₁y₁
    exact hf₁₂ (eq_of_two_common hKK.1 hf₁K.1 hf₂K.1 (Ne.symm hzs₁) hf₁K.2
      (hf₁_eq ▸ Finset.mem_insert_of_mem hz1) hf₂K.2 (hf₂_eq ▸ Finset.mem_insert_of_mem hz2))
  -- Every z ∈ {x₁, y₁, x₂, y₂} has deg D z ≥ 2 (since z ∈ verts Q, deg Q z = 3, z ∉ s₀, and z lies in only 1 of {f₁, f₂}!)
  have hdegD_ge2 : ∀ z ∈ ({x₁, y₁, x₂, y₂} : Finset α), 2 ≤ deg D z := by
    intro z hz
    have hzQ : z ∈ verts Q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_verts_of_mem hf₁Q (hf₁_eq ▸ by simp)
      · exact mem_verts_of_mem hf₁Q (hf₁_eq ▸ by simp)
      · exact mem_verts_of_mem hf₂Q (hf₂_eq ▸ by simp)
      · exact mem_verts_of_mem hf₂Q (hf₂_eq ▸ by simp)
    have hQ3 : deg Q z = 3 := hreg z hzQ
    have hzs₀ : z ∉ s₀ := fun h => hxy_notS z hz (hs₀S h)
    -- Every edge g ∈ Q containing z is either in D, OR is in {f₁, f₂} (at most 1 of them by hxy_disj!)
    have h_at_most_1 : ∃ fbad : Finset α, (Q.filter (z ∈ ·)).erase fbad ⊆ D.filter (z ∈ ·) := by
      have hz_or : (z ∈ ({x₁, y₁} : Finset α) ∧ z ∉ f₂) ∨ (z ∈ ({x₂, y₂} : Finset α) ∧ z ∉ f₁) := by
        have hdx1 : x₁ ∉ ({x₂, y₂} : Finset α) := Finset.disjoint_left.mp hxy_disj (by simp)
        have hdy1 : y₁ ∉ ({x₂, y₂} : Finset α) := Finset.disjoint_left.mp hxy_disj (by simp)
        have hdx2 : x₂ ∉ ({x₁, y₁} : Finset α) := Finset.disjoint_right.mp hxy_disj (by simp)
        have hdy2 : y₂ ∉ ({x₁, y₁} : Finset α) := Finset.disjoint_right.mp hxy_disj (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdx1 hdy1 hdx2 hdy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · refine Or.inl ⟨by simp, ?_⟩
          rw [hf₂_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hs₁x₁, hdx1.1, hdx1.2⟩
        · refine Or.inl ⟨by simp, ?_⟩
          rw [hf₂_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hs₁y₁, hdy1.1, hdy1.2⟩
        · refine Or.inr ⟨by simp, ?_⟩
          rw [hf₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hs₁x₂, hdx2.1, hdx2.2⟩
        · refine Or.inr ⟨by simp, ?_⟩
          rw [hf₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hs₁y₂, hdy2.1, hdy2.2⟩
      rcases hz_or with ⟨-, hnot2⟩ | ⟨-, hnot1⟩
      · refine ⟨f₁, fun g hg => ?_⟩
        obtain ⟨hg1, hgF⟩ := Finset.mem_erase.mp hg
        obtain ⟨hgQ, hzg⟩ := Finset.mem_filter.mp hgF
        have hgK : g ∈ K := (Finset.mem_insert.mp (hQM hgQ)).resolve_left (fun h => hzs₀ (by change z ∈ S₀ a₁ b₁ a₂ b₂; rwa [← h]))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr ?_⟩, hzg⟩
        intro hs₁g
        have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
        rcases Finset.mem_insert.mp hg12 with rfl | hg2
        · exact hg1 rfl
        · rw [Finset.mem_singleton.mp hg2] at hzg; exact hnot2 hzg
      · refine ⟨f₂, fun g hg => ?_⟩
        obtain ⟨hg2, hgF⟩ := Finset.mem_erase.mp hg
        obtain ⟨hgQ, hzg⟩ := Finset.mem_filter.mp hgF
        have hgK : g ∈ K := (Finset.mem_insert.mp (hQM hgQ)).resolve_left (fun h => hzs₀ (by change z ∈ S₀ a₁ b₁ a₂ b₂; rwa [← h]))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr ?_⟩, hzg⟩
        intro hs₁g
        have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
        rcases Finset.mem_insert.mp hg12 with rfl | hg2'
        · exact hnot1 hzg
        · exact hg2 (Finset.mem_singleton.mp hg2')
    obtain ⟨fbad, hsub⟩ := h_at_most_1
    have h1 := Finset.card_le_card hsub
    have h2 : (Q.filter (z ∈ ·)).card - 1 ≤ ((Q.filter (z ∈ ·)).erase fbad).card := by
      by_cases hmem : fbad ∈ Q.filter (z ∈ ·)
      · rw [Finset.card_erase_of_mem hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    unfold deg at hQ3 ⊢; omega
  -- Helper: any transversal T of D of size tau D hitting e₂' = {a₂, b₂}, f₁' = {x₁, y₁}, f₂' = {x₂, y₂} contradicts tau H = tau D + 2!
  have hno_hit_e2 : ∀ T : Finset α, IsTauSet D T →
      (a₂ ∈ T ∨ b₂ ∈ T) → (x₁ ∈ T ∨ y₁ ∈ T) → (x₂ ∈ T ∨ y₂ ∈ T) → False := by
    intro T hT h2 h1 h3
    have htr : IsTransversal H (insert v₁ T) := by
      intro g hg
      by_cases hgD : g ∈ D
      · obtain ⟨z, hz⟩ := hT.1 g hgD; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
      · by_cases hgK : g ∈ K
        · have hs₁g : s₁ ∈ g := by
            by_contra hnot; exact hgD (Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr hnot⟩)
          have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
          rcases Finset.mem_insert.mp hg12 with rfl | hg2
          · rcases h1 with hx | hy
            · exact ⟨x₁, Finset.mem_inter.mpr ⟨hf₁_eq ▸ by simp, Finset.mem_insert_of_mem hx⟩⟩
            · exact ⟨y₁, Finset.mem_inter.mpr ⟨hf₁_eq ▸ by simp, Finset.mem_insert_of_mem hy⟩⟩
          · rw [Finset.mem_singleton.mp hg2]
            rcases h3 with hx | hy
            · exact ⟨x₂, Finset.mem_inter.mpr ⟨hf₂_eq ▸ by simp, Finset.mem_insert_of_mem hx⟩⟩
            · exact ⟨y₂, Finset.mem_inter.mpr ⟨hf₂_eq ▸ by simp, Finset.mem_insert_of_mem hy⟩⟩
        · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
          · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
          · rcases h2 with ha | hb
            · exact ⟨a₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem ha⟩⟩
            · exact ⟨b₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem hb⟩⟩
    have hle := (tau_le_card htr).trans (Finset.card_insert_le _ _)
    rw [hT.2] at hle; omega
  -- Similarly, hitting b₁', f₁', f₂' contradicts tau H = tau D + 2 (add v₂ instead of v₁)!
  have hno_hit_b1 : ∀ T : Finset α, IsTauSet D T →
      b₁' ∈ T → (x₁ ∈ T ∨ y₁ ∈ T) → (x₂ ∈ T ∨ y₂ ∈ T) → False := by
    intro T hT hb1 h1 h3
    have htr : IsTransversal H (insert v₂ T) := by
      intro g hg
      by_cases hgD : g ∈ D
      · obtain ⟨z, hz⟩ := hT.1 g hgD; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_insert_of_mem hzT⟩⟩
      · by_cases hgK : g ∈ K
        · have hs₁g : s₁ ∈ g := by
            by_contra hnot; exact hgD (Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr hnot⟩)
          have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
          rcases Finset.mem_insert.mp hg12 with rfl | hg2
          · rcases h1 with hx | hy
            · exact ⟨x₁, Finset.mem_inter.mpr ⟨hf₁_eq ▸ by simp, Finset.mem_insert_of_mem hx⟩⟩
            · exact ⟨y₁, Finset.mem_inter.mpr ⟨hf₁_eq ▸ by simp, Finset.mem_insert_of_mem hy⟩⟩
          · rw [Finset.mem_singleton.mp hg2]
            rcases h3 with hx | hy
            · exact ⟨x₂, Finset.mem_inter.mpr ⟨hf₂_eq ▸ by simp, Finset.mem_insert_of_mem hx⟩⟩
            · exact ⟨y₂, Finset.mem_inter.mpr ⟨hf₂_eq ▸ by simp, Finset.mem_insert_of_mem hy⟩⟩
        · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
          have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hg, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
          rcases hg3 with rfl | rfl | rfl
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
          · exact ⟨b₁', Finset.mem_inter.mpr ⟨he₁_eq ▸ by simp, Finset.mem_insert_of_mem hb1⟩⟩
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
    have hle := (tau_le_card htr).trans (Finset.card_insert_le _ _)
    rw [hT.2] at hle; omega
  -- All 7 vertices {b₁', a₂, b₂, x₁, y₁, x₂, y₂} lie in verts D!
  have hall_in_D : b₁' ∈ verts D ∧ a₂ ∈ verts D ∧ b₂ ∈ verts D ∧
      x₁ ∈ verts D ∧ y₁ ∈ verts D ∧ x₂ ∈ verts D ∧ y₂ ∈ verts D := by
    rw [hvertsD_eq]
    have hS : S a₁ b₁ a₂ b₂ ⊆ verts K := c.s_subset_verts_H₁ hH
    have hb₁'S : b₁' ∈ S a₁ b₁ a₂ b₂ := by
      have : b₁' ∈ ({v₁, a₁, b₁} : Finset α) := he₁_eq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact ((triple_ne hL (he₁_eq ▸ c.mem_e₁)).2.1 rfl).elim
      · simp [S]
      · simp [S]
    refine ⟨Finset.mem_erase.mpr ⟨Ne.symm hs₁b₁', hS hb₁'S⟩,
      Finset.mem_erase.mpr ⟨fun h => hs₁_not2 (h ▸ by simp), hS (by simp [S])⟩,
      Finset.mem_erase.mpr ⟨fun h => hs₁_not2 (h ▸ by simp), hS (by simp [S])⟩,
      Finset.mem_erase.mpr ⟨Ne.symm hs₁x₁, mem_verts_of_mem hf₁K.1 (hf₁_eq ▸ by simp)⟩,
      Finset.mem_erase.mpr ⟨Ne.symm hs₁y₁, mem_verts_of_mem hf₁K.1 (hf₁_eq ▸ by simp)⟩,
      Finset.mem_erase.mpr ⟨Ne.symm hs₁x₂, mem_verts_of_mem hf₂K.1 (hf₂_eq ▸ by simp)⟩,
      Finset.mem_erase.mpr ⟨Ne.symm hs₁y₂, mem_verts_of_mem hf₂K.1 (hf₂_eq ▸ by simp)⟩⟩
  have hB_eq : B = {b₁', a₂, b₂, x₁, y₁, x₂, y₂} := by
    ext z; simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_nbrs]
    constructor
    · rintro (h | ⟨hzs, g, hgK, hs₁g, hzg⟩)
      · rcases h with rfl | rfl | rfl <;> simp
      · have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
        rcases Finset.mem_insert.mp hg12 with rfl | hg2
        · rw [hf₁_eq] at hzg; simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
          rcases hzg with rfl | rfl | rfl
          · exact (hzs rfl).elim
          · simp
          · simp
        · rw [Finset.mem_singleton.mp hg2, hf₂_eq] at hzg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
          rcases hzg with rfl | rfl | rfl
          · exact (hzs rfl).elim
          · simp
          · simp
    · intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨Ne.symm hs₁x₁, f₁, hf₁K.1, hf₁K.2, hf₁_eq ▸ by simp⟩
      · exact Or.inr ⟨Ne.symm hs₁y₁, f₁, hf₁K.1, hf₁K.2, hf₁_eq ▸ by simp⟩
      · exact Or.inr ⟨Ne.symm hs₁x₂, f₂, hf₂K.1, hf₂K.2, hf₂_eq ▸ by simp⟩
      · exact Or.inr ⟨Ne.symm hs₁y₂, f₂, hf₂K.1, hf₂K.2, hf₂_eq ▸ by simp⟩
  have hlightC : ∀ C ∈ comps D, IsLight C := fun C hC =>
    ⟨InK.mono hH.1 ((isClosedIn_of_mem_comps hC).1.trans hDH), ncomp_of_mem_comps hC, hall_light C hC⟩
  -- NOW SPLIT INTO Lc.card = 2 vs Lc.card = 3!
  rcases hLc23 with hL2 | hL3
  · -- ============== CASE ℓ = 2: comps D = {C₁, C₂}, φ(C₁) = φ(C₂) = 0! ==============
    have hcD2 : (comps D).card = 2 := by omega
    obtain ⟨C₁, C₂, hC₁₂, hcomps_eq⟩ := Finset.card_eq_two.mp hcD2
    have hC₁ : C₁ ∈ comps D := by rw [hcomps_eq]; simp
    have hC₂ : C₂ ∈ comps D := by rw [hcomps_eq]; simp
    have hdisj12 : Disjoint (verts C₁) (verts C₂) :=
      comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₂) hC₁₂
    have hD_eq : D = C₁ ∪ C₂ := by
      have h := biUnion_comps hneD; rw [hcomps_eq] at h; rw [← h]; ext e; simp
    have hphi12 : phi C₁ = 0 ∧ phi C₂ = 0 := by
      have hsum := phi_eq_sum_comps hneD
      rw [hcomps_eq, Finset.sum_pair hC₁₂] at hsum
      have h01 := hphiD_nn C₁ hC₁; have h02 := hphiD_nn C₂ hC₂
      have hphiD_le0 : phi D ≤ 0 := by unfold phi at hphiH ⊢; omega
      omega
    have hmem_or : ∀ z ∈ verts D, z ∈ verts C₁ ∨ z ∈ verts C₂ := by
      intro z hz; rw [hD_eq, verts_union] at hz; exact Finset.mem_union.mp hz
    have htauD_split : tau D = tau C₁ + tau C₂ := by
      rw [hD_eq]; exact tau_union_of_disjoint (fun e he => hneD e ((isClosedIn_of_mem_comps hC₁).1 he))
        (fun e he => hneD e ((isClosedIn_of_mem_comps hC₂).1 he)) hdisj12
    -- Helper: combining a τ-set of C₁ and a τ-set of C₂ yields a τ-set of D!
    have hcomb : ∀ T₁ T₂, IsTauSet C₁ T₁ → IsTauSet C₂ T₂ → IsTauSet D (T₁ ∪ T₂) := by
      intro T₁ T₂ hT₁ hT₂
      have htr : IsTransversal D (T₁ ∪ T₂) := by
        intro g hg; rw [hD_eq] at hg; rcases Finset.mem_union.mp hg with hg1 | hg2
        · obtain ⟨z, hz⟩ := hT₁.1 g hg1; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_left _ hzT⟩⟩
        · obtain ⟨z, hz⟩ := hT₂.1 g hg2; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_right _ hzT⟩⟩
      exact ⟨htr, le_antisymm ((Finset.card_union_le _ _).trans (by rw [hT₁.2, hT₂.2, htauD_split])) (tau_le_card htr)⟩
    have hcard_lt3 : C₁.card + 3 ≤ H.card ∧ C₂.card + 3 ≤ H.card := by
      have h1 := Finset.card_le_card (isClosedIn_of_mem_comps hC₁).1
      have h2 := Finset.card_le_card (isClosedIn_of_mem_comps hC₂).1
      omega
    -- Non-adjacency in any C ∈ comps D of endpoints of e₂, f₁, f₂:
    have hnadj_f₁ : ∀ C ∈ comps D, ∀ g ∈ C, ¬ (x₁ ∈ g ∧ y₁ ∈ g) := fun C hC g hg ⟨hx, hy⟩ => by
      have hgK := hDK ((isClosedIn_of_mem_comps hC).1 hg)
      have hne' : g ≠ f₁ := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).2 (h ▸ hf₁K.2) (by simp)
      exact hne' (eq_of_two_common hKK.1 hgK hf₁K.1 hx₁y₁ hx hy (hf₁_eq ▸ by simp) (hf₁_eq ▸ by simp))
    have hnadj_f₂ : ∀ C ∈ comps D, ∀ g ∈ C, ¬ (x₂ ∈ g ∧ y₂ ∈ g) := fun C hC g hg ⟨hx, hy⟩ => by
      have hgK := hDK ((isClosedIn_of_mem_comps hC).1 hg)
      have hne' : g ≠ f₂ := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).2 (h ▸ hf₂K.2) (by simp)
      exact hne' (eq_of_two_common hKK.1 hgK hf₂K.1 hx₂y₂ hx hy (hf₂_eq ▸ by simp) (hf₂_eq ▸ by simp))
    have hnadj_e₂ : ∀ C ∈ comps D, ∀ g ∈ C, ¬ (a₂ ∈ g ∧ b₂ ∈ g) := fun C hC g hg ⟨ha, hb⟩ => by
      have hgH := hDH ((isClosedIn_of_mem_comps hC).1 hg)
      have hne' : g ≠ {v₂, a₂, b₂} := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hDK ((isClosedIn_of_mem_comps hC).1 hg))).2 (h ▸ by simp : v₂ ∈ g) (by simp)
      exact hne' (eq_of_two_common hL hgH c.mem_e₂ ha₂b₂ ha hb (by simp) (by simp))
    -- Core symmetric killer for (C_a, C_b) = (C₁, C₂) or (C₂, C₁):
    -- (1) If both x₁, y₁ ∈ C_b and some z₂ ∈ {x₂, y₂} lies in C_a: killed by lemma1c!
    have kill_same_f1 : ∀ Ca Cb, Ca ∈ comps D → Cb ∈ comps D → Ca ≠ Cb →
        (∀ T₁ T₂, IsTauSet Ca T₁ → IsTauSet Cb T₂ → IsTauSet D (T₁ ∪ T₂)) →
        phi Ca = 0 → phi Cb = 0 → Ca.card + 3 ≤ H.card → Cb.card + 3 ≤ H.card →
        x₁ ∈ verts Cb → y₁ ∈ verts Cb → (x₂ ∈ verts Ca ∨ y₂ ∈ verts Ca) → False := by
      intro Ca Cb hCa hCb hCab hcomb' hpa hpb hca hcb hx1b hy1b h2a
      obtain ⟨z₂, hz₂_or, hz₂a⟩ : ∃ z₂, (z₂ = x₂ ∨ z₂ = y₂) ∧ z₂ ∈ verts Ca := by
        rcases h2a with h | h; exact ⟨x₂, Or.inl rfl, h⟩; exact ⟨y₂, Or.inr rfl, h⟩
      by_cases he2b : a₂ ∈ verts Cb ∨ b₂ ∈ verts Cb
      · obtain ⟨w, hw_or, hwb⟩ : ∃ w, (w = a₂ ∨ w = b₂) ∧ w ∈ verts Cb := by
          rcases he2b with h | h; exact ⟨a₂, Or.inl rfl, h⟩; exact ⟨b₂, Or.inr rfl, h⟩
        have hwx1 : w ≠ x₁ := fun h => hxy_notS x₁ (by simp) (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
        have hwy1 : w ≠ y₁ := fun h => hxy_notS y₁ (by simp) (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
        obtain ⟨Ta, hTa, hz₂Ta⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hz₂a
        have h1c := lemma1c hH (hlightC Cb hCb).1 (ncomp_of_mem_comps hCb) hcb hwb hx1b hy1b
          hwx1 hwy1 hx₁y₁ (hnadj_f₁ Cb hCb)
          (fun Tb hTb ⟨hwT, hx1T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (Or.inl (Finset.mem_union_right _ hx1T))
            (by rcases hz₂_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hz₂Ta); exact Or.inr (Finset.mem_union_left _ hz₂Ta)))
          (fun Tb hTb ⟨hwT, hy1T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (Or.inr (Finset.mem_union_right _ hy1T))
            (by rcases hz₂_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hz₂Ta); exact Or.inr (Finset.mem_union_left _ hz₂Ta)))
        omega
      · push Not at he2b
        have hpair : (Ca = C₁ ∧ Cb = C₂) ∨ (Ca = C₂ ∧ Cb = C₁) := by
          rw [hcomps_eq] at hCa hCb; simp only [Finset.mem_insert, Finset.mem_singleton] at hCa hCb
          rcases hCa with h1 | h1 <;> rcases hCb with h2 | h2
          · exact (hCab (h1.trans h2.symm)).elim
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact (hCab (h1.trans h2.symm)).elim
        have ha₂a : a₂ ∈ verts Ca := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]; exact (hmem_or a₂ hall_in_D.2.1).resolve_right (by rw [← h2]; exact he2b.1)
          · rw [h1]; exact (hmem_or a₂ hall_in_D.2.1).resolve_left (by rw [← h2]; exact he2b.1)
        have hb₂a : b₂ ∈ verts Ca := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]; exact (hmem_or b₂ hall_in_D.2.2.1).resolve_right (by rw [← h2]; exact he2b.2)
          · rw [h1]; exact (hmem_or b₂ hall_in_D.2.2.1).resolve_left (by rw [← h2]; exact he2b.2)
        have hz₂a2 : z₂ ≠ a₂ := fun h => hxy_notS z₂ (by rcases hz₂_or with rfl | rfl <;> simp) (by rw [h]; simp [S])
        have hz₂b2 : z₂ ≠ b₂ := fun h => hxy_notS z₂ (by rcases hz₂_or with rfl | rfl <;> simp) (by rw [h]; simp [S])
        obtain ⟨Tb, hTb, hx1Tb⟩ := (hlightC Cb hCb).exists_tauSet_mem hH (by omega) hx1b
        have h1c := lemma1c hH (hlightC Ca hCa).1 (ncomp_of_mem_comps hCa) hca hz₂a ha₂a hb₂a
          hz₂a2 hz₂b2 ha₂b₂ (hnadj_e₂ Ca hCa)
          (fun Ta hTa ⟨hzT, haT⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (Or.inl (Finset.mem_union_left _ haT)) (Or.inl (Finset.mem_union_right _ hx1Tb))
            (by rcases hz₂_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hzT); exact Or.inr (Finset.mem_union_left _ hzT)))
          (fun Ta hTa ⟨hzT, hbT⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (Or.inr (Finset.mem_union_left _ hbT)) (Or.inl (Finset.mem_union_right _ hx1Tb))
            (by rcases hz₂_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hzT); exact Or.inr (Finset.mem_union_left _ hzT)))
        omega
    -- (2) Symmetric: both x₂, y₂ ∈ C_b and some z₁ ∈ {x₁, y₁} ∈ C_a:
    have kill_same_f2 : ∀ Ca Cb, Ca ∈ comps D → Cb ∈ comps D → Ca ≠ Cb →
        (∀ T₁ T₂, IsTauSet Ca T₁ → IsTauSet Cb T₂ → IsTauSet D (T₁ ∪ T₂)) →
        phi Ca = 0 → phi Cb = 0 → Ca.card + 3 ≤ H.card → Cb.card + 3 ≤ H.card →
        x₂ ∈ verts Cb → y₂ ∈ verts Cb → (x₁ ∈ verts Ca ∨ y₁ ∈ verts Ca) → False := by
      intro Ca Cb hCa hCb hCab hcomb' hpa hpb hca hcb hx2b hy2b h1a
      obtain ⟨z₁, hz₁_or, hz₁a⟩ : ∃ z₁, (z₁ = x₁ ∨ z₁ = y₁) ∧ z₁ ∈ verts Ca := by
        rcases h1a with h | h; exact ⟨x₁, Or.inl rfl, h⟩; exact ⟨y₁, Or.inr rfl, h⟩
      by_cases he2b : a₂ ∈ verts Cb ∨ b₂ ∈ verts Cb
      · obtain ⟨w, hw_or, hwb⟩ : ∃ w, (w = a₂ ∨ w = b₂) ∧ w ∈ verts Cb := by
          rcases he2b with h | h; exact ⟨a₂, Or.inl rfl, h⟩; exact ⟨b₂, Or.inr rfl, h⟩
        have hwx2 : w ≠ x₂ := fun h => hxy_notS x₂ (by simp) (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
        have hwy2 : w ≠ y₂ := fun h => hxy_notS y₂ (by simp) (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
        obtain ⟨Ta, hTa, hz₁Ta⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hz₁a
        have h1c := lemma1c hH (hlightC Cb hCb).1 (ncomp_of_mem_comps hCb) hcb hwb hx2b hy2b
          hwx2 hwy2 hx₂y₂ (hnadj_f₂ Cb hCb)
          (fun Tb hTb ⟨hwT, hx2T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (by rcases hz₁_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hz₁Ta); exact Or.inr (Finset.mem_union_left _ hz₁Ta))
            (Or.inl (Finset.mem_union_right _ hx2T)))
          (fun Tb hTb ⟨hwT, hy2T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (by rcases hz₁_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hz₁Ta); exact Or.inr (Finset.mem_union_left _ hz₁Ta))
            (Or.inr (Finset.mem_union_right _ hy2T)))
        omega
      · push Not at he2b
        have hpair : (Ca = C₁ ∧ Cb = C₂) ∨ (Ca = C₂ ∧ Cb = C₁) := by
          rw [hcomps_eq] at hCa hCb; simp only [Finset.mem_insert, Finset.mem_singleton] at hCa hCb
          rcases hCa with h1 | h1 <;> rcases hCb with h2 | h2
          · exact (hCab (h1.trans h2.symm)).elim
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact (hCab (h1.trans h2.symm)).elim
        have ha₂a : a₂ ∈ verts Ca := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]; exact (hmem_or a₂ hall_in_D.2.1).resolve_right (by rw [← h2]; exact he2b.1)
          · rw [h1]; exact (hmem_or a₂ hall_in_D.2.1).resolve_left (by rw [← h2]; exact he2b.1)
        have hb₂a : b₂ ∈ verts Ca := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]; exact (hmem_or b₂ hall_in_D.2.2.1).resolve_right (by rw [← h2]; exact he2b.2)
          · rw [h1]; exact (hmem_or b₂ hall_in_D.2.2.1).resolve_left (by rw [← h2]; exact he2b.2)
        have hz₁a2 : z₁ ≠ a₂ := fun h => hxy_notS z₁ (by rcases hz₁_or with rfl | rfl <;> simp) (by rw [h]; simp [S])
        have hz₁b2 : z₁ ≠ b₂ := fun h => hxy_notS z₁ (by rcases hz₁_or with rfl | rfl <;> simp) (by rw [h]; simp [S])
        obtain ⟨Tb, hTb, hx2Tb⟩ := (hlightC Cb hCb).exists_tauSet_mem hH (by omega) hx2b
        have h1c := lemma1c hH (hlightC Ca hCa).1 (ncomp_of_mem_comps hCa) hca hz₁a ha₂a hb₂a
          hz₁a2 hz₁b2 ha₂b₂ (hnadj_e₂ Ca hCa)
          (fun Ta hTa ⟨hzT, haT⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (Or.inl (Finset.mem_union_left _ haT))
            (by rcases hz₁_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hzT); exact Or.inr (Finset.mem_union_left _ hzT))
            (Or.inl (Finset.mem_union_right _ hx2Tb)))
          (fun Ta hTa ⟨hzT, hbT⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
            (Or.inr (Finset.mem_union_left _ hbT))
            (by rcases hz₁_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hzT); exact Or.inr (Finset.mem_union_left _ hzT))
            (Or.inl (Finset.mem_union_right _ hx2Tb)))
        omega
    -- (3) All four x₁, y₁, x₂, y₂ ∈ Cb: then Ca meets {b₁', a₂, b₂} in ≥ 2 verts (so meets {a₂, b₂}), and lemma1c on Cb at (x₁, x₂, y₂) kills it!
    have kill_all4 : ∀ Ca Cb, Ca ∈ comps D → Cb ∈ comps D → Ca ≠ Cb →
        (∀ T₁ T₂, IsTauSet Ca T₁ → IsTauSet Cb T₂ → IsTauSet D (T₁ ∪ T₂)) →
        phi Cb = 0 → Cb.card + 3 ≤ H.card →
        x₁ ∈ verts Cb → y₁ ∈ verts Cb → x₂ ∈ verts Cb → y₂ ∈ verts Cb → False := by
      intro Ca Cb hCa hCb hCab hcomb' hpb hcb hx1b hy1b hx2b hy2b
      have hd_ab := comps_pairwiseDisjoint D (Finset.mem_coe.mpr hCa) (Finset.mem_coe.mpr hCb) hCab
      -- verts Ca ∩ B ⊆ {b₁', a₂, b₂}, and |verts Ca ∩ B| ≥ 2 -> Ca must contain a₂ or b₂!
      have he2a : a₂ ∈ verts Ca ∨ b₂ ∈ verts Ca := by
        by_contra hnone; push Not at hnone
        have hsub1 : verts Ca ∩ B ⊆ {b₁'} := by
          intro z hz; obtain ⟨hzCa, hzB⟩ := Finset.mem_inter.mp hz
          rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
          rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact (hnone.1 hzCa).elim
          · exact (hnone.2 hzCa).elim
          · exact (Finset.disjoint_left.mp hd_ab hzCa hx1b).elim
          · exact (Finset.disjoint_left.mp hd_ab hzCa hy1b).elim
          · exact (Finset.disjoint_left.mp hd_ab hzCa hx2b).elim
          · exact (Finset.disjoint_left.mp hd_ab hzCa hy2b).elim
        have h1 := (hC_ge2 Ca hCa (hall_light Ca hCa)).trans (Finset.card_le_card hsub1)
        rw [Finset.card_singleton] at h1; omega
      obtain ⟨w, hw_or, hwa⟩ : ∃ w, (w = a₂ ∨ w = b₂) ∧ w ∈ verts Ca := by
        rcases he2a with h | h; exact ⟨a₂, Or.inl rfl, h⟩; exact ⟨b₂, Or.inr rfl, h⟩
      obtain ⟨Ta, hTa, hwTa⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by have := Finset.card_le_card (isClosedIn_of_mem_comps hCa).1; omega) hwa
      have hx1x2 : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hxy_disj
        (show x₁ ∈ ({x₁, y₁} : Finset α) from by simp) (h ▸ by simp)
      have hx1y2 : x₁ ≠ y₂ := fun h => Finset.disjoint_left.mp hxy_disj
        (show x₁ ∈ ({x₁, y₁} : Finset α) from by simp) (h ▸ by simp)
      have h1c := lemma1c hH (hlightC Cb hCb).1 (ncomp_of_mem_comps hCb) hcb hx1b hx2b hy2b
        hx1x2 hx1y2 hx₂y₂ (hnadj_f₂ Cb hCb)
        (fun Tb hTb ⟨hx1T, hx2T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
          (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hwTa); exact Or.inr (Finset.mem_union_left _ hwTa))
          (Or.inl (Finset.mem_union_right _ hx1T)) (Or.inl (Finset.mem_union_right _ hx2T)))
        (fun Tb hTb ⟨hx1T, hy2T⟩ => hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb)
          (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hwTa); exact Or.inr (Finset.mem_union_left _ hwTa))
          (Or.inl (Finset.mem_union_right _ hx1T)) (Or.inr (Finset.mem_union_right _ hy2T)))
      omega
    -- (4) Split case: u₁ ∈ {x₁, y₁} ∩ Ca, v₁' ∈ {x₁, y₁} ∩ Cb, u₂ ∈ {x₂, y₂} ∩ Ca, v₂' ∈ {x₂, y₂} ∩ Cb, and w ∈ {a₂, b₂} ∩ Cb!
    have kill_split : ∀ Ca Cb, Ca ∈ comps D → Cb ∈ comps D → Ca ≠ Cb →
        (∀ T₁ T₂, IsTauSet Ca T₁ → IsTauSet Cb T₂ → IsTauSet D (T₁ ∪ T₂)) →
        phi Ca = 0 → phi Cb = 0 → Ca.card + 3 ≤ H.card → Cb.card + 3 ≤ H.card →
        ∀ u₁ v₁' u₂ v₂', (u₁ = x₁ ∨ u₁ = y₁) → (v₁' = x₁ ∨ v₁' = y₁) →
        (u₂ = x₂ ∨ u₂ = y₂) → (v₂' = x₂ ∨ v₂' = y₂) →
        u₁ ∈ verts Ca → v₁' ∈ verts Cb → u₂ ∈ verts Ca → v₂' ∈ verts Cb →
        (a₂ ∈ verts Cb ∨ b₂ ∈ verts Cb) → False := by
      intro Ca Cb hCa hCb hCab hcomb' hpa hpb hca hcb u₁ v₁' u₂ v₂' hu₁ hv₁' hu₂ hv₂' hu₁a hv₁'b hu₂a hv₂'b he2b
      obtain ⟨w, hw_or, hwb⟩ : ∃ w, (w = a₂ ∨ w = b₂) ∧ w ∈ verts Cb := by
        rcases he2b with h | h; exact ⟨a₂, Or.inl rfl, h⟩; exact ⟨b₂, Or.inr rfl, h⟩
      have hv12 : v₁' ≠ v₂' := fun h =>
        Finset.disjoint_left.mp hxy_disj
          (show v₁' ∈ ({x₁, y₁} : Finset α) from by rcases hv₁' with rfl | rfl <;> simp)
          (h ▸ by rcases hv₂' with rfl | rfl <;> simp)
      have hwv1 : w ≠ v₁' := fun h => hxy_notS v₁' (by rcases hv₁' with rfl | rfl <;> simp)
        (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
      have hwv2 : w ≠ v₂' := fun h => hxy_notS v₂' (by rcases hv₂' with rfl | rfl <;> simp)
        (by rcases hw_or with rfl | rfl <;> rw [← h] <;> simp [S])
      obtain ⟨Ta1, hTa1, hu₁Ta⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hu₁a
      obtain ⟨Ta2, hTa2, hu₂Ta⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hu₂a
      -- If v₁' and v₂' are NOT adjacent in Cb, lemma1c at (w, v₁', v₂') kills Cb!
      by_cases hadj : ∃ g ∈ Cb, v₁' ∈ g ∧ v₂' ∈ g
      · obtain ⟨g, hgCb, hv₁g, hv₂g⟩ := hadj
        -- Both v₁' and v₂' have deg Cb ≥ 2 (same as deg D ≥ 2 since Cb is a closed component of D!)
        have hdeg_Cb : ∀ z ∈ verts Cb, deg Cb z = deg D z := fun z hz => by
          unfold deg; congr 1; ext e; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨he, hze⟩; exact ⟨(isClosedIn_of_mem_comps hCb).1 he, hze⟩
          · rintro ⟨he, hze⟩; exact ⟨(isClosedIn_of_mem_comps hCb).2 e he (Finset.not_disjoint_iff.mpr ⟨z, hze, hz⟩), hze⟩
        have hdv1 : 2 ≤ deg Cb v₁' := by
          rw [hdeg_Cb v₁' hv₁'b]; exact hdegD_ge2 v₁' (by rcases hv₁' with rfl | rfl <;> simp)
        have hdv2 : 2 ≤ deg Cb v₂' := by
          rw [hdeg_Cb v₂' hv₂'b]; exact hdegD_ge2 v₂' (by rcases hv₂' with rfl | rfl <;> simp)
        -- By Adjacent-Pair Compatibility Lemma on Cb (phi Cb = 0), v₁' and v₂' are COMPATIBLE in Cb!
        obtain ⟨Tb, hTb, hv₁Tb, hv₂Tb⟩ := adj_pair_compat hH (hlightC Cb hCb).1 (ncomp_of_mem_comps hCb)
          (by omega) (le_of_eq hpb) hgCb hv₁g hv₂g hv12 hdv1 hdv2
        -- If Ca contains a₂, b₂, or b₁', then Ta ∪ Tb covers H!
        by_cases ha2a : a₂ ∈ verts Ca
        · obtain ⟨Ta, hTa, hza⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) ha2a
          exact hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb) (Or.inl (Finset.mem_union_left _ hza))
            (by rcases hv₁' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₁Tb); exact Or.inr (Finset.mem_union_right _ hv₁Tb))
            (by rcases hv₂' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₂Tb); exact Or.inr (Finset.mem_union_right _ hv₂Tb))
        by_cases hb2a : b₂ ∈ verts Ca
        · obtain ⟨Ta, hTa, hza⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hb2a
          exact hno_hit_e2 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb) (Or.inr (Finset.mem_union_left _ hza))
            (by rcases hv₁' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₁Tb); exact Or.inr (Finset.mem_union_right _ hv₁Tb))
            (by rcases hv₂' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₂Tb); exact Or.inr (Finset.mem_union_right _ hv₂Tb))
        by_cases hb1a : b₁' ∈ verts Ca
        · obtain ⟨Ta, hTa, hza⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hb1a
          exact hno_hit_b1 (Ta ∪ Tb) (hcomb' Ta Tb hTa hTb) (Finset.mem_union_left _ hza)
            (by rcases hv₁' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₁Tb); exact Or.inr (Finset.mem_union_right _ hv₁Tb))
            (by rcases hv₂' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv₂Tb); exact Or.inr (Finset.mem_union_right _ hv₂Tb))
        -- Otherwise, Ca ONLY meets H \ Ca at {u₁, u₂} via {f₁, f₂}! Replace Ca by {u₁, u₂, z_fresh} -> H' has TWO leaves (x and z_fresh) and φ(H') ≤ 0!
        have hu₁₂ : u₁ ≠ u₂ := fun h =>
          Finset.disjoint_left.mp hxy_disj
            (show u₁ ∈ ({x₁, y₁} : Finset α) from by rcases hu₁ with rfl | rfl <;> simp)
            (h ▸ by rcases hu₂ with rfl | rfl <;> simp)
        have hCa_ge2 : 2 ≤ Ca.card := by
          have hd_eq : deg Ca u₁ = deg D u₁ := by
            unfold deg; congr 1; ext e; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨he, hze⟩; exact ⟨(isClosedIn_of_mem_comps hCa).1 he, hze⟩
            · rintro ⟨he, hze⟩; exact ⟨(isClosedIn_of_mem_comps hCa).2 e he (Finset.not_disjoint_iff.mpr ⟨u₁, hze, hu₁a⟩), hze⟩
          have hd2 := hdegD_ge2 u₁ (by rcases hu₁ with rfl | rfl <;> simp)
          have hsub : Ca.filter (u₁ ∈ ·) ⊆ Ca := Finset.filter_subset _ _
          have := Finset.card_le_card hsub; unfold deg at hd_eq hd2; omega
        have hd_ab := comps_pairwiseDisjoint D (Finset.mem_coe.mpr hCa) (Finset.mem_coe.mpr hCb) hCab
        have hCa_only : ∀ g ∈ H \ Ca, ∀ z ∈ g, z ∈ verts Ca → z = u₁ ∨ z = u₂ := by
          intro g hgR z hzg hzCa
          have hzB := hcut_D Ca hCa g hgR z hzg hzCa
          rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
          rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hb1a hzCa).elim
          · exact (ha2a hzCa).elim
          · exact (hb2a hzCa).elim
          · rcases hu₁ with h | h; exact Or.inl h.symm
            · rcases hv₁' with hv | hv
              · exact (Finset.disjoint_left.mp hd_ab hzCa (hv ▸ hv₁'b)).elim
              · -- u₁ = y₁ and v₁' = y₁ impossible since Ca, Cb disjoint!
                exact (Finset.disjoint_left.mp hd_ab (h ▸ hu₁a) (hv ▸ hv₁'b)).elim
          · rcases hu₁ with h | h
            · rcases hv₁' with hv | hv
              · exact (Finset.disjoint_left.mp hd_ab (h ▸ hu₁a) (hv ▸ hv₁'b)).elim
              · exact (Finset.disjoint_left.mp hd_ab hzCa (hv ▸ hv₁'b)).elim
            · exact Or.inl h.symm
          · rcases hu₂ with h | h; exact Or.inr h.symm
            · rcases hv₂' with hv | hv
              · exact (Finset.disjoint_left.mp hd_ab hzCa (hv ▸ hv₂'b)).elim
              · exact (Finset.disjoint_left.mp hd_ab (h ▸ hu₂a) (hv ▸ hv₂'b)).elim
          · rcases hu₂ with h | h
            · rcases hv₂' with hv | hv
              · exact (Finset.disjoint_left.mp hd_ab (h ▸ hu₂a) (hv ▸ hv₂'b)).elim
              · exact (Finset.disjoint_left.mp hd_ab hzCa (hv ▸ hv₂'b)).elim
            · exact Or.inr h.symm
        -- Glue fresh edge {u₁, u₂, zf} onto H \ Ca!
        obtain ⟨zf, hzfH⟩ := Infinite.exists_notMem_finset (verts H)
        have hCaH : Ca ⊆ H := (isClosedIn_of_mem_comps hCa).1.trans hDH
        let R := H \ Ca
        let fz : Finset α := {u₁, u₂, zf}
        let G' := insert fz R
        have hzfR : zf ∉ verts R := fun h => hzfH (verts_mono Finset.sdiff_subset h)
        have hzf1 : zf ≠ u₁ := fun h => hzfH (h ▸ verts_mono hCaH hu₁a)
        have hzf2 : zf ≠ u₂ := fun h => hzfH (h ▸ verts_mono hCaH hu₂a)
        have hfz3 : fz.card = 3 := Finset.card_eq_three.mpr ⟨u₁, u₂, zf, hu₁₂, Ne.symm hzf1, Ne.symm hzf2, rfl⟩
        have hfz_notR : fz ∉ R := fun h => hzfR (mem_verts_of_mem h (by simp [fz]))
        -- u₁ and u₂ share NO edge in R (any edge of R containing u₁ must be f₁, which doesn't contain u₂!)
        have hLR : IsL3 G' := by
          apply IsL3_insert (InK.mono hH.1 Finset.sdiff_subset).1 hfz3
          intro g hgR
          have hzg : zf ∉ g := fun h => hzfR (mem_verts_of_mem hgR h)
          rw [Finset.card_le_one]
          intro p hp q hq
          obtain ⟨hpg, hpfz⟩ := Finset.mem_inter.mp hp
          obtain ⟨hqg, hqfz⟩ := Finset.mem_inter.mp hq
          simp only [fz, Finset.mem_insert, Finset.mem_singleton] at hpfz hqfz
          have hno_u12 : ¬ (u₁ ∈ g ∧ u₂ ∈ g) := by
            rintro ⟨hu1g, hu2g⟩
            have hgH := (Finset.mem_sdiff.mp hgR).1
            have hgnotCa := (Finset.mem_sdiff.mp hgR).2
            by_cases hgD : g ∈ D
            · exact hgnotCa ((isClosedIn_of_mem_comps hCa).2 g hgD (Finset.not_disjoint_iff.mpr ⟨u₁, hu1g, hu₁a⟩))
            · by_cases hgK : g ∈ K
              · have hs₁g : s₁ ∈ g := by
                  by_contra hnot; exact hgD (Finset.mem_filter.mpr ⟨hgK, Finset.disjoint_singleton_right.mpr hnot⟩)
                have hg12 : g ∈ ({f₁, f₂} : Finset (Finset α)) := by rw [← hf_pair]; exact Finset.mem_filter.mpr ⟨hgK, hs₁g⟩
                rcases Finset.mem_insert.mp hg12 with rfl | hg2
                · rw [hf₁_eq] at hu2g; simp only [Finset.mem_insert, Finset.mem_singleton] at hu2g
                  rcases hu2g with h | h | h
                  · rcases hu₂ with rfl | rfl; exact hs₁x₂ h.symm; exact hs₁y₂ h.symm
                  · exact Finset.disjoint_left.mp hxy_disj (show x₁ ∈ ({x₁, y₁} : Finset α) from by simp)
                      (h ▸ by rcases hu₂ with rfl | rfl <;> simp)
                  · exact Finset.disjoint_left.mp hxy_disj (show y₁ ∈ ({x₁, y₁} : Finset α) from by simp)
                      (h ▸ by rcases hu₂ with rfl | rfl <;> simp)
                · rw [Finset.mem_singleton.mp hg2, hf₂_eq] at hu1g; simp only [Finset.mem_insert, Finset.mem_singleton] at hu1g
                  rcases hu1g with h | h | h
                  · rcases hu₁ with rfl | rfl; exact hs₁x₁ h.symm; exact hs₁y₁ h.symm
                  · exact Finset.disjoint_left.mp hxy_disj (show u₁ ∈ ({x₁, y₁} : Finset α) from by rcases hu₁ with rfl | rfl <;> simp)
                      (by rw [h]; simp)
                  · exact Finset.disjoint_left.mp hxy_disj (show u₁ ∈ ({x₁, y₁} : Finset α) from by rcases hu₁ with rfl | rfl <;> simp)
                      (by rw [h]; simp)
              · change g ∉ H₁ H v₁ v₂ at hgK; rw [c.H₁_eq_sdiff hL] at hgK
                have hg3 : g ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
                  by_contra hnot; exact hgK (Finset.mem_sdiff.mpr ⟨hgH, hnot⟩)
                have hu1K : u₁ ∈ verts K := verts_mono hDK (verts_mono (isClosedIn_of_mem_comps hCa).1 hu₁a)
                rw [hVK_eq] at hu1K
                simp only [Finset.mem_insert, Finset.mem_singleton] at hg3
                rcases hg3 with rfl | rfl | rfl
                · exact (Finset.mem_sdiff.mp hu1K).2 hu1g
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hu1g
                  rcases hu1g with rfl | rfl | rfl
                  · exact (Finset.mem_sdiff.mp hu1K).2 (by simp)
                  · exact hxy_notS u₁ (by rcases hu₁ with rfl | rfl <;> simp) (by simp [S])
                  · exact hxy_notS u₁ (by rcases hu₁ with rfl | rfl <;> simp) (by simp [S])
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hu1g
                  rcases hu1g with rfl | rfl | rfl
                  · exact (Finset.mem_sdiff.mp hu1K).2 (by simp)
                  · exact hxy_notS u₁ (by rcases hu₁ with rfl | rfl <;> simp) (by simp [S])
                  · exact hxy_notS u₁ (by rcases hu₁ with rfl | rfl <;> simp) (by simp [S])
          rcases hpfz with rfl | rfl | rfl <;> rcases hqfz with rfl | rfl | rfl
          all_goals first
            | rfl
            | exact (hzg hpg).elim
            | exact (hzg hqg).elim
            | exact (hno_u12 ⟨hpg, hqg⟩).elim
            | exact (hno_u12 ⟨hqg, hpg⟩).elim
        have hG'_inK : InK G' := ⟨hLR,
          F7Free_insert_of_fresh (InK.mono hH.1 Finset.sdiff_subset).2.1 (by simp [fz]) hzfR,
          No3Reg_insert_of_fresh (InK.mono hH.1 Finset.sdiff_subset).2.2 (by simp [fz]) hzfR⟩
        have hmG' : G'.card + Ca.card = H.card + 1 := by
          change (insert fz (H \ Ca)).card + Ca.card = H.card + 1
          rw [Finset.card_insert_of_notMem (show fz ∉ H \ Ca from hfz_notR)]
          have := Finset.card_sdiff_add_card_eq_card hCaH; omega
        have hf₁R : f₁ ∈ R := Finset.mem_sdiff.mpr ⟨hKH hf₁K.1, fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hCa).1 h)).2 hf₁K.2 (by simp)⟩
        have hf₂R : f₂ ∈ R := Finset.mem_sdiff.mpr ⟨hKH hf₂K.1, fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hCa).1 h)).2 hf₂K.2 (by simp)⟩
        have hu₁R : u₁ ∈ verts R := mem_verts_of_mem hf₁R (hf₁_eq ▸ by rcases hu₁ with rfl | rfl <;> simp)
        have hu₂R : u₂ ∈ verts R := mem_verts_of_mem hf₂R (hf₂_eq ▸ by rcases hu₂ with rfl | rfl <;> simp)
        -- Connectedness of G': every vertex of R reaches {u₁, u₂} in R, and fz joins u₁, u₂, zf!
        have hncG' : ncomp G' = 1 := by
          apply ncomp_eq_one_of_reachable (a := u₁) (mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp [fz]))
          intro z hz
          rw [verts_insert] at hz
          rcases Finset.mem_union.mp hz with hzf | hzR
          · exact reachable_of_mem_edge (Finset.mem_insert_self _ _) (by simp [fz]) hzf
          · have hsepR : ∀ g ∈ H, ∀ t ∈ g, t ∈ verts R → t ∉ ({u₁, u₂} : Finset α) → g ∈ R := by
              intro g hgH t htg htR ht12
              refine Finset.mem_sdiff.mpr ⟨hgH, fun hgCa => ?_⟩
              obtain ⟨g', hg'R, htg'⟩ := Finset.mem_biUnion.mp htR
              rcases hCa_only g' hg'R t htg' (mem_verts_of_mem hgCa htg) with rfl | rfl <;> simp at ht12
            obtain ⟨s, hs, -, hzs⟩ := exists_reach_of_sep hsepR hzR (z := u₁) (by simp)
              (reachable_of_ncomp_one hH.ncomp_eq_one (verts_mono Finset.sdiff_subset hzR) (verts_mono Finset.sdiff_subset hu₁R))
            have hzs' : (adjGraph G').Reachable z s := reachable_insert_of_reachable hzs
            rcases Finset.mem_insert.mp hs with rfl | hs
            · exact hzs'.symm
            · rw [Finset.mem_singleton.mp hs] at hzs'
              exact (reachable_of_mem_edge (Finset.mem_insert_self _ _) (by simp [fz]) (by simp [fz] : u₂ ∈ fz)).trans hzs'.symm
        -- Vertex count: verts H = verts R ∪ verts Ca, overlapping ONLY at {u₁, u₂}!
        have hV_G' : (verts G').card + (verts Ca).card = (verts H).card + 3 := by
          have hinter : verts R ∩ verts Ca = {u₁, u₂} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzR, hzCa⟩
              obtain ⟨g, hgR, hzg⟩ := Finset.mem_biUnion.mp hzR
              exact hCa_only g hgR z hzg hzCa
            · rintro (rfl | rfl); exact ⟨hu₁R, hu₁a⟩; exact ⟨hu₂R, hu₂a⟩
          have hunion : verts R ∪ verts Ca = verts H := by
            rw [← verts_union, Finset.sdiff_union_of_subset hCaH]
          have h1 := Finset.card_union_add_card_inter (verts R) (verts Ca)
          rw [hunion, hinter, Finset.card_pair hu₁₂] at h1
          have hVG' : verts G' = insert zf (verts R) := by
            dsimp [G']; rw [verts_insert]; ext z; simp only [fz, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl | rfl) | h)
              · exact Or.inr hu₁R
              · exact Or.inr hu₂R
              · exact Or.inl rfl
              · exact Or.inr h
            · rintro (rfl | h); exact Or.inl (Or.inr (Or.inr rfl)); exact Or.inr h
          rw [hVG', Finset.card_insert_of_notMem hzfR]; omega
        -- Transversal bound: tau H ≤ tau G' + tau Ca - 1!
        have htauG' : tau H + 1 ≤ tau G' + tau Ca := by
          obtain ⟨TG, hTG, -⟩ := exists_tauSet (InK.edges_nonempty hG'_inK)
          obtain ⟨p₀, hp₀⟩ := hTG.1 fz (Finset.mem_insert_self _ _)
          obtain ⟨hp₀fz, hp₀TG⟩ := Finset.mem_inter.mp hp₀
          simp only [fz, Finset.mem_insert, Finset.mem_singleton] at hp₀fz
          -- Pick a vertex p₁ ∈ {u₁, u₂} (if p₀ = zf, replace zf with u₁!)
          let TG₀ := if p₀ = zf then insert u₁ (TG.erase zf) else TG
          let p₁ := if p₀ = zf then u₁ else p₀
          have hp₁_mem : p₁ ∈ TG₀ ∧ p₁ ∈ verts Ca := by
            dsimp [TG₀, p₁]; split_ifs with h
            · exact ⟨Finset.mem_insert_self _ _, hu₁a⟩
            · rcases hp₀fz with rfl | rfl | rfl
              · exact ⟨hp₀TG, hu₁a⟩
              · exact ⟨hp₀TG, hu₂a⟩
              · exact (h rfl).elim
          have hTG₀_card : TG₀.card ≤ TG.card := by
            dsimp [TG₀]; split_ifs with h
            · calc (insert u₁ (TG.erase zf)).card ≤ (TG.erase zf).card + 1 := Finset.card_insert_le _ _
                _ = TG.card := Finset.card_erase_add_one (h ▸ hp₀TG)
            · exact le_rfl
          have hTG₀_R : IsTransversal R TG₀ := by
            intro g hgR
            obtain ⟨z, hz⟩ := hTG.1 g (Finset.mem_insert_of_mem hgR)
            obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
            have hzzf : z ≠ zf := fun h => hzfR (mem_verts_of_mem hgR (h ▸ hzg))
            refine ⟨z, Finset.mem_inter.mpr ⟨hzg, ?_⟩⟩
            dsimp [TG₀]; split_ifs with h
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzzf, hzT⟩)
            · exact hzT
          obtain ⟨TCa, hTCa, hp₁TCa⟩ := (hlightC Ca hCa).exists_tauSet_mem hH (by omega) hp₁_mem.2
          have htr : IsTransversal H (TG₀ ∪ TCa) := by
            intro g hgH
            by_cases hgCa : g ∈ Ca
            · obtain ⟨z, hz⟩ := hTCa.1 g hgCa; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
              exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_right _ hzT⟩⟩
            · obtain ⟨z, hz⟩ := hTG₀_R g (Finset.mem_sdiff.mpr ⟨hgH, hgCa⟩)
              obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
              exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_left _ hzT⟩⟩
          have hinter_pos : 1 ≤ (TG₀ ∩ TCa).card := Finset.one_le_card.mpr ⟨p₁, Finset.mem_inter.mpr ⟨hp₁_mem.1, hp₁TCa⟩⟩
          have hu_card := Finset.card_union_add_card_inter TG₀ TCa
          have hle := tau_le_card htr
          rw [hTCa.2] at hu_card; rw [hTG.2] at hTG₀_card; omega
        -- Therefore phi G' ≤ phi H - phi Ca ≤ 0!
        have hphiG'_le0 : phi G' ≤ 0 := by
          have hncCa := ncomp_of_mem_comps hCa
          unfold phi at hphiH hpa ⊢; omega
        -- AND G' has TWO distinct leaves: x (from e ∈ R) AND zf (from fz), so ¬ IsLeafyEx G', contradicting Good G'!
        have heR : ({x, v₁, v₂} : Finset α) ∈ R := Finset.mem_sdiff.mpr ⟨c.mem_e, fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp (hDK ((isClosedIn_of_mem_comps hCa).1 h))).2
            (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)⟩
        have hdeg_zf : deg G' zf = 1 := by
          have hfil : G'.filter (zf ∈ ·) = {fz} := by
            ext g; simp only [G', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hgR, hzg⟩; rfl; exact (hzfR (mem_verts_of_mem hgR hzg)).elim
            · rintro rfl; exact ⟨Or.inl rfl, by simp [fz]⟩
          unfold deg; rw [hfil, Finset.card_singleton]
        have hdeg_x' : deg G' x = 1 := by
          have hfil : G'.filter (x ∈ ·) = {{x, v₁, v₂}} := by
            ext g; simp only [G', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hgR, hxg⟩
              · simp only [fz, Finset.mem_insert, Finset.mem_singleton] at hxg
                have hxu1 : x ≠ u₁ := by
                  have h1 : u₁ ∈ verts K := verts_mono hDK (verts_mono (isClosedIn_of_mem_comps hCa).1 hu₁a)
                  rw [hVK_eq] at h1; exact fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ by simp)
                have hxu2 : x ≠ u₂ := by
                  have h2 : u₂ ∈ verts K := verts_mono hDK (verts_mono (isClosedIn_of_mem_comps hCa).1 hu₂a)
                  rw [hVK_eq] at h2; exact fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ by simp)
                rcases hxg with h | h | h
                · exact (hxu1 h).elim
                · exact (hxu2 h).elim
                · exact (hzfH (h ▸ mem_verts_of_mem c.mem_e (by simp))).elim
              · exact c.uniq_x (Finset.sdiff_subset hgR) hxg
            · rintro rfl; exact ⟨Or.inr heR, by simp⟩
          unfold deg; rw [hfil, Finset.card_singleton]
        have hgoodG' := hH.2.2 G' hG'_inK (by omega)
        have hnotEx : ¬ IsLeafyEx G' := by
          rintro (h1 | ⟨-, -, -, z, -, -, huniq⟩)
          · have h2 : ({fz, {x, v₁, v₂}} : Finset (Finset α)) ⊆ G' := by
              intro g hg; rcases Finset.mem_insert.mp hg with rfl | hg
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hg]; exact Finset.mem_insert_of_mem heR
            have hne' : fz ≠ {x, v₁, v₂} := fun h =>
              hzfH (mem_verts_of_mem c.mem_e (h ▸ (by simp [fz] : zf ∈ fz)))
            have := Finset.card_le_card h2; rw [Finset.card_pair hne'] at this; omega
          · have hzx : x = z := huniq x (mem_verts_of_mem (Finset.mem_insert_of_mem heR) (by simp)) hdeg_x'
            have hzzf : zf = z := huniq zf (mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp [fz])) hdeg_zf
            exact hzfH (hzzf.trans hzx.symm ▸ mem_verts_of_mem c.mem_e (by simp))
        have h1 := hgoodG'.2 hncG' ⟨zf, mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp [fz]), hdeg_zf⟩ hnotEx
        omega
      · push Not at hadj
        have h1c := lemma1c hH (hlightC Cb hCb).1 (ncomp_of_mem_comps hCb) hcb hwb hv₁'b hv₂'b
          hwv1 hwv2 hv12 (fun e he ⟨h1, h2⟩ => hadj e he h1 h2)
          (fun Tb hTb ⟨hwT, hv1T⟩ => hno_hit_e2 (Ta2 ∪ Tb) (hcomb' Ta2 Tb hTa2 hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (by rcases hv₁' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv1T); exact Or.inr (Finset.mem_union_right _ hv1T))
            (by rcases hu₂ with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hu₂Ta); exact Or.inr (Finset.mem_union_left _ hu₂Ta)))
          (fun Tb hTb ⟨hwT, hv2T⟩ => hno_hit_e2 (Ta1 ∪ Tb) (hcomb' Ta1 Tb hTa1 hTb)
            (by rcases hw_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hwT); exact Or.inr (Finset.mem_union_right _ hwT))
            (by rcases hu₁ with rfl | rfl; exact Or.inl (Finset.mem_union_left _ hu₁Ta); exact Or.inr (Finset.mem_union_left _ hu₁Ta))
            (by rcases hv₂' with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hv2T); exact Or.inr (Finset.mem_union_right _ hv2T)))
        omega
    -- Dispatch all 16 placements of (x₁, y₁, x₂, y₂) into {C₁, C₂}!
    have hcomb_sym : ∀ T₁ T₂, IsTauSet C₂ T₁ → IsTauSet C₁ T₂ → IsTauSet D (T₁ ∪ T₂) := fun T₁ T₂ h1 h2 => by
      rw [Finset.union_comm]; exact hcomb T₂ T₁ h2 h1
    rcases hmem_or x₁ hall_in_D.2.2.2.1 with hx1 | hx1 <;>
    rcases hmem_or y₁ hall_in_D.2.2.2.2.1 with hy1 | hy1 <;>
    rcases hmem_or x₂ hall_in_D.2.2.2.2.2.1 with hx2 | hx2 <;>
    rcases hmem_or y₂ hall_in_D.2.2.2.2.2.2 with hy2 | hy2
    · exact kill_all4 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.1 hcard_lt3.1 hx1 hy1 hx2 hy2
    · exact kill_same_f1 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 hx1 hy1 (Or.inr hy2)
    · exact kill_same_f1 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 hx1 hy1 (Or.inl hx2)
    · exact kill_same_f1 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 hx1 hy1 (Or.inl hx2)
    · exact kill_same_f2 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 hx2 hy2 (Or.inr hy1)
    · rcases hmem_or a₂ hall_in_D.2.1 with ha2 | ha2
      · exact kill_split C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 y₁ x₁ y₂ x₂ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hy1 hx1 hy2 hx2 (Or.inl ha2)
      · exact kill_split C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 x₁ y₁ x₂ y₂ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hx1 hy1 hx2 hy2 (Or.inl ha2)
    · rcases hmem_or a₂ hall_in_D.2.1 with ha2 | ha2
      · exact kill_split C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 y₁ x₁ x₂ y₂ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hy1 hx1 hx2 hy2 (Or.inl ha2)
      · exact kill_split C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 x₁ y₁ y₂ x₂ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hx1 hy1 hy2 hx2 (Or.inl ha2)
    · exact kill_same_f2 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 hx2 hy2 (Or.inl hx1)
    · exact kill_same_f2 C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 hx2 hy2 (Or.inl hx1)
    · rcases hmem_or a₂ hall_in_D.2.1 with ha2 | ha2
      · exact kill_split C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 x₁ y₁ y₂ x₂ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hx1 hy1 hy2 hx2 (Or.inl ha2)
      · exact kill_split C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 y₁ x₁ x₂ y₂ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hy1 hx1 hx2 hy2 (Or.inl ha2)
    · rcases hmem_or a₂ hall_in_D.2.1 with ha2 | ha2
      · exact kill_split C₂ C₁ hC₂ hC₁ hC₁₂.symm hcomb_sym hphi12.2 hphi12.1 hcard_lt3.2 hcard_lt3.1 x₁ y₁ x₂ y₂ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hx1 hy1 hx2 hy2 (Or.inl ha2)
      · exact kill_split C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 y₁ x₁ y₂ x₂ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hy1 hx1 hy2 hx2 (Or.inl ha2)
    · exact kill_same_f2 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 hx2 hy2 (Or.inr hy1)
    · exact kill_same_f1 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 hx1 hy1 (Or.inl hx2)
    · exact kill_same_f1 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 hx1 hy1 (Or.inl hx2)
    · exact kill_same_f1 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.1 hphi12.2 hcard_lt3.1 hcard_lt3.2 hx1 hy1 (Or.inr hy2)
    · exact kill_all4 C₁ C₂ hC₁ hC₂ hC₁₂ hcomb hphi12.2 hcard_lt3.2 hx1 hy1 hx2 hy2
  · -- ============== CASE ℓ = 3: 3 light components C₁, C₂, C₃ — 3-element Hall's Marriage! ==============
    have hcD3 : (comps D).card = 3 := by omega
    obtain ⟨C₁, C₂, C₃, h12, h13, h23, hcomps_eq⟩ := Finset.card_eq_three.mp hcD3
    have hC₁ : C₁ ∈ comps D := by rw [hcomps_eq]; simp
    have hC₂ : C₂ ∈ comps D := by rw [hcomps_eq]; simp
    have hC₃ : C₃ ∈ comps D := by rw [hcomps_eq]; simp
    have hD_eq : D = C₁ ∪ C₂ ∪ C₃ := by
      have h := biUnion_comps hneD; rw [hcomps_eq] at h; rw [← h]; ext e; simp [or_assoc]
    have hd12 : Disjoint (verts C₁) (verts C₂) := comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₂) h12
    have hd13 : Disjoint (verts C₁) (verts C₃) := comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₃) h13
    have hd23 : Disjoint (verts C₂) (verts C₃) := comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC₂) (Finset.mem_coe.mpr hC₃) h23
    have htauD_split : tau D = tau C₁ + tau C₂ + tau C₃ := by
      have h1 := tau_eq_sum_comps hneD
      rw [hcomps_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h1
      omega
    -- Helper: if some permutation (A, B, C) of (C₁, C₂, C₃) hits ({a₂,b₂}, {x₁,y₁}, {x₂,y₂}), contradiction!
    have kill_match : ∀ (A B' C : Finset (Finset α)),
        ({A, B', C} : Finset (Finset (Finset α))) = {C₁, C₂, C₃} →
        A ≠ B' → A ≠ C → B' ≠ C →
        (a₂ ∈ verts A ∨ b₂ ∈ verts A) →
        (x₁ ∈ verts B' ∨ y₁ ∈ verts B') →
        (x₂ ∈ verts C ∨ y₂ ∈ verts C) → False := by
      intro A B' C hset hAB hAC hBC hA hB' hC_
      have hAm : A ∈ comps D := by rw [hcomps_eq, ← hset]; simp
      have hBm : B' ∈ comps D := by rw [hcomps_eq, ← hset]; simp
      have hCm : C ∈ comps D := by rw [hcomps_eq, ← hset]; simp
      obtain ⟨va, hva_or, hva⟩ : ∃ v, (v = a₂ ∨ v = b₂) ∧ v ∈ verts A := by rcases hA with h | h; exact ⟨a₂, Or.inl rfl, h⟩; exact ⟨b₂, Or.inr rfl, h⟩
      obtain ⟨vb, hvb_or, hvb⟩ : ∃ v, (v = x₁ ∨ v = y₁) ∧ v ∈ verts B' := by rcases hB' with h | h; exact ⟨x₁, Or.inl rfl, h⟩; exact ⟨y₁, Or.inr rfl, h⟩
      obtain ⟨vc, hvc_or, hvc⟩ : ∃ v, (v = x₂ ∨ v = y₂) ∧ v ∈ verts C := by rcases hC_ with h | h; exact ⟨x₂, Or.inl rfl, h⟩; exact ⟨y₂, Or.inr rfl, h⟩
      obtain ⟨TA, hTA, hvaT⟩ := (hlightC A hAm).exists_tauSet_mem hH (by have := Finset.card_le_card (isClosedIn_of_mem_comps hAm).1; omega) hva
      obtain ⟨TB, hTB, hvbT⟩ := (hlightC B' hBm).exists_tauSet_mem hH (by have := Finset.card_le_card (isClosedIn_of_mem_comps hBm).1; omega) hvb
      obtain ⟨TC, hTC, hvcT⟩ := (hlightC C hCm).exists_tauSet_mem hH (by have := Finset.card_le_card (isClosedIn_of_mem_comps hCm).1; omega) hvc
      have hD_eq' : D = A ∪ B' ∪ C := by
        have h := biUnion_comps hneD; rw [hcomps_eq, ← hset] at h; rw [← h]; ext e; simp [or_assoc]
      have htau_eq' : tau D = tau A + tau B' + tau C := by
        have h := tau_eq_sum_comps hneD
        rw [hcomps_eq, ← hset, Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC] at h
        omega
      have htr : IsTransversal D (TA ∪ TB ∪ TC) := by
        intro g hg; rw [hD_eq'] at hg
        rcases Finset.mem_union.mp hg with hgAB | hgC
        · rcases Finset.mem_union.mp hgAB with hgA | hgB
          · obtain ⟨z, hz⟩ := hTA.1 g hgA; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_left _ (Finset.mem_union_left _ hzT)⟩⟩
          · obtain ⟨z, hz⟩ := hTB.1 g hgB; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_left _ (Finset.mem_union_right _ hzT)⟩⟩
        · obtain ⟨z, hz⟩ := hTC.1 g hgC; obtain ⟨hzg, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hzg, Finset.mem_union_right _ hzT⟩⟩
      have hcard_le : (TA ∪ TB ∪ TC).card ≤ tau D := by
        calc (TA ∪ TB ∪ TC).card ≤ (TA ∪ TB).card + TC.card := Finset.card_union_le _ _
          _ ≤ TA.card + TB.card + TC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = tau D := by rw [hTA.2, hTB.2, hTC.2, htau_eq']
      have hTD : IsTauSet D (TA ∪ TB ∪ TC) := ⟨htr, le_antisymm hcard_le (tau_le_card htr)⟩
      exact hno_hit_e2 (TA ∪ TB ∪ TC) hTD
        (by rcases hva_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvaT)); exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hvaT)))
        (by rcases hvb_or with rfl | rfl; exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hvbT)); exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hvbT)))
        (by rcases hvc_or with rfl | rfl; exact Or.inl (Finset.mem_union_right _ hvcT); exact Or.inr (Finset.mem_union_right _ hvcT))
    -- By Hall's condition (since EVERY C_j has ≥ 2 vertices in B = {b₁'} ∪ {a₂,b₂} ∪ {x₁,y₁} ∪ {x₂,y₂}):
    -- No component can miss ALL THREE of {a₂,b₂}, {x₁,y₁}, {x₂,y₂} (would leave ≤ 1 vertex b₁' in B!),
    -- and no TWO components can BOTH miss the same TWO of the three pairs (would share ≤ 1 + 2 = 3 vertices of B, impossible since 2 + 2 = 4!).
    have hmem3 : ∀ z ∈ verts D, z ∈ verts C₁ ∨ z ∈ verts C₂ ∨ z ∈ verts C₃ := by
      intro z hz; rw [hD_eq, verts_union, verts_union] at hz
      simp only [Finset.mem_union] at hz; tauto
    have hno_miss3 : ∀ C ∈ comps D, (a₂ ∈ verts C ∨ b₂ ∈ verts C) ∨ (x₁ ∈ verts C ∨ y₁ ∈ verts C) ∨ (x₂ ∈ verts C ∨ y₂ ∈ verts C) := by
      intro C hC; by_contra hnone; push Not at hnone
      have hsub1 : verts C ∩ B ⊆ {b₁'} := by
        intro z hz; obtain ⟨hzC, hzB⟩ := Finset.mem_inter.mp hz
        rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
        rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact (hnone.1.1 hzC).elim
        · exact (hnone.1.2 hzC).elim
        · exact (hnone.2.1.1 hzC).elim
        · exact (hnone.2.1.2 hzC).elim
        · exact (hnone.2.2.1 hzC).elim
        · exact (hnone.2.2.2 hzC).elim
      have h1 := (hC_ge2 C hC (hall_light C hC)).trans (Finset.card_le_card hsub1)
      rw [Finset.card_singleton] at h1; omega
    have hno_two_only1 : ∀ (U V : Finset (Finset α)), U ∈ comps D → V ∈ comps D → U ≠ V →
        ∀ (p₁ p₂ : α), (∀ z ∈ (verts U ∪ verts V) ∩ B, z = b₁' ∨ z = p₁ ∨ z = p₂) → False := by
      intro U V hU hV hUV p₁ p₂ honly
      have hsub3 : (verts U ∩ B) ∪ (verts V ∩ B) ⊆ {b₁', p₁, p₂} := by
        intro z hz
        have hz' : z ∈ (verts U ∪ verts V) ∩ B := by
          rcases Finset.mem_union.mp hz with h | h
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
        have ho := honly z hz'
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact ho
      have hdUV : Disjoint (verts U ∩ B) (verts V ∩ B) :=
        (comps_pairwiseDisjoint D (Finset.mem_coe.mpr hU) (Finset.mem_coe.mpr hV) hUV).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hc := Finset.card_le_card hsub3
      rw [Finset.card_union_of_disjoint hdUV] at hc
      have hc3 : ({b₁', p₁, p₂} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hU2 := hC_ge2 U hU (hall_light U hU)
      have hV2 := hC_ge2 V hV (hall_light V hV)
      omega
    -- Define the 3 Boolean hitting predicates on C₁, C₂, C₃ and check all 6 permutations!
    let P (C : Finset (Finset α)) : Prop := a₂ ∈ verts C ∨ b₂ ∈ verts C
    let Q_ (C : Finset (Finset α)) : Prop := x₁ ∈ verts C ∨ y₁ ∈ verts C
    let R_ (C : Finset (Finset α)) : Prop := x₂ ∈ verts C ∨ y₂ ∈ verts C
    have hP_ex : P C₁ ∨ P C₂ ∨ P C₃ := by
      rcases hmem3 a₂ hall_in_D.2.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    have hQ_ex : Q_ C₁ ∨ Q_ C₂ ∨ Q_ C₃ := by
      rcases hmem3 x₁ hall_in_D.2.2.2.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    have hR_ex : R_ C₁ ∨ R_ C₂ ∨ R_ C₃ := by
      rcases hmem3 x₂ hall_in_D.2.2.2.2.2.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    have h1_any := hno_miss3 C₁ hC₁
    have h2_any := hno_miss3 C₂ hC₂
    have h3_any := hno_miss3 C₃ hC₃
    have h_no2_P : ∀ U V, U ∈ comps D → V ∈ comps D → U ≠ V → ¬ Q_ U → ¬ Q_ V → ¬ R_ U → ¬ R_ V → False := by
      intro U V hU hV hUV hqu hqv hru hrv
      apply hno_two_only1 U V hU hV hUV a₂ b₂
      intro z hz; obtain ⟨hzUV, hzB⟩ := Finset.mem_inter.mp hz
      rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hqu (Or.inl h)).elim; exact (hqv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hqu (Or.inr h)).elim; exact (hqv (Or.inr h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hru (Or.inl h)).elim; exact (hrv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hru (Or.inr h)).elim; exact (hrv (Or.inr h)).elim
    have h_no2_Q : ∀ U V, U ∈ comps D → V ∈ comps D → U ≠ V → ¬ P U → ¬ P V → ¬ R_ U → ¬ R_ V → False := by
      intro U V hU hV hUV hpu hpv hru hrv
      apply hno_two_only1 U V hU hV hUV x₁ y₁
      intro z hz; obtain ⟨hzUV, hzB⟩ := Finset.mem_inter.mp hz
      rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hpu (Or.inl h)).elim; exact (hpv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hpu (Or.inr h)).elim; exact (hpv (Or.inr h)).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hru (Or.inl h)).elim; exact (hrv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hru (Or.inr h)).elim; exact (hrv (Or.inr h)).elim
    have h_no2_R : ∀ U V, U ∈ comps D → V ∈ comps D → U ≠ V → ¬ P U → ¬ P V → ¬ Q_ U → ¬ Q_ V → False := by
      intro U V hU hV hUV hpu hpv hqu hqv
      apply hno_two_only1 U V hU hV hUV x₂ y₂
      intro z hz; obtain ⟨hzUV, hzB⟩ := Finset.mem_inter.mp hz
      rw [hB_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hpu (Or.inl h)).elim; exact (hpv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hpu (Or.inr h)).elim; exact (hpv (Or.inr h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hqu (Or.inl h)).elim; exact (hqv (Or.inl h)).elim
      · rcases Finset.mem_union.mp hzUV with h | h; exact (hqu (Or.inr h)).elim; exact (hqv (Or.inr h)).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    -- Pure 3x3 propositional Hall's theorem (dispatched via zero-context hall_3x3 + triple_perm!)
    obtain ⟨hp132, hp213, hp231, hp312, hp321⟩ := triple_perm C₁ C₂ C₃
    exact hall_3x3 hP_ex hQ_ex hR_ex h1_any h2_any h3_any
      (fun ⟨a, b, c_⟩ => kill_match C₁ C₂ C₃ rfl h12 h13 h23 a b c_)
      (fun ⟨a, b, c_⟩ => kill_match C₁ C₃ C₂ hp132 h13 h12 h23.symm a b c_)
      (fun ⟨a, b, c_⟩ => kill_match C₂ C₁ C₃ hp213 h12.symm h23 h13 a b c_)
      (fun ⟨a, b, c_⟩ => kill_match C₂ C₃ C₁ hp231 h23 h12.symm h13.symm a b c_)
      (fun ⟨a, b, c_⟩ => kill_match C₃ C₁ C₂ hp312 h13.symm h23.symm h12 a b c_)
      (fun ⟨a, b, c_⟩ => kill_match C₃ C₂ C₁ hp321 h23.symm h13.symm h12.symm a b c_)
      (fun a b c_ d => h_no2_P C₁ C₂ hC₁ hC₂ h12 a b c_ d)
      (fun a b c_ d => h_no2_P C₁ C₃ hC₁ hC₃ h13 a b c_ d)
      (fun a b c_ d => h_no2_P C₂ C₃ hC₂ hC₃ h23 a b c_ d)
      (fun a b c_ d => h_no2_Q C₁ C₂ hC₁ hC₂ h12 a b c_ d)
      (fun a b c_ d => h_no2_Q C₁ C₃ hC₁ hC₃ h13 a b c_ d)
      (fun a b c_ d => h_no2_Q C₂ C₃ hC₂ hC₃ h23 a b c_ d)
      (fun a b c_ d => h_no2_R C₁ C₂ hC₁ hC₂ h12 a b c_ d)
      (fun a b c_ d => h_no2_R C₁ C₃ hC₁ hC₃ h13 a b c_ d)
      (fun a b c_ d => h_no2_R C₂ C₃ hC₂ hC₃ h23 a b c_ d)

/-- **Claim 4.5**: `H₃` contains an `F₇`-copy `R = f7edges g` with `S₀ ∈ R`, and `R` is NOT
closed in `H₃` (there exists an edge `f ∈ H₃ \ R` meeting `verts R`). -/
theorem exists_f7_not_closed [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂) :
    ∃ g : Fin 7 → α, Function.Injective g ∧ f7edges g ⊆ H₃ H v₁ v₂ a₁ b₁ a₂ b₂ ∧
      S₀ a₁ b₁ a₂ b₂ ∈ f7edges g ∧
      ∃ f ∈ H₃ H v₁ v₂ a₁ b₁ a₂ b₂ \ f7edges g, ¬ Disjoint f (verts (f7edges g)) := by
  classical
  have hL := hH.1.1
  set K := H₁ H v₁ v₂
  set s₀ := S₀ a₁ b₁ a₂ b₂
  set M := H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  obtain ⟨hLM, hncM, hmM, hnM, htauM, hphiM, hnotInK⟩ : IsL3 M ∧ ncomp M = 1 ∧ M.card + 2 = H.card ∧ (verts M).card + 3 = (verts H).card ∧ tau H ≤ tau M + 1 ∧ phi M < 0 ∧ ¬ InK M := c.H₃_basic hH
  have hno3 : No3Reg M := c.H₃_no3Reg hH
  have hnotF7 : ¬ F7Free M := fun hF => hnotInK ⟨hLM, hF, hno3⟩
  -- Extract injective g : Fin 7 → α with f7edges g ⊆ M!
  unfold F7Free at hnotF7; push Not at hnotF7
  obtain ⟨g, hg, h0, h1, h2, h3, h4⟩ := hnotF7
  have hRM : f7edges g ⊆ M := by
    intro e he; simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hs₀R : s₀ ∈ f7edges g := by
    by_contra hnot
    have hRK : f7edges g ⊆ K := fun e he =>
      (Finset.mem_insert.mp (show e ∈ insert s₀ K from hRM he)).resolve_left (fun h => hnot (h ▸ he))
    have hRH : f7edges g ⊆ H := hRK.trans (Finset.filter_subset _ _)
    exact hH.1.2.1 g hg ⟨hRH (by simp [f7edges]), hRH (by simp [f7edges]),
      hRH (by simp [f7edges]), hRH (by simp [f7edges]), hRH (by simp [f7edges])⟩
  refine ⟨g, hg, hRM, hs₀R, ?_⟩
  -- Suppose for contradiction NO edge of M \ R meets verts R! Then since ncomp M = 1, M = R!
  by_contra hclosed
  push Not at hclosed
  have hMeqR : M = f7edges g := by
    by_contra hne'
    have hRne : (M \ f7edges g).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro h; exact hne' (Finset.Subset.antisymm h hRM)
    have hdisj : Disjoint (verts (f7edges g)) (verts (M \ f7edges g)) := by
      rw [Finset.disjoint_left]; intro z hzR hzO
      obtain ⟨f, hfO, hzf⟩ := Finset.mem_biUnion.mp hzO
      exact Finset.disjoint_left.mp (hclosed f hfO) hzf hzR
    have hnc := ncomp_union_of_disjoint hdisj
    rw [Finset.union_sdiff_of_subset hRM, hncM] at hnc
    have h1' := one_le_ncomp (fun e he => edges_nonempty_of_l3 hLM e (hRM he)) ⟨s₀, hs₀R⟩
    have h2' := one_le_ncomp (fun e he => edges_nonempty_of_l3 hLM e (Finset.sdiff_subset he)) hRne
    omega
  -- Now M = f7edges g has 5 edges, 7 vertices, τ(M) ≤ 3!
  have hR_card5 : (f7edges g).card = 5 := by
    have hne : ∀ (a b c d e f : Fin 7), a ∉ ({d, e, f} : Finset (Fin 7)) →
        ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun a b c d e f ha heq => by
      have hm : g a ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact ha (by simp [hg h])
    have hne2 : ∀ (a b c d e f : Fin 7), b ∉ ({d, e, f} : Finset (Fin 7)) →
        ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun a b c d e f hb heq => by
      have hm : g b ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact hb (by simp [hg h])
    unfold f7edges
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne 1 3 5 2 4 6 (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 0 5 6 1 3 5 (by decide), hne 0 5 6 2 4 6 (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne2 0 3 4 0 5 6 (by decide),
        hne 0 3 4 1 3 5 (by decide), hne 0 3 4 2 4 6 (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne2 0 1 2 0 3 4 (by decide),
        hne2 0 1 2 0 5 6 (by decide),
        hne 0 1 2 1 3 5 (by decide), hne 0 1 2 2 4 6 (by decide)⟩
  have hR_verts7 : (verts (f7edges g)).card = 7 := by
    have hv : verts (f7edges g) = Finset.univ.image g := by
      ext z; simp only [verts, f7edges, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        id, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, rfl | rfl | rfl | rfl | rfl, hz⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;>
          rcases hz with rfl | rfl | rfl
        all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
      · rintro ⟨i, rfl⟩
        match i with
        | 0 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
        | 1 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
        | 2 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
        | 3 => exact ⟨{g 0, g 3, g 4}, Or.inr (Or.inl rfl), by simp⟩
        | 4 => exact ⟨{g 0, g 3, g 4}, Or.inr (Or.inl rfl), by simp⟩
        | 5 => exact ⟨{g 0, g 5, g 6}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
        | 6 => exact ⟨{g 0, g 5, g 6}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    rw [hv, Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hR_tau3 : tau (f7edges g) ≤ 3 := by
    have htr : IsTransversal (f7edges g) {g 0, g 1, g 2} := by
      intro e he; simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨g 0, by simp⟩
      · exact ⟨g 0, by simp⟩
      · exact ⟨g 0, by simp⟩
      · exact ⟨g 1, by simp⟩
      · exact ⟨g 2, by simp⟩
    exact (tau_le_card htr).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  -- Therefore H.card = 7, (verts H).card = 10, tau H ≤ 4, and φ(H) ≤ 0 forces tau H = 4 and φ(H) = 0!
  rw [hMeqR] at hmM hnM htauM
  have hH_m7 : H.card = 7 := by omega
  have hH_n10 : (verts H).card = 10 := by omega
  have hphiH := hH.phi_le_zero
  have hncH := hH.ncomp_eq_one
  have hH_tau4 : tau H = 4 := by unfold phi at hphiH; omega
  have hH_phi0 : phi H = 0 := by unfold phi at hphiH ⊢; omega
  -- Every vertex w ∈ verts H other than x has deg H w ≥ 2!
  -- Because every vertex of R = f7edges g has deg R ≥ 2 (and deleting s₀ drops deg of s₀-verts by 1,
  -- which is restored by e₁ or e₂ in H \ K!), and v₁, v₂ have deg H = 2!
  have hdegR_ge2 : ∀ u ∈ verts (f7edges g), 2 ≤ deg (f7edges g) u := by
    intro u hu
    have hpair : ∀ (e₁ e₂ : Finset α), e₁ ∈ f7edges g → e₂ ∈ f7edges g → e₁ ≠ e₂ → u ∈ e₁ → u ∈ e₂ → 2 ≤ deg (f7edges g) u := by
      intro e₁ e₂ h₁ h₂ hne' hu₁ hu₂
      have hsub : ({e₁, e₂} : Finset (Finset α)) ⊆ (f7edges g).filter (u ∈ ·) := by
        intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf
        · exact Finset.mem_filter.mpr ⟨h₁, hu₁⟩
        · rw [Finset.mem_singleton.mp hf]; exact Finset.mem_filter.mpr ⟨h₂, hu₂⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne'] at this
    have hne : ∀ (a b c d e f : Fin 7), a ∉ ({d, e, f} : Finset (Fin 7)) →
        ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun a b c d e f ha heq => by
      have hm : g a ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact ha (by simp [hg h])
    have hne2 : ∀ (a b c d e f : Fin 7), b ∉ ({d, e, f} : Finset (Fin 7)) →
        ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun a b c d e f hb heq => by
      have hm : g b ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact hb (by simp [hg h])
    obtain ⟨e, heR, hue⟩ := Finset.mem_biUnion.mp hu
    simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at heR
    have hi : ∃ i : Fin 7, u = g i := by
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> simp only [id, Finset.mem_insert, Finset.mem_singleton] at hue <;>
        rcases hue with rfl | rfl | rfl
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    obtain ⟨i, rfl⟩ := hi
    match i with
    | 0 => exact hpair {g 0, g 1, g 2} {g 0, g 3, g 4} (by simp [f7edges]) (by simp [f7edges]) (hne2 0 1 2 0 3 4 (by decide)) (by simp) (by simp)
    | 1 => exact hpair {g 0, g 1, g 2} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (hne 0 1 2 1 3 5 (by decide)) (by simp) (by simp)
    | 2 => exact hpair {g 0, g 1, g 2} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (hne 0 1 2 2 4 6 (by decide)) (by simp) (by simp)
    | 3 => exact hpair {g 0, g 3, g 4} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (hne 0 3 4 1 3 5 (by decide)) (by simp) (by simp)
    | 4 => exact hpair {g 0, g 3, g 4} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (hne 0 3 4 2 4 6 (by decide)) (by simp) (by simp)
    | 5 => exact hpair {g 0, g 5, g 6} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (hne 0 5 6 1 3 5 (by decide)) (by simp) (by simp)
    | 6 => exact hpair {g 0, g 5, g 6} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (hne 0 5 6 2 4 6 (by decide)) (by simp) (by simp)
  have huniq_leaf : ∀ w ∈ verts H, deg H w = 1 → w = x := by
    intro w hwH hdw1
    by_contra hwx
    obtain ⟨hVK_eq, -⟩ := c.verts_H₁_eq hH
    by_cases hwv1 : w = v₁; rw [hwv1, c.deg_v₁] at hdw1; omega
    by_cases hwv2 : w = v₂; rw [hwv2, c.deg_v₂] at hdw1; omega
    have hwK : w ∈ verts K := by rw [hVK_eq]; exact Finset.mem_sdiff.mpr ⟨hwH, by simp [hwx, hwv1, hwv2]⟩
    have hwM : w ∈ verts (f7edges g) := by
      rw [← hMeqR]; exact verts_mono (Finset.subset_insert s₀ K) hwK
    have hdR2 := hdegR_ge2 w hwM
    rw [← hMeqR] at hdR2
    by_cases hws₀ : w ∈ s₀
    · -- w ∈ s₀ ⊆ S, so deg H w ≥ 2 ALREADY by deg_S_ge_two!
      have := c.deg_S_ge_two hH ((c.S₀_props hL).2.1 hws₀)
      omega
    · -- w ∉ s₀, so deg M w = deg K w ≤ deg H w!
      have hsub : M.filter (w ∈ ·) ⊆ H.filter (w ∈ ·) := by
        intro e he; obtain ⟨heM, hwe⟩ := Finset.mem_filter.mp he
        have heK : e ∈ K := (Finset.mem_insert.mp heM).resolve_left (fun h => hws₀ (by change w ∈ S₀ a₁ b₁ a₂ b₂; rwa [← h]))
        exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ heK, hwe⟩
      have := Finset.card_le_card hsub; unfold deg at hdR2 hdw1; omega
  -- Hence H ∈ IsLeafyEx and φ(H) = 0 -> Good H, contradicting hH.2.1!
  have hEx : IsLeafyEx H := Or.inr ⟨hH_m7, hH_n10, hH_tau4, x, mem_verts_of_mem c.mem_e (by simp), c.deg_x, huniq_leaf⟩
  exact hH.2.1 ⟨by omega, fun _ _ hnot => (hnot hEx).elim⟩

end LeafCfg
end E757SevenThirteenths
