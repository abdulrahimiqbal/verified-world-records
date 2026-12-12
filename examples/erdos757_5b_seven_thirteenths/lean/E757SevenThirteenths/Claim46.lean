import E757SevenThirteenths.Claim4Base

/-!
# Claim 4.6 & No-Leaf Theorem (100% Pure-Math Proof, Zero Case Tables!)

Given a `LeafCfg` in a `MinCounter H` and an `F₇`-copy `R = f7edges g ⊆ H₃` with `S₀ ∈ R` and
`R` not closed in `H₃` (Claim 4.5), we derive a contradiction purely mathematically:

1. **`del_r_F7Free`**: `del H₃ {g 0}` is `F₇`-free (via `f7_del_reachable` + `no_light_cut_vertex`).
2. **`deg_H₃_r_eq_three`**: `deg H₃ (g 0) = 3` (via `no_light_cut_vertex` counting on `del H₃ {g 0}`).
3. **`no_leaf`**: Since `deg H₃ (g 0) = 3`, deleting `g 0` from `H₃` leaves at most 2 components
   (`C_A` containing `{g 1, g 3, g 5}` and `C_B` containing `{g 2, g 4, g 6}`). Potential arithmetic
   forces `ncomp (del H₃ {g 0}) = 2` with `φ(C_A) = φ(C_B) = 0` and `tau H₃ = tau (del H₃ {g 0}) + 1`.
   If either component (say `C_B`) has `≥ 2` edges, `Good C_B` leaves at most 1 leaf in `C_B`, so
   `≥ 2` vertices of `{g 2, g 4, g 6}` have `deg C_B ≥ 2`; **`adj_pair_compat`** yields a `τ`-set
   `T_B` of `C_B` containing both, and **`lemma1a`** yields a `τ`-set `T_A` of `C_A` containing the
   ray-partner of the third, covering all of `H₃` in `tau (del H₃ {g 0})` vertices — contradiction!
   Hence `C_A = {{g 1, g 3, g 5}}` and `C_B = {{g 2, g 4, g 6}}`, forcing `H₃ = R`, contradicting Claim 4.5!

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace E757SevenThirteenths

variable {α : Type*} [DecidableEq α]

/-! ## Helper: Deleting any non-hub vertex from `f7edges g` leaves all 6 other vertices connected -/

private theorem swap23 (a b c : α) : ({a, b, c} : Finset α) = {a, c, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem f7_pair_ne {g : Fin 7 → α} (hg : Function.Injective g)
    (a b c d e f : Fin 7) (ha : a ∉ ({d, e, f} : Finset (Fin 7))) :
    ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun heq => by
  have hm : g a ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h <;> exact ha (by simp [hg h])

private theorem f7_pair_ne2 {g : Fin 7 → α} (hg : Function.Injective g)
    (a b c d e f : Fin 7) (hb : b ∉ ({d, e, f} : Finset (Fin 7))) :
    ({g a, g b, g c} : Finset α) ≠ {g d, g e, g f} := fun heq => by
  have hm : g b ∈ ({g d, g e, g f} : Finset α) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h <;> exact hb (by simp [hg h])

private theorem f7_mem_del {g : Fin 7 → α} (hg : Function.Injective g)
    {a b c i : Fin 7} (he : ({g a, g b, g c} : Finset α) ∈ f7edges g)
    (ha : a ≠ i) (hb : b ≠ i) (hc : c ≠ i) :
    ({g a, g b, g c} : Finset α) ∈ del (f7edges g) {g i} := by
  refine Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => ha (hg h.symm), fun h => hb (hg h.symm), fun h => hc (hg h.symm)⟩

/-- Deleting any non-hub vertex `g i` (`i ≠ 0`) from `f7edges g` leaves 3 edges connecting all 6
remaining vertices `g j` (`j ≠ i`) to `g 0`. -/
theorem f7_del_reachable {D : Finset (Finset α)} {g : Fin 7 → α} (hg : Function.Injective g)
    (i : Fin 7) (hi0 : i ≠ 0) (hsub : del (f7edges g) {g i} ⊆ D) :
    ∀ j : Fin 7, j ≠ i → (adjGraph D).Reachable (g 0) (g j) := by
  have h012 : ({g 0, g 1, g 2} : Finset α) ∈ f7edges g := by simp [f7edges]
  have h034 : ({g 0, g 3, g 4} : Finset α) ∈ f7edges g := by simp [f7edges]
  have h056 : ({g 0, g 5, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  have h135 : ({g 1, g 3, g 5} : Finset α) ∈ f7edges g := by simp [f7edges]
  have h246 : ({g 2, g 4, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  intro j hji
  match i with
  | 0 => exact (hi0 rfl).elim
  | 1 =>
    have e1 : ({g 0, g 3, g 4} : Finset α) ∈ D := hsub (f7_mem_del hg h034 (by decide) (by decide) (by decide))
    have e2 : ({g 0, g 5, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h056 (by decide) (by decide) (by decide))
    have e4 : ({g 2, g 4, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h246 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact (hji rfl).elim
    | 2 => exact (reachable_of_mem_edge e1 (by simp : g 0 ∈ _) (by simp : g 4 ∈ _)).trans (reachable_of_mem_edge e4 (by simp : g 4 ∈ _) (by simp : g 2 ∈ _))
    | 3 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 4 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 5 => exact reachable_of_mem_edge e2 (by simp) (by simp)
    | 6 => exact reachable_of_mem_edge e2 (by simp) (by simp)
  | 2 =>
    have e1 : ({g 0, g 3, g 4} : Finset α) ∈ D := hsub (f7_mem_del hg h034 (by decide) (by decide) (by decide))
    have e2 : ({g 0, g 5, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h056 (by decide) (by decide) (by decide))
    have e3 : ({g 1, g 3, g 5} : Finset α) ∈ D := hsub (f7_mem_del hg h135 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact (reachable_of_mem_edge e1 (by simp : g 0 ∈ _) (by simp : g 3 ∈ _)).trans (reachable_of_mem_edge e3 (by simp : g 3 ∈ _) (by simp : g 1 ∈ _))
    | 2 => exact (hji rfl).elim
    | 3 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 4 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 5 => exact reachable_of_mem_edge e2 (by simp) (by simp)
    | 6 => exact reachable_of_mem_edge e2 (by simp) (by simp)
  | 3 =>
    have e0 : ({g 0, g 1, g 2} : Finset α) ∈ D := hsub (f7_mem_del hg h012 (by decide) (by decide) (by decide))
    have e2 : ({g 0, g 5, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h056 (by decide) (by decide) (by decide))
    have e4 : ({g 2, g 4, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h246 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 2 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 3 => exact (hji rfl).elim
    | 4 => exact (reachable_of_mem_edge e0 (by simp : g 0 ∈ _) (by simp : g 2 ∈ _)).trans (reachable_of_mem_edge e4 (by simp : g 2 ∈ _) (by simp : g 4 ∈ _))
    | 5 => exact reachable_of_mem_edge e2 (by simp) (by simp)
    | 6 => exact reachable_of_mem_edge e2 (by simp) (by simp)
  | 4 =>
    have e0 : ({g 0, g 1, g 2} : Finset α) ∈ D := hsub (f7_mem_del hg h012 (by decide) (by decide) (by decide))
    have e2 : ({g 0, g 5, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h056 (by decide) (by decide) (by decide))
    have e3 : ({g 1, g 3, g 5} : Finset α) ∈ D := hsub (f7_mem_del hg h135 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 2 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 3 => exact (reachable_of_mem_edge e0 (by simp : g 0 ∈ _) (by simp : g 1 ∈ _)).trans (reachable_of_mem_edge e3 (by simp : g 1 ∈ _) (by simp : g 3 ∈ _))
    | 4 => exact (hji rfl).elim
    | 5 => exact reachable_of_mem_edge e2 (by simp) (by simp)
    | 6 => exact reachable_of_mem_edge e2 (by simp) (by simp)
  | 5 =>
    have e0 : ({g 0, g 1, g 2} : Finset α) ∈ D := hsub (f7_mem_del hg h012 (by decide) (by decide) (by decide))
    have e1 : ({g 0, g 3, g 4} : Finset α) ∈ D := hsub (f7_mem_del hg h034 (by decide) (by decide) (by decide))
    have e4 : ({g 2, g 4, g 6} : Finset α) ∈ D := hsub (f7_mem_del hg h246 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 2 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 3 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 4 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 5 => exact (hji rfl).elim
    | 6 => exact (reachable_of_mem_edge e0 (by simp : g 0 ∈ _) (by simp : g 2 ∈ _)).trans (reachable_of_mem_edge e4 (by simp : g 2 ∈ _) (by simp : g 6 ∈ _))
  | 6 =>
    have e0 : ({g 0, g 1, g 2} : Finset α) ∈ D := hsub (f7_mem_del hg h012 (by decide) (by decide) (by decide))
    have e1 : ({g 0, g 3, g 4} : Finset α) ∈ D := hsub (f7_mem_del hg h034 (by decide) (by decide) (by decide))
    have e3 : ({g 1, g 3, g 5} : Finset α) ∈ D := hsub (f7_mem_del hg h135 (by decide) (by decide) (by decide))
    match j with
    | 0 => exact SimpleGraph.Reachable.refl _
    | 1 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 2 => exact reachable_of_mem_edge e0 (by simp) (by simp)
    | 3 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 4 => exact reachable_of_mem_edge e1 (by simp) (by simp)
    | 5 => exact (reachable_of_mem_edge e0 (by simp : g 0 ∈ _) (by simp : g 1 ∈ _)).trans (reachable_of_mem_edge e3 (by simp : g 1 ∈ _) (by simp : g 5 ∈ _))
    | 6 => exact (hji rfl).elim

private theorem mem_verts_f7_iff {g : Fin 7 → α} {u : α} :
    u ∈ verts (f7edges g) ↔ ∃ i : Fin 7, u = g i := by
  simp only [verts, f7edges, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl | rfl, hu⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;>
      rcases hu with rfl | rfl | rfl
    all_goals first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  · rintro ⟨i, rfl⟩
    match i with
    | 0 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
    | 1 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
    | 2 => exact ⟨{g 0, g 1, g 2}, Or.inl rfl, by simp⟩
    | 3 => exact ⟨{g 0, g 3, g 4}, Or.inr (Or.inl rfl), by simp⟩
    | 4 => exact ⟨{g 0, g 3, g 4}, Or.inr (Or.inl rfl), by simp⟩
    | 5 => exact ⟨{g 0, g 5, g 6}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    | 6 => exact ⟨{g 0, g 5, g 6}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩

private theorem deg_f7_hub {g : Fin 7 → α} (hg : Function.Injective g) :
    3 ≤ deg (f7edges g) (g 0) := by
  have hsub : ({{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} : Finset (Finset α)) ⊆
      (f7edges g).filter (g 0 ∈ ·) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by simp [f7edges], by simp⟩
    · exact Finset.mem_filter.mpr ⟨by simp [f7edges], by simp⟩
    · exact Finset.mem_filter.mpr ⟨by simp [f7edges], by simp⟩
  have h3 : ({{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _,
      f7_pair_ne2 hg 0 1 2 0 3 4 (by decide),
      f7_pair_ne2 hg 0 1 2 0 5 6 (by decide),
      f7_pair_ne2 hg 0 3 4 0 5 6 (by decide), rfl⟩
  have := Finset.card_le_card hsub
  unfold deg; omega

private theorem deg_f7_ge_two {g : Fin 7 → α} (hg : Function.Injective g) (i : Fin 7) :
    2 ≤ deg (f7edges g) (g i) := by
  have hpair : ∀ (e₁ e₂ : Finset α), e₁ ∈ f7edges g → e₂ ∈ f7edges g → e₁ ≠ e₂ →
      g i ∈ e₁ → g i ∈ e₂ → 2 ≤ deg (f7edges g) (g i) := by
    intro e₁ e₂ h₁ h₂ hne hu₁ hu₂
    have hsub : ({e₁, e₂} : Finset (Finset α)) ⊆ (f7edges g).filter (g i ∈ ·) := by
      intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf
      · exact Finset.mem_filter.mpr ⟨h₁, hu₁⟩
      · rw [Finset.mem_singleton.mp hf]; exact Finset.mem_filter.mpr ⟨h₂, hu₂⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  match i with
  | 0 => exact le_trans (by omega) (deg_f7_hub hg)
  | 1 => exact hpair {g 0, g 1, g 2} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 1 2 1 3 5 (by decide)) (by simp) (by simp)
  | 2 => exact hpair {g 0, g 1, g 2} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 1 2 2 4 6 (by decide)) (by simp) (by simp)
  | 3 => exact hpair {g 0, g 3, g 4} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 3 4 1 3 5 (by decide)) (by simp) (by simp)
  | 4 => exact hpair {g 0, g 3, g 4} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 3 4 2 4 6 (by decide)) (by simp) (by simp)
  | 5 => exact hpair {g 0, g 5, g 6} {g 1, g 3, g 5} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 5 6 1 3 5 (by decide)) (by simp) (by simp)
  | 6 => exact hpair {g 0, g 5, g 6} {g 2, g 4, g 6} (by simp [f7edges]) (by simp [f7edges]) (f7_pair_ne hg 0 5 6 2 4 6 (by decide)) (by simp) (by simp)

namespace LeafCfg

variable {H : Finset (Finset α)} {x v₁ v₂ a₁ b₁ a₂ b₂ : α}

/-! ## Part 4.6.a: `del H₃ {g 0}` is `F₇`-free -/

theorem del_r_F7Free [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂)
    {g : Fin 7 → α} (hg : Function.Injective g)
    (hRM : f7edges g ⊆ H₃ H v₁ v₂ a₁ b₁ a₂ b₂)
    (hs₀R : S₀ a₁ b₁ a₂ b₂ ∈ f7edges g) :
    F7Free (del (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) {g 0}) := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  set K := H₁ H v₁ v₂
  set s₀ := S₀ a₁ b₁ a₂ b₂
  set M := H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  have hKH : K ⊆ H := Finset.filter_subset _ _
  have hKK : InK K := InK.mono hH.1 hKH
  have hmK : K.card + 3 = H.card := c.card_H₁ hL
  obtain ⟨hVK_eq, hnK⟩ := c.verts_H₁_eq hH
  obtain ⟨hncK, -⟩ := c.H₁_conn_and_tau hH
  obtain ⟨hs₀3, hs₀S, ha₁s₀, hb₁s₀, ha₂b₂s₀⟩ := c.S₀_props hL
  obtain ⟨-, -, -, -, -, -, -, -, ha₁b₁, -⟩ := c.basic_facts hL
  have hS : S a₁ b₁ a₂ b₂ ⊆ verts K := c.s_subset_verts_H₁ hH
  -- Suppose for contradiction there is an F7 copy R' = f7edges g' ⊆ del M {g 0}.
  intro g' hg' ⟨h0', h1', h2', h3', h4'⟩
  have hR'D : f7edges g' ⊆ del M {g 0} := by
    intro e he; simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hR'M : f7edges g' ⊆ M := hR'D.trans (Finset.filter_subset _ _)
  have hs₀R' : s₀ ∈ f7edges g' := by
    by_contra hnot
    have hsubH : f7edges g' ⊆ H := fun e he =>
      hKH ((Finset.mem_insert.mp (show e ∈ insert s₀ K from hR'M he)).resolve_left (fun h => hnot (h ▸ he)))
    exact hH.1.2.1 g' hg' ⟨hsubH (by simp [f7edges]), hsubH (by simp [f7edges]),
      hsubH (by simp [f7edges]), hsubH (by simp [f7edges]), hsubH (by simp [f7edges])⟩
  have hr_not_s₀ : g 0 ∉ s₀ :=
    Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp (hR'D hs₀R')).2
  -- Locate a₁ = g i (i ≠ 0) and a₁ = g' i'.
  have ha₁R : a₁ ∈ verts (f7edges g) := mem_verts_of_mem hs₀R ha₁s₀
  have ha₁R' : a₁ ∈ verts (f7edges g') := mem_verts_of_mem hs₀R' ha₁s₀
  obtain ⟨i, hi_eq⟩ := mem_verts_f7_iff.mp ha₁R
  obtain ⟨i', hi'_eq⟩ := mem_verts_f7_iff.mp ha₁R'
  have hi0 : i ≠ 0 := fun h => hr_not_s₀ (by rw [← h, ← hi_eq]; exact ha₁s₀)
  -- a₁ lies in a ray edge fR ∈ R \ {s₀} containing g 0, so fR ∈ K and fR ∉ R'!
  have hfR_ex : ∃ fR ∈ f7edges g, g 0 ∈ fR ∧ a₁ ∈ fR := by
    match i with
    | 0 => exact (hi0 rfl).elim
    | 1 => exact ⟨{g 0, g 1, g 2}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
    | 2 => exact ⟨{g 0, g 1, g 2}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
    | 3 => exact ⟨{g 0, g 3, g 4}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
    | 4 => exact ⟨{g 0, g 3, g 4}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
    | 5 => exact ⟨{g 0, g 5, g 6}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
    | 6 => exact ⟨{g 0, g 5, g 6}, by simp [f7edges], by simp, by rw [hi_eq]; simp⟩
  obtain ⟨fR, hfRR, hrfR, ha₁fR⟩ := hfR_ex
  have hfR_not_s₀ : fR ≠ s₀ := fun h => hr_not_s₀ (h ▸ hrfR)
  have hfRK : fR ∈ K := (Finset.mem_insert.mp (show fR ∈ insert s₀ K from hRM hfRR)).resolve_left hfR_not_s₀
  have hfR_not_R' : fR ∉ f7edges g' := fun h =>
    Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp (hR'D h)).2 hrfR
  -- Every edge of (f7edges g').filter (a₁ ∈ ·) except s₀ lies in K.filter (a₁ ∈ ·) and is ≠ fR!
  have hR'_sub_K : ((f7edges g').filter (a₁ ∈ ·)).erase s₀ ⊆ (K.filter (a₁ ∈ ·)).erase fR := by
    intro e he
    obtain ⟨hes₀, heF⟩ := Finset.mem_erase.mp he
    obtain ⟨heR', ha₁e⟩ := Finset.mem_filter.mp heF
    have heK : e ∈ K := (Finset.mem_insert.mp (show e ∈ insert s₀ K from hR'M heR')).resolve_left hes₀
    exact Finset.mem_erase.mpr ⟨fun h => hfR_not_R' (h ▸ heR'), Finset.mem_filter.mpr ⟨heK, ha₁e⟩⟩
  have hdegR'_le : deg (f7edges g') a₁ ≤ deg K a₁ := by
    have h1 := Finset.card_le_card hR'_sub_K
    have h2 : s₀ ∈ (f7edges g').filter (a₁ ∈ ·) := Finset.mem_filter.mpr ⟨hs₀R', ha₁s₀⟩
    have h3 : fR ∈ K.filter (a₁ ∈ ·) := Finset.mem_filter.mpr ⟨hfRK, ha₁fR⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h3] at h1
    have hpos1 : 1 ≤ ((f7edges g').filter (a₁ ∈ ·)).card := Finset.card_pos.mpr ⟨s₀, h2⟩
    have hpos2 : 1 ≤ (K.filter (a₁ ∈ ·)).card := Finset.card_pos.mpr ⟨fR, h3⟩
    unfold deg; omega
  have hdK_ge2 : 2 ≤ deg K a₁ := le_trans (hi'_eq ▸ deg_f7_ge_two hg' i') hdegR'_le
  -- Delete a₁ from K: D = del K {a₁}!
  let D := del K {a₁}
  have hDK : D ⊆ K := Finset.filter_subset _ _
  have hDH : D ⊆ H := hDK.trans hKH
  have hneD : ∀ e ∈ D, e.Nonempty := fun e he => hne e (hDH he)
  have ha₁K : a₁ ∈ verts K := hS (by simp [S])
  have hmD : K.card = D.card + deg K a₁ := card_eq_card_del_add_deg K a₁
  have hnD : (verts K).card = (verts D).card + 1 + ((verts K \ verts D).erase a₁).card := card_verts_del ha₁K
  let I := (verts K \ verts D).erase a₁
  let B : Finset α := {b₁, a₂, b₂} ∪ nbrs K a₁
  have hB_card : B.card ≤ 3 + 2 * deg K a₁ := by
    dsimp only [B]
    have h1 := Finset.card_union_le ({b₁, a₂, b₂} : Finset α) (nbrs K a₁)
    have h2 : ({b₁, a₂, b₂} : Finset α).card ≤ 3 := by
      calc ({b₁, a₂, b₂} : Finset α).card ≤ ({a₂, b₂} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b₂} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have h3 := card_nbrs_le hKK.1 a₁
    omega
  -- tau H ≤ tau D + 2 (add a₁ and v₂!)
  have htauD_le2 : tau H ≤ tau D + 2 := by
    obtain ⟨TD, hTD, -⟩ := exists_tauSet hneD
    have htr : IsTransversal H (insert a₁ (insert v₂ TD)) := by
      intro f hf
      by_cases hfD : f ∈ D
      · obtain ⟨z, hz⟩ := hTD.1 f hfD; obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
        exact ⟨z, Finset.mem_inter.mpr ⟨hzf, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)⟩⟩
      · by_cases hfK : f ∈ K
        · have ha₁f : a₁ ∈ f := by
            by_contra hnot; exact hfD (Finset.mem_filter.mpr ⟨hfK, Finset.disjoint_singleton_right.mpr hnot⟩)
          exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁f, Finset.mem_insert_self _ _⟩⟩
        · change f ∉ H₁ H v₁ v₂ at hfK; rw [c.H₁_eq_sdiff hL] at hfK
          have hf3 : f ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hfK (Finset.mem_sdiff.mpr ⟨hf, hnot⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf3
          rcases hf3 with rfl | rfl | rfl
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
          · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    have hcard : (insert a₁ (insert v₂ TD)).card ≤ TD.card + 2 := by
      calc (insert a₁ (insert v₂ TD)).card ≤ (insert v₂ TD).card + 1 := Finset.card_insert_le _ _
        _ ≤ TD.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = TD.card + 2 := by omega
    have := (tau_le_card htr).trans hcard; rw [hTD.2] at this; omega
  have ha₁D : a₁ ∉ verts D := fun h => by
    obtain ⟨f, hfD, ha₁f⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hfD).2 ha₁f
  -- Every edge of H \ C meeting verts C meets it in B.
  have hcut_D : ∀ C ∈ comps D, ∀ f ∈ H \ C, ∀ u ∈ f, u ∈ verts C → u ∈ B := by
    intro C hC f hfHC u huf huC
    obtain ⟨hfH, hfC⟩ := Finset.mem_sdiff.mp hfHC
    have hCD := isClosedIn_of_mem_comps hC
    have huD : u ∈ verts D := verts_mono hCD.1 huC
    have huK : u ∈ verts K := verts_mono hDK huD
    have hua₁ : u ≠ a₁ := fun h => ha₁D (h ▸ huD)
    by_cases hfK : f ∈ K
    · have ha₁f : a₁ ∈ f := by
        by_contra hnot
        have hfD : f ∈ D := Finset.mem_filter.mpr ⟨hfK, Finset.disjoint_singleton_right.mpr hnot⟩
        exact hfC (hCD.2 f hfD (Finset.not_disjoint_iff.mpr ⟨u, huf, huC⟩))
      exact Finset.mem_union_right _ (mem_nbrs.mpr ⟨hua₁, f, hfK, ha₁f, huf⟩)
    · change f ∉ H₁ H v₁ v₂ at hfK; rw [c.H₁_eq_sdiff hL] at hfK
      have hf3 : f ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
        by_contra hnot; exact hfK (Finset.mem_sdiff.mpr ⟨hfH, hnot⟩)
      rw [hVK_eq] at huK; have hu3 := (Finset.mem_sdiff.mp huK).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf3
      rcases hf3 with rfl | rfl | rfl
      · exact (hu3 huf).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
        rcases huf with rfl | rfl | rfl
        · exact (hu3 (by simp)).elim
        · exact (hua₁ rfl).elim
        · exact Finset.mem_union_left _ (by simp)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
        rcases huf with rfl | rfl | rfl
        · exact (hu3 (by simp)).elim
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
  have hC_ge1 : ∀ C ∈ comps D, 1 ≤ (verts C ∩ B).card := by
    intro C hC
    obtain ⟨f₀, hf₀C⟩ := nonempty_of_mem_comps hC
    obtain ⟨z₀, hz₀f₀⟩ := hneD f₀ ((isClosedIn_of_mem_comps hC).1 hf₀C)
    have hz₀C : z₀ ∈ verts C := mem_verts_of_mem hf₀C hz₀f₀
    have hCH : C ⊆ H := (isClosedIn_of_mem_comps hC).1.trans hDH
    have hreach := reachable_of_ncomp_one hH.ncomp_eq_one (verts_mono hCH hz₀C)
      (mem_verts_of_mem c.mem_e (by simp : x ∈ ({x, v₁, v₂} : Finset α)))
    have hxC : x ∉ verts C := fun h => by
      have hxK : x ∈ verts K := verts_mono hDK (verts_mono (isClosedIn_of_mem_comps hC).1 h)
      rw [hVK_eq] at hxK; exact (Finset.mem_sdiff.mp hxK).2 (by simp)
    by_contra h0
    have hempty : verts C ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hclosedH : ∀ f ∈ H, ¬ Disjoint f (verts C) → f ∈ C := by
      intro f hfH hmeet
      by_contra hfC
      obtain ⟨u, huf, huC⟩ := Finset.not_disjoint_iff.mp hmeet
      have huB := hcut_D C hC f (Finset.mem_sdiff.mpr ⟨hfH, hfC⟩) u huf huC
      exact Finset.notMem_empty u (hempty ▸ Finset.mem_inter.mpr ⟨huC, huB⟩)
    have hdisj : Disjoint (verts C) (verts (H \ C)) := by
      rw [Finset.disjoint_left]; intro u huC huR
      obtain ⟨f, hfR, huf⟩ := Finset.mem_biUnion.mp huR
      obtain ⟨hfH, hfC⟩ := Finset.mem_sdiff.mp hfR
      exact hfC (hclosedH f hfH (Finset.not_disjoint_iff.mpr ⟨u, huf, huC⟩))
    have hnc := ncomp_union_of_disjoint hdisj
    rw [Finset.union_sdiff_of_subset hCH, hH.ncomp_eq_one] at hnc
    have heHC : ({x, v₁, v₂} : Finset α) ∈ H \ C := Finset.mem_sdiff.mpr ⟨c.mem_e, fun h => hxC (mem_verts_of_mem h (by simp))⟩
    have h1 := one_le_ncomp (fun f hf => hne f (hCH hf)) (nonempty_of_mem_comps hC)
    have h2 := one_le_ncomp (fun f hf => hne f (Finset.sdiff_subset hf)) ⟨_, heHC⟩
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
    intro f hfR u huf huC
    have huCB : u ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨huC, hcut_D C hC f hfR u huf huC⟩
    rw [hz₀] at huCB; exact Finset.mem_singleton.mp huCB
  have hI_sub : I ⊆ B := (lost_subset_nbrs K a₁).trans Finset.subset_union_right
  have hI_disj : Disjoint I (verts D) := by
    rw [Finset.disjoint_left]; intro z hzI hzD
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzI).2).2 hzD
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
  have hcount : 2 * Lc.card + Hc.card + I.card ≤ 3 + 2 * deg K a₁ := by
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
  have hparams : deg K a₁ = 2 ∧ Hc.card = 0 ∧ 2 ≤ (comps D).card := by
    have hmK' : K.card + 3 = H.card := hmK
    have hnK' : (verts K).card + 3 = (verts H).card := hnK
    change (verts K).card = (verts D).card + 1 + I.card at hnD
    unfold phi at hphiH hphi_lb; omega
  obtain ⟨hdK2, hHc0, hcomps_ge2⟩ := hparams
  -- Since deg K a₁ = 2 and deg R' a₁ ≤ deg K a₁ = 2, i' ≠ 0!
  have hi'0 : i' ≠ 0 := by
    intro h0
    have h3 : 3 ≤ deg (f7edges g') a₁ := by rw [hi'_eq, h0]; exact deg_f7_hub hg'
    omega
  -- Also a₁ lies in an edge fR' ∈ R' \ {s₀} ⊆ K with fR' ≠ fR, so K.filter (a₁ ∈ ·) = {fR, fR'}!
  have hfR'_ex : ∃ fR' ∈ f7edges g', fR' ≠ s₀ ∧ a₁ ∈ fR' := by
    have hge2 : 2 ≤ ((f7edges g').filter (a₁ ∈ ·)).card := hi'_eq ▸ deg_f7_ge_two hg' i'
    have hpos : 0 < (((f7edges g').filter (a₁ ∈ ·)).erase s₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs₀R', ha₁s₀⟩)]; omega
    obtain ⟨fR', hfR'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hne', hfF⟩ := Finset.mem_erase.mp hfR'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hfF
    exact ⟨fR', h1, hne', h2⟩
  obtain ⟨fR', hfR'R', hfR'_not_s₀, ha₁fR'⟩ := hfR'_ex
  have hfR'K : fR' ∈ K := (Finset.mem_insert.mp (show fR' ∈ insert s₀ K from hR'M hfR'R')).resolve_left hfR'_not_s₀
  have hfRfR' : fR ≠ fR' := fun h => hfR_not_R' (h ▸ hfR'R')
  have hK_a1_eq : K.filter (a₁ ∈ ·) = {fR, fR'} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hfRK, ha₁fR⟩
      · exact Finset.mem_filter.mpr ⟨hfR'K, ha₁fR'⟩
    · rw [Finset.card_pair hfRfR']; exact le_of_eq hdK2
  -- Both del (f7edges g) {a₁} and del (f7edges g') {a₁} are subsets of D!
  have hdelR_D : del (f7edges g) {a₁} ⊆ D := by
    intro e he
    obtain ⟨heR, hdisj⟩ := Finset.mem_filter.mp he
    have ha₁e : a₁ ∉ e := Finset.disjoint_singleton_right.mp hdisj
    have hes₀ : e ≠ s₀ := fun h => ha₁e (h ▸ ha₁s₀)
    have heK : e ∈ K := (Finset.mem_insert.mp (show e ∈ insert s₀ K from hRM heR)).resolve_left hes₀
    exact Finset.mem_filter.mpr ⟨heK, hdisj⟩
  have hdelR'_D : del (f7edges g') {a₁} ⊆ D := by
    intro e he
    obtain ⟨heR', hdisj⟩ := Finset.mem_filter.mp he
    have ha₁e : a₁ ∉ e := Finset.disjoint_singleton_right.mp hdisj
    have hes₀ : e ≠ s₀ := fun h => ha₁e (h ▸ ha₁s₀)
    have heK : e ∈ K := (Finset.mem_insert.mp (show e ∈ insert s₀ K from hR'M heR')).resolve_left hes₀
    exact Finset.mem_filter.mpr ⟨heK, hdisj⟩
  -- Every vertex of (verts R \ {a₁}) ∪ (verts R' \ {a₁}) is reachable in D from b₁!
  have hreachR : ∀ u ∈ verts (f7edges g), u ≠ a₁ → (adjGraph D).Reachable (g 0) u := by
    intro u hu hua₁
    obtain ⟨j, rfl⟩ := mem_verts_f7_iff.mp hu
    exact f7_del_reachable hg i hi0 (hi_eq ▸ hdelR_D) j (fun h => hua₁ (by rw [h, hi_eq]))
  have hreachR' : ∀ u ∈ verts (f7edges g'), u ≠ a₁ → (adjGraph D).Reachable (g' 0) u := by
    intro u hu hua₁
    obtain ⟨j, rfl⟩ := mem_verts_f7_iff.mp hu
    exact f7_del_reachable hg' i' hi'0 (hi'_eq ▸ hdelR'_D) j (fun h => hua₁ (by rw [h, hi'_eq]))
  have hb₁R : b₁ ∈ verts (f7edges g) := mem_verts_of_mem hs₀R hb₁s₀
  have hb₁R' : b₁ ∈ verts (f7edges g') := mem_verts_of_mem hs₀R' hb₁s₀
  have hb₁_reach_g0 : (adjGraph D).Reachable b₁ (g 0) := (hreachR b₁ hb₁R (Ne.symm ha₁b₁)).symm
  have hb₁_reach_g'0 : (adjGraph D).Reachable b₁ (g' 0) := (hreachR' b₁ hb₁R' (Ne.symm ha₁b₁)).symm
  -- Find an edge in D containing b₁ (so b₁ ∈ verts D)!
  have hb₁D : b₁ ∈ verts D := by
    obtain ⟨j, hj⟩ := mem_verts_f7_iff.mp hb₁R
    have hji : j ≠ i := fun h => ha₁b₁ (by rw [hi_eq, ← h, ← hj])
    -- g 0 and b₁ are distinct vertices connected by an edge or path in D:
    -- since g 0 ≠ b₁ (g 0 ∉ s₀, b₁ ∈ s₀), Reachable b₁ (g 0) implies b₁ has an incident edge in D!
    have hne_g0 : b₁ ≠ g 0 := fun h => hr_not_s₀ (h ▸ hb₁s₀)
    obtain ⟨w⟩ := hb₁_reach_g0
    cases w with
    | nil => exact (hne_g0 rfl).elim
    | cons hadj _ =>
      obtain ⟨-, (⟨e, heD, hb₁e, -⟩ | ⟨e, heD, -, hb₁e⟩)⟩ := hadj
      · exact mem_verts_of_mem heD hb₁e
      · exact mem_verts_of_mem heD hb₁e
  -- Let C₀ = compOf D b₁ ∈ comps D. Every vertex reachable from b₁ in D (with an incident edge in D) lies in verts C₀!
  let C₀ := compOf D b₁
  have hC₀_mem : C₀ ∈ comps D := mem_comps.mpr ⟨b₁, hb₁D, rfl⟩
  have hreach_in_C₀ : ∀ u ∈ verts D, (adjGraph D).Reachable b₁ u → u ∈ verts C₀ := by
    intro u huD hru
    obtain ⟨e, heD, hue⟩ := Finset.mem_biUnion.mp huD
    exact mem_verts_of_mem (mem_compOf.mpr ⟨heD, u, hue, hru⟩) hue
  -- Every vertex in B ∩ verts D except AT MOST ONE of {a₂, b₂} lies in verts C₀!
  -- Specifically, pick w_out ∈ {a₂, b₂} such that the OTHER of {a₂, b₂} is in s₀ \ {a₁} ⊆ verts R \ {a₁}!
  have hex_out : ∃ w_out : α, ∀ u ∈ B, u ∈ verts D → u ∉ verts C₀ → u = w_out := by
    -- Pick w_in ∈ s₀ \ {a₁} ∩ {a₂, b₂}, and w_out = the other one!
    obtain ⟨w_out, hother⟩ : ∃ w_out : α, ∀ u ∈ ({a₂, b₂} : Finset α), u ≠ w_out → u ∈ s₀ := by
      rcases ha₂b₂s₀ with ha₂s | hb₂s
      · exact ⟨b₂, fun u hu hne' => by
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ha₂s
          · exact (hne' (Finset.mem_singleton.mp hu)).elim⟩
      · exact ⟨a₂, fun u hu hne' => by
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact (hne' rfl).elim
          · rw [Finset.mem_singleton.mp hu]; exact hb₂s⟩
    refine ⟨w_out, fun u huB huD huC₀ => ?_⟩
    by_contra huw
    have hua₁ : u ≠ a₁ := fun h => ha₁D (h ▸ huD)
    rcases Finset.mem_union.mp huB with hu3 | huN
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
      rcases hu3 with rfl | rfl | rfl
      · exact huC₀ (mem_verts_compOf hb₁D)
      · have huR : u ∈ verts (f7edges g) := mem_verts_of_mem hs₀R (hother u (by simp) huw)
        exact huC₀ (hreach_in_C₀ u huD (hb₁_reach_g0.trans (hreachR u huR hua₁)))
      · have huR : u ∈ verts (f7edges g) := mem_verts_of_mem hs₀R (hother u (by simp) huw)
        exact huC₀ (hreach_in_C₀ u huD (hb₁_reach_g0.trans (hreachR u huR hua₁)))
    · obtain ⟨-, f, hfK, ha₁f, huf⟩ := mem_nbrs.mp huN
      have hf12 : f ∈ ({fR, fR'} : Finset (Finset α)) := by
        rw [← hK_a1_eq]; exact Finset.mem_filter.mpr ⟨hfK, ha₁f⟩
      rcases Finset.mem_insert.mp hf12 with rfl | hf2
      · exact huC₀ (hreach_in_C₀ u huD (hb₁_reach_g0.trans (hreachR u (mem_verts_of_mem hfRR huf) hua₁)))
      · rw [Finset.mem_singleton.mp hf2] at huf
        exact huC₀ (hreach_in_C₀ u huD (hb₁_reach_g'0.trans (hreachR' u (mem_verts_of_mem hfR'R' huf) hua₁)))
  obtain ⟨w_out, hw_out⟩ := hex_out
  -- Since (comps D).card ≥ 2, pick C₁ ∈ comps D with C₁ ≠ C₀!
  have hpos_other : 0 < ((comps D).erase C₀).card := by
    rw [Finset.card_erase_of_mem hC₀_mem]; omega
  obtain ⟨C₁, hC₁e⟩ := Finset.card_pos.mp hpos_other
  obtain ⟨hC₁₀, hC₁⟩ := Finset.mem_erase.mp hC₁e
  have hC₁_light : phi C₁ ≤ 4 := by
    by_contra hgt
    have : C₁ ∈ Hc := Finset.mem_filter.mpr ⟨hC₁, by omega⟩
    have : 0 < Hc.card := Finset.card_pos.mpr ⟨C₁, this⟩
    omega
  have hge2 := hC_ge2 C₁ hC₁ hC₁_light
  have hdisj01 : Disjoint (verts C₁) (verts C₀) :=
    comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₀_mem) hC₁₀
  have hsub1 : verts C₁ ∩ B ⊆ {w_out} := by
    intro u hu
    obtain ⟨huC₁, huB⟩ := Finset.mem_inter.mp hu
    have huD : u ∈ verts D := verts_mono (isClosedIn_of_mem_comps hC₁).1 huC₁
    have hu_notC₀ : u ∉ verts C₀ := Finset.disjoint_left.mp hdisj01 huC₁
    exact Finset.mem_singleton.mpr (hw_out u huB huD hu_notC₀)
  have hle1 := Finset.card_le_card hsub1
  rw [Finset.card_singleton] at hle1
  omega

/-! ## Part 4.6.b: `deg H₃ (g 0) = 3` -/

theorem deg_H₃_r_eq_three [Infinite α] (hH : MinCounter H) (c : LeafCfg H x v₁ v₂ a₁ b₁ a₂ b₂)
    {g : Fin 7 → α} (hg : Function.Injective g)
    (hRM : f7edges g ⊆ H₃ H v₁ v₂ a₁ b₁ a₂ b₂)
    (hs₀R : S₀ a₁ b₁ a₂ b₂ ∈ f7edges g) :
    deg (H₃ H v₁ v₂ a₁ b₁ a₂ b₂) (g 0) = 3 := by
  classical
  have hL := hH.1.1
  have hne := InK.edges_nonempty hH.1
  set K := H₁ H v₁ v₂
  set s₀ := S₀ a₁ b₁ a₂ b₂
  set M := H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  set r := g 0
  obtain ⟨hLM, hncM, hmM, hnM, htauM, -, -⟩ := c.H₃_basic hH
  have hno3 : No3Reg M := c.H₃_no3Reg hH
  have hneM : ∀ e ∈ M, e.Nonempty := edges_nonempty_of_l3 hLM
  have hKH : K ⊆ H := Finset.filter_subset _ _
  obtain ⟨hVK_eq, -⟩ := c.verts_H₁_eq hH
  obtain ⟨hs₀3, hs₀S, -, -, -⟩ := c.S₀_props hL
  let D := del M {r}
  have hDM : D ⊆ M := Finset.filter_subset _ _
  have hneD : ∀ e ∈ D, e.Nonempty := fun e he => hneM e (hDM he)
  have hF7D : F7Free D := c.del_r_F7Free hH hg hRM hs₀R
  have hD_inK : InK D := ⟨⟨fun e he => hLM.card3 e (hDM he), fun e he f hf h => hLM.linear e (hDM he) f (hDM hf) h⟩,
    hF7D, No3Reg.mono hno3 hDM⟩
  have hrM : r ∈ verts M := verts_mono hRM (mem_verts_f7_iff.mpr ⟨0, rfl⟩)
  have hdr_ge3 : 3 ≤ deg M r := le_trans (deg_f7_hub hg) (Finset.card_le_card (Finset.filter_subset_filter _ hRM))
  have hmD : M.card = D.card + deg M r := card_eq_card_del_add_deg M r
  have hnD : (verts M).card = (verts D).card + 1 + ((verts M \ verts D).erase r).card := card_verts_del hrM
  have htauD_le2 : tau H ≤ tau D + 2 := by
    have h1 : tau M ≤ tau D + 1 := tau_le_tau_del_add_one hneM r
    have h2 : tau H ≤ tau M + 1 := htauM
    omega
  let I := (verts M \ verts D).erase r
  let B : Finset α := nbrs M r ∪ (S a₁ b₁ a₂ b₂ \ s₀)
  have hSs₀_le1 : (S a₁ b₁ a₂ b₂ \ s₀).card ≤ 1 := by
    have hS4 : (S a₁ b₁ a₂ b₂).card ≤ 4 := by
      unfold S
      calc ({a₁, b₁, a₂, b₂} : Finset α).card ≤ ({b₁, a₂, b₂} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a₂, b₂} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({b₂} : Finset α).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    have h := Finset.card_sdiff_add_card_eq_card (show s₀ ⊆ S a₁ b₁ a₂ b₂ from hs₀S)
    change s₀.card = 3 at hs₀3
    omega
  have hB_card : B.card ≤ 2 * deg M r + 1 := by
    dsimp only [B]
    have h1 := Finset.card_union_le (nbrs M r) (S a₁ b₁ a₂ b₂ \ s₀)
    have h2 : (nbrs M r).card ≤ 2 * deg M r := card_nbrs_le (show IsL3 M from hLM) r
    omega
  have hrD : r ∉ verts D := fun h => by
    obtain ⟨f, hfD, hrf⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hfD).2 hrf
  -- Every component C ∈ comps D meets nbrs M r ⊆ B in ≥ 1 vertex (since ncomp M = 1)!
  have hC_ge1 : ∀ C ∈ comps D, 1 ≤ (verts C ∩ B).card := by
    intro C hC
    have hCM : C ⊆ M := (isClosedIn_of_mem_comps hC).1.trans hDM
    by_contra h0
    have hempty : verts C ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdisj : Disjoint (verts C) (verts (M \ C)) := by
      rw [Finset.disjoint_left]; intro u huC huR
      obtain ⟨f, hfR, huf⟩ := Finset.mem_biUnion.mp huR
      obtain ⟨hfM, hfC⟩ := Finset.mem_sdiff.mp hfR
      have hrf : r ∈ f := by
        by_contra hnot
        have hfD : f ∈ D := Finset.mem_filter.mpr ⟨hfM, Finset.disjoint_singleton_right.mpr hnot⟩
        exact hfC ((isClosedIn_of_mem_comps hC).2 f hfD (Finset.not_disjoint_iff.mpr ⟨u, huf, huC⟩))
      have hur : u ≠ r := fun h => hrD (h ▸ verts_mono (isClosedIn_of_mem_comps hC).1 huC)
      have huB : u ∈ B := Finset.mem_union_left _ (mem_nbrs.mpr ⟨hur, f, hfM, hrf, huf⟩)
      exact Finset.notMem_empty u (hempty ▸ Finset.mem_inter.mpr ⟨huC, huB⟩)
    have hnc := ncomp_union_of_disjoint hdisj
    rw [Finset.union_sdiff_of_subset hCM, hncM] at hnc
    have hray : ({g 0, g 1, g 2} : Finset α) ∈ M \ C := Finset.mem_sdiff.mpr ⟨hRM (by simp [f7edges]),
      fun h => hrD (verts_mono (isClosedIn_of_mem_comps hC).1 (mem_verts_of_mem h (by simp [r])))⟩
    have h1 := one_le_ncomp (fun f hf => hneM f (hCM hf)) (nonempty_of_mem_comps hC)
    have h2 := one_le_ncomp (fun f hf => hneM f (Finset.sdiff_subset hf)) ⟨_, hray⟩
    omega
  -- Every light component C ∈ comps D (phi C ≤ 4) meets B in ≥ 2 vertices!
  have hC_ge2 : ∀ C ∈ comps D, phi C ≤ 4 → 2 ≤ (verts C ∩ B).card := by
    intro C hC hCl
    by_cases hs₀C : s₀ ∈ C
    · -- s₀ ∈ C ⊆ D means r ∉ s₀, so s₀ is {g 1, g 3, g 5} or {g 2, g 4, g 6}, hence s₀ ⊆ nbrs M r ⊆ B!
      have hs₀_sub_nbrs : s₀ ⊆ nbrs M r := by
        intro u hus₀
        have hur : u ≠ r := fun h => hrD (h ▸ verts_mono (isClosedIn_of_mem_comps hC).1 (mem_verts_of_mem hs₀C hus₀))
        obtain ⟨j, rfl⟩ := mem_verts_f7_iff.mp (mem_verts_of_mem hs₀R hus₀)
        have hj0 : j ≠ 0 := fun h => hur (by rw [h])
        match j with
        | 0 => exact (hj0 rfl).elim
        | 1 => exact mem_nbrs.mpr ⟨hur, {g 0, g 1, g 2}, hRM (by simp [f7edges]), by simp [r], by simp⟩
        | 2 => exact mem_nbrs.mpr ⟨hur, {g 0, g 1, g 2}, hRM (by simp [f7edges]), by simp [r], by simp⟩
        | 3 => exact mem_nbrs.mpr ⟨hur, {g 0, g 3, g 4}, hRM (by simp [f7edges]), by simp [r], by simp⟩
        | 4 => exact mem_nbrs.mpr ⟨hur, {g 0, g 3, g 4}, hRM (by simp [f7edges]), by simp [r], by simp⟩
        | 5 => exact mem_nbrs.mpr ⟨hur, {g 0, g 5, g 6}, hRM (by simp [f7edges]), by simp [r], by simp⟩
        | 6 => exact mem_nbrs.mpr ⟨hur, {g 0, g 5, g 6}, hRM (by simp [f7edges]), by simp [r], by simp⟩
      have hsub : s₀ ⊆ verts C ∩ B := fun u hus₀ =>
        Finset.mem_inter.mpr ⟨mem_verts_of_mem hs₀C hus₀, Finset.mem_union_left _ (hs₀_sub_nbrs hus₀)⟩
      have := Finset.card_le_card hsub; change s₀.card = 3 at hs₀3; omega
    · -- s₀ ∉ C, so C ⊆ K ⊆ H! Apply no_light_cut_vertex!
      have hCK : C ⊆ K := fun f hfC =>
        (Finset.mem_insert.mp (show f ∈ insert s₀ K from hDM ((isClosedIn_of_mem_comps hC).1 hfC))).resolve_left
          (fun h => hs₀C (h ▸ hfC))
      have hCH : C ⊆ H := hCK.trans hKH
      have hcut_C : ∀ f ∈ H \ C, ∀ u ∈ f, u ∈ verts C → u ∈ B := by
        intro f hfHC u huf huC
        obtain ⟨hfH, hfC⟩ := Finset.mem_sdiff.mp hfHC
        have huD : u ∈ verts D := verts_mono (isClosedIn_of_mem_comps hC).1 huC
        have huK : u ∈ verts K := verts_mono hCK huC
        have hur : u ≠ r := fun h => hrD (h ▸ huD)
        by_cases hfK : f ∈ K
        · have hrf : r ∈ f := by
            by_contra hnot
            have hfD : f ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hfK, Finset.disjoint_singleton_right.mpr hnot⟩
            exact hfC ((isClosedIn_of_mem_comps hC).2 f hfD (Finset.not_disjoint_iff.mpr ⟨u, huf, huC⟩))
          exact Finset.mem_union_left _ (mem_nbrs.mpr ⟨hur, f, Finset.mem_insert_of_mem hfK, hrf, huf⟩)
        · -- f ∈ {e, e₁, e₂}, so u ∈ S!
          change f ∉ H₁ H v₁ v₂ at hfK; rw [c.H₁_eq_sdiff hL] at hfK
          have hf3 : f ∈ ({{x, v₁, v₂}, {v₁, a₁, b₁}, {v₂, a₂, b₂}} : Finset (Finset α)) := by
            by_contra hnot; exact hfK (Finset.mem_sdiff.mpr ⟨hfH, hnot⟩)
          rw [hVK_eq] at huK; have hu3 := (Finset.mem_sdiff.mp huK).2
          have huS : u ∈ S a₁ b₁ a₂ b₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf3
            rcases hf3 with rfl | rfl | rfl
            · exact (hu3 huf).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
              rcases huf with rfl | rfl | rfl
              · exact (hu3 (by simp)).elim
              · simp [S]
              · simp [S]
            · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
              rcases huf with rfl | rfl | rfl
              · exact (hu3 (by simp)).elim
              · simp [S]
              · simp [S]
          by_cases hus₀ : u ∈ s₀
          · -- Either r ∈ s₀ (so u ∈ nbrs M r via s₀!), or r ∉ s₀ (then s₀ ∈ D forces s₀ ∈ C, contradiction!)
            by_cases hrs₀ : r ∈ s₀
            · exact Finset.mem_union_left _ (mem_nbrs.mpr ⟨hur, s₀, Finset.mem_insert_self _ _, hrs₀, hus₀⟩)
            · have hs₀D : s₀ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Finset.disjoint_singleton_right.mpr hrs₀⟩
              exact (hs₀C ((isClosedIn_of_mem_comps hC).2 s₀ hs₀D (Finset.not_disjoint_iff.mpr ⟨u, hus₀, huC⟩))).elim
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huS, hus₀⟩)
      have h1 := hC_ge1 C hC
      by_contra hlt2
      have hc1 : (verts C ∩ B).card = 1 := by omega
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hc1
      have hz₀CB : z₀ ∈ verts C ∩ B := by rw [hz₀]; exact Finset.mem_singleton_self _
      have heC : ({x, v₁, v₂} : Finset α) ∉ C := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hCK h)).2 (by simp : v₁ ∈ ({x, v₁, v₂} : Finset α)) (by simp)
      apply no_light_cut_vertex hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero hCH
        (nonempty_of_mem_comps hC) (ncomp_of_mem_comps hC) hCl (Finset.mem_inter.mp hz₀CB).1 ?_
        ⟨{x, v₁, v₂}, Finset.mem_sdiff.mpr ⟨c.mem_e, heC⟩⟩
      intro f hfR u huf huC
      have huCB : u ∈ verts C ∩ B := Finset.mem_inter.mpr ⟨huC, hcut_C f hfR u huf huC⟩
      rw [hz₀] at huCB; exact Finset.mem_singleton.mp huCB
  -- Count: 2*Lc + Hc + I ≤ 2*d_r + 1 and 4*Hc + 3*I + 3*d_r ≤ 7 + Lc -> 9*Hc + 7*I + 4*d_r ≤ 15 -> d_r = 3!
  have hI_sub : I ⊆ B := (lost_subset_nbrs M r).trans Finset.subset_union_left
  have hI_disj : Disjoint I (verts D) := by
    rw [Finset.disjoint_left]; intro z hzI hzD
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzI).2).2 hzD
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
  have hcount : 2 * Lc.card + Hc.card + I.card ≤ 2 * deg M r + 1 := by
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
    have hCD : C ⊆ D := (isClosedIn_of_mem_comps hC).1
    have hlt : C.card < H.card := by
      have h1 := Finset.card_le_card hCD
      have h2 : M.card + 2 = H.card := hmM
      omega
    exact hH.phi_nonneg_lt (InK.mono hD_inK hCD) hlt
  have hphi_lb : 5 * (Hc.card : ℤ) ≤ phi D := by
    rw [phi_eq_sum_comps hneD]
    calc 5 * (Hc.card : ℤ) = ∑ _C ∈ Hc, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ Hc, phi C := Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
      _ ≤ ∑ C ∈ comps D, phi C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C hC _ => hphiD_nn C hC)
  have hphiH := hH.phi_le_zero
  have hncH := hH.ncomp_eq_one
  have hncD := ncomp_eq_card_comps D
  change (verts M).card = (verts D).card + 1 + I.card at hnD
  have hmM' : M.card + 2 = H.card := hmM
  have hnM' : (verts M).card + 3 = (verts H).card := hnM
  unfold phi at hphiH hphi_lb
  omega

end LeafCfg

/-! ## Part 4.6.c & Final Theorem: `¬ HasLeaf H` for any `MinCounter H` -/

/-- **No-Leaf Theorem (Claim 4.6)**: No minimum counterexample `H` to `Good` in `𝒦` has a leaf. -/
theorem no_leaf [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) : ¬ HasLeaf H := by
  classical
  intro hleaf
  obtain ⟨x, v₁, v₂, a₁, b₁, a₂, b₂, c⟩ := exists_leafCfg hH hleaf
  obtain ⟨g, hg, hRM, hs₀R, f_out, hf_out, -⟩ := c.exists_f7_not_closed hH
  set M := LeafCfg.H₃ H v₁ v₂ a₁ b₁ a₂ b₂
  set r := g 0
  obtain ⟨hLM, hncM, hmM, hnM, htauM, -, -⟩ :
      IsL3 M ∧ ncomp M = 1 ∧ M.card + 2 = H.card ∧ (verts M).card + 3 = (verts H).card ∧
      tau H ≤ tau M + 1 ∧ phi M < 0 ∧ ¬ InK M := c.H₃_basic hH
  have hno3 : No3Reg M := c.H₃_no3Reg hH
  have hneM : ∀ e ∈ M, e.Nonempty := edges_nonempty_of_l3 hLM
  have hdr3 : deg M r = 3 := c.deg_H₃_r_eq_three hH hg hRM hs₀R
  let D := del M {r}
  have hDM : D ⊆ M := Finset.filter_subset _ _
  have hneD : ∀ e ∈ D, e.Nonempty := fun e he => hneM e (hDM he)
  have hF7D : F7Free D := c.del_r_F7Free hH hg hRM hs₀R
  have hD_inK : InK D := ⟨⟨fun e he => hLM.card3 e (hDM he), fun e he f hf h => hLM.linear e (hDM he) f (hDM hf) h⟩,
    hF7D, No3Reg.mono hno3 hDM⟩
  have hrM : r ∈ verts M := verts_mono hRM (mem_verts_f7_iff.mpr ⟨0, rfl⟩)
  have hmD : M.card = D.card + 3 := by
    have h := card_eq_card_del_add_deg M r
    change M.card = D.card + deg M r at h
    omega
  have hnD : (verts M).card = (verts D).card + 1 + ((verts M \ verts D).erase r).card := card_verts_del hrM
  have hrD : r ∉ verts D := fun h => by
    obtain ⟨f, hfD, hrf⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hfD).2 hrf
  -- The 3 edges of M containing r are EXACTLY the 3 rays of R!
  have hM_r_eq : M.filter (r ∈ ·) = {{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hRM (by simp [f7edges]), by simp [r]⟩
      · exact Finset.mem_filter.mpr ⟨hRM (by simp [f7edges]), by simp [r]⟩
      · exact Finset.mem_filter.mpr ⟨hRM (by simp [f7edges]), by simp [r]⟩
    · have h3 : ({{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} : Finset (Finset α)).card = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _,
          f7_pair_ne2 hg 0 1 2 0 3 4 (by decide),
          f7_pair_ne2 hg 0 1 2 0 5 6 (by decide),
          f7_pair_ne2 hg 0 3 4 0 5 6 (by decide), rfl⟩
      unfold deg at hdr3; omega
  -- Both bottom edges L₃ = {g 1, g 3, g 5} and L₄ = {g 2, g 4, g 6} lie in D!
  have hL₃D : ({g 1, g 3, g 5} : Finset α) ∈ D := by
    refine Finset.mem_filter.mpr ⟨hRM (by simp [f7edges]), Finset.disjoint_singleton_right.mpr ?_⟩
    simp only [r, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => (by decide : (0 : Fin 7) ≠ 1) (hg h),
      fun h => (by decide : (0 : Fin 7) ≠ 3) (hg h),
      fun h => (by decide : (0 : Fin 7) ≠ 5) (hg h)⟩
  have hL₄D : ({g 2, g 4, g 6} : Finset α) ∈ D := by
    refine Finset.mem_filter.mpr ⟨hRM (by simp [f7edges]), Finset.disjoint_singleton_right.mpr ?_⟩
    simp only [r, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => (by decide : (0 : Fin 7) ≠ 2) (hg h),
      fun h => (by decide : (0 : Fin 7) ≠ 4) (hg h),
      fun h => (by decide : (0 : Fin 7) ≠ 6) (hg h)⟩
  let C_A := compOf D (g 1)
  let C_B := compOf D (g 2)
  have hg1D : g 1 ∈ verts D := mem_verts_of_mem hL₃D (by simp)
  have hg2D : g 2 ∈ verts D := mem_verts_of_mem hL₄D (by simp)
  have hCA_mem : C_A ∈ comps D := mem_comps.mpr ⟨g 1, hg1D, rfl⟩
  have hCB_mem : C_B ∈ comps D := mem_comps.mpr ⟨g 2, hg2D, rfl⟩
  have hL₃_CA : ({g 1, g 3, g 5} : Finset α) ∈ C_A :=
    mem_compOf.mpr ⟨hL₃D, g 1, by simp, SimpleGraph.Reachable.refl _⟩
  have hL₄_CB : ({g 2, g 4, g 6} : Finset α) ∈ C_B :=
    mem_compOf.mpr ⟨hL₄D, g 2, by simp, SimpleGraph.Reachable.refl _⟩
  -- Every component C ∈ comps D meets nbrs M r ⊆ L₃ ∪ L₄, so comps D ⊆ {C_A, C_B}!
  have hcomps_sub : comps D ⊆ {C_A, C_B} := by
    intro C hC
    -- Since ncomp M = 1, C must meet some edge of M \ D = M.filter (r ∈ ·)!
    have hmeet : ∃ u ∈ verts C, u ∈ ({g 1, g 3, g 5} : Finset α) ∨ u ∈ ({g 2, g 4, g 6} : Finset α) := by
      by_contra hnone; push Not at hnone
      have hCM : C ⊆ M := (isClosedIn_of_mem_comps hC).1.trans hDM
      have hdisj : Disjoint (verts C) (verts (M \ C)) := by
        rw [Finset.disjoint_left]; intro u huC huR
        obtain ⟨f, hfR, huf⟩ := Finset.mem_biUnion.mp huR
        obtain ⟨hfM, hfC⟩ := Finset.mem_sdiff.mp hfR
        have hrf : r ∈ f := by
          by_contra hnot
          have hfD : f ∈ D := Finset.mem_filter.mpr ⟨hfM, Finset.disjoint_singleton_right.mpr hnot⟩
          exact hfC ((isClosedIn_of_mem_comps hC).2 f hfD (Finset.not_disjoint_iff.mpr ⟨u, huf, huC⟩))
        have hf3 : f ∈ ({{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} : Finset (Finset α)) := by
          rw [← hM_r_eq]; exact Finset.mem_filter.mpr ⟨hfM, hrf⟩
        have hur : u ≠ r := fun h => hrD (h ▸ verts_mono (isClosedIn_of_mem_comps hC).1 huC)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf3
        rcases hf3 with rfl | rfl | rfl <;> simp only [id, Finset.mem_insert, Finset.mem_singleton] at huf
        · rcases huf with rfl | rfl | rfl
          · exact hur rfl
          · exact (hnone _ huC).1 (by simp)
          · exact (hnone _ huC).2 (by simp)
        · rcases huf with rfl | rfl | rfl
          · exact hur rfl
          · exact (hnone _ huC).1 (by simp)
          · exact (hnone _ huC).2 (by simp)
        · rcases huf with rfl | rfl | rfl
          · exact hur rfl
          · exact (hnone _ huC).1 (by simp)
          · exact (hnone _ huC).2 (by simp)
      have hnc := ncomp_union_of_disjoint hdisj
      rw [Finset.union_sdiff_of_subset hCM, hncM] at hnc
      have hray : ({g 0, g 1, g 2} : Finset α) ∈ M \ C := Finset.mem_sdiff.mpr ⟨hRM (by simp [f7edges]),
        fun h => hrD (verts_mono (isClosedIn_of_mem_comps hC).1 (mem_verts_of_mem h (by simp [r])))⟩
      have h1 := one_le_ncomp (fun f hf => hneM f (hCM hf)) (nonempty_of_mem_comps hC)
      have h2 := one_le_ncomp (fun f hf => hneM f (Finset.sdiff_subset hf)) ⟨_, hray⟩
      omega
    obtain ⟨u, huC, huA | huB⟩ := hmeet
    · have huCA : u ∈ verts C_A := mem_verts_of_mem hL₃_CA huA
      by_cases hEq : C = C_A
      · exact Finset.mem_insert_self _ _ |> fun h => hEq ▸ h
      · exact (Finset.disjoint_left.mp
          (comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC) (Finset.mem_coe.mpr hCA_mem) hEq) huC huCA).elim
    · have huCB : u ∈ verts C_B := mem_verts_of_mem hL₄_CB huB
      by_cases hEq : C = C_B
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hEq)
      · exact (Finset.disjoint_left.mp
          (comps_pairwiseDisjoint D (Finset.mem_coe.mpr hC) (Finset.mem_coe.mpr hCB_mem) hEq) huC huCB).elim
  have hncD_le2 : ncomp D ≤ 2 := by
    rw [ncomp_eq_card_comps]
    exact (Finset.card_le_card hcomps_sub).trans (Finset.card_le_two)
  -- Potential arithmetic forces ncomp D = 2, C_A ≠ C_B, phi C_A = 0, phi C_B = 0, tau M = tau D + 1!
  have htauM_le : tau M ≤ tau D + 1 := tau_le_tau_del_add_one hneM r
  have hphiD_nn : 0 ≤ phi D := hH.phi_nonneg_lt hD_inK (by omega)
  have hphiH := hH.phi_le_zero
  have hncH := hH.ncomp_eq_one
  have hforced : ncomp D = 2 ∧ phi D = 0 ∧ tau M = tau D + 1 := by
    unfold phi at hphiH hphiD_nn ⊢; omega
  obtain ⟨hncD2, hphiD0, htauM_eq⟩ := hforced
  have hCAB : C_A ≠ C_B := by
    intro heq
    have hcard : (comps D).card ≤ 1 := by
      have hsub1 : comps D ⊆ {C_A} := by rw [← heq] at hcomps_sub; simpa using hcomps_sub
      exact (Finset.card_le_card hsub1).trans (by simp)
    rw [← ncomp_eq_card_comps] at hcard; omega
  have hcomps_eq : comps D = {C_A, C_B} := by
    apply Finset.eq_of_subset_of_card_le hcomps_sub
    rw [Finset.card_pair hCAB, ← ncomp_eq_card_comps, hncD2]
  have hD_eq : D = C_A ∪ C_B := by
    have hb := biUnion_comps hneD
    rw [hcomps_eq] at hb; simpa [Finset.biUnion_insert, Finset.biUnion_singleton] using hb.symm
  have hdisjAB : Disjoint (verts C_A) (verts C_B) :=
    comps_pairwiseDisjoint D (Finset.mem_coe.mpr hCA_mem) (Finset.mem_coe.mpr hCB_mem) hCAB
  have hphiA_nn : 0 ≤ phi C_A := hH.phi_nonneg_lt (InK.mono hD_inK (isClosedIn_of_mem_comps hCA_mem).1)
    (by have := Finset.card_le_card (isClosedIn_of_mem_comps hCA_mem).1; omega)
  have hphiB_nn : 0 ≤ phi C_B := hH.phi_nonneg_lt (InK.mono hD_inK (isClosedIn_of_mem_comps hCB_mem).1)
    (by have := Finset.card_le_card (isClosedIn_of_mem_comps hCB_mem).1; omega)
  have hphi_sum : phi D = phi C_A + phi C_B := by
    rw [phi_eq_sum_comps hneD, hcomps_eq, Finset.sum_pair hCAB]
  have hphiA0 : phi C_A = 0 := by omega
  have hphiB0 : phi C_B = 0 := by omega
  have htauD_sum : tau D = tau C_A + tau C_B := by
    rw [tau_eq_sum_comps hneD, hcomps_eq, Finset.sum_pair hCAB]
  -- KEY PURE-MATH KILLER: Neither C_A nor C_B can have ≥ 2 edges!
  have kill_ge2 : ∀ (CX CY : Finset (Finset α)) (x₁ x₂ x₃ y₁ y₂ y₃ : α),
      CX ∈ comps D → CY ∈ comps D → CX ≠ CY →
      D = CX ∪ CY → tau D = tau CX + tau CY → phi CX = 0 → phi CY = 0 →
      ({x₁, x₂, x₃} : Finset α) ∈ CX → ({y₁, y₂, y₃} : Finset α) ∈ CY →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      M.filter (r ∈ ·) = {{r, x₁, y₁}, {r, x₂, y₂}, {r, x₃, y₃}} →
      2 ≤ CX.card → False := by
    intro CX CY x₁ x₂ x₃ y₁ y₂ y₃ hCX hCY hCXY hD_xy htau_xy hphiX0 hphiY0
      hLX hLY hx12 hx13 hx23 hMr hCX2
    have hCX_inK : InK CX := InK.mono hD_inK (isClosedIn_of_mem_comps hCX).1
    have hCY_inK : InK CY := InK.mono hD_inK (isClosedIn_of_mem_comps hCY).1
    have hCX_lt : CX.card < H.card := by have := Finset.card_le_card (isClosedIn_of_mem_comps hCX).1; omega
    have hCY_lt : CY.card < H.card := by have := Finset.card_le_card (isClosedIn_of_mem_comps hCY).1; omega
    have hGoodX : Good CX := hH.2.2 CX hCX_inK hCX_lt
    -- CX has at most ONE leaf (vertex of deg 1): if two distinct vertices u ≠ v had deg CX = 1,
    -- then HasLeaf CX ∧ ¬ IsLeafyEx CX -> 1 ≤ phi CX = 0, contradiction!
    have hno_two_leaves : ∀ u v : α, u ∈ verts CX → v ∈ verts CX → u ≠ v →
        deg CX u = 1 → deg CX v = 1 → False := by
      intro u v hu hv huv hdu hdv
      have hnotEx : ¬ IsLeafyEx CX := by
        rintro (h1 | ⟨-, -, -, z, -, -, huniq⟩)
        · omega
        · exact huv ((huniq u hu hdu).trans (huniq v hv hdv).symm)
      have := hGoodX.2 (ncomp_of_mem_comps hCX) ⟨u, hu, hdu⟩ hnotEx
      omega
    have hx1V : x₁ ∈ verts CX := mem_verts_of_mem hLX (by simp)
    have hx2V : x₂ ∈ verts CX := mem_verts_of_mem hLX (by simp)
    have hx3V : x₃ ∈ verts CX := mem_verts_of_mem hLX (by simp)
    have hd1 : 1 ≤ deg CX x₁ := one_le_deg hx1V
    have hd2 : 1 ≤ deg CX x₂ := one_le_deg hx2V
    have hd3 : 1 ≤ deg CX x₃ := one_le_deg hx3V
    -- Helper: given u, v ∈ {x₁, x₂, x₃} with deg ≥ 2 and partner w_Y of the 3rd, cover all of M!
    have kill_pair : ∀ (u v wY : α), u ∈ ({x₁, x₂, x₃} : Finset α) → v ∈ ({x₁, x₂, x₃} : Finset α) →
        u ≠ v → 2 ≤ deg CX u → 2 ≤ deg CX v → wY ∈ ({y₁, y₂, y₃} : Finset α) →
        (∀ f ∈ M.filter (r ∈ ·), u ∈ f ∨ v ∈ f ∨ wY ∈ f) → False := by
      intro u v wY huL hvL huv hdu hdv hwY hcov_rays
      obtain ⟨TX, hTX, huTX, hvTX⟩ := adj_pair_compat hH hCX_inK (ncomp_of_mem_comps hCX)
        (by omega) (by omega) hLX huL hvL huv hdu hdv
      have hCY_light : IsLight CY := ⟨hCY_inK, ncomp_of_mem_comps hCY, by omega⟩
      obtain ⟨TY, hTY, hwTY⟩ := hCY_light.exists_tauSet_mem hH (by omega) (mem_verts_of_mem hLY hwY)
      have htrM : IsTransversal M (TX ∪ TY) := by
        intro f hfM
        by_cases hfD : f ∈ D
        · rw [hD_xy] at hfD
          rcases Finset.mem_union.mp hfD with hfX | hfY
          · obtain ⟨z, hz⟩ := hTX.1 f hfX; obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hzf, Finset.mem_union_left _ hzT⟩⟩
          · obtain ⟨z, hz⟩ := hTY.1 f hfY; obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hzf, Finset.mem_union_right _ hzT⟩⟩
        · have hrf : r ∈ f := by
            by_contra hnot; exact hfD (Finset.mem_filter.mpr ⟨hfM, Finset.disjoint_singleton_right.mpr hnot⟩)
          rcases hcov_rays f (Finset.mem_filter.mpr ⟨hfM, hrf⟩) with huf | hvf | hwf
          · exact ⟨u, Finset.mem_inter.mpr ⟨huf, Finset.mem_union_left _ huTX⟩⟩
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvf, Finset.mem_union_left _ hvTX⟩⟩
          · exact ⟨wY, Finset.mem_inter.mpr ⟨hwf, Finset.mem_union_right _ hwTY⟩⟩
      have hle := (tau_le_card htrM).trans (Finset.card_union_le TX TY)
      rw [hTX.2, hTY.2] at hle; omega
    -- At least two of {x₁, x₂, x₃} have deg CX ≥ 2!
    by_cases h1_2 : 2 ≤ deg CX x₁
    · by_cases h2_2 : 2 ≤ deg CX x₂
      · exact kill_pair x₁ x₂ y₃ (by simp) (by simp) hx12 h1_2 h2_2 (by simp) (by
          intro f hf; rw [hMr] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (Or.inl (by simp))
          · exact Or.inr (Or.inr (by simp)))
      · have h3_2 : 2 ≤ deg CX x₃ := by
          by_contra h3; exact hno_two_leaves x₂ x₃ hx2V hx3V hx23 (by omega) (by omega)
        exact kill_pair x₁ x₃ y₂ (by simp) (by simp) hx13 h1_2 h3_2 (by simp) (by
          intro f hf; rw [hMr] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (Or.inr (by simp))
          · exact Or.inr (Or.inl (by simp)))
    · have h2_2 : 2 ≤ deg CX x₂ := by
        by_contra h2; exact hno_two_leaves x₁ x₂ hx1V hx2V hx12 (by omega) (by omega)
      have h3_2 : 2 ≤ deg CX x₃ := by
        by_contra h3; exact hno_two_leaves x₁ x₃ hx1V hx3V hx13 (by omega) (by omega)
      exact kill_pair x₂ x₃ y₁ (by simp) (by simp) hx23 h2_2 h3_2 (by simp) (by
        intro f hf; rw [hMr] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp)))
  -- Apply kill_ge2 to BOTH C_A and C_B!
  have hCA_le1 : C_A.card ≤ 1 := by
    by_contra hgt
    exact kill_ge2 C_A C_B (g 1) (g 3) (g 5) (g 2) (g 4) (g 6)
      hCA_mem hCB_mem hCAB hD_eq htauD_sum hphiA0 hphiB0 hL₃_CA hL₄_CB
      (fun h => (by decide : (1 : Fin 7) ≠ 3) (hg h))
      (fun h => (by decide : (1 : Fin 7) ≠ 5) (hg h))
      (fun h => (by decide : (3 : Fin 7) ≠ 5) (hg h))
      hM_r_eq (by omega)
  have hCB_le1 : C_B.card ≤ 1 := by
    by_contra hgt
    have hMr_swap : M.filter (r ∈ ·) = {{r, g 2, g 1}, {r, g 4, g 3}, {r, g 6, g 5}} := by
      rw [hM_r_eq]
      change ({({r, g 1, g 2} : Finset α), {r, g 3, g 4}, {r, g 5, g 6}} : Finset (Finset α)) = _
      rw [swap23 r (g 1) (g 2), swap23 r (g 3) (g 4), swap23 r (g 5) (g 6)]
    exact kill_ge2 C_B C_A (g 2) (g 4) (g 6) (g 1) (g 3) (g 5)
      hCB_mem hCA_mem hCAB.symm (by rw [hD_eq, Finset.union_comm]) (by omega) hphiB0 hphiA0 hL₄_CB hL₃_CA
      (fun h => (by decide : (2 : Fin 7) ≠ 4) (hg h))
      (fun h => (by decide : (2 : Fin 7) ≠ 6) (hg h))
      (fun h => (by decide : (4 : Fin 7) ≠ 6) (hg h))
      hMr_swap (by omega)
  -- Therefore C_A = {L₃} and C_B = {L₄}, so D = {L₃, L₄}, so M = f7edges g, contradicting f_out ∈ M \ f7edges g!
  have hCA_eq : C_A = {{g 1, g 3, g 5}} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hL₃_CA, fun e he => by
      by_contra hne'
      have hsub : ({e, {g 1, g 3, g 5}} : Finset (Finset α)) ⊆ C_A := by
        intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf
        · exact he
        · rw [Finset.mem_singleton.mp hf]; exact hL₃_CA
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne'] at this; omega⟩
  have hCB_eq : C_B = {{g 2, g 4, g 6}} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hL₄_CB, fun e he => by
      by_contra hne'
      have hsub : ({e, {g 2, g 4, g 6}} : Finset (Finset α)) ⊆ C_B := by
        intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf
        · exact he
        · rw [Finset.mem_singleton.mp hf]; exact hL₄_CB
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne'] at this; omega⟩
  obtain ⟨hf_outM, hf_outR⟩ := Finset.mem_sdiff.mp hf_out
  by_cases hrf : r ∈ f_out
  · have hf3 : f_out ∈ ({{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}} : Finset (Finset α)) := by
      rw [← hM_r_eq]; exact Finset.mem_filter.mpr ⟨hf_outM, hrf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf3
    rcases hf3 with rfl | rfl | rfl <;> exact hf_outR (by simp [f7edges])
  · have hfD : f_out ∈ D := Finset.mem_filter.mpr ⟨hf_outM, Finset.disjoint_singleton_right.mpr hrf⟩
    rw [hD_eq, hCA_eq, hCB_eq] at hfD
    rcases Finset.mem_union.mp hfD with h1 | h2
    · rw [Finset.mem_singleton.mp h1] at hf_outR; exact hf_outR (by simp [f7edges])
    · rw [Finset.mem_singleton.mp h2] at hf_outR; exact hf_outR (by simp [f7edges])

end E757SevenThirteenths
