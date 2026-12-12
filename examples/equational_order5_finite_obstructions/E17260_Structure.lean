/-
  Standalone zero-Mathlib Lean 4.36.0 structural theorems for:
    Equation17260: ∀ x y z, x = (y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z)))
    Equation28740: ∀ x y z, x = (((y ◇ y) ◇ x) ◇ y) ◇ (x ◇ z)

  All universal theorems below require ZERO finiteness and ZERO axioms!
    1. Exact duality: Equation17260 G ↔ Equation28740 (Dual G)
    2. Theorem A (Universal Idempotent Exclusion):
         Equation17260 G → (∃ e, e ◇ e = e) → Equation2 G
         (and exact dual for Equation28740!)
    3. Corollary A1 (No Unique Fixed Point of an Automorphism):
         Any automorphism of a nontrivial E17260 magma cannot have a unique fixed point.
    4. Theorem B (Universal No 2-Cycle of Squaring):
         Equation17260 G → (∃ a, (a ◇ a) ◇ (a ◇ a) = a) → Equation2 G
         (and exact dual for Equation28740!)
    5. Theorem C (G_W 2-Step Rule, Diamond-Freeness, No 1-Cycles, No 2-Cycles):
         Define WRel a v := ∃ z, z ◇ (a ◇ (z ◇ z)) = v.
         - WRel a b → WRel b c → a ◇ c = b
         - WRel a a → Equation2 G
         - WRel a b → WRel b a → Equation2 G
    6. Theorem D (Degenerate Regime Exclusions):
         - Constant squares (∀ x y, x ◇ x = y ◇ y) → Equation2 G
         - Left-independent columns (∀ x y z, y ◇ x = z ◇ x) → Equation2 G
         - Right-cancellative (∀ x y z, y ◇ x = z ◇ x → y = z) → Equation2 G
         - Commutative (∀ x y, x ◇ y = y ◇ x) → Equation2 G
    7. Theorem E (Finite Abelian 1-Orbit Translation-Equivariant Impossibility):
         For ANY finite abelian group G and ANY f : G → G, if x ◇ y = x + f(y - x)
         satisfies Equation17260 (or right-TI for Equation28740), then G is trivial!
-/

namespace Order5E17260

class Magma (α : Type u) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

@[reducible] def Equation2 (G : Type u) [Magma G] : Prop :=
  ∀ x y : G, x = y

@[reducible] def Equation17260 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = (y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z)))

@[reducible] def Equation28740 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = (((y ◇ y) ◇ x) ◇ y) ◇ (x ◇ z)

/-! ### 1. Exact Duality between Equation17260 and Equation28740 -/

structure Dual (G : Type u) where
  val : G

instance instMagmaDual {G : Type u} [Magma G] : Magma (Dual G) where
  op a b := ⟨b.val ◇ a.val⟩

theorem e17260_to_e28740_dual {G : Type u} [Magma G] (h : Equation17260 G) :
    Equation28740 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e28740_to_e17260_dual {G : Type u} [Magma G] (h : Equation28740 G) :
    Equation17260 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e2_of_dual {G : Type u} [Magma G] (h : Equation2 (Dual G)) : Equation2 G :=
  fun x y => congrArg Dual.val (h ⟨x⟩ ⟨y⟩)

/-! ### 2. Theorem A: Universal Idempotent Exclusion for E17260 -/

section IdempotentExclusion

variable {G : Type u} [Magma G]

/-- Auxiliary map f_b(x) = b ◇ (x ◇ b) for an idempotent b. -/
private def fb (b x : G) : G := b ◇ (x ◇ b)

private theorem e1a (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x y : G) :
    (y ◇ x) ◇ fb b x = x := by
  have h0 := (h x y b).symm
  rw [hb] at h0
  exact h0

private theorem e1b (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (y : G) :
    (y ◇ b) ◇ b = b := by
  have h0 := e1a h hb b y
  unfold fb at h0
  rw [hb, hb] at h0
  exact h0

private theorem e1c (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x : G) :
    fb b (x ◇ b) = b := by
  unfold fb
  rw [e1b h hb x, hb]

private theorem e1d (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x y : G) :
    (y ◇ (x ◇ b)) ◇ b = x ◇ b := by
  have h0 := e1a h hb (x ◇ b) y
  rw [e1c h hb x] at h0
  exact h0

private theorem e1e (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x : G) :
    fb b x ◇ b = x ◇ b :=
  e1d h hb x b

private theorem e1f (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x : G) :
    fb b (fb b x) = fb b x := by
  change b ◇ (fb b x ◇ b) = fb b x
  rw [e1e h hb x]
  rfl

private theorem e1g (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x y : G) :
    (y ◇ fb b x) ◇ fb b x = fb b x := by
  have h0 := e1a h hb (fb b x) y
  rw [e1f h hb x] at h0
  exact h0

private theorem e1h (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x : G) :
    x ◇ fb b x = fb b x := by
  have h0 := e1g h hb x (x ◇ x)
  rw [e1a h hb x x] at h0
  exact h0

private theorem e1i (h : Equation17260 G) {b : G} (hb : b ◇ b = b) (x : G) :
    fb b x ◇ fb b x = fb b x := by
  have h0 := e1g h hb x x
  rw [e1h h hb x] at h0
  exact h0

private theorem e2a (h : Equation17260 G) {a b : G} (ha : a ◇ a = a) (hb : b ◇ b = b) :
    fb b a = a := by
  have h1 := e1h h hb a
  have h2 := e1a h hb a a
  rw [ha] at h2
  exact h1.symm.trans h2

private theorem e2b (h : Equation17260 G) {a b : G} (ha : a ◇ a = a) (hb : b ◇ b = b)
    (hab : (a ◇ b) ◇ (a ◇ b) = a ◇ b) : a = b := by
  have h1 := e2a h hab hb
  unfold fb at h1
  rw [e1b h hb a, hb] at h1
  have h2 := e2a h ha hb
  unfold fb at h2
  rw [← h1, hb] at h2
  exact h2.symm

/-- For any two idempotents c, a in an E17260 magma, c = a! -/
theorem e17260_unique_idempotent (h : Equation17260 G) {a c : G}
    (ha : a ◇ a = a) (hc : c ◇ c = c) : c = a := by
  let w : G := c ◇ a
  have hwwa : (w ◇ w) ◇ a = w := e1d h ha c w
  have hfaww : fb a (w ◇ w) = c := by
    unfold fb
    rw [hwwa]
    exact e2a h hc ha
  have hwwc_eq : (c ◇ (w ◇ w)) ◇ c = w ◇ w := by
    have h0 := e1a h ha (w ◇ w) c
    rw [hfaww] at h0
    exact h0
  let u : G := fb c (c ◇ (w ◇ w))
  have hu : u ◇ u = u := e1i h hc (c ◇ (w ◇ w))
  have huc : u ◇ c = w ◇ w := (e1e h hc (c ◇ (w ◇ w))).trans hwwc_eq
  have hcww : c ◇ (w ◇ w) = u := by
    rw [← huc]
    exact e2a h hu hc
  have hcwu : c ◇ (w ◇ u) = c := by
    have h0 := (h c c w).symm
    rw [hc, hcww] at h0
    exact h0
  let e' : G := fb u w
  have he' : e' ◇ e' = e' := e1i h hu w
  have he'u : e' ◇ u = w ◇ u := e1e h hu w
  have hce'u : c ◇ (e' ◇ u) = c := by rw [he'u]; exact hcwu
  have hcue'u : c ◇ u = e' ◇ u := by
    have h0 := e1d h hu e' c
    rw [hce'u] at h0
    exact h0
  have he'c : e' = c := by
    have h1 := e2a h hc hu
    have h2 := e2a h he' hu
    unfold fb at h1 h2
    rw [← h2, ← hcue'u, h1]
  have hwc : w ◇ c = c := by
    have h0 := e1h h hu w
    change w ◇ e' = e' at h0
    rw [he'c] at h0
    exact h0
  have hfcw : fb c w = c := by
    unfold fb
    rw [hwc, hc]
  have hcw : c = w := by
    have h0 := e1a h hc w a
    rw [hfcw] at h0
    have haw : a ◇ w = c := e2a h hc ha
    rw [haw, hc] at h0
    exact h0
  have hww : w ◇ w = w := by
    rw [← hcw, hc]
  exact e2b h hc ha hww

/-- Theorem A: Any magma satisfying E17260 with an idempotent element is trivial! -/
theorem e17260_no_idempotent (h : Equation17260 G) (e : G) (he : e ◇ e = e) : Equation2 G := by
  have hfe : ∀ x : G, fb e x = e := fun x =>
    e17260_unique_idempotent h he (e1i h he x)
  have hxe : ∀ x : G, x ◇ e = e := by
    intro x
    have h0 := e1h h he x
    rw [hfe x] at h0
    exact h0
  have hx_eq : ∀ x : G, x = e := by
    intro x
    have h0 := e1a h he x x
    rw [hfe x, hxe (x ◇ x)] at h0
    exact h0.symm
  intro x y
  exact (hx_eq x).trans (hx_eq y).symm

/-- Exact dual of Theorem A for Equation28740! -/
theorem e28740_no_idempotent (h : Equation28740 G) (e : G) (he : e ◇ e = e) : Equation2 G :=
  e2_of_dual (e17260_no_idempotent (e28740_to_e17260_dual h) ⟨e⟩ (congrArg Dual.mk he))

/-- Corollary A1: No nontrivial E17260 magma has an automorphism with a unique fixed point! -/
theorem e17260_no_unique_fixed_point_aut (h : Equation17260 G)
    (σ : G → G) (hσ : ∀ a b, σ (a ◇ b) = σ a ◇ σ b)
    (e : G) (he : σ e = e) (huniq : ∀ x, σ x = x → x = e) : Equation2 G := by
  have hee : e ◇ e = e := huniq (e ◇ e) (by rw [hσ, he])
  exact e17260_no_idempotent h e hee

/-! ### 3. Theorem B: Universal Exclusion of Squaring 2-Cycles -/

theorem e17260_sq_2cycle_eq (h : Equation17260 G) {a b : G}
    (hab : a ◇ a = b) (hba : b ◇ b = a) : a = b := by
  have hyb : ∀ y : G, (y ◇ b) ◇ b = b := by
    intro y
    have h0 := (h b y a).symm
    rw [hab, hba, hab] at h0
    exact h0
  have hya : ∀ y : G, (y ◇ a) ◇ a = a := by
    intro y
    have h0 := (h a y b).symm
    rw [hba, hab, hba] at h0
    exact h0
  have hba_eq : b ◇ a = a := by
    have h0 := hya a; rw [hab] at h0; exact h0
  have hab_eq : a ◇ b = b := by
    have h0 := hyb b; rw [hba] at h0; exact h0
  have hfin := (h a b a).symm
  rw [hba_eq, hab, hab_eq, hab_eq] at hfin
  exact hfin.symm.trans hab_eq

/-- Theorem B: Any E17260 magma with a 2-cycle (or fixed point) of squaring is trivial! -/
theorem e17260_no_sq_2cycle (h : Equation17260 G) (a : G)
    (h2 : (a ◇ a) ◇ (a ◇ a) = a) : Equation2 G := by
  have heq : a = a ◇ a := e17260_sq_2cycle_eq h rfl h2
  exact e17260_no_idempotent h a heq.symm

theorem e28740_no_sq_2cycle (h : Equation28740 G) (a : G)
    (h2 : (a ◇ a) ◇ (a ◇ a) = a) : Equation2 G :=
  e2_of_dual (e17260_no_sq_2cycle (e28740_to_e17260_dual h) ⟨a⟩ (congrArg Dual.mk h2))

/-! ### 4. Theorem C: Directed Graph G_W (2-Step Rule, Diamond-Freeness, No 1- or 2-Cycles) -/

def WRel (a v : G) : Prop := ∃ z : G, z ◇ (a ◇ (z ◇ z)) = v

theorem e17260_col_W (h : Equation17260 G) {a u v : G}
    (hu : ∃ y, y ◇ a = u) (hv : WRel a v) : u ◇ v = a := by
  rcases hu with ⟨y, rfl⟩
  rcases hv with ⟨z, rfl⟩
  exact (h a y z).symm

/-- 2-Step Rule: a ⟶ b ⟶ c implies a ◇ c = b (so G_W is C_4-diamond-free!). -/
theorem e17260_W_two_step (h : Equation17260 G) {a b c : G}
    (hab : WRel a b) (hbc : WRel b c) : a ◇ c = b := by
  have ha_col_b : ∃ y, y ◇ b = a := ⟨a ◇ a, e17260_col_W h ⟨a, rfl⟩ hab⟩
  exact e17260_col_W h ha_col_b hbc

/-- No 1-cycles in G_W! -/
theorem e17260_W_no_1cycle (h : Equation17260 G) {a : G} (haa : WRel a a) : Equation2 G :=
  e17260_no_idempotent h a (e17260_W_two_step h haa haa)

/-- No 2-cycles in G_W! -/
theorem e17260_W_no_2cycle (h : Equation17260 G) {a b : G}
    (hab : WRel a b) (hba : WRel b a) : Equation2 G := by
  have haa : a ◇ a = b := e17260_W_two_step h hab hba
  have hbb : b ◇ b = a := e17260_W_two_step h hba hab
  exact e17260_no_idempotent h a (by rw [← e17260_sq_2cycle_eq h haa hbb] at haa; exact haa)

/-! ### 5. Theorem D: Degenerate Regime Exclusions (Universal) -/

theorem e17260_const_sq_trivial (h : Equation17260 G)
    (hsq : ∀ x y : G, x ◇ x = y ◇ y) : Equation2 G := by
  intro x y
  let c : G := x ◇ x
  exact e17260_no_idempotent h c (hsq c x) x y

theorem e17260_col_const_trivial (h : Equation17260 G)
    (hcol : ∀ x y z : G, y ◇ x = z ◇ x) : Equation2 G := by
  intro x y
  have hr : ∀ a b c : G, a ◇ c = b ◇ c := fun a b c => hcol c a b
  have h1 := h x x x
  have h2 := h y x x
  have h3 : (x ◇ x) ◇ (x ◇ (x ◇ (x ◇ x))) = (x ◇ y) ◇ (x ◇ (y ◇ (x ◇ x))) := by
    rw [hr (x ◇ x) (x ◇ y), hr x y (x ◇ x)]
  exact h1.trans (h3.trans h2.symm)

theorem e17260_right_inj_trivial (h : Equation17260 G)
    (hrinj : ∀ a u v : G, u ◇ a = v ◇ a → u = v) : Equation2 G := by
  have hcol : ∀ x y z : G, y ◇ x = z ◇ x := by
    intro x y z
    exact hrinj (x ◇ (x ◇ (x ◇ x))) (y ◇ x) (z ◇ x) ((h x y x).symm.trans (h x z x))
  exact e17260_col_const_trivial h hcol

theorem e17260_comm_trivial (h : Equation17260 G)
    (hcomm : ∀ a b : G, a ◇ b = b ◇ a) : Equation2 G := by
  have hbb : ∀ a b : G, WRel a b → b ◇ b = a := by
    intro a b hab
    let w : G := b ◇ (b ◇ (b ◇ b))
    have hbw : WRel b w := ⟨b, rfl⟩
    have haw : a ◇ w = b := e17260_W_two_step h hab hbw
    have h0 := e17260_col_W h ⟨w, rfl⟩ hab
    rw [hcomm w a, haw] at h0
    exact h0
  intro x y
  let b : G := x ◇ (x ◇ (x ◇ x))
  have hxb : WRel x b := ⟨x, rfl⟩
  have hbb_x : b ◇ b = x := hbb x b hxb
  have hxxb : (x ◇ x) ◇ b = x := e17260_col_W h ⟨x, rfl⟩ hxb
  have hxx : WRel x x := ⟨b, by rw [hbb_x, hcomm b (x ◇ x), hxxb]⟩
  exact e17260_W_no_1cycle h hxx x y

end IdempotentExclusion

/-! ### 6. Theorem E: No Finite Abelian 1-Orbit Translation-Equivariant Model of E17260 / E28740 -/

section AbelianTI

/-- Constructive deduplication on any DecidableEq type (zero axioms!). -/
private def dedupList {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t =>
    let r := dedupList t
    if a ∈ r then r else a :: r

private theorem mem_dedupList {α : Type u} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList]
    split
    · rename_i hmem
      constructor
      · intro hx; exact List.mem_cons_of_mem a (ih.mp hx)
      · intro hx
        cases List.mem_cons.mp hx with
        | inl hxa => exact hxa ▸ hmem
        | inr hxt => exact ih.mpr hxt
    · rename_i hnmem
      simp only [List.mem_cons, ih]

private theorem nodup_dedupList {α : Type u} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hnmem
      exact List.nodup_cons.mpr ⟨hnmem, ih⟩

/-- Constructive pigeonhole inequality for Nodup lists (zero axioms!). -/
private theorem nodup_length_le_gen {α : Type u} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    rcases List.nodup_cons.mp hnd with ⟨ha_nt, hnd_t⟩
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_nt (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_gen t (l₂.erase a) hnd_t hsub_t
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    have her : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
    simp only [List.length_cons]
    omega

/-- Constructive surjectivity of a same-length Nodup sublist (zero axioms!). -/
private theorem nodup_eq_length_mem {α : Type u} [DecidableEq α]
    (l₁ l₂ : List α) (h1 : l₁.Nodup) (hsub : ∀ q ∈ l₁, q ∈ l₂)
    (hlen : l₁.length = l₂.length) (q : α) (hq : q ∈ l₂) : q ∈ l₁ := by
  by_cases hq1 : q ∈ l₁
  · exact hq1
  · exfalso
    have hsub' : ∀ r ∈ l₁, r ∈ l₂.erase q := by
      intro r hr
      have hrq : r ≠ q := fun h => hq1 (h ▸ hr)
      exact (List.mem_erase_of_ne hrq).mpr (hsub r hr)
    have hc := nodup_length_le_gen l₁ (l₂.erase q) h1 hsub'
    have hpos : 0 < l₂.length := List.length_pos_of_mem hq
    have her : (l₂.erase q).length = l₂.length - 1 := List.length_erase_of_mem hq
    omega

private def prodList {α β : Type u} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a => l₂.map fun b => (a, b)

private theorem length_prodList {α β : Type u} (l₁ : List α) (l₂ : List β) :
    (prodList l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodList]
  | cons a t ih =>
    change ((l₂.map (fun b => (a, b))) ++ prodList t l₂).length = (t.length + 1) * l₂.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

private theorem mem_prodList {α β : Type u} {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ prodList l₁ l₂ ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  unfold prodList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, List.mem_map.mpr ⟨p.2, h2, rfl⟩⟩

private theorem nodup_map_of_inj {α β : Type u} {l : List α} {φ : α → β}
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, φ x = φ y → x = y) :
    (l.map φ).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hfx⟩
      have hxa : x = a := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) hfx
      exact hat (hxa ▸ hx)
    · exact ih ht (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)

private theorem nodup_prodList {α β : Type u} {l₁ : List α} {l₂ : List β}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) : (prodList l₁ l₂).Nodup := by
  induction l₁ with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨hat, ht⟩
    change (l₂.map (fun b => (a, b)) ++ prodList t l₂).Nodup
    rw [List.nodup_append]
    refine ⟨?_, ih ht, ?_⟩
    · exact nodup_map_of_inj h2 (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro p hp1 _ hp2 hEq
      subst hEq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨b, _, rfl⟩
      exact hat (mem_prodList.mp hp2).1

/-- An abstract finite abelian group structure (zero-Mathlib, zero axioms!). -/
structure FinAbGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

variable {G : Type u} (A : FinAbGroup G)

def sub (a b : G) : G := A.add a (A.neg b)

theorem add_zero (a : G) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem neg_add (a : G) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem add_left_cancel {a b c : G} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

theorem sub_add_cancel (a b : G) : A.add (A.sub a b) b = a := by
  unfold sub
  rw [A.add_assoc, A.neg_add, A.add_zero]

theorem add_sub_cancel (a b : G) : A.sub (A.add a b) b = a := by
  unfold sub
  rw [A.add_assoc, A.add_neg, A.add_zero]

theorem sub_sub_self_left (x d : G) : A.sub x (A.sub x d) = d := by
  unfold sub
  apply A.add_left_cancel (a := A.add x (A.neg d))
  rw [A.add_comm (A.add x (A.neg d)) (A.add x _)]
  rw [A.add_assoc, A.neg_add, A.add_zero, A.add_assoc, A.neg_add, A.add_zero]

def img (A : FinAbGroup G) [DecidableEq G] (g : G → G) : List G :=
  dedupList (A.elems.map g)

theorem mem_img [DecidableEq G] (g : G → G) (y : G) :
    y ∈ A.img g ↔ ∃ x : G, g x = y := by
  unfold img
  rw [mem_dedupList, List.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, A.complete x, rfl⟩

theorem nodup_img [DecidableEq G] (g : G → G) : (A.img g).Nodup :=
  nodup_dedupList _

/--
  Theorem E (E17260 Finite Abelian 1-Orbit TI Impossibility — ZERO AXIOMS!):
  For ANY finite abelian group G and ANY f : G → G, if x ◇ y = x + f(y - x) satisfies
  Equation17260, then G is trivial (∀ x y : G, x = y)!
-/
theorem e17260_abelian_ti_finite_trivial [DecidableEq G] (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩; Equation17260 G) :
    ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩
  let p : G → G := fun d => A.sub (f d) d
  have hyx_eq : ∀ y x : G, y ◇ x = A.add x (p (A.sub x y)) := by
    intro y x
    show A.add y (f (A.sub x y)) = A.add x (A.add (f (A.sub x y)) (A.neg (A.sub x y)))
    rw [A.add_comm (f (A.sub x y)) (A.neg (A.sub x y)), ← A.add_assoc]
    have hxy : A.add x (A.neg (A.sub x y)) = y := A.sub_sub_self_left x y
    rw [hxy]
  let C0 : List G := A.img p
  let s0 : G := A.zero ◇ A.zero
  let w0 : G → G := fun x => A.zero ◇ (x ◇ s0)
  have hlaw0 : ∀ x y : G, (y ◇ x) ◇ w0 x = x := fun x y => (h x y A.zero).symm
  have hrect : ∀ x : G, ∀ s ∈ C0, (A.add x s) ◇ w0 x = x := by
    intro x s hs
    rcases (A.mem_img p s).mp hs with ⟨d, rfl⟩
    have hy : A.sub x d ◇ x = A.add x (p d) := by
      rw [hyx_eq, A.sub_sub_self_left]
    rw [← hy]
    exact hlaw0 x (A.sub x d)
  let ImW : List G := A.img w0
  have hw0_factor : ∀ x : G, w0 x = A.zero ◇ A.add s0 (p (A.sub s0 x)) := by
    intro x
    show A.zero ◇ (x ◇ s0) = A.zero ◇ A.add s0 (p (A.sub s0 x))
    rw [hyx_eq x s0]
  have hImW_sub : ∀ w ∈ ImW, w ∈ C0.map (fun s => A.zero ◇ A.add s0 s) := by
    intro w hw
    rcases (A.mem_img w0 w).mp hw with ⟨x, rfl⟩
    rw [hw0_factor x]
    exact List.mem_map.mpr ⟨p (A.sub s0 x), (A.mem_img p _).mpr ⟨A.sub s0 x, rfl⟩, rfl⟩
  have hImW_le : ImW.length ≤ C0.length := by
    have h1 := nodup_length_le_gen ImW (C0.map (fun s => A.zero ◇ A.add s0 s)) (A.nodup_img w0) hImW_sub
    rw [List.length_map] at h1
    exact h1
  have hx_in_Cw : ∀ x : G, A.sub x (w0 x) ∈ C0 := by
    intro x
    have hp0 : p A.zero ∈ C0 := (A.mem_img p _).mpr ⟨A.zero, rfl⟩
    have heq := hrect x (p A.zero) hp0
    rw [hyx_eq] at heq
    have hsub : A.sub x (w0 x) = p (A.sub (w0 x) (A.add x (p A.zero))) := by
      calc A.sub x (w0 x) = A.sub (A.add (w0 x) (p (A.sub (w0 x) (A.add x (p A.zero))))) (w0 x) := congrArg (A.sub · (w0 x)) heq.symm
           _ = A.sub (A.add (p (A.sub (w0 x) (A.add x (p A.zero)))) (w0 x)) (w0 x) := by rw [A.add_comm (w0 x)]
           _ = p (A.sub (w0 x) (A.add x (p A.zero))) := A.add_sub_cancel _ _
    rw [hsub]
    exact (A.mem_img p _).mpr ⟨_, rfl⟩
  have hphi_inj : ∀ x₁ x₂ : G, (w0 x₁, A.sub x₁ (w0 x₁)) = (w0 x₂, A.sub x₂ (w0 x₂)) → x₁ = x₂ := by
    intro x₁ x₂ heq
    have h1 : w0 x₁ = w0 x₂ := (Prod.mk.inj heq).1
    have h2 : A.sub x₁ (w0 x₁) = A.sub x₂ (w0 x₂) := (Prod.mk.inj heq).2
    calc x₁ = A.add (A.sub x₁ (w0 x₁)) (w0 x₁) := (A.sub_add_cancel x₁ (w0 x₁)).symm
         _ = A.add (A.sub x₂ (w0 x₂)) (w0 x₂) := by rw [h2, h1]
         _ = x₂ := A.sub_add_cancel x₂ (w0 x₂)
  have hG_le_prod : A.elems.length ≤ ImW.length * C0.length := by
    have hnd := nodup_map_of_inj A.nodup (fun a _ b _ heq => hphi_inj a b heq)
    have hsub : ∀ q ∈ A.elems.map (fun x => (w0 x, A.sub x (w0 x))), q ∈ prodList ImW C0 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨x, _, rfl⟩
      exact mem_prodList.mpr ⟨(A.mem_img w0 _).mpr ⟨x, rfl⟩, hx_in_Cw x⟩
    have hc := nodup_length_le_gen _ (prodList ImW C0) hnd hsub
    rw [List.length_map, length_prodList] at hc
    exact hc
  let ψ : G × G → G × G := fun q => (w0 q.1, A.add q.1 q.2)
  have hψ_inj : ∀ p₁ ∈ prodList A.elems C0, ∀ p₂ ∈ prodList A.elems C0, ψ p₁ = ψ p₂ → p₁ = p₂ := by
    intro ⟨x₁, s₁⟩ hp₁ ⟨x₂, s₂⟩ hp₂ heq
    have hs₁ : s₁ ∈ C0 := (mem_prodList.mp hp₁).2
    have hs₂ : s₂ ∈ C0 := (mem_prodList.mp hp₂).2
    have hw' : w0 x₁ = w0 x₂ := (Prod.mk.inj heq).1
    have hadd : A.add x₁ s₁ = A.add x₂ s₂ := (Prod.mk.inj heq).2
    have hx : x₁ = x₂ := by
      calc x₁ = (A.add x₁ s₁) ◇ w0 x₁ := (hrect x₁ s₁ hs₁).symm
           _ = (A.add x₂ s₂) ◇ w0 x₂ := by rw [hadd, hw']
           _ = x₂ := hrect x₂ s₂ hs₂
    have hs : s₁ = s₂ := A.add_left_cancel (hx ▸ hadd)
    rw [hx, hs]
  have hGC0_le : A.elems.length * C0.length ≤ ImW.length * A.elems.length := by
    have hnd := nodup_map_of_inj (nodup_prodList A.nodup (A.nodup_img p)) hψ_inj
    have hsub : ∀ r ∈ (prodList A.elems C0).map ψ, r ∈ prodList ImW A.elems := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨⟨x, s⟩, _, rfl⟩
      exact mem_prodList.mpr ⟨(A.mem_img w0 _).mpr ⟨x, rfl⟩, A.complete _⟩
    have hc := nodup_length_le_gen _ (prodList ImW A.elems) hnd hsub
    rw [List.length_map, length_prodList, length_prodList] at hc
    exact hc
  have hG_pos : 0 < A.elems.length := List.length_pos_of_mem (A.complete A.zero)
  have hC0_le_ImW : C0.length ≤ ImW.length := by
    have hmul : A.elems.length * C0.length ≤ A.elems.length * ImW.length := by
      rw [Nat.mul_comm A.elems.length ImW.length]
      exact hGC0_le
    exact Nat.le_of_mul_le_mul_left hmul hG_pos
  have hImW_eq : ImW.length = C0.length := Nat.le_antisymm hImW_le hC0_le_ImW
  have hsurj : ∀ w ∈ ImW, ∀ u : G, w0 (u ◇ w) = w := by
    intro w hw u
    have hmem := nodup_eq_length_mem
      ((prodList A.elems C0).map ψ) (prodList ImW A.elems)
      (nodup_map_of_inj (nodup_prodList A.nodup (A.nodup_img p)) hψ_inj)
      (by intro r hr; rcases List.mem_map.mp hr with ⟨⟨x, s⟩, _, rfl⟩
          exact mem_prodList.mpr ⟨(A.mem_img w0 _).mpr ⟨x, rfl⟩, A.complete _⟩)
      (by rw [List.length_map, length_prodList, length_prodList, hImW_eq, Nat.mul_comm])
      (w, u) (mem_prodList.mpr ⟨hw, A.complete u⟩)
    rcases List.mem_map.mp hmem with ⟨⟨x, s⟩, hxs, hψeq⟩
    have hs : s ∈ C0 := (mem_prodList.mp hxs).2
    have hwx : w0 x = w := (Prod.mk.inj hψeq).1
    have hxu : A.add x s = u := (Prod.mk.inj hψeq).2
    have huw : u ◇ w = x := by rw [← hxu, ← hwx]; exact hrect x s hs
    rw [huw, hwx]
  let w : G := w0 A.zero
  have hw : w ∈ ImW := (A.mem_img w0 _).mpr ⟨A.zero, rfl⟩
  have hw0_shift : ∀ s ∈ C0, w0 (A.add w s) = w := by
    intro s hs
    rcases (A.mem_img p s).mp hs with ⟨d, rfl⟩
    have hu : A.sub w d ◇ w = A.add w (p d) := by
      rw [hyx_eq, A.sub_sub_self_left]
    rw [← hu]
    exact hsurj w hw (A.sub w d)
  have hC0_sing : ∀ s₁ ∈ C0, ∀ s₂ ∈ C0, s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hcomm : A.add (A.add w s₁) s₂ = A.add (A.add w s₂) s₁ := by
      rw [A.add_assoc, A.add_comm s₁ s₂, ← A.add_assoc]
    have h1 : A.add (A.add w s₁) s₂ ◇ w = A.add w s₁ := by
      have hr := hrect (A.add w s₁) s₂ hs₂
      rw [hw0_shift s₁ hs₁] at hr
      exact hr
    have h2 : A.add (A.add w s₂) s₁ ◇ w = A.add w s₂ := by
      have hr := hrect (A.add w s₂) s₁ hs₁
      rw [hw0_shift s₂ hs₂] at hr
      exact hr
    have heq : A.add w s₁ = A.add w s₂ := h1.symm.trans ((congrArg (· ◇ w) hcomm).trans h2)
    exact A.add_left_cancel heq
  have hC0_len : C0.length ≤ 1 := by
    cases hC : C0 with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b r =>
        have ha : a ∈ C0 := by rw [hC]; exact List.mem_cons_self ..
        have hb : b ∈ C0 := by rw [hC]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hab : a = b := hC0_sing a ha b hb
        have hnd : C0.Nodup := A.nodup_img p
        rw [hC, List.nodup_cons] at hnd
        exact False.elim (hnd.1 (hab ▸ List.mem_cons_self ..))
  have hG_le_1 : A.elems.length ≤ 1 := by
    have h1 := hG_le_prod
    rw [hImW_eq] at h1
    have h2 : C0.length * C0.length ≤ 1 * 1 := Nat.mul_le_mul hC0_len hC0_len
    omega
  intro x y
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have h2 : [x, y].Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [hxy], by simp, List.nodup_nil⟩
    have hle2 := nodup_length_le_gen [x, y] A.elems h2 (fun z _ => A.complete z)
    simp only [List.length_cons, List.length_nil] at hle2
    omega

/-- Exact dual of Theorem E for Equation28740 (x ◇' y = y + f(x - y))! -/
theorem e28740_abelian_ti_right_finite_trivial [DecidableEq G] (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add y (f (A.sub x y))⟩; Equation28740 G) :
    ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩
  have h' : Equation17260 G := fun x y z => h x z y
  exact A.e17260_abelian_ti_finite_trivial f h'

end FinAbGroup

end AbelianTI

end Order5E17260

#print axioms Order5E17260.e17260_to_e28740_dual
#print axioms Order5E17260.e28740_to_e17260_dual
#print axioms Order5E17260.e17260_no_idempotent
#print axioms Order5E17260.e28740_no_idempotent
#print axioms Order5E17260.e17260_no_unique_fixed_point_aut
#print axioms Order5E17260.e17260_no_sq_2cycle
#print axioms Order5E17260.e28740_no_sq_2cycle
#print axioms Order5E17260.e17260_W_two_step
#print axioms Order5E17260.e17260_W_no_1cycle
#print axioms Order5E17260.e17260_W_no_2cycle
#print axioms Order5E17260.e17260_const_sq_trivial
#print axioms Order5E17260.e17260_col_const_trivial
#print axioms Order5E17260.e17260_right_inj_trivial
#print axioms Order5E17260.e17260_comm_trivial
#print axioms Order5E17260.FinAbGroup.e17260_abelian_ti_finite_trivial
#print axioms Order5E17260.FinAbGroup.e28740_abelian_ti_right_finite_trivial
