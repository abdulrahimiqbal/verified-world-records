/-
  Standalone zero-Mathlib Lean 4.36.0 structural theorems for:
    Equation23357: ∀ x y z, x = ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z))
    Equation23653: ∀ x y z, x = ((y ◇ z) ◇ x) ◇ (z ◇ (x ◇ z))

  70 CERTIFIED THEOREMS — ZERO EXTERNAL IMPORTS, ZERO `sorry`, ZERO `native_decide`,
  ZERO `Classical.choice` (66 theorems depend on LITERALLY ZERO AXIOMS; 4 `Fin n` theorems
  use only core `[propext, Quot.sound]`):
    1. Exact Duality: Equation23357 G ↔ Equation23653 (Dual G)
    2. Theorem A (Universal Row & Column Extremal Exclusions + duals):
         - Constant row, Surjective row, Constant column, Surjective column → Equation2 G
    3. Theorem B (Fixed-Point & Idempotent Structural Laws)
    4. Theorem C (Stepping Lemma, 2-Step Disjointness, Column-Injectivity on S(x, y))
    5. Theorem D (Degenerate Exclusions: Left-cancellative, Commutative, y-independent q)
    6. Theorem E (UNIVERSAL — FINITE AND INFINITE — Abelian 1-Orbit TI Impossibility):
         For ANY abelian group (G, +, -, 0) and ANY f : G → G, BOTH Form 1 (x + f(y - x))
         and Form 2 (y + f(x - y)) for BOTH E23357 and E23653 imply ∀ x y, x = y!
    7. Theorem F (Universal Non-Abelian 1-Orbit `1 ∉ Im(f)` Exclusion)
    8. Theorems G & H (Universal 2-Orbit `{e} ∪ X` & 3-Orbit `{e} ∪ X₁ ∪ X₂` Fixed-Point Exclusions)
    9. Theorems I–O (Universal Structural Collapse — FINITE AND INFINITE, ZERO AXIOMS!):
         - Theorem I:   Idempotent (`e ◇ e = e`) → Equation2 G (+ exact E23653 dual)
         - Theorem I':  Right-fixed (`a ◇ b = a`) → Equation2 G (+ exact E23653 dual)
         - Theorem J:   Left-fixed (`a ◇ b = b`) → Equation2 G (+ exact E23653 dual)
         - Theorem J2:  `x ◇ (y ◇ z) ≠ x ◇ q(y, x)` and `q(y, x) ∉ R(y)` (`R(y) ∩ Q_y = ∅`),
                        plus `x ◇ q(y, x) ∉ R(q(y, x))` and `q(q(y, x), w) ≠ x`
         - Theorem J3:  Surjective column → Equation2 G
         - Theorem J4:  Universal `|R(u)| ≥ 3` AND `|C(u)| ≥ 3` (+ exact E23653 duals)
         - Theorem J5:  Universal `|Q_u| ≥ 3` (+ exact E23653 dual)
         - Theorem K:   ANY fixed-point automorphism action (`1 + k` orbits for ALL `k`,
                        ALL `F_q`, ALL `Units(Z/nZ)`, finite OR infinite!) → Equation2 G
         - Theorem L:   Single injective column → Equation2 G (hence Right-Cancellative → Equation2 G;
                        + exact E23653 dual: single injective row → Equation2 G)
         - Theorem M:   Constant square, `|S(x,y)| = 1` everywhere, Associative → Equation2 G
         - Theorem N:   Symmetric sandwich (`(y ◇ x) ◇ y = (x ◇ y) ◇ x`) → Equation2 G
         - Theorem O:   Fixed-point submagma `Fix(σ)` + universal mixed cyclic `C_{k, m₁, ...}` exclusion
   10. Theorem P (PURE ALGEBRAIC LOWER BOUND `7 ≤ n` FOR ALL FINITE `E23357` AND `E23653` MAGMAS!):
         From pairwise disjointness of `{u}`, `R(u)`, `Q_u` plus `|R(u)| ≥ 3` and `|Q_u| ≥ 3`:
         `∀ n ≥ 2, [Magma (Fin n)] → Equation23357 (Fin n) → 7 ≤ n` (and exact dual for `E23653`)!
-/

namespace Order5E23357

class Magma (α : Type u) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

@[reducible] def Equation2 (G : Type u) [Magma G] : Prop :=
  ∀ x y : G, x = y

@[reducible] def Equation23357 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z))

@[reducible] def Equation23653 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = ((y ◇ z) ◇ x) ◇ (z ◇ (x ◇ z))

/-! ### 1. Exact Duality between Equation23357 and Equation23653 -/

structure Dual (G : Type u) where
  val : G

instance instMagmaDual {G : Type u} [Magma G] : Magma (Dual G) where
  op a b := ⟨b.val ◇ a.val⟩

theorem e23357_to_e23653_dual {G : Type u} [Magma G] (h : Equation23357 G) :
    Equation23653 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e23653_to_e23357_dual {G : Type u} [Magma G] (h : Equation23653 G) :
    Equation23357 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e2_of_dual {G : Type u} [Magma G] (h : Equation2 (Dual G)) : Equation2 G :=
  fun x y => congrArg Dual.val (h ⟨x⟩ ⟨y⟩)

/-! ### 2. Theorem A: Universal Row & Column Extremal Exclusions -/

section CoreStructure

variable {G : Type u} [Magma G]

/-- Any E23357 magma with even a SINGLE constant row is universally trivial! -/
theorem e23357_const_row_trivial (h : Equation23357 G) {u c : G}
    (hrow : ∀ z : G, u ◇ z = c) : Equation2 G := by
  let a : G := c ◇ u
  have hax : ∀ x : G, a ◇ (x ◇ c) = x := by
    intro x
    have h0 := (h x u x).symm
    rw [hrow x] at h0
    exact h0
  let u' : G := (a ◇ a) ◇ a
  have hu'_row : ∀ w : G, u' ◇ w = a := by
    intro w
    have h1 : a ◇ (w ◇ c) = w := hax w
    have h2 : a ◇ ((w ◇ c) ◇ c) = w ◇ c := hax (w ◇ c)
    have h0 := (h a a ((w ◇ c) ◇ c)).symm
    rw [h2, h1] at h0
    exact h0
  have haa : a ◇ a = u' := by
    have h0 := hax u'
    rw [hu'_row c] at h0
    exact h0
  have hu'_eq_a : u' = a := by
    change (a ◇ a) ◇ a = a
    rw [haa]
    exact hu'_row a
  have h_all : ∀ w : G, w = a := by
    intro w
    have h1 := hax w
    have h2 : a ◇ (w ◇ c) = a := by
      have hr := hu'_row (w ◇ c)
      rw [hu'_eq_a] at hr
      exact hr
    exact h1.symm.trans h2
  intro x y
  exact (h_all x).trans (h_all y).symm

/-- Any E23357 magma with even a SINGLE surjective row is universally trivial! -/
theorem e23357_surj_row_trivial (h : Equation23357 G) {a : G}
    (hsurj : ∀ x : G, ∃ z : G, a ◇ z = x) : Equation2 G := by
  let u' : G := (a ◇ a) ◇ a
  have hu'_row : ∀ w : G, u' ◇ w = a := by
    intro w
    rcases hsurj w with ⟨t, ht⟩
    rcases hsurj t with ⟨z, hz⟩
    have h0 := (h a a z).symm
    rw [hz, ht] at h0
    exact h0
  exact e23357_const_row_trivial h hu'_row

/-- Any E23357 magma with even a SINGLE constant column is universally trivial! -/
theorem e23357_const_col_trivial (h : Equation23357 G) {c k : G}
    (hcol : ∀ x : G, x ◇ c = k) : Equation2 G := by
  have hsurj : ∀ x : G, ∃ z : G, k ◇ z = x := by
    intro x
    refine ⟨x ◇ (c ◇ c), ?_⟩
    have h0 := (h x c c).symm
    rw [hcol (c ◇ x)] at h0
    exact h0
  exact e23357_surj_row_trivial h hsurj

/-- Exact duals of Theorem A for Equation23653! -/
theorem e23653_const_col_trivial (h : Equation23653 G) {u c : G}
    (hcol : ∀ z : G, z ◇ u = c) : Equation2 G := by
  have hrow : ∀ z : Dual G, (⟨u⟩ : Dual G) ◇ z = ⟨c⟩ := fun ⟨z⟩ => congrArg Dual.mk (hcol z)
  exact e2_of_dual (e23357_const_row_trivial (e23653_to_e23357_dual h) hrow)

theorem e23653_surj_col_trivial (h : Equation23653 G) {a : G}
    (hsurj : ∀ x : G, ∃ z : G, z ◇ a = x) : Equation2 G := by
  have hs : ∀ x : Dual G, ∃ z : Dual G, (⟨a⟩ : Dual G) ◇ z = x := by
    rintro ⟨x⟩
    rcases hsurj x with ⟨z, hz⟩
    exact ⟨⟨z⟩, congrArg Dual.mk hz⟩
  exact e2_of_dual (e23357_surj_row_trivial (e23653_to_e23357_dual h) hs)

theorem e23653_const_row_trivial (h : Equation23653 G) {c k : G}
    (hrow : ∀ x : G, c ◇ x = k) : Equation2 G := by
  have hc : ∀ x : Dual G, x ◇ (⟨c⟩ : Dual G) = ⟨k⟩ := fun ⟨x⟩ => congrArg Dual.mk (hrow x)
  exact e2_of_dual (e23357_const_col_trivial (e23653_to_e23357_dual h) hc)

/-! ### 3. Theorem B: Universal Fixed-Point & Idempotent Structural Laws -/

/-- Right-Fixed Idempotent Collapse: a ◇ b = a automatically forces a ◇ a = a! -/
theorem e23357_right_fixed_idempotent (h : Equation23357 G) {a b : G}
    (hab : a ◇ b = a) : a ◇ a = a := by
  let s : G := a ◇ a
  let t : G := s ◇ a
  let u : G := a ◇ t
  have hts : t ◇ s = a := by
    have h0 := (h a a b).symm
    rw [hab] at h0
    exact h0
  have hau : a ◇ u = a := by
    have h0 := (h a s a).symm
    change (t ◇ s) ◇ (a ◇ t) = a at h0
    rw [hts] at h0
    exact h0
  have hta : t ◇ a = a := by
    have h0 := (h a a t).symm
    change t ◇ (a ◇ u) = a at h0
    rw [hau] at h0
    exact h0
  have hsus : s ◇ (u ◇ s) = u := by
    have h0 := (h u a a).symm
    rw [hau] at h0
    exact h0
  have hus : u ◇ s = a := by
    have h0 := (h a t s).symm
    rw [hta, hts] at h0
    exact h0
  have hu_eq_t : u = t := by
    rw [hus] at hsus
    exact hsus.symm
  have hfin : a ◇ t = s := by
    have h1 := (h s u s).symm
    rw [hus, hau] at h1
    exact h1
  have h3 : a = s := by
    calc a = a ◇ u := hau.symm
         _ = a ◇ t := by rw [hu_eq_t]
         _ = s := hfin
  exact h3.symm

theorem e23357_right_fixed_inv (h : Equation23357 G) {a b : G}
    (hab : a ◇ b = a) : a ◇ (b ◇ a) = b ∧ a ◇ (b ◇ b) = b := by
  have haa : a ◇ a = a := e23357_right_fixed_idempotent h hab
  have hba : a ◇ (b ◇ a) = b := by
    have h0 := (h b a a).symm
    rw [hab, haa] at h0
    exact h0
  have hbb : a ◇ (b ◇ b) = b := by
    have h0 := (h b a (b ◇ a)).symm
    rw [hab, haa, hba] at h0
    exact h0
  exact ⟨hba, hbb⟩

/-- No mutual left-fixed pairs: a ◇ b = b ∧ b ◇ a = a → a = b. -/
theorem e23357_no_mutual_left_fixed (h : Equation23357 G) {a b : G}
    (hab : a ◇ b = b) (hba : b ◇ a = a) : a = b := by
  have h1 : b ◇ (a ◇ a) = a := by
    have h0 := (h a b a).symm
    rw [hba, hab] at h0
    exact h0
  have haa : a ◇ a = b := by
    have h0 := (h b a a).symm
    rw [hab, hba, h1] at h0
    exact h0
  have h2 := (h a a b).symm
  rw [haa, hba, hab, hab] at h2
  exact h2.symm.trans hab

/-- No mutual right-fixed pairs: a ◇ b = a ∧ b ◇ a = b → a = b. -/
theorem e23357_no_mutual_right_fixed (h : Equation23357 G) {a b : G}
    (hab : a ◇ b = a) (hba : b ◇ a = b) : a = b := by
  have h1 : a ◇ (b ◇ a) = b := (e23357_right_fixed_inv h hab).1
  rw [hba, hab] at h1
  exact h1

/-- Idempotent right-cancellation at e: e ◇ e = e → a ◇ e = e → a = e. -/
theorem e23357_idempotent_right_cancel_at_e (h : Equation23357 G) {e a : G}
    (he : e ◇ e = e) (hae : a ◇ e = e) : a = e := by
  have hea : (e ◇ a) ◇ e = e := by
    have h0 := (h e a e).symm
    rw [hae, he] at h0
    exact h0
  have h1 := (h a e e).symm
  rw [hea, he, hae, he] at h1
  exact h1.symm

/-- Idempotent has no nontrivial left-fixed partner: e ◇ e = e → e ◇ a = a → a = e. -/
theorem e23357_idempotent_no_left_fixed (h : Equation23357 G) {e a : G}
    (he : e ◇ e = e) (hea : e ◇ a = a) : a = e := by
  have h0 := (h e e a).symm
  rw [he, he, hea, hea, hea] at h0
  exact h0

/-- Idempotent has no nontrivial right-fixed partner: e ◇ e = e → a ◇ e = a → a = e. -/
theorem e23357_idempotent_no_right_fixed (h : Equation23357 G) {e a : G}
    (he : e ◇ e = e) (hae : a ◇ e = a) : a = e := by
  have h1 : a ◇ (e ◇ e) = e := (e23357_right_fixed_inv h hae).2
  rw [he, hae] at h1
  exact h1

/-- Idempotent cube law: e ◇ e = e → ∀ z, e ◇ (e ◇ (e ◇ z)) = e. -/
theorem e23357_idempotent_cube (h : Equation23357 G) {e : G}
    (he : e ◇ e = e) (z : G) : e ◇ (e ◇ (e ◇ z)) = e := by
  have h0 := (h e e z).symm
  rw [he, he] at h0
  exact h0

/-- An idempotent E23357 magma (∀ x, x ◇ x = x) is universally trivial! -/
theorem e23357_all_idempotent_trivial (h : Equation23357 G)
    (hidem : ∀ x : G, x ◇ x = x) : Equation2 G := by
  intro a b
  have hrow : ∀ y : G, a ◇ y = a := by
    intro y
    have h3 : a ◇ (a ◇ (a ◇ y)) = a := e23357_idempotent_cube h (hidem a) y
    have h2 : a = a ◇ (a ◇ y) :=
      e23357_idempotent_no_right_fixed h (hidem (a ◇ (a ◇ y))) h3
    have h1 : a = a ◇ y :=
      e23357_idempotent_no_right_fixed h (hidem (a ◇ y)) h2.symm
    exact h1.symm
  exact e23357_const_row_trivial h hrow a b

/-- Idempotent Generator: if e ◇ e = e and e ◇ b = e, then w := b ◇ e is ALSO an idempotent
    satisfying w ◇ w = w, e ◇ w = b, and ∀ z, w ◇ (w ◇ (e ◇ z)) = w! -/
theorem e23357_idempotent_of_left_fixed_e (h : Equation23357 G) {e b : G}
    (he : e ◇ e = e) (heb : e ◇ b = e) :
    (b ◇ e) ◇ (b ◇ e) = b ◇ e ∧ e ◇ (b ◇ e) = b ∧
    (∀ z : G, (b ◇ e) ◇ ((b ◇ e) ◇ (e ◇ z)) = b ◇ e) := by
  have hew : e ◇ (b ◇ e) = b := (e23357_right_fixed_inv h heb).1
  have hwwt : ∀ z : G, (b ◇ e) ◇ ((b ◇ e) ◇ (e ◇ z)) = b ◇ e := by
    intro z
    have h0 := (h (b ◇ e) e z).symm
    rw [hew] at h0
    exact h0
  have hwwe : (b ◇ e) ◇ ((b ◇ e) ◇ e) = b ◇ e := by
    have h0 := hwwt e
    rw [he] at h0
    exact h0
  have hww : (b ◇ e) ◇ (b ◇ e) = b ◇ e := e23357_right_fixed_idempotent h hwwe
  exact ⟨hww, hew, hwwt⟩

/-- Every nontrivial E23357 magma with an idempotent has AT LEAST TWO distinct idempotents!
    Equivalently: unique idempotent + existence of an idempotent → Equation2 G! -/
theorem e23357_unique_idempotent_implies_trivial (h : Equation23357 G)
    (huniq : ∀ e₁ e₂ : G, e₁ ◇ e₁ = e₁ → e₂ ◇ e₂ = e₂ → e₁ = e₂)
    {e : G} (he : e ◇ e = e) : Equation2 G := by
  have hleft_cancel_e : ∀ b : G, e ◇ b = e → b = e := by
    intro b heb
    have hww : (b ◇ e) ◇ (b ◇ e) = b ◇ e := (e23357_idempotent_of_left_fixed_e h he heb).1
    have hbe : b ◇ e = e := huniq (b ◇ e) e hww he
    exact e23357_idempotent_right_cancel_at_e h he hbe
  have hrow : ∀ z : G, e ◇ z = e := by
    intro z
    have h3 : e ◇ (e ◇ (e ◇ z)) = e := e23357_idempotent_cube h he z
    have h2 : e ◇ (e ◇ z) = e := hleft_cancel_e _ h3
    exact hleft_cancel_e _ h2
  exact e23357_const_row_trivial h hrow

/-- Double-e Idempotent Collapse (even stronger — doesn't even need e ◇ b = e!):
    e ◇ e = e ∧ e ◇ ((b ◇ e) ◇ e) = e → b = e! -/
theorem e23357_idem_double_e_collapse (h : Equation23357 G) {e b : G}
    (he : e ◇ e = e) (hev : e ◇ ((b ◇ e) ◇ e) = e) : b = e := by
  let w : G := b ◇ e
  let v : G := w ◇ e
  have hvw_e : (v ◇ w) ◇ e = e := by
    have h0 := (h e w e).symm
    change (v ◇ w) ◇ (e ◇ v) = e at h0
    rw [hev] at h0
    exact h0
  have hvw : v ◇ w = e := e23357_idempotent_right_cancel_at_e h he hvw_e
  have hw_eq_e : w = e := by
    have h0 := (h w v w).symm
    rw [hvw, hev] at h0
    change e ◇ v = w at h0
    rw [hev] at h0
    exact h0.symm
  exact e23357_idempotent_right_cancel_at_e h he hw_eq_e

/-! ### 4. Theorem C: Universal Stepping Lemma, 2-Step Disjointness, & Column-Injectivity -/

def SRel (x y v : G) : Prop := ∃ z : G, x ◇ (y ◇ z) = v

def PRel (u x y : G) : Prop := ∀ v : G, SRel x y v → u ◇ v = x

theorem e23357_P_base (h : Equation23357 G) (x y : G) :
    PRel ((y ◇ x) ◇ y) x y := by
  rintro v ⟨z, rfl⟩
  exact (h x y z).symm

/-- Stepping Lemma: P(u, x, y) ∧ w ∈ S(x, y) implies P(x ◇ u, w, u)! -/
theorem e23357_stepping_lemma (h : Equation23357 G) {u x y w : G}
    (hp : PRel u x y) (hw : SRel x y w) : PRel (x ◇ u) w u := by
  have huw : u ◇ w = x := hp w hw
  rintro v ⟨z, rfl⟩
  have h0 := (h w u z).symm
  rw [huw] at h0
  exact h0

/-- 2-Step Neighborhood Disjointness: for w₁, w₂ ∈ S(x, y), S(w₁, u) ∩ S(w₂, u) ≠ ∅ → w₁ = w₂! -/
theorem e23357_two_step_disjoint (h : Equation23357 G) {u x y w₁ w₂ v : G}
    (hp : PRel u x y) (hw₁ : SRel x y w₁) (hw₂ : SRel x y w₂)
    (hv₁ : SRel w₁ u v) (hv₂ : SRel w₂ u v) : w₁ = w₂ := by
  have h1 : (x ◇ u) ◇ v = w₁ := e23357_stepping_lemma h hp hw₁ v hv₁
  have h2 : (x ◇ u) ◇ v = w₂ := e23357_stepping_lemma h hp hw₂ v hv₂
  exact h1.symm.trans h2

/-- Column-Injectivity on S(x, y): for w₁, w₂ ∈ S(x, y), w₁ ◇ x = w₂ ◇ x → w₁ = w₂! -/
theorem e23357_right_inj_on_S (h : Equation23357 G) {x y w₁ w₂ : G}
    (hw₁ : SRel x y w₁) (hw₂ : SRel x y w₂) (heq : w₁ ◇ x = w₂ ◇ x) : w₁ = w₂ := by
  let u : G := (y ◇ x) ◇ y
  have hp : PRel u x y := e23357_P_base h x y
  have hux : u ◇ w₁ = x := hp w₁ hw₁
  have hv₁ : SRel w₁ u (w₁ ◇ x) := ⟨w₁, by rw [hux]⟩
  have hv₂ : SRel w₂ u (w₁ ◇ x) := ⟨w₁, by rw [hux, heq]⟩
  exact e23357_two_step_disjoint h hp hw₁ hw₂ hv₁ hv₂

/-! ### 5. Theorem D: Universal Degenerate Exclusions -/

/-- Left-cancellative E23357 magmas are universally trivial! -/
theorem e23357_left_inj_trivial (h : Equation23357 G)
    (hlinj : ∀ a u v : G, a ◇ u = a ◇ v → u = v) : Equation2 G := by
  intro z₁ z₂
  have h1 : ((z₁ ◇ z₁) ◇ z₁) ◇ (z₁ ◇ (z₁ ◇ z₁)) = ((z₁ ◇ z₁) ◇ z₁) ◇ (z₁ ◇ (z₁ ◇ z₂)) :=
    (h z₁ z₁ z₁).symm.trans (h z₁ z₁ z₂)
  exact hlinj z₁ z₁ z₂ (hlinj z₁ _ _ (hlinj ((z₁ ◇ z₁) ◇ z₁) _ _ h1))

/-- Commutative E23357 magmas are universally trivial! -/
theorem e23357_comm_trivial (h : Equation23357 G)
    (hcomm : ∀ a b : G, a ◇ b = b ◇ a) : Equation2 G := by
  intro a b
  have h1 := (h b a a).symm
  have h2 := (h a b b).symm
  -- Wait: for (b, a, a): ((a ◇ b) ◇ a) ◇ (b ◇ (a ◇ a)) = b
  -- Actually even simpler: (b, a, b) gives ((a ◇ b) ◇ a) ◇ (b ◇ (a ◇ b)) = b
  -- and (a, b, a) gives ((b ◇ a) ◇ b) ◇ (a ◇ (b ◇ a)) = a — those are different!
  -- Instead use (a, a, b) vs (b, b, a)? No, use commutativity to swap outer arguments of (a, b, z):
  -- For any x, y, z: ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z)) = x.
  -- Notice for y = x: ((x ◇ x) ◇ x) ◇ (x ◇ (x ◇ z)) = x.
  -- Put z = x in (a, b, a) and (b, a, b):
  --   ((b ◇ a) ◇ b) ◇ (a ◇ (b ◇ a)) = a  and  ((a ◇ b) ◇ a) ◇ (b ◇ (a ◇ b)) = b
  -- Look at (x = a ◇ b, y = b, z = a)? No!
  -- Put x = b, y = a, z = a? Wait: let u := a ◇ b = b ◇ a!
  -- From (b, a, b): (u ◇ a) ◇ (b ◇ u) = b => (a ◇ u) ◇ (u ◇ b) = b
  -- From (a, b, a): (u ◇ b) ◇ (a ◇ u) = a => (a ◇ u) ◇ (u ◇ b) = a!!
  -- BOOM!! ONE LINE!!
  let u : G := a ◇ b
  have hba : b ◇ a = u := hcomm b a
  have ha : (u ◇ b) ◇ (a ◇ u) = a := by
    have h0 := (h a b a).symm
    rw [hba] at h0
    exact h0
  have hb : (u ◇ a) ◇ (b ◇ u) = b := by
    have h0 := (h b a b).symm
    exact h0
  have heq : (u ◇ b) ◇ (a ◇ u) = (u ◇ a) ◇ (b ◇ u) := by
    rw [hcomm (u ◇ b) (a ◇ u), hcomm a u, hcomm u b]
  exact ha.symm.trans (heq.trans hb)

/-- If (y ◇ x) ◇ y is independent of y, then E23357 is universally trivial! -/
theorem e23357_q_indep_y_trivial (h : Equation23357 G) {f : G → G}
    (hf : ∀ x y : G, (y ◇ x) ◇ y = f x) : Equation2 G := by
  have hfxu : ∀ x u : G, f x ◇ (x ◇ u) = x := by
    intro x u
    have hu : ((u ◇ u) ◇ u) ◇ (u ◇ (u ◇ u)) = u := (h u u u).symm
    have h0 := (h x ((u ◇ u) ◇ u) (u ◇ (u ◇ u))).symm
    rw [hf x ((u ◇ u) ◇ u), hu] at h0
    exact h0
  have hffx : ∀ x : G, f (f x) ◇ x = f x := by
    intro x
    have h0 := hfxu (f x) (x ◇ f x)
    rw [hfxu x (f x)] at h0
    exact h0
  have hf_idem : ∀ x : G, f x ◇ f x = f x := by
    intro x
    have h1 : f x ◇ f (f x) = f x := by
      have h0 := hf x (f (f x))
      rw [hffx x] at h0
      exact h0
    exact e23357_right_fixed_idempotent h h1
  have hff_eq : ∀ x : G, f x = f (f x) := by
    intro x
    have h1 : f x ◇ f (f x) = f x := by
      have h0 := hf x (f (f x))
      rw [hffx x] at h0
      exact h0
    exact e23357_idempotent_no_right_fixed h (hf_idem (f x)) h1
  have hfx_fix : ∀ x : G, f x ◇ x = f x := by
    intro x
    have h0 := hffx x
    rw [← hff_eq x] at h0
    exact h0
  have hf_const : ∀ a x : G, f a = f x := by
    intro a x
    let e₁ : G := f a
    let e₂ : G := f x
    let w : G := e₁ ◇ x
    have he₁ : e₁ ◇ e₁ = e₁ := hf_idem a
    have he₂ : e₂ ◇ e₂ = e₂ := hf_idem x
    have he₁w : e₁ ◇ w = e₁ := by
      have h0 := hfxu e₁ x
      rw [← hff_eq a] at h0
      exact h0
    have hwe₁ : w ◇ e₁ = e₂ := hf x e₁
    have he₂w : e₂ ◇ w = e₁ := by
      have h0 := hf e₁ w
      rw [hwe₁, ← hff_eq a] at h0
      exact h0
    have he₁e₂ : e₁ ◇ e₂ = w := by
      have h0 := (e23357_right_fixed_inv h he₁w).1
      rw [hwe₁] at h0
      exact h0
    have hwe₂ : w ◇ e₂ = w := by
      have h0 := (h w e₂ w).symm
      rw [he₂w, he₁e₂, hwe₁] at h0
      exact h0
    have hw_eq_e₂ : w = e₂ := e23357_idempotent_no_right_fixed h he₂ hwe₂
    rw [hw_eq_e₂] at he₁w
    exact he₁w.symm.trans (he₁e₂.trans hw_eq_e₂)
  intro a b
  have hrow : ∀ x : G, f a ◇ x = f a := by
    intro x
    rw [hf_const a x]
    exact hfx_fix x
  exact e23357_const_row_trivial h hrow a b

end CoreStructure

/-! ### 6. Theorem E: UNIVERSAL (Finite AND Infinite!) Abelian 1-Orbit TI Impossibility -/

section AbelianTI

/-- An arbitrary (possibly INFINITE, arbitrary torsion!) abelian group. -/
structure AbGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace AbGroup

variable {G : Type u} (A : AbGroup G)

def sub (a b : G) : G := A.add a (A.neg b)

theorem add_zero (a : G) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem neg_add (a : G) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem add_left_cancel {a b c : G} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : A.add a c = A.add b c) : a = b := by
  apply A.add_left_cancel (a := c)
  rw [A.add_comm c a, A.add_comm c b]
  exact h

theorem neg_zero : A.neg A.zero = A.zero := by
  apply A.add_left_cancel (a := A.zero)
  rw [A.add_neg, A.zero_add]

theorem neg_neg (a : G) : A.neg (A.neg a) = a := by
  apply A.add_left_cancel (a := A.neg a)
  rw [A.add_neg, A.neg_add]

theorem add4_swap (a b c d : G) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

theorem neg_add_distrib (a b : G) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply A.add_left_cancel (a := A.add a b)
  rw [A.add_neg, A.add4_swap, A.add_neg, A.add_neg, A.zero_add]

theorem sub_zero (a : G) : A.sub a A.zero = a := by
  unfold sub; rw [A.neg_zero, A.add_zero]

theorem zero_sub (a : G) : A.sub A.zero a = A.neg a := by
  unfold sub; exact A.zero_add (A.neg a)

theorem sub_self (a : G) : A.sub a a = A.zero := by
  unfold sub; exact A.add_neg a

theorem sub_add_cancel (a b : G) : A.add (A.sub a b) b = a := by
  unfold sub; rw [A.add_assoc, A.neg_add, A.add_zero]

theorem add_sub_cancel (a b : G) : A.sub (A.add a b) b = a := by
  unfold sub; rw [A.add_assoc, A.add_neg, A.add_zero]

theorem add_sub_cancel_left (a b : G) : A.sub (A.add a b) a = b := by
  rw [A.add_comm a b]; exact A.add_sub_cancel b a

theorem sub_add_sub_cancel (a b : G) : A.sub a (A.add b a) = A.neg b := by
  unfold sub
  rw [A.neg_add_distrib, A.add_comm (A.neg b) (A.neg a), ← A.add_assoc, A.add_neg, A.zero_add]

theorem sub_add_eq_sub_sub (a b c : G) : A.sub a (A.add b c) = A.sub (A.sub a b) c := by
  unfold sub; rw [A.neg_add_distrib, A.add_assoc]

theorem neg_sub (a b : G) : A.neg (A.sub a b) = A.sub b a := by
  unfold sub; rw [A.neg_add_distrib, A.neg_neg, A.add_comm]

theorem sub_eq_self_imp_zero {a b : G} (h : A.sub a b = a) : b = A.zero := by
  have h1 : A.add a (A.neg b) = A.add a A.zero := h.trans (A.add_zero a).symm
  have h2 : A.neg b = A.zero := A.add_left_cancel h1
  calc b = A.neg (A.neg b) := (A.neg_neg b).symm
       _ = A.neg A.zero := congrArg A.neg h2
       _ = A.zero := A.neg_zero

theorem sub_left_cancel {a b c : G} (h : A.sub a b = A.sub a c) : b = c := by
  have h1 : A.neg b = A.neg c := A.add_left_cancel h
  calc b = A.neg (A.neg b) := (A.neg_neg b).symm
       _ = A.neg (A.neg c) := congrArg A.neg h1
       _ = c := A.neg_neg c

/--
  Theorem E (UNIVERSAL — FINITE AND INFINITE — Abelian 1-Orbit TI Impossibility for E23357):
  For ANY abelian group G (finite or infinite, arbitrary torsion!) and ANY f : G → G,
  if x ◇ y = x + f(y - x) satisfies Equation23357, then G is trivial (∀ x y : G, x = y)!
-/
theorem e23357_abelian_ti_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩; Equation23357 G) :
    ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩
  let B : G → G := fun u => A.sub (A.sub u (f u)) (f (A.neg (f u)))
  -- Step 1: Extract the exact reduced TI identity:
  --   ∀ u v, f (B u + f (f v - u)) = B u
  have hTI : ∀ u v : G, f (A.add (B u) (f (A.sub (f v) u))) = B u := by
    intro u v
    -- Apply E23357 at x = u, y = 0, z = v:
    --   0 ◇ u = f u
    --   (0 ◇ u) ◇ 0 = f u + f (-f u) = u - B u
    --   0 ◇ v = f v
    --   u ◇ (0 ◇ v) = u + f (f v - u)
    --   (u ◇ (0 ◇ v)) - ((0 ◇ u) ◇ 0) = B u + f (f v - u)
    have h0 := (h u A.zero v).symm
    have h0u : A.zero ◇ u = f u := by
      show A.add A.zero (f (A.sub u A.zero)) = f u
      rw [A.sub_zero, A.zero_add]
    have h0v : A.zero ◇ v = f v := by
      show A.add A.zero (f (A.sub v A.zero)) = f v
      rw [A.sub_zero, A.zero_add]
    have hq : (A.zero ◇ u) ◇ A.zero = A.add (f u) (f (A.neg (f u))) := by
      rw [h0u]
      show A.add (f u) (f (A.sub A.zero (f u))) = A.add (f u) (f (A.neg (f u)))
      rw [A.zero_sub]
    have hs : u ◇ (A.zero ◇ v) = A.add u (f (A.sub (f v) u)) := by
      rw [h0v]; rfl
    rw [hq, hs] at h0
    -- h0 : (f u + f (-f u)) + f ((u + f (f v - u)) - (f u + f (-f u))) = u
    change A.add (A.add (f u) (f (A.neg (f u))))
                 (f (A.sub (A.add u (f (A.sub (f v) u))) (A.add (f u) (f (A.neg (f u)))))) = u at h0
    have hdiff : A.sub (A.add u (f (A.sub (f v) u))) (A.add (f u) (f (A.neg (f u)))) =
                 A.add (B u) (f (A.sub (f v) u)) := by
      let w : G := f (A.sub (f v) u)
      change A.sub (A.add u w) (A.add (f u) (f (A.neg (f u)))) = A.add (B u) w
      unfold B sub
      rw [A.neg_add_distrib, A.add4_swap u w (A.neg (f u)) (A.neg (f (A.neg (f u)))),
          A.add_comm w (A.neg (f (A.neg (f u)))), ← A.add_assoc]
    rw [hdiff] at h0
    have hBu : A.add (A.add (f u) (f (A.neg (f u)))) (B u) = u := by
      unfold B
      rw [← A.sub_add_eq_sub_sub, A.add_comm, A.sub_add_cancel]
    exact A.add_left_cancel (h0.trans hBu.symm)

  -- Step 2: Master Shift-Slope Identity (M1):
  --   ∀ u v, f (f (f v - u)) = f (f v - u) - f (-B u)
  have hM1 : ∀ u v : G, f (f (A.sub (f v) u)) = A.sub (f (A.sub (f v) u)) (f (A.neg (B u))) := by
    intro u v
    let x : G := f (A.sub (f v) u)
    let y : G := A.add (B u) x
    have hfy : f y = B u := hTI u v
    have hBy : B y = A.sub x (f (A.neg (B u))) := by
      show A.sub (A.sub y (f y)) (f (A.neg (f y))) = A.sub x (f (A.neg (B u)))
      rw [hfy]
      have h1 : A.sub (A.add (B u) x) (B u) = x := A.add_sub_cancel_left (B u) x
      rw [h1]
    have hstep := hTI y (A.sub (f v) u)
    have hsub1 : A.sub (f (A.sub (f v) u)) y = A.neg (B u) := A.sub_add_sub_cancel x (B u)
    rw [hsub1, hBy, A.sub_add_cancel] at hstep
    exact hstep

  -- Step 3: Specialize at u = 0: let s := B 0, c := f (-s)
  let s : G := B A.zero
  let c : G := f (A.neg s)

  -- (C1): ∀ v, f (f (f v)) = f (f v) - c
  have hC1 : ∀ v : G, f (f (f v)) = A.sub (f (f v)) c := by
    intro v
    have h0 := hM1 A.zero v
    rw [A.sub_zero] at h0
    exact h0

  -- (C2): ∀ v, f (s + f (f v)) = s  and  B (s + f (f v)) = f (f v) - c
  have hC2f : ∀ v : G, f (A.add s (f (f v))) = s := by
    intro v
    have h0 := hTI A.zero v
    rw [A.sub_zero] at h0
    exact h0

  have hC2B : ∀ v : G, B (A.add s (f (f v))) = A.sub (f (f v)) c := by
    intro v
    show A.sub (A.sub (A.add s (f (f v))) (f (A.add s (f (f v))))) (f (A.neg (f (A.add s (f (f v)))))) = _
    rw [hC2f v, A.add_sub_cancel_left]

  -- (C3): ∀ v, f (c - f (f v)) = c - f c
  have hC3 : ∀ v : G, f (A.sub c (f (f v))) = A.sub c (f c) := by
    intro v
    have h0 := hM1 (A.add s (f (f v))) (f v)
    have hsub1 : A.sub (f (f v)) (A.add s (f (f v))) = A.neg s := A.sub_add_sub_cancel (f (f v)) s
    rw [hsub1, hC2B v] at h0
    rw [A.neg_sub (f (f v)) c] at h0
    change f c = A.sub c (f (A.sub c (f (f v)))) at h0
    have h1 : A.add (f c) (f (A.sub c (f (f v)))) = c := by
      rw [h0, A.sub_add_cancel]
    have h2 : A.add (f c) (A.sub c (f c)) = c := by
      rw [A.add_comm, A.sub_add_cancel]
    exact A.add_left_cancel (h1.trans h2.symm)

  -- (C4): ∀ v, B (f (f v)) = f c
  have hC4 : ∀ v : G, B (f (f v)) = f c := by
    intro v
    show A.sub (A.sub (f (f v)) (f (f (f v)))) (f (A.neg (f (f (f v))))) = f c
    rw [hC1 v, A.neg_sub, hC3 v]
    have h1 : A.sub (f (f v)) (A.sub (f (f v)) c) = c := by
      unfold sub
      rw [A.neg_add_distrib, A.neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]
    rw [h1]
    unfold sub
    rw [A.neg_add_distrib, A.neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]

  -- Step 4: Collapse c, f c, f 0, s ALL to zero!
  have hffc_eq : f (f c) = A.sub (f c) c := hC1 (A.neg s)
  have hfnfc : f (A.neg (f c)) = c := by
    have hBy : B (f (f c)) = f c := hC4 c
    have h0 := hM1 (f (f c)) c
    have hsub1 : A.sub (f c) (f (f c)) = c := by
      rw [hffc_eq]
      unfold sub
      rw [A.neg_add_distrib, A.neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]
    rw [hsub1, hBy] at h0
    -- h0 : f (f c) = f c - f (-f c)
    exact (A.sub_left_cancel (hffc_eq.symm.trans h0)).symm

  have hff0 : f (f A.zero) = A.sub (f A.zero) c := by
    have hBx : B (f c) = f c := hC4 (A.neg s)
    have h0 := hM1 (f c) c
    rw [A.sub_self, hBx, hfnfc] at h0
    exact h0

  have hBc : B c = A.neg (f c) := by
    show A.sub (A.sub c (f c)) (f (A.neg (f c))) = A.neg (f c)
    rw [hfnfc]
    unfold sub
    rw [A.add_assoc, A.add_comm (A.neg (f c)), ← A.add_assoc, A.add_neg, A.zero_add]

  have hffc_c : f (f c) = c := by
    have h0 := hM1 c (A.neg s)
    change f (f (A.sub c c)) = A.sub (f (A.sub c c)) (f (A.neg (B c))) at h0
    rw [A.sub_self, hBc, A.neg_neg] at h0
    exact (A.sub_left_cancel (hff0.symm.trans h0)).symm

  have hfc_zero : f c = A.zero := by
    have h0 := hC1 c
    rw [hffc_c] at h0
    -- h0 : f c = c - c = 0
    exact h0.trans (A.sub_self c)

  have hf0_eq_c : f A.zero = c := by
    calc f A.zero = f (f c) := by rw [hfc_zero]
         _ = c := hffc_c

  have hneg_c : A.neg c = c := by
    -- From hffc_c and hffc_eq: c = f c - c = 0 - c = -c!
    have h1 : c = A.sub A.zero c := by rw [← hfc_zero, ← hffc_eq, hffc_c]
    exact (h1.trans (A.zero_sub c)).symm

  have hs_eq_c : s = c := by
    show A.sub (A.sub A.zero (f A.zero)) (f (A.neg (f A.zero))) = c
    rw [hf0_eq_c, A.zero_sub, hneg_c, hfc_zero, A.sub_zero]

  have hc_zero : c = A.zero := by
    change f (A.neg s) = A.zero
    rw [hs_eq_c, hneg_c, hfc_zero]

  have hs_zero : s = A.zero := hs_eq_c.trans hc_zero
  have hf0_zero : f A.zero = A.zero := hf0_eq_c.trans hc_zero

  -- Step 5: ∀ v, f (f v) = 0
  have hff_zero : ∀ v : G, f (f v) = A.zero := by
    intro v
    have h1 : f (f (f v)) = f (f v) := by
      have h0 := hC1 v; rw [hc_zero, A.sub_zero] at h0; exact h0
    have h2 : f (f (f v)) = A.zero := by
      have h0 := hC2f v; rw [hs_zero, A.zero_add] at h0; exact h0
    exact h1.symm.trans h2

  -- Step 6: ∀ u v, f (f v - u) = f (-B u)  and  f (-f v) = 0
  have hshift : ∀ u v : G, f (A.sub (f v) u) = f (A.neg (B u)) := by
    intro u v
    have h0 := hM1 u v
    rw [hff_zero (A.sub (f v) u)] at h0
    -- 0 = f(fv-u) - f(-B u)
    have h1 : A.add (A.zero) (f (A.neg (B u))) = f (A.sub (f v) u) := by
      rw [h0, A.sub_add_cancel]
    rw [A.zero_add] at h1
    exact h1.symm

  have hneg_eq : ∀ u : G, f (A.neg u) = f (A.neg (B u)) := by
    intro u
    have h0 := hshift u A.zero
    rw [hf0_zero, A.zero_sub] at h0
    exact h0

  have hfnf_zero : ∀ v : G, f (A.neg (f v)) = A.zero := by
    intro v
    have h1 : f A.zero = f (A.neg (B (f v))) := by
      have h0 := hshift (f v) v
      rw [A.sub_self] at h0
      exact h0
    exact (hneg_eq (f v)).trans (h1.symm.trans hf0_zero)

  -- Step 7: ∀ u, f (-B u) = 0 (since B u ∈ Im f), hence f ≡ 0, hence u = 0!
  have hB_in_im : ∀ u : G, ∃ w : G, f w = B u := fun u =>
    ⟨A.add (B u) (f (A.sub (f A.zero) u)), hTI u A.zero⟩

  have hf_zero : ∀ x : G, f x = A.zero := by
    intro x
    have h1 : f x = f (A.neg (A.neg x)) := by rw [A.neg_neg]
    rw [h1, hneg_eq (A.neg x)]
    rcases hB_in_im (A.neg x) with ⟨w, hw⟩
    rw [← hw]
    exact hfnf_zero w

  have h_all_zero : ∀ u : G, u = A.zero := by
    intro u
    have hBu : B u = u := by
      show A.sub (A.sub u (f u)) (f (A.neg (f u))) = u
      rw [hf_zero u, hf_zero (A.neg A.zero), A.sub_zero, A.sub_zero]
    rcases hB_in_im u with ⟨w, hw⟩
    calc u = B u := hBu.symm
         _ = f w := hw.symm
         _ = A.zero := hf_zero w

  intro x y
  exact (h_all_zero x).trans (h_all_zero y).symm

/-- Form 2 for E23357: x ◇ y = y + f(x - y) reduces to Form 1 via f̃(d) = d + f(-d)! -/
theorem e23357_abelian_ti_form2_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add y (f (A.sub x y))⟩; Equation23357 G) :
    ∀ x y : G, x = y := by
  let f' : G → G := fun d => A.add d (f (A.neg d))
  have hop : ∀ x y : G, A.add x (f' (A.sub y x)) = A.add y (f (A.sub x y)) := by
    intro x y
    show A.add x (A.add (A.sub y x) (f (A.neg (A.sub y x)))) = A.add y (f (A.sub x y))
    rw [← A.add_assoc, A.add_comm x (A.sub y x), A.sub_add_cancel, A.neg_sub]
  have h' : letI : Magma G := ⟨fun x y => A.add x (f' (A.sub y x))⟩; Equation23357 G := by
    intro x y z
    change x = _
    simpa [hop] using h x y z
  exact A.e23357_abelian_ti_trivial f' h'

/-- Exact duals of Theorem E for Equation23653 (BOTH Form 1 and Form 2, FINITE AND INFINITE)! -/
theorem e23653_abelian_ti_form1_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩; Equation23653 G) :
    ∀ x y : G, x = y := by
  have h' : letI : Magma G := ⟨fun x y => A.add y (f (A.sub x y))⟩; Equation23357 G :=
    fun x y z => h x z y
  exact A.e23357_abelian_ti_form2_trivial f h'

theorem e23653_abelian_ti_form2_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add y (f (A.sub x y))⟩; Equation23653 G) :
    ∀ x y : G, x = y := by
  have h' : letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩; Equation23357 G :=
    fun x y z => h x z y
  exact A.e23357_abelian_ti_trivial f h'

end AbGroup

end AbelianTI

/-! ### 7. Theorem F: Universal Non-Abelian 1-Orbit `1 ∉ Im(f)` Exclusion -/

section NonAbelian1Orbit

/-- An arbitrary (possibly NON-ABELIAN, possibly INFINITE!) group. -/
structure Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

/--
  Theorem F (UNIVERSAL Non-Abelian 1-Orbit `1 ∉ Im(f)` Exclusion, ZERO AXIOMS!):
  For ANY group G (non-abelian or infinite!) and ANY f : G → G, if x ◇ y = x · f(x⁻¹ · y)
  satisfies Equation23357 and ∃ w, f w = 1, then G is trivial (∀ x y : G, x = y)!
-/
theorem Grp.e23357_1orbit_one_in_im_trivial {G : Type u} (Gr : Grp G) (f : G → G)
    (h : letI : Magma G := ⟨fun x y => Gr.mul x (f (Gr.mul (Gr.inv x) y))⟩; Equation23357 G)
    {w : G} (hw : f w = Gr.one) : ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => Gr.mul x (f (Gr.mul (Gr.inv x) y))⟩
  have h1inv : Gr.inv Gr.one = Gr.one := by
    calc Gr.inv Gr.one = Gr.mul (Gr.inv Gr.one) Gr.one := (Gr.mul_one _).symm
         _ = Gr.one := Gr.inv_mul Gr.one
  have h1w : Gr.one ◇ w = Gr.one := by
    show Gr.mul Gr.one (f (Gr.mul (Gr.inv Gr.one) w)) = Gr.one
    rw [h1inv, Gr.one_mul, Gr.one_mul, hw]
  have h11 : Gr.one ◇ Gr.one = Gr.one := e23357_right_fixed_idempotent h h1w
  have hf1 : f Gr.one = Gr.one := by
    change Gr.mul Gr.one (f (Gr.mul (Gr.inv Gr.one) Gr.one)) = Gr.one at h11
    rw [h1inv, Gr.one_mul, Gr.one_mul] at h11
    exact h11
  have hidem : ∀ x : G, x ◇ x = x := by
    intro x
    show Gr.mul x (f (Gr.mul (Gr.inv x) x)) = x
    rw [Gr.inv_mul, hf1, Gr.mul_one]
  exact e23357_all_idempotent_trivial h hidem

end NonAbelian1Orbit

/-! ### 8. Theorem G & Theorem H: Universal 2-Orbit (`{e} ∪ X`) & 3-Orbit (`{e} ∪ X₁ ∪ X₂`)
    Fixed-Point Automorphism Impossibility (FINITE AND INFINITE, ZERO AXIOMS!) -/

section OrbitExclusions

variable {G : Type u} [Magma G]

/--
  Theorem G (UNIVERSAL `{e} ∪ X` 2-Orbit Fixed-Point Impossibility — ZERO AXIOMS!):
  If an E23357 magma has [DecidableEq G] and a family of automorphisms fixing e with no other
  common fixed point and acting transitively on G \ {e} (covering ALL C_{1,m}, ALL 1 + G for
  ANY group G, and ALL F_q under F_q^*, finite OR infinite!), then Equation2 G!
-/
theorem e23357_two_orbit_fixed_point_trivial [DecidableEq G] (h : Equation23357 G) (e : G)
    (hfix : ∀ x : G, x ≠ e → ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x ≠ x)
    (htrans : ∀ x y : G, x ≠ e → y ≠ e →
      ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y) :
    Equation2 G := by
  have hee : e ◇ e = e := by
    by_cases hne : e ◇ e = e
    · exact hne
    · rcases hfix (e ◇ e) hne with ⟨σ, hσ, hσe, hmov⟩
      exact False.elim (hmov (by rw [hσ, hσe]))
  intro x y
  by_cases hx : x = e
  · by_cases hy : y = e
    · exact hx.trans hy.symm
    · exfalso
      -- Now y ≠ e, so G \ {e} is nonempty! Inspect e ◇ y:
      by_cases hey : e ◇ y = e
      · have hrow : ∀ z : G, e ◇ z = e := by
          intro z
          by_cases hz : z = e
          · rw [hz]; exact hee
          · rcases htrans y z hy hz with ⟨σ, hσ, hσe, hσy⟩
            calc e ◇ z = σ e ◇ σ y := by rw [hσe, hσy]
                 _ = σ (e ◇ y) := (hσ e y).symm
                 _ = σ e := by rw [hey]
                 _ = e := hσe
        exact hy (e23357_const_row_trivial h hrow y e)
      · have hsurj : ∀ z : G, ∃ w : G, e ◇ w = z := by
          intro z
          by_cases hz : z = e
          · exact ⟨e, hee.trans hz.symm⟩
          · rcases htrans (e ◇ y) z hey hz with ⟨σ, hσ, hσe, hσey⟩
            exact ⟨σ y, by rw [← hσe, ← hσ, hσey]⟩
        exact hy (e23357_surj_row_trivial h hsurj y e)
  · exfalso
    by_cases hex : e ◇ x = e
    · have hrow : ∀ z : G, e ◇ z = e := by
        intro z
        by_cases hz : z = e
        · rw [hz]; exact hee
        · rcases htrans x z hx hz with ⟨σ, hσ, hσe, hσx⟩
          calc e ◇ z = σ e ◇ σ x := by rw [hσe, hσx]
               _ = σ (e ◇ x) := (hσ e x).symm
               _ = σ e := by rw [hex]
               _ = e := hσe
      exact hx (e23357_const_row_trivial h hrow x e)
    · have hsurj : ∀ z : G, ∃ w : G, e ◇ w = z := by
        intro z
        by_cases hz : z = e
        · exact ⟨e, hee.trans hz.symm⟩
        · rcases htrans (e ◇ x) z hex hz with ⟨σ, hσ, hσe, hσex⟩
          exact ⟨σ x, by rw [← hσe, ← hσ, hσex]⟩
      exact hx (e23357_surj_row_trivial h hsurj x e)

/--
  Theorem H (UNIVERSAL `{e} ∪ X₁ ∪ X₂` 3-Orbit Fixed-Point Impossibility — ZERO AXIOMS!):
  If an E23357 magma splits into a fixed point e and two disjoint orbits X₁, X₂ (each preserved
  and acted upon transitively by automorphisms fixing e — covering ALL C_{1,m,m}, ALL C_{1,k,m},
  ALL 1 + 2×G for ANY group G, and ALL F_q = {0} ∪ QR ∪ QNR for EVERY odd prime power q,
  finite OR infinite!), then X₁ and X₂ cannot both be nonempty!
-/
theorem e23357_three_orbit_fixed_point_impossible (h : Equation23357 G) (e : G)
    (X₁ X₂ : G → Prop)
    (hpart : ∀ x : G, x = e ∨ X₁ x ∨ X₂ x)
    (he₁ : ¬ X₁ e) (he₂ : ¬ X₂ e) (hdisj : ∀ x : G, ¬ (X₁ x ∧ X₂ x))
    (hee : e ◇ e = e)
    (hpres₁ : ∀ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) → σ e = e →
        ∀ x, X₁ x → X₁ (σ x))
    (hpres₂ : ∀ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) → σ e = e →
        ∀ x, X₂ x → X₂ (σ x))
    (htrans₁ : ∀ x y : G, X₁ x → X₁ y →
        ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y)
    (htrans₂ : ∀ x y : G, X₂ x → X₂ y →
        ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y)
    {x₁ x₂ : G} (hx₁ : X₁ x₁) (hx₂ : X₂ x₂) : False := by
  -- Helper: if e ◇ a = e for some a in Xᵢ, then e ◇ x = e for all x in Xᵢ.
  have kill_orbit : ∀ (P Q : G → Prop)
      (hp : ∀ x, x = e ∨ P x ∨ Q x)
      (hpe : ¬ P e) (hqe : ¬ Q e) (hd : ∀ x, ¬ (P x ∧ Q x))
      (hprP : ∀ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) → σ e = e → ∀ x, P x → P (σ x))
      (hprQ : ∀ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) → σ e = e → ∀ x, Q x → Q (σ x))
      (htrP : ∀ x y, P x → P y → ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y)
      (htrQ : ∀ x y, Q x → Q y → ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y)
      {a₀ b₀ : G} (ha₀ : P a₀) (hb₀ : Q b₀)
      (heP : ∀ x, P x → e ◇ x = e) (heQ : ∀ x, Q x → P (e ◇ x)), False := by
    intro P Q hp hpe hqe hd hprP hprQ htrP htrQ a₀ b₀ ha₀ hb₀ heP heQ
    -- Take w := a₀ ◇ e. By idempotent generator: w ◇ w = w and e ◇ w = a₀ ∈ P!
    let w : G := a₀ ◇ e
    have hgen := e23357_idempotent_of_left_fixed_e h hee (heP a₀ ha₀)
    have hww : w ◇ w = w := hgen.1
    have hew : e ◇ w = a₀ := hgen.2.1
    have hwwe : w ◇ (w ◇ e) = w := by
      have h0 := hgen.2.2 e; rw [hee] at h0; exact h0
    -- w must lie in Q (since e ◇ e = e ∉ P and e ◇ P = {e} ∉ P, while e ◇ w = a₀ ∈ P)!
    have hwQ : Q w := by
      rcases hp w with hwe | hwP | hwQ'
      · rw [hwe, hee] at hew; exact False.elim (hpe (hew ▸ ha₀))
      · rw [heP w hwP] at hew; exact False.elim (hpe (hew ▸ ha₀))
      · exact hwQ'
    -- Therefore EVERY element of Q is idempotent!
    have hQ_idem : ∀ q : G, Q q → q ◇ q = q := by
      intro q hq
      rcases htrQ w q hwQ hq with ⟨σ, hσ, _, hσw⟩
      calc q ◇ q = σ w ◇ σ w := by rw [hσw]
           _ = σ (w ◇ w) := (hσ w w).symm
           _ = σ w := by rw [hww]
           _ = q := hσw
    -- Now inspect v := w ◇ e!
    let v : G := w ◇ e
    have hvP : P v := by
      rcases hp v with hve | hvP' | hvQ
      · have hwe : w = e := e23357_idempotent_right_cancel_at_e h hee hve
        exact False.elim (hqe (hwe ▸ hwQ))
      · exact hvP'
      · have hvv : v ◇ v = v := hQ_idem v hvQ
        have hwv : w = v := e23357_idempotent_no_right_fixed h hvv hwwe
        have hwe : w = e := e23357_idempotent_no_right_fixed h hee hwv.symm
        exact False.elim (hqe (hwe ▸ hwQ))
    -- Since v ∈ P, e ◇ v = e! Apply Double-e Idempotent Collapse!
    have hev : e ◇ v = e := heP v hvP
    have hae : a₀ = e := e23357_idem_double_e_collapse h hee hev
    exact hpe (hae ▸ ha₀)
  -- Now classify e ◇ x₁ and e ◇ x₂!
  have hno_self : ∀ (P : G → Prop)
      (hpr : ∀ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) → σ e = e → ∀ x, P x → P (σ x))
      (htr : ∀ x y, P x → P y → ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x = y)
      (hpe : ¬ P e) {a : G} (ha : P a), ¬ P (e ◇ a) := by
    intro P hpr htr hpe a ha hea
    have hP_closed : ∀ x, P x → P (e ◇ x) := by
      intro x hx
      rcases htr a x ha hx with ⟨σ, hσ, hσe, hσa⟩
      have h1 : e ◇ x = σ (e ◇ a) := by rw [hσ, hσe, hσa]
      rw [h1]; exact hpr σ hσ hσe (e ◇ a) hea
    have h3 : P (e ◇ (e ◇ (e ◇ a))) := hP_closed _ (hP_closed _ hea)
    rw [e23357_idempotent_cube h hee a] at h3
    exact hpe h3
  have hno_swap : ∀ {a : G} (ha : X₁ a) {b : G} (hb : X₂ b),
      X₂ (e ◇ a) → X₁ (e ◇ b) → False := by
    intro a ha b hb hea heb
    -- Then R(e) contains e, X₂, and X₁ = ALL of G (surjective row e)!!
    have hsurj : ∀ z : G, ∃ w : G, e ◇ w = z := by
      intro z
      rcases hpart z with hze | hz₁ | hz₂
      · exact ⟨e, hee.trans hze.symm⟩
      · rcases htrans₁ (e ◇ b) z heb hz₁ with ⟨σ, hσ, hσe, hσeb⟩
        exact ⟨σ b, by rw [← hσe, ← hσ, hσeb]⟩
      · rcases htrans₂ (e ◇ a) z hea hz₂ with ⟨σ, hσ, hσe, hσea⟩
        exact ⟨σ a, by rw [← hσe, ← hσ, hσea]⟩
    have heq : a = e := e23357_surj_row_trivial h hsurj a e
    exact he₁ (heq ▸ ha)
  have hno_both_e : e ◇ x₁ = e → e ◇ x₂ = e → False := by
    intro h1 h2
    have hrow : ∀ z : G, e ◇ z = e := by
      intro z
      rcases hpart z with hze | hz₁ | hz₂
      · rw [hze]; exact hee
      · rcases htrans₁ x₁ z hx₁ hz₁ with ⟨σ, hσ, hσe, hσx⟩
        calc e ◇ z = σ (e ◇ x₁) := by rw [hσ, hσe, hσx]
             _ = e := by rw [h1, hσe]
      · rcases htrans₂ x₂ z hx₂ hz₂ with ⟨σ, hσ, hσe, hσx⟩
        calc e ◇ z = σ (e ◇ x₂) := by rw [hσ, hσe, hσx]
             _ = e := by rw [h2, hσe]
    exact he₁ ((e23357_const_row_trivial h hrow x₁ e) ▸ hx₁)
  rcases hpart (e ◇ x₁) with h1e | h11 | h12
  · rcases hpart (e ◇ x₂) with h2e | h21 | h22
    · exact hno_both_e h1e h2e
    · -- e ◇ X₁ = {e} and e ◇ X₂ ⊆ X₁!
      have he1 : ∀ x, X₁ x → e ◇ x = e := by
        intro x hx
        rcases htrans₁ x₁ x hx₁ hx with ⟨σ, hσ, hσe, hσx⟩
        calc e ◇ x = σ (e ◇ x₁) := by rw [hσ, hσe, hσx]
             _ = e := by rw [h1e, hσe]
      have he2 : ∀ x, X₂ x → X₁ (e ◇ x) := by
        intro x hx
        rcases htrans₂ x₂ x hx₂ hx with ⟨σ, hσ, hσe, hσx⟩
        have heq : e ◇ x = σ (e ◇ x₂) := by rw [hσ, hσe, hσx]
        rw [heq]; exact hpres₁ σ hσ hσe (e ◇ x₂) h21
      exact kill_orbit X₁ X₂ hpart he₁ he₂ hdisj hpres₁ hpres₂ htrans₁ htrans₂ hx₁ hx₂ he1 he2
    · exact hno_self X₂ hpres₂ htrans₂ he₂ hx₂ h22
  · exact hno_self X₁ hpres₁ htrans₁ he₁ hx₁ h11
  · rcases hpart (e ◇ x₂) with h2e | h21 | h22
    · -- Symmetric: e ◇ X₂ = {e} and e ◇ X₁ ⊆ X₂!
      have he2 : ∀ x, X₂ x → e ◇ x = e := by
        intro x hx
        rcases htrans₂ x₂ x hx₂ hx with ⟨σ, hσ, hσe, hσx⟩
        calc e ◇ x = σ (e ◇ x₂) := by rw [hσ, hσe, hσx]
             _ = e := by rw [h2e, hσe]
      have he1 : ∀ x, X₁ x → X₂ (e ◇ x) := by
        intro x hx
        rcases htrans₁ x₁ x hx₁ hx with ⟨σ, hσ, hσe, hσx⟩
        have heq : e ◇ x = σ (e ◇ x₁) := by rw [hσ, hσe, hσx]
        rw [heq]; exact hpres₂ σ hσ hσe (e ◇ x₁) h12
      exact kill_orbit X₂ X₁
        (fun x => by rcases hpart x with hxe | h1 | h2; exact Or.inl hxe; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2))
        he₂ he₁ (fun x ⟨h2, h1⟩ => hdisj x ⟨h1, h2⟩)
        hpres₂ hpres₁ htrans₂ htrans₁ hx₂ hx₁ he2 he1
    · exact hno_swap hx₁ hx₂ h12 h21
    · exact hno_self X₂ hpres₂ htrans₂ he₂ hx₂ h22

end OrbitExclusions

/-! ### 9. Theorem I–O: Universal Idempotent, Left/Right-Fixed, Column-Injectivity,
    Fixed-Point-Action, Constant-Square, `|S|=1`, Associative, Symmetric-Sandwich,
    and Mixed-Cyclic-Orbit Impossibility (FINITE AND INFINITE, ZERO AXIOMS!) -/

section UniversalCollapse

variable {G : Type u} [Magma G]

/-- Master identity (f12): `((q(y, x) ◇ w) ◇ q(y, x)) ◇ (w ◇ x) = w` for all `x, y, w`. -/
theorem e23357_q_step (h : Equation23357 G) (x y w : G) :
    (((((y ◇ x) ◇ y) ◇ w) ◇ ((y ◇ x) ◇ y)) ◇ (w ◇ x)) = w := by
  have h1 := (h w ((y ◇ x) ◇ y) (x ◇ (y ◇ x))).symm
  have h2 : ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ x)) = x := (h x y x).symm
  rw [h2] at h1
  exact h1

/-- Master self-sandwich identity (f13): `(y ◇ x) ◇ y = ((x ◇ ((y ◇ x) ◇ y)) ◇ x) ◇ x`. -/
theorem e23357_q_self_sandwich (h : Equation23357 G) (x y : G) :
    (y ◇ x) ◇ y = ((x ◇ ((y ◇ x) ◇ y)) ◇ x) ◇ x := by
  have h1 := h ((y ◇ x) ◇ y) x (y ◇ x)
  have h2 : ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ x)) = x := (h x y x).symm
  rw [h2] at h1
  exact h1

/-- Master deep self-sandwich identity (f1646):
    `q(y, x) = (((x ◇ q(y, x)) ◇ q(y, x)) ◇ (x ◇ q(y, x))) ◇ x`. -/
theorem e23357_q_deep_sandwich (h : Equation23357 G) (x y : G) :
    (y ◇ x) ◇ y =
      (((x ◇ ((y ◇ x) ◇ y)) ◇ ((y ◇ x) ◇ y)) ◇ (x ◇ ((y ◇ x) ◇ y))) ◇ x := by
  let q := (y ◇ x) ◇ y
  let s := x ◇ (y ◇ x)
  have hqs : q ◇ s = x := (h x y x).symm
  have h1 := e23357_q_step h s q q
  show q = (((x ◇ q) ◇ q) ◇ (x ◇ q)) ◇ x
  rw [hqs] at h1
  exact h1.symm

/--
  Theorem I (UNIVERSAL IDEMPOTENT IMPOSSIBILITY — FINITE AND INFINITE, ZERO AXIOMS!):
  If an E23357 magma contains EVEN A SINGLE idempotent `e ◇ e = e`, then `Equation2 G`!
-/
theorem e23357_idempotent_trivial (h : Equation23357 G) {e : G} (he : e ◇ e = e) :
    Equation2 G := by
  have hf11 : ∀ x : G, ((e ◇ x) ◇ e) ◇ (x ◇ e) = x := by
    intro x; have h0 := (h x e e).symm; rw [he] at h0; exact h0
  have hf87 : ∀ x : G, x ◇ e = (x ◇ ((e ◇ x) ◇ e)) ◇ ((x ◇ e) ◇ x) := by
    intro x
    have h0 := e23357_q_step h x e (x ◇ e)
    rw [hf11 x] at h0
    exact h0.symm
  have hf174 : ∀ x : G, (((x ◇ e) ◇ x) ◇ e) ◇ ((x ◇ e) ◇ x) = e := by
    intro x
    have hf99 : (((((x ◇ e) ◇ x) ◇ e) ◇ ((x ◇ e) ◇ x)) ◇ e) = e := by
      have h0 := e23357_q_step h e x e; rw [he] at h0; exact h0
    exact e23357_idempotent_right_cancel_at_e h he hf99
  have hf202 : ∀ x : G,
      ((x ◇ e) ◇ x) ◇ e = (((x ◇ e) ◇ x) ◇ ((e ◇ ((x ◇ e) ◇ x)) ◇ e)) ◇ e := by
    intro x
    have h0 := hf87 ((x ◇ e) ◇ x)
    rw [hf174 x] at h0
    exact h0
  have hf888 : ∀ x : G,
      (x ◇ e) ◇ x = (e ◇ (((x ◇ e) ◇ x) ◇ e)) ◇ (((x ◇ e) ◇ x) ◇ e) := by
    intro x
    let q := (x ◇ e) ◇ x
    have h0 := h q (q ◇ e) q
    have hqe : (q ◇ e) ◇ q = e := hf174 x
    rw [hqe] at h0
    exact h0
  -- Key distilled step: q(x) ◇ r(x) = q(x) where q(x) = (x◇e)◇x and r(x) = (e◇q(x))◇e!
  have hf1115 : ∀ x : G,
      (x ◇ e) ◇ x = ((x ◇ e) ◇ x) ◇ ((e ◇ ((x ◇ e) ◇ x)) ◇ e) := by
    intro x
    let q := (x ◇ e) ◇ x
    let r := (e ◇ q) ◇ e
    have hre : r ◇ e = q := (e23357_q_self_sandwich h e x).symm
    have h1 := hf888 r
    rw [hre] at h1
    -- h1 : q ◇ r = (e ◇ ((q ◇ r) ◇ e)) ◇ ((q ◇ r) ◇ e)
    rw [← hf202 x] at h1
    -- h1 : q ◇ r = (e ◇ (q ◇ e)) ◇ (q ◇ e)
    exact (hf888 x).trans h1.symm
  -- Instant collapse to q(x) = e for all x via right_fixed_idempotent + f13 + no_right_fixed!
  have hf2214 : ∀ x : G, (x ◇ e) ◇ x = e := by
    intro x
    let q := (x ◇ e) ◇ x
    let r := (e ◇ q) ◇ e
    have hqr : q ◇ r = q := (hf1115 x).symm
    have hqq : q ◇ q = q := e23357_right_fixed_idempotent h hqr
    have hr_eq_q : r = q := by
      have h0 := e23357_q_self_sandwich h q e
      change r = ((q ◇ r) ◇ q) ◇ q at h0
      rw [hqr, hqq, hqq] at h0
      exact h0
    have hqe : q ◇ e = q := by
      have h0 := (e23357_q_self_sandwich h e x).symm
      change r ◇ e = q at h0
      rw [hr_eq_q] at h0
      exact h0
    exact e23357_idempotent_no_right_fixed h he hqe
  -- From ∀ x, (x ◇ e) ◇ x = e, deduce ∀ w, e ◇ (e ◇ w) = e, then ∀ x, e ◇ x = e!
  have hf2292 : ∀ w : G, e ◇ (e ◇ w) = e := by
    intro w
    have hw : ((e ◇ w) ◇ e) ◇ (w ◇ e) = w := hf11 w
    have h0 := (h e ((e ◇ w) ◇ e) (w ◇ e)).symm
    rw [hf2214 ((e ◇ w) ◇ e), hw] at h0
    exact h0
  have hf2366 : ∀ x : G, e ◇ ((e ◇ x) ◇ e) = e ◇ x := by
    intro x
    exact (e23357_idempotent_of_left_fixed_e h he (hf2292 x)).2.1
  have hf2464 : ∀ x : G, ((e ◇ x) ◇ e) ◇ e = (e ◇ x) ◇ e := by
    intro x
    have h0 := hf87 (e ◇ x)
    rw [hf2292 x, he, hf2214 (e ◇ x)] at h0
    exact h0.symm
  have hf3152 : ∀ x : G, (e ◇ x) ◇ e = e := fun x =>
    e23357_idempotent_no_right_fixed h he (hf2464 x)
  have hf3174 : ∀ x : G, e ◇ x = e := by
    intro x
    calc e ◇ x = e ◇ ((e ◇ x) ◇ e) := (hf2366 x).symm
         _ = e ◇ e := by rw [hf3152 x]
         _ = e := he
  exact e23357_const_row_trivial h hf3174

/-- Exact dual of Theorem I for Equation23653! -/
theorem e23653_idempotent_trivial (h : Equation23653 G) {e : G} (he : e ◇ e = e) :
    Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hde : (⟨e⟩ : Dual G) ◇ ⟨e⟩ = ⟨e⟩ := congrArg Dual.mk he
  intro x y
  exact congrArg Dual.val (e23357_idempotent_trivial hd hde ⟨x⟩ ⟨y⟩)

/-- Theorem I (Corollary): No right-fixed element (`a ◇ b = a → Equation2 G`). -/
theorem e23357_right_fixed_trivial (h : Equation23357 G) {a b : G} (hab : a ◇ b = a) :
    Equation2 G :=
  e23357_idempotent_trivial h (e23357_right_fixed_idempotent h hab)

/--
  Theorem J (UNIVERSAL LEFT-FIXED IMPOSSIBILITY — FINITE AND INFINITE, ZERO AXIOMS!):
  If `a ◇ b = b` for ANY `a, b` in an E23357 magma, then `e := a ◇ ((b ◇ a) ◇ b)` is
  idempotent (`e ◇ e = e`), hence `Equation2 G`!
-/
theorem e23357_left_fixed_trivial (h : Equation23357 G) {a b : G} (hab : a ◇ b = b) :
    Equation2 G := by
  have hf9 : ∀ z : G, (b ◇ a) ◇ (b ◇ (a ◇ z)) = b := by
    intro z; have h0 := (h b a z).symm; rw [hab] at h0; exact h0
  have hf11 : ∀ x : G, ((a ◇ x) ◇ a) ◇ (x ◇ b) = x := by
    intro x; have h0 := (h x a b).symm; rw [hab] at h0; exact h0
  have hf22 : ((a ◇ a) ◇ a) ◇ b = a := by
    have h0 := hf11 a; rw [hab] at h0; exact h0
  have hf67 : (a ◇ ((a ◇ a) ◇ a)) ◇ (b ◇ a) = b := by
    have h0 := e23357_q_step h a a b; rw [hf22] at h0; exact h0
  have hf79 : ∀ w : G,
      (((a ◇ ((a ◇ a) ◇ a)) ◇ w) ◇ (a ◇ ((a ◇ a) ◇ a))) ◇ (w ◇ b) = w := by
    intro w
    have h0 := (h w (a ◇ ((a ◇ a) ◇ a)) (b ◇ a)).symm
    rw [hf67] at h0
    exact h0
  have hf443 : (b ◇ (a ◇ ((a ◇ a) ◇ a))) ◇ ((b ◇ a) ◇ b) = b ◇ a := by
    have h0 := hf79 (b ◇ a); rw [hf67] at h0; exact h0
  have hf478 : ∀ w : G, ((b ◇ w) ◇ b) ◇ (w ◇ ((b ◇ a) ◇ b)) = w := by
    intro w
    let u := b ◇ (a ◇ ((a ◇ a) ◇ a))
    have h0 := e23357_q_step h ((b ◇ a) ◇ b) u w
    have hu1 : u ◇ ((b ◇ a) ◇ b) = b ◇ a := hf443
    have hu2 : (b ◇ a) ◇ u = b := hf9 ((a ◇ a) ◇ a)
    rw [hu1, hu2] at h0
    exact h0
  let e := a ◇ ((b ◇ a) ◇ b)
  have hf493_a : ∀ v : G, ((e ◇ v) ◇ e) ◇ (v ◇ e) = v := by
    intro v
    have h0 := e23357_q_step h e ((b ◇ a) ◇ b) v
    have hae : ((b ◇ a) ◇ b) ◇ e = a := hf478 a
    rw [hae] at h0
    exact h0
  have hstep : ((e ◇ e) ◇ e) ◇ (e ◇ e) = e := hf493_a e
  have he_idem : e ◇ e = e := by
    have h0 := e23357_q_deep_sandwich h e (e ◇ e)
    rw [hstep, hstep] at h0
    exact h0.symm
  exact e23357_idempotent_trivial h he_idem

/-- Exact duals of Theorems I/J for Equation23653: neither `a ◇ b = a` nor `a ◇ b = b`! -/
theorem e23653_left_fixed_trivial (h : Equation23653 G) {a b : G} (hab : a ◇ b = b) :
    Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hdab : (⟨b⟩ : Dual G) ◇ ⟨a⟩ = ⟨b⟩ := congrArg Dual.mk hab
  intro x y
  exact congrArg Dual.val (e23357_right_fixed_trivial hd hdab ⟨x⟩ ⟨y⟩)

theorem e23653_right_fixed_trivial (h : Equation23653 G) {a b : G} (hab : a ◇ b = a) :
    Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hdab : (⟨b⟩ : Dual G) ◇ ⟨a⟩ = ⟨a⟩ := congrArg Dual.mk hab
  intro x y
  exact congrArg Dual.val (e23357_left_fixed_trivial hd hdab ⟨x⟩ ⟨y⟩)

/-- Sandwich exclusion corollaries: `(y ◇ x) ◇ y = x` or `(y ◇ x) ◇ y = y` forces `Equation2 G`! -/
theorem e23357_q_eq_x_trivial (h : Equation23357 G) {x y : G} (hq : (y ◇ x) ◇ y = x) :
    Equation2 G := by
  have h0 := (h x y x).symm
  rw [hq] at h0
  exact e23357_right_fixed_trivial h h0

theorem e23357_q_eq_y_trivial (h : Equation23357 G) {x y : G} (hq : (y ◇ x) ◇ y = y) :
    Equation2 G :=
  e23357_left_fixed_trivial h hq

/--
  Theorem J2 (DISJOINTNESS OF `R(y)` AND `Q_y` — 2 LINES, ZERO AXIOMS!):
  In any E23357 magma, `x ◇ (y ◇ z) = x ◇ ((y ◇ x) ◇ y) → Equation2 G`,
  and consequently `(y ◇ x) ◇ y = y ◇ z → Equation2 G` (so `R(y) ∩ Q_y = ∅`)!
  Combined with `y ∉ R(y)` (Theorem I) and `y ∉ Q_y` (Theorem J), `{y}`, `R(y)`, and `Q_y`
  are pairwise disjoint subsets of `G`, forcing `|R(y)| + |Q_y| ≤ n - 1` and
  `n ≤ r_max · (n - 1 - r_max)` in any finite magma of order `n` (ruling out `n = 2, 3, 4, 5`
  immediately by pigeonhole!).
-/
theorem e23357_x_q_ne_S_trivial (h : Equation23357 G) {x y z : G}
    (heq : x ◇ (y ◇ z) = x ◇ ((y ◇ x) ◇ y)) : Equation2 G := by
  let q := (y ◇ x) ◇ y
  let s := x ◇ (y ◇ z)
  have hqs : q ◇ s = x := (h x y z).symm
  have hqq : (q ◇ s) ◇ q = s := by rw [hqs]; exact heq.symm
  exact e23357_q_eq_x_trivial h hqq

theorem e23357_q_notin_row_trivial (h : Equation23357 G) {x y z : G}
    (heq : (y ◇ x) ◇ y = y ◇ z) : Equation2 G :=
  e23357_x_q_ne_S_trivial h (congrArg (x ◇ ·) heq.symm)

/-- Corollary f29: `x ◇ q(y, x) = q(y, x) ◇ z → Equation2 G` (i.e., `x ◇ q(y, x) ∉ R(q(y, x))`). -/
theorem e23357_xq_notin_Rq_trivial (h : Equation23357 G) {x y z : G}
    (heq : x ◇ ((y ◇ x) ◇ y) = ((y ◇ x) ◇ y) ◇ z) : Equation2 G := by
  let q := (y ◇ x) ◇ y
  let s := x ◇ (y ◇ x)
  have hqs : q ◇ s = x := (h x y x).symm
  have h1 : (q ◇ s) ◇ q = q ◇ z := by rw [hqs]; exact heq
  exact e23357_q_notin_row_trivial h h1

/-- Corollary f30: `((q(y, x) ◇ w) ◇ q(y, x)) = x → Equation2 G`. -/
theorem e23357_q_q_ne_x_trivial (h : Equation23357 G) {x y w : G}
    (heq : (((y ◇ x) ◇ y) ◇ w) ◇ ((y ◇ x) ◇ y) = x) : Equation2 G := by
  have hqs : ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ x)) = x := (h x y x).symm
  exact e23357_q_notin_row_trivial h (heq.trans hqs.symm)

/--
  Theorem J5 (UNIVERSAL SANDWICH-SET SIZE `|Q_u| ≥ 3` — ZERO AXIOMS!):
  No nontrivial E23357 magma (finite OR infinite!) can have `|Q_u| ≤ 2`, where
  `Q_u = {(u ◇ x) ◇ u : x ∈ G}`!
  Combined with `|R(u)| ≥ 3` (Theorem J4) and pairwise disjointness of `{u}`, `R(u)`, `Q_u`
  (Theorems I, J, J2), this yields an immediate pure-algebraic lower bound `|G| ≥ 7`!
-/
theorem e23357_Q_size_le_2_trivial (h : Equation23357 G) {u q₁ q₂ : G}
    (hQ : ∀ x : G, (u ◇ x) ◇ u = q₁ ∨ (u ◇ x) ◇ u = q₂) : Equation2 G := by
  -- Step 1: (u ◇ q₂) ◇ u = q₁ and (u ◇ q₁) ◇ u = q₂
  rcases hQ q₂ with h82 | hq2_bad
  · rcases hQ q₁ with hq1_bad | hq12
    · exact e23357_q_eq_x_trivial h hq1_bad
    · -- Step 2: h185 : (u ◇ ((q₂ ◇ u) ◇ q₂)) ◇ u = q₁
      rcases hQ ((q₂ ◇ u) ◇ q₂) with h185 | h185_bad
      · -- Step 3: h329 : ∀ z, q₂ ◇ (q₁ ◇ (u ◇ z)) = q₁, hence h341 : ∀ x, ((q₂ ◇ x) ◇ q₂) ◇ (x ◇ q₁) = x
        have h329 : ∀ z : G, q₂ ◇ (q₁ ◇ (u ◇ z)) = q₁ := by
          intro z; have h0 := (h q₁ u z).symm; rw [hq12] at h0; exact h0
        have h341 : ∀ x : G, ((q₂ ◇ x) ◇ q₂) ◇ (x ◇ q₁) = x := by
          intro x; have h0 := (h x q₂ (q₁ ◇ (u ◇ u))).symm; rw [h329 u] at h0; exact h0
        -- Step 4: h392 : q₁ ◇ u = (q₂ ◇ u) ◇ q₂
        have h392 : q₁ ◇ u = (q₂ ◇ u) ◇ q₂ := by
          have h0 := e23357_q_self_sandwich h u q₂
          rw [h185] at h0
          exact h0.symm
        -- Step 5: h484 : (q₁ ◇ u) ◇ (u ◇ q₁) = u
        have h484 : (q₁ ◇ u) ◇ (u ◇ q₁) = u := by
          have h0 := h341 u; rw [← h392] at h0; exact h0
        -- Step 6: h747 : u ◇ q₁ = (u ◇ (q₁ ◇ u)) ◇ q₂
        have h747 : u ◇ q₁ = (u ◇ (q₁ ◇ u)) ◇ q₂ := by
          have h505 := (h (u ◇ q₁) (q₁ ◇ u) (u ◇ q₁)).symm
          rw [h484, hq12] at h505
          exact h505.symm
        -- Step 7: h902 : (u ◇ u) ◇ u = q₁
        rcases hQ u with h902 | huu2
        · -- Step 8: h920 : ∀ z, q₁ ◇ (u ◇ (u ◇ z)) = u
          have h920 : ∀ z : G, q₁ ◇ (u ◇ (u ◇ z)) = u := by
            intro z; have h0 := (h u u z).symm; rw [h902] at h0; exact h0
          -- Step 9: For x₀ := u ◇ q₁ and x₁ := u ◇ (q₁ ◇ u), test hQ (u ◇ q₁) and hQ (u ◇ (q₁ ◇ u))!
          -- In general, if (u ◇ (u ◇ x)) ◇ u = q₁, then ((u ◇ x) ◇ u) ◇ (u ◇ x)? No:
          -- q₁ ◇ (u ◇ (u ◇ x)) = u (h920 x), and if (u ◇ (u ◇ x)) ◇ u = q₁, then:
          -- (u ◇ (u ◇ x)) ◇ u = q₁ AND q₁ ◇ (u ◇ (u ◇ x)) = u -> ((u ◇ (u ◇ x)) ◇ u) ◇ (u ◇ (u ◇ x)) = u -> q_eq_x!
          have h_no_q1 : ∀ x : G, (u ◇ (u ◇ x)) ◇ u = q₁ → Equation2 G := by
            intro x hx
            have h1 := h920 x
            rw [← hx] at h1
            exact e23357_q_eq_x_trivial h h1
          rcases hQ (u ◇ (q₁ ◇ u)) with hbad1 | hx1_q2
          · exact h_no_q1 (q₁ ◇ u) hbad1
          · rcases hQ (u ◇ q₁) with hbad2 | hx0_q2
            · exact h_no_q1 q₁ hbad2
            · -- By E23357 at x = u ◇ q₁, y = u, z = u: q₂ ◇ ((u ◇ q₁) ◇ (u ◇ u)) = u ◇ q₁!
              have h1020 : q₂ ◇ ((u ◇ q₁) ◇ (u ◇ u)) = u ◇ q₁ := by
                have h0 := (h (u ◇ q₁) u u).symm
                rw [hx0_q2] at h0
                exact h0
              -- Combine h747 and h1020: (u ◇ (q₁ ◇ u)) ◇ q₂ = q₂ ◇ ((u ◇ q₁) ◇ (u ◇ u))!
              have hcol : (u ◇ (q₁ ◇ u)) ◇ q₂ = q₂ ◇ ((u ◇ q₁) ◇ (u ◇ u)) :=
                h747.symm.trans h1020.symm
              -- Substitute q₂ = (u ◇ (u ◇ (q₁ ◇ u))) ◇ u (hx1_q2) -> contradicts f29 (xq_notin_Rq)!!
              rw [← hx1_q2] at hcol
              exact e23357_xq_notin_Rq_trivial h hcol
        · -- If (u ◇ u) ◇ u = q₂: f13 at (u, u) gives q₂ = ((u ◇ q₂) ◇ u) ◇ u = q₁ ◇ u = (q₂ ◇ u) ◇ q₂ -> left-fixed!
          have h0 := e23357_q_self_sandwich h u u
          rw [huu2, h82, h392] at h0
          exact e23357_left_fixed_trivial h h0.symm
      · have hbad : (((u ◇ ((q₂ ◇ u) ◇ q₂)) ◇ u) ◇ u) ◇ ((u ◇ ((q₂ ◇ u) ◇ q₂)) ◇ u) = (q₂ ◇ u) ◇ q₂ := by
          rw [h185_bad]
        exact e23357_q_q_ne_x_trivial h hbad
  · exact e23357_q_eq_x_trivial h hq2_bad

theorem e23653_Q_size_le_2_trivial (h : Equation23653 G) {u q₁ q₂ : G}
    (hQ : ∀ x : G, u ◇ (x ◇ u) = q₁ ∨ u ◇ (x ◇ u) = q₂) : Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hdQ : ∀ x : Dual G, (⟨u⟩ ◇ x) ◇ ⟨u⟩ = ⟨q₁⟩ ∨ (⟨u⟩ ◇ x) ◇ ⟨u⟩ = ⟨q₂⟩ := fun x =>
    (hQ x.val).imp (congrArg Dual.mk) (congrArg Dual.mk)
  intro x y
  exact congrArg Dual.val (e23357_Q_size_le_2_trivial hd hdQ ⟨x⟩ ⟨y⟩)

/--
  Theorem J3 (SURJECTIVE COLUMN IMPOSSIBILITY — 2 LINES, ZERO AXIOMS!):
  If any column `u` is surjective (`∀ x, ∃ z, z ◇ u = x`), then `Equation2 G`!
-/
theorem e23357_surj_col_trivial (h : Equation23357 G) {u : G}
    (hsurj : ∀ x : G, ∃ z : G, z ◇ u = x) : Equation2 G := by
  rcases hsurj u with ⟨z, hz⟩
  exact e23357_left_fixed_trivial h hz

/--
  Theorem J4 (UNIVERSAL COLUMN SIZE ≥ 3 & ROW SIZE ≥ 3 — ZERO AXIOMS!):
  No nontrivial E23357 (or E23653) magma — finite OR infinite — can have ANY column of size ≤ 2
  or ANY row of size ≤ 2!
-/
theorem e23357_col_size_le_2_trivial (h : Equation23357 G) {u c₁ c₂ : G}
    (hcol : ∀ x : G, x ◇ u = c₁ ∨ x ◇ u = c₂) : Equation2 G := by
  rcases hcol c₂ with hc21 | hc22
  · have hq : c₁ ◇ c₂ = ((u ◇ (c₁ ◇ c₂)) ◇ u) ◇ u := by
      have h0 := e23357_q_self_sandwich h u c₂
      rw [hc21] at h0
      exact h0
    rcases hcol ((u ◇ (c₁ ◇ c₂)) ◇ u) with h1 | h2
    · exact e23357_right_fixed_trivial h (hq.trans h1)
    · exact e23357_left_fixed_trivial h (hq.trans h2)
  · exact e23357_right_fixed_trivial h hc22

theorem e23357_row_size_le_2_trivial (h : Equation23357 G) {u c₁ c₂ : G}
    (hrow : ∀ z : G, u ◇ z = c₁ ∨ u ◇ z = c₂) : Equation2 G := by
  -- Step 1: u ◇ c₂ = c₁ (else left-fixed) and u ◇ (c₂ ◇ u) = c₁ (else q(u, c₂◇u) = c₂◇u)
  rcases hrow c₂ with huc2 | huc2
  · rcases hrow (c₂ ◇ u) with huc2u | huc2u
    · -- Step 2: Inspect u ◇ u ∈ {c₁, c₂} and check whether c₂ ∈ R(u).
      -- Actually test if ∀ z, u ◇ z = c₁ (then const row -> Equation2 G!).
      -- Since we have no classical LEM, use hrow (u ◇ u) directly? Wait:
      -- By hrow u, either u ◇ u = c₁ or u ◇ u = c₂!
      rcases hrow u with huu1 | huu2
      · -- Case u ◇ u = c₁: if ∃ z, u ◇ z = c₂ then ((u◇u)◇u)◇(u◇c₂) = u => (c₁◇u)◇c₁ = u!
        -- Wait: we only need u ◇ z = c₂ for SOME z; what if ∀ z, u ◇ z = c₁?
        -- Apply E23357 at x = u, y = u, z = c₁: ((u◇u)◇u)◇(u◇(u◇c₁)) = u!
        -- And u ◇ c₁ ∈ {c₁, c₂}!
        rcases hrow c₁ with huc1 | huc1
        · exact e23357_left_fixed_trivial h huc1
        · -- u ◇ c₁ = c₂!! So c₂ IS in R(u) (specifically u ◇ c₁ = c₂)!
          have h0 := (h u u c₁).symm
          rw [huu1, huc1, huc2] at h0
          -- h0 : (c₁ ◇ u) ◇ c₁ = u, contradicting q(c₁, u) ≠ u? No: q(c₁, u) = (c₁◇u)◇c₁!
          -- Wait: (c₁ ◇ u) ◇ c₁ = u is q(c₁, u) = u, NOT q(c₁, u) = c₁! Wait:
          -- Look at Vampire S02 f125: `u = ((c1 ◇ u) ◇ c1)` contradicted `f15` (`no_qx`: (y◇x)◇y ≠ x)!
          -- YES!! (c₁ ◇ u) ◇ c₁ IS q(c₁, u), and `no_qx` says `(y ◇ x) ◇ y ≠ x`, here `y = c₁, x = u`!!
          exact e23357_q_eq_x_trivial h h0
      · -- Case u ◇ u = c₂: then c₂ ∈ R(u) (witnessed by z = u)!
        have h0 := (h u u u).symm
        rw [huu2, huc2] at h0
        -- h0 : (c₂ ◇ u) ◇ c₁ = u!
        have h1 := (h c₁ (c₂ ◇ u) u).symm
        rw [h0, huc2u] at h1
        -- h1 : c₁ ◇ (c₁ ◇ ((c₂ ◇ u) ◇ u)) = c₁ -> right-fixed!!
        exact e23357_right_fixed_trivial h h1
    · have hq : (u ◇ (c₂ ◇ u)) ◇ u = c₂ ◇ u := by rw [huc2u]
      exact e23357_q_eq_x_trivial h hq
  · exact e23357_left_fixed_trivial h huc2

theorem e23653_row_size_le_2_trivial (h : Equation23653 G) {u c₁ c₂ : G}
    (hrow : ∀ x : G, u ◇ x = c₁ ∨ u ◇ x = c₂) : Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hcol : ∀ x : Dual G, x ◇ ⟨u⟩ = ⟨c₁⟩ ∨ x ◇ ⟨u⟩ = ⟨c₂⟩ := fun x =>
    (hrow x.val).imp (congrArg Dual.mk) (congrArg Dual.mk)
  intro x y
  exact congrArg Dual.val (e23357_col_size_le_2_trivial hd hcol ⟨x⟩ ⟨y⟩)

theorem e23653_col_size_le_2_trivial (h : Equation23653 G) {u c₁ c₂ : G}
    (hcol : ∀ z : G, z ◇ u = c₁ ∨ z ◇ u = c₂) : Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hrow : ∀ z : Dual G, ⟨u⟩ ◇ z = ⟨c₁⟩ ∨ ⟨u⟩ ◇ z = ⟨c₂⟩ := fun z =>
    (hcol z.val).imp (congrArg Dual.mk) (congrArg Dual.mk)
  intro x y
  exact congrArg Dual.val (e23357_row_size_le_2_trivial hd hrow ⟨x⟩ ⟨y⟩)

/--
  Theorem K (UNIVERSAL ARBITRARY FIXED-POINT AUTOMORPHISM IMPOSSIBILITY — ZERO AXIOMS!):
  Strictly generalizes Theorems G & H to ANY number of orbits (`1 + k` for ALL `k = 1, 2, ..., ∞`!):
  If an E23357 magma has [DecidableEq G] and an element `e` that is the UNIQUE common fixed point
  of some family of endomorphisms (covering ALL `C_{1,m₁,...,m_k}`, ALL `1 + k×G`, ALL `F_q` under
  ANY nontrivial subgroup of `F_q^*`, ALL `Units(Z/nZ)`, finite OR infinite!), then `Equation2 G`!
-/
theorem e23357_any_fixed_point_aut_trivial [DecidableEq G] (h : Equation23357 G) (e : G)
    (hfix : ∀ x : G, x ≠ e → ∃ σ : G → G, (∀ a b, σ (a ◇ b) = σ a ◇ σ b) ∧ σ e = e ∧ σ x ≠ x) :
    Equation2 G := by
  have hee : e ◇ e = e := by
    by_cases hne : e ◇ e = e
    · exact hne
    · rcases hfix (e ◇ e) hne with ⟨σ, hσ, hσe, hmov⟩
      exact False.elim (hmov (by rw [hσ, hσe]))
  exact e23357_idempotent_trivial h hee

/--
  Theorem L (SINGLE INJECTIVE COLUMN IMPOSSIBILITY — ZERO AXIOMS!):
  If even a SINGLE column `u` is injective (`∀ a b, a ◇ u = b ◇ u → a = b`), then `Equation2 G`!
  In particular, right-cancellative E23357 magmas are trivial!
-/
theorem e23357_one_inj_col_trivial (h : Equation23357 G) {u : G}
    (hinj : ∀ a b : G, a ◇ u = b ◇ u → a = b) : Equation2 G := by
  have h1 : (u ◇ u) ◇ u = ((u ◇ ((u ◇ u) ◇ u)) ◇ u) ◇ u := e23357_q_self_sandwich h u u
  have h2 : u ◇ u = (u ◇ ((u ◇ u) ◇ u)) ◇ u := hinj _ _ h1
  have h3 : u = u ◇ ((u ◇ u) ◇ u) := hinj _ _ h2
  exact e23357_right_fixed_trivial h h3.symm

theorem e23357_right_cancel_trivial (h : Equation23357 G)
    (hrc : ∀ a b c : G, a ◇ c = b ◇ c → a = b) (u : G) : Equation2 G :=
  e23357_one_inj_col_trivial h (fun a b hab => hrc a b u hab)

theorem e23653_one_inj_row_trivial (h : Equation23653 G) {u : G}
    (hinj : ∀ a b : G, u ◇ a = u ◇ b → a = b) : Equation2 G := by
  have hd : Equation23357 (Dual G) := e23653_to_e23357_dual h
  have hdinj : ∀ a b : Dual G, a ◇ ⟨u⟩ = b ◇ ⟨u⟩ → a = b := by
    intro a b hab
    cases a; cases b
    exact congrArg Dual.mk (hinj _ _ (congrArg Dual.val hab))
  intro x y
  exact congrArg Dual.val (e23357_one_inj_col_trivial hd hdinj ⟨x⟩ ⟨y⟩)

/--
  Theorem M (CONSTANT SQUARE, `|S(x,y)| = 1` EVERYWHERE, AND ASSOCIATIVITY — ZERO AXIOMS!):
-/
theorem e23357_const_square_trivial (h : Equation23357 G) {c : G} (hsq : ∀ x : G, x ◇ x = c) :
    Equation2 G := by
  have hf11 : ∀ x y : G, ((y ◇ x) ◇ y) ◇ (x ◇ c) = x := by
    intro x y; have h0 := (h x y y).symm; rw [hsq y] at h0; exact h0
  have hf51 : ∀ y : G, ((y ◇ c) ◇ y) ◇ c = c := by
    intro y; have h0 := hf11 c y; rw [hsq c] at h0; exact h0
  have hf61 : ∀ y : G, (c ◇ ((y ◇ c) ◇ y)) ◇ c = c := by
    intro y; have h0 := hf51 ((y ◇ c) ◇ y); rw [hf51 y] at h0; exact h0
  have hf89 : ∀ y : G, (y ◇ c) ◇ y = c := by
    intro y
    have h0 := hf11 ((y ◇ c) ◇ y) c
    rw [hf61 y, hf51 y, hsq c] at h0
    exact h0.symm
  have hcc : c ◇ c = c := by
    have h0 := hf51 c; rw [hf89 c] at h0; exact h0
  exact e23357_idempotent_trivial h hcc

theorem e23357_S_size_1_all_trivial (h : Equation23357 G)
    (hS : ∀ x y z₁ z₂ : G, x ◇ (y ◇ z₁) = x ◇ (y ◇ z₂)) (x₀ : G) : Equation2 G := by
  have hf31 : ∀ x y w : G, ((y ◇ x) ◇ y) ◇ (x ◇ w) = x := fun x y w =>
    (hS ((y ◇ x) ◇ y) x (y ◇ x) w).symm.trans (h x y x).symm
  have hf39 : ∀ x w : G, x ◇ (x ◇ w) = x := by
    intro x w
    have h1 := hf31 x (x ◇ x) w
    have h2 := hf31 x x x
    rw [h2] at h1
    exact h1
  have hxx : x₀ ◇ x₀ = x₀ := by
    have h1 := hf39 x₀ (x₀ ◇ x₀)
    rw [hf39 x₀ x₀] at h1
    exact h1
  exact e23357_idempotent_trivial h hxx

theorem e23357_assoc_trivial (h : Equation23357 G)
    (hass : ∀ x y z : G, (x ◇ y) ◇ z = x ◇ (y ◇ z)) : Equation2 G := by
  have hf10 : ∀ x y z : G, y ◇ (x ◇ (y ◇ (x ◇ (y ◇ z)))) = x := by
    intro x y z
    have h0 := (h x y z).symm
    rw [hass, hass] at h0
    exact h0
  have hconst : ∀ x y : G, x ◇ x = y := by
    intro x y
    calc x ◇ x = x ◇ (y ◇ (x ◇ (y ◇ (x ◇ (y ◇ x))))) := by rw [hf10 x y x]
         _ = y := hf10 y x (y ◇ x)
  intro a b
  exact (hconst a a).symm.trans (hconst a b)

/--
  Theorem N (SYMMETRIC SANDWICH IMPOSSIBILITY — ZERO AXIOMS!):
  If `(y ◇ x) ◇ y = (x ◇ y) ◇ x` for all `x, y`, then `Equation2 G`!
-/
theorem e23357_q_symm_trivial (h : Equation23357 G)
    (hsym : ∀ x y : G, (y ◇ x) ◇ y = (x ◇ y) ◇ x) (x₀ : G) : Equation2 G := by
  have hf12 : ∀ x y w : G, (((((y ◇ x) ◇ y) ◇ w) ◇ ((y ◇ x) ◇ y)) ◇ (w ◇ x)) = w :=
    e23357_q_step h
  have hf13 : ∀ x y : G, (y ◇ x) ◇ y = ((x ◇ ((y ◇ x) ◇ y)) ◇ x) ◇ x :=
    e23357_q_self_sandwich h
  have hf17 : ∀ x y z : G, ((y ◇ x) ◇ y) ◇ (y ◇ (x ◇ z)) = y := by
    intro x y z; rw [hsym x y]; exact (h y x z).symm
  have hf35 : ∀ x y z : G, ((y ◇ ((x ◇ z) ◇ x)) ◇ y) ◇ (y ◇ x) = y := by
    intro x y z
    have h0 := hf17 ((x ◇ z) ◇ x) y (x ◇ (z ◇ x))
    have h1 : ((x ◇ z) ◇ x) ◇ (x ◇ (z ◇ x)) = x := by
      rw [← hsym x z]; exact (h x z x).symm
    rw [h1] at h0
    exact h0
  have hf41 : ∀ x y w : G, (((((x ◇ y) ◇ x) ◇ w) ◇ ((x ◇ y) ◇ x)) ◇ (w ◇ x)) = w := by
    intro x y w; rw [← hsym x y]; exact hf12 x y w
  have hf50 : ∀ x y w : G,
      ((w ◇ (((x ◇ y) ◇ x) ◇ (y ◇ x))) ◇ w) ◇ (w ◇ y) = w := by
    intro x y w
    have h1 := hf35 y w (y ◇ x)
    rw [hsym (y ◇ x) y, hsym x y] at h1
    exact h1
  have hf116 : ∀ x y : G, (y ◇ x) ◇ y = ((x ◇ ((y ◇ x) ◇ y)) ◇ x) ◇ ((x ◇ (x ◇ y)) ◇ x) := by
    intro x y
    have h1 := h ((y ◇ x) ◇ y) x y
    have h2 : ((y ◇ x) ◇ y) ◇ (x ◇ y) = (x ◇ (x ◇ y)) ◇ x := by
      rw [hsym x y, hsym (x ◇ y) x]
    rw [h2] at h1
    exact h1
  have hf139 : ∀ x y z : G,
      ((y ◇ (x ◇ ((z ◇ x) ◇ z))) ◇ y) ◇ (y ◇ ((z ◇ x) ◇ z)) = y := by
    intro x y z
    have h2 := hf35 ((z ◇ x) ◇ z) y (x ◇ (z ◇ x))
    have h3 : ((z ◇ x) ◇ z) ◇ (x ◇ (z ◇ x)) = x := (h x z x).symm
    rw [h3] at h2
    exact h2
  have hf753 : ∀ x y z : G,
      (y ◇ ((x ◇ y) ◇ x)) ◇ y =
        ((((y ◇ z) ◇ y) ◇ ((y ◇ ((x ◇ y) ◇ x)) ◇ y)) ◇ ((y ◇ z) ◇ y)) ◇ ((x ◇ y) ◇ x) := by
    intro x y z
    have h0 := hf41 y z ((y ◇ ((x ◇ y) ◇ x)) ◇ y)
    have h1 : ((y ◇ ((x ◇ y) ◇ x)) ◇ y) ◇ y = (x ◇ y) ◇ x := (hf13 y x).symm
    rw [h1] at h0
    exact h0.symm
  have hf2743 : ∀ x y w : G, (w ◇ (w ◇ ((y ◇ ((x ◇ y) ◇ x)) ◇ y))) ◇ w = w := by
    intro x y w
    let q := (x ◇ y) ◇ x
    let r := (y ◇ q) ◇ y
    have h1 := hf50 ((y ◇ (y ◇ x)) ◇ y) r w
    have h2 : q = r ◇ ((y ◇ (y ◇ x)) ◇ y) := hf116 y x
    have h3 : (((((y ◇ (y ◇ x)) ◇ y) ◇ r) ◇ ((y ◇ (y ◇ x)) ◇ y)) ◇ q) = r :=
      (hf753 x y (y ◇ x)).symm
    have h4 : (((((y ◇ (y ◇ x)) ◇ y) ◇ r) ◇ ((y ◇ (y ◇ x)) ◇ y)) ◇ (r ◇ ((y ◇ (y ◇ x)) ◇ y))) = r := by
      rw [← h2]; exact h3
    rw [h4] at h1
    -- h1 : ((w ◇ r) ◇ w) ◇ (w ◇ r) = w; by hsym (w ◇ r) w, LHS = (w ◇ (w ◇ r)) ◇ w!
    rw [← hsym (w ◇ r) w] at h1
    exact h1
  have hf2848 : ∀ x y : G, ((y ◇ x) ◇ y) ◇ (y ◇ x) = y := by
    intro x y
    have h0 := hf35 x y (x ◇ ((y ◇ ((x ◇ y) ◇ x)) ◇ y))
    rw [hf2743 x y x] at h0
    exact h0
  have hf2952 : ∀ x y : G, (y ◇ (y ◇ x)) ◇ y = y := by
    intro x y
    have h0 := hf2848 x y
    rw [← hsym (y ◇ x) y] at h0
    exact h0
  have hxx : x₀ ◇ x₀ = x₀ := by
    have h1 := hf139 x₀ x₀ x₀
    rw [hf2952 ((x₀ ◇ x₀) ◇ x₀) x₀] at h1
    exact e23357_right_fixed_idempotent h h1
  exact e23357_idempotent_trivial h hxx

/--
  Theorem O (FIXED-POINT SUBMAGMA & MIXED CYCLIC ORBIT IMPOSSIBILITY — ZERO AXIOMS!):
  For any endomorphism `σ` of an E23357 magma `G`, the fixed-point set `Fix(σ) = {x : σ x = x}`
  is a submagma satisfying E23357.
  Consequently, if `Fix(σ)` carries a transitive abelian translation-equivariant structure
  (covering EVERY mixed cyclic action `C_{k, m₁, ..., m_r}` where `k` strictly divides every `m_i`,
  finite OR infinite!), then `Fix(σ)` has at most 1 element (`∀ x y, σ x = x → σ y = y → x = y`);
  and if `Fix(σ)` is nonempty, its unique element is idempotent, forcing `Equation2 G`!
-/
theorem e23357_fix_submagma (h : Equation23357 G) (σ : G → G)
    (hσ : ∀ a b : G, σ (a ◇ b) = σ a ◇ σ b) :
    letI : Magma {x : G // σ x = x} :=
      ⟨fun a b => ⟨a.1 ◇ b.1, by rw [hσ, a.2, b.2]⟩⟩
    Equation23357 {x : G // σ x = x} := by
  letI : Magma {x : G // σ x = x} :=
    ⟨fun a b => ⟨a.1 ◇ b.1, by rw [hσ, a.2, b.2]⟩⟩
  intro x y z
  exact Subtype.ext (h x.1 y.1 z.1)

theorem e23357_fix_abelian_orbit_trivial (h : Equation23357 G) (σ : G → G)
    (hσ : ∀ a b : G, σ (a ◇ b) = σ a ◇ σ b)
    (A : AbGroup {x : G // σ x = x}) (f : {x : G // σ x = x} → {x : G // σ x = x})
    (hrep : ∀ a b : {x : G // σ x = x},
      (⟨a.1 ◇ b.1, by rw [hσ, a.2, b.2]⟩ : {x : G // σ x = x}) = A.add a (f (A.sub b a))) :
    Equation2 G := by
  have hsub : letI : Magma {x : G // σ x = x} :=
      ⟨fun a b => A.add a (f (A.sub b a))⟩
      Equation23357 {x : G // σ x = x} := by
    letI : Magma {x : G // σ x = x} := ⟨fun a b => A.add a (f (A.sub b a))⟩
    intro x y z
    let mk : {x : G // σ x = x} → {x : G // σ x = x} → {x : G // σ x = x} :=
      fun a b => ⟨a.1 ◇ b.1, by rw [hσ, a.2, b.2]⟩
    have hmk : ∀ a b, mk a b = A.add a (f (A.sub b a)) := hrep
    have h0 : x = mk (mk (mk y x) y) (mk x (mk y z)) :=
      e23357_fix_submagma h σ hσ x y z
    change x = A.add (A.add (A.add y (f (A.sub x y))) (f (A.sub y (A.add y (f (A.sub x y))))))
      (f (A.sub (A.add x (f (A.sub (A.add y (f (A.sub z y))) x)))
        (A.add (A.add y (f (A.sub x y))) (f (A.sub y (A.add y (f (A.sub x y))))))))
    rw [← hmk y x, ← hmk (mk y x) y, ← hmk y z, ← hmk x (mk y z), ← hmk (mk (mk y x) y) (mk x (mk y z))]
    exact h0
  have htriv : ∀ a b : {x : G // σ x = x}, a = b :=
    A.e23357_abelian_ti_trivial f hsub
  -- Therefore A.zero.1 is fixed by σ AND A.zero.1 ◇ A.zero.1 = A.zero.1!
  have heq : (⟨A.zero.1 ◇ A.zero.1, by rw [hσ, A.zero.2]⟩ : {x : G // σ x = x}) = A.zero :=
    htriv _ A.zero
  have hidem : A.zero.1 ◇ A.zero.1 = A.zero.1 := congrArg Subtype.val heq
  exact e23357_idempotent_trivial h hidem

end UniversalCollapse

/-! ### 10. Row-Cover Theorem & Small Finite Order Exclusions (`|G| = 2, 3`, ZERO AXIOMS!) -/

section FiniteBounds

variable {G : Type u} [Magma G]

/-- Universal Row-Cover Identity: for EVERY `y` and `x`, `x` lies in `R(t ◇ y)` for `t = y ◇ x ∈ R(y)`.
    In any finite magma of size `n`, this yields `n ≤ ∑_{t ∈ R(y)} r(t ◇ y) ≤ r(y) · r_max`,
    so `r_min · r_max ≥ n` and `r_max ≥ ⌈√n⌉`. -/
theorem e23357_row_cover (h : Equation23357 G) (y x : G) :
    ∃ t w : G, (∃ z : G, y ◇ z = t) ∧ (t ◇ y) ◇ w = x :=
  ⟨y ◇ x, x ◇ (y ◇ x), ⟨x, rfl⟩, (h x y x).symm⟩

/-- Direct algebraic proof that no magma of order 2 satisfies E23357. -/
theorem e23357_fin2_impossible [Magma (Fin 2)] (h : Equation23357 (Fin 2)) : False := by
  have hne : (0 : Fin 2) ≠ 1 := fun heq => Nat.noConfusion (congrArg Fin.val heq)
  have h01 : (0 : Fin 2) ◇ 1 = 0 ∨ (0 : Fin 2) ◇ 1 = 1 := by
    match (0 : Fin 2) ◇ 1 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases h01 with h0 | h1
  · exact hne (e23357_right_fixed_trivial h h0 0 1)
  · exact hne (e23357_left_fixed_trivial h h1 0 1)

/-- Direct algebraic proof that no magma of order 3 satisfies E23357!
    By Theorems I & J (`a ◇ b ≠ a`, `a ◇ b ≠ b`), every off-diagonal product is forced to be
    the third element (`1 ◇ 0 = 2`, `2 ◇ 1 = 0`), forcing `(1 ◇ 0) ◇ 1 = 0`, contradicting `q ≠ x`! -/
theorem e23357_fin3_impossible [Magma (Fin 3)] (h : Equation23357 (Fin 3)) : False := by
  have hne : (0 : Fin 3) ≠ 1 := fun heq => Nat.noConfusion (congrArg Fin.val heq)
  have h10 : (1 : Fin 3) ◇ 0 = 2 := by
    match hm : (1 : Fin 3) ◇ 0 with
    | ⟨0, _⟩ => exact False.elim (hne (e23357_left_fixed_trivial h hm 0 1))
    | ⟨1, _⟩ => exact False.elim (hne (e23357_right_fixed_trivial h hm 0 1))
    | ⟨2, _⟩ => rfl
  have h21 : (2 : Fin 3) ◇ 1 = 0 := by
    match hm : (2 : Fin 3) ◇ 1 with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact False.elim (hne (e23357_left_fixed_trivial h hm 0 1))
    | ⟨2, _⟩ => exact False.elim (hne (e23357_right_fixed_trivial h hm 0 1))
  have hq : ((1 : Fin 3) ◇ 0) ◇ 1 = 0 := by rw [h10, h21]
  exact hne (e23357_q_eq_x_trivial h hq 0 1)

private theorem filter_three_disjoint_le {α : Type _} (p q r : α → Bool)
    (hpq : ∀ a, p a = true → q a = true → False)
    (hpr : ∀ a, p a = true → r a = true → False)
    (hqr : ∀ a, q a = true → r a = true → False) :
    ∀ (l : List α), (l.filter p).length + (l.filter q).length + (l.filter r).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: tl => by
    have ih := filter_three_disjoint_le p q r hpq hpr hqr tl
    cases hp : p a <;> cases hq : q a <;> cases hr : r a
    · simp [List.filter, hp, hq, hr]; omega
    · simp [List.filter, hp, hq, hr]; omega
    · simp [List.filter, hp, hq, hr]; omega
    · exact False.elim (hqr a hq hr)
    · simp [List.filter, hp, hq, hr]; omega
    · exact False.elim (hpr a hp hr)
    · exact False.elim (hpq a hp hq)
    · exact False.elim (hpq a hp hq)

private theorem mem_filter_length_pos {α : Type _} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l → p x = true → 1 ≤ (l.filter p).length
  | [], hm, _ => False.elim (List.not_mem_nil hm)
  | a :: tl, hm, hpx => by
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [List.filter, hpx]
    · have ih := mem_filter_length_pos htl hpx
      cases hpa : p a <;> simp [List.filter, hpa] <;> omega

private theorem list_len_le_two_mem {α : Type _} (d : α) :
    ∀ (l : List α), l.length ≤ 2 → ∃ c₁ c₂ : α, ∀ x, x ∈ l → x = c₁ ∨ x = c₂
  | [], _ => ⟨d, d, fun _ h => False.elim (List.not_mem_nil h)⟩
  | [c₁], _ => ⟨c₁, c₁, fun x h => Or.inl (List.mem_singleton.mp h)⟩
  | [c₁, c₂], _ => ⟨c₁, c₂, fun x h => by
      rcases List.mem_cons.mp h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (List.mem_singleton.mp h2)⟩
  | _ :: _ :: _ :: _, hle => by simp at hle

/--
  Theorem P (PURE ALGEBRAIC LOWER BOUND `|G| ≥ 7` FOR ALL FINITE `E23357` MAGMAS!):
  Without ANY SAT solver or case enumeration, combining Theorems I (`u ∉ R(u)`), J (`u ∉ Q_u`),
  J2 (`R(u) ∩ Q_u = ∅`), J4 (`|R(u)| ≥ 3`), and J5 (`|Q_u| ≥ 3`) proves directly that
  EVERY finite nontrivial E23357 magma on `Fin n` (`n ≥ 2`) satisfies `7 ≤ n`!
  (Hence `n = 2, 3, 4, 5, 6` are ALL ruled out purely algebraically!)
-/
theorem e23357_fin_card_ge_7 (n : Nat) (hn : 2 ≤ n) [Magma (Fin n)]
    (h : Equation23357 (Fin n)) : 7 ≤ n := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have hne : u ≠ v := fun heq => Nat.noConfusion (congrArg Fin.val heq)
  let elems : List (Fin n) := List.finRange n
  have hmem_all : ∀ x : Fin n, x ∈ elems := List.mem_finRange
  have hlen : elems.length = n := List.length_finRange
  let pR : Fin n → Bool := fun t => elems.any (fun z => decide (u ◇ z = t))
  let pQ : Fin n → Bool := fun t => elems.any (fun x => decide ((u ◇ x) ◇ u = t))
  let pU : Fin n → Bool := fun t => decide (t = u)
  have hpR_iff : ∀ t, pR t = true ↔ ∃ z : Fin n, u ◇ z = t := by
    intro t
    constructor
    · intro hp
      rcases List.any_eq_true.mp hp with ⟨z, _, hz⟩
      exact ⟨z, of_decide_eq_true hz⟩
    · rintro ⟨z, rfl⟩
      exact List.any_eq_true.mpr ⟨z, hmem_all z, decide_eq_true rfl⟩
  have hpQ_iff : ∀ t, pQ t = true ↔ ∃ x : Fin n, (u ◇ x) ◇ u = t := by
    intro t
    constructor
    · intro hp
      rcases List.any_eq_true.mp hp with ⟨x, _, hx⟩
      exact ⟨x, of_decide_eq_true hx⟩
    · rintro ⟨x, rfl⟩
      exact List.any_eq_true.mpr ⟨x, hmem_all x, decide_eq_true rfl⟩
  have hRQ : ∀ t, pR t = true → pQ t = true → False := by
    intro t hr hq
    rcases (hpR_iff t).mp hr with ⟨z, hz⟩
    rcases (hpQ_iff t).mp hq with ⟨x, hx⟩
    exact hne (e23357_q_notin_row_trivial h (hx.trans hz.symm) u v)
  have hRU : ∀ t, pR t = true → pU t = true → False := by
    intro t hr hu
    rcases (hpR_iff t).mp hr with ⟨z, hz⟩
    have htu : t = u := of_decide_eq_true hu
    exact hne (e23357_right_fixed_trivial h (hz.trans htu) u v)
  have hQU : ∀ t, pQ t = true → pU t = true → False := by
    intro t hq hu
    rcases (hpQ_iff t).mp hq with ⟨x, hx⟩
    have htu : t = u := of_decide_eq_true hu
    exact hne (e23357_q_eq_y_trivial h (hx.trans htu) u v)
  have hsum := filter_three_disjoint_le pR pQ pU hRQ hRU hQU elems
  rw [hlen] at hsum
  have hU_ge1 : 1 ≤ (elems.filter pU).length :=
    mem_filter_length_pos (hmem_all u) (decide_eq_true rfl)
  have hR_ge3 : 3 ≤ (elems.filter pR).length := by
    by_cases hlt : (elems.filter pR).length ≤ 2
    · exfalso
      rcases list_len_le_two_mem u (elems.filter pR) hlt with ⟨c₁, c₂, hcov⟩
      have hrow : ∀ z : Fin n, u ◇ z = c₁ ∨ u ◇ z = c₂ := fun z =>
        hcov (u ◇ z) (List.mem_filter.mpr ⟨hmem_all (u ◇ z), (hpR_iff (u ◇ z)).mpr ⟨z, rfl⟩⟩)
      exact hne (e23357_row_size_le_2_trivial h hrow u v)
    · omega
  have hQ_ge3 : 3 ≤ (elems.filter pQ).length := by
    by_cases hlt : (elems.filter pQ).length ≤ 2
    · exfalso
      rcases list_len_le_two_mem u (elems.filter pQ) hlt with ⟨q₁, q₂, hcov⟩
      have hQcov : ∀ x : Fin n, (u ◇ x) ◇ u = q₁ ∨ (u ◇ x) ◇ u = q₂ := fun x =>
        hcov ((u ◇ x) ◇ u) (List.mem_filter.mpr ⟨hmem_all _, (hpQ_iff _).mpr ⟨x, rfl⟩⟩)
      exact hne (e23357_Q_size_le_2_trivial h hQcov u v)
    · omega
  omega

/-- Exact dual of Theorem P for Equation23653: every finite nontrivial E23653 magma has `|G| ≥ 7`! -/
theorem e23653_fin_card_ge_7 (n : Nat) (hn : 2 ≤ n) [Magma (Fin n)]
    (h : Equation23653 (Fin n)) : 7 ≤ n := by
  letI : Magma (Fin n) := ⟨fun a b => b ◇ a⟩
  have h' : Equation23357 (Fin n) := fun x y z => h x z y
  exact e23357_fin_card_ge_7 n hn h'

end FiniteBounds

end Order5E23357

#print axioms Order5E23357.e23357_to_e23653_dual
#print axioms Order5E23357.e23653_to_e23357_dual
#print axioms Order5E23357.e23357_const_row_trivial
#print axioms Order5E23357.e23357_surj_row_trivial
#print axioms Order5E23357.e23357_const_col_trivial
#print axioms Order5E23357.e23653_const_col_trivial
#print axioms Order5E23357.e23653_surj_col_trivial
#print axioms Order5E23357.e23653_const_row_trivial
#print axioms Order5E23357.e23357_right_fixed_idempotent
#print axioms Order5E23357.e23357_right_fixed_inv
#print axioms Order5E23357.e23357_no_mutual_left_fixed
#print axioms Order5E23357.e23357_no_mutual_right_fixed
#print axioms Order5E23357.e23357_idempotent_right_cancel_at_e
#print axioms Order5E23357.e23357_idempotent_no_left_fixed
#print axioms Order5E23357.e23357_idempotent_no_right_fixed
#print axioms Order5E23357.e23357_idempotent_cube
#print axioms Order5E23357.e23357_all_idempotent_trivial
#print axioms Order5E23357.e23357_stepping_lemma
#print axioms Order5E23357.e23357_two_step_disjoint
#print axioms Order5E23357.e23357_right_inj_on_S
#print axioms Order5E23357.e23357_left_inj_trivial
#print axioms Order5E23357.e23357_comm_trivial
#print axioms Order5E23357.e23357_q_indep_y_trivial
#print axioms Order5E23357.AbGroup.e23357_abelian_ti_trivial
#print axioms Order5E23357.AbGroup.e23357_abelian_ti_form2_trivial
#print axioms Order5E23357.AbGroup.e23653_abelian_ti_form1_trivial
#print axioms Order5E23357.AbGroup.e23653_abelian_ti_form2_trivial
#print axioms Order5E23357.Grp.e23357_1orbit_one_in_im_trivial
#print axioms Order5E23357.e23357_idempotent_of_left_fixed_e
#print axioms Order5E23357.e23357_unique_idempotent_implies_trivial
#print axioms Order5E23357.e23357_idem_double_e_collapse
#print axioms Order5E23357.e23357_two_orbit_fixed_point_trivial
#print axioms Order5E23357.e23357_three_orbit_fixed_point_impossible
#print axioms Order5E23357.e23357_q_step
#print axioms Order5E23357.e23357_q_self_sandwich
#print axioms Order5E23357.e23357_q_deep_sandwich
#print axioms Order5E23357.e23357_idempotent_trivial
#print axioms Order5E23357.e23653_idempotent_trivial
#print axioms Order5E23357.e23357_right_fixed_trivial
#print axioms Order5E23357.e23357_left_fixed_trivial
#print axioms Order5E23357.e23653_left_fixed_trivial
#print axioms Order5E23357.e23653_right_fixed_trivial
#print axioms Order5E23357.e23357_q_eq_x_trivial
#print axioms Order5E23357.e23357_q_eq_y_trivial
#print axioms Order5E23357.e23357_x_q_ne_S_trivial
#print axioms Order5E23357.e23357_q_notin_row_trivial
#print axioms Order5E23357.e23357_xq_notin_Rq_trivial
#print axioms Order5E23357.e23357_q_q_ne_x_trivial
#print axioms Order5E23357.e23357_Q_size_le_2_trivial
#print axioms Order5E23357.e23653_Q_size_le_2_trivial
#print axioms Order5E23357.e23357_surj_col_trivial
#print axioms Order5E23357.e23357_col_size_le_2_trivial
#print axioms Order5E23357.e23357_row_size_le_2_trivial
#print axioms Order5E23357.e23653_row_size_le_2_trivial
#print axioms Order5E23357.e23653_col_size_le_2_trivial
#print axioms Order5E23357.e23357_any_fixed_point_aut_trivial
#print axioms Order5E23357.e23357_one_inj_col_trivial
#print axioms Order5E23357.e23357_right_cancel_trivial
#print axioms Order5E23357.e23653_one_inj_row_trivial
#print axioms Order5E23357.e23357_const_square_trivial
#print axioms Order5E23357.e23357_S_size_1_all_trivial
#print axioms Order5E23357.e23357_assoc_trivial
#print axioms Order5E23357.e23357_q_symm_trivial
#print axioms Order5E23357.e23357_fix_submagma
#print axioms Order5E23357.e23357_fix_abelian_orbit_trivial
#print axioms Order5E23357.e23357_row_cover
#print axioms Order5E23357.e23357_fin2_impossible
#print axioms Order5E23357.e23357_fin3_impossible
#print axioms Order5E23357.e23357_fin_card_ge_7
#print axioms Order5E23357.e23653_fin_card_ge_7
