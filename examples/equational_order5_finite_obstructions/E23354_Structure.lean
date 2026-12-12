/-
  Standalone zero-Mathlib Lean 4.36.0 structural theorems for:
    Equation23354: ∀ x y z, x = ((y ◇ x) ◇ y) ◇ (x ◇ (x ◇ z))
    Equation23337: ∀ x y z, x = ((y ◇ x) ◇ x) ◇ (z ◇ (x ◇ z))

  EVERY SINGLE THEOREM BELOW IS 100% UNIVERSAL (ZERO FINITENESS!) AND ZERO AXIOMS!
    1. Exact duality: Equation23354 G ↔ Equation23337 (Dual G)
    2. Theorem F (Left-Fixed-Point Cube & Idempotent Collapse):
         a ◇ b = b → let c := b ◇ (b ◇ a); c ◇ c = c ∧ ∀ z, c ◇ (c ◇ (c ◇ z)) = c
         a ◇ b = b ∧ b ◇ a = a → a = b
    3. Theorem G (Idempotent Right-Cancel, Sandwich Law, & Unique Idempotent):
         e ◇ e = e → a ◇ e = e → a = e
         e ◇ e = e → ∀ y, (y ◇ e) ◇ y = e
         e ◇ e = e → ∀ z, e ◇ (e ◇ (e ◇ z)) = e
         e₁ ◇ e₁ = e₁ → e₂ ◇ e₂ = e₂ → e₁ = e₂   (AT MOST ONE IDEMPOTENT!)
         (plus exact dual for Equation23337!)
    4. Theorem H (Singleton-R₂ Collapse & Universal Triviality of r₂(x) = 1):
         R₂(a)={b} ∧ R₂(b)={c} ∧ R₂(c)={d} → c = d  (NO singleton R₂ k-cycles for k ≥ 2!)
         (∀ x z₁ z₂, x ◇ (x ◇ z₁) = x ◇ (x ◇ z₂)) → Equation2 G
         (plus exact dual for Equation23337!)
    5. Theorem I (UNIVERSAL — FINITE AND INFINITE — Abelian Translation-Equivariant Impossibility!):
         For ANY abelian group (G, +, -, 0) — FINITE OR INFINITE! — and ANY f : G → G,
         if x ◇ y = x + f(y - x) satisfies Equation23354 (or right-TI for Equation23337),
         then ∀ x y : G, x = y!
    6. Theorem J (Stepping Lemma, R₂-Neighborhood Disjointness, & Degenerate Exclusions):
         P u x := ∀ v, R₂ x v → u ◇ v = x
         - P u x → R₂ x w → P (x ◇ u) w
         - R₂ y w₁ → R₂ y w₂ → R₂ w₁ v → R₂ w₂ v → w₁ = w₂
         - Left-cancellative → Equation2 G
         - Commutative → Equation2 G
-/

namespace Order5E23354

class Magma (α : Type u) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

@[reducible] def Equation2 (G : Type u) [Magma G] : Prop :=
  ∀ x y : G, x = y

@[reducible] def Equation23354 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = ((y ◇ x) ◇ y) ◇ (x ◇ (x ◇ z))

@[reducible] def Equation23337 (G : Type u) [Magma G] : Prop :=
  ∀ x y z : G, x = ((y ◇ x) ◇ x) ◇ (z ◇ (x ◇ z))

/-! ### 1. Exact Duality between Equation23354 and Equation23337 -/

structure Dual (G : Type u) where
  val : G

instance instMagmaDual {G : Type u} [Magma G] : Magma (Dual G) where
  op a b := ⟨b.val ◇ a.val⟩

theorem e23354_to_e23337_dual {G : Type u} [Magma G] (h : Equation23354 G) :
    Equation23337 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e23337_to_e23354_dual {G : Type u} [Magma G] (h : Equation23337 G) :
    Equation23354 (Dual G) := by
  intro x y z
  cases x with | mk x =>
  cases y with | mk y =>
  cases z with | mk z =>
  exact congrArg Dual.mk (h x z y)

theorem e2_of_dual {G : Type u} [Magma G] (h : Equation2 (Dual G)) : Equation2 G :=
  fun x y => congrArg Dual.val (h ⟨x⟩ ⟨y⟩)

/-! ### 2. Theorem F: Left-Fixed-Point Cube & Idempotent Collapse -/

section CoreStructure

variable {G : Type u} [Magma G]

theorem e23354_left_fixed_cube (h : Equation23354 G) {a b : G} (hab : a ◇ b = b) :
    ∀ z : G, (b ◇ (b ◇ a)) ◇ ((b ◇ (b ◇ a)) ◇ ((b ◇ (b ◇ a)) ◇ z)) = b ◇ (b ◇ a) := by
  let u : G := b ◇ a
  let c : G := b ◇ u
  have huc : u ◇ c = b := by
    have h0 := (h b a a).symm
    rw [hab] at h0
    exact h0
  intro z
  have h1 := (h c u z).symm
  rw [huc] at h1
  exact h1

theorem e23354_left_fixed_idempotent (h : Equation23354 G) {a b : G} (hab : a ◇ b = b) :
    (b ◇ (b ◇ a)) ◇ (b ◇ (b ◇ a)) = b ◇ (b ◇ a) := by
  let c : G := b ◇ (b ◇ a)
  have h3 : ∀ z, c ◇ (c ◇ (c ◇ z)) = c := e23354_left_fixed_cube h hab
  have h1 : c ◇ (c ◇ (c ◇ c)) = c := h3 c
  have h2 : c ◇ (c ◇ (c ◇ (c ◇ c))) = c := h3 (c ◇ c)
  calc c ◇ c = c ◇ (c ◇ (c ◇ (c ◇ c))) := by rw [h1]
           _ = c := h2

theorem e23354_no_mutual_fixed (h : Equation23354 G) {a b : G}
    (hab : a ◇ b = b) (hba : b ◇ a = a) : a = b := by
  have haa : a ◇ a = b := by
    have h0 := (h b a a).symm
    rw [hab, hba, hba] at h0
    exact h0
  have h1 := (h a a b).symm
  rw [haa, hba, hab, hab] at h1
  exact h1.symm.trans hab

/-! ### 3. Theorem G: Unique Idempotent & Sandwich Collapse -/

theorem e23354_idempotent_right_cancel_at_e (h : Equation23354 G) {e a : G}
    (he : e ◇ e = e) (hae : a ◇ e = e) : a = e := by
  have hea : (e ◇ a) ◇ e = e := by
    have h0 := (h e a e).symm
    rw [hae, he, he] at h0
    exact h0
  have h1 := (h a e e).symm
  rw [hea, hae, hae, he] at h1
  exact h1.symm

theorem e23354_idempotent_sandwich (h : Equation23354 G) {e : G} (he : e ◇ e = e) (y : G) :
    (y ◇ e) ◇ y = e := by
  have h0 := (h e y e).symm
  rw [he, he] at h0
  exact e23354_idempotent_right_cancel_at_e h he h0

theorem e23354_idempotent_cube (h : Equation23354 G) {e : G} (he : e ◇ e = e) (z : G) :
    e ◇ (e ◇ (e ◇ z)) = e := by
  have h0 := (h e e z).symm
  rw [he, he] at h0
  exact h0

/-- Theorem G: Any E23354 magma has AT MOST ONE idempotent element! -/
theorem e23354_unique_idempotent (h : Equation23354 G) {e₁ e₂ : G}
    (h1 : e₁ ◇ e₁ = e₁) (h2 : e₂ ◇ e₂ = e₂) : e₁ = e₂ := by
  let w : G := e₁ ◇ e₂
  let v : G := e₂ ◇ e₁
  have hve2 : v ◇ e₂ = e₁ := e23354_idempotent_sandwich h h1 e₂
  have hwe1 : w ◇ e₁ = e₂ := e23354_idempotent_sandwich h h2 e₁
  have he1v : e₁ ◇ v = e₂ := by
    have h0 := e23354_idempotent_sandwich h h2 v
    rw [hve2] at h0
    exact h0
  have he2w : e₂ ◇ w = e₁ := by
    have h0 := e23354_idempotent_sandwich h h1 w
    rw [hwe1] at h0
    exact h0
  have he1w : e₁ ◇ w = e₁ := by
    have h0 := e23354_idempotent_cube h h1 v
    rw [he1v] at h0
    exact h0
  have hww2 : w ◇ (w ◇ e₂) = w := by
    have h0 := (h w e₂ e₁).symm
    rw [he2w, hwe1] at h0
    exact h0
  have hww : w ◇ w = w := by
    have h0 := (h w e₂ e₂).symm
    rw [he2w, hww2] at h0
    exact h0
  have he1_eq_w : e₁ = w := by
    have h0 := e23354_idempotent_sandwich h hww e₁
    rw [he1w, h1] at h0
    exact h0
  rw [← he1_eq_w, h1] at hwe1
  exact hwe1

theorem e23337_unique_idempotent (h : Equation23337 G) {e₁ e₂ : G}
    (h1 : e₁ ◇ e₁ = e₁) (h2 : e₂ ◇ e₂ = e₂) : e₁ = e₂ := by
  have hd : (⟨e₁⟩ : Dual G) = ⟨e₂⟩ :=
    e23354_unique_idempotent (e23337_to_e23354_dual h)
      (congrArg Dual.mk h1) (congrArg Dual.mk h2)
  exact congrArg Dual.val hd

/-! ### 4. Theorem H: Singleton-R₂ Collapse & Complete Triviality of r₂(x) = 1 -/

theorem e23354_singleton_R2_collapse (h : Equation23354 G) {a b c d : G}
    (ha : ∀ z, a ◇ (a ◇ z) = b)
    (hb : ∀ z, b ◇ (b ◇ z) = c)
    (hc : ∀ z, c ◇ (c ◇ z) = d) : c = d := by
  have hab : a ◇ b = b := (congrArg (a ◇ ·) (ha a).symm).trans (ha (a ◇ a))
  have hcd : c ◇ d = d := (congrArg (c ◇ ·) (hc c).symm).trans (hc (c ◇ c))
  let u : G := b ◇ a
  have huc : u ◇ c = b := by
    have h0 := (h b a a).symm
    rw [hab, hb a] at h0
    exact h0
  have hbu : b ◇ u = c := hb a
  have hcd2 : c ◇ d = c := by
    have h0 := (h c u c).symm
    rw [huc, hbu, hc c] at h0
    exact h0
  exact hcd2.symm.trans hcd

/-- Theorem H: If x ◇ (x ◇ z) is independent of z for all x, then E23354 collapses to Equation2! -/
theorem e23354_r2_const_trivial (h : Equation23354 G)
    (hr2 : ∀ x z₁ z₂ : G, x ◇ (x ◇ z₁) = x ◇ (x ◇ z₂)) : Equation2 G := by
  let f : G → G := fun x => x ◇ (x ◇ x)
  have hf : ∀ x z : G, x ◇ (x ◇ z) = f x := fun x z => hr2 x z x
  have hxf : ∀ x : G, x ◇ f x = f x := fun x => hf x (x ◇ x)
  have hf3 : ∀ x : G, f (f (f x)) = f (f x) := fun x =>
    (e23354_singleton_R2_collapse h (hf x) (hf (f x)) (hf (f (f x)))).symm
  have hff_idem : ∀ x : G, f (f x) ◇ f (f x) = f (f x) := by
    intro x
    have h0 := hxf (f (f x))
    rw [hf3 x] at h0
    exact h0
  have hff_const : ∀ x y : G, f (f x) = f (f y) := fun x y =>
    e23354_unique_idempotent h (hff_idem x) (hff_idem y)
  intro x y
  let e : G := f (f x)
  have he : e ◇ e = e := hff_idem x
  have hfe : ∀ a : G, f a = e := by
    intro a
    have hffa : f (f a) = e := hff_const a x
    have hfa_e : f a ◇ e = e := by
      have h0 := hxf (f a)
      rw [hffa] at h0
      exact h0
    exact e23354_idempotent_right_cancel_at_e h he hfa_e
  have h_all : ∀ a : G, a = e := by
    intro a
    have hae : a ◇ e = e := by
      have h0 := hxf a
      rw [hfe a] at h0
      exact h0
    exact e23354_idempotent_right_cancel_at_e h he hae
  exact (h_all x).trans (h_all y).symm

/-- Exact dual of Theorem H for Equation23337: if (z ◇ x) ◇ x is independent of z, trivial! -/
theorem e23337_l2_const_trivial (h : Equation23337 G)
    (hl2 : ∀ x z₁ z₂ : G, (z₁ ◇ x) ◇ x = (z₂ ◇ x) ◇ x) : Equation2 G := by
  have hr2 : ∀ x z₁ z₂ : Dual G, x ◇ (x ◇ z₁) = x ◇ (x ◇ z₂) := by
    rintro ⟨x⟩ ⟨z₁⟩ ⟨z₂⟩
    exact congrArg Dual.mk (hl2 x z₁ z₂)
  exact e2_of_dual (e23354_r2_const_trivial (e23337_to_e23354_dual h) hr2)

/-! ### 5. Theorem J: Stepping Lemma, R₂-Disjointness, & Degenerate Exclusions -/

def R2Rel (x v : G) : Prop := ∃ z : G, x ◇ (x ◇ z) = v

def SRel (x u : G) : Prop := ∃ y : G, (y ◇ x) ◇ y = u

def PRel (u x : G) : Prop := ∀ v : G, R2Rel x v → u ◇ v = x

theorem e23354_S_implies_P (h : Equation23354 G) {u x : G} (hu : SRel x u) : PRel u x := by
  rcases hu with ⟨y, rfl⟩
  rintro v ⟨z, rfl⟩
  exact (h x y z).symm

/-- Stepping Lemma: P(u, x) ∧ w ∈ R₂(x) implies P(x ◇ u, w)! -/
theorem e23354_stepping_lemma (h : Equation23354 G) {u x w : G}
    (hp : PRel u x) (hw : R2Rel x w) : PRel (x ◇ u) w := by
  have huw : u ◇ w = x := hp w hw
  rintro v ⟨z, rfl⟩
  have h0 := (h w u z).symm
  rw [huw] at h0
  exact h0

/-- For any y and any w₁, w₂ ∈ R₂(y), if R₂(w₁) ∩ R₂(w₂) ≠ ∅ then w₁ = w₂! -/
theorem e23354_R2_disjoint_of_common_pred (h : Equation23354 G) {y w₁ w₂ v : G}
    (hw₁ : R2Rel y w₁) (hw₂ : R2Rel y w₂) (hv₁ : R2Rel w₁ v) (hv₂ : R2Rel w₂ v) :
    w₁ = w₂ := by
  let u : G := (y ◇ y) ◇ y
  have hpu : PRel u y := e23354_S_implies_P h ⟨y, rfl⟩
  have h1 : (y ◇ u) ◇ v = w₁ := e23354_stepping_lemma h hpu hw₁ v hv₁
  have h2 : (y ◇ u) ◇ v = w₂ := e23354_stepping_lemma h hpu hw₂ v hv₂
  exact h1.symm.trans h2

theorem e23354_left_inj_trivial (h : Equation23354 G)
    (hlinj : ∀ a u v : G, a ◇ u = a ◇ v → u = v) : Equation2 G := by
  have hr2 : ∀ x z₁ z₂ : G, x ◇ (x ◇ z₁) = x ◇ (x ◇ z₂) := by
    intro x z₁ z₂
    exact hlinj ((x ◇ x) ◇ x) _ _ ((h x x z₁).symm.trans (h x x z₂))
  exact e23354_r2_const_trivial h hr2

theorem e23354_comm_trivial (h : Equation23354 G)
    (hcomm : ∀ a b : G, a ◇ b = b ◇ a) : Equation2 G := by
  intro a b
  have h1 := (h b a a).symm
  have h2 := (h a b b).symm
  rw [hcomm (a ◇ b) a] at h1
  rw [hcomm (b ◇ a) b] at h2
  rw [hcomm (a ◇ (a ◇ b)) (b ◇ (b ◇ a))] at h1
  exact h2.symm.trans h1

end CoreStructure

/-! ### 6. Theorem I: UNIVERSAL (Finite AND Infinite!) Abelian Translation-Equivariant Impossibility -/

section AbelianTI

/-- An arbitrary (possibly INFINITE!) abelian group. -/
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
  unfold sub
  have h0 : A.neg A.zero = A.zero := by
    apply A.add_left_cancel (a := A.zero); rw [A.add_neg, A.zero_add]
  rw [h0, A.add_zero]

theorem zero_sub (a : G) : A.sub A.zero a = A.neg a := by
  unfold sub; exact A.zero_add (A.neg a)

theorem sub_add_cancel (a b : G) : A.add (A.sub a b) b = a := by
  unfold sub; rw [A.add_assoc, A.neg_add, A.add_zero]

theorem add_sub_cancel (a b : G) : A.sub (A.add a b) b = a := by
  unfold sub; rw [A.add_assoc, A.add_neg, A.add_zero]

/--
  Theorem I (UNIVERSAL — FINITE AND INFINITE — Abelian TI Impossibility for E23354):
  For ANY abelian group G (finite or infinite!) and ANY f : G → G,
  if x ◇ y = x + f(y - x) satisfies Equation23354, then G is trivial (∀ x y : G, x = y)!
-/
theorem e23354_abelian_ti_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩; Equation23354 G) :
    ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩
  let g : G → G := fun d => A.sub (A.add (f d) (f (A.neg (f d)))) d
  have hsand0 : ∀ d : G, ((A.neg d) ◇ A.zero) ◇ (A.neg d) = g d := by
    intro d
    show A.add (A.add (A.neg d) (f (A.sub A.zero (A.neg d))))
           (f (A.sub (A.neg d) (A.add (A.neg d) (f (A.sub A.zero (A.neg d)))))) = g d
    rw [A.zero_sub, A.neg_neg]
    have hsub : A.sub (A.neg d) (A.add (A.neg d) (f d)) = A.neg (f d) := by
      unfold sub
      rw [A.neg_add_distrib, ← A.add_assoc, A.add_neg, A.zero_add]
    rw [hsub]
    unfold g sub
    rw [A.add_assoc, A.add_comm (A.neg d)]
  have hr20 : ∀ e : G, A.zero ◇ (A.zero ◇ e) = f (f e) := by
    intro e
    show A.add A.zero (f (A.sub (A.add A.zero (f (A.sub e A.zero))) A.zero)) = f (f e)
    rw [A.sub_zero, A.zero_add, A.sub_zero, A.zero_add]
  have hkey : ∀ d e : G, f (A.sub (f (f e)) (g d)) = A.neg (g d) := by
    intro d e
    have h0 := (h A.zero (A.neg d) e).symm
    rw [hsand0 d, hr20 e] at h0
    change A.add (g d) (f (A.sub (f (f e)) (g d))) = A.zero at h0
    apply A.add_left_cancel (a := g d)
    rw [h0, A.add_neg]
  have hff_const : ∀ e₁ e₂ : G, f (f e₁) = f (f e₂) := by
    intro e₁ e₂
    let s : G := g A.zero
    let t₁ : G := f (f e₁)
    let t₂ : G := f (f e₂)
    let d₁ : G := A.sub t₁ s
    let d₂ : G := A.sub t₂ s
    have hfd₁ : f d₁ = A.neg s := hkey A.zero e₁
    have hfd₂ : f d₂ = A.neg s := hkey A.zero e₂
    have hgd : ∀ t d : G, d = A.sub t s → f d = A.neg s → g d = A.sub (f s) t := by
      intro t d hd hfd
      unfold g
      rw [hfd, A.neg_neg, hd]
      unfold sub
      rw [A.neg_add_distrib, A.neg_neg, A.add_comm (A.neg t) s, A.add4_swap, A.neg_add, A.zero_add]
    have hgd₁ : g d₁ = A.sub (f s) t₁ := hgd t₁ d₁ rfl hfd₁
    have hgd₂ : g d₂ = A.sub (f s) t₂ := hgd t₂ d₂ rfl hfd₂
    have hcomm_sub : A.sub t₁ (g d₂) = A.sub t₂ (g d₁) := by
      rw [hgd₁, hgd₂]
      unfold sub
      rw [A.neg_add_distrib, A.neg_add_distrib, A.neg_neg, A.neg_neg]
      rw [← A.add_assoc, ← A.add_assoc, A.add_comm t₁ (A.neg (f s)), A.add_comm t₂ (A.neg (f s)),
          A.add_assoc, A.add_assoc, A.add_comm t₁ t₂]
    have hneg_eq : A.neg (g d₂) = A.neg (g d₁) :=
      (hkey d₂ e₁).symm.trans ((congrArg f hcomm_sub).trans (hkey d₁ e₂))
    have hgd_eq : g d₂ = g d₁ := by
      rw [← A.neg_neg (g d₂), ← A.neg_neg (g d₁), hneg_eq]
    rw [hgd₁, hgd₂] at hgd_eq
    have hnt : A.neg t₂ = A.neg t₁ := A.add_left_cancel hgd_eq
    have ht : t₁ = t₂ := by
      calc t₁ = A.neg (A.neg t₁) := (A.neg_neg t₁).symm
           _ = A.neg (A.neg t₂) := congrArg A.neg hnt.symm
           _ = t₂ := A.neg_neg t₂
    exact ht
  have hr2 : ∀ x z₁ z₂ : G, x ◇ (x ◇ z₁) = x ◇ (x ◇ z₂) := by
    intro x z₁ z₂
    show A.add x (f (A.sub (A.add x (f (A.sub z₁ x))) x)) =
         A.add x (f (A.sub (A.add x (f (A.sub z₂ x))) x))
    have hsimp : ∀ z : G, A.sub (A.add x (f (A.sub z x))) x = f (A.sub z x) := fun z => by
      rw [A.add_comm x (f (A.sub z x)), A.add_sub_cancel]
    rw [hsimp z₁, hsimp z₂, hff_const (A.sub z₁ x) (A.sub z₂ x)]
  exact e23354_r2_const_trivial h hr2

/-- Exact dual of Theorem I for Equation23337 (x ◇' y = y + f(x - y))! -/
theorem e23337_abelian_ti_right_trivial (f : G → G)
    (h : letI : Magma G := ⟨fun x y => A.add y (f (A.sub x y))⟩; Equation23337 G) :
    ∀ x y : G, x = y := by
  letI : Magma G := ⟨fun x y => A.add x (f (A.sub y x))⟩
  have h' : Equation23354 G := fun x y z => h x z y
  exact A.e23354_abelian_ti_trivial f h'

end AbGroup

end AbelianTI

end Order5E23354

#print axioms Order5E23354.e23354_to_e23337_dual
#print axioms Order5E23354.e23337_to_e23354_dual
#print axioms Order5E23354.e23354_left_fixed_cube
#print axioms Order5E23354.e23354_left_fixed_idempotent
#print axioms Order5E23354.e23354_no_mutual_fixed
#print axioms Order5E23354.e23354_idempotent_right_cancel_at_e
#print axioms Order5E23354.e23354_idempotent_sandwich
#print axioms Order5E23354.e23354_unique_idempotent
#print axioms Order5E23354.e23337_unique_idempotent
#print axioms Order5E23354.e23354_singleton_R2_collapse
#print axioms Order5E23354.e23354_r2_const_trivial
#print axioms Order5E23354.e23337_l2_const_trivial
#print axioms Order5E23354.e23354_stepping_lemma
#print axioms Order5E23354.e23354_R2_disjoint_of_common_pred
#print axioms Order5E23354.e23354_left_inj_trivial
#print axioms Order5E23354.e23354_comm_trivial
#print axioms Order5E23354.AbGroup.e23354_abelian_ti_trivial
#print axioms Order5E23354.AbGroup.e23337_abelian_ti_right_trivial
