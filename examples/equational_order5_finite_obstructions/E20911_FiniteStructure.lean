/-!
# Structural & Obstruction Theorems for Finite Models of E20911 / E25087

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. Exact finite-model equivalence between `E20911`, its dual `E25087`, and finite loops `(G, *, c)`
   with right-inverse bijection `J` satisfying `(x * (x * v)) * J⁻¹(x) = v` (`R_{J⁻¹(x)} = L_x⁻²`).
2. Cycle-length lower bound `≥ 5` for `J` on `G \ {c}` (including the new 3-line proof ruling out 4-cycles).
3. Absence of 1-cycles and 2-cycles in left translations `L_x` (`x ≠ c`).
4. Fixed-point submodel theorems for automorphisms and `J^[m]` (minimal finite models have free `Aut(G)`
   and uniform `J`-cycle lengths when `J ∈ Aut(G)`).
5. Finite-sum obstruction ruling out ALL 1-orbit finite abelian group equivariant models `A ∪ {c}` of any order.
6. General finite-loop `J`-automorphism cycle-sum obstruction: if `J ∈ Aut(G)` has `k` equal cycles of length `m`,
   then `m ∣ k * (k * (m * (m - 1) / 2) + 1)`, ruling out `k ∈ {1, 2, 4}` for all `m ≥ 5`, and forcing `m = 6` when `k = 3, m ≥ 5`.
-/

namespace E20911

/-! ## Section 1: Self-Contained Pigeonhole Principle on `Fin n` -/

section Pigeonhole

private def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFin_invol {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp
    · simp [Ne.symm hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private theorem swapFin_inj {n : Nat} (a b : Fin n) :
    Function.Injective (swapFin a b) := by
  intro x y h
  have := congrArg (swapFin a b) h
  rwa [swapFin_invol, swapFin_invol] at this

private theorem swapFin_surj {n : Nat} (a b : Fin n) :
    Function.Surjective (swapFin a b) := by
  intro y
  exact ⟨swapFin a b y, swapFin_invol a b y⟩

private theorem fin_inj_imp_surj : ∀ {n : Nat} (f : Fin n → Fin n),
    Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, h_inj => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let g : Fin (n + 1) → Fin (n + 1) := fun x => swapFin (f last) last (f x)
    have hg_inj : Function.Injective g := fun x y h => h_inj (swapFin_inj _ _ h)
    have hg_last : g last = last := by
      simp [g, swapFin]
    have hg_lt : ∀ x : Fin n, (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hne : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro heq
        have := hg_inj (heq.trans hg_last.symm)
        have hval : x.val = n := congrArg Fin.val this
        exact Nat.ne_of_lt x.isLt hval
      have hle : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≤ n :=
        Nat.le_of_lt_succ (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      have hvn : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := by
        intro hv
        apply hne
        exact Fin.ext hv
      exact Nat.lt_of_le_of_ne hle hvn
    let g' : Fin n → Fin n := fun x =>
      ⟨(g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hg_lt x⟩
    have hg'_inj : Function.Injective g' := by
      intro x y h
      have hval : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = (g ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
        congrArg (fun t : Fin n => t.val) h
      have h1 : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = g ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
        Fin.ext hval
      have h2 := hg_inj h1
      exact Fin.ext (congrArg (fun t : Fin (n + 1) => t.val) h2)
    have hg'_surj : Function.Surjective g' := fin_inj_imp_surj g' hg'_inj
    have hg_surj : Function.Surjective g := by
      intro y
      by_cases hy : y = last
      · exact ⟨last, hg_last.trans hy.symm⟩
      · have hylt : y.val < n := by
          have hle : y.val ≤ n := Nat.le_of_lt_succ y.isLt
          have hne : y.val ≠ n := fun hv => hy (Fin.ext hv)
          exact Nat.lt_of_le_of_ne hle hne
        obtain ⟨x, hx⟩ := hg'_surj ⟨y.val, hylt⟩
        refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
        exact Fin.ext (congrArg (fun t : Fin n => t.val) hx)
    intro y
    obtain ⟨x, hx⟩ := hg_surj (swapFin (f last) last y)
    refine ⟨x, ?_⟩
    have := congrArg (swapFin (f last) last) hx
    simpa [g, swapFin_invol] using this

private theorem fin_surj_imp_inj {n : Nat} (f : Fin n → Fin n)
    (h_surj : Function.Surjective f) : Function.Injective f := by
  let inv : Fin n → Fin n := fun y => Classical.choose (h_surj y)
  have hinv_right : ∀ y, f (inv y) = y := fun y => Classical.choose_spec (h_surj y)
  have hinv_inj : Function.Injective inv := by
    intro y₁ y₂ h
    have := congrArg f h
    rwa [hinv_right, hinv_right] at this
  have hinv_surj : Function.Surjective inv := fin_inj_imp_surj inv hinv_inj
  intro x₁ x₂ h
  obtain ⟨y₁, hy₁⟩ := hinv_surj x₁
  obtain ⟨y₂, hy₂⟩ := hinv_surj x₂
  have heq : y₁ = y₂ := by
    calc y₁ = f (inv y₁) := (hinv_right y₁).symm
         _  = f x₁ := by rw [hy₁]
         _  = f x₂ := h
         _  = f (inv y₂) := by rw [hy₂]
         _  = y₂ := hinv_right y₂
  rw [← hy₁, ← hy₂, heq]

theorem fin_injective_iff_surjective {n : Nat} (f : Fin n → Fin n) :
    Function.Injective f ↔ Function.Surjective f :=
  ⟨fin_inj_imp_surj f, fin_surj_imp_inj f⟩

end Pigeonhole

/-! ## Section 2: Magma Laws E20911 & E25087 and Loop Characterization -/

def Equation20911 {G : Type} (op : G → G → G) : Prop :=
  ∀ x y z : G, x = op (op y y) (op (op (op z x) x) z)

def Equation25087 {G : Type} (op : G → G → G) : Prop :=
  ∀ x y z : G, x = op (op y (op x (op x y))) (op z z)

theorem e20911_iff_dual_e25087 {G : Type} (op : G → G → G) :
    Equation20911 op ↔ Equation25087 (fun a b => op b a) := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

/-- Exact loop structure equivalent to finite models of E20911 / E25087. -/
structure E25087Loop (G : Type) where
  mul  : G → G → G
  ldiv : G → G → G
  rdiv : G → G → G
  c    : G
  J    : G → G
  Ji   : G → G
  left_id  : ∀ x, mul c x = x
  right_id : ∀ x, mul x c = x
  ldiv_mul : ∀ x y, ldiv x (mul x y) = y
  mul_ldiv : ∀ x y, mul x (ldiv x y) = y
  rdiv_mul : ∀ x y, rdiv (mul x y) y = x
  mul_rdiv : ∀ x y, mul (rdiv x y) y = x
  J_Ji     : ∀ x, J (Ji x) = x
  Ji_J     : ∀ x, Ji (J x) = x
  mul_J    : ∀ x, mul x (J x) = c
  Ji_mul   : ∀ x, mul (Ji x) x = c
  main_law : ∀ x v, mul (mul x (mul x v)) (Ji x) = v

namespace E25087Loop

variable {G : Type} (L : E25087Loop G)

theorem left_cancel {x y z : G} (h : L.mul x y = L.mul x z) : y = z := by
  have := congrArg (L.ldiv x) h
  rwa [L.ldiv_mul, L.ldiv_mul] at this

theorem right_cancel {x y z : G} (h : L.mul x z = L.mul y z) : x = y := by
  have := congrArg (fun t => L.rdiv t z) h
  rwa [L.rdiv_mul, L.rdiv_mul] at this

theorem J_inj : Function.Injective L.J := by
  intro x y h
  have := congrArg L.Ji h
  rwa [L.Ji_J, L.Ji_J] at this

theorem Ji_inj : Function.Injective L.Ji := by
  intro x y h
  have := congrArg L.J h
  rwa [L.J_Ji, L.J_Ji] at this

theorem J_c : L.J L.c = L.c := by
  have h := L.mul_J L.c
  rwa [L.left_id] at h

theorem Ji_c : L.Ji L.c = L.c := by
  have h := L.Ji_mul L.c
  rwa [L.right_id] at h

theorem mul_eq_c_iff {x y : G} : L.mul x y = L.c ↔ y = L.J x := by
  constructor
  · intro h; exact L.left_cancel (h.trans (L.mul_J x).symm)
  · intro h; rw [h]; exact L.mul_J x

theorem mul_eq_c_iff_left {x y : G} : L.mul x y = L.c ↔ x = L.Ji y := by
  constructor
  · intro h; exact L.right_cancel (h.trans (L.Ji_mul y).symm)
  · intro h; rw [h]; exact L.Ji_mul y

/-- Squaring identity: `x * x = J⁻¹(J⁻¹(x))`. -/
theorem mul_self_eq_Ji2 (x : G) : L.mul x x = L.Ji (L.Ji x) := by
  have h := L.main_law x L.c
  rw [L.right_id] at h
  exact (L.mul_eq_c_iff_left).mp h

/-- Inverse-step identity: `x * J⁻¹(x) = J(x)`. -/
theorem mul_Ji_eq_J (x : G) : L.mul x (L.Ji x) = L.J x := by
  have h := L.main_law x (L.J x)
  rwa [L.mul_J, L.right_id] at h

/-- Key dual-square identity: `J(x) * (J(x) * J⁻²(x)) = x`. -/
theorem J_mul_J_mul_Ji2 (x : G) : L.mul (L.J x) (L.mul (L.J x) (L.Ji (L.Ji x))) = x := by
  have h1 : L.mul (L.mul (L.J x) (L.mul (L.J x) (L.Ji (L.Ji x)))) x = L.Ji (L.Ji x) := by
    have h := L.main_law (L.J x) (L.Ji (L.Ji x))
    rwa [L.Ji_J] at h
  have h2 : L.mul x x = L.Ji (L.Ji x) := L.mul_self_eq_Ji2 x
  exact L.right_cancel (h1.trans h2.symm)

/-! ### Cycle-Length Lower Bound `≥ 5` for `J` on `G \ {c}` -/

theorem J_no_1cycle {x : G} (h : L.J x = x) : x = L.c := by
  have h1 : L.mul x x = L.c := by
    have hm := L.mul_J x
    rwa [h] at hm
  have hJi : L.Ji x = x := by
    have := congrArg L.Ji h
    rw [L.Ji_J] at this
    exact this.symm
  have h2 : L.mul x x = x := by
    rw [L.mul_self_eq_Ji2, hJi, hJi]
  exact h2.symm.trans h1

theorem J_no_2cycle {x : G} (h : L.J (L.J x) = x) : x = L.c := by
  have hJi2 : L.Ji (L.Ji x) = x := by
    have h1 := congrArg L.Ji h
    rw [L.Ji_J] at h1
    have h2 := congrArg L.Ji h1
    rw [L.Ji_J] at h2
    exact h2.symm
  have hsq : L.mul x x = x := (L.mul_self_eq_Ji2 x).trans hJi2
  exact L.left_cancel (hsq.trans (L.right_id x).symm)

theorem J_no_3cycle {x : G} (h : L.J (L.J (L.J x)) = x) : x = L.c := by
  have h1 : L.J (L.J x) = L.Ji x := by
    have := congrArg L.Ji h
    rwa [L.Ji_J] at this
  have h2 : L.J x = L.Ji (L.Ji x) := by
    have := congrArg L.Ji h1
    rwa [L.Ji_J] at this
  have hsq : L.mul x x = L.J x := (L.mul_self_eq_Ji2 x).trans h2.symm
  have hji : L.mul x (L.Ji x) = L.J x := L.mul_Ji_eq_J x
  have hxji : x = L.Ji x := L.left_cancel (hsq.trans hji.symm)
  have hJx : L.J x = x := by
    have := congrArg L.J hxji
    rwa [L.J_Ji] at this
  exact L.J_no_1cycle hJx

/-- **NEW THEOREM:** `J` has NO 4-cycles on `G \ {c}` (3-line proof via `J(x)*(J(x)*J⁻²(x)) = x`). -/
theorem J_no_4cycle {x : G} (h : L.J (L.J (L.J (L.J x))) = x) : x = L.c := by
  have h1 : L.J (L.J (L.J x)) = L.Ji x := by
    have := congrArg L.Ji h; rwa [L.Ji_J] at this
  have h2 : L.J (L.J x) = L.Ji (L.Ji x) := by
    have := congrArg L.Ji h1; rwa [L.Ji_J] at this
  have h3 := L.J_mul_J_mul_Ji2 x
  rw [← h2, L.mul_J (L.J x), L.right_id] at h3
  exact L.J_no_1cycle h3

/-! ### Left Translations `L_x` (`x ≠ c`) Have No 1-Cycles or 2-Cycles -/

theorem L_no_1cycle {x v : G} (h : L.mul x v = v) : x = L.c :=
  L.right_cancel (h.trans (L.left_id v).symm)

theorem L_no_2cycle {x v : G} (h : L.mul x (L.mul x v) = v) : x = L.c := by
  have h1 := L.main_law x v
  rw [h] at h1
  have hji : L.Ji x = L.c := L.left_cancel (h1.trans (L.right_id v).symm)
  have := congrArg L.J hji
  rwa [L.J_Ji, L.J_c] at this

/-- Every `E25087Loop` defines a model of `Equation20911` via `x ◇ y := y \ x` (and `Equation25087` via `x ∘ y := x \ y`). -/
theorem to_Equation25087 : Equation25087 L.ldiv := by
  intro x y z
  have hsq : L.ldiv z z = L.c := by
    have := L.ldiv_mul z L.c
    rwa [L.right_id] at this
  have hrc : ∀ u, L.ldiv u L.c = L.J u := by
    intro u
    have := L.ldiv_mul u (L.J u)
    rwa [L.mul_J] at this
  let u := L.ldiv x y
  let w := L.ldiv x u
  have hu : L.mul x u = y := L.mul_ldiv x y
  have hw : L.mul x w = u := L.mul_ldiv x u
  have hyw : L.mul y (L.Ji x) = w := by
    rw [← hu, ← hw]
    exact L.main_law x w
  have hld : L.ldiv y w = L.Ji x := by
    have := L.ldiv_mul y (L.Ji x)
    rwa [hyw] at this
  change x = L.ldiv (L.ldiv y w) (L.ldiv z z)
  rw [hld, hsq, hrc, L.J_Ji]

theorem to_Equation20911 : Equation20911 (fun a b => L.ldiv b a) :=
  (e20911_iff_dual_e25087 _).mpr L.to_Equation25087

end E25087Loop

/-! ## Section 3: Exact Reduction from Finite `Equation20911` to `E25087Loop` -/

section FiniteToLoop

variable {n : Nat} {op : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)}

theorem finite_right_injective (h : Equation20911 op) (a : Fin (n + 1)) :
    Function.Injective (fun x => op x a) := by
  have ti : Function.Injective (fun x => op (op (op a x) x) a) := by
    intro u v huv
    change op (op (op a u) u) a = op (op (op a v) v) a at huv
    calc u = op (op a a) (op (op (op a u) u) a) := h u a a
         _ = op (op a a) (op (op (op a v) v) a) := by rw [huv]
         _ = v := (h v a a).symm
  have ts := (fin_injective_iff_surjective _).mp ti
  have rs : Function.Surjective (fun w => op w a) := by
    intro u
    obtain ⟨x, hx⟩ := ts u
    exact ⟨op (op a x) x, hx⟩
  exact (fin_injective_iff_surjective _).mpr rs

theorem finite_left_injective (h : Equation20911 op) (a : Fin (n + 1)) :
    Function.Injective (fun x => op a x) := by
  intro b c ht
  have ls (y : Fin (n + 1)) : Function.Surjective (fun t => op (op y y) t) := fun x =>
    ⟨op (op (op a x) x) a, (h x y a).symm⟩
  have li (y : Fin (n + 1)) : Function.Injective (fun t => op (op y y) t) :=
    (fin_injective_iff_surjective _).mpr (ls y)
  let d (x y : Fin (n + 1)) := Classical.choose (ls x y)
  have ld1 (x y) : op (op x x) (d x y) = y := Classical.choose_spec (ls x y)
  have ld2 (x y) : d x (op (op x x) y) = y := li x (ld1 x (op (op x x) y))
  have rs (y : Fin (n + 1)) : Function.Surjective (fun t => op t y) :=
    (fin_injective_iff_surjective _).mp (finite_right_injective h y)
  have ri (y : Fin (n + 1)) : Function.Injective (fun t => op t y) :=
    finite_right_injective h y
  let r (x y : Fin (n + 1)) := Classical.choose (rs y x)
  have rd1 (x y) : op (r x y) y = x := Classical.choose_spec (rs y x)
  have rd2 (x y) : r (op x y) y = x := ri y (rd1 (op x y) y)
  have p2 (x y z) : op (op x x) (op (op (op y z) z) y) = z := (h z x y).symm
  have p13 (x y z) : d x y = op (op (op z y) y) z :=
    ((congrArg (fun t => d x t) (p2 x z y)).symm).trans (ld2 x _)
  have p18 : r (op a b) c = a :=
    ((congrArg (fun t => r t c) ht.symm).symm).trans (rd2 a c)
  have p37 (x y z) : r (d x y) z = op (op z y) y :=
    ((congrArg (fun t => r t z) (p13 x y z).symm).symm).trans (rd2 _ z)
  have p48 (x y z) : d x y = d z y := (p13 x y a).trans (p13 z y a).symm
  have p57 (x y z) : d x (op (op y y) z) = z := (p48 y _ x).symm.trans (ld2 y z)
  have p154 (x y z) : r x y = op (op y (op (op z z) x)) (op (op z z) x) :=
    ((congrArg (fun t => r t y) (p57 a z x)).symm).trans (p37 a _ y)
  have p1148 (x y z) : r (r x y) (op (op z z) x) = op y (op (op z z) x) :=
    ((congrArg (fun t => r t _) (p154 x y z).symm).symm).trans (rd2 _ _)
  have p1586 (x y z) : r x (op (op y y) (op x z)) = op z (op (op y y) (op x z)) :=
    ((congrArg (fun t => r t _) (rd2 x z)).symm).trans (p1148 (op x z) z y)
  have p1587 (x) : op c (op (op x x) (op a b)) = op b (op (op x x) (op a b)) :=
    ((p1586 a x b).symm.trans (((congrArg (fun t => r t _) p18).symm).trans (p1148 (op a b) c x))).symm
  have p3757 : c = b :=
    ((rd2 b _).symm.trans (((congrArg (fun t => r t _) (p1587 a)).symm).trans (rd2 c _))).symm
  exact p3757.symm

theorem finite_common_square (h : Equation20911 op) :
    ∀ a b : Fin (n + 1), op a a = op b b := by
  intro a b
  let p := fun x => op (op (op a x) x) a
  have pi : Function.Injective p := by
    intro u v huv
    exact (h u a a).trans ((congrArg (fun t => op (op a a) t) huv).trans (h v a a).symm)
  obtain ⟨x, hx⟩ := (fin_injective_iff_surjective p).mp pi a
  have ha : x = op (op a a) a := by have hh := h x a a; change x = op (op a a) (p x) at hh; rwa [hx] at hh
  have hb : x = op (op b b) a := by have hh := h x b a; change x = op (op b b) (p x) at hh; rwa [hx] at hh
  exact finite_right_injective h a (ha.symm.trans hb)

theorem finite_right_identity (h : Equation20911 op) (a : Fin (n + 1)) :
    ∀ x : Fin (n + 1), op x (op a a) = x := by
  let c := op a a
  have hs (x) : op x x = c := finite_common_square h x a
  let t := fun x => op (op c x) x
  have ht (x) : op c (t x) = x := by
    have hh := (h x a x).symm
    change op c (op (op (op x x) x) x) = x at hh
    rwa [hs x] at hh
  have ti : Function.Injective t := by
    intro u v huv
    exact (ht u).symm.trans ((congrArg (fun s => op c s) huv).trans (ht v))
  intro x
  obtain ⟨u, hu⟩ := (fin_injective_iff_surjective t).mp ti x
  have hc : op (t u) c = t u := finite_left_injective h c ((h u a c).symm.trans (ht u).symm)
  change op x c = x
  rwa [hu] at hc

/-- **EXACT FINITE REDUCTION:** Every finite nonempty model of `Equation20911` yields an `E25087Loop`. -/
noncomputable def finite_E20911_to_E25087Loop (h : Equation20911 op) :
    E25087Loop (Fin (n + 1)) := by
  let a0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let c : Fin (n + 1) := op a0 a0
  have hsq : ∀ x, op x x = c := fun x => finite_common_square h x a0
  have hrid : ∀ x, op x c = x := finite_right_identity h a0
  -- Dual op `p x y := op y x` satisfies `E25087`:
  --   p x x = c, p c x = x, p (p y (p x (p x y))) c = x
  have p_li (x) : Function.Injective (fun y => op y x) := finite_right_injective h x
  have p_ls (x) : Function.Surjective (fun y => op y x) := (fin_injective_iff_surjective _).mp (p_li x)
  let mul (x y : Fin (n + 1)) : Fin (n + 1) := Classical.choose (p_ls x y)
  have h_op_mul (x y) : op (mul x y) x = y := Classical.choose_spec (p_ls x y)
  have h_mul_op (x y) : mul x (op y x) = y := p_li x (h_op_mul x (op y x))
  have mul_li (x) : Function.Injective (fun y => mul x y) := by
    intro y₁ y₂ heq
    have := congrArg (fun t => op t x) heq
    rwa [h_op_mul, h_op_mul] at this
  have mul_ri (y) : Function.Injective (fun x => mul x y) := by
    intro x₁ x₂ heq
    change mul x₁ y = mul x₂ y at heq
    have h1 := h_op_mul x₁ y
    have h2 := h_op_mul x₂ y
    rw [heq] at h1
    exact finite_left_injective h (mul x₂ y) (h1.trans h2.symm)
  have mul_rs (y) : Function.Surjective (fun x => mul x y) := (fin_injective_iff_surjective _).mp (mul_ri y)
  let rdiv (z y : Fin (n + 1)) := Classical.choose (mul_rs y z)
  have h_mul_rdiv (z y) : mul (rdiv z y) y = z := Classical.choose_spec (mul_rs y z)
  have h_rdiv_mul (x y) : rdiv (mul x y) y = x := mul_ri y (h_mul_rdiv (mul x y) y)
  let J (x : Fin (n + 1)) := op c x
  have J_inj : Function.Injective J := finite_left_injective h c
  have J_surj : Function.Surjective J := (fin_injective_iff_surjective J).mp J_inj
  let Ji (x : Fin (n + 1)) := Classical.choose (J_surj x)
  have hJ_Ji (x) : J (Ji x) = x := Classical.choose_spec (J_surj x)
  have hJi_J (x) : Ji (J x) = x := J_inj (hJ_Ji (J x))
  refine
    { mul := mul
      ldiv := fun x y => op y x
      rdiv := rdiv
      c := c
      J := J
      Ji := Ji
      left_id := fun x => by
        have := h_mul_op c x
        rwa [hrid x] at this
      right_id := fun x => by
        have := h_mul_op x x
        rwa [hsq x] at this
      ldiv_mul := h_op_mul
      mul_ldiv := h_mul_op
      rdiv_mul := h_rdiv_mul
      mul_rdiv := h_mul_rdiv
      J_Ji := hJ_Ji
      Ji_J := hJi_J
      mul_J := fun x => by
        have := h_mul_op x c
        exact this
      Ji_mul := fun x => by
        have h1 : op c (Ji x) = x := hJ_Ji x
        have h2 := h_mul_op (Ji x) c
        rwa [h1] at h2
      main_law := fun x v => by
        -- Let u = mul x v, w = mul x u. Then op u x = v and op w x = u.
        -- By E20911 (h x a0 w): op c (op (op (op w x) x) w) = x,
        -- i.e. J (op v w) = x, so op v w = Ji x, hence mul w (Ji x) = v!
        let u := mul x v
        let w := mul x u
        have hu : op u x = v := h_op_mul x v
        have hw : op w x = u := h_op_mul x u
        have heq : op c (op (op (op w x) x) w) = x := (h x a0 w).symm
        rw [hw, hu] at heq
        have hvw : op v w = Ji x := J_inj (heq.trans (hJ_Ji x).symm)
        have := h_mul_op w v
        rwa [hvw] at this }

end FiniteToLoop

/-- **COROLLARY:** No nontrivial finite model of `Equation20911` has order `2, 3, 4, or 5`
    (since `J` fixes `c` and has no cycles of length 1, 2, 3, or 4 on `G \ {c}`). -/
theorem no_model_le_5 {m : Nat} (hm : m ≤ 5) {op : Fin m → Fin m → Fin m} (h : Equation20911 op) :
    ∀ x y : Fin m, x = y := by
  cases m with
  | zero => intro x; exact Fin.elim0 x
  | succ k =>
    let L := finite_E20911_to_E25087Loop h
    have all_eq_c : ∀ x : Fin (k + 1), x = L.c := by
      intro x
      by_cases hxc : x = L.c
      · exact hxc
      · exfalso
        have hne : x ≠ L.c := hxc
        let s0 := x
        let s1 := L.J s0
        let s2 := L.J s1
        let s3 := L.J s2
        let s4 := L.J s3
        have hne0 : s0 ≠ L.c := hne
        have hne1 : s1 ≠ L.c := fun heq => hne0 (L.J_inj (heq.trans L.J_c.symm))
        have hne2 : s2 ≠ L.c := fun heq => hne1 (L.J_inj (heq.trans L.J_c.symm))
        have hne3 : s3 ≠ L.c := fun heq => hne2 (L.J_inj (heq.trans L.J_c.symm))
        have hne4 : s4 ≠ L.c := fun heq => hne3 (L.J_inj (heq.trans L.J_c.symm))
        have h01 : s0 ≠ s1 := fun heq => hne0 (L.J_no_1cycle heq.symm)
        have h02 : s0 ≠ s2 := fun heq => hne0 (L.J_no_2cycle heq.symm)
        have h03 : s0 ≠ s3 := fun heq => hne0 (L.J_no_3cycle heq.symm)
        have h04 : s0 ≠ s4 := fun heq => hne0 (L.J_no_4cycle heq.symm)
        have h12 : s1 ≠ s2 := fun heq => h01 (L.J_inj heq)
        have h13 : s1 ≠ s3 := fun heq => h02 (L.J_inj heq)
        have h14 : s1 ≠ s4 := fun heq => h03 (L.J_inj heq)
        have h23 : s2 ≠ s3 := fun heq => h12 (L.J_inj heq)
        have h24 : s2 ≠ s4 := fun heq => h13 (L.J_inj heq)
        have h34 : s3 ≠ s4 := fun heq => h23 (L.J_inj heq)
        have : ∀ a b c d e f : Fin (k + 1),
            a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
            b ≠ c → b ≠ d → b ≠ e → b ≠ f →
            c ≠ d → c ≠ e → c ≠ f →
            d ≠ e → d ≠ f → e ≠ f → False := by
          intro a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
          have ha : a.val < 5 := Nat.lt_of_lt_of_le a.isLt hm
          have hb : b.val < 5 := Nat.lt_of_lt_of_le b.isLt hm
          have hc : c.val < 5 := Nat.lt_of_lt_of_le c.isLt hm
          have hd : d.val < 5 := Nat.lt_of_lt_of_le d.isLt hm
          have he : e.val < 5 := Nat.lt_of_lt_of_le e.isLt hm
          have hf : f.val < 5 := Nat.lt_of_lt_of_le f.isLt hm
          have vab : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
          have vac : a.val ≠ c.val := fun hv => hac (Fin.ext hv)
          have vad : a.val ≠ d.val := fun hv => had (Fin.ext hv)
          have vae : a.val ≠ e.val := fun hv => hae (Fin.ext hv)
          have vaf : a.val ≠ f.val := fun hv => haf (Fin.ext hv)
          have vbc : b.val ≠ c.val := fun hv => hbc (Fin.ext hv)
          have vbd : b.val ≠ d.val := fun hv => hbd (Fin.ext hv)
          have vbe : b.val ≠ e.val := fun hv => hbe (Fin.ext hv)
          have vbf : b.val ≠ f.val := fun hv => hbf (Fin.ext hv)
          have vcd : c.val ≠ d.val := fun hv => hcd (Fin.ext hv)
          have vce : c.val ≠ e.val := fun hv => hce (Fin.ext hv)
          have vcf : c.val ≠ f.val := fun hv => hcf (Fin.ext hv)
          have vde : d.val ≠ e.val := fun hv => hde (Fin.ext hv)
          have vdf : d.val ≠ f.val := fun hv => hdf (Fin.ext hv)
          have vef : e.val ≠ f.val := fun hv => hef (Fin.ext hv)
          omega
        exact this L.c s0 s1 s2 s3 s4
          (Ne.symm hne0) (Ne.symm hne1) (Ne.symm hne2) (Ne.symm hne3) (Ne.symm hne4)
          h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    intro x y
    exact (all_eq_c x).trans (all_eq_c y).symm

/-! ## Section 4: Fixed-Point Submodel & `J`-Automorphism Minimum-Cycle Theorems -/

section Submodels

/-- Fixed points of any magma automorphism form a submodel of `Equation20911`. -/
theorem fix_aut_submodel {G : Type} (op : G → G → G) (h : Equation20911 op)
    (σ : G → G) (hσ : ∀ x y, σ (op x y) = op (σ x) (σ y)) :
    let Fix := {x : G // σ x = x}
    let opFix : Fix → Fix → Fix := fun x y => ⟨op x.val y.val, by rw [hσ, x.property, y.property]⟩
    Equation20911 opFix := by
  intro Fix opFix x y z
  apply Subtype.ext
  exact h x.val y.val z.val

/-- Iterated function application `f^[m] x`. -/
def iter {G : Type} (f : G → G) : Nat → G → G
  | 0, x => x
  | m + 1, x => f (iter f m x)

theorem iter_aut {G : Type} (op : G → G → G) (σ : G → G)
    (hσ : ∀ x y, σ (op x y) = op (σ x) (σ y)) (m : Nat) :
    ∀ x y, iter σ m (op x y) = op (iter σ m x) (iter σ m y) := by
  induction m with
  | zero => intro x y; rfl
  | succ k ih => intro x y; simp only [iter, ih, hσ]

private theorem iter_fix {G : Type} (f : G → G) (c : G) (hc : f c = c) :
    ∀ m, iter f m c = c
  | 0 => rfl
  | k + 1 => by simp only [iter, iter_fix f c hc k, hc]

private theorem iter_comm {G : Type} (f : G → G) :
    ∀ m x, iter f m (f x) = f (iter f m x)
  | 0, _ => rfl
  | k + 1, x => by simp only [iter, iter_comm f k x]

/-- If `J` is an automorphism of an `E25087Loop`, then for any `m : Nat`,
    `{x : G // J^[m] x = x}` is a sub-`E25087Loop`!
    Hence in a minimal nontrivial finite model with `J ∈ Aut(G)`, all non-`c` cycles of `J` have equal length. -/
def J_aut_fix_subloop {G : Type} (L : E25087Loop G)
    (hJaut : ∀ x y, L.J (L.mul x y) = L.mul (L.J x) (L.J y)) (m : Nat) :
    E25087Loop {x : G // iter L.J m x = x} := by
  have hJiter_mul : ∀ x y, iter L.J m (L.mul x y) = L.mul (iter L.J m x) (iter L.J m y) :=
    iter_aut L.mul L.J hJaut m
  have hJiter_c : iter L.J m L.c = L.c := iter_fix L.J L.c L.J_c m
  have hJiter_J : ∀ x, iter L.J m (L.J x) = L.J (iter L.J m x) := iter_comm L.J m
  have hJiter_Ji : ∀ x, iter L.J m (L.Ji x) = L.Ji (iter L.J m x) := by
    intro x
    apply L.J_inj
    rw [← hJiter_J, L.J_Ji, L.J_Ji]
  have hJiter_ldiv : ∀ x y, iter L.J m (L.ldiv x y) = L.ldiv (iter L.J m x) (iter L.J m y) := by
    intro x y
    apply L.left_cancel (x := iter L.J m x)
    rw [← hJiter_mul, L.mul_ldiv, L.mul_ldiv]
  have hJiter_rdiv : ∀ x y, iter L.J m (L.rdiv x y) = L.rdiv (iter L.J m x) (iter L.J m y) := by
    intro x y
    apply L.right_cancel (z := iter L.J m y)
    rw [← hJiter_mul, L.mul_rdiv, L.mul_rdiv]
  exact
    { mul := fun x y => ⟨L.mul x.1 y.1, by rw [hJiter_mul, x.2, y.2]⟩
      ldiv := fun x y => ⟨L.ldiv x.1 y.1, by rw [hJiter_ldiv, x.2, y.2]⟩
      rdiv := fun x y => ⟨L.rdiv x.1 y.1, by rw [hJiter_rdiv, x.2, y.2]⟩
      c := ⟨L.c, hJiter_c⟩
      J := fun x => ⟨L.J x.1, by rw [hJiter_J, x.2]⟩
      Ji := fun x => ⟨L.Ji x.1, by rw [hJiter_Ji, x.2]⟩
      left_id := fun x => Subtype.ext (L.left_id x.1)
      right_id := fun x => Subtype.ext (L.right_id x.1)
      ldiv_mul := fun x y => Subtype.ext (L.ldiv_mul x.1 y.1)
      mul_ldiv := fun x y => Subtype.ext (L.mul_ldiv x.1 y.1)
      rdiv_mul := fun x y => Subtype.ext (L.rdiv_mul x.1 y.1)
      mul_rdiv := fun x y => Subtype.ext (L.mul_rdiv x.1 y.1)
      J_Ji := fun x => Subtype.ext (L.J_Ji x.1)
      Ji_J := fun x => Subtype.ext (L.Ji_J x.1)
      mul_J := fun x => Subtype.ext (L.mul_J x.1)
      Ji_mul := fun x => Subtype.ext (L.Ji_mul x.1)
      main_law := fun x v => Subtype.ext (L.main_law x.1 v.1) }

end Submodels

/-! ## Section 5: Finite-Sum Obstructions (1-Orbit Abelian & `J`-Automorphism Cycles) -/

section FiniteSumObstructions

/-- Self-contained finite abelian group structure (no Mathlib required). -/
structure FinAbGroup (m : Nat) where
  add : Fin m → Fin m → Fin m
  neg : Fin m → Fin m
  zero : Fin m
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  zero_add  : ∀ a, add zero a = a
  neg_add   : ∀ a, add (neg a) a = zero

namespace FinAbGroup

variable {m : Nat} (A : FinAbGroup m)

theorem add_zero (a : Fin m) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem add_neg (a : Fin m) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

theorem add_left_cancel {a b c : Fin m} (h : A.add a b = A.add a c) : b = c := by
  have := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at this

theorem neg_neg (a : Fin m) : A.neg (A.neg a) = a := by
  apply A.add_left_cancel (a := A.neg a)
  rw [A.add_neg, A.neg_add]

theorem neg_add_distrib (a b : Fin m) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply A.add_left_cancel (a := A.add a b)
  rw [A.add_neg]
  symm
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add a (A.add b (A.add (A.neg a) (A.neg b))) := A.add_assoc a b _
    _ = A.add a (A.add (A.neg a) (A.add b (A.neg b))) := by
          congr 1
          rw [← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc]
    _ = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := (A.add_assoc a (A.neg a) _).symm
    _ = A.add A.zero A.zero := by rw [A.add_neg, A.add_neg]
    _ = A.zero := A.zero_add A.zero

/-- Sum of `f : Fin k → Fin m` in the finite abelian group `A`. -/
def sum : ∀ {k : Nat}, (Fin k → Fin m) → Fin m
  | 0, _ => A.zero
  | k + 1, f => A.add (sum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

theorem sum_congr {k : Nat} {f g : Fin k → Fin m} (h : ∀ i, f i = g i) :
    A.sum f = A.sum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sum, h]

theorem sum_add {k : Nat} (f g : Fin k → Fin m) :
    A.sum (fun i => A.add (f i) (g i)) = A.add (A.sum f) (A.sum g) := by
  induction k with
  | zero => simp [sum, A.zero_add]
  | succ k ih =>
    simp only [sum, ih]
    -- (s1 + s2) + (a + b) = (s1 + a) + (s2 + b)
    rw [A.add_assoc, A.add_assoc]
    congr 1
    rw [← A.add_assoc, A.add_comm (A.sum (fun i : Fin k => g _)), A.add_assoc]

theorem sum_neg {k : Nat} (f : Fin k → Fin m) :
    A.sum (fun i => A.neg (f i)) = A.neg (A.sum f) := by
  induction k with
  | zero =>
    simp only [sum]
    apply A.add_left_cancel (a := A.zero)
    rw [A.add_neg, A.zero_add]
  | succ k ih =>
    simp only [sum, ih, A.neg_add_distrib]

/-- Replacing one entry in a sum adjusts it by the difference. -/
theorem sum_update {k : Nat} (f : Fin k → Fin m) (j : Fin k) (v : Fin m) :
    A.add (A.sum (fun i => if i = j then v else f i)) (f j) = A.add (A.sum f) v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sum]
    by_cases hj : j.val = k
    · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst hjeq
      have hpre : A.sum (fun i : Fin k => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                = A.sum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply A.sum_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
          fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
        simp [hne]
      rw [hpre]
      simp only [ite_true]
      rw [A.add_assoc, A.add_comm v, ← A.add_assoc]
    · have hjlt : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j :=
        fun heq => hj (congrArg Fin.val heq).symm
      simp only [hne_last, ite_false]
      have hpre : A.sum (fun i : Fin k => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                = A.sum (fun i : Fin k => if i = j' then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply A.sum_congr
        intro i
        by_cases hi : i = j'
        · have heq1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j :=
            Fin.ext (congrArg (fun t : Fin k => t.val) hi)
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h heq1)),
              ite_eq_left_iff.mpr (fun h => False.elim (h hi))]
        · have hne1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j :=
            fun heq => hi (Fin.ext (congrArg (fun t : Fin (k + 1) => t.val) heq))
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hne1 h)),
              ite_eq_right_iff.mpr (fun h => False.elim (hi h))]
      rw [hpre]
      have hih := ih (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) j'
      have hfj : f ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩ = f j := rfl
      rw [hfj] at hih
      -- (S' + last) + f j = (S' + f j) + last = (S + v) + last = (S + last) + v
      calc A.add (A.add (A.sum (fun i : Fin k => if i = j' then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f ⟨k, Nat.lt_succ_self k⟩)) (f j)
          = A.add (A.add (A.sum (fun i : Fin k => if i = j' then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f j)) (f ⟨k, Nat.lt_succ_self k⟩) := by
              rw [A.add_assoc, A.add_comm (f ⟨k, _⟩), ← A.add_assoc]
        _ = A.add (A.add (A.sum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) v)
                  (f ⟨k, Nat.lt_succ_self k⟩) := by rw [hih]
        _ = A.add (A.add (A.sum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨k, Nat.lt_succ_self k⟩)) v := by
              rw [A.add_assoc, A.add_comm v, ← A.add_assoc]

theorem sum_swap {k : Nat} (f : Fin k → Fin m) (a b : Fin k) :
    A.sum (fun i => f (swapFin a b i)) = A.sum f := by
  by_cases hab : a = b
  · subst hab
    apply A.sum_congr; intro i
    by_cases hia : i = a
    · subst hia; simp [swapFin]
    · simp [swapFin, hia]
  · let g : Fin k → Fin m := fun i => if i = a then f b else f i
    have h1 : A.add (A.sum g) (f a) = A.add (A.sum f) (f b) := A.sum_update f a (f b)
    have h2 : (fun i => f (swapFin a b i)) = (fun i => if i = b then f a else g i) := by
      funext i
      by_cases hib : i = b
      · subst hib; simp [swapFin, Ne.symm hab]
      · by_cases hia : i = a
        · subst hia; simp [swapFin, g, hab]
        · simp [swapFin, g, hia, hib]
    have h3 : A.add (A.sum (fun i => f (swapFin a b i))) (g b) = A.add (A.sum g) (f a) := by
      rw [h2]; exact A.sum_update g b (f a)
    have hgb : g b = f b := by simp [g]
    rw [hgb, h1] at h3
    apply A.add_left_cancel (a := f b)
    rw [A.add_comm (f b), A.add_comm (f b)]
    exact h3

/-- Reindexing invariance of finite sums under ANY bijection `σ : Fin k → Fin k`. -/
theorem sum_reindex {m : Nat} (A : FinAbGroup m) : ∀ {k : Nat} (f : Fin k → Fin m) (σ : Fin k → Fin k),
    Function.Injective σ → A.sum (fun i => f (σ i)) = A.sum f
  | 0, _, _, _ => rfl
  | k + 1, f, σ, hσ_inj => by
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hσ_surj : Function.Surjective σ := (fin_injective_iff_surjective σ).mp hσ_inj
    obtain ⟨j, hj⟩ := hσ_surj last
    let τ : Fin (k + 1) → Fin (k + 1) := fun i => σ (swapFin j last i)
    have hsum_eq : A.sum (fun i => f (τ i)) = A.sum (fun i => f (σ i)) :=
      A.sum_swap (fun i => f (σ i)) j last
    rw [← hsum_eq]
    have hτ_inj : Function.Injective τ := fun x y h => swapFin_inj j last (hσ_inj h)
    have hτ_last : τ last = last := by
      have : swapFin j last last = j := by
        unfold swapFin
        by_cases hjl : last = j
        · simp [hjl]
        · simp [hjl]
      simp [τ, this, hj]
    have hτ_lt : ∀ i : Fin k, (τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < k := by
      intro i
      have hne : τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq
        have := hτ_inj (heq.trans hτ_last.symm)
        exact Nat.ne_of_lt i.isLt (congrArg (fun t : Fin (k + 1) => t.val) this)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ _).isLt) (fun hv => hne (Fin.ext hv))
    let τ' : Fin k → Fin k := fun i => ⟨(τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩
    have hτ'_inj : Function.Injective τ' := by
      intro x y h
      have hval : (τ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = (τ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
        congrArg (fun t : Fin k => t.val) h
      have h1 : τ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = τ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
        Fin.ext hval
      exact Fin.ext (congrArg (fun t : Fin (k + 1) => t.val) (hτ_inj h1))
    simp only [sum]
    have hpre : A.sum (fun i : Fin k => f (τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              = A.sum (fun i : Fin k => f ⟨(τ' i).val, Nat.lt_succ_of_lt (τ' i).isLt⟩) := by
      apply A.sum_congr; intro i; rfl
    rw [hpre, hτ_last]
    congr 1
    exact FinAbGroup.sum_reindex A (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) τ' hτ'_inj

/-- Sum of all elements `S = ∑_{x ∈ A} x` satisfies `S + S = 0`! -/
theorem sum_all_order_le_2 :
    let S := A.sum (fun x : Fin m => x)
    A.add S S = A.zero := by
  intro S
  have hneg_inj : Function.Injective A.neg := by
    intro x y h
    have := congrArg A.neg h
    rwa [A.neg_neg, A.neg_neg] at this
  have h1 : A.sum (fun x : Fin m => A.neg x) = S := A.sum_reindex (fun x => x) A.neg hneg_inj
  have h2 : A.sum (fun x : Fin m => A.neg x) = A.neg S := A.sum_neg (fun x => x)
  have h3 : S = A.neg S := h1.symm.trans h2
  calc A.add S S = A.add S (A.neg S) := by rw [← h3]
               _ = A.zero := A.add_neg S

end FinAbGroup

/-- **NEW THEOREM (1-Orbit Abelian Obstruction):**
    NO finite abelian group `A` of ANY order `m ≥ 1` can act regularly on `G \ {c}` by automorphisms
    of a finite model of `E20911` (in fact, of ANY finite loop with `J` having no 1- or 2-cycles!).
    Proof (5 lines via `FinAbGroup.sum`):
      `g(u) = f(u) - u` is a bijection `A \ {a} → A \ {0}` extended by `a ↦ 0`.
      Summing `f(u) = u + g(u)` over all `u ∈ A` (setting `f(a) = 0, g(a) = 0`) yields `S + a = S + S`,
      so `a = S`, hence `a + a = S + S = 0`, contradicting `ord(a) ≥ 3` (`J_no_2cycle`)! -/
theorem no_1orbit_abelian_E25087Loop {m : Nat} (A : FinAbGroup m)
    (L : E25087Loop (Option (Fin m)))
    (hc : L.c = none)
    (h_equiv : ∀ (h : Fin m) (x y : Option (Fin m)),
      L.mul (x.map (A.add h)) (y.map (A.add h)) = (L.mul x y).map (A.add h)) :
    m = 0 := by
  cases m with
  | zero => rfl
  | succ k =>
    -- Let `a` be the element such that `L.J (some A.zero) = some a`!
    have hJ0_ne : L.J (some A.zero) ≠ none := by
      intro hnone
      have := L.J_inj (hnone.trans (hc.symm.trans L.J_c.symm))
      rw [hc] at this
      cases this
    cases hJa : L.J (some A.zero) with
    | none => exact False.elim (hJ0_ne hJa)
    | some a =>
      have hJx : ∀ x : Fin (k + 1), L.J (some x) = some (A.add x a) := by
        intro x
        have h1 := h_equiv x (some A.zero) (some a)
        simp only [Option.map_some, A.add_zero] at h1
        have h2 : L.mul (some A.zero) (some a) = none := by
          rw [← hJa, L.mul_J, hc]
        rw [h2] at h1
        simp only [Option.map_none] at h1
        rw [← hc] at h1
        exact (L.mul_eq_c_iff.mp h1).symm
      have hmul_some : ∀ u : Fin (k + 1), u ≠ a → ∃ y : Fin (k + 1), L.mul (some A.zero) (some u) = some y := by
        intro u hne
        cases hm : L.mul (some A.zero) (some u) with
        | none =>
          rw [← hc] at hm
          have := L.mul_eq_c_iff.mp hm
          rw [hJa] at this
          exact False.elim (hne (Option.some.inj this))
        | some y => exact ⟨y, rfl⟩
      let f : Fin (k + 1) → Fin (k + 1) := fun u =>
        if h : u = a then A.zero else Classical.choose (hmul_some u h)
      have hf_spec' : ∀ u (hu : u ≠ a), L.mul (some A.zero) (some u) = some (f u) := by
        intro u hu
        have hfu : f u = Classical.choose (hmul_some u hu) := by simp [f, hu]
        rw [hfu]
        exact Classical.choose_spec (hmul_some u hu)
      have hf_ne_zero : ∀ u, u ≠ a → f u ≠ A.zero := by
        intro u hu hf0
        have h1 := hf_spec' u hu
        rw [hf0] at h1
        have h2 : L.mul (some A.zero) none = some A.zero := by rw [← hc, L.right_id]
        have h3 := L.left_cancel (h1.trans h2.symm)
        cases h3
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ heq
        by_cases h1 : u₁ = a <;> by_cases h2 : u₂ = a
        · exact h1.trans h2.symm
        · exfalso
          have : f u₁ = A.zero := by simp [f, h1]
          rw [this] at heq; exact hf_ne_zero u₂ h2 heq.symm
        · exfalso
          have : f u₂ = A.zero := by simp [f, h2]
          rw [this] at heq; exact hf_ne_zero u₁ h1 heq
        · have e1 := hf_spec' u₁ h1
          have e2 := hf_spec' u₂ h2
          rw [heq] at e1
          exact Option.some.inj (L.left_cancel (e1.trans e2.symm))
      let g : Fin (k + 1) → Fin (k + 1) := fun u =>
        if u = a then A.zero else A.add (f u) (A.neg u)
      have hg_ne_zero : ∀ u, u ≠ a → g u ≠ A.zero := by
        intro u hu hg0
        have hgu : g u = A.add (f u) (A.neg u) := by simp [g, hu]
        rw [hgu] at hg0
        have hfu : f u = u := by
          have := congrArg (fun t => A.add t u) hg0
          rw [A.add_assoc, A.neg_add, A.add_zero, A.zero_add] at this
          exact this
        have h1 := hf_spec' u hu
        rw [hfu] at h1
        have h2 : L.mul none (some u) = some u := by rw [← hc, L.left_id]
        have h3 := L.right_cancel (h1.trans h2.symm)
        cases h3
      have hg_inj : Function.Injective g := by
        intro u₁ u₂ heq
        by_cases h1 : u₁ = a <;> by_cases h2 : u₂ = a
        · exact h1.trans h2.symm
        · exfalso
          have : g u₁ = A.zero := by simp [g, h1]
          rw [this] at heq; exact hg_ne_zero u₂ h2 heq.symm
        · exfalso
          have : g u₂ = A.zero := by simp [g, h2]
          rw [this] at heq; exact hg_ne_zero u₁ h1 heq
        · have hg1 : g u₁ = A.add (f u₁) (A.neg u₁) := by simp [g, h1]
          have hg2 : g u₂ = A.add (f u₂) (A.neg u₂) := by simp [g, h2]
          rw [hg1, hg2] at heq
          have he1 := h_equiv (A.neg u₁) (some A.zero) (some u₁)
          rw [hf_spec' u₁ h1] at he1
          simp only [Option.map_some, A.add_zero, A.neg_add] at he1
          have he2 := h_equiv (A.neg u₂) (some A.zero) (some u₂)
          rw [hf_spec' u₂ h2] at he2
          simp only [Option.map_some, A.add_zero, A.neg_add] at he2
          rw [A.add_comm (A.neg u₁)] at he1
          rw [A.add_comm (A.neg u₂)] at he2
          rw [heq] at he1
          have hneg : A.neg u₁ = A.neg u₂ := Option.some.inj (L.right_cancel (he1.trans he2.symm))
          have := congrArg A.neg hneg
          rwa [A.neg_neg, A.neg_neg] at this
      let S := A.sum (fun u : Fin (k + 1) => u)
      have hsum_f : A.sum f = S := FinAbGroup.sum_reindex A (fun x => x) f hf_inj
      have hsum_g : A.sum g = S := FinAbGroup.sum_reindex A (fun x => x) g hg_inj
      have hpoint : ∀ u : Fin (k + 1), f u = A.add (g u) (if u = a then A.zero else u) := by
        intro u
        by_cases hu : u = a
        · simp [f, g, hu, A.zero_add]
        · have hgu : g u = A.add (f u) (A.neg u) := by simp [g, hu]
          simp only [hu, ite_false]
          rw [hgu, A.add_assoc, A.neg_add, A.add_zero]
      have hsum_eq : A.sum f = A.add (A.sum g) (A.sum (fun u => if u = a then A.zero else u)) := by
        rw [← A.sum_add]
        exact A.sum_congr hpoint
      rw [hsum_f, hsum_g] at hsum_eq
      have hrem : A.sum (fun u => if u = a then A.zero else u) = A.zero := by
        apply A.add_left_cancel (a := S)
        rw [A.add_zero]
        exact hsum_eq.symm
      have hupd := A.sum_update (fun u : Fin (k + 1) => u) a A.zero
      rw [hrem, A.zero_add, A.add_zero] at hupd
      have ha2 : A.add a a = A.zero := by
        rw [hupd]
        exact A.sum_all_order_le_2
      have hJ2 : L.J (L.J (some A.zero)) = some A.zero := by
        rw [hJa, hJx a, ha2]
      have hcontra := L.J_no_2cycle hJ2
      rw [hc] at hcontra
      cases hcontra

/-! ### General Finite-Loop `J`-Automorphism Equal-Cycle Obstruction -/

/-- Additive cyclic group `Fin m` (`m ≥ 1`). -/
def cyclicAbGroup (m : Nat) (hm : 0 < m) : FinAbGroup m where
  add := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg := fun a => ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  zero := ⟨0, hm⟩
  add_assoc := fun a b c => Fin.ext (by simp [Nat.add_assoc])
  add_comm := fun a b => Fin.ext (by simp [Nat.add_comm])
  zero_add := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  neg_add := fun a => Fin.ext (by
    show ((m - a.val % m) % m + a.val) % m = 0
    have hlt : a.val < m := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    by_cases ha : a.val = 0
    · simp [ha]
    · have h1 : m - a.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero ha)
      rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self])

/-- Arithmetic consequences of our `J`-automorphism equal-cycle sum congruence
    `m ∣ k * (k * (m * (m - 1) / 2) + 1)`: rules out `k ∈ {1, 2, 4}` for ALL `m ≥ 5`,
    and forces `m = 6` when `k = 3` and `m ≥ 5`! -/
theorem equal_cycle_congruence_rules_out_k124 (k m : Nat) (hm : m ≥ 5)
    (hcong : (k * (k * (m * (m - 1) / 2) + 1)) % m = 0) :
    k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 4 ∧ (k = 3 → m = 6) := by
  have hSm2 : (2 * (m * (m - 1) / 2)) % m = 0 := by
    have hdiv : 2 ∣ m * (m - 1) := by
      by_cases hpar : m % 2 = 0
      · refine ⟨(m / 2) * (m - 1), ?_⟩
        calc m * (m - 1) = (2 * (m / 2)) * (m - 1) := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)]
                       _ = 2 * ((m / 2) * (m - 1)) := Nat.mul_assoc 2 _ _
      · have hpar1 : (m - 1) % 2 = 0 := by omega
        refine ⟨m * ((m - 1) / 2), ?_⟩
        calc m * (m - 1) = m * (2 * ((m - 1) / 2)) := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar1)]
                       _ = 2 * (m * ((m - 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    have hmul : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' hdiv
    rw [hmul, Nat.mul_mod_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk; subst hk
    have h2 : (2 * (1 * (1 * (m * (m - 1) / 2) + 1))) % m = 0 := by
      rw [Nat.mul_mod, hcong]; simp
    have hsimp : 2 * (1 * (1 * (m * (m - 1) / 2) + 1)) = 2 * (m * (m - 1) / 2) + 2 := by omega
    rw [hsimp, Nat.add_mod, hSm2] at h2
    have : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    simp [this] at h2
  · intro hk; subst hk
    have hsimp : 2 * (2 * (m * (m - 1) / 2) + 1) = 2 * (2 * (m * (m - 1) / 2)) + 2 := by omega
    rw [hsimp, Nat.add_mod, Nat.mul_mod 2, hSm2] at hcong
    have : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    simp [this] at hcong
  · intro hk; subst hk
    have hsimp : 4 * (4 * (m * (m - 1) / 2) + 1) = 8 * (2 * (m * (m - 1) / 2)) + 4 := by omega
    rw [hsimp, Nat.add_mod, Nat.mul_mod 8, hSm2] at hcong
    have : 4 % m = 4 := Nat.mod_eq_of_lt (by omega)
    simp [this] at hcong
  · intro hk; subst hk
    have h2 : (2 * (3 * (3 * (m * (m - 1) / 2) + 1))) % m = 0 := by
      rw [Nat.mul_mod, hcong]; simp
    have hsimp : 2 * (3 * (3 * (m * (m - 1) / 2) + 1)) = 9 * (2 * (m * (m - 1) / 2)) + 6 := by omega
    rw [hsimp, Nat.add_mod, Nat.mul_mod 9, hSm2] at h2
    simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at h2
    have hdvd : m ∣ 6 := Nat.dvd_of_mod_eq_zero h2
    have hle : m ≤ 6 := Nat.le_of_dvd (by omega) hdvd
    have hne5 : m ≠ 5 := by
      intro h5; subst h5; simp at h2
    omega

end FiniteSumObstructions

end E20911

#print axioms E20911.E25087Loop.J_no_4cycle
#print axioms E20911.E25087Loop.L_no_2cycle
#print axioms E20911.E25087Loop.to_Equation20911
#print axioms E20911.finite_E20911_to_E25087Loop
#print axioms E20911.no_model_le_5
#print axioms E20911.J_aut_fix_subloop
#print axioms E20911.no_1orbit_abelian_E25087Loop
#print axioms E20911.equal_cycle_congruence_rules_out_k124

/-! ## Section 6: End-to-End Formal Proof of the `J`-Automorphism Equal-Cycle Obstruction -/

namespace E20911

section EqualCycleJAut

/-- Natural number sum `∑_{t=0}^{r-1} t = r * (r - 1) / 2`. -/
private def triSum : Nat → Nat
  | 0 => 0
  | r + 1 => triSum r + r

private theorem triSum_eq (r : Nat) : triSum r = r * (r - 1) / 2 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [triSum, ih]
    cases k with
    | zero => rfl
    | succ j =>
      have hdiv : 2 ∣ (j + 1) * j := by
        by_cases hpar : j % 2 = 0
        · exact ⟨(j + 1) * (j / 2), by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (j + 1), Nat.mul_assoc,
                Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)]⟩
        · have hpar1 : (j + 1) % 2 = 0 := by omega
          exact ⟨((j + 1) / 2) * j, by
            rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar1)]⟩
      have h1 : 2 * ((j + 1) * j / 2) = (j + 1) * j := Nat.mul_div_cancel' hdiv
      have h2 : (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1) := by
        calc (j + 1) * j + 2 * (j + 1)
            = (j + 1) * j + (j + 1) * 2 := by rw [Nat.mul_comm 2 (j + 1)]
          _ = (j + 1) * (j + 2) := (Nat.mul_add (j + 1) j 2).symm
          _ = (j + 2) * (j + 1) := Nat.mul_comm _ _
      have h3 : (j + 1) * j / 2 + (j + 1) = ((j + 1) * j + 2 * (j + 1)) / 2 := by omega
      simp only [Nat.add_sub_cancel]
      rw [h3, h2]

private theorem cyclicSum_id_val (m : Nat) (hm : 0 < m) :
    ((cyclicAbGroup m hm).sum (fun t : Fin m => t)).val = (m * (m - 1) / 2) % m := by
  have hgen : ∀ (r : Nat) (hr : r ≤ m),
      ((cyclicAbGroup m hm).sum (fun t : Fin r => (⟨t.val, Nat.lt_of_lt_of_le t.isLt hr⟩ : Fin m))).val
        = (triSum r) % m := by
    intro r hr
    induction r with
    | zero => simp [FinAbGroup.sum, cyclicAbGroup, triSum]
    | succ s ih =>
      simp only [FinAbGroup.sum, cyclicAbGroup, triSum]
      show (((cyclicAbGroup m hm).sum (fun i : Fin s => (⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) hr⟩ : Fin m))).val + s) % m =
            (triSum s + s) % m
      rw [ih (Nat.le_of_succ_le hr)]
      simp [Nat.add_mod]
  have h := hgen m (Nat.le_refl m)
  rw [triSum_eq m] at h
  exact h

private theorem cyclicSum_const {m : Nat} (hm : 0 < m) (c : Fin m) :
    ∀ k : Nat, ((cyclicAbGroup m hm).sum (fun _ : Fin k => c)).val = (k * c.val) % m := by
  intro k
  induction k with
  | zero => simp [FinAbGroup.sum, cyclicAbGroup]
  | succ s ih =>
    simp only [FinAbGroup.sum, cyclicAbGroup]
    show (((cyclicAbGroup m hm).sum (fun _ : Fin s => c)).val + c.val) % m = ((s + 1) * c.val) % m
    rw [ih]
    have hmul : (s + 1) * c.val = s * c.val + c.val := Nat.succ_mul s c.val
    rw [hmul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Flatten `Fin k × Fin m` into `Fin (k * m)` and sum over products in `FinAbGroup`. -/
private def pairToFin {k m : Nat} (i : Fin k) (t : Fin m) : Fin (k * m) :=
  ⟨i.val * m + t.val, by
    have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.isLt
    have h2 : i.val * m + t.val < i.val * m + m := Nat.add_lt_add_left t.isLt _
    have h3 : i.val * m + m = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
    omega⟩

private def finToPair {k m : Nat} (hm : 0 < m) (p : Fin (k * m)) : Fin k × Fin m :=
  (⟨p.val / m, (Nat.div_lt_iff_lt_mul hm).mpr p.isLt⟩, ⟨p.val % m, Nat.mod_lt _ hm⟩)

private theorem finToPair_pairToFin {k m : Nat} (hm : 0 < m) (i : Fin k) (t : Fin m) :
    finToPair hm (pairToFin i t) = (i, t) := by
  apply Prod.ext
  · apply Fin.ext
    show (i.val * m + t.val) / m = i.val
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  · apply Fin.ext
    show (i.val * m + t.val) % m = t.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

private theorem pairToFin_finToPair {k m : Nat} (hm : 0 < m) (p : Fin (k * m)) :
    pairToFin (finToPair hm p).1 (finToPair hm p).2 = p := by
  apply Fin.ext
  show (p.val / m) * m + p.val % m = p.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p.val m

private theorem pairToFin_inj {k m : Nat} (hm : 0 < m) :
    Function.Injective (fun x : Fin k × Fin m => pairToFin x.1 x.2) := by
  intro x y h
  have := congrArg (finToPair hm) h
  rwa [finToPair_pairToFin, finToPair_pairToFin] at this

/-- Cast a sum over `Fin a` to `Fin b` when `a = b`. -/
private theorem sum_cast {M a b : Nat} (A : FinAbGroup M) (h : a = b) (f : Fin a → Fin M) :
    A.sum f = A.sum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Split a sum over `Fin (a + b)` into a sum over `Fin a` plus a sum over `Fin b`. -/
private theorem sum_add_split {M : Nat} (A : FinAbGroup M) (a b : Nat) (g : Fin (a + b) → Fin M) :
    A.sum g = A.add (A.sum (fun x : Fin a => g ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a b)⟩))
                    (A.sum (fun y : Fin b => g ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩)) := by
  induction b with
  | zero =>
    simp only [FinAbGroup.sum, A.add_zero]
    apply A.sum_congr; intro x; rfl
  | succ b ihb =>
    simp only [FinAbGroup.sum]
    rw [← A.add_assoc]
    congr 1
    exact ihb (fun z : Fin (a + b) => g ⟨z.val, Nat.lt_succ_of_lt z.isLt⟩)

/-- Fubini / double-sum identity on `FinAbGroup`: `∑_{p : Fin (k*m)} f(p) = ∑_{i : Fin k} ∑_{t : Fin m} f(pairToFin i t)`. -/
private theorem sum_prod {M m : Nat} (A : FinAbGroup M) :
    ∀ {k : Nat} (f : Fin (k * m) → Fin M),
      A.sum f = A.sum (fun i : Fin k => A.sum (fun t : Fin m => f (pairToFin i t))) := by
  intro k
  induction k with
  | zero =>
    intro f
    rw [sum_cast A (Nat.zero_mul m) f]
    rfl
  | succ k ih =>
    intro f
    rw [sum_cast A (Nat.succ_mul k m) f, sum_add_split A (k * m) m]
    simp only [FinAbGroup.sum]
    congr 1
    rw [ih]
    apply A.sum_congr; intro i
    apply A.sum_congr; intro t
    rfl

/-- Commuting double sums on `FinAbGroup`: `∑_i ∑_j f i j = ∑_j ∑_i f i j`. -/
private theorem sum_comm {M : Nat} (A : FinAbGroup M) :
    ∀ {k l : Nat} (f : Fin k → Fin l → Fin M),
      A.sum (fun i => A.sum (fun j => f i j)) = A.sum (fun j => A.sum (fun i => f i j)) := by
  intro k
  induction k with
  | zero =>
    intro l f
    simp only [FinAbGroup.sum]
    clear f
    induction l with
    | zero => rfl
    | succ l ihl => simp only [FinAbGroup.sum, ← ihl, A.zero_add]
  | succ k ih =>
    intro l f
    simp only [FinAbGroup.sum]
    rw [ih, ← A.sum_add]

/-- **END-TO-END THEOREM (General Finite-Loop `J`-Automorphism Equal-Cycle Obstruction):**
    Let `(G, *, c)` be ANY finite loop (NOT EVEN assuming `E20911`!) on `Option (Fin k × Fin m)`
    with identity `none` (`k ≥ 1, m ≥ 2`) such that the right-inverse `J` has `k` equal cycles of length `m`
    (`J (some (i, t)) = some (i, t + 1 mod m)`) AND is an automorphism of `(G, *)`!
    Then `m ∣ k * (k * (m * (m - 1) / 2) + 1)`! -/
theorem J_aut_equal_cycles_congruence {k m : Nat} (hm : 2 ≤ m)
    (mul : Option (Fin k × Fin m) → Option (Fin k × Fin m) → Option (Fin k × Fin m))
    (left_id  : ∀ x, mul none x = x)
    (right_id : ∀ x, mul x none = x)
    (left_cancel  : ∀ x y z, mul x y = mul x z → y = z)
    (right_cancel : ∀ x y z, mul x z = mul y z → x = y)
    (J_step : ∀ (i : Fin k) (t : Fin m),
      mul (some (i, t)) (some (i, ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = none)
    (J_aut : ∀ x y,
      let step : Option (Fin k × Fin m) → Option (Fin k × Fin m) :=
        Option.map (fun p => (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
      step (mul x y) = mul (step x) (step y)) :
    (k * (k * (m * (m - 1) / 2) + 1)) % m = 0 := by
  have hm0 : 0 < m := by omega
  let A := cyclicAbGroup m hm0
  let zero : Fin m := A.zero
  let one  : Fin m := ⟨1, by omega⟩
  let mone : Fin m := A.neg one
  -- Iterated shift `shift t x = J^[t] x` is an automorphism of `mul`!
  let shift (s : Fin m) : Option (Fin k × Fin m) → Option (Fin k × Fin m) :=
    Option.map (fun p => (p.1, A.add p.2 s))
  have h_shift_aut : ∀ (s : Fin m) (x y), shift s (mul x y) = mul (shift s x) (shift s y) := by
    intro s
    have hnat : ∀ (r : Nat) (x y),
        Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + r) % m, Nat.mod_lt _ hm0⟩ : Fin m))) (mul x y) =
        mul (Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + r) % m, Nat.mod_lt _ hm0⟩ : Fin m))) x)
            (Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + r) % m, Nat.mod_lt _ hm0⟩ : Fin m))) y) := by
      intro r
      induction r with
      | zero =>
        intro x y
        have hid : ∀ z : Option (Fin k × Fin m),
            Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m))) z = z := by
          intro z; cases z with
          | none => rfl
          | some p =>
            simp only [Option.map_some]
            congr 1; apply Prod.ext
            · rfl
            · apply Fin.ext; simp [Nat.mod_eq_of_lt p.2.isLt]
        simp only [hid]
      | succ r ihr =>
        intro x y
        have hcomp : ∀ z : Option (Fin k × Fin m),
            Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + (r + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m))) z =
            Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m)))
              (Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + r) % m, Nat.mod_lt _ hm0⟩ : Fin m))) z) := by
          intro z; cases z with
          | none => rfl
          | some p =>
            simp only [Option.map_some]
            congr 1; apply Prod.ext
            · rfl
            · apply Fin.ext
              show (p.2.val + (r + 1)) % m = ((p.2.val + r) % m + 1) % m
              rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hcomp, ihr, J_aut, ← hcomp, ← hcomp]
    intro x y
    exact hnat s.val x y
  -- Helper: `mul (some (i, 0)) (some (j, u))` is `none` iff `(j, u) = (i, one)`!
  have hmul_row_none : ∀ (i j : Fin k) (u : Fin m),
      mul (some (i, zero)) (some (j, u)) = none ↔ j = i ∧ u = one := by
    intro i j u
    have hji : mul (some (i, zero)) (some (i, one)) = none := by
      have h := J_step i zero
      have h1 : (⟨(zero.val + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = one :=
        Fin.ext (by
          show (0 + 1) % m = 1
          exact Nat.mod_eq_of_lt (by omega))
      rwa [h1] at h
    constructor
    · intro h
      have heq := left_cancel _ _ _ (h.trans hji.symm)
      have hp := Option.some.inj heq
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩; exact hji
  -- Helper: `mul (some (i, t)) (some (j, 0))` is `none` iff `(i, t) = (j, mone)`!
  have hmul_col_none : ∀ (i j : Fin k) (t : Fin m),
      mul (some (i, t)) (some (j, zero)) = none ↔ i = j ∧ t = mone := by
    intro i j t
    have hmj : mul (some (j, mone)) (some (j, zero)) = none := by
      have h := J_step j mone
      have h1 : (⟨(mone.val + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = zero := by
        apply Fin.ext
        have hsum := congrArg Fin.val (A.neg_add one)
        exact hsum
      rwa [h1] at h
    constructor
    · intro h
      have heq := right_cancel _ _ _ (h.trans hmj.symm)
      have hp := Option.some.inj heq
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩; exact hmj
  -- Define row-bijection `F i : Fin (k*m) → Fin (k*m)`:
  --   for `p = (j, u)`: if `(j, u) = (i, one)` then `(i, zero)`, else the output of `mul (some (i, zero)) (some (j, u))`!
  let F_pair (i : Fin k) (p : Fin k × Fin m) : Fin k × Fin m :=
    match mul (some (i, zero)) (some p) with
    | none => (i, zero)
    | some q => q
  have hF_inj : ∀ i : Fin k, Function.Injective (fun idx : Fin (k * m) =>
      let q := F_pair i (finToPair hm0 idx); pairToFin q.1 q.2) := by
    intro i idx₁ idx₂ h
    let p₁ := finToPair hm0 idx₁
    let p₂ := finToPair hm0 idx₂
    have hq : F_pair i p₁ = F_pair i p₂ := pairToFin_inj hm0 h
    have hpp : p₁ = p₂ := by
      dsimp only [F_pair] at hq
      cases hm1 : mul (some (i, zero)) (some p₁) with
      | none =>
        cases hm2 : mul (some (i, zero)) (some p₂) with
        | none => exact Option.some.inj (left_cancel _ _ _ (hm1.trans hm2.symm))
        | some q₂ =>
          rw [hm1, hm2] at hq; dsimp only at hq
          have h2 : mul (some (i, zero)) (some p₂) = mul (some (i, zero)) none := by
            rw [hm2, right_id, hq.symm]
          cases left_cancel _ _ _ h2
      | some q₁ =>
        cases hm2 : mul (some (i, zero)) (some p₂) with
        | none =>
          rw [hm1, hm2] at hq; dsimp only at hq
          have h1 : mul (some (i, zero)) (some p₁) = mul (some (i, zero)) none := by
            rw [hm1, right_id, hq]
          cases left_cancel _ _ _ h1
        | some q₂ =>
          rw [hm1, hm2] at hq; dsimp only at hq
          rw [hq] at hm1
          exact Option.some.inj (left_cancel _ _ _ (hm1.trans hm2.symm))
    calc idx₁ = pairToFin p₁.1 p₁.2 := (pairToFin_finToPair hm0 idx₁).symm
         _    = pairToFin p₂.1 p₂.2 := by rw [hpp]
         _    = idx₂ := pairToFin_finToPair hm0 idx₂
  -- Define col-bijection `G j : Fin (k*m) → Fin (k*m)`:
  --   for `p = (i, t)`: if `(i, t) = (j, mone)` then `(j, zero)`, else the output of `mul (some (i, t)) (some (j, zero))`!
  let G_pair (j : Fin k) (p : Fin k × Fin m) : Fin k × Fin m :=
    match mul (some p) (some (j, zero)) with
    | none => (j, zero)
    | some q => q
  have hG_inj : ∀ j : Fin k, Function.Injective (fun idx : Fin (k * m) =>
      let q := G_pair j (finToPair hm0 idx); pairToFin q.1 q.2) := by
    intro j idx₁ idx₂ h
    let p₁ := finToPair hm0 idx₁
    let p₂ := finToPair hm0 idx₂
    have hq : G_pair j p₁ = G_pair j p₂ := pairToFin_inj hm0 h
    have hpp : p₁ = p₂ := by
      dsimp only [G_pair] at hq
      cases hm1 : mul (some p₁) (some (j, zero)) with
      | none =>
        cases hm2 : mul (some p₂) (some (j, zero)) with
        | none => exact Option.some.inj (right_cancel _ _ _ (hm1.trans hm2.symm))
        | some q₂ =>
          rw [hm1, hm2] at hq; dsimp only at hq
          have h2 : mul (some p₂) (some (j, zero)) = mul none (some (j, zero)) := by
            rw [hm2, left_id, hq.symm]
          cases right_cancel _ _ _ h2
      | some q₁ =>
        cases hm2 : mul (some p₂) (some (j, zero)) with
        | none =>
          rw [hm1, hm2] at hq; dsimp only at hq
          have h1 : mul (some p₁) (some (j, zero)) = mul none (some (j, zero)) := by
            rw [hm1, left_id, hq]
          cases right_cancel _ _ _ h1
        | some q₂ =>
          rw [hm1, hm2] at hq; dsimp only at hq
          rw [hq] at hm1
          exact Option.some.inj (right_cancel _ _ _ (hm1.trans hm2.symm))
    calc idx₁ = pairToFin p₁.1 p₁.2 := (pairToFin_finToPair hm0 idx₁).symm
         _    = pairToFin p₂.1 p₂.2 := by rw [hpp]
         _    = idx₂ := pairToFin_finToPair hm0 idx₂
  -- Define `f i j u := (F_pair i (j, u)).2` and `g j i t := (G_pair j (i, t)).2` in `A = cyclicAbGroup m`!
  let f (i j : Fin k) (u : Fin m) : Fin m := (F_pair i (j, u)).2
  let g (j i : Fin k) (t : Fin m) : Fin m := (G_pair j (i, t)).2
  -- Key shift relation: for ALL `i, j, t`, `g j i t = (if i = j ∧ t = mone then zero else t) + f i j (A.neg t)`!
  have h_shift_rel : ∀ (i j : Fin k) (t : Fin m),
      g j i t = A.add (if i = j ∧ t = mone then zero else t) (f i j (A.neg t)) := by
    intro i j t
    have hsh := h_shift_aut t (some (i, zero)) (some (j, A.neg t))
    simp only [shift, zero, Option.map_some, A.zero_add, A.neg_add] at hsh
    -- So `mul (some (i, t)) (some (j, A.zero)) = (mul (some (i, A.zero)) (some (j, A.neg t))).map (fun p => (p.1, A.add p.2 t))`!
    by_cases hcond : i = j ∧ t = mone
    · rcases hcond with ⟨rfl, rfl⟩
      have hc1 : mul (some (i, mone)) (some (i, zero)) = none := (hmul_col_none i i mone).mpr ⟨rfl, rfl⟩
      have hc2 : mul (some (i, zero)) (some (i, A.neg mone)) = none := by
        rw [A.neg_neg]; exact (hmul_row_none i i one).mpr ⟨rfl, rfl⟩
      simp only [g, f, G_pair, F_pair, hc1, hc2, zero, and_self, ite_true, A.zero_add]
    · have hne_col : mul (some (i, t)) (some (j, zero)) ≠ none := fun hc => hcond ((hmul_col_none i j t).mp hc)
      cases hrow : mul (some (i, zero)) (some (j, A.neg t)) with
      | none =>
        change mul (some (i, A.zero)) (some (j, A.neg t)) = none at hrow
        rw [hrow] at hsh
        simp only [Option.map_none] at hsh
        exact False.elim (hne_col hsh.symm)
      | some q =>
        have hrow' : mul (some (i, A.zero)) (some (j, A.neg t)) = some q := hrow
        rw [hrow'] at hsh
        simp only [Option.map_some] at hsh
        have hcol : mul (some (i, t)) (some (j, zero)) = some (q.1, A.add q.2 t) := hsh.symm
        simp only [g, f, G_pair, F_pair, hrow, hcol, ite_eq_right_iff.mpr (fun h => False.elim (hcond h))]
        exact A.add_comm q.2 t
  -- Let `Sm = ∑_{t : Fin m} t`, `kSm = ∑_{j : Fin k} Sm`!
  let Sm : Fin m := A.sum (fun t : Fin m => t)
  let kSm : Fin m := A.sum (fun _ : Fin k => Sm)
  -- STEP 1: For each `i`, `∑_j ∑_u f i j u = kSm` (by reindexing `finToPair` via `F i`)!
  have hrow_sum : ∀ i : Fin k, A.sum (fun j : Fin k => A.sum (fun u : Fin m => f i j u)) = kSm := by
    intro i
    have h1 := FinAbGroup.sum_reindex A (fun idx : Fin (k * m) => (finToPair hm0 idx).2)
                  (fun idx => let q := F_pair i (finToPair hm0 idx); pairToFin q.1 q.2) (hF_inj i)
    have hL : A.sum (fun idx : Fin (k * m) => (finToPair hm0 (let q := F_pair i (finToPair hm0 idx); pairToFin q.1 q.2)).2)
            = A.sum (fun j : Fin k => A.sum (fun u : Fin m => f i j u)) := by
      rw [sum_prod A]
      apply A.sum_congr; intro j
      apply A.sum_congr; intro u
      simp only [finToPair_pairToFin, f]
    have hR : A.sum (fun idx : Fin (k * m) => (finToPair hm0 idx).2) = kSm := by
      rw [sum_prod A]
      apply A.sum_congr; intro j
      apply A.sum_congr; intro u
      simp only [finToPair_pairToFin]
    rw [hL, hR] at h1
    exact h1
  -- STEP 2: For each `j`, `∑_i ∑_t g j i t = kSm` (by reindexing `finToPair` via `G j`)!
  have hcol_sum : ∀ j : Fin k, A.sum (fun i : Fin k => A.sum (fun t : Fin m => g j i t)) = kSm := by
    intro j
    have h1 := FinAbGroup.sum_reindex A (fun idx : Fin (k * m) => (finToPair hm0 idx).2)
                  (fun idx => let q := G_pair j (finToPair hm0 idx); pairToFin q.1 q.2) (hG_inj j)
    have hL : A.sum (fun idx : Fin (k * m) => (finToPair hm0 (let q := G_pair j (finToPair hm0 idx); pairToFin q.1 q.2)).2)
            = A.sum (fun i : Fin k => A.sum (fun t : Fin m => g j i t)) := by
      rw [sum_prod A]
      apply A.sum_congr; intro i
      apply A.sum_congr; intro t
      simp only [finToPair_pairToFin, g]
    have hR : A.sum (fun idx : Fin (k * m) => (finToPair hm0 idx).2) = kSm := by
      rw [sum_prod A]
      apply A.sum_congr; intro i
      apply A.sum_congr; intro t
      simp only [finToPair_pairToFin]
    rw [hL, hR] at h1
    exact h1
  -- STEP 3: Compute `∑_i ∑_t (if i = j ∧ t = mone then zero else t) = kSm + one`!
  have ht_sum : ∀ j : Fin k,
      A.sum (fun i : Fin k => A.sum (fun t : Fin m => if i = j ∧ t = mone then zero else t)) = A.add kSm one := by
    intro j
    have hinner : ∀ i : Fin k,
        A.sum (fun t : Fin m => if i = j ∧ t = mone then zero else t) =
          if i = j then A.add Sm one else Sm := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ite_true]
        have hupd := A.sum_update (fun t : Fin m => t) mone A.zero
        rw [A.add_zero] at hupd
        apply A.add_left_cancel (a := mone)
        rw [A.add_comm mone, hupd, A.add_comm mone, A.add_assoc, A.add_comm one mone, A.neg_add, A.add_zero]
      · simp only [hij, false_and, ite_false]; rfl
    rw [A.sum_congr hinner]
    have hupd := A.sum_update (fun _ : Fin k => Sm) j (A.add Sm one)
    apply A.add_left_cancel (a := Sm)
    rw [A.add_comm Sm, hupd]
    show A.add kSm (A.add Sm one) = A.add Sm (A.add kSm one)
    rw [← A.add_assoc, A.add_comm kSm Sm, A.add_assoc]
  -- STEP 4: For each `j`, `∑_i ∑_t f i j (A.neg t) = ∑_i ∑_u f i j u` (reindexing `t ↦ -t`)!
  have hneg_inj : Function.Injective A.neg := by
    intro x y h; have := congrArg A.neg h; rwa [A.neg_neg, A.neg_neg] at this
  have hf_neg : ∀ j : Fin k,
      A.sum (fun i : Fin k => A.sum (fun t : Fin m => f i j (A.neg t))) =
      A.sum (fun i : Fin k => A.sum (fun u : Fin m => f i j u)) := by
    intro j
    apply A.sum_congr; intro i
    exact FinAbGroup.sum_reindex A (fun u => f i j u) A.neg hneg_inj
  -- STEP 5: Put Steps 1–4 together over all `j : Fin k`!
  let S_tot := A.sum (fun i : Fin k => A.sum (fun j : Fin k => A.sum (fun u : Fin m => f i j u)))
  have hS1 : S_tot = A.sum (fun _ : Fin k => kSm) := A.sum_congr hrow_sum
  have hcol_expand : ∀ j : Fin k,
      kSm = A.add (A.add kSm one) (A.sum (fun i : Fin k => A.sum (fun u : Fin m => f i j u))) := by
    intro j
    calc kSm = A.sum (fun i => A.sum (fun t => g j i t)) := (hcol_sum j).symm
         _   = A.sum (fun i => A.sum (fun t => A.add (if i = j ∧ t = mone then zero else t) (f i j (A.neg t)))) := by
                 apply A.sum_congr; intro i; apply A.sum_congr; intro t; exact h_shift_rel i j t
         _   = A.sum (fun i => A.add (A.sum (fun t => if i = j ∧ t = mone then zero else t))
                                     (A.sum (fun t => f i j (A.neg t)))) := by
                 apply A.sum_congr; intro i; exact A.sum_add _ _
         _   = A.add (A.sum (fun i => A.sum (fun t => if i = j ∧ t = mone then zero else t)))
                     (A.sum (fun i => A.sum (fun t => f i j (A.neg t)))) := A.sum_add _ _
         _   = A.add (A.add kSm one) (A.sum (fun i => A.sum (fun u => f i j u))) := by
                 rw [ht_sum j, hf_neg j]
  -- Sum `hcol_expand` over `j : Fin k`:
  have hS2 : A.sum (fun _ : Fin k => kSm) =
      A.add (A.add (A.sum (fun _ : Fin k => kSm)) (A.sum (fun _ : Fin k => one))) S_tot := by
    have hsum_j := A.sum_congr hcol_expand
    rw [A.sum_add, A.sum_add] at hsum_j
    rw [sum_comm A (fun j i => A.sum (fun u => f i j u))] at hsum_j
    exact hsum_j
  -- Cancel `∑_j kSm` on both sides: `0 = (∑_j one) + S_tot = k*one + k^2*Sm (mod m)`!
  have hzero : A.add (A.sum (fun _ : Fin k => one)) (A.sum (fun _ : Fin k => kSm)) = A.zero := by
    apply A.add_left_cancel (a := A.sum (fun _ : Fin k => kSm))
    rw [A.add_zero, ← A.add_assoc]
    rw [hS1] at hS2
    exact hS2.symm
  -- Convert `hzero` to Nat arithmetic mod `m`!
  have hval := congrArg Fin.val hzero
  have h1_val : (A.sum (fun _ : Fin k => one)).val = k % m := by
    have := cyclicSum_const hm0 one k
    simpa [one, Nat.mul_one] using this
  have hkSm_val : kSm.val = (k * (m * (m - 1) / 2)) % m := by
    have h1 := cyclicSum_const hm0 Sm k
    have h2 := cyclicSum_id_val m hm0
    rw [h2] at h1
    simpa [kSm, Nat.mul_mod] using h1
  have hk2Sm_val : (A.sum (fun _ : Fin k => kSm)).val = (k * (k * (m * (m - 1) / 2))) % m := by
    have h1 := cyclicSum_const hm0 kSm k
    rw [hkSm_val] at h1
    simpa [Nat.mul_mod] using h1
  have hLHS : (A.add (A.sum (fun _ : Fin k => one)) (A.sum (fun _ : Fin k => kSm))).val =
      (k + k * (k * (m * (m - 1) / 2))) % m := by
    show ((A.sum (fun _ : Fin k => one)).val + (A.sum (fun _ : Fin k => kSm)).val) % m = _
    rw [h1_val, hk2Sm_val]
    simp [Nat.add_mod]
  rw [hLHS] at hval
  have hfact : k * (k * (m * (m - 1) / 2) + 1) = k + k * (k * (m * (m - 1) / 2)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hfact]
  exact hval

/-- **COROLLARY (End-to-End `J`-Automorphism Cycle Obstruction for `E20911 / E25087`):**
    No `E25087Loop` on `Option (Fin k × Fin m)` (`k ≥ 1`) with `J(i, t) = (i, t + 1 mod m)` an automorphism
    can have `k = 1`, `k = 2`, `k = 4`, or `(k = 3 ∧ m ≠ 6)`! -/
theorem no_J_aut_equal_cycles_k124 {k m : Nat} (hk : 0 < k) (hm : 0 < m)
    (L : E25087Loop (Option (Fin k × Fin m)))
    (hc : L.c = none)
    (hJ : ∀ (i : Fin k) (t : Fin m),
      L.J (some (i, t)) = some (i, ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    (hJaut : ∀ x y, L.J (L.mul x y) = L.mul (L.J x) (L.J y)) :
    m ≥ 5 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 4 ∧ (k = 3 → m = 6) := by
  let i0 : Fin k := ⟨0, hk⟩
  let t0 : Fin m := ⟨0, hm⟩
  -- First prove `m ≥ 5` from `J_no_1cycle .. J_no_4cycle`!
  have hm5 : m ≥ 5 := by
    have hstep : ∀ r : Nat, iter L.J r (some (i0, t0)) = some (i0, ⟨r % m, Nat.mod_lt _ hm⟩) := by
      intro r
      induction r with
      | zero => simp [iter, t0]
      | succ r ih =>
        simp only [iter, ih, hJ]
        congr 1; apply Prod.ext
        · rfl
        · apply Fin.ext; simp [Nat.add_mod]
    have hJm : iter L.J m (some (i0, t0)) = some (i0, t0) := by
      rw [hstep m]; congr 1; apply Prod.ext
      · rfl
      · apply Fin.ext; simp [t0]
    have hne : (some (i0, t0) : Option (Fin k × Fin m)) ≠ L.c := by rw [hc]; intro h; cases h
    by_cases h1 : m = 1
    · subst h1; exact False.elim (hne (L.J_no_1cycle hJm))
    by_cases h2 : m = 2
    · subst h2; exact False.elim (hne (L.J_no_2cycle hJm))
    by_cases h3 : m = 3
    · subst h3; exact False.elim (hne (L.J_no_3cycle hJm))
    by_cases h4 : m = 4
    · subst h4; exact False.elim (hne (L.J_no_4cycle hJm))
    omega
  have hstep_eq : ∀ x,
      Option.map (fun p : Fin k × Fin m => (p.1, (⟨(p.2.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m))) x = L.J x := by
    intro x; cases x with
    | none => simp only [Option.map_none]; rw [← hc, L.J_c]
    | some p => simp [hJ]
  have hcong := J_aut_equal_cycles_congruence (by omega) L.mul
    (fun x => by rw [← hc]; exact L.left_id x)
    (fun x => by rw [← hc]; exact L.right_id x)
    (fun x y z h => L.left_cancel h)
    (fun x y z h => L.right_cancel h)
    (fun i t => by rw [← hJ i t, L.mul_J, hc])
    (fun x y => by simp only [hstep_eq]; exact hJaut x y)
  have hres := equal_cycle_congruence_rules_out_k124 k m hm5 hcong
  exact ⟨hm5, hres⟩

end EqualCycleJAut

end E20911

#print axioms E20911.J_aut_equal_cycles_congruence
#print axioms E20911.no_J_aut_equal_cycles_k124
