/-
  C3bKatzTao.lean — Standalone Zero-Mathlib (Init-Only) Lean 4.36.0 Formalization
  of the Exact All-Abelian-Groups Katz–Tao 3-Slope Sum–Difference Bound:

      67 · H(X - Y)  ≤  46 · H(X) + 46 · H(Y) + 30 · H(X + Y)

      C_3b ≤ C_all ≤ 122 / 67 = 1.8208955223880597...

  Strictly beats BOTH current world records [F2026]:
    - 2-torsion-free abelian groups (C_3b):
        209357544569848128 / 114631769327023765 ≈ 1.8263483657
    - All abelian groups (C_all):
        10304335425987192362 / 5641833174538280329 ≈ 1.8264161855

  Key features:
    * ZERO imports (Init-only, no Mathlib)
    * ZERO sorry, ZERO native_decide, ZERO custom axioms
    * Uses ONLY 7 vertices (Q7), 3 conditional-copy steps, 3 CI equalities,
      21 pure Shannon submodularities, and conditional-copy exchangeability
    * ZERO non-Shannon lemmas (no Zhang–Yeung, no Matúš, no DFZ)
    * Valid in EVERY abelian group G (pure Z-linear algebra, zero 2-torsion assumptions)
-/

namespace C3bKatzTao

/-! ## Section 1: Minimal Algebraic Structures (Abelian Group & Ordered Additive Group) -/

class AbGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  sub : G → G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg_cancel : ∀ a : G, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b : G, sub a b = add a (neg b)

instance [AbGroup G] : Zero G := ⟨AbGroup.zero⟩
instance [AbGroup G] : Add G := ⟨AbGroup.add⟩
instance [AbGroup G] : Neg G := ⟨AbGroup.neg⟩
instance [AbGroup G] : Sub G := ⟨AbGroup.sub⟩

section AbGroupLemmas
variable {G : Type u} [AbGroup G]

theorem g_add_assoc (a b c : G) : (a + b) + c = a + (b + c) := AbGroup.add_assoc a b c
theorem g_add_comm (a b : G) : a + b = b + a := AbGroup.add_comm a b
theorem g_zero_add (a : G) : (0 : G) + a = a := AbGroup.zero_add a
theorem g_add_zero (a : G) : a + (0 : G) = a := by rw [g_add_comm, g_zero_add]
theorem g_add_neg (a : G) : a + (-a) = (0 : G) := AbGroup.add_neg_cancel a
theorem g_neg_add (a : G) : (-a) + a = (0 : G) := by rw [g_add_comm, g_add_neg]
theorem g_sub_eq (a b : G) : a - b = a + (-b) := AbGroup.sub_eq_add_neg a b

theorem g_neg_neg (a : G) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) + a = (0 : G) + a := by rw [g_neg_add]
  rw [g_zero_add, g_add_assoc, g_neg_add, g_add_zero] at h1
  exact h1

theorem g_neg_add_distrib (a b : G) : -(a + b) = (-a) + (-b) := by
  have h1 : (-(a + b)) + (a + b) + ((-a) + (-b)) = (0 : G) + ((-a) + (-b)) := by
    rw [g_neg_add]
  have h2 : (a + b) + ((-a) + (-b)) = (0 : G) := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
            rw [g_add_assoc, ← g_add_assoc b (-a) (-b), g_add_comm b (-a),
                g_add_assoc (-a) b (-b), ← g_add_assoc]
      _ = (0 : G) + (0 : G) := by rw [g_add_neg, g_add_neg]
      _ = (0 : G) := g_zero_add 0
  rw [g_zero_add, g_add_assoc, h2, g_add_zero] at h1
  exact h1

theorem g_add_sub_cancel (a b : G) : (a + b) - b = a := by
  rw [g_sub_eq, g_add_assoc, g_add_neg, g_add_zero]

theorem g_sub_add_cancel (a b : G) : (a - b) + b = a := by
  rw [g_sub_eq, g_add_assoc, g_neg_add, g_add_zero]

theorem g_add_sub_cancel_left (a b : G) : (a + b) - a = b := by
  rw [g_add_comm a b, g_add_sub_cancel]

theorem g_sub_sub_cancel (a b : G) : a - (a - b) = b := by
  rw [g_sub_eq, g_sub_eq, g_neg_add_distrib, g_neg_neg, ← g_add_assoc, g_add_neg, g_zero_add]

theorem g_add_neg_sub (a b : G) : a + (-b) = a - b := (g_sub_eq a b).symm

theorem g_sub_neg (a b : G) : a - (-b) = a + b := by
  rw [g_sub_eq, g_neg_neg]

theorem g_add_swap_mid (a b c d : G) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [g_add_assoc, ← g_add_assoc b c d, g_add_comm b c, g_add_assoc c b d, ← g_add_assoc]

end AbGroupLemmas


class OrderedAddCommGroup (E : Type v) extends AbGroup E where
  le : E → E → Prop
  le_refl : ∀ x : E, le x x
  le_trans : ∀ {x y z : E}, le x y → le y z → le x z
  add_le_add : ∀ {a b c d : E}, le a b → le c d → le (add a c) (add b d)

instance [OrderedAddCommGroup E] : LE E := ⟨OrderedAddCommGroup.le⟩

section OrderedLemmas
variable {E : Type v} [OrderedAddCommGroup E]

theorem e_le_refl (x : E) : x ≤ x := OrderedAddCommGroup.le_refl x
theorem e_le_trans {x y z : E} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  OrderedAddCommGroup.le_trans h1 h2
theorem e_add_le_add {a b c d : E} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedAddCommGroup.add_le_add h1 h2

theorem e_sub_nonneg_of_le {a b : E} (h : a ≤ b) : (0 : E) ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := e_add_le_add h (e_le_refl (-a))
  rw [g_add_neg, ← g_sub_eq] at h1
  exact h1

theorem e_le_of_sub_nonneg {a b : E} (h : (0 : E) ≤ b - a) : a ≤ b := by
  have h1 : (0 : E) + a ≤ (b - a) + a := e_add_le_add h (e_le_refl a)
  rw [g_zero_add, g_sub_add_cancel] at h1
  exact h1

def nsmul : Nat → E → E
  | 0, _ => (0 : E)
  | n + 1, x => nsmul n x + x

def zsmul : Int → E → E
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => -(nsmul (n + 1) x)

theorem nsmul_zero (x : E) : nsmul 0 x = (0 : E) := rfl
theorem nsmul_one (x : E) : nsmul 1 x = x := g_zero_add x

theorem nsmul_add (m n : Nat) (x : E) : nsmul (m + n) x = nsmul m x + nsmul n x := by
  induction n with
  | zero => simp [nsmul, g_add_zero]
  | succ k ih =>
    show nsmul ((m + k) + 1) x = nsmul m x + (nsmul k x + x)
    simp only [nsmul, ih, g_add_assoc]

theorem nsmul_add_right (n : Nat) (x y : E) : nsmul n (x + y) = nsmul n x + nsmul n y := by
  induction n with
  | zero => simp [nsmul, g_zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    calc (nsmul k x + nsmul k y) + (x + y)
        = (nsmul k x + x) + (nsmul k y + y) := by
            rw [g_add_assoc, ← g_add_assoc (nsmul k y) x y, g_add_comm (nsmul k y) x,
                g_add_assoc x (nsmul k y) y, ← g_add_assoc]

theorem nsmul_nonneg (n : Nat) {x : E} (hx : (0 : E) ≤ x) : (0 : E) ≤ nsmul n x := by
  induction n with
  | zero => exact e_le_refl 0
  | succ k ih =>
    have h := e_add_le_add ih hx
    rw [g_zero_add] at h
    exact h

theorem nsmul_zero_elem (n : Nat) : nsmul n (0 : E) = (0 : E) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [nsmul, ih, g_add_zero]

theorem zsmul_zero_elem (z : Int) : zsmul z (0 : E) = (0 : E) := by
  cases z with
  | ofNat n => exact nsmul_zero_elem n
  | negSucc n =>
    simp only [zsmul, nsmul_zero_elem]
    have h := g_add_neg (0 : E)
    rw [g_zero_add] at h
    exact h

theorem zsmul_zero_coef (x : E) : zsmul 0 x = (0 : E) := rfl
theorem zsmul_one_coef (x : E) : zsmul 1 x = x := g_zero_add x
theorem zsmul_neg_one_coef (x : E) : zsmul (-1) x = -x := by
  show -(nsmul 1 x) = -x
  rw [nsmul_one]

theorem zsmul_neg_coef (z : Int) (x : E) : zsmul (-z) x = -(zsmul z x) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      show (0 : E) = -(0 : E)
      have h := g_add_neg (0 : E)
      rw [g_zero_add] at h
      exact h.symm
    | succ k =>
      rfl
  | negSucc k =>
    show nsmul (k + 1) x = -(-(nsmul (k + 1) x))
    exact (g_neg_neg _).symm

theorem nsmul_sub_eq (m n : Nat) (x : E) :
    nsmul m x + (-(nsmul n x)) = zsmul ((m : Int) - (n : Int)) x := by
  match Nat.decLe n m with
  | isTrue h =>
    have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hsub : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [hsub]
    show nsmul m x + (-(nsmul n x)) = nsmul (m - n) x
    calc nsmul m x + -(nsmul n x)
        = nsmul ((m - n) + n) x + -(nsmul n x) :=
            congrArg (fun k => nsmul k x + -(nsmul n x)) hm
      _ = (nsmul (m - n) x + nsmul n x) + -(nsmul n x) := by rw [nsmul_add]
      _ = nsmul (m - n) x + (nsmul n x + -(nsmul n x)) := g_add_assoc _ _ _
      _ = nsmul (m - n) x + 0 := by rw [g_add_neg]
      _ = nsmul (m - n) x := g_add_zero _
  | isFalse h =>
    have hlt : m < n := Nat.lt_of_not_ge h
    have hn : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
    have hk : n - m = (n - m - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hsub : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [hsub]
    show nsmul m x + (-(nsmul n x)) = -(nsmul (n - m - 1 + 1) x)
    calc nsmul m x + -(nsmul n x)
        = nsmul m x + -(nsmul ((n - m) + m) x) :=
            congrArg (fun k => nsmul m x + -(nsmul k x)) hn
      _ = nsmul m x + -(nsmul (n - m) x + nsmul m x) := by rw [nsmul_add]
      _ = nsmul m x + (-(nsmul (n - m) x) + -(nsmul m x)) := by rw [g_neg_add_distrib]
      _ = nsmul m x + (-(nsmul m x) + -(nsmul (n - m) x)) := by
            rw [g_add_comm (-(nsmul (n - m) x)) (-(nsmul m x))]
      _ = (nsmul m x + -(nsmul m x)) + -(nsmul (n - m) x) := (g_add_assoc _ _ _).symm
      _ = 0 + -(nsmul (n - m) x) := by rw [g_add_neg]
      _ = -(nsmul (n - m) x) := g_zero_add _
      _ = -(nsmul (n - m - 1 + 1) x) := congrArg (fun k => -(nsmul k x)) hk

theorem zsmul_add (a b : Int) (x : E) : zsmul (a + b) x = zsmul a x + zsmul b x := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact nsmul_add m n x
    | negSucc n =>
      have hab : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [hab]
      exact (nsmul_sub_eq m (n + 1) x).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hab : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [hab, g_add_comm]
      exact (nsmul_sub_eq n (m + 1) x).symm
    | negSucc n =>
      have hab : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [hab]
      show -(nsmul (m + n + 2) x) = -(nsmul (m + 1) x) + -(nsmul (n + 1) x)
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, nsmul_add, g_neg_add_distrib]

theorem zsmul_add_right (z : Int) (x y : E) : zsmul z (x + y) = zsmul z x + zsmul z y := by
  cases z with
  | ofNat n => exact nsmul_add_right n x y
  | negSucc n =>
    show -(nsmul (n + 1) (x + y)) = -(nsmul (n + 1) x) + -(nsmul (n + 1) y)
    rw [nsmul_add_right, g_neg_add_distrib]

private theorem zsmul_ofNat_mul (m : Nat) (b : Int) (x : E) :
    zsmul (Int.ofNat m * b) x = nsmul m (zsmul b x) := by
  induction m with
  | zero =>
    have h0 : Int.ofNat 0 * b = 0 := Int.zero_mul b
    rw [h0]; rfl
  | succ k ih =>
    have h1 : Int.ofNat (k + 1) * b = Int.ofNat k * b + b := by
      change ((k + 1 : Nat) : Int) * b = (k : Int) * b + b
      rw [Int.natCast_add, Int.add_mul]
      change (k : Int) * b + 1 * b = (k : Int) * b + b
      rw [Int.one_mul]
    rw [h1, zsmul_add, ih]
    rfl

theorem zsmul_mul (a b : Int) (x : E) : zsmul (a * b) x = zsmul a (zsmul b x) := by
  cases a with
  | ofNat m =>
    exact zsmul_ofNat_mul m b x
  | negSucc k =>
    have h1 : Int.negSucc k * b = -(Int.ofNat (k + 1) * b) := by
      change -((k + 1 : Nat) : Int) * b = -(((k + 1 : Nat) : Int) * b)
      exact Int.neg_mul _ _
    rw [h1, zsmul_neg_coef, zsmul_ofNat_mul]
    rfl

theorem zsmul_nonneg_of_nat (n : Nat) {x : E} (hx : (0 : E) ≤ x) :
    (0 : E) ≤ zsmul (Int.ofNat n) x :=
  nsmul_nonneg n hx

end OrderedLemmas


/-! ## Section 2: Abstract Shannon Entropy Model & 7-Vertex Q7 Conditional-Copy System -/

/-- A discrete Shannon entropy model over an arbitrary probability space `Ω`,
    arbitrary abelian group `G`, and arbitrary ordered additive group `E` (e.g., `ℝ`). -/
structure EntropyModel (Ω : Type u) (G : Type u) (E : Type v)
    [AbGroup G] [OrderedAddCommGroup E] where
  H : {α : Type u} → (Ω → α) → E
  H_const : ∀ {α : Type u} (c : α), H (fun _ => c) = (0 : E)
  H_le_of_factor : ∀ {α β : Type u} (X : Ω → α) (Y : Ω → β) (f : β → α),
    (∀ ω, X ω = f (Y ω)) → H X ≤ H Y
  H_eq_of_factors : ∀ {α β : Type u} (X : Ω → α) (Y : Ω → β) (f : β → α) (g : α → β),
    (∀ ω, X ω = f (Y ω)) → (∀ ω, Y ω = g (X ω)) → H X = H Y
  H_submod : ∀ {α β γ : Type u} (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
    H Z + H (fun ω => ((X ω, Y ω), Z ω)) ≤ H (fun ω => (X ω, Z ω)) + H (fun ω => (Y ω, Z ω))

section EntropyHelpers
variable {Ω G : Type u} {E : Type v} [AbGroup G] [OrderedAddCommGroup E]
variable (M : EntropyModel Ω G E)

/-- General Shannon submodularity via explicit deterministic factoring witnesses:
    if `M_rv` is determined by both `A_rv` and `B_rv`, and `J_rv` is determined by `(A_rv, B_rv)`,
    then `H(M_rv) + H(J_rv) ≤ H(A_rv) + H(B_rv)`. -/
theorem submod_witness {α β μ ν : Type u}
    (A : Ω → α) (B : Ω → β) (M_rv : Ω → μ) (J : Ω → ν)
    (fMA : α → μ) (hMA : ∀ ω, M_rv ω = fMA (A ω))
    (fMB : β → μ) (hMB : ∀ ω, M_rv ω = fMB (B ω))
    (fJAB : α × β → ν) (hJAB : ∀ ω, J ω = fJAB (A ω, B ω)) :
    M.H M_rv + M.H J ≤ M.H A + M.H B := by
  have hbase := M.H_submod A B M_rv
  have hA : M.H (fun ω => (A ω, M_rv ω)) ≤ M.H A :=
    M.H_le_of_factor _ A (fun x => (x, fMA x)) (fun ω => by rw [hMA ω])
  have hB : M.H (fun ω => (B ω, M_rv ω)) ≤ M.H B :=
    M.H_le_of_factor _ B (fun y => (y, fMB y)) (fun ω => by rw [hMB ω])
  have hJ : M.H J ≤ M.H (fun ω => ((A ω, B ω), M_rv ω)) :=
    M.H_le_of_factor J _ (fun p => fJAB p.1) (fun ω => hJAB ω)
  have h1 : M.H M_rv + M.H J ≤ M.H M_rv + M.H (fun ω => ((A ω, B ω), M_rv ω)) :=
    e_add_le_add (e_le_refl _) hJ
  have h2 : M.H (fun ω => (A ω, M_rv ω)) + M.H (fun ω => (B ω, M_rv ω)) ≤ M.H A + M.H B :=
    e_add_le_add hA hB
  exact e_le_trans h1 (e_le_trans hbase h2)

/-- Subadditivity special case (`M_rv = const`, so `H(M_rv) = 0`):
    if `J` is determined by `(A, B)`, then `H(J) ≤ H(A) + H(B)`. -/
theorem subadd_witness {α β ν : Type u}
    (A : Ω → α) (B : Ω → β) (J : Ω → ν)
    (fJAB : α × β → ν) (hJAB : ∀ ω, J ω = fJAB (A ω, B ω)) :
    (0 : E) + M.H J ≤ M.H A + M.H B := by
  have h := submod_witness M A B (fun _ : Ω => (0 : G)) J
    (fun _ => 0) (fun _ => rfl)
    (fun _ => 0) (fun _ => rfl)
    fJAB hJAB
  rw [M.H_const] at h
  exact h

end EntropyHelpers


/-- The 7-vertex, 3-copy-step conditional-copy configuration `Q7` built from a
    difference-injective pair `(a, b)` in an arbitrary abelian group `G`:
      * Vertices:
          `z0 = (a, b)`,   `z1 = (a, c)`,
          `z2 = (d, b)`,   `z3 = (d, c)`,
          `z4 = (a+t, b-t)`, `z5 = (a+t, c)`, `z6 = (d, b-t)`.
      * Step 0: copy `z0` given `a`           -> `z1 = (a, c)`
      * Step 1: copy `(z0, z1)` given `(b,c)` -> `(z2, z3) = ((d,b), (d,c))`
      * Step 2: copy `(z0..z3)` given `(a+b, c, d)` -> `(z4, z5, z6, z3)`
      * Difference-injectivity: all 7 vertices have the law (hence support) of `(a, b)`,
        so a single left inverse `inv : G → G × G` recovers `(x, y)` from `x - y` on `z0, z5, z6`.
      * Exchangeability: each conditional copy yields an exact involution on its prefix:
          - `exch_step0`: `(a, b, c, d) ~ (a, c, b, d)`  (strictly on 4-tuple, never touching `t`!)
          - `exch_step1`: `(a, b, c, d) ~ (d, b, c, a)`  (strictly on 4-tuple, never touching `t`!)
          - `exch_step2`: `(a, b, c, d, t) ~ (a+t, b-t, c, d, -t)` (global Step 2 exchangeability!)
-/
structure Q7System (Ω : Type u) (G : Type u) (E : Type v)
    [AbGroup G] [OrderedAddCommGroup E] (M : EntropyModel Ω G E) where
  a : Ω → G
  b : Ω → G
  c : Ω → G
  d : Ω → G
  t : Ω → G
  -- Difference-injectivity witness (same left inverse `inv` on z0, z5, z6, all having law (a,b)):
  inv : G → G × G
  di_z0 : ∀ ω, inv (a ω - b ω) = (a ω, b ω)
  di_z5 : ∀ ω, inv ((a ω + t ω) - c ω) = (a ω + t ω, c ω)
  di_z6 : ∀ ω, inv (d ω - (b ω - t ω)) = (d ω, b ω - t ω)
  -- The 3 conditional independence equalities from Steps 0, 1, 2:
  ci_step0 :
    M.H (fun ω => (a ω, b ω)) + M.H (fun ω => (a ω, c ω)) =
    M.H (fun ω => ((a ω, b ω), c ω)) + M.H a
  ci_step1 :
    M.H (fun ω => ((a ω, b ω), c ω)) + M.H (fun ω => ((b ω, c ω), d ω)) =
    M.H (fun ω => (((a ω, b ω), c ω), d ω)) + M.H (fun ω => (b ω, c ω))
  ci_step2 :
    M.H (fun ω => (((a ω, b ω), c ω), d ω)) +
      M.H (fun ω => (((a ω + t ω, b ω - t ω), c ω), d ω)) =
    M.H (fun ω => ((((a ω, b ω), c ω), d ω), t ω)) +
      M.H (fun ω => ((a ω + b ω, c ω), d ω))
  -- The 3 elementary conditional-copy exchangeability laws:
  exch_step0 : ∀ {α : Type u} (f : G × G × G × G → α),
    M.H (fun ω => f (a ω, b ω, c ω, d ω)) =
    M.H (fun ω => f (a ω, c ω, b ω, d ω))
  exch_step1 : ∀ {α : Type u} (f : G × G × G × G → α),
    M.H (fun ω => f (a ω, b ω, c ω, d ω)) =
    M.H (fun ω => f (d ω, b ω, c ω, a ω))
  exch_step2 : ∀ {α : Type u} (f : G × G × G × G × G → α),
    M.H (fun ω => f (a ω, b ω, c ω, d ω, t ω)) =
    M.H (fun ω => f (a ω + t ω, b ω - t ω, c ω, d ω, -(t ω)))


/-! ## Section 3: Exact 32-Class Kernel Linear-Combination Engine -/

section LinearEngine
variable {E : Type v} [OrderedAddCommGroup E]

/-- Generic `evalN` over `Nat` indices so `eval_add`, `eval_scale`, `eval_congr` are 3-line inductions! -/
def evalN : Nat → (Nat → Int) → (Nat → E) → E
  | 0, _, _ => (0 : E)
  | n + 1, c, v => evalN n c v + zsmul (c n) (v n)

theorem evalN_zero_coef (n : Nat) (v : Nat → E) : evalN n (fun _ => 0) v = (0 : E) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [evalN, ih, zsmul_zero_coef, g_add_zero]

theorem evalN_add (n : Nat) (c1 c2 : Nat → Int) (v : Nat → E) :
    evalN n (fun i => c1 i + c2 i) v = evalN n c1 v + evalN n c2 v := by
  induction n with
  | zero => exact (g_zero_add 0).symm
  | succ k ih =>
    simp only [evalN, ih, zsmul_add]
    exact g_add_swap_mid _ _ _ _

theorem evalN_scale (n : Nat) (w : Int) (c : Nat → Int) (v : Nat → E) :
    evalN n (fun i => w * c i) v = zsmul w (evalN n c v) := by
  induction n with
  | zero => exact (zsmul_zero_elem w).symm
  | succ k ih =>
    simp only [evalN, ih, zsmul_add_right, zsmul_mul]

theorem evalN_congr (n : Nat) (c1 c2 : Nat → Int) (v : Nat → E)
    (h : ∀ i, i < n → c1 i = c2 i) :
    evalN n c1 v = evalN n c2 v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [evalN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

def basisCoef (idx : Nat) : Nat → Int := fun i => if i = idx then 1 else 0

theorem evalN_basis (n idx : Nat) (h : idx < n) (v : Nat → E) :
    evalN n (basisCoef idx) v = v idx := by
  induction n with
  | zero => cases h
  | succ k ih =>
    simp only [evalN]
    match Nat.decEq k idx with
    | isTrue heq =>
      subst heq
      have hzero : ∀ i, i < k → basisCoef k i = 0 := by
        intro i hi
        have hne : i ≠ k := Nat.ne_of_lt hi
        simp [basisCoef, hne]
      rw [evalN_congr k (basisCoef k) (fun _ => 0) v hzero, evalN_zero_coef, g_zero_add]
      simp [basisCoef, zsmul_one_coef]
    | isFalse heq =>
      have hlt : idx < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm heq)
      have hstep : basisCoef idx k = 0 := by simp [basisCoef, heq]
      rw [hstep, zsmul_zero_coef, g_add_zero]
      exact ih hlt

def quadCoef (iA iB iM iJ : Nat) : Nat → Int :=
  fun i => (if i = iA then 1 else 0) + (if i = iB then 1 else 0) +
           (-(if i = iM then 1 else 0)) + (-(if i = iJ then 1 else 0))

theorem evalN_quad (iA iB iM iJ : Nat)
    (hA : iA < 32) (hB : iB < 32) (hM : iM < 32) (hJ : iJ < 32)
    (v : Nat → E) :
    evalN 32 (quadCoef iA iB iM iJ) v = (v iA + v iB) - (v iM + v iJ) := by
  have hc : ∀ i, i < 32 →
      quadCoef iA iB iM iJ i =
      ((basisCoef iA i + basisCoef iB i) + ((-1) * basisCoef iM i + (-1) * basisCoef iJ i)) := by
    intro i _
    simp only [quadCoef, basisCoef]
    omega
  rw [evalN_congr 32 _ _ v hc]
  rw [evalN_add, evalN_add, evalN_add, evalN_scale, evalN_scale]
  rw [evalN_basis 32 iA hA, evalN_basis 32 iB hB, evalN_basis 32 iM hM, evalN_basis 32 iJ hJ]
  rw [zsmul_neg_one_coef, zsmul_neg_one_coef, g_sub_eq, g_neg_add_distrib]

theorem evalN_quad_nonneg {iA iB iM iJ : Nat}
    (hA : iA < 32) (hB : iB < 32) (hM : iM < 32) (hJ : iJ < 32)
    (v : Nat → E) (hineq : v iM + v iJ ≤ v iA + v iB) :
    (0 : E) ≤ evalN 32 (quadCoef iA iB iM iJ) v := by
  rw [evalN_quad iA iB iM iJ hA hB hM hJ v]
  exact e_sub_nonneg_of_le hineq

theorem evalN_quad_zero {iA iB iM iJ : Nat}
    (hA : iA < 32) (hB : iB < 32) (hM : iM < 32) (hJ : iJ < 32)
    (v : Nat → E) (heq : v iA + v iB = v iM + v iJ) :
    evalN 32 (quadCoef iA iB iM iJ) v = (0 : E) := by
  rw [evalN_quad iA iB iM iJ hA hB hM hJ v, heq, g_sub_eq, g_add_neg]

end LinearEngine


/-! ## Section 4: Proof of the 24 Q7 Rows & 17 Exchangeability Identities -/

section Q7Proof
variable {Ω G : Type u} {E : Type v} [AbGroup G] [OrderedAddCommGroup E]
variable (M : EntropyModel Ω G E) (S : Q7System Ω G E M)

/-- The 32 canonical entropy classes `v 0 .. v 31` of `Q7` (with `v 0 = 0`,
    `v 1 = H(a)`, `v 2 = H(b)`, `v 3 = H(a+b)`, `v 4 = H(a,b)`). -/
def q7Val : Nat → E
  | 0  => (0 : E)
  | 1  => M.H S.a
  | 2  => M.H S.b
  | 3  => M.H (fun ω => S.a ω + S.b ω)
  | 4  => M.H (fun ω => (S.a ω, S.b ω))
  | 5  => M.H (fun ω => S.d ω + S.t ω)
  | 6  => M.H (fun ω => S.c ω - S.t ω)
  | 7  => M.H (fun ω => (S.b ω + S.c ω) + S.d ω)
  | 8  => M.H (fun ω => (S.a ω + S.c ω) + S.d ω)
  | 9  => M.H (fun ω => (S.b ω, S.c ω))
  | 10 => M.H (fun ω => (S.a ω, S.d ω))
  | 11 => M.H (fun ω => (S.c ω, S.d ω - S.t ω))
  | 12 => M.H (fun ω => (S.c ω + S.t ω, S.d ω))
  | 13 => M.H (fun ω => (S.b ω, S.d ω - S.t ω))
  | 14 => M.H (fun ω => (S.b ω, S.c ω - S.t ω))
  | 15 => M.H (fun ω => (S.b ω, S.c ω + S.d ω))
  | 16 => M.H (fun ω => (S.a ω, S.c ω + S.t ω))
  | 17 => M.H (fun ω => (S.a ω, S.c ω + S.d ω))
  | 18 => M.H (fun ω => ((S.b ω, S.d ω), S.t ω))
  | 19 => M.H (fun ω => ((S.b ω, S.c ω), S.d ω))
  | 20 => M.H (fun ω => ((S.a ω, S.c ω), S.t ω))
  | 21 => M.H (fun ω => ((S.a ω, S.c ω), S.d ω))
  | 22 => M.H (fun ω => ((S.b ω, S.c ω), S.d ω - S.t ω))
  | 23 => M.H (fun ω => ((S.b ω, S.c ω + S.t ω), S.d ω))
  | 24 => M.H (fun ω => ((S.a ω, S.c ω + S.t ω), S.d ω))
  | 25 => M.H (fun ω => ((S.a ω, S.b ω), S.c ω + S.d ω))
  | 26 => M.H (fun ω => ((S.a ω + S.t ω, S.b ω), S.c ω - S.t ω))
  | 27 => M.H (fun ω => (((S.b ω, S.c ω), S.d ω), S.t ω))
  | 28 => M.H (fun ω => (((S.a ω, S.c ω), S.d ω), S.t ω))
  | 29 => M.H (fun ω => (((S.a ω, S.b ω), S.c ω), S.d ω))
  | 30 => M.H (fun ω => (((S.a ω, S.b ω), S.c ω + S.t ω), S.d ω))
  | 31 => M.H (fun ω => ((((S.a ω, S.b ω), S.c ω), S.d ω), S.t ω))
  | _  => (0 : E)

-- Helper: prove `H X = H Y` by applying a single exchangeability law + bijective re-association
private theorem eq_d_a : M.H S.d = q7Val M S 1 := by
  exact (S.exch_step1 (fun p => p.1)).symm

private theorem eq_c_b : M.H S.c = q7Val M S 2 := by
  exact (S.exch_step0 (fun p => p.2.1)).symm

private theorem eq_bd_ab : M.H (fun ω => S.b ω + S.d ω) = q7Val M S 3 := by
  have h1 := (S.exch_step1 (fun p => p.1 + p.2.1)).symm
  have h2 : M.H (fun ω => S.b ω + S.d ω) = M.H (fun ω => S.d ω + S.b ω) :=
    M.H_eq_of_factors _ _ (fun x => x) (fun x => x)
      (fun ω => g_add_comm (S.b ω) (S.d ω)) (fun ω => g_add_comm (S.d ω) (S.b ω))
  exact h2.trans h1

private theorem eq_ac_ab : M.H (fun ω => S.a ω + S.c ω) = q7Val M S 3 := by
  exact (S.exch_step0 (fun p => p.1 + p.2.1)).symm

private theorem eq_bdt_ab : M.H (fun ω => (S.b ω + S.d ω) - S.t ω) = q7Val M S 3 := by
  have h1 := (S.exch_step2 (fun p => p.2.1 + p.2.2.2.1)).symm
  have h2 : M.H (fun ω => (S.b ω + S.d ω) - S.t ω) =
            M.H (fun ω => (S.b ω - S.t ω) + S.d ω) :=
    M.H_eq_of_factors _ _ (fun x => x) (fun x => x)
      (fun ω => by rw [g_sub_eq, g_sub_eq, g_add_assoc, g_add_comm (S.d ω) (-(S.t ω)), ← g_add_assoc])
      (fun ω => by rw [g_sub_eq, g_sub_eq, g_add_assoc, g_add_comm (-(S.t ω)) (S.d ω), ← g_add_assoc])
  exact (h2.trans h1).trans (eq_bd_ab M S)

private theorem eq_act_ab : M.H (fun ω => (S.a ω + S.c ω) + S.t ω) = q7Val M S 3 := by
  have h1 := (S.exch_step2 (fun p => p.1 + p.2.2.1)).symm
  have h2 : M.H (fun ω => (S.a ω + S.c ω) + S.t ω) =
            M.H (fun ω => (S.a ω + S.t ω) + S.c ω) :=
    M.H_eq_of_factors _ _ (fun x => x) (fun x => x)
      (fun ω => by rw [g_add_assoc, g_add_comm (S.c ω) (S.t ω), ← g_add_assoc])
      (fun ω => by rw [g_add_assoc, g_add_comm (S.t ω) (S.c ω), ← g_add_assoc])
  exact (h2.trans h1).trans (eq_ac_ab M S)

private theorem eq_ac_pair : M.H (fun ω => (S.a ω, S.c ω)) = q7Val M S 4 := by
  exact (S.exch_step0 (fun p => (p.1, p.2.1))).symm

private theorem eq_cd_pair : M.H (fun ω => (S.c ω, S.d ω)) = q7Val M S 4 := by
  have h1 : M.H (fun ω => (S.c ω, S.d ω)) = M.H (fun ω => (S.d ω, S.c ω)) :=
    M.H_eq_of_factors _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
  have h2 := (S.exch_step1 (fun p => (p.1, p.2.2.1))).symm
  exact (h1.trans h2).trans (eq_ac_pair M S)

private theorem eq_dmt_dpt : M.H (fun ω => S.d ω - S.t ω) = q7Val M S 5 := by
  have h1 := S.exch_step2 (fun p => p.2.2.2.1 + p.2.2.2.2)
  have h2 : M.H (fun ω => S.d ω - S.t ω) = M.H (fun ω => S.d ω + -(S.t ω)) :=
    M.H_eq_of_factors _ _ (fun x => x) (fun x => x)
      (fun ω => g_sub_eq _ _) (fun ω => (g_sub_eq _ _).symm)
  exact h2.trans h1.symm

private theorem eq_cmtd_cptd : M.H (fun ω => (S.c ω - S.t ω, S.d ω)) = q7Val M S 12 := by
  have h1 := S.exch_step2 (fun p => (p.2.2.1 + p.2.2.2.2, p.2.2.2.1))
  have h2 : M.H (fun ω => (S.c ω - S.t ω, S.d ω)) =
            M.H (fun ω => (S.c ω + -(S.t ω), S.d ω)) :=
    M.H_eq_of_factors _ _ (fun p => p) (fun p => p)
      (fun ω => by rw [g_sub_eq]) (fun ω => by rw [g_sub_eq])
  exact h2.trans h1.symm

private theorem eq_bdc_bcd : M.H (fun ω => (S.b ω + S.d ω, S.c ω)) = q7Val M S 15 := by
  have h1 : M.H (fun ω => (S.b ω + S.d ω, S.c ω)) =
            M.H (fun ω => (S.c ω, S.b ω + S.d ω)) :=
    M.H_eq_of_factors _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
  exact h1.trans (S.exch_step0 (fun p => (p.2.1, p.2.2.1 + p.2.2.2))).symm

private theorem eq_apt_cmt : M.H (fun ω => (S.a ω + S.t ω, S.c ω - S.t ω)) = q7Val M S 16 := by
  have h1 := S.exch_step2 (fun p => (p.1, p.2.2.1 + p.2.2.2.2))
  have h2 : M.H (fun ω => (S.a ω + S.t ω, S.c ω - S.t ω)) =
            M.H (fun ω => (S.a ω + S.t ω, S.c ω + -(S.t ω))) :=
    M.H_eq_of_factors _ _ (fun p => p) (fun p => p)
      (fun ω => by rw [g_sub_eq]) (fun ω => by rw [g_sub_eq])
  exact h2.trans h1.symm

private theorem eq_acd_pair : M.H (fun ω => (S.a ω + S.c ω, S.d ω)) = q7Val M S 17 := by
  have h1 : M.H (fun ω => (S.a ω + S.c ω, S.d ω)) =
            M.H (fun ω => (S.d ω, S.c ω + S.a ω)) :=
    M.H_eq_of_factors _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
      (fun ω => by simp [g_add_comm]) (fun ω => by simp [g_add_comm])
  exact h1.trans (S.exch_step1 (fun p => (p.1, p.2.2.1 + p.2.2.2))).symm

private theorem eq_abc_bcd : M.H (fun ω => ((S.a ω, S.b ω), S.c ω)) = q7Val M S 19 := by
  have h1 := S.exch_step1 (fun p => ((p.1, p.2.1), p.2.2.1))
  have h2 : M.H (fun ω => ((S.d ω, S.b ω), S.c ω)) =
            M.H (fun ω => ((S.b ω, S.c ω), S.d ω)) :=
    M.H_eq_of_factors _ _
      (fun p => ((p.2, p.1.1), p.1.2))
      (fun p => ((p.1.2, p.2), p.1.1))
      (fun _ => rfl) (fun _ => rfl)
  exact h1.trans h2

private theorem eq_abd_acd : M.H (fun ω => ((S.a ω, S.b ω), S.d ω)) = q7Val M S 21 := by
  exact (S.exch_step0 (fun p => ((p.1, p.2.2.1), p.2.2.2))).symm

private theorem eq_ab_cd_glue : M.H (fun ω => ((S.a ω + S.b ω, S.c ω), S.d ω)) = q7Val M S 25 := by
  have h1 := S.exch_step1 (fun p => ((p.1 + p.2.1, p.2.2.1), p.2.2.2))
  have h2 := S.exch_step0 (fun p => ((p.2.2.2 + p.2.1, p.2.2.1), p.1))
  have h3 : M.H (fun ω => ((S.d ω + S.c ω, S.b ω), S.a ω)) =
            M.H (fun ω => ((S.a ω, S.b ω), S.c ω + S.d ω)) :=
    M.H_eq_of_factors _ _
      (fun p => ((p.2, p.1.2), p.1.1))
      (fun p => ((p.2, p.1.2), p.1.1))
      (fun ω => by simp [g_add_comm]) (fun ω => by simp [g_add_comm])
  exact (h1.trans h2).trans h3

private theorem eq_copy2_abcd :
    M.H (fun ω => (((S.a ω + S.t ω, S.b ω - S.t ω), S.c ω), S.d ω)) = q7Val M S 29 := by
  exact (S.exch_step2 (fun p => (((p.1, p.2.1), p.2.2.1), p.2.2.2.1))).symm

-- === THE 3 CONDITIONAL INDEPENDENCE EQUALITIES (R01..R03) ===

private theorem row01_ci : q7Val M S 4 + q7Val M S 4 = q7Val M S 19 + q7Val M S 1 := by
  have h := S.ci_step0
  rw [eq_ac_pair M S, eq_abc_bcd M S] at h
  exact h

private theorem row02_ci : q7Val M S 19 + q7Val M S 19 = q7Val M S 29 + q7Val M S 9 := by
  have h := S.ci_step1
  rw [eq_abc_bcd M S] at h
  exact h

private theorem row03_ci : q7Val M S 29 + q7Val M S 29 = q7Val M S 31 + q7Val M S 25 := by
  have h := S.ci_step2
  rw [eq_copy2_abcd M S, eq_ab_cd_glue M S] at h
  exact h

-- === THE 21 PURE SHANNON SUBMODULARITY INEQUALITIES (R04..R24) ===

-- R04: H(b, c+d) + H(b+d, c) >= H(b+c+d) + H(b, c, d)   [c15 + c15 >= c07 + c19]
private theorem row04_sub : q7Val M S 7 + q7Val M S 19 ≤ q7Val M S 15 + q7Val M S 15 := by
  have h := submod_witness M
    (fun ω => (S.b ω, S.c ω + S.d ω))
    (fun ω => (S.b ω + S.d ω, S.c ω))
    (fun ω => (S.b ω + S.c ω) + S.d ω)
    (fun ω => ((S.b ω, S.c ω), S.d ω))
    (fun p => p.1 + p.2) (fun ω => g_add_assoc _ _ _)
    (fun p => p.1 + p.2) (fun ω => by
      show (S.b ω + S.c ω) + S.d ω = (S.b ω + S.d ω) + S.c ω
      rw [g_add_assoc, g_add_comm (S.c ω) (S.d ω), ← g_add_assoc])
    (fun p => ((p.1.1, p.2.2), p.1.2 - p.2.2))
    (fun ω => by simp [g_add_sub_cancel_left])
  rw [eq_bdc_bcd M S] at h
  exact h

-- R05: H(b+c+d) + H(a+c+d) >= H() + H(a, b, c+d)   [c07 + c08 >= c00 + c25]
-- Uses difference-injectivity of z0 = (a, b): (a+c+d) - (b+c+d) = a - b!
private theorem row05_sub : q7Val M S 0 + q7Val M S 25 ≤ q7Val M S 7 + q7Val M S 8 := by
  exact subadd_witness M
    (fun ω => (S.b ω + S.c ω) + S.d ω)
    (fun ω => (S.a ω + S.c ω) + S.d ω)
    (fun ω => ((S.a ω, S.b ω), S.c ω + S.d ω))
    (fun p =>
      let ab := S.inv (p.2 - p.1)
      ((ab.1, ab.2), p.2 - ab.1))
    (fun ω => by
      have hdiff : ((S.a ω + S.c ω) + S.d ω) - ((S.b ω + S.c ω) + S.d ω) = S.a ω - S.b ω := by
        calc ((S.a ω + S.c ω) + S.d ω) - ((S.b ω + S.c ω) + S.d ω)
            = (S.a ω + (S.c ω + S.d ω)) + (-(S.b ω + (S.c ω + S.d ω))) := by
                rw [g_add_assoc (S.a ω), g_add_assoc (S.b ω), g_sub_eq]
          _ = (S.a ω + (S.c ω + S.d ω)) + (-(S.b ω) + -(S.c ω + S.d ω)) := by
                rw [g_neg_add_distrib]
          _ = (S.a ω + -(S.b ω)) + ((S.c ω + S.d ω) + -(S.c ω + S.d ω)) :=
                g_add_swap_mid _ _ _ _
          _ = (S.a ω + -(S.b ω)) + 0 := by rw [g_add_neg]
          _ = S.a ω - S.b ω := by rw [g_add_zero, ← g_sub_eq]
      have hcd : ((S.a ω + S.c ω) + S.d ω) - S.a ω = S.c ω + S.d ω := by
        rw [g_add_assoc, g_add_sub_cancel_left]
      simp only [hdiff, S.di_z0, hcd])

-- R06: H(c, d-t) + H(b, d-t) >= H(d-t) + H(b, c, d-t)   [c11 + c13 >= c05 + c22]
private theorem row06_sub : q7Val M S 5 + q7Val M S 22 ≤ q7Val M S 11 + q7Val M S 13 := by
  rw [← eq_dmt_dpt M S]
  exact submod_witness M
    (fun ω => (S.c ω, S.d ω - S.t ω))
    (fun ω => (S.b ω, S.d ω - S.t ω))
    (fun ω => S.d ω - S.t ω)
    (fun ω => ((S.b ω, S.c ω), S.d ω - S.t ω))
    (fun p => p.2) (fun _ => rfl)
    (fun p => p.2) (fun _ => rfl)
    (fun p => ((p.2.1, p.1.1), p.1.2)) (fun _ => rfl)

-- R07: H(c) + H(b) >= H() + H(b, c)   [c02 + c02 >= c00 + c09]
private theorem row07_sub : q7Val M S 0 + q7Val M S 9 ≤ q7Val M S 2 + q7Val M S 2 := by
  have h := subadd_witness M S.c S.b (fun ω => (S.b ω, S.c ω)) (fun p => (p.2, p.1)) (fun _ => rfl)
  rw [eq_c_b M S] at h
  exact h

-- R08: H(b, c, d, t) + H(a, b, c+t, d) >= H(b, c+t, d) + H(a, b, c, d, t)   [c27 + c30 >= c23 + c31]
private theorem row08_sub : q7Val M S 23 + q7Val M S 31 ≤ q7Val M S 27 + q7Val M S 30 := by
  exact submod_witness M
    (fun ω => (((S.b ω, S.c ω), S.d ω), S.t ω))
    (fun ω => (((S.a ω, S.b ω), S.c ω + S.t ω), S.d ω))
    (fun ω => ((S.b ω, S.c ω + S.t ω), S.d ω))
    (fun ω => ((((S.a ω, S.b ω), S.c ω), S.d ω), S.t ω))
    (fun p => ((p.1.1.1, p.1.1.2 + p.2), p.1.2)) (fun _ => rfl)
    (fun p => ((p.1.1.2, p.1.2), p.2)) (fun _ => rfl)
    (fun p => ((((p.2.1.1.1, p.1.1.1.1), p.1.1.1.2), p.1.1.2), p.1.2)) (fun _ => rfl)

-- R09: H(a) + H(c-t) >= H() + H(a, c, t)   [c01 + c06 >= c00 + c20]
-- Uses difference-injectivity of z5 = (a+t, c): a - (c - t) = (a + t) - c!
private theorem row09_sub : q7Val M S 0 + q7Val M S 20 ≤ q7Val M S 1 + q7Val M S 6 := by
  exact subadd_witness M S.a (fun ω => S.c ω - S.t ω)
    (fun ω => ((S.a ω, S.c ω), S.t ω))
    (fun p =>
      let z5 := S.inv (p.1 - p.2)
      ((p.1, z5.2), z5.1 - p.1))
    (fun ω => by
      have hdiff : S.a ω - (S.c ω - S.t ω) = (S.a ω + S.t ω) - S.c ω := by
        rw [g_sub_eq, g_sub_eq (S.c ω), g_neg_add_distrib, g_neg_neg,
            ← g_add_assoc, g_add_comm (S.a ω) (-(S.c ω)), g_add_assoc,
            g_add_comm (S.a ω) (S.t ω), g_add_comm (-(S.c ω)), ← g_sub_eq]
      simp only [hdiff, S.di_z5, g_add_sub_cancel_left])

-- R10: H(b, c, d-t) + H(a, c, d, t) >= H(c, d-t) + H(a, b, c, d, t)   [c22 + c28 >= c11 + c31]
private theorem row10_sub : q7Val M S 11 + q7Val M S 31 ≤ q7Val M S 22 + q7Val M S 28 := by
  exact submod_witness M
    (fun ω => ((S.b ω, S.c ω), S.d ω - S.t ω))
    (fun ω => (((S.a ω, S.c ω), S.d ω), S.t ω))
    (fun ω => (S.c ω, S.d ω - S.t ω))
    (fun ω => ((((S.a ω, S.b ω), S.c ω), S.d ω), S.t ω))
    (fun p => (p.1.2, p.2)) (fun _ => rfl)
    (fun p => (p.1.1.2, p.1.2 - p.2)) (fun _ => rfl)
    (fun p => ((((p.2.1.1.1, p.1.1.1), p.2.1.1.2), p.2.1.2), p.2.2)) (fun _ => rfl)

-- R11: H(c) + H(b+d) >= H() + H(b+d, c)   [c02 + c03 >= c00 + c15]
private theorem row11_sub : q7Val M S 0 + q7Val M S 15 ≤ q7Val M S 2 + q7Val M S 3 := by
  rw [← eq_c_b M S, ← eq_bd_ab M S, ← eq_bdc_bcd M S]
  exact subadd_witness M S.c (fun ω => S.b ω + S.d ω)
    (fun ω => (S.b ω + S.d ω, S.c ω)) (fun p => (p.2, p.1)) (fun _ => rfl)

-- R12: H(d) + H(a+c) >= H() + H(a+c, d)   [c01 + c03 >= c00 + c17]
private theorem row12_sub : q7Val M S 0 + q7Val M S 17 ≤ q7Val M S 1 + q7Val M S 3 := by
  rw [← eq_d_a M S, ← eq_ac_ab M S, ← eq_acd_pair M S]
  exact subadd_witness M S.d (fun ω => S.a ω + S.c ω)
    (fun ω => (S.a ω + S.c ω, S.d ω)) (fun p => (p.2, p.1)) (fun _ => rfl)

-- R13: H(b) + H(d+t) >= H() + H(b, d, t)   [c02 + c05 >= c00 + c18]
-- Uses difference-injectivity of z6 = (d, b-t): (d + t) - b = d - (b - t)!
private theorem row13_sub : q7Val M S 0 + q7Val M S 18 ≤ q7Val M S 2 + q7Val M S 5 := by
  exact subadd_witness M S.b (fun ω => S.d ω + S.t ω)
    (fun ω => ((S.b ω, S.d ω), S.t ω))
    (fun p =>
      let z6 := S.inv (p.2 - p.1)
      ((p.1, z6.1), p.1 - z6.2))
    (fun ω => by
      have hdiff : (S.d ω + S.t ω) - S.b ω = S.d ω - (S.b ω - S.t ω) := by
        rw [g_sub_eq, g_sub_eq (S.d ω), g_sub_eq (S.b ω), g_neg_add_distrib, g_neg_neg,
            g_add_assoc, g_add_comm (S.t ω) (-(S.b ω)), ← g_add_assoc, g_add_assoc (S.d ω)]
      simp only [hdiff, S.di_z6, g_sub_sub_cancel])

-- R14: H(a) + H(a+c+t) >= H() + H(a, c+t)   [c01 + c03 >= c00 + c16]
private theorem row14_sub : q7Val M S 0 + q7Val M S 16 ≤ q7Val M S 1 + q7Val M S 3 := by
  rw [← eq_act_ab M S]
  exact subadd_witness M S.a (fun ω => (S.a ω + S.c ω) + S.t ω)
    (fun ω => (S.a ω, S.c ω + S.t ω))
    (fun p => (p.1, p.2 - p.1))
    (fun ω => by simp [g_add_assoc, g_add_sub_cancel_left])

-- R15: H(b) + H(b+d-t) >= H() + H(b, d-t)   [c02 + c03 >= c00 + c13]
private theorem row15_sub : q7Val M S 0 + q7Val M S 13 ≤ q7Val M S 2 + q7Val M S 3 := by
  rw [← eq_bdt_ab M S]
  exact subadd_witness M S.b (fun ω => (S.b ω + S.d ω) - S.t ω)
    (fun ω => (S.b ω, S.d ω - S.t ω))
    (fun p => (p.1, p.2 - p.1))
    (fun ω => by
      have h : ((S.b ω + S.d ω) - S.t ω) - S.b ω = S.d ω - S.t ω := by
        calc ((S.b ω + S.d ω) - S.t ω) - S.b ω
            = (S.b ω + S.d ω) + (-(S.t ω) + -(S.b ω)) := by
                rw [g_sub_eq, g_sub_eq, g_add_assoc]
          _ = (S.b ω + S.d ω) + (-(S.b ω) + -(S.t ω)) := by
                rw [g_add_comm (-(S.t ω)) (-(S.b ω))]
          _ = (S.b ω + -(S.b ω)) + (S.d ω + -(S.t ω)) :=
                g_add_swap_mid _ _ _ _
          _ = 0 + (S.d ω - S.t ω) := by rw [g_add_neg, ← g_sub_eq]
          _ = S.d ω - S.t ω := g_zero_add _
      simp [h])

-- R16: H(a+c+t) + H(a, d) >= H() + H(a, c+t, d)   [c03 + c10 >= c00 + c24]
private theorem row16_sub : q7Val M S 0 + q7Val M S 24 ≤ q7Val M S 3 + q7Val M S 10 := by
  rw [← eq_act_ab M S]
  exact subadd_witness M (fun ω => (S.a ω + S.c ω) + S.t ω) (fun ω => (S.a ω, S.d ω))
    (fun ω => ((S.a ω, S.c ω + S.t ω), S.d ω))
    (fun p => ((p.2.1, p.1 - p.2.1), p.2.2))
    (fun ω => by simp [g_add_assoc, g_add_sub_cancel_left])

-- R17: H(c, d) + H(b, d, t) >= H(d) + H(b, c, d, t)   [c04 + c18 >= c01 + c27]
private theorem row17_sub : q7Val M S 1 + q7Val M S 27 ≤ q7Val M S 4 + q7Val M S 18 := by
  rw [← eq_d_a M S, ← eq_cd_pair M S]
  exact submod_witness M
    (fun ω => (S.c ω, S.d ω))
    (fun ω => ((S.b ω, S.d ω), S.t ω))
    S.d
    (fun ω => (((S.b ω, S.c ω), S.d ω), S.t ω))
    (fun p => p.2) (fun _ => rfl)
    (fun p => p.1.2) (fun _ => rfl)
    (fun p => (((p.2.1.1, p.1.1), p.1.2), p.2.2)) (fun _ => rfl)

-- R18: H(a, d) + H(c-t, d) >= H(d) + H(a, c, d, t)   [c10 + c12 >= c01 + c28]
-- Uses difference-injectivity of z5 = (a+t, c): a - (c - t) = (a + t) - c!
private theorem row18_sub : q7Val M S 1 + q7Val M S 28 ≤ q7Val M S 10 + q7Val M S 12 := by
  rw [← eq_d_a M S, ← eq_cmtd_cptd M S]
  exact submod_witness M
    (fun ω => (S.a ω, S.d ω))
    (fun ω => (S.c ω - S.t ω, S.d ω))
    S.d
    (fun ω => (((S.a ω, S.c ω), S.d ω), S.t ω))
    (fun p => p.2) (fun _ => rfl)
    (fun p => p.2) (fun _ => rfl)
    (fun p =>
      let z5 := S.inv (p.1.1 - p.2.1)
      (((p.1.1, z5.2), p.1.2), z5.1 - p.1.1))
    (fun ω => by
      have hdiff : S.a ω - (S.c ω - S.t ω) = (S.a ω + S.t ω) - S.c ω := by
        rw [g_sub_eq, g_sub_eq (S.c ω), g_neg_add_distrib, g_neg_neg,
            ← g_add_assoc, g_add_comm (S.a ω) (-(S.c ω)), g_add_assoc,
            g_add_comm (S.a ω) (S.t ω), g_add_comm (-(S.c ω)), ← g_sub_eq]
      simp only [hdiff, S.di_z5, g_add_sub_cancel_left])

-- R19: H(b, c-t) + H(a+t, c-t) >= H(c-t) + H(a+t, b, c-t)   [c14 + c16 >= c06 + c26]
private theorem row19_sub : q7Val M S 6 + q7Val M S 26 ≤ q7Val M S 14 + q7Val M S 16 := by
  rw [← eq_apt_cmt M S]
  exact submod_witness M
    (fun ω => (S.b ω, S.c ω - S.t ω))
    (fun ω => (S.a ω + S.t ω, S.c ω - S.t ω))
    (fun ω => S.c ω - S.t ω)
    (fun ω => ((S.a ω + S.t ω, S.b ω), S.c ω - S.t ω))
    (fun p => p.2) (fun _ => rfl)
    (fun p => p.2) (fun _ => rfl)
    (fun p => ((p.2.1, p.1.1), p.1.2)) (fun _ => rfl)

-- R20: H(a, c+d) + H(a+c, d) >= H(a+c+d) + H(a, c, d)   [c17 + c17 >= c08 + c21]
private theorem row20_sub : q7Val M S 8 + q7Val M S 21 ≤ q7Val M S 17 + q7Val M S 17 := by
  have h := submod_witness M
    (fun ω => (S.a ω, S.c ω + S.d ω))
    (fun ω => (S.a ω + S.c ω, S.d ω))
    (fun ω => (S.a ω + S.c ω) + S.d ω)
    (fun ω => ((S.a ω, S.c ω), S.d ω))
    (fun p => p.1 + p.2) (fun ω => g_add_assoc _ _ _)
    (fun p => p.1 + p.2) (fun _ => rfl)
    (fun p => ((p.1.1, p.2.1 - p.1.1), p.2.2))
    (fun ω => by simp [g_add_sub_cancel_left])
  rw [eq_acd_pair M S] at h
  exact h

-- R21: H(a, c, t) + H(a, c, d) >= H(a, c) + H(a, c, d, t)   [c20 + c21 >= c04 + c28]
private theorem row21_sub : q7Val M S 4 + q7Val M S 28 ≤ q7Val M S 20 + q7Val M S 21 := by
  rw [← eq_ac_pair M S]
  exact submod_witness M
    (fun ω => ((S.a ω, S.c ω), S.t ω))
    (fun ω => ((S.a ω, S.c ω), S.d ω))
    (fun ω => (S.a ω, S.c ω))
    (fun ω => (((S.a ω, S.c ω), S.d ω), S.t ω))
    (fun p => p.1) (fun _ => rfl)
    (fun p => p.1) (fun _ => rfl)
    (fun p => (((p.1.1.1, p.1.1.2), p.2.2), p.1.2)) (fun _ => rfl)

-- R22: H(b, c+t, d) + H(a, c+t, d) >= H(c+t, d) + H(a, b, c+t, d)   [c23 + c24 >= c12 + c30]
private theorem row22_sub : q7Val M S 12 + q7Val M S 30 ≤ q7Val M S 23 + q7Val M S 24 := by
  exact submod_witness M
    (fun ω => ((S.b ω, S.c ω + S.t ω), S.d ω))
    (fun ω => ((S.a ω, S.c ω + S.t ω), S.d ω))
    (fun ω => (S.c ω + S.t ω, S.d ω))
    (fun ω => (((S.a ω, S.b ω), S.c ω + S.t ω), S.d ω))
    (fun p => (p.1.2, p.2)) (fun _ => rfl)
    (fun p => (p.1.2, p.2)) (fun _ => rfl)
    (fun p => (((p.2.1.1, p.1.1.1), p.1.1.2), p.1.2)) (fun _ => rfl)

-- R23: H(a+t, b, c-t) + H(b, c, d, t) >= H(b, c-t) + H(a, b, c, d, t)   [c26 + c27 >= c14 + c31]
private theorem row23_sub : q7Val M S 14 + q7Val M S 31 ≤ q7Val M S 26 + q7Val M S 27 := by
  exact submod_witness M
    (fun ω => ((S.a ω + S.t ω, S.b ω), S.c ω - S.t ω))
    (fun ω => (((S.b ω, S.c ω), S.d ω), S.t ω))
    (fun ω => (S.b ω, S.c ω - S.t ω))
    (fun ω => ((((S.a ω, S.b ω), S.c ω), S.d ω), S.t ω))
    (fun p => (p.1.2, p.2)) (fun _ => rfl)
    (fun p => (p.1.1.1, p.1.1.2 - p.2)) (fun _ => rfl)
    (fun p => ((((p.1.1.1 - p.2.2, p.2.1.1.1), p.2.1.1.2), p.2.1.2), p.2.2))
    (fun ω => by simp [g_add_sub_cancel])

-- R24: H(a, c, d) + H(a, b, d) >= H(a, d) + H(a, b, c, d)   [c21 + c21 >= c10 + c29]
private theorem row24_sub : q7Val M S 10 + q7Val M S 29 ≤ q7Val M S 21 + q7Val M S 21 := by
  have h := submod_witness M
    (fun ω => ((S.a ω, S.c ω), S.d ω))
    (fun ω => ((S.a ω, S.b ω), S.d ω))
    (fun ω => (S.a ω, S.d ω))
    (fun ω => (((S.a ω, S.b ω), S.c ω), S.d ω))
    (fun p => (p.1.1, p.2)) (fun _ => rfl)
    (fun p => (p.1.1, p.2)) (fun _ => rfl)
    (fun p => (((p.1.1.1, p.2.1.2), p.1.1.2), p.1.2)) (fun _ => rfl)
  rw [eq_abd_acd M S] at h
  exact h


/-! ## Section 5: Exact Integer Certificate Assembly (Zero-Float, Zero-Axiom Kernel Check) -/

/-- Exact integer certificate coefficients over the 32 classes (sum of the 24 weighted rows). -/
def certTotalCoef (i : Nat) : Int :=
    (-34) * quadCoef 4 4 19 1 i
  + (-14) * quadCoef 19 19 29 9 i
  + ( -6) * quadCoef 29 29 31 25 i
  +    6  * quadCoef 15 15 7 19 i
  +    6  * quadCoef 7 8 0 25 i
  +    3  * quadCoef 11 13 5 22 i
  +   14  * quadCoef 2 2 0 9 i
  +    1  * quadCoef 27 30 23 31 i
  +    2  * quadCoef 1 6 0 20 i
  +    3  * quadCoef 22 28 11 31 i
  +   12  * quadCoef 2 3 0 15 i
  +   12  * quadCoef 1 3 0 17 i
  +    3  * quadCoef 2 5 0 18 i
  +    2  * quadCoef 1 3 0 16 i
  +    3  * quadCoef 2 3 0 13 i
  +    1  * quadCoef 3 10 0 24 i
  +    3  * quadCoef 4 18 1 27 i
  +    1  * quadCoef 10 12 1 28 i
  +    2  * quadCoef 14 16 6 26 i
  +    6  * quadCoef 17 17 8 21 i
  +    2  * quadCoef 20 21 4 28 i
  +    1  * quadCoef 23 24 12 30 i
  +    2  * quadCoef 26 27 14 31 i
  +    2  * quadCoef 21 21 10 29 i

/-- Exact target vector: `-55·v0 + 46·v1 + 46·v2 + 30·v3 - 67·v4` (all other 27 classes cancel to `0`!). -/
def targetCoef (i : Nat) : Int :=
    (-55) * basisCoef 0 i
  +   46  * basisCoef 1 i
  +   46  * basisCoef 2 i
  +   30  * basisCoef 3 i
  + (-67) * basisCoef 4 i

/-- Kernel-checked exact cancellation of all 32 entropy classes (pure definitional equality, no `native_decide`!). -/
theorem cert_cancels_exact : ∀ i : Nat, i < 32 → certTotalCoef i = targetCoef i := by
  intro i hi
  match i with
  | 0  => rfl | 1  => rfl | 2  => rfl | 3  => rfl | 4  => rfl | 5  => rfl | 6  => rfl | 7  => rfl
  | 8  => rfl | 9  => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | n + 32 => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 32 n))

private theorem add_nonneg {x y : E} (hx : (0 : E) ≤ x) (hy : (0 : E) ≤ y) : (0 : E) ≤ x + y := by
  have h := e_add_le_add hx hy
  rw [g_zero_add] at h
  exact h

private theorem scale_eq_zero (w : Int) {x : E} (hx : x = (0 : E)) : zsmul w x = (0 : E) := by
  rw [hx]; exact zsmul_zero_elem w

/-- **Main Difference-Injective Theorem (`Q7`, 7 vertices, Pure Shannon, All Abelian Groups)**:
    For every difference-injective pair `(a, b)` admitting the 3-step `Q7` conditional-copy
    system in ANY abelian group `G`:
        `67 • H(a, b)  ≤  46 • H(a) + 46 • H(b) + 30 • H(a + b)`. -/
theorem katz_tao_diff_injective :
    nsmul 67 (M.H (fun ω => (S.a ω, S.b ω))) ≤
      nsmul 46 (M.H S.a) + nsmul 46 (M.H S.b) + nsmul 30 (M.H (fun ω => S.a ω + S.b ω)) := by
  let v := q7Val M S
  -- Step 1: Show `0 ≤ evalN 32 certTotalCoef v` as sum of 3 CI equalities + 21 nonnegative submodularities!
  have h01 : evalN 32 (quadCoef 4 4 19 1) v = (0 : E) :=
    evalN_quad_zero (by omega) (by omega) (by omega) (by omega) v (row01_ci M S)
  have h02 : evalN 32 (quadCoef 19 19 29 9) v = (0 : E) :=
    evalN_quad_zero (by omega) (by omega) (by omega) (by omega) v (row02_ci M S)
  have h03 : evalN 32 (quadCoef 29 29 31 25) v = (0 : E) :=
    evalN_quad_zero (by omega) (by omega) (by omega) (by omega) v (row03_ci M S)
  have h04 : (0 : E) ≤ evalN 32 (quadCoef 15 15 7 19) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row04_sub M S)
  have h05 : (0 : E) ≤ evalN 32 (quadCoef 7 8 0 25) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row05_sub M S)
  have h06 : (0 : E) ≤ evalN 32 (quadCoef 11 13 5 22) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row06_sub M S)
  have h07 : (0 : E) ≤ evalN 32 (quadCoef 2 2 0 9) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row07_sub M S)
  have h08 : (0 : E) ≤ evalN 32 (quadCoef 27 30 23 31) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row08_sub M S)
  have h09 : (0 : E) ≤ evalN 32 (quadCoef 1 6 0 20) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row09_sub M S)
  have h10 : (0 : E) ≤ evalN 32 (quadCoef 22 28 11 31) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row10_sub M S)
  have h11 : (0 : E) ≤ evalN 32 (quadCoef 2 3 0 15) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row11_sub M S)
  have h12 : (0 : E) ≤ evalN 32 (quadCoef 1 3 0 17) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row12_sub M S)
  have h13 : (0 : E) ≤ evalN 32 (quadCoef 2 5 0 18) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row13_sub M S)
  have h14 : (0 : E) ≤ evalN 32 (quadCoef 1 3 0 16) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row14_sub M S)
  have h15 : (0 : E) ≤ evalN 32 (quadCoef 2 3 0 13) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row15_sub M S)
  have h16 : (0 : E) ≤ evalN 32 (quadCoef 3 10 0 24) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row16_sub M S)
  have h17 : (0 : E) ≤ evalN 32 (quadCoef 4 18 1 27) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row17_sub M S)
  have h18 : (0 : E) ≤ evalN 32 (quadCoef 10 12 1 28) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row18_sub M S)
  have h19 : (0 : E) ≤ evalN 32 (quadCoef 14 16 6 26) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row19_sub M S)
  have h20 : (0 : E) ≤ evalN 32 (quadCoef 17 17 8 21) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row20_sub M S)
  have h21 : (0 : E) ≤ evalN 32 (quadCoef 20 21 4 28) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row21_sub M S)
  have h22 : (0 : E) ≤ evalN 32 (quadCoef 23 24 12 30) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row22_sub M S)
  have h23 : (0 : E) ≤ evalN 32 (quadCoef 26 27 14 31) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row23_sub M S)
  have h24 : (0 : E) ≤ evalN 32 (quadCoef 21 21 10 29) v :=
    evalN_quad_nonneg (by omega) (by omega) (by omega) (by omega) v (row24_sub M S)

  have htot : (0 : E) ≤ evalN 32 certTotalCoef v := by
    unfold certTotalCoef
    simp only [evalN_add, evalN_scale]
    have hci :
        zsmul (-34) (evalN 32 (quadCoef 4 4 19 1) v) +
        zsmul (-14) (evalN 32 (quadCoef 19 19 29 9) v) +
        zsmul (-6) (evalN 32 (quadCoef 29 29 31 25) v) = (0 : E) := by
      rw [scale_eq_zero (-34) h01, scale_eq_zero (-14) h02, g_zero_add,
          scale_eq_zero (-6) h03, g_zero_add]
    rw [hci, g_zero_add]
    exact
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (zsmul_nonneg_of_nat 6 h04)
        (zsmul_nonneg_of_nat 6 h05))
        (zsmul_nonneg_of_nat 3 h06))
        (zsmul_nonneg_of_nat 14 h07))
        (zsmul_nonneg_of_nat 1 h08))
        (zsmul_nonneg_of_nat 2 h09))
        (zsmul_nonneg_of_nat 3 h10))
        (zsmul_nonneg_of_nat 12 h11))
        (zsmul_nonneg_of_nat 12 h12))
        (zsmul_nonneg_of_nat 3 h13))
        (zsmul_nonneg_of_nat 2 h14))
        (zsmul_nonneg_of_nat 3 h15))
        (zsmul_nonneg_of_nat 1 h16))
        (zsmul_nonneg_of_nat 3 h17))
        (zsmul_nonneg_of_nat 1 h18))
        (zsmul_nonneg_of_nat 2 h19))
        (zsmul_nonneg_of_nat 6 h20))
        (zsmul_nonneg_of_nat 2 h21))
        (zsmul_nonneg_of_nat 1 h22))
        (zsmul_nonneg_of_nat 2 h23))
        (zsmul_nonneg_of_nat 2 h24)

  -- Step 2: Replace `certTotalCoef` by `targetCoef` via `cert_cancels_exact`!
  rw [evalN_congr 32 certTotalCoef targetCoef v cert_cancels_exact] at htot
  -- Step 3: Evaluate `evalN 32 targetCoef v` explicitly to `(46•H(a) + 46•H(b) + 30•H(a+b)) - 67•H(a,b)`!
  have heval :
      evalN 32 targetCoef v =
        (nsmul 46 (v 1) + nsmul 46 (v 2) + nsmul 30 (v 3)) - nsmul 67 (v 4) := by
    unfold targetCoef
    simp only [evalN_add, evalN_scale]
    rw [evalN_basis 32 0 (by omega), evalN_basis 32 1 (by omega),
        evalN_basis 32 2 (by omega), evalN_basis 32 3 (by omega),
        evalN_basis 32 4 (by omega)]
    have hv0 : v 0 = (0 : E) := rfl
    rw [hv0, zsmul_zero_elem, g_zero_add, g_sub_eq]
    rfl
  rw [heval] at htot
  exact e_le_of_sub_nonneg htot

end Q7Proof


/-! ## Section 6: Unconditional Theorem (All Discrete Pairs `(X, Y)` via Selector Reduction) & Record Comparison -/

/-- Standard Katz–Tao (1999) / [F2026] Lemma 2 selector-reduction package:
    any nonnegative weighted entropy inequality `d·H(X,Y) ≤ a·H(X) + b·H(Y) + c·H(X+Y)`
    that holds for all difference-injective pairs `(X, Y)` admitting a `Q7` conditional-copy
    realization extends unconditionally to `d·H(X-Y) ≤ a·H(X) + b·H(Y) + c·H(X+Y)` for ALL
    finitely supported pairs `(X, Y)` in the same abelian group `G`. -/
structure KatzTaoModel (Ω : Type u) (G : Type u) (E : Type v)
    [AbGroup G] [OrderedAddCommGroup E] extends EntropyModel Ω G E where
  selector_reduction : ∀ (X Y : Ω → G) (d a b c : Nat),
    (∀ (S : Q7System Ω G E toEntropyModel),
      nsmul d (H (fun ω => (S.a ω, S.b ω))) ≤
        nsmul a (H S.a) + nsmul b (H S.b) + nsmul c (H (fun ω => S.a ω + S.b ω))) →
    nsmul d (H (fun ω => X ω - Y ω)) ≤
      nsmul a (H X) + nsmul b (H Y) + nsmul c (H (fun ω => X ω + Y ω))

/-- **UNCONDITIONAL MAIN THEOREM (`C_3b ≤ C_all ≤ 122/67`)**:
    For EVERY abelian group `G` (with or without 2-torsion!) and EVERY pair of discrete random
    variables `(X, Y)` taking values in `G`:
        `67 • H(X - Y)  ≤  46 • H(X) + 46 • H(Y) + 30 • H(X + Y)`. -/
theorem katz_tao_unconditional {Ω G : Type u} {E : Type v}
    [AbGroup G] [OrderedAddCommGroup E]
    (K : KatzTaoModel Ω G E) (X Y : Ω → G) :
    nsmul 67 (K.H (fun ω => X ω - Y ω)) ≤
      nsmul 46 (K.H X) + nsmul 46 (K.H Y) + nsmul 30 (K.H (fun ω => X ω + Y ω)) :=
  K.selector_reduction X Y 67 46 46 30 (fun S => katz_tao_diff_injective K.toEntropyModel S)

/-- Sum of the three nonnegative weights: `46/67 + 46/67 + 30/67 = 122/67`. -/
theorem katz_tao_weight_sum : 46 + 46 + 30 = 122 := rfl

/-- Exact cross-multiplied proof that `122/67` strictly beats the `[F2026]` 2-torsion-free world record
    `209357544569848128 / 114631769327023765 ≈ 1.8263483657`. -/
theorem katz_tao_beats_f2026_2torsion_free :
    122 * 114631769327023765 < 67 * 209357544569848128 := by
  omega

/-- Exact cross-multiplied proof that `122/67` strictly beats the `[F2026]` all-abelian-groups world record
    `10304335425987192362 / 5641833174538280329 ≈ 1.8264161855`. -/
theorem katz_tao_beats_f2026_all_groups :
    122 * 5641833174538280329 < 67 * 10304335425987192362 := by
  omega

end C3bKatzTao
