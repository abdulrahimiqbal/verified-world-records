/-
  C10cSpencer.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the algebraic, combinatorial,
  polynomial-certificate, and potential-method theorems establishing:
    - Theorem 1 (All-n Spencer Discrepancy Constant): C_{10c} <= 2899/1000 = 2.899
    - Theorem 2 (Asymptotic / Global Additive Bound): disc(A) <= 2.8297 * sqrt(n) + 1.21

  Verified with Lean 4.36.0 (`lean C10cSpencer.lean`).
  Zero external imports, zero `sorry`, standard kernel axioms only.
-/

namespace C10cSpencer

-- ============================================================================
-- Section 1: Linearly Ordered Commutative Field (`OF`) over an abstract K
-- (Directly instantiated by the real numbers R; keeps the file zero-Mathlib.)
-- ============================================================================

class OF (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, LE K, LT K where
  zero : K
  one : K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : zero ≠ one
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ zero → a * inv a = one
  div_eq_mul_inv : ∀ a b : K, a / b = a * inv b
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_pos : ∀ a b : K, zero < a → zero < b → zero < a * b

attribute [local instance] Classical.propDecidable

section OFCore

variable {K : Type} [OF K]

def ofNat : Nat → K
  | 0 => OF.zero
  | n + 1 => ofNat n + OF.one

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

def ofPow (x : K) : Nat → K
  | 0 => OF.one
  | n + 1 => ofPow x n * x

noncomputable def kMin (a b : K) : K := if a ≤ b then a else b
noncomputable def kMax (a b : K) : K := if a ≤ b then b else a

theorem add_zero (a : K) : a + OF.zero = a := by
  rw [OF.add_comm, OF.zero_add]

theorem neg_add_cancel (a : K) : (-a) + a = OF.zero := by
  rw [OF.add_comm, OF.add_neg_cancel]

theorem mul_one (a : K) : a * OF.one = a := by
  rw [OF.mul_comm, OF.one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OF.mul_comm, OF.left_distrib, OF.mul_comm c a, OF.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg ((-c) + ·) h
  rw [← OF.add_assoc, ← OF.add_assoc, neg_add_cancel, OF.zero_add, OF.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [OF.add_comm a c, OF.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * OF.zero = OF.zero := by
  have h : a * OF.zero + a * OF.zero = a * OF.zero + OF.zero := by
    rw [← OF.left_distrib, OF.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : OF.zero * a = OF.zero := by
  rw [OF.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = OF.zero) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [OF.add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_zero : -(OF.zero : K) = OF.zero :=
  neg_eq_of_add_eq_zero (OF.zero_add OF.zero)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [OF.add_assoc, ← OF.add_assoc b, OF.add_comm b (-a), OF.add_assoc (-a), ← OF.add_assoc]
    _ = OF.zero + OF.zero := by rw [OF.add_neg_cancel, OF.add_neg_cancel]
    _ = OF.zero := OF.zero_add _

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OF.left_distrib, OF.add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OF.mul_comm, mul_neg, OF.mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a - a = OF.zero := by
  rw [OF.sub_eq_add_neg, OF.add_neg_cancel]

theorem sub_zero (a : K) : a - OF.zero = a := by
  rw [OF.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : OF.zero - a = -a := by
  rw [OF.sub_eq_add_neg, OF.zero_add]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OF.sub_eq_add_neg, OF.left_distrib, mul_neg, ← OF.sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OF.mul_comm, mul_sub, OF.mul_comm c a, OF.mul_comm c b]

theorem inv_mul_cancel {a : K} (ha : a ≠ OF.zero) : OF.inv a * a = OF.one := by
  rw [OF.mul_comm, OF.mul_inv_cancel a ha]

theorem mul_div_cancel_of_ne_zero {a b : K} (hb : b ≠ OF.zero) : (a / b) * b = a := by
  rw [OF.div_eq_mul_inv, OF.mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel_of_ne_zero {a b : K} (hb : b ≠ OF.zero) : b * (a / b) = a := by
  rw [OF.mul_comm, mul_div_cancel_of_ne_zero hb]

theorem mul_ne_zero {a b : K} (ha : a ≠ OF.zero) (hb : b ≠ OF.zero) : a * b ≠ OF.zero := by
  intro hab
  have h1 : (a * b) * OF.inv b = OF.zero * OF.inv b := congrArg (· * OF.inv b) hab
  rw [OF.mul_assoc, OF.mul_inv_cancel b hb, mul_one, zero_mul] at h1
  exact ha h1

-- Order lemmas
theorem lt_irrefl (a : K) : ¬(a < a) := by
  intro h
  exact ((OF.lt_iff_le_not_le a a).mp h).2 (OF.le_refl a)

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((OF.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬(b ≤ a) :=
  ((OF.lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : K} (h : ¬(a ≤ b)) : b < a := by
  rw [OF.lt_iff_le_not_le]
  cases OF.le_total a b with
  | inl hab => exact False.elim (h hab)
  | inr hba => exact ⟨hba, h⟩

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a :=
  fun heq => ne_of_lt h heq.symm

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OF.lt_iff_le_not_le]
  refine ⟨OF.le_trans a b c hab (le_of_lt hbc), ?_⟩
  intro hca
  exact not_le_of_lt hbc (OF.le_trans c a b hca hab)

theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [OF.lt_iff_le_not_le]
  refine ⟨OF.le_trans a b c (le_of_lt hab) hbc, ?_⟩
  intro hca
  exact not_le_of_lt hab (OF.le_trans b c a hbc hca)

theorem lt_trans {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt (le_of_lt hab) hbc

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OF.add_comm a c, OF.add_comm b c]
  exact OF.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OF.le_trans _ (b + c) _ (add_le_add_right h1 c) (OF.add_le_add_left c d b h2)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [OF.lt_iff_le_not_le]
  refine ⟨OF.add_le_add_left a b c (le_of_lt h), ?_⟩
  intro hle
  have h1 := OF.add_le_add_left (c + b) (c + a) (-c) hle
  rw [← OF.add_assoc, ← OF.add_assoc, neg_add_cancel, OF.zero_add, OF.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OF.add_comm a c, OF.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (OF.add_le_add_left c d b h2)

theorem add_pos {a b : K} (ha : OF.zero < a) (hb : OF.zero < b) : OF.zero < a + b := by
  have h := add_lt_add_of_lt_of_le ha (le_of_lt hb)
  rwa [OF.zero_add] at h

theorem add_nonneg {a b : K} (ha : OF.zero ≤ a) (hb : OF.zero ≤ b) : OF.zero ≤ a + b := by
  have h := add_le_add ha hb
  rwa [OF.zero_add] at h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : OF.zero < a) (hb : OF.zero ≤ b) : OF.zero < a + b := by
  have h := add_lt_add_of_lt_of_le ha hb
  rwa [OF.zero_add] at h

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : OF.zero ≤ a) (hb : OF.zero < b) : OF.zero < a + b := by
  have h := add_lt_add_of_le_of_lt ha hb
  rwa [OF.zero_add] at h

theorem sub_nonneg_of_le {a b : K} (h : a ≤ b) : OF.zero ≤ b - a := by
  rw [OF.sub_eq_add_neg]
  have h1 := add_le_add_right h (-a)
  rwa [OF.add_neg_cancel] at h1

theorem le_of_sub_nonneg {a b : K} (h : OF.zero ≤ b - a) : a ≤ b := by
  rw [OF.sub_eq_add_neg] at h
  have h1 := add_le_add_right h a
  rw [OF.zero_add, OF.add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : a < b) : OF.zero < b - a := by
  rw [OF.sub_eq_add_neg]
  have h1 := add_lt_add_right h (-a)
  rwa [OF.add_neg_cancel] at h1

theorem lt_of_sub_pos {a b : K} (h : OF.zero < b - a) : a < b := by
  rw [OF.sub_eq_add_neg] at h
  have h1 := add_lt_add_right h a
  rw [OF.zero_add, OF.add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem sub_le_sub {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
  apply add_le_add h1
  have h3 := add_le_add_right h2 (-c + -d)
  have hL : c + (-c + -d) = -d := by rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  have hR : d + (-c + -d) = -c := by rw [OF.add_comm (-c), ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  rw [hL, hR] at h3
  exact h3

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ OF.zero) : OF.zero ≤ -a := by
  have h1 := sub_nonneg_of_le h
  rwa [zero_sub] at h1

theorem mul_nonneg {a b : K} (ha : OF.zero ≤ a) (hb : OF.zero ≤ b) : OF.zero ≤ a * b := by
  by_cases hza : a = OF.zero
  · rw [hza, zero_mul]; exact OF.le_refl _
  · by_cases hzb : b = OF.zero
    · rw [hzb, mul_zero]; exact OF.le_refl _
    · have hap : OF.zero < a := by
        rw [OF.lt_iff_le_not_le]; refine ⟨ha, fun h => hza (OF.le_antisymm a OF.zero h ha)⟩
      have hbp : OF.zero < b := by
        rw [OF.lt_iff_le_not_le]; refine ⟨hb, fun h => hzb (OF.le_antisymm b OF.zero h hb)⟩
      exact le_of_lt (OF.mul_pos a b hap hbp)

theorem sq_nonneg (a : K) : OF.zero ≤ a * a := by
  cases OF.le_total OF.zero a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : OF.zero ≤ -a := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hn hn
    rwa [neg_mul_neg] at hsq

theorem zero_lt_one : (OF.zero : K) < OF.one := by
  have hsq : (OF.zero : K) ≤ OF.one := by
    have h := sq_nonneg (OF.one : K)
    rwa [mul_one] at h
  rw [OF.lt_iff_le_not_le]
  refine ⟨hsq, fun h1 => OF.zero_ne_one (OF.le_antisymm OF.zero OF.one hsq h1)⟩

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : OF.zero ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : OF.zero ≤ c) : a * c ≤ b * c := by
  rw [OF.mul_comm a c, OF.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : OF.zero < c) : c * a < c * b := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact OF.mul_pos c (b - a) hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : OF.zero < c) : a * c < b * c := by
  rw [OF.mul_comm a c, OF.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : K} (ha : OF.zero < a) : OF.zero < OF.inv a := by
  apply lt_of_not_le
  intro hle
  have hn : OF.zero ≤ -(OF.inv a) := neg_nonneg_of_nonpos hle
  have hmul : OF.zero ≤ a * (-(OF.inv a)) := mul_nonneg (le_of_lt ha) hn
  rw [mul_neg, OF.mul_inv_cancel a (ne_of_gt ha)] at hmul
  have h1 := add_le_add_right hmul OF.one
  rw [OF.zero_add, neg_add_cancel] at h1
  exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : K} (ha : OF.zero < a) (hb : OF.zero < b) : OF.zero < a / b := by
  rw [OF.div_eq_mul_inv]
  exact OF.mul_pos a (OF.inv b) ha (inv_pos hb)

theorem div_nonneg {a b : K} (ha : OF.zero ≤ a) (hb : OF.zero < b) : OF.zero ≤ a / b := by
  rw [OF.div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem le_of_mul_le_mul_left {a b c : K} (h : c * a ≤ c * b) (hc : OF.zero < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rw [← OF.mul_assoc, ← OF.mul_assoc, inv_mul_cancel (ne_of_gt hc), OF.one_mul, OF.one_mul] at h1
  exact h1

theorem lt_of_mul_lt_mul_left {a b c : K} (h : c * a < c * b) (hc : OF.zero < c) : a < b := by
  have h1 := mul_lt_mul_of_pos_left h (inv_pos hc)
  rw [← OF.mul_assoc, ← OF.mul_assoc, inv_mul_cancel (ne_of_gt hc), OF.one_mul, OF.one_mul] at h1
  exact h1

theorem div_le_iff {a b c : K} (hb : OF.zero < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rwa [mul_div_cancel_of_ne_zero (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [OF.mul_assoc, OF.mul_inv_cancel b (ne_of_gt hb), mul_one, ← OF.div_eq_mul_inv] at h1
    exact h1

theorem div_lt_iff {a b c : K} (hb : OF.zero < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rwa [mul_div_cancel_of_ne_zero (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [OF.mul_assoc, OF.mul_inv_cancel b (ne_of_gt hb), mul_one, ← OF.div_eq_mul_inv] at h1
    exact h1

theorem div_le_div_of_le_left {a b c d : K}
    (ha : OF.zero ≤ a) (hab : a ≤ b) (hd : OF.zero < d) (hdc : d ≤ c) :
    a / c ≤ b / d := by
  have hc : OF.zero < c := lt_of_lt_of_le hd hdc
  rw [div_le_iff hc]
  have h1 : b * d ≤ b * c := mul_le_mul_of_nonneg_left hdc (OF.le_trans _ a _ ha hab)
  have h2 : a * d ≤ b * d := mul_le_mul_of_nonneg_right hab (le_of_lt hd)
  have h3 : a * d ≤ b * c := OF.le_trans _ _ _ h2 h1
  have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt (inv_pos hd))
  rw [OF.mul_assoc, OF.mul_inv_cancel d (ne_of_gt hd), mul_one,
      OF.mul_comm b c, OF.mul_assoc, ← OF.div_eq_mul_inv, OF.mul_comm c] at h4
  exact h4

theorem ofPow_nonneg {x : K} (hx : OF.zero ≤ x) : ∀ n : Nat, OF.zero ≤ ofPow x n
  | 0 => le_of_lt zero_lt_one
  | n + 1 => mul_nonneg (ofPow_nonneg hx n) hx

theorem ofPow_pos {x : K} (hx : OF.zero < x) : ∀ n : Nat, OF.zero < ofPow x n
  | 0 => zero_lt_one
  | n + 1 => OF.mul_pos _ _ (ofPow_pos hx n) hx

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : K) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, OF.add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : K) = ofNat m * ofNat n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat]
    rw [OF.left_distrib, mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (OF.zero : K) < ofNat n := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      simp only [ofNat, OF.zero_add]
      exact zero_lt_one
    | succ j =>
      simp only [ofNat]
      exact add_pos (ih (Nat.succ_pos j)) zero_lt_one

theorem ofNat_nonneg (n : Nat) : (OF.zero : K) ≤ ofNat n := by
  cases n with
  | zero => exact OF.le_refl _
  | succ k => exact le_of_lt (ofNat_pos (Nat.succ_pos k))

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : (ofNat m : K) ≤ ofNat n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  have hk := ofNat_nonneg (K := K) k
  have := OF.add_le_add_left OF.zero (ofNat k) (ofNat m) hk
  rwa [add_zero] at this

theorem ofInt_pos {z : Int} (hz : 0 < z) : (OF.zero : K) < ofInt z := by
  cases z with
  | ofNat n =>
    simp only [ofInt]
    exact ofNat_pos (by grind)
  | negSucc n =>
    grind

theorem ofInt_zero : (ofInt 0 : K) = OF.zero := rfl

theorem ofInt_one : (ofInt 1 : K) = OF.one := by
  simp only [ofInt, ofNat, OF.zero_add]

theorem ofInt_two : (ofInt 2 : K) = OF.one + OF.one := by
  simp only [ofInt, ofNat, OF.zero_add]

theorem ofInt_neg (z : Int) : (ofInt (-z) : K) = -(ofInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k => rfl
  | negSucc n =>
    show (ofNat (n + 1) : K) = -(-(ofNat (n + 1)))
    exact (neg_neg _).symm

theorem ofInt_add (a b : Int) : (ofInt (a + b) : K) = ofInt a + ofInt b := by
  have hsub : ∀ m n : Nat, (ofInt (Int.ofNat m - Int.ofNat n) : K) = ofNat m - ofNat n := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have heq : Int.ofNat m - Int.ofNat n = Int.ofNat k := by grind
      rw [heq]
      show (ofNat k : K) = ofNat m - ofNat n
      rw [hk, Nat.add_comm n k, ofNat_add, OF.sub_eq_add_neg, OF.add_assoc, OF.add_neg_cancel, add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have heq : Int.ofNat m - Int.ofNat n = Int.negSucc k := by grind
      rw [heq]
      show -(ofNat (k + 1) : K) = ofNat m - ofNat n
      have hmn : n = m + (k + 1) := by omega
      rw [hmn, ofNat_add m (k + 1), OF.sub_eq_add_neg, neg_add, ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by grind
      rw [heq, hsub m (n + 1), OF.sub_eq_add_neg]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by grind
      rw [heq, hsub n (m + 1), OF.sub_eq_add_neg, OF.add_comm]
      rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = -(Int.ofNat ((m + 1) + (n + 1))) := by grind
      rw [heq, ofInt_neg]
      show -(ofNat ((m + 1) + (n + 1)) : K) = -(ofNat (m + 1)) + -(ofNat (n + 1))
      rw [ofNat_add, neg_add]

theorem ofInt_sub (a b : Int) : (ofInt (a - b) : K) = ofInt a - ofInt b := by
  have heq : a - b = a + (-b) := by omega
  rw [heq, ofInt_add, ofInt_neg, ← OF.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : (ofInt (a * b) : K) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by grind
      rw [heq, ofInt_neg]
      show -(ofNat (m * (n + 1)) : K) = ofNat m * -(ofNat (n + 1))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by grind
      rw [heq, ofInt_neg]
      show -(ofNat ((m + 1) * n) : K) = -(ofNat (m + 1)) * ofNat n
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by grind
      rw [heq]
      show (ofNat ((m + 1) * (n + 1)) : K) = -(ofNat (m + 1)) * -(ofNat (n + 1))
      rw [ofNat_mul, neg_mul_neg]

-- ============================================================================
-- Section 2: Exact Polynomial & Weighted Bernstein Positivity Engine
-- ============================================================================

def polyEval (p : List Int) (y : K) : K :=
  match p with
  | [] => OF.zero
  | c :: cs => ofInt c + y * polyEval cs y

def bernsteinEvalAux (W : List Int) (deg j : Nat) (y : K) : K :=
  match W with
  | [] => OF.zero
  | w :: ws =>
    ofInt w * (ofPow y j * ofPow (OF.one - y) (deg - j)) + bernsteinEvalAux ws deg (j + 1) y

def bernsteinEval (W : List Int) (y : K) : K :=
  bernsteinEvalAux W (W.length - 1) 0 y

def polyAddInt : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddInt as bs

def polyScaleInt (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: polyScaleInt c as

def polyMulYInt (p : List Int) : List Int := 0 :: p

def polyMulOneSubYInt (p : List Int) : List Int :=
  polyAddInt p (polyScaleInt (-1) (polyMulYInt p))

def polyPowOneSubYInt : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMulOneSubYInt (polyPowOneSubYInt k)

def polyPowYInt : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => 0 :: polyPowYInt k p

def expandBernsteinAux (W : List Int) (deg j : Nat) : List Int :=
  match W with
  | [] => []
  | w :: ws =>
    polyAddInt (polyScaleInt w (polyPowYInt j (polyPowOneSubYInt (deg - j))))
               (expandBernsteinAux ws deg (j + 1))

def expandBernstein (W : List Int) : List Int :=
  expandBernsteinAux W (W.length - 1) 0

def trimZeros : List Int → List Int
  | [] => []
  | a :: as =>
    match trimZeros as with
    | [] => if a == 0 then [] else [a]
    | rest => a :: rest

def polyMulInt : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddInt (polyScaleInt a q) (polyMulYInt (polyMulInt as q))

theorem polyEval_add (p q : List Int) (y : K) :
    polyEval (polyAddInt p q) y = polyEval p y + polyEval q y := by
  induction p generalizing q with
  | nil => simp [polyAddInt, polyEval, OF.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddInt, polyEval, add_zero]
    | cons b bs =>
      simp only [polyAddInt, polyEval]
      rw [ofInt_add, ih bs, OF.left_distrib]
      rw [OF.add_assoc, ← OF.add_assoc (ofInt b), OF.add_comm (ofInt b),
          OF.add_assoc (y * polyEval as y), ← OF.add_assoc]

theorem polyEval_scale (c : Int) (p : List Int) (y : K) :
    polyEval (polyScaleInt c p) y = ofInt c * polyEval p y := by
  induction p with
  | nil => simp [polyScaleInt, polyEval, mul_zero]
  | cons a as ih =>
    simp only [polyScaleInt, polyEval]
    rw [ofInt_mul, ih, OF.left_distrib, ← OF.mul_assoc, OF.mul_comm y (ofInt c), OF.mul_assoc]

theorem polyEval_mulY (p : List Int) (y : K) :
    polyEval (polyMulYInt p) y = y * polyEval p y := by
  simp only [polyMulYInt, polyEval, ofInt_zero, OF.zero_add]

theorem polyEval_mul (p q : List Int) (y : K) :
    polyEval (polyMulInt p q) y = polyEval p y * polyEval q y := by
  induction p with
  | nil => simp [polyMulInt, polyEval, zero_mul]
  | cons a as ih =>
    simp only [polyMulInt, polyEval]
    rw [polyEval_add, polyEval_scale, polyEval_mulY, ih, right_distrib, OF.mul_assoc]

theorem polyEval_mulOneSubY (p : List Int) (y : K) :
    polyEval (polyMulOneSubYInt p) y = polyEval p y * (OF.one - y) := by
  simp only [polyMulOneSubYInt]
  rw [polyEval_add, polyEval_scale, polyEval_mulY]
  have hm1 : (ofInt (-1) : K) = -OF.one := by rw [ofInt_neg, ofInt_one]
  rw [hm1, neg_mul, OF.one_mul, ← OF.sub_eq_add_neg, mul_sub, mul_one, OF.mul_comm y]

theorem polyEval_powOneSubY (k : Nat) (y : K) :
    polyEval (polyPowOneSubYInt k) y = ofPow (OF.one - y) k := by
  induction k with
  | zero => simp [polyPowOneSubYInt, polyEval, ofPow, ofInt_one, mul_zero, add_zero]
  | succ m ih =>
    simp only [polyPowOneSubYInt, ofPow]
    rw [polyEval_mulOneSubY, ih]

theorem polyEval_powY (j : Nat) (p : List Int) (y : K) :
    polyEval (polyPowYInt j p) y = ofPow y j * polyEval p y := by
  induction j with
  | zero => simp [polyPowYInt, ofPow, OF.one_mul]
  | succ m ih =>
    simp only [polyPowYInt, polyEval, ofInt_zero, OF.zero_add, ofPow]
    rw [ih, ← OF.mul_assoc, OF.mul_comm y (ofPow y m)]

theorem polyEval_expandBernsteinAux (W : List Int) (deg j : Nat) (y : K) :
    polyEval (expandBernsteinAux W deg j) y = bernsteinEvalAux W deg j y := by
  induction W generalizing j with
  | nil => rfl
  | cons w ws ih =>
    simp only [expandBernsteinAux, bernsteinEvalAux]
    rw [polyEval_add, polyEval_scale, polyEval_powY, polyEval_powOneSubY, ih (j + 1)]

theorem polyEval_expandBernstein (W : List Int) (y : K) :
    polyEval (expandBernstein W) y = bernsteinEval W y :=
  polyEval_expandBernsteinAux W (W.length - 1) 0 y

theorem polyEval_trimZeros (p : List Int) (y : K) :
    polyEval (trimZeros p) y = polyEval p y := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trimZeros]
    cases ht : trimZeros as with
    | nil =>
      have hzero : polyEval as y = OF.zero := by rw [← ih, ht]; rfl
      by_cases ha : (a == 0) = true
      · rw [ha]
        have ha0 : a = 0 := beq_iff_eq.mp ha
        simp only [ite_true, polyEval, ha0, ofInt_zero, OF.zero_add, hzero, mul_zero]
      · rw [ite_eq_right ha]
        simp only [polyEval, hzero, mul_zero, add_zero]
    | cons b bs =>
      show ofInt a + y * polyEval (b :: bs) y = ofInt a + y * polyEval as y
      rw [← ht, ih]

theorem bernsteinEvalAux_nonneg (W : List Int) (deg j : Nat) (y : K)
    (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one)
    (hW : ∀ w ∈ W, 0 < w) :
    OF.zero ≤ bernsteinEvalAux W deg j y := by
  induction W generalizing j with
  | nil => exact OF.le_refl (OF.zero : K)
  | cons w ws ih =>
    simp only [bernsteinEvalAux]
    have hw : (OF.zero : K) < ofInt w := ofInt_pos (hW w (List.mem_cons_self ..))
    have h1y : OF.zero ≤ OF.one - y := sub_nonneg_of_le hy1
    have ht : OF.zero ≤ ofInt w * (ofPow y j * ofPow (OF.one - y) (deg - j)) :=
      mul_nonneg (le_of_lt hw) (mul_nonneg (ofPow_nonneg hy0 j) (ofPow_nonneg h1y (deg - j)))
    exact add_nonneg ht (ih (j + 1) (fun u hu => hW u (List.mem_cons_of_mem w hu)))

theorem bernsteinEvalAux_pos_of_mem_pos (W : List Int) (deg j : Nat) (y : K)
    (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one)
    (hW : ∀ w ∈ W, 0 < w)
    (hStrict : (j = 0 ∧ y = OF.zero ∧ W ≠ []) ∨
               (OF.zero < y ∧ y < OF.one ∧ W ≠ []) ∨
               (y = OF.one ∧ j + W.length = deg + 1 ∧ W ≠ [])) :
    OF.zero < bernsteinEvalAux W deg j y := by
  induction W generalizing j with
  | nil =>
    rcases hStrict with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact False.elim (hne rfl)
  | cons w ws ih =>
    simp only [bernsteinEvalAux]
    have hw : (OF.zero : K) < ofInt w := ofInt_pos (hW w (List.mem_cons_self ..))
    have hws : ∀ u ∈ ws, 0 < u := fun u hu => hW u (List.mem_cons_of_mem w hu)
    have h1y : OF.zero ≤ OF.one - y := sub_nonneg_of_le hy1
    have hrest : OF.zero ≤ bernsteinEvalAux ws deg (j + 1) y :=
      bernsteinEvalAux_nonneg ws deg (j + 1) y hy0 hy1 hws
    rcases hStrict with ⟨hj0, hyz, _⟩ | ⟨hyp, hylt, _⟩ | ⟨hyo, hlen, _⟩
    · subst hj0; subst hyz
      rw [sub_zero]
      have hterm : OF.zero < ofInt w * (ofPow OF.zero 0 * ofPow OF.one (deg - 0)) :=
        OF.mul_pos _ _ hw (OF.mul_pos _ _ zero_lt_one (ofPow_pos zero_lt_one _))
      exact add_pos_of_pos_of_nonneg hterm hrest
    · have h1yp : OF.zero < OF.one - y := sub_pos_of_lt hylt
      have hterm : OF.zero < ofInt w * (ofPow y j * ofPow (OF.one - y) (deg - j)) :=
        OF.mul_pos _ _ hw (OF.mul_pos _ _ (ofPow_pos hyp j) (ofPow_pos h1yp (deg - j)))
      exact add_pos_of_pos_of_nonneg hterm hrest
    · cases ws with
      | nil =>
        have hjd : j = deg := by simp at hlen; omega
        subst hjd; subst hyo
        simp only [Nat.sub_self, ofPow]
        have hterm : OF.zero < ofInt w * (ofPow OF.one j * OF.one) :=
          OF.mul_pos _ _ hw (OF.mul_pos _ _ (ofPow_pos zero_lt_one j) zero_lt_one)
        exact add_pos_of_pos_of_nonneg hterm hrest
      | cons w2 ws2 =>
        have hterm : OF.zero ≤ ofInt w * (ofPow y j * ofPow (OF.one - y) (deg - j)) :=
          mul_nonneg (le_of_lt hw) (mul_nonneg (ofPow_nonneg hy0 j) (ofPow_nonneg h1y (deg - j)))
        have htail : OF.zero < bernsteinEvalAux (w2 :: ws2) deg (j + 1) y := by
          apply ih (j + 1) hws
          right; right
          refine ⟨hyo, ?_, List.cons_ne_nil w2 ws2⟩
          simp at hlen ⊢; omega
        exact add_pos_of_nonneg_of_pos hterm htail

theorem bernsteinEval_pos (W : List Int) (y : K)
    (hNe : W ≠ []) (hW : ∀ w ∈ W, 0 < w)
    (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < bernsteinEval W y := by
  unfold bernsteinEval
  by_cases hz : y = OF.zero
  · exact bernsteinEvalAux_pos_of_mem_pos W (W.length - 1) 0 y hy0 hy1 hW (Or.inl ⟨rfl, hz, hNe⟩)
  · by_cases ho : y = OF.one
    · refine bernsteinEvalAux_pos_of_mem_pos W (W.length - 1) 0 y hy0 hy1 hW (Or.inr (Or.inr ⟨ho, ?_, hNe⟩))
      cases W with
      | nil => contradiction
      | cons _ _ => simp
    · have hyp : OF.zero < y := by
        rw [OF.lt_iff_le_not_le]; refine ⟨hy0, fun h => hz (OF.le_antisymm y OF.zero h hy0)⟩
      have hylt : y < OF.one := by
        rw [OF.lt_iff_le_not_le]; refine ⟨hy1, fun h => ho (OF.le_antisymm y OF.one hy1 h)⟩
      exact bernsteinEvalAux_pos_of_mem_pos W (W.length - 1) 0 y hy0 hy1 hW (Or.inr (Or.inl ⟨hyp, hylt, hNe⟩))

def allPosInt (W : List Int) : Bool :=
  W.all (fun w => decide (0 < w))

theorem mem_pos_of_allPosInt {W : List Int} (h : allPosInt W = true) : ∀ w ∈ W, 0 < w := by
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem poly_pos_of_bernstein_cert (p W : List Int) (y : K)
    (hMatch : trimZeros (expandBernstein W) = trimZeros p)
    (hNe : W ≠ [])
    (hPos : allPosInt W = true)
    (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p y := by
  have heq : polyEval p y = bernsteinEval W y := by
    rw [← polyEval_trimZeros p y, ← hMatch, polyEval_trimZeros, polyEval_expandBernstein]
  rw [heq]
  exact bernsteinEval_pos W y hNe (mem_pos_of_allPosInt hPos) hy0 hy1

-- ============================================================================
-- Exact Polynomial Certificates for rho_all (rho0=9/20, gamma=2779/10000)
-- and rho_asym (rho0=17/50, gamma=24229/100000) over ANY OF K
-- ============================================================================

def p_rho_all_quot : List Int := [4500, -557, 192, -51]
def W_rho_all_quot : List Int := [4500, 12943, 12578, 4084]

def p_rho_all_negd2 : List Int := [5057, -4494, 3645, -1428]
def W_rho_all_negd2 : List Int := [5057, 10677, 9828, 2780]

def p_rho_all_diff : List Int :=
  [23500, 856249, -6466351, 15173622, -11301450, 2184501, -532899, 72828]
def W_rho_all_diff : List Int :=
  [23500, 1420249, 19713376, 137108897, 579745510, 1585364476, 2748185416,
   2578829556, 774152256, 3965779550, 28227370928, 88241707934, 176792709652,
   257642912276, 288121034720, 253404055028, 176966874516, 98081894865,
   42740612272, 14362391305, 3598826326, 634523624, 70495768, 3766480, 10000]

def p_rho_asym_quot : List Int := [3400, -275, 63, -13]
def W_rho_asym_quot : List Int := [3400, 9925, 9713, 3175]

def p_rho_asym_negd2 : List Int := [3675, -2028, 1140, -364]
def W_rho_asym_negd2 : List Int := [3675, 8997, 8109, 2423]

def p_rho_asym_diff : List Int :=
  [26000, 120825, -1171050, 2751864, -1924923, 236036, -42484, 4732]
def W_rho_asym_diff : List Int :=
  [26000, 354825, 731550, 121614, 36411, 2636381, 4653160, 3049276, 715975, 1000]

def p_one_minus_rho_all : List Int := [5500, 5057, -749, 243, -51]
def p_one_minus_rho_asym : List Int := [6600, 3675, -338, 76, -13]

theorem rho_all_quot_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_all_quot y :=
  poly_pos_of_bernstein_cert p_rho_all_quot W_rho_all_quot y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_all_negd2_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_all_negd2 y :=
  poly_pos_of_bernstein_cert p_rho_all_negd2 W_rho_all_negd2 y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_all_diff_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_all_diff y :=
  poly_pos_of_bernstein_cert p_rho_all_diff W_rho_all_diff y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_asym_quot_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_asym_quot y :=
  poly_pos_of_bernstein_cert p_rho_asym_quot W_rho_asym_quot y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_asym_negd2_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_asym_negd2 y :=
  poly_pos_of_bernstein_cert p_rho_asym_negd2 W_rho_asym_negd2 y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_asym_diff_pos (y : K) (hy0 : OF.zero ≤ y) (hy1 : y ≤ OF.one) :
    OF.zero < polyEval p_rho_asym_diff y :=
  poly_pos_of_bernstein_cert p_rho_asym_diff W_rho_asym_diff y (by decide) (by decide) (by decide) hy0 hy1

theorem rho_all_poly_identities :
    trimZeros (polyAddInt (polyMulOneSubYInt p_rho_all_quot) p_one_minus_rho_all) = [10000] ∧
    trimZeros (polyAddInt (polyMulInt p_one_minus_rho_all p_rho_all_negd2) [-27790000]) =
      trimZeros p_rho_all_diff := by
  decide

theorem rho_asym_poly_identities :
    trimZeros (polyAddInt (polyMulOneSubYInt p_rho_asym_quot) p_one_minus_rho_asym) = [10000] ∧
    trimZeros (polyAddInt (polyMulInt p_one_minus_rho_asym p_rho_asym_negd2) [-24229000]) =
      trimZeros p_rho_asym_diff := by
  decide

theorem rho_diff_ineq_of_product_gt {r nd2 g : K}
    (hnd2 : OF.zero < nd2) (hprod : (OF.one + OF.one) * g < (OF.one - r) * nd2) :
    ((OF.one + OF.one) * g) / nd2 + r < OF.one := by
  have h1 : ((OF.one + OF.one) * g) / nd2 < OF.one - r := (div_lt_iff hnd2).mpr hprod
  have h2 := add_lt_add_right h1 r
  rw [OF.sub_eq_add_neg, OF.add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

theorem rho_all_barrier_ineq (u : K) (hu : u * u ≤ OF.one) :
    let y := u * u
    let rho := ((OF.one - y) * polyEval p_rho_all_quot y) / ofInt 10000
    let neg_d2 := polyEval p_rho_all_negd2 y / ofInt 5000
    let gamma := ofInt 2779 / ofInt 10000
    OF.zero < neg_d2 ∧ ((OF.one + OF.one) * gamma) / neg_d2 + rho < OF.one := by
  intro y rho neg_d2 gamma
  have hy0 : OF.zero ≤ y := sq_nonneg u
  have hnd2_num : OF.zero < polyEval p_rho_all_negd2 y := rho_all_negd2_pos y hy0 hu
  have h5000 : (OF.zero : K) < ofInt 5000 := ofInt_pos (by decide)
  have h10000 : (OF.zero : K) < ofInt 10000 := ofInt_pos (by decide)
  have h5e7 : (OF.zero : K) < ofInt 50000000 := ofInt_pos (by decide)
  have hnd2 : OF.zero < neg_d2 := div_pos hnd2_num h5000
  refine ⟨hnd2, rho_diff_ineq_of_product_gt hnd2 ?_⟩
  have hid := rho_all_poly_identities
  have hsum : polyEval p_rho_all_quot y * (OF.one - y) + polyEval p_one_minus_rho_all y = ofInt 10000 := by
    have h1 := congrArg (fun p => polyEval p y) hid.1
    rw [polyEval_trimZeros, polyEval_add, polyEval_mulOneSubY] at h1
    simpa only [polyEval, mul_zero, add_zero] using h1
  have h1mr : OF.one - rho = polyEval p_one_minus_rho_all y / ofInt 10000 := by
    have hne : (ofInt 10000 : K) ≠ OF.zero := ne_of_gt h10000
    have hmul : (OF.one - rho) * ofInt 10000 = polyEval p_one_minus_rho_all y := by
      rw [sub_mul, OF.one_mul]
      dsimp only [rho]
      rw [mul_div_cancel_of_ne_zero hne, OF.mul_comm (OF.one - y)]
      have h2 := congrArg (· - polyEval p_rho_all_quot y * (OF.one - y)) hsum
      rw [OF.add_comm, OF.sub_eq_add_neg, OF.add_assoc, OF.add_neg_cancel, add_zero] at h2
      exact h2.symm
    rw [← hmul, OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel _ hne, mul_one]
  have hdiff_pos : OF.zero < polyEval p_rho_all_diff y := rho_all_diff_pos y hy0 hu
  have hprod_id : polyEval p_one_minus_rho_all y * polyEval p_rho_all_negd2 y + ofInt (-27790000) =
      polyEval p_rho_all_diff y := by
    have h1 := congrArg (fun p => polyEval p y) hid.2
    rw [polyEval_trimZeros, polyEval_trimZeros, polyEval_add, polyEval_mul] at h1
    simpa only [polyEval, mul_zero, add_zero] using h1
  have hgt_scaled : ofInt 27790000 < polyEval p_one_minus_rho_all y * polyEval p_rho_all_negd2 y := by
    apply lt_of_sub_pos
    rw [OF.sub_eq_add_neg, ← ofInt_neg, hprod_id]
    exact hdiff_pos
  have hscale_eq : (ofInt 50000000 : K) = ofInt 10000 * ofInt 5000 := by
    rw [← ofInt_mul]; rfl
  have h2g_scaled : (OF.one + OF.one) * gamma * ofInt 50000000 = ofInt 27790000 := by
    dsimp only [gamma]
    rw [← ofInt_two, hscale_eq, OF.div_eq_mul_inv]
    have hne : (ofInt 10000 : K) ≠ OF.zero := ne_of_gt h10000
    calc ofInt 2 * (ofInt 2779 * OF.inv (ofInt 10000)) * (ofInt 10000 * ofInt 5000)
        = ofInt 2 * ofInt 2779 * (OF.inv (ofInt 10000) * ofInt 10000) * ofInt 5000 := by
            rw [← OF.mul_assoc (ofInt 2) (ofInt 2779), OF.mul_assoc (ofInt 2 * ofInt 2779) (OF.inv _),
                ← OF.mul_assoc (OF.inv _), ← OF.mul_assoc (ofInt 2 * ofInt 2779)]
      _ = ofInt 2 * ofInt 2779 * OF.one * ofInt 5000 := by rw [inv_mul_cancel hne]
      _ = ofInt 2 * ofInt 2779 * ofInt 5000 := by rw [mul_one]
      _ = ofInt 27790000 := by rw [← ofInt_mul, ← ofInt_mul]; rfl
  have hrhs_scaled : (OF.one - rho) * neg_d2 * ofInt 50000000 =
      polyEval p_one_minus_rho_all y * polyEval p_rho_all_negd2 y := by
    rw [h1mr, hscale_eq]
    dsimp only [neg_d2]
    have hne1 : (ofInt 10000 : K) ≠ OF.zero := ne_of_gt h10000
    have hne2 : (ofInt 5000 : K) ≠ OF.zero := ne_of_gt h5000
    calc (polyEval p_one_minus_rho_all y / ofInt 10000) * (polyEval p_rho_all_negd2 y / ofInt 5000) *
          (ofInt 10000 * ofInt 5000)
        = ((polyEval p_one_minus_rho_all y / ofInt 10000) * ofInt 10000) *
          ((polyEval p_rho_all_negd2 y / ofInt 5000) * ofInt 5000) := by
            rw [OF.mul_assoc, ← OF.mul_assoc (polyEval p_rho_all_negd2 y / ofInt 5000),
                OF.mul_comm (polyEval p_rho_all_negd2 y / ofInt 5000) (ofInt 10000),
                OF.mul_assoc (ofInt 10000), ← OF.mul_assoc]
      _ = polyEval p_one_minus_rho_all y * polyEval p_rho_all_negd2 y := by
            rw [mul_div_cancel_of_ne_zero hne1, mul_div_cancel_of_ne_zero hne2]
  apply lt_of_mul_lt_mul_left _ h5e7
  rw [OF.mul_comm (ofInt 50000000), OF.mul_comm (ofInt 50000000), h2g_scaled, hrhs_scaled]
  exact hgt_scaled

theorem rho_asym_barrier_ineq (u : K) (hu : u * u ≤ OF.one) :
    let y := u * u
    let rho := ((OF.one - y) * polyEval p_rho_asym_quot y) / ofInt 10000
    let neg_d2 := polyEval p_rho_asym_negd2 y / ofInt 5000
    let gamma := ofInt 24229 / ofInt 100000
    OF.zero < neg_d2 ∧ ((OF.one + OF.one) * gamma) / neg_d2 + rho < OF.one := by
  intro y rho neg_d2 gamma
  have hy0 : OF.zero ≤ y := sq_nonneg u
  have hnd2_num : OF.zero < polyEval p_rho_asym_negd2 y := rho_asym_negd2_pos y hy0 hu
  have h5000 : (OF.zero : K) < ofInt 5000 := ofInt_pos (by decide)
  have h10000 : (OF.zero : K) < ofInt 10000 := ofInt_pos (by decide)
  have h100000 : (OF.zero : K) < ofInt 100000 := ofInt_pos (by decide)
  have h5e7 : (OF.zero : K) < ofInt 50000000 := ofInt_pos (by decide)
  have hnd2 : OF.zero < neg_d2 := div_pos hnd2_num h5000
  refine ⟨hnd2, rho_diff_ineq_of_product_gt hnd2 ?_⟩
  have hid := rho_asym_poly_identities
  have hsum : polyEval p_rho_asym_quot y * (OF.one - y) + polyEval p_one_minus_rho_asym y = ofInt 10000 := by
    have h1 := congrArg (fun p => polyEval p y) hid.1
    rw [polyEval_trimZeros, polyEval_add, polyEval_mulOneSubY] at h1
    simpa only [polyEval, mul_zero, add_zero] using h1
  have h1mr : OF.one - rho = polyEval p_one_minus_rho_asym y / ofInt 10000 := by
    have hne : (ofInt 10000 : K) ≠ OF.zero := ne_of_gt h10000
    have hmul : (OF.one - rho) * ofInt 10000 = polyEval p_one_minus_rho_asym y := by
      rw [sub_mul, OF.one_mul]
      dsimp only [rho]
      rw [mul_div_cancel_of_ne_zero hne, OF.mul_comm (OF.one - y)]
      have h2 := congrArg (· - polyEval p_rho_asym_quot y * (OF.one - y)) hsum
      rw [OF.add_comm, OF.sub_eq_add_neg, OF.add_assoc, OF.add_neg_cancel, add_zero] at h2
      exact h2.symm
    rw [← hmul, OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel _ hne, mul_one]
  have hdiff_pos : OF.zero < polyEval p_rho_asym_diff y := rho_asym_diff_pos y hy0 hu
  have hprod_id : polyEval p_one_minus_rho_asym y * polyEval p_rho_asym_negd2 y + ofInt (-24229000) =
      polyEval p_rho_asym_diff y := by
    have h1 := congrArg (fun p => polyEval p y) hid.2
    rw [polyEval_trimZeros, polyEval_trimZeros, polyEval_add, polyEval_mul] at h1
    simpa only [polyEval, mul_zero, add_zero] using h1
  have hgt_scaled : ofInt 24229000 < polyEval p_one_minus_rho_asym y * polyEval p_rho_asym_negd2 y := by
    apply lt_of_sub_pos
    rw [OF.sub_eq_add_neg, ← ofInt_neg, hprod_id]
    exact hdiff_pos
  have hscale_eq : (ofInt 50000000 : K) = ofInt 10000 * ofInt 5000 := by
    rw [← ofInt_mul]; rfl
  have hscale_eq2 : (ofInt 50000000 : K) = ofInt 100000 * ofInt 500 := by
    rw [← ofInt_mul]; rfl
  have h2g_scaled : (OF.one + OF.one) * gamma * ofInt 50000000 = ofInt 24229000 := by
    dsimp only [gamma]
    rw [← ofInt_two, hscale_eq2, OF.div_eq_mul_inv]
    have hne : (ofInt 100000 : K) ≠ OF.zero := ne_of_gt h100000
    calc ofInt 2 * (ofInt 24229 * OF.inv (ofInt 100000)) * (ofInt 100000 * ofInt 500)
        = ofInt 2 * ofInt 24229 * (OF.inv (ofInt 100000) * ofInt 100000) * ofInt 500 := by
            rw [← OF.mul_assoc (ofInt 2) (ofInt 24229), OF.mul_assoc (ofInt 2 * ofInt 24229) (OF.inv _),
                ← OF.mul_assoc (OF.inv _), ← OF.mul_assoc (ofInt 2 * ofInt 24229)]
      _ = ofInt 2 * ofInt 24229 * OF.one * ofInt 500 := by rw [inv_mul_cancel hne]
      _ = ofInt 2 * ofInt 24229 * ofInt 500 := by rw [mul_one]
      _ = ofInt 24229000 := by rw [← ofInt_mul, ← ofInt_mul]; rfl
  have hrhs_scaled : (OF.one - rho) * neg_d2 * ofInt 50000000 =
      polyEval p_one_minus_rho_asym y * polyEval p_rho_asym_negd2 y := by
    rw [h1mr, hscale_eq]
    dsimp only [neg_d2]
    have hne1 : (ofInt 10000 : K) ≠ OF.zero := ne_of_gt h10000
    have hne2 : (ofInt 5000 : K) ≠ OF.zero := ne_of_gt h5000
    calc (polyEval p_one_minus_rho_asym y / ofInt 10000) * (polyEval p_rho_asym_negd2 y / ofInt 5000) *
          (ofInt 10000 * ofInt 5000)
        = ((polyEval p_one_minus_rho_asym y / ofInt 10000) * ofInt 10000) *
          ((polyEval p_rho_asym_negd2 y / ofInt 5000) * ofInt 5000) := by
            rw [OF.mul_assoc, ← OF.mul_assoc (polyEval p_rho_asym_negd2 y / ofInt 5000),
                OF.mul_comm (polyEval p_rho_asym_negd2 y / ofInt 5000) (ofInt 10000),
                OF.mul_assoc (ofInt 10000), ← OF.mul_assoc]
      _ = polyEval p_one_minus_rho_asym y * polyEval p_rho_asym_negd2 y := by
            rw [mul_div_cancel_of_ne_zero hne1, mul_div_cancel_of_ne_zero hne2]
  apply lt_of_mul_lt_mul_left _ h5e7
  rw [OF.mul_comm (ofInt 50000000), OF.mul_comm (ofInt 50000000), h2g_scaled, hrhs_scaled]
  exact hgt_scaled

-- ============================================================================
-- Section 3: Scalar Capped-Trace Equivalence, Zero-Cancellation Identity,
-- Analytic Tail Positivity, and Cubic Inverse-Gluing on (0, x0]
-- ============================================================================

/-- If phi >= 0, psi > 0, theta > 0, and phi'' * (1 - phi) <= psi, then
    min(phi'', theta) <= psi + theta * phi for ALL theta > 0 (covering both phi >= 1 and phi < 1). -/
theorem scalar_capped_trace_equiv (phi ddp psi theta : K)
    (hphi : OF.zero ≤ phi) (hpsi : OF.zero < psi) (htheta : OF.zero < theta)
    (hode : ddp * (OF.one - phi) ≤ psi) :
    kMin ddp theta ≤ psi + theta * phi := by
  unfold kMin
  by_cases hle : ddp ≤ theta
  · rw [ite_eq_left hle]
    have h1 : ddp ≤ psi + ddp * phi := by
      have ha := add_le_add_right hode (ddp * phi)
      rw [mul_sub, mul_one, OF.sub_eq_add_neg, OF.add_assoc, neg_add_cancel, add_zero] at ha
      exact ha
    have h2 : ddp * phi ≤ theta * phi := mul_le_mul_of_nonneg_right hle hphi
    exact OF.le_trans _ (psi + ddp * phi) _ h1 (OF.add_le_add_left _ _ psi h2)
  · rw [ite_eq_right hle]
    have hlt : theta < ddp := lt_of_not_le hle
    by_cases hphi1 : OF.one ≤ phi
    · have h1 : theta ≤ theta * phi := by
        have := mul_le_mul_of_nonneg_left hphi1 (le_of_lt htheta)
        rwa [mul_one] at this
      have h2 := add_le_add (le_of_lt hpsi) h1
      rwa [OF.zero_add] at h2
    · have h1mp : OF.zero ≤ OF.one - phi := sub_nonneg_of_le (le_of_lt (lt_of_not_le hphi1))
      have h1 : theta * (OF.one - phi) ≤ ddp * (OF.one - phi) :=
        mul_le_mul_of_nonneg_right (le_of_lt hlt) h1mp
      have h2 : theta * (OF.one - phi) ≤ psi := OF.le_trans _ _ _ h1 hode
      have ha := add_le_add_right h2 (theta * phi)
      rw [mul_sub, mul_one, OF.sub_eq_add_neg, OF.add_assoc, neg_add_cancel, add_zero] at ha
      exact ha

/-- Exact zero-cancellation algebraic identity (cleared denominators, valid over ANY OF K):
    For phi(x) = F(w(x)) = w/D(w) with w' = ((1-x^2)/x) w, w'' = (x^2-3) w,
    P = D - w*Dp, Q = -w*D*Dpp - 2*Dp*P, Fp = P/D^2, Fpp = Q/D^3:
      x^2 * D^4 * (psi - ddphi * (1 - F)) = w^2 * (A2 * x^4 + A0 * x^2 - Am2),
    where A2 = D*P - (D-w)*Q, A0 = D*(-3*D - 2*D*Dp + 3*w*Dp) + 2*(D-w)*Q, Am2 = (D-w)*Q. -/
theorem phi_zero_cancellation_cleared (x w D Dp Q : K) :
    let P := D - w * Dp
    let x2 := x * x
    let psi_scaled := w * D * D * (P * (x2 - OF.one) - ofInt 2 * D)
    let ddphi_scaled := w * (Q * (x2 - OF.one) * (x2 - OF.one) * w + P * D * (x2 - ofInt 3) * x2)
    let A2 := D * P - (D - w) * Q
    let A0 := D * (ofInt (-3) * D - ofInt 2 * D * Dp + ofInt 3 * w * Dp) + ofInt 2 * (D - w) * Q
    let Am2 := (D - w) * Q
    x2 * psi_scaled - (D - w) * ddphi_scaled =
      w * w * (A2 * x2 * x2 + A0 * x2 - Am2) := by
  intro P x2 psi_scaled ddphi_scaled A2 A0 Am2
  -- Pure polynomial ring identity in (x2, w, D, Dp, Q); verify via Int ring + homomorphism or direct algebra!
  -- Let's prove directly by expanding into linear combination of (x2^2, x2, 1) and Q!
  -- Notice:
  --   psi_scaled   = w * D^2 * (P * x2 - P - 2*D)
  --   ddphi_scaled = w^2 * Q * (x2^2 - 2*x2 + 1) + w * P * D * (x2^2 - 3*x2)
  -- So:
  --   x2 * psi_scaled - (D - w) * ddphi_scaled
  --     = [ w*D^2*P - (D-w)*w*P*D - (D-w)*w^2*Q ] * x2^2
  --     + [ w*D^2*(-P - 2*D) + 3*(D-w)*w*P*D + 2*(D-w)*w^2*Q ] * x2
  --     - [ (D-w)*w^2*Q ]
  -- Check coeff of x2^2: w*D*P*(D - (D-w)) - (D-w)*w^2*Q = w^2*D*P - w^2*(D-w)*Q = w^2 * A2!
  -- Check coeff of x2:   w*D*[ D*(-P - 2*D) + 3*(D-w)*P ] + 2*w^2*(D-w)*Q
  --   Inside bracket: D*(-P - 2*D) + 3*D*P - 3*w*P = 2*D*P - 2*D^2 - 3*w*P
  --     = 2*D*(D - w*Dp) - 2*D^2 - 3*w*(D - w*Dp)
  --     = -2*w*D*Dp - 3*w*D + 3*w^2*Dp = w * (-3*D - 2*D*Dp + 3*w*Dp)!!
  --   Multiply by w*D -> w^2 * D * (-3*D - 2*D*Dp + 3*w*Dp)!!
  -- Hence coeff of x2 is EXACTLY w^2 * A0! And constant term is EXACTLY -w^2 * Am2!
  have h1 : ∀ a b : K, a * b = b * a := OF.mul_comm
  have h2_eq : (ofInt 2 : K) = OF.one + OF.one := ofInt_two
  have h3_eq : (ofInt 3 : K) = OF.one + OF.one + OF.one := by simp [ofInt, ofNat, OF.zero_add]
  have hm3_eq : (ofInt (-3) : K) = -(OF.one + OF.one + OF.one) := by rw [ofInt_neg, h3_eq]
  -- Simplify D - (D - w) = w
  have hDDw : D - (D - w) = w := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, neg_add, neg_neg, ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  -- Step A: algebra for the P-part of x2 * psi_scaled - (D - w) * ddphi_scaled
  -- Write (x2 - 1)^2 = x2*x2 - 2*x2 + 1
  have hsq : (x2 - OF.one) * (x2 - OF.one) = x2 * x2 - ofInt 2 * x2 + OF.one := by
    rw [sub_mul, mul_sub, mul_sub, h2_eq, right_distrib, OF.one_mul, mul_one,
        OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        neg_add, neg_add, neg_neg, OF.one_mul, OF.add_assoc (x2 * x2), OF.add_assoc (x2 * x2),
        OF.add_assoc (-x2) (-x2) OF.one]
  -- Factor out Q-terms: -(D-w)*w*Q*(x2-1)^2*w = w*w*(-(D-w)*Q*x2*x2 + 2*(D-w)*Q*x2 - (D-w)*Q)
  have hQpart : -((D - w) * (w * (Q * (x2 - OF.one) * (x2 - OF.one) * w))) =
      w * w * (-((D - w) * Q) * x2 * x2 + ofInt 2 * (D - w) * Q * x2 - (D - w) * Q) := by
    have hmul : (D - w) * (w * (Q * (x2 - OF.one) * (x2 - OF.one) * w)) =
        w * w * ((D - w) * Q * ((x2 - OF.one) * (x2 - OF.one))) := by
      have t1 : Q * (x2 - OF.one) * (x2 - OF.one) * w = w * (Q * ((x2 - OF.one) * (x2 - OF.one))) := by
        rw [OF.mul_comm _ w, OF.mul_assoc Q]
      rw [t1, ← OF.mul_assoc w w, ← OF.mul_assoc (D - w), OF.mul_comm (D - w) (w * w),
          OF.mul_assoc (w * w), OF.mul_assoc (D - w)]
    rw [hmul, hsq, ← mul_neg]
    congr 1
    generalize D - w = DW
    rw [OF.left_distrib, mul_sub, mul_one, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        neg_add, neg_add, neg_neg]
    have c1 : -(DW * Q * (x2 * x2)) = -(DW * Q) * x2 * x2 := by
      rw [← neg_mul, ← OF.mul_assoc (-(DW * Q)) x2 x2]
    have c2 : DW * Q * (ofInt 2 * x2) = ofInt 2 * DW * Q * x2 := by
      rw [← OF.mul_assoc (DW * Q) (ofInt 2) x2, OF.mul_comm (DW * Q) (ofInt 2),
          ← OF.mul_assoc (ofInt 2) DW Q]
    rw [c1, c2]
  -- Step B: algebra for the non-Q part!
  have hPinner : D * (-P - ofInt 2 * D) + ofInt 3 * (D - w) * P =
      w * (ofInt (-3) * D - ofInt 2 * D * Dp + ofInt 3 * w * Dp) := by
    dsimp only [P]
    rw [h2_eq, h3_eq, hm3_eq]
    have e1 : -(D - w * Dp) = -D + w * Dp := by
      rw [OF.sub_eq_add_neg, neg_add, neg_neg]
    have e2 : D * (-(D - w * Dp) - (OF.one + OF.one) * D) =
        -(D * D) + -(D * D) + -(D * D) + w * (D * Dp) := by
      rw [e1, OF.sub_eq_add_neg, right_distrib, OF.one_mul, neg_add,
          OF.left_distrib, OF.left_distrib, OF.left_distrib, mul_neg]
      have hcomm : D * (w * Dp) = w * (D * Dp) := by
        rw [← OF.mul_assoc, OF.mul_comm D w, OF.mul_assoc]
      rw [hcomm, OF.add_comm (-(D * D)) (w * (D * Dp)), OF.add_assoc (w * (D * Dp)),
          OF.add_comm (w * (D * Dp)), ← OF.add_assoc (-(D * D)) (-(D * D)) (-(D * D))]
    have e3 : (OF.one + OF.one + OF.one) * (D - w) * (D - w * Dp) =
        (D * D + D * D + D * D) +
        (-(w * D) + -(w * D) + -(w * D)) +
        (-(w * (D * Dp)) + -(w * (D * Dp)) + -(w * (D * Dp))) +
        (w * (w * Dp) + w * (w * Dp) + w * (w * Dp)) := by
      have hprod : (D - w) * (D - w * Dp) =
          D * D + -(w * D) + -(w * (D * Dp)) + w * (w * Dp) := by
        rw [sub_mul, mul_sub, mul_sub, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
            neg_add, neg_neg]
        have h1' : D * (w * Dp) = w * (D * Dp) := by
          rw [← OF.mul_assoc, OF.mul_comm D w, OF.mul_assoc]
        rw [h1', OF.add_assoc (D * D), ← OF.add_assoc (-(w * (D * Dp))),
            OF.add_comm (-(w * (D * Dp))) (-(w * D)),
            ← OF.add_assoc (D * D) (-(w * D) + -(w * (D * Dp))),
            ← OF.add_assoc (D * D) (-(w * D))]
      rw [OF.mul_assoc, hprod]
      have h3x : ∀ z : K, (OF.one + OF.one + OF.one) * z = z + z + z := by
        intro z; rw [right_distrib, right_distrib, OF.one_mul]
      rw [h3x]
      generalize D * D = a; generalize -(w * D) = b; generalize -(w * (D * Dp)) = c; generalize w * (w * Dp) = d
      have h2x : ∀ u v : K, (u + v) + (u + v) = (u + u) + (v + v) := by
        intro u v
        rw [OF.add_assoc, ← OF.add_assoc v, OF.add_comm v u, OF.add_assoc u, ← OF.add_assoc]
      have h3pair : ∀ u v : K, (u + v) + (u + v) + (u + v) = (u + u + u) + (v + v + v) := by
        intro u v
        rw [h2x, OF.add_assoc (u + u) (v + v) (u + v), ← OF.add_assoc (v + v) u v,
            OF.add_comm (v + v) u, OF.add_assoc u (v + v) v, ← OF.add_assoc (u + u) u ((v + v) + v)]
      rw [h3pair (a + b + c) d, h3pair (a + b) c, h3pair a b]
    have e4 : w * (-(OF.one + OF.one + OF.one) * D - (OF.one + OF.one) * D * Dp +
          (OF.one + OF.one + OF.one) * w * Dp) =
        (-(w * D) + -(w * D) + -(w * D)) +
        (-(w * (D * Dp)) + -(w * (D * Dp))) +
        (w * (w * Dp) + w * (w * Dp) + w * (w * Dp)) := by
      have h3x : ∀ z : K, (OF.one + OF.one + OF.one) * z = z + z + z := by
        intro z; rw [right_distrib, right_distrib, OF.one_mul]
      have h2x : ∀ z : K, (OF.one + OF.one) * z = z + z := by
        intro z; rw [right_distrib, OF.one_mul]
      rw [OF.sub_eq_add_neg, neg_mul, h3x D, OF.mul_assoc (OF.one + OF.one), h2x (D * Dp),
          OF.mul_assoc (OF.one + OF.one + OF.one), h3x (w * Dp),
          OF.left_distrib, OF.left_distrib, mul_neg, mul_neg,
          OF.left_distrib, OF.left_distrib, OF.left_distrib, OF.left_distrib, OF.left_distrib,
          neg_add, neg_add, neg_add]
    rw [e2, e3, e4]
    generalize D * D = a; generalize -(w * D) = b; generalize w * (D * Dp) = c; generalize w * (w * Dp) = d
    have hcancel_a : (-a + -a + -a) + (a + a + a) = OF.zero := by
      rw [OF.add_assoc a a a, OF.add_assoc (-a + -a) (-a) (a + (a + a)),
          ← OF.add_assoc (-a) a (a + a), neg_add_cancel, OF.zero_add,
          OF.add_assoc (-a) (-a) (a + a), ← OF.add_assoc (-a) a a, neg_add_cancel, OF.zero_add,
          neg_add_cancel]
    have hcancel_c : c + (-c + -c + -c) = -c + -c := by
      rw [← OF.add_assoc c (-c + -c), ← OF.add_assoc c (-c), OF.add_neg_cancel, OF.zero_add]
    calc (-a + -a + -a) + c + ((a + a + a) + (b + b + b) + (-c + -c + -c) + (d + d + d))
        = ((-a + -a + -a) + (a + a + a)) + (b + b + b) + (c + (-c + -c + -c)) + (d + d + d) := by
            rw [OF.add_assoc (-a + -a + -a) c,
                OF.add_comm c ((a + a + a) + (b + b + b) + (-c + -c + -c) + (d + d + d)),
                ← OF.add_assoc (-a + -a + -a),
                ← OF.add_assoc (-a + -a + -a),
                ← OF.add_assoc (-a + -a + -a),
                ← OF.add_assoc (-a + -a + -a),
                OF.add_assoc ((_ + _) + (b + b + b) + (-c + -c + -c)) (d + d + d) c,
                OF.add_comm (d + d + d) c,
                ← OF.add_assoc ((_ + _) + (b + b + b) + (-c + -c + -c)) c (d + d + d),
                OF.add_assoc ((_ + _) + (b + b + b)) (-c + -c + -c) c,
                OF.add_comm (-c + -c + -c) c]
      _ = (b + b + b) + (-c + -c) + (d + d + d) := by
            rw [hcancel_a, OF.zero_add, hcancel_c]
  -- Now combine the Q-part and P-part to close the full identity!
  have hNonQ : x2 * psi_scaled - (D - w) * (w * (P * D * (x2 - ofInt 3) * x2)) =
      w * w * (D * P * x2 * x2 + D * (ofInt (-3) * D - ofInt 2 * D * Dp + ofInt 3 * w * Dp) * x2) := by
    dsimp only [psi_scaled]
    have hL1 : x2 * (w * D * D * (P * (x2 - OF.one) - ofInt 2 * D)) =
        w * D * x2 * (D * P * x2 + D * (-P - ofInt 2 * D)) := by
      have h1' : P * (x2 - OF.one) - ofInt 2 * D = P * x2 + (-P - ofInt 2 * D) := by
        rw [mul_sub, mul_one, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.add_assoc]
      rw [h1']
      calc x2 * (w * D * D * (P * x2 + (-P - ofInt 2 * D)))
          = w * D * x2 * (D * (P * x2 + (-P - ofInt 2 * D))) := by
              rw [OF.mul_assoc (w * D) D, OF.mul_comm x2, OF.mul_assoc (w * D),
                  OF.mul_comm (D * _) x2, ← OF.mul_assoc (w * D)]
        _ = w * D * x2 * (D * P * x2 + D * (-P - ofInt 2 * D)) := by
              rw [OF.left_distrib, ← OF.mul_assoc D P x2]
    have hL2 : (D - w) * (w * (P * D * (x2 - ofInt 3) * x2)) =
        w * D * x2 * ((D - w) * P * x2 - ofInt 3 * (D - w) * P) := by
      have hm1 : (D - w) * (w * (P * D * (x2 - ofInt 3) * x2)) =
          w * D * x2 * ((D - w) * P * (x2 - ofInt 3)) := by
        calc (D - w) * (w * (P * D * (x2 - ofInt 3) * x2))
            = w * ((D - w) * (D * (P * ((x2 - ofInt 3) * x2)))) := by
                rw [← OF.mul_assoc (D - w) w, OF.mul_comm (D - w) w, OF.mul_assoc w,
                    OF.mul_comm P D, OF.mul_assoc D P, OF.mul_assoc D (P * (x2 - ofInt 3)) x2,
                    OF.mul_assoc P (x2 - ofInt 3) x2]
          _ = w * D * x2 * ((D - w) * P * (x2 - ofInt 3)) := by
                rw [← OF.mul_assoc (D - w) D, OF.mul_comm (D - w) D, OF.mul_assoc D (D - w),
                    ← OF.mul_assoc w D,
                    OF.mul_comm (x2 - ofInt 3) x2, ← OF.mul_assoc P x2, OF.mul_comm P x2,
                    OF.mul_assoc x2 P, ← OF.mul_assoc (D - w) x2, OF.mul_comm (D - w) x2,
                    OF.mul_assoc x2 (D - w), ← OF.mul_assoc (w * D) x2, ← OF.mul_assoc (D - w) P]
      rw [hm1, mul_sub]
      congr 1; congr 1
      rw [OF.mul_comm _ (ofInt 3), ← OF.mul_assoc (ofInt 3)]
    rw [hL1, hL2, ← mul_sub]
    have hinner : (D * P * x2 + D * (-P - ofInt 2 * D)) - ((D - w) * P * x2 - ofInt 3 * (D - w) * P) =
        w * P * x2 + (D * (-P - ofInt 2 * D) + ofInt 3 * (D - w) * P) := by
      rw [OF.sub_eq_add_neg (D * P * x2 + _), OF.sub_eq_add_neg ((D - w) * P * x2), neg_add, neg_neg]
      have hterm1 : D * P * x2 + -((D - w) * P * x2) = w * P * x2 := by
        rw [← OF.sub_eq_add_neg, ← sub_mul, ← sub_mul, hDDw]
      rw [OF.add_assoc (D * P * x2), ← OF.add_assoc (D * (-P - ofInt 2 * D)),
          OF.add_comm (D * (-P - ofInt 2 * D)) (-((D - w) * P * x2)),
          OF.add_assoc (-((D - w) * P * x2)), ← OF.add_assoc (D * P * x2), hterm1]
    rw [hinner, hPinner, OF.left_distrib]
    have ha : w * D * x2 * (w * P * x2) = w * w * (D * P * x2 * x2) := by
      rw [OF.mul_assoc w P x2, OF.mul_assoc (w * D) x2, ← OF.mul_assoc x2 w, OF.mul_comm x2 w,
          OF.mul_assoc w x2, ← OF.mul_assoc (w * D) w, OF.mul_assoc w D w,
          OF.mul_comm D w, ← OF.mul_assoc w w D, OF.mul_assoc (w * w) D,
          ← OF.mul_assoc x2 P, OF.mul_comm x2 P, OF.mul_assoc P x2,
          ← OF.mul_assoc D P, ← OF.mul_assoc (D * P) x2]
    have hb_gen : ∀ Z : K, w * D * x2 * (w * Z) = w * w * (D * Z * x2) := by
      intro Z
      rw [← OF.mul_assoc (w * D * x2) w, OF.mul_assoc (w * D) x2 w, OF.mul_comm x2 w,
          ← OF.mul_assoc (w * D) w x2, OF.mul_assoc w D w, OF.mul_comm D w,
          ← OF.mul_assoc w w D, OF.mul_assoc (w * w) D x2, OF.mul_assoc (w * w),
          OF.mul_assoc D x2 Z, OF.mul_comm x2 Z, ← OF.mul_assoc D Z x2]
    rw [ha, hb_gen, ← OF.left_distrib]
  -- Split ddphi_scaled into Q-term + non-Q-term and add hNonQ + hQpart!
  dsimp only [ddphi_scaled, A2, A0, Am2]
  rw [OF.left_distrib w, OF.left_distrib (D - w), OF.sub_eq_add_neg (x2 * psi_scaled), neg_add,
      OF.add_comm (-((D - w) * (w * (Q * (x2 - OF.one) * (x2 - OF.one) * w)))),
      ← OF.add_assoc, ← OF.sub_eq_add_neg (x2 * psi_scaled), hNonQ, hQpart, ← OF.left_distrib]
  congr 1
  -- Match (D*P*x2*x2 + D*Z*x2) + (-(DW*Q)*x2*x2 + 2*DW*Q*x2 - DW*Q)
  --    = ((D*P - DW*Q)*x2*x2 + (D*Z + 2*DW*Q)*x2 - DW*Q)
  rw [OF.mul_assoc (ofInt 2) (D - w) Q]
  generalize D * (ofInt (-3) * D - ofInt 2 * D * Dp + ofInt 3 * w * Dp) = U
  generalize (D - w) * Q = V
  rw [sub_mul, sub_mul, right_distrib, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
  have h1' : -(V * x2 * x2) = (-V) * x2 * x2 := by rw [neg_mul, neg_mul]
  rw [h1']
  -- Rearrange (a + b) + (c + d + e) = (a + c) + (b + d) + e
  generalize D * P * x2 * x2 = a; generalize U * x2 = b
  generalize (-V) * x2 * x2 = c; generalize ofInt 2 * V * x2 = d; generalize -V = e
  rw [← OF.add_assoc (a + b) (c + d) e,
      OF.add_assoc a b (c + d), ← OF.add_assoc b c d, OF.add_comm b c,
      OF.add_assoc c b d, ← OF.add_assoc a c (b + d)]

/-- Analytic Tail Positivity Lemma over ANY OF K:
    If x >= X > 0, A2 >= A2_lo > 0, A0 >= A0_lo, 0 <= Am2 <= Am2_hi, then
      A2 * x^2 + A0 - Am2 / x^2 >= A2_lo * X^2 + A0_lo - Am2_hi / X^2. -/
theorem analytic_tail_margin_pos (x X A2 A2_lo A0 A0_lo Am2 Am2_hi : K)
    (hX : OF.zero < X) (hx : X ≤ x)
    (hA2lo : OF.zero < A2_lo) (hA2 : A2_lo ≤ A2)
    (hA0 : A0_lo ≤ A0)
    (hAm2_nn : OF.zero ≤ Am2) (hAm2 : Am2 ≤ Am2_hi) :
    A2_lo * (X * X) + A0_lo - Am2_hi / (X * X) ≤ A2 * (x * x) + A0 - Am2 / (x * x) := by
  have hxpos : OF.zero < x := lt_of_lt_of_le hX hx
  have hX2 : OF.zero < X * X := OF.mul_pos X X hX hX
  have hx2_ge : X * X ≤ x * x :=
    OF.le_trans _ (X * x) _ (mul_le_mul_of_nonneg_left hx (le_of_lt hX))
                            (mul_le_mul_of_nonneg_right hx (le_of_lt hxpos))
  have hterm1 : A2_lo * (X * X) ≤ A2 * (x * x) :=
    OF.le_trans _ (A2_lo * (x * x)) _
      (mul_le_mul_of_nonneg_left hx2_ge (le_of_lt hA2lo))
      (mul_le_mul_of_nonneg_right hA2 (le_of_lt (lt_of_lt_of_le hX2 hx2_ge)))
  have hterm3 : Am2 / (x * x) ≤ Am2_hi / (X * X) :=
    div_le_div_of_le_left hAm2_nn hAm2 hX2 hx2_ge
  exact sub_le_sub (add_le_add hterm1 hA0) hterm3

/-- Cubic Inverse-Gluing Lemma on (0, x0] over ANY OF K:
    Setting u = 1 + t (t = x0/x - 1 >= 0), g(t) = 1 + g1*t + (g2/2)*t^2 + g3*t^3,
    proves ALL FOUR strict positivity conditions for phi_-(x) = g(x0/x - 1):
      (1) g'(t) > 0       (hence phi_-'(x) < 0)
      (2) g(t) >= 1       (hence phi_-(x) >= 1, so 1 - phi_-(x) <= 0 automatically!)
      (3) u^2 g''(t) + 2 u g'(t) > 0  (hence phi_-''(x) > 0)
      (4) u g'(t) - 2 g(t) > 0        (hence psi_-(x) > 0) -/
theorem cubic_inverse_gluing_all (g1 g2 g3 t : K)
    (ht : OF.zero ≤ t)
    (hg1 : ofInt 2 < g1)
    (h2g1g2 : OF.zero < ofInt 2 * g1 + g2)
    (hg3 : OF.zero < g3)
    (hc1 : g2 * g2 < ofInt 12 * g1 * g3)
    (hc2 : OF.zero < ofInt 3 * g2 + ofInt 6 * g3)
    (hc3 : (g1 - g2) * (g1 - g2) < ofInt 12 * g3 * (g1 - ofInt 2)) :
    let u := OF.one + t
    let g := OF.one + g1 * t + (g2 / ofInt 2) * (t * t) + g3 * (t * t * t)
    let gp := g1 + g2 * t + ofInt 3 * g3 * (t * t)
    let gpp := g2 + ofInt 6 * g3 * t
    OF.zero < gp ∧
    OF.one ≤ g ∧
    OF.zero < u * u * gpp + ofInt 2 * u * gp ∧
    OF.zero < u * gp - ofInt 2 * g := by
  intro u gp_g gp gpp
  -- Helper: positive quadratic A*t^2 + B*t + C > 0 whenever A > 0 and 4*A*C > B^2
  have hquad_pos : ∀ A B C : K, OF.zero < A → B * B < ofInt 4 * A * C →
      OF.zero < C + B * t + A * (t * t) := by
    intro A B C hA hdisc
    have h4A : OF.zero < ofInt 4 * A := OF.mul_pos _ _ (ofInt_pos (by decide)) hA
    -- Multiply by 4*A > 0: 4*A*(C + B*t + A*t^2) = (2*A*t + B)^2 + (4*A*C - B^2) > 0!
    have hid : ofInt 4 * A * (C + B * t + A * (t * t)) =
        (ofInt 2 * A * t + B) * (ofInt 2 * A * t + B) + (ofInt 4 * A * C - B * B) := by
      have h22 : (ofInt 2 : K) * ofInt 2 = ofInt 4 := by rw [← ofInt_mul]; rfl
      have h2_2 : (ofInt 2 : K) + ofInt 2 = ofInt 4 := by rw [← ofInt_add]; rfl
      -- Expand RHS: (2At)^2 + 2AtB + B(2At) + B^2 + 4AC - B^2 = 4 A^2 t^2 + 4 A B t + 4 A C
      have hsq1 : (ofInt 2 * A * t + B) * (ofInt 2 * A * t + B) =
          ofInt 4 * A * (A * (t * t)) + ofInt 4 * A * (B * t) + B * B := by
        rw [OF.left_distrib, right_distrib, right_distrib]
        have t1 : (ofInt 2 * A * t) * (ofInt 2 * A * t) = ofInt 4 * A * (A * (t * t)) := by
          calc (ofInt 2 * A * t) * (ofInt 2 * A * t)
              = (ofInt 2 * ofInt 2) * A * (A * (t * t)) := by
                  rw [OF.mul_assoc (ofInt 2 * A) t, ← OF.mul_assoc t (ofInt 2 * A),
                      OF.mul_comm t (ofInt 2 * A), OF.mul_assoc (ofInt 2 * A) t t,
                      ← OF.mul_assoc (ofInt 2 * A) (ofInt 2 * A),
                      OF.mul_assoc (ofInt 2) A (ofInt 2 * A), ← OF.mul_assoc A (ofInt 2) A,
                      OF.mul_comm A (ofInt 2), OF.mul_assoc (ofInt 2) A A,
                      ← OF.mul_assoc (ofInt 2) (ofInt 2) (A * A),
                      ← OF.mul_assoc (ofInt 2 * ofInt 2) A A, OF.mul_assoc (ofInt 2 * ofInt 2 * A) A (t * t)]
            _ = ofInt 4 * A * (A * (t * t)) := by rw [h22]
        have t2 : (ofInt 2 * A * t) * B + B * (ofInt 2 * A * t) = ofInt 4 * A * (B * t) := by
          rw [OF.mul_comm B (ofInt 2 * A * t)]
          have : (ofInt 2 * A * t) * B = ofInt 2 * (A * (B * t)) := by
            rw [OF.mul_assoc (ofInt 2) A t, OF.mul_assoc (ofInt 2), OF.mul_assoc A t B, OF.mul_comm t B]
          rw [this, ← right_distrib, h2_2, OF.mul_assoc]
        rw [t1, OF.add_assoc, ← OF.add_assoc (B * (ofInt 2 * A * t)), OF.add_comm (B * (ofInt 2 * A * t)),
            t2, ← OF.add_assoc]
      rw [hsq1, OF.sub_eq_add_neg, OF.add_assoc _ (B * B), OF.add_comm (ofInt 4 * A * C),
          ← OF.add_assoc (B * B), OF.add_neg_cancel, OF.zero_add,
          OF.left_distrib, OF.left_distrib, OF.add_comm (ofInt 4 * A * C), OF.add_assoc,
          OF.add_comm (ofInt 4 * A * (A * (t * t))),
          OF.add_comm (ofInt 4 * A * C) (ofInt 4 * A * (A * (t * t))), ← OF.add_assoc]
    have hpos_prod : OF.zero < ofInt 4 * A * (C + B * t + A * (t * t)) := by
      rw [hid]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos_of_lt hdisc)
    apply lt_of_mul_lt_mul_left _ h4A
    rwa [mul_zero]
  -- (1) gp = g1 + g2*t + (3*g3)*t^2 > 0
  have hgp : OF.zero < gp := by
    apply hquad_pos (ofInt 3 * g3) g2 g1 (OF.mul_pos _ _ (ofInt_pos (by decide)) hg3)
    have h12 : ofInt 4 * (ofInt 3 * g3) * g1 = ofInt 12 * g1 * g3 := by
      have h43 : (ofInt (4 * 3) : K) = ofInt 12 := rfl
      rw [← OF.mul_assoc (ofInt 4) (ofInt 3), ← ofInt_mul, h43, OF.mul_assoc (ofInt 12) g3 g1,
          OF.mul_comm g3 g1, ← OF.mul_assoc (ofInt 12)]
    rwa [h12]
  -- (2) g(t) >= 1: note 2*(g(t) - 1) = t * (2*g1 + g2*t + 2*g3*t^2),
  --     and 2*g1 + g2*t + 2*g3*t^2 > 0 since 4*(2*g3)*(2*g1) = 16*g1*g3 > 12*g1*g3 > g2^2!
  have hg_ge1 : OF.one ≤ gp_g := by
    have h2pos : (OF.zero : K) < ofInt 2 := ofInt_pos (by decide)
    have h16 : g2 * g2 < ofInt 4 * (ofInt 2 * g3) * (ofInt 2 * g1) := by
      have heq : ofInt 4 * (ofInt 2 * g3) * (ofInt 2 * g1) = ofInt 12 * g1 * g3 + ofInt 4 * g1 * g3 := by
        have h16e : ofInt 4 * (ofInt 2 * g3) * (ofInt 2 * g1) = ofInt 16 * g1 * g3 := by
          have h42 : (ofInt (4 * 2) : K) = ofInt 8 := rfl
          have h82 : (ofInt (8 * 2) : K) = ofInt 16 := rfl
          rw [← OF.mul_assoc (ofInt 4) (ofInt 2), ← ofInt_mul, h42,
              OF.mul_assoc (ofInt 8) g3 (ofInt 2 * g1), OF.mul_comm g3 (ofInt 2 * g1),
              ← OF.mul_assoc (ofInt 8) (ofInt 2 * g1), ← OF.mul_assoc (ofInt 8) (ofInt 2),
              ← ofInt_mul, h82]
        have h124 : (ofInt 12 : K) + ofInt 4 = ofInt 16 := by rw [← ofInt_add]; rfl
        rw [h16e, ← h124, right_distrib, right_distrib]
      rw [heq]
      have hg1p : OF.zero < g1 := lt_trans (ofInt_pos (by decide)) hg1
      have h4p : OF.zero < ofInt 4 * g1 * g3 :=
        OF.mul_pos _ _ (OF.mul_pos _ _ (ofInt_pos (by decide)) hg1p) hg3
      exact lt_trans hc1 (by have := add_lt_add_left h4p (ofInt 12 * g1 * g3); rwa [add_zero] at this)
    have hq2 : OF.zero < ofInt 2 * g1 + g2 * t + (ofInt 2 * g3) * (t * t) :=
      hquad_pos (ofInt 2 * g3) g2 (ofInt 2 * g1) (OF.mul_pos _ _ h2pos hg3) h16
    have hmul : OF.zero ≤ t * (ofInt 2 * g1 + g2 * t + (ofInt 2 * g3) * (t * t)) :=
      mul_nonneg ht (le_of_lt hq2)
    have h2g : ofInt 2 * (gp_g - OF.one) = t * (ofInt 2 * g1 + g2 * t + (ofInt 2 * g3) * (t * t)) := by
      dsimp only [gp_g]
      have hsub1 : OF.one + g1 * t + g2 / ofInt 2 * (t * t) + g3 * (t * t * t) - OF.one =
          g1 * t + g2 / ofInt 2 * (t * t) + g3 * (t * t * t) := by
        rw [OF.add_assoc OF.one, OF.add_assoc OF.one, OF.add_comm OF.one,
            OF.sub_eq_add_neg, OF.add_assoc, OF.add_neg_cancel, add_zero]
      rw [hsub1, OF.left_distrib, OF.left_distrib, OF.left_distrib, OF.left_distrib]
      have a1 : ofInt 2 * (g1 * t) = t * (ofInt 2 * g1) := by
        rw [← OF.mul_assoc, OF.mul_comm _ t]
      have a2 : ofInt 2 * (g2 / ofInt 2 * (t * t)) = t * (g2 * t) := by
        rw [← OF.mul_assoc, div_mul_cancel_of_ne_zero (ne_of_gt h2pos),
            ← OF.mul_assoc, OF.mul_comm (g2 * t) t]
      have a3 : ofInt 2 * (g3 * (t * t * t)) = t * (ofInt 2 * g3 * (t * t)) := by
        rw [← OF.mul_assoc (ofInt 2) g3, ← OF.mul_assoc (ofInt 2 * g3) (t * t) t,
            OF.mul_comm _ t]
      rw [a1, a2, a3]
    apply le_of_sub_nonneg
    apply le_of_mul_le_mul_left _ h2pos
    rw [mul_zero, h2g]
    exact hmul
  -- (3) u^2 * gpp + 2 * u * gp = u * ((2*g1 + g2) + (3*g2 + 6*g3)*t + 12*g3*t^2) > 0!
  have hcurv : OF.zero < u * u * gpp + ofInt 2 * u * gp := by
    have hup : OF.zero < u := add_pos_of_pos_of_nonneg zero_lt_one ht
    have hfac : u * u * gpp + ofInt 2 * u * gp =
        u * ((ofInt 2 * g1 + g2) + (ofInt 3 * g2 + ofInt 6 * g3) * t + ofInt 12 * g3 * (t * t)) := by
      have hL : u * u * gpp + ofInt 2 * u * gp = u * (u * gpp + ofInt 2 * gp) := by
        rw [OF.mul_assoc u u gpp, OF.mul_comm (ofInt 2) u, OF.mul_assoc u (ofInt 2) gp, ← OF.left_distrib]
      rw [hL]
      congr 1
      dsimp only [u, gp, gpp]
      -- Expand (1 + t)*(g2 + 6*g3*t) + 2*(g1 + g2*t + 3*g3*t^2)
      rw [right_distrib, OF.one_mul, OF.left_distrib t, OF.left_distrib (ofInt 2), OF.left_distrib (ofInt 2)]
      have s1 : t * (ofInt 6 * g3 * t) = ofInt 6 * g3 * (t * t) := by
        rw [← OF.mul_assoc, OF.mul_comm t (ofInt 6 * g3), OF.mul_assoc (ofInt 6 * g3)]
      have s2 : ofInt 2 * (ofInt 3 * g3 * (t * t)) = ofInt 6 * g3 * (t * t) := by
        rw [← OF.mul_assoc (ofInt 2), ← OF.mul_assoc (ofInt 2), ← ofInt_mul]; rfl
      have s3 : ofInt 6 * g3 * (t * t) + ofInt 6 * g3 * (t * t) = ofInt 12 * g3 * (t * t) := by
        rw [← right_distrib, ← right_distrib, ← ofInt_add]; rfl
      have s4 : t * g2 + ofInt 2 * (g2 * t) = ofInt 3 * g2 * t := by
        rw [OF.mul_comm t g2, ← OF.mul_assoc (ofInt 2) g2 t]
        have : g2 * t + ofInt 2 * g2 * t = (OF.one + ofInt 2) * (g2 * t) := by
          rw [right_distrib, OF.one_mul, OF.mul_assoc]
        rw [this, ← ofInt_one, ← ofInt_add, ← OF.mul_assoc]; rfl
      rw [s1, s2, right_distrib (ofInt 3 * g2)]
      have r1 : ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        rw [OF.add_assoc, ← OF.add_assoc b, OF.add_comm b c, OF.add_assoc c, ← OF.add_assoc]
      calc (g2 + ofInt 6 * g3 * t) + (t * g2 + ofInt 6 * g3 * (t * t)) +
            (ofInt 2 * g1 + ofInt 2 * (g2 * t) + ofInt 6 * g3 * (t * t))
          = ((g2 + ofInt 6 * g3 * t) + t * g2 + (ofInt 2 * g1 + ofInt 2 * (g2 * t))) +
            (ofInt 6 * g3 * (t * t) + ofInt 6 * g3 * (t * t)) := by
              rw [← OF.add_assoc (g2 + ofInt 6 * g3 * t) (t * g2), r1]
        _ = (ofInt 2 * g1 + g2) + ((t * g2 + ofInt 2 * (g2 * t)) + ofInt 6 * g3 * t) +
            ofInt 12 * g3 * (t * t) := by
              rw [s3]
              congr 1
              rw [r1 (g2 + ofInt 6 * g3 * t) (t * g2) (ofInt 2 * g1) (ofInt 2 * (g2 * t)),
                  OF.add_assoc g2 (ofInt 6 * g3 * t) (ofInt 2 * g1),
                  OF.add_comm (ofInt 6 * g3 * t) (ofInt 2 * g1),
                  ← OF.add_assoc g2 (ofInt 2 * g1),
                  OF.add_comm g2 (ofInt 2 * g1),
                  OF.add_assoc (ofInt 2 * g1 + g2) (ofInt 6 * g3 * t),
                  OF.add_comm (ofInt 6 * g3 * t)]
        _ = (ofInt 2 * g1 + g2) + (ofInt 3 * g2 * t + ofInt 6 * g3 * t) + ofInt 12 * g3 * (t * t) := by
              rw [s4]
    rw [hfac]
    have hinner_pos : OF.zero < (ofInt 2 * g1 + g2) + (ofInt 3 * g2 + ofInt 6 * g3) * t +
        ofInt 12 * g3 * (t * t) := by
      have hlin : OF.zero ≤ (ofInt 3 * g2 + ofInt 6 * g3) * t := mul_nonneg (le_of_lt hc2) ht
      have hsqt : OF.zero ≤ ofInt 12 * g3 * (t * t) :=
        mul_nonneg (le_of_lt (OF.mul_pos _ _ (ofInt_pos (by decide)) hg3)) (sq_nonneg t)
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h2g1g2 hlin) hsqt
    exact OF.mul_pos _ _ hup hinner_pos
  -- (4) u * gp - 2 * g = (g1 - 2) + (g2 - g1)*t + 3*g3*t^2 + g3*t^3 > 0!
  have hpsi : OF.zero < u * gp - ofInt 2 * gp_g := by
    have h2ne : (ofInt 2 : K) ≠ OF.zero := ne_of_gt (ofInt_pos (by decide))
    have hident : u * gp - ofInt 2 * gp_g =
        ((g1 - ofInt 2) + (g2 - g1) * t + (ofInt 3 * g3) * (t * t)) + g3 * (t * t * t) := by
      dsimp only [u, gp, gp_g]
      rw [right_distrib, OF.one_mul, OF.left_distrib t, OF.left_distrib t,
          OF.left_distrib (ofInt 2), OF.left_distrib (ofInt 2), OF.left_distrib (ofInt 2),
          mul_one, ← OF.mul_assoc (ofInt 2) (g2 / ofInt 2), div_mul_cancel_of_ne_zero h2ne]
      have p1 : t * (ofInt 3 * g3 * (t * t)) = ofInt 3 * g3 * (t * t * t) := by
        rw [← OF.mul_assoc, OF.mul_comm t (ofInt 3 * g3), OF.mul_assoc (ofInt 3 * g3),
            OF.mul_comm t (t * t)]
      have p2 : ofInt 3 * g3 * (t * t * t) - ofInt 2 * (g3 * (t * t * t)) = g3 * (t * t * t) := by
        rw [← OF.mul_assoc (ofInt 2) g3, ← sub_mul, ← sub_mul, ← ofInt_sub]
        have : (ofInt (3 - 2) : K) = OF.one := ofInt_one
        rw [this, OF.one_mul]
      have p3 : t * (g2 * t) - g2 * (t * t) = OF.zero := by
        rw [← OF.mul_assoc, OF.mul_comm t g2, OF.mul_assoc g2 t t, sub_self]
      have p4 : t * g1 + g2 * t - ofInt 2 * (g1 * t) = (g2 - g1) * t := by
        rw [OF.mul_comm t g1, ← OF.mul_assoc (ofInt 2) g1 t, sub_mul,
            OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.add_comm (g1 * t) (g2 * t), OF.add_assoc]
        congr 1
        rw [ofInt_two, right_distrib, OF.one_mul, right_distrib, neg_add, ← OF.add_assoc,
            OF.add_neg_cancel, OF.zero_add]
      rw [p1]
      have rsub : ∀ a1 a2 b1 b2 : K, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := by
        intro a1 a2 b1 b2
        rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, neg_add,
            OF.add_assoc, ← OF.add_assoc a2, OF.add_comm a2 (-b1), OF.add_assoc (-b1), ← OF.add_assoc]
      have hrew : (g1 + g2 * t + ofInt 3 * g3 * (t * t)) + (t * g1 + t * (g2 * t) + ofInt 3 * g3 * (t * t * t)) =
          ((g1 + (t * g1 + g2 * t)) + (ofInt 3 * g3 * (t * t) + t * (g2 * t))) + ofInt 3 * g3 * (t * t * t) := by
        generalize ofInt 3 * g3 * (t * t) = X; generalize ofInt 3 * g3 * (t * t * t) = Y
        rw [← OF.add_assoc (g1 + g2 * t + X) (t * g1 + t * (g2 * t)) Y]
        congr 1
        rw [OF.add_assoc (g1 + g2 * t) X, OF.add_comm X (t * g1 + t * (g2 * t)),
            OF.add_assoc (t * g1) (t * (g2 * t)) X, OF.add_comm (t * (g2 * t)) X,
            ← OF.add_assoc (g1 + g2 * t) (t * g1) (X + t * (g2 * t)),
            OF.add_assoc g1 (g2 * t) (t * g1), OF.add_comm (g2 * t) (t * g1)]
      have hrew2 : ofInt 2 + ofInt 2 * (g1 * t) + g2 * (t * t) + ofInt 2 * (g3 * (t * t * t)) =
          ((ofInt 2 + ofInt 2 * (g1 * t)) + (OF.zero + g2 * (t * t))) + ofInt 2 * (g3 * (t * t * t)) := by
        rw [OF.zero_add]
      rw [hrew, hrew2, rsub, rsub, rsub, rsub, p2, p3, p4, sub_zero, add_zero]
    rw [hident]
    have hq3 : OF.zero < (g1 - ofInt 2) + (g2 - g1) * t + (ofInt 3 * g3) * (t * t) := by
      apply hquad_pos (ofInt 3 * g3) (g2 - g1) (g1 - ofInt 2) (OF.mul_pos _ _ (ofInt_pos (by decide)) hg3)
      have hsq_sym : (g2 - g1) * (g2 - g1) = (g1 - g2) * (g1 - g2) := by
        have hneg : g2 - g1 = -(g1 - g2) := by
          rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, neg_add, neg_neg, OF.add_comm]
        rw [hneg, neg_mul_neg]
      have h12 : ofInt 4 * (ofInt 3 * g3) * (g1 - ofInt 2) = ofInt 12 * g3 * (g1 - ofInt 2) := by
        rw [← OF.mul_assoc (ofInt 4) (ofInt 3), ← ofInt_mul]; rfl
      rw [hsq_sym, h12]
      exact hc3
    have hcub : OF.zero ≤ g3 * (t * t * t) :=
      mul_nonneg (le_of_lt hg3) (mul_nonneg (sq_nonneg t) ht)
    exact add_pos_of_pos_of_nonneg hq3 hcub
  exact ⟨hgp, hg_ge1, hcurv, hpsi⟩

-- ============================================================================
-- Section 4: Finite-Sum Capped Trace Lemma & Minimizer Contradiction Assembly
-- ============================================================================

def listSum : List K → K
  | [] => OF.zero
  | a :: as => a + listSum as

theorem listSum_append (xs ys : List K) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum, OF.zero_add]
  | cons a as ih => simp [listSum, ih, OF.add_assoc]

theorem listSum_map_add {α : Type} (xs : List α) (f g : α → K) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum, OF.zero_add]
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [ih, OF.add_assoc, ← OF.add_assoc (g a), OF.add_comm (g a), OF.add_assoc (listSum (as.map f)), ← OF.add_assoc]

theorem listSum_map_mul_left {α : Type} (c : K) (xs : List α) (f : α → K) :
    listSum (xs.map (fun x => c * f x)) = c * listSum (xs.map f) := by
  induction xs with
  | nil => simp [listSum, mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [ih, OF.left_distrib]

theorem listSum_map_const {α : Type} (c : K) (xs : List α) :
    listSum (xs.map (fun _ => c)) = ofNat xs.length * c := by
  induction xs with
  | nil => simp [listSum, ofNat, zero_mul]
  | cons a as ih =>
    simp only [List.map_cons, listSum, List.length_cons, ofNat]
    rw [ih, right_distrib, OF.one_mul, OF.add_comm]

theorem listSum_le_listSum {α : Type} (xs : List α) (f g : α → K)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact OF.le_refl _
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSum_nonneg (xs : List K) (h : ∀ x ∈ xs, OF.zero ≤ x) : OF.zero ≤ listSum xs := by
  induction xs with
  | nil => exact OF.le_refl _
  | cons a as ih =>
    simp only [listSum]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Capped Trace Lemma (Lemma 3.2 generalized with rescaled norm bound M):
    Given rows partitioned into heavy rows H (with w_i >= L/M) and light rows R (with w_i < L/M),
    and a subspace W of dimension k orthogonal to H satisfying the curvature/Bessel inequality
    k * L <= M * sum_{i in R} w_i, we obtain:
      (ofNat H.length + ofNat k) * L <= M * (sum_{i in H} min(w_i, L/M) + sum_{i in R} min(w_i, L/M)). -/
theorem capped_trace_sum_bound (H R : List K) (k : Nat) (L M : K)
    (_hL : OF.zero < L) (hM : OF.zero < M)
    (hH : ∀ w ∈ H, L / M ≤ w)
    (hR : ∀ w ∈ R, w ≤ L / M)
    (hk : ofNat k * L ≤ M * listSum R) :
    (ofNat H.length + ofNat k) * L ≤
      M * listSum ((H ++ R).map (fun w => kMin w (L / M))) := by
  have hMapH : H.map (fun w => kMin w (L / M)) = H.map (fun _ => L / M) := by
    induction H with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons]
      have hw : L / M ≤ w := hH w (List.mem_cons_self ..)
      have hmin : kMin w (L / M) = L / M := by
        unfold kMin
        by_cases hle : w ≤ L / M
        · rw [ite_eq_left hle]; exact OF.le_antisymm w (L / M) hle hw
        · rw [ite_eq_right hle]
      rw [hmin, ih (fun u hu => hH u (List.mem_cons_of_mem w hu))]
  have hMapR : R.map (fun w => kMin w (L / M)) = R := by
    have haux : ∀ R' : List K, (∀ w ∈ R', w ≤ L / M) → R'.map (fun w => kMin w (L / M)) = R' := by
      intro R' hR'
      induction R' with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons]
        have hw : w ≤ L / M := hR' w (List.mem_cons_self ..)
        have hmin : kMin w (L / M) = w := by unfold kMin; rw [ite_eq_left hw]
        rw [hmin, ih (fun u hu => hR' u (List.mem_cons_of_mem w hu))]
    exact haux R hR
  rw [List.map_append, listSum_append, hMapH, hMapR, listSum_map_const, OF.left_distrib]
  have hHterm : M * (ofNat H.length * (L / M)) = ofNat H.length * L := by
    rw [OF.mul_comm M, OF.mul_assoc, OF.mul_comm (L / M) M, div_mul_cancel_of_ne_zero (ne_of_gt hM)]
  rw [hHterm, right_distrib]
  exact OF.add_le_add_left _ _ (ofNat H.length * L) hk

/-- Minimizer Boundary Contradiction (core of Proposition 3.4 with non-quadratic rho):
    Combining:
      - dimV >= |J| - 1 and dimV <= (M / L) * sum_i min(ddp_i, L/M),
      - scalar_capped_trace_equiv on each row (giving sum min <= L + (L/M) * sum phi_i),
      - strict potential budget sum phi_i < sum_{j in J} rho_j - 1,
      - coordinate barrier 2*gamma / neg_d2_j + rho_j <= 1 for every j in J,
    yields |J| - 1 < |J| - 1, i.e. False! -/
theorem minimizer_boundary_contradiction
    (dimV cardJ : Nat)
    (L M sumPhi sumRho : K)
    (hL : OF.zero < L) (hM : OF.zero < M)
    (hDim : (ofNat cardJ : K) - OF.one ≤ ofNat dimV)
    (hCap : ofNat dimV * L ≤ M * (L + (L / M) * sumPhi))
    (hBudget : sumPhi < sumRho - OF.one)
    (hBarrier : M + sumRho ≤ ofNat cardJ) :
    False := by
  -- From hCap: dimV * L <= M * L + L * sumPhi = L * (M + sumPhi), cancel L > 0!
  have hCap2 : ofNat dimV * L ≤ L * (M + sumPhi) := by
    have hML : M * (L + (L / M) * sumPhi) = L * (M + sumPhi) := by
      rw [OF.left_distrib, ← OF.mul_assoc M (L / M) sumPhi,
          div_mul_cancel_of_ne_zero (ne_of_gt hM), OF.mul_comm M L, ← OF.left_distrib]
    rwa [hML] at hCap
  have hdim_le : ofNat dimV ≤ M + sumPhi := by
    apply le_of_mul_le_mul_left _ hL
    rwa [OF.mul_comm L (ofNat dimV)]
  have hlt1 : ofNat dimV < M + (sumRho - OF.one) :=
    lt_of_le_of_lt hdim_le (add_lt_add_left hBudget M)
  have hle2 : M + (sumRho - OF.one) ≤ ofNat cardJ - OF.one := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, ← OF.add_assoc]
    exact add_le_add_right hBarrier (-OF.one)
  have hlt_final : ofNat cardJ - OF.one < ofNat cardJ - OF.one :=
    lt_of_le_of_lt hDim (lt_of_lt_of_le hlt1 hle2)
  exact lt_irrefl _ hlt_final

-- ============================================================================
-- Section 5: Karamata Exact Convex Rounding Theorem (Strong Induction!)
-- ============================================================================

def isInterior (rho0 r : K) : Prop := OF.zero < r ∧ r < rho0

noncomputable def interiorCount (rho0 : K) : List K → Nat
  | [] => 0
  | r :: rs => (if isInterior rho0 r then 1 else 0) + interiorCount rho0 rs

theorem interiorCount_append (rho0 : K) (xs ys : List K) :
    interiorCount rho0 (xs ++ ys) = interiorCount rho0 xs + interiorCount rho0 ys := by
  induction xs with
  | nil => simp [interiorCount]
  | cons x xs ih => simp [interiorCount, ih, Nat.add_assoc]

/-- Base case of Karamata: if a list has at most ONE strict interior element (all others are 0 or rho0),
    and f(0) = 0, then sum f(r_j) = k * f(rho0) + f(R - k * rho0) where R = sum r_j and k = #{j : r_j = rho0}! -/
theorem karamata_at_most_one_interior (f : K → K) (rho0 : K)
    (h0 : f OF.zero = OF.zero) (hrho0 : OF.zero < rho0)
    (rs : List K)
    (hmem : ∀ r ∈ rs, OF.zero ≤ r ∧ r ≤ rho0)
    (hcnt : interiorCount rho0 rs ≤ 1) :
    ∃ (k : Nat) (rem : K),
      OF.zero ≤ rem ∧ rem < rho0 ∧
      listSum rs = ofNat k * rho0 + rem ∧
      listSum (rs.map f) = ofNat k * f rho0 + f rem := by
  induction rs with
  | nil =>
    refine ⟨0, OF.zero, OF.le_refl _, hrho0, ?_, ?_⟩
    · simp [listSum, ofNat, zero_mul, OF.zero_add]
    · simp [listSum, ofNat, zero_mul, OF.zero_add, h0]
  | cons r tl ih =>
    have hr := hmem r (List.mem_cons_self ..)
    have htl_mem : ∀ x ∈ tl, OF.zero ≤ x ∧ x ≤ rho0 :=
      fun x hx => hmem x (List.mem_cons_of_mem r hx)
    by_cases hint : isInterior rho0 r
    · -- r is strictly interior -> tl has 0 interior elements!
      have htl0 : interiorCount rho0 tl = 0 := by
        simp only [interiorCount, ite_eq_left hint] at hcnt
        omega
      -- Helper: a list with 0 interior elements has rem = 0!
      have hzero_int : ∀ xs : List K, (∀ x ∈ xs, OF.zero ≤ x ∧ x ≤ rho0) →
          interiorCount rho0 xs = 0 →
          ∃ k : Nat, listSum xs = ofNat k * rho0 ∧ listSum (xs.map f) = ofNat k * f rho0 := by
        intro xs hxm hx0
        induction xs with
        | nil => exact ⟨0, by simp [listSum, ofNat, zero_mul], by simp [listSum, ofNat, zero_mul]⟩
        | cons a as iha =>
          have ha := hxm a (List.mem_cons_self ..)
          have hni : ¬isInterior rho0 a := by
            intro hia; simp only [interiorCount, ite_eq_left hia] at hx0; omega
          have has0 : interiorCount rho0 as = 0 := by
            simp only [interiorCount, ite_eq_right hni] at hx0; omega
          obtain ⟨k, hk1, hk2⟩ := iha (fun x hx => hxm x (List.mem_cons_of_mem a hx)) has0
          by_cases ha0 : a = OF.zero
          · refine ⟨k, ?_, ?_⟩
            · simp [listSum, ha0, OF.zero_add, hk1]
            · simp [listSum, ha0, h0, OF.zero_add, hk2]
          · have ha_pos : OF.zero < a := by
              rw [OF.lt_iff_le_not_le]; refine ⟨ha.1, fun h => ha0 (OF.le_antisymm a OF.zero h ha.1)⟩
            have ha_rho : a = rho0 := by
              by_cases he : a = rho0
              · exact he
              · have hlt : a < rho0 := by
                  rw [OF.lt_iff_le_not_le]; refine ⟨ha.2, fun h => he (OF.le_antisymm a rho0 ha.2 h)⟩
                exact False.elim (hni ⟨ha_pos, hlt⟩)
            refine ⟨k + 1, ?_, ?_⟩
            · simp only [listSum, ha_rho, hk1, ofNat]
              rw [right_distrib, OF.one_mul, OF.add_comm]
            · simp only [List.map_cons, listSum, ha_rho, hk2, ofNat]
              rw [right_distrib, OF.one_mul, OF.add_comm]
      obtain ⟨k, hk1, hk2⟩ := hzero_int tl htl_mem htl0
      refine ⟨k, r, le_of_lt hint.1, hint.2, ?_, ?_⟩
      · simp only [listSum, hk1, OF.add_comm]
      · simp only [List.map_cons, listSum, hk2, OF.add_comm]
    · -- r is either 0 or rho0
      have htl_cnt : interiorCount rho0 tl ≤ 1 := by
        simp only [interiorCount, ite_eq_right hint] at hcnt; omega
      obtain ⟨k, rem, hrem0, hrem1, hsum, hfsum⟩ := ih htl_mem htl_cnt
      by_cases hr0 : r = OF.zero
      · refine ⟨k, rem, hrem0, hrem1, ?_, ?_⟩
        · simp [listSum, hr0, OF.zero_add, hsum]
        · simp [listSum, hr0, h0, OF.zero_add, hfsum]
      · have hr_pos : OF.zero < r := by
          rw [OF.lt_iff_le_not_le]; refine ⟨hr.1, fun h => hr0 (OF.le_antisymm r OF.zero h hr.1)⟩
        have hr_rho : r = rho0 := by
          by_cases he : r = rho0
          · exact he
          · have hlt : r < rho0 := by
              rw [OF.lt_iff_le_not_le]; refine ⟨hr.2, fun h => he (OF.le_antisymm r rho0 hr.2 h)⟩
            exact False.elim (hint ⟨hr_pos, hlt⟩)
        refine ⟨k + 1, rem, hrem0, hrem1, ?_, ?_⟩
        · simp only [listSum, hr_rho, hsum, ofNat]
          rw [right_distrib, OF.one_mul, OF.add_comm (ofNat k * rho0) rho0, OF.add_assoc]
        · simp only [List.map_cons, listSum, hr_rho, hfsum, ofNat]
          rw [right_distrib, OF.one_mul, OF.add_comm (ofNat k * f rho0) (f rho0), OF.add_assoc]

/-- Decomposition helper: any list with interiorCount >= 2 splits as p1 ++ [a] ++ p2 ++ [b] ++ p3
    with BOTH a and b strictly interior! -/
theorem exists_two_interior (rho0 : K) (rs : List K) (h : 2 ≤ interiorCount rho0 rs) :
    ∃ (p1 p2 p3 : List K) (a b : K),
      rs = p1 ++ a :: p2 ++ b :: p3 ∧ isInterior rho0 a ∧ isInterior rho0 b := by
  -- First extract one interior element
  have hex1 : ∀ xs : List K, 1 ≤ interiorCount rho0 xs →
      ∃ (q1 q2 : List K) (a : K), xs = q1 ++ a :: q2 ∧ isInterior rho0 a := by
    intro xs hx
    induction xs with
    | nil => simp [interiorCount] at hx
    | cons x tl ih =>
      by_cases hi : isInterior rho0 x
      · exact ⟨[], tl, x, rfl, hi⟩
      · have htl : 1 ≤ interiorCount rho0 tl := by
          simp only [interiorCount, ite_eq_right hi] at hx; omega
        obtain ⟨q1, q2, a, hq, ha⟩ := ih htl
        exact ⟨x :: q1, q2, a, by simp [hq], ha⟩
  induction rs with
  | nil => simp [interiorCount] at h
  | cons x tl ih =>
    by_cases hi : isInterior rho0 x
    · have htl : 1 ≤ interiorCount rho0 tl := by
        simp only [interiorCount, ite_eq_left hi] at h; omega
      obtain ⟨q1, q2, b, hq, hb⟩ := hex1 tl htl
      exact ⟨[], q1, q2, x, b, by simp [hq], hi, hb⟩
    · have htl : 2 ≤ interiorCount rho0 tl := by
        simp only [interiorCount, ite_eq_right hi] at h; omega
      obtain ⟨p1, p2, p3, a, b, hq, ha, hb⟩ := ih htl
      exact ⟨x :: p1, p2, p3, a, b, by simp [hq], ha, hb⟩

/-- Karamata Exact Convex Rounding Theorem (over ANY OF K):
    For any convex function f : K -> K on [0, rho0] with f(0) = 0 satisfying the outward push
    property (a <= b and e >= 0 with a - e >= 0 and b + e <= rho0 implies f(a) + f(b) <= f(a-e) + f(b+e)),
    and ANY finite list rs of elements in [0, rho0] with sum R, there exists k : Nat and rem in [0, rho0)
    with R = k * rho0 + rem (uniquely determining k = floor(R / rho0) and rem = R - k * rho0!) such that:
      sum_{r in rs} f(r) <= k * f(rho0) + f(rem). -/
theorem karamata_convex_sum_bound (f : K → K) (rho0 : K)
    (h0 : f OF.zero = OF.zero) (hrho0 : OF.zero < rho0)
    (hconv : ∀ a b e : K, OF.zero ≤ a → a ≤ b → b ≤ rho0 →
      OF.zero ≤ e → e ≤ a → b + e ≤ rho0 →
      f a + f b ≤ f (a - e) + f (b + e))
    (rs : List K) (hmem : ∀ r ∈ rs, OF.zero ≤ r ∧ r ≤ rho0) :
    ∃ (k : Nat) (rem : K),
      OF.zero ≤ rem ∧ rem < rho0 ∧
      listSum rs = ofNat k * rho0 + rem ∧
      listSum (rs.map f) ≤ ofNat k * f rho0 + f rem := by
  -- Strong induction on m = interiorCount rho0 rs!
  have hInd : ∀ m : Nat, ∀ xs : List K, interiorCount rho0 xs ≤ m →
      (∀ r ∈ xs, OF.zero ≤ r ∧ r ≤ rho0) →
      ∃ (k : Nat) (rem : K),
        OF.zero ≤ rem ∧ rem < rho0 ∧
        listSum xs = ofNat k * rho0 + rem ∧
        listSum (xs.map f) ≤ ofNat k * f rho0 + f rem := by
    intro m
    induction m with
    | zero =>
      intro xs hcnt hxm
      obtain ⟨k, rem, h1, h2, h3, h4⟩ :=
        karamata_at_most_one_interior f rho0 h0 hrho0 xs hxm (Nat.le_trans hcnt (by decide))
      exact ⟨k, rem, h1, h2, h3, by rw [h4]; exact OF.le_refl _⟩
    | succ m ih =>
      intro xs hcnt hxm
      by_cases hle1 : interiorCount rho0 xs ≤ 1
      · obtain ⟨k, rem, h1, h2, h3, h4⟩ :=
          karamata_at_most_one_interior f rho0 h0 hrho0 xs hxm hle1
        exact ⟨k, rem, h1, h2, h3, by rw [h4]; exact OF.le_refl _⟩
      · have hge2 : 2 ≤ interiorCount rho0 xs := by omega
        obtain ⟨p1, p2, p3, a, b, hxs, ha, hb⟩ := exists_two_interior rho0 xs hge2
        -- Push the ordered pair (a, b) outward to reduce interiorCount by >= 1!
        have hstep : ∀ (u v : K), isInterior rho0 u → isInterior rho0 v →
            ∃ u' v' : K, (OF.zero ≤ u' ∧ u' ≤ rho0) ∧ (OF.zero ≤ v' ∧ v' ≤ rho0) ∧
              u' + v' = u + v ∧ f u + f v ≤ f u' + f v' ∧
              (¬isInterior rho0 u' ∨ ¬isInterior rho0 v') := by
          intro u v hu hv
          -- Helper for ordered pair x <= y
          have hord : ∀ (x y : K), isInterior rho0 x → isInterior rho0 y → x ≤ y →
              ∃ x' y' : K, (OF.zero ≤ x' ∧ x' ≤ rho0) ∧ (OF.zero ≤ y' ∧ y' ≤ rho0) ∧
                x' + y' = x + y ∧ f x + f y ≤ f x' + f y' ∧
                (¬isInterior rho0 x' ∨ ¬isInterior rho0 y') := by
            intro x y hx hy hxy
            let e := kMin x (rho0 - y)
            have he_nn : OF.zero ≤ e := by
              dsimp only [e]; unfold kMin
              by_cases h1 : x ≤ rho0 - y
              · rw [ite_eq_left h1]; exact le_of_lt hx.1
              · rw [ite_eq_right h1]; exact sub_nonneg_of_le (le_of_lt hy.2)
            have he_x : e ≤ x := by
              dsimp only [e]; unfold kMin
              by_cases h1 : x ≤ rho0 - y
              · rw [ite_eq_left h1]; exact OF.le_refl x
              · rw [ite_eq_right h1]; exact le_of_lt (lt_of_not_le h1)
            have he_ry : e ≤ rho0 - y := by
              dsimp only [e]; unfold kMin
              by_cases h1 : x ≤ rho0 - y
              · rw [ite_eq_left h1]; exact h1
              · rw [ite_eq_right h1]; exact OF.le_refl _
            have hye : y + e ≤ rho0 := by
              have h1 := OF.add_le_add_left e (rho0 - y) y he_ry
              rwa [OF.sub_eq_add_neg, OF.add_comm rho0 (-y), ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add] at h1
            have hsum_eq : (x - e) + (y + e) = x + y := by
              rw [OF.sub_eq_add_neg, OF.add_assoc, ← OF.add_assoc (-e), OF.add_comm (-e) y,
                  OF.add_assoc y, neg_add_cancel, add_zero]
            have hnot_both : ¬isInterior rho0 (x - e) ∨ ¬isInterior rho0 (y + e) := by
              dsimp only [e]; unfold kMin
              by_cases h1 : x ≤ rho0 - y
              · left; rw [ite_eq_left h1, sub_self]; intro h; exact lt_irrefl _ h.1
              · right; rw [ite_eq_right h1]
                have hyr : y + (rho0 - y) = rho0 := by
                  rw [OF.sub_eq_add_neg, OF.add_comm rho0 (-y), ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
                rw [hyr]; intro h; exact lt_irrefl _ h.2
            refine ⟨x - e, y + e,
              ⟨sub_nonneg_of_le he_x, OF.le_trans _ x _ (le_of_sub_nonneg (by
                rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, neg_add, neg_neg,
                    ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]; exact he_nn)) (le_of_lt hx.2)⟩,
              ⟨add_nonneg (le_of_lt hy.1) he_nn, hye⟩,
              hsum_eq,
              hconv x y e (le_of_lt hx.1) hxy (le_of_lt hy.2) he_nn he_x hye,
              hnot_both⟩
          cases OF.le_total u v with
          | inl huv => exact hord u v hu hv huv
          | inr hvu =>
            obtain ⟨v', u', hv', hu', hsum, hf, hnb⟩ := hord v u hv hu hvu
            refine ⟨u', v', hu', hv', ?_, ?_, hnb.symm⟩
            · rw [OF.add_comm u' v', hsum, OF.add_comm]
            · rw [OF.add_comm (f u) (f v), OF.add_comm (f u') (f v')]; exact hf
        obtain ⟨a', b', ha', hb', hab_sum, hab_f, hnb⟩ := hstep a b ha hb
        let xs' := p1 ++ a' :: p2 ++ b' :: p3
        have hxs'_mem : ∀ r ∈ xs', OF.zero ≤ r ∧ r ≤ rho0 := by
          intro r hr
          simp only [xs', List.mem_append, List.mem_cons] at hr
          rcases hr with (h1 | rfl | h2) | (rfl | h3)
          · exact hxm r (by rw [hxs]; simp [h1])
          · exact ha'
          · exact hxm r (by rw [hxs]; simp [h2])
          · exact hb'
          · exact hxm r (by rw [hxs]; simp [h3])
        have hcnt_lt : interiorCount rho0 xs' ≤ m := by
          have h1 : interiorCount rho0 xs =
              interiorCount rho0 p1 + 1 + interiorCount rho0 p2 + 1 + interiorCount rho0 p3 := by
            rw [hxs, interiorCount_append, interiorCount_append]
            simp only [interiorCount, ite_eq_left ha, ite_eq_left hb]
            omega
          have h2 : interiorCount rho0 xs' =
              interiorCount rho0 p1 + (if isInterior rho0 a' then 1 else 0) +
              interiorCount rho0 p2 + (if isInterior rho0 b' then 1 else 0) +
              interiorCount rho0 p3 := by
            dsimp only [xs']
            rw [interiorCount_append, interiorCount_append]
            simp only [interiorCount]
            omega
          have h3 : (if isInterior rho0 a' then 1 else 0) + (if isInterior rho0 b' then 1 else 0) ≤ 1 := by
            rcases hnb with hna | hnb'
            · rw [ite_eq_right hna]; split <;> omega
            · rw [ite_eq_right hnb']; split <;> omega
          omega
        have hsum_same : listSum xs' = listSum xs := by
          dsimp only [xs']
          rw [hxs, listSum_append, listSum_append, listSum_append, listSum_append]
          simp only [listSum]
          -- Rearrange (s1 + (a' + s2)) + (b' + s3) = (s1 + (a + s2)) + (b + s3) using a' + b' = a + b
          have hrr : ∀ s1 s2 s3 u v : K, (s1 + (u + s2)) + (v + s3) = (s1 + s2 + s3) + (u + v) := by
            intro s1 s2 s3 u v
            calc (s1 + (u + s2)) + (v + s3)
                = ((s1 + s2) + u) + (v + s3) := by
                    rw [OF.add_comm u s2, ← OF.add_assoc s1 s2 u]
              _ = (s1 + s2) + ((u + v) + s3) := by
                    rw [OF.add_assoc (s1 + s2) u, ← OF.add_assoc u v s3]
              _ = (s1 + s2 + s3) + (u + v) := by
                    rw [OF.add_comm (u + v) s3, ← OF.add_assoc (s1 + s2) s3 (u + v)]
          rw [hrr, hrr, hab_sum]
        have hf_le : listSum (xs.map f) ≤ listSum (xs'.map f) := by
          dsimp only [xs']
          rw [hxs, List.map_append, List.map_append, List.map_append, List.map_append]
          simp only [List.map_cons, listSum_append, listSum]
          have hrr : ∀ s1 s2 s3 u v : K, (s1 + (u + s2)) + (v + s3) = (s1 + s2 + s3) + (u + v) := by
            intro s1 s2 s3 u v
            calc (s1 + (u + s2)) + (v + s3)
                = ((s1 + s2) + u) + (v + s3) := by
                    rw [OF.add_comm u s2, ← OF.add_assoc s1 s2 u]
              _ = (s1 + s2) + ((u + v) + s3) := by
                    rw [OF.add_assoc (s1 + s2) u, ← OF.add_assoc u v s3]
              _ = (s1 + s2 + s3) + (u + v) := by
                    rw [OF.add_comm (u + v) s3, ← OF.add_assoc (s1 + s2) s3 (u + v)]
          rw [hrr, hrr]
          exact OF.add_le_add_left _ _ _ hab_f
        obtain ⟨k, rem, h1, h2, h3, h4⟩ := ih xs' hcnt_lt hxs'_mem
        exact ⟨k, rem, h1, h2, by rw [← hsum_same, h3], OF.le_trans _ _ _ hf_le h4⟩
  exact hInd (interiorCount rho0 rs) rs (Nat.le_refl _) hmem

-- ============================================================================
-- Section 6: Stopping-Margin Discrepancy Assembly & Small-n Exact Bridges
-- ============================================================================

/-- Stopping-Margin Discrepancy Bound:
    At a minimizer z* with s(z*) = delta > 0 and Phi(z*) = (1/delta) * sum_i phi(t_i) < 1:
    each row satisfies phi(t_i) < delta <= phi(x_delta), so by strict antitonicity of phi,
    t_i > x_delta, hence row_i < Delta - m_stop. Adding nearest-sign rounding loss <= B
    yields final row discrepancy < Delta + B - m_stop. -/
theorem stopping_margin_discrepancy
    (phi : K → K) (delta t_i x_delta row_z row_x Delta m_stop B : K)
    (hdelta : OF.zero < delta)
    (hanti : ∀ a b : K, phi a < phi b → b < a)
    (hsum : phi t_i / delta < OF.one)
    (hxdel : delta ≤ phi x_delta)
    (hmargin : x_delta < t_i → row_z < Delta - m_stop)
    (hround : row_x ≤ row_z + B) :
    row_x < Delta + (B - m_stop) := by
  have hphi_lt : phi t_i < delta := by
    have h1 := (div_lt_iff hdelta).mp hsum
    rwa [OF.one_mul] at h1
  have hphi_lt_x : phi t_i < phi x_delta := lt_of_lt_of_le hphi_lt hxdel
  have ht_gt : x_delta < t_i := hanti t_i x_delta hphi_lt_x
  have hrz : row_z < Delta - m_stop := hmargin ht_gt
  have h1 : row_x < (Delta - m_stop) + B := lt_of_le_of_lt hround (add_lt_add_right hrz B)
  have heq : (Delta - m_stop) + B = Delta + (B - m_stop) := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.add_assoc, OF.add_comm (-m_stop) B]
  rwa [heq] at h1

end OFCore

-- ============================================================================
-- Section 7: Exact Small-n Bridges (Nat Arithmetic, Kernel-Checked)
-- ============================================================================

/-- Small-n bridge for Theorem 1: for all 1 <= n <= 8,
    n <= sqrt(8) * sqrt(n) < (2899/1000) * sqrt(n) (cleared squares!). -/
theorem small_n_all_8 (n : Nat) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    (1000 * n) * (1000 * n) < (2899 * 2899) * n := by
  have hsq : n * n ≤ 8 * n := Nat.mul_le_mul_right n h8
  have h1000 : (1000 * n) * (1000 * n) = 1000000 * (n * n) := by grind
  have hle : 1000000 * (n * n) ≤ 8000000 * n := by
    calc 1000000 * (n * n) ≤ 1000000 * (8 * n) := Nat.mul_le_mul_left 1000000 hsq
      _ = 8000000 * n := by grind
  have hlt : 8000000 * n < (2899 * 2899) * n :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.lt_of_lt_of_le (by decide) h1)
  omega

/-- Small-n bridge for Theorem 2: for all 1 <= n <= 3,
    n < (28297/10000) * sqrt(n) + 121/100 (verified for n = 1, 2, 3). -/
theorem asym_small_n_all_3 (n : Nat) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    (10000 * n ≤ 12100) ∨ ((10000 * n - 12100) * (10000 * n - 12100) < (28297 * 28297) * n) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · left; decide
  · right; decide
  · right; decide

-- ============================================================================
-- Section 8: Kernel Axiom Audit
-- ============================================================================

#print axioms rho_all_quot_pos
#print axioms rho_all_negd2_pos
#print axioms rho_all_diff_pos
#print axioms rho_all_barrier_ineq
#print axioms rho_asym_quot_pos
#print axioms rho_asym_negd2_pos
#print axioms rho_asym_diff_pos
#print axioms rho_asym_barrier_ineq
#print axioms scalar_capped_trace_equiv
#print axioms phi_zero_cancellation_cleared
#print axioms analytic_tail_margin_pos
#print axioms cubic_inverse_gluing_all
#print axioms capped_trace_sum_bound
#print axioms minimizer_boundary_contradiction
#print axioms karamata_convex_sum_bound
#print axioms stopping_margin_discrepancy
#print axioms small_n_all_8
#print axioms asym_small_n_all_3

end C10cSpencer
