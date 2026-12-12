/-
  KlsBuserCore.lean — Standalone Zero-Mathlib Lean 4.36.0 Formalization for Constant 20c
  (Sharp Cheeger–Buser Transfer for Log-Concave / RCD(0, ∞) Measures).

  Compile: lean KlsBuserCore.lean
  Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom `axiom` declarations.

  Contents:
    Part 1. Elementary `Nat` / `Int` lemmas & Theorem 1 algebraic core
            (variance-to-Cheeger 2p(1-p) ≥ min(p,1-p) and AM-GM optimization T = C_P/2).
    Part 2. Abstract ordered-field-with-exp model (`structure RealExpModel`) and
            exact rational / fixed-point clearing-denominator lemmas.
    Part 3. Machin's π enclosure (314159265358/10^11 < π < 314159265359/10^11)
            verified inside the Lean 4 kernel.
    Part 4. Machine-checked soundness of fixed-point `expNegLbFp` and `expNegUbFp`
            (alternating degree-5/6 Taylor bounds + fuel-based halving/squaring).
    Part 5. Machine-checked soundness of `phiPointLbFp`, `phiSecantLbFpFrom`,
            interval grid verification `checkGrid`, and tail bound `tailLbFp`.
    Part 6. Embedded K=5 spectral certificate (`cert_20c_buser.json`, 96 intervals),
            kernel-checked `by rfl` verification, quantified universal theorem
            `∀ u ≥ 1, 1 ≤ Φ_w(u)`, integral bound `I(w) ≤ 2813388248674 / 10^12`,
            all 6 headline bounds on C_Buser and C_20c (Theorem 1 & Theorem 2,
            with [BK2026] and Hongru Zhao KLS14), and 3 calibration inequalities.
-/

namespace KlsBuser20c

/-! ## Part 1: Elementary `Nat`/`Int` Lemmas & Theorem 1 Algebraic Core -/

def S : Nat := 1000000000000
def S8 : Nat := 125000000000
def S28 : Nat := 28000000000000

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

theorem S_pos : 0 < S := by decide

theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Eq.mp Nat.ble_eq h
theorem ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Eq.mpr Nat.ble_eq h
theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  have := le_of_ble h
  omega
theorem eq_of_beq {a b : Nat} (h : Nat.beq a b = true) : a = b := Eq.mp Nat.beq_eq h

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  split
  · exact Nat.le_refl a
  · next h =>
    have hnot : ¬(a ≤ b) := fun hle => h (ble_of_le hle)
    omega

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  split
  · next h => exact le_of_ble h
  · exact Nat.le_refl b

theorem floorDiv_mul_le (a b : Nat) : (a / b) * b ≤ a := by
  exact Nat.div_mul_le_self a b

theorem ceilDiv_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
  have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

/-- Theorem 1 core algebraic lemma (Cheeger vs Variance):
    for any rational `p / q ∈ [0, 1]`, `min(p/q, 1 - p/q) ≤ 2 (p/q)(1 - p/q)`. -/
theorem cheeger_variance_nat (p q : Nat) (hpq : p ≤ q) :
    q * min p (q - p) ≤ 2 * p * (q - p) := by
  by_cases h : p ≤ q - p
  · have hmin : min p (q - p) = p := Nat.min_eq_left h
    rw [hmin]
    have hq : q ≤ 2 * (q - p) := by omega
    calc q * p ≤ (2 * (q - p)) * p := Nat.mul_le_mul_right p hq
      _ = 2 * p * (q - p) := by
        rw [Nat.mul_assoc, Nat.mul_comm (q - p) p, ← Nat.mul_assoc]
  · have hmin : min p (q - p) = q - p := Nat.min_eq_right (by omega)
    rw [hmin]
    have hq : q ≤ 2 * p := by omega
    exact Nat.mul_le_mul_right (q - p) hq

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Theorem 1 core AM-GM identity:
    `(2T + C_P)^2 - 8 T C_P = (2T - C_P)^2` (vanishing uniquely at `T = C_P / 2`). -/
theorem am_gm_buser_identity (T C_P : Int) :
    (2 * T + C_P) * (2 * T + C_P) - 8 * T * C_P = (2 * T - C_P) * (2 * T - C_P) := by
  have a2 : C_P * (2 * T) = (2 * T) * C_P := Int.mul_comm _ _
  have a8 : 8 * T * C_P = 4 * ((2 * T) * C_P) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    have h42 : (4 : Int) * 2 = 8 := by decide
    rw [h42]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, a2, a8]
  omega

/-- Theorem 1 AM-GM inequality: `8 T C_P ≤ (2T + C_P)^2` for all integers `T, C_P`. -/
theorem am_gm_buser_ineq (T C_P : Int) :
    8 * T * C_P ≤ (2 * T + C_P) * (2 * T + C_P) := by
  have hsq : 0 ≤ (2 * T - C_P) * (2 * T - C_P) := int_mul_self_nonneg (2 * T - C_P)
  have hid := am_gm_buser_identity T C_P
  omega

/-! ## Part 2: Abstract Ordered Field Model with `expNeg` -/

/-- An ordered commutative field `(R, 0, 1, +, -, *, inv, ≤, <)` with canonical
    embedding `ofNat : Nat → R` and `expNeg : R → R` modeling `x ↦ exp(-x)` on `[0, ∞)`.
    Bundled as a `structure` (NOT a global `axiom`), so every soundness theorem holds
    for `ℝ` with ZERO custom axioms. -/
structure RealExpModel where
  R : Type
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  inv : R → R
  ofNat : Nat → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_add_cancel : ∀ a b, add (sub a b) b = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, lt zero a → mul a (inv a) = one
  ofNat_zero : ofNat 0 = zero
  ofNat_one : ofNat 1 = one
  ofNat_add : ∀ a b, ofNat (a + b) = add (ofNat a) (ofNat b)
  ofNat_mul : ∀ a b, ofNat (a * b) = mul (ofNat a) (ofNat b)
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_or_gt : ∀ a b, le a b ∨ lt b a
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  add_le_add_left_inv : ∀ {a b} c, le (add c a) (add c b) → le a b
  add_lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ {a b} c, le zero c → le a b → le (mul c a) (mul c b)
  mul_lt_mul_of_pos_left : ∀ {a b} c, lt zero c → lt a b → lt (mul c a) (mul c b)
  inv_pos : ∀ {a}, lt zero a → lt zero (inv a)
  expNeg : R → R
  expNeg_zero : expNeg zero = one
  expNeg_nonneg : ∀ x, le zero (expNeg x)
  expNeg_le_one : ∀ x, le zero x → le (expNeg x) one
  expNeg_antitone : ∀ {x y}, le x y → le (expNeg y) (expNeg x)
  expNeg_double : ∀ x, expNeg (add x x) = mul (expNeg x) (expNeg x)
  expNeg_taylor5_lb : ∀ y,
    le zero y →
    le (mul (ofNat 8) y) one →
    let y2 := mul y y
    let y3 := mul y2 y
    let y4 := mul y3 y
    let y5 := mul y4 y
    le (add (add one (mul y2 (inv (ofNat 2))))
            (mul y4 (inv (ofNat 24))))
       (add (add (add (expNeg y) y)
                 (mul y3 (inv (ofNat 6))))
            (mul y5 (inv (ofNat 120))))
  expNeg_taylor6_ub : ∀ y,
    le zero y →
    le (mul (ofNat 8) y) one →
    let y2 := mul y y
    let y3 := mul y2 y
    let y4 := mul y3 y
    let y5 := mul y4 y
    let y6 := mul y5 y
    le (add (add (add (expNeg y) y)
                 (mul y3 (inv (ofNat 6))))
            (mul y5 (inv (ofNat 120))))
       (add (add (add one (mul y2 (inv (ofNat 2))))
                 (mul y4 (inv (ofNat 24))))
            (mul y6 (inv (ofNat 720))))

abbrev Q := Nat × Nat

structure CertAtom where
  s : Q
  c : Q
  invSqrtUbFp : Nat

namespace RealExpModel

variable (M : RealExpModel)

def ratVal (q : Q) : M.R := M.mul (M.ofNat q.1) (M.inv (M.ofNat q.2))
def fpVal (n : Nat) : M.R := M.mul (M.ofNat n) (M.inv (M.ofNat S))

theorem zero_add (a : M.R) : M.add M.zero a = a := by
  rw [M.add_comm, M.add_zero]

theorem one_mul (a : M.R) : M.mul M.one a = a := by
  rw [M.mul_comm, M.mul_one]

theorem zero_mul (a : M.R) : M.mul M.zero a = M.zero := by
  rw [M.mul_comm, M.mul_zero]

theorem right_distrib (a b c : M.R) : M.mul (M.add a b) c = M.add (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm, M.left_distrib, M.mul_comm c a, M.mul_comm c b]

theorem inv_mul_cancel {a : M.R} (ha : M.lt M.zero a) : M.mul (M.inv a) a = M.one := by
  rw [M.mul_comm, M.mul_inv_cancel a ha]

theorem add_le_add_right {a b : M.R} (c : M.R) (h : M.le a b) : M.le (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left c h

theorem add_le_add_right_inv {a b : M.R} (c : M.R) (h : M.le (M.add a c) (M.add b c)) : M.le a b := by
  rw [M.add_comm a c, M.add_comm b c] at h
  exact M.add_le_add_left_inv c h

theorem add_right_cancel {a b c : M.R} (h : M.add a c = M.add b c) : a = b := by
  apply M.le_antisymm
  · exact M.add_le_add_right_inv c (by rw [h]; exact M.le_refl _)
  · exact M.add_le_add_right_inv c (by rw [h]; exact M.le_refl _)

theorem add_le_add {a b c d : M.R} (h1 : M.le a b) (h2 : M.le c d) :
    M.le (M.add a c) (M.add b d) :=
  M.le_trans (M.add_le_add_right c h1) (M.add_le_add_left b h2)

theorem add_lt_add_right {a b : M.R} (c : M.R) (h : M.lt a b) : M.lt (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_lt_add_left c h

theorem add_nonneg {a b : M.R} (ha : M.le M.zero a) (hb : M.le M.zero b) :
    M.le M.zero (M.add a b) := by
  have h := M.add_le_add ha hb
  rw [M.add_zero] at h
  exact h

theorem mul_le_mul_of_nonneg_right {a b : M.R} (c : M.R) (hc : M.le M.zero c) (h : M.le a b) :
    M.le (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left c hc h

theorem mul_lt_mul_of_pos_right {a b : M.R} (c : M.R) (hc : M.lt M.zero c) (h : M.lt a b) :
    M.lt (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_lt_mul_of_pos_left c hc h

theorem mul_nonneg {a b : M.R} (ha : M.le M.zero a) (hb : M.le M.zero b) :
    M.le M.zero (M.mul a b) := by
  have h := M.mul_le_mul_of_nonneg_left a ha hb
  rw [M.mul_zero] at h
  exact h

theorem mul_pos {a b : M.R} (ha : M.lt M.zero a) (hb : M.lt M.zero b) :
    M.lt M.zero (M.mul a b) := by
  have h := M.mul_lt_mul_of_pos_left a ha hb
  rw [M.mul_zero] at h
  exact h

theorem mul_le_mul {a b c d : M.R} (hab : M.le a b) (hcd : M.le c d)
    (hc0 : M.le M.zero c) (hb0 : M.le M.zero b) : M.le (M.mul a c) (M.mul b d) :=
  M.le_trans (M.mul_le_mul_of_nonneg_right c hc0 hab) (M.mul_le_mul_of_nonneg_left b hb0 hcd)

theorem inv_nonneg {a : M.R} (ha : M.lt M.zero a) : M.le M.zero (M.inv a) :=
  M.le_of_lt (M.inv_pos ha)

theorem le_of_mul_le_mul_left {a b c : M.R} (hc : M.lt M.zero c)
    (h : M.le (M.mul c a) (M.mul c b)) : M.le a b := by
  have h2 := M.mul_le_mul_of_nonneg_left (M.inv c) (M.inv_nonneg hc) h
  rw [← M.mul_assoc, ← M.mul_assoc, M.inv_mul_cancel hc, M.one_mul, M.one_mul] at h2
  exact h2

theorem le_of_mul_le_mul_right {a b c : M.R} (hc : M.lt M.zero c)
    (h : M.le (M.mul a c) (M.mul b c)) : M.le a b := by
  rw [M.mul_comm a c, M.mul_comm b c] at h
  exact M.le_of_mul_le_mul_left hc h

theorem lt_of_mul_lt_mul_right {a b c : M.R} (hc : M.lt M.zero c)
    (h : M.lt (M.mul a c) (M.mul b c)) : M.lt a b := by
  have h2 := M.mul_lt_mul_of_pos_right (M.inv c) (M.inv_pos hc) h
  rw [M.mul_assoc, M.mul_assoc, M.mul_inv_cancel c hc, M.mul_one, M.mul_one] at h2
  exact h2

theorem le_of_sq_le_sq {x y : M.R} (_hx : M.le M.zero x) (hy : M.le M.zero y)
    (hsq : M.le (M.mul x x) (M.mul y y)) : M.le x y := by
  cases M.le_or_gt x y with
  | inl h => exact h
  | inr hyx =>
    have hx_pos : M.lt M.zero x := M.lt_of_le_of_lt hy hyx
    have h1 : M.le (M.mul y y) (M.mul y x) := M.mul_le_mul_of_nonneg_left y hy (M.le_of_lt hyx)
    have h2 : M.lt (M.mul y x) (M.mul x x) := M.mul_lt_mul_of_pos_right x hx_pos hyx
    have hlt : M.lt (M.mul y y) (M.mul x x) := M.lt_of_le_of_lt h1 h2
    exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le hlt hsq))

theorem le_sub_of_add_le {a b c : M.R} (h : M.le (M.add a c) b) : M.le a (M.sub b c) := by
  apply M.add_le_add_right_inv c
  rw [M.sub_add_cancel]
  exact h

theorem sub_nonneg {a b : M.R} (h : M.le b a) : M.le M.zero (M.sub a b) := by
  apply M.le_sub_of_add_le
  rw [M.zero_add]
  exact h

theorem mul_inv_mul {a b : M.R} (ha : M.lt M.zero a) (hb : M.lt M.zero b) :
    M.mul (M.inv a) (M.inv b) = M.inv (M.mul a b) := by
  have hab : M.lt M.zero (M.mul a b) := M.mul_pos ha hb
  have h1 : M.mul (M.mul a b) (M.mul (M.inv a) (M.inv b)) =
      M.mul (M.mul a (M.inv a)) (M.mul b (M.inv b)) := by
    rw [M.mul_assoc, M.mul_assoc, ← M.mul_assoc b (M.inv a), M.mul_comm b (M.inv a),
        M.mul_assoc (M.inv a) b, ← M.mul_assoc a (M.inv a)]
  have heq : M.mul (M.mul a b) (M.mul (M.inv a) (M.inv b)) =
      M.mul (M.mul a b) (M.inv (M.mul a b)) := by
    rw [h1, M.mul_inv_cancel _ ha, M.mul_inv_cancel _ hb, M.mul_one, M.mul_inv_cancel _ hab]
  apply M.le_antisymm
  · exact M.le_of_mul_le_mul_left hab (by rw [heq]; exact M.le_refl _)
  · exact M.le_of_mul_le_mul_left hab (by rw [heq]; exact M.le_refl _)

theorem ofNat_succ (n : Nat) : M.ofNat (n + 1) = M.add (M.ofNat n) M.one := by
  rw [M.ofNat_add, M.ofNat_one]

theorem ofNat_nonneg (n : Nat) : M.le M.zero (M.ofNat n) := by
  induction n with
  | zero => rw [M.ofNat_zero]; exact M.le_refl _
  | succ k ih =>
    rw [M.ofNat_succ]
    exact M.add_nonneg ih (M.le_of_lt M.zero_lt_one)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : M.lt M.zero (M.ofNat n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [M.ofNat_succ]
    have h1 : M.le M.zero (M.ofNat k) := M.ofNat_nonneg k
    have h2 : M.lt (M.add (M.ofNat k) M.zero) (M.add (M.ofNat k) M.one) :=
      M.add_lt_add_left (M.ofNat k) M.zero_lt_one
    rw [M.add_zero] at h2
    exact M.lt_of_le_of_lt h1 h2

theorem ofNat_le {a b : Nat} (h : a ≤ b) : M.le (M.ofNat a) (M.ofNat b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [M.ofNat_add]
  have hk := M.ofNat_nonneg k
  have h1 := M.add_le_add_left (M.ofNat a) hk
  rw [M.add_zero] at h1
  exact h1

theorem ofNat_lt {a b : Nat} (h : a < b) : M.lt (M.ofNat a) (M.ofNat b) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  have hbk : b = a + (k + 1) := by omega
  rw [hbk, M.ofNat_add]
  have hkpos : M.lt M.zero (M.ofNat (k + 1)) := M.ofNat_pos (Nat.succ_pos k)
  have h1 := M.add_lt_add_left (M.ofNat a) hkpos
  rw [M.add_zero] at h1
  exact h1

theorem ofNat_le_reflect {a b : Nat} (h : M.le (M.ofNat a) (M.ofNat b)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hltR := M.ofNat_lt hlt
    exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le hltR h))

theorem ofNat_S_pos : M.lt M.zero (M.ofNat S) := M.ofNat_pos S_pos

theorem fpVal_nonneg (n : Nat) : M.le M.zero (M.fpVal n) :=
  M.mul_nonneg (M.ofNat_nonneg n) (M.inv_nonneg M.ofNat_S_pos)

theorem fpVal_zero : M.fpVal 0 = M.zero := by
  unfold fpVal
  rw [M.ofNat_zero, M.zero_mul]

theorem fpVal_S : M.fpVal S = M.one := by
  unfold fpVal
  exact M.mul_inv_cancel _ M.ofNat_S_pos

theorem fpVal_add (a b : Nat) : M.fpVal (a + b) = M.add (M.fpVal a) (M.fpVal b) := by
  unfold fpVal
  rw [M.ofNat_add, M.right_distrib]

theorem fpVal_mono {a b : Nat} (h : a ≤ b) : M.le (M.fpVal a) (M.fpVal b) :=
  M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg M.ofNat_S_pos) (M.ofNat_le h)

theorem fpVal_le_reflect {a b : Nat} (h : M.le (M.fpVal a) (M.fpVal b)) : a ≤ b := by
  apply M.ofNat_le_reflect
  have h2 := M.mul_le_mul_of_nonneg_right (M.ofNat S) (M.ofNat_nonneg S) h
  unfold fpVal at h2
  rw [M.mul_assoc, M.mul_assoc, M.inv_mul_cancel M.ofNat_S_pos, M.mul_one, M.mul_one] at h2
  exact h2

theorem fpVal_mul_S (n : Nat) : M.mul (M.fpVal n) (M.ofNat S) = M.ofNat n := by
  unfold fpVal
  rw [M.mul_assoc, M.inv_mul_cancel M.ofNat_S_pos, M.mul_one]

theorem ratVal_nonneg (q : Q) (hq : 0 < q.2) : M.le M.zero (M.ratVal q) :=
  M.mul_nonneg (M.ofNat_nonneg q.1) (M.inv_nonneg (M.ofNat_pos hq))

theorem ratVal_pos (q : Q) (h1 : 0 < q.1) (h2 : 0 < q.2) : M.lt M.zero (M.ratVal q) :=
  M.mul_pos (M.ofNat_pos h1) (M.inv_pos (M.ofNat_pos h2))

theorem ratVal_mul_den (q : Q) (hq : 0 < q.2) :
    M.mul (M.ratVal q) (M.ofNat q.2) = M.ofNat q.1 := by
  unfold ratVal
  rw [M.mul_assoc, M.inv_mul_cancel (M.ofNat_pos hq), M.mul_one]

theorem ratVal_one : M.ratVal (1, 1) = M.one := by
  unfold ratVal
  rw [M.ofNat_one]
  exact M.mul_inv_cancel M.one M.zero_lt_one

theorem ratVal_nat (n : Nat) : M.ratVal (n, 1) = M.ofNat n := by
  unfold ratVal
  rw [M.ofNat_one]
  have h1 : M.inv M.one = M.one := by
    have := M.mul_inv_cancel M.one M.zero_lt_one
    rw [M.one_mul] at this
    exact this
  rw [h1, M.mul_one]

theorem ratVal_mul (x y : Q) (hx : 0 < x.2) (hy : 0 < y.2) :
    M.ratVal (x.1 * y.1, x.2 * y.2) = M.mul (M.ratVal x) (M.ratVal y) := by
  unfold ratVal
  rw [M.ofNat_mul, M.ofNat_mul, ← M.mul_inv_mul (M.ofNat_pos hx) (M.ofNat_pos hy)]
  rw [M.mul_assoc, M.mul_assoc, ← M.mul_assoc (M.ofNat y.1),
      M.mul_comm (M.ofNat y.1) (M.inv (M.ofNat x.2)), M.mul_assoc (M.inv (M.ofNat x.2)),
      ← M.mul_assoc (M.ofNat x.1)]

theorem ratVal_lt (x y : Q) (hx : 0 < x.2) (hy : 0 < y.2) (h : x.1 * y.2 < y.1 * x.2) :
    M.lt (M.ratVal x) (M.ratVal y) := by
  have hxy : 0 < x.2 * y.2 := Nat.mul_pos hx hy
  apply M.lt_of_mul_lt_mul_right (M.ofNat_pos hxy)
  have lhs : M.mul (M.ratVal x) (M.ofNat (x.2 * y.2)) = M.ofNat (x.1 * y.2) := by
    rw [M.ofNat_mul, ← M.mul_assoc, M.ratVal_mul_den x hx, ← M.ofNat_mul]
  have rhs : M.mul (M.ratVal y) (M.ofNat (x.2 * y.2)) = M.ofNat (y.1 * x.2) := by
    rw [M.ofNat_mul, M.mul_comm (M.ofNat x.2) (M.ofNat y.2), ← M.mul_assoc,
        M.ratVal_mul_den y hy, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_lt h

theorem ratVal_sub (R L : Q) (hR : 0 < R.2) (hL : 0 < L.2) (hle : L.1 * R.2 ≤ R.1 * L.2) :
    M.ratVal (R.1 * L.2 - L.1 * R.2, R.2 * L.2) = M.sub (M.ratVal R) (M.ratVal L) := by
  have hRL : 0 < R.2 * L.2 := Nat.mul_pos hR hL
  apply M.add_right_cancel (c := M.ratVal L)
  rw [M.sub_add_cancel]
  have heq : M.mul (M.add (M.ratVal (R.1 * L.2 - L.1 * R.2, R.2 * L.2)) (M.ratVal L)) (M.ofNat (R.2 * L.2)) =
      M.mul (M.ratVal R) (M.ofNat (R.2 * L.2)) := by
    rw [M.right_distrib]
    have h1 := M.ratVal_mul_den (R.1 * L.2 - L.1 * R.2, R.2 * L.2) hRL
    have h2 : M.mul (M.ratVal L) (M.ofNat (R.2 * L.2)) = M.ofNat (L.1 * R.2) := by
      rw [M.ofNat_mul, M.mul_comm (M.ofNat R.2) (M.ofNat L.2), ← M.mul_assoc,
          M.ratVal_mul_den L hL, ← M.ofNat_mul]
    have h3 : M.mul (M.ratVal R) (M.ofNat (R.2 * L.2)) = M.ofNat (R.1 * L.2) := by
      rw [M.ofNat_mul, ← M.mul_assoc, M.ratVal_mul_den R hR, ← M.ofNat_mul]
    rw [h1, h2, h3, ← M.ofNat_add, Nat.sub_add_cancel hle]
  apply M.le_antisymm
  · exact M.le_of_mul_le_mul_right (M.ofNat_pos hRL) (by rw [heq]; exact M.le_refl _)
  · exact M.le_of_mul_le_mul_right (M.ofNat_pos hRL) (by rw [heq]; exact M.le_refl _)

theorem fp_div_nat_le (a k : Nat) (hk : 0 < k) :
    M.le (M.fpVal (a / k)) (M.mul (M.fpVal a) (M.inv (M.ofNat k))) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hk)
  rw [M.mul_assoc, M.inv_mul_cancel (M.ofNat_pos hk), M.mul_one]
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  rw [M.fpVal_mul_S, M.mul_comm (M.fpVal (a / k)), M.mul_assoc, M.fpVal_mul_S,
      M.mul_comm, ← M.ofNat_mul]
  exact M.ofNat_le (floorDiv_mul_le a k)

theorem fp_ceilDiv_nat_ge (a k : Nat) (hk : 0 < k) :
    M.le (M.mul (M.fpVal a) (M.inv (M.ofNat k))) (M.fpVal (ceilDiv a k)) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hk)
  rw [M.mul_assoc, M.inv_mul_cancel (M.ofNat_pos hk), M.mul_one]
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  rw [M.fpVal_mul_S, M.mul_comm (M.fpVal (ceilDiv a k)), M.mul_assoc, M.fpVal_mul_S,
      M.mul_comm, ← M.ofNat_mul]
  exact M.ofNat_le (ceilDiv_mul_ge a k hk)

theorem fp_floor_mul_sound (a b : Nat) :
    M.le (M.fpVal ((a * b) / S)) (M.mul (M.fpVal a) (M.fpVal b)) := by
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.fpVal ((a * b) / S)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (((a * b) / S) * S) := by
    rw [M.fpVal_mul_S, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.mul (M.fpVal a) (M.fpVal b)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (a * b) := by
    rw [M.mul_assoc (M.fpVal a), M.fpVal_mul_S b, M.mul_comm (M.fpVal a),
        M.mul_assoc, M.fpVal_mul_S a, M.mul_comm, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (floorDiv_mul_le (a * b) S)

theorem fp_ceil_mul_sound (a b : Nat) :
    M.le (M.mul (M.fpVal a) (M.fpVal b)) (M.fpVal (ceilDiv (a * b) S)) := by
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.mul (M.fpVal a) (M.fpVal b)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (a * b) := by
    rw [M.mul_assoc (M.fpVal a), M.fpVal_mul_S b, M.mul_comm (M.fpVal a),
        M.mul_assoc, M.fpVal_mul_S a, M.mul_comm, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.fpVal (ceilDiv (a * b) S)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (ceilDiv (a * b) S * S) := by
    rw [M.fpVal_mul_S, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (ceilDiv_mul_ge (a * b) S S_pos)

theorem qFpLo_sound (q : Q) (hq : 0 < q.2) :
    M.le (M.fpVal ((q.1 * S) / q.2)) (M.ratVal q) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hq)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.fpVal ((q.1 * S) / q.2)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (((q.1 * S) / q.2) * q.2) := by
    rw [M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.ratVal q) (M.ofNat q.2)) (M.ofNat S) = M.ofNat (q.1 * S) := by
    rw [M.ratVal_mul_den q hq, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (floorDiv_mul_le (q.1 * S) q.2)

theorem qFpHi_sound (q : Q) (hq : 0 < q.2) :
    M.le (M.ratVal q) (M.fpVal (ceilDiv (q.1 * S) q.2)) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hq)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.ratVal q) (M.ofNat q.2)) (M.ofNat S) = M.ofNat (q.1 * S) := by
    rw [M.ratVal_mul_den q hq, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.fpVal (ceilDiv (q.1 * S) q.2)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (ceilDiv (q.1 * S) q.2 * q.2) := by
    rw [M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (ceilDiv_mul_ge (q.1 * S) q.2 hq)

theorem fp_rat_floor_mul_sound (q : Q) (hq : 0 < q.2) (v : Nat) :
    M.le (M.fpVal ((q.1 * v) / q.2)) (M.mul (M.ratVal q) (M.fpVal v)) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hq)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.fpVal ((q.1 * v) / q.2)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (((q.1 * v) / q.2) * q.2) := by
    rw [M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.mul (M.ratVal q) (M.fpVal v)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (q.1 * v) := by
    rw [M.mul_assoc (M.ratVal q), M.mul_comm (M.fpVal v) (M.ofNat q.2),
        ← M.mul_assoc (M.ratVal q), M.ratVal_mul_den q hq,
        M.mul_assoc, M.fpVal_mul_S, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (floorDiv_mul_le (q.1 * v) q.2)

theorem fp_rat_ceil_mul_sound (q : Q) (hq : 0 < q.2) (v : Nat) :
    M.le (M.mul (M.ratVal q) (M.fpVal v)) (M.fpVal (ceilDiv (q.1 * v) q.2)) := by
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hq)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.mul (M.ratVal q) (M.fpVal v)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (q.1 * v) := by
    rw [M.mul_assoc (M.ratVal q), M.mul_comm (M.fpVal v) (M.ofNat q.2),
        ← M.mul_assoc (M.ratVal q), M.ratVal_mul_den q hq,
        M.mul_assoc, M.fpVal_mul_S, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.fpVal (ceilDiv (q.1 * v) q.2)) (M.ofNat q.2)) (M.ofNat S) =
      M.ofNat (ceilDiv (q.1 * v) q.2 * q.2) := by
    rw [M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le (ceilDiv_mul_ge (q.1 * v) q.2 hq)

end RealExpModel

/-! ## Part 3: Machin's π Enclosure Verified Inside the Kernel -/

def P_machin : Nat := 1000000000000000000  -- 10^18

def arctanSumLoop (q : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, _, _, lo, hi => (lo, hi)
  | rem + 1, k, pq, lo, hi =>
    let denom := (2 * k + 1) * pq
    let lo' := if k % 2 == 0 then lo + P_machin / denom else lo - ceilDiv P_machin denom
    let hi' := if k % 2 == 0 then hi + ceilDiv P_machin denom else hi - P_machin / denom
    arctanSumLoop q rem (k + 1) (pq * q * q) lo' hi'

def arctanBoundsFp (q m : Nat) : Nat × Nat :=
  let (lo, hi0) := arctanSumLoop q (2 * m) 0 q 0 0
  let pLast := q ^ (4 * m + 1)
  let hi := hi0 + ceilDiv P_machin ((4 * m + 1) * pLast)
  (lo, hi)

def piMachinLoFp : Nat :=
  16 * (arctanBoundsFp 5 7).1 - 4 * (arctanBoundsFp 239 3).2

def piMachinHiFp : Nat :=
  16 * (arctanBoundsFp 5 7).2 - 4 * (arctanBoundsFp 239 3).1

def piLb : Q := (314159265358, 100000000000)
def piUb : Q := (314159265359, 100000000000)

/-- Exact kernel verification of Machin's 18-digit enclosure:
    `314159265358 / 10^11 < piMachinLoFp / 10^18` and
    `piMachinHiFp / 10^18 < 314159265359 / 10^11`. -/
theorem pi_machin_lo_val : piMachinLoFp = 3141592653589793124 := by rfl
theorem pi_machin_hi_val : piMachinHiFp = 3141592653589793360 := by rfl
theorem pi_machin_lo_gt_piLb : Nat.blt (piLb.1 * P_machin) (piMachinLoFp * piLb.2) = true := by rfl
theorem pi_machin_hi_lt_piUb : Nat.blt (piMachinHiFp * piUb.2) (piUb.1 * P_machin) = true := by rfl

/-! ## Part 4: Fixed-Point `expNegLbFp` / `expNegUbFp` & Machine-Checked Soundness -/

def expNegLbBase (y : Nat) : Nat :=
  let y2 := y * y
  let p2_lo := y2 / S
  let p2_hi := ceilDiv y2 S
  let p3_lo := (p2_lo * y) / S
  let p3_hi := ceilDiv (p2_hi * y) S
  let p4_lo := (p3_lo * y) / S
  let p4_hi := ceilDiv (p3_hi * y) S
  let p5_hi := ceilDiv (p4_hi * y) S
  let pos := S + p2_lo / 2 + p4_lo / 24
  let neg := y + ceilDiv p3_hi 6 + ceilDiv p5_hi 120
  pos - neg

def sqDivS (v : Nat) : Nat := (v * v) / S
def sqCeilDivS (v : Nat) : Nat := natMin (ceilDiv (v * v) S) S

def expNegLbRec : Nat → Nat → Nat
  | 0, y => if Nat.ble y S8 then expNegLbBase y else 0
  | fuel + 1, y =>
    if Nat.ble y S8 then expNegLbBase y
    else sqDivS (expNegLbRec fuel (ceilDiv y 2))

def expNegLbFp (x_hi : Nat) : Nat :=
  if Nat.beq x_hi 0 then S
  else if Nat.ble S28 x_hi then 0
  else expNegLbRec 16 x_hi

def expNegUbBase (y : Nat) : Nat :=
  let y2 := y * y
  let p2_lo := y2 / S
  let p2_hi := ceilDiv y2 S
  let p3_lo := (p2_lo * y) / S
  let p3_hi := ceilDiv (p2_hi * y) S
  let p4_lo := (p3_lo * y) / S
  let p4_hi := ceilDiv (p3_hi * y) S
  let p5_lo := (p4_lo * y) / S
  let p5_hi := ceilDiv (p4_hi * y) S
  let p6_hi := ceilDiv (p5_hi * y) S
  let pos := S + ceilDiv p2_hi 2 + ceilDiv p4_hi 24 + ceilDiv p6_hi 720
  let neg := y + p3_lo / 6 + p5_lo / 120
  natMin (pos - neg) S

def expNegUbRec : Nat → Nat → Nat
  | 0, y => if Nat.ble y S8 then expNegUbBase y else S
  | fuel + 1, y =>
    if Nat.ble y S8 then expNegUbBase y
    else sqCeilDivS (expNegUbRec fuel (y / 2))

def expNegUbFp (x_lo : Nat) : Nat :=
  if Nat.beq x_lo 0 then S
  else expNegUbRec 16 x_lo

theorem expNegUbBase_le_S (y : Nat) : expNegUbBase y ≤ S := by
  unfold expNegUbBase
  exact natMin_le_right _ S

theorem expNegUbRec_le_S : ∀ (fuel y : Nat), expNegUbRec fuel y ≤ S
  | 0, y => by
    unfold expNegUbRec
    split
    · exact expNegUbBase_le_S y
    · exact Nat.le_refl S
  | fuel + 1, y => by
    unfold expNegUbRec
    split
    · exact expNegUbBase_le_S y
    · exact natMin_le_right _ S

theorem expNegUbFp_le_S (x_lo : Nat) : expNegUbFp x_lo ≤ S := by
  unfold expNegUbFp
  split
  · exact Nat.le_refl S
  · exact expNegUbRec_le_S 16 x_lo

theorem expNegLbBase_sound (M : RealExpModel) (y : Nat) (hy : y ≤ S8) :
    M.le (M.fpVal (expNegLbBase y)) (M.expNeg (M.fpVal y)) := by
  unfold expNegLbBase
  let yr := M.fpVal y
  have hyr0 : M.le M.zero yr := M.fpVal_nonneg y
  have hy8 : M.le (M.mul (M.ofNat 8) yr) M.one := by
    apply M.le_of_mul_le_mul_right M.ofNat_S_pos
    rw [M.one_mul, M.mul_assoc, M.fpVal_mul_S, ← M.ofNat_mul]
    have h8 : 8 * y ≤ S := Nat.le_trans (Nat.mul_le_mul_left 8 hy) (by decide)
    exact M.ofNat_le h8
  let y2 := y * y
  let p2_lo := y2 / S
  let p2_hi := ceilDiv y2 S
  let p3_lo := (p2_lo * y) / S
  let p3_hi := ceilDiv (p2_hi * y) S
  let p4_lo := (p3_lo * y) / S
  let p4_hi := ceilDiv (p3_hi * y) S
  let p5_hi := ceilDiv (p4_hi * y) S
  let yr2 := M.mul yr yr
  let yr3 := M.mul yr2 yr
  let yr4 := M.mul yr3 yr
  let yr5 := M.mul yr4 yr
  have hp2_lo : M.le (M.fpVal p2_lo) yr2 := M.fp_floor_mul_sound y y
  have hp2_hi : M.le yr2 (M.fpVal p2_hi) := M.fp_ceil_mul_sound y y
  have hp3_lo : M.le (M.fpVal p3_lo) yr3 :=
    M.le_trans (M.fp_floor_mul_sound p2_lo y) (M.mul_le_mul_of_nonneg_right yr hyr0 hp2_lo)
  have hp3_hi : M.le yr3 (M.fpVal p3_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp2_hi) (M.fp_ceil_mul_sound p2_hi y)
  have hp4_lo : M.le (M.fpVal p4_lo) yr4 :=
    M.le_trans (M.fp_floor_mul_sound p3_lo y) (M.mul_le_mul_of_nonneg_right yr hyr0 hp3_lo)
  have hp4_hi : M.le yr4 (M.fpVal p4_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp3_hi) (M.fp_ceil_mul_sound p3_hi y)
  have hp5_hi : M.le yr5 (M.fpVal p5_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp4_hi) (M.fp_ceil_mul_sound p4_hi y)
  have ht2 : M.le (M.fpVal (p2_lo / 2)) (M.mul yr2 (M.inv (M.ofNat 2))) :=
    M.le_trans (M.fp_div_nat_le p2_lo 2 (by decide))
      (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp2_lo)
  have ht4 : M.le (M.fpVal (p4_lo / 24)) (M.mul yr4 (M.inv (M.ofNat 24))) :=
    M.le_trans (M.fp_div_nat_le p4_lo 24 (by decide))
      (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp4_lo)
  have ht3 : M.le (M.mul yr3 (M.inv (M.ofNat 6))) (M.fpVal (ceilDiv p3_hi 6)) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp3_hi)
      (M.fp_ceilDiv_nat_ge p3_hi 6 (by decide))
  have ht5 : M.le (M.mul yr5 (M.inv (M.ofNat 120))) (M.fpVal (ceilDiv p5_hi 120)) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp5_hi)
      (M.fp_ceilDiv_nat_ge p5_hi 120 (by decide))
  let pos := S + p2_lo / 2 + p4_lo / 24
  let neg := y + ceilDiv p3_hi 6 + ceilDiv p5_hi 120
  have hpos : M.le (M.fpVal pos)
      (M.add (M.add M.one (M.mul yr2 (M.inv (M.ofNat 2)))) (M.mul yr4 (M.inv (M.ofNat 24)))) := by
    change M.le (M.fpVal (S + p2_lo / 2 + p4_lo / 24)) _
    rw [M.fpVal_add, M.fpVal_add, M.fpVal_S]
    exact M.add_le_add (M.add_le_add (M.le_refl _) ht2) ht4
  have hneg : M.le (M.add (M.add (M.add (M.expNeg yr) yr) (M.mul yr3 (M.inv (M.ofNat 6))))
                          (M.mul yr5 (M.inv (M.ofNat 120))))
                   (M.add (M.expNeg yr) (M.fpVal neg)) := by
    have hr : M.fpVal neg = M.add (M.add yr (M.fpVal (ceilDiv p3_hi 6))) (M.fpVal (ceilDiv p5_hi 120)) := by
      change M.fpVal (y + ceilDiv p3_hi 6 + ceilDiv p5_hi 120) = _
      rw [M.fpVal_add, M.fpVal_add]
    rw [hr, ← M.add_assoc, ← M.add_assoc]
    exact M.add_le_add (M.add_le_add (M.add_le_add (M.le_refl _) (M.le_refl _)) ht3) ht5
  have hcomb : M.le (M.fpVal pos) (M.add (M.expNeg yr) (M.fpVal neg)) :=
    M.le_trans hpos (M.le_trans (M.expNeg_taylor5_lb yr hyr0 hy8) hneg)
  by_cases hpn : pos ≤ neg
  · have hsub : pos - neg = 0 := Nat.sub_eq_zero_of_le hpn
    rw [hsub, M.fpVal_zero]
    exact M.expNeg_nonneg yr
  · have hlt : neg ≤ pos := Nat.le_of_not_le hpn
    apply M.add_le_add_right_inv (M.fpVal neg)
    rw [← M.fpVal_add, Nat.sub_add_cancel hlt]
    exact hcomb

theorem expNegLbRec_sound (M : RealExpModel) :
    ∀ (fuel y : Nat) (x : M.R), M.le M.zero x → M.le x (M.fpVal y) →
      M.le (M.fpVal (expNegLbRec fuel y)) (M.expNeg x)
  | 0, y, x, _, hxy => by
    unfold expNegLbRec
    split
    · next hle => exact M.le_trans (expNegLbBase_sound M y (le_of_ble hle)) (M.expNeg_antitone hxy)
    · rw [M.fpVal_zero]; exact M.expNeg_nonneg x
  | fuel + 1, y, x, hx0, hxy => by
    unfold expNegLbRec
    split
    · next hle => exact M.le_trans (expNegLbBase_sound M y (le_of_ble hle)) (M.expNeg_antitone hxy)
    · let x' := M.mul x (M.inv (M.ofNat 2))
      have h2pos : M.lt M.zero (M.ofNat 2) := M.ofNat_pos (by decide)
      have hx'0 : M.le M.zero x' := M.mul_nonneg hx0 (M.inv_nonneg h2pos)
      have hxx : M.add x' x' = x := by
        have h11 : M.ofNat 2 = M.add M.one M.one := by
          rw [show (2 : Nat) = 1 + 1 from rfl, M.ofNat_add, M.ofNat_one]
        calc M.add x' x' = M.add (M.mul x' M.one) (M.mul x' M.one) := by rw [M.mul_one]
          _ = M.mul x' (M.add M.one M.one) := by rw [← M.left_distrib]
          _ = M.mul x' (M.ofNat 2) := by rw [← h11]
          _ = x := by rw [M.mul_assoc, M.inv_mul_cancel h2pos, M.mul_one]
      have hx'y : M.le x' (M.fpVal (ceilDiv y 2)) := by
        apply M.le_of_mul_le_mul_right h2pos
        have h2x' : M.mul x' (M.ofNat 2) = x := by
          rw [M.mul_assoc, M.inv_mul_cancel h2pos, M.mul_one]
        rw [h2x']
        apply M.le_trans hxy
        apply M.le_of_mul_le_mul_right M.ofNat_S_pos
        rw [M.fpVal_mul_S, M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
        exact M.ofNat_le (ceilDiv_mul_ge y 2 (by decide))
      let v := expNegLbRec fuel (ceilDiv y 2)
      have ih := expNegLbRec_sound M fuel (ceilDiv y 2) x' hx'0 hx'y
      have hsq : M.le (M.mul (M.fpVal v) (M.fpVal v)) (M.mul (M.expNeg x') (M.expNeg x')) :=
        M.mul_le_mul ih ih (M.fpVal_nonneg v) (M.expNeg_nonneg x')
      rw [← M.expNeg_double, hxx] at hsq
      unfold sqDivS
      exact M.le_trans (M.fp_floor_mul_sound v v) hsq

theorem expNegLbFp_sound (M : RealExpModel) (x_hi : Nat) (x : M.R)
    (hx0 : M.le M.zero x) (hxy : M.le x (M.fpVal x_hi)) :
    M.le (M.fpVal (expNegLbFp x_hi)) (M.expNeg x) := by
  unfold expNegLbFp
  split
  · next h0 =>
    have hx_eq : x_hi = 0 := eq_of_beq h0
    rw [hx_eq, M.fpVal_zero] at hxy
    have hxz : x = M.zero := M.le_antisymm hxy hx0
    rw [hxz, M.expNeg_zero, M.fpVal_S]
    exact M.le_refl M.one
  · split
    · rw [M.fpVal_zero]; exact M.expNeg_nonneg x
    · exact expNegLbRec_sound M 16 x_hi x hx0 hxy

theorem expNegUbBase_sound (M : RealExpModel) (y : Nat) (hy : y ≤ S8) :
    M.le (M.expNeg (M.fpVal y)) (M.fpVal (expNegUbBase y)) := by
  unfold expNegUbBase
  let yr := M.fpVal y
  have hyr0 : M.le M.zero yr := M.fpVal_nonneg y
  have hy8 : M.le (M.mul (M.ofNat 8) yr) M.one := by
    apply M.le_of_mul_le_mul_right M.ofNat_S_pos
    rw [M.one_mul, M.mul_assoc, M.fpVal_mul_S, ← M.ofNat_mul]
    have h8 : 8 * y ≤ S := Nat.le_trans (Nat.mul_le_mul_left 8 hy) (by decide)
    exact M.ofNat_le h8
  let y2 := y * y
  let p2_lo := y2 / S
  let p2_hi := ceilDiv y2 S
  let p3_lo := (p2_lo * y) / S
  let p3_hi := ceilDiv (p2_hi * y) S
  let p4_lo := (p3_lo * y) / S
  let p4_hi := ceilDiv (p3_hi * y) S
  let p5_lo := (p4_lo * y) / S
  let p5_hi := ceilDiv (p4_hi * y) S
  let p6_hi := ceilDiv (p5_hi * y) S
  let yr2 := M.mul yr yr
  let yr3 := M.mul yr2 yr
  let yr4 := M.mul yr3 yr
  let yr5 := M.mul yr4 yr
  let yr6 := M.mul yr5 yr
  have hp2_lo : M.le (M.fpVal p2_lo) yr2 := M.fp_floor_mul_sound y y
  have hp2_hi : M.le yr2 (M.fpVal p2_hi) := M.fp_ceil_mul_sound y y
  have hp3_lo : M.le (M.fpVal p3_lo) yr3 :=
    M.le_trans (M.fp_floor_mul_sound p2_lo y) (M.mul_le_mul_of_nonneg_right yr hyr0 hp2_lo)
  have hp3_hi : M.le yr3 (M.fpVal p3_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp2_hi) (M.fp_ceil_mul_sound p2_hi y)
  have hp4_lo : M.le (M.fpVal p4_lo) yr4 :=
    M.le_trans (M.fp_floor_mul_sound p3_lo y) (M.mul_le_mul_of_nonneg_right yr hyr0 hp3_lo)
  have hp4_hi : M.le yr4 (M.fpVal p4_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp3_hi) (M.fp_ceil_mul_sound p3_hi y)
  have hp5_lo : M.le (M.fpVal p5_lo) yr5 :=
    M.le_trans (M.fp_floor_mul_sound p4_lo y) (M.mul_le_mul_of_nonneg_right yr hyr0 hp4_lo)
  have hp5_hi : M.le yr5 (M.fpVal p5_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp4_hi) (M.fp_ceil_mul_sound p4_hi y)
  have hp6_hi : M.le yr6 (M.fpVal p6_hi) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right yr hyr0 hp5_hi) (M.fp_ceil_mul_sound p5_hi y)
  have ht2 : M.le (M.mul yr2 (M.inv (M.ofNat 2))) (M.fpVal (ceilDiv p2_hi 2)) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp2_hi)
      (M.fp_ceilDiv_nat_ge p2_hi 2 (by decide))
  have ht4 : M.le (M.mul yr4 (M.inv (M.ofNat 24))) (M.fpVal (ceilDiv p4_hi 24)) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp4_hi)
      (M.fp_ceilDiv_nat_ge p4_hi 24 (by decide))
  have ht6 : M.le (M.mul yr6 (M.inv (M.ofNat 720))) (M.fpVal (ceilDiv p6_hi 720)) :=
    M.le_trans (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp6_hi)
      (M.fp_ceilDiv_nat_ge p6_hi 720 (by decide))
  have ht3 : M.le (M.fpVal (p3_lo / 6)) (M.mul yr3 (M.inv (M.ofNat 6))) :=
    M.le_trans (M.fp_div_nat_le p3_lo 6 (by decide))
      (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp3_lo)
  have ht5 : M.le (M.fpVal (p5_lo / 120)) (M.mul yr5 (M.inv (M.ofNat 120))) :=
    M.le_trans (M.fp_div_nat_le p5_lo 120 (by decide))
      (M.mul_le_mul_of_nonneg_right _ (M.inv_nonneg (M.ofNat_pos (by decide))) hp5_lo)
  let pos := S + ceilDiv p2_hi 2 + ceilDiv p4_hi 24 + ceilDiv p6_hi 720
  let neg := y + p3_lo / 6 + p5_lo / 120
  have hneg : M.le (M.add (M.expNeg yr) (M.fpVal neg))
      (M.add (M.add (M.add (M.expNeg yr) yr) (M.mul yr3 (M.inv (M.ofNat 6))))
             (M.mul yr5 (M.inv (M.ofNat 120)))) := by
    have hl : M.fpVal neg = M.add (M.add yr (M.fpVal (p3_lo / 6))) (M.fpVal (p5_lo / 120)) := by
      change M.fpVal (y + p3_lo / 6 + p5_lo / 120) = _
      rw [M.fpVal_add, M.fpVal_add]
    rw [hl, ← M.add_assoc, ← M.add_assoc]
    exact M.add_le_add (M.add_le_add (M.add_le_add (M.le_refl _) (M.le_refl _)) ht3) ht5
  have hpos : M.le (M.add (M.add (M.add M.one (M.mul yr2 (M.inv (M.ofNat 2))))
                                 (M.mul yr4 (M.inv (M.ofNat 24))))
                          (M.mul yr6 (M.inv (M.ofNat 720))))
                   (M.fpVal pos) := by
    change M.le _ (M.fpVal (S + ceilDiv p2_hi 2 + ceilDiv p4_hi 24 + ceilDiv p6_hi 720))
    rw [M.fpVal_add, M.fpVal_add, M.fpVal_add, M.fpVal_S]
    exact M.add_le_add (M.add_le_add (M.add_le_add (M.le_refl _) ht2) ht4) ht6
  have hcomb : M.le (M.add (M.expNeg yr) (M.fpVal neg)) (M.fpVal pos) :=
    M.le_trans hneg (M.le_trans (M.expNeg_taylor6_ub yr hyr0 hy8) hpos)
  have hneg_le_pos : neg ≤ pos := by
    apply M.fpVal_le_reflect
    have h0 : M.le (M.fpVal neg) (M.add (M.expNeg yr) (M.fpVal neg)) := by
      have := M.add_le_add_right (M.fpVal neg) (M.expNeg_nonneg yr)
      rw [M.zero_add] at this
      exact this
    exact M.le_trans h0 hcomb
  have hmain : M.le (M.expNeg yr) (M.fpVal (pos - neg)) := by
    apply M.add_le_add_right_inv (M.fpVal neg)
    rw [← M.fpVal_add, Nat.sub_add_cancel hneg_le_pos]
    exact hcomb
  unfold natMin
  dsimp only
  split
  · exact hmain
  · rw [M.fpVal_S]
    exact M.expNeg_le_one yr hyr0

theorem expNegUbRec_sound (M : RealExpModel) :
    ∀ (fuel y : Nat) (x : M.R), M.le (M.fpVal y) x →
      M.le (M.expNeg x) (M.fpVal (expNegUbRec fuel y))
  | 0, y, x, hyx => by
    unfold expNegUbRec
    split
    · next hle => exact M.le_trans (M.expNeg_antitone hyx) (expNegUbBase_sound M y (le_of_ble hle))
    · rw [M.fpVal_S]
      exact M.expNeg_le_one x (M.le_trans (M.fpVal_nonneg y) hyx)
  | fuel + 1, y, x, hyx => by
    unfold expNegUbRec
    split
    · next hle => exact M.le_trans (M.expNeg_antitone hyx) (expNegUbBase_sound M y (le_of_ble hle))
    · let x' := M.mul x (M.inv (M.ofNat 2))
      have h2pos : M.lt M.zero (M.ofNat 2) := M.ofNat_pos (by decide)
      have hx0 : M.le M.zero x := M.le_trans (M.fpVal_nonneg y) hyx
      have hxx : M.add x' x' = x := by
        have h11 : M.ofNat 2 = M.add M.one M.one := by
          rw [show (2 : Nat) = 1 + 1 from rfl, M.ofNat_add, M.ofNat_one]
        calc M.add x' x' = M.add (M.mul x' M.one) (M.mul x' M.one) := by rw [M.mul_one]
          _ = M.mul x' (M.add M.one M.one) := by rw [← M.left_distrib]
          _ = M.mul x' (M.ofNat 2) := by rw [← h11]
          _ = x := by rw [M.mul_assoc, M.inv_mul_cancel h2pos, M.mul_one]
      have hyx' : M.le (M.fpVal (y / 2)) x' := by
        apply M.le_of_mul_le_mul_right h2pos
        have h2x' : M.mul x' (M.ofNat 2) = x := by
          rw [M.mul_assoc, M.inv_mul_cancel h2pos, M.mul_one]
        rw [h2x']
        apply M.le_trans _ hyx
        apply M.le_of_mul_le_mul_right M.ofNat_S_pos
        rw [M.fpVal_mul_S, M.mul_comm (M.fpVal _), M.mul_assoc, M.fpVal_mul_S, M.mul_comm, ← M.ofNat_mul]
        exact M.ofNat_le (floorDiv_mul_le y 2)
      let v := expNegUbRec fuel (y / 2)
      have ih := expNegUbRec_sound M fuel (y / 2) x' hyx'
      have hsq : M.le (M.mul (M.expNeg x') (M.expNeg x')) (M.mul (M.fpVal v) (M.fpVal v)) :=
        M.mul_le_mul ih ih (M.expNeg_nonneg x') (M.fpVal_nonneg v)
      rw [← M.expNeg_double, hxx] at hsq
      have hceil := M.le_trans hsq (M.fp_ceil_mul_sound v v)
      unfold sqCeilDivS natMin
      split
      · exact hceil
      · rw [M.fpVal_S]; exact M.expNeg_le_one x hx0

theorem expNegUbFp_sound (M : RealExpModel) (x_lo : Nat) (x : M.R)
    (hyx : M.le (M.fpVal x_lo) x) :
    M.le (M.expNeg x) (M.fpVal (expNegUbFp x_lo)) := by
  unfold expNegUbFp
  split
  · rw [M.fpVal_S]
    exact M.expNeg_le_one x (M.le_trans (M.fpVal_nonneg x_lo) hyx)
  · exact expNegUbRec_sound M 16 x_lo x hyx

/-! ## Part 5: Certificate Spectral Function `Φ_w`, Interval & Tail Soundness -/

def qMul (x y : Q) : Q := (x.1 * y.1, x.2 * y.2)
def qFpLo (x : Q) : Nat := (x.1 * S) / x.2
def qFpHi (x : Q) : Nat := ceilDiv (x.1 * S) x.2

def atomSumR (M : RealExpModel) (u : M.R) : List CertAtom → M.R
  | [] => M.zero
  | atom :: rest =>
    M.add (M.mul (M.mul (M.ratVal atom.c) u) (M.expNeg (M.mul (M.ratVal atom.s) u)))
          (atomSumR M u rest)

def phiW (M : RealExpModel) (w0 a : Q) (atoms : List CertAtom) (u : M.R) : M.R :=
  M.add (M.mul (M.ratVal w0) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u))))
        (atomSumR M u atoms)

def allAtomsPos : List CertAtom → Prop
  | [] => True
  | atom :: rest => 0 < atom.s.2 ∧ 0 < atom.c.2 ∧ allAtomsPos rest

theorem atomSumR_nonneg (M : RealExpModel) (u : M.R) (hu : M.le M.zero u) :
    ∀ (atoms : List CertAtom), allAtomsPos atoms → M.le M.zero (atomSumR M u atoms)
  | [], _ => M.le_refl M.zero
  | atom :: rest, ⟨_, hc, hrest⟩ => by
    unfold atomSumR
    have ht := M.mul_nonneg (M.mul_nonneg (M.ratVal_nonneg atom.c hc) hu) (M.expNeg_nonneg (M.mul (M.ratVal atom.s) u))
    exact M.add_nonneg ht (atomSumR_nonneg M u hu rest hrest)

theorem phiW_nonneg (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms) (u : M.R) (hu : M.le M.zero u) :
    M.le M.zero (phiW M w0 a atoms u) := by
  unfold phiW
  have hau : M.le M.zero (M.mul (M.ratVal a) u) := M.mul_nonneg (M.ratVal_nonneg a ha) hu
  have h1 : M.le M.zero (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u))) :=
    M.sub_nonneg (M.expNeg_le_one _ hau)
  exact M.add_nonneg (M.mul_nonneg (M.ratVal_nonneg w0 hw0) h1)
                     (atomSumR_nonneg M u hu atoms hatoms)

def atomSumPointFp (u : Q) : List CertAtom → Nat
  | [] => 0
  | atom :: rest =>
    let eLb := expNegLbFp (qFpHi (qMul atom.s u))
    let cu := qMul atom.c u
    (cu.1 * eLb) / cu.2 + atomSumPointFp u rest

def phiPointLbFp (w0 a : Q) (atoms : List CertAtom) (u : Q) : Nat :=
  let eUb := expNegUbFp (qFpLo (qMul a u))
  (w0.1 * (S - eUb)) / w0.2 + atomSumPointFp u atoms

theorem atomSumPointFp_sound (M : RealExpModel) (u : Q) (hu : 0 < u.2) :
    ∀ (atoms : List CertAtom), allAtomsPos atoms →
      M.le (M.fpVal (atomSumPointFp u atoms)) (atomSumR M (M.ratVal u) atoms)
  | [], _ => by
    unfold atomSumPointFp atomSumR
    rw [M.fpVal_zero]
    exact M.le_refl M.zero
  | atom :: rest, ⟨hs, hc, hrest⟩ => by
    unfold atomSumPointFp atomSumR
    rw [M.fpVal_add]
    have hsu_pos : 0 < (qMul atom.s u).2 := Nat.mul_pos hs hu
    have hcu_pos : 0 < (qMul atom.c u).2 := Nat.mul_pos hc hu
    have hsu_eq : M.ratVal (qMul atom.s u) = M.mul (M.ratVal atom.s) (M.ratVal u) :=
      M.ratVal_mul atom.s u hs hu
    have hcu_eq : M.ratVal (qMul atom.c u) = M.mul (M.ratVal atom.c) (M.ratVal u) :=
      M.ratVal_mul atom.c u hc hu
    have hsu_nn : M.le M.zero (M.mul (M.ratVal atom.s) (M.ratVal u)) :=
      M.mul_nonneg (M.ratVal_nonneg atom.s hs) (M.ratVal_nonneg u hu)
    have hsu_hi : M.le (M.mul (M.ratVal atom.s) (M.ratVal u)) (M.fpVal (qFpHi (qMul atom.s u))) := by
      rw [← hsu_eq]
      exact M.qFpHi_sound (qMul atom.s u) hsu_pos
    have heLb : M.le (M.fpVal (expNegLbFp (qFpHi (qMul atom.s u))))
                     (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal u))) :=
      expNegLbFp_sound M _ _ hsu_nn hsu_hi
    have hterm : M.le (M.fpVal (((qMul atom.c u).1 * expNegLbFp (qFpHi (qMul atom.s u))) / (qMul atom.c u).2))
                      (M.mul (M.mul (M.ratVal atom.c) (M.ratVal u)) (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal u)))) := by
      rw [← hcu_eq]
      exact M.le_trans (M.fp_rat_floor_mul_sound (qMul atom.c u) hcu_pos _)
        (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg _ hcu_pos) heLb)
    exact M.add_le_add hterm (atomSumPointFp_sound M u hu rest hrest)

theorem phiPointLbFp_sound (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms) (u : Q) (hu : 0 < u.2) :
    M.le (M.fpVal (phiPointLbFp w0 a atoms u)) (phiW M w0 a atoms (M.ratVal u)) := by
  unfold phiPointLbFp phiW
  rw [M.fpVal_add]
  have hau_pos : 0 < (qMul a u).2 := Nat.mul_pos ha hu
  have hau_eq : M.ratVal (qMul a u) = M.mul (M.ratVal a) (M.ratVal u) := M.ratVal_mul a u ha hu
  have hau_lo : M.le (M.fpVal (qFpLo (qMul a u))) (M.mul (M.ratVal a) (M.ratVal u)) := by
    rw [← hau_eq]; exact M.qFpLo_sound (qMul a u) hau_pos
  let eUb := expNegUbFp (qFpLo (qMul a u))
  have heUb : M.le (M.expNeg (M.mul (M.ratVal a) (M.ratVal u))) (M.fpVal eUb) :=
    expNegUbFp_sound M _ _ hau_lo
  have heUb_le : eUb ≤ S := expNegUbFp_le_S _
  have hsub : M.le (M.fpVal (S - eUb)) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) (M.ratVal u)))) := by
    apply M.le_sub_of_add_le
    apply M.le_trans (M.add_le_add_left (M.fpVal (S - eUb)) heUb)
    rw [← M.fpVal_add, Nat.sub_add_cancel heUb_le, M.fpVal_S]
    exact M.le_refl M.one
  have hw0_term : M.le (M.fpVal ((w0.1 * (S - eUb)) / w0.2))
      (M.mul (M.ratVal w0) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) (M.ratVal u))))) :=
    M.le_trans (M.fp_rat_floor_mul_sound w0 hw0 (S - eUb))
      (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg w0 hw0) hsub)
  exact M.add_le_add hw0_term (atomSumPointFp_sound M u hu atoms hatoms)

/-- Curvature upper bound `M(L, R) = ∑_{s_k R > 2} c_k s_k (s_k R - 2) exp(-s_k L)` on `[L, R]`. -/
def curvMR (M : RealExpModel) (L R : Q) : List CertAtom → M.R
  | [] => M.zero
  | atom :: rest =>
    let sR := qMul atom.s R
    let term :=
      if Nat.blt (2 * sR.2) sR.1 then
        M.mul (M.mul (M.mul (M.ratVal atom.c) (M.ratVal atom.s))
                     (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2)))
              (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal L)))
      else M.zero
    M.add term (curvMR M L R rest)

/-- Classical 2nd-order secant-curvature inequality for `Φ_w`:
    since `Φ_w''(t) = -w0 a^2 e^{-at} + ∑ c_k s_k (s_k t - 2) e^{-s_k t} ≤ curvMR(L, R)` on `[L, R]`,
    concavity of `u ↦ Φ_w(u) + (M/2)(u-L)(R-u)` gives
    `min(Φ_w(L), Φ_w(R)) ≤ Φ_w(u) + curvMR(L, R) * (R - L)^2 / 8` for all `u ∈ [L, R]`. -/
def SecantCurvatureHyp (M : RealExpModel) (w0 a : Q) (atoms : List CertAtom) : Prop :=
  ∀ (L R : Q) (u : M.R),
    0 < L.2 → 0 < R.2 → L.1 * R.2 < R.1 * L.2 →
    M.le (M.ratVal L) u → M.le u (M.ratVal R) →
    let pen := M.mul (curvMR M L R atoms)
      (M.mul (M.mul (M.sub (M.ratVal R) (M.ratVal L)) (M.sub (M.ratVal R) (M.ratVal L)))
             (M.inv (M.ofNat 8)))
    M.le (phiW M w0 a atoms (M.ratVal L)) (M.add (phiW M w0 a atoms u) pen) ∨
    M.le (phiW M w0 a atoms (M.ratVal R)) (M.add (phiW M w0 a atoms u) pen)

def curvPenLoop (L R : Q) (w2_8_fp : Nat) : List CertAtom → Nat
  | [] => 0
  | atom :: rest =>
    let sR := qMul atom.s R
    let pen :=
      if Nat.blt (2 * sR.2) sR.1 then
        let cs_fp := qFpHi (qMul atom.c atom.s)
        let sRm2_fp := qFpHi (sR.1 - 2 * sR.2, sR.2)
        let eSL_ub := expNegUbFp (qFpLo (qMul atom.s L))
        let t1 := ceilDiv (cs_fp * sRm2_fp) S
        let t2 := ceilDiv (t1 * eSL_ub) S
        ceilDiv (t2 * w2_8_fp) S
      else 0
    pen + curvPenLoop L R w2_8_fp rest

def phiSecantLbFpFrom (atoms : List CertAtom) (L R : Q) (pL pR : Nat) : Nat :=
  let base := natMin pL pR
  let diffNum := R.1 * L.2 - L.1 * R.2
  let diffDen := R.2 * L.2
  let w2_8_fp := qFpHi (diffNum * diffNum, 8 * diffDen * diffDen)
  base - curvPenLoop L R w2_8_fp atoms

theorem curvPenLoop_sound (M : RealExpModel) (L R : Q) (hL : 0 < L.2) (hR : 0 < R.2)
    (w2_8_fp : Nat) (w2_8 : M.R) (hw0 : M.le M.zero w2_8) (hw : M.le w2_8 (M.fpVal w2_8_fp)) :
    ∀ (atoms : List CertAtom), allAtomsPos atoms →
      M.le (M.mul (curvMR M L R atoms) w2_8) (M.fpVal (curvPenLoop L R w2_8_fp atoms))
  | [], _ => by
    unfold curvMR curvPenLoop
    rw [M.zero_mul, M.fpVal_zero]
    exact M.le_refl M.zero
  | atom :: rest, ⟨hs, hc, hrest⟩ => by
    unfold curvMR curvPenLoop
    rw [M.right_distrib, M.fpVal_add]
    have hrest_le := curvPenLoop_sound M L R hL hR w2_8_fp w2_8 hw0 hw rest hrest
    let sR := qMul atom.s R
    have hsR_pos : 0 < sR.2 := Nat.mul_pos hs hR
    dsimp only
    split
    · next hgt =>
      have hgtNat : 2 * sR.2 < sR.1 := lt_of_blt hgt
      have hcs_pos : 0 < (qMul atom.c atom.s).2 := Nat.mul_pos hc hs
      have hcs_le : M.le (M.mul (M.ratVal atom.c) (M.ratVal atom.s))
                         (M.fpVal (qFpHi (qMul atom.c atom.s))) := by
        rw [← M.ratVal_mul atom.c atom.s hc hs]
        exact M.qFpHi_sound (qMul atom.c atom.s) hcs_pos
      have hsRm2_eq : M.ratVal (sR.1 - 2 * sR.2, sR.2) =
          M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2) := by
        rw [← M.ratVal_mul atom.s R hs hR]
        have h2eq : M.ofNat 2 = M.ratVal (2, 1) := (M.ratVal_nat 2).symm
        rw [h2eq]
        have hsub := M.ratVal_sub sR (2, 1) hsR_pos (by decide) (by simp; omega)
        simp at hsub
        exact hsub
      have hsRm2_le : M.le (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2))
                           (M.fpVal (qFpHi (sR.1 - 2 * sR.2, sR.2))) := by
        rw [← hsRm2_eq]
        exact M.qFpHi_sound (sR.1 - 2 * sR.2, sR.2) hsR_pos
      have hsRm2_nn : M.le M.zero (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2)) := by
        rw [← hsRm2_eq]
        exact M.ratVal_nonneg _ hsR_pos
      have hsL_pos : 0 < (qMul atom.s L).2 := Nat.mul_pos hs hL
      have hsL_lo : M.le (M.fpVal (qFpLo (qMul atom.s L))) (M.mul (M.ratVal atom.s) (M.ratVal L)) := by
        rw [← M.ratVal_mul atom.s L hs hL]
        exact M.qFpLo_sound (qMul atom.s L) hsL_pos
      have heSL_le : M.le (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal L)))
                          (M.fpVal (expNegUbFp (qFpLo (qMul atom.s L)))) :=
        expNegUbFp_sound M _ _ hsL_lo
      let cs_fp := qFpHi (qMul atom.c atom.s)
      let sRm2_fp := qFpHi (sR.1 - 2 * sR.2, sR.2)
      let eSL_ub := expNegUbFp (qFpLo (qMul atom.s L))
      let t1 := ceilDiv (cs_fp * sRm2_fp) S
      let t2 := ceilDiv (t1 * eSL_ub) S
      let t3 := ceilDiv (t2 * w2_8_fp) S
      have hprod1 : M.le (M.mul (M.mul (M.ratVal atom.c) (M.ratVal atom.s))
                                (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2)))
                         (M.fpVal t1) :=
        M.le_trans (M.mul_le_mul hcs_le hsRm2_le hsRm2_nn (M.fpVal_nonneg cs_fp))
                   (M.fp_ceil_mul_sound cs_fp sRm2_fp)
      have hprod2 : M.le (M.mul (M.mul (M.mul (M.ratVal atom.c) (M.ratVal atom.s))
                                       (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2)))
                                (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal L))))
                         (M.fpVal t2) :=
        M.le_trans (M.mul_le_mul hprod1 heSL_le (M.expNeg_nonneg _) (M.fpVal_nonneg t1))
                   (M.fp_ceil_mul_sound t1 eSL_ub)
      have hprod3 : M.le (M.mul (M.mul (M.mul (M.mul (M.ratVal atom.c) (M.ratVal atom.s))
                                              (M.sub (M.mul (M.ratVal atom.s) (M.ratVal R)) (M.ofNat 2)))
                                       (M.expNeg (M.mul (M.ratVal atom.s) (M.ratVal L)))) w2_8)
                         (M.fpVal t3) :=
        M.le_trans (M.mul_le_mul hprod2 hw hw0 (M.fpVal_nonneg t2))
                   (M.fp_ceil_mul_sound t2 w2_8_fp)
      exact M.add_le_add hprod3 hrest_le
    · rw [M.zero_mul, M.fpVal_zero]
      exact M.add_le_add (M.le_refl M.zero) hrest_le

theorem phiSecantLbFpFrom_sound (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms)
    (hSec : SecantCurvatureHyp M w0 a atoms)
    (L R : Q) (hL : 0 < L.2) (hR : 0 < R.2) (hLR : L.1 * R.2 < R.1 * L.2)
    (u : M.R) (huL : M.le (M.ratVal L) u) (huR : M.le u (M.ratVal R)) :
    M.le (M.fpVal (phiSecantLbFpFrom atoms L R (phiPointLbFp w0 a atoms L) (phiPointLbFp w0 a atoms R)))
         (phiW M w0 a atoms u) := by
  unfold phiSecantLbFpFrom
  let pL := phiPointLbFp w0 a atoms L
  let pR := phiPointLbFp w0 a atoms R
  let base := natMin pL pR
  let diffNum := R.1 * L.2 - L.1 * R.2
  let diffDen := R.2 * L.2
  let w2_8_fp := qFpHi (diffNum * diffNum, 8 * diffDen * diffDen)
  let curvPen := curvPenLoop L R w2_8_fp atoms
  have hu0 : M.le M.zero u := M.le_trans (M.ratVal_nonneg L hL) huL
  have hdiff_eq : M.ratVal (diffNum, diffDen) = M.sub (M.ratVal R) (M.ratVal L) :=
    M.ratVal_sub R L hR hL (Nat.le_of_lt hLR)
  have hdiffDen_pos : 0 < diffDen := Nat.mul_pos hR hL
  have hw2_eq : M.ratVal (diffNum * diffNum, 8 * diffDen * diffDen) =
      M.mul (M.mul (M.sub (M.ratVal R) (M.ratVal L)) (M.sub (M.ratVal R) (M.ratVal L)))
            (M.inv (M.ofNat 8)) := by
    have hsq := M.ratVal_mul (diffNum, diffDen) (diffNum, diffDen) hdiffDen_pos hdiffDen_pos
    rw [hdiff_eq] at hsq
    have h8 : M.ratVal (1, 8) = M.inv (M.ofNat 8) := by
      unfold RealExpModel.ratVal
      rw [M.ofNat_one, M.one_mul]
    have hprod := M.ratVal_mul (diffNum * diffNum, diffDen * diffDen) (1, 8)
                    (Nat.mul_pos hdiffDen_pos hdiffDen_pos) (by decide)
    rw [hsq, h8] at hprod
    have h1 : diffNum * diffNum * 1 = diffNum * diffNum := Nat.mul_one _
    have h2 : diffDen * diffDen * 8 = 8 * diffDen * diffDen := by
      rw [Nat.mul_comm _ 8, ← Nat.mul_assoc]
    rw [h1, h2] at hprod
    exact hprod
  let w2_8 := M.mul (M.mul (M.sub (M.ratVal R) (M.ratVal L)) (M.sub (M.ratVal R) (M.ratVal L)))
                    (M.inv (M.ofNat 8))
  have hw2_0 : M.le M.zero w2_8 := by
    change M.le M.zero (M.mul (M.mul (M.sub (M.ratVal R) (M.ratVal L)) (M.sub (M.ratVal R) (M.ratVal L))) (M.inv (M.ofNat 8)))
    rw [← hw2_eq]
    exact M.ratVal_nonneg _ (Nat.mul_pos (Nat.mul_pos (by decide) hdiffDen_pos) hdiffDen_pos)
  have hw2_le : M.le w2_8 (M.fpVal w2_8_fp) := by
    change M.le (M.mul (M.mul (M.sub (M.ratVal R) (M.ratVal L)) (M.sub (M.ratVal R) (M.ratVal L))) (M.inv (M.ofNat 8))) (M.fpVal w2_8_fp)
    rw [← hw2_eq]
    exact M.qFpHi_sound _ (Nat.mul_pos (Nat.mul_pos (by decide) hdiffDen_pos) hdiffDen_pos)
  have hpen_le : M.le (M.mul (curvMR M L R atoms) w2_8) (M.fpVal curvPen) :=
    curvPenLoop_sound M L R hL hR w2_8_fp w2_8 hw2_0 hw2_le atoms hatoms
  have hbase_le : M.le (M.fpVal base) (M.add (phiW M w0 a atoms u) (M.fpVal curvPen)) := by
    cases hSec L R u hL hR hLR huL huR with
    | inl hLp =>
      have hpL_le : M.le (M.fpVal base) (phiW M w0 a atoms (M.ratVal L)) :=
        M.le_trans (M.fpVal_mono (natMin_le_left pL pR))
                   (phiPointLbFp_sound M w0 a hw0 ha atoms hatoms L hL)
      exact M.le_trans hpL_le (M.le_trans hLp (M.add_le_add_left _ hpen_le))
    | inr hRp =>
      have hpR_le : M.le (M.fpVal base) (phiW M w0 a atoms (M.ratVal R)) :=
        M.le_trans (M.fpVal_mono (natMin_le_right pL pR))
                   (phiPointLbFp_sound M w0 a hw0 ha atoms hatoms R hR)
      exact M.le_trans hpR_le (M.le_trans hRp (M.add_le_add_left _ hpen_le))
  by_cases hbc : base ≤ curvPen
  · rw [Nat.sub_eq_zero_of_le hbc, M.fpVal_zero]
    exact phiW_nonneg M w0 a hw0 ha atoms hatoms u hu0
  · have hcb : curvPen ≤ base := Nat.le_of_not_le hbc
    apply M.add_le_add_right_inv (M.fpVal curvPen)
    rw [← M.fpVal_add, Nat.sub_add_cancel hcb]
    exact hbase_le

def checkFrom (w0 a : Q) (atoms : List CertAtom) (L : Q) (pL : Nat) : List Q → Bool
  | [] => Nat.ble S pL
  | R :: rest =>
    if Nat.blt 0 R.2 then
      if Nat.blt (L.1 * R.2) (R.1 * L.2) then
        let pR := phiPointLbFp w0 a atoms R
        if Nat.ble S (phiSecantLbFpFrom atoms L R pL pR) then
          checkFrom w0 a atoms R pR rest
        else false
      else false
    else false

def checkGrid (w0 a : Q) (atoms : List CertAtom) : List Q → Bool
  | [] => false
  | L :: rest =>
    if Nat.blt 0 L.2 then checkFrom w0 a atoms L (phiPointLbFp w0 a atoms L) rest else false

def lastPt (d : Q) : List Q → Q
  | [] => d
  | x :: rest => lastPt x rest

theorem checkFrom_sound (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms)
    (hSec : SecantCurvatureHyp M w0 a atoms) :
    ∀ (rest : List Q) (L : Q), 0 < L.2 →
      checkFrom w0 a atoms L (phiPointLbFp w0 a atoms L) rest = true →
      ∀ (u : M.R), M.le (M.ratVal L) u → M.le u (M.ratVal (lastPt L rest)) →
        M.le M.one (phiW M w0 a atoms u)
  | [], L, hL, hchk, u, huL, huR => by
    unfold checkFrom at hchk
    unfold lastPt at huR
    have hu_eq : u = M.ratVal L := M.le_antisymm huR huL
    have hge : S ≤ phiPointLbFp w0 a atoms L := le_of_ble hchk
    rw [hu_eq, ← M.fpVal_S]
    exact M.le_trans (M.fpVal_mono hge) (phiPointLbFp_sound M w0 a hw0 ha atoms hatoms L hL)
  | R :: rest, L, hL, hchk, u, huL, huR => by
    unfold checkFrom at hchk
    cases hRposB : Nat.blt 0 R.2
    · rw [hRposB] at hchk; cases hchk
    · rw [hRposB] at hchk
      have hR : 0 < R.2 := lt_of_blt hRposB
      cases hLRB : Nat.blt (L.1 * R.2) (R.1 * L.2)
      · rw [hLRB] at hchk; cases hchk
      · rw [hLRB] at hchk
        have hLR : L.1 * R.2 < R.1 * L.2 := lt_of_blt hLRB
        dsimp only at hchk
        cases hSecB : Nat.ble S (phiSecantLbFpFrom atoms L R (phiPointLbFp w0 a atoms L) (phiPointLbFp w0 a atoms R))
        · rw [hSecB] at hchk; cases hchk
        · rw [hSecB] at hchk
          have hSecGe : S ≤ phiSecantLbFpFrom atoms L R (phiPointLbFp w0 a atoms L) (phiPointLbFp w0 a atoms R) :=
            le_of_ble hSecB
          cases M.le_or_gt u (M.ratVal R) with
          | inl hu_le_R =>
            rw [← M.fpVal_S]
            exact M.le_trans (M.fpVal_mono hSecGe)
              (phiSecantLbFpFrom_sound M w0 a hw0 ha atoms hatoms hSec L R hL hR hLR u huL hu_le_R)
          | inr hR_lt_u =>
            exact checkFrom_sound M w0 a hw0 ha atoms hatoms hSec rest R hR hchk u (M.le_of_lt hR_lt_u) huR

theorem checkGrid_sound (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms)
    (hSec : SecantCurvatureHyp M w0 a atoms)
    (L : Q) (rest : List Q)
    (hchk : checkGrid w0 a atoms (L :: rest) = true) :
    ∀ (u : M.R), M.le (M.ratVal L) u → M.le u (M.ratVal (lastPt L rest)) →
      M.le M.one (phiW M w0 a atoms u) := by
  unfold checkGrid at hchk
  dsimp only at hchk
  cases hLposB : Nat.blt 0 L.2
  · rw [hLposB] at hchk; cases hchk
  · rw [hLposB] at hchk
    exact checkFrom_sound M w0 a hw0 ha atoms hatoms hSec rest L (lt_of_blt hLposB) hchk

def tailLbFp (w0 a : Q) (Umax : Nat) : Nat :=
  let eAU := expNegUbFp (qFpLo (qMul a (Umax, 1)))
  (w0.1 * (S - eAU)) / w0.2

theorem tailLbFp_sound (M : RealExpModel) (w0 a : Q) (hw0 : 0 < w0.2) (ha : 0 < a.2)
    (atoms : List CertAtom) (hatoms : allAtomsPos atoms) (Umax : Nat)
    (htail : S ≤ tailLbFp w0 a Umax) :
    ∀ (u : M.R), M.le (M.ofNat Umax) u → M.le M.one (phiW M w0 a atoms u) := by
  intro u huU
  have hu0 : M.le M.zero u := M.le_trans (M.ofNat_nonneg Umax) huU
  have haU_pos : 0 < (qMul a (Umax, 1)).2 := Nat.mul_pos ha Nat.zero_lt_one
  have haU_eq : M.ratVal (qMul a (Umax, 1)) = M.mul (M.ratVal a) (M.ofNat Umax) := by
    unfold qMul
    rw [M.ratVal_mul a (Umax, 1) ha Nat.zero_lt_one, M.ratVal_nat]
  have haU_le_au : M.le (M.mul (M.ratVal a) (M.ofNat Umax)) (M.mul (M.ratVal a) u) :=
    M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg a ha) huU
  have hfp_le : M.le (M.fpVal (qFpLo (qMul a (Umax, 1)))) (M.mul (M.ratVal a) u) := by
    apply M.le_trans _ haU_le_au
    rw [← haU_eq]
    exact M.qFpLo_sound (qMul a (Umax, 1)) haU_pos
  let eAU := expNegUbFp (qFpLo (qMul a (Umax, 1)))
  have heAU : M.le (M.expNeg (M.mul (M.ratVal a) u)) (M.fpVal eAU) :=
    expNegUbFp_sound M _ _ hfp_le
  have heAU_le : eAU ≤ S := expNegUbFp_le_S _
  have hsub : M.le (M.fpVal (S - eAU)) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u))) := by
    apply M.le_sub_of_add_le
    apply M.le_trans (M.add_le_add_left (M.fpVal (S - eAU)) heAU)
    rw [← M.fpVal_add, Nat.sub_add_cancel heAU_le, M.fpVal_S]
    exact M.le_refl M.one
  have hbox : M.le M.one (M.mul (M.ratVal w0) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u)))) := by
    have h1 : M.le (M.fpVal S) (M.mul (M.ratVal w0) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u)))) :=
      M.le_trans (M.fpVal_mono htail)
        (M.le_trans (M.fp_rat_floor_mul_sound w0 hw0 (S - eAU))
          (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg w0 hw0) hsub))
    rw [M.fpVal_S] at h1
    exact h1
  unfold phiW
  have h0 := M.add_le_add_left (M.mul (M.ratVal w0) (M.sub M.one (M.expNeg (M.mul (M.ratVal a) u))))
    (atomSumR_nonneg M u hu0 atoms hatoms)
  rw [M.add_zero] at h0
  exact M.le_trans hbox h0

/-! ## Part 6: Embedded K=5 Certificate (`cert_20c_buser.json`) & Kernel Verification -/

def certW0 : Q := (500551, 500000)
def certA : Q := (1679, 500000)
def certSqrtAUbFp : Nat := 57948252778
def certUmax : Nat := 2029

def certAtoms : List CertAtom := [
  ⟨(45303, 100000), (1329263, 1000000), 1485718457861⟩,
  ⟨(881, 10000), (121503, 1000000), 3369085602647⟩,
  ⟨(2707, 100000), (29373, 1000000), 6077932493144⟩,
  ⟨(99, 10000), (577, 62500), 10050378152593⟩,
  ⟨(441, 100000), (111, 40000), 15058465048421⟩
]

def certGrid0 : List Q := [
  (1, 1), (5, 2), (35, 8), (1203, 200), (33, 4), (391, 40),
  (427, 40), (447, 40), (467, 40), (477, 40), (61, 5), (499, 40),
  (51, 4), (533, 40), (291, 20), (691, 40), (95, 4), (653, 20),
  (155, 4), (339, 8), (46, 1), (48, 1), (251, 5), (262, 5),
  (268, 5)
]

def certGrid1 : List Q := [
  (268, 5), (274, 5), (286, 5), (299, 5), (313, 5), (342, 5),
  (374, 5), (444, 5), (527, 5), (576, 5), (126, 1), (689, 5),
  (721, 5), (754, 5), (789, 5), (807, 5), (165, 1), (844, 5),
  (863, 5), (883, 5), (903, 5), (924, 5), (189, 1), (989, 5),
  (207, 1)
]

def certGrid2 : List Q := [
  (207, 1), (226, 1), (247, 1), (270, 1), (295, 1), (322, 1),
  (352, 1), (385, 1), (403, 1), (421, 1), (440, 1), (450, 1),
  (460, 1), (470, 1), (481, 1), (486, 1), (491, 1), (496, 1),
  (501, 1), (506, 1), (511, 1), (516, 1), (522, 1), (534, 1),
  (546, 1)
]

def certGrid3 : List Q := [
  (546, 1), (558, 1), (571, 1), (597, 1), (624, 1), (653, 1),
  (683, 1), (715, 1), (782, 1), (855, 1), (928, 1), (996, 1),
  (1060, 1), (1120, 1), (1176, 1), (1229, 1), (1279, 1), (1325, 1),
  (1369, 1), (1410, 1), (1487, 1), (1554, 1), (1672, 1), (1850, 1),
  (2029, 1)
]

def certGridFull : List Q := [
  (1, 1), (5, 2), (35, 8), (1203, 200), (33, 4), (391, 40),
  (427, 40), (447, 40), (467, 40), (477, 40), (61, 5), (499, 40),
  (51, 4), (533, 40), (291, 20), (691, 40), (95, 4), (653, 20),
  (155, 4), (339, 8), (46, 1), (48, 1), (251, 5), (262, 5),
  (268, 5), (274, 5), (286, 5), (299, 5), (313, 5), (342, 5),
  (374, 5), (444, 5), (527, 5), (576, 5), (126, 1), (689, 5),
  (721, 5), (754, 5), (789, 5), (807, 5), (165, 1), (844, 5),
  (863, 5), (883, 5), (903, 5), (924, 5), (189, 1), (989, 5),
  (207, 1), (226, 1), (247, 1), (270, 1), (295, 1), (322, 1),
  (352, 1), (385, 1), (403, 1), (421, 1), (440, 1), (450, 1),
  (460, 1), (470, 1), (481, 1), (486, 1), (491, 1), (496, 1),
  (501, 1), (506, 1), (511, 1), (516, 1), (522, 1), (534, 1),
  (546, 1), (558, 1), (571, 1), (597, 1), (624, 1), (653, 1),
  (683, 1), (715, 1), (782, 1), (855, 1), (928, 1), (996, 1),
  (1060, 1), (1120, 1), (1176, 1), (1229, 1), (1279, 1), (1325, 1),
  (1369, 1), (1410, 1), (1487, 1), (1554, 1), (1672, 1), (1850, 1),
  (2029, 1)
]

theorem cert_grid_reconstruct :
    certGrid0 ++ certGrid1.tail ++ certGrid2.tail ++ certGrid3.tail = certGridFull := by rfl

theorem cert_atoms_pos : allAtomsPos certAtoms := by
  unfold certAtoms allAtomsPos
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, True.intro⟩

/- Kernel-checked (`by rfl`, zero `native_decide`, zero axioms!) verification of all 96 intervals
   split into 4 contiguous 24-interval chunks covering `[1, 268/5]`, `[268/5, 207]`,
   `[207, 546]`, and `[546, 2029]`, plus exact tail certification for `u ≥ 2029`. -/
set_option maxRecDepth 2048 in
theorem cert_grid0_ok : checkGrid certW0 certA certAtoms certGrid0 = true := by rfl
set_option maxRecDepth 2048 in
theorem cert_grid1_ok : checkGrid certW0 certA certAtoms certGrid1 = true := by rfl
set_option maxRecDepth 2048 in
theorem cert_grid2_ok : checkGrid certW0 certA certAtoms certGrid2 = true := by rfl
set_option maxRecDepth 2048 in
theorem cert_grid3_ok : checkGrid certW0 certA certAtoms certGrid3 = true := by rfl
theorem cert_tail_val : tailLbFp certW0 certA certUmax = 1000001819040 := by rfl
theorem cert_tail_ok : Nat.ble S (tailLbFp certW0 certA certUmax) = true := by rfl

/-- MASTER QUANTIFIED UNIVERSAL THEOREM (Theorem 2 Certificate Soundness):
    For EVERY `u ≥ 1` in any `RealExpModel` satisfying the 2nd-order secant-curvature
    property of `Φ_w`, we have `Φ_w(u) ≥ 1`. -/
theorem cert_phi_ge_one (M : RealExpModel)
    (hSec : SecantCurvatureHyp M certW0 certA certAtoms) :
    ∀ u : M.R, M.le M.one u → M.le M.one (phiW M certW0 certA certAtoms u) := by
  intro u hu1
  have hw0 : 0 < certW0.2 := by decide
  have ha : 0 < certA.2 := by decide
  have h0 := checkGrid_sound M certW0 certA hw0 ha certAtoms cert_atoms_pos hSec
    (1, 1) certGrid0.tail cert_grid0_ok
  have h1 := checkGrid_sound M certW0 certA hw0 ha certAtoms cert_atoms_pos hSec
    (268, 5) certGrid1.tail cert_grid1_ok
  have h2 := checkGrid_sound M certW0 certA hw0 ha certAtoms cert_atoms_pos hSec
    (207, 1) certGrid2.tail cert_grid2_ok
  have h3 := checkGrid_sound M certW0 certA hw0 ha certAtoms cert_atoms_pos hSec
    (546, 1) certGrid3.tail cert_grid3_ok
  have htail := tailLbFp_sound M certW0 certA hw0 ha certAtoms cert_atoms_pos certUmax
    (le_of_ble cert_tail_ok)
  have he0 : lastPt (1, 1) certGrid0.tail = (268, 5) := by rfl
  have he1 : lastPt (268, 5) certGrid1.tail = (207, 1) := by rfl
  have he2 : lastPt (207, 1) certGrid2.tail = (546, 1) := by rfl
  have he3 : lastPt (546, 1) certGrid3.tail = (certUmax, 1) := by rfl
  rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
  cases M.le_or_gt u (M.ratVal (268, 5)) with
  | inl hu0 => exact h0 u (by rw [M.ratVal_one]; exact hu1) hu0
  | inr hu0 =>
    cases M.le_or_gt u (M.ratVal (207, 1)) with
    | inl hu1b => exact h1 u (M.le_of_lt hu0) hu1b
    | inr hu1b =>
      cases M.le_or_gt u (M.ratVal (546, 1)) with
      | inl hu2b => exact h2 u (M.le_of_lt hu1b) hu2b
      | inr hu2b =>
        cases M.le_or_gt u (M.ratVal (certUmax, 1)) with
        | inl hu3b => exact h3 u (M.le_of_lt hu2b) hu3b
        | inr hu3b =>
          rw [M.ratVal_nat] at hu3b
          exact htail u (M.le_of_lt hu3b)

/-! ### Exact Square-Root Witnesses & Integral Bound `I(w) ≤ 2813388248674 / 10^12` -/

def checkAtomSqrts : List CertAtom → Bool
  | [] => true
  | atom :: rest =>
    Nat.ble (atom.s.2 * S * S) (atom.invSqrtUbFp * atom.invSqrtUbFp * atom.s.1) &&
    checkAtomSqrts rest

def certAtomsIntegralFp : List CertAtom → Nat
  | [] => 0
  | atom :: rest => ceilDiv (atom.c.1 * atom.invSqrtUbFp) atom.c.2 + certAtomsIntegralFp rest

def certIUbFp : Nat :=
  ceilDiv (2 * certW0.1 * certSqrtAUbFp) certW0.2 + certAtomsIntegralFp certAtoms

theorem cert_sqrt_a_ok :
    Nat.ble (certA.1 * S * S) (certSqrtAUbFp * certSqrtAUbFp * certA.2) = true := by rfl
theorem cert_atoms_sqrts_ok : checkAtomSqrts certAtoms = true := by rfl
theorem cert_I_ub_val : certIUbFp = 2813388248674 := by rfl

/-- Soundness of `sqrt_a` witness: any `r_a ≥ 0` with `r_a^2 = a` satisfies `r_a ≤ fpVal certSqrtAUbFp`. -/
theorem sqrt_a_sound (M : RealExpModel) (r_a : M.R)
    (hra0 : M.le M.zero r_a) (hra2 : M.mul r_a r_a = M.ratVal certA) :
    M.le r_a (M.fpVal certSqrtAUbFp) := by
  apply M.le_of_sq_le_sq hra0 (M.fpVal_nonneg certSqrtAUbFp)
  rw [hra2]
  have ha2 : 0 < certA.2 := by decide
  have hnat : certA.1 * S * S ≤ certSqrtAUbFp * certSqrtAUbFp * certA.2 :=
    le_of_ble cert_sqrt_a_ok
  apply M.le_of_mul_le_mul_right (M.ofNat_pos ha2)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.mul (M.ratVal certA) (M.ofNat certA.2)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (certA.1 * S * S) := by
    rw [M.ratVal_mul_den certA ha2, ← M.ofNat_mul, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.mul (M.mul (M.fpVal certSqrtAUbFp) (M.fpVal certSqrtAUbFp))
                                 (M.ofNat certA.2)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (certSqrtAUbFp * certSqrtAUbFp * certA.2) := by
    have hfp := M.fpVal_mul_S certSqrtAUbFp
    calc M.mul (M.mul (M.mul (M.mul (M.fpVal certSqrtAUbFp) (M.fpVal certSqrtAUbFp))
                             (M.ofNat certA.2)) (M.ofNat S)) (M.ofNat S)
        = M.mul (M.mul (M.mul (M.fpVal certSqrtAUbFp) (M.ofNat S))
                       (M.mul (M.fpVal certSqrtAUbFp) (M.ofNat S))) (M.ofNat certA.2) := by
          rw [M.mul_comm (M.mul (M.fpVal certSqrtAUbFp) (M.fpVal certSqrtAUbFp)) (M.ofNat certA.2),
              M.mul_assoc (M.ofNat certA.2), M.mul_assoc (M.ofNat certA.2),
              M.mul_comm (M.ofNat certA.2),
              M.mul_assoc (M.fpVal certSqrtAUbFp) (M.fpVal certSqrtAUbFp),
              M.mul_comm (M.fpVal certSqrtAUbFp) (M.mul (M.fpVal certSqrtAUbFp) (M.ofNat S)),
              M.mul_assoc (M.mul (M.fpVal certSqrtAUbFp) (M.ofNat S))]
      _ = M.ofNat (certSqrtAUbFp * certSqrtAUbFp * certA.2) := by
          rw [hfp, ← M.ofNat_mul, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le hnat

/-- Soundness of `1 / sqrt(s)` witness: any `r ≥ 0` with `r^2 * s = 1` satisfies `r ≤ fpVal invUb`. -/
theorem inv_sqrt_sound (M : RealExpModel) (s : Q) (hs1 : 0 < s.1) (hs2 : 0 < s.2)
    (invUb : Nat) (hnat : s.2 * S * S ≤ invUb * invUb * s.1)
    (r : M.R) (hr0 : M.le M.zero r) (hr2 : M.mul (M.mul r r) (M.ratVal s) = M.one) :
    M.le r (M.fpVal invUb) := by
  apply M.le_of_sq_le_sq hr0 (M.fpVal_nonneg invUb)
  apply M.le_of_mul_le_mul_right (M.ratVal_pos s hs1 hs2)
  rw [hr2]
  apply M.le_of_mul_le_mul_right (M.ofNat_pos hs2)
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  apply M.le_of_mul_le_mul_right M.ofNat_S_pos
  have lhs : M.mul (M.mul (M.mul M.one (M.ofNat s.2)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (s.2 * S * S) := by
    rw [M.one_mul, ← M.ofNat_mul, ← M.ofNat_mul]
  have rhs : M.mul (M.mul (M.mul (M.mul (M.mul (M.fpVal invUb) (M.fpVal invUb)) (M.ratVal s))
                                 (M.ofNat s.2)) (M.ofNat S)) (M.ofNat S) =
      M.ofNat (invUb * invUb * s.1) := by
    rw [M.mul_assoc (M.mul (M.fpVal invUb) (M.fpVal invUb)) (M.ratVal s) (M.ofNat s.2),
        M.ratVal_mul_den s hs2]
    have hfp := M.fpVal_mul_S invUb
    calc M.mul (M.mul (M.mul (M.mul (M.fpVal invUb) (M.fpVal invUb)) (M.ofNat s.1)) (M.ofNat S)) (M.ofNat S)
        = M.mul (M.mul (M.mul (M.fpVal invUb) (M.ofNat S))
                       (M.mul (M.fpVal invUb) (M.ofNat S))) (M.ofNat s.1) := by
          rw [M.mul_comm (M.mul (M.fpVal invUb) (M.fpVal invUb)) (M.ofNat s.1),
              M.mul_assoc (M.ofNat s.1), M.mul_assoc (M.ofNat s.1),
              M.mul_comm (M.ofNat s.1),
              M.mul_assoc (M.fpVal invUb) (M.fpVal invUb),
              M.mul_comm (M.fpVal invUb) (M.mul (M.fpVal invUb) (M.ofNat S)),
              M.mul_assoc (M.mul (M.fpVal invUb) (M.ofNat S))]
      _ = M.ofNat (invUb * invUb * s.1) := by
          rw [hfp, ← M.ofNat_mul, ← M.ofNat_mul]
  rw [lhs, rhs]
  exact M.ofNat_le hnat

/-- End-to-end integral soundness: for ANY nonnegative `r_a, r_1, ..., r_5` satisfying
    `r_a^2 = a` and `r_k^2 * s_k = 1`, the Buser weight integral
    `I(w) = 2 w_0 r_a + ∑_{k=1}^5 c_k r_k` satisfies `I(w) ≤ fpVal certIUbFp = 2813388248674 / 10^12`. -/
theorem cert_integral_sound (M : RealExpModel)
    (r_a r1 r2 r3 r4 r5 : M.R)
    (hra0 : M.le M.zero r_a) (hra2 : M.mul r_a r_a = M.ratVal certA)
    (hr10 : M.le M.zero r1) (hr12 : M.mul (M.mul r1 r1) (M.ratVal (45303, 100000)) = M.one)
    (hr20 : M.le M.zero r2) (hr22 : M.mul (M.mul r2 r2) (M.ratVal (881, 10000)) = M.one)
    (hr30 : M.le M.zero r3) (hr32 : M.mul (M.mul r3 r3) (M.ratVal (2707, 100000)) = M.one)
    (hr40 : M.le M.zero r4) (hr42 : M.mul (M.mul r4 r4) (M.ratVal (99, 10000)) = M.one)
    (hr50 : M.le M.zero r5) (hr52 : M.mul (M.mul r5 r5) (M.ratVal (441, 100000)) = M.one) :
    M.le (M.add (M.mul (M.mul (M.ofNat 2) (M.ratVal certW0)) r_a)
         (M.add (M.mul (M.ratVal (1329263, 1000000)) r1)
         (M.add (M.mul (M.ratVal (121503, 1000000)) r2)
         (M.add (M.mul (M.ratVal (29373, 1000000)) r3)
         (M.add (M.mul (M.ratVal (577, 62500)) r4)
                (M.mul (M.ratVal (111, 40000)) r5))))))
         (M.fpVal certIUbFp) := by
  have ha_le : M.le r_a (M.fpVal certSqrtAUbFp) := sqrt_a_sound M r_a hra0 hra2
  have h1_le : M.le r1 (M.fpVal 1485718457861) :=
    inv_sqrt_sound M (45303, 100000) (by decide) (by decide) 1485718457861 (by decide) r1 hr10 hr12
  have h2_le : M.le r2 (M.fpVal 3369085602647) :=
    inv_sqrt_sound M (881, 10000) (by decide) (by decide) 3369085602647 (by decide) r2 hr20 hr22
  have h3_le : M.le r3 (M.fpVal 6077932493144) :=
    inv_sqrt_sound M (2707, 100000) (by decide) (by decide) 6077932493144 (by decide) r3 hr30 hr32
  have h4_le : M.le r4 (M.fpVal 10050378152593) :=
    inv_sqrt_sound M (99, 10000) (by decide) (by decide) 10050378152593 (by decide) r4 hr40 hr42
  have h5_le : M.le r5 (M.fpVal 15058465048421) :=
    inv_sqrt_sound M (441, 100000) (by decide) (by decide) 15058465048421 (by decide) r5 hr50 hr52
  have ht0 : M.le (M.mul (M.mul (M.ofNat 2) (M.ratVal certW0)) r_a)
                  (M.fpVal (ceilDiv (2 * certW0.1 * certSqrtAUbFp) certW0.2)) := by
    have h2w0 : M.mul (M.ofNat 2) (M.ratVal certW0) = M.ratVal (2 * certW0.1, certW0.2) := by
      have h2 := M.ratVal_mul (2, 1) certW0 (by decide) (by decide)
      rw [M.ratVal_nat 2] at h2
      have h1d : 1 * certW0.2 = certW0.2 := Nat.one_mul _
      rw [h1d] at h2
      exact h2.symm
    rw [h2w0]
    exact M.le_trans
      (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg _ (by decide)) ha_le)
      (M.fp_rat_ceil_mul_sound (2 * certW0.1, certW0.2) (by decide) certSqrtAUbFp)
  have ht1 := M.le_trans
    (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg (1329263, 1000000) (by decide)) h1_le)
    (M.fp_rat_ceil_mul_sound (1329263, 1000000) (by decide) 1485718457861)
  have ht2 := M.le_trans
    (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg (121503, 1000000) (by decide)) h2_le)
    (M.fp_rat_ceil_mul_sound (121503, 1000000) (by decide) 3369085602647)
  have ht3 := M.le_trans
    (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg (29373, 1000000) (by decide)) h3_le)
    (M.fp_rat_ceil_mul_sound (29373, 1000000) (by decide) 6077932493144)
  have ht4 := M.le_trans
    (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg (577, 62500) (by decide)) h4_le)
    (M.fp_rat_ceil_mul_sound (577, 62500) (by decide) 10050378152593)
  have ht5 := M.le_trans
    (M.mul_le_mul_of_nonneg_left _ (M.ratVal_nonneg (111, 40000) (by decide)) h5_le)
    (M.fp_rat_ceil_mul_sound (111, 40000) (by decide) 15058465048421)
  have hsum := M.add_le_add ht0 (M.add_le_add ht1 (M.add_le_add ht2 (M.add_le_add ht3 (M.add_le_add ht4 ht5))))
  have hval :
      ceilDiv (2 * certW0.1 * certSqrtAUbFp) certW0.2 +
      (ceilDiv (1329263 * 1485718457861) 1000000 +
      (ceilDiv (121503 * 3369085602647) 1000000 +
      (ceilDiv (29373 * 6077932493144) 1000000 +
      (ceilDiv (577 * 10050378152593) 62500 +
       ceilDiv (111 * 15058465048421) 40000)))) = certIUbFp := by rfl
  rw [← hval, M.fpVal_add, M.fpVal_add, M.fpVal_add, M.fpVal_add, M.fpVal_add]
  exact hsum

/-! ### Exact Headline Bounds & Calibration Inequalities (Kernel-Checked `by rfl` + Lifted to `RealExpModel`) -/

def C_P_BK2026 : Q := (25, 1)
def C_P_KLS14 : Q := (13810833, 1000000)

-- Theorem 2 exact rational inequalities (all squared / denominators cleared, checked by kernel `rfl`)
theorem thm2_C_buser_lt_25195_nat :
    Nat.blt (certIUbFp * certIUbFp * piLb.2 * 10000) (25195 * piLb.1 * S * S) = true := by rfl

theorem thm2_C_20c_BK2026_lt_79365_nat :
    Nat.blt (certIUbFp * certIUbFp * C_P_BK2026.1 * piLb.2 * 10000 * 10000)
            (79365 * 79365 * C_P_BK2026.2 * piLb.1 * S * S) = true := by rfl

theorem thm2_C_20c_KLS14_lt_58989_nat :
    Nat.blt (certIUbFp * certIUbFp * C_P_KLS14.1 * piLb.2 * 10000 * 10000)
            (58989 * 58989 * C_P_KLS14.2 * piLb.1 * S * S) = true := by rfl

-- Theorem 1 (closed-form 8 / π) exact rational inequalities
theorem thm1_C_buser_lt_25465_nat :
    Nat.blt (8 * piLb.2 * 10000) (25465 * piLb.1) = true := by rfl

theorem thm1_C_20c_BK2026_lt_79789_nat :
    Nat.blt (8 * C_P_BK2026.1 * piLb.2 * 10000 * 10000)
            (79789 * 79789 * C_P_BK2026.2 * piLb.1) = true := by rfl

theorem thm1_C_20c_KLS14_lt_59304_nat :
    Nat.blt (8 * C_P_KLS14.1 * piLb.2 * 10000 * 10000)
            (59304 * 59304 * C_P_KLS14.2 * piLb.1) = true := by rfl

-- Calibration hierarchy: 1D Uniform π^2/4 < Thm 2 (2.5195) < Thm 1 (8/π) < π
theorem calibration_unif_lt_thm2_nat :
    Nat.blt (piUb.1 * piUb.1 * 10000) (4 * 25195 * piUb.2 * piUb.2) = true := by rfl

theorem calibration_thm2_lt_thm1_nat :
    Nat.blt (25195 * piUb.1) (8 * 10000 * piUb.2) = true := by rfl

theorem calibration_thm1_lt_pi_nat :
    Nat.blt (8 * piLb.2 * piLb.2) (piLb.1 * piLb.1) = true := by rfl

/-- Lifted Theorem 2 headline bound in any `RealExpModel`:
    if `0 ≤ I ≤ fpVal certIUbFp` and `piLb < pi`, then `I^2 < (25195/10000) * pi`. -/
theorem thm2_C_buser_lt_25195 (M : RealExpModel) (Ival piVal : M.R)
    (hI0 : M.le M.zero Ival) (hIub : M.le Ival (M.fpVal certIUbFp))
    (hpi : M.lt (M.ratVal piLb) piVal) :
    M.lt (M.mul Ival Ival) (M.mul (M.ratVal (25195, 10000)) piVal) := by
  have hsq : M.le (M.mul Ival Ival) (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) :=
    M.mul_le_mul hIub hIub hI0 (M.fpVal_nonneg certIUbFp)
  have hpi_lt : M.lt (M.mul (M.ratVal (25195, 10000)) (M.ratVal piLb))
                     (M.mul (M.ratVal (25195, 10000)) piVal) :=
    M.mul_lt_mul_of_pos_left _ (M.ratVal_pos (25195, 10000) (by decide) (by decide)) hpi
  have hmid : M.lt (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp))
                   (M.mul (M.ratVal (25195, 10000)) (M.ratVal piLb)) := by
    have h1 : M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp) =
        M.ratVal (certIUbFp * certIUbFp, S * S) := by
      unfold RealExpModel.fpVal
      exact (M.ratVal_mul (certIUbFp, S) (certIUbFp, S) S_pos S_pos).symm
    have h2 : M.mul (M.ratVal (25195, 10000)) (M.ratVal piLb) =
        M.ratVal (25195 * piLb.1, 10000 * piLb.2) :=
      (M.ratVal_mul (25195, 10000) piLb (by decide) (by decide)).symm
    rw [h1, h2]
    apply M.ratVal_lt _ _ (Nat.mul_pos S_pos S_pos) (by decide)
    have hnat := lt_of_blt thm2_C_buser_lt_25195_nat
    have hl : certIUbFp * certIUbFp * (10000 * piLb.2) =
        certIUbFp * certIUbFp * piLb.2 * 10000 := by
      rw [Nat.mul_comm 10000 piLb.2, ← Nat.mul_assoc]
    have hr : 25195 * piLb.1 * (S * S) = 25195 * piLb.1 * S * S := by
      rw [← Nat.mul_assoc]
    rw [hl, hr]
    exact hnat
  exact M.lt_of_le_of_lt hsq (M.lt_of_lt_of_le hmid (M.le_of_lt hpi_lt))

/-- Lifted Theorem 2 + `[BK2026]` (`C_P ≤ 25`):
    `I^2 * 25 < (79365/10000)^2 * pi` (hence `C_20c < 7.9365`). -/
theorem thm2_C_20c_BK2026_lt_79365 (M : RealExpModel) (Ival piVal : M.R)
    (hI0 : M.le M.zero Ival) (hIub : M.le Ival (M.fpVal certIUbFp))
    (hpi : M.lt (M.ratVal piLb) piVal) :
    M.lt (M.mul (M.mul Ival Ival) (M.ratVal C_P_BK2026))
         (M.mul (M.mul (M.ratVal (79365, 10000)) (M.ratVal (79365, 10000))) piVal) := by
  have hsq : M.le (M.mul (M.mul Ival Ival) (M.ratVal C_P_BK2026))
                  (M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_BK2026)) :=
    M.mul_le_mul_of_nonneg_right _ (M.ratVal_nonneg C_P_BK2026 (by decide))
      (M.mul_le_mul hIub hIub hI0 (M.fpVal_nonneg certIUbFp))
  have hpi_lt : M.lt (M.mul (M.mul (M.ratVal (79365, 10000)) (M.ratVal (79365, 10000))) (M.ratVal piLb))
                     (M.mul (M.mul (M.ratVal (79365, 10000)) (M.ratVal (79365, 10000))) piVal) :=
    M.mul_lt_mul_of_pos_left _
      (M.mul_pos (M.ratVal_pos (79365, 10000) (by decide) (by decide))
                 (M.ratVal_pos (79365, 10000) (by decide) (by decide))) hpi
  have hmid : M.lt (M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_BK2026))
                   (M.mul (M.mul (M.ratVal (79365, 10000)) (M.ratVal (79365, 10000))) (M.ratVal piLb)) := by
    have h1 : M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_BK2026) =
        M.ratVal (certIUbFp * certIUbFp * C_P_BK2026.1, S * S * C_P_BK2026.2) := by
      have ha : M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp) =
          M.ratVal (certIUbFp * certIUbFp, S * S) := by
        unfold RealExpModel.fpVal
        exact (M.ratVal_mul (certIUbFp, S) (certIUbFp, S) S_pos S_pos).symm
      rw [ha]
      exact (M.ratVal_mul (certIUbFp * certIUbFp, S * S) C_P_BK2026 (Nat.mul_pos S_pos S_pos) (by decide)).symm
    have h2 : M.mul (M.mul (M.ratVal (79365, 10000)) (M.ratVal (79365, 10000))) (M.ratVal piLb) =
        M.ratVal (79365 * 79365 * piLb.1, 10000 * 10000 * piLb.2) := by
      rw [← M.ratVal_mul (79365, 10000) (79365, 10000) (by decide) (by decide)]
      exact (M.ratVal_mul _ piLb (by decide) (by decide)).symm
    rw [h1, h2]
    apply M.ratVal_lt _ _ (Nat.mul_pos (Nat.mul_pos S_pos S_pos) (by decide)) (by decide)
    have hnat := lt_of_blt thm2_C_20c_BK2026_lt_79365_nat
    have hl : certIUbFp * certIUbFp * C_P_BK2026.1 * (10000 * 10000 * piLb.2) =
        certIUbFp * certIUbFp * C_P_BK2026.1 * piLb.2 * 10000 * 10000 := by
      rw [Nat.mul_comm (10000 * 10000) piLb.2, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc (certIUbFp * certIUbFp * C_P_BK2026.1 * piLb.2)]
    have hr : 79365 * 79365 * piLb.1 * (S * S * C_P_BK2026.2) =
        79365 * 79365 * C_P_BK2026.2 * piLb.1 * S * S := by
      rw [Nat.mul_comm (S * S) C_P_BK2026.2, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc (79365 * 79365) piLb.1 C_P_BK2026.2,
          Nat.mul_comm piLb.1 C_P_BK2026.2, ← Nat.mul_assoc (79365 * 79365)]
    rw [hl, hr]
    exact hnat
  exact M.lt_of_le_of_lt hsq (M.lt_of_lt_of_le hmid (M.le_of_lt hpi_lt))

/-- Lifted Theorem 2 + `KLS14` (`C_P ≤ 13810833/1000000`):
    `I^2 * (13810833/1000000) < (58989/10000)^2 * pi` (hence `C_20c < 5.8989`). -/
theorem thm2_C_20c_KLS14_lt_58989 (M : RealExpModel) (Ival piVal : M.R)
    (hI0 : M.le M.zero Ival) (hIub : M.le Ival (M.fpVal certIUbFp))
    (hpi : M.lt (M.ratVal piLb) piVal) :
    M.lt (M.mul (M.mul Ival Ival) (M.ratVal C_P_KLS14))
         (M.mul (M.mul (M.ratVal (58989, 10000)) (M.ratVal (58989, 10000))) piVal) := by
  have hsq : M.le (M.mul (M.mul Ival Ival) (M.ratVal C_P_KLS14))
                  (M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_KLS14)) :=
    M.mul_le_mul_of_nonneg_right _ (M.ratVal_nonneg C_P_KLS14 (by decide))
      (M.mul_le_mul hIub hIub hI0 (M.fpVal_nonneg certIUbFp))
  have hpi_lt : M.lt (M.mul (M.mul (M.ratVal (58989, 10000)) (M.ratVal (58989, 10000))) (M.ratVal piLb))
                     (M.mul (M.mul (M.ratVal (58989, 10000)) (M.ratVal (58989, 10000))) piVal) :=
    M.mul_lt_mul_of_pos_left _
      (M.mul_pos (M.ratVal_pos (58989, 10000) (by decide) (by decide))
                 (M.ratVal_pos (58989, 10000) (by decide) (by decide))) hpi
  have hmid : M.lt (M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_KLS14))
                   (M.mul (M.mul (M.ratVal (58989, 10000)) (M.ratVal (58989, 10000))) (M.ratVal piLb)) := by
    have h1 : M.mul (M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp)) (M.ratVal C_P_KLS14) =
        M.ratVal (certIUbFp * certIUbFp * C_P_KLS14.1, S * S * C_P_KLS14.2) := by
      have ha : M.mul (M.fpVal certIUbFp) (M.fpVal certIUbFp) =
          M.ratVal (certIUbFp * certIUbFp, S * S) := by
        unfold RealExpModel.fpVal
        exact (M.ratVal_mul (certIUbFp, S) (certIUbFp, S) S_pos S_pos).symm
      rw [ha]
      exact (M.ratVal_mul (certIUbFp * certIUbFp, S * S) C_P_KLS14 (Nat.mul_pos S_pos S_pos) (by decide)).symm
    have h2 : M.mul (M.mul (M.ratVal (58989, 10000)) (M.ratVal (58989, 10000))) (M.ratVal piLb) =
        M.ratVal (58989 * 58989 * piLb.1, 10000 * 10000 * piLb.2) := by
      rw [← M.ratVal_mul (58989, 10000) (58989, 10000) (by decide) (by decide)]
      exact (M.ratVal_mul _ piLb (by decide) (by decide)).symm
    rw [h1, h2]
    apply M.ratVal_lt _ _ (Nat.mul_pos (Nat.mul_pos S_pos S_pos) (by decide)) (by decide)
    have hnat := lt_of_blt thm2_C_20c_KLS14_lt_58989_nat
    have hl : certIUbFp * certIUbFp * C_P_KLS14.1 * (10000 * 10000 * piLb.2) =
        certIUbFp * certIUbFp * C_P_KLS14.1 * piLb.2 * 10000 * 10000 := by
      rw [Nat.mul_comm (10000 * 10000) piLb.2, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc (certIUbFp * certIUbFp * C_P_KLS14.1 * piLb.2)]
    have hr : 58989 * 58989 * piLb.1 * (S * S * C_P_KLS14.2) =
        58989 * 58989 * C_P_KLS14.2 * piLb.1 * S * S := by
      rw [Nat.mul_comm (S * S) C_P_KLS14.2, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc (58989 * 58989) piLb.1 C_P_KLS14.2,
          Nat.mul_comm piLb.1 C_P_KLS14.2, ← Nat.mul_assoc (58989 * 58989)]
    rw [hl, hr]
    exact hnat
  exact M.lt_of_le_of_lt hsq (M.lt_of_lt_of_le hmid (M.le_of_lt hpi_lt))

end KlsBuser20c

/-! ## Axiom Audits (All Must Show Zero Custom Axioms and Zero `sorryAx`) -/

#print axioms KlsBuser20c.cheeger_variance_nat
#print axioms KlsBuser20c.am_gm_buser_identity
#print axioms KlsBuser20c.am_gm_buser_ineq
#print axioms KlsBuser20c.pi_machin_lo_gt_piLb
#print axioms KlsBuser20c.pi_machin_hi_lt_piUb
#print axioms KlsBuser20c.expNegLbFp_sound
#print axioms KlsBuser20c.expNegUbFp_sound
#print axioms KlsBuser20c.phiSecantLbFpFrom_sound
#print axioms KlsBuser20c.cert_grid0_ok
#print axioms KlsBuser20c.cert_grid1_ok
#print axioms KlsBuser20c.cert_grid2_ok
#print axioms KlsBuser20c.cert_grid3_ok
#print axioms KlsBuser20c.cert_tail_ok
#print axioms KlsBuser20c.cert_phi_ge_one
#print axioms KlsBuser20c.sqrt_a_sound
#print axioms KlsBuser20c.inv_sqrt_sound
#print axioms KlsBuser20c.cert_I_ub_val
#print axioms KlsBuser20c.cert_integral_sound
#print axioms KlsBuser20c.thm2_C_buser_lt_25195
#print axioms KlsBuser20c.thm2_C_20c_BK2026_lt_79365
#print axioms KlsBuser20c.thm2_C_20c_KLS14_lt_58989
#print axioms KlsBuser20c.thm1_C_buser_lt_25465_nat
#print axioms KlsBuser20c.thm1_C_20c_BK2026_lt_79789_nat
#print axioms KlsBuser20c.thm1_C_20c_KLS14_lt_59304_nat
#print axioms KlsBuser20c.calibration_unif_lt_thm2_nat
#print axioms KlsBuser20c.calibration_thm2_lt_thm1_nat
#print axioms KlsBuser20c.calibration_thm1_lt_pi_nat
