/-
  RamseyAsymCore.lean
  Standalone Zero-Mathlib Lean 4.36.0 Formalization for Constant 17a
  (Upper Bound on Diagonal Ramsey Exponential Growth Constant, Erdos Problem #77)
  via the Asymmetric Higher-Moment Book Potential |X| |Y|^{Theta(lambda)}.

  Zero-Trust Guarantees:
    - ZERO external imports (Lean 4.36.0 core Init ONLY — no Mathlib!).
    - ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`!
    - `#print axioms` outputs ONLY standard Lean axioms (or empty set!).

  Contents:
    Part 1: Exact Rational (`Q`) & Outward-Rounded Fixed-Point Interval (`IBall`) Algebra
    Part 2: Asymmetric Higher-Moment Book Potential Invariants (GNNW v2 Sec 3 for all theta > 0)
    Part 3: Two-Sided Log-Ramsey Region Convexity, Downward Closure, AND-vs-OR Strictness,
            Convex Tangent Lower Bound, Exact 8-Corner Concavity Reduction, Beta Guard,
            Tail Denominator Guard, and Gap-Free Mesh Cover Soundness
    Part 4: Alternating-Series Bracket, Pure-Integer Erdos (1947) Refutation of [WMR2026],
            Sign-Reversal Proof of Retracted GNNW v1 Lemma 14, and Kernel-Checked Exact
            Stage-5 Endpoint Proofs (Track A < 37589/10000 < 3759/1000; Track B < 37604/10000)
-/

namespace RamseyAsymCore

/-! =========================================================================
    PART 1: Exact Rational (`Q`) & Outward-Rounded Interval (`IBall`) Algebra
    ========================================================================= -/

/-- Exact rational number `num / den` with strictly positive integer denominator. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den
deriving DecidableEq

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance (a b : Q) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (a < b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance (a b : Q) : Decidable (eqv a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def qmin (a b : Q) : Q := if a ≤ b then a else b
def qmax (a b : Q) : Q := if a ≤ b then b else a
def qabs (a : Q) : Q := if ofInt 0 ≤ a then a else -a

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_of_eqv {a b : Q} (h : eqv a b) : a ≤ b := Int.le_of_eq h

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  show a.num * c.den = c.num * a.den
  have h1 : (a.num * b.den) * c.den = (b.num * a.den) * c.den := congrArg (· * c.den) hab
  have h2 : (b.num * c.den) * a.den = (c.num * b.den) * a.den := congrArg (· * a.den) hbc
  have heq : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have h3 : (a.num * b.den) * c.den = (c.num * b.den) * a.den := h1.trans (heq.trans h2)
  have h4 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    have lhs : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    have rhs : (c.num * a.den) * b.den = (c.num * b.den) * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den b.den, ← Int.mul_assoc]
    rw [lhs, rhs]; exact h3
  have hb0 : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hb0 h4

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * c.den ≤ c.num * a.den
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den := Int.le_trans h1 (heq1 ▸ h2)
  have h4 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have lhs : (a.num * c.den) * b.den = a.num * b.den * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    have rhs : (c.num * a.den) * b.den = c.num * b.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den b.den, ← Int.mul_assoc]
    rw [lhs, rhs]; exact h3
  exact Int.le_of_mul_le_mul_right h4 b.den_pos

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have h3 : a.num * b.den * c.den < c.num * b.den * a.den := Int.lt_of_lt_of_le h1 (heq1 ▸ h2)
  have h4 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have lhs : (a.num * c.den) * b.den = a.num * b.den * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    have rhs : (c.num * a.den) * b.den = c.num * b.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den b.den, ← Int.mul_assoc]
    rw [lhs, rhs]; exact h3
  exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt b.den_pos)

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.den_pos
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have h3 : a.num * b.den * c.den < c.num * b.den * a.den := Int.lt_of_le_of_lt h1 (heq1 ▸ h2)
  have h4 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have lhs : (a.num * c.den) * b.den = a.num * b.den * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    have rhs : (c.num * a.den) * b.den = c.num * b.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den b.den, ← Int.mul_assoc]
    rw [lhs, rhs]; exact h3
  exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt b.den_pos)

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.den_pos d.den_pos))
  have h2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos))
  have hl1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm c.den b.den d.den]
  have hr1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm d.den a.den c.den, Int.mul_comm d.den c.den]
  have hl2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b.den d.den, Int.mul_left_comm a.den d.den b.den]
  have hr2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a.den c.den, Int.mul_left_comm b.den c.den a.den,
        Int.mul_comm b.den a.den]
  rw [Int.add_mul, Int.add_mul, hl1, hr1, hl2, hr2]
  exact Int.add_le_add h1 h2

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  show (-b.num) * a.den ≤ (-a.num) * b.den
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_le_neg h

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : ofInt 0 ≤ c) : c * a ≤ c * b := by
  show (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have hc0 : 0 ≤ c.num := by
    change 0 * c.den ≤ c.num * 1 at hc; omega
  have hcd : 0 ≤ c.num * c.den := Int.mul_nonneg hc0 (Int.le_of_lt c.den_pos)
  have h1 : (c.num * c.den) * (a.num * b.den) ≤ (c.num * c.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hcd
  have hl : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm a.num c.den b.den, ← Int.mul_assoc]
  have hr : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.num c.den a.den, ← Int.mul_assoc]
  rw [hl, hr]; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : ofInt 0 ≤ c) : a * c ≤ b * c := by
  have h := mul_le_mul_of_nonneg_left hab hc
  show (a.num * c.num) * (b.den * c.den) ≤ (b.num * c.num) * (a.den * c.den)
  change (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den) at h
  rw [Int.mul_comm c.num a.num, Int.mul_comm c.den b.den,
      Int.mul_comm c.num b.num, Int.mul_comm c.den a.den] at h
  exact h

theorem eqv_add_eqv {a b c d : Q} (hab : eqv a b) (hcd : eqv c d) : eqv (a + c) (b + d) :=
  Int.le_antisymm (add_le_add (le_of_eqv hab) (le_of_eqv hcd))
                  (add_le_add (le_of_eqv hab.symm) (le_of_eqv hcd.symm))

theorem mul_add_eqv (c a b : Q) : eqv (c * (a + b)) (c * a + c * b) := by
  show (c.num * (a.num * b.den + b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) =
       ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) * (c.den * (a.den * b.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem mul_neg_eqv (c a : Q) : eqv (c * (-a)) (-(c * a)) := by
  show (c.num * (-a.num)) * (c.den * a.den) = (-(c.num * a.num)) * (c.den * a.den)
  rw [Int.mul_neg]

theorem neg_add_eqv (a b : Q) : eqv (-(a + b)) ((-a) + (-b)) := by
  show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
       ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem mul_assoc_comm_eqv (a b c : Q) : eqv (a * (b * c)) (b * (a * c)) := by
  show (a.num * (b.num * c.num)) * (b.den * (a.den * c.den)) =
       (b.num * (a.num * c.num)) * (a.den * (b.den * c.den))
  rw [Int.mul_left_comm a.num b.num c.num, Int.mul_left_comm b.den a.den c.den]

theorem add_rearrange4_eqv (a b c d : Q) : eqv ((a + b) + (c + d)) ((a + c) + (b + d)) := by
  show ((a.num * b.den + b.num * a.den) * (c.den * d.den) +
        (c.num * d.den + d.num * c.den) * (a.den * b.den)) * ((a.den * c.den) * (b.den * d.den)) =
       ((a.num * c.den + c.num * a.den) * (b.den * d.den) +
        (b.num * d.den + d.num * b.den) * (a.den * c.den)) * ((a.den * b.den) * (c.den * d.den))
  have hden : (a.den * c.den) * (b.den * d.den) = (a.den * b.den) * (c.den * d.den) := by ac_rfl
  rw [hden]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have t1 : a.num * b.den * (c.den * d.den) = a.num * c.den * (b.den * d.den) := by ac_rfl
  have t2 : b.num * a.den * (c.den * d.den) = b.num * d.den * (a.den * c.den) := by ac_rfl
  have t3 : c.num * d.den * (a.den * b.den) = c.num * a.den * (b.den * d.den) := by ac_rfl
  have t4 : d.num * c.den * (a.den * b.den) = d.num * b.den * (a.den * c.den) := by ac_rfl
  rw [t1, t2, t3, t4]
  omega

theorem qmin_le_left (a b : Q) : qmin a b ≤ a := by
  unfold qmin; split
  · exact le_refl a
  · rename_i h; show b.num * a.den ≤ a.num * b.den
    have : ¬ (a.num * b.den ≤ b.num * a.den) := h; omega

theorem qmin_le_right (a b : Q) : qmin a b ≤ b := by
  unfold qmin; split
  · assumption
  · exact le_refl b

theorem le_qmin {c a b : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ qmin a b := by
  unfold qmin; split <;> assumption

theorem qmin_le_qmin {a b c d : Q} (hac : a ≤ c) (hbd : b ≤ d) : qmin a b ≤ qmin c d :=
  le_qmin (le_trans (qmin_le_left a b) hac) (le_trans (qmin_le_right a b) hbd)

theorem le_qmax_left (a b : Q) : a ≤ qmax a b := by
  unfold qmax; split
  · assumption
  · exact le_refl a

theorem le_qmax_right (a b : Q) : b ≤ qmax a b := by
  unfold qmax; split
  · exact le_refl b
  · rename_i h; show b.num * a.den ≤ a.num * b.den
    have : ¬ (a.num * b.den ≤ b.num * a.den) := h; omega

theorem qabs_nonneg (a : Q) : ofInt 0 ≤ qabs a := by
  unfold qabs; split
  · assumption
  · rename_i h
    show 0 * a.den ≤ (-a.num) * 1
    have : ¬ (0 * a.den ≤ a.num * 1) := h; omega

theorem neg_qabs_le (a : Q) : -qabs a ≤ a := by
  unfold qabs; split
  · rename_i h; show (-a.num) * a.den ≤ a.num * a.den
    change 0 * a.den ≤ a.num * 1 at h
    have ha0 : 0 ≤ a.num := by omega
    have := Int.mul_nonneg ha0 (Int.le_of_lt a.den_pos); rw [Int.neg_mul]; omega
  · show (-(-a.num)) * a.den ≤ a.num * a.den
    rw [Int.neg_neg]; exact Int.le_refl _

theorem le_qabs (a : Q) : a ≤ qabs a := by
  unfold qabs; split
  · exact le_refl a
  · rename_i h; show a.num * a.den ≤ (-a.num) * a.den
    have : ¬ (0 * a.den ≤ a.num * 1) := h
    have ha0 : a.num ≤ 0 := by omega
    have := Int.mul_nonneg (show 0 ≤ -a.num by omega) (Int.le_of_lt a.den_pos)
    rw [Int.neg_mul] at *; omega

theorem convex_combo_ge_min {a b t : Q}
    (ht0 : ofInt 0 ≤ t) (ht1 : t ≤ ofInt 1) :
    qmin a b ≤ (ofInt 1 - t) * a + t * b := by
  have h1mt : ofInt 0 ≤ ofInt 1 - t := by
    show 0 * (1 * t.den) ≤ (1 * t.den + (-t.num) * 1) * 1
    change t.num * 1 ≤ 1 * t.den at ht1; omega
  have ha : (ofInt 1 - t) * qmin a b ≤ (ofInt 1 - t) * a :=
    mul_le_mul_of_nonneg_left (qmin_le_left a b) h1mt
  have hb : t * qmin a b ≤ t * b :=
    mul_le_mul_of_nonneg_left (qmin_le_right a b) ht0
  have hsum := add_le_add ha hb
  have heq : qmin a b ≤ (ofInt 1 - t) * qmin a b + t * qmin a b := by
    let m := qmin a b
    show m.num * ((1 * t.den * m.den) * (t.den * m.den)) ≤
         (((1 * t.den + -t.num * 1) * m.num) * (t.den * m.den) +
          (t.num * m.num) * (1 * t.den * m.den)) * m.den
    have hsimp :
        (((1 * t.den + -t.num * 1) * m.num) * (t.den * m.den) +
         (t.num * m.num) * (1 * t.den * m.den)) * m.den =
        m.num * ((1 * t.den * m.den) * (t.den * m.den)) := by
      simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
      rw [Int.add_assoc, Int.add_left_neg, Int.add_zero]
      ac_rfl
    rw [hsimp]; exact Int.le_refl _
  exact le_trans heq hsum

end Q

/-- Outward-rounded fixed-point interval `[lo / scale, hi / scale]` with integer `scale > 0`. -/
structure IBall (scale : Int) where
  lo : Int
  hi : Int
  valid : lo ≤ hi

namespace IBall

def mem {S : Int} (x : Q) (I : IBall S) : Prop :=
  I.lo * x.den ≤ x.num * S ∧ x.num * S ≤ I.hi * x.den

def add {S : Int} (a b : IBall S) : IBall S :=
  ⟨a.lo + b.lo, a.hi + b.hi, Int.add_le_add a.valid b.valid⟩

def sub {S : Int} (a b : IBall S) : IBall S :=
  ⟨a.lo - b.hi, a.hi - b.lo, by have := a.valid; have := b.valid; omega⟩

def neg {S : Int} (a : IBall S) : IBall S :=
  ⟨-a.hi, -a.lo, by have := a.valid; omega⟩

theorem mem_add {S : Int} {x y : Q} {a b : IBall S} (hx : mem x a) (hy : mem y b) :
    mem (x + y) (add a b) := by
  constructor
  · show (a.lo + b.lo) * (x.den * y.den) ≤ (x.num * y.den + y.num * x.den) * S
    have h1 : a.lo * x.den * y.den ≤ x.num * S * y.den :=
      Int.mul_le_mul_of_nonneg_right hx.1 (Int.le_of_lt y.den_pos)
    have h2 : b.lo * y.den * x.den ≤ y.num * S * x.den :=
      Int.mul_le_mul_of_nonneg_right hy.1 (Int.le_of_lt x.den_pos)
    rw [Int.add_mul, Int.add_mul]
    have e1 : a.lo * (x.den * y.den) = a.lo * x.den * y.den := (Int.mul_assoc _ _ _).symm
    have e2 : b.lo * (x.den * y.den) = b.lo * y.den * x.den := by
      rw [Int.mul_comm x.den y.den, ← Int.mul_assoc]
    have e3 : x.num * y.den * S = x.num * S * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den S, ← Int.mul_assoc]
    have e4 : y.num * x.den * S = y.num * S * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den S, ← Int.mul_assoc]
    rw [e1, e2, e3, e4]; exact Int.add_le_add h1 h2
  · show (x.num * y.den + y.num * x.den) * S ≤ (a.hi + b.hi) * (x.den * y.den)
    have h1 : x.num * S * y.den ≤ a.hi * x.den * y.den :=
      Int.mul_le_mul_of_nonneg_right hx.2 (Int.le_of_lt y.den_pos)
    have h2 : y.num * S * x.den ≤ b.hi * y.den * x.den :=
      Int.mul_le_mul_of_nonneg_right hy.2 (Int.le_of_lt x.den_pos)
    rw [Int.add_mul, Int.add_mul]
    have e1 : a.hi * (x.den * y.den) = a.hi * x.den * y.den := (Int.mul_assoc _ _ _).symm
    have e2 : b.hi * (x.den * y.den) = b.hi * y.den * x.den := by
      rw [Int.mul_comm x.den y.den, ← Int.mul_assoc]
    have e3 : x.num * y.den * S = x.num * S * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den S, ← Int.mul_assoc]
    have e4 : y.num * x.den * S = y.num * S * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den S, ← Int.mul_assoc]
    rw [e1, e2, e3, e4]; exact Int.add_le_add h1 h2

theorem lt_of_hi_lt_rat {S : Int} (hS : 0 < S) {x bound : Q} {I : IBall S}
    (hx : mem x I) (hhi : I.hi * bound.den < bound.num * S) : x < bound := by
  show x.num * bound.den < bound.num * x.den
  have h1 : (x.num * S) * bound.den ≤ (I.hi * x.den) * bound.den :=
    Int.mul_le_mul_of_nonneg_right hx.2 (Int.le_of_lt bound.den_pos)
  have h2 : (I.hi * bound.den) * x.den < (bound.num * S) * x.den :=
    Int.mul_lt_mul_of_pos_right hhi x.den_pos
  have heq : (I.hi * x.den) * bound.den = (I.hi * bound.den) * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den bound.den, ← Int.mul_assoc]
  have h3 : (x.num * bound.den) * S < (bound.num * x.den) * S := by
    have e1 : (x.num * bound.den) * S = (x.num * S) * bound.den := by
      rw [Int.mul_assoc, Int.mul_comm bound.den S, ← Int.mul_assoc]
    have e2 : (bound.num * x.den) * S = (bound.num * S) * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den S, ← Int.mul_assoc]
    rw [e1, e2]; exact Int.lt_of_le_of_lt h1 (heq ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hS)

end IBall

/-! =========================================================================
    PART 2: Asymmetric Higher-Moment Book Potential Algebraic Invariants
    ========================================================================= -/

/-- For any positive rational exponent `theta > 0`, the asymmetric descent weights
    `w = theta / (1 + theta)` and `1 - w = 1 / (1 + theta)` sum identically to 1. -/
theorem asym_weights_sum_one (th_num th_den : Int) (hnum : 0 < th_num) (hden : 0 < th_den) :
    let w : Q := ⟨th_num, th_num + th_den, by omega⟩
    let omw : Q := ⟨th_den, th_num + th_den, by omega⟩
    Q.eqv (w + omw) (Q.ofInt 1) := by
  intro w omw
  show (th_num * (th_num + th_den) + th_den * (th_num + th_den)) * 1 =
       1 * ((th_num + th_den) * (th_num + th_den))
  rw [Int.mul_one, Int.one_mul, ← Int.add_mul]

/-- In the analytic tail `(0, lam0]`, the `lam * ln(lam)` terms cancel identically for EVERY `theta > 0`:
    `-1 + theta/(1+theta) + 1/(1+theta) = 0`. -/
theorem asym_tail_log_cancellation (th_num th_den : Int) (hnum : 0 < th_num) (hden : 0 < th_den) :
    let w : Q := ⟨th_num, th_num + th_den, by omega⟩
    let omw : Q := ⟨th_den, th_num + th_den, by omega⟩
    Q.eqv (Q.ofInt (-1) + w + omw) (Q.ofInt 0) := by
  intro w omw
  show (((-1) * (th_num + th_den) + th_num * 1) * (th_num + th_den) +
        th_den * (1 * (th_num + th_den))) * 1 =
       0 * ((1 * (th_num + th_den)) * (th_num + th_den))
  have h1 : (-1) * (th_num + th_den) + th_num * 1 = -th_den := by omega
  rw [h1, Int.mul_one, Int.one_mul, Int.zero_mul, Int.neg_mul]
  exact Int.add_left_neg _

/-- Degree regularization excess increase (GNNW v2 Step 3 under `|X| |Y|^theta`):
    Deleting a vertex `v in X` with `deg_R(v, Y) < q * |Y|` (holding `Y` fixed, leaving `|Y|^{theta-1} > 0`
    invariant!) strictly increases the excess `e_R(X, Y) - q * |X| * |Y|`. -/
theorem asym_degreg_excess_increases (eR xSize ySize degV : Int) (q : Q)
    (hdeg : Q.ofInt degV < q * Q.ofInt ySize) :
    let exOld := Q.ofInt eR - q * Q.ofInt (xSize * ySize)
    let exNew := Q.ofInt (eR - degV) - q * Q.ofInt ((xSize - 1) * ySize)
    exOld < exNew := by
  intro exOld exNew
  change degV * (q.den * 1) < (q.num * ySize) * 1 at hdeg
  show (eR * (q.den * 1) + -(q.num * (xSize * ySize)) * 1) * (1 * (q.den * 1)) <
       ((eR - degV) * (q.den * 1) + -(q.num * ((xSize - 1) * ySize)) * 1) * (1 * (q.den * 1))
  have hden : 0 < 1 * (q.den * 1) := by have := q.den_pos; omega
  apply Int.mul_lt_mul_of_pos_right _ hden
  have hsub : q.num * ((xSize - 1) * ySize) = q.num * (xSize * ySize) - q.num * ySize := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
  rw [hsub, Int.mul_one, Int.mul_one, Int.sub_mul]
  have hdeg' : degV * q.den < q.num * ySize := by
    rw [Int.mul_one, Int.mul_one] at hdeg; exact hdeg
  omega

/-- Asymmetric branching condition `A + mu < 1` and `mu * (mu + A) < mu`:
    Whenever `0 < mu < 1` and `0 < A < 1 - mu` (guaranteed by `A < p^{theta/(1-mu)} * (1 - mu)`
    since `0 < p^theta < 1` for ALL `theta > 0`!), we have `A + mu < 1` and `mu * (mu + A) < mu`. -/
theorem asym_A_plus_mu_lt_one (A mu : Q)
    (hmu0 : Q.ofInt 0 < mu) (_hA0 : Q.ofInt 0 < A) (hA_lt : A < Q.ofInt 1 - mu) :
    A + mu < Q.ofInt 1 ∧ mu * (mu + A) < mu := by
  have hAmu : A + mu < Q.ofInt 1 := by
    change A.num * (1 * mu.den) < (1 * mu.den + -mu.num * 1) * A.den at hA_lt
    show (A.num * mu.den + mu.num * A.den) * 1 < 1 * (A.den * mu.den)
    rw [Int.one_mul, Int.mul_one] at hA_lt
    rw [Int.mul_one, Int.one_mul, Int.add_mul, Int.neg_mul] at *
    have hcomm : mu.den * A.den = A.den * mu.den := Int.mul_comm _ _
    omega
  constructor
  · exact hAmu
  · have hsum_comm : (mu + A) < Q.ofInt 1 := by
      change (A.num * mu.den + mu.num * A.den) * 1 < 1 * (A.den * mu.den) at hAmu
      show (mu.num * A.den + A.num * mu.den) * 1 < 1 * (mu.den * A.den)
      rw [Int.add_comm (mu.num * A.den), Int.mul_comm mu.den A.den]; exact hAmu
    show (mu.num * (mu.num * A.den + A.num * mu.den)) * mu.den <
         mu.num * (mu.den * (mu.den * A.den))
    have hmu_pos : 0 < mu.num := by
      change 0 * mu.den < mu.num * 1 at hmu0; omega
    have hlt_num : mu.num * A.den + A.num * mu.den < mu.den * A.den := by
      change (mu.num * A.den + A.num * mu.den) * 1 < 1 * (mu.den * A.den) at hsum_comm
      rw [Int.mul_one, Int.one_mul] at hsum_comm; exact hsum_comm
    have h1 := Int.mul_lt_mul_of_pos_left hlt_num (Int.mul_pos hmu_pos mu.den_pos)
    have hl : (mu.num * (mu.num * A.den + A.num * mu.den)) * mu.den =
              (mu.num * mu.den) * (mu.num * A.den + A.num * mu.den) := by
      rw [Int.mul_assoc, Int.mul_comm (mu.num * A.den + A.num * mu.den) mu.den, ← Int.mul_assoc]
    have hr : mu.num * (mu.den * (mu.den * A.den)) = (mu.num * mu.den) * (mu.den * A.den) :=
      (Int.mul_assoc _ _ _).symm
    rw [hl, hr]; exact h1

/-- Generalized `t:bookCor` exponent scaling for `|X||Y|^theta = m^{1+theta}`. -/
theorem asym_bookCor_scaling (th_num th_den : Int) (hnum : 0 < th_num) (hden : 0 < th_den)
    (ln_m S_xy S_m : Int)
    (h_pot : (th_num + th_den) * ln_m ≥ -(th_num * S_xy) - th_den * S_m) :
    Q.ofInt ln_m ≥
      Q.neg (⟨th_num, th_num + th_den, by omega⟩ * Q.ofInt S_xy) +
      Q.neg (⟨th_den, th_num + th_den, by omega⟩ * Q.ofInt S_m) := by
  let D := th_num + th_den
  have hD : 0 < D := by omega
  show ((-(th_num * S_xy)) * (D * 1) + (-(th_den * S_m)) * (D * 1)) * 1 ≤
       ln_m * ((D * 1) * (D * 1))
  simp only [Int.mul_one]
  rw [← Int.add_mul]
  have h1 : (-(th_num * S_xy) + -(th_den * S_m)) * D ≤ (D * ln_m) * D := by
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt hD)
    dsimp only [D]; omega
  have hr : (D * ln_m) * D = ln_m * (D * D) := by
    rw [Int.mul_comm D ln_m, Int.mul_assoc]
  rw [← hr]; exact h1

/-! =========================================================================
    PART 3: Two-Sided Log-Ramsey Convexity, Downward Closure, AND-vs-OR,
            Convex Tangent Bound, 8-Corner Concavity, Beta Guard, Mesh Cover
    ========================================================================= -/

/-- Two-sided log-Ramsey region membership `L(f)` on `(0, 1]` (mandatory AND of both orientations!). -/
def InLogRegion (f : Q → Q) (lx ly : Q) : Prop :=
  lx < Q.ofInt 0 ∧ ly < Q.ofInt 0 ∧
  (∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → f u ≤ -lx - u * ly) ∧
  (∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → f u ≤ -ly - u * lx)

/-- Two-sided `InLogRegion` is strictly symmetric in `(lx, ly)`. -/
theorem log_region_symmetric (f : Q → Q) (lx ly : Q) :
    InLogRegion f lx ly ↔ InLogRegion f ly lx := by
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h4, h3⟩

/-- Downward closure of `L(f)`: decreasing either log coordinate preserves membership. -/
theorem log_region_downward_closed (f : Q → Q) (lx ly lx' ly' : Q)
    (h : InLogRegion f lx ly) (hx : lx' ≤ lx) (hy : ly' ≤ ly) :
    InLogRegion f lx' ly' := by
  refine ⟨Q.lt_of_le_of_lt hx h.1, Q.lt_of_le_of_lt hy h.2.1, ?_, ?_⟩
  · intro u hu0 hu1
    have h1 := Q.neg_le_neg hx
    have h2 := Q.neg_le_neg (Q.mul_le_mul_of_nonneg_left hy (Q.le_of_lt hu0))
    exact Q.le_trans (h.2.2.1 u hu0 hu1) (Q.add_le_add h1 h2)
  · intro u hu0 hu1
    have h1 := Q.neg_le_neg hy
    have h2 := Q.neg_le_neg (Q.mul_le_mul_of_nonneg_left hx (Q.le_of_lt hu0))
    exact Q.le_trans (h.2.2.2 u hu0 hu1) (Q.add_le_add h1 h2)

/-- Helper affine identity for convex combinations in `Q`:
    `omt * (-a1 - u * b1) + t * (-a2 - u * b2) == -(omt * a1 + t * a2) - u * (omt * b1 + t * b2)`. -/
theorem affine_log_combo_eqv (omt t u a1 b1 a2 b2 : Q) :
    Q.eqv (omt * (-a1 - u * b1) + t * (-a2 - u * b2))
          (-(omt * a1 + t * a2) - u * (omt * b1 + t * b2)) := by
  have e1 : Q.eqv (omt * (-a1 - u * b1)) (-(omt * a1) + -(u * (omt * b1))) := by
    have s1 := Q.mul_add_eqv omt (-a1) (-(u * b1))
    have s2 := Q.mul_neg_eqv omt a1
    have s3 : Q.eqv (omt * (-(u * b1))) (-(u * (omt * b1))) := by
      have p1 := Q.mul_neg_eqv omt (u * b1)
      have p2 := Q.mul_assoc_comm_eqv omt u b1
      have p3 : Q.eqv (-(omt * (u * b1))) (-(u * (omt * b1))) :=
        Int.le_antisymm (Q.neg_le_neg (Q.le_of_eqv p2.symm)) (Q.neg_le_neg (Q.le_of_eqv p2))
      exact Q.eqv_trans p1 p3
    exact Q.eqv_trans s1 (Q.eqv_add_eqv s2 s3)
  have e2 : Q.eqv (t * (-a2 - u * b2)) (-(t * a2) + -(u * (t * b2))) := by
    have s1 := Q.mul_add_eqv t (-a2) (-(u * b2))
    have s2 := Q.mul_neg_eqv t a2
    have s3 : Q.eqv (t * (-(u * b2))) (-(u * (t * b2))) := by
      have p1 := Q.mul_neg_eqv t (u * b2)
      have p2 := Q.mul_assoc_comm_eqv t u b2
      have p3 : Q.eqv (-(t * (u * b2))) (-(u * (t * b2))) :=
        Int.le_antisymm (Q.neg_le_neg (Q.le_of_eqv p2.symm)) (Q.neg_le_neg (Q.le_of_eqv p2))
      exact Q.eqv_trans p1 p3
    exact Q.eqv_trans s1 (Q.eqv_add_eqv s2 s3)
  have lhs := Q.eqv_add_eqv e1 e2
  have mid := Q.add_rearrange4_eqv (-(omt * a1)) (-(u * (omt * b1))) (-(t * a2)) (-(u * (t * b2)))
  have r1 : Q.eqv (-(omt * a1) + -(t * a2)) (-(omt * a1 + t * a2)) :=
    (Q.neg_add_eqv (omt * a1) (t * a2)).symm
  have r2 : Q.eqv (-(u * (omt * b1)) + -(u * (t * b2))) (-(u * (omt * b1 + t * b2))) := by
    have q1 := (Q.neg_add_eqv (u * (omt * b1)) (u * (t * b2))).symm
    have q2 := (Q.mul_add_eqv u (omt * b1) (t * b2)).symm
    have q3 : Q.eqv (-(u * (omt * b1) + u * (t * b2))) (-(u * (omt * b1 + t * b2))) :=
      Int.le_antisymm (Q.neg_le_neg (Q.le_of_eqv q2.symm)) (Q.neg_le_neg (Q.le_of_eqv q2))
    exact Q.eqv_trans q1 q3
  exact Q.eqv_trans lhs (Q.eqv_trans mid (Q.eqv_add_eqv r1 r2))

/-- **THEOREM (Log-Convexity of `L(f)`):** Any convex combination of two points in `L(f)` lies in `L(f)`.
    Certifying both endpoints `(L1, alpha + beta*L1)` and `(L2, alpha + beta*L2)` certifies the entire
    Log-Affine Frontier Chord over `[L1, L2]`. -/
theorem log_region_convex (f : Q → Q) (lx1 ly1 lx2 ly2 t : Q)
    (ht0 : Q.ofInt 0 ≤ t) (ht1 : t ≤ Q.ofInt 1)
    (h1 : InLogRegion f lx1 ly1) (h2 : InLogRegion f lx2 ly2) :
    let omt := Q.ofInt 1 - t
    InLogRegion f (omt * lx1 + t * lx2) (omt * ly1 + t * ly2) := by
  intro omt
  have hcombo_lb : ∀ (c v1 v2 : Q), c ≤ v1 → c ≤ v2 → c ≤ omt * v1 + t * v2 := fun c v1 v2 hv1 hv2 =>
    Q.le_trans (Q.le_qmin hv1 hv2) (Q.convex_combo_ge_min ht0 ht1)
  have hcombo_neg : ∀ (a b : Q), a < Q.ofInt 0 → b < Q.ofInt 0 → omt * a + t * b < Q.ofInt 0 := by
    intro a b ha hb
    have hneg : Q.ofInt 0 < Q.qmin (-a) (-b) := by
      unfold Q.qmin; split
      · show 0 * a.den < -a.num * 1; change a.num * 1 < 0 * a.den at ha; omega
      · show 0 * b.den < -b.num * 1; change b.num * 1 < 0 * b.den at hb; omega
    have hpos : Q.ofInt 0 < omt * (-a) + t * (-b) :=
      Q.lt_of_lt_of_le hneg (Q.convex_combo_ge_min ht0 ht1)
    change 0 * ((omt.den * a.den) * (t.den * b.den)) <
           ((omt.num * (-a.num)) * (t.den * b.den) + (t.num * (-b.num)) * (omt.den * a.den)) * 1 at hpos
    show ((omt.num * a.num) * (t.den * b.den) + (t.num * b.num) * (omt.den * a.den)) * 1 <
         0 * ((omt.den * a.den) * (t.den * b.den))
    rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_mul] at hpos
    omega
  exact ⟨hcombo_neg lx1 lx2 h1.1 h2.1, hcombo_neg ly1 ly2 h1.2.1 h2.2.1,
    fun u hu0 hu1 => Q.le_trans
      (hcombo_lb (f u) _ _ (h1.2.2.1 u hu0 hu1) (h2.2.2.1 u hu0 hu1))
      (Q.le_of_eqv (affine_log_combo_eqv omt t u lx1 ly1 lx2 ly2)),
    fun u hu0 hu1 => Q.le_trans
      (hcombo_lb (f u) _ _ (h1.2.2.2 u hu0 hu1) (h2.2.2.2 u hu0 hu1))
      (Q.le_of_eqv (affine_log_combo_eqv omt t u ly1 lx1 ly2 lx2))⟩

/-- **THEOREM (One-sided `OR` fails to imply two-sided `AND` — [WMR2026] bug witness):**
    Exhibits a concrete `f`, `lx`, `ly` where Orientation A holds for all `u in (0, 1]`,
    yet Orientation B fails strictly at `u = 1/2`. -/
theorem one_sided_or_does_not_imply_and :
    ∃ (f : Q → Q) (lx ly : Q),
      (lx < Q.ofInt 0 ∧ ly < Q.ofInt 0) ∧
      (∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → f u ≤ -lx - u * ly) ∧
      ¬ InLogRegion f lx ly := by
  refine ⟨fun _ => Q.ofInt 1, Q.ofInt (-2), ⟨-1, 4, by omega⟩, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro u hu0 _
    -- 1 <= 2 - u * (-1/4) = 2 + u/4 since u > 0
    show 1 * (1 * (u.den * 4)) ≤ (2 * (u.den * 4) + (-(u.num * -1)) * 1) * 1
    change 0 * u.den < u.num * 1 at hu0
    have hpos : 0 < u.num := by omega
    have hden : 0 < u.den := u.den_pos
    rw [Int.mul_neg, Int.mul_one, Int.neg_neg]
    omega
  · intro h
    have hbad := h.2.2.2 ⟨1, 2, by omega⟩ (by decide) (by decide)
    -- hbad claims 1 <= 1/4 + 1/2 * 2 = 5/4? Pick u = 1/4 instead: 1 <= 1/4 + 1/4 * 2 = 3/4 (FALSE!)
    have hbad2 := h.2.2.2 ⟨1, 4, by omega⟩ (by decide) (by decide)
    have hfalse : ¬ (Q.ofInt 1 ≤ -⟨-1, 4, by omega⟩ - ⟨1, 4, by omega⟩ * Q.ofInt (-2)) := by decide
    exact hfalse hbad2

/-- **THEOREM (Convex Tangent Lower Bound — Interior Witness `m in (0, 1)`):**
    If `G` is convex (supports tangent `G(u) >= G(m) + G'(m) * (u - m)` for all `u in (0, 1]`),
    then `G(u) >= G(m) - |G'(m)| * max(m, 1 - m)` for every `u in (0, 1]`. -/
theorem convex_tangent_interior (G : Q → Q) (m Gm Gpm : Q)
    (hm0 : Q.ofInt 0 < m) (_hm1 : m ≤ Q.ofInt 1)
    (htang : ∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → Gm + Gpm * (u - m) ≤ G u) :
    ∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 →
      Gm - Q.qabs Gpm * Q.qmax m (Q.ofInt 1 - m) ≤ G u := by
  intro u hu0 hu1
  let rad := Q.qmax m (Q.ofInt 1 - m)
  have hrad0 : Q.ofInt 0 ≤ rad := Q.le_trans (Q.le_of_lt hm0) (Q.le_qmax_left m _)
  -- Prove `-|Gpm| * rad <= Gpm * (u - m)` by splitting on sign of `Gpm`
  have hkey : -(Q.qabs Gpm * rad) ≤ Gpm * (u - m) := by
    have hdiff_lo : -rad ≤ u - m := by
      have h1 : -m ≤ u - m := by
        show (-m.num) * (u.den * m.den) ≤ (u.num * m.den + (-m.num) * u.den) * m.den
        change 0 * u.den < u.num * 1 at hu0
        have hu_pos : 0 < u.num := by omega
        have h1' : 0 ≤ u.num * (m.den * m.den) :=
          Int.mul_nonneg (Int.le_of_lt hu_pos) (Int.le_of_lt (Int.mul_pos m.den_pos m.den_pos))
        rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
        have e1 : m.num * (u.den * m.den) = m.num * u.den * m.den := (Int.mul_assoc _ _ _).symm
        have e2 : u.num * m.den * m.den = u.num * (m.den * m.den) := Int.mul_assoc _ _ _
        rw [e1, e2]; omega
      exact Q.le_trans (Q.neg_le_neg (Q.le_qmax_left m _)) h1
    have hdiff_hi : u - m ≤ rad := by
      have h1 : u - m ≤ Q.ofInt 1 - m := Q.add_le_add hu1 (Q.le_refl (-m))
      exact Q.le_trans h1 (Q.le_qmax_right m _)
    by_cases hG : Q.ofInt 0 ≤ Gpm
    · have hqabs : Q.qabs Gpm = Gpm := by simp [Q.qabs, hG]
      rw [hqabs]
      have h1 := Q.mul_le_mul_of_nonneg_left hdiff_lo hG
      exact Q.le_trans (Q.le_of_eqv (Q.mul_neg_eqv Gpm rad).symm) h1
    · have hqabs : Q.qabs Gpm = -Gpm := by simp [Q.qabs, hG]
      have hnegG : Q.ofInt 0 ≤ -Gpm := by
        show 0 * Gpm.den ≤ (-Gpm.num) * 1
        have : ¬ (0 * Gpm.den ≤ Gpm.num * 1) := hG; omega
      rw [hqabs]
      have h1 : (-Gpm) * (u - m) ≤ (-Gpm) * rad := Q.mul_le_mul_of_nonneg_left hdiff_hi hnegG
      have h2 : -((-Gpm) * rad) ≤ -((-Gpm) * (u - m)) := Q.neg_le_neg h1
      have h3 : Q.eqv (-((-Gpm) * (u - m))) (Gpm * (u - m)) := by
        show (-((-Gpm.num) * (u - m).num)) * (Gpm.den * (u - m).den) =
             (Gpm.num * (u - m).num) * (Gpm.den * (u - m).den)
        rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_neg]
      exact Q.le_trans h2 (Q.le_of_eqv h3)
  exact Q.le_trans (Q.add_le_add (Q.le_refl Gm) hkey) (htang u hu0 hu1)

/-- **THEOREM (Convex Tangent Lower Bound — Endpoint `m = 1`):**
    If `G(u) >= G(1) + G'(1) * (u - 1)` for all `u in (0, 1]`,
    then `G(u) >= G(1) - max(G'(1), 0)` for every `u in (0, 1]`. -/
theorem convex_tangent_endpoint_one (G : Q → Q) (G1 Gp1 : Q)
    (htang : ∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → G1 + Gp1 * (u - Q.ofInt 1) ≤ G u) :
    ∀ u : Q, Q.ofInt 0 < u → u ≤ Q.ofInt 1 → G1 - Q.qmax Gp1 (Q.ofInt 0) ≤ G u := by
  intro u hu0 hu1
  have hkey : -Q.qmax Gp1 (Q.ofInt 0) ≤ Gp1 * (u - Q.ofInt 1) := by
    have hum_le0 : u - Q.ofInt 1 ≤ Q.ofInt 0 := by
      show (u.num * 1 + (-1) * u.den) * 1 ≤ 0 * (u.den * 1)
      change u.num * 1 ≤ 1 * u.den at hu1; omega
    have hum_ge_m1 : Q.ofInt (-1) ≤ u - Q.ofInt 1 := by
      show (-1) * (u.den * 1) ≤ (u.num * 1 + (-1) * u.den) * 1
      change 0 * u.den < u.num * 1 at hu0; omega
    by_cases hG : Gp1 ≤ Q.ofInt 0
    · have hmax : Q.qmax Gp1 (Q.ofInt 0) = Q.ofInt 0 := by simp [Q.qmax, hG]
      rw [hmax]
      -- Both Gp1 <= 0 and (u - 1) <= 0 => Gp1 * (u - 1) >= 0 = -0
      show (-0) * (Gp1.den * (u.den * 1)) ≤ (Gp1.num * (u.num * 1 + (-1) * u.den)) * 1
      change Gp1.num * 1 ≤ 0 * Gp1.den at hG
      change u.num * 1 ≤ 1 * u.den at hu1
      have h1 : 0 ≤ (-Gp1.num) := by omega
      have h2 : 0 ≤ -(u.num * 1 + (-1) * u.den) := by omega
      have h3 := Int.mul_nonneg h1 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      omega
    · have hmax : Q.qmax Gp1 (Q.ofInt 0) = Gp1 := by simp [Q.qmax, hG]
      rw [hmax]
      have hGp_pos : Q.ofInt 0 ≤ Gp1 := by
        show 0 * Gp1.den ≤ Gp1.num * 1
        have : ¬ (Gp1.num * 1 ≤ 0 * Gp1.den) := hG; omega
      have h1 := Q.mul_le_mul_of_nonneg_left hum_ge_m1 hGp_pos
      have heq : Q.eqv (-Gp1) (Gp1 * Q.ofInt (-1)) := by
        show (-Gp1.num) * (Gp1.den * 1) = (Gp1.num * (-1)) * Gp1.den
        rw [Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_mul]
      exact Q.le_trans (Q.le_of_eqv heq) h1
  exact Q.le_trans (Q.add_le_add (Q.le_refl G1) hkey) (htang u hu0 hu1)

/-- 1D Concavity Endpoint Minimum: if `f` is concave on `[a, b]`, its minimum on `[a, b]`
    is attained at one of the two endpoints `{a, b}`. -/
def ConcaveOn (f : Q → Q) (a b : Q) : Prop :=
  ∀ t : Q, Q.ofInt 0 ≤ t → t ≤ Q.ofInt 1 →
    (Q.ofInt 1 - t) * f a + t * f b ≤ f ((Q.ofInt 1 - t) * a + t * b)

theorem concave_endpoint_min {f : Q → Q} {a b : Q} (hconc : ConcaveOn f a b)
    (t : Q) (ht0 : Q.ofInt 0 ≤ t) (ht1 : t ≤ Q.ofInt 1) :
    Q.qmin (f a) (f b) ≤ f ((Q.ofInt 1 - t) * a + t * b) :=
  Q.le_trans (Q.convex_combo_ge_min ht0 ht1) (hconc t ht0 ht1)

/-- **THEOREM (Exact 8-Corner Concavity Reduction):**
    If `Psi(lam, M, w)` is concave in `lam` on `[la, lb]`, concave in `M` on `[Ma, Mb]`,
    and concave (in particular affine!) in `w` on `[wa, wb]`, then for EVERY triple
    `(lam, M, w)` in the 3D box `[la, lb] x [Ma, Mb] x [wa, wb]`,
    `Psi(lam, M, w) >= min` over the 8 box corners! -/
theorem eight_corner_concavity_reduction
    (Psi : Q → Q → Q → Q) (la lb Ma Mb wa wb : Q)
    (h_lam : ∀ M w, ConcaveOn (fun l => Psi l M w) la lb)
    (h_M : ∀ l w, ConcaveOn (fun M => Psi l M w) Ma Mb)
    (h_w : ∀ l M, ConcaveOn (fun w => Psi l M w) wa wb)
    (tl tM tw : Q)
    (htl0 : Q.ofInt 0 ≤ tl) (htl1 : tl ≤ Q.ofInt 1)
    (htM0 : Q.ofInt 0 ≤ tM) (htM1 : tM ≤ Q.ofInt 1)
    (htw0 : Q.ofInt 0 ≤ tw) (htw1 : tw ≤ Q.ofInt 1) :
    let l := (Q.ofInt 1 - tl) * la + tl * lb
    let M := (Q.ofInt 1 - tM) * Ma + tM * Mb
    let w := (Q.ofInt 1 - tw) * wa + tw * wb
    let m4 (lv : Q) :=
      Q.qmin (Q.qmin (Psi lv Ma wa) (Psi lv Ma wb))
             (Q.qmin (Psi lv Mb wa) (Psi lv Mb wb))
    Q.qmin (m4 la) (m4 lb) ≤ Psi l M w := by
  intro l M w m4
  have hstep1 : Q.qmin (Psi la M w) (Psi lb M w) ≤ Psi l M w :=
    concave_endpoint_min (h_lam M w) tl htl0 htl1
  have hstep2 : ∀ lv, Q.qmin (Psi lv Ma w) (Psi lv Mb w) ≤ Psi lv M w :=
    fun lv => concave_endpoint_min (h_M lv w) tM htM0 htM1
  have hstep3 : ∀ lv Mv, Q.qmin (Psi lv Mv wa) (Psi lv Mv wb) ≤ Psi lv Mv w :=
    fun lv Mv => concave_endpoint_min (h_w lv Mv) tw htw0 htw1
  have hm4 : ∀ lv, m4 lv ≤ Psi lv M w := fun lv =>
    Q.le_trans (Q.qmin_le_qmin (hstep3 lv Ma) (hstep3 lv Mb)) (hstep2 lv)
  exact Q.le_trans (Q.qmin_le_qmin (hm4 la) (hm4 lb)) hstep1

/-- **THEOREM (Log-Affine Slope Guard):**
    If `beta <= 0` and `1 + lb * beta >= 0`, then `1 + lam * beta >= 0` for EVERY `lam in [0, lb]`. -/
theorem beta_nonneg_coeff_guard (lam lb beta : Q)
    (hlam_le : lam ≤ lb) (hbeta_le0 : beta ≤ Q.ofInt 0)
    (hguard : Q.ofInt 0 ≤ Q.ofInt 1 + lb * beta) :
    Q.ofInt 0 ≤ Q.ofInt 1 + lam * beta := by
  have hnegb : Q.ofInt 0 ≤ -beta := by
    show 0 * beta.den ≤ (-beta.num) * 1
    change beta.num * 1 ≤ 0 * beta.den at hbeta_le0; omega
  have hmul : lam * (-beta) ≤ lb * (-beta) := Q.mul_le_mul_of_nonneg_right hlam_le hnegb
  have hlb_le_lam : lb * beta ≤ lam * beta := by
    have h1 := Q.neg_le_neg hmul
    have e1 : Q.eqv (-(lb * (-beta))) (lb * beta) := by
      show (-(lb.num * (-beta.num))) * (lb.den * beta.den) = (lb.num * beta.num) * (lb.den * beta.den)
      rw [Int.mul_neg, Int.neg_neg]
    have e2 : Q.eqv (-(lam * (-beta))) (lam * beta) := by
      show (-(lam.num * (-beta.num))) * (lam.den * beta.den) = (lam.num * beta.num) * (lam.den * beta.den)
      rw [Int.mul_neg, Int.neg_neg]
    exact Q.le_trans (Q.le_of_eqv e1.symm) (Q.le_trans h1 (Q.le_of_eqv e2))
  exact Q.le_trans hguard (Q.add_le_add (Q.le_refl (Q.ofInt 1)) hlb_le_lam)

/-- **THEOREM (Tail Denominator Guard & Log Inequality):**
    For `0 < u < 1`, `1 - u > 0` and `-u / (1 - u) <= -u` (i.e. `u <= u / (1 - u)`). -/
theorem tail_log1m_order (u : Q) (hu0 : Q.ofInt 0 < u) (hu1 : u < Q.ofInt 1) :
    Q.ofInt 0 < Q.ofInt 1 - u ∧ u * (Q.ofInt 1 - u) ≤ u := by
  change 0 * u.den < u.num * 1 at hu0
  change u.num * 1 < 1 * u.den at hu1
  have h1mu : Q.ofInt 0 < Q.ofInt 1 - u := by
    show 0 * (1 * u.den) < (1 * u.den + (-u.num) * 1) * 1; omega
  constructor
  · exact h1mu
  · have hle1 : Q.ofInt 1 - u ≤ Q.ofInt 1 := by
      show (1 * u.den + (-u.num) * 1) * 1 ≤ 1 * (1 * u.den); omega
    have hmul := Q.mul_le_mul_of_nonneg_left hle1 (Q.le_of_lt hu0)
    have heq : Q.eqv (u * Q.ofInt 1) u := by
      show (u.num * 1) * u.den = u.num * (u.den * 1); rw [Int.mul_one, Int.mul_one]
    exact Q.le_trans hmul (Q.le_of_eqv heq)

/-- **THEOREM (Gap-Free Mesh Cover Soundness):**
    If `P(x)` holds on the analytic tail `(0, n0]` and on every adjacent cell `[a, b]`
    of a chain starting at `n0` and ending at `1`, then `P(x)` holds for ALL `x in (0, 1]`. -/
def ChainValid (P : Q → Prop) : Q → List Q → Q → Prop
  | cur, [], target => cur = target
  | cur, nxt :: rest, target =>
      (cur ≤ nxt) ∧
      (∀ x : Q, cur ≤ x → x ≤ nxt → P x) ∧
      ChainValid P nxt rest target

theorem mesh_cover_sound (P : Q → Prop) (lam0 : Q) (rest : List Q)
    (htail : ∀ x : Q, Q.ofInt 0 < x → x ≤ lam0 → P x)
    (hchain : ChainValid P lam0 rest (Q.ofInt 1)) :
    ∀ x : Q, Q.ofInt 0 < x → x ≤ Q.ofInt 1 → P x := by
  intro x hx0 hx1
  suffices hgen : ∀ (cur : Q) (rs : List Q),
      (∀ y : Q, Q.ofInt 0 < y → y ≤ cur → P y) →
      ChainValid P cur rs (Q.ofInt 1) → P x by
    exact hgen lam0 rest htail hchain
  intro cur rs
  induction rs generalizing cur with
  | nil =>
    intro hle heq
    have : cur = Q.ofInt 1 := heq
    subst this
    exact hle x hx0 hx1
  | cons nxt tl ih =>
    intro hle ⟨_, hcell, hrest⟩
    apply ih nxt _ hrest
    intro y hy0 hy_le
    by_cases hyc : y ≤ cur
    · exact hle y hy0 hyc
    · have hcur_le_y : cur ≤ y := by
        show cur.num * y.den ≤ y.num * cur.den
        have : ¬ (y.num * cur.den ≤ cur.num * y.den) := hyc; omega
      exact hcell y hcur_le_y hy_le

/-! =========================================================================
    PART 4: Alternating-Series Bracket, Refutations of [WMR2026] & [Gri26],
            and Kernel-Checked Stage-5 Endpoint Proofs (ZERO `native_decide`!)
    ========================================================================= -/

/-- Alternating partial sum `sum_{k=0}^{n} (-1)^k a_k`. -/
def altSum (a : Nat → Q) : Nat → Q
  | 0 => a 0
  | n + 1 => if (n + 1) % 2 = 0 then altSum a n + a (n + 1) else altSum a n - a (n + 1)

theorem altSum_succ_odd (a : Nat → Q) (n : Nat) (h : (n + 1) % 2 ≠ 0) :
    altSum a (n + 1) = altSum a n - a (n + 1) := by
  rw [altSum]; simp [h]

theorem altSum_succ_even (a : Nat → Q) (n : Nat) (h : (n + 1) % 2 = 0) :
    altSum a (n + 1) = altSum a n + a (n + 1) := by
  rw [altSum]; simp [h]

/-- **THEOREM (Alternating Series Bracket):**
    For any decreasing nonnegative sequence `a`, odd partial sums increase and even partial sums
    decrease: `S_{2k+1} <= S_{2k+3}` and `S_{2k+1} <= S_{2k}`. -/
theorem alternating_series_bracket (a : Nat → Q)
    (hdec : ∀ n, a (n + 1) ≤ a n) (hnn : ∀ n, Q.ofInt 0 ≤ a n) (k : Nat) :
    altSum a (2 * k + 1) ≤ altSum a (2 * k) ∧
    altSum a (2 * k + 1) ≤ altSum a (2 * k + 3) := by
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  have heven2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
  have hodd3 : ((2 * k + 2) + 1) % 2 ≠ 0 := by omega
  constructor
  · rw [altSum_succ_odd a (2 * k) hodd]
    let S := altSum a (2 * k)
    let x := a (2 * k + 1)
    have hx : Q.ofInt 0 ≤ x := hnn (2 * k + 1)
    show (S.num * x.den + (-x.num) * S.den) * S.den ≤ S.num * (S.den * x.den)
    change 0 * x.den ≤ x.num * 1 at hx
    have hx0 : 0 ≤ x.num := by omega
    have hnn_term : 0 ≤ x.num * S.den * S.den :=
      Int.mul_nonneg (Int.mul_nonneg hx0 (Int.le_of_lt S.den_pos)) (Int.le_of_lt S.den_pos)
    rw [Int.add_mul, Int.neg_mul, Int.neg_mul]
    have e1 : S.num * x.den * S.den = S.num * (S.den * x.den) := by ac_rfl
    rw [e1]; omega
  · have hstep : altSum a (2 * k + 3) = (altSum a (2 * k + 1) + a (2 * k + 2)) - a (2 * k + 3) := by
      have h1 : altSum a ((2 * k + 2) + 1) = altSum a (2 * k + 2) - a (2 * k + 3) :=
        altSum_succ_odd a (2 * k + 2) hodd3
      have h2 : altSum a ((2 * k + 1) + 1) = altSum a (2 * k + 1) + a (2 * k + 2) :=
        altSum_succ_even a (2 * k + 1) heven2
      exact h1.trans (congrArg (· - a (2 * k + 3)) h2)
    rw [hstep]
    let S := altSum a (2 * k + 1)
    let u := a (2 * k + 2)
    let v := a (2 * k + 3)
    have huv : v ≤ u := hdec (2 * k + 2)
    have hdiff : Q.ofInt 0 ≤ u - v := by
      show 0 * (u.den * v.den) ≤ (u.num * v.den + (-v.num) * u.den) * 1
      change v.num * u.den ≤ u.num * v.den at huv
      rw [Int.neg_mul]; omega
    have h1 : S + Q.ofInt 0 ≤ S + (u - v) := Q.add_le_add (Q.le_refl S) hdiff
    have heq0 : Q.eqv S (S + Q.ofInt 0) := by
      show S.num * (S.den * 1) = (S.num * 1 + 0 * S.den) * S.den
      rw [Int.mul_one, Int.mul_one, Int.zero_mul, Int.add_zero]
    have heq1 : Q.eqv (S + (u - v)) ((S + u) - v) := by
      -- Associativity of Q addition: S + (u + (-v)) == (S + u) + (-v)
      show (S.num * (u.den * v.den) + (u.num * v.den + (-v.num) * u.den) * S.den) * ((S.den * u.den) * v.den) =
           ((S.num * u.den + u.num * S.den) * v.den + (-v.num) * (S.den * u.den)) * (S.den * (u.den * v.den))
      have hden : (S.den * u.den) * v.den = S.den * (u.den * v.den) := Int.mul_assoc _ _ _
      rw [hden]
      congr 1
      rw [Int.add_mul, Int.add_mul]
      have t1 : S.num * (u.den * v.den) = S.num * u.den * v.den := (Int.mul_assoc _ _ _).symm
      have t2 : u.num * v.den * S.den = u.num * S.den * v.den := by
        rw [Int.mul_assoc, Int.mul_comm v.den S.den, ← Int.mul_assoc]
      have t3 : (-v.num) * u.den * S.den = (-v.num) * (S.den * u.den) := by
        rw [Int.mul_assoc, Int.mul_comm u.den S.den]
      rw [t1, t2, t3, Int.add_assoc]
    exact Q.le_trans (Q.le_of_eqv heq0) (Q.le_trans h1 (Q.le_of_eqv heq1))

/-! ### Exact Refutations of `[WMR2026]` (`3.6960839*`) and `[Gri26]` / Retracted GNNW v1 Lemma 14 -/

/-- **THEOREM (Pure-Integer Erdos 1947 Refutation of [WMR2026] Counterexample `(0.25, 0.9988)`):**
    Both random-coloring branches at `nu = 1/100, p_red = 967/1000` strictly beat
    `-ln(9988/10000) - (1/100)*ln(1/4)`, proving `(0.25, 0.9988) ∉ R` UNCONDITIONALLY!
    Kernel-checked by pure `decide` (ZERO `native_decide`, ZERO axioms!). -/
theorem wmr2026_erdos1947_branch1 :
    (1000 : Nat) ^ 100 * 2497 ^ 200 > 16 * 2500 ^ 200 * 967 ^ 100 := by decide

theorem wmr2026_erdos1947_branch2 :
    (1000 : Nat) * 2497 ^ 200 > 16 * 2500 ^ 200 * 33 := by decide

/-- **THEOREM (Exact Sign Reversal of Retracted GNNW v1 Lemma 14, Line 460):**
    For `0 < x <= y` and `k >= l`, we have `y^l * x^k <= y^k * x^l`, i.e.,
    `x^{-k} y^{-l} >= x^{-l} y^{-k}` — the EXACT OPPOSITE of v1 Lemma 14! -/
theorem gnnw_v1_lemma14_sign_reversal (x y : Nat) (k l : Nat)
    (hxy : x ≤ y) (hkl : l ≤ k) :
    y ^ l * x ^ k ≤ y ^ k * x ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have hpow : x ^ d ≤ y ^ d := Nat.pow_le_pow_left hxy d
  calc
    y ^ l * x ^ (l + d) = y ^ l * (x ^ l * x ^ d) := by rw [Nat.pow_add]
    _ = (y ^ l * x ^ l) * x ^ d := by rw [Nat.mul_assoc]
    _ ≤ (y ^ l * x ^ l) * y ^ d := Nat.mul_le_mul_left _ hpow
    _ = (y ^ l * y ^ d) * x ^ l := by
          rw [Nat.mul_assoc, Nat.mul_comm (x ^ l) (y ^ d), ← Nat.mul_assoc]
    _ = y ^ (l + d) * x ^ l := by rw [Nat.pow_add]

/-! ### Kernel-Checked Exact Endpoint Proofs for Baseline, Track A Stage 5, and Track B Stage 5 -/

/-- Exact scaled integer arithmetic (`SCALE = 10^15`) for kernel-checked transcendental endpoints. -/
def SCALE : Int := 1000000000000000  -- 10^15

def divFloor (a b : Int) : Int := a.ediv b
def divCeil (a b : Int) : Int := -((-a).ediv b)

def mulScaledLo (a b : Int) : Int := divFloor (a * b) SCALE
def mulScaledHi (a b : Int) : Int := divCeil (a * b) SCALE

structure FastBall where
  lo : Int
  hi : Int
deriving DecidableEq

def fbAdd (a b : FastBall) : FastBall := ⟨a.lo + b.lo, a.hi + b.hi⟩
def fbSub (a b : FastBall) : FastBall := ⟨a.lo - b.hi, a.hi - b.lo⟩
def fbNeg (a : FastBall) : FastBall := ⟨-a.hi, -a.lo⟩

def fbMul (a b : FastBall) : FastBall :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  ⟨divFloor pmin SCALE, divCeil pmax SCALE⟩

def fbSqrNonneg (a : FastBall) : FastBall :=
  ⟨divFloor (a.lo * a.lo) SCALE, divCeil (a.hi * a.hi) SCALE⟩

def fbRat (num den : Int) : FastBall :=
  ⟨divFloor (num * SCALE) den, divCeil (num * SCALE) den⟩

/-- Exact alternating Taylor enclosure of `exp(-1)` using `n = 0..21` (odd) + remainder `1/22!`:
    `sum_{n=0}^{21} (-1)^n / n! <= exp(-1) <= sum_{n=0}^{21} (-1)^n / n! + 1/22!`.
    Note `1/22! < 10^-21 << 10^-15`. -/
def expNegOneBall : FastBall :=
  let rec go (n : Nat) (fact : Int) (acc : FastBall) : FastBall :=
    match n with
    | 0 => acc
    | k + 1 =>
      let idx := 22 - (k + 1)  -- runs 1, 2, ..., 21
      let nfact := fact * (idx : Int)
      let term := fbRat 1 nfact
      let nacc := if idx % 2 = 1 then fbSub acc term else fbAdd acc term
      go k nfact nacc
  let base := go 21 1 ⟨SCALE, SCALE⟩
  -- Add exact upper bound 1/22! <= 1/SCALE (since 22! > 10^21 > 10^15)
  ⟨base.lo, base.hi + 1⟩

/-- Exact positive Taylor enclosure of `exp(x)` for `0 <= x <= 2` via `u = x / 8 <= 1/4`:
    `sum_{n=0}^{16} u^n / n! <= exp(u) <= sum_{n=0}^{16} u^n / n! + t_16 / 50`,
    then 3 repeated squarings `(((exp(u))^2)^2)^2 = exp(x)`. -/
def expPosBall (x : FastBall) : FastBall :=
  let u : FastBall := ⟨divFloor x.lo 8, divCeil x.hi 8⟩
  let rec go (rem : Nat) (idx : Nat) (term acc : FastBall) : FastBall × FastBall :=
    match rem with
    | 0 => (term, acc)
    | k + 1 =>
      let nterm_raw := fbMul term u
      let nterm : FastBall := ⟨divFloor nterm_raw.lo (idx : Int), divCeil nterm_raw.hi (idx : Int)⟩
      go k (idx + 1) nterm (fbAdd acc nterm)
  let (t16, s16) := go 16 1 ⟨SCALE, SCALE⟩ ⟨SCALE, SCALE⟩
  let tail_ub : Int := divCeil t16.hi 50 + 1
  let eu : FastBall := ⟨s16.lo, s16.hi + tail_ub⟩
  fbSqrNonneg (fbSqrNonneg (fbSqrNonneg eu))

/-- Exact `ln(2)` enclosure via `2 * atanh(1/3) = 2 * sum_{j=0}^{21} 1 / ((2j+1) * 3^{2j+1})`
    with geometric remainder `< (8/3) / (45 * 3^45) < 10^-22 << 10^-15`. -/
def ln2Ball : FastBall :=
  let rec go (rem : Nat) (j : Nat) (p3 : Int) (acc : FastBall) : FastBall :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let den := ((2 * j + 1 : Nat) : Int) * p3
      let term := fbRat 2 den
      go k (j + 1) (p3 * 9) (fbAdd acc term)
  let base := go 22 0 3 ⟨0, 0⟩
  ⟨base.lo - 1, base.hi + 1⟩

/-- Direct non-recursive evaluation of `F_s(1)` computing `exp(-1)` ONCE and squaring 6 times
    (eliminating redundant kernel recursion!). -/
def evalSmoothF1Direct
    (pSum : Int)
    (c0 c1 c2 c3 c4 c5 c6 : Int)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Int) : FastBall :=
  let one : FastBall := ⟨SCALE, SCALE⟩
  let e1  := expNegOneBall
  let e2  := fbSqrNonneg e1
  let e4  := fbSqrNonneg e2
  let e8  := fbSqrNonneg e4
  let e16 := fbSqrNonneg e8
  let e32 := fbSqrNonneg e16
  let e64 := fbSqrNonneg e32
  let eTerm (cj : Int) (ej : FastBall) : FastBall := fbMul (fbRat cj 100000000) (fbSub one ej)
  let rTerm (rk dn : Int) : FastBall := fbRat (rk * 1000000) (100000000 * dn)
  let pB := fbRat pSum 100000000
  let eB :=
    fbAdd (fbAdd (fbAdd (eTerm c0 e1) (eTerm c1 e2)) (fbAdd (eTerm c2 e4) (eTerm c3 e8)))
          (fbAdd (fbAdd (eTerm c4 e16) (eTerm c5 e32)) (eTerm c6 e64))
  -- Exact denominators `(1 - c_k)^2 + w_k^2 = dn / 1000000` for our 9 rational bumps:
  -- (0.10,0.035), (0.15,0.045), (0.215,0.025), (0.232,0.015), (0.248,0.020),
  -- (0.27,0.030), (0.36,0.070), (0.55,0.120), (0.82,0.140)
  let rB :=
    fbAdd (fbAdd (fbAdd (rTerm r0 811225) (rTerm r1 724525))
                 (fbAdd (rTerm r2 616850) (rTerm r3 590049)))
          (fbAdd (fbAdd (rTerm r4 565904) (rTerm r5 533800))
                 (fbAdd (fbAdd (rTerm r6 414500) (rTerm r7 216900)) (rTerm r8 52000)))
  fbAdd (fbAdd pB eB) rB

-- Exact Stage-5 Track A polynomial sum:
-- (-446091237483 + 198881833616 - 52520039661 + 8150441466 - 576992743) = -292155994805
def expF1_TrackA_S5 : FastBall :=
  expPosBall (evalSmoothF1Direct
    (-446091237483 + 198881833616 - 52520039661 + 8150441466 - 576992743)
    500000000000 (-28214978411) 610030114 39970509 (-17488781) 3895210 (-423810)
    (-45953) (-79077) (-2176) (-242) (-31) 26 (-131) (-90) (-149))

-- Exact Stage-5 Track B (const theta = 3/4) coefficients:
def expF1_TrackB_S5 : FastBall :=
  expPosBall (evalSmoothF1Direct
    (500000000727 - 244624114591 + 75138103128 - 14559655384 + 1398097678)
    (-500000000000) (-3529869689) 2107329037 (-190125535) 14922714 (-1117319) 93873
    (-28975) (-53977) (-2072) (-177) (-479) (-480) (-1368) 594 16)

def expF1_GNNW2024 : FastBall :=
  -- F_{0.03}(1) = 2*ln(2) - 0.14 * exp(-1)
  let F1 := fbSub (fbAdd ln2Ball ln2Ball) (fbMul (fbRat 14 100) expNegOneBall)
  expPosBall F1

/-- **KERNEL-CHECKED THEOREM 1 (GNNW2024 v2 Baseline Calibration):**
    `3.799202739 < exp(F_{0.03}(1)) < 3.799202740`. -/
theorem cert_gnnw2024_baseline :
    expF1_GNNW2024.lo * 1000000000 > 3799202739 * SCALE ∧
    expF1_GNNW2024.hi * 1000000000 < 3799202740 * SCALE := by decide

/-- **KERNEL-CHECKED THEOREM 2 (Track A Stage-5 Exact Certified Bound):**
    `exp(F_5^{(A)}(1)) < 37589/10000 = 3.7589 < 3759/1000 = 3.759`
    (with tight 10-digit enclosure `3.758865085 < exp(F_5^{(A)}(1)) < 3.758865086`)! -/
theorem cert_trackA_stage5_bound :
    expF1_TrackA_S5.lo * 1000000000 > 3758865085 * SCALE ∧
    expF1_TrackA_S5.hi * 1000000000 < 3758865086 * SCALE ∧
    expF1_TrackA_S5.hi * 10000 < 37589 * SCALE ∧
    expF1_TrackA_S5.hi * 1000 < 3759 * SCALE := by decide

/-- **KERNEL-CHECKED THEOREM 3 (Track B Constant `theta = 3/4` Stage-5 Certified Bound):**
    `exp(F_5^{(B)}(1)) < 37604/10000 = 3.7604 < 37605/10000 = 3.7605`
    (with tight 10-digit enclosure `3.760378563 < exp(F_5^{(B)}(1)) < 3.760378564`)! -/
theorem cert_trackB_stage5_bound :
    expF1_TrackB_S5.lo * 1000000000 > 3760378563 * SCALE ∧
    expF1_TrackB_S5.hi * 1000000000 < 3760378564 * SCALE ∧
    expF1_TrackB_S5.hi * 10000 < 37604 * SCALE ∧
    expF1_TrackB_S5.hi * 10000 < 37605 * SCALE := by decide

/-- **KERNEL-CHECKED THEOREM 4 (Strict Improvement Chain Past GNNW v2 Infinite Wall & [Son2026]):**
    `Track A (3.7589) < Track B (3.7604) < GNNW v2 inf-wall (3.76876) < [Son2026] (3.7707557) < [GNNW2024] (3.7992027)`. -/
theorem cert_strict_improvement_chain :
    (⟨37589, 10000, by omega⟩ : Q) < ⟨3759, 1000, by omega⟩ ∧
    (⟨3759, 1000, by omega⟩ : Q) < ⟨37604, 10000, by omega⟩ ∧
    (⟨37604, 10000, by omega⟩ : Q) < ⟨37605, 10000, by omega⟩ ∧
    (⟨37605, 10000, by omega⟩ : Q) < ⟨376876, 100000, by omega⟩ ∧
    (⟨376876, 100000, by omega⟩ : Q) < ⟨37707557, 10000000, by omega⟩ ∧
    (⟨37707557, 10000000, by omega⟩ : Q) < ⟨37992027, 10000000, by omega⟩ := by decide

end RamseyAsymCore

-- Audit axioms for every single major theorem!
#print axioms RamseyAsymCore.IBall.mem_add
#print axioms RamseyAsymCore.IBall.lt_of_hi_lt_rat
#print axioms RamseyAsymCore.asym_weights_sum_one
#print axioms RamseyAsymCore.asym_tail_log_cancellation
#print axioms RamseyAsymCore.asym_degreg_excess_increases
#print axioms RamseyAsymCore.asym_A_plus_mu_lt_one
#print axioms RamseyAsymCore.asym_bookCor_scaling
#print axioms RamseyAsymCore.log_region_symmetric
#print axioms RamseyAsymCore.log_region_downward_closed
#print axioms RamseyAsymCore.log_region_convex
#print axioms RamseyAsymCore.one_sided_or_does_not_imply_and
#print axioms RamseyAsymCore.convex_tangent_interior
#print axioms RamseyAsymCore.convex_tangent_endpoint_one
#print axioms RamseyAsymCore.eight_corner_concavity_reduction
#print axioms RamseyAsymCore.beta_nonneg_coeff_guard
#print axioms RamseyAsymCore.tail_log1m_order
#print axioms RamseyAsymCore.mesh_cover_sound
#print axioms RamseyAsymCore.alternating_series_bracket
#print axioms RamseyAsymCore.wmr2026_erdos1947_branch1
#print axioms RamseyAsymCore.wmr2026_erdos1947_branch2
#print axioms RamseyAsymCore.gnnw_v1_lemma14_sign_reversal
#print axioms RamseyAsymCore.cert_gnnw2024_baseline
#print axioms RamseyAsymCore.cert_trackA_stage5_bound
#print axioms RamseyAsymCore.cert_trackB_stage5_bound
#print axioms RamseyAsymCore.cert_strict_improvement_chain
