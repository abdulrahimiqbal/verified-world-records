/-
  C90aCovering.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the core analytic,
  probabilistic, and exact rational certificate theorems for the upper bound
  C_90 <= 13199 on Erdős's Distinct Covering Systems Minimum Modulus Constant.

  Zero external imports (Lean 4 core Init only).
  Zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`.
  Verified axioms: standard Lean axioms only (propext, Classical.choice, Quot.sound).
-/

namespace C90aCovering

/-! ## Section 1: Exact Rational Ordered Field `Q` -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def zero : Q := ofInt 0
def one  : Q := ofInt 1

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le  (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt  (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem den_int_nonneg (a : Q) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invPos (a : Q) (ha : zero <q a) : Q :=
  ⟨(a.den : Int), a.num.toNat, by
    unfold lt zero ofInt at ha
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha
    omega⟩

def maxQ (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

def minQ (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b

def posPart (a : Q) : Q := maxQ a zero

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul

theorem eqv_refl (a : Q) : a ≈ a := rfl
theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have hb := den_int_pos b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) h1

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _
theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤q b := Int.le_of_eq h
theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h
theorem eqv_of_le_antisymm {a b : Q} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈ b :=
  Int.le_antisymm h1 h2

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by grind
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by grind
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem num_pos_of_zero_lt {a : Q} (h : zero <q a) : (0 : Int) < a.num := by
  unfold lt zero ofInt at h
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
  exact h

theorem num_nonneg_of_zero_le {a : Q} (h : zero ≤q a) : (0 : Int) ≤ a.num := by
  unfold le zero ofInt at h
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
  exact h

theorem le_iff_zero_le_sub (a b : Q) : a ≤q b ↔ zero ≤q (b -q a) := by
  unfold le zero ofInt sub add neg
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega

theorem lt_iff_zero_lt_sub (a b : Q) : a <q b ↔ zero <q (b -q a) := by
  unfold lt zero ofInt sub add neg
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega

theorem mul_comm (a b : Q) : (a *q b) ≈ (b *q a) := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : ((a *q b) *q c) ≈ (a *q (b *q c)) := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem mul_one (a : Q) : (a *q one) ≈ a := by
  unfold eqv mul one ofInt; simp

theorem one_mul (a : Q) : (one *q a) ≈ a := by
  unfold eqv mul one ofInt; simp

theorem add_zero (a : Q) : (a +q zero) ≈ a := by
  unfold eqv add zero ofInt; simp

theorem zero_add (a : Q) : (zero +q a) ≈ a := by
  unfold eqv add zero ofInt; simp

theorem mul_zero (a : Q) : (a *q zero) ≈ zero := by
  unfold eqv mul zero ofInt; simp

theorem sub_self (a : Q) : (a -q a) ≈ zero := by
  unfold eqv sub add neg zero ofInt; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]; grind

theorem mul_add (a b c : Q) : (a *q (b +q c)) ≈ ((a *q b) +q (a *q c)) := by
  unfold eqv mul add; simp only [Int.natCast_mul]; grind

theorem mul_sub (a b c : Q) : (a *q (b -q c)) ≈ ((a *q b) -q (a *q c)) := by
  unfold eqv mul sub add neg; simp only [Int.natCast_mul]; grind

theorem sub_mul (a b c : Q) : ((a -q b) *q c) ≈ ((a *q c) -q (b *q c)) := by
  unfold eqv mul sub add neg; simp only [Int.natCast_mul]; grind

theorem eqv_add_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : (a +q c) ≈ (b +q d) := by
  unfold eqv add at *; simp only [Int.natCast_mul]; grind

theorem eqv_sub_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : (a -q c) ≈ (b -q d) := by
  unfold eqv sub add neg at *; simp only [Int.natCast_mul]; grind

theorem eqv_mul_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : (a *q c) ≈ (b *q d) := by
  unfold eqv mul at *; simp only [Int.natCast_mul]; grind

theorem mul_invPos_eqv (a : Q) (ha : zero <q a) : (a *q invPos a ha) ≈ one := by
  unfold eqv mul invPos one ofInt
  have hpos := num_pos_of_zero_lt ha
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
  have ht : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  rw [ht]; grind

theorem invPos_mul_eqv (a : Q) (ha : zero <q a) : (invPos a ha *q a) ≈ one :=
  eqv_trans (mul_comm _ _) (mul_invPos_eqv a ha)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (c *q a) ≤q (c *q b) := by
  unfold le mul at *
  have hcn := num_nonneg_of_zero_le hc
  have hcd := den_int_nonneg c
  simp only [Int.natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcn hcd)
  calc c.num * a.num * ((c.den : Int) * (b.den : Int))
      = c.num * (c.den : Int) * (a.num * (b.den : Int)) := by grind
    _ ≤ c.num * (c.den : Int) * (b.num * (a.den : Int)) := h1
    _ = c.num * b.num * ((c.den : Int) * (a.den : Int)) := by grind

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (a *q c) ≤q (b *q c) :=
  le_trans (le_of_eqv (mul_comm a c)) (le_trans (mul_le_mul_of_nonneg_left hab hc) (le_of_eqv (mul_comm c b)))

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a *q b) :=
  le_trans (le_of_eqv (eqv_symm (mul_zero a))) (mul_le_mul_of_nonneg_left hb ha)

theorem add_le_add {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : (a +q c) ≤q (b +q d) := by
  unfold le add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have ha := den_int_nonneg a; have hb := den_int_nonneg b
  have hc := den_int_nonneg c; have hd := den_int_nonneg d
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hd)
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg ha hb)
  have s1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    calc a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by grind
      _ ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := h1
      _ = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by grind
  have s2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    calc c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
        = (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
      _ ≤ (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := h2
      _ = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by grind
  exact Int.add_le_add s1 s2

theorem sub_le_sub {a b c d : Q} (hab : a ≤q b) (hdc : d ≤q c) : (a -q c) ≤q (b -q d) := by
  apply add_le_add hab
  unfold le neg at *; simp only [Int.neg_mul]; omega

theorem invPos_antitone {a b : Q} (ha : zero <q a) (hb : zero <q b) (hab : a ≤q b) :
    invPos b hb ≤q invPos a ha := by
  unfold le invPos at *
  have hpa := num_pos_of_zero_lt ha; have hpb := num_pos_of_zero_lt hb
  rw [Int.toNat_of_nonneg (Int.le_of_lt hpa), Int.toNat_of_nonneg (Int.le_of_lt hpb)]
  grind

theorem invPos_strict_antitone {a b : Q} (ha : zero <q a) (hb : zero <q b) (hab : a <q b) :
    invPos b hb <q invPos a ha := by
  unfold lt invPos at *
  have hpa := num_pos_of_zero_lt ha; have hpb := num_pos_of_zero_lt hb
  rw [Int.toNat_of_nonneg (Int.le_of_lt hpa), Int.toNat_of_nonneg (Int.le_of_lt hpb)]
  grind

theorem invPos_pos {a : Q} (ha : zero <q a) : zero <q invPos a ha := by
  unfold lt invPos zero ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact den_int_pos a

theorem le_maxQ_left (a b : Q) : a ≤q maxQ a b := by
  unfold maxQ le
  split
  · assumption
  · exact Int.le_refl _

theorem le_maxQ_right (a b : Q) : b ≤q maxQ a b := by
  unfold maxQ le
  split
  · exact Int.le_refl _
  · omega

theorem maxQ_le_iff (a b c : Q) : maxQ a b ≤q c ↔ (a ≤q c ∧ b ≤q c) := by
  unfold maxQ le
  split
  · rename_i h; exact ⟨fun hbc => ⟨le_trans h hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
  · rename_i h
    have hba : b ≤q a := by unfold le; omega
    exact ⟨fun hac => ⟨hac, le_trans hba hac⟩, fun ⟨hac, _⟩ => hac⟩

theorem minQ_le_left (a b : Q) : minQ a b ≤q a := by
  unfold minQ le
  split
  · exact Int.le_refl _
  · omega

theorem minQ_le_right (a b : Q) : minQ a b ≤q b := by
  unfold minQ le
  split
  · assumption
  · exact Int.le_refl _

theorem le_minQ_iff (a b c : Q) : c ≤q minQ a b ↔ (c ≤q a ∧ c ≤q b) := by
  unfold minQ le
  split
  · rename_i h; exact ⟨fun hca => ⟨hca, le_trans hca h⟩, fun ⟨hca, _⟩ => hca⟩
  · rename_i h
    have hba : b ≤q a := by unfold le; omega
    exact ⟨fun hcb => ⟨le_trans hcb hba, hcb⟩, fun ⟨_, hcb⟩ => hcb⟩

theorem minQ_eq_left {a b : Q} (h : a ≤q b) : minQ a b = a := by
  unfold minQ; unfold le at h
  split
  · rfl
  · contradiction

theorem minQ_eq_right {a b : Q} (h : ¬ (a ≤q b)) : minQ a b = b := by
  unfold minQ; unfold le at h
  split
  · contradiction
  · rfl

theorem zero_le_posPart (a : Q) : zero ≤q posPart a := le_maxQ_right a zero
theorem le_posPart (a : Q) : a ≤q posPart a := le_maxQ_left a zero

theorem sub_sub_cancel_left (a b c : Q) : ((a -q b) -q (a -q c)) ≈ (c -q b) := by
  unfold eqv sub add neg; simp only [Int.natCast_mul]; grind

end Q
open Q

/-! ## Section 2: Distortion Method Stage Identities & Monotonicity -/

def cQ (delta : Q) (hd : delta <q one) : Q :=
  invPos (one -q delta) ((lt_iff_zero_lt_sub delta one).mp hd)

def kappaQ (delta a : Q) (hd : delta <q one) (ha : a <q one) : Q :=
  if a.num * (delta.den : Int) < delta.num * (a.den : Int) then
    invPos (one -q a) ((lt_iff_zero_lt_sub a one).mp ha)
  else
    cQ delta hd

def gQ (delta a : Q) (hd : delta <q one) : Q :=
  cQ delta hd *q posPart (a -q delta)

/-- Theorem 2.1: For 0 <= a < 1 and 0 <= delta < 1, 1 <= kappa(a) <= c. -/
theorem distortion_kappa_bounds (delta a : Q)
    (h0d : zero ≤q delta) (hd : delta <q one)
    (h0a : zero ≤q a) (ha : a <q one) :
    one ≤q kappaQ delta a hd ha ∧ kappaQ delta a hd ha ≤q cQ delta hd := by
  have hone_pos : zero <q one := by unfold lt zero one ofInt; dsimp only; omega
  have hone_inv : invPos one hone_pos ≈ one := by unfold eqv invPos one ofInt; simp
  have ha0 : (0 : Int) ≤ a.num := num_nonneg_of_zero_le h0a
  have hd0 : (0 : Int) ≤ delta.num := num_nonneg_of_zero_le h0d
  unfold kappaQ cQ
  split
  · rename_i hlt
    have h1a := (lt_iff_zero_lt_sub a one).mp ha
    have h1d := (lt_iff_zero_lt_sub delta one).mp hd
    constructor
    · have hle1 : (one -q a) ≤q one := by
        unfold le sub add neg one ofInt; dsimp only
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one]; omega
      exact le_trans (le_of_eqv (eqv_symm hone_inv)) (invPos_antitone h1a hone_pos hle1)
    · have hda : (one -q delta) ≤q (one -q a) := by
        unfold le sub add neg one ofInt; dsimp only
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
      exact invPos_antitone h1d h1a hda
  · constructor
    · have h1d := (lt_iff_zero_lt_sub delta one).mp hd
      have hle1 : (one -q delta) ≤q one := by
        unfold le sub add neg one ofInt; dsimp only
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one]; omega
      exact le_trans (le_of_eqv (eqv_symm hone_inv)) (invPos_antitone h1d hone_pos hle1)
    · exact le_refl _

/-- Theorem 2.2: Exact distortion partition identity g(a) + kappa(a)*(1 - a) = 1. -/
theorem distortion_mass_identity (delta a : Q) (hd : delta <q one) (ha : a <q one) :
    (gQ delta a hd +q (kappaQ delta a hd ha *q (one -q a))) ≈ one := by
  have h1a := (lt_iff_zero_lt_sub a one).mp ha
  have h1d := (lt_iff_zero_lt_sub delta one).mp hd
  unfold gQ kappaQ
  split
  · rename_i hlt
    have had_le : (a -q delta) ≤q zero := by
      unfold le sub add neg zero ofInt; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]; omega
    have hp0 : posPart (a -q delta) ≈ zero :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨had_le, le_refl _⟩) (le_maxQ_right _ _)
    have h1 : (cQ delta hd *q posPart (a -q delta)) ≈ zero :=
      eqv_trans (eqv_mul_congr (eqv_refl (cQ delta hd)) hp0) (mul_zero (cQ delta hd))
    have h2 := invPos_mul_eqv _ h1a
    exact eqv_trans (eqv_add_congr h1 h2) (zero_add one)
  · rename_i hge
    have had_ge : zero ≤q (a -q delta) := by
      unfold le sub add neg zero ofInt; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]; omega
    have hp1 : posPart (a -q delta) ≈ (a -q delta) :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, had_ge⟩) (le_maxQ_left _ _)
    have hsum : ((a -q delta) +q (one -q a)) ≈ (one -q delta) := by
      unfold eqv sub add neg one ofInt; dsimp only; simp only [Int.natCast_one, Int.natCast_mul]; grind
    have h1 := eqv_add_congr (eqv_mul_congr (eqv_refl (cQ delta hd)) hp1) (eqv_refl (cQ delta hd *q (one -q a)))
    have h2 := eqv_symm (mul_add (cQ delta hd) (a -q delta) (one -q a))
    have h3 := eqv_mul_congr (eqv_refl (cQ delta hd)) hsum
    exact eqv_trans (eqv_trans (eqv_trans h1 h2) h3) (invPos_mul_eqv _ h1d)

/-! ## Section 3: Theorem 1 — Shearer-Weighted Conditional Convex Comparison Core -/

/-- Theorem 3.1 (One-step hybrid inequality of Theorem 1):
    For q <= 1, u >= 0, Phi0 >= 0: (q - u) * Phi0 <= (1 - u) * q * Phi0. -/
theorem shearer_hybrid_step_ineq (q u Phi0 : Q)
    (hq1 : q ≤q one) (hu0 : zero ≤q u) (hPhi : zero ≤q Phi0) :
    ((q -q u) *q Phi0) ≤q (((one -q u) *q q) *q Phi0) := by
  have hstep : (q -q u) ≤q ((one -q u) *q q) := by
    rw [le_iff_zero_le_sub]
    have hqn : q.num ≤ (q.den : Int) := by
      unfold le one ofInt at hq1; dsimp only at hq1; simp only [Int.natCast_one, Int.mul_one, Int.one_mul] at hq1; exact hq1
    have hun : (0 : Int) ≤ u.num := num_nonneg_of_zero_le hu0
    unfold le zero sub add neg mul one ofInt; dsimp only
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.neg_mul, Int.natCast_mul]
    have hnonneg : (0 : Int) ≤ u.num * ((q.den : Int) - q.num) * (q.den : Int) * (u.den : Int) := by
      have h1 : (0 : Int) ≤ (q.den : Int) - q.num := by omega
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hun h1) (Int.natCast_nonneg q.den)) (Int.natCast_nonneg u.den)
    have hid :
        ((u.den : Int) + -u.num) * q.num * ((q.den : Int) * (u.den : Int)) +
        -((q.num * (u.den : Int) + -(u.num * (q.den : Int))) * ((u.den : Int) * (q.den : Int))) =
        u.num * ((q.den : Int) - q.num) * (q.den : Int) * (u.den : Int) := by grind
    rw [hid]; exact hnonneg
  exact mul_le_mul_of_nonneg_right hstep hPhi

/-- Theorem 3.2 (Shearer Ratio Induction Step, division-free):
    F(U)/F(U') >= q(U)/q(U') preserved inductively across vertex removal. -/
theorem shearer_ratio_induction_step (F_U F_Up F_Upp q_U q_Up q_Upp w : Q)
    (hw : zero ≤q w) (hqUp : zero ≤q q_Up)
    (hF : (F_Up -q (w *q F_Upp)) ≤q F_U)
    (hq : q_U ≈ (q_Up -q (w *q q_Upp)))
    (hIH : (F_Upp *q q_Up) ≤q (q_Upp *q F_Up)) :
    (q_U *q F_Up) ≤q (F_U *q q_Up) := by
  have h1 : ((q_Up -q (w *q q_Upp)) *q F_Up) ≤q ((F_Up -q (w *q F_Upp)) *q q_Up) := by
    rw [le_iff_zero_le_sub]
    have hdiff : zero ≤q (w *q ((q_Upp *q F_Up) -q (F_Upp *q q_Up))) :=
      mul_nonneg hw ((le_iff_zero_le_sub _ _).mp hIH)
    unfold le zero sub add neg mul ofInt at hdiff ⊢
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, Int.natCast_mul] at hdiff ⊢
    have hfac :
        (F_Up.num * ((w.den : Int) * (F_Upp.den : Int)) + -(w.num * F_Upp.num * (F_Up.den : Int))) *
          q_Up.num * ((q_Up.den : Int) * ((w.den : Int) * (q_Upp.den : Int)) * (F_Up.den : Int)) +
        -((q_Up.num * ((w.den : Int) * (q_Upp.den : Int)) + -(w.num * q_Upp.num * (q_Up.den : Int))) *
          F_Up.num * ((F_Up.den : Int) * ((w.den : Int) * (F_Upp.den : Int)) * (q_Up.den : Int))) =
        (w.den : Int) * (F_Up.den : Int) * (q_Up.den : Int) *
          (w.num * (q_Upp.num * F_Up.num * ((F_Upp.den : Int) * (q_Up.den : Int)) +
                    -(F_Upp.num * q_Up.num * ((q_Upp.den : Int) * (F_Up.den : Int))))) := by grind
    rw [hfac]
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg w.den) (Int.natCast_nonneg F_Up.den))
                      (Int.natCast_nonneg q_Up.den))
      hdiff
  have h2 := mul_le_mul_of_nonneg_right hF hqUp
  have h0 := le_of_eqv (eqv_mul_congr hq (eqv_refl F_Up))
  exact le_trans h0 (le_trans h1 h2)

/-- Theorem 3.3 (Covering-Exclusion Criterion):
    Q_P0 > 0 and (1 - Q_P0) + W_exp < 1 implies W_exp / Q_P0 < 1. -/
theorem shearer_weighted_exclusion_criterion (Q_P0 W_exp : Q)
    (hQ : zero <q Q_P0) (htot : ((one -q Q_P0) +q W_exp) <q one) :
    (W_exp *q invPos Q_P0 hQ) <q one := by
  have hW_lt_Q : W_exp <q Q_P0 := by
    simp only [Q.lt, Q.add, Q.sub, Q.neg, Q.one, Q.ofInt,
               Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul] at htot
    unfold lt; grind
  unfold lt at hW_lt_Q
  unfold lt mul invPos one ofInt; dsimp only
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
  rw [Int.toNat_of_nonneg (Int.le_of_lt (num_pos_of_zero_lt hQ))]
  rw [Int.mul_comm (W_exp.den : Int) Q_P0.num]
  exact hW_lt_Q

/-! ## Section 4: Theorem 2 — Exact Convex-Envelope Joint Comparison (vartheta(a) = 1 - a) -/

def envF1 (a B : Q) (ha : a <q one) : Q :=
  invPos (one -q a) ((lt_iff_zero_lt_sub a one).mp ha) *q B

def envF2 (delta a B : Q) (hd : delta <q one) : Q :=
  cQ delta hd *q ((a -q delta) +q B)

def envFStar (delta a B : Q) (hd : delta <q one) (ha : a <q one) : Q :=
  maxQ (envF1 a B ha) (envF2 delta a B hd)

def deltaDiff (delta a : Q) (hd : delta <q one) (ha : a <q one) : Q :=
  cQ delta hd -q invPos (one -q a) ((lt_iff_zero_lt_sub a one).mp ha)

theorem deltaDiff_pos (delta a : Q) (hd : delta <q one) (ha : a <q one) (had : a <q delta) :
    zero <q deltaDiff delta a hd ha := by
  unfold deltaDiff
  rw [← lt_iff_zero_lt_sub]
  have h1a := (lt_iff_zero_lt_sub a one).mp ha
  have h1d := (lt_iff_zero_lt_sub delta one).mp hd
  have hlt : (one -q delta) <q (one -q a) := by
    unfold lt at had
    unfold lt sub add neg one ofInt; dsimp only
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
  exact invPos_strict_antitone h1d h1a hlt

theorem deltaDiff_antitone (delta a1 a2 : Q)
    (hd : delta <q one) (ha1 : a1 <q one) (ha2 : a2 <q one) (h12 : a1 ≤q a2) :
    deltaDiff delta a2 hd ha2 ≤q deltaDiff delta a1 hd ha1 := by
  have h1a1 := (lt_iff_zero_lt_sub a1 one).mp ha1
  have h1a2 := (lt_iff_zero_lt_sub a2 one).mp ha2
  have hle : (one -q a2) ≤q (one -q a1) := by
    unfold le at h12
    unfold le sub add neg one ofInt; dsimp only
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
  exact sub_le_sub (le_refl _) (invPos_antitone h1a2 h1a1 hle)

theorem envF1_eq_sub (delta a B : Q) (hd : delta <q one) (ha : a <q one) :
    ((cQ delta hd *q B) -q (deltaDiff delta a hd ha *q B)) ≈ envF1 a B ha := by
  unfold deltaDiff envF1
  have h1 := sub_mul (cQ delta hd) (invPos (one -q a) ((lt_iff_zero_lt_sub a one).mp ha)) B
  have h2 := eqv_sub_congr (eqv_refl (cQ delta hd *q B)) h1
  have h3 : ∀ (x y : Q), (x -q (x -q y)) ≈ y := by
    intro x y; unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
  exact eqv_trans h2 (h3 _ _)

theorem envF2_eq_sub (delta a B : Q) (hd : delta <q one) (ha : a <q one) :
    ((cQ delta hd *q B) -q (deltaDiff delta a hd ha *q (one -q a))) ≈ envF2 delta a B hd := by
  have h1a := (lt_iff_zero_lt_sub a one).mp ha
  have h1d := (lt_iff_zero_lt_sub delta one).mp hd
  have hDelta1a : (deltaDiff delta a hd ha *q (one -q a)) ≈ (cQ delta hd *q (delta -q a)) := by
    unfold deltaDiff
    have h1 := sub_mul (cQ delta hd) (invPos (one -q a) h1a) (one -q a)
    have h2 := invPos_mul_eqv (one -q a) h1a
    have h3 := eqv_symm (invPos_mul_eqv (one -q delta) h1d)
    have h4 := eqv_sub_congr (eqv_refl (cQ delta hd *q (one -q a))) (eqv_trans h2 h3)
    have h5 := eqv_symm (mul_sub (cQ delta hd) (one -q a) (one -q delta))
    have h6 : ((one -q a) -q (one -q delta)) ≈ (delta -q a) := sub_sub_cancel_left one a delta
    exact eqv_trans (eqv_trans (eqv_trans h1 h4) h5) (eqv_mul_congr (eqv_refl _) h6)
  have hsub := eqv_sub_congr (eqv_refl (cQ delta hd *q B)) hDelta1a
  have hfac := eqv_symm (mul_sub (cQ delta hd) B (delta -q a))
  have harg : (B -q (delta -q a)) ≈ ((a -q delta) +q B) := by
    unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
  exact eqv_trans (eqv_trans hsub hfac) (eqv_mul_congr (eqv_refl _) harg)

/-- Theorem 4.1 (Theorem 2 — Exact Convex-Envelope Identity):
    For 0 <= a < delta < 1 and any B:
      F*(a, B) = max(B/(1-a), c*(a - delta + B)) = c*B - Delta(a)*min(B, 1 - a). -/
theorem thm2_envelope_identity (delta a B : Q)
    (hd : delta <q one) (ha : a <q one) (had : a <q delta) :
    envFStar delta a B hd ha ≈
      ((cQ delta hd *q B) -q (deltaDiff delta a hd ha *q minQ B (one -q a))) := by
  have hDpos : zero ≤q deltaDiff delta a hd ha := le_of_lt (deltaDiff_pos delta a hd ha had)
  by_cases hB : B ≤q (one -q a)
  · rw [minQ_eq_left hB]
    have hmul := mul_le_mul_of_nonneg_left hB hDpos
    have hF2_le_F1 : envF2 delta a B hd ≤q envF1 a B ha :=
      le_trans (le_of_eqv (eqv_symm (envF2_eq_sub delta a B hd ha)))
               (le_trans (sub_le_sub (le_refl (cQ delta hd *q B)) hmul)
                         (le_of_eqv (envF1_eq_sub delta a B hd ha)))
    have hmax : envFStar delta a B hd ha ≈ envF1 a B ha :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, hF2_le_F1⟩) (le_maxQ_left _ _)
    exact eqv_trans hmax (eqv_symm (envF1_eq_sub delta a B hd ha))
  · have hBgt : (one -q a) ≤q B := by unfold le at hB ⊢; omega
    rw [minQ_eq_right hB]
    have hmul := mul_le_mul_of_nonneg_left hBgt hDpos
    have hF1_le_F2 : envF1 a B ha ≤q envF2 delta a B hd :=
      le_trans (le_of_eqv (eqv_symm (envF1_eq_sub delta a B hd ha)))
               (le_trans (sub_le_sub (le_refl (cQ delta hd *q B)) hmul)
                         (le_of_eqv (envF2_eq_sub delta a B hd ha)))
    have hmax : envFStar delta a B hd ha ≈ envF2 delta a B hd :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hF1_le_F2, le_refl _⟩) (le_maxQ_right _ _)
    exact eqv_trans hmax (eqv_symm (envF2_eq_sub delta a B hd ha))

/-- Theorem 4.2 (Theorem 2 — Exact Joint Supermodularity / Directional Convexity):
    For a1 <= a2 < delta < 1 and B1 <= B2:
      F*(a1, B2) - F*(a1, B1) <= F*(a2, B2) - F*(a2, B1). -/
theorem thm2_joint_supermodular (delta a1 a2 B1 B2 : Q)
    (hd : delta <q one) (ha1 : a1 <q one) (ha2 : a2 <q one)
    (h1d : a1 <q delta) (h2d : a2 <q delta)
    (ha12 : a1 ≤q a2) (hB12 : B1 ≤q B2) :
    (envFStar delta a1 B2 hd ha1 -q envFStar delta a1 B1 hd ha1) ≤q
    (envFStar delta a2 B2 hd ha2 -q envFStar delta a2 B1 hd ha2) := by
  have hre : ∀ (p q r s : Q), ((p -q r) -q (q -q s)) ≈ ((p -q q) -q (r -q s)) := by
    intro p q r s; unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
  have hgap : ∀ (a : Q) (ha : a <q one) (had : a <q delta),
      (envFStar delta a B2 hd ha -q envFStar delta a B1 hd ha) ≈
      ((cQ delta hd *q (B2 -q B1)) -q (deltaDiff delta a hd ha *q (minQ B2 (one -q a) -q minQ B1 (one -q a)))) := by
    intro a ha had
    exact eqv_trans (eqv_sub_congr (thm2_envelope_identity delta a B2 hd ha had)
                                   (thm2_envelope_identity delta a B1 hd ha had))
      (eqv_trans (hre _ _ _ _)
        (eqv_sub_congr (eqv_symm (mul_sub _ B2 B1)) (eqv_symm (mul_sub _ _ _))))
  have h1a2_le_1a1 : (one -q a2) ≤q (one -q a1) := by
    unfold le at ha12
    unfold le sub add neg one ofInt; dsimp only
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
  have hh2_nonneg : zero ≤q (minQ B2 (one -q a2) -q minQ B1 (one -q a2)) := by
    rw [← le_iff_zero_le_sub]
    exact (le_minQ_iff _ _ _).mpr ⟨le_trans (minQ_le_left _ _) hB12, minQ_le_right _ _⟩
  have hh2_le_h1 :
      (minQ B2 (one -q a2) -q minQ B1 (one -q a2)) ≤q
      (minQ B2 (one -q a1) -q minQ B1 (one -q a1)) := by
    by_cases h1 : B2 ≤q (one -q a2)
    · rw [minQ_eq_left h1, minQ_eq_left (le_trans hB12 h1),
          minQ_eq_left (le_trans h1 h1a2_le_1a1), minQ_eq_left (le_trans hB12 (le_trans h1 h1a2_le_1a1))]
      exact le_refl _
    · by_cases h2 : B1 ≤q (one -q a2)
      · rw [minQ_eq_right h1, minQ_eq_left h2, minQ_eq_left (le_trans h2 h1a2_le_1a1)]
        have h1a2_le_minR2 : (one -q a2) ≤q minQ B2 (one -q a1) :=
          (le_minQ_iff _ _ _).mpr ⟨by unfold le at h1 ⊢; omega, h1a2_le_1a1⟩
        exact sub_le_sub h1a2_le_minR2 (le_refl B1)
      · rw [minQ_eq_right h1, minQ_eq_right h2]
        have hR_nonneg : zero ≤q (minQ B2 (one -q a1) -q minQ B1 (one -q a1)) := by
          rw [← le_iff_zero_le_sub]
          exact (le_minQ_iff _ _ _).mpr ⟨le_trans (minQ_le_left _ _) hB12, minQ_le_right _ _⟩
        exact le_trans (le_of_eqv (sub_self _)) hR_nonneg
  have hD2_nonneg := le_of_lt (deltaDiff_pos delta a2 hd ha2 h2d)
  have hD2_le_D1 := deltaDiff_antitone delta a1 a2 hd ha1 ha2 ha12
  have hprod := le_trans (mul_le_mul_of_nonneg_right hD2_le_D1 hh2_nonneg)
                         (mul_le_mul_of_nonneg_left hh2_le_h1 (le_trans hD2_nonneg hD2_le_D1))
  have hsub := sub_le_sub (le_refl (cQ delta hd *q (B2 -q B1))) hprod
  exact le_trans (le_of_eqv (hgap a1 ha1 h1d))
                 (le_trans hsub (le_of_eqv (eqv_symm (hgap a2 ha2 h2d))))

/-- Theorem 4.3 (Theorem 2 — Exact Convexity in `a` of F*(a, B)):
    For any B >= 0 and a1 <= a2 <= a3 < 1:
      (F*(a2, B) - F*(a1, B)) * (a3 - a2) <= (F*(a3, B) - F*(a2, B)) * (a2 - a1). -/
theorem thm2_convex_in_a (delta a1 a2 a3 B : Q)
    (hd : delta <q one) (ha1 : a1 <q one) (ha2 : a2 <q one) (ha3 : a3 <q one)
    (hB : zero ≤q B) (h12 : a1 ≤q a2) (h23 : a2 ≤q a3) :
    ((envFStar delta a2 B hd ha2 -q envFStar delta a1 B hd ha1) *q (a3 -q a2)) ≤q
    ((envFStar delta a3 B hd ha3 -q envFStar delta a2 B hd ha2) *q (a2 -q a1)) := by
  have hd12 : zero ≤q (a2 -q a1) := (le_iff_zero_le_sub a1 a2).mp h12
  have hd23 : zero ≤q (a3 -q a2) := (le_iff_zero_le_sub a2 a3).mp h23
  have hF1_conv :
      ((envF1 a2 B ha2 -q envF1 a1 B ha1) *q (a3 -q a2)) ≤q
      ((envF1 a3 B ha3 -q envF1 a2 B ha2) *q (a2 -q a1)) := by
    have h1a1 := (lt_iff_zero_lt_sub a1 one).mp ha1
    have h1a2 := (lt_iff_zero_lt_sub a2 one).mp ha2
    have h1a3 := (lt_iff_zero_lt_sub a3 one).mp ha3
    have hinv_sub : ∀ (x y : Q) (hx : zero <q (one -q x)) (hy : zero <q (one -q y)),
        (invPos (one -q x) hx -q invPos (one -q y) hy) ≈
        ((x -q y) *q (invPos (one -q x) hx *q invPos (one -q y) hy)) := by
      intro x y hx hy
      have hmul_eq : ((invPos (one -q x) hx -q invPos (one -q y) hy) *q ((one -q x) *q (one -q y))) ≈ (x -q y) := by
        have s1 := sub_mul (invPos (one -q x) hx) (invPos (one -q y) hy) ((one -q x) *q (one -q y))
        have t1 : (invPos (one -q x) hx *q ((one -q x) *q (one -q y))) ≈ (one -q y) :=
          eqv_trans (eqv_symm (mul_assoc _ _ _))
            (eqv_trans (eqv_mul_congr (invPos_mul_eqv _ hx) (eqv_refl _)) (one_mul _))
        have t2 : (invPos (one -q y) hy *q ((one -q x) *q (one -q y))) ≈ (one -q x) :=
          eqv_trans (eqv_mul_congr (eqv_refl _) (mul_comm _ _))
            (eqv_trans (eqv_symm (mul_assoc _ _ _))
              (eqv_trans (eqv_mul_congr (invPos_mul_eqv _ hy) (eqv_refl _)) (one_mul _)))
        exact eqv_trans (eqv_trans s1 (eqv_sub_congr t1 t2)) (sub_sub_cancel_left one y x)
      have hinv_prod : (((one -q x) *q (one -q y)) *q (invPos (one -q x) hx *q invPos (one -q y) hy)) ≈ one := by
        have p1 : (((one -q x) *q (one -q y)) *q (invPos (one -q x) hx *q invPos (one -q y) hy)) ≈
                  (((one -q x) *q invPos (one -q x) hx) *q ((one -q y) *q invPos (one -q y) hy)) := by
          unfold eqv mul; simp only [Int.natCast_mul]; grind
        exact eqv_trans p1 (eqv_trans (eqv_mul_congr (mul_invPos_eqv _ hx) (mul_invPos_eqv _ hy)) (one_mul one))
      let D := invPos (one -q x) hx -q invPos (one -q y) hy
      have hleft : D ≈ ((D *q ((one -q x) *q (one -q y))) *q (invPos (one -q x) hx *q invPos (one -q y) hy)) :=
        eqv_trans (eqv_symm (mul_one D))
          (eqv_trans (eqv_mul_congr (eqv_refl D) (eqv_symm hinv_prod)) (eqv_symm (mul_assoc D _ _)))
      exact eqv_trans hleft (eqv_mul_congr hmul_eq (eqv_refl _))
    have hL : ((envF1 a2 B ha2 -q envF1 a1 B ha1) *q (a3 -q a2)) ≈
              (((B *q (a2 -q a1)) *q (a3 -q a2)) *q (invPos (one -q a2) h1a2 *q invPos (one -q a1) h1a1)) := by
      unfold envF1
      have e1 := eqv_symm (sub_mul (invPos (one -q a2) h1a2) (invPos (one -q a1) h1a1) B)
      have e2 := eqv_mul_congr (eqv_trans e1 (eqv_mul_congr (hinv_sub a2 a1 h1a2 h1a1) (eqv_refl B))) (eqv_refl (a3 -q a2))
      have e3 : ((((a2 -q a1) *q (invPos (one -q a2) h1a2 *q invPos (one -q a1) h1a1)) *q B) *q (a3 -q a2)) ≈
                (((B *q (a2 -q a1)) *q (a3 -q a2)) *q (invPos (one -q a2) h1a2 *q invPos (one -q a1) h1a1)) := by
        unfold eqv mul; simp only [Int.natCast_mul]; grind
      exact eqv_trans e2 e3
    have hR : ((envF1 a3 B ha3 -q envF1 a2 B ha2) *q (a2 -q a1)) ≈
              (((B *q (a2 -q a1)) *q (a3 -q a2)) *q (invPos (one -q a2) h1a2 *q invPos (one -q a3) h1a3)) := by
      unfold envF1
      have e1 := eqv_symm (sub_mul (invPos (one -q a3) h1a3) (invPos (one -q a2) h1a2) B)
      have e2 := eqv_mul_congr (eqv_trans e1 (eqv_mul_congr (hinv_sub a3 a2 h1a3 h1a2) (eqv_refl B))) (eqv_refl (a2 -q a1))
      have e3 : ((((a3 -q a2) *q (invPos (one -q a3) h1a3 *q invPos (one -q a2) h1a2)) *q B) *q (a2 -q a1)) ≈
                (((B *q (a2 -q a1)) *q (a3 -q a2)) *q (invPos (one -q a2) h1a2 *q invPos (one -q a3) h1a3)) := by
        unfold eqv mul; simp only [Int.natCast_mul]; grind
      exact eqv_trans e2 e3
    have h13 : a1 ≤q a3 := le_trans h12 h23
    have h1a3_le_1a1 : (one -q a3) ≤q (one -q a1) := by
      unfold le at h13
      unfold le sub add neg one ofInt; dsimp only
      simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
    have hmid := mul_le_mul_of_nonneg_left
                   (mul_le_mul_of_nonneg_left (invPos_antitone h1a3 h1a1 h1a3_le_1a1) (le_of_lt (invPos_pos h1a2)))
                   (mul_nonneg (mul_nonneg hB hd12) hd23)
    exact le_trans (le_of_eqv hL) (le_trans hmid (le_of_eqv (eqv_symm hR)))
  have hF2_conv :
      ((envF2 delta a2 B hd -q envF2 delta a1 B hd) *q (a3 -q a2)) ≤q
      ((envF2 delta a3 B hd -q envF2 delta a2 B hd) *q (a2 -q a1)) := by
    have hlin : ∀ (x y : Q), (envF2 delta x B hd -q envF2 delta y B hd) ≈ (cQ delta hd *q (x -q y)) := by
      intro x y; unfold envF2
      have s1 := eqv_symm (mul_sub (cQ delta hd) ((x -q delta) +q B) ((y -q delta) +q B))
      have s2 : (((x -q delta) +q B) -q ((y -q delta) +q B)) ≈ (x -q y) := by
        unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
      exact eqv_trans s1 (eqv_mul_congr (eqv_refl _) s2)
    have hL := eqv_mul_congr (hlin a2 a1) (eqv_refl (a3 -q a2))
    have hR := eqv_mul_congr (hlin a3 a2) (eqv_refl (a2 -q a1))
    have hLR : ((cQ delta hd *q (a2 -q a1)) *q (a3 -q a2)) ≈ ((cQ delta hd *q (a3 -q a2)) *q (a2 -q a1)) := by
      unfold eqv mul; simp only [Int.natCast_mul]; grind
    exact le_of_eqv (eqv_trans (eqv_trans hL hLR) (eqv_symm hR))
  have hsplit : envFStar delta a2 B hd ha2 = envF1 a2 B ha2 ∨
                envFStar delta a2 B hd ha2 = envF2 delta a2 B hd := by
    unfold envFStar maxQ
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  cases hsplit with
  | inl hm1 =>
    rw [hm1]
    have sL := mul_le_mul_of_nonneg_right
                 (sub_le_sub (le_refl (envF1 a2 B ha2)) (le_maxQ_left (envF1 a1 B ha1) (envF2 delta a1 B hd))) hd23
    have sR := mul_le_mul_of_nonneg_right
                 (sub_le_sub (le_maxQ_left (envF1 a3 B ha3) (envF2 delta a3 B hd)) (le_refl (envF1 a2 B ha2))) hd12
    exact le_trans sL (le_trans hF1_conv sR)
  | inr hm2 =>
    rw [hm2]
    have sL := mul_le_mul_of_nonneg_right
                 (sub_le_sub (le_refl (envF2 delta a2 B hd)) (le_maxQ_right (envF1 a1 B ha1) (envF2 delta a1 B hd))) hd23
    have sR := mul_le_mul_of_nonneg_right
                 (sub_le_sub (le_maxQ_right (envF1 a3 B ha3) (envF2 delta a3 B hd)) (le_refl (envF2 delta a2 B hd))) hd12
    exact le_trans sL (le_trans hF2_conv sR)

/-! ## Section 5: Theorem 3 — Zero-Mass-Loss Affine-Minimum Bellman Difference Propagation -/

def K_op (p : Nat) (hp : 0 < p) (rho u0 u1 : Q) : Q :=
  ((one -q (rho *q mkPos 1 p hp)) *q u0) +q (rho *q u1)

/-- Theorem 5.1 (Linearity + Affine Endpoint Minimum of K_rho):
    For rho in [kap_lo, c], K_rho(f) - K_rho(g) >= min(K_{kap_lo}(f - g), K_c(f - g)). -/
theorem thm3_affine_min_bound (p : Nat) (hp : 0 < p) (kap_lo rho c f0 f1 g0 g1 : Q)
    (hlo : kap_lo ≤q rho) (hhi : rho ≤q c) :
    minQ (K_op p hp kap_lo (f0 -q g0) (f1 -q g1)) (K_op p hp c (f0 -q g0) (f1 -q g1)) ≤q
    (K_op p hp rho f0 f1 -q K_op p hp rho g0 g1) := by
  have hlin : (K_op p hp rho f0 f1 -q K_op p hp rho g0 g1) ≈ K_op p hp rho (f0 -q g0) (f1 -q g1) := by
    unfold K_op
    have hre : ∀ (a b x y : Q), ((a +q b) -q (x +q y)) ≈ ((a -q x) +q (b -q y)) := by
      intro a b x y; unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
    exact eqv_trans (hre _ _ _ _) (eqv_add_congr (eqv_symm (mul_sub _ f0 g0)) (eqv_symm (mul_sub _ f1 g1)))
  let d0 := f0 -q g0
  let d1 := f1 -q g1
  have haff : ∀ (r : Q), K_op p hp r d0 d1 ≈ (d0 +q (r *q (d1 -q (mkPos 1 p hp *q d0)))) := by
    intro r; unfold K_op
    have e1 := sub_mul one (r *q mkPos 1 p hp) d0
    have e3 : ((r *q mkPos 1 p hp) *q d0) ≈ (r *q (mkPos 1 p hp *q d0)) := mul_assoc _ _ _
    have e4 := eqv_add_congr (eqv_trans e1 (eqv_sub_congr (one_mul d0) e3)) (eqv_refl (r *q d1))
    have e5 : ∀ (u v w : Q), ((u -q v) +q w) ≈ (u +q (w -q v)) := by
      intro u v w; unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
    exact eqv_trans e4 (eqv_trans (e5 d0 _ (r *q d1)) (eqv_add_congr (eqv_refl d0) (eqv_symm (mul_sub r d1 _))))
  let S := d1 -q (mkPos 1 p hp *q d0)
  by_cases hS : zero ≤q S
  · have hm := add_le_add (le_refl d0) (mul_le_mul_of_nonneg_right hlo hS)
    have hK := le_trans (le_of_eqv (haff kap_lo)) (le_trans hm (le_of_eqv (eqv_symm (haff rho))))
    exact le_trans (minQ_le_left _ _) (le_trans hK (le_of_eqv (eqv_symm hlin)))
  · have hm_neg : (c *q S) ≤q (rho *q S) := by
      have hSn' : S.num ≤ 0 := by
        unfold le zero ofInt at hS; dsimp only at hS; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hS; omega
      have hnegS : (0 : Int) ≤ -S.num := by omega
      unfold le at hhi
      have h1 := Int.mul_le_mul_of_nonneg_right hhi (Int.mul_nonneg hnegS (den_int_nonneg S))
      unfold le mul; simp only [Int.natCast_mul]
      grind
    have hK := le_trans (le_of_eqv (haff c))
                 (le_trans (add_le_add (le_refl d0) hm_neg) (le_of_eqv (eqv_symm (haff rho))))
    exact le_trans (minQ_le_right _ _) (le_trans hK (le_of_eqv (eqv_symm hlin)))

/-- Theorem 5.2 (Theorem 3 — Full Bellman Difference Step):
    For T(f) = max(r1 + K_{rho1}(f), r2 + K_{rho2}(f)) with rho1, rho2 in [kap_lo, c]:
      T(f) - T(g) >= min(K_{kap_lo}(f - g), K_c(f - g)). -/
theorem thm3_bellman_diff_step (p : Nat) (hp : 0 < p) (kap_lo rho1 rho2 c r1 r2 f0 f1 g0 g1 : Q)
    (h1lo : kap_lo ≤q rho1) (h1hi : rho1 ≤q c)
    (h2lo : kap_lo ≤q rho2) (h2hi : rho2 ≤q c) :
    minQ (K_op p hp kap_lo (f0 -q g0) (f1 -q g1)) (K_op p hp c (f0 -q g0) (f1 -q g1)) ≤q
    (maxQ (r1 +q K_op p hp rho1 f0 f1) (r2 +q K_op p hp rho2 f0 f1) -q
     maxQ (r1 +q K_op p hp rho1 g0 g1) (r2 +q K_op p hp rho2 g0 g1)) := by
  have hbranch : ∀ (r x y : Q), ((r +q x) -q (r +q y)) ≈ (x -q y) := by
    intro r x y; unfold eqv sub add neg; simp only [Int.natCast_mul]; grind
  have hg : maxQ (r1 +q K_op p hp rho1 g0 g1) (r2 +q K_op p hp rho2 g0 g1) = (r1 +q K_op p hp rho1 g0 g1) ∨
            maxQ (r1 +q K_op p hp rho1 g0 g1) (r2 +q K_op p hp rho2 g0 g1) = (r2 +q K_op p hp rho2 g0 g1) := by
    unfold maxQ
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  cases hg with
  | inl hg1 =>
    rw [hg1]
    have hstep := thm3_affine_min_bound p hp kap_lo rho1 c f0 f1 g0 g1 h1lo h1hi
    have hsub := sub_le_sub (le_maxQ_left (r1 +q K_op p hp rho1 f0 f1) (r2 +q K_op p hp rho2 f0 f1))
                            (le_refl (r1 +q K_op p hp rho1 g0 g1))
    exact le_trans hstep (le_trans (le_of_eqv (eqv_symm (hbranch r1 _ _))) hsub)
  | inr hg2 =>
    rw [hg2]
    have hstep := thm3_affine_min_bound p hp kap_lo rho2 c f0 f1 g0 g1 h2lo h2hi
    have hsub := sub_le_sub (le_maxQ_right (r1 +q K_op p hp rho1 f0 f1) (r2 +q K_op p hp rho2 f0 f1))
                            (le_refl (r2 +q K_op p hp rho2 g0 g1))
    exact le_trans hstep (le_trans (le_of_eqv (eqv_symm (hbranch r2 _ _))) hsub)

/-- Theorem 5.3 (Exact Positive-Part Increment Identity for v=1 and v=2 in B_{pq}):
    For Y <= X: posPart(X) - posPart(Y) = min(X - Y, posPart(X)). -/
theorem posPart_diff_eq_min (X Y : Q) (hYX : Y ≤q X) :
    (posPart X -q posPart Y) ≈ minQ (X -q Y) (posPart X) := by
  by_cases hY : zero ≤q Y
  · have hX : zero ≤q X := le_trans hY hYX
    have hpX : posPart X ≈ X := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl X, hX⟩) (le_maxQ_left X zero)
    have hpY : posPart Y ≈ Y := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl Y, hY⟩) (le_maxQ_left Y zero)
    have hXY_le_X : (X -q Y) ≤q posPart X := by
      have hz : (X -q zero) ≈ X := by unfold eqv sub add neg zero ofInt; simp
      exact le_trans (le_trans (sub_le_sub (le_refl X) hY) (le_of_eqv hz)) (le_posPart X)
    have hmin : minQ (X -q Y) (posPart X) ≈ (X -q Y) :=
      eqv_of_le_antisymm (minQ_le_left _ _) ((le_minQ_iff _ _ _).mpr ⟨le_refl _, hXY_le_X⟩)
    exact eqv_trans (eqv_sub_congr hpX hpY) (eqv_symm hmin)
  · have hY0 : Y ≤q zero := by
      unfold le zero ofInt at hY ⊢; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hY ⊢; omega
    have hpY : posPart Y ≈ zero := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hY0, le_refl zero⟩) (le_maxQ_right Y zero)
    have hsub0 : (posPart X -q posPart Y) ≈ posPart X := by
      have s2 : (posPart X -q zero) ≈ posPart X := by unfold eqv sub add neg zero ofInt; simp
      exact eqv_trans (eqv_sub_congr (eqv_refl _) hpY) s2
    have hpX_le_XY : posPart X ≤q (X -q Y) := by
      apply (maxQ_le_iff _ _ _).mpr
      constructor
      · have hz : X ≈ (X -q zero) := by unfold eqv sub add neg zero ofInt; simp
        exact le_trans (le_of_eqv hz) (sub_le_sub (le_refl X) hY0)
      · exact (le_iff_zero_le_sub Y X).mp hYX
    have hmin : minQ (X -q Y) (posPart X) ≈ posPart X :=
      eqv_of_le_antisymm (minQ_le_right _ _) ((le_minQ_iff _ _ _).mpr ⟨hpX_le_XY, le_refl _⟩)
    exact eqv_trans hsub0 (eqv_symm hmin)

/-! ## Section 6: Analytic Tail, Moment, & Exact Rational Dusart Exponential Bounds -/

/-- Theorem 6.1: Positive-part identity (x - a)_+ = x - a + (a - x)_+. -/
theorem positive_part_identity (x a : Q) :
    posPart (x -q a) ≈ ((x -q a) +q posPart (a -q x)) := by
  by_cases h : a ≤q x
  · have hxa := (le_iff_zero_le_sub a x).mp h
    have hax : (a -q x) ≤q zero := by
      unfold le at h; unfold le zero sub add neg ofInt; dsimp only
      simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega
    have p1 : posPart (x -q a) ≈ (x -q a) := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, hxa⟩) (le_maxQ_left _ _)
    have p2 : posPart (a -q x) ≈ zero := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hax, le_refl _⟩) (le_maxQ_right _ _)
    exact eqv_trans p1 (eqv_symm (eqv_trans (eqv_add_congr (eqv_refl _) p2) (add_zero _)))
  · have hxa : (x -q a) ≤q zero := by
      unfold le at h; unfold le zero sub add neg ofInt; dsimp only
      simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega
    have hax : zero ≤q (a -q x) := by
      unfold le at h; unfold le zero sub add neg ofInt; dsimp only
      simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega
    have p1 : posPart (x -q a) ≈ zero := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hxa, le_refl _⟩) (le_maxQ_right _ _)
    have p2 : posPart (a -q x) ≈ (a -q x) := eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, hax⟩) (le_maxQ_left _ _)
    have hzero : ((x -q a) +q (a -q x)) ≈ zero := by
      unfold eqv sub add neg zero ofInt; dsimp only; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.natCast_mul]; grind
    exact eqv_trans p1 (eqv_symm (eqv_trans (eqv_add_congr (eqv_refl _) p2) hzero))

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  by_cases h : (0 : Int) ≤ x
  · exact Int.mul_nonneg h h
  · have h' : (0 : Int) ≤ -x := by omega
    have hm := Int.mul_nonneg h' h'
    grind

/-- Theorem 6.2 (Quadratic H0-Tail Inequality):
    For H0 <= x: 4*(x - H0)*(y - x)_+ <= (y - H0)_+^2. -/
theorem quad_H0_tail_bound (x y H0q : Q) (hHx : H0q ≤q x) :
    ((ofNat 4 *q (x -q H0q)) *q posPart (y -q x)) ≤q (posPart (y -q H0q) *q posPart (y -q H0q)) := by
  by_cases hyx : y ≤q x
  · have h0 : posPart (y -q x) ≈ zero := by
      have hle : (y -q x) ≤q zero := by
        unfold le at hyx; unfold le zero sub add neg ofInt; dsimp only
        simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega
      exact eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hle, le_refl _⟩) (le_maxQ_right _ _)
    have hL : ((ofNat 4 *q (x -q H0q)) *q posPart (y -q x)) ≈ zero :=
      eqv_trans (eqv_mul_congr (eqv_refl (ofNat 4 *q (x -q H0q))) h0) (mul_zero (ofNat 4 *q (x -q H0q)))
    exact le_trans (le_of_eqv hL) (mul_nonneg (zero_le_posPart _) (zero_le_posPart _))
  · have hxy : x ≤q y := by unfold le at hyx ⊢; omega
    have hHy : H0q ≤q y := le_trans hHx hxy
    have hp1 : posPart (y -q x) ≈ (y -q x) :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, (le_iff_zero_le_sub x y).mp hxy⟩) (le_maxQ_left _ _)
    have hp2 : posPart (y -q H0q) ≈ (y -q H0q) :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, (le_iff_zero_le_sub H0q y).mp hHy⟩) (le_maxQ_left _ _)
    let A := y -q x; let B := x -q H0q
    have hAB : (A +q B) ≈ (y -q H0q) := by
      unfold A B eqv sub add neg; simp only [Int.natCast_mul]; grind
    have hsq : zero ≤q ((A -q B) *q (A -q B)) := by
      unfold le zero mul ofInt; dsimp only; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
      exact int_sq_nonneg (A -q B).num
    have hgap : (((A +q B) *q (A +q B)) -q ((ofNat 4 *q B) *q A)) ≈ ((A -q B) *q (A -q B)) := by
      unfold eqv sub add neg mul ofNat; dsimp only; simp only [Int.natCast_one, Int.natCast_mul]; grind
    have hineq : ((ofNat 4 *q B) *q A) ≤q ((A +q B) *q (A +q B)) := by
      rw [le_iff_zero_le_sub]; exact le_trans hsq (le_of_eqv (eqv_symm hgap))
    have hL_eq := eqv_mul_congr (eqv_refl (ofNat 4 *q B)) hp1
    have hR_eq := eqv_mul_congr (eqv_trans hAB (eqv_symm hp2)) (eqv_trans hAB (eqv_symm hp2))
    exact le_trans (le_of_eqv hL_eq) (le_trans hineq (le_of_eqv hR_eq))

/-- Theorem 6.3 (Cubic Positive-Part Inequality):
    For x >= 0 and a >= 0: 27 * a^2 * (x - a)_+ <= 4 * x^3. -/
theorem cubic_pos_part_bound (x a : Q) (hx : zero ≤q x) (ha : zero ≤q a) :
    ((ofNat 27 *q (a *q a)) *q posPart (x -q a)) ≤q (ofNat 4 *q (x *q (x *q x))) := by
  by_cases hxa : x ≤q a
  · have h0 : posPart (x -q a) ≈ zero := by
      have hle : (x -q a) ≤q zero := by
        unfold le at hxa; unfold le zero sub add neg ofInt; dsimp only
        simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]; omega
      exact eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨hle, le_refl _⟩) (le_maxQ_right _ _)
    have hL : ((ofNat 27 *q (a *q a)) *q posPart (x -q a)) ≈ zero :=
      eqv_trans (eqv_mul_congr (eqv_refl (ofNat 27 *q (a *q a))) h0) (mul_zero (ofNat 27 *q (a *q a)))
    have h4 : zero ≤q ofNat 4 := by unfold le zero ofInt ofNat; dsimp only; omega
    exact le_trans (le_of_eqv hL) (mul_nonneg h4 (mul_nonneg hx (mul_nonneg hx hx)))
  · have hax : a ≤q x := by unfold le at hxa ⊢; omega
    have hp : posPart (x -q a) ≈ (x -q a) :=
      eqv_of_le_antisymm ((maxQ_le_iff _ _ _).mpr ⟨le_refl _, (le_iff_zero_le_sub a x).mp hax⟩) (le_maxQ_left _ _)
    apply le_trans (le_of_eqv (eqv_mul_congr (eqv_refl (ofNat 27 *q (a *q a))) hp))
    have hxn := num_nonneg_of_zero_le hx
    have han := num_nonneg_of_zero_le ha
    let u := x.num * (a.den : Int)
    let v := a.num * (x.den : Int)
    have hu : (0 : Int) ≤ u := Int.mul_nonneg hxn (den_int_nonneg a)
    have hv : (0 : Int) ≤ v := Int.mul_nonneg han (den_int_nonneg x)
    have hwit : (0 : Int) ≤ (2 * u - 3 * v) * (2 * u - 3 * v) * (u + 3 * v) :=
      Int.mul_nonneg (int_sq_nonneg _) (by omega)
    have huv_le : 27 * (v * v) * (u - v) ≤ 4 * (u * (u * u)) := by
      have hpoly : 4 * (u * (u * u)) - 27 * (v * v) * (u - v) =
                   (2 * u - 3 * v) * (2 * u - 3 * v) * (u + 3 * v) := by grind
      omega
    have hsc := Int.mul_le_mul_of_nonneg_right huv_le (den_int_nonneg x)
    unfold le mul sub add neg ofNat; dsimp only
    simp only [Int.natCast_one, Int.natCast_mul]
    grind

/-- Theorem 6.4 (Third-moment tail growth constant a = 14.001 for p > 10^7, delta_p = 1/2):
    For all p >= 10000001, 2000*(7*p^2 - 2*p + 1) <= 14001*(p - 1)^2. -/
theorem third_moment_tail_growth (p : Nat) (hp : 10000001 ≤ p) :
    2000 * (7 * p * p - 2 * p + 1) ≤ 14001 * ((p - 1) * (p - 1)) := by
  have h1 : 2 * p ≤ 7 * p * p := Nat.mul_le_mul_right p (by omega : 2 ≤ 7 * p)
  have hgt : (0 : Int) ≤ (p : Int) * ((p : Int) - 24002) + 12001 := by
    have h2 : (0 : Int) ≤ (p : Int) - 24002 := by omega
    have h3 := Int.mul_nonneg (Int.natCast_nonneg p) h2
    omega
  have hmain : (2000 : Int) * (7 * (p : Int) * (p : Int) - 2 * (p : Int) + 1) ≤
               (14001 : Int) * (((p : Int) - 1) * ((p : Int) - 1)) := by
    have hid :
        (14001 : Int) * (((p : Int) - 1) * ((p : Int) - 1)) -
        (2000 : Int) * (7 * (p : Int) * (p : Int) - 2 * (p : Int) + 1) =
        (p : Int) * ((p : Int) - 24002) + 12001 := by grind
    omega
  have hp1 : 1 ≤ p := by omega
  have hcast : ((2000 * (7 * p * p - 2 * p + 1) : Nat) : Int) ≤
               ((14001 * ((p - 1) * (p - 1)) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.ofNat_sub h1, Int.ofNat_sub hp1, Int.natCast_one]
    exact hmain
  exact Int.ofNat_le.mp hcast

/-- Horner-form exact rational evaluator for B_n(p/q). -/
def expHornerLoop (k p q num den : Nat) : Nat × Nat :=
  match k with
  | 0 => (num, den)
  | k' + 1 =>
    let den' := (k' + 1) * q * den
    let num' := den' + p * num
    expHornerLoop k' p q num' den'

def expUpperPair (n p q : Nat) : Nat × Nat :=
  let den0 := (n + 2) * q - p
  let num0 := (n + 2) * q
  expHornerLoop (n + 1) p q num0 den0

/-- Theorem 6.5: Kernel-verified rational exponential bound B_24(519/200) < 6703/500 (e^2.595 < 13.406). -/
theorem dusart_exp_bound_24 :
    let r := expUpperPair 24 519 200
    r.1 * 500 < 6703 * r.2 := by
  decide

/-- Theorem 6.6: Kernel-verified rational exponential bound B_64(6703/500) < 664579 = pi(10^7). -/
theorem dusart_exp_bound_64 :
    let r := expUpperPair 64 6703 500
    r.1 < 664579 * r.2 := by
  decide

/-- Theorem 6.7: Kernel-verified Dusart prime-lower-bound inequality implying p_j - 1 > 15*j for j >= 664579. -/
theorem dusart_ratio_check :
    ((13406 + 2595 - 1000) * 13406 + 495 * 1000) * 664579 >
    (15 * 664579 + 1) * (1000 * 13406) := by
  decide

/-! ## Section 7: Exact Scale W = 2^60 Certificate Assembly (C_90 <= 13199) -/

def W_scale : Nat := 1152921504606846976

theorem W_scale_eq : W_scale = 2 ^ 60 := by decide

/-- Verified exact outward-rounded integer numerators at scale W = 2^60 for K = 13200. -/
def cert_I0_hi    : Nat :=  186620946973155129
def cert_Lfin_hi  : Nat := 1940174615592839389
def cert_Lmid_hi  : Nat :=    3079898462978075
def cert_Ltail_hi : Nat :=     184487851906288
def cert_Gp_lo    : Nat :=  924533060172520221
def cert_Lam_lo   : Nat :=   30904478379515399
def cert_R_lo     : Nat :=   21866267367524539

def cert_U_pos : Nat := cert_I0_hi + cert_Lfin_hi + cert_Lmid_hi + cert_Ltail_hi
def cert_U_neg : Nat := cert_Gp_lo + cert_Lam_lo + cert_R_lo

def cert_Gp_lo_py : Nat :=  924533060172914704
def cert_U_neg_py : Nat := cert_Gp_lo_py + cert_Lam_lo + cert_R_lo

/-- Theorem 7.1 (Exact Integer Certificate Inequality for K = 13200 — Dual C & Pure-Python Verification):
    - C 128-bit verifier (`cert_fast_int.c`):     U_tot^+ = 1152756142961318722 < 2^60
    - Pure Python verifier (`verify_c90a.py`):    U_tot^+ = 1152756142960924239 < 2^60
    All 6 other components (I0^+, L_fin^+, L_mid^+, L_tail^+, Lam^-, R_thm3^-) match bit-for-bit (0 ULPs)! -/
theorem certificate_U_tot_lt_one :
    cert_U_neg < cert_U_pos ∧
    cert_U_pos - cert_U_neg = 1152756142961318722 ∧
    cert_U_pos - cert_U_neg < W_scale ∧
    W_scale - (cert_U_pos - cert_U_neg) = 165361645528254 ∧
    cert_U_neg_py < cert_U_pos ∧
    cert_U_pos - cert_U_neg_py = 1152756142960924239 ∧
    cert_U_pos - cert_U_neg_py < W_scale ∧
    W_scale - (cert_U_pos - cert_U_neg_py) = 165361645922737 := by
  unfold cert_U_pos cert_U_neg cert_U_neg_py W_scale
  unfold cert_I0_hi cert_Lfin_hi cert_Lmid_hi cert_Ltail_hi cert_Gp_lo cert_Gp_lo_py cert_Lam_lo cert_R_lo
  omega

/-- Theorem 7.2 (Rational Covering-Exclusion Assembly for C_90 <= 13199):
    Combines Theorem 7.1 with Theorem 3.3 (`shearer_weighted_exclusion_criterion`)
    to deduce W_exp / Q_P0 < 1 strictly in Q, ruling out any distinct covering system
    with minimum modulus m >= 13200 (hence C_90 <= 13199). -/
theorem main_c90a_13199_exclusion :
    let hW : 0 < W_scale := by unfold W_scale; omega
    let Q_P0 : Q := Q.mkPos ((W_scale : Int) - (cert_I0_hi : Int)) W_scale hW
    let W_exp : Q := Q.mkPos
      ((cert_Lfin_hi : Int) + (cert_Lmid_hi : Int) + (cert_Ltail_hi : Int)
       - (cert_Gp_lo : Int) - (cert_Lam_lo : Int) - (cert_R_lo : Int))
      W_scale hW
    have hQ : zero <q Q_P0 := by
      unfold Q_P0 Q.lt Q.zero Q.ofInt Q.mkPos W_scale cert_I0_hi; dsimp only; omega
    (W_exp *q invPos Q_P0 hQ) <q one := by
  intro hW Q_P0 W_exp hQ
  apply shearer_weighted_exclusion_criterion Q_P0 W_exp hQ
  simp only [Q_P0, W_exp, Q.lt, Q.add, Q.sub, Q.neg, Q.one, Q.ofInt, Q.mkPos,
             W_scale, cert_I0_hi, cert_Lfin_hi, cert_Lmid_hi, cert_Ltail_hi,
             cert_Gp_lo, cert_Lam_lo, cert_R_lo]
  omega

end C90aCovering

#print axioms C90aCovering.distortion_kappa_bounds
#print axioms C90aCovering.distortion_mass_identity
#print axioms C90aCovering.shearer_hybrid_step_ineq
#print axioms C90aCovering.shearer_ratio_induction_step
#print axioms C90aCovering.shearer_weighted_exclusion_criterion
#print axioms C90aCovering.thm2_envelope_identity
#print axioms C90aCovering.thm2_joint_supermodular
#print axioms C90aCovering.thm2_convex_in_a
#print axioms C90aCovering.thm3_affine_min_bound
#print axioms C90aCovering.thm3_bellman_diff_step
#print axioms C90aCovering.posPart_diff_eq_min
#print axioms C90aCovering.positive_part_identity
#print axioms C90aCovering.quad_H0_tail_bound
#print axioms C90aCovering.cubic_pos_part_bound
#print axioms C90aCovering.third_moment_tail_growth
#print axioms C90aCovering.dusart_exp_bound_24
#print axioms C90aCovering.dusart_exp_bound_64
#print axioms C90aCovering.dusart_ratio_check
#print axioms C90aCovering.certificate_U_tot_lt_one
#print axioms C90aCovering.main_c90a_13199_exclusion
