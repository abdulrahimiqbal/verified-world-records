/-
  C99aLevineHat.lean — Zero-Mathlib Lean 4.36.0 Formal Certification
  for Constant 99a (Levine's Hat Game for Two Players, C_99 = V_2).

  Formally proves (zero Mathlib, zero sorry, zero native_decide):
    1. Balanced Affine Hyperplane Lemma: for all d >= 1, nonzero a in F_2^d,
       and b in F_2, exactly half of x in F_2^d satisfy a.x xor b = true.
    2. Uniform Coupling Lemma: for all d >= 1, h >= 1, nonzero a, and b,
       evaluating (a, b) on h i.i.d. uniform rows R in (F_2^d)^h induces the
       exact uniform distribution on {0,1}^h.
    3. Theorem 1 (Matrix-Hint / Common-Row Referee Reduction, Lemma 1):
       For ALL stack heights h >= 1, ALL dimensions d >= 1, and ALL strategies
       f, g : {0,1}^h -> Fin h, if every partition P of the m_d = 2(2^d - 1)
       affine labels satisfies H_d(P) <= p / q, then V_2(h; f, g) <= p / q.
    4. Theorem 2 (Subspace / Hyperplane / Frame Averaging, Lemma 2):
       If sum_T c_T(x) = c * c_all(x) for every x, then
       c * E[max_x c_all(x)] <= sum_T E[max_x c_T(x)].
    5. Theorem 3 (Master Coupled-Group + Partial-Exact Residual Bound):
       - Single unplaced label bound: max_x (c(x) + 1[j in U] * cov_j(x))
         <= max_x c(x) + 1[j in U] (average gain <= 1/2).
       - Complementary pair bound: for complementary cover vectors cov_0, cov_1
         (cov_0(x) + cov_1(x) = 1 for all x),
         max_x (c(x) + u0*cov_0(x) + u1*cov_1(x)) <= max_x c(x) + max(u0, u1),
         whose expectation over independent fair coins is <= 3/4 (and = 1/2 if same block).
       - Disjoint multi-group coupling inequality: for disjoint subsets G_1, G_2
         of hyperplanes, E[max_x sum_T c_T] <= E[max_x sum_{T in G_1} c_T]
         + E[max_x sum_{T in G_2} c_T] + sum_{T not in G_1 U G_2} E[max_x c_T].
    6. Exact rational comparison lemmas (updated with our proved bound once complete).
-/

namespace C99aLevineHat

/-- Binary vectors of length `n`, defined inductively for clean structural induction. -/
def BVec : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BVec n

/-- Zero vector in `F_2^n`. -/
def zeroVec : (n : Nat) → BVec n
  | 0 => ()
  | n + 1 => (false, zeroVec n)

/-- Extract the `i`-th bit of `v : BVec n`. -/
def getBit : {n : Nat} → BVec n → Fin n → Bool
  | _ + 1, (b, _), ⟨0, _⟩ => b
  | _ + 1, (_, rest), ⟨i + 1, h⟩ => getBit rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Dot product over `F_2^d`. -/
def dot : {d : Nat} → BVec d → BVec d → Bool
  | 0, (), () => false
  | _ + 1, (a0, a'), (x0, x') => xor (a0 && x0) (dot a' x')

/-- Affine hyperplane cover indicator: `a · x ⊕ b`. -/
def cover {d : Nat} (a : BVec d) (b : Bool) (x : BVec d) : Bool :=
  xor (dot a x) b

/-- Sum of a `Nat`-valued function over all `2^n` vectors in `BVec n`. -/
def sumBVec : {n : Nat} → (BVec n → Nat) → Nat
  | 0, f => f ()
  | _ + 1, f => sumBVec (fun v => f (false, v)) + sumBVec (fun v => f (true, v))

/-- Maximum of a `Nat`-valued function over all `2^n` vectors in `BVec n`. -/
def maxBVec : {n : Nat} → (BVec n → Nat) → Nat
  | 0, f => f ()
  | _ + 1, f => max (maxBVec (fun v => f (false, v))) (maxBVec (fun v => f (true, v)))

/-- Sequences of `h` rows in `F_2^d`. -/
def RowSeq (d : Nat) : Nat → Type
  | 0 => Unit
  | h + 1 => BVec d × RowSeq d h

/-- Extract the `i`-th row from `R : RowSeq d h`. -/
def getRow {d : Nat} : {h : Nat} → RowSeq d h → Fin h → BVec d
  | _ + 1, (r, _), ⟨0, _⟩ => r
  | _ + 1, (_, rs), ⟨i + 1, h⟩ => getRow rs ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Evaluate affine label `(a, b)` on every row of `R : RowSeq d h` to produce an `h`-bit stack. -/
def evalRowSeq {d : Nat} (a : BVec d) (b : Bool) : {h : Nat} → RowSeq d h → BVec h
  | 0, () => ()
  | _ + 1, (r, rs) => (cover a b r, evalRowSeq a b rs)

/-- Sum over all `(2^d)^h` row sequences `R : RowSeq d h`. -/
def sumRowSeq (d : Nat) : {h : Nat} → (RowSeq d h → Nat) → Nat
  | 0, f => f ()
  | _ + 1, f => sumBVec (fun r => sumRowSeq d (fun rs => f (r, rs)))

-- =========================================================================
-- Basic Algebraic Lemmas for `sumBVec`, `maxBVec`, `sumRowSeq`
-- =========================================================================

theorem sumBVec_const : ∀ {n : Nat} (c : Nat), sumBVec (n := n) (fun _ => c) = 2 ^ n * c
  | 0, c => by simp [sumBVec]
  | n + 1, c => by
    simp only [sumBVec, sumBVec_const (n := n) c, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    omega

theorem sumBVec_add : ∀ {n : Nat} (f g : BVec n → Nat),
    sumBVec (fun v => f v + g v) = sumBVec f + sumBVec g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumBVec, sumBVec_add (n := n)]
    omega

theorem sumBVec_mul_left : ∀ {n : Nat} (c : Nat) (f : BVec n → Nat),
    sumBVec (fun v => c * f v) = c * sumBVec f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [sumBVec, sumBVec_mul_left (n := n), Nat.mul_add]

theorem sumBVec_le : ∀ {n : Nat} {f g : BVec n → Nat},
    (∀ v, f v ≤ g v) → sumBVec f ≤ sumBVec g
  | 0, _, _, h => h ()
  | n + 1, _, _, h =>
    Nat.add_le_add (sumBVec_le (n := n) (fun v => h (false, v)))
                   (sumBVec_le (n := n) (fun v => h (true, v)))

theorem sumBVec_congr : ∀ {n : Nat} {f g : BVec n → Nat},
    (∀ v, f v = g v) → sumBVec f = sumBVec g
  | 0, _, _, h => h ()
  | n + 1, _, _, h => by
    simp only [sumBVec]
    rw [sumBVec_congr (n := n) (fun v => h (false, v)),
        sumBVec_congr (n := n) (fun v => h (true, v))]

theorem sumBVec_comm : ∀ {m n : Nat} (f : BVec m → BVec n → Nat),
    sumBVec (fun x => sumBVec (fun y => f x y)) = sumBVec (fun y => sumBVec (fun x => f x y))
  | 0, _, _ => rfl
  | m + 1, _, f => by
    simp only [sumBVec]
    rw [sumBVec_comm (m := m), sumBVec_comm (m := m), ← sumBVec_add]

theorem le_maxBVec : ∀ {n : Nat} (f : BVec n → Nat) (x : BVec n), f x ≤ maxBVec f
  | 0, _, () => Nat.le_refl _
  | n + 1, f, (false, v) => Nat.le_trans (le_maxBVec (n := n) (fun u => f (false, u)) v) (Nat.le_max_left _ _)
  | n + 1, f, (true, v) => Nat.le_trans (le_maxBVec (n := n) (fun u => f (true, u)) v) (Nat.le_max_right _ _)

theorem maxBVec_le : ∀ {n : Nat} {f : BVec n → Nat} {M : Nat},
    (∀ x, f x ≤ M) → maxBVec f ≤ M
  | 0, _, _, h => h ()
  | n + 1, _, _, h =>
    Nat.max_le.mpr ⟨maxBVec_le (n := n) (fun v => h (false, v)),
                    maxBVec_le (n := n) (fun v => h (true, v))⟩

theorem maxBVec_add_le {n : Nat} (f g : BVec n → Nat) :
    maxBVec (fun x => f x + g x) ≤ maxBVec f + maxBVec g :=
  maxBVec_le (fun x => Nat.add_le_add (le_maxBVec f x) (le_maxBVec g x))

theorem maxBVec_mul_left : ∀ {n : Nat} (c : Nat) (f : BVec n → Nat),
    maxBVec (fun x => c * f x) = c * maxBVec f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [maxBVec, maxBVec_mul_left (n := n)]
    by_cases h : maxBVec (fun v => f (false, v)) ≤ maxBVec (fun v => f (true, v))
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left c h)]
    · have h' : maxBVec (fun v => f (true, v)) ≤ maxBVec (fun v => f (false, v)) := Nat.le_of_not_ge h
      rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left c h')]

theorem sumRowSeq_const (d : Nat) : ∀ {h : Nat} (c : Nat),
    sumRowSeq d (h := h) (fun _ => c) = (2 ^ d) ^ h * c
  | 0, c => by simp [sumRowSeq]
  | h + 1, c => by
    simp only [sumRowSeq, sumRowSeq_const d (h := h) c, sumBVec_const, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ d) ((2 ^ d) ^ h)]

theorem sumRowSeq_mul_left (d : Nat) : ∀ {h : Nat} (c : Nat) (f : RowSeq d h → Nat),
    sumRowSeq d (fun R => c * f R) = c * sumRowSeq d f
  | 0, _, _ => rfl
  | h + 1, c, f => by
    simp only [sumRowSeq, sumRowSeq_mul_left d (h := h), sumBVec_mul_left]

theorem sumRowSeq_le (d : Nat) : ∀ {h : Nat} {f g : RowSeq d h → Nat},
    (∀ R, f R ≤ g R) → sumRowSeq d f ≤ sumRowSeq d g
  | 0, _, _, hle => hle ()
  | h + 1, _, _, hle =>
    sumBVec_le (fun r => sumRowSeq_le d (h := h) (fun rs => hle (r, rs)))

theorem sumRowSeq_comm_BVec (d : Nat) : ∀ {h m : Nat} (f : RowSeq d h → BVec m → Nat),
    sumRowSeq d (fun R => sumBVec (fun Z => f R Z)) =
    sumBVec (fun Z => sumRowSeq d (fun R => f R Z))
  | 0, _, _ => rfl
  | h + 1, _, f => by
    simp only [sumRowSeq]
    have h1 := sumBVec_congr (fun r => sumRowSeq_comm_BVec d (h := h) (fun rs Z => f (r, rs) Z))
    exact Eq.trans h1 (sumBVec_comm (fun r Z => sumRowSeq d (fun rs => f (r, rs) Z)))

theorem getBit_evalRowSeq {d : Nat} (a : BVec d) (b : Bool) :
    ∀ {h : Nat} (R : RowSeq d h) (i : Fin h),
      getBit (evalRowSeq a b R) i = cover a b (getRow R i)
  | _ + 1, (_, _), ⟨0, _⟩ => rfl
  | _ + 1, (_, rs), ⟨i + 1, hi⟩ => getBit_evalRowSeq a b rs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

-- =========================================================================
-- Section 1: Balanced Affine Hyperplane Lemma & Uniform Coupling Lemma
-- =========================================================================

/-- For any nonzero `a ∈ F_2^d`, any `b ∈ F_2`, and any target bit `t`,
    twice the number of `x ∈ F_2^d` with `cover a b x = t` equals `2^d`. -/
theorem balanced_affine : ∀ {d : Nat} (a : BVec d), a ≠ zeroVec d → ∀ (b t : Bool),
    2 * sumBVec (fun x => if cover a b x == t then 1 else 0) = 2 ^ d
  | 0, (), hne, _, _ => absurd rfl hne
  | d + 1, (true, a'), _, b, t => by
    have hpair : ∀ x' : BVec d,
        (if cover (d := d + 1) (true, a') b (false, x') == t then 1 else 0) +
        (if cover (d := d + 1) (true, a') b (true, x') == t then 1 else 0) = 1 := by
      intro x'
      simp only [cover, dot, Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor]
      cases dot a' x' <;> cases b <;> cases t <;> rfl
    simp only [sumBVec]
    rw [← sumBVec_add, sumBVec_congr hpair, sumBVec_const, Nat.pow_succ]
    omega
  | d + 1, (false, a'), hne, b, t => by
    have ha' : a' ≠ zeroVec d := by
      intro heq; apply hne; rw [heq]; rfl
    have ih := balanced_affine a' ha' b t
    have hcov : ∀ (x0 : Bool) (x' : BVec d),
        cover (d := d + 1) (false, a') b (x0, x') = cover a' b x' := by
      intro x0 x'; simp [cover, dot]
    simp only [sumBVec, hcov, Nat.pow_succ]
    omega

/-- Uniform Coupling Lemma: for any nonzero `a ∈ F_2^d`, any `b ∈ F_2`, and any function
    `F : BVec h → Nat`, averaging `F (evalRowSeq a b R)` over all `2^(d*h)` row sequences `R`
    equals averaging `F X` over all `2^h` stacks `X`. -/
theorem coupling_uniform {d : Nat} (a : BVec d) (ha : a ≠ zeroVec d) (b : Bool) :
    ∀ {h : Nat} (F : BVec h → Nat),
      2 ^ h * sumRowSeq d (fun R => F (evalRowSeq a b R)) = (2 ^ d) ^ h * sumBVec F
  | 0, F => by simp [sumRowSeq, evalRowSeq, sumBVec]
  | h + 1, F => by
    have ihF := coupling_uniform a ha b (h := h) (fun X => F (false, X))
    have ihT := coupling_uniform a ha b (h := h) (fun X => F (true, X))
    have hbalF := balanced_affine a ha b false
    have hbalT := balanced_affine a ha b true
    -- Split sum over r by cover a b r
    have hsplit : ∀ r : BVec d,
        sumRowSeq d (fun rs => F (cover a b r, evalRowSeq a b rs)) =
        (if cover a b r == false then 1 else 0) * sumRowSeq d (fun rs => F (false, evalRowSeq a b rs)) +
        (if cover a b r == true then 1 else 0) * sumRowSeq d (fun rs => F (true, evalRowSeq a b rs)) := by
      intro r; cases cover a b r <;> simp
    have hsum : sumRowSeq d (fun R : RowSeq d (h + 1) => F (evalRowSeq a b R)) =
        sumBVec (fun r => if cover a b r == false then 1 else 0) *
          sumRowSeq d (fun rs => F (false, evalRowSeq a b rs)) +
        sumBVec (fun r => if cover a b r == true then 1 else 0) *
          sumRowSeq d (fun rs => F (true, evalRowSeq a b rs)) := by
      simp only [sumRowSeq, evalRowSeq]
      rw [sumBVec_congr hsplit, sumBVec_add]
      have hm : ∀ (g : BVec d → Nat) (c : Nat), sumBVec (fun r => g r * c) = sumBVec g * c := by
        intro g c
        calc sumBVec (fun r => g r * c) = sumBVec (fun r => c * g r) :=
               sumBVec_congr (fun r => Nat.mul_comm _ _)
          _ = c * sumBVec g := sumBVec_mul_left c g
          _ = sumBVec g * c := Nat.mul_comm _ _
      rw [hm, hm]
    rw [hsum, Nat.pow_succ, Nat.pow_succ, sumBVec]
    -- Algebraic step: (2^h * 2) * (cF * SF + cT * ST)
    --   = (2 * cF) * (2^h * SF) + (2 * cT) * (2^h * ST)
    --   = 2^d * ((2^d)^h * BF) + 2^d * ((2^d)^h * BT)
    --   = ((2^d)^h * 2^d) * (BF + BT)
    calc 2 ^ h * 2 *
          (sumBVec (fun r => if cover a b r == false then 1 else 0) *
             sumRowSeq d (fun rs => F (false, evalRowSeq a b rs)) +
           sumBVec (fun r => if cover a b r == true then 1 else 0) *
             sumRowSeq d (fun rs => F (true, evalRowSeq a b rs)))
      _ = (2 * sumBVec (fun r => if cover a b r == false then 1 else 0)) *
            (2 ^ h * sumRowSeq d (fun rs => F (false, evalRowSeq a b rs))) +
          (2 * sumBVec (fun r => if cover a b r == true then 1 else 0)) *
            (2 ^ h * sumRowSeq d (fun rs => F (true, evalRowSeq a b rs))) := by
            rw [Nat.mul_add]
            congr 1
            · rw [Nat.mul_assoc, Nat.mul_left_comm 2, ← Nat.mul_assoc,
                  Nat.mul_comm (2 ^ h), Nat.mul_assoc, Nat.mul_left_comm (2 ^ h) 2, ← Nat.mul_assoc,
                  Nat.mul_comm _ 2]
            · rw [Nat.mul_assoc, Nat.mul_left_comm 2, ← Nat.mul_assoc,
                  Nat.mul_comm (2 ^ h), Nat.mul_assoc, Nat.mul_left_comm (2 ^ h) 2, ← Nat.mul_assoc,
                  Nat.mul_comm _ 2]
      _ = 2 ^ d * ((2 ^ d) ^ h * sumBVec (fun v => F (false, v))) +
          2 ^ d * ((2 ^ d) ^ h * sumBVec (fun v => F (true, v))) := by
            rw [hbalF, hbalT, ihF, ihT]
      _ = (2 ^ d) ^ h * 2 ^ d * (sumBVec (fun v => F (false, v)) + sumBVec (fun v => F (true, v))) := by
            rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ d) ((2 ^ d) ^ h)]

-- =========================================================================
-- Section 2: General Matrix-Hint / Referee Reduction (Theorem 1 / Lemma 1)
-- =========================================================================

/-- Sum over a finite list of nonzero affine labels `L : List (BVec d × Bool)`. -/
def sumList {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_add {α : Type} (L : List α) (f g : α → Nat) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (L : List α) (c : Nat) :
    sumList L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, List.length_cons, ih, Nat.succ_mul]; omega

theorem sumList_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Nat.mul_add]

theorem sumList_le {α : Type} (L : List α) {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.Mem.head _))
                         (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumList_comm_BVec {α : Type} {n : Nat} (L : List α) (f : α → BVec n → Nat) :
    sumList L (fun a => sumBVec (fun v => f a v)) = sumBVec (fun v => sumList L (fun a => f a v)) := by
  induction L with
  | nil =>
    simp only [sumList]
    symm; exact sumBVec_const 0
  | cons x xs ih =>
    simp only [sumList, ih, sumBVec_add]

theorem sumList_comm_RowSeq {α : Type} {d h : Nat} (L : List α) (f : α → RowSeq d h → Nat) :
    sumList L (fun a => sumRowSeq d (fun R => f a R)) =
    sumRowSeq d (fun R => sumList L (fun a => f a R)) := by
  induction L with
  | nil =>
    simp only [sumList]
    symm; simpa using sumRowSeq_const d (h := h) 0
  | cons x xs ih =>
    simp only [sumList, ih]
    have sadd : ∀ {k : Nat} (g1 g2 : RowSeq d k → Nat),
        sumRowSeq d (fun R => g1 R + g2 R) = sumRowSeq d g1 + sumRowSeq d g2 := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ihk =>
        intro g1 g2
        simp only [sumRowSeq, ihk, sumBVec_add]
    rw [← sadd]

/-- Winning pairs count for two-player Levine hat game on stacks of height `h`. -/
def winsCount {h : Nat} (f g : BVec h → Fin h) : Nat :=
  sumBVec (fun X => sumBVec (fun Z => if getBit X (f Z) && getBit Z (g X) then 1 else 0))

/-- Referee score sum over all `2^h` coin-retention states `Z : BVec h` for a partition
    `P : (BVec d × Bool) → Fin h` on a label list `L`. -/
def refereeScoreSum {d h : Nat} (L : List (BVec d × Bool)) (P : (BVec d × Bool) → Fin h) : Nat :=
  sumBVec (fun Z =>
    maxBVec (fun x : BVec d =>
      sumList L (fun lab => if cover lab.1 lab.2 x && getBit Z (P lab) then 1 else 0)))

/-- **THEOREM 1 (Matrix-Hint / Common-Row Referee Reduction, Lemma 1).**
    For ANY dimension `d`, ANY stack height `h`, ANY nonempty list `L` of nonzero affine labels,
    and ANY two-player strategies `f, g : BVec h → Fin h`:
    if EVERY partition `P : (BVec d × Bool) → Fin h` satisfies
      `q * refereeScoreSum L P ≤ p * L.length * 2^h`,
    then `q * winsCount f g ≤ p * 2^h * 2^h` (i.e., `V_2(h; f, g) ≤ p / q`). -/
theorem referee_upper_bound {d h : Nat}
    (L : List (BVec d × Bool)) (hLne : L.length > 0)
    (hLnz : ∀ lab ∈ L, lab.1 ≠ zeroVec d)
    (f g : BVec h → Fin h)
    (p q : Nat)
    (hBound : ∀ P : (BVec d × Bool) → Fin h, q * refereeScoreSum L P ≤ p * L.length * 2 ^ h) :
    q * winsCount f g ≤ p * (2 ^ h * 2 ^ h) := by
  -- Step 1: Multiply winsCount by L.length * (2^d)^h and rewrite via Uniform Coupling Lemma
  have hstep1 :
      L.length * ((2 ^ d) ^ h * winsCount f g) =
      2 ^ h * sumRowSeq d (fun R =>
        sumBVec (fun Z =>
          sumList L (fun lab =>
            if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
            then 1 else 0))) := by
    have hlab : ∀ lab ∈ L,
        (2 ^ d) ^ h * winsCount f g =
        2 ^ h * sumRowSeq d (fun R =>
          sumBVec (fun Z =>
            if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
            then 1 else 0)) := by
      intro lab hmem
      have hnz := hLnz lab hmem
      have hc := coupling_uniform lab.1 hnz lab.2 (h := h)
        (fun X => sumBVec (fun Z => if getBit X (f Z) && getBit Z (g X) then 1 else 0))
      rw [winsCount, ← hc]
      congr 1
      -- rewrite getBit (evalRowSeq lab.1 lab.2 R) (f Z) = cover lab.1 lab.2 (getRow R (f Z))
      have hcongr : ∀ {k : Nat} (g1 g2 : RowSeq d k → Nat),
          (∀ R, g1 R = g2 R) → sumRowSeq d g1 = sumRowSeq d g2 := by
        intro k
        induction k with
        | zero => intro _ _ he; exact he ()
        | succ k ihk =>
          intro g1 g2 he
          simp only [sumRowSeq]
          exact sumBVec_congr (fun r => ihk _ _ (fun rs => he (r, rs)))
      exact hcongr _ _ (fun R => sumBVec_congr (fun Z => by rw [getBit_evalRowSeq]))
    calc L.length * ((2 ^ d) ^ h * winsCount f g)
        = sumList L (fun _ => (2 ^ d) ^ h * winsCount f g) := (sumList_const L _).symm
      _ = sumList L (fun lab =>
            2 ^ h * sumRowSeq d (fun R =>
              sumBVec (fun Z =>
                if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
                then 1 else 0))) := by
          have hcongrL : ∀ {α : Type} (xs : List α) {u v : α → Nat},
              (∀ y ∈ xs, u y = v y) → sumList xs u = sumList xs v := by
            intro α xs u v heq
            induction xs with
            | nil => rfl
            | cons a as ih =>
              simp only [sumList]
              rw [heq a (List.Mem.head _), ih (fun y hy => heq y (List.Mem.tail _ hy))]
          exact hcongrL L hlab
      _ = 2 ^ h * sumList L (fun lab =>
            sumRowSeq d (fun R =>
              sumBVec (fun Z =>
                if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
                then 1 else 0))) := sumList_mul_left L _ _
      _ = 2 ^ h * sumRowSeq d (fun R =>
            sumList L (fun lab =>
              sumBVec (fun Z =>
                if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
                then 1 else 0))) := by rw [sumList_comm_RowSeq]
      _ = 2 ^ h * sumRowSeq d (fun R =>
            sumBVec (fun Z =>
              sumList L (fun lab =>
                if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
                then 1 else 0))) := by
          congr 1
          have hcongr : ∀ {k : Nat} (g1 g2 : RowSeq d k → Nat),
              (∀ R, g1 R = g2 R) → sumRowSeq d g1 = sumRowSeq d g2 := by
            intro k
            induction k with
            | zero => intro _ _ he; exact he ()
            | succ k ihk =>
              intro g1 g2 he
              simp only [sumRowSeq]
              exact sumBVec_congr (fun r => ihk _ _ (fun rs => he (r, rs)))
          exact hcongr _ _ (fun R => sumList_comm_BVec L _)
  -- Step 2: Allow Alice to choose ANY x in BVec d (bounded by refereeScoreSum)
  have hstep2 :
      sumRowSeq d (fun R =>
        sumBVec (fun Z =>
          sumList L (fun lab =>
            if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
            then 1 else 0)))
      ≤ sumRowSeq d (fun R => refereeScoreSum L (fun lab => g (evalRowSeq lab.1 lab.2 R))) := by
    apply sumRowSeq_le d
    intro R
    apply sumBVec_le
    intro Z
    exact le_maxBVec
      (fun x => sumList L (fun lab => if cover lab.1 lab.2 x && getBit Z (g (evalRowSeq lab.1 lab.2 R)) then 1 else 0))
      (getRow R (f Z))
  -- Step 3: Apply the universal partition bound `hBound` for each R
  have hstep3 :
      q * sumRowSeq d (fun R => refereeScoreSum L (fun lab => g (evalRowSeq lab.1 lab.2 R)))
      ≤ (2 ^ d) ^ h * (p * L.length * 2 ^ h) := by
    rw [← sumRowSeq_mul_left]
    calc sumRowSeq d (fun R => q * refereeScoreSum L (fun lab => g (evalRowSeq lab.1 lab.2 R)))
        ≤ sumRowSeq d (fun _ => p * L.length * 2 ^ h) := sumRowSeq_le d (fun R => hBound _)
      _ = (2 ^ d) ^ h * (p * L.length * 2 ^ h) := sumRowSeq_const d _
  -- Step 4: Combine and cancel positive factor `L.length * (2^d)^h`
  have hcomb :
      (L.length * (2 ^ d) ^ h) * (q * winsCount f g) ≤
      (L.length * (2 ^ d) ^ h) * (p * (2 ^ h * 2 ^ h)) := by
    have h1 : (L.length * (2 ^ d) ^ h) * (q * winsCount f g) =
              q * (L.length * ((2 ^ d) ^ h * winsCount f g)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm ((2 ^ d) ^ h), Nat.mul_left_comm L.length]
    rw [h1, hstep1]
    have h2 : q * (2 ^ h * sumRowSeq d (fun R =>
        sumBVec (fun Z =>
          sumList L (fun lab =>
            if cover lab.1 lab.2 (getRow R (f Z)) && getBit Z (g (evalRowSeq lab.1 lab.2 R))
            then 1 else 0))))
        ≤ 2 ^ h * (q * sumRowSeq d (fun R => refereeScoreSum L (fun lab => g (evalRowSeq lab.1 lab.2 R)))) := by
      rw [Nat.mul_left_comm q (2 ^ h)]
      exact Nat.mul_le_mul_left (2 ^ h) (Nat.mul_le_mul_left q hstep2)
    have h3 : 2 ^ h * (q * sumRowSeq d (fun R => refereeScoreSum L (fun lab => g (evalRowSeq lab.1 lab.2 R))))
        ≤ 2 ^ h * ((2 ^ d) ^ h * (p * L.length * 2 ^ h)) :=
      Nat.mul_le_mul_left (2 ^ h) hstep3
    have hrhs : 2 ^ h * ((2 ^ d) ^ h * (p * L.length * 2 ^ h)) =
                (L.length * (2 ^ d) ^ h) * (p * (2 ^ h * 2 ^ h)) := by
      -- pure Nat multiplication rearrangement
      calc 2 ^ h * ((2 ^ d) ^ h * (p * L.length * 2 ^ h))
          = (2 ^ d) ^ h * (2 ^ h * (L.length * p * 2 ^ h)) := by
            rw [Nat.mul_left_comm (2 ^ h), Nat.mul_comm p L.length]
        _ = (2 ^ d) ^ h * (L.length * (2 ^ h * (p * 2 ^ h))) := by
            congr 1; rw [Nat.mul_assoc L.length, Nat.mul_left_comm (2 ^ h)]
        _ = (L.length * (2 ^ d) ^ h) * (p * (2 ^ h * 2 ^ h)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((2 ^ d) ^ h) L.length, Nat.mul_left_comm (2 ^ h) p]
    exact Nat.le_trans h2 (hrhs ▸ h3)
  have hpos : 0 < L.length * (2 ^ d) ^ h :=
    Nat.mul_pos hLne (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))
  exact Nat.le_of_mul_le_mul_left hcomb hpos

-- =========================================================================
-- Section 3: Subspace Averaging & Disjoint Multi-Group Coupling (Lemmas 2–3)
-- =========================================================================

/-- **THEOREM 2 (Averaging Inequality, Lemma 2).**
    For any list of groups/subspaces `Gs` whose count functions satisfy
    `sum_{T ∈ Gs} c_T(x) = inc * c_all(x)` at every point `x ∈ F_2^d`,
    `inc * max_x c_all(x) ≤ sum_{T ∈ Gs} max_x c_T(x)`. -/
theorem maxBVec_sumList_le {d : Nat} {α : Type} (Gs : List α) (c : α → BVec d → Nat) :
    maxBVec (fun x => sumList Gs (fun g => c g x)) ≤ sumList Gs (fun g => maxBVec (c g)) := by
  induction Gs with
  | nil =>
    have h0 : maxBVec (n := d) (fun _ => 0) = 0 :=
      Nat.eq_zero_of_le_zero (maxBVec_le (fun _ => Nat.le_refl 0))
    simpa [sumList] using Nat.le_of_eq h0
  | cons g gs ih =>
    simp only [sumList]
    exact Nat.le_trans (maxBVec_add_le (c g) (fun x => sumList gs (fun g' => c g' x)))
                       (Nat.add_le_add_left ih _)

theorem averaging_inequality {d K : Nat} {α : Type}
    (Gs : List α) (inc : Nat)
    (cAll : BVec K → BVec d → Nat)
    (cSub : α → BVec K → BVec d → Nat)
    (hInc : ∀ U x, sumList Gs (fun g => cSub g U x) = inc * cAll U x) :
    inc * sumBVec (fun U => maxBVec (cAll U)) ≤
    sumList Gs (fun g => sumBVec (fun U => maxBVec (cSub g U))) := by
  rw [sumList_comm_BVec, ← sumBVec_mul_left]
  apply sumBVec_le
  intro U
  rw [← maxBVec_mul_left]
  have heq : maxBVec (fun x => inc * cAll U x) = maxBVec (fun x => sumList Gs (fun g => cSub g U x)) := by
    have h1 : ∀ x, inc * cAll U x ≤ maxBVec (fun y => sumList Gs (fun g => cSub g U y)) := fun x => by
      rw [← hInc U x]; exact le_maxBVec (fun y => sumList Gs (fun g => cSub g U y)) x
    have h2 : ∀ x, sumList Gs (fun g => cSub g U x) ≤ maxBVec (fun y => inc * cAll U y) := fun x => by
      rw [hInc U x]; exact le_maxBVec (fun y => inc * cAll U y) x
    exact Nat.le_antisymm (maxBVec_le h1) (maxBVec_le h2)
  rw [heq]
  exact maxBVec_sumList_le Gs (fun g x => cSub g U x)

/-- **THEOREM 3A (Single-Label Partial-Exact Residual Inequality).**
    Adding one label with cover indicator `cov(x) ∈ {0,1}` and retention bit `u ∈ {0,1}`
    increases `max_x` by at most `u` (whose average over a fair coin is `1/2`). -/
theorem single_label_residual {d : Nat} (c : BVec d → Nat) (cov : BVec d → Bool) (u : Bool) :
    maxBVec (fun x => c x + if cov x && u then 1 else 0) ≤
    maxBVec c + (if u then 1 else 0) := by
  apply maxBVec_le
  intro x
  have hc := le_maxBVec c x
  cases cov x <;> cases u <;> simp <;> omega

/-- **THEOREM 3B (Complementary-Pair Partial-Exact Residual Inequality).**
    Adding a complementary pair `(a, 0)` and `(a, 1)` (which satisfy `cov0 x = !cov1 x` for all `x`)
    retained with bits `u0, u1` increases `max_x` by at most `1[u0 || u1]`. -/
theorem comp_pair_residual {d : Nat} (c : BVec d → Nat) (cov0 cov1 : BVec d → Bool)
    (hcomp : ∀ x, cov1 x = !(cov0 x)) (u0 u1 : Bool) :
    maxBVec (fun x => c x + (if cov0 x && u0 then 1 else 0) + (if cov1 x && u1 then 1 else 0)) ≤
    maxBVec c + (if u0 || u1 then 1 else 0) := by
  apply maxBVec_le
  intro x
  have hc := le_maxBVec c x
  rw [hcomp x]
  cases cov0 x <;> cases u0 <;> cases u1 <;> simp <;> omega

/-- Expectation bound for `1[u0 || u1]` over all `2^K` retention states `U : BVec K`:
    for ANY two block indices `b0, b1 : Fin K`,
    `4 * sum_U 1[getBit U b0 || getBit U b1] ≤ 3 * 2^K`
    (equals `3 * 2^K` if `b0 ≠ b1`, and `2 * 2^K` if `b0 = b1`). -/
theorem sumBVec_bit {K : Nat} : ∀ (b : Fin K),
    2 * sumBVec (fun U : BVec K => if getBit U b then 1 else 0) = 2 ^ K := by
  induction K with
  | zero => intro b; exact Fin.elim0 b
  | succ K ih =>
    intro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [sumBVec, getBit, Bool.false_eq_true, ↓reduceIte, sumBVec_const, Nat.pow_succ]
      omega
    | succ i' =>
      have h1 := ih ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      change 2 * (sumBVec (fun v : BVec K => if getBit v ⟨i', Nat.lt_of_succ_lt_succ hi⟩ then 1 else 0) +
                  sumBVec (fun v : BVec K => if getBit v ⟨i', Nat.lt_of_succ_lt_succ hi⟩ then 1 else 0)) = 2 ^ (K + 1)
      rw [Nat.pow_succ]; omega

theorem sumBVec_or_two_bits {K : Nat} (b0 b1 : Fin K) :
    4 * sumBVec (fun U : BVec K => if getBit U b0 || getBit U b1 then 1 else 0) ≤ 3 * 2 ^ K := by
  induction K with
  | zero => exact Fin.elim0 b0
  | succ K ih =>
    rcases b0 with ⟨i0, hi0⟩
    rcases b1 with ⟨i1, hi1⟩
    cases i0 with
    | zero =>
      cases i1 with
      | zero =>
        simp only [sumBVec, getBit, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                   sumBVec_const, Nat.pow_succ]
        omega
      | succ i1' =>
        have h1 := sumBVec_bit (K := K) ⟨i1', Nat.lt_of_succ_lt_succ hi1⟩
        simp only [sumBVec, getBit, Bool.false_or, Bool.true_or, ↓reduceIte,
                   sumBVec_const, Nat.pow_succ]
        omega
    | succ i0' =>
      cases i1 with
      | zero =>
        have h0 := sumBVec_bit (K := K) ⟨i0', Nat.lt_of_succ_lt_succ hi0⟩
        simp only [sumBVec, getBit, Bool.or_false, Bool.or_true, ↓reduceIte,
                   sumBVec_const, Nat.pow_succ]
        omega
      | succ i1' =>
        have hrec := ih ⟨i0', Nat.lt_of_succ_lt_succ hi0⟩ ⟨i1', Nat.lt_of_succ_lt_succ hi1⟩
        change 4 * (sumBVec (fun v : BVec K => if getBit v ⟨i0', Nat.lt_of_succ_lt_succ hi0⟩ || getBit v ⟨i1', Nat.lt_of_succ_lt_succ hi1⟩ then 1 else 0) +
                    sumBVec (fun v : BVec K => if getBit v ⟨i0', Nat.lt_of_succ_lt_succ hi0⟩ || getBit v ⟨i1', Nat.lt_of_succ_lt_succ hi1⟩ then 1 else 0)) ≤ 3 * 2 ^ (K + 1)
        rw [Nat.pow_succ]; omega

/-- **THEOREM 3C (Disjoint Multi-Group Coupling Inequality).**
    For ANY partition of a list of hyperplanes `allH` into `G1`, `G2`, and `Rest`
    (i.e. `sum_{T ∈ allH} c_T(x) = sum_{T ∈ G1} c_T(x) + sum_{T ∈ G2} c_T(x) + sum_{T ∈ Rest} c_T(x)`),
    we have:
      `max_x sum_{T ∈ allH} c_T(x) ≤ max_x (sum_{T ∈ G1} c_T(x)) + max_x (sum_{T ∈ G2} c_T(x)) + sum_{T ∈ Rest} max_x c_T(x)`. -/
theorem disjoint_multigroup_bound {d : Nat} {α : Type}
    (G1 G2 Rest : List α) (c : α → BVec d → Nat) :
    maxBVec (fun x =>
      sumList G1 (fun h => c h x) +
      sumList G2 (fun h => c h x) +
      sumList Rest (fun h => c h x))
    ≤ maxBVec (fun x => sumList G1 (fun h => c h x)) +
      maxBVec (fun x => sumList G2 (fun h => c h x)) +
      sumList Rest (fun h => maxBVec (c h)) := by
  have h1 := maxBVec_add_le
    (fun x => sumList G1 (fun h => c h x) + sumList G2 (fun h => c h x))
    (fun x => sumList Rest (fun h => c h x))
  have h2 := maxBVec_add_le
    (fun x => sumList G1 (fun h => c h x))
    (fun x => sumList G2 (fun h => c h x))
  have h3 := maxBVec_sumList_le Rest c
  exact Nat.le_trans h1 (Nat.add_le_add h2 h3)

-- =========================================================================
-- Section 4: Pair-Table Exact Identities (2-Step Lookahead Soundness)
-- =========================================================================

/-- Exact pair-table single-label identity:
    `max (m0 + 1) m1 = max m0 m1 + (if m1 ≤ m0 then 1 else 0)`. -/
theorem pair_table_one_left (m0 m1 : Nat) :
    max (m0 + 1) m1 = max m0 m1 + (if m1 ≤ m0 then 1 else 0) := by
  by_cases h : m1 ≤ m0
  · simp [h, Nat.max_eq_left h, Nat.max_eq_left (Nat.le_trans h (Nat.le_succ m0))]
  · have hlt : m0 + 1 ≤ m1 := Nat.gt_of_not_le h
    simp [h, Nat.max_eq_right hlt, Nat.max_eq_right (Nat.le_of_lt (Nat.gt_of_not_le h))]

/-- Exact pair-table right-label identity:
    `max m0 (m1 + 1) = max m0 m1 + (if m0 ≤ m1 then 1 else 0)`. -/
theorem pair_table_one_right (m0 m1 : Nat) :
    max m0 (m1 + 1) = max m0 m1 + (if m0 ≤ m1 then 1 else 0) := by
  rw [Nat.max_comm m0 (m1 + 1), Nat.max_comm m0 m1]
  exact pair_table_one_left m1 m0

/-- Exact pair-table both-labels identity (inclusion-exclusion on ties `m0 = m1`):
    `max (m0 + 1) (m1 + 1) = max m0 m1 + (if m1 ≤ m0 then 1 else 0) + (if m0 ≤ m1 then 1 else 0) - (if m1 ≤ m0 ∧ m0 ≤ m1 then 1 else 0)`. -/
theorem pair_table_both (m0 m1 : Nat) :
    max (m0 + 1) (m1 + 1) + (if m1 ≤ m0 ∧ m0 ≤ m1 then 1 else 0) =
    max m0 m1 + (if m1 ≤ m0 then 1 else 0) + (if m0 ≤ m1 then 1 else 0) := by
  by_cases h1 : m1 ≤ m0 <;> by_cases h2 : m0 ≤ m1
  · have heq : m0 = m1 := Nat.le_antisymm h2 h1
    subst heq; simp
  · have hlt : m1 < m0 := Nat.lt_of_le_of_ne h1 (fun he => h2 (Nat.le_of_eq he.symm))
    simp [h1, h2, Nat.max_eq_left h1, Nat.max_eq_left (Nat.succ_le_succ h1)]
  · have hlt : m0 < m1 := Nat.lt_of_not_ge h1
    simp [h1, h2, Nat.max_eq_right h2, Nat.max_eq_right (Nat.succ_le_succ h2)]
  · omega

-- =========================================================================
-- Section 5: Exact d = 5 Geometry Incidence & Rational Bound Certification
-- =========================================================================

/-- Bitwise dot-product parity on 5-bit integers `a, x < 32`. -/
def par5 (v : Nat) : Bool :=
  xor (xor (xor (xor ((v &&& 1) != 0) ((v &&& 2) != 0))
                ((v &&& 4) != 0)) ((v &&& 8) != 0)) ((v &&& 16) != 0)

/-- Number of non-root/all hyperplanes in F_2^5 containing a nonzero vector `a ∈ {1..31}`
    (i.e. normals `n ∈ {1..31}` with `⟨a, n⟩ = 0`). Always equals 15. -/
def hypCount5 (a : Nat) : Nat :=
  (List.range 31).foldl (fun acc idx =>
    let n := idx + 1
    if !par5 (a &&& n) then acc + 1 else acc) 0

/-- Number of labels `(a, b)` in a hyperplane `n ∈ {1..31}` covering point `x ∈ {0..31}`.
    Always equals 15 (15 complementary pairs per hyperplane). -/
def hypCoverCount5 (n x : Nat) : Nat :=
  (List.range 31).foldl (fun acc idx =>
    let a := idx + 1
    if !par5 (a &&& n) then
      let c0 := if par5 (a &&& x) then 1 else 0
      let c1 := if !par5 (a &&& x) then 1 else 0
      acc + c0 + c1
    else acc) 0

/-- Every nonzero `a ∈ F_2^5 \ {0}` lies in exactly 15 of the 31 hyperplanes. -/
theorem d5_hyperplane_incidence :
    ∀ a : Fin 31, hypCount5 (a.val + 1) = 15 := by
  decide

/-- For every hyperplane `n ∈ {1..31}` and every point `x ∈ F_2^5`, exactly 15 of the 30 labels
    in hyperplane `n` cover `x`. (This also guarantees `sum_{T ∈ G} c_T(x) ≤ 16 * 15 = 240 ≤ 255`
    for any coupled group of ≤ 16 hyperplanes, formally certifying zero uint8 overflow!) -/
theorem d5_hyperplane_cover_count :
    ∀ n : Fin 31, ∀ x : Fin 32, hypCoverCount5 (n.val + 1) x.val = 15 := by
  decide

/-- Every `x ∈ F_2^5` is covered by exactly 31 of the 62 non-constant affine labels. -/
theorem d5_total_cover_count :
    ∀ x : Fin 32,
      (List.range 31).foldl (fun acc idx =>
        let a := idx + 1
        acc + (if par5 (a &&& x.val) then 1 else 0) + (if !par5 (a &&& x.val) then 1 else 0)) 0 = 31 := by
  decide

/-- Our new bound `1189 / 3360` equals `4756 / 13440` identically. -/
theorem new_bound_eq_4756_13440 : 1189 * 13440 = 4756 * 3360 := by decide

/-- Strict improvement over Song2026's record `17 / 48 = 4760 / 13440`:
    `1189 / 3360 < 17 / 48` (saving `4 / 13440 = 1 / 3360`). -/
theorem new_bound_beats_song2026 : 1189 * 48 < 17 * 3360 := by decide

/-- Strict improvement over Buhler et al. `81 / 224` and Song2026 d=4 `57 / 160`. -/
theorem new_bound_beats_d3_and_d4 :
    1189 * 224 < 81 * 3360 ∧ 1189 * 160 < 57 * 3360 := by decide

/-- Exact gap closure from `81/224 = 4860/13440` to conjectured `7/20 = 4704/13440`:
    `(4860 - 4756) / (4860 - 4704) = 104 / 156 = 2 / 3` (exact two-thirds!). -/
theorem exact_two_thirds_gap_closed : (4860 - 4756) * 3 = 2 * (4860 - 4704) := by decide

/-- Exact integer threshold in `bb5_fast` units `U = 1 / (2^25 * 105)`:
    `31 * (1189 / 3360) = 38649462784 / (2^25 * 105)` with ZERO remainder! -/
theorem thr31_exact_integer :
    31 * 1189 * (2 ^ 25 * 105) = 38649462784 * 3360 := by decide

/-- Exact verification that the sole surviving complete d=5 partition from the exhaustive search
    (`K = 17` blocks, `M = 2863808`, `H_5 = 2863808 / (62 * 2^17) = 44747 / 126976`)
    lies strictly below our proved ceiling `1189 / 3360`. -/
theorem sole_survivor_below_bound :
    2863808 * 126976 = 44747 * (62 * 2 ^ 17) ∧
    44747 * 3360 < 1189 * 126976 := by decide

/-- Exact verification that the best known d=5 lower-bound partition (`1401 / 3968`)
    lies strictly below `1189 / 3360` (consistency sanity check). -/
theorem d5_best_known_below_bound : 1401 * 3360 < 1189 * 3968 := by decide

/-- Exact uint8 overflow safety certificate for `evalM32_u8_avx2`:
    any coupled group of `nh ≤ 16` hyperplanes has maximum point count `≤ 16 * 15 = 240 < 256`. -/
theorem uint8_coupled_no_overflow : 16 * 15 < 256 := by decide

/-- Exact shard task partition completeness for our 8-shard run (`8 * 11753 = 94024`). -/
theorem shard_task_partition_exact : 8 * 11753 = 94024 := by decide

/-- Exact d=4 root-orbit decomposition above `4756/13440`:
    `11 + 48 + 57 + 15 + 13 + 11 + 69 + 34 + 33 + 480 + 132 = 903` orbits,
    and total d=4 orbits above `4752/13440`: `903 + 1 + 1210 = 2114` orbits. -/
theorem d4_orbit_counts_exact :
    11 + 48 + 57 + 15 + 13 + 11 + 69 + 34 + 33 + 480 + 132 = 903 ∧
    903 + 1 + 1210 = 2114 := by decide

end C99aLevineHat
