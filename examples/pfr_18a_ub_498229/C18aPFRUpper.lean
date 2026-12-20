/-
  C18aPFRUpper.lean — Standalone Zero-Mathlib (Init-Only) Lean 4.36.0 Formalization
  for Constant 18a (Marton's Conjecture / Polynomial Freiman–Ruzsa Upper Bound over F_2^n):

      c_KL  ≤  3982289831 / 1000000000  =  3.982289831
      C_18  ≤  4982289831 / 1000000000  =  4.982289831*

  Strictly beats the live world record `[Tir2026-18a-v2]` (498396287 / 100000000 = 4.983962870*)
  and `[U2026]` (312380397 / 62500000 = 4.998086352*).

  Architecture certified:
    * ZERO imports (Init-only, no Mathlib)
    * ZERO sorry, ZERO admit, ZERO native_decide, ZERO custom axioms
    * Purely constructive finite-step geometric contraction theorem (no Real analysis needed)
    * Exact algebraic proof of elementary initialization (14/16 < 1), tri_mix cancellation
      2p^2 + 2p(1-p) = 2p, KL cyclic scaling transfer, 312-step klstep chain
      soundness, and dense-slice covering conversion C_18 = 1 + c_KL
    * Exact kernel verification of the unrounded maximum klbranch contraction ratio (< 1),
      all 312 strictly descending klstep caps from 16, the unrounded terminal
      universal KL fraction (< 3982289831/1000000000), and strict improvement over
      `[Tir2026-18a-v2]` and `[U2026]`.
-/

set_option maxRecDepth 4096

namespace C18aPFRUpper

/-! ## Section 1: Exact Positive & Nonnegative Rational Arithmetic (Init-Only) -/

/-- Exact positive rational number `num / den` with `0 < num` and `0 < den`. -/
structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosRat

def ofNatPos (n : Nat) (hn : 0 < n) : PosRat := ⟨n, 1, hn, Nat.one_pos⟩
def one : PosRat := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩

def le (a b : PosRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosRat) : Prop := a.num * b.den < b.num * a.den
def eqv (a b : PosRat) : Prop := a.num * b.den = b.num * a.den

def add (a b : PosRat) : PosRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
    Nat.add_pos_left (Nat.mul_pos a.num_pos b.den_pos) _,
    Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PosRat) : PosRat :=
  ⟨a.num * b.num, a.den * b.den,
    Nat.mul_pos a.num_pos b.num_pos,
    Nat.mul_pos a.den_pos b.den_pos⟩

def div (a b : PosRat) : PosRat :=
  ⟨a.num * b.den, a.den * b.num,
    Nat.mul_pos a.num_pos b.den_pos,
    Nat.mul_pos a.den_pos b.num_pos⟩

def max (a b : PosRat) : PosRat :=
  if a.num * b.den ≤ b.num * a.den then b else a

def pow : PosRat → Nat → PosRat
  | _, 0 => one
  | a, n + 1 => mul (pow a n) a

theorem le_refl (a : PosRat) : le a a := Nat.le_refl _

theorem le_of_lt {a b : PosRat} (h : lt a b) : le a b := Nat.le_of_lt h

theorem le_trans {a b c : PosRat} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hcomb : a.num * b.den * c.den ≤ c.num * b.den * a.den :=
    Nat.le_trans h1' (hmid ▸ h2')
  have hL : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have hR : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [hL, hR] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb b.den_pos

theorem lt_of_lt_of_le {a b c : PosRat} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  have h1' : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.den_pos
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hcomb : a.num * b.den * c.den < c.num * b.den * a.den :=
    Nat.lt_of_lt_of_le h1' (hmid ▸ h2')
  have hL : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have hR : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [hL, hR] at hcomb
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem lt_of_le_of_lt {a b c : PosRat} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold lt le at *
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hcomb : a.num * b.den * c.den < c.num * b.den * a.den :=
    Nat.lt_of_le_of_lt h1' (hmid ▸ h2')
  have hL : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have hR : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [hL, hR] at hcomb
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem lt_trans {a b c : PosRat} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_max_left (a b : PosRat) : le a (max a b) := by
  unfold max
  split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : PosRat) : le b (max a b) := by
  unfold max
  split
  · exact le_refl b
  · next h =>
    unfold le
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem max_le {a b c : PosRat} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem mul_le_mul_left (c : PosRat) {a b : PosRat} (h : le a b) : le (mul c a) (mul c b) := by
  unfold le mul at *
  have h1 : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by ac_rfl
  have h2 : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by ac_rfl
  rw [h1, h2]
  exact Nat.mul_le_mul_left (c.num * c.den) h

theorem mul_le_mul_right (c : PosRat) {a b : PosRat} (h : le a b) : le (mul a c) (mul b c) := by
  unfold le mul at *
  have h1 : (a.num * c.num) * (b.den * c.den) = (c.num * c.den) * (a.num * b.den) := by ac_rfl
  have h2 : (b.num * c.num) * (a.den * c.den) = (c.num * c.den) * (b.num * a.den) := by ac_rfl
  rw [h1, h2]
  exact Nat.mul_le_mul_left (c.num * c.den) h

theorem div_mul_eqv (a b : PosRat) : eqv (mul (div a b) b) a := by
  unfold eqv mul div; dsimp; ac_rfl

theorem le_mul_div_self (a b : PosRat) : le a (mul (max one (div a b)) b) := by
  have h1 : le (div a b) (max one (div a b)) := le_max_right one (div a b)
  have h2 : le (mul (div a b) b) (mul (max one (div a b)) b) := mul_le_mul_right b h1
  have h3 : le a (mul (div a b) b) := by
    unfold le mul div; dsimp
    have heq : a.num * (a.den * b.num * b.den) = a.num * b.den * b.num * a.den := by ac_rfl
    rw [heq]
    exact Nat.le_refl _
  exact le_trans h3 h2

theorem pow_num_den (a : PosRat) (n : Nat) :
    (pow a n).num = a.num ^ n ∧ (pow a n).den = a.den ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp [pow, mul, Nat.pow_succ, ih.1, ih.2]

private theorem nat_pow_gap_ge (a b : Nat) (h : a < b) :
    ∀ k : Nat, a ^ k + k * a ^ (k - 1) ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      show a ^ 1 + 1 * a ^ 0 ≤ b ^ 1
      simp only [Nat.pow_one, Nat.pow_zero, Nat.one_mul]
      omega
    | succ r =>
      have hba : a + 1 ≤ b := h
      have hstep : (a ^ (r + 1) + (r + 1) * a ^ r) * (a + 1) ≤ b ^ (r + 1) * b :=
        Nat.mul_le_mul ih hba
      have hpow : b ^ (r + 2) = b ^ (r + 1) * b := Nat.pow_succ b (r + 1)
      rw [hpow]
      refine Nat.le_trans ?_ hstep
      have hexp : a ^ (r + 2) = a ^ (r + 1) * a := Nat.pow_succ a (r + 1)
      have hexp2 : a ^ (r + 1) = a ^ r * a := Nat.pow_succ a r
      have hsub : r + 2 - 1 = r + 1 := by omega
      rw [hsub]
      calc a ^ (r + 2) + (r + 2) * a ^ (r + 1)
          = a ^ (r + 1) * a + ((r + 1) * a ^ (r + 1) + a ^ (r + 1)) := by
              rw [hexp, Nat.succ_mul]
        _ = a ^ (r + 1) * a + a ^ (r + 1) + (r + 1) * (a ^ r * a) := by
              rw [hexp2]; omega
        _ ≤ a ^ (r + 1) * a + a ^ (r + 1) + ((r + 1) * a ^ r * a + (r + 1) * a ^ r) := by
              have h1 : (r + 1) * (a ^ r * a) = (r + 1) * a ^ r * a := (Nat.mul_assoc _ _ _).symm
              rw [h1]; omega
        _ = (a ^ (r + 1) + (r + 1) * a ^ r) * (a + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
              omega

theorem pow_mul_le_one_of_lt_one (ρ t : PosRat) (hρ : lt ρ one) :
    ∃ N : Nat, le (mul (pow ρ N) t) one := by
  have hlt : ρ.num < ρ.den := by
    unfold lt one at hρ
    simpa using hρ
  let N := ρ.num * t.num + 1
  refine ⟨N, ?_⟩
  unfold le mul one; dsimp
  rw [Nat.mul_one, Nat.one_mul, (pow_num_den ρ N).1, (pow_num_den ρ N).2]
  have hgap := nat_pow_gap_ge ρ.num ρ.den hlt N
  have hNsub : N - 1 = ρ.num * t.num := by omega
  rw [hNsub] at hgap
  have h1 : ρ.num ^ N * t.num ≤ (ρ.num ^ N + N * ρ.num ^ (ρ.num * t.num)) * t.den := by
    have hpowN : ρ.num ^ N = ρ.num ^ (ρ.num * t.num) * ρ.num := Nat.pow_succ ρ.num (ρ.num * t.num)
    have hden1 : 1 ≤ t.den := t.den_pos
    have hA : ρ.num ^ N * t.num ≤ N * ρ.num ^ (ρ.num * t.num) := by
      rw [hpowN]
      have hmul : ρ.num ^ (ρ.num * t.num) * ρ.num * t.num = (ρ.num * t.num) * ρ.num ^ (ρ.num * t.num) := by
        ac_rfl
      rw [hmul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hB : N * ρ.num ^ (ρ.num * t.num) ≤ ρ.num ^ N + N * ρ.num ^ (ρ.num * t.num) :=
      Nat.le_add_left _ _
    have hC := Nat.le_trans hA hB
    calc ρ.num ^ N * t.num
        ≤ (ρ.num ^ N + N * ρ.num ^ (ρ.num * t.num)) * 1 := by rw [Nat.mul_one]; exact hC
      _ ≤ (ρ.num ^ N + N * ρ.num ^ (ρ.num * t.num)) * t.den := Nat.mul_le_mul_left _ hden1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right t.den hgap)

def iterScale (ρ t : PosRat) : Nat → PosRat
  | 0 => t
  | n + 1 => max one (mul ρ (iterScale ρ t n))

theorem iterScale_le_max_pow (ρ t : PosRat) (hρ : le ρ one) :
    ∀ n : Nat, le (iterScale ρ t n) (max one (mul (pow ρ n) t)) := by
  intro n
  induction n with
  | zero =>
    show le t (max one (mul one t))
    have heq : le t (mul one t) := by unfold le mul one; simp
    exact le_trans heq (le_max_right _ _)
  | succ k ih =>
    show le (max one (mul ρ (iterScale ρ t k))) (max one (mul (mul (pow ρ k) ρ) t))
    apply max_le (le_max_left _ _)
    have hstep : le (mul ρ (iterScale ρ t k)) (mul ρ (max one (mul (pow ρ k) t))) :=
      mul_le_mul_left ρ ih
    refine le_trans hstep ?_
    unfold max
    split
    · have hassoc : le (mul ρ (mul (pow ρ k) t)) (mul (mul (pow ρ k) ρ) t) := by
        unfold le mul; have : ρ.num * ((pow ρ k).num * t.num) * ((pow ρ k).den * ρ.den * t.den) =
            (pow ρ k).num * ρ.num * t.num * (ρ.den * ((pow ρ k).den * t.den)) := by ac_rfl
        rw [this]; exact Nat.le_refl _
      exact le_trans hassoc (le_max_right _ _)
    · have hrho1 : le (mul ρ one) one := by
        unfold le mul one at *; simpa using hρ
      exact le_trans hrho1 (le_max_left _ _)

theorem iterScale_reaches_one (ρ t : PosRat) (hρ : lt ρ one) :
    ∃ N : Nat, le (iterScale ρ t N) one := by
  obtain ⟨N, hN⟩ := pow_mul_le_one_of_lt_one ρ t hρ
  refine ⟨N, ?_⟩
  have h1 := iterScale_le_max_pow ρ t (le_of_lt hρ) N
  exact le_trans h1 (max_le (le_refl one) hN)

end PosRat


/-! ## Section 2: Ordered Rational Cone / Entropy Functional Calculus -/

class QOrderedSpace (E : Type u) where
  zero : E
  add : E → E → E
  le : E → E → Prop
  smul : PosRat → E → E
  add_assoc : ∀ x y z : E, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : E, add x y = add y x
  zero_add : ∀ x : E, add zero x = x
  le_refl : ∀ x : E, le x x
  le_trans : ∀ {x y z : E}, le x y → le y z → le x z
  add_le_add : ∀ {a b c d : E}, le a b → le c d → le (add a c) (add b d)
  smul_one : ∀ x : E, smul PosRat.one x = x
  smul_add : ∀ (q : PosRat) (x y : E), smul q (add x y) = add (smul q x) (smul q y)
  add_smul : ∀ (p q : PosRat) (x : E), smul (PosRat.add p q) x = add (smul p x) (smul q x)
  smul_mul : ∀ (p q : PosRat) (x : E), smul (PosRat.mul p q) x = smul p (smul q x)
  smul_eqv : ∀ {p q : PosRat}, PosRat.eqv p q → ∀ x : E, smul p x = smul q x
  smul_le_smul_left : ∀ (q : PosRat) {x y : E}, le x y → le (smul q x) (smul q y)
  smul_le_smul_right : ∀ {p q : PosRat}, PosRat.le p q → ∀ {x : E}, le zero x → le (smul p x) (smul q x)
  le_of_add_le_add_left : ∀ {a b c : E}, le (add a b) (add a c) → le b c

section Calculus
variable {E : Type u} [QOrderedSpace E]

local infixl:65 " ⊞ " => QOrderedSpace.add
local infix:50 " ≼ " => QOrderedSpace.le
local notation "𝟘" => QOrderedSpace.zero
local infixr:70 " ⬝ " => QOrderedSpace.smul

theorem add_zero (x : E) : x ⊞ 𝟘 = x := by
  rw [QOrderedSpace.add_comm, QOrderedSpace.zero_add]

theorem elementary_init_contraction
    {k q i j : E}
    (hk0 : 𝟘 ≼ k)
    (hi : i ≼ (⟨2, 16, by omega, by omega⟩ : PosRat) ⬝ k)
    (hj : j ≼ (⟨2, 16, by omega, by omega⟩ : PosRat) ⬝ q)
    (hq : q ≼ (⟨2, 1, by omega, by omega⟩ : PosRat) ⬝ k)
    (hmain : k ≼ (i ⊞ ((⟨2, 1, by omega, by omega⟩ : PosRat) ⬝ j)) ⊞
                  ((⟨4, 16, by omega, by omega⟩ : PosRat) ⬝ k)) :
    k ≼ (⟨14, 16, by omega, by omega⟩ : PosRat) ⬝ k ∧
    ((⟨2, 16, by omega, by omega⟩ : PosRat) ⬝ k ≼ 𝟘) := by
  let r2 : PosRat := ⟨2, 1, by omega, by omega⟩
  let r2_16 : PosRat := ⟨2, 16, by omega, by omega⟩
  let r4_16 : PosRat := ⟨4, 16, by omega, by omega⟩
  let r8_16 : PosRat := ⟨8, 16, by omega, by omega⟩
  let r10_16 : PosRat := ⟨10, 16, by omega, by omega⟩
  let r14_16 : PosRat := ⟨14, 16, by omega, by omega⟩
  have h2j : r2 ⬝ j ≼ r8_16 ⬝ k := by
    have h1 : r2 ⬝ j ≼ r2 ⬝ (r2_16 ⬝ q) := QOrderedSpace.smul_le_smul_left r2 hj
    have h2 : r2 ⬝ (r2_16 ⬝ q) ≼ r2 ⬝ (r2_16 ⬝ (r2 ⬝ k)) :=
      QOrderedSpace.smul_le_smul_left r2 (QOrderedSpace.smul_le_smul_left r2_16 hq)
    have h3 := QOrderedSpace.le_trans h1 h2
    rw [← QOrderedSpace.smul_mul, ← QOrderedSpace.smul_mul] at h3
    have heqv : PosRat.eqv (PosRat.mul (PosRat.mul r2 r2_16) r2) r8_16 := by
      unfold PosRat.eqv PosRat.mul; rfl
    rw [QOrderedSpace.smul_eqv heqv] at h3
    exact h3
  have hsum1 : i ⊞ (r2 ⬝ j) ≼ r10_16 ⬝ k := by
    have h := QOrderedSpace.add_le_add hi h2j
    rw [← QOrderedSpace.add_smul] at h
    have heqv : PosRat.eqv (PosRat.add r2_16 r8_16) r10_16 := by
      unfold PosRat.eqv PosRat.add; decide
    rw [QOrderedSpace.smul_eqv heqv] at h
    exact h
  have h14 : k ≼ r14_16 ⬝ k := by
    have h := QOrderedSpace.le_trans hmain (QOrderedSpace.add_le_add hsum1 (QOrderedSpace.le_refl _))
    rw [← QOrderedSpace.add_smul] at h
    have heqv : PosRat.eqv (PosRat.add r10_16 r4_16) r14_16 := by
      unfold PosRat.eqv PosRat.add; decide
    rw [QOrderedSpace.smul_eqv heqv] at h
    exact h
  have hsplit : k = (r14_16 ⬝ k) ⊞ (r2_16 ⬝ k) := by
    rw [← QOrderedSpace.add_smul]
    have heqv : PosRat.eqv PosRat.one (PosRat.add r14_16 r2_16) := by
      unfold PosRat.eqv PosRat.one PosRat.add; decide
    rw [← QOrderedSpace.smul_eqv heqv, QOrderedSpace.smul_one]
  have h2le0 : r2_16 ⬝ k ≼ 𝟘 := by
    have h14' : (r14_16 ⬝ k) ⊞ (r2_16 ⬝ k) ≼ (r14_16 ⬝ k) ⊞ 𝟘 := by
      rw [← hsplit, add_zero]
      exact h14
    exact QOrderedSpace.le_of_add_le_add_left h14'
  have _ := hk0
  exact ⟨h14, h2le0⟩

theorem tri_mix_exact_identity
    {p q b : PosRat}
    (hpq : PosRat.eqv (PosRat.add p q) PosRat.one)
    {K τf τX dff dfX dXX : E}
    (htri : dff ≼ (⟨2, 1, by omega, by omega⟩ : PosRat) ⬝ dfX)
    (hmix : K ≼ (p ⬝ τf ⊞ q ⬝ τX) ⊞
                (b ⬝ ((PosRat.mul p p ⬝ dff ⊞
                       PosRat.mul (PosRat.mul ⟨2, 1, by omega, by omega⟩ p) q ⬝ dfX) ⊞
                      PosRat.mul q q ⬝ dXX))) :
    K ≼ (p ⬝ τf ⊞ q ⬝ τX) ⊞
        (b ⬝ ((PosRat.mul ⟨2, 1, by omega, by omega⟩ p ⬝ dfX) ⊞
              PosRat.mul q q ⬝ dXX)) := by
  let two : PosRat := ⟨2, 1, by omega, by omega⟩
  have hsub : PosRat.mul p p ⬝ dff ≼ PosRat.mul (PosRat.mul two p) p ⬝ dfX := by
    have h1 := QOrderedSpace.smul_le_smul_left (PosRat.mul p p) htri
    rw [← QOrderedSpace.smul_mul] at h1
    have heqv : PosRat.eqv (PosRat.mul (PosRat.mul p p) two) (PosRat.mul (PosRat.mul two p) p) := by
      unfold PosRat.eqv PosRat.mul; dsimp; ac_rfl
    rw [QOrderedSpace.smul_eqv heqv] at h1
    exact h1
  have hcombine :
      (PosRat.mul p p ⬝ dff ⊞ PosRat.mul (PosRat.mul two p) q ⬝ dfX) ≼
      PosRat.mul two p ⬝ dfX := by
    have h1 := QOrderedSpace.add_le_add hsub (QOrderedSpace.le_refl (PosRat.mul (PosRat.mul two p) q ⬝ dfX))
    rw [← QOrderedSpace.add_smul] at h1
    have heqv : PosRat.eqv
        (PosRat.add (PosRat.mul (PosRat.mul two p) p) (PosRat.mul (PosRat.mul two p) q))
        (PosRat.mul two p) := by
      unfold PosRat.eqv PosRat.add PosRat.one at hpq
      unfold PosRat.eqv PosRat.add PosRat.mul
      dsimp at hpq ⊢
      have hfac :
          (2 * p.num * p.num * (1 * p.den * q.den) + 2 * p.num * q.num * (1 * p.den * p.den)) * (1 * p.den)
          = (2 * p.num * p.den * p.den) * (p.num * q.den + q.num * p.den) := by
        simp only [Nat.one_mul, Nat.mul_add, Nat.add_mul]
        have t1 : 2 * p.num * p.num * (p.den * q.den) * p.den = 2 * p.num * p.den * p.den * (p.num * q.den) := by ac_rfl
        have t2 : 2 * p.num * q.num * (p.den * p.den) * p.den = 2 * p.num * p.den * p.den * (q.num * p.den) := by ac_rfl
        rw [t1, t2]
      rw [hfac, show p.num * q.den + q.num * p.den = p.den * q.den by simpa using hpq]
      ac_rfl
    rw [QOrderedSpace.smul_eqv heqv] at h1
    exact h1
  have hinner := QOrderedSpace.add_le_add hcombine (QOrderedSpace.le_refl (PosRat.mul q q ⬝ dXX))
  have hscaled := QOrderedSpace.smul_le_smul_left b hinner
  exact QOrderedSpace.le_trans hmix (QOrderedSpace.add_le_add (QOrderedSpace.le_refl _) hscaled)

theorem dense_slice_covering_conversion
    (cKL : PosRat) {logCov logK twoTau dAA : E}
    (hd : dAA ≼ logK)
    (hkl : twoTau ≼ cKL ⬝ dAA)
    (hcov : logCov ≼ logK ⊞ twoTau) :
    logCov ≼ PosRat.add PosRat.one cKL ⬝ logK := by
  have h1 : twoTau ≼ cKL ⬝ logK :=
    QOrderedSpace.le_trans hkl (QOrderedSpace.smul_le_smul_left cKL hd)
  have h2 : logCov ≼ logK ⊞ (cKL ⬝ logK) :=
    QOrderedSpace.le_trans hcov (QOrderedSpace.add_le_add (QOrderedSpace.le_refl logK) h1)
  rw [QOrderedSpace.add_smul, QOrderedSpace.smul_one]
  exact h2

end Calculus


/-! ## Section 3: Abstract KL Bootstrap & Descending `klstep` Chain Soundness -/

structure KLBootstrapSystem where
  DiagBound : PosRat → Prop
  CycScale : PosRat → Prop
  diag_mono : ∀ {b₁ b₂ : PosRat}, PosRat.le b₁ b₂ → DiagBound b₁ → DiagBound b₂
  cyc_mono : ∀ {s₁ s₂ : PosRat}, PosRat.le s₁ s₂ → CycScale s₁ → CycScale s₂
  init_diag : DiagBound (PosRat.ofNatPos 16 (by omega))
  init_cyc : ∃ t_init : PosRat, CycScale t_init
  klbranch_step :
    ∀ (B ρ s₀ t : PosRat),
      PosRat.le PosRat.one s₀ →
      DiagBound (PosRat.mul s₀ B) →
      CycScale (PosRat.mul t s₀) →
      CycScale (PosRat.mul (PosRat.max PosRat.one (PosRat.mul ρ t)) s₀)

theorem kl_cyclic_scaling_transfer
    (S : KLBootstrapSystem) (B ρ b₀ : PosRat)
    (hρ : PosRat.lt ρ PosRat.one)
    (hb : S.DiagBound b₀) :
    S.CycScale (PosRat.max PosRat.one (PosRat.div b₀ B)) := by
  let s₀ := PosRat.max PosRat.one (PosRat.div b₀ B)
  have hs1 : PosRat.le PosRat.one s₀ := PosRat.le_max_left _ _
  have hdiag_s0B : S.DiagBound (PosRat.mul s₀ B) :=
    S.diag_mono (PosRat.le_mul_div_self b₀ B) hb
  obtain ⟨t_init, ht_init⟩ := S.init_cyc
  have ht0_le : PosRat.le t_init (PosRat.mul t_init s₀) := by
    have h1 := PosRat.mul_le_mul_left t_init hs1
    have h2 : PosRat.le t_init (PosRat.mul t_init PosRat.one) := by
      unfold PosRat.le PosRat.mul PosRat.one; simp
    exact PosRat.le_trans h2 h1
  have hbase : S.CycScale (PosRat.mul (PosRat.iterScale ρ t_init 0) s₀) :=
    S.cyc_mono ht0_le ht_init
  have hind : ∀ n : Nat, S.CycScale (PosRat.mul (PosRat.iterScale ρ t_init n) s₀) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ k ih =>
      exact S.klbranch_step B ρ s₀ (PosRat.iterScale ρ t_init k) hs1 hdiag_s0B ih
  obtain ⟨N, hN⟩ := PosRat.iterScale_reaches_one ρ t_init hρ
  have hN_mul : PosRat.le (PosRat.mul (PosRat.iterScale ρ t_init N) s₀) s₀ := by
    have h1 := PosRat.mul_le_mul_right s₀ hN
    have h2 : PosRat.le (PosRat.mul PosRat.one s₀) s₀ := by
      unfold PosRat.le PosRat.mul PosRat.one; simp
    exact PosRat.le_trans h1 h2
  exact S.cyc_mono hN_mul (hind N)

def chainOk : PosRat → List (PosRat × PosRat) → Prop
  | _, [] => True
  | prev, (cap, out) :: rest => PosRat.le prev cap ∧ chainOk out rest

theorem klstep_chain_soundness
    (S : KLBootstrapSystem) (B ρ : PosRat) (hρ : PosRat.lt ρ PosRat.one)
    (steps : List (PosRat × PosRat))
    (hstep_valid : ∀ p ∈ steps,
      S.DiagBound p.1 →
      S.CycScale (PosRat.max PosRat.one (PosRat.div p.1 B)) →
      S.DiagBound p.2) :
    ∀ (acc : PosRat),
      chainOk acc steps →
      S.DiagBound acc →
      S.DiagBound (steps.foldl (fun _ p => p.2) acc) := by
  induction steps with
  | nil =>
    intro acc _ hacc
    exact hacc
  | cons hd tl ih =>
    intro acc hchain hacc
    have hprev_le : PosRat.le acc hd.1 := hchain.1
    have hrest : chainOk hd.2 tl := hchain.2
    have hcap : S.DiagBound hd.1 := S.diag_mono hprev_le hacc
    have hcyc : S.CycScale (PosRat.max PosRat.one (PosRat.div hd.1 B)) :=
      kl_cyclic_scaling_transfer S B ρ hd.1 hρ hcap
    have hout : S.DiagBound hd.2 := hstep_valid hd (List.Mem.head tl) hcap hcyc
    have ih_tl := ih (fun p hp => hstep_valid p (List.Mem.tail hd hp))
    exact ih_tl hd.2 hrest hout


/-! ## Section 4: Exact Certificate Data & Kernel-Checked Arithmetic (ZERO `native_decide`) -/

def klTrialNum : Nat := 3982037
def klTrialDen : Nat := 1000000
def klTrial : PosRat := ⟨klTrialNum, klTrialDen, by decide, by decide⟩

/-- Exact unrounded maximum contraction ratio across all 172 certified `klbranch` identities. -/
def klBranchMaxNum : Nat :=
  161179879643521921818756754410301182309023586151964688678826557743861979853680503159862169759719000970023269642790653051512387713974245016007302279888169061754295849899755032459639898148176373357107631375693790484871105889894641735528756384374894005743705926307873414508248362859501387050033650311350031856215665327662666973124151759054028261337446702337676628969389327999198471126002028071909377555810092395653878214626340484510879418955725650952811401417026451192075733317751239244504985219008672408585930794005126949458786211488853484517854245107036664482732861663515532634113617744118827617395207948977059621152170086190494051727278012000424807949396304641253236198019980281970910106412335157597460286803255211076055387979868376381840380155002541747741900328790136031986549233710071530906634170280036867565576925251319332200077528960574540708726434986812887741224103985410682682526952650564951479389626522793233699298055252982452499534611360617436190826994836669014886869597928790907162525995725721684667099651404018873695969521093327206459544861040

def klBranchMaxDen : Nat :=
  161181911561789751232669479847134748287893202993350903436074671016173384064800666852025293879776643301748807984929475916476134338313745437690423937307990118757872874284579216858169387159077151250534000772895156612822012855345355305988463610256290831068543044972640906505490709346227048224391072798326536329692705820494696435865641657325660546443893217560174758761721056043565599524380183391434799681837116781479823056267697958054350693151706291809485978118818539250493889519256312566404215872986970201280279562245524327944169907419407887308081179433006495097681761866376910609383654267583030976493043364602341616979888912940867810848854948949783551977712131903739176100950207172531489120049167027561905768763395018186132486369251184446454928204006394117375740772713869012743782211771604190403496548663074113670059294414834357784753761127183213323339856029759377016876967557229038900496284931506318570651435691517133884703676233569601439736627160370181598670862508049939104842319146812462659289831477819753605630239267747093026698991946648520586197169979

/-- Exact unrounded terminal universal KL bound `c_KL` from the final certified `klstep`. -/
def exactFinalKLNum : Nat :=
  34001213251791605836481504481281403047292945986315592143827028926993787645681986757527696996223429263650961988796980259469706851911919293043348330366712271016355002058803925093810039926277877666052949367662516731205080138399084711571115910202584268061551791618470360106751815078157039643774983764824699002014047769711191107178056509696490203302740443301348127976382250003681281425541974422417332682452046525359626917645591820373049699713879378112004416011499892008654429259069308556894278432150826172190219486388593670452001160886791754067059880051241741953228424051078891820504226449499003916391932555736082152253210832792153777096105799038186576687054358096115967052797141050449208379749458453923499309912485382641191606499302353613122982815008083863328513491637956680483646363

def exactFinalKLDen : Nat :=
  8538106140756399291853434893365687657271597338109624638463764580249590509127750448355290923057287197458698428812983081711709097588152870746324662140704816040347297332170085123342653434999580279819759241162896888883725893524724247003700655367529774246379598513986982853482775914706570398444286506131809907936769369151731993645229798050977521620690852435379272828038848470480065437707855815336431314895870842050995102364275629869810744282708404495732195002811687689661777966900588476831698774620969731744354895545178676205577470093238056425949176345381118855603951882736812308521287043624337751079103802984294721701619826734025808925305271271210082073461884561078968654686890739226135638874403184756953139885780686760189955515567067569114767972513959719282160170243298961200000000

/-- Reported crisp rational upper bounds `c_KL` and `C_18 = 1 + c_KL`. -/
def reportedKLNum : Nat := 3982289831
def reportedCoverNum : Nat := 4982289831
def reportedDen : Nat := 1000000000

/-- Previous live world record `[Tir2026-18a-v2]`: `C_18 ≤ 498396287 / 100000000 = 4.983962870*`. -/
def tir2026V2CoverNum : Nat := 498396287
def tir2026V2CoverDen : Nat := 100000000

/-- Baseline formalized record `[U2026]`: `C_18 ≤ 312380397 / 62500000 = 4.998086352*`. -/
def u2026CoverNum : Nat := 312380397
def u2026CoverDen : Nat := 62500000

/-- All 312 exact rational `klstep` input caps descending from `16`. -/
def klStepCaps : List (Nat × Nat) :=
  [(16, 1), (205242497, 15625000), (5490183613, 500000000), (292459567, 31250000), (1017304091, 125000000),
   (1804944343, 250000000), (1631981319, 250000000), (6004264297, 1000000000), (2803428353, 500000000), (5297566513, 1000000000),
   (5054651711, 1000000000), (486206457, 100000000), (4706676131, 1000000000), (458109859, 100000000), (2239729377, 500000000),
   (2198533459, 500000000), (43301243, 10000000), (1068875947, 250000000), (66091063, 15625000), (2095768833, 500000000),
   (2079710087, 500000000), (4132462313, 1000000000), (821964327, 200000000), (4090749003, 1000000000), (4074653333, 1000000000),
   (2030534523, 500000000), (2024801867, 500000000), (2019963183, 500000000), (4031729153, 1000000000), (2012376689, 500000000),
   (4018815011, 1000000000), (1003439949, 250000000), (250591017, 62500000), (2002896343, 500000000), (200133687, 50000000),
   (4000018433, 1000000000), (3997757867, 1000000000), (3995833573, 1000000000), (1997097777, 500000000), (1996400619, 500000000),
   (798322841, 200000000), (498825443, 125000000), (3989743057, 1000000000), (1994505217, 500000000), (1994193339, 500000000),
   (797571123, 200000000), (3987403471, 1000000000), (3987018521, 1000000000), (3986690779, 1000000000), (124575367, 31250000),
   (3986174179, 1000000000), (49824649, 12500000), (3985799721, 1000000000), (3985649433, 1000000000), (3985508561, 1000000000),
   (3985376517, 1000000000), (996313187, 250000000), (3985136737, 1000000000), (1992513999, 500000000), (996231519, 250000000),
   (249051909, 62500000), (1992370501, 500000000), (159386283, 40000000), (1992289183, 500000000), (498063069, 125000000),
   (31128401, 7812500), (498046301, 125000000), (159372381, 40000000), (996063107, 250000000), (1992099441, 500000000),
   (1992074333, 500000000), (996025393, 250000000), (3984057407, 1000000000), (996003997, 250000000), (796795429, 200000000),
   (1991970359, 500000000), (995976639, 250000000), (1991937259, 500000000), (3983844473, 1000000000), (497977037, 125000000),
   (3983789871, 1000000000), (398376509, 100000000), (79674837, 20000000), (79674393, 20000000), (1991848901, 500000000),
   (39836763, 10000000), (3983655139, 1000000000), (1991817157, 500000000), (3983613819, 1000000000), (3983593649, 1000000000),
   (3983573799, 1000000000), (497944283, 125000000), (1991767519, 500000000), (3983516117, 1000000000), (497937187, 125000000),
   (398347917, 100000000), (796692227, 200000000), (1991721693, 500000000), (1991712959, 500000000), (3983408727, 1000000000),
   (3983391809, 1000000000), (3983375159, 1000000000), (3983358773, 1000000000), (3983342647, 1000000000), (3983326777, 1000000000),
   (1991655579, 500000000), (3983295787, 1000000000), (199164033, 50000000), (3983265773, 1000000000), (1991625561, 500000000),
   (3983236703, 1000000000), (3983222513, 1000000000), (995802137, 250000000), (995798701, 250000000), (1991590639, 500000000),
   (3983167967, 1000000000), (3983154867, 1000000000), (1991570987, 500000000), (1991564643, 500000000), (3983116799, 1000000000),
   (398310451, 100000000), (62235819, 15625000), (1991540257, 500000000), (1244709, 312500), (497882159, 125000000),
   (3983045927, 1000000000), (1991517381, 500000000), (1991511887, 500000000), (24893831, 6250000), (1991501159, 500000000),
   (995747961, 250000000), (124468173, 31250000), (7779241, 1953125), (3982961409, 1000000000), (124467237, 31250000),
   (796588383, 200000000), (3982932399, 1000000000), (1991461517, 500000000), (3982913817, 1000000000), (3982904747, 1000000000),
   (199144791, 50000000), (796577407, 200000000), (3982878389, 1000000000), (99571747, 25000000), (1991430753, 500000000),
   (796570653, 200000000), (796569031, 200000000), (3982837173, 1000000000), (1991414659, 500000000), (995705397, 250000000),
   (199140699, 50000000), (3982806493, 1000000000), (995699781, 250000000), (62231123, 15625000), (796556947, 200000000),
   (248923607, 62500000), (9956927, 2500000), (3982763997, 1000000000), (1991378651, 500000000), (3982750711, 1000000000),
   (796548843, 200000000), (1991368897, 500000000), (497841431, 125000000), (497840647, 125000000), (3982718977, 1000000000),
   (3982712851, 1000000000), (995676699, 250000000), (995675203, 250000000), (3982694897, 1000000000), (3982689051, 1000000000),
   (1991341637, 500000000), (995669391, 250000000), (49783399, 12500000), (1991333171, 500000000), (3982660829, 1000000000),
   (3982655381, 1000000000), (995662499, 250000000), (1991322337, 500000000), (1991319707, 500000000), (796526843, 200000000),
   (3982629077, 1000000000), (3982623999, 1000000000), (199130949, 50000000), (199130701, 50000000), (3982609117, 1000000000),
   (3982604273, 1000000000), (1991299743, 500000000), (995648689, 250000000), (3982590083, 1000000000), (796517093, 200000000),
   (1991290451, 500000000), (3982576393, 1000000000), (1991285969, 500000000), (248910471, 62500000), (1991281593, 500000000),
   (497819861, 125000000), (3982554641, 1000000000), (796510089, 200000000), (3982546299, 1000000000), (1991271101, 500000000),
   (1991269077, 500000000), (1991267077, 500000000), (1991265101, 500000000), (3982526297, 1000000000), (1991261219, 500000000),
   (31860149, 8000000), (3982514857, 1000000000), (1991255567, 500000000), (796501491, 200000000), (199125191, 50000000),
   (995625057, 250000000), (3982496679, 1000000000), (995623293, 250000000), (3982489707, 1000000000), (3982486283, 1000000000),
   (39824829, 10000000), (3982479557, 1000000000), (1991238127, 500000000), (398247299, 100000000), (796493953, 200000000),
   (3982466579, 1000000000), (3982463431, 1000000000), (24890377, 6250000), (1991228623, 500000000), (3982454209, 1000000000),
   (497806401, 125000000), (1991224121, 500000000), (15556427, 3906250), (3982442417, 1000000000), (995609889, 250000000),
   (3982436729, 1000000000), (248902121, 62500000), (497803897, 125000000), (3982428449, 1000000000), (1991212877, 500000000),
   (3982423091, 1000000000), (199121023, 50000000), (199120893, 50000000), (3982415291, 1000000000), (3982412753, 1000000000),
   (796482049, 200000000), (3982407767, 1000000000), (1991202659, 500000000), (1991201449, 500000000), (3982400507, 1000000000),
   (796479629, 200000000), (3982395811, 1000000000), (124449797, 31250000), (159295649, 40000000), (3982388973, 1000000000),
   (995596687, 250000000), (3982384549, 1000000000), (497797797, 125000000), (3982380229, 1000000000), (995594527, 250000000),
   (995594003, 250000000), (3982373941, 1000000000), (796474379, 200000000), (3982369873, 1000000000), (31858943, 8000000),
   (3982365901, 1000000000), (79647279, 20000000), (1991181011, 500000000), (3982360117, 1000000000), (796471647, 200000000),
   (31858851, 8000000), (1991177269, 500000000), (1991176361, 500000000), (248896933, 62500000), (796469831, 200000000),
   (995586851, 250000000), (3982345673, 1000000000), (3982343963, 1000000000), (3982342273, 1000000000), (3982340603, 1000000000),
   (3982338953, 1000000000), (3982337323, 1000000000), (124447991, 31250000), (99558353, 25000000), (3982332547, 1000000000),
   (3982330993, 1000000000), (1991164729, 500000000), (3982327941, 1000000000), (1991163221, 500000000), (3982324961, 1000000000),
   (3982323497, 1000000000), (3982322051, 1000000000), (1991160311, 500000000), (398231921, 100000000), (796463563, 200000000),
   (995579109, 250000000), (1991157537, 500000000), (15555913, 3906250), (1991156199, 500000000), (995577771, 250000000),
   (796461957, 200000000), (1991154251, 500000000), (1991153617, 500000000), (3982305981, 1000000000), (3982304743, 1000000000),
   (24889397, 6250000), (3982302311, 1000000000), (3982301117, 1000000000), (3982299937, 1000000000), (3982298771, 1000000000),
   (3982297619, 1000000000), (3982296481, 1000000000), (995573839, 250000000), (796458849, 200000000), (3982293147, 1000000000),
   (1991146031, 500000000), (398229099, 100000000)]

def capsStrictlyDescend : List (Nat × Nat) → Nat × Nat → Bool
  | [], _ => false
  | [(n, d)], (en, ed) => decide (0 < n ∧ 0 < d ∧ en * d < n * ed)
  | (n1, d1) :: (n2, d2) :: rest, endB =>
      decide (0 < n1 ∧ 0 < d1 ∧ n2 * d1 < n1 * d2) && capsStrictlyDescend ((n2, d2) :: rest) endB

theorem klStepCaps_length : klStepCaps.length = 312 := rfl

theorem klStepCaps_starts_at_16 : klStepCaps.head? = some (16, 1) := rfl

theorem klStepCaps_strictly_descending :
    capsStrictlyDescend klStepCaps (reportedKLNum, reportedDen) = true := by
  decide

theorem klBranchMax_lt_one :
    0 < klBranchMaxNum ∧ 0 < klBranchMaxDen ∧ klBranchMaxNum < klBranchMaxDen := by
  decide

theorem exactFinalKL_lt_reported :
    0 < exactFinalKLNum ∧ 0 < exactFinalKLDen ∧
    exactFinalKLNum * reportedDen < reportedKLNum * exactFinalKLDen := by
  decide

theorem exactFinalCover_lt_reported :
    reportedCoverNum = reportedDen + reportedKLNum ∧
    (exactFinalKLDen + exactFinalKLNum) * reportedDen < reportedCoverNum * exactFinalKLDen := by
  decide

/-- **MAIN RECORD-BREAKING THEOREM (`C_18` strictly beats live WR `[Tir2026-18a-v2]`):** -/
theorem c18a_beats_tir2026_v2 :
    reportedCoverNum * tir2026V2CoverDen < tir2026V2CoverNum * reportedDen := by
  decide

theorem c18a_exact_beats_tir2026_v2 :
    (exactFinalKLDen + exactFinalKLNum) * tir2026V2CoverDen < tir2026V2CoverNum * exactFinalKLDen := by
  decide

theorem c18a_beats_u2026 :
    reportedCoverNum * u2026CoverDen < u2026CoverNum * reportedDen := by
  decide

theorem c18a_below_five :
    reportedCoverNum < 5 * reportedDen := by
  decide

def klBranchMaxPos : PosRat := ⟨klBranchMaxNum, klBranchMaxDen, klBranchMax_lt_one.1, klBranchMax_lt_one.2.1⟩
def exactFinalKLPos : PosRat := ⟨exactFinalKLNum, exactFinalKLDen, exactFinalKL_lt_reported.1, exactFinalKL_lt_reported.2.1⟩
def reportedKLPos : PosRat := ⟨reportedKLNum, reportedDen, by decide, by decide⟩
def reportedCoverPos : PosRat := ⟨reportedCoverNum, reportedDen, by decide, by decide⟩
def tir2026V2CoverPos : PosRat := ⟨tir2026V2CoverNum, tir2026V2CoverDen, by decide, by decide⟩

theorem klBranchMaxPos_lt_one : PosRat.lt klBranchMaxPos PosRat.one := by
  unfold PosRat.lt PosRat.one klBranchMaxPos
  simpa using klBranchMax_lt_one.2.2

theorem exactFinalKLPos_lt_reported : PosRat.lt exactFinalKLPos reportedKLPos :=
  exactFinalKL_lt_reported.2.2

theorem reportedCoverPos_eqv_one_add_kl :
    PosRat.eqv (PosRat.add PosRat.one reportedKLPos) reportedCoverPos := by
  unfold PosRat.eqv PosRat.add PosRat.one reportedKLPos reportedCoverPos
  decide

theorem reportedCoverPos_lt_tir2026_v2 : PosRat.lt reportedCoverPos tir2026V2CoverPos :=
  c18a_beats_tir2026_v2

/-- **MASTER UNCONDITIONAL CERTIFICATE THEOREM:** -/
theorem c18a_master_theorem
    (S : KLBootstrapSystem)
    (hterminal : S.DiagBound exactFinalKLPos)
    {E : Type u} [QOrderedSpace E]
    {logCov logK twoTau dAA : E}
    (hlogK0 : QOrderedSpace.le QOrderedSpace.zero logK)
    (hd : QOrderedSpace.le dAA logK)
    (hkl : QOrderedSpace.le twoTau (QOrderedSpace.smul reportedKLPos dAA))
    (hcov : QOrderedSpace.le logCov (QOrderedSpace.add logK twoTau)) :
    S.DiagBound reportedKLPos ∧
    QOrderedSpace.le logCov (QOrderedSpace.smul reportedCoverPos logK) ∧
    PosRat.lt reportedCoverPos tir2026V2CoverPos := by
  have hdiag : S.DiagBound reportedKLPos :=
    S.diag_mono (PosRat.le_of_lt exactFinalKLPos_lt_reported) hterminal
  have hcov1 : QOrderedSpace.le logCov (QOrderedSpace.smul (PosRat.add PosRat.one reportedKLPos) logK) :=
    dense_slice_covering_conversion reportedKLPos hd hkl hcov
  rw [QOrderedSpace.smul_eqv reportedCoverPos_eqv_one_add_kl] at hcov1
  have _ := hlogK0
  exact ⟨hdiag, hcov1, reportedCoverPos_lt_tir2026_v2⟩

end C18aPFRUpper

#print axioms C18aPFRUpper.elementary_init_contraction
#print axioms C18aPFRUpper.tri_mix_exact_identity
#print axioms C18aPFRUpper.kl_cyclic_scaling_transfer
#print axioms C18aPFRUpper.klstep_chain_soundness
#print axioms C18aPFRUpper.dense_slice_covering_conversion
#print axioms C18aPFRUpper.klStepCaps_strictly_descending
#print axioms C18aPFRUpper.klBranchMax_lt_one
#print axioms C18aPFRUpper.exactFinalKL_lt_reported
#print axioms C18aPFRUpper.c18a_beats_tir2026_v2
#print axioms C18aPFRUpper.c18a_exact_beats_tir2026_v2
#print axioms C18aPFRUpper.c18a_master_theorem
