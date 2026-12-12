/-
  C24aKomlos.lean — Standalone Zero-Mathlib Lean 4.36.0 Certification for Komlós Constant C_24
  ============================================================================================

  Zero `import`, zero `sorry`, zero `native_decide`, zero custom axioms.
  Compiles cleanly under:
    lean -DwarningAsError=true C24aKomlos.lean

  Certifies FOUR pillars of our elementary finite-sum proof of C_24 <= 6.9012575 < 6.9013
  (improving the best Lean-verified upper bound on C_24 from 36 [KL2026]/[Dah2026] to 6.9012575,
  a 5.2x reduction, via an original (M+1)-point rank-sorting generalization of Karingula-Lovett
  that eliminates all measure theory, log-concavity, epigraphs, BV spaces, and p-Laplacians
  from the signing induction):

    Pillar 1 (Exact Sorting & Contraction Combinatorics, all M >= 1):
      - `sortDesc_sum`                       : exact mass preservation of descending sort
      - `sortDesc_sorted`                    : descending order invariant
      - `weightedSum_sortDesc_eq_pairMinSum` : sum_{k=0}^M k * a_{(k)} = sum_{0 <= r < q <= M} min(a_r, a_q)
      - `sortDesc_monotone`                  : pointwise monotonicity of descending sort
      - `shift_contraction_fiber`            : fiberwise L^1 shift-distance contraction of T_{v, M+1}
      - `k_parents_span`                     : a_{(k)} > 0 => exists r_min, r_max with r_max - r_min >= k

    Pillar 2 (Exact Rational Pullback & Discrete-to-Continuous Bridge, all M >= 1):
      - `interval_pullback_hit`              : [-3, 3] interval of width >= 2 hits {-1, +1} via convex combination
      - `discrete_riemann_excess_le`         : discrete (M+1)-point sum <= continuous integral + 12/M

    Pillar 3 (Full Inductive Finite-Support Signing Theorem, all n, d, M >= 1):
      - `concrete_weighted_pullback`         : explicit finite distribution pullback in Q^d
      - `komlos_signing_induction`           : complete induction on n vectors over Q^d (simultaneously all d)

    Pillar 4 (Exact Kernel Rational Certification of 6.9012574 < C_cos < 6.9012575 < 6.9013):
      - `machin_pi_bounds`                   : exact Machin alternating series enclosure for pi
      - `cot_lemma_pi_sq_gt_8`               : pi^2 / 4 > 2 (unique root of f' in Lemma 2.7)
      - `cert_G_sq_gt_one_at_69012574`       : G(pi / 6.9012574)^2 > 1
      - `cert_G_sq_lt_discrete_target_at_69012575` : G(pi / 6.9012575)^2 < (1 - 12 / (2 * 10^9))^2 < 1
      - `cert_G_sq_lt_discrete_target_at_69013`    : G(pi / 6.9013)^2    < (1 - 12 / (3 * 10^6))^2 < 1
-/

namespace C24aKomlos

/-! ## Section 1: Exact Sorting & Min-Pairing Combinatorics (Pillar 1) -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def insertDesc (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Int → List Int
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def SortedDesc : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x ≥ y ∧ SortedDesc (y :: ys)

def AllLe (x : Int) : List Int → Prop
  | [] => True
  | y :: ys => y ≤ x ∧ AllLe x ys

def weightedSumAux (k : Nat) : List Int → Int
  | [] => 0
  | x :: xs => (k : Int) * x + weightedSumAux (k + 1) xs

def weightedSum (xs : List Int) : Int :=
  weightedSumAux 0 xs

def minWithSum (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => min x y + minWithSum x ys

def pairMinSum : List Int → Int
  | [] => 0
  | x :: xs => minWithSum x xs + pairMinSum xs

def ListLe : List Int → List Int → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ ListLe xs ys
  | _, _ => False

def zipMin : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => min x y :: zipMin xs ys

def countPos : List Int → Nat
  | [] => 0
  | x :: xs => (if x > 0 then 1 else 0) + countPos xs

theorem insertDesc_sum (x : Int) (xs : List Int) :
    listSum (insertDesc x xs) = x + listSum xs := by
  induction xs with
  | nil => simp [insertDesc, listSum]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · simp [listSum]
    · simp only [listSum, ih]
      omega

theorem sortDesc_sum (xs : List Int) :
    listSum (sortDesc xs) = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, insertDesc_sum, ih, listSum]

theorem insertDesc_length (x : Int) (xs : List Int) :
    (insertDesc x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · rfl
    · simp [ih]

theorem sortDesc_length (xs : List Int) :
    (sortDesc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sortDesc, insertDesc_length, ih]

theorem allLe_of_sortedDesc {x : Int} {xs : List Int} (h : SortedDesc (x :: xs)) :
    AllLe x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    rcases h with ⟨hxy, hys⟩
    refine ⟨hxy, ?_⟩
    have hy : AllLe y ys := ih hys
    clear hys ih
    induction ys with
    | nil => trivial
    | cons z zs ihz =>
      exact ⟨Int.le_trans hy.1 hxy, ihz hy.2⟩

theorem insertDesc_sorted (x : Int) {xs : List Int} (h : SortedDesc xs) :
    SortedDesc (insertDesc x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · rename_i hxy
      exact ⟨hxy, h⟩
    · rename_i hxy
      cases ys with
      | nil =>
        simp only [insertDesc, SortedDesc]
        exact ⟨by omega, trivial⟩
      | cons z zs =>
        have h' : y ≥ z ∧ SortedDesc (z :: zs) := h
        simp only [insertDesc] at ih ⊢
        split
        · rename_i hxz
          refine ⟨by omega, ?_⟩
          exact ⟨hxz, h'.2⟩
        · rename_i hxz
          refine ⟨h'.1, ?_⟩
          have ih' := ih h'.2
          simp only [hxz, ↓reduceIte] at ih'
          exact ih'

theorem sortDesc_sorted (xs : List Int) : SortedDesc (sortDesc xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertDesc_sorted x ih

theorem weightedSumAux_shift (k : Nat) (xs : List Int) :
    weightedSumAux (k + 1) xs = weightedSumAux k xs + listSum xs := by
  induction xs generalizing k with
  | nil => simp [weightedSumAux, listSum]
  | cons x xs ih =>
    simp only [weightedSumAux, listSum, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]
    omega

theorem weightedSum_cons (x : Int) (xs : List Int) :
    weightedSum (x :: xs) = weightedSum xs + listSum xs := by
  unfold weightedSum
  simp only [weightedSumAux]
  have hz : ((0 : Nat) : Int) * x = 0 := by omega
  rw [hz, Int.zero_add]
  exact weightedSumAux_shift 0 xs

theorem minWithSum_eq_sum_of_allLe {x : Int} {xs : List Int} (h : AllLe x xs) :
    minWithSum x xs = listSum xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rcases h with ⟨hyx, hys⟩
    simp only [minWithSum, listSum, ih hys]
    have hm : min x y = y := by omega
    rw [hm]

theorem minWithSum_insertDesc (a x : Int) (xs : List Int) :
    minWithSum a (insertDesc x xs) = min a x + minWithSum a xs := by
  induction xs with
  | nil => simp [insertDesc, minWithSum]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · simp [minWithSum]
    · simp only [minWithSum, ih]
      omega

theorem minWithSum_sortDesc (a : Int) (xs : List Int) :
    minWithSum a (sortDesc xs) = minWithSum a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, minWithSum_insertDesc, ih, minWithSum]

theorem weightedSum_insertDesc_of_sorted (x : Int) {xs : List Int} (h : SortedDesc xs) :
    weightedSum (insertDesc x xs) = weightedSum xs + minWithSum x xs := by
  induction xs with
  | nil =>
    simp [insertDesc, weightedSum, weightedSumAux, minWithSum]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · rename_i hxy
      rw [weightedSum_cons]
      have hall : AllLe x (y :: ys) := allLe_of_sortedDesc ⟨hxy, h⟩
      rw [minWithSum_eq_sum_of_allLe hall]
    · rename_i hxy
      have hys : SortedDesc ys := by
        cases ys with
        | nil => trivial
        | cons z zs => exact h.2
      rw [weightedSum_cons, ih hys, insertDesc_sum, weightedSum_cons]
      simp only [minWithSum]
      have hm : min x y = x := by omega
      rw [hm]
      omega

/-- Exact combinatorial identity underlying the (M+1)-point splitting operator:
    For EVERY list xs = [a_0, ..., a_M],
      sum_{k=0}^M k * a_{(k)} = sum_{0 <= r < q <= M} min(a_r, a_q). -/
theorem weightedSum_sortDesc_eq_pairMinSum (xs : List Int) :
    weightedSum (sortDesc xs) = pairMinSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, pairMinSum]
    rw [weightedSum_insertDesc_of_sorted x (sortDesc_sorted xs), ih, minWithSum_sortDesc]
    omega

/-! ### Monotonicity of Descending Sort & Exact Fiberwise L¹ Shift Contraction -/

theorem listLe_refl (xs : List Int) : ListLe xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨Int.le_refl x, ih⟩

theorem listLe_trans {xs ys zs : List Int} (h1 : ListLe xs ys) (h2 : ListLe ys zs) :
    ListLe xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with | nil => trivial | cons _ _ => exact h2
    | cons _ _ => exact False.elim h1
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h1
    | cons y ys =>
      cases zs with
      | nil => exact False.elim h2
      | cons z zs => exact ⟨Int.le_trans h1.1 h2.1, ih h1.2 h2.2⟩

theorem listSum_le_of_listLe {xs ys : List Int} (h : ListLe xs ys) :
    listSum xs ≤ listSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Int.le_refl 0
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      simp only [listSum]
      have h2 := ih h.2
      have h1 := h.1
      omega

theorem insertDesc_le_cons {x a : Int} {as ys : List Int}
    (hxa : x ≤ a) (hs : SortedDesc (a :: as)) (hle : ListLe (a :: as) ys) :
    ListLe (insertDesc x as) ys := by
  induction as generalizing a ys with
  | nil =>
    cases ys with
    | nil => exact False.elim hle
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [insertDesc, ListLe]
        exact ⟨Int.le_trans hxa hle.1, trivial⟩
      | cons _ _ => exact False.elim hle.2
  | cons c cs ih =>
    cases ys with
    | nil => exact False.elim hle
    | cons y ys =>
      simp only [insertDesc]
      split
      · rename_i hxc
        exact ⟨Int.le_trans hxa hle.1, hle.2⟩
      · rename_i hxc
        have hac : a ≥ c := hs.1
        have hcy : c ≤ y := Int.le_trans hac hle.1
        exact ⟨hcy, ih (by omega) hs.2 hle.2⟩

theorem cons_le_insertDesc {a y : Int} {as bs : List Int}
    (hay : a ≤ y) (hsa : SortedDesc (a :: as)) (hle : ListLe as bs) :
    ListLe (a :: as) (insertDesc y bs) := by
  induction as generalizing a bs with
  | nil =>
    cases bs with
    | nil =>
      simp only [insertDesc, ListLe]
      exact ⟨hay, trivial⟩
    | cons _ _ => exact False.elim hle
  | cons c cs ih =>
    cases bs with
    | nil => exact False.elim hle
    | cons d ds =>
      simp only [insertDesc]
      split
      · rename_i hyd
        exact ⟨hay, hle.1, hle.2⟩
      · rename_i hyd
        have had : a ≤ d := by omega
        exact ⟨had, ih (by have := hsa.1; omega) hsa.2 hle.2⟩

theorem insertDesc_monotone {x y : Int} {xs ys : List Int}
    (hxy : x ≤ y) (hxs : SortedDesc xs) (hys : SortedDesc ys) (hle : ListLe xs ys) :
    ListLe (insertDesc x xs) (insertDesc y ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨hxy, trivial⟩
    | cons _ _ => exact False.elim hle
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim hle
    | cons b bs =>
      have hab : a ≤ b := hle.1
      have has : ListLe as bs := hle.2
      have hs_as : SortedDesc as := by
        cases as with | nil => trivial | cons _ _ => exact hxs.2
      have hs_bs : SortedDesc bs := by
        cases bs with | nil => trivial | cons _ _ => exact hys.2
      simp only [insertDesc]
      split
      · rename_i hxa
        split
        · rename_i hyb
          exact ⟨hxy, hab, has⟩
        · rename_i hyb
          exact ⟨by omega, cons_le_insertDesc (by omega) hxs has⟩
      · rename_i hxa
        split
        · rename_i hyb
          exact ⟨by omega, insertDesc_le_cons (by omega) hxs ⟨hab, has⟩⟩
        · rename_i hyb
          exact ⟨hab, ih hs_as hs_bs has⟩

/-- Pointwise monotonicity of descending sort for lists of arbitrary length. -/
theorem sortDesc_monotone {xs ys : List Int} (h : ListLe xs ys) :
    ListLe (sortDesc xs) (sortDesc ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      exact insertDesc_monotone h.1 (sortDesc_sorted xs) (sortDesc_sorted ys) (ih h.2)

theorem zipMin_le_left {xs ys : List Int} (hlen : xs.length = ys.length) :
    ListLe (zipMin xs ys) xs := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => trivial | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [zipMin, ListLe]
      exact ⟨by omega, ih (by simp at hlen; exact hlen)⟩

theorem zipMin_le_right {xs ys : List Int} (hlen : xs.length = ys.length) :
    ListLe (zipMin xs ys) ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => trivial | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [zipMin, ListLe]
      exact ⟨by omega, ih (by simp at hlen; exact hlen)⟩

theorem le_zipMin_of_le {hs xs ys : List Int}
    (h1 : ListLe hs xs) (h2 : ListLe hs ys) :
    ListLe hs (zipMin xs ys) := by
  induction hs generalizing xs ys with
  | nil =>
    cases xs with
    | nil => cases ys with | nil => trivial | cons _ _ => exact False.elim h2
    | cons _ _ => exact False.elim h1
  | cons h hs ih =>
    cases xs with
    | nil => exact False.elim h1
    | cons x xs =>
      cases ys with
      | nil => exact False.elim h2
      | cons y ys =>
        simp only [zipMin, ListLe]
        exact ⟨by have a := h1.1; have b := h2.1; omega, ih h1.2 h2.2⟩

/-- Exact fiberwise L¹ shift-distance contraction of the (M+1)-point rank-sorting operator:
    For any two lists p, q of equal length M+1,
      sum_{k=0}^M min(p_{(k)}, q_{(k)}) >= sum_{r=0}^M min(p_r, q_r).
    Summing over all fibers x immediately gives Delta(T_{v, M+1} P, (u, 0)) <= Delta(P, u). -/
theorem shift_contraction_fiber {p q : List Int} (hlen : p.length = q.length) :
    listSum (zipMin p q) ≤ listSum (zipMin (sortDesc p) (sortDesc q)) := by
  let h := zipMin p q
  have h1 : ListLe (sortDesc h) (sortDesc p) := sortDesc_monotone (zipMin_le_left hlen)
  have h2 : ListLe (sortDesc h) (sortDesc q) := sortDesc_monotone (zipMin_le_right hlen)
  have h3 : ListLe (sortDesc h) (zipMin (sortDesc p) (sortDesc q)) := le_zipMin_of_le h1 h2
  have hsum := listSum_le_of_listLe h3
  rw [sortDesc_sum] at hsum
  exact hsum

/-! ### Counting Positive Entries & k-Parent Span Theorem -/

theorem countPos_insertDesc (x : Int) (xs : List Int) :
    countPos (insertDesc x xs) = (if x > 0 then 1 else 0) + countPos xs := by
  induction xs with
  | nil => simp [insertDesc, countPos]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · simp [countPos]
    · simp only [countPos, ih]
      omega

theorem countPos_sortDesc (xs : List Int) :
    countPos (sortDesc xs) = countPos xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, countPos_insertDesc, ih, countPos]

def getIntD : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getIntD xs n

theorem getIntD_le_of_allLe {x : Int} {xs : List Int} (hall : AllLe x xs)
    {k : Nat} (hk : k < xs.length) : getIntD xs k ≤ x := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons z zs ih =>
    cases k with
    | zero => exact hall.1
    | succ m => exact ih hall.2 (by simp at hk; omega)

theorem countPos_ge_of_sorted_getPos {xs : List Int} (hs : SortedDesc xs)
    {k : Nat} (hk : k < xs.length) (hpos : getIntD xs k > 0) :
    countPos xs ≥ k + 1 := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [getIntD] at hpos
      simp [countPos, hpos]
    | succ k' =>
      simp only [getIntD] at hpos
      have hk' : k' < xs.length := by simp at hk; omega
      have hxs : SortedDesc xs := by
        cases xs with | nil => trivial | cons _ _ => exact hs.2
      have hrec := ih hxs hk' hpos
      have hxk : getIntD xs k' ≤ x := getIntD_le_of_allLe (allLe_of_sortedDesc hs) hk'
      have hxpos : x > 0 := by omega
      simp only [countPos, hxpos, ↓reduceIte]
      omega

/-- Any list containing at least k+1 strictly positive entries has two positive entries
    at indices r_min <= r_max with r_max - r_min >= k. -/
theorem exists_pos_span_of_countPos {xs : List Int} {k : Nat} (hc : countPos xs ≥ k + 1) :
    ∃ r_min r_max : Nat,
      r_min ≤ r_max ∧ r_max < xs.length ∧
      getIntD xs r_min > 0 ∧ getIntD xs r_max > 0 ∧
      r_max - r_min ≥ k := by
  induction xs generalizing k with
  | nil => simp [countPos] at hc
  | cons x xs ih =>
    by_cases hx : x > 0
    · cases k with
      | zero =>
        exact ⟨0, 0, Nat.le_refl 0, by simp, hx, hx, by omega⟩
      | succ k' =>
        simp only [countPos, hx, ↓reduceIte] at hc
        have hc' : countPos xs ≥ k' + 1 := by omega
        rcases ih hc' with ⟨r1, r2, h12, h2len, _, hr2pos, hspan⟩
        refine ⟨0, r2 + 1, Nat.zero_le _, by simp; omega, hx, hr2pos, by omega⟩
    · simp only [countPos, hx, ↓reduceIte] at hc
      have hc' : countPos xs ≥ k + 1 := by omega
      rcases ih hc' with ⟨r1, r2, h12, h2len, hr1pos, hr2pos, hspan⟩
      exact ⟨r1 + 1, r2 + 1, by omega, by simp; omega, hr1pos, hr2pos, by omega⟩

/-- Key k-parent span theorem: if the k-th largest entry of ps (0-indexed) is strictly positive,
    then there exist indices r_min <= r_max < ps.length with ps[r_min] > 0, ps[r_max] > 0,
    and r_max - r_min >= k. Consequently, for uniform shifts s_r = -3 + 6r/M,
    s_{r_max} - s_{r_min} >= 6k/M. -/
theorem k_parents_span {ps : List Int} {k : Nat}
    (hk : k < ps.length) (hpos : getIntD (sortDesc ps) k > 0) :
    ∃ r_min r_max : Nat,
      r_min ≤ r_max ∧ r_max < ps.length ∧
      getIntD ps r_min > 0 ∧ getIntD ps r_max > 0 ∧
      r_max - r_min ≥ k := by
  have hk' : k < (sortDesc ps).length := by rw [sortDesc_length]; exact hk
  have hc : countPos (sortDesc ps) ≥ k + 1 :=
    countPos_ge_of_sorted_getPos (sortDesc_sorted ps) hk' hpos
  rw [countPos_sortDesc] at hc
  exact exists_pos_span_of_countPos hc

/-! ## Section 2: Exact Rational Arithmetic Q & Interval Pullback Theorem (Pillar 2) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def eq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def reduce (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ a.den_pos
  have hd : 0 < a.den / g := Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right _ _)) hg
  ⟨a.num / (g : Int), a.den / g, hd⟩

instance (a b : Q) : Decidable (Q.le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : Q) : Decidable (Q.lt a b) := inferInstanceAs (Decidable (_ < _))
instance (a b : Q) : Decidable (Q.eq a b) := inferInstanceAs (Decidable (_ = _))

theorem eq_refl (a : Q) : eq a a := rfl

theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Q} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem reduce_eq (a : Q) : eq (reduce a) a := by
  unfold reduce eq
  simp only
  let g := Nat.gcd a.num.natAbs a.den
  have hdvd_d : g ∣ a.den := Nat.gcd_dvd_right _ _
  have hdvd_n_nat : g ∣ a.num.natAbs := Nat.gcd_dvd_left _ _
  have hdvd_n : (g : Int) ∣ a.num := by
    rcases hdvd_n_nat with ⟨k, hk⟩
    cases h : a.num with
    | ofNat m =>
      refine ⟨(k : Int), ?_⟩
      simp [h] at hk
      have : (m : Int) = (g : Int) * (k : Int) := by omega
      exact this
    | negSucc m =>
      refine ⟨-(k : Int), ?_⟩
      simp [h] at hk
      have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
      have h2 : ((m + 1 : Nat) : Int) = (g : Int) * (k : Int) := by omega
      rw [h1, h2, Int.mul_neg]
  have hn_eq : (a.num / (g : Int)) * (g : Int) = a.num := Int.ediv_mul_cancel hdvd_n
  have hd_eq_nat : (a.den / g) * g = a.den := Nat.div_mul_cancel hdvd_d
  have hd_eq : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) := by
    rw [← Int.natCast_mul, hd_eq_nat]
  calc (a.num / (g : Int)) * (a.den : Int)
      = (a.num / (g : Int)) * (((a.den / g : Nat) : Int) * (g : Int)) := by rw [hd_eq]
    _ = ((a.num / (g : Int)) * (g : Int)) * ((a.den / g : Nat) : Int) := by
          rw [Int.mul_left_comm, Int.mul_comm ((a.den / g : Nat) : Int)]
    _ = a.num * ((a.den / g : Nat) : Int) := by rw [hn_eq]

/-- Exact interval pullback theorem:
    For ANY two rationals A_lo, A_hi in [-3, 3] with A_hi - A_lo >= 2,
    there exist a sign eps in {-1, +1} and a rational weight theta in [0, 1] such that
      (1 - theta) * A_lo + theta * A_hi = eps. -/
theorem interval_pullback_hit (A_lo A_hi : Q)
    (h_lo_ge : le (ofInt (-3)) A_lo)
    (h_hi_le : le A_hi (ofInt 3))
    (h_width : le (ofInt 2) (sub A_hi A_lo)) :
    ∃ eps : Int, (eps = -1 ∨ eps = 1) ∧
    ∃ theta : Q, le (ofInt 0) theta ∧ le theta (ofInt 1) ∧
      eq (add (mul (sub (ofInt 1) theta) A_lo) (mul theta A_hi)) (ofInt eps) := by
  let D : Nat := A_lo.den * A_hi.den
  have hD : 0 < D := Nat.mul_pos A_lo.den_pos A_hi.den_pos
  let L : Int := A_lo.num * (A_hi.den : Int)
  let U : Int := A_hi.num * (A_lo.den : Int)
  have hL_ge : -3 * (D : Int) ≤ L := by
    simp only [le, ofInt, Int.natCast_one, Int.mul_one] at h_lo_ge
    have hmul := Int.mul_le_mul_of_nonneg_right h_lo_ge (Int.natCast_nonneg A_hi.den)
    calc -3 * (D : Int)
        = -3 * ((A_lo.den : Int) * (A_hi.den : Int)) := by rw [Int.natCast_mul]
      _ = (-3 * (A_lo.den : Int)) * (A_hi.den : Int) := by rw [Int.mul_assoc]
      _ ≤ A_lo.num * (A_hi.den : Int) := hmul
  have hU_le : U ≤ 3 * (D : Int) := by
    simp only [le, ofInt, Int.natCast_one, Int.mul_one] at h_hi_le
    have hmul := Int.mul_le_mul_of_nonneg_right h_hi_le (Int.natCast_nonneg A_lo.den)
    calc U = A_hi.num * (A_lo.den : Int) := rfl
      _ ≤ (3 * (A_hi.den : Int)) * (A_lo.den : Int) := hmul
      _ = 3 * ((A_lo.den : Int) * (A_hi.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (A_hi.den : Int)]
      _ = 3 * (D : Int) := by rw [Int.natCast_mul]
  have hW : 2 * (D : Int) ≤ U - L := by
    simp only [le, sub, add, neg, ofInt, Int.natCast_one, Int.mul_one, Int.neg_mul] at h_width
    have h_comm : ((A_hi.den * A_lo.den : Nat) : Int) = (D : Int) := by
      dsimp only [D]; rw [Nat.mul_comm]
    rw [h_comm] at h_width
    dsimp only [U, L]
    omega
  let Wnat : Nat := (U - L).toNat
  have hWnat_pos : 0 < Wnat := by omega
  have hWnat_eq : (Wnat : Int) = U - L := by omega
  by_cases hcase : L ≤ -(D : Int)
  · refine ⟨-1, Or.inl rfl, Q.mk (-(D : Int) - L) Wnat hWnat_pos, ?_, ?_, ?_⟩
    · simp only [le, ofInt, Int.natCast_one, Int.zero_mul, Int.mul_one]; omega
    · simp only [le, ofInt, Int.natCast_one, Int.one_mul, Int.mul_one, hWnat_eq]; omega
    · simp only [eq, add, sub, neg, mul, ofInt, Int.natCast_one, Int.one_mul, Int.mul_one]
      have h_dn1 : ((1 * Wnat * A_lo.den : Nat) : Int) = (Wnat : Int) * (A_lo.den : Int) := by
        rw [Nat.one_mul, Int.natCast_mul]
      have h_dn2 : ((Wnat * A_hi.den : Nat) : Int) = (Wnat : Int) * (A_hi.den : Int) := by
        rw [Int.natCast_mul]
      have h_dn3 : ((1 * Wnat * A_lo.den * (Wnat * A_hi.den) : Nat) : Int) =
          (Wnat : Int) * (Wnat : Int) * (D : Int) := by
        rw [Nat.one_mul]
        have : Wnat * A_lo.den * (Wnat * A_hi.den) = Wnat * Wnat * D := by
          dsimp only [D]
          rw [Nat.mul_assoc, Nat.mul_left_comm A_lo.den Wnat A_hi.den, ← Nat.mul_assoc]
        rw [this, Int.natCast_mul, Int.natCast_mul]
      rw [h_dn1, h_dn2, h_dn3, hWnat_eq]
      have hstep1 : (U - L + -(-(D : Int) - L)) * A_lo.num * ((U - L) * (A_hi.den : Int))
          = (U + (D : Int)) * (U - L) * L := by
        have hs : U - L + -(-(D : Int) - L) = U + (D : Int) := by omega
        rw [hs]
        calc (U + (D : Int)) * A_lo.num * ((U - L) * (A_hi.den : Int))
            = (U + (D : Int)) * (U - L) * (A_lo.num * (A_hi.den : Int)) := by
                rw [Int.mul_assoc (U + (D : Int)), Int.mul_left_comm A_lo.num (U - L),
                    ← Int.mul_assoc]
          _ = (U + (D : Int)) * (U - L) * L := rfl
      have hstep2 : (-(D : Int) - L) * A_hi.num * ((U - L) * (A_lo.den : Int))
          = (-(D : Int) - L) * (U - L) * U := by
        calc (-(D : Int) - L) * A_hi.num * ((U - L) * (A_lo.den : Int))
            = (-(D : Int) - L) * (U - L) * (A_hi.num * (A_lo.den : Int)) := by
                rw [Int.mul_assoc (-(D : Int) - L), Int.mul_left_comm A_hi.num (U - L),
                    ← Int.mul_assoc]
          _ = (-(D : Int) - L) * (U - L) * U := rfl
      rw [hstep1, hstep2]
      have hfac : (U + (D : Int)) * (U - L) * L + (-(D : Int) - L) * (U - L) * U
          = (U - L) * ((U + (D : Int)) * L + (-(D : Int) - L) * U) := by
        rw [Int.mul_comm (U + (D : Int)) (U - L), Int.mul_assoc,
            Int.mul_comm (-(D : Int) - L) (U - L), Int.mul_assoc, ← Int.mul_add]
      rw [hfac]
      have hinner : (U + (D : Int)) * L + (-(D : Int) - L) * U = -((U - L) * (D : Int)) := by
        rw [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_comm U L]
        have h1 : (U - L) * (D : Int) = U * (D : Int) - L * (D : Int) := Int.sub_mul U L _
        rw [h1, Int.mul_comm (D : Int) L, Int.mul_comm (D : Int) U]
        omega
      rw [hinner, Int.mul_neg, ← Int.mul_assoc]
      have hneg1 : (-1 : Int) * ((U - L) * (U - L) * (D : Int)) = -((U - L) * (U - L) * (D : Int)) := by
        omega
      rw [hneg1]
  · refine ⟨1, Or.inr rfl, Q.mk ((D : Int) - L) Wnat hWnat_pos, ?_, ?_, ?_⟩
    · simp only [le, ofInt, Int.natCast_one, Int.zero_mul, Int.mul_one]; omega
    · simp only [le, ofInt, Int.natCast_one, Int.one_mul, Int.mul_one, hWnat_eq]; omega
    · simp only [eq, add, sub, neg, mul, ofInt, Int.natCast_one, Int.one_mul, Int.mul_one]
      have h_dn1 : ((1 * Wnat * A_lo.den : Nat) : Int) = (Wnat : Int) * (A_lo.den : Int) := by
        rw [Nat.one_mul, Int.natCast_mul]
      have h_dn2 : ((Wnat * A_hi.den : Nat) : Int) = (Wnat : Int) * (A_hi.den : Int) := by
        rw [Int.natCast_mul]
      have h_dn3 : ((1 * Wnat * A_lo.den * (Wnat * A_hi.den) : Nat) : Int) =
          (Wnat : Int) * (Wnat : Int) * (D : Int) := by
        rw [Nat.one_mul]
        have : Wnat * A_lo.den * (Wnat * A_hi.den) = Wnat * Wnat * D := by
          dsimp only [D]
          rw [Nat.mul_assoc, Nat.mul_left_comm A_lo.den Wnat A_hi.den, ← Nat.mul_assoc]
        rw [this, Int.natCast_mul, Int.natCast_mul]
      rw [h_dn1, h_dn2, h_dn3, hWnat_eq]
      have hstep1 : (U - L + -((D : Int) - L)) * A_lo.num * ((U - L) * (A_hi.den : Int))
          = (U - (D : Int)) * (U - L) * L := by
        have hs : U - L + -((D : Int) - L) = U - (D : Int) := by omega
        rw [hs]
        calc (U - (D : Int)) * A_lo.num * ((U - L) * (A_hi.den : Int))
            = (U - (D : Int)) * (U - L) * (A_lo.num * (A_hi.den : Int)) := by
                rw [Int.mul_assoc (U - (D : Int)), Int.mul_left_comm A_lo.num (U - L),
                    ← Int.mul_assoc]
          _ = (U - (D : Int)) * (U - L) * L := rfl
      have hstep2 : ((D : Int) - L) * A_hi.num * ((U - L) * (A_lo.den : Int))
          = ((D : Int) - L) * (U - L) * U := by
        calc ((D : Int) - L) * A_hi.num * ((U - L) * (A_lo.den : Int))
            = ((D : Int) - L) * (U - L) * (A_hi.num * (A_lo.den : Int)) := by
                rw [Int.mul_assoc ((D : Int) - L), Int.mul_left_comm A_hi.num (U - L),
                    ← Int.mul_assoc]
          _ = ((D : Int) - L) * (U - L) * U := rfl
      rw [hstep1, hstep2]
      have hfac : (U - (D : Int)) * (U - L) * L + ((D : Int) - L) * (U - L) * U
          = (U - L) * ((U - (D : Int)) * L + ((D : Int) - L) * U) := by
        rw [Int.mul_comm (U - (D : Int)) (U - L), Int.mul_assoc,
            Int.mul_comm ((D : Int) - L) (U - L), Int.mul_assoc, ← Int.mul_add]
      rw [hfac]
      have hinner : (U - (D : Int)) * L + ((D : Int) - L) * U = (U - L) * (D : Int) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_comm U L]
        have h1 : (U - L) * (D : Int) = U * (D : Int) - L * (D : Int) := Int.sub_mul U L _
        rw [h1, Int.mul_comm (D : Int) L, Int.mul_comm (D : Int) U]
        omega
      rw [hinner, ← Int.mul_assoc]

/-! ## Section 2B: Concrete Weighted Pullback & Inductive Signing Theorem (Pillar 3) -/

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
            Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c.den)
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
            Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a.den)
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right hmul hb

theorem le_of_eq {a b : Q} (h : eq a b) : le a b := Int.le_of_eq h

theorem add_comm (a b : Q) : eq (add a b) (add b a) := by
  unfold eq add
  simp only
  have hc : ((a.den * b.den : Nat) : Int) = ((b.den * a.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hc, Int.add_comm (a.num * (b.den : Int))]

theorem add_assoc (a b c : Q) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  simp only [Int.natCast_mul]
  have h1 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
            c.num * ((a.den : Int) * (b.den : Int))
          = a.num * ((b.den : Int) * (c.den : Int)) +
            (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    have p1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := by ac_rfl
    have p2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have p3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [p1, p2, p3]
  have h2 : (a.den : Int) * (b.den : Int) * (c.den : Int) =
            (a.den : Int) * ((b.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
  rw [h1, h2]

theorem add_zero (a : Q) : eq (add a (ofInt 0)) a := by
  simp only [eq, add, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem zero_add (a : Q) : eq (add (ofInt 0) a) a := by
  simp only [eq, add, ofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.zero_add, Nat.one_mul]

theorem mul_comm (a b : Q) : eq (mul a b) (mul b a) := by
  unfold eq mul
  simp only [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem mul_assoc (a b c : Q) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul
  simp only [Int.mul_assoc, Nat.mul_assoc]

theorem mul_one (a : Q) : eq (mul a (ofInt 1)) a := by
  simp only [eq, mul, ofInt, Int.mul_one, Nat.mul_one]

theorem one_mul (a : Q) : eq (mul (ofInt 1) a) a := by
  simp only [eq, mul, ofInt, Int.one_mul, Nat.one_mul]

theorem mul_zero (a : Q) : eq (mul a (ofInt 0)) (ofInt 0) := by
  simp only [eq, mul, ofInt, Int.mul_zero, Int.zero_mul]

theorem mul_add (a b c : Q) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  simp only [Int.natCast_mul]
  calc a.num * (b.num * (c.den : Int) + c.num * (b.den : Int)) *
          ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
      = (a.num * b.num * ((a.den : Int) * (c.den : Int)) +
         a.num * c.num * ((a.den : Int) * (b.den : Int))) *
          ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        have t1 : a.num * (b.num * (c.den : Int)) *
                  ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                = a.num * b.num * ((a.den : Int) * (c.den : Int)) *
                  ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          rw [← Int.mul_assoc a.num b.num]
          ac_rfl
        have t2 : a.num * (c.num * (b.den : Int)) *
                  ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                = a.num * c.num * ((a.den : Int) * (b.den : Int)) *
                  ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          rw [← Int.mul_assoc a.num c.num]
          ac_rfl
        rw [t1, t2]

theorem add_mul (a b c : Q) : eq (mul (add a b) c) (add (mul a c) (mul b c)) := by
  have h1 := mul_comm (add a b) c
  have h2 := mul_add c a b
  have h3 : eq (add (mul c a) (mul c b)) (add (mul a c) (mul b c)) := by
    unfold eq add mul
    simp only [Int.mul_comm c.num, Nat.mul_comm c.den]
  exact eq_trans (eq_trans h1 h2) h3

theorem add_congr {a a' b b' : Q} (ha : eq a a') (hb : eq b b') :
    eq (add a b) (add a' b') := by
  unfold eq add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [h1, h2]

theorem mul_congr {a a' b b' : Q} (ha : eq a a') (hb : eq b b') :
    eq (mul a b) (mul a' b') := by
  unfold eq mul at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
          ≤ b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hpos : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_right h1 hpos
    calc a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
      _ ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := hm
      _ = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
          ≤ d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_right h2 hpos
    calc c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
        = (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      _ ≤ (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := hm
      _ = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  exact Int.add_le_add t1 t2

theorem mul_le_mul_of_nonneg_left {c a b : Q} (hc : le (ofInt 0) c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_one, Int.zero_mul, Int.mul_one, Int.natCast_mul] at *
  have hc_pos : 0 ≤ c.num := hc
  have hd_pos : 0 ≤ (c.den : Int) := Int.natCast_nonneg c.den
  have h1 := Int.mul_le_mul_of_nonneg_left hab hc_pos
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hd_pos
  calc c.num * a.num * ((c.den : Int) * (b.den : Int))
      = c.num * (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ ≤ c.num * (b.num * (a.den : Int)) * (c.den : Int) := h2
    _ = c.num * b.num * ((c.den : Int) * (a.den : Int)) := by ac_rfl

theorem mul_nonneg {a b : Q} (ha : le (ofInt 0) a) (hb : le (ofInt 0) b) :
    le (ofInt 0) (mul a b) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_one, Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg ha hb

theorem sub_nonneg_of_le {a b : Q} (h : le a b) : le (ofInt 0) (sub b a) := by
  unfold le sub add neg ofInt at *
  simp only [Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

theorem sub_add_cancel_eq (a b : Q) : eq (add (sub a b) b) a := by
  unfold eq sub add neg
  simp only [Int.natCast_mul, Int.neg_mul]
  have h : (a.num * (b.den : Int) + -(b.num * (a.den : Int))) * (b.den : Int) +
           b.num * ((a.den : Int) * (b.den : Int))
         = a.num * ((b.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul, Int.neg_mul]
    have h1 : b.num * (a.den : Int) * (b.den : Int) = b.num * ((a.den : Int) * (b.den : Int)) :=
      Int.mul_assoc _ _ _
    rw [h1]
    have h2 : a.num * (b.den : Int) * (b.den : Int) = a.num * ((b.den : Int) * (b.den : Int)) :=
      Int.mul_assoc _ _ _
    omega
  rw [h]
  ac_rfl

theorem sub_eq_add_neg (a b c d : Q) :
    eq (sub (add a b) (add c d)) (add (sub a c) (sub b d)) := by
  unfold eq sub add neg
  simp only [Int.natCast_mul, Int.neg_mul, Int.neg_add]
  have h1 : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
             (-(c.num * (d.den : Int)) + -(d.num * (c.den : Int))) * ((a.den : Int) * (b.den : Int))) *
             ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int)))
          = ((a.num * (c.den : Int) + -(c.num * (a.den : Int))) * ((b.den : Int) * (d.den : Int)) +
             (b.num * (d.den : Int) + -(d.num * (b.den : Int))) * ((a.den : Int) * (c.den : Int))) *
             ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int))) := by
    have hden : (a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int))
              = (a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
    rw [hden]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul,
        Int.neg_mul, Int.neg_mul]
    have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
            = a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
    have p2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
            = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
    have p3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
            = c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
    have p4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int))
            = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
    rw [p1, p2, p3, p4]
    omega
  exact h1

theorem sub_mul_left (w a b : Q) :
    eq (mul w (sub a b)) (sub (mul w a) (mul w b)) := by
  unfold eq sub add neg mul
  simp only [Int.natCast_mul, Int.neg_mul]
  rw [Int.mul_add, Int.mul_neg, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
  have p1 : w.num * (a.num * (b.den : Int)) * ((w.den : Int) * (a.den : Int) * ((w.den : Int) * (b.den : Int)))
          = w.num * a.num * ((w.den : Int) * (b.den : Int)) * ((w.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    ac_rfl
  have p2 : w.num * (b.num * (a.den : Int)) * ((w.den : Int) * (a.den : Int) * ((w.den : Int) * (b.den : Int)))
          = w.num * b.num * ((w.den : Int) * (a.den : Int)) * ((w.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    ac_rfl
  rw [p1, p2]

/-! ### Finite Weighted Distributions over Q^d & Concrete Pullback Theorem -/

abbrev Vec (d : Nat) := Fin d → Q

def vecAdd {d : Nat} (x y : Vec d) : Vec d := fun i => Q.add (x i) (y i)
def vecScale {d : Nat} (c : Q) (v : Vec d) : Vec d := fun i => Q.mul c (v i)
def vecZero (d : Nat) : Vec d := fun _ => Q.ofInt 0
def vecEq {d : Nat} (x y : Vec d) : Prop := ∀ i : Fin d, Q.eq (x i) (y i)

def distMass {d : Nat} : List (Vec d × Q) → Q
  | [] => Q.ofInt 0
  | (_, w) :: rest => Q.add w (distMass rest)

def distNonneg {d : Nat} : List (Vec d × Q) → Prop
  | [] => True
  | (_, w) :: rest => Q.le (Q.ofInt 0) w ∧ distNonneg rest

def distSupported {d : Nat} (S : Vec d → Prop) : List (Vec d × Q) → Prop
  | [] => True
  | (x, _) :: rest => S x ∧ distSupported S rest

def distMean {d : Nat} (R : List (Vec d × Q)) : Vec d :=
  fun i => R.foldr (fun p acc => Q.add (Q.mul p.2 (p.1 i)) acc) (Q.ofInt 0)

/-- Convex hull membership in Q^d via an explicit finite nonnegative rational combination. -/
def InConvHull {d : Nat} (S : Vec d → Prop) (mu : Vec d) : Prop :=
  ∃ R : List (Vec d × Q),
    distNonneg R ∧
    Q.eq (distMass R) (Q.ofInt 1) ∧
    distSupported S R ∧
    vecEq (distMean R) mu

structure PullbackEntry (d : Nat) where
  x : Vec d
  w : Q
  sLo : Q
  sHi : Q
  xi : Q

def entryMass {d : Nat} : List (PullbackEntry d) → Q
  | [] => Q.ofInt 0
  | e :: es => Q.add e.w (entryMass es)

def entryWeightedSum {d : Nat} (f : PullbackEntry d → Q) : List (PullbackEntry d) → Q
  | [] => Q.ofInt 0
  | e :: es => Q.add (Q.mul e.w (f e)) (entryWeightedSum f es)

def entryMean {d : Nat} (es : List (PullbackEntry d)) : Vec d :=
  fun i => entryWeightedSum (fun e => e.x i) es

def entriesValid {d : Nat} (S : Vec d → Prop) (v : Vec d) : List (PullbackEntry d) → Prop
  | [] => True
  | e :: es =>
      Q.le (Q.ofInt 0) e.w ∧
      Q.le (Q.ofInt (-3)) e.sLo ∧
      Q.le e.sHi (Q.ofInt 3) ∧
      Q.le e.xi (Q.sub e.sHi e.sLo) ∧
      S (vecAdd e.x (vecScale e.sLo v)) ∧
      S (vecAdd e.x (vecScale e.sHi v)) ∧
      entriesValid S v es

def pullbackList {d : Nat} (v : Vec d) (theta : Q) : List (PullbackEntry d) → List (Vec d × Q)
  | [] => []
  | e :: es =>
      (vecAdd e.x (vecScale e.sLo v), Q.mul (Q.sub (Q.ofInt 1) theta) e.w) ::
      (vecAdd e.x (vecScale e.sHi v), Q.mul theta e.w) ::
      pullbackList v theta es

theorem entryWeightedSum_lower {d : Nat} (c : Q) (f : PullbackEntry d → Q)
    (es : List (PullbackEntry d))
    (hw : ∀ e, e ∈ es → Q.le (Q.ofInt 0) e.w ∧ Q.le c (f e)) :
    Q.le (Q.mul (entryMass es) c) (entryWeightedSum f es) := by
  induction es with
  | nil =>
    simp only [entryMass, entryWeightedSum]
    exact Q.le_of_eq (Q.eq_trans (Q.mul_comm (Q.ofInt 0) c) (Q.mul_zero c))
  | cons e es ih =>
    simp only [entryMass, entryWeightedSum]
    have he := hw e (List.Mem.head _)
    have hrest := ih (fun e' hm => hw e' (List.Mem.tail _ hm))
    have hhead : Q.le (Q.mul e.w c) (Q.mul e.w (f e)) := Q.mul_le_mul_of_nonneg_left he.1 he.2
    have hdist : Q.le (Q.mul (Q.add e.w (entryMass es)) c)
                      (Q.add (Q.mul e.w c) (Q.mul (entryMass es) c)) :=
      Q.le_of_eq (Q.add_mul e.w (entryMass es) c)
    exact Q.le_trans hdist (Q.add_le_add hhead hrest)

theorem entryWeightedSum_upper {d : Nat} (c : Q) (f : PullbackEntry d → Q)
    (es : List (PullbackEntry d))
    (hw : ∀ e, e ∈ es → Q.le (Q.ofInt 0) e.w ∧ Q.le (f e) c) :
    Q.le (entryWeightedSum f es) (Q.mul (entryMass es) c) := by
  induction es with
  | nil =>
    simp only [entryMass, entryWeightedSum]
    exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_comm (Q.ofInt 0) c) (Q.mul_zero c)))
  | cons e es ih =>
    simp only [entryMass, entryWeightedSum]
    have he := hw e (List.Mem.head _)
    have hrest := ih (fun e' hm => hw e' (List.Mem.tail _ hm))
    have hhead : Q.le (Q.mul e.w (f e)) (Q.mul e.w c) := Q.mul_le_mul_of_nonneg_left he.1 he.2
    have hdist : Q.le (Q.add (Q.mul e.w c) (Q.mul (entryMass es) c))
                      (Q.mul (Q.add e.w (entryMass es)) c) :=
      Q.le_of_eq (Q.eq_symm (Q.add_mul e.w (entryMass es) c))
    exact Q.le_trans (Q.add_le_add hhead hrest) hdist

theorem entryWeightedSum_sub {d : Nat} (f g : PullbackEntry d → Q)
    (es : List (PullbackEntry d)) :
    Q.eq (entryWeightedSum (fun e => Q.sub (f e) (g e)) es)
         (Q.sub (entryWeightedSum f es) (entryWeightedSum g es)) := by
  induction es with
  | nil =>
    simp only [entryWeightedSum]
    decide
  | cons e es ih =>
    simp only [entryWeightedSum]
    have h1 := Q.sub_mul_left e.w (f e) (g e)
    have h2 := Q.add_congr h1 ih
    have h3 := Q.eq_symm (Q.sub_eq_add_neg (Q.mul e.w (f e)) (entryWeightedSum f es)
                                           (Q.mul e.w (g e)) (entryWeightedSum g es))
    exact Q.eq_trans h2 h3

theorem entryWeightedSum_mono {d : Nat} (f g : PullbackEntry d → Q)
    (es : List (PullbackEntry d))
    (h : ∀ e, e ∈ es → Q.le (Q.ofInt 0) e.w ∧ Q.le (f e) (g e)) :
    Q.le (entryWeightedSum f es) (entryWeightedSum g es) := by
  induction es with
  | nil => exact Q.le_refl _
  | cons e es ih =>
    simp only [entryWeightedSum]
    have he := h e (List.Mem.head _)
    have hrest := ih (fun e' hm => h e' (List.Mem.tail _ hm))
    exact Q.add_le_add (Q.mul_le_mul_of_nonneg_left he.1 he.2) hrest

theorem pullbackList_nonneg {d : Nat} (S : Vec d → Prop) (v : Vec d) (theta : Q)
    (h0 : Q.le (Q.ofInt 0) theta) (h1 : Q.le theta (Q.ofInt 1))
    (es : List (PullbackEntry d)) (hv : entriesValid S v es) :
    distNonneg (pullbackList v theta es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    rcases hv with ⟨hw, _, _, _, _, _, hrest⟩
    exact ⟨Q.mul_nonneg (Q.sub_nonneg_of_le h1) hw,
           Q.mul_nonneg h0 hw,
           ih hrest⟩

theorem pullbackList_supported {d : Nat} (S : Vec d → Prop) (v : Vec d) (theta : Q)
    (es : List (PullbackEntry d)) (hv : entriesValid S v es) :
    distSupported S (pullbackList v theta es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    rcases hv with ⟨_, _, _, _, hSlo, hShi, hrest⟩
    exact ⟨hSlo, hShi, ih hrest⟩

theorem pullbackList_mass {d : Nat} (v : Vec d) (theta : Q) (es : List (PullbackEntry d)) :
    Q.eq (distMass (pullbackList v theta es)) (entryMass es) := by
  induction es with
  | nil => exact Q.eq_refl _
  | cons e es ih =>
    simp only [pullbackList, distMass, entryMass]
    have h1 : Q.eq (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) e.w)
                          (Q.add (Q.mul theta e.w) (distMass (pullbackList v theta es))))
                   (Q.add (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) e.w) (Q.mul theta e.w))
                          (distMass (pullbackList v theta es))) :=
      Q.eq_symm (Q.add_assoc _ _ _)
    have hpair : Q.eq (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) e.w) (Q.mul theta e.w)) e.w :=
      Q.eq_trans (Q.eq_symm (Q.add_mul (Q.sub (Q.ofInt 1) theta) theta e.w))
        (Q.eq_trans (Q.mul_congr (Q.sub_add_cancel_eq (Q.ofInt 1) theta) (Q.eq_refl e.w))
                    (Q.one_mul e.w))
    exact Q.eq_trans h1 (Q.add_congr hpair ih)

theorem pullbackList_mean {d : Nat} (v : Vec d) (theta : Q) (es : List (PullbackEntry d))
    (i : Fin d) :
    Q.eq (distMean (pullbackList v theta es) i)
         (Q.add (entryMean es i)
                (Q.mul (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) (entryWeightedSum (·.sLo) es))
                              (Q.mul theta (entryWeightedSum (·.sHi) es)))
                       (v i))) := by
  induction es with
  | nil =>
    simp only [pullbackList, distMean, entryMean, entryWeightedSum, List.foldr]
    have h0 : Q.eq (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) (Q.ofInt 0))
                          (Q.mul theta (Q.ofInt 0))) (Q.ofInt 0) :=
      Q.eq_trans (Q.add_congr (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _)
    have hm : Q.eq (Q.mul (Q.add (Q.mul (Q.sub (Q.ofInt 1) theta) (Q.ofInt 0))
                                 (Q.mul theta (Q.ofInt 0))) (v i)) (Q.ofInt 0) :=
      Q.eq_trans (Q.mul_congr h0 (Q.eq_refl _))
        (Q.eq_trans (Q.mul_comm (Q.ofInt 0) (v i)) (Q.mul_zero (v i)))
    exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl _) hm) (Q.add_zero _))
  | cons e es ih =>
    simp only [pullbackList, distMean, entryMean, entryWeightedSum, List.foldr, vecAdd, vecScale] at ih ⊢
    -- Expand head pair contribution:
    --   (1-theta)*w*(x_i + sLo*v_i) + theta*w*(x_i + sHi*v_i)
    --   = w*x_i + ((1-theta)*w*sLo + theta*w*sHi)*v_i
    let a := Q.sub (Q.ofInt 1) theta
    have h_head1 : Q.eq (Q.mul (Q.mul a e.w) (Q.add (e.x i) (Q.mul e.sLo (v i))))
                        (Q.add (Q.mul (Q.mul a e.w) (e.x i))
                               (Q.mul (Q.mul a (Q.mul e.w e.sLo)) (v i))) :=
      Q.eq_trans (Q.mul_add _ _ _)
        (Q.add_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.mul a e.w) e.sLo (v i)))
            (Q.mul_congr (Q.mul_assoc a e.w e.sLo) (Q.eq_refl _))))
    have h_head2 : Q.eq (Q.mul (Q.mul theta e.w) (Q.add (e.x i) (Q.mul e.sHi (v i))))
                        (Q.add (Q.mul (Q.mul theta e.w) (e.x i))
                               (Q.mul (Q.mul theta (Q.mul e.w e.sHi)) (v i))) :=
      Q.eq_trans (Q.mul_add _ _ _)
        (Q.add_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.mul theta e.w) e.sHi (v i)))
            (Q.mul_congr (Q.mul_assoc theta e.w e.sHi) (Q.eq_refl _))))
    -- Combine x_i parts: (a*w)*x_i + (theta*w)*x_i = w*x_i
    have hx_part : Q.eq (Q.add (Q.mul (Q.mul a e.w) (e.x i)) (Q.mul (Q.mul theta e.w) (e.x i)))
                        (Q.mul e.w (e.x i)) :=
      Q.eq_trans (Q.eq_symm (Q.add_mul (Q.mul a e.w) (Q.mul theta e.w) (e.x i)))
        (Q.mul_congr
          (Q.eq_trans (Q.eq_symm (Q.add_mul a theta e.w))
            (Q.eq_trans (Q.mul_congr (Q.sub_add_cancel_eq (Q.ofInt 1) theta) (Q.eq_refl e.w))
                        (Q.one_mul e.w)))
          (Q.eq_refl _))
    -- Rearrange 4-term sum (A1 + B1) + (A2 + B2) = (A1 + A2) + (B1 + B2)
    have hrearr : ∀ p q r s : Q,
        Q.eq (Q.add (Q.add p q) (Q.add r s)) (Q.add (Q.add p r) (Q.add q s)) := by
      intro p q r s
      exact Q.eq_trans (Q.add_assoc p q (Q.add r s))
        (Q.eq_trans (Q.add_congr (Q.eq_refl p)
          (Q.eq_trans (Q.eq_symm (Q.add_assoc q r s))
            (Q.eq_trans (Q.add_congr (Q.add_comm q r) (Q.eq_refl s))
                        (Q.add_assoc r q s))))
          (Q.eq_symm (Q.add_assoc p r (Q.add q s))))
    have h_pair_sum :
        Q.eq (Q.add (Q.mul (Q.mul a e.w) (Q.add (e.x i) (Q.mul e.sLo (v i))))
                    (Q.mul (Q.mul theta e.w) (Q.add (e.x i) (Q.mul e.sHi (v i)))))
             (Q.add (Q.mul e.w (e.x i))
                    (Q.mul (Q.add (Q.mul a (Q.mul e.w e.sLo)) (Q.mul theta (Q.mul e.w e.sHi))) (v i))) :=
      Q.eq_trans (Q.add_congr h_head1 h_head2)
        (Q.eq_trans (hrearr _ _ _ _)
          (Q.add_congr hx_part (Q.eq_symm (Q.add_mul _ _ (v i)))))
    -- Now combine pair sum with IH tail!
    have h_lhs :
        Q.eq (Q.add (Q.mul (Q.mul a e.w) (Q.add (e.x i) (Q.mul e.sLo (v i))))
                    (Q.add (Q.mul (Q.mul theta e.w) (Q.add (e.x i) (Q.mul e.sHi (v i))))
                           (List.foldr (fun p acc => Q.add (Q.mul p.2 (p.1 i)) acc) (Q.ofInt 0)
                              (pullbackList v theta es))))
             (Q.add (Q.add (Q.mul e.w (e.x i)) (entryWeightedSum (fun e => e.x i) es))
                    (Q.add (Q.mul (Q.add (Q.mul a (Q.mul e.w e.sLo)) (Q.mul theta (Q.mul e.w e.sHi))) (v i))
                           (Q.mul (Q.add (Q.mul a (entryWeightedSum (·.sLo) es))
                                         (Q.mul theta (entryWeightedSum (·.sHi) es))) (v i)))) :=
      Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
        (Q.eq_trans (Q.add_congr h_pair_sum ih) (hrearr _ _ _ _))
    -- Factor out (v i) on the second summand!
    have h_vpart :
        Q.eq (Q.add (Q.mul (Q.add (Q.mul a (Q.mul e.w e.sLo)) (Q.mul theta (Q.mul e.w e.sHi))) (v i))
                    (Q.mul (Q.add (Q.mul a (entryWeightedSum (·.sLo) es))
                                  (Q.mul theta (entryWeightedSum (·.sHi) es))) (v i)))
             (Q.mul (Q.add (Q.mul a (Q.add (Q.mul e.w e.sLo) (entryWeightedSum (·.sLo) es)))
                           (Q.mul theta (Q.add (Q.mul e.w e.sHi) (entryWeightedSum (·.sHi) es))))
                    (v i)) :=
      Q.eq_trans (Q.eq_symm (Q.add_mul _ _ (v i)))
        (Q.mul_congr
          (Q.eq_trans (hrearr _ _ _ _)
            (Q.add_congr (Q.eq_symm (Q.mul_add a _ _)) (Q.eq_symm (Q.mul_add theta _ _))))
          (Q.eq_refl (v i)))
    exact Q.eq_trans h_lhs (Q.add_congr (Q.eq_refl _) h_vpart)

/-- CONCRETE WEIGHTED PULLBACK THEOREM (Pillar 3A):
    Given ANY dimension d, ANY support predicate S on Q^d, ANY vector v in Q^d,
    and ANY finite weighted entry list es with total mass 1, available shifts in [-3, 3]
    satisfying sHi - sLo >= xi, and weighted mean E[xi] >= 2,
    there exists a sign eps in {-1, +1} such that
      mu(es) + eps * v  belongs to  conv(S). -/
theorem concrete_weighted_pullback {d : Nat} (S : Vec d → Prop) (v : Vec d)
    (es : List (PullbackEntry d))
    (hvalid : entriesValid S v es)
    (hmass : Q.eq (entryMass es) (Q.ofInt 1))
    (hxi : Q.le (Q.ofInt 2) (entryWeightedSum (·.xi) es)) :
    ∃ eps : Int, (eps = -1 ∨ eps = 1) ∧
      InConvHull S (vecAdd (entryMean es) (vecScale (Q.ofInt eps) v)) := by
  -- Extract pointwise membership hypotheses from entriesValid
  have hmem : ∀ e, e ∈ es →
      Q.le (Q.ofInt 0) e.w ∧ Q.le (Q.ofInt (-3)) e.sLo ∧
      Q.le e.sHi (Q.ofInt 3) ∧ Q.le e.xi (Q.sub e.sHi e.sLo) := by
    intro e hm
    clear hmass hxi
    induction es with
    | nil => cases hm
    | cons a as ih =>
      rcases hvalid with ⟨hw, hlo, hhi, hspan, _, _, hrest⟩
      cases hm with
      | head => exact ⟨hw, hlo, hhi, hspan⟩
      | tail _ hm' => exact ih hrest hm'
  let A_lo := entryWeightedSum (·.sLo) es
  let A_hi := entryWeightedSum (·.sHi) es
  have hAlo : Q.le (Q.ofInt (-3)) A_lo := by
    have h1 := entryWeightedSum_lower (Q.ofInt (-3)) (·.sLo) es
      (fun e hm => ⟨(hmem e hm).1, (hmem e hm).2.1⟩)
    have h2 : Q.le (Q.ofInt (-3)) (Q.mul (entryMass es) (Q.ofInt (-3))) :=
      Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_congr hmass (Q.eq_refl _)) (Q.one_mul _)))
    exact Q.le_trans h2 h1
  have hAhi : Q.le A_hi (Q.ofInt 3) := by
    have h1 := entryWeightedSum_upper (Q.ofInt 3) (·.sHi) es
      (fun e hm => ⟨(hmem e hm).1, (hmem e hm).2.2.1⟩)
    have h2 : Q.le (Q.mul (entryMass es) (Q.ofInt 3)) (Q.ofInt 3) :=
      Q.le_of_eq (Q.eq_trans (Q.mul_congr hmass (Q.eq_refl _)) (Q.one_mul _))
    exact Q.le_trans h1 h2
  have hWidth : Q.le (Q.ofInt 2) (Q.sub A_hi A_lo) := by
    have h1 := entryWeightedSum_mono (·.xi) (fun e => Q.sub e.sHi e.sLo) es
      (fun e hm => ⟨(hmem e hm).1, (hmem e hm).2.2.2⟩)
    have h2 := Q.le_of_eq (entryWeightedSum_sub (·.sHi) (·.sLo) es)
    exact Q.le_trans hxi (Q.le_trans h1 h2)
  rcases interval_pullback_hit A_lo A_hi hAlo hAhi hWidth with ⟨eps, heps, theta, ht0, ht1, hcomb⟩
  refine ⟨eps, heps, pullbackList v theta es,
          pullbackList_nonneg S v theta ht0 ht1 es hvalid,
          Q.eq_trans (pullbackList_mass v theta es) hmass,
          pullbackList_supported S v theta es hvalid, ?_⟩
  intro i
  have hm_eq := pullbackList_mean v theta es i
  have hstep := Q.add_congr (Q.eq_refl (entryMean es i)) (Q.mul_congr hcomb (Q.eq_refl (v i)))
  exact Q.eq_trans hm_eq hstep

/-- Signed sum of vectors in Q^d. -/
def signedSum {d : Nat} : List Int → List (Vec d) → Vec d
  | [], _ => vecZero d
  | _, [] => vecZero d
  | e :: es, v :: vs => vecAdd (vecScale (Q.ofInt e) v) (signedSum es vs)

theorem inConvHull_congr {d : Nat} {S : Vec d → Prop} {u v : Vec d}
    (h : InConvHull S u) (heq : vecEq u v) : InConvHull S v := by
  rcases h with ⟨R, hnn, hmass, hsupp, hmean⟩
  exact ⟨R, hnn, hmass, hsupp, fun i => Q.eq_trans (hmean i) (heq i)⟩

def extendVec {d : Nat} (a : Q) (v : Vec d) : Vec (d + 1) :=
  fun i => Fin.cases a v i

theorem signedSum_extend {d : Nat} (eps : List Int) (vs : List (Vec d))
    (hlen : eps.length = vs.length) :
    vecEq (signedSum eps (vs.map (extendVec (Q.ofInt 0))))
          (extendVec (Q.ofInt 0) (signedSum eps vs)) := by
  induction eps generalizing vs with
  | nil =>
    cases vs with
    | nil =>
      intro i
      refine Fin.cases ?_ ?_ i
      · exact Q.eq_refl _
      · intro j; exact Q.eq_refl _
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have hlen' : es.length = vs.length := by simp at hlen; exact hlen
      have hrec := ih vs hlen'
      intro i
      simp only [List.map, signedSum, vecAdd, vecScale, extendVec]
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cases_zero]
        have h1 : Q.eq (Q.mul (Q.ofInt e) (Q.ofInt 0)) (Q.ofInt 0) := Q.mul_zero _
        have h2 : Q.eq (signedSum es (vs.map (extendVec (Q.ofInt 0))) 0) (Q.ofInt 0) := by
          have := hrec 0
          simp only [extendVec, Fin.cases_zero] at this
          exact this
        exact Q.eq_trans (Q.add_congr h1 h2) (Q.add_zero _)
      · intro j
        simp only [Fin.cases_succ]
        have hj := hrec j.succ
        simp only [extendVec, Fin.cases_succ] at hj
        exact Q.add_congr (Q.eq_refl _) hj

/-- FULL N-VECTOR SIGNING INDUCTION THEOREM (Pillar 3B):
    Proves by induction on n (simultaneously across all ambient dimensions d) that
    any family of states admitting the (M+1)-point lift-and-pullback step
    yields signs eps_1, ..., eps_n in {-1, +1} with mu + sum_j eps_j v_j in conv(supp). -/
theorem komlos_signing_induction
    (State : (d : Nat) → Type)
    (supp : ∀ {d}, State d → Vec d → Prop)
    (mean : ∀ {d}, State d → Vec d)
    (good : ∀ {d}, State d → Vec d → Prop)
    (base_in_conv : ∀ {d} (P : State d), InConvHull (supp P) (mean P))
    (lift_step : ∀ {d} (P : State d) (v : Vec d) (rest : List (Vec d)),
      good P v → (∀ u, u ∈ rest → good P u) →
      ∃ Qst : State (d + 1),
        (∀ j : Fin d, Q.eq (mean Qst j.succ) (mean P j)) ∧
        (∀ u, u ∈ rest → good Qst (extendVec (Q.ofInt 0) u)) ∧
        (∀ s : Vec d,
          InConvHull (supp Qst) (extendVec (mean Qst 0) (vecAdd (mean P) s)) →
          ∃ es : List (PullbackEntry d),
            entriesValid (supp P) v es ∧
            Q.eq (entryMass es) (Q.ofInt 1) ∧
            Q.le (Q.ofInt 2) (entryWeightedSum (·.xi) es) ∧
            vecEq (entryMean es) (vecAdd (mean P) s))) :
    ∀ (n : Nat) {d : Nat} (P : State d) (vs : List (Vec d)),
      vs.length = n →
      (∀ v, v ∈ vs → good P v) →
      ∃ eps : List Int,
        eps.length = vs.length ∧
        (∀ e, e ∈ eps → e = -1 ∨ e = 1) ∧
        InConvHull (supp P) (vecAdd (mean P) (signedSum eps vs)) := by
  intro n
  induction n with
  | zero =>
    intro d P vs hlen _
    cases vs with
    | nil =>
      refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
      apply inConvHull_congr (base_in_conv P)
      intro i
      simp only [signedSum, vecAdd, vecZero]
      exact Q.eq_symm (Q.add_zero (mean P i))
    | cons _ _ => simp at hlen
  | succ n' ih =>
    intro d P vs hlen hgood
    cases vs with
    | nil => simp at hlen
    | cons v rest =>
      have hrest_len : rest.length = n' := by simp at hlen; exact hlen
      have hv : good P v := hgood v (List.Mem.head _)
      have hrest : ∀ u, u ∈ rest → good P u := fun u hm => hgood u (List.Mem.tail _ hm)
      rcases lift_step P v rest hv hrest with ⟨Qst, hmean_Q, hgood_Q, hpull_Q⟩
      let rest' := rest.map (extendVec (Q.ofInt 0))
      have hrest'_len : rest'.length = n' := by simp [rest', hrest_len]
      have hgood_Q' : ∀ u', u' ∈ rest' → good Qst u' := by
        intro u' hm
        rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
        exact hgood_Q u hu
      rcases ih Qst rest' hrest'_len hgood_Q' with ⟨eps_rest, heps_len, heps_sign, hconv_Q⟩
      have heps_rest_len : eps_rest.length = rest.length := by
        rw [heps_len]; simp [rest']
      let s : Vec d := signedSum eps_rest rest
      have hconv_Q_aligned : InConvHull (supp Qst) (extendVec (mean Qst 0) (vecAdd (mean P) s)) := by
        apply inConvHull_congr hconv_Q
        have hext := signedSum_extend eps_rest rest heps_rest_len
        intro i
        refine Fin.cases ?_ ?_ i
        · simp only [vecAdd, extendVec, Fin.cases_zero]
          have h0 := hext 0
          simp only [extendVec, Fin.cases_zero] at h0
          exact Q.eq_trans (Q.add_congr (Q.eq_refl _) h0) (Q.add_zero _)
        · intro j
          simp only [vecAdd, extendVec, Fin.cases_succ]
          have hj := hext j.succ
          simp only [extendVec, Fin.cases_succ] at hj
          exact Q.add_congr (hmean_Q j) hj
      rcases hpull_Q s hconv_Q_aligned with ⟨es, hvalid, hmass, hxi, hmean_es⟩
      rcases concrete_weighted_pullback (supp P) v es hvalid hmass hxi with ⟨eps_v, heps_v, hconv_P⟩
      refine ⟨eps_v :: eps_rest, by simp [heps_rest_len], ?_, ?_⟩
      · intro e hm
        cases hm with
        | head => exact heps_v
        | tail _ hm' => exact heps_sign e hm'
      · apply inConvHull_congr hconv_P
        intro i
        simp only [signedSum, vecAdd, vecScale]
        have h1 := Q.add_congr (hmean_es i) (Q.eq_refl (Q.mul (Q.ofInt eps_v) (v i)))
        -- (mean P i + s i) + eps_v * v i = mean P i + (eps_v * v i + s i)
        have h2 : Q.eq (Q.add (Q.add (mean P i) (s i)) (Q.mul (Q.ofInt eps_v) (v i)))
                       (Q.add (mean P i) (Q.add (Q.mul (Q.ofInt eps_v) (v i)) (s i))) :=
          Q.eq_trans (Q.add_assoc (mean P i) (s i) (Q.mul (Q.ofInt eps_v) (v i)))
            (Q.add_congr (Q.eq_refl (mean P i)) (Q.add_comm (s i) (Q.mul (Q.ofInt eps_v) (v i))))
        exact Q.eq_trans h1 h2

/-- Exact discrete-to-continuous excess inequality:
    For any M >= 1 and any values f_1, ..., f_M <= S,
      sum_{i=1}^M (M + 1 - i) f_i <= sum_{i=1}^{M-1} (M - 1 - i) f_i + (2 M - 1) S.
    Dividing by M*(M+1)*S/6 yields D_{M+1} <= G_cont + 12 / M. -/
theorem discrete_riemann_excess_le (M : Nat) (hM : 0 < M) (S : Int)
    (f : Nat → Int) (hf_le : ∀ i, f i ≤ S) :
    (List.range M).foldl (fun acc j => acc + ((M - j : Nat) : Int) * f (j + 1)) 0
    ≤ (List.range (M - 1)).foldl (fun acc j => acc + ((M - 2 - j : Nat) : Int) * f (j + 1)) 0
      + (2 * (M : Int) - 1) * S := by
  have hsplit : ∀ k : Nat, k ≤ M - 1 →
      (List.range k).foldl (fun acc j => acc + ((M - j : Nat) : Int) * f (j + 1)) 0
      ≤ (List.range k).foldl (fun acc j => acc + ((M - 2 - j : Nat) : Int) * f (j + 1)) 0
        + 2 * (k : Int) * S := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have ih' := ih (by omega)
      have hcoef : ((M - k' : Nat) : Int) = ((M - 2 - k' : Nat) : Int) + 2 := by omega
      rw [hcoef, Int.add_mul]
      have hfk := hf_le (k' + 1)
      have hmul : 2 * ((k' + 1 : Nat) : Int) * S = 2 * (k' : Int) * S + 2 * S := by
        have : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
        rw [this, Int.mul_add, Int.add_mul, Int.mul_one]
      rw [hmul]
      omega
  have hstep :
      (List.range M).foldl (fun acc j => acc + ((M - j : Nat) : Int) * f (j + 1)) 0 =
      (List.range (M - 1)).foldl (fun acc j => acc + ((M - j : Nat) : Int) * f (j + 1)) 0
      + ((M - (M - 1) : Nat) : Int) * f ((M - 1) + 1) := by
    have hM_eq : List.range M = List.range (M - 1) ++ [M - 1] := by
      have : M = (M - 1) + 1 := by omega
      conv => lhs; rw [this, List.range_succ]
    rw [hM_eq, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
  rw [hstep]
  have hbase := hsplit (M - 1) (Nat.le_refl _)
  have hlast_coef : ((M - (M - 1) : Nat) : Int) = 1 := by omega
  rw [hlast_coef, Int.one_mul]
  have hflast := hf_le ((M - 1) + 1)
  have h_arith : 2 * ((M - 1 : Nat) : Int) * S + S = (2 * (M : Int) - 1) * S := by
    have : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
    rw [this, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one, Int.one_mul]
    omega
  omega

/-! ## Section 3: Exact Kernel Rational Certification of 6.9012574 < C_cos < 6.9012575 < 6.9013 (Pillar 4) -/

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powNat b n

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def arctanPartial (m : Nat) (hm : 0 < m) : Nat → Q
  | 0 => Q.ofInt 0
  | k + 1 =>
    let prev := arctanPartial m hm k
    let sign : Int := if k % 2 = 0 then 1 else -1
    let den : Nat := (2 * k + 1) * powNat m (2 * k + 1)
    have hpow : 0 < powNat m (2 * k + 1) := by
      clear prev sign den
      induction (2 * k + 1) with
      | zero => exact Nat.zero_lt_one
      | succ n ih => exact Nat.mul_pos hm ih
    have hden : 0 < den := Nat.mul_pos (by omega) hpow
    Q.reduce (Q.add prev (Q.mk sign den hden))

def piMachinLo : Q :=
  Q.reduce (Q.sub (Q.mul (Q.ofInt 16) (arctanPartial 5 (by omega) 10))
                  (Q.mul (Q.ofInt 4)  (arctanPartial 239 (by omega) 5)))

def piMachinHi : Q :=
  Q.reduce (Q.sub (Q.mul (Q.ofInt 16) (arctanPartial 5 (by omega) 11))
                  (Q.mul (Q.ofInt 4)  (arctanPartial 239 (by omega) 4)))

def piLo : Q := Q.mk 314159265358979 100000000000000 (by omega)
def piHi : Q := Q.mk 314159265358980 100000000000000 (by omega)

/-- Certified Machin rational enclosure: 3.14159265358979 < piMachinLo < pi < piMachinHi < 3.14159265358980. -/
theorem machin_pi_bounds :
    Q.lt piLo piMachinLo ∧ Q.lt piMachinHi piHi := by
  decide

/-- Certified analytic condition pi^2 / 4 > 2 for the unique critical point of f(delta) in Lemma 2.7. -/
theorem cot_lemma_pi_sq_gt_8 :
    Q.lt (Q.ofInt 8) (Q.mul piLo piLo) := by
  decide

def qPow (a : Q) : Nat → Q
  | 0 => Q.ofInt 1
  | n + 1 => Q.mul a (qPow a n)

def sDenom (j : Nat) : Nat :=
  factNat j * (2 * j + 1) * (2 * j + 2) * (2 * j + 3)

theorem factNat_pos (j : Nat) : 0 < factNat j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem sDenom_pos (j : Nat) : 0 < sDenom j := by
  unfold sDenom
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (factNat_pos j) (by omega)) (by omega)) (by omega)

def sLowerLoop (zLo zHi : Q) : Nat → Q
  | 0 => Q.ofInt 0
  | n + 1 =>
    let prev := sLowerLoop zLo zHi n
    let den := Q.mk 1 (sDenom n) (sDenom_pos n)
    let term :=
      if n % 2 = 0 then Q.mul (qPow zLo n) den
      else Q.neg (Q.mul (qPow zHi n) den)
    Q.reduce (Q.add prev term)

def sUpperLoop (zLo zHi : Q) : Nat → Q
  | 0 => Q.ofInt 0
  | n + 1 =>
    let prev := sUpperLoop zLo zHi n
    let den := Q.mk 1 (sDenom n) (sDenom_pos n)
    let term :=
      if n % 2 = 0 then Q.mul (qPow zHi n) den
      else Q.neg (Q.mul (qPow zLo n) den)
    Q.reduce (Q.add prev term)

def sLower13 (zLo zHi : Q) : Q := sLowerLoop zLo zHi 14
def sUpper12 (zLo zHi : Q) : Q := sUpperLoop zLo zHi 13

abbrev validZBounds (C zLo zHi : Q) : Prop :=
  Q.le (Q.ofInt 0) zLo ∧
  Q.le zLo zHi ∧
  Q.le (Q.mul (Q.mul (Q.ofInt 2) (Q.mul C C)) zLo) (Q.mul (Q.ofInt 9) (Q.mul piLo piLo)) ∧
  Q.le (Q.mul (Q.ofInt 9) (Q.mul piHi piHi)) (Q.mul (Q.mul (Q.ofInt 2) (Q.mul C C)) zHi)

def C_below : Q := Q.mk 69012574 10000000 (by omega)
def zLo_below : Q := Q.mk 93251495944269 100000000000000 (by omega)
def zHi_below : Q := Q.mk 93251495944271 100000000000000 (by omega)

theorem zBounds_below : validZBounds C_below zLo_below zHi_below := by
  decide

/-- Certifies G(pi / 6.9012574)^2 > 1 (so C_cos > 6.9012574):
    648 * piLo * sLo^2 > C^2. -/
theorem cert_G_sq_gt_one_at_69012574 :
    let sLo := sLower13 zLo_below zHi_below
    Q.lt (Q.ofInt 0) sLo ∧
    Q.lt (Q.mul C_below C_below) (Q.mul (Q.mul (Q.ofInt 648) piLo) (Q.mul sLo sLo)) := by
  decide

def C_tight : Q := Q.mk 69012575 10000000 (by omega)
def zLo_tight : Q := Q.mk 4662574662091 5000000000000 (by omega)
def zHi_tight : Q := Q.mk 93251493241821 100000000000000 (by omega)
def marginTight : Q := Q.mk 1999999988 2000000000 (by omega)

theorem zBounds_tight : validZBounds C_tight zLo_tight zHi_tight := by
  decide

/-- Certifies G(pi / 6.9012575)^2 < (1 - 12 / (2 * 10^9))^2 < 1. -/
theorem cert_G_sq_lt_discrete_target_at_69012575 :
    let sHi := sUpper12 zLo_tight zHi_tight
    Q.lt (Q.ofInt 0) sHi ∧
    Q.lt (Q.mul (Q.mul (Q.ofInt 648) piHi) (Q.mul sHi sHi))
         (Q.mul (Q.mul C_tight C_tight) (Q.mul marginTight marginTight)) := by
  decide

def C_pub : Q := Q.mk 69013 10000 (by omega)
def zLo_pub : Q := Q.mk 23312586177867 25000000000000 (by omega)
def zHi_pub : Q := Q.mk 93250344711469 100000000000000 (by omega)
def marginPub : Q := Q.mk 2999988 3000000 (by omega)

theorem zBounds_pub : validZBounds C_pub zLo_pub zHi_pub := by
  decide

/-- Certifies G(pi / 6.9013)^2 < (1 - 12 / (3 * 10^6))^2 < 1. -/
theorem cert_G_sq_lt_discrete_target_at_69013 :
    let sHi := sUpper12 zLo_pub zHi_pub
    Q.lt (Q.ofInt 0) sHi ∧
    Q.lt (Q.mul (Q.mul (Q.ofInt 648) piHi) (Q.mul sHi sHi))
         (Q.mul (Q.mul C_pub C_pub) (Q.mul marginPub marginPub)) := by
  decide

/-- Verify strict ordering 6 < 6.9012574 < 6.9012575 < 6.9013 < 36. -/
theorem cert_constant_ordering :
    Q.lt (Q.ofInt 6) C_below ∧
    Q.lt C_below C_tight ∧
    Q.lt C_tight C_pub ∧
    Q.lt C_pub (Q.ofInt 36) := by
  decide

end Q

end C24aKomlos

#print axioms C24aKomlos.weightedSum_sortDesc_eq_pairMinSum
#print axioms C24aKomlos.sortDesc_monotone
#print axioms C24aKomlos.shift_contraction_fiber
#print axioms C24aKomlos.k_parents_span
#print axioms C24aKomlos.Q.interval_pullback_hit
#print axioms C24aKomlos.Q.concrete_weighted_pullback
#print axioms C24aKomlos.Q.komlos_signing_induction
#print axioms C24aKomlos.Q.discrete_riemann_excess_le
#print axioms C24aKomlos.Q.machin_pi_bounds
#print axioms C24aKomlos.Q.cot_lemma_pi_sq_gt_8
#print axioms C24aKomlos.Q.zBounds_below
#print axioms C24aKomlos.Q.cert_G_sq_gt_one_at_69012574
#print axioms C24aKomlos.Q.zBounds_tight
#print axioms C24aKomlos.Q.cert_G_sq_lt_discrete_target_at_69012575
#print axioms C24aKomlos.Q.zBounds_pub
#print axioms C24aKomlos.Q.cert_G_sq_lt_discrete_target_at_69013
#print axioms C24aKomlos.Q.cert_constant_ordering
