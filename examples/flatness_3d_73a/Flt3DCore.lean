/-
  Flt3DCore.lean — Standalone Zero-Mathlib Lean 4 Kernel Verification
  for the 3D Flatness Constant Upper Bound:
      Flt_0(3) <= 335/100 = 67/20  ==>  Flt(3) <= 107/40 + 2/sqrt(3) < 3.82971 < 3.830

  Proves in the Lean 4.36 kernel (ZERO sorry, ZERO native_decide, ZERO external dependencies):
    1. Exact integer-squared inequalities certifying
         1 + 2/sqrt(3) + 335/200 < 382971/100000  and  < 383/100.
    2. Exhaustive kernel proof that for d in {4, 5, 6}, NO 0-symmetric octahedron
       conv(+-e1, +-e2, +-(a,b,d)) with 3 distinct nonzero mod-2 parities is lattice-free
       (completing the Minkowski bound 4d/3 <= 8 ==> D_max in {1, 2, 3}).
    3. Exact 3D Cramer width identity & bound (cramer_dot_identity, cramer_width_bound).
    4. Exact convex-combination soundness of all four leaf verification rules used in
       verify_73a_exact.c and verify_73a_exact.py:
         - LEAF_ADM      (adm_convex_sound)
         - LEAF_WIDTH    (width_convex_in_A + cyclic symmetry ==> full trilinear soundness)
         - LEAF_SYM_PSI  (sym_psi_convex_sound)
         - LEAF_MINK_K3  (mink_k3_convex_in_A)
-/

namespace Flt3DCore

-- ============================================================================
-- 1. Exact rational bounds for Flt(3) <= 1 + 2/sqrt(3) + Flt_0(3)/2
-- ============================================================================

theorem flt3_bound_383 :
    let Wp : Int := 335; let Wq : Int := 100
    let Bp : Int := 383; let Bq : Int := 100
    let lhs := 2 * Bp * Wq - 2 * Bq * Wq - Bq * Wp
    let rhs := 2 * Bq * Wq
    lhs > 0 ∧ 3 * lhs * lhs > 4 * rhs * rhs := by
  decide

theorem flt3_bound_382971 :
    let Wp : Int := 335; let Wq : Int := 100
    let Bp : Int := 382971; let Bq : Int := 100000
    let lhs := 2 * Bp * Wq - 2 * Bq * Wq - Bq * Wp
    let rhs := 2 * Bq * Wq
    lhs > 0 ∧ 3 * lhs * lhs > 4 * rhs * rhs := by
  decide

-- ============================================================================
-- 2. Exhaustive kernel proof that D_max in {1, 2, 3} (rules out d in {4, 5, 6})
-- ============================================================================

def modDist (x d : Nat) : Nat :=
  let r := x % d
  if r ≤ d - r then r else d - r

def validParity (a b d : Nat) : Bool :=
  let pa := a % 2; let pb := b % 2; let pd := d % 2
  !(pa == 0 && pb == 0 && pd == 0) &&
  !(pa == 1 && pb == 0 && pd == 0) &&
  !(pa == 0 && pb == 1 && pd == 0)

def hasInteriorLatticePoint (a b d : Nat) : Bool :=
  (List.range (d - 1)).any fun idx =>
    let k := idx + 1
    modDist (k * a) d + modDist (k * b) d + k < d

theorem d456_no_empty_octahedron :
    ([4, 5, 6] : List Nat).all (fun d =>
      (List.range d).all (fun a =>
        (List.range d).all (fun b =>
          !validParity a b d || hasInteriorLatticePoint a b d))) = true := by
  decide

-- ============================================================================
-- 3. Vector algebra over Int (exact scaled rational arithmetic)
-- ============================================================================

structure Vec3 where
  x : Int
  y : Int
  z : Int

def Vec3.zero : Vec3 := ⟨0, 0, 0⟩
def Vec3.add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def Vec3.smul (c : Int) (a : Vec3) : Vec3 := ⟨c * a.x, c * a.y, c * a.z⟩
def Vec3.dot (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def Vec3.cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def Vec3.det (a b c : Vec3) : Int := Vec3.dot a (Vec3.cross b c)

def wsumVec : List (Int × Vec3) → Vec3
  | [] => Vec3.zero
  | (w, v) :: rest => Vec3.add (Vec3.smul w v) (wsumVec rest)

def wsumInt : List (Int × Vec3) → Int
  | [] => 0
  | (w, _) :: rest => w + wsumInt rest

def allNonneg : List (Int × Vec3) → Prop
  | [] => True
  | (w, _) :: rest => 0 ≤ w ∧ allNonneg rest

def allVerts (P : Vec3 → Prop) : List (Int × Vec3) → Prop
  | [] => True
  | (_, v) :: rest => P v ∧ allVerts P rest

def iabs (a : Int) : Int := if a < 0 then -a else a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by unfold iabs; split <;> omega
theorem iabs_add (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by unfold iabs; split <;> split <;> split <;> omega
theorem iabs_lt_iff (a B : Int) : iabs a < B ↔ -B < a ∧ a < B := by unfold iabs; split <;> omega

theorem iabs_mul_nonneg {w : Int} (hw : 0 ≤ w) (a : Int) : iabs (w * a) = w * iabs a := by
  unfold iabs
  split <;> split
  · exact (Int.mul_neg w a).symm
  · exfalso; have := Int.mul_nonneg hw (by omega : 0 ≤ a); omega
  · rcases Int.lt_or_eq_of_le hw with hpos | rfl
    · exfalso; have := Int.mul_neg_of_pos_of_neg hpos (by omega : a < 0); omega
    · simp
  · rfl

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs
  split <;> split <;> split
  · exfalso; have := Int.mul_pos_of_neg_of_neg (by omega : a < 0) (by omega : b < 0); omega
  · exact (Int.neg_mul a b).symm
  · exact (Int.mul_neg a b).symm
  · exfalso; have := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b); omega
  · exact (Int.neg_mul_neg a b).symm
  · rcases Int.lt_or_eq_of_le (by omega : 0 ≤ b) with hbp | hbe
    · exfalso; have := Int.mul_neg_of_neg_of_pos (by omega : a < 0) hbp; omega
    · rw [← hbe]; simp
  · rcases Int.lt_or_eq_of_le (by omega : 0 ≤ a) with hap | hae
    · exfalso; have := Int.mul_neg_of_pos_of_neg hap (by omega : b < 0); omega
    · rw [← hae]; simp
  · rfl

theorem dot_zero_left (b : Vec3) : Vec3.dot Vec3.zero b = 0 := by simp [Vec3.dot, Vec3.zero]
theorem dot_zero_right (a : Vec3) : Vec3.dot a Vec3.zero = 0 := by simp [Vec3.dot, Vec3.zero]
theorem dot_add_left (a b c : Vec3) : Vec3.dot (Vec3.add a b) c = Vec3.dot a c + Vec3.dot b c := by
  simp only [Vec3.dot, Vec3.add]; grind
theorem dot_add_right (a b c : Vec3) : Vec3.dot a (Vec3.add b c) = Vec3.dot a b + Vec3.dot a c := by
  simp only [Vec3.dot, Vec3.add]; grind
theorem dot_smul_left (w : Int) (a b : Vec3) : Vec3.dot (Vec3.smul w a) b = w * Vec3.dot a b := by
  simp only [Vec3.dot, Vec3.smul]; grind
theorem dot_smul_right (w : Int) (a b : Vec3) : Vec3.dot a (Vec3.smul w b) = w * Vec3.dot a b := by
  simp only [Vec3.dot, Vec3.smul]; grind

theorem cross_zero_left (b : Vec3) : Vec3.cross Vec3.zero b = Vec3.zero := by simp [Vec3.cross, Vec3.zero]
theorem cross_zero_right (a : Vec3) : Vec3.cross a Vec3.zero = Vec3.zero := by simp [Vec3.cross, Vec3.zero]
theorem cross_add_left (a b c : Vec3) : Vec3.cross (Vec3.add a b) c = Vec3.add (Vec3.cross a c) (Vec3.cross b c) := by
  simp only [Vec3.cross, Vec3.add]; congr 1 <;> grind
theorem cross_add_right (a b c : Vec3) : Vec3.cross a (Vec3.add b c) = Vec3.add (Vec3.cross a b) (Vec3.cross a c) := by
  simp only [Vec3.cross, Vec3.add]; congr 1 <;> grind
theorem cross_smul_left (w : Int) (a b : Vec3) : Vec3.cross (Vec3.smul w a) b = Vec3.smul w (Vec3.cross a b) := by
  simp only [Vec3.cross, Vec3.smul]; congr 1 <;> grind
theorem cross_smul_right (w : Int) (a b : Vec3) : Vec3.cross a (Vec3.smul w b) = Vec3.smul w (Vec3.cross a b) := by
  simp only [Vec3.cross, Vec3.smul]; congr 1 <;> grind

-- ============================================================================
-- 4. Cramer's Rule Width Identity & Bound
-- ============================================================================

theorem cramer_dot_identity (n0 n1 n2 u x : Vec3) :
    Vec3.det n0 n1 n2 * Vec3.dot u x =
      Vec3.dot n0 x * Vec3.dot u (Vec3.cross n1 n2) +
      Vec3.dot n1 x * Vec3.dot u (Vec3.cross n2 n0) +
      Vec3.dot n2 x * Vec3.dot u (Vec3.cross n0 n1) := by
  simp only [Vec3.det, Vec3.dot, Vec3.cross]
  grind

theorem cramer_width_bound (n0 n1 n2 u x : Vec3) (M s : Int)
    (hs : s = 1 ∨ s = -1)
    (hdet : 0 < s * Vec3.det n0 n1 n2)
    (h0 : iabs (Vec3.dot n0 x) ≤ M)
    (h1 : iabs (Vec3.dot n1 x) ≤ M)
    (h2 : iabs (Vec3.dot n2 x) ≤ M) :
    iabs (Vec3.dot u x) * (s * Vec3.det n0 n1 n2) ≤
      M * (iabs (Vec3.dot u (Vec3.cross n1 n2)) +
           iabs (Vec3.dot u (Vec3.cross n2 n0)) +
           iabs (Vec3.dot u (Vec3.cross n0 n1))) := by
  have habs_det : iabs (Vec3.det n0 n1 n2) = s * Vec3.det n0 n1 n2 := by
    unfold iabs; rcases hs with rfl | rfl <;> (split <;> omega)
  have hlhs : iabs (Vec3.dot u x) * (s * Vec3.det n0 n1 n2) =
              iabs (Vec3.det n0 n1 n2 * Vec3.dot u x) := by
    rw [iabs_mul, habs_det, Int.mul_comm]
  rw [hlhs, cramer_dot_identity]
  have t1 := iabs_add (Vec3.dot n0 x * Vec3.dot u (Vec3.cross n1 n2) +
                       Vec3.dot n1 x * Vec3.dot u (Vec3.cross n2 n0))
                      (Vec3.dot n2 x * Vec3.dot u (Vec3.cross n0 n1))
  have t2 := iabs_add (Vec3.dot n0 x * Vec3.dot u (Vec3.cross n1 n2))
                      (Vec3.dot n1 x * Vec3.dot u (Vec3.cross n2 n0))
  have b0 : iabs (Vec3.dot n0 x * Vec3.dot u (Vec3.cross n1 n2)) ≤ M * iabs (Vec3.dot u (Vec3.cross n1 n2)) := by
    rw [iabs_mul]; exact Int.mul_le_mul_of_nonneg_right h0 (iabs_nonneg _)
  have b1 : iabs (Vec3.dot n1 x * Vec3.dot u (Vec3.cross n2 n0)) ≤ M * iabs (Vec3.dot u (Vec3.cross n2 n0)) := by
    rw [iabs_mul]; exact Int.mul_le_mul_of_nonneg_right h1 (iabs_nonneg _)
  have b2 : iabs (Vec3.dot n2 x * Vec3.dot u (Vec3.cross n0 n1)) ≤ M * iabs (Vec3.dot u (Vec3.cross n0 n1)) := by
    rw [iabs_mul]; exact Int.mul_le_mul_of_nonneg_right h2 (iabs_nonneg _)
  rw [Int.mul_add, Int.mul_add]
  omega

-- ============================================================================
-- 5. Exact Convex-Combination Soundness of ALL Four Leaf Rules
-- ============================================================================

theorem wsumInt_nonneg : ∀ l, allNonneg l → 0 ≤ wsumInt l
  | [], _ => by simp [wsumInt]
  | (w, _) :: ps, ⟨hw, hps⟩ => by
    simp only [wsumInt]; have := wsumInt_nonneg ps hps; omega

theorem wsumVec_eq_zero_of_wsumInt_eq_zero :
    ∀ l, allNonneg l → wsumInt l = 0 → wsumVec l = Vec3.zero
  | [], _, _ => rfl
  | (w, v) :: ps, ⟨hw, hps⟩, hz => by
    have hnn := wsumInt_nonneg ps hps
    have hw0 : w = 0 := by simp [wsumInt] at hz; omega
    have hps0 : wsumInt ps = 0 := by simp [wsumInt] at hz; omega
    simp [wsumVec, hw0, Vec3.smul, wsumVec_eq_zero_of_wsumInt_eq_zero ps hps hps0, Vec3.add, Vec3.zero]

theorem linear_gt_convex (c : Vec3) (L : Int) :
    ∀ (xs : List (Int × Vec3)),
      allNonneg xs →
      0 < wsumInt xs →
      allVerts (fun v => L < Vec3.dot v c) xs →
      wsumInt xs * L < Vec3.dot (wsumVec xs) c
  | [], _, hpos, _ => by simp [wsumInt] at hpos
  | (w, v) :: rest, ⟨hw, hrest⟩, hpos, ⟨hv, hvr⟩ => by
    simp only [wsumInt, wsumVec, dot_add_left, dot_smul_left, Int.add_mul]
    have hw_mul : w * L ≤ w * Vec3.dot v c := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv) hw
    have hrest_nn : 0 ≤ wsumInt rest := wsumInt_nonneg rest hrest
    rcases Int.lt_or_eq_of_le hrest_nn with hrp | hre
    · have ih := linear_gt_convex c L rest hrest hrp hvr
      omega
    · have hw_pos : 0 < w := by simp only [wsumInt] at hpos; omega
      have hlt := Int.mul_lt_mul_of_pos_left hv hw_pos
      rw [← hre, wsumVec_eq_zero_of_wsumInt_eq_zero rest hrest hre.symm, dot_zero_left]
      omega

/-- LEAF_ADM soundness: |v.z| < lim on all polygon vertices ==> |n.z| < W*lim on all convex combinations. -/
theorem adm_convex_sound (z : Vec3) (lim : Int) (xs : List (Int × Vec3))
    (hnn : allNonneg xs) (hpos : 0 < wsumInt xs)
    (hverts : allVerts (fun v => iabs (Vec3.dot v z) < lim) xs) :
    iabs (Vec3.dot (wsumVec xs) z) < wsumInt xs * lim := by
  rw [iabs_lt_iff]
  have h1 : allVerts (fun v => -lim < Vec3.dot v z) xs := by
    clear hpos
    induction xs with
    | nil => trivial
    | cons p ps ih => rcases p with ⟨w, v⟩; exact ⟨((iabs_lt_iff _ _).mp hverts.1).1, ih hnn.2 hverts.2⟩
  have h2 : allVerts (fun v => -lim < Vec3.dot v (Vec3.smul (-1) z)) xs := by
    clear hpos h1
    induction xs with
    | nil => trivial
    | cons p ps ih =>
      rcases p with ⟨w, v⟩
      refine ⟨?_, ih hnn.2 hverts.2⟩
      dsimp only
      have hv := ((iabs_lt_iff _ _).mp hverts.1).2
      rw [dot_smul_right]; omega
  have g1 := linear_gt_convex z (-lim) xs hnn hpos h1
  have g2 := linear_gt_convex (Vec3.smul (-1) z) (-lim) xs hnn hpos h2
  rw [dot_smul_right, Int.mul_neg] at g2
  rw [Int.mul_neg] at g1
  omega

/-- LEAF_MINK_K3 soundness (1-argument lift; apply 3 times to A, B, C):
    |det(v, B, C)| < L on all vertices v of P_A ==> |det(nA, B, C)| < W*L for all convex combinations. -/
theorem mink_k3_convex_in_A (B C : Vec3) (L : Int) (xsA : List (Int × Vec3))
    (hnn : allNonneg xsA) (hpos : 0 < wsumInt xsA)
    (hverts : allVerts (fun v => iabs (Vec3.det v B C) < L) xsA) :
    iabs (Vec3.det (wsumVec xsA) B C) < wsumInt xsA * L :=
  adm_convex_sound (Vec3.cross B C) L xsA hnn hpos hverts

/-- LEAF_SYM_PSI soundness: Psi_j(n_j) > Psi_{j0}(n_{j0}) strictly on all convex combinations! -/
def psiVal (Zs : List Vec3) (v : Vec3) : Int :=
  Zs.foldr (fun z acc => iabs (Vec3.dot v z) + acc) 0

theorem psiVal_zero : ∀ Zs, psiVal Zs Vec3.zero = 0
  | [] => rfl
  | z :: zs => by
    change iabs (Vec3.dot Vec3.zero z) + psiVal zs Vec3.zero = 0
    rw [dot_zero_left, psiVal_zero zs]; rfl

theorem psiVal_add : ∀ Zs a b, psiVal Zs (Vec3.add a b) ≤ psiVal Zs a + psiVal Zs b
  | [], _, _ => by simp [psiVal]
  | z :: zs, a, b => by
    change iabs (Vec3.dot (Vec3.add a b) z) + psiVal zs (Vec3.add a b) ≤
           (iabs (Vec3.dot a z) + psiVal zs a) + (iabs (Vec3.dot b z) + psiVal zs b)
    rw [dot_add_left]
    have h1 := iabs_add (Vec3.dot a z) (Vec3.dot b z)
    have h2 := psiVal_add zs a b
    omega

theorem psiVal_smul {w : Int} (hw : 0 ≤ w) : ∀ Zs a, psiVal Zs (Vec3.smul w a) = w * psiVal Zs a
  | [], _ => by simp [psiVal]
  | z :: zs, a => by
    change iabs (Vec3.dot (Vec3.smul w a) z) + psiVal zs (Vec3.smul w a) =
           w * (iabs (Vec3.dot a z) + psiVal zs a)
    rw [dot_smul_left, iabs_mul_nonneg hw, psiVal_smul hw zs a, Int.mul_add]

theorem psiVal_convex_le (Zs : List Vec3) (M0 : Int) :
    ∀ (xs : List (Int × Vec3)),
      allNonneg xs →
      allVerts (fun v => psiVal Zs v ≤ M0) xs →
      psiVal Zs (wsumVec xs) ≤ wsumInt xs * M0
  | [], _, _ => by simp [wsumVec, wsumInt, psiVal_zero]
  | (w, v) :: ps, ⟨hw, hps⟩, ⟨hv, hvp⟩ => by
    simp only [wsumVec, wsumInt, Int.add_mul]
    have t1 := psiVal_add Zs (Vec3.smul w v) (wsumVec ps)
    rw [psiVal_smul hw] at t1
    have t2 : w * psiVal Zs v ≤ w * M0 := Int.mul_le_mul_of_nonneg_left hv hw
    have t3 := psiVal_convex_le Zs M0 ps hps hvp
    omega

theorem sym_psi_convex_sound
    (Zs0 Zsj : List Vec3) (Zsig : Vec3) (M0 S0 Sj : Int)
    (hS0 : 0 < S0) (hSj : 0 < Sj)
    (hZsig_le : ∀ x : Vec3, Vec3.dot x Zsig ≤ psiVal Zsj x)
    (xs0 xsj : List (Int × Vec3))
    (hnn0 : allNonneg xs0) (hpos0 : 0 < wsumInt xs0)
    (hnnj : allNonneg xsj) (hposj : 0 < wsumInt xsj)
    (hv0 : allVerts (fun w => psiVal Zs0 w ≤ M0) xs0)
    (hvj : allVerts (fun v => M0 * Sj < Vec3.dot v Zsig * S0) xsj) :
    wsumInt xsj * Sj * psiVal Zs0 (wsumVec xs0) < wsumInt xs0 * S0 * psiVal Zsj (wsumVec xsj) := by
  have upper0 : psiVal Zs0 (wsumVec xs0) ≤ wsumInt xs0 * M0 := psiVal_convex_le Zs0 M0 xs0 hnn0 hv0
  have hvj' : allVerts (fun v => M0 * Sj < Vec3.dot v (Vec3.smul S0 Zsig)) xsj := by
    clear hposj
    induction xsj with
    | nil => trivial
    | cons p ps ih =>
      rcases p with ⟨w, v⟩
      refine ⟨?_, ih hnnj.2 hvj.2⟩
      dsimp only; rw [dot_smul_right, Int.mul_comm S0]; exact hvj.1
  have lowerj := linear_gt_convex (Vec3.smul S0 Zsig) (M0 * Sj) xsj hnnj hposj hvj'
  rw [dot_smul_right] at lowerj
  have hle_psi : S0 * Vec3.dot (wsumVec xsj) Zsig ≤ S0 * psiVal Zsj (wsumVec xsj) :=
    Int.mul_le_mul_of_nonneg_left (hZsig_le (wsumVec xsj)) (Int.le_of_lt hS0)
  have hstrict : wsumInt xsj * (M0 * Sj) < S0 * psiVal Zsj (wsumVec xsj) := Int.lt_of_lt_of_le lowerj hle_psi
  have hstrict_mul : wsumInt xs0 * (wsumInt xsj * (M0 * Sj)) < wsumInt xs0 * (S0 * psiVal Zsj (wsumVec xsj)) :=
    Int.mul_lt_mul_of_pos_left hstrict hpos0
  have hupper_mul : wsumInt xsj * Sj * psiVal Zs0 (wsumVec xs0) ≤ wsumInt xsj * Sj * (wsumInt xs0 * M0) :=
    Int.mul_le_mul_of_nonneg_left upper0 (Int.mul_nonneg (Int.le_of_lt hposj) (Int.le_of_lt hSj))
  have heq1 : wsumInt xsj * Sj * (wsumInt xs0 * M0) = wsumInt xs0 * (wsumInt xsj * (M0 * Sj)) := by grind
  have heq2 : wsumInt xs0 * (S0 * psiVal Zsj (wsumVec xsj)) = wsumInt xs0 * S0 * psiVal Zsj (wsumVec xsj) := by grind
  omega

/-- LEAF_WIDTH soundness (1-argument convex lift; applying cyclically to A, B, C proves
    that checking all nvA * nvB * nvC vertex triples certifies EVERY (nA, nB, nC) in P_A x P_B x P_C!). -/
theorem width_convex_in_A
    (B C u : Vec3) (sA sB sC multL Wp s : Int)
    (hmultL : 0 ≤ multL) (hsB : 0 ≤ sB) (hsC : 0 ≤ sC)
    (xsA : List (Int × Vec3)) (hnnA : allNonneg xsA) (hposA : 0 < wsumInt xsA)
    (hvA : allVerts (fun A =>
      0 < s * Vec3.det A B C ∧
      multL * (iabs (Vec3.dot u (Vec3.cross B C)) * sA +
               iabs (Vec3.dot u (Vec3.cross C A)) * sB +
               iabs (Vec3.dot u (Vec3.cross A B)) * sC) ≤ Wp * (s * Vec3.det A B C)) xsA) :
    0 < s * Vec3.det (wsumVec xsA) B C ∧
    multL * (wsumInt xsA * (iabs (Vec3.dot u (Vec3.cross B C)) * sA) +
             iabs (Vec3.dot u (Vec3.cross C (wsumVec xsA))) * sB +
             iabs (Vec3.dot u (Vec3.cross (wsumVec xsA) B)) * sC) ≤
      Wp * (s * Vec3.det (wsumVec xsA) B C) := by
  constructor
  · have hverts_det : allVerts (fun A => 0 < Vec3.dot A (Vec3.smul s (Vec3.cross B C))) xsA := by
      clear hposA
      induction xsA with
      | nil => trivial
      | cons p ps ih =>
        rcases p with ⟨w, v⟩
        refine ⟨?_, ih hnnA.2 hvA.2⟩
        dsimp only; rw [dot_smul_right]; exact hvA.1.1
    have g := linear_gt_convex (Vec3.smul s (Vec3.cross B C)) 0 xsA hnnA hposA hverts_det
    rw [Int.mul_zero, dot_smul_right] at g
    exact g
  · clear hposA
    induction xsA with
    | nil =>
      simp [wsumInt, wsumVec, cross_zero_right, cross_zero_left, dot_zero_right, Vec3.det, dot_zero_left, iabs]
    | cons p ps ih =>
      rcases p with ⟨w, A⟩
      have hw : 0 ≤ w := hnnA.1
      have ih_ps := ih hnnA.2 hvA.2
      have hv_cur := hvA.1.2
      have hmul_cur :
          w * (multL * (iabs (Vec3.dot u (Vec3.cross B C)) * sA +
                        iabs (Vec3.dot u (Vec3.cross C A)) * sB +
                        iabs (Vec3.dot u (Vec3.cross A B)) * sC)) ≤
          w * (Wp * (s * Vec3.det A B C)) := Int.mul_le_mul_of_nonneg_left hv_cur hw
      have hc1 : iabs (Vec3.dot u (Vec3.cross C (Vec3.add (Vec3.smul w A) (wsumVec ps)))) ≤
                 w * iabs (Vec3.dot u (Vec3.cross C A)) + iabs (Vec3.dot u (Vec3.cross C (wsumVec ps))) := by
        rw [cross_add_right, cross_smul_right, dot_add_right, dot_smul_right]
        have := iabs_add (w * Vec3.dot u (Vec3.cross C A)) (Vec3.dot u (Vec3.cross C (wsumVec ps)))
        rw [iabs_mul_nonneg hw] at this; exact this
      have hc2 : iabs (Vec3.dot u (Vec3.cross (Vec3.add (Vec3.smul w A) (wsumVec ps)) B)) ≤
                 w * iabs (Vec3.dot u (Vec3.cross A B)) + iabs (Vec3.dot u (Vec3.cross (wsumVec ps) B)) := by
        rw [cross_add_left, cross_smul_left, dot_add_right, dot_smul_right]
        have := iabs_add (w * Vec3.dot u (Vec3.cross A B)) (Vec3.dot u (Vec3.cross (wsumVec ps) B))
        rw [iabs_mul_nonneg hw] at this; exact this
      have hdet_lin : s * Vec3.det (Vec3.add (Vec3.smul w A) (wsumVec ps)) B C =
                      w * (s * Vec3.det A B C) + s * Vec3.det (wsumVec ps) B C := by
        simp only [Vec3.det, dot_add_left, dot_smul_left]; grind
      have m1 := Int.mul_le_mul_of_nonneg_right hc1 hsB
      have m2 := Int.mul_le_mul_of_nonneg_right hc2 hsC
      simp only [wsumVec, wsumInt]
      rw [hdet_lin]
      have hstep1 :
          (w + wsumInt ps) * (iabs (Vec3.dot u (Vec3.cross B C)) * sA) +
          iabs (Vec3.dot u (Vec3.cross C (Vec3.add (Vec3.smul w A) (wsumVec ps)))) * sB +
          iabs (Vec3.dot u (Vec3.cross (Vec3.add (Vec3.smul w A) (wsumVec ps)) B)) * sC ≤
          w * (iabs (Vec3.dot u (Vec3.cross B C)) * sA +
               iabs (Vec3.dot u (Vec3.cross C A)) * sB +
               iabs (Vec3.dot u (Vec3.cross A B)) * sC) +
          (wsumInt ps * (iabs (Vec3.dot u (Vec3.cross B C)) * sA) +
           iabs (Vec3.dot u (Vec3.cross C (wsumVec ps))) * sB +
           iabs (Vec3.dot u (Vec3.cross (wsumVec ps) B)) * sC) := by
        grind
      have hstep2 := Int.mul_le_mul_of_nonneg_left hstep1 hmultL
      grind

end Flt3DCore

#print axioms Flt3DCore.flt3_bound_383
#print axioms Flt3DCore.flt3_bound_382971
#print axioms Flt3DCore.d456_no_empty_octahedron
#print axioms Flt3DCore.cramer_width_bound
#print axioms Flt3DCore.adm_convex_sound
#print axioms Flt3DCore.mink_k3_convex_in_A
#print axioms Flt3DCore.sym_psi_convex_sound
#print axioms Flt3DCore.width_convex_in_A
