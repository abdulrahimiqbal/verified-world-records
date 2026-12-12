/-!
# Infinite Model for Equational Theories E23357 and Dual E23653

Standalone zero-Mathlib Lean 4.36.0 proof resolving the last double-open Order-5
dual pair in `teorth/equational_theories`:

- **E23357**: `∀ x y z, x = ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z))`
- **E23653**: `∀ x y z, x = ((y ◇ z) ◇ x) ◇ (z ◇ (x ◇ z))`

Constructs an explicit countably infinite free-tree `Step/Code` magma `(T, op)`
satisfying `E23357`, and its opposite magma `(T, opDual)` satisfying `E23653`.
Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace E23357Model

/-- Carrier: binary trees with an infinite tower of unary atoms `e, k e, k (k e), ...`. -/
inductive T : Type
  | e : T
  | k : T → T
  | p : T → T → T
  deriving DecidableEq

/-- Tree size. -/
@[simp] def sz : T → Nat
  | .e => 0
  | .k a => sz a + 1
  | .p a b => sz a + sz b + 1

/-- Stratified `CodeN n q s x`: `q ◇ s = x` forced at stage `n` by E23357. -/
def CodeN : Nat → T → T → T → Prop
  | 0, _, _, _ => False
  | n + 1, q, s, x =>
      ∃ y z u t,
        (u = T.p y x ∨ CodeN n y x u) ∧
        (q = T.p u y ∨ CodeN n u y q) ∧
        (t = T.p y z ∨ CodeN n y z t) ∧
        (s = T.p x t ∨ CodeN n x t s)

/-- Stratified `StepN n a b o`: `a ◇ b = o` (raw pair or stage-`n` code). -/
def StepN (n : Nat) (a b o : T) : Prop := o = T.p a b ∨ CodeN n a b o

/-- Stratified `RowN n a r`: `r` appears in the `a`-row at stage `n`. -/
def RowN (n : Nat) (a r : T) : Prop := ∃ z, StepN n a z r

private theorem codeN_mono : ∀ {m n : Nat} {a b o : T}, m ≤ n → CodeN m a b o → CodeN n a b o
  | 0, _, _, _, _, _, h => False.elim h
  | m + 1, n + 1, _, _, _, hle, ⟨y, z, u, t, hu, hq, ht, hs⟩ =>
      have hmn : m ≤ n := Nat.le_of_succ_le_succ hle
      ⟨y, z, u, t,
        hu.imp id (codeN_mono hmn),
        hq.imp id (codeN_mono hmn),
        ht.imp id (codeN_mono hmn),
        hs.imp id (codeN_mono hmn)⟩
  | _ + 1, 0, _, _, _, hle, _ => False.elim (Nat.not_succ_le_zero _ hle)

private theorem stepN_mono {m n : Nat} {a b o : T} (hle : m ≤ n) (h : StepN m a b o) :
    StepN n a b o :=
  h.imp id (codeN_mono hle)

private theorem rowN_mono {m n : Nat} {a r : T} (hle : m ≤ n) : RowN m a r → RowN n a r
  | ⟨z, hz⟩ => ⟨z, stepN_mono hle hz⟩

/-- Structural shape of a `q_hit` witness pair `Code a b o1 ∧ Code o1 a o2`. -/
def CoaProp (a b o1 o2 : T) : Prop :=
  ∃ c Lo1 Ro1 rb,
    a = T.p o2 c ∧
    o2 = T.p c o1 ∧
    o1 = T.p Lo1 Ro1 ∧
    (Lo1 = c ∨ Ro1 = c) ∧
    sz c < sz o1 ∧
    b = T.p o1 rb

/-- Branch A of the `u_hit + s_hit` dichotomy. -/
def UhShA (y x u s : T) : Prop :=
  ∃ Ly Ry Lu,
    y = T.p Ly Ry ∧
    u = T.p Lu s ∧
    x = T.p u Lu ∧
    (Lu = Ly ∨ Lu = Ry) ∧
    Lu ≠ T.p s s

/-- Branch B of the `u_hit + s_hit` dichotomy. -/
def UhShB (M : Nat) (x u s : T) : Prop :=
  ∃ Ru, u = T.p s Ru ∧ s = T.p Ru x ∧ CodeN M x u s

/-- Complete `u_hit + s_hit` dichotomy at stage `M` (including `¬ RowN M y s`). -/
def UhShProp (M : Nat) (y x u s : T) : Prop :=
  (UhShA y x u s ∨ UhShB M x u s) ∧ ¬ RowN M y s

/--
Simultaneous inductive invariant `Inv M` for stage `M`.
Every field holds vacuously at `M = 0`, and `Inv M → Inv (M + 1)` closes with zero gaps.
-/
structure Inv (M : Nat) : Prop where
  q_atom : ∀ {a b o}, CodeN M a b o → ∃ La Ra, a = T.p La Ra
  no_pp : ∀ {x b o}, ¬ CodeN M (T.p x x) b o
  no_self_arg : ∀ {a o}, ¬ CodeN M a a o
  selfL : ∀ {a b}, ¬ CodeN M a b a
  selfR : ∀ {a b}, ¬ CodeN M a b b
  no_pL : ∀ {o v b}, ¬ CodeN M (T.p o v) b o
  pR_exact : ∀ {La Ra b}, CodeN M (T.p La Ra) b Ra → La = T.p Ra Ra
  code_L_bound : ∀ {a b Lo Ro}, CodeN M a b (T.p Lo Ro) → sz Lo < sz a
  code_LR_bound : ∀ {a b Lo LRo RRo}, CodeN M a b (T.p Lo (T.p LRo RRo)) → sz LRo < sz a
  big_L_exact : ∀ {La Ra b o}, CodeN M (T.p La Ra) b o → sz (T.p La Ra) ≤ sz o →
      ∃ Lo Ro, o = T.p Lo Ro ∧ (Lo = La ∨ Lo = Ra)
  out_pa : ∀ {a b c}, ¬ CodeN M a b (T.p a c)
  out_pb : ∀ {a b c}, ¬ CodeN M a b (T.p b c)
  code_ps_s : ∀ {s c o}, ¬ CodeN M (T.p s c) s o
  code_a_pa : ∀ {a c o}, ¬ CodeN M a (T.p a c) o
  no_puy : ∀ {a o}, ¬ CodeN M a (T.p o a) o
  raw_sand_diff : ∀ {y x s o}, CodeN M (T.p (T.p y x) y) s o → o = x
  super_trich : ∀ {La Ra b o}, CodeN M (T.p La Ra) b o →
      (∃ r, b = T.p o r) ∨ (sz o < sz (T.p La Ra) ∧ sz b < sz La)
  raw_sand_sraw_row : ∀ {y x r}, CodeN M (T.p (T.p y x) y) (T.p x r) x → RowN M y r
  qh_sraw_row : ∀ {La Ra b o rb},
      CodeN M (T.p La Ra) b o →
      CodeN M Ra (T.p (T.p La Ra) La) (T.p La Ra) →
      b = T.p o rb →
      rb = Ra ∨ ∃ r2, rb = T.p (T.p (T.p La Ra) La) r2
  struct3 : ∀ {La Ra b o}, CodeN M (T.p La Ra) b o →
      (La = T.p Ra o ∧
        ((∃ r, b = T.p o r ∧ RowN M Ra r) ∨ (∃ t, RowN M Ra t ∧ CodeN M o t b))) ∨
      (CodeN M Ra o La ∧
        ((∃ r, b = T.p o r ∧ RowN M Ra r) ∨ (∃ t, RowN M Ra t ∧ CodeN M o t b))) ∨
      (∃ ro rb, o = T.p Ra ro ∧ b = T.p o rb ∧ sz La < sz Ra ∧
        (∃ LR RR, Ra = T.p LR RR ∧ (LR = La ∨ RR = La)) ∧
        CodeN M Ra (T.p (T.p La Ra) La) (T.p La Ra) ∧
        CodeN M (T.p (T.p La Ra) La) o Ra ∧
        RowN M La ro ∧
        (rb = Ra ∨ ∃ r2, rb = T.p (T.p (T.p La Ra) La) r2))
  coa_shape : ∀ {a b o1 o2}, CodeN M a b o1 → CodeN M o1 a o2 → CoaProp a b o1 o2
  qh_sh : ∀ {y x u q t s}, CodeN M y x u → CodeN M u y q → RowN M y t → ¬ CodeN M x t s
  no_row_L1 : ∀ {a b1 b2 o r}, CodeN M a b1 o → ¬ CodeN M a b2 (T.p o r)
  no_row_L2 : ∀ {a b1 b2 o r1 r2}, CodeN M a b1 o → ¬ CodeN M a b2 (T.p (T.p o r1) r2)
  uh_sh : ∀ {y x u t s}, CodeN M y x u → RowN M y t → CodeN M x t s → UhShProp M y x u s

private theorem inv_zero : Inv 0 where
  q_atom h := False.elim h
  no_pp h := False.elim h
  no_self_arg h := False.elim h
  selfL h := False.elim h
  selfR h := False.elim h
  no_pL h := False.elim h
  pR_exact h := False.elim h
  code_L_bound h := False.elim h
  code_LR_bound h := False.elim h
  big_L_exact h _ := False.elim h
  out_pa h := False.elim h
  out_pb h := False.elim h
  code_ps_s h := False.elim h
  code_a_pa h := False.elim h
  no_puy h := False.elim h
  raw_sand_diff h := False.elim h
  super_trich h := False.elim h
  raw_sand_sraw_row h := False.elim h
  qh_sraw_row h _ _ := False.elim h
  struct3 h := False.elim h
  coa_shape h _ := False.elim h
  qh_sh h _ _ _ := False.elim h
  no_row_L1 h _ := False.elim h
  no_row_L2 h _ := False.elim h
  uh_sh h _ _ := False.elim h

-- =========================================================================
-- Section 1: Immediate RowN / StepN helpers from `Inv M`
-- =========================================================================

private theorem rowN_ne_self {M : Nat} (hM : Inv M) {a : T} (h : RowN M a a) : False := by
  rcases h with ⟨z, hz | hz⟩
  · have := congrArg sz hz; simp at this; omega
  · exact hM.selfL hz

private theorem rowN_L_le {M : Nat} (hM : Inv M) {a Lo Ro : T}
    (h : RowN M a (T.p Lo Ro)) : sz Lo ≤ sz a := by
  rcases h with ⟨z, hz | hz⟩
  · injection hz with h1 _; subst h1; exact Nat.le_refl _
  · exact Nat.le_of_lt (hM.code_L_bound hz)

private theorem rowN_ne_pL {M : Nat} (hM : Inv M) {a b : T} (h : RowN M (T.p a b) a) : False := by
  rcases h with ⟨z, hz | hz⟩
  · have := congrArg sz hz; simp at this; omega
  · exact hM.no_pL hz

private theorem rowN_pR_exact {M : Nat} (hM : Inv M) {a b : T}
    (h : RowN M (T.p a b) b) : a = T.p b b := by
  rcases h with ⟨z, hz | hz⟩
  · have := congrArg sz hz; simp at this; omega
  · exact hM.pR_exact hz

private theorem rowN_raw_sand {M : Nat} (hM : Inv M) {y x r : T}
    (h : RowN M (T.p (T.p y x) y) r) : (∃ z, r = T.p (T.p (T.p y x) y) z) ∨ r = x := by
  rcases h with ⟨z, hz | hz⟩
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr (hM.raw_sand_diff hz)

private theorem rowN_no_pp {M : Nat} (hM : Inv M) {a r : T}
    (h : RowN M (T.p a a) r) : ∃ z, r = T.p (T.p a a) z := by
  rcases h with ⟨z, hz | hz⟩
  · exact ⟨z, hz⟩
  · exact False.elim (hM.no_pp hz)

private theorem rowN_no_L1 {M : Nat} (hM : Inv M) {a o r : T}
    (h1 : RowN M a o) (h2 : RowN M a (T.p o r)) : False := by
  rcases h1 with ⟨z1, rfl | hc1⟩
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; have := congrArg sz hL; simp at this; omega
    · have hb := hM.code_L_bound hc2; simp at hb; omega
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; subst hL; exact hM.selfL hc1
    · exact hM.no_row_L1 hc1 hc2

private theorem rowN_no_L2 {M : Nat} (hM : Inv M) {a o r1 r2 : T}
    (h1 : RowN M a o) (h2 : RowN M a (T.p (T.p o r1) r2)) : False := by
  rcases h1 with ⟨z1, rfl | hc1⟩
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; have := congrArg sz hL; simp at this; omega
    · have hb := hM.code_L_bound hc2; simp at hb; omega
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; subst hL; exact hM.no_pL hc1
    · exact hM.no_row_L2 hc1 hc2

private theorem rowN_LR_lt {M : Nat} (hM : Inv M) {a Lo LRo RRo : T}
    (h : RowN M a (T.p Lo (T.p LRo RRo))) : Lo = a ∨ sz LRo < sz a := by
  rcases h with ⟨z, heq | hc⟩
  · injection heq with h1 _; exact Or.inl h1
  · exact Or.inr (hM.code_LR_bound hc)

private theorem rowN_big_L {M : Nat} (hM : Inv M) {La Ra r : T}
    (h : RowN M (T.p La Ra) r) (hsz : sz (T.p La Ra) ≤ sz r) :
    ∃ Lr Rr, r = T.p Lr Rr ∧ (Lr = T.p La Ra ∨ Lr = La ∨ Lr = Ra) := by
  rcases h with ⟨z, rfl | hc⟩
  · exact ⟨T.p La Ra, z, rfl, Or.inl rfl⟩
  · rcases hM.big_L_exact hc hsz with ⟨Lr, Rr, rfl, hL⟩
    exact ⟨Lr, Rr, rfl, Or.inr hL⟩

private theorem qh_u_raw_M {M : Nat} (hM : Inv M) {y x u q : T}
    (hu : StepN M y x u) (hq : CodeN M u y q) : CodeN M y x u := by
  rcases hu with rfl | hu
  · exact False.elim (hM.code_ps_s hq)
  · exact hu

private theorem qh_sh_M {M : Nat} (hM : Inv M) {y x u q t s : T}
    (hu : StepN M y x u) (hq : CodeN M u y q) (ht : RowN M y t) : ¬ CodeN M x t s :=
  hM.qh_sh (qh_u_raw_M hM hu hq) hq ht

/-- Mutual exclusivity of `q_hit` and `q_raw` on the same left argument `q`. -/
private theorem no_qh_qraw_M {M : Nat} (hM : Inv M) {y x u q x2 : T}
    (hu : CodeN M y x u) (hq : CodeN M u y q) :
    ∀ La Ra, q = T.p La Ra → ¬ StepN M Ra x2 La := by
  intro La Ra hqeq hstep
  rcases hM.coa_shape hu hq with ⟨c, Lu, Ru, _, _, hq_cu, hu_eq, hLR, hc_lt, _⟩
  have h1 := hqeq.symm.trans hq_cu
  injection h1 with hLa hRa
  subst hLa; subst hRa
  rcases hstep with heq | hc
  · have := congrArg sz heq; simp at this; omega
  · rw [hu_eq] at hc
    rcases hLR with rfl | rfl
    · exact hM.no_pL hc
    · have hLu := hM.pR_exact hc
      subst hLu
      have hq_c := hM.raw_sand_diff (hu_eq ▸ hq)
      rw [hq_cu] at hq_c
      have := congrArg sz hq_c; simp at this; omega

/-- Helper: `CodeN M (T.p La Ra) b o` cannot be both `raw_sand` and `u_hit`. -/
private theorem no_raw_and_uh_M {M : Nat} (hM : Inv M) {La Ra o1 o2 : T}
    (h1 : La = T.p Ra o1) (h2 : CodeN M Ra o2 La) : False := by
  subst h1; exact hM.out_pa h2

-- =========================================================================
-- Section 2: Unary invariants at stage `M + 1`
-- =========================================================================

private theorem step_q_atom {M : Nat} (hM : Inv M) {a b o : T}
    (h : CodeN (M + 1) a b o) : ∃ La Ra, a = T.p La Ra := by
  rcases h with ⟨y, _, u, _, hu, rfl | hq, _, _⟩
  · exact ⟨u, y, rfl⟩
  · rcases hM.coa_shape (qh_u_raw_M hM hu hq) hq with ⟨c, _, _, _, _, ha_eq, _, _, _, _⟩
    exact ⟨c, u, ha_eq⟩

private theorem step_struct3 {M : Nat} (hM : Inv M) {La Ra b o : T}
    (h : CodeN (M + 1) (T.p La Ra) b o) :
    (La = T.p Ra o ∧
      ((∃ r, b = T.p o r ∧ RowN M Ra r) ∨ (∃ t, RowN M Ra t ∧ CodeN M o t b))) ∨
    (CodeN M Ra o La ∧
      ((∃ r, b = T.p o r ∧ RowN M Ra r) ∨ (∃ t, RowN M Ra t ∧ CodeN M o t b))) ∨
    (∃ ro rb, o = T.p Ra ro ∧ b = T.p o rb ∧ sz La < sz Ra ∧
      (∃ LR RR, Ra = T.p LR RR ∧ (LR = La ∨ RR = La)) ∧
      CodeN M Ra (T.p (T.p La Ra) La) (T.p La Ra) ∧
      CodeN M (T.p (T.p La Ra) La) o Ra ∧
      RowN M La ro ∧
      (rb = Ra ∨ ∃ r2, rb = T.p (T.p (T.p La Ra) La) r2)) := by
  rcases h with ⟨y, z, u, t, hu, hq, ht, hs⟩
  have hrow : RowN M y t := ⟨z, ht⟩
  rcases hq with hq_eq | hq_c
  · injection hq_eq with hu_eq hy_eq
    subst hu_eq; subst hy_eq
    rcases hu with hu_eq | hu_c
    · left
      refine ⟨hu_eq, ?_⟩
      rcases hs with rfl | hs_c
      · exact Or.inl ⟨t, rfl, hrow⟩
      · exact Or.inr ⟨t, hrow, hs_c⟩
    · right; left
      refine ⟨hu_c, ?_⟩
      rcases hs with rfl | hs_c
      · exact Or.inl ⟨t, rfl, hrow⟩
      · exact Or.inr ⟨t, hrow, hs_c⟩
  · right; right
    have hu_c : CodeN M y o u := qh_u_raw_M hM hu hq_c
    rcases hs with rfl | hs_c
    · rcases hM.coa_shape hu_c hq_c with ⟨c, Lu, Ru, ro, hy_eq, hq_eq, hu_eq, hLR, hc_lt, ho_eq⟩
      injection hq_eq with hc_eq hu_Ra
      subst hc_eq; subst hu_Ra
      subst hy_eq
      have hro_row : RowN M La ro := hM.raw_sand_sraw_row (ho_eq ▸ hu_c)
      have ht_cases : t = Ra ∨ ∃ r2, t = T.p (T.p (T.p La Ra) La) r2 := by
        rcases rowN_raw_sand hM hrow with ⟨r2, rfl⟩ | rfl
        · exact Or.inr ⟨r2, rfl⟩
        · exact Or.inl rfl
      exact ⟨ro, t, ho_eq, rfl, hc_lt, ⟨Lu, Ru, hu_eq, hLR⟩, hq_c, hu_c, hro_row, ht_cases⟩
    · exact False.elim (hM.qh_sh hu_c hq_c hrow hs_c)

private theorem step_super_trich {M : Nat} (hM : Inv M) {La Ra b o : T}
    (h : CodeN (M + 1) (T.p La Ra) b o) :
    (∃ r, b = T.p o r) ∨ (sz o < sz (T.p La Ra) ∧ sz b < sz La) := by
  rcases step_struct3 hM h with
    ⟨rfl, ⟨r, rfl, _⟩ | ⟨t, ht, hs⟩⟩ |
    ⟨hu, ⟨r, rfl, _⟩ | ⟨t, ht, hs⟩⟩ |
    ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
  · exact Or.inl ⟨r, rfl⟩
  · right
    refine ⟨by simp; omega, ?_⟩
    rcases hM.q_atom hs with ⟨Lo, Ro, ho_eq⟩
    rw [ho_eq] at hs
    rcases hM.super_trich hs with ⟨r2, ht_eq⟩ | ⟨hs_lt, _⟩
    · rw [ht_eq] at ht
      have hle := rowN_L_le hM ht
      simp; omega
    · rw [← ho_eq] at hs_lt
      simp; omega
  · exact Or.inl ⟨r, rfl⟩
  · right
    rcases (hM.uh_sh hu ht hs).1 with
      ⟨Ly, Ry, Lu, hRa, hu_eq, ho_eq, hLu, _⟩ |
      ⟨Ru, hu_eq, hb_eq, _⟩
    · have hLu_lt : sz Lu < sz Ra := by
        rw [hRa]; rcases hLu with rfl | rfl <;> simp <;> omega
      rw [ho_eq, hu_eq]; simp; omega
    · rw [hu_eq, hb_eq]; simp; omega
  · exact Or.inl ⟨rb, rfl⟩

private theorem step_code_L_bound {M : Nat} (hM : Inv M) {a b Lo Ro : T}
    (h : CodeN (M + 1) a b (T.p Lo Ro)) : sz Lo < sz a := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h with
    ⟨rfl, _⟩ |
    ⟨hu, _⟩ |
    ⟨ro, _, ho_eq, _, _, _, _, _, _, _⟩
  · simp; omega
  · rcases hM.q_atom hu with ⟨Ly, Ry, hRa⟩
    rw [hRa] at hu
    rcases hM.super_trich hu with ⟨r, ho_eq⟩ | ⟨_, hbo_lt⟩
    · injection ho_eq with h1 _; subst h1; simp; omega
    · rw [hRa]; simp at hbo_lt ⊢; omega
  · injection ho_eq with h1 _; subst h1; simp; omega

private theorem step_big_L_exact {M : Nat} (hM : Inv M) {La Ra b o : T}
    (h : CodeN (M + 1) (T.p La Ra) b o) (hge : sz (T.p La Ra) ≤ sz o) :
    ∃ Lo Ro, o = T.p Lo Ro ∧ (Lo = La ∨ Lo = Ra) := by
  rcases step_struct3 hM h with
    ⟨rfl, _⟩ |
    ⟨hu, _⟩ |
    ⟨ro, _, rfl, _, _, _, _, _, _, _⟩
  · simp at hge; omega
  · rcases hM.q_atom hu with ⟨Ly, Ry, hRa⟩
    rw [hRa] at hu
    rcases hM.super_trich hu with ⟨r, rfl⟩ | ⟨_, hbo_lt⟩
    · exact ⟨La, r, rfl, Or.inl rfl⟩
    · rw [hRa] at hge; simp at hge hbo_lt; omega
  · exact ⟨Ra, ro, rfl, Or.inr rfl⟩

private theorem step_code_LR_bound {M : Nat} (hM : Inv M) {a b Lo LRo RRo : T}
    (h : CodeN (M + 1) a b (T.p Lo (T.p LRo RRo))) : sz LRo < sz a := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h with
    ⟨rfl, _⟩ |
    ⟨hu, _⟩ |
    ⟨ro, _, ho_eq, _, _, _, _, _, hro_row, _⟩
  · simp; omega
  · rcases hM.q_atom hu with ⟨Ly, Ry, hRa⟩
    rw [hRa] at hu
    rcases hM.super_trich hu with ⟨r, ho_eq⟩ | ⟨_, hbo_lt⟩
    · injection ho_eq with h1 h2
      subst h1; subst h2
      rcases hM.struct3 hu with
        ⟨_, ⟨r2, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
        ⟨_, ⟨r2, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
        ⟨ro', rb, hLa_eq, heq, hLy_lt, _, _, _, _, hrb_cases⟩
      · injection heq with _ hr2; subst hr2
        have hle := rowN_L_le hM hrow
        rw [hRa]; simp; omega
      · exact False.elim (hM.out_pa hs)
      · injection heq with _ hr2; subst hr2
        have hle := rowN_L_le hM hrow
        rw [hRa]; simp; omega
      · exact False.elim (hM.out_pa hs)
      · injection heq with _ hr2; subst hr2
        rcases hrb_cases with hEq | ⟨r2, hEq⟩
        · have h1 := congrArg sz hEq; rw [hRa]; simp at h1 ⊢; omega
        · injection hEq with hLR _
          subst hLR
          have h1 := congrArg sz hLa_eq
          rw [hRa]; simp at h1 ⊢; omega
    · rw [hRa]; simp at hbo_lt ⊢; omega
  · injection ho_eq with _ h2; subst h2
    have hle := rowN_L_le hM hro_row
    simp; omega

private theorem step_selfL {M : Nat} (hM : Inv M) {a b : T}
    (h : CodeN (M + 1) a b a) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h with
    ⟨hLa, _⟩ | ⟨hu, _⟩ | ⟨ro, _, ho_eq, _, hc_lt, _, _, _, _, _⟩
  · have := congrArg sz hLa; simp at this; omega
  · exact hM.no_puy hu
  · injection ho_eq with h1 _; subst h1; omega

private theorem step_selfR {M : Nat} (hM : Inv M) {a b : T}
    (h : CodeN (M + 1) a b b) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h with
    ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
    ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, _⟩
  · have := congrArg sz heq; simp at this; omega
  · exact hM.selfL hs
  · have := congrArg sz heq; simp at this; omega
  · exact hM.selfL hs
  · have := congrArg sz heq; simp at this; omega

private theorem step_out_pa {M : Nat} (hM : Inv M) {a b c : T}
    (h : CodeN (M + 1) a b (T.p a c)) : False := by
  have hb := step_code_L_bound hM h; omega

private theorem step_no_pL {M : Nat} (hM : Inv M) {o v b : T}
    (h : CodeN (M + 1) (T.p o v) b o) : False := by
  rcases step_struct3 hM h with
    ⟨hLa, _⟩ | ⟨hu, _⟩ | ⟨ro, _, ho_eq, _, hc_lt, _, _, _, _, _⟩
  · have := congrArg sz hLa; simp at this; omega
  · exact hM.selfR hu
  · have := congrArg sz ho_eq; simp at this; omega

private theorem step_no_pp {M : Nat} (hM : Inv M) {x b o : T}
    (h : CodeN (M + 1) (T.p x x) b o) : False := by
  rcases step_struct3 hM h with
    ⟨hLa, _⟩ | ⟨hu, _⟩ | ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
  · have := congrArg sz hLa; simp at this; omega
  · exact hM.selfL hu
  · omega

private theorem step_no_self_arg {M : Nat} (hM : Inv M) {a o : T}
    (h : CodeN (M + 1) a a o) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_super_trich hM h with ⟨r, heq⟩ | ⟨_, hlt⟩
  · injection heq with h1 _; subst h1; exact step_no_pL hM h
  · simp at hlt; omega

private theorem step_pR_exact {M : Nat} (hM : Inv M) {La Ra b : T}
    (h : CodeN (M + 1) (T.p La Ra) b Ra) : La = T.p Ra Ra := by
  rcases step_struct3 hM h with
    ⟨hLa, _⟩ | ⟨hu, _⟩ | ⟨ro, _, ho_eq, _, _, _, _, _, _, _⟩
  · exact hLa
  · exact False.elim (hM.no_self_arg hu)
  · have := congrArg sz ho_eq; simp at this; omega

private theorem step_out_pb {M : Nat} (hM : Inv M) {a b c : T}
    (h : CodeN (M + 1) a b (T.p b c)) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_super_trich hM h with ⟨r, heq⟩ | ⟨_, hlt⟩
  · have := congrArg sz heq; simp at this; omega
  · have hb := step_code_L_bound hM h
    -- Wait: sz b < sz La doesn't directly contradict sz b < sz (T.p La Ra), need struct3!
    rcases step_struct3 hM h with
      ⟨rfl, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
      ⟨hu, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
      ⟨_, rb, _, heq, _, _, _, _, _, _⟩
    · have := congrArg sz heq; simp at this; omega
    · exact hM.no_pL hs
    · have := congrArg sz heq; simp at this; omega
    · exact hM.no_pL hs
    · have := congrArg sz heq; simp at this; omega

private theorem step_code_ps_s {M : Nat} (hM : Inv M) {s c o : T}
    (h : CodeN (M + 1) (T.p s c) s o) : False := by
  rcases step_struct3 hM h with
    ⟨rfl, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu, ⟨r, rfl, _⟩ | ⟨_, _, hs⟩⟩ |
    ⟨ro, rb, rfl, heq, hc_lt, _, _, _, _, _⟩
  · injection heq with h1 h2; subst h1; subst h2; exact rowN_ne_self hM hrow
  · rcases step_super_trich hM h with ⟨r, heq⟩ | ⟨_, hlt⟩
    · injection heq with h1 _; subst h1; exact hM.out_pa hs
    · omega
  · exact hM.out_pb hu
  · rcases step_super_trich hM h with ⟨r, rfl⟩ | ⟨_, hlt⟩
    · exact hM.out_pb hu
    · omega
  · have := congrArg sz heq; simp at this; omega

private theorem step_code_a_pa {M : Nat} (hM : Inv M) {a c o : T}
    (h : CodeN (M + 1) a (T.p a c) o) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_super_trich hM h with ⟨r, heq⟩ | ⟨_, hlt⟩
  · injection heq with h1 _; subst h1; exact step_selfL hM h
  · simp at hlt; omega

private theorem step_no_puy {M : Nat} (hM : Inv M) {a o : T}
    (h : CodeN (M + 1) a (T.p o a) o) : False := by
  rcases step_q_atom hM h with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h with
    ⟨rfl, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, hrb⟩
  · injection heq with _ h2; subst h2; have hL := rowN_L_le hM hrow; simp at hL; omega
  · exact hM.out_pa hs
  · injection heq with _ h2; subst h2; exact rowN_no_L1 hM ⟨o, Or.inr hu⟩ hrow
  · exact hM.out_pa hs
  · injection heq with _ h2; subst h2
    rcases hrb with hEq | ⟨r2, hEq⟩
    · have hsz := congrArg sz hEq; simp only [sz] at hsz; omega
    · have hsz := congrArg sz hEq; simp only [sz] at hsz; omega

private theorem step_raw_sand_diff {M : Nat} (hM : Inv M) {y x s o : T}
    (h : CodeN (M + 1) (T.p (T.p y x) y) s o) : o = x := by
  rcases step_struct3 hM h with
    ⟨hLa, _⟩ | ⟨hu, _⟩ | ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
  · injection hLa with _ h2; exact h2.symm
  · exact False.elim (hM.out_pa hu)
  · simp at hc_lt; omega

private theorem step_raw_sand_sraw_row {M : Nat} (hM : Inv M) {y x r : T}
    (h : CodeN (M + 1) (T.p (T.p y x) y) (T.p x r) x) : RowN (M + 1) y r := by
  rcases step_struct3 hM h with
    ⟨_, ⟨r2, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu, _⟩ |
    ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
  · injection heq with _ hr; subst hr; exact rowN_mono (Nat.le_succ M) hrow
  · exact False.elim (hM.out_pa hs)
  · exact False.elim (hM.out_pa hu)
  · simp at hc_lt; omega

private theorem step_qh_sraw_row {M : Nat} (hM : Inv M) {La Ra b o rb : T}
    (h : CodeN (M + 1) (T.p La Ra) b o)
    (hq : CodeN (M + 1) Ra (T.p (T.p La Ra) La) (T.p La Ra))
    (hb : b = T.p o rb) :
    rb = Ra ∨ ∃ r2, rb = T.p (T.p (T.p La Ra) La) r2 := by
  rcases step_struct3 hM h with
    ⟨rfl, _⟩ |
    ⟨hu, _⟩ |
    ⟨_, rb', _, hb', _, _, _, _, _, hrb'⟩
  · have hL := step_code_L_bound hM hq; simp at hL; omega
  · -- hu : CodeN M Ra o La AND hq : CodeN (M+1) Ra (T.p (T.p La Ra) La) (T.p La Ra)
    -- Wait: sz La < sz Ra from step_code_L_bound hM hq!
    -- Even better: hq has o_hq = T.p La Ra, so sz Ra < sz (T.p La Ra),
    -- by step_big_L_exact on hq: La = L(Ra) ∨ La = R(Ra)!
    -- If La = L(Ra): hu violates hM.no_pL!
    -- If La = R(Ra): hu gives L(Ra) = T.p La La (hM.pR_exact), so Ra is raw sand of (La, La),
    -- then step_raw_sand_diff on hq gives T.p La Ra = La, impossible!
    rcases step_q_atom hM hq with ⟨LR, RR, hRa⟩
    rw [hRa] at hu hq
    rcases step_big_L_exact hM hq (by simp; omega) with ⟨Lo, Ro, heq, hLR⟩
    injection heq with hLo _; subst hLo
    rcases hLR with rfl | rfl
    · exact False.elim (hM.no_pL hu)
    · have hLR_eq := hM.pR_exact hu
      subst hLR_eq
      have hbad := step_raw_sand_diff hM hq
      have := congrArg sz hbad; simp at this; omega
  · have h1 := hb.symm.trans hb'
    injection h1 with _ h2; subst h2; exact hrb'

-- =========================================================================
-- Section 3: Pairwise invariants at stage `M + 1`
--   (no_row_L1, no_row_L2, coa_shape, qh_sh)
-- =========================================================================

/-- `u_hit` and `q_hit` are mutually exclusive on the same `T.p La Ra`. -/
private theorem no_uh_and_qh_M {M : Nat} (hM : Inv M) {La Ra o1 : T}
    (hu : CodeN M Ra o1 La)
    (hq : CodeN M Ra (T.p (T.p La Ra) La) (T.p La Ra))
    (hLR : ∃ LR RR, Ra = T.p LR RR ∧ (LR = La ∨ RR = La)) : False := by
  rcases hLR with ⟨LR, RR, rfl, rfl | rfl⟩
  · exact hM.no_pL hu
  · have hLR_eq := hM.pR_exact hu
    subst hLR_eq
    have hbad := hM.raw_sand_diff hq
    have := congrArg sz hbad; simp at this; omega

/-- Helper: if `CodeN M a b1 o` and `CodeN M a b2 o` are both `sh` on non-raw-sand `a`,
    then `b1 = b2`. -/
private theorem uh_sh_same_b_M {M : Nat} (hM : Inv M) {La Ra b1 b2 o : T}
    (h1 : CodeN M (T.p La Ra) b1 o) (h2 : CodeN M (T.p La Ra) b2 o)
    (hns1 : ∀ r, b1 ≠ T.p o r) (hns2 : ∀ r, b2 ≠ T.p o r)
    (hnraw : La ≠ T.p Ra o) : b1 = b2 := by
  have extract : ∀ {b}, CodeN M (T.p La Ra) b o → (∀ r, b ≠ T.p o r) →
      UhShA Ra o La b ∨ UhShB M o La b := by
    intro b hb hns
    rcases hM.struct3 hb with
      ⟨hLa, _⟩ |
      ⟨hu, ⟨r, rfl, _⟩ | ⟨t, ht, hs⟩⟩ |
      ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
    · exact False.elim (hnraw hLa)
    · exact False.elim (hns r rfl)
    · exact (hM.uh_sh hu ht hs).1
    · exact False.elim (hns rb rfl)
  rcases extract h1 hns1 with
    ⟨_, _, Lu1, _, hLa1, ho1, _, _⟩ | ⟨Ru1, hLa1, hb1, _⟩
  · rcases extract h2 hns2 with
      ⟨_, _, Lu2, _, hLa2, _, _, _⟩ | ⟨Ru2, hLa2, hb2, _⟩
    · have h := hLa1.symm.trans hLa2; injection h
    · have hsz1 := congrArg sz ho1; have hsz2 := congrArg sz hb2
      have hsz3 := congrArg sz hLa2; simp at hsz1 hsz2 hsz3; omega
  · rcases extract h2 hns2 with
      ⟨_, _, Lu2, _, hLa2, ho2, _, _⟩ | ⟨Ru2, hLa2, hb2, _⟩
    · have hsz1 := congrArg sz hb1; have hsz2 := congrArg sz ho2
      have hsz3 := congrArg sz hLa1; simp at hsz1 hsz2 hsz3; omega
    · have h := hLa1.symm.trans hLa2; injection h

/-- Helper: `CodeN M a o La ∧ CodeN M a (T.p o r) La` is impossible! -/
private theorem no_same_out_arg_L1_M {M : Nat} (hM : Inv M) {Ra La o r : T}
    (hu1 : CodeN M Ra o La) (hu2 : CodeN M Ra (T.p o r) La) : False := by
  rcases hM.q_atom hu2 with ⟨Ly, Ry, rfl⟩
  rcases hM.struct3 hu2 with
    ⟨hLy, ⟨r2, heq, _⟩ | ⟨t2, _, hs2⟩⟩ |
    ⟨hu2', ⟨r2, heq, _⟩ | ⟨t2, ht2, hs2⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, _⟩
  · injection heq with hLa _; subst hLa; exact hM.selfR hu1
  · rcases hM.struct3 hu1 with
      ⟨_, ⟨r1, rfl, _⟩ | ⟨t1, _, hs1⟩⟩ |
      ⟨hu1', _⟩ |
      ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
    · have hb := hM.code_L_bound hs2; simp at hb; omega
    · exact hM.no_row_L1 hs1 hs2
    · exact no_raw_and_uh_M hM hLy hu1'
    · rw [hLy] at hc_lt; simp at hc_lt; omega
  · injection heq with hLa _; subst hLa; exact hM.selfR hu1
  · have hnraw : Ly ≠ T.p Ry La := fun heq => no_raw_and_uh_M hM heq hu2'
    by_cases hs1 : ∃ r1, o = T.p La r1
    · rcases hs1 with ⟨r1, rfl⟩
      rcases (hM.uh_sh hu2' ht2 hs2).1 with
        ⟨_, _, Lu, _, hLy, hLa, _, _⟩ | ⟨Ru, hLy, ho, hcode⟩
      · have h1 := congrArg sz hLy; have h2 := congrArg sz hLa; simp at h1 h2; omega
      · have hb := hM.code_L_bound hcode; simp at hb; omega
    · have hns1 : ∀ r1, o ≠ T.p La r1 := fun r1 h => hs1 ⟨r1, h⟩
      have hns2 : ∀ r2, T.p o r ≠ T.p La r2 := fun r2 h => by
        rcases (hM.uh_sh hu2' ht2 hs2).1 with
          ⟨_, _, Lu, _, hLy, hLa, _, _⟩ | ⟨Ru, hLy, ho, hcode⟩
        · have h1 := congrArg sz hLy; have h2 := congrArg sz hLa; have h3 := congrArg sz h
          simp at h1 h2 h3; omega
        · injection h with h1 _; subst h1; exact hM.out_pa hcode
      have heq := uh_sh_same_b_M hM hu1 hu2 hns1 hns2 hnraw
      have := congrArg sz heq; simp at this; omega
  · injection heq with hLa _; subst hLa; exact hM.selfR hu1

private theorem step_no_row_L1 {M : Nat} (hM : Inv M) {a b1 b2 o r : T}
    (h1 : CodeN (M + 1) a b1 o) (h2 : CodeN (M + 1) a b2 (T.p o r)) : False := by
  rcases step_q_atom hM h1 with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h1 with
    ⟨hLa1, _⟩ |
    ⟨hu1, _⟩ |
    ⟨ro1, _, ho1, _, hc1, hLR1, hq1, _, _, _⟩
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, hc2, _, _, _, _, _⟩
    · have h := hLa1.symm.trans hLa2; injection h with _ heq
      have := congrArg sz heq; simp at this; omega
    · exact no_raw_and_uh_M hM hLa1 hu2
    · rw [hLa1] at hc2; simp at hc2; omega
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, _, hLR2, hq2, _, _, _⟩
    · exact no_raw_and_uh_M hM hLa2 hu1
    · exact no_same_out_arg_L1_M hM hu1 hu2
    · exact no_uh_and_qh_M hM hu1 hq2 hLR2
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨ro2, _, ho2, _, _, _, _, _, _, _⟩
    · rw [hLa2] at hc1; simp at hc1; omega
    · exact no_uh_and_qh_M hM hu2 hq1 hLR1
    · injection ho2 with h1' _; subst h1'
      have := congrArg sz ho1; simp at this; omega

/-- Helper: `CodeN M a o La ∧ CodeN M a (T.p (T.p o r1) r2) La` is impossible! -/
private theorem no_same_out_arg_L2_M {M : Nat} (hM : Inv M) {Ra La o r1 r2 : T}
    (hu1 : CodeN M Ra o La) (hu2 : CodeN M Ra (T.p (T.p o r1) r2) La) : False := by
  have kill_sraw : La = T.p o r1 → False := by
    intro hLa; subst hLa
    rcases hM.q_atom hu1 with ⟨Ly, Ry, rfl⟩
    rcases hM.struct3 hu1 with
      ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
      ⟨hu1', ⟨r, heq, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
      ⟨_, rb, _, heq, _, _, _, _, _, _⟩
    · have := congrArg sz heq; simp at this; omega
    · exact hM.no_pL hs
    · have := congrArg sz heq; simp at this; omega
    · rcases (hM.uh_sh hu1' ht1 hs1).1 with
        ⟨_, _, Lu, _, hLy, hLa, _, _⟩ | ⟨Ru, hLy, ho, _⟩
      · injection hLa with ho_eq _; rw [hLy] at ho_eq
        have := congrArg sz ho_eq; simp at this; omega
      · have := congrArg sz ho; simp at this; omega
    · have := congrArg sz heq; simp at this; omega
  rcases hM.q_atom hu2 with ⟨Ly, Ry, rfl⟩
  rcases hM.struct3 hu2 with
    ⟨hLy, ⟨r', heq, _⟩ | ⟨t2, _, hs2⟩⟩ |
    ⟨hu2', ⟨r', heq, _⟩ | ⟨t2, ht2, hs2⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, _⟩
  · injection heq with hLa _; exact kill_sraw hLa.symm
  · rcases hM.struct3 hu1 with
      ⟨_, ⟨r, rfl, _⟩ | ⟨t1, _, hs1⟩⟩ |
      ⟨hu1', _⟩ |
      ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
    · have hb := hM.code_L_bound hs2; simp at hb; omega
    · exact hM.no_row_L2 hs1 hs2
    · exact no_raw_and_uh_M hM hLy hu1'
    · rw [hLy] at hc_lt; simp at hc_lt; omega
  · injection heq with hLa _; exact kill_sraw hLa.symm
  · have hnraw : Ly ≠ T.p Ry La := fun heq => no_raw_and_uh_M hM heq hu2'
    by_cases hs1 : ∃ r, o = T.p La r
    · rcases hs1 with ⟨r, rfl⟩
      rcases (hM.uh_sh hu2' ht2 hs2).1 with
        ⟨_, _, Lu, _, hLy, hLa, _, _⟩ | ⟨Ru, hLy, ho, hcode⟩
      · have h1 := congrArg sz hLy; have h2 := congrArg sz hLa; simp at h1 h2; omega
      · have hb := hM.code_L_bound hcode; simp at hb; omega
    · have hns1 : ∀ r, o ≠ T.p La r := fun r h => hs1 ⟨r, h⟩
      have hns2 : ∀ r, T.p (T.p o r1) r2 ≠ T.p La r := fun r h => by
        injection h with hLa _; exact kill_sraw hLa.symm
      have heq := uh_sh_same_b_M hM hu1 hu2 hns1 hns2 hnraw
      have := congrArg sz heq; simp at this; omega
  · injection heq with hLa _; exact kill_sraw hLa.symm

private theorem step_no_row_L2 {M : Nat} (hM : Inv M) {a b1 b2 o r1 r2 : T}
    (h1 : CodeN (M + 1) a b1 o) (h2 : CodeN (M + 1) a b2 (T.p (T.p o r1) r2)) : False := by
  rcases step_q_atom hM h1 with ⟨La, Ra, rfl⟩
  rcases step_struct3 hM h1 with
    ⟨hLa1, _⟩ |
    ⟨hu1, _⟩ |
    ⟨ro1, _, ho1, _, hc1, hLR1, hq1, _, _, _⟩
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, hc2, _, _, _, _, _⟩
    · have h := hLa1.symm.trans hLa2; injection h with _ heq
      have := congrArg sz heq; simp at this; omega
    · exact no_raw_and_uh_M hM hLa1 hu2
    · rw [hLa1] at hc2; simp at hc2; omega
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, _, hLR2, hq2, _, _, _⟩
    · exact no_raw_and_uh_M hM hLa2 hu1
    · exact no_same_out_arg_L2_M hM hu1 hu2
    · exact no_uh_and_qh_M hM hu1 hq2 hLR2
  · rcases step_struct3 hM h2 with
      ⟨hLa2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨ro2, _, ho2, _, _, _, _, _, _, _⟩
    · rw [hLa2] at hc1; simp at hc1; omega
    · exact no_uh_and_qh_M hM hu2 hq1 hLR1
    · injection ho2 with h1' _
      have hsz1 := congrArg sz h1'; have hsz2 := congrArg sz ho1; simp at hsz1 hsz2; omega

/-- Helper: `step_rowN_no_L1` at stage `M + 1` (needed by `step_coa_shape` and Section 4). -/
private theorem step_rowN_no_L1 {M : Nat} (hM : Inv M) {a o r : T}
    (h1 : RowN (M + 1) a o) (h2 : RowN (M + 1) a (T.p o r)) : False := by
  rcases h1 with ⟨z1, rfl | hc1⟩
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; have := congrArg sz hL; simp at this; omega
    · have hb := step_code_L_bound hM hc2; simp at hb; omega
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; subst hL; exact step_selfL hM hc1
    · exact step_no_row_L1 hM hc1 hc2

private theorem step_rowN_no_L2 {M : Nat} (hM : Inv M) {a o r1 r2 : T}
    (h1 : RowN (M + 1) a o) (h2 : RowN (M + 1) a (T.p (T.p o r1) r2)) : False := by
  rcases h1 with ⟨z1, rfl | hc1⟩
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; have := congrArg sz hL; simp at this; omega
    · have hb := step_code_L_bound hM hc2; simp at hb; omega
  · rcases h2 with ⟨z2, heq | hc2⟩
    · injection heq with hL _; subst hL; exact step_no_pL hM hc1
    · exact step_no_row_L2 hM hc1 hc2

/-- Helper for `step_coa_shape`: `h1` cannot be `u_hit` when `h2` is `s_raw` (`a = T.p o2 c`). -/
private theorem coa_no_uh1 {M : Nat} (hM : Inv M) {c o1 o2 : T}
    (hu1 : CodeN M c o1 o2) (h2 : CodeN (M + 1) o1 (T.p o2 c) o2) : False := by
  rcases step_q_atom hM h2 with ⟨Lo1, Ro1, rfl⟩
  rcases step_struct3 hM h2 with
    ⟨hLo1, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu2, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨ro2, rb, ho2, heq, hc2_lt, _, hq2, _, _, hrb2⟩
  · injection heq with _ hc_eq; subst hc_eq
    rcases hM.q_atom hu1 with ⟨Lc, Rc, hc_def⟩
    rw [hc_def] at hu1
    rcases hM.struct3 hu1 with
      ⟨_, ⟨r1, ho1_eq, _⟩ | ⟨_, _, hs1⟩⟩ |
      ⟨hu1', ⟨r1, ho1_eq, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
      ⟨_, rb1, _, ho1_eq, _, _, _, _, _, _⟩
    · injection ho1_eq with h1 _; rw [hLo1] at h1; have := congrArg sz h1; simp at this; omega
    · have hb := hM.code_L_bound hs1; rw [hLo1] at hb; simp at hb; omega
    · injection ho1_eq with h1 _; rw [hLo1] at h1; have := congrArg sz h1; simp at this; omega
    · rcases (hM.uh_sh hu1' ht1 hs1).1 with
        ⟨_, _, Lu, _, hLc, ho2_eq, _, _⟩ | ⟨Ru, hLc, ho1_eq, hcode⟩
      · have h1 := congrArg sz hLc; have h2' := congrArg sz ho2_eq
        rw [hLo1] at h1; simp at h1 h2'; omega
      · injection ho1_eq with _ hRo1; subst hRo1
        have hb := hM.code_L_bound hcode; rw [hLo1] at hb; simp at hb; omega
    · injection ho1_eq with h1 _; rw [hLo1] at h1; have := congrArg sz h1; simp at this; omega
  · exact hM.out_pa hs
  · injection heq with _ hc_eq; subst hc_eq
    rcases hM.q_atom hu1 with ⟨Lc, Rc, hc_def⟩
    rw [hc_def] at hu1
    rcases hM.struct3 hu1 with
      ⟨_, ⟨r1, ho1_eq, _⟩ | ⟨_, _, hs1⟩⟩ |
      ⟨hu1', ⟨r1, ho1_eq, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
      ⟨_, rb1, _, ho1_eq, _, _, _, _, _, _⟩
    · injection ho1_eq with h1 _; subst h1; exact hM.selfR hu2
    · have hb := hM.code_L_bound hs1
      have hL := rowN_L_le hM (hc_def ▸ hrow)
      rcases hM.super_trich hu1 with ⟨r1, ho1_eq⟩ | ⟨_, ho1_lt⟩
      · injection ho1_eq with h1 _; subst h1; exact hM.selfR hu2
      · simp at ho1_lt; omega
    · injection ho1_eq with h1 _; subst h1; exact hM.selfR hu2
    · rcases (hM.uh_sh hu1' ht1 hs1).1 with
        ⟨_, _, Lu, _, hLc, ho2_eq, _, _⟩ | ⟨Ru, hLc, ho1_eq, _⟩
      · rcases hM.q_atom hu2 with ⟨Ly2, Ry2, hRo1⟩
        rw [hRo1] at hu2
        rcases hM.super_trich hu2 with ⟨r2, ho2_eq'⟩ | ⟨_, ho2_lt⟩
        · have h := ho2_eq.symm.trans ho2_eq'; injection h with hLc_Lo1 _
          have h1 := congrArg sz hLc; rw [hLc_Lo1] at h1; simp at h1; omega
        · have h1 := congrArg sz hLc; have h2' := congrArg sz ho2_eq
          rw [hRo1] at h1; simp at h1 h2' ho2_lt; omega
      · injection ho1_eq with _ hRo1; subst hRo1; exact hM.no_self_arg hu2
    · injection ho1_eq with h1 _; subst h1; exact hM.selfR hu2
  · exact hM.out_pa hs
  · injection heq with _ hc_eq; subst hc_eq
    rcases hrb2 with rfl | ⟨r2, rfl⟩
    · exact hM.out_pa (ho2 ▸ hu1)
    · rcases hM.struct3 hu1 with
        ⟨hL, ⟨_, ho1_eq, _⟩ | ⟨_, _, _⟩⟩ |
        ⟨hu1', ⟨_, ho1_eq, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
        ⟨_, _, _, ho1_eq, _, _, _, _, _, _⟩
      · injection ho1_eq with hLo1 _; rw [ho2] at hLo1; have := congrArg sz hLo1; simp at this; omega
      · injection hL with _ h2'; subst h2'; have := congrArg sz ho2; simp at this; omega
      · injection ho1_eq with hLo1 _; rw [ho2] at hLo1; have := congrArg sz hLo1; simp at this; omega
      · rcases (hM.uh_sh hu1' ht1 hs1).1 with
          ⟨_, _, Lu, _, hL, _, _, _⟩ | ⟨Ru, hL, ho1_eq, _⟩
        · injection hL with _ h2'; have := congrArg sz h2'; simp at this; omega
        · injection hL with _ hRu; subst hRu
          injection ho1_eq with _ hRo1; rw [ho2] at hRo1; have := congrArg sz hRo1; simp at this; omega
      · injection ho1_eq with hLo1 _; rw [ho2] at hLo1; have := congrArg sz hLo1; simp at this; omega

/-- Helper for `step_coa_shape`: `h1` cannot be `q_hit` when `h2` is `s_raw` (`a = T.p o2 c`). -/
private theorem coa_no_qh1 {M : Nat} (hM : Inv M) {c o2 ro1 : T}
    (hc_lt : sz o2 < sz c)
    (hq1 : CodeN M c (T.p (T.p o2 c) o2) (T.p o2 c))
    (hro1 : RowN M o2 ro1)
    (h2 : CodeN (M + 1) (T.p c ro1) (T.p o2 c) o2) : False := by
  rcases step_struct3 hM h2 with
    ⟨hc_eq, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu2, ⟨r, heq, _⟩ | ⟨_, _, hs⟩⟩ |
    ⟨ro2, _, ho2, _, hc2_lt, _, _, _, _, _⟩
  · -- c = T.p ro1 o2: inspect hq1 : CodeN M (T.p ro1 o2) _ (T.p o2 (T.p ro1 o2))!
    rw [hc_eq] at hq1
    rcases hM.struct3 hq1 with
      ⟨hro1_eq, _⟩ |
      ⟨hu_q1, _⟩ |
      ⟨_, _, _, _, _, _, hq_inner, _, _, _⟩
    · have := congrArg sz hro1_eq; simp at this; omega
    · exact hM.code_a_pa hu_q1
    · exact rowN_no_L1 hM hro1 ⟨T.p (T.p ro1 o2) ro1, Or.inr hq_inner⟩
  · exact hM.out_pa hs
  · rcases hro1 with ⟨z, rfl | hc_ro1⟩
    · exact hM.code_ps_s hu2
    · rcases hM.coa_shape hc_ro1 hu2 with ⟨c0, _, _, _, ho2_eq, _, _, _, _, _⟩
      have := congrArg sz ho2_eq; simp at this; omega
  · exact hM.out_pa hs
  · have := congrArg sz ho2; simp at this; omega

/-- Helper for `step_coa_shape`: when `a = T.p o2 c` and `o2 = T.p c o1`, `h1` cannot be `sh`. -/
private theorem coa_no_sh1 {M : Nat} (hM : Inv M) {c o1 b t1 : T}
    (ht1 : RowN M c t1) (hs1 : CodeN M o1 t1 b)
    (h2 : CodeN (M + 1) o1 (T.p (T.p c o1) c) (T.p c o1)) : False := by
  rcases step_q_atom hM h2 with ⟨Lo1, Ro1, rfl⟩
  rcases step_struct3 hM h2 with
    ⟨hLo1, _⟩ |
    ⟨hu2, _⟩ |
    ⟨ro2, _, ho2, _, hc2_lt, hLR2, hq2, _, _, _⟩
  · have := congrArg sz hLo1; simp at this; omega
  · have hLo1_eq : Lo1 = c := by
      rcases step_big_L_exact hM h2 (by simp; omega) with ⟨L2, R2, heq, hLR⟩
      injection heq with hL2 _; subst hL2
      rcases hLR with rfl | rfl
      · rfl
      · exact False.elim (hM.code_a_pa hu2)
    subst hLo1_eq
    rcases hM.struct3 hs1 with
      ⟨hc_eq, _⟩ |
      ⟨hu_s1, ⟨r, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
      ⟨_, _, _, _, _, hLR_s1, hq_s1, _, _, _⟩
    · exact hM.out_pa (hc_eq ▸ hu2)
    · have hle := rowN_L_le hM ht1
      by_cases hbc : b = Lo1
      · subst hbc; exact hM.selfR hu_s1
      · rcases hM.q_atom hu_s1 with ⟨Ly, Ry, hRo1⟩
        rw [hRo1] at hu_s1
        rcases hM.struct3 hu_s1 with
          ⟨hLy, ⟨_, hbe, _⟩ | ⟨_, _, hcs⟩⟩ |
          ⟨hu_s1', ⟨_, hbe, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
          ⟨_, _, _, hbe, _, _, _, _, _, _⟩
        · have := congrArg sz hbe; simp at this; omega
        · exact rowN_no_L1 hM ⟨_, Or.inr hcs⟩ ht1
        · have := congrArg sz hbe; simp at this; omega
        · rcases (hM.uh_sh hu_s1' ht'' hs'').1 with
            ⟨_, _, Lu, _, hLy, hc_eq, _, _⟩ | ⟨Ru, _, hb_eq, _⟩
          · -- Lo1 = T.p (T.p Lu b) Lu is a raw sandwich of (Lu, b), contradicting ht1 : RowN M Lo1 (T.p b r)!
            rw [hc_eq, hLy] at ht1
            rcases rowN_raw_sand hM ht1 with ⟨z, heq⟩ | heq
            · injection heq with hb_eq _; have := congrArg sz hb_eq; simp at this; omega
            · have := congrArg sz heq; simp at this; omega
          · have := congrArg sz hb_eq; simp at this; omega
        · have := congrArg sz hbe; simp at this; omega
    · rcases (hM.uh_sh hu_s1 ht' hs').1 with
        ⟨_, _, Lc, _, hc_eq, _, _, hne⟩ | ⟨Rc, hc_eq, _, _⟩
      · exact hne (rowN_pR_exact hM (hc_eq ▸ ht1))
      · exact rowN_ne_pL hM (hc_eq ▸ ht1)
    · exact no_uh_and_qh_M hM hu2 hq_s1 hLR_s1
  · injection ho2 with hc_Ro1 _; subst hc_Ro1
    rcases hM.struct3 hs1 with
      ⟨hLo1, _⟩ |
      ⟨hu_s1, _⟩ |
      ⟨ro_s1, rb_s1, rfl, rfl, _, _, _, _, _, _⟩
    · rw [hLo1] at hc2_lt; simp at hc2_lt; omega
    · exact no_uh_and_qh_M hM hu_s1 hq2 hLR2
    · have hle := rowN_L_le hM ht1; simp at hle; omega

private theorem step_coa_shape {M : Nat} (hM : Inv M) {a b o1 o2 : T}
    (h1 : CodeN (M + 1) a b o1) (h2 : CodeN (M + 1) o1 a o2) : CoaProp a b o1 o2 := by
  rcases step_q_atom hM h1 with ⟨La, Ra, rfl⟩
  rcases step_q_atom hM h2 with ⟨Lo1, Ro1, rfl⟩
  -- Step 1: h2 MUST be s_raw (so T.p La Ra = T.p o2 r2 => La = o2)
  have h2_sraw : ∃ r2, T.p La Ra = T.p o2 r2 := by
    rcases step_super_trich hM h2 with hsraw | ⟨_, ha_lt⟩
    · exact hsraw
    · rcases step_big_L_exact hM h1 (by simp at ha_lt ⊢; omega) with ⟨L1, R1, heq, hLR⟩
      injection heq with hL1 _; subst hL1
      rcases hLR with rfl | rfl <;> (simp at ha_lt; omega)
  rcases h2_sraw with ⟨r2, hEq⟩
  injection hEq with hLa_o2 hr2_Ra
  subst hLa_o2; subst hr2_Ra
  -- Step 2: h1 MUST be raw_sand (cannot be u_hit or q_hit), AND cannot be sh!
  rcases step_struct3 hM h1 with
    ⟨ho2_eq, ⟨rb, rfl, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
    ⟨hu1, _⟩ |
    ⟨ro1, _, ho1_eq, _, hc_lt, hLR, hq1, _, hro1, _⟩
  · -- h1 is raw_sand & s_raw: o2 = T.p Ra (T.p Lo1 Ro1), b = T.p (T.p Lo1 Ro1) rb!
    rcases step_big_L_exact hM h2 (by rw [ho2_eq]; simp; omega) with ⟨L2, R2, heq, hLR⟩
    have h := ho2_eq.symm.trans heq
    injection h with hRa_L2 _; subst hRa_L2
    have hsz : sz Ra < sz (T.p Lo1 Ro1) := by
      rcases hLR with rfl | rfl <;> simp <;> omega
    exact ⟨Ra, Lo1, Ro1, rb, rfl, ho2_eq, rfl, hLR.imp Eq.symm Eq.symm, hsz, rfl⟩
  · exact False.elim (coa_no_sh1 hM ht1 hs1 (ho2_eq ▸ h2))
  · exact False.elim (coa_no_uh1 hM hu1 h2)
  · exact False.elim (coa_no_qh1 hM hc_lt hq1 hro1 (ho1_eq ▸ h2))

private theorem step_qh_sh {M : Nat} (hM : Inv M) {y x u q t s : T}
    (hu : CodeN (M + 1) y x u) (hq : CodeN (M + 1) u y q)
    (ht : RowN (M + 1) y t) (hs : CodeN (M + 1) x t s) : False := by
  rcases step_coa_shape hM hu hq with ⟨c, Lu, Ru, rx, rfl, rfl, hu_eq, hLR, hc_lt, rfl⟩
  -- y = T.p (T.p c u) c is a raw sandwich of (c, u)!
  have ht_cases : (∃ z, t = T.p (T.p (T.p c u) c) z) ∨ t = u := by
    rcases ht with ⟨z, rfl | hc⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (step_raw_sand_diff hM hc)
  rcases ht_cases with ⟨z, rfl⟩ | rfl
  · -- t = T.p (T.p (T.p c u) c) z: sz t > sz u, so hs cannot be sh!
    rcases step_super_trich hM hs with ⟨r, heq⟩ | ⟨_, ht_lt⟩
    · injection heq with hs_eq _; subst hs_eq
      have hrx_row : RowN (M + 1) c rx := step_raw_sand_sraw_row hM hu
      rcases step_struct3 hM hs with
        ⟨hu_def, _⟩ |
        ⟨hu_s, _⟩ |
        ⟨ro_s, _, hy_eq, _, _, _, _, _, hro_s, _⟩
      · have := congrArg sz hu_def; simp at this; omega
      · -- hu_s : CodeN M rx (T.p (T.p c u) c) u
        rcases hM.q_atom hu_s with ⟨Lrx, Rrx, hrx_eq⟩
        rw [hrx_eq] at hu_s
        rcases hM.super_trich hu_s with ⟨r2, heq2⟩ | ⟨_, hy_lt⟩
        · injection heq2 with hu_q _; have := congrArg sz hu_q; simp at this; omega
        · rcases hrx_row with ⟨z0, hEq0 | hc0⟩
          · have h := hrx_eq.symm.trans hEq0; injection h with hLrx _; subst hLrx
            simp at hy_lt; omega
          · have hL := step_code_L_bound hM (hrx_eq ▸ hc0)
            simp at hy_lt; omega
      · -- q_hit on hs: T.p (T.p c u) c = T.p rx ro_s => ro_s = c, RowN M u c!
        injection hy_eq with _ hro_c; subst hro_c
        rw [hu_eq] at hro_s
        rcases hLR with rfl | rfl
        · exact rowN_ne_pL hM hro_s
        · have hLu := rowN_pR_exact hM hro_s
          subst hLu
          have hbad := step_raw_sand_diff hM (hu_eq ▸ hq)
          have := congrArg sz hbad; simp at this; omega
    · simp at ht_lt; omega
  · exact step_code_ps_s hM hs

-- =========================================================================
-- Section 4: PLATINUM-DICHOTOMY (`step_uh_sh_ab`), `step_no_uh_sh_row_y`,
--            and `inv_all`
-- =========================================================================

/-- Key strong-induction lemma on `sz a`:
    No tree `a` can have `s, t, t2` all in its `RowN M` with `CodeN M s t2 t`. -/
private theorem no_sh_same_out_M {M : Nat} (hM : Inv M) :
    ∀ (n : Nat) (a s t t2 : T), sz a ≤ n →
      RowN M a s → RowN M a t → RowN M a t2 → CodeN M s t2 t → False
  | n, a, s, t, t2, hle, hs_row, ht_row, ht2_row, hs2 => by
    rcases hM.q_atom hs2 with ⟨Ls, Rs, rfl⟩
    by_cases hsr : ∃ r, t2 = T.p t r
    · rcases hsr with ⟨r, rfl⟩; exact rowN_no_L1 hM ht_row ht2_row
    · have hns_s2 : ∀ r, t2 ≠ T.p t r := fun r h => hsr ⟨r, h⟩
      have hst : sz t < sz (T.p Ls Rs) ∧ sz t2 < sz Ls := by
        rcases hM.super_trich hs2 with ⟨r, heq⟩ | h
        · exact False.elim (hns_s2 r heq)
        · exact h
      rcases hst with ⟨ht_lt, ht2_lt⟩
      -- Helper: if Ls = a, derive contradiction immediately from ht2_row and hs2!
      have kill_Ls_eq_a : Ls = a → False := by
        intro hEq; subst hEq
        rcases hM.struct3 hs2 with
          ⟨hLs, ⟨r, heq, _⟩ | ⟨t', _, hcs⟩⟩ |
          ⟨hu, ⟨r, heq, _⟩ | ⟨t', ht', hcs⟩⟩ |
          ⟨_, rb, _, heq, _, _, _, _, _, _⟩
        · exact hns_s2 r heq
        · have hRs := rowN_pR_exact hM (hLs ▸ ht_row)
          rw [hRs] at hLs
          rcases rowN_raw_sand hM (hLs ▸ ht2_row) with ⟨z, hEq2⟩ | hEq2
          · have hb := hM.code_L_bound (hEq2 ▸ hcs); simp at hb; omega
          · subst hEq2; exact hM.selfL hcs
        · exact hns_s2 r heq
        · rcases (hM.uh_sh hu ht' hcs).1 with
            ⟨_, _, L2, _, hLs, _, _, hne⟩ | ⟨R2, hLs, _, _⟩
          · exact hne (rowN_pR_exact hM (hLs ▸ ht2_row))
          · exact rowN_ne_pL hM (hLs ▸ ht2_row)
        · exact hns_s2 rb heq
      -- Helper: if sz Ls < sz u0, then t cannot be T.p u0 z0 (since hs2 is sh)!
      have kill_t_bigL : ∀ {u0 z0}, sz Ls < sz u0 → t ≠ T.p u0 z0 := by
        intro u0 z0 hsz hEq; subst hEq
        rcases hM.struct3 hs2 with
          ⟨hLs, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
          ⟨hu, ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
          ⟨_, rb, _, heq, _, _, _, _, _, _⟩
        · exact hns_s2 r heq
        · have := congrArg sz hLs; simp at this; omega
        · exact hns_s2 r heq
        · rcases (hM.uh_sh hu ht' hs').1 with
            ⟨_, _, L2, _, _, ht_eq, _, _⟩ | ⟨R2, hLs, ht2_eq, _⟩
          · injection ht_eq with h1 _; subst h1; omega
          · have h1 := congrArg sz hLs; have h2 := congrArg sz ht2_eq; simp at h1 h2; omega
        · exact hns_s2 rb heq
      rcases hs_row with ⟨zs, hEq_s | hcs⟩
      · injection hEq_s with hLs _; exact kill_Ls_eq_a hLs
      · rcases hM.q_atom hcs with ⟨La, Ra, rfl⟩
        have hLs_lt : sz Ls < sz (T.p La Ra) := hM.code_L_bound hcs
        have ht2_hit : ∃ z2, CodeN M (T.p La Ra) z2 t2 := by
          rcases ht2_row with ⟨z2, rfl | hc2⟩
          · simp at hLs_lt ht2_lt; omega
          · exact ⟨z2, hc2⟩
        rcases ht2_hit with ⟨z2, hct2⟩
        have ht_hit : ∃ zt, CodeN M (T.p La Ra) zt t := by
          rcases ht_row with ⟨zt, rfl | hct⟩
          · exact False.elim (kill_t_bigL hLs_lt rfl)
          · exact ⟨zt, hct⟩
        rcases ht_hit with ⟨zt, hct⟩
        -- Now hcs, hct, hct2 are ALL CodeN M (T.p La Ra) _ _!
        rcases hM.struct3 hcs with
          ⟨hLa, _⟩ |
          ⟨hus, _⟩ |
          ⟨ro_s, _, hs_eq, _, hc_lt, hLR, hq_s, _, _, _⟩
        · have heq := hM.raw_sand_diff (hLa ▸ hct2)
          exact hM.no_self_arg (heq ▸ hs2)
        · -- a = T.p La Ra is u_hit: extract CodeN M Ra t2 La and CodeN M Ra t La!
          have hut2 : CodeN M Ra t2 La := by
            rcases hM.struct3 hct2 with
              ⟨hLa, _⟩ | ⟨hu2, _⟩ | ⟨_, _, _, _, _, hLR, hq2, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hLa hus)
            · exact hu2
            · exact False.elim (no_uh_and_qh_M hM hus hq2 hLR)
          have hut : CodeN M Ra t La := by
            rcases hM.struct3 hct with
              ⟨hLa, _⟩ | ⟨hu_t, _⟩ | ⟨_, _, _, _, _, hLR, hqt, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hLa hus)
            · exact hu_t
            · exact False.elim (no_uh_and_qh_M hM hus hqt hLR)
          -- Split on whether hus (CodeN M Ra (T.p Ls Rs) La) is s_raw (Ls = La) or sh!
          by_cases hLs_La : Ls = La
          · subst hLs_La
            rcases hM.q_atom hut2 with ⟨LRa, RRa, hRa⟩
            rw [hRa] at hut2 hus hut
            rcases hM.struct3 hut2 with
              ⟨hLRa, ⟨r, heq, _⟩ | ⟨t', _, hct2_inner⟩⟩ |
              ⟨hut2', ⟨r, heq, _⟩ | ⟨t', ht', hcs'⟩⟩ |
              ⟨_, _, _, heq, _, _, _, _, _, _⟩
            · have := congrArg sz heq; simp at this; omega
            · rcases hM.struct3 hs2 with
                ⟨hLs, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
                ⟨hu, ⟨r, heq, _⟩ | ⟨t'', ht'', hcs2⟩⟩ |
                ⟨_, rb, _, heq, _, _, _, _, _, _⟩
              · exact hns_s2 r heq
              · rcases hM.struct3 hut with
                  ⟨_, ⟨_, heq, _⟩ | ⟨_, _, hct_inner⟩⟩ |
                  ⟨hut', _⟩ |
                  ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
                · have h1 := congrArg sz hLs; have h2 := congrArg sz heq; simp at h1 h2; omega
                · have hRs := hM.pR_exact (hLs ▸ hct_inner)
                  rw [hRs] at hLs
                  have ht2_t := hM.raw_sand_diff (hLs ▸ hct2_inner)
                  subst ht2_t; exact hM.selfR hs2
                · exact no_raw_and_uh_M hM hLRa hut'
                · rw [hLRa] at hc_lt; simp at hc_lt; omega
              · exact hns_s2 r heq
              · rcases (hM.uh_sh hu ht'' hcs2).1 with
                  ⟨_, _, L2, _, hLs, _, _, hne⟩ | ⟨R2, hLs, _, _⟩
                · exact hne (hM.pR_exact (hLs ▸ hct2_inner))
                · exact hM.no_pL (hLs ▸ hct2_inner)
              · exact hns_s2 rb heq
            · have := congrArg sz heq; simp at this; omega
            · -- hut2 is u_hit + sh on Ra = T.p LRa RRa!
              rcases hM.struct3 hs2 with
                ⟨hLs, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
                ⟨hu, ⟨r, heq, _⟩ | ⟨t'', ht'', hcs2⟩⟩ |
                ⟨_, rb, _, heq, _, _, _, _, _, _⟩
              · exact hns_s2 r heq
              · have hns_t2 : ∀ r, t2 ≠ T.p Ls r := fun r h => by have := congrArg sz h; simp at this; omega
                have hns_t : ∀ r, t ≠ T.p Ls r := fun r h => by
                  have := congrArg sz h; have := congrArg sz hLs; simp at *; omega
                have hnraw : LRa ≠ T.p RRa Ls := fun heq => no_raw_and_uh_M hM heq hut2'
                have heq := uh_sh_same_b_M hM hut2 hut hns_t2 hns_t hnraw
                subst heq; exact hM.selfR hs2
              · exact hns_s2 r heq
              · rcases (hM.uh_sh hu ht'' hcs2).1 with
                  ⟨_, _, L2, _, hLs, _, _, hne⟩ | ⟨R2, hLs, _, _⟩
                · rcases (hM.uh_sh hut2' ht' hcs').1 with
                    ⟨_, _, L3, _, hLRa, hLs2, _, _⟩ | ⟨R3, _, ht2_eq, _⟩
                  · have h := hLs.symm.trans hLs2; injection h with hL2 hL3
                    subst hL3; rw [hLRa] at hL2; exact hne hL2
                  · have := congrArg sz ht2_eq; simp at this; omega
                · rcases (hM.uh_sh hut2' ht' hcs').1 with
                    ⟨_, _, L3, _, hLRa, hLs2, _, _⟩ | ⟨R3, _, ht2_eq, _⟩
                  · have h := hLs.symm.trans hLs2; injection h with ht2_eq _
                    rw [hLRa] at ht2_eq; have := congrArg sz ht2_eq; simp at this; omega
                  · have := congrArg sz ht2_eq; simp at this; omega
              · exact hns_s2 rb heq
            · have := congrArg sz heq; simp at this; omega
          · -- Ls ≠ La => hus is sh! First deduce sz Ls < sz La in ALL branches of hus!
            rcases hM.q_atom hus with ⟨LRa, RRa, hRa⟩
            rw [hRa] at hus hut hut2
            have hns_s : ∀ r, T.p Ls Rs ≠ T.p La r := fun r h => hLs_La (by injection h)
            rcases hM.struct3 hus with
              ⟨hLRa, ⟨r, heq, _⟩ | ⟨_, _, hcs_in⟩⟩ |
              ⟨hus', ⟨r, heq, _⟩ | ⟨ts, hts, hss⟩⟩ |
              ⟨_, rb, _, heq, _, _, _, _, _, _⟩
            · exact hns_s r heq
            · -- Ra is raw_sand of (_, La): hcs_in : CodeN M La _ (T.p Ls Rs) => sz Ls < sz La!
              have hLs_La_lt : sz Ls < sz La := hM.code_L_bound hcs_in
              have hns_t : ∀ r, t ≠ T.p La r := fun r h => kill_t_bigL hLs_La_lt h
              have hns_t2 : ∀ r, t2 ≠ T.p La r := fun r h => by have := congrArg sz h; simp at this; omega
              have get_in : ∀ {x}, CodeN M (T.p LRa RRa) x La → (∀ r, x ≠ T.p La r) → RowN M La x := by
                intro x hx hns
                rcases hM.struct3 hx with
                  ⟨_, ⟨r, heq, _⟩ | ⟨t', _, hcx⟩⟩ |
                  ⟨hu', _⟩ |
                  ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
                · exact False.elim (hns r heq)
                · exact ⟨t', Or.inr hcx⟩
                · exact False.elim (no_raw_and_uh_M hM hLRa hu')
                · rw [hLRa] at hc_lt; simp at hc_lt; omega
              cases n with
              | zero => simp at hle
              | succ n' =>
                exact no_sh_same_out_M hM n' La (T.p Ls Rs) t t2
                  (by simp at hle; omega)
                  ⟨_, Or.inr hcs_in⟩ (get_in hut hns_t) (get_in hut2 hns_t2) hs2
            · exact hns_s r heq
            · -- Ra is u_hit & hus is sh: deduce sz Ls < sz La from UhShA/UhShB!
              have hLs_La_lt : sz Ls < sz La := by
                rcases (hM.uh_sh hus' hts hss).1 with
                  ⟨_, _, Lu, _, hLRa, hLa_eq, _, _⟩ | ⟨Ru, _, _, hcode⟩
                · have h1 := congrArg sz hLRa; have h2 := congrArg sz hLa_eq; simp at h1 h2; omega
                · exact hM.code_L_bound hcode
              have hns_t : ∀ r, t ≠ T.p La r := fun r h => kill_t_bigL hLs_La_lt h
              have hnraw : LRa ≠ T.p RRa La := fun heq => no_raw_and_uh_M hM heq hus'
              have heq := uh_sh_same_b_M hM hus hut hns_s hns_t hnraw
              subst heq; exact hM.selfL hs2
            · exact hns_s rb heq
        · -- a is q_hit: hct2 must ALSO be q_hit => L t2 = Ra = L s => sz t2 > sz Ls, impossible!
          rcases hM.struct3 hct2 with
            ⟨hLa, _⟩ |
            ⟨hut2, _⟩ |
            ⟨ro2, _, ht2_eq, _, _, _, _, _, _, _⟩
          · rw [hLa] at hc_lt; simp at hc_lt; omega
          · exact no_uh_and_qh_M hM hut2 hq_s hLR
          · injection hs_eq with hLs_Ra _; subst hLs_Ra
            have := congrArg sz ht2_eq; simp at this; omega
termination_by n => n

/-- Helper for Case 1 of `step_uh_sh_ab`: `h1` is `q_hit` on `y = T.p Ly Ry`. -/
private theorem uh_sh_case1_qh {M : Nat} (hM : Inv M) {Ly Ry x u t s ro rx : T}
    (hu_eq : u = T.p Ry ro) (hx_eq : x = T.p u rx) (hLy_lt : sz Ly < sz Ry)
    (hq1 : CodeN M Ry (T.p (T.p Ly Ry) Ly) (T.p Ly Ry))
    (hro : RowN M Ly ro)
    (hrx : rx = Ry ∨ ∃ r2, rx = T.p (T.p (T.p Ly Ry) Ly) r2)
    (ht : RowN (M + 1) (T.p Ly Ry) t)
    (h2 : CodeN (M + 1) x t s) : UhShA (T.p Ly Ry) x u s ∨ UhShB (M + 1) x u s := by
  subst hu_eq; subst hx_eq
  -- Helper to kill u_hit on h2 when s = T.p Ly Ry or s = Ry!
  have kill_uh2 : ∀ {s'}, (s' = T.p Ly Ry ∨ s' = Ry) → ¬ CodeN M rx s' (T.p Ry ro) := by
    intro s' hs' hu2
    rcases hrx with rfl | ⟨r2, rfl⟩
    · rcases hs' with rfl | rfl
      · exact hM.out_pa hu2
      · exact hM.no_self_arg hu2
    · have kill_sraw : ∀ {r}, s' = T.p (T.p Ry ro) r → False := by
        intro r heq
        rcases hs' with rfl | rfl
        · injection heq with h1 _; have := congrArg sz h1; simp at this; omega
        · have := congrArg sz heq; simp at this; omega
      rcases hM.struct3 hu2 with
        ⟨hL, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
        ⟨hu2', ⟨r, heq, _⟩ | ⟨t', ht', hs'2⟩⟩ |
        ⟨_, _, _, heq, _, _, _, _, _, _⟩
      · exact kill_sraw heq
      · injection hL with _ h2'; have := congrArg sz h2'; simp at this; omega
      · exact kill_sraw heq
      · rcases (hM.uh_sh hu2' ht' hs'2).1 with
          ⟨_, _, Lu, _, hL, _, _, _⟩ | ⟨Ru, hL, hs'_eq, _⟩
        · injection hL with _ h2'
          rcases hs' with rfl | rfl
          · have := congrArg sz h2'; simp at this; omega
          · subst h2'; omega
        · injection hL with hs'_y hRu
          rcases hs' with rfl | rfl
          · subst hRu; have := congrArg sz hs'_eq; simp at this; omega
          · have := congrArg sz hs'_y; simp at this; omega
      · exact kill_sraw heq
  -- Helper: raw_sand on h2 gives UhShA directly!
  have raw2_ok : T.p Ry ro = T.p rx s → UhShA (T.p Ly Ry) (T.p (T.p Ry ro) rx) (T.p Ry ro) s := by
    intro hEq
    injection hEq with hRy_rx hro_s
    subst hRy_rx; subst hro_s
    refine ⟨Ly, Ry, Ry, rfl, rfl, rfl, Or.inr rfl, ?_⟩
    intro hpp; exact hM.no_pp (hpp ▸ hq1)
  -- From ht : RowN (M+1) (T.p Ly Ry) t, either t = T.p (T.p Ly Ry) z or t = T.p Ry rt!
  have ht_cases : (∃ z, t = T.p (T.p Ly Ry) z) ∨ (∃ rt, t = T.p Ry rt) := by
    rcases ht with ⟨z, rfl | hc⟩
    · exact Or.inl ⟨z, rfl⟩
    · rcases step_struct3 hM hc with
        ⟨hLy, _⟩ |
        ⟨hu_t, _⟩ |
        ⟨rt, _, rfl, _, _, _, _, _, _, _⟩
      · rw [hLy] at hLy_lt; simp at hLy_lt; omega
      · rcases hM.q_atom hq1 with ⟨LR, RR, hRy⟩
        rw [hRy] at hq1 hu_t
        rcases hM.big_L_exact hq1 (by simp; omega) with ⟨L1, R1, heq, hLR⟩
        injection heq with hL1 _; subst hL1
        exact False.elim (no_uh_and_qh_M hM hu_t hq1 ⟨LR, RR, rfl, hLR.imp Eq.symm Eq.symm⟩)
      · exact Or.inr ⟨rt, rfl⟩
  -- Analyze h2 : CodeN (M+1) (T.p (T.p Ry ro) rx) t s!
  rcases step_struct3 hM h2 with
    ⟨hraw2, _⟩ |
    ⟨hu2, ⟨r2, rfl, _⟩ | ⟨t2, ht2, hs2⟩⟩ |
    ⟨ro2, rb2, hs_eq, ht_eq, _, _, _, _, _, _⟩
  · exact Or.inl (raw2_ok hraw2)
  · -- h2 is u_hit + s_raw: t = T.p s r2!
    rcases ht_cases with ⟨z, heq⟩ | ⟨rt, heq⟩
    · injection heq with hs_y _; exact False.elim (kill_uh2 (Or.inl hs_y) hu2)
    · injection heq with hs_Ry _; exact False.elim (kill_uh2 (Or.inr hs_Ry) hu2)
  · -- h2 is u_hit + sh: UhShA or UhShB on (rx, s, T.p Ry ro, t)!
    rcases (hM.uh_sh hu2 ht2 hs2).1 with
      ⟨_, _, Lu, _, hu_def, _, _, _⟩ | ⟨Ru, hu_def, _, _⟩
    · injection hu_def with hRy_Lu hro_t; subst hro_t
      rcases ht_cases with ⟨z, rfl⟩ | ⟨rt, rfl⟩
      · have hL := rowN_L_le hM hro; simp at hL; omega
      · have hL := rowN_L_le hM hro; omega
    · injection hu_def with hRy_t _
      rcases ht_cases with ⟨z, rfl⟩ | ⟨rt, rfl⟩
      · have := congrArg sz hRy_t; simp at this; omega
      · have := congrArg sz hRy_t; simp at this; omega
  · -- h2 is q_hit: s = T.p rx ro2, AND t = T.p s rb2!
    rcases ht_cases with ⟨z, heq⟩ | ⟨rt, heq⟩
    · have h := heq.symm.trans ht_eq
      injection h with hy_s _
      have h2' := hy_s.trans hs_eq
      injection h2' with hLy_rx _
      rcases hrx with rfl | ⟨r2, rfl⟩
      · subst hLy_rx; omega
      · have := congrArg sz hLy_rx; simp at this; omega
    · have h := heq.symm.trans ht_eq
      injection h with hRy_s _
      have h2' := hRy_s.trans hs_eq
      rcases hrx with rfl | ⟨r2, rfl⟩
      · have := congrArg sz h2'; simp at this; omega
      · have := congrArg sz h2'; simp at this; omega

/-- Helper for Case 2 of `step_uh_sh_ab`: `h1` is `raw_sand` + `s_raw`. -/
private theorem uh_sh_case2_raw_sraw {M : Nat} (hM : Inv M) {Ry u rx t s : T}
    (hrx : RowN M Ry rx)
    (ht : RowN (M + 1) (T.p (T.p Ry u) Ry) t)
    (h2 : CodeN (M + 1) (T.p u rx) t s) : False := by
  have ht_cases : (∃ z, t = T.p (T.p (T.p Ry u) Ry) z) ∨ t = u := by
    rcases ht with ⟨z, rfl | hc⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (step_raw_sand_diff hM hc)
  rcases ht_cases with ⟨z, rfl⟩ | rfl
  · rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
    · injection heq with hs_eq _; subst hs_eq
      rcases step_struct3 hM h2 with
        ⟨hu_eq, _⟩ |
        ⟨hu2, _⟩ |
        ⟨ro2, _, hy_eq, _, hc_lt, _, hq2, _, hro2, _⟩
      · have := congrArg sz hu_eq; simp at this; omega
      · rcases hM.q_atom hu2 with ⟨Lrx, Rrx, hrx_eq⟩
        rw [hrx_eq] at hu2
        rcases hM.super_trich hu2 with ⟨r2, heq2⟩ | ⟨_, hy_lt⟩
        · injection heq2 with hu_eq _; have := congrArg sz hu_eq; simp at this; omega
        · have hL := rowN_L_le hM (hrx_eq ▸ hrx); simp at hy_lt; omega
      · -- q_hit on h2: T.p (T.p Ry u) Ry = T.p rx ro2 => rx = T.p Ry u, ro2 = Ry, RowN M u Ry!
        injection hy_eq with hrx_eq hro_eq
        subst hrx_eq; subst hro_eq
        -- hq2 : CodeN M (T.p Ry u) (T.p (T.p u (T.p Ry u)) u) (T.p u (T.p Ry u))!
        rcases hM.struct3 hq2 with
          ⟨hRy, _⟩ |
          ⟨hu_q2, _⟩ |
          ⟨_, _, _, _, _, hLR_u, hq_u, _, _, _⟩
        · have := congrArg sz hRy; simp at this; omega
        · exact hM.code_a_pa hu_q2
        · rcases hLR_u with ⟨Lu, Ru, hu_def, hLR⟩
          rw [hu_def] at hro2 hq_u
          rcases hLR with rfl | rfl
          · exact rowN_ne_pL hM hro2
          · have hLu := rowN_pR_exact hM hro2
            subst hLu
            have hbad := hM.raw_sand_diff hq_u
            have := congrArg sz hbad; simp at this; omega
    · simp at ht_lt; omega
  · exact step_code_ps_s hM h2

/-- Helper for Case 3 of `step_uh_sh_ab`: `h1` is `raw_sand` + `sh`. -/
private theorem uh_sh_case3_raw_sh {M : Nat} (hM : Inv M) {Ry u t1 x t s : T}
    (hs1 : CodeN M u t1 x)
    (ht : RowN (M + 1) (T.p (T.p Ry u) Ry) t)
    (h2 : CodeN (M + 1) x t s) : UhShB (M + 1) x u s := by
  have ht_cases : (∃ z, t = T.p (T.p (T.p Ry u) Ry) z) ∨ t = u := by
    rcases ht with ⟨z, rfl | hc⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (step_raw_sand_diff hM hc)
  rcases ht_cases with ⟨z, rfl⟩ | rfl
  · exfalso
    rcases step_q_atom hM h2 with ⟨Lx, Rx, rfl⟩
    -- Helper: kill q_hit on h2 when s = T.p (T.p Ry u) Ry!
    have kill_qh2 : Rx = T.p Ry u → sz Lx < sz (T.p Ry u) →
        CodeN M (T.p Ry u) (T.p (T.p Lx (T.p Ry u)) Lx) (T.p Lx (T.p Ry u)) →
        (∃ LR RR, T.p Ry u = T.p LR RR ∧ (LR = Lx ∨ RR = Lx)) → False := by
      intro hRx _ hq2 hLR
      subst hRx
      rcases hLR with ⟨LR, RR, heq, hLR⟩
      injection heq with hLR_eq hRR_eq; subst hLR_eq; subst hRR_eq
      rcases hLR with rfl | rfl
      · rcases hM.struct3 hq2 with
          ⟨hLx, _⟩ |
          ⟨hu_q2, _⟩ |
          ⟨_, _, h_eq, _, _, _, _, _, _, _⟩
        · have := congrArg sz hLx; simp at this; omega
        · exact hM.no_row_L1 hu_q2 hs1
        · injection h_eq with h1 _; subst h1; exact hM.out_pa hs1
      · exact hM.out_pa hs1
    rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
    · injection heq with hs_eq _; subst hs_eq
      have hLx_lt : sz Lx < sz u := hM.code_L_bound hs1
      rcases step_struct3 hM h2 with
        ⟨hLx, _⟩ |
        ⟨hu2, _⟩ |
        ⟨_, _, hy_eq, _, hc_lt, hLR, hq2, _, _, _⟩
      · have := congrArg sz hLx; simp at this; omega
      · -- hu2 : CodeN M Rx (T.p (T.p Ry u) Ry) Lx!
        rcases hM.q_atom hu2 with ⟨LRx, RRx, hRx⟩
        rw [hRx] at hu2 hs1
        rcases hM.super_trich hu2 with ⟨r2, heq2⟩ | ⟨_, hy_lt⟩
        · injection heq2 with h1 _; have := congrArg sz h1; simp at this; omega
        · have hLR := hM.code_LR_bound hs1; simp at hy_lt; omega
      · injection hy_eq with hRx _
        exact kill_qh2 hRx.symm (hRx ▸ hc_lt) (hRx ▸ hq2) (hRx ▸ hLR)
    · have hLx_lt : sz Lx < sz u := hM.code_L_bound hs1
      simp at ht_lt; omega
  · rcases step_coa_shape hM (codeN_mono (Nat.le_succ M) hs1) h2 with
      ⟨c, _, _, _, hu_eq, hs_eq, _, _, _, _⟩
    exact ⟨c, hu_eq, hs_eq, h2⟩

/-- Helper for Case 4A (`huT` = `sh`) of `step_uh_sh_ab`:
    Impossible from `CodeN M Ry t Ly`, `CodeN M u t1 x`, `RowN M Ry t1` alone! -/
private theorem uh_sh_case4A_kill_huT_sh {M : Nat} (hM : Inv M) {x t RRy t1 : T}
    (h1 : CodeN M (T.p (T.p x t) RRy) t (T.p (T.p x t) x))
    (h2 : CodeN M (T.p (T.p (T.p x t) x) (T.p x t)) t1 x)
    (ht1 : RowN M (T.p (T.p x t) RRy) t1) : False := by
  -- Extract u_hit + UhShA from h1!
  have h1_uh : CodeN M RRy (T.p (T.p x t) x) (T.p x t) ∧
      ∃ LR RR, RRy = T.p LR RR ∧ (x = LR ∨ x = RR) := by
    rcases hM.struct3 h1 with
      ⟨hL, _⟩ |
      ⟨hu, ⟨_, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
      ⟨_, _, _, heq, _, _, _, _, _, _⟩
    · have := congrArg sz hL; simp at this; omega
    · have := congrArg sz heq; simp at this; omega
    · rcases (hM.uh_sh hu ht' hs').1 with
        ⟨LR, RR, Lx, hRRy, hLRy, _, hLx, _⟩ | ⟨Ru, _, ht_eq, _⟩
      · injection hLRy with h1' _; subst h1'; exact ⟨hu, LR, RR, hRRy, hLx⟩
      · have := congrArg sz ht_eq; simp at this; omega
    · have := congrArg sz heq; simp at this; omega
  rcases h1_uh with ⟨hu_RRy, LR, RR, hRRy, hLx⟩
  -- ht1 cannot be RAW (t1 = T.p Ry z): violates h2 (s_raw => x = Ry; sh => sz Ry < sz x)!
  have ht1_hit : CodeN M RRy t1 (T.p x t) := by
    rcases ht1 with ⟨z, rfl | hc⟩
    · rcases hM.struct3 h2 with
        ⟨_, ⟨_, heq, _⟩ | ⟨_, _, hs⟩⟩ |
        ⟨hu2, _⟩ |
        ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
      · injection heq with h1' _; have := congrArg sz h1'; simp at this; omega
      · have hb := hM.code_L_bound hs; simp at hb; omega
      · exact False.elim (hM.out_pa hu2)
      · simp at hc_lt; omega
    · rcases hM.struct3 hc with
        ⟨hL, _⟩ |
        ⟨hu_c, _⟩ |
        ⟨_, _, _, _, _, hLR, hq_c, _, _, _⟩
      · exact False.elim (no_raw_and_uh_M hM hL hu_RRy)
      · exact hu_c
      · exact False.elim (no_uh_and_qh_M hM hu_RRy hq_c hLR)
  -- Helper: t1 cannot start with T.p x t (contradicts h2)!
  have ht1_not_sraw : ∀ r, t1 ≠ T.p (T.p x t) r := by
    intro r hEq; subst hEq
    rcases hM.struct3 h2 with
      ⟨_, ⟨_, heq, _⟩ | ⟨_, _, hs⟩⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
    · injection heq with h1' _; have := congrArg sz h1'; simp at this; omega
    · have hb := hM.code_L_bound hs; simp at hb; omega
    · exact hM.out_pa hu2
    · simp at hc_lt; omega
  -- Inspect hu_RRy (CodeN M (T.p LR RR) (T.p (T.p x t) x) (T.p x t)) and ht1_hit!
  rw [hRRy] at hu_RRy ht1_hit
  rcases hM.struct3 hu_RRy with
    ⟨hLR_eq, ⟨_, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨hu_R, ⟨_, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
    ⟨_, _, _, _, hc_lt, hLR_q, hq_R, _, _, _⟩
  · -- RRy is raw_sand: LR = T.p RR (T.p x t) => sz LR > sz x, so x = RR, contradicts hrow (RowN M RR x)!
    injection heq with _ hx_eq; subst hx_eq
    rcases hLx with rfl | rfl
    · have := congrArg sz hLR_eq; simp at this; omega
    · exact rowN_ne_self hM hrow
  · exact hM.out_pa hs
  · -- RRy is u_hit: x = RR contradicts hrow (RowN M RR x), so x = LR!
    injection heq with _ hx_eq; subst hx_eq
    have hx_LR : x = LR := by
      rcases hLx with rfl | rfl
      · rfl
      · exact False.elim (rowN_ne_self hM hrow)
    subst hx_LR
    -- Now ht1_hit : CodeN M (T.p x RR) t1 (T.p x t) MUST be u_hit + sh!
    rcases hM.struct3 ht1_hit with
      ⟨hL, _⟩ |
      ⟨hu_t1, ⟨r, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
      ⟨_, _, _, _, _, hLR_q, hq_t1, _, _, _⟩
    · exact no_raw_and_uh_M hM hL hu_R
    · exact ht1_not_sraw r rfl
    · -- UhShA or UhShB on (RR, T.p x t, x, t1) AND h2 : CodeN M (T.p (T.p (T.p x t) x) (T.p x t)) t1 x!
      rcases (hM.uh_sh hu_t1 ht' hs').1 with
        ⟨_, _, Lx, _, hx_eq, hxt_eq, _, hne⟩ | ⟨Rx, hx_eq, ht1_eq, _⟩
      · injection hxt_eq with _ ht_Lx; subst ht_Lx
        -- x = T.p t t1 ∧ t ≠ T.p t1 t1! Check h2 (s_raw => sz t1 > sz x; sh => CodeN M (T.p t t1) _ t1 => t = T.p t1 t1)!
        rcases hM.struct3 h2 with
          ⟨_, ⟨_, heq2, _⟩ | ⟨_, _, hs2⟩⟩ |
          ⟨hu2, _⟩ |
          ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
        · have h1' := congrArg sz heq2; have h2' := congrArg sz hx_eq; simp at h1' h2'; omega
        · exact hne (hM.pR_exact (hx_eq ▸ hs2))
        · exact hM.out_pa hu2
        · simp at hc_lt; omega
      · have h1' := congrArg sz ht1_eq; have h2' := congrArg sz hx_eq; simp at h1' h2'; omega
    · exact no_uh_and_qh_M hM hu_R hq_t1 hLR_q
  · exact hM.out_pa hs
  · -- hu_RRy is q_hit => ht1_hit MUST ALSO be q_hit => t1 = T.p (T.p x t) _, contradicts ht1_not_sraw!
    rcases hM.struct3 ht1_hit with
      ⟨hL, _⟩ |
      ⟨hu_t1, _⟩ |
      ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
    · rw [hL] at hc_lt; simp at hc_lt; omega
    · exact no_uh_and_qh_M hM hu_t1 hq_R hLR_q
    · exact ht1_not_sraw rb rfl

/-- Helper for Case 4 of `step_uh_sh_ab`: `h1` is `u_hit` + `sh`. -/
private theorem uh_sh_case4_uh_sh {M : Nat} (hM : Inv M) {Ly Ry x u t1 t s : T}
    (hu1 : CodeN M Ry u Ly) (ht1 : RowN M Ry t1) (hs1 : CodeN M u t1 x)
    (ht : RowN (M + 1) (T.p Ly Ry) t)
    (h2 : CodeN (M + 1) x t s) : UhShB (M + 1) x u s := by
  by_cases htu : t = u
  · subst htu
    rcases step_coa_shape hM (codeN_mono (Nat.le_succ M) hs1) h2 with
      ⟨c, _, _, _, hu_eq, hs_eq, _, _, _, _⟩
    exact ⟨c, hu_eq, hs_eq, h2⟩
  · -- t ≠ u: first handle ht RAW (t = T.p y z), then ht HIT (CodeN M Ry t Ly)!
    rcases ht with ⟨z, rfl | hct⟩
    · exfalso
      rcases step_q_atom hM h2 with ⟨Lx, Rx, hx_def⟩
      rw [hx_def] at h2
      rcases (hM.uh_sh hu1 ht1 hs1).1 with
        ⟨LRy, RRy, Lu, hRy, hLy, hu_eq, hLu, _⟩ | ⟨Ru, hLy, hx_eq, _⟩
      · rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
        · injection heq with hs_y _; subst hs_y
          rcases step_big_L_exact hM h2 (by rw [hLy, hx_def]; simp; omega) with ⟨L2, R2, heq2, hLR⟩
          injection heq2 with hL2 _; subst hL2
          have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def
          rcases hLR with rfl | rfl <;> (simp at h1' h2'; omega)
        · have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def; simp at h1' h2' ht_lt; omega
      · rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
        · injection heq with hs_y _; subst hs_y
          rcases step_big_L_exact hM h2 (by rw [hLy, hx_def]; simp; omega) with ⟨L2, R2, heq2, hLR⟩
          injection heq2 with hL2 _; subst hL2
          have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def
          rcases hLR with rfl | rfl <;> (simp at h1' h2'; omega)
        · have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def; simp at h1' h2' ht_lt; omega
    · -- ht is HIT: CodeN (M+1) (T.p Ly Ry) z t => huT : CodeN M Ry t Ly!
      have huT : CodeN M Ry t Ly := by
        rcases step_struct3 hM hct with
          ⟨hLy, _⟩ | ⟨hu_t, _⟩ | ⟨_, _, _, _, _, hLR, hq_t, _, _, _⟩
        · exact False.elim (no_raw_and_uh_M hM hLy hu1)
        · exact hu_t
        · exact False.elim (no_uh_and_qh_M hM hu1 hq_t hLR)
      rcases (hM.uh_sh hu1 ht1 hs1).1 with
        ⟨LRy, RRy, Lu, hRy, hLy, hu_eq, hLu, _⟩ | ⟨Ru, hLy, hx_eq, hcodeB⟩
      · -- Subcase 4A: Ly = T.p Lu x, u = T.p Ly Lu!
        by_cases ht_sraw : ∃ rt, t = T.p Ly rt
        · rcases ht_sraw with ⟨rt, rfl⟩
          rcases step_q_atom hM h2 with ⟨Lx, Rx, hx_def⟩
          rw [hx_def] at h2
          rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
          · injection heq with hs_Ly _; subst hs_Ly
            rcases step_struct3 hM h2 with
              ⟨hLx, _⟩ |
              ⟨hu2, _⟩ |
              ⟨ro2, _, hs_eq, _, _, _, hq2, hu2_q, _, _⟩
            · have h1' := congrArg sz hLx; have h2' := congrArg sz hLy; have h3' := congrArg sz hx_def
              simp at h1' h2' h3'; omega
            · rcases step_big_L_exact hM h2 (by rw [hLy, hx_def]; simp; omega) with ⟨L2, R2, heq2, hLR⟩
              have h := hLy.symm.trans heq2
              injection h with hLu_L2 _; subst hLu_L2
              rcases hLR with rfl | rfl
              · refine ⟨Lu, hu_eq, hLy, ?_⟩
                rw [hx_def]
                exact ⟨Rx, Ly, Lu, Lu, Or.inr hu2, Or.inl rfl, Or.inr hu2, Or.inl hu_eq⟩
              · exact False.elim (hM.code_a_pa (hLy ▸ hu2))
            · have h := hLy.symm.trans hs_eq
              injection h with hLu_Rx _; subst hLu_Rx
              refine ⟨Lu, hu_eq, hLy, ?_⟩
              rw [hx_def]
              exact ⟨T.p (T.p Lx Lu) Lx, Ly, Lu, Lu, Or.inr hu2_q, Or.inr hq2, Or.inr hu2_q, Or.inl hu_eq⟩
          · have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def; simp at h1' h2' ht_lt; omega
        · -- huT (CodeN M Ry t Ly) is sh!
          exfalso
          have hns_t : ∀ rt, t ≠ T.p Ly rt := fun rt h => ht_sraw ⟨rt, h⟩
          rw [hRy] at hu1 huT ht1
          rcases hM.struct3 huT with
            ⟨hLRy, _⟩ |
            ⟨huT', ⟨rt, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
            ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
          · have hLu_RRy : Lu = RRy := by
              rcases hLu with rfl | rfl
              · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy; simp at h1' h2'; omega
              · rfl
            subst hLu_RRy
            exact rowN_ne_self hM (hM.raw_sand_sraw_row (hLRy ▸ hu_eq ▸ hu1))
          · exact hns_t rt rfl
          · have hLu_LRy : Lu = LRy := by
              rcases hLu with rfl | rfl
              · rfl
              · rcases hM.struct3 (hu_eq ▸ hu1) with
                  ⟨hL, _⟩ |
                  ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hs⟩⟩ |
                  ⟨_, _, _, _, _, hLR_q, hq_u, _, _, _⟩
                · exact False.elim (no_raw_and_uh_M hM hL huT')
                · injection heq with _ hrr; subst hrr; exact False.elim (rowN_ne_self hM hrow)
                · exact False.elim (hM.out_pa hs)
                · exact False.elim (no_uh_and_qh_M hM huT' hq_u hLR_q)
            subst hLu_LRy
            rcases (hM.uh_sh huT' ht' hs').1 with
              ⟨_, _, L2, _, hLRy, hLy2, _, _⟩ | ⟨R2, hLRy, ht_eq, _⟩
            · have h := hLy.symm.trans hLy2
              injection h with _ hx_L2; subst hx_L2
              rw [hLy] at huT hu_eq
              rw [hLRy] at hu_eq huT ht1
              exact uh_sh_case4A_kill_huT_sh hM huT (hu_eq ▸ hs1) ht1
            · have h1' := congrArg sz hLRy; have h2' := congrArg sz ht_eq; have h3' := congrArg sz hLy
              simp at h1' h2' h3'; omega
          · exact hns_t rb rfl
      · -- Subcase 4B: Ly = T.p x Ru, x = T.p Ru u, sz u < sz x < sz Ly!
        exfalso
        by_cases ht_sraw : ∃ rt, t = T.p Ly rt
        · rcases ht_sraw with ⟨rt, rfl⟩
          rcases step_q_atom hM h2 with ⟨Lx, Rx, hx_def⟩
          rw [hx_def] at h2
          rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
          · injection heq with hs_Ly _; subst hs_Ly
            have hb := step_code_L_bound hM (hLy ▸ h2); rw [hx_def] at hb; omega
          · have h1' := congrArg sz hLy; have h2' := congrArg sz hx_def; simp at h1' h2' ht_lt; omega
        · have hns_t : ∀ rt, t ≠ T.p Ly rt := fun rt h => ht_sraw ⟨rt, h⟩
          have hns_u : ∀ ru, u ≠ T.p Ly ru := fun ru h => by
            have h1' := congrArg sz hLy; have h2' := congrArg sz hx_eq; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
          rw [hRy] at hu1 huT
          rcases hM.struct3 hu1 with
            ⟨hLRy, _⟩ |
            ⟨hu1', _⟩ |
            ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
          · -- Ry is raw_sand: huT is sh => CodeN M Ly _ t, where Ly = T.p (T.p Ru u) Ru => t = u!
            rcases hM.struct3 huT with
              ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLy_t⟩⟩ |
              ⟨huT', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · exact hns_t rt rfl
            · rw [hLy, hx_eq] at hLy_t
              exact htu (hM.raw_sand_diff hLy_t)
            · exact no_raw_and_uh_M hM hLRy huT'
            · rw [hLRy] at hc_lt; simp at hc_lt; omega
          · have hnraw : LRy ≠ T.p RRy Ly := fun heq => no_raw_and_uh_M hM heq hu1'
            exact htu (uh_sh_same_b_M hM huT hu1 hns_t hns_u hnraw)
          · exact hns_u rb rfl

/-- Helper: two outputs of the same `a` that are both larger than `a` must share the same left child! -/
private theorem same_q_big_same_L_M {M : Nat} (hM : Inv M) {a b1 b2 L1 R1 L2 R2 : T}
    (h1 : CodeN M a b1 (T.p L1 R1)) (h2 : CodeN M a b2 (T.p L2 R2))
    (hsz1 : sz a ≤ sz (T.p L1 R1)) (hsz2 : sz a ≤ sz (T.p L2 R2)) : L1 = L2 := by
  rcases hM.q_atom h1 with ⟨La, Ra, rfl⟩
  rcases hM.struct3 h1 with
    ⟨hLa, _⟩ |
    ⟨hu1, _⟩ |
    ⟨ro1, _, ho1, _, hc_lt, hLR, hq1, _, _, _⟩
  · have := congrArg sz hLa; simp at this hsz1; omega
  · have hL1 : L1 = La := by
      rcases hM.q_atom hu1 with ⟨LRa, RRa, hRa⟩
      rw [hRa] at hu1
      rcases hM.super_trich hu1 with ⟨r, heq⟩ | ⟨_, hlt⟩
      · injection heq
      · rw [hRa] at hsz1; simp at hsz1 hlt; omega
    rcases hM.struct3 h2 with
      ⟨hLa, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, _, _, hLR, hq2, _, _, _⟩
    · exact False.elim (no_raw_and_uh_M hM hLa hu1)
    · have hL2 : L2 = La := by
        rcases hM.q_atom hu2 with ⟨LRa, RRa, hRa⟩
        rw [hRa] at hu2
        rcases hM.super_trich hu2 with ⟨r, heq⟩ | ⟨_, hlt⟩
        · injection heq
        · rw [hRa] at hsz2; simp at hsz2 hlt; omega
      exact hL1.trans hL2.symm
    · exact False.elim (no_uh_and_qh_M hM hu1 hq2 hLR)
  · injection ho1 with hL1 _
    rcases hM.struct3 h2 with
      ⟨hLa, _⟩ |
      ⟨hu2, _⟩ |
      ⟨ro2, _, ho2, _, _, _, _, _, _, _⟩
    · rw [hLa] at hc_lt; simp at hc_lt; omega
    · exact False.elim (no_uh_and_qh_M hM hu2 hq1 hLR)
    · injection ho2 with hL2 _; exact hL1.trans hL2.symm

/-- Helper for Case 5.1 of `step_uh_sh_ab`: `h1` is `u_hit + s_raw`, `h2` is `raw_sand` (`u = T.p rx s`). -/
private theorem uh_sh_case5_1_raw2 {M : Nat} (hM : Inv M) {Ly Ry rx t s : T}
    (hu1 : CodeN M Ry (T.p rx s) Ly) (hrx : RowN M Ry rx)
    (ht : RowN (M + 1) (T.p Ly Ry) t)
    (h2 : CodeN (M + 1) (T.p (T.p rx s) rx) t s) :
    UhShA (T.p Ly Ry) (T.p (T.p rx s) rx) (T.p rx s) s := by
  -- Step 1: prove rx = Ly ∨ rx = Ry!
  have hrx_in : rx = Ly ∨ rx = Ry := by
    by_cases h1_sraw : rx = Ly
    · exact Or.inl h1_sraw
    · have hns_u : ∀ r, T.p rx s ≠ T.p Ly r := fun r h => h1_sraw (by injection h)
      rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
      rw [hRy] at hu1 hrx ht
      rcases hM.struct3 hu1 with
        ⟨hLRy, ⟨r, heq, _⟩ | ⟨_, _, hLy_u⟩⟩ |
        ⟨hu1', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
        ⟨_, rb, _, heq, _, _, _, _, _, _⟩
      · exact False.elim (hns_u r heq)
      · rcases rowN_raw_sand hM (hLRy ▸ hrx) with ⟨z, rfl⟩ | rfl
        · have hb := hM.code_L_bound hLy_u; simp at hb; omega
        · exact Or.inl rfl
      · exact False.elim (hns_u r heq)
      · -- Ry is u_hit & hu1 is sh: split UhShA vs UhShB on (RRy, Ly, LRy, T.p rx s)!
        have hnraw : LRy ≠ T.p RRy Ly := fun heq => no_raw_and_uh_M hM heq hu1'
        -- Extract ht: either RAW (t = T.p y z) or HIT (huT : CodeN M (T.p LRy RRy) t Ly)!
        have ht_info : (∃ z, t = T.p (T.p Ly (T.p LRy RRy)) z) ∨ CodeN M (T.p LRy RRy) t Ly := by
          rcases ht with ⟨z, rfl | hct⟩
          · exact Or.inl ⟨z, rfl⟩
          · rcases step_struct3 hM hct with
              ⟨hLy, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLR, hqT, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hLy hu1)
            · exact Or.inr huT
            · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLR)
        rcases (hM.uh_sh hu1' ht' hs').1 with
          ⟨_, _, Lu, _, hLRy, hLy_eq, _, _⟩ | ⟨Ru, hLRy, hu_eq, _⟩
        · -- Branch A on hu1: LRy = T.p Lu (T.p rx s), Ly = T.p LRy Lu => sz (T.p rx s) < sz LRy < sz Ly!
          exfalso
          rcases ht_info with ⟨z, rfl⟩ | huT
          · rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
            · injection heq with hs_y _
              have h1' := congrArg sz hLRy; have h2' := congrArg sz hs_y; simp at h1' h2'; omega
            · have h1' := congrArg sz hLRy; simp at h1' ht_lt; omega
          · -- h2 : CodeN (M+1) (T.p (T.p rx s) rx) t s => either t = T.p s r2 (Row rx r2) or CodeM s _ t (sz t < sz (T.p rx s))!
            rcases step_struct3 hM h2 with
              ⟨_, ⟨r2, rfl, hr2⟩ | ⟨_, _, hs2⟩⟩ |
              ⟨hu2, _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · have hns_t : ∀ r, T.p s r2 ≠ T.p Ly r := fun r h => by
                injection h with hs_Ly _; have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq
                rw [hs_Ly] at h1'; simp at h1' h2'; omega
              have heq := uh_sh_same_b_M hM hu1 huT hns_u hns_t hnraw
              injection heq with hrx_s hs_r2; subst hrx_s; subst hs_r2
              exact rowN_ne_self hM hr2
            · have ht_lt_u : sz t < sz (T.p rx s) := by
                rcases step_super_trich hM h2 with ⟨r, heq⟩ | ⟨_, ht_lt⟩
                · exact False.elim (hM.out_pa (heq ▸ hs2))
                · exact ht_lt
              have hns_t : ∀ r, t ≠ T.p Ly r := fun r h => by
                have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz h
                simp at h1' h2' h3' ht_lt_u; omega
              have heq := uh_sh_same_b_M hM hu1 huT hns_u hns_t hnraw
              rw [heq] at ht_lt_u; omega
            · exact hM.out_pa hu2
            · simp at hc_lt; omega
        · -- Branch B on hu1: LRy = T.p (T.p rx s) Ru, T.p rx s = T.p Ru Ly => rx = Ru ∧ s = Ly!
          injection hu_eq with hrx_Ru hs_Ly; subst hrx_Ru; subst hs_Ly
          -- Look at hrx : RowN M (T.p (T.p (T.p rx s) rx) RRy) rx!
          rcases hrx with ⟨zrx, hEq | hcrx⟩
          · have h1' := congrArg sz hEq; have h2' := congrArg sz hLRy; simp at h1' h2'; omega
          · have hurx : CodeN M RRy rx LRy := by
              rcases hM.struct3 hcrx with
                ⟨hL, _⟩ | ⟨hu_rx, _⟩ | ⟨_, _, _, _, _, hLR, hq_rx, _, _, _⟩
              · exact False.elim (no_raw_and_uh_M hM hL hu1')
              · exact hu_rx
              · exact False.elim (no_uh_and_qh_M hM hu1' hq_rx hLR)
            have hns_rx : ∀ r, rx ≠ T.p LRy r := fun r h => by
              have h1' := congrArg sz hLRy; have h2' := congrArg sz h; simp at h1' h2'; omega
            have hns_s : ∀ r, s ≠ T.p LRy r := fun r h => by
              have h1' := congrArg sz hLRy; have h2' := congrArg sz h; simp at h1' h2'; omega
            rcases hM.q_atom hu1' with ⟨L2, R2, hRRy⟩
            rw [hRRy] at hu1' hurx
            rcases hM.struct3 hu1' with
              ⟨hL2, _⟩ | ⟨hu1'', _⟩ | ⟨_, rb, _, heq, _, _, _, _, _, _⟩
            · -- RRy is raw_sand: hurx is sh => CodeN M LRy _ rx, where LRy = T.p (T.p rx s) rx => rx = s!
              rcases hM.struct3 hurx with
                ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hLRy_rx⟩⟩ |
                ⟨hu_rx', _⟩ |
                ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
              · exact False.elim (hns_rx r heq)
              · exact Or.inl (hM.raw_sand_diff (hLRy ▸ hLRy_rx))
              · exact False.elim (no_raw_and_uh_M hM hL2 hu_rx')
              · rw [hL2] at hc_lt; simp at hc_lt; omega
            · have hnraw2 : L2 ≠ T.p R2 LRy := fun heq => no_raw_and_uh_M hM heq hu1''
              exact Or.inl (uh_sh_same_b_M hM hurx hu1' hns_rx hns_s hnraw2)
            · exact False.elim (hns_s rb heq)
      · exact False.elim (hns_u rb heq)
  -- Step 2: prove rx ≠ T.p s s!
  refine ⟨Ly, Ry, rx, rfl, rfl, rfl, hrx_in, ?_⟩
  intro hpp; subst hpp
  rcases step_struct3 hM h2 with
    ⟨_, ⟨r2, rfl, hr2⟩ | ⟨t2, ht2, hs2⟩⟩ |
    ⟨hu2, _⟩ |
    ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
  · -- r2 = T.p (T.p s s) z2 by rowN_no_pp!
    rcases rowN_no_pp hM hr2 with ⟨z2, rfl⟩
    have hrx_Ly : T.p s s = Ly := by
      rcases hrx_in with h | h
      · exact h
      · exact False.elim (rowN_ne_self hM (h ▸ hrx))
    subst hrx_Ly
    rcases ht with ⟨z, heq | hct⟩
    · injection heq with hs_y _; have := congrArg sz hs_y; simp at this; omega
    · have huT : CodeN M Ry (T.p s (T.p (T.p s s) z2)) (T.p s s) := by
        rcases step_struct3 hM hct with
          ⟨hL, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLR, hqT, _, _, _⟩
        · exact False.elim (no_raw_and_uh_M hM hL hu1)
        · exact huT
        · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLR)
      rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
      rw [hRy] at huT
      rcases hM.struct3 huT with
        ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hpp_c⟩⟩ |
        ⟨huT', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
        ⟨_, _, _, heq, _, _, _, _, _, _⟩
      · injection heq with h1 _; have := congrArg sz h1; simp at this; omega
      · exact hM.no_pp hpp_c
      · injection heq with h1 _; have := congrArg sz h1; simp at this; omega
      · rcases (hM.uh_sh huT' ht' hs').1 with
          ⟨_, _, Lu, _, hLRy, hss, _, _⟩ | ⟨Ru, _, ht_eq, _⟩
        · have h1' := congrArg sz hLRy; have h2' := congrArg sz hss; simp at h1' h2'; omega
        · injection ht_eq with _ h2'; have := congrArg sz h2'; simp at this; omega
      · injection heq with h1 _; have := congrArg sz h1; simp at this; omega
  · rcases rowN_no_pp hM ht2 with ⟨z2, rfl⟩
    rcases hM.q_atom hs2 with ⟨Ls, Rs, hs_eq⟩
    rw [hs_eq] at hs2
    rcases hM.super_trich hs2 with ⟨r, heq⟩ | ⟨_, hlt⟩
    · injection heq with h1 _; subst h1; exact hM.out_pa (hs_eq ▸ hs2)
    · simp at hlt; omega
  · exact hM.out_pa hu2
  · simp at hc_lt; omega

/-- Helper for Case 5.2 of `step_uh_sh_ab`: `h1` is `u_hit + s_raw`, `h2` is `q_hit`. -/
private theorem uh_sh_case5_2_qh2 {M : Nat} (hM : Inv M) {Ly Ry u rx t s ro rb : T}
    (hu1 : CodeN M Ry u Ly) (hrx : RowN M Ry rx)
    (hs_eq : s = T.p rx ro) (ht_eq : t = T.p s rb) (hu_lt : sz u < sz rx)
    (hLR : ∃ Lrx Rrx, rx = T.p Lrx Rrx ∧ (Lrx = u ∨ Rrx = u))
    (hro : RowN M u ro)
    (ht : RowN (M + 1) (T.p Ly Ry) t) : False := by
  subst hs_eq; subst ht_eq
  rcases ht with ⟨z, heq | hct⟩
  · -- ht is RAW: T.p (T.p rx ro) rb = T.p (T.p Ly Ry) z => Ly = rx ∧ Ry = ro!
    injection heq with hy_eq _
    injection hy_eq with hLy_rx hRy_ro
    subst hLy_rx; subst hRy_ro
    rcases hLR with ⟨Lrx, Rrx, rfl, rfl | rfl⟩
    · exact hM.out_pb hu1
    · rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
      rw [hRy] at hu1
      rcases hM.super_trich hu1 with ⟨r, heq2⟩ | ⟨_, hu_lt_L⟩
      · have := congrArg sz heq2; simp at this; omega
      · rcases hro with ⟨z0, hEq0 | hco⟩
        · have h := hRy.symm.trans hEq0; injection h with hLRy _; subst hLRy; omega
        · rcases hM.coa_shape hco (hRy ▸ hu1) with ⟨c, _, _, _, hu_eq, _, _, _, _, _⟩
          have := congrArg sz hu_eq; simp at this; omega
  · -- ht is HIT => huT : CodeN M Ry (T.p (T.p rx ro) rb) Ly!
    have huT : CodeN M Ry (T.p (T.p rx ro) rb) Ly := by
      rcases step_struct3 hM hct with
        ⟨hLy, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLRq, hqT, _, _, _⟩
      · exact False.elim (no_raw_and_uh_M hM hLy hu1)
      · exact huT
      · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLRq)
    by_cases ht_sraw : T.p rx ro = Ly
    · subst ht_sraw
      exact rowN_no_L1 hM hrx ⟨u, Or.inr hu1⟩
    · have hns_t : ∀ r, T.p (T.p rx ro) rb ≠ T.p Ly r := fun r h => ht_sraw (by injection h)
      rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
      rw [hRy] at hu1 huT hrx
      rcases hM.struct3 huT with
        ⟨hLRy, ⟨r, heq, _⟩ | ⟨_, _, hLy_t⟩⟩ |
        ⟨huT', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
        ⟨_, rb', _, heq, _, _, _, _, _, _⟩
      · exact hns_t r heq
      · rcases rowN_raw_sand hM (hLRy ▸ hrx) with ⟨z, rfl⟩ | rfl
        · have hb := hM.code_L_bound hLy_t; simp at hb; omega
        · have hb := hM.code_L_bound hLy_t; simp at hb; omega
      · exact hns_t r heq
      · -- Ry is u_hit & huT is sh!
        by_cases hu_sraw : ∃ r, u = T.p Ly r
        · rcases hu_sraw with ⟨r, hu_def⟩
          rcases (hM.uh_sh huT' ht' hs').1 with
            ⟨_, _, Lu, _, hLRy, hLy_eq, _, _⟩ | ⟨Ru, _, ht_def, hcode⟩
          · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz hu_def
            simp at h1' h2' h3'; omega
          · have hb := hM.code_L_bound hcode; have h3' := congrArg sz hu_def; simp at hb h3'; omega
        · have hns_u : ∀ r, u ≠ T.p Ly r := fun r h => hu_sraw ⟨r, h⟩
          have hnraw : LRy ≠ T.p RRy Ly := fun heq => no_raw_and_uh_M hM heq huT'
          have heq := uh_sh_same_b_M hM hu1 huT hns_u hns_t hnraw
          have := congrArg sz heq; simp at this; omega
      · exact hns_t rb' heq

/-- Helper for Case 5.3c (`rx = Ly`, `hu2` `sh`):
    `CodeN M Ly s u` (sh) ∧ `CodeN M Ly rt (T.p s r2)` ∧ `RowN M Ly r2` → False! -/
private theorem uh_sh_case5_3c_rx_Ly {M : Nat} (hM : Inv M) {Ly u s r2 rt : T}
    (hu2 : CodeN M Ly s u) (hns_s : ∀ r, s ≠ T.p u r)
    (ht_c : CodeN M Ly rt (T.p s r2)) (hr2 : RowN M Ly r2) : False := by
  rcases hM.q_atom hu2 with ⟨LLy, RLy, rfl⟩
  rcases hM.struct3 hu2 with
    ⟨hLLy, ⟨r, heq, _⟩ | ⟨_, _, hcu⟩⟩ |
    ⟨hu2', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, _⟩
  · exact hns_s r heq
  · have heq := hM.raw_sand_diff (hLLy ▸ ht_c)
    exact hM.no_pL (heq ▸ hcu)
  · exact hns_s r heq
  · -- Ly is u_hit & hu2 is sh!
    have ht_uh : CodeN M RLy (T.p s r2) LLy := by
      rcases hM.struct3 ht_c with
        ⟨hL, _⟩ | ⟨hu_t, _⟩ | ⟨_, _, _, _, _, hLR, hq_t, _, _, _⟩
      · exact False.elim (no_raw_and_uh_M hM hL hu2')
      · exact hu_t
      · exact False.elim (no_uh_and_qh_M hM hu2' hq_t hLR)
    rcases (hM.uh_sh hu2' ht' hs').1 with
      ⟨_, _, Lu, _, hLLy, hu_eq, _, _⟩ | ⟨Ru, hLLy, hs_eq, _⟩
    · -- Branch A on hu2: LLy = T.p Lu s, u = T.p LLy Lu!
      have hns_t : ∀ r, T.p s r2 ≠ T.p LLy r := fun r h => by
        injection h with hs_L _; have := congrArg sz hLLy; rw [hs_L] at this; simp at this; omega
      rcases hM.q_atom ht_uh with ⟨LRL, RRL, hRLy⟩
      rw [hRLy] at ht_uh hu2'
      rcases hM.struct3 ht_uh with
        ⟨hLRL, ⟨r, heq, _⟩ | ⟨_, _, hLLy_t⟩⟩ |
        ⟨ht_uh', ⟨r, heq, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
        ⟨_, rb, _, heq, _, _, _, _, _, _⟩
      · exact hns_t r heq
      · -- RLy is raw_sand: hLLy_t : CodeN M LLy _ (T.p s r2) with LLy = T.p Lu s!
        -- Helper: if r2 has sz > sz LLy (or L = LLy), hLLy_t is q_hit => RowN M Lu r2 => sz (L r2) ≤ sz Lu < sz LLy!
        have kill_r2_big : ∀ {Lr2 Rr2}, r2 = T.p Lr2 Rr2 → sz LLy ≤ sz Lr2 → False := by
          intro Lr2 Rr2 hr2_eq hge
          rw [hLLy] at hLLy_t
          rcases hM.struct3 hLLy_t with
            ⟨hLu, _⟩ |
            ⟨hu_s, _⟩ |
            ⟨_, _, hs_t, _, _, _, _, _, hrow_Lu, _⟩
          · have h1' := congrArg sz hLu; have h2' := congrArg sz hLLy; have h3' := congrArg sz hr2_eq
            simp at h1' h2' h3'; omega
          · exact hM.code_a_pa hu_s
          · injection hs_t with _ hr2_ro; subst hr2_ro
            have hL := rowN_L_le hM (hr2_eq ▸ hrow_Lu)
            have h2' := congrArg sz hLLy; simp at h2'; omega
        rcases hr2 with ⟨z2, rfl | hcr2⟩
        · exact kill_r2_big rfl (by simp; omega)
        · have hur2 : CodeN M (T.p LRL RRL) r2 LLy := by
            rcases hM.struct3 hcr2 with
              ⟨hL, _⟩ | ⟨hu_r, _⟩ | ⟨_, _, _, _, _, hLR, hq_r, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hL (hRLy ▸ hu2'))
            · exact hRLy ▸ hu_r
            · exact False.elim (no_uh_and_qh_M hM (hRLy ▸ hu2') hq_r hLR)
          rcases hM.struct3 hur2 with
            ⟨_, ⟨r, rfl, _⟩ | ⟨_, _, hLLy_r2⟩⟩ |
            ⟨hur2', _⟩ |
            ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
          · exact kill_r2_big rfl (Nat.le_refl _)
          · -- hLLy_t : CodeN M (T.p Lu s) _ (T.p s r2) AND hLLy_r2 : CodeN M (T.p Lu s) _ r2!
            rw [hLLy] at hLLy_t hLLy_r2
            rcases hM.struct3 hLLy_t with
              ⟨hLu, _⟩ |
              ⟨hu_s, _⟩ |
              ⟨ro_t, _, hs_t, _, hc_lt, hLR_s, hq_s, _, hrow_Lu, _⟩
            · have heq := hM.raw_sand_diff (hLu ▸ hLLy_r2)
              have := congrArg sz heq; simp at this; omega
            · exact hM.code_a_pa hu_s
            · rcases hM.struct3 hLLy_r2 with
                ⟨hLu, _⟩ |
                ⟨hu_r, _⟩ |
                ⟨ro_r, _, hr2_eq, _, _, _, _, _, _, _⟩
              · rw [hLu] at hc_lt; simp at hc_lt; omega
              · exact no_uh_and_qh_M hM hu_r hq_s hLR_s
              · injection hs_t with _ hr2_ro; subst hr2_ro
                have hL := rowN_L_le hM (hr2_eq ▸ hrow_Lu); omega
          · exact no_raw_and_uh_M hM hLRL hur2'
          · rw [hLRL] at hc_lt; simp at hc_lt; omega
      · exact hns_t r heq
      · -- RLy is u_hit & ht_uh is sh!
        rcases (hM.uh_sh ht_uh' ht'' hs'').1 with
          ⟨_, _, L2, _, hLRL, hLLy2, _, _⟩ | ⟨R2, _, ht_def, _⟩
        · -- LRL = T.p L2 (T.p s r2), LLy = T.p LRL L2 => sz (T.p s r2) < sz LLy!
          have hr2_hit : CodeN M (T.p LRL RRL) r2 LLy := by
            rcases hr2 with ⟨z2, rfl | hcr2⟩
            · have h1' := congrArg sz hLRL; have h2' := congrArg sz hLLy2; simp at h1' h2'; omega
            · rcases hM.struct3 hcr2 with
                ⟨hL, _⟩ | ⟨hu_r, _⟩ | ⟨_, _, _, _, _, hLR, hq_r, _, _, _⟩
              · exact False.elim (no_raw_and_uh_M hM hL (hRLy ▸ hu2'))
              · exact hRLy ▸ hu_r
              · exact False.elim (no_uh_and_qh_M hM (hRLy ▸ hu2') hq_r hLR)
          have hns_r2 : ∀ r, r2 ≠ T.p LLy r := fun r h => by
            have h1' := congrArg sz hLRL; have h2' := congrArg sz hLLy2; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          have hnraw : LRL ≠ T.p RRL LLy := fun heq => no_raw_and_uh_M hM heq ht_uh'
          have heq := uh_sh_same_b_M hM hr2_hit ht_uh hns_r2 hns_t hnraw
          have := congrArg sz heq; simp at this; omega
        · injection ht_def with _ hr2_LLy; subst hr2_LLy
          exact rowN_ne_pL hM hr2
      · exact hns_t rb heq
    · -- Branch B on hu2: LLy = T.p s Ru, s = T.p Ru u!
      have hns_t : ∀ r, T.p s r2 ≠ T.p LLy r := fun r h => by
        injection h with hs_L _; have := congrArg sz hLLy; rw [hs_L] at this; simp at this; omega
      have hns_u : ∀ r, u ≠ T.p LLy r := fun r h => by
        have h1' := congrArg sz hLLy; have h2' := congrArg sz hs_eq; have h3' := congrArg sz h
        simp at h1' h2' h3'; omega
      rcases hM.q_atom ht_uh with ⟨LRL, RRL, hRLy⟩
      rw [hRLy] at ht_uh hu2'
      rcases hM.struct3 ht_uh with
        ⟨hLRL, ⟨r, heq, _⟩ | ⟨_, _, hLLy_t⟩⟩ |
        ⟨ht_uh', _⟩ |
        ⟨_, rb, _, heq, _, _, _, _, _, _⟩
      · exact hns_t r heq
      · rw [hLLy, hs_eq] at hLLy_t
        have heq := hM.raw_sand_diff hLLy_t
        have h1' := congrArg sz heq; have h2' := congrArg sz hs_eq; simp at h1' h2'; omega
      · have hnraw : LRL ≠ T.p RRL LLy := fun heq => no_raw_and_uh_M hM heq ht_uh'
        have heq := uh_sh_same_b_M hM ht_uh hu2' hns_t hns_u hnraw
        have h1' := congrArg sz heq; have h2' := congrArg sz hs_eq; simp at h1' h2'; omega
      · exact hns_t rb heq
  · exact hns_s rb heq

/-- Helper for Case 5.3c (`rx = T.p Ry z`, `Ry` raw_sand of `(w, Ly)`, `hu2` `sh`):
    `CodeN M Ly ru u` ∧ `CodeN M Ly rt (T.p s r2)` ∧ `RowN M w ru` ∧ `RowN M w rt` ∧
    `CodeN M (T.p (T.p (T.p w Ly) w) z) s u` (sh) ∧ `RowN M (T.p (T.p (T.p w Ly) w) z) r2` → False! -/
private theorem uh_sh_case5_3c_rx_raw {M : Nat} (hM : Inv M) {w Ly z u s r2 ru rt : T}
    (_hru : RowN M w ru) (hcu : CodeN M Ly ru u)
    (hrt : RowN M w rt) (hct : CodeN M Ly rt (T.p s r2))
    (hu2 : CodeN M (T.p (T.p (T.p w Ly) w) z) s u) (hns_s : ∀ r, s ≠ T.p u r)
    (hr2 : RowN M (T.p (T.p (T.p w Ly) w) z) r2) : False := by
  rcases hM.struct3 hu2 with
    ⟨hRy_eq, ⟨r, heq, _⟩ | ⟨_, _, hwu⟩⟩ |
    ⟨hu2', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
    ⟨_, rb, _, heq, _, _, _, _, _, _⟩
  · exact hns_s r heq
  · -- Ry = T.p (T.p w Ly) w = T.p z u => z = T.p w Ly ∧ u = w!
    injection hRy_eq with hz_eq hu_w
    subst hz_eq; subst u
    -- hr2 : RowN M (T.p (T.p (T.p w Ly) w) (T.p w Ly)) r2 => r2 = w ∨ r2 = T.p rx _!
    rcases rowN_raw_sand hM hr2 with ⟨z2, rfl⟩ | hr2_eq
    · have hLR := hM.code_LR_bound hct; simp at hLR; omega
    · subst r2
      rcases hM.q_atom hct with ⟨LLy, RLy, hLy⟩
      rw [hLy] at hct hcu
      rcases hM.struct3 hct with
        ⟨hLLy, ⟨r, rfl, _⟩ | ⟨_, _, _⟩⟩ |
        ⟨hct', ⟨r, rfl, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
        ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
      · exact rowN_no_L2 hM ⟨_, Or.inr hwu⟩ hrt
      · have heq := hM.raw_sand_diff (hLLy ▸ hcu)
        have := congrArg sz heq; simp at this; omega
      · exact rowN_no_L2 hM ⟨_, Or.inr hwu⟩ hrt
      · -- Ly is u_hit & hct is sh!
        rcases (hM.uh_sh hct' ht'' hs'').1 with
          ⟨_, _, L2, _, hLLy, ht_eq, _, _⟩ | ⟨R2, hLLy, hrt_eq, _⟩
        · injection ht_eq with hs_L hw_L2; subst hw_L2; rw [hLLy] at hs_L
          exact hM.out_pa (hs_L ▸ hwu)
        · -- Branch B on hct: LLy = T.p rt R2, rt = T.p R2 (T.p s w)!
          -- Compare hcu (CodeN M (T.p LLy RLy) ru w) => hcu' : CodeN M RLy w LLy (sh!)
          -- with hct' : CodeN M RLy (T.p s w) LLy (sh!)!
          have hcu' : CodeN M RLy w LLy := by
            rcases hM.struct3 hcu with
              ⟨hL, _⟩ | ⟨hu_w, _⟩ | ⟨_, _, _, _, _, hLR, hq_w, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hL hct')
            · exact hu_w
            · exact False.elim (no_uh_and_qh_M hM hct' hq_w hLR)
          have hns_w : ∀ r, w ≠ T.p LLy r := fun r h => by
            have h1' := congrArg sz hLLy; have h2' := congrArg sz hrt_eq; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          have hns_sw : ∀ r, T.p s w ≠ T.p LLy r := fun r h => by
            have h1' := congrArg sz hLLy; have h2' := congrArg sz hrt_eq; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          rcases hM.q_atom hct' with ⟨LRL, RRL, hRLy⟩
          rw [hRLy] at hct' hcu'
          rcases hM.struct3 hct' with
            ⟨hLRL, _⟩ | ⟨hct'', _⟩ | ⟨_, rb, _, heq, _, _, _, _, _, _⟩
          · rcases hM.struct3 hcu' with
              ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hLLy_w⟩⟩ |
              ⟨hcu'', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · exact hns_w r heq
            · rw [hLLy, hrt_eq] at hLLy_w
              have heq := hM.raw_sand_diff hLLy_w
              have := congrArg sz heq; simp at this; omega
            · exact no_raw_and_uh_M hM hLRL hcu''
            · rw [hLRL] at hc_lt; simp at hc_lt; omega
          · have hnraw : LRL ≠ T.p RRL LLy := fun heq => no_raw_and_uh_M hM heq hct''
            have heq := uh_sh_same_b_M hM hcu' hct' hns_w hns_sw hnraw
            have := congrArg sz heq; simp at this; omega
          · exact hns_sw rb heq
      · exact rowN_no_L2 hM ⟨_, Or.inr hwu⟩ hrt
  · exact hns_s r heq
  · rcases (hM.uh_sh hu2' ht' hs').1 with
      ⟨_, _, _, _, _, hu_eq, _, _⟩ | ⟨Ru, hRy_eq, hs_eq, _⟩
    · have hb := hM.code_L_bound (hu_eq ▸ hcu); simp at hb; omega
    · injection hRy_eq with hs_L _; rw [← hs_L] at hs_eq
      injection hs_eq with _ hu_Ly; subst hu_Ly; exact hM.selfL hcu
  · exact hns_s rb heq

/-- Helper for Case 5.3d (`Ly = R rx`, `hu2` `q_hit`):
    `CodeN M Ry (T.p Ly t) Ly` ∧ `CodeN M Ry t Ly` ∧ `RowN M Ry (T.p Lrx Ly)` ∧
    `CodeN M (T.p Lrx Ly) (T.p (T.p Ly t) Ly) (T.p Ly t)` [q_hit] → False! -/
private theorem uh_sh_case5_3d_LyR_qh {M : Nat} (hM : Inv M) {Ly Ry Lrx t : T}
    (hu1 : CodeN M Ry (T.p Ly t) Ly) (huT : CodeN M Ry t Ly)
    (hrx : RowN M Ry (T.p Lrx Ly))
    (hLrx_lt : sz Lrx < sz Ly)
    (_hLR_Ly : ∃ LL RL, Ly = T.p LL RL ∧ (LL = Lrx ∨ RL = Lrx))
    (hq2 : CodeN M Ly (T.p (T.p Lrx Ly) Lrx) (T.p Lrx Ly))
    (hrow_Lrx : RowN M Lrx t) : False := by
  rcases hrx with ⟨zrx, hEq_rx | hcrx⟩
  · -- rx = T.p Ry zrx => Lrx = Ry ∧ Ly = zrx, so sz Ry < sz Ly!
    injection hEq_rx with hLrx_Ry _
    subst hLrx_Ry
    rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
    rw [hRy] at huT
    rcases hM.super_trich huT with ⟨rt, rfl⟩ | ⟨hLy_lt, _⟩
    · exact rowN_no_L1 hM ⟨T.p Ly (T.p Ly rt), Or.inr hu1⟩ hrow_Lrx
    · rw [← hRy] at hLy_lt; omega
  · -- hcrx : CodeN M Ry zrx (T.p Lrx Ly)!
    by_cases ht_sraw : ∃ rt, t = T.p Ly rt
    · rcases ht_sraw with ⟨rt, rfl⟩
      have hL := rowN_L_le hM hrow_Lrx; omega
    · have hns_t : ∀ rt, t ≠ T.p Ly rt := fun rt h => ht_sraw ⟨rt, h⟩
      rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
      rw [hRy] at hu1 huT hcrx
      rcases hM.struct3 huT with
        ⟨hLRy, _⟩ |
        ⟨huT', ⟨rt, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
        ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
      · have heq := hM.raw_sand_diff (hLRy ▸ hcrx)
        have := congrArg sz heq; simp at this; omega
      · exact hns_t rt rfl
      · rcases (hM.uh_sh huT' ht' hs').1 with
          ⟨_, _, LL, _, hLRy, hLy_eq, _, _⟩ | ⟨R2, hLRy, ht_eq, hLy_t⟩
        · -- Ly = T.p (T.p LL t) LL is raw sand of (LL, t) => hq2 gives T.p Lrx Ly = t, impossible!
          have hq2' := hq2; rw [hLy_eq, hLRy] at hq2'
          have heq := hM.raw_sand_diff hq2'
          have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz heq
          simp at h1' h2' h3'; omega
        · -- Branch B: LRy = T.p t R2, t = T.p R2 Ly, hLy_t : CodeN M Ly LRy (T.p R2 Ly)!
          -- Compare hLy_t (output T.p R2 Ly, sz > sz Ly) and hq2 (output T.p Lrx Ly, sz > sz Ly)!
          have hR2_Lrx : R2 = Lrx :=
            same_q_big_same_L_M hM (ht_eq ▸ hLy_t) hq2 (by simp; omega) (by simp; omega)
          subst R2
          -- Now t = T.p Lrx Ly = rx! And LRy = T.p (T.p Lrx Ly) Lrx!
          -- Check hcrx : CodeN M (T.p LRy RRy) zrx (T.p Lrx Ly) => CodeN M RRy (T.p Lrx Ly) LRy (sh!)
          -- AND huT' : CodeN M RRy Ly LRy (sh!)!
          have hcrx' : CodeN M RRy (T.p Lrx Ly) LRy := by
            rcases hM.struct3 hcrx with
              ⟨hL, _⟩ | ⟨hu_r, _⟩ | ⟨_, _, _, _, _, hLRq, hq_r, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hL huT')
            · exact hu_r
            · exact False.elim (no_uh_and_qh_M hM huT' hq_r hLRq)
          have hns_rx : ∀ r, T.p Lrx Ly ≠ T.p LRy r := fun r h => by
            have h1' := congrArg sz hLRy; have h2' := congrArg sz ht_eq; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          have hns_Ly : ∀ r, Ly ≠ T.p LRy r := fun r h => by
            have h1' := congrArg sz hLRy; have h2' := congrArg sz ht_eq; have h3' := congrArg sz h
            simp at h1' h2' h3'; omega
          rcases hM.q_atom huT' with ⟨L2, R2', hRRy⟩
          rw [hRRy] at huT' hcrx'
          rcases hM.struct3 huT' with
            ⟨hL2, _⟩ | ⟨huT'', _⟩ | ⟨_, rb, _, heq, _, _, _, _, _, _⟩
          · rcases hM.struct3 hcrx' with
              ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hLRy_rx⟩⟩ |
              ⟨hcrx'', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · exact hns_rx r heq
            · rw [hLRy, ht_eq] at hLRy_rx
              have heq := hM.raw_sand_diff hLRy_rx
              have := congrArg sz heq; simp at this; omega
            · exact no_raw_and_uh_M hM hL2 hcrx''
            · rw [hL2] at hc_lt; simp at hc_lt; omega
          · have hnraw : L2 ≠ T.p R2' LRy := fun heq => no_raw_and_uh_M hM heq huT''
            have heq := uh_sh_same_b_M hM hcrx' huT' hns_rx hns_Ly hnraw
            have := congrArg sz heq; simp at this; omega
          · exact hns_Ly rb heq
      · exact hns_t rb rfl

/-- Helper for Case 5.3 of `step_uh_sh_ab`: `h1` is `u_hit + s_raw`, `h2` is `u_hit` (`CodeN M rx s u`). -/
private theorem uh_sh_case5_3_uh2 {M : Nat} (hM : Inv M) {Ly Ry u rx t s : T}
    (hu1 : CodeN M Ry u Ly) (hrx : RowN M Ry rx)
    (ht : RowN (M + 1) (T.p Ly Ry) t)
    (hu2 : CodeN M rx s u)
    (h2s : (∃ r2, t = T.p s r2 ∧ RowN M rx r2) ∨ (∃ t2, RowN M rx t2 ∧ CodeN M s t2 t)) : False := by
  rcases h2s with ⟨r2, rfl, hr2⟩ | ⟨t2, ht2, hs2⟩
  · -- Subcases 5.3a & 5.3c: h2 is s_raw (t = T.p s r2, RowN M rx r2)!
    rcases ht with ⟨z, heq | hct⟩
    · -- 5.3a: ht RAW => s = T.p Ly Ry!
      injection heq with hs_y _; subst hs_y
      rcases hM.q_atom hu2 with ⟨Lrx, Rrx, hrx_eq⟩
      rw [hrx_eq] at hu2
      rcases hM.super_trich hu2 with ⟨r, heq2⟩ | ⟨_, hy_lt⟩
      · injection heq2 with hLy_u _; subst hLy_u; exact hM.selfR hu1
      · have hL := rowN_L_le hM (hrx_eq ▸ hrx); simp at hy_lt; omega
    · -- 5.3c: ht HIT => huT : CodeN M Ry (T.p s r2) Ly!
      have huT : CodeN M Ry (T.p s r2) Ly := by
        rcases step_struct3 hM hct with
          ⟨hLy, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLR, hqT, _, _, _⟩
        · exact False.elim (no_raw_and_uh_M hM hLy hu1)
        · exact huT
        · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLR)
      by_cases ht_sraw : s = Ly
      · subst ht_sraw
        -- hu2 : CodeN M rx s u, hu1 : CodeN M Ry u s, huT : CodeN M Ry (T.p s r2) s!
        by_cases hu2_sraw : ∃ r, s = T.p u r
        · rcases hu2_sraw with ⟨r, hs_def⟩
          have hns_u : ∀ ru, u ≠ T.p s ru := fun ru h => by
            have h1' := congrArg sz hs_def; have h2' := congrArg sz h; simp at h1' h2'; omega
          rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
          rw [hRy] at hu1
          rcases hM.struct3 hu1 with
            ⟨_, ⟨ru, heq, _⟩ | ⟨_, _, hs_u⟩⟩ |
            ⟨hu1', ⟨ru, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
            ⟨_, rb, _, heq, _, _, _, _, _, _⟩
          · exact hns_u ru heq
          · exact hM.no_pL (hs_def ▸ hs_u)
          · exact hns_u ru heq
          · rcases (hM.uh_sh hu1' ht' hs').1 with
              ⟨_, _, Lu, _, hLRy, hs_eq, _, _⟩ | ⟨Ru, _, hu_eq, _⟩
            · have h := hs_def.symm.trans hs_eq; injection h with hu_L _
              rw [hLRy] at hu_L; have := congrArg sz hu_L; simp at this; omega
            · have h1' := congrArg sz hu_eq; have h2' := congrArg sz hs_def; simp at h1' h2'; omega
          · exact hns_u rb heq
        · -- hu2 : CodeN M rx s u is sh!
          have hns_s : ∀ r, s ≠ T.p u r := fun r h => hu2_sraw ⟨r, h⟩
          rcases hrx with ⟨zrx, rfl | hcrx⟩
          · -- hrx RAW (rx = T.p Ry zrx): inspect hu2 : CodeN M (T.p Ry zrx) s u [sh]!
            rcases hM.struct3 hu2 with
              ⟨hRy_eq, ⟨r, heq, _⟩ | ⟨_, _, hcu⟩⟩ |
              ⟨hu2', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
              ⟨_, rb, _, heq, _, _, _, _, _, _⟩
            · exact hns_s r heq
            · -- Ry = T.p zrx u => rx = T.p (T.p zrx u) zrx (raw sand of (zrx, u))!
              -- hr2 : RowN M rx r2 => r2 = u ∨ r2 = T.p rx _!
              -- Meanwhile huT : CodeN M (T.p zrx u) (T.p s r2) s => RowN M u r2 (if raw/uh) or q_hit (impossible since s = T.p u _)!
              have hrow_u : RowN M u r2 := by
                rcases hM.struct3 (hRy_eq ▸ huT) with
                  ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hcs⟩⟩ |
                  ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hcs⟩⟩ |
                  ⟨_, _, hs_eq, _, _, _, _, _, _, _⟩
                · injection heq with _ hr; subst hr; exact hrow
                · exact False.elim (hM.out_pa hcs)
                · injection heq with _ hr; subst hr; exact hrow
                · exact False.elim (hM.out_pa hcs)
                · exact False.elim (hns_s _ hs_eq)
              rcases rowN_raw_sand hM (hRy_eq ▸ hr2) with ⟨z2, rfl⟩ | rfl
              · have hL := rowN_L_le hM hrow_u; simp at hL; omega
              · exact rowN_ne_self hM hrow_u
            · exact hns_s r heq
            · rcases (hM.uh_sh hu2' ht' hs').1 with
                ⟨_, _, Lu, _, hRy_eq, hu_eq, _, _⟩ | ⟨Ru, hRy_eq, hs_eq, _⟩
              · exact hM.code_a_pa (hu_eq ▸ hu1)
              · exact hM.no_pL (hRy_eq ▸ hu1)
            · exact hns_s rb heq
          · -- hrx HIT (hcrx : CodeN M Ry zrx rx)!
            rcases hM.q_atom hu2 with ⟨Lrx, Rrx, hrx_eq⟩
            rw [hrx_eq] at hu2 hcrx hr2
            have hs_lt_Lrx : sz s < sz Lrx := by
              rcases hM.super_trich hu2 with ⟨r, heq⟩ | ⟨_, hlt⟩
              · exact False.elim (hns_s r heq)
              · exact hlt
            -- Ry cannot be raw_sand (rx = s) or q_hit (L rx = R Ry = L s => sz Lrx < sz s)!
            rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
            rw [hRy] at hu1 huT hcrx
            rcases hM.struct3 hu1 with
              ⟨hLRy, _⟩ |
              ⟨hu1', _⟩ |
              ⟨ro1, _, hs_eq, _, hc_lt, hLR, hq1, _, _, _⟩
            · have heq := hM.raw_sand_diff (hLRy ▸ hcrx)
              have := congrArg sz heq; simp at this; omega
            · -- Ry is u_hit! Inspect hu2 : CodeN M (T.p Lrx Rrx) s u [sh]!
              rcases hM.struct3 hu2 with
                ⟨hLrx, ⟨r, heq, _⟩ | ⟨_, _, hcu⟩⟩ |
                ⟨hu2', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
                ⟨_, rb, _, heq, _, _, _, _, _, _⟩
              · exact hns_s r heq
              · -- rx raw_sand: hcu : CodeN M u _ s!
                rcases hM.struct3 hu1 with
                  ⟨hL, _⟩ |
                  ⟨_, ⟨ru, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
                  ⟨_, _, _, _, _, hLR, hq, _, _, _⟩
                · exact no_raw_and_uh_M hM hL hu1'
                · exact hM.no_pL hcu
                · rcases (hM.uh_sh hu1' ht' hs').1 with
                    ⟨_, _, Lu, _, hLRy, hs_eq, _, _⟩ | ⟨Ru, hLRy, hu_eq, hcs⟩
                  · have hb := hM.code_L_bound (hs_eq ▸ hcu)
                    have h1' := congrArg sz hLRy; simp at h1' hb; omega
                  · have hRu := hM.pR_exact (hu_eq ▸ hcu)
                    rw [hRu] at hu_eq
                    have hb := hM.code_L_bound (hu_eq ▸ hcs); simp at hb; omega
                · exact no_uh_and_qh_M hM hu1' hq hLR
              · exact hns_s r heq
              · rcases (hM.uh_sh hu2' ht' hs').1 with
                  ⟨_, _, Lu, _, hLrx, hu_eq, _, _⟩ | ⟨Ru, hLrx, hs_eq, _⟩
                · rcases hM.struct3 hu1 with
                    ⟨hL, _⟩ |
                    ⟨_, ⟨r, heq2, _⟩ | ⟨t1, ht1, hs1⟩⟩ |
                    ⟨_, _, _, _, _, hLR, hq, _, _, _⟩
                  · exact no_raw_and_uh_M hM hL hu1'
                  · have h := hu_eq.symm.trans heq2; injection h with hLrx_s _
                    rw [hLrx_s] at hLrx; have := congrArg sz hLrx; simp at this; omega
                  · rcases (hM.uh_sh hu1' ht1 hs1).1 with
                      ⟨_, _, L1, _, hLRy, hs_eq, _, _⟩ | ⟨R1, _, hu_def, hcs⟩
                    · have h1' := congrArg sz hLrx; have h2' := congrArg sz hu_eq
                      have h3' := congrArg sz hLRy; have h4' := congrArg sz hs_eq
                      simp at h1' h2' h3' h4'; omega
                    · have h := hu_eq.symm.trans hu_def
                      injection h with hLrx_R1 hLu_s; subst hLu_s
                      have hb := hM.code_L_bound (hu_eq ▸ hcs); rw [hLrx] at hb; simp at hb; omega
                  · exact no_uh_and_qh_M hM hu1' hq hLR
                · exact hM.no_row_L2 hu1 (hLrx ▸ hcrx)
              · exact hns_s rb heq
            · -- Ry is q_hit: hcrx must ALSO be q_hit => Lrx = RRy, while hs_eq : s = T.p RRy ro1!
              rcases hM.struct3 hcrx with
                ⟨hL, _⟩ | ⟨hu_r, _⟩ | ⟨_, _, hrx_def, _, _, _, _, _, _, _⟩
              · rw [hL] at hc_lt; simp at hc_lt; omega
              · exact no_uh_and_qh_M hM hu_r hq1 hLR
              · injection hrx_def with hLrx_R _; subst hLrx_R
                have := congrArg sz hs_eq; simp at this; omega
      · -- huT (CodeN M Ry (T.p s r2) Ly) is sh!
        have hns_t : ∀ r, T.p s r2 ≠ T.p Ly r := fun r h => ht_sraw (by injection h)
        rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
        rw [hRy] at hu1 huT hrx
        rcases hM.struct3 huT with
          ⟨hLRy, ⟨r, heq, _⟩ | ⟨rt, hrt, hLy_t⟩⟩ |
          ⟨huT', ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
          ⟨_, rb, _, heq, _, _, _, _, _, _⟩
        · exact hns_t r heq
        · -- Ry is raw_sand: hLy_t : CodeN M Ly rt (T.p s r2), hrt : RowN M RRy rt!
          -- Check hu1 (s_raw => u = T.p Ly ru vs sh => CodeN M Ly ru u)!
          rcases rowN_raw_sand hM (hLRy ▸ hrx) with ⟨z, rfl⟩ | rfl
          · -- rx = T.p (T.p LRy RRy) z!
            rcases hM.struct3 hu1 with
              ⟨_, ⟨ru, rfl, _⟩ | ⟨ru, hru, hLy_u⟩⟩ |
              ⟨hu1', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · -- u = T.p Ly ru, hu2 : CodeN M (T.p (T.p LRy RRy) z) s (T.p Ly ru)!
              -- Check hu2 (s_raw: s = T.p (T.p Ly ru) _ => sz (T.p s r2) > sz Ly, vs hLy_t : CodeN M Ly rt (T.p s r2) -> L s = T.p Ly ru -> violates code_L_bound on hLy_t!)
              -- Or hu2 sh: Check rx = T.p Ry z:
              by_cases hu2_sraw : ∃ r, s = T.p (T.p Ly ru) r
              · rcases hu2_sraw with ⟨r, rfl⟩
                have hb := hM.code_L_bound hLy_t; simp at hb; omega
              · have hns_s : ∀ r, s ≠ T.p (T.p Ly ru) r := fun r h => hu2_sraw ⟨r, h⟩
                rcases hM.struct3 hu2 with
                  ⟨hRy_eq, _⟩ |
                  ⟨hu2', ⟨r, heq, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                  ⟨_, rb, _, heq, _, _, _, _, _, _⟩
                · rcases rowN_raw_sand hM (hRy_eq ▸ hr2) with ⟨z2, rfl⟩ | rfl
                  · have hLR := hM.code_LR_bound hLy_t; simp at hLR; omega
                  · exact Nat.lt_irrefl _ (hM.code_LR_bound hLy_t)
                · exact hns_s r heq
                · rcases (hM.uh_sh hu2' ht'' hs'').1 with
                    ⟨_, _, _, _, _, hu_eq, _, _⟩ | ⟨Ru, hRy_eq, hs_eq, _⟩
                  · injection hu_eq with hLy_Ry _
                    have := congrArg sz hLy_Ry; simp at this; omega
                  · injection hRy_eq with hs_L _; rw [← hs_L] at hs_eq
                    injection hs_eq with _ hLy_u; have := congrArg sz hLy_u; simp at this; omega
                · exact hns_s rb heq
            · -- Both hu1 and huT are sh on Ry raw_sand!
              by_cases hu2_sraw : ∃ r, s = T.p u r
              · rcases hu2_sraw with ⟨r, rfl⟩
                exact hM.no_row_L2 hLy_u hLy_t
              · exact uh_sh_case5_3c_rx_raw hM hru hLy_u hrt hLy_t hu2
                  (fun r h => hu2_sraw ⟨r, h⟩) hr2
            · exact no_raw_and_uh_M hM hLRy hu1'
            · rw [hLRy] at hc_lt; simp at hc_lt; omega
          · -- rx = Ly!
            rcases hM.struct3 hu1 with
              ⟨_, ⟨ru, rfl, _⟩ | ⟨ru, _, hLy_u⟩⟩ |
              ⟨hu1', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · exact hM.out_pa hu2
            · by_cases hu2_sraw : ∃ r, s = T.p u r
              · rcases hu2_sraw with ⟨r, rfl⟩
                exact hM.no_row_L2 hLy_u hLy_t
              · exact uh_sh_case5_3c_rx_Ly hM hu2 (fun r h => hu2_sraw ⟨r, h⟩) hLy_t hr2
            · exact no_raw_and_uh_M hM hLRy hu1'
            · rw [hLRy] at hc_lt; simp at hc_lt; omega
        · exact hns_t r heq
        · -- Ry is u_hit & huT is sh!
          by_cases hu1_sraw : ∃ ru, u = T.p Ly ru
          · rcases hu1_sraw with ⟨ru, rfl⟩
            rcases (hM.uh_sh huT' ht' hs').1 with
              ⟨_, _, LL, _, hLRy, hLy_eq, _, _⟩ | ⟨R2, hLRy, ht_eq, hLy_t⟩
            · -- Branch A on huT: LRy = T.p LL (T.p s r2), Ly = T.p LRy LL => sz s < sz Ly < sz (T.p Ly ru)!
              have hns_s : ∀ r, s ≠ T.p (T.p Ly ru) r := fun r h => by
                have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz h
                simp at h1' h2' h3'; omega
              rcases hM.q_atom hu2 with ⟨Lrx, Rrx, hrx_eq⟩
              rw [hrx_eq] at hu2 hr2 hrx
              rcases hM.struct3 hu2 with
                ⟨hLrx, _⟩ |
                ⟨hu2', ⟨r, heq, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                ⟨_, rb, _, heq, _, _, _, _, _, _⟩
              · rcases rowN_raw_sand hM (hLrx ▸ hr2) with ⟨z2, rfl⟩ | rfl
                · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz hLrx
                  simp at h1' h2' h3'; omega
                · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; simp at h1' h2'; omega
              · exact hns_s r heq
              · rcases (hM.uh_sh hu2' ht'' hs'').1 with
                  ⟨_, _, L2, _, hLrx, hu_eq, _, _⟩ | ⟨R3, _, hs_eq, _⟩
                · injection hu_eq with hLrx_Ly _; subst hLrx_Ly
                  exact rowN_no_L1 hM ⟨T.p Ly ru, Or.inr hu1⟩ hrx
                · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz hs_eq
                  simp at h1' h2' h3'; omega
              · exact hns_s rb heq
            · -- Branch B on huT: LRy = T.p (T.p s r2) R2, T.p s r2 = T.p R2 Ly => s = R2 ∧ r2 = Ly!
              injection ht_eq with hs_R2 hr2_Ly; subst hs_R2; subst r2
              have hns_s : ∀ r, s ≠ T.p (T.p Ly ru) r := fun r h => by
                have hb := hM.code_L_bound hLy_t; have h1' := congrArg sz h; simp at hb h1'; omega
              rcases hM.q_atom hu2 with ⟨Lrx, Rrx, hrx_eq⟩
              rw [hrx_eq] at hu2 hr2
              rcases hM.struct3 hu2 with
                ⟨hLrx, _⟩ |
                ⟨hu2', ⟨r, heq, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                ⟨_, rb, _, heq, _, _, _, _, _, _⟩
              · rcases rowN_raw_sand hM (hLrx ▸ hr2) with ⟨z2, hEq⟩ | hEq
                · have h1' := congrArg sz hEq; have h2' := congrArg sz hLrx; simp at h1' h2'; omega
                · have h1' := congrArg sz hEq; simp at h1'; omega
              · exact hns_s r heq
              · rcases (hM.uh_sh hu2' ht'' hs'').1 with
                  ⟨_, _, L2, _, hLrx, hu_eq, _, _⟩ | ⟨R3, _, hs_eq, _⟩
                · injection hu_eq with hLrx_Ly _; subst hLrx_Ly
                  exact rowN_ne_pL hM hr2
                · have hb := hM.code_L_bound hLy_t; have h1' := congrArg sz hs_eq; simp at hb h1'; omega
              · exact hns_s rb heq
          · have hns_u : ∀ ru, u ≠ T.p Ly ru := fun ru h => hu1_sraw ⟨ru, h⟩
            have hnraw : LRy ≠ T.p RRy Ly := fun heq => no_raw_and_uh_M hM heq huT'
            have heq := uh_sh_same_b_M hM hu1 huT hns_u hns_t hnraw
            exact hM.out_pb (heq ▸ hu2)
        · exact hns_t rb heq
  · -- Subcases 5.3b & 5.3d: h2 is sh (RowN M rx t2 ∧ CodeN M s t2 t)!
    have huh2 := hM.uh_sh hu2 ht2 hs2
    rcases ht with ⟨z, rfl | hct⟩
    · -- 5.3b: ht RAW (t = T.p (T.p Ly Ry) z)!
      rcases huh2.1 with
        ⟨_, _, Lu, _, hu_eq, _, _, _⟩ | ⟨Ru, hu_eq, _, _⟩
      · -- u = T.p Lu (T.p (T.p Ly Ry) z)! Check hu1 : CodeN M Ry u Ly!
        rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
        rw [hRy, hu_eq] at hu1
        rcases hM.struct3 hu1 with
          ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hLy_u⟩⟩ |
          ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hs'⟩⟩ |
          ⟨_, rb, _, heq, _, _, _, _, _, hrb⟩
        · injection heq with _ ht_r; subst ht_r
          have hL := rowN_L_le hM hrow; rw [hRy] at hL; simp at hL; omega
        · have hLR := hM.code_LR_bound hLy_u; simp at hLR; omega
        · injection heq with _ ht_r; subst ht_r
          have hL := rowN_L_le hM hrow; rw [hRy] at hL; simp at hL; omega
        · have hLR := hM.code_LR_bound hs'; simp at hLR; omega
        · injection heq with _ ht_r; subst ht_r
          rcases hrb with hEq | ⟨r2, hEq⟩
          · have := congrArg sz hEq; rw [hRy] at this; simp at this; omega
          · injection hEq with h1 _; rw [hRy] at h1
            injection h1 with _ hLRy_Ry; have := congrArg sz hLRy_Ry; simp at this; omega
      · -- Branch B: u = T.p (T.p (T.p Ly Ry) z) Ru!
        rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
        rw [hRy, hu_eq] at hu1
        rcases hM.super_trich hu1 with ⟨r, heq⟩ | ⟨_, hu_lt⟩
        · injection heq with h1 _; have := congrArg sz h1; simp at this; omega
        · rw [hRy] at hu_lt; simp at hu_lt; omega
    · -- 5.3d: ht HIT => huT : CodeN M Ry t Ly!
      have huT : CodeN M Ry t Ly := by
        rcases step_struct3 hM hct with
          ⟨hLy, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLR, hqT, _, _, _⟩
        · exact False.elim (no_raw_and_uh_M hM hLy hu1)
        · exact huT
        · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLR)
      rcases huh2.1 with
        ⟨Lrx, Rrx, Lu, hrx_eq, hu_eq, hs_eq, hLu, _⟩ | ⟨Ru, hu_eq, _, _⟩
      · -- Branch A on h2: rx = T.p Lrx Rrx, u = T.p Lu t, s = T.p u Lu, Lu = Lrx ∨ Lu = Rrx, ¬ RowN M rx t!
        have hnot_row_t : ¬ RowN M rx t := huh2.2
        rcases hM.q_atom hu1 with ⟨LRy, RRy, hRy⟩
        rw [hRy] at hu1 huT hrx
        rcases hM.struct3 hu1 with
          ⟨hLRy, _⟩ |
          ⟨hu1', _⟩ |
          ⟨ro1, _, hLy_eq, _, hc_lt, hLR, hq1, _, _, _⟩
        · -- Ry is raw_sand: hrx gives rx = Ly ∨ rx = T.p Ry z!
          rcases rowN_raw_sand hM (hLRy ▸ hrx) with ⟨z, hrx_raw⟩ | hrx_Ly
          · -- rx = T.p (T.p LRy RRy) z: hrx_eq gives Lrx = T.p LRy RRy, Rrx = z!
            have h := hrx_eq.symm.trans hrx_raw
            injection h with hLrx_Ry hRrx_z; subst hLrx_Ry; subst hRrx_z
            rw [hrx_eq, hs_eq, hu_eq] at hu2
            rcases hM.struct3 hu2 with
              ⟨hRy_eq, _⟩ |
              ⟨hu2', _⟩ |
              ⟨_, _, hu_def, _, hRy_lt, _, _, _, _, _⟩
            · -- T.p LRy RRy = T.p z (T.p Lu t)!
              rcases hLu with rfl | rfl
              · have := congrArg sz hRy_eq; simp at this; omega
              · injection hRy_eq with hLRy_z hRRy_u
                have h1' := congrArg sz hLRy_z; have h2' := congrArg sz hRRy_u
                simp at h1' h2'; omega
            · -- hu2' : CodeN M z (T.p Lu t) (T.p LRy RRy)!
              rcases hLu with rfl | rfl
              · rw [hLRy, hu_eq] at hu1; exact hM.code_a_pa hu1
              · exact hM.code_a_pa hu2'
            · injection hu_def with hLu_z _; subst hLu_z
              rw [hu_eq] at hu1
              rcases hM.struct3 hu1 with
                ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hLy_u⟩⟩ |
                ⟨hu1'', _⟩ |
                ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
              · injection heq with hz_Ly _; rw [hz_Ly] at hRy_lt; simp at hRy_lt; omega
              · have hb := hM.code_L_bound hLy_u; simp at hRy_lt; omega
              · exact no_raw_and_uh_M hM hLRy hu1''
              · rw [hLRy] at hc_lt; simp at hc_lt; omega
          · -- rx = Ly!
            subst hrx_Ly
            rcases hM.struct3 huT with
              ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLy_t⟩⟩ |
              ⟨huT', _⟩ |
              ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
            · -- t = T.p rx rt => u = T.p Lu (T.p rx rt)!
              rw [hu_eq] at hu1
              rcases hM.struct3 hu1 with
                ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hrx_u⟩⟩ |
                ⟨hu1'', _⟩ |
                ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
              · injection heq with hLu_rx _
                have h1' := congrArg sz hrx_eq; rcases hLu with rfl | rfl <;> (rw [hLu_rx] at h1'; simp at h1'; omega)
              · have hLR := hM.code_LR_bound hrx_u; omega
              · exact no_raw_and_uh_M hM hLRy hu1''
              · rw [hLRy] at hc_lt; simp at hc_lt; omega
            · exact hnot_row_t ⟨_, Or.inr hLy_t⟩
            · exact no_raw_and_uh_M hM hLRy huT'
            · rw [hLRy] at hc_lt; simp at hc_lt; omega
        · -- Ry is u_hit! Check hu1 (s_raw vs sh)!
          by_cases hu1_sraw : Lu = Ly
          · subst hu1_sraw
            -- Lu = Ly, u = T.p Ly t, Lu = Lrx ∨ Lu = Rrx!
            rcases hLu with rfl | rfl
            · exact rowN_no_L1 hM ⟨u, Or.inr hu1⟩ (hrx_eq ▸ hrx)
            · -- Rrx = Ly, rx = T.p Lrx Ly, hu2 : CodeN M (T.p Lrx Ly) (T.p (T.p Ly t) Ly) (T.p Ly t)!
              rw [hrx_eq, hs_eq, hu_eq] at hu2
              rcases hM.struct3 hu2 with
                ⟨hLrx, _⟩ |
                ⟨hu2', _⟩ |
                ⟨_, _, ho_eq, _, hLrx_lt, hLR_Ly, hq2, _, hrow_Lrx, _⟩
              · exact rowN_no_L2 hM ⟨u, Or.inr hu1⟩ (hLrx ▸ hrx_eq ▸ hrx)
              · exact hM.code_a_pa hu2'
              · injection ho_eq with _ ht_ro; rw [← ht_ro] at hrow_Lrx
                exact uh_sh_case5_3d_LyR_qh hM (hu_eq ▸ hu1) huT (hrx_eq ▸ hrx) hLrx_lt hLR_Ly hq2 hrow_Lrx
          · -- hu1 is sh (Lu ≠ Ly)!
            have hns_u : ∀ r, u ≠ T.p Ly r := fun r h => hu1_sraw (by rw [hu_eq] at h; injection h)
            by_cases ht_sraw : ∃ rt, t = T.p Ly rt
            · rcases ht_sraw with ⟨rt, rfl⟩
              rcases hM.super_trich hu1 with ⟨r, heq⟩ | ⟨_, hu_lt⟩
              · exact hns_u r heq
              · -- Wait: sz u < sz LRy doesn't contradict sz t > sz Ly directly; use UhShA/B on hu1!
                rcases hM.struct3 hu1 with
                  ⟨hL, _⟩ |
                  ⟨_, ⟨r, heq, _⟩ | ⟨t', ht', hs'⟩⟩ |
                  ⟨_, rb, _, heq, _, _, _, _, _, _⟩
                · exact no_raw_and_uh_M hM hL hu1'
                · exact hns_u r heq
                · rcases (hM.uh_sh hu1' ht' hs').1 with
                    ⟨_, _, L2, _, hLRy, hLy_eq, _, _⟩ | ⟨R2, _, hu_def, _⟩
                  · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLy_eq; have h3' := congrArg sz hu_eq
                    simp at h1' h2' h3'; omega
                  · have h1' := congrArg sz hu_def; have h2' := congrArg sz hu_eq
                    injection (hu_eq.symm.trans hu_def) with _ h_eq
                    have h3' := congrArg sz h_eq; simp at h3'; omega
                · exact hns_u rb heq
            · have hns_t : ∀ rt, t ≠ T.p Ly rt := fun rt h => ht_sraw ⟨rt, h⟩
              have hnraw : LRy ≠ T.p RRy Ly := fun heq => no_raw_and_uh_M hM heq hu1'
              have heq := uh_sh_same_b_M hM hu1 huT hns_u hns_t hnraw
              rw [hu_eq] at heq; have := congrArg sz heq; simp at this; omega
        · -- Ry is q_hit: hu1 and huT are BOTH s_raw => Lu = Ly ∧ t = T.p Ly _ => hu1 gives RowN M (T.p Ry LRy) t!
          -- Wait: if Ry is q_hit, Ly = T.p RRy ro1, u = T.p Ly t (since hu1 is q_hit, u starts with Ly => Lu = Ly)!
          have hLu_Ly : Lu = Ly := by
            rcases hM.struct3 hu1 with ⟨hL, _⟩ | ⟨hu', _⟩ | ⟨_, rb, _, hb_eq, _, _, _, _, _, _⟩
            · rw [hL] at hc_lt; simp at hc_lt; omega
            · exact False.elim (no_uh_and_qh_M hM hu' hq1 hLR)
            · rw [hu_eq] at hb_eq; injection hb_eq
          subst hLu_Ly
          rcases hLu with rfl | rfl
          · exact rowN_no_L1 hM ⟨u, Or.inr hu1⟩ (hrx_eq ▸ hrx)
          · rw [hrx_eq, hs_eq, hu_eq] at hu2
            rcases hM.struct3 hu2 with
              ⟨hLrx, _⟩ |
              ⟨hu2', _⟩ |
              ⟨_, _, ho_eq, _, hLrx_lt, hLR_Ly, hq2, _, hrow_Lrx, _⟩
            · exact rowN_no_L2 hM ⟨u, Or.inr hu1⟩ (hLrx ▸ hrx_eq ▸ hrx)
            · exact hM.code_a_pa hu2'
            · injection ho_eq with _ ht_ro; rw [← ht_ro] at hrow_Lrx
              exact uh_sh_case5_3d_LyR_qh hM (hu_eq ▸ hu1) huT (hrx_eq ▸ hrx) hLrx_lt hLR_Ly hq2 hrow_Lrx
      · -- Branch B on h2: u = T.p t Ru! Violates no_same_out_arg_L1_M on huT and hu1!
        exact no_same_out_arg_L1_M hM huT (hu_eq ▸ hu1)

/-- First half of `step_uh_sh`: `UhShA y x u s ∨ UhShB (M + 1) x u s`. -/
private theorem step_uh_sh_ab {M : Nat} (hM : Inv M) {y x u t s : T}
    (h1 : CodeN (M + 1) y x u) (ht : RowN (M + 1) y t) (h2 : CodeN (M + 1) x t s) :
    UhShA y x u s ∨ UhShB (M + 1) x u s := by
  rcases step_q_atom hM h1 with ⟨Ly, Ry, rfl⟩
  rcases step_struct3 hM h1 with
    ⟨rfl, ⟨rx, rfl, hrx⟩ | ⟨t1, _, hs1⟩⟩ |
    ⟨hu1, ⟨rx, rfl, hrx⟩ | ⟨t1, ht1, hs1⟩⟩ |
    ⟨ro, rx, hu_eq, hx_eq, hLy_lt, _, hq1, _, hro, hrx⟩
  · exact False.elim (uh_sh_case2_raw_sraw hM hrx ht h2)
  · exact Or.inr (uh_sh_case3_raw_sh hM hs1 ht h2)
  · rcases step_struct3 hM h2 with
      ⟨rfl, _⟩ | ⟨hu2, h2s⟩ | ⟨ro2, rb2, hs_eq, ht_eq, hu_lt, hLR, _, _, hro2, _⟩
    · exact Or.inl (uh_sh_case5_1_raw2 hM hu1 hrx ht h2)
    · exact False.elim (uh_sh_case5_3_uh2 hM hu1 hrx ht hu2 h2s)
    · exact False.elim (uh_sh_case5_2_qh2 hM hu1 hrx hs_eq ht_eq hu_lt hLR hro2 ht)
  · exact Or.inr (uh_sh_case4_uh_sh hM hu1 ht1 hs1 ht h2)
  · exact uh_sh_case1_qh hM hu_eq hx_eq hLy_lt hq1 hro hrx ht h2

/-- Second half of `step_uh_sh`: `¬ RowN (M + 1) y s`. -/
private theorem step_no_uh_sh_row_y {M : Nat} (hM : Inv M) {y x u t s : T}
    (h1 : CodeN (M + 1) y x u) (ht : RowN (M + 1) y t) (h2 : CodeN (M + 1) x t s)
    (hab : UhShA y x u s ∨ UhShB (M + 1) x u s) : ¬ RowN (M + 1) y s := by
  intro hrow
  rcases hab with ⟨Ly, Ry, Lu, rfl, rfl, rfl, hLu, hne⟩ | ⟨Ru, rfl, _, _⟩
  · -- Branch A: y = T.p Ly Ry, u = T.p Lu s, x = T.p (T.p Lu s) Lu!
    rcases hrow with ⟨z, rfl | hS⟩
    · have hLR := step_code_LR_bound hM h1; omega
    · -- h2 : CodeN (M+1) (T.p (T.p Lu s) Lu) t s: if s_raw, violates step_rowN_no_L1!
      rcases step_struct3 hM h2 with
        ⟨_, ⟨r2, rfl, _⟩ | ⟨t2, hr2, hs2⟩⟩ |
        ⟨hu2, _⟩ |
        ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
      · exact step_rowN_no_L1 hM ⟨z, Or.inr hS⟩ ht
      · -- h2 is sh: hr2 : RowN M Lu t2 ∧ hs2 : CodeN M s t2 t!
        rcases step_struct3 hM h1 with
          ⟨hLy, _⟩ |
          ⟨hu1, ⟨r1, heq1, hrow1⟩ | ⟨_, _, hs1⟩⟩ |
          ⟨ro1, _, hu_eq, _, hLy_lt, hLR, hq1, _, hro1, _⟩
        · have heq := step_raw_sand_diff hM (hLy ▸ hS)
          have := congrArg sz heq; simp at this; omega
        · -- y is u_hit!
          injection heq1 with _ hLu_r1; subst hLu_r1
          have hLu_Ly : Lu = Ly := by
            rcases hLu with rfl | rfl
            · rfl
            · exact False.elim (rowN_ne_self hM hrow1)
          subst hLu_Ly
          have huS : CodeN M Ry s Lu := by
            rcases step_struct3 hM hS with
              ⟨hL, _⟩ | ⟨huS, _⟩ | ⟨_, _, _, _, _, hLR, hqS, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hL hu1)
            · exact huS
            · exact False.elim (no_uh_and_qh_M hM hu1 hqS hLR)
          rcases ht with ⟨zt, rfl | hct⟩
          · -- ht is RAW (t = T.p (T.p Lu Ry) zt)!
            rcases hM.q_atom hs2 with ⟨Ls, Rs, hs_eq⟩
            rw [hs_eq] at hs2
            rcases hM.struct3 hs2 with
              ⟨hLs, ⟨r, rfl, _⟩ | ⟨_, _, _⟩⟩ |
              ⟨hu_s, ⟨r, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
              ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
            · have hL := rowN_L_le hM hr2; simp at hL; omega
            · have h1' := congrArg sz hLs
              -- Also sz Ls < sz (T.p Lu Ry) from step_code_L_bound hM hS!
              have hL := step_code_L_bound hM (hs_eq ▸ hS); simp at h1' hL; omega
            · have hL := rowN_L_le hM hr2; simp at hL; omega
            · rcases (hM.uh_sh hu_s ht' hs').1 with
                ⟨_, _, L2, _, hLs, ht_eq, _, _⟩ | ⟨R2, hLs, ht2_eq, _⟩
              · injection ht_eq with hLs_y _
                have hL := step_code_L_bound hM (hs_eq ▸ hS); rw [hLs_y] at hL; omega
              · have hL := step_code_L_bound hM (hs_eq ▸ hS)
                have h1' := congrArg sz hLs; have h2' := congrArg sz ht2_eq; simp at h1' h2' hL; omega
            · have hL := rowN_L_le hM hr2; simp at hL; omega
          · -- ht is HIT => huT : CodeN M Ry t Lu!
            have huT : CodeN M Ry t Lu := by
              rcases step_struct3 hM hct with
                ⟨hL, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLR, hqT, _, _, _⟩
              · exact False.elim (no_raw_and_uh_M hM hL hu1)
              · exact huT
              · exact False.elim (no_uh_and_qh_M hM hu1 hqT hLR)
            -- Case split on whether huS (CodeN M Ry s Lu) is s_raw (s = T.p Lu rs) or sh!
            by_cases hs_sraw : ∃ rs, s = T.p Lu rs
            · rcases hs_sraw with ⟨rs, rfl⟩
              -- hs2 : CodeN M (T.p Lu rs) t2 t, hr2 : RowN M Lu t2!
              by_cases ht_sraw : ∃ rt, t = T.p Lu rt
              · rcases ht_sraw with ⟨rt, rfl⟩
                rcases hM.struct3 hs2 with
                  ⟨hLu, _⟩ |
                  ⟨hu_s, ⟨r, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
                  ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                · have := congrArg sz hLu; simp at this; omega
                · have hL := rowN_L_le hM hr2; simp at hL; omega
                · rcases (hM.uh_sh hu_s ht' hs').1 with
                    ⟨_, _, L2, _, hLu, _, _, hne2⟩ | ⟨R2, hLu, _, _⟩
                  · exact hne2 (rowN_pR_exact hM (hLu ▸ hr2))
                  · exact rowN_ne_pL hM (hLu ▸ hr2)
                · have hL := rowN_L_le hM hr2; simp at hL; omega
              · -- huT (CodeN M Ry t Lu) is sh!
                have hns_t : ∀ rt, t ≠ T.p Lu rt := fun rt h => ht_sraw ⟨rt, h⟩
                rcases hM.struct3 hs2 with
                  ⟨hLu, ⟨r, rfl, _⟩ | ⟨_, _, _⟩⟩ |
                  ⟨hu_s, ⟨r, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
                  ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                · -- s_raw on hs2 (t2 = T.p t r), hr2 : RowN M Lu (T.p t r), huT sh!
                  rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
                  rw [hRy] at huT
                  rcases hM.struct3 huT with
                    ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLu_t⟩⟩ |
                    ⟨huT', ⟨rt, rfl, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                    ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                  · exact hns_t rt rfl
                  · exact rowN_no_L1 hM ⟨_, Or.inr hLu_t⟩ hr2
                  · exact hns_t rt rfl
                  · rcases (hM.uh_sh huT' ht'' hs'').1 with
                      ⟨_, _, LL, _, hLRy, hLu_eq, _, _⟩ | ⟨R2, _, ht_eq, _⟩
                    · have hr2' := hr2; rw [hLu_eq, hLRy] at hr2'
                      rcases rowN_raw_sand hM hr2' with ⟨z2, heq2⟩ | heq2
                      · injection heq2 with ht_Lu _; have := congrArg sz ht_Lu; simp at this; omega
                      · have := congrArg sz heq2; simp at this; omega
                    · have hL := rowN_L_le hM hr2; have h1' := congrArg sz ht_eq; simp at h1'; omega
                  · exact hns_t rb rfl
                · -- s raw_sand (Lu = T.p rs t) & hs2 sh!
                  rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
                  rw [hRy] at huT
                  rcases hM.struct3 huT with
                    ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLu_t⟩⟩ |
                    ⟨huT', ⟨rt, rfl, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                    ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                  · exact hns_t rt rfl
                  · have hrs := hM.pR_exact (hLu ▸ hLu_t)
                    rw [hrs] at hLu
                    exact no_sh_same_out_M hM (sz Lu) Lu (T.p Lu rs) t t2 (Nat.le_refl _)
                      ⟨_, Or.inl rfl⟩ ⟨_, Or.inr hLu_t⟩ hr2 hs2
                  · exact hns_t rt rfl
                  · rcases (hM.uh_sh huT' ht'' hs'').1 with
                      ⟨_, _, LL, _, hLRy, hLu_eq, _, _⟩ | ⟨R2, _, ht_eq, _⟩
                    · have h := hLu.symm.trans hLu_eq; injection h with hrs_L ht_LL
                      subst ht_LL; rw [hLRy] at hrs_L
                      -- Lu = T.p (T.p t t) t!
                      have hr2' := hr2; rw [hLu, hrs_L] at hr2'
                      rcases rowN_raw_sand hM hr2' with ⟨z2, rfl⟩ | rfl
                      · -- t2 = T.p Lu z2 => sz t2 > sz Lu, contradicts hs2 sh (sz t2 < sz Lu)!
                        rcases hM.super_trich hs2 with ⟨r, heq⟩ | ⟨_, ht2_lt⟩
                        · injection heq with ht_Lu _; have := congrArg sz ht_Lu; simp at this; omega
                        · have h1' := congrArg sz hLu; have h2' := congrArg sz hrs_L
                          simp at h1' h2' ht2_lt; omega
                      · exact hM.selfR hs2
                    · have h1' := congrArg sz hLu; have h2' := congrArg sz ht_eq; simp at h1' h2'; omega
                  · exact hns_t rb rfl
                · -- hs2 u_hit + s_raw (t2 = T.p t r), hr2 : RowN M Lu (T.p t r), huT sh!
                  rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
                  rw [hRy] at huT
                  rcases hM.struct3 huT with
                    ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLu_t⟩⟩ |
                    ⟨huT', ⟨rt, rfl, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                    ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                  · exact hns_t rt rfl
                  · exact rowN_no_L1 hM ⟨_, Or.inr hLu_t⟩ hr2
                  · exact hns_t rt rfl
                  · rcases (hM.uh_sh huT' ht'' hs'').1 with
                      ⟨_, _, LL, _, hLRy, hLu_eq, _, _⟩ | ⟨R2, _, ht_eq, _⟩
                    · have hr2' := hr2; rw [hLu_eq, hLRy] at hr2'
                      rcases rowN_raw_sand hM hr2' with ⟨z2, heq2⟩ | heq2
                      · injection heq2 with ht_Lu _; have := congrArg sz ht_Lu; simp at this; omega
                      · have := congrArg sz heq2; simp at this; omega
                    · have hL := rowN_L_le hM hr2; have h1' := congrArg sz ht_eq; simp at h1'; omega
                  · exact hns_t rb rfl
                · rcases (hM.uh_sh hu_s ht' hs').1 with
                    ⟨_, _, L2, _, hLu, _, _, hne2⟩ | ⟨R2, hLu, _, _⟩
                  · exact hne2 (rowN_pR_exact hM (hLu ▸ hr2))
                  · exact rowN_ne_pL hM (hLu ▸ hr2)
                · -- hs2 q_hit (t2 = T.p t rb), same kill with huT sh!
                  rcases hM.q_atom huT with ⟨LRy, RRy, hRy⟩
                  rw [hRy] at huT
                  rcases hM.struct3 huT with
                    ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLu_t⟩⟩ |
                    ⟨huT', ⟨rt, rfl, _⟩ | ⟨t'', ht'', hs''⟩⟩ |
                    ⟨_, rb', _, rfl, _, _, _, _, _, _⟩
                  · exact hns_t rt rfl
                  · exact rowN_no_L1 hM ⟨_, Or.inr hLu_t⟩ hr2
                  · exact hns_t rt rfl
                  · rcases (hM.uh_sh huT' ht'' hs'').1 with
                      ⟨_, _, LL, _, hLRy, hLu_eq, _, _⟩ | ⟨R2, _, ht_eq, _⟩
                    · have hr2' := hr2; rw [hLu_eq, hLRy] at hr2'
                      rcases rowN_raw_sand hM hr2' with ⟨z2, heq2⟩ | heq2
                      · injection heq2 with ht_Lu _; have := congrArg sz ht_Lu; simp at this; omega
                      · have := congrArg sz heq2; simp at this; omega
                    · have hL := rowN_L_le hM hr2; have h1' := congrArg sz ht_eq; simp at h1'; omega
                  · exact hns_t rb' rfl
            · -- Case B: huS (CodeN M Ry s Lu) is sh!
              have hns_s : ∀ rs, s ≠ T.p Lu rs := fun rs h => hs_sraw ⟨rs, h⟩
              rcases hM.q_atom huS with ⟨LRy, RRy, hRy⟩
              rw [hRy] at hu1 huS huT
              rcases hM.struct3 huS with
                ⟨hLRy, ⟨rs, rfl, _⟩ | ⟨_, _, hLu_s⟩⟩ |
                ⟨huS', ⟨rs, rfl, _⟩ | ⟨t', ht', hs'⟩⟩ |
                ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
              · exact hns_s rs rfl
              · -- Ry is raw_sand: hLu_s : CodeN M Lu _ s!
                -- Check huT (s_raw: t = T.p Lu rt vs sh: CodeN M Lu _ t)!
                rcases hM.struct3 huT with
                  ⟨_, ⟨rt, rfl, _⟩ | ⟨_, _, hLu_t⟩⟩ |
                  ⟨huT', _⟩ |
                  ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
                · -- t = T.p Lu rt! Check hs2 : CodeN M s t2 (T.p Lu rt) with hLu_s : CodeN M Lu _ s & hr2 : RowN M Lu t2!
                  exact no_sh_same_out_M hM (sz Lu) Lu s (T.p Lu rt) t2 (Nat.le_refl _)
                    ⟨_, Or.inr hLu_s⟩ ⟨rt, Or.inl rfl⟩ hr2 hs2
                · exact no_sh_same_out_M hM (sz Lu) Lu s t t2 (Nat.le_refl _)
                    ⟨_, Or.inr hLu_s⟩ ⟨_, Or.inr hLu_t⟩ hr2 hs2
                · exact no_raw_and_uh_M hM hLRy huT'
                · rw [hLRy] at hc_lt; simp at hc_lt; omega
              · exact hns_s rs rfl
              · -- Ry is u_hit & huS is sh!
                rcases (hM.uh_sh huS' ht' hs').1 with
                  ⟨_, _, LL, _, hLRy, hLu_eq, _, _⟩ | ⟨R2, hLRy, hs_eq, hLu_s⟩
                · -- Branch A: Lu = T.p (T.p LL s) LL => hr2 gives t2 = s ∨ t2 = T.p Lu z2!
                  have hr2' := hr2; rw [hLu_eq, hLRy] at hr2'
                  rcases rowN_raw_sand hM hr2' with ⟨z2, rfl⟩ | rfl
                  · rcases hM.q_atom hs2 with ⟨Ls, Rs, hs_def⟩
                    rw [hs_def] at hs2
                    rcases hM.super_trich hs2 with ⟨r, heq⟩ | ⟨_, ht2_lt⟩
                    · injection heq with ht_Lu _
                      rw [hLu_eq, hLRy, hs_def] at huT; exact hM.selfR (ht_Lu ▸ huT)
                    · have h1' := congrArg sz hLRy; have h2' := congrArg sz hLu_eq; have h3' := congrArg sz hs_def
                      simp at h1' h2' h3' ht2_lt; omega
                  · exact hM.no_self_arg hs2
                · -- Branch B: LRy = T.p s R2, s = T.p R2 Lu, hLu_s : CodeN M Lu LRy s!
                  by_cases ht_sraw : ∃ rt, t = T.p Lu rt
                  · rcases ht_sraw with ⟨rt, rfl⟩
                    rcases hM.struct3 (hs_eq ▸ hs2) with
                      ⟨hR2, _⟩ |
                      ⟨hu_s, _⟩ |
                      ⟨_, rb, _, rfl, _, _, _, _, _, _⟩
                    · have hb := hM.code_L_bound (hs_eq ▸ hLu_s); rw [hR2] at hb; simp at hb; omega
                    · exact hM.code_a_pa hu_s
                    · have hL := rowN_L_le hM hr2; simp at hL; omega
                  · have hns_t : ∀ rt, t ≠ T.p Lu rt := fun rt h => ht_sraw ⟨rt, h⟩
                    have hnraw : LRy ≠ T.p RRy Lu := fun heq => no_raw_and_uh_M hM heq huS'
                    have heq := uh_sh_same_b_M hM huT huS hns_t hns_s hnraw
                    subst heq; exact hM.selfL hs2
              · exact hns_s rb rfl
        · exact hM.out_pa hs1
        · -- y is q_hit: hS must ALSO be q_hit => s = T.p Ry ro_s, while h1 gives RowN M Ly s => sz Ry ≤ sz Ly!
          injection hu_eq with hLu_Ry hs_ro1; subst hLu_Ry; subst hs_ro1
          rcases step_struct3 hM hS with
            ⟨hLy, _⟩ |
            ⟨huS, _⟩ |
            ⟨ro_s, _, hs_eq, _, _, _, _, _, _, _⟩
          · rw [hLy] at hLy_lt; simp at hLy_lt; omega
          · exact no_uh_and_qh_M hM huS hq1 hLR
          · have hL := rowN_L_le hM (hs_eq ▸ hro1); omega
      · exact hM.out_pa hu2
      · simp at hc_lt; omega
  · -- Branch B: u = T.p s Ru => RowN (M+1) y s & RowN (M+1) y (T.p s Ru) contradicts step_rowN_no_L1!
    exact step_rowN_no_L1 hM hrow ⟨x, Or.inr h1⟩

private theorem step_uh_sh {M : Nat} (hM : Inv M) {y x u t s : T}
    (h1 : CodeN (M + 1) y x u) (ht : RowN (M + 1) y t) (h2 : CodeN (M + 1) x t s) :
    UhShProp (M + 1) y x u s :=
  have hab := step_uh_sh_ab hM h1 ht h2
  ⟨hab, step_no_uh_sh_row_y hM h1 ht h2 hab⟩

/-- Inductive step `Inv M → Inv (M + 1)`. -/
private theorem inv_succ {M : Nat} (hM : Inv M) : Inv (M + 1) where
  q_atom := step_q_atom hM
  no_pp := step_no_pp hM
  no_self_arg := step_no_self_arg hM
  selfL := step_selfL hM
  selfR := step_selfR hM
  no_pL := step_no_pL hM
  pR_exact := step_pR_exact hM
  code_L_bound := step_code_L_bound hM
  code_LR_bound := step_code_LR_bound hM
  big_L_exact := step_big_L_exact hM
  out_pa := step_out_pa hM
  out_pb := step_out_pb hM
  code_ps_s := step_code_ps_s hM
  code_a_pa := step_code_a_pa hM
  no_puy := step_no_puy hM
  raw_sand_diff := step_raw_sand_diff hM
  super_trich := step_super_trich hM
  raw_sand_sraw_row := step_raw_sand_sraw_row hM
  qh_sraw_row := step_qh_sraw_row hM
  struct3 := by
    intro La Ra b o h
    rcases step_struct3 hM h with
      ⟨hLa, ⟨r, hb, hrow⟩ | ⟨t, ht, hs⟩⟩ |
      ⟨hu, ⟨r, hb, hrow⟩ | ⟨t, ht, hs⟩⟩ |
      ⟨ro, rb, ho, hb, hlt, hLR, hq, hu, hro, hrb⟩
    · exact Or.inl ⟨hLa, Or.inl ⟨r, hb, rowN_mono (Nat.le_succ M) hrow⟩⟩
    · exact Or.inl ⟨hLa, Or.inr ⟨t, rowN_mono (Nat.le_succ M) ht, codeN_mono (Nat.le_succ M) hs⟩⟩
    · exact Or.inr (Or.inl ⟨codeN_mono (Nat.le_succ M) hu, Or.inl ⟨r, hb, rowN_mono (Nat.le_succ M) hrow⟩⟩)
    · exact Or.inr (Or.inl ⟨codeN_mono (Nat.le_succ M) hu, Or.inr ⟨t, rowN_mono (Nat.le_succ M) ht, codeN_mono (Nat.le_succ M) hs⟩⟩)
    · exact Or.inr (Or.inr ⟨ro, rb, ho, hb, hlt, hLR,
        codeN_mono (Nat.le_succ M) hq, codeN_mono (Nat.le_succ M) hu,
        rowN_mono (Nat.le_succ M) hro, hrb⟩)
  coa_shape := step_coa_shape hM
  qh_sh := step_qh_sh hM
  no_row_L1 := step_no_row_L1 hM
  no_row_L2 := step_no_row_L2 hM
  uh_sh := step_uh_sh hM

/-- Master invariant holds for every finite stage `M : Nat`. -/
private theorem inv_all : ∀ M : Nat, Inv M
  | 0 => inv_zero
  | M + 1 => inv_succ (inv_all M)

-- ============================================================================
-- Section 5: Unstratified Code/Step, Determinism (`code_unique`),
--            and Infinite Models of E23357 and Dual E23653
-- ============================================================================

/-- Unstratified firing relation: `Code a b o ↔ ∃ n, CodeN n a b o`. -/
def Code (a b o : T) : Prop := ∃ n, CodeN n a b o

/-- Unstratified step relation: either raw pairing `T.p a b` or a firing `Code a b o`. -/
def Step (a b o : T) : Prop := o = T.p a b ∨ Code a b o

private theorem step_exists_level {a b o : T} (h : Step a b o) : ∃ n, StepN n a b o := by
  rcases h with rfl | ⟨n, hn⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨n, Or.inr hn⟩

/-- Law of E23357 in unstratified `Step`/`Code` form. -/
private theorem code_law {x y z u q t s : T}
    (hu : Step y x u) (hq : Step u y q) (ht : Step y z t) (hs : Step x t s) :
    Code q s x := by
  rcases step_exists_level hu with ⟨n1, h1⟩
  rcases step_exists_level hq with ⟨n2, h2⟩
  rcases step_exists_level ht with ⟨n3, h3⟩
  rcases step_exists_level hs with ⟨n4, h4⟩
  let N := max (max n1 n2) (max n3 n4)
  have h1' : StepN N y x u :=
    stepN_mono (Nat.le_trans (Nat.le_max_left n1 n2) (Nat.le_max_left _ _)) h1
  have h2' : StepN N u y q :=
    stepN_mono (Nat.le_trans (Nat.le_max_right n1 n2) (Nat.le_max_left _ _)) h2
  have h3' : StepN N y z t :=
    stepN_mono (Nat.le_trans (Nat.le_max_left n3 n4) (Nat.le_max_right _ _)) h3
  have h4' : StepN N x t s :=
    stepN_mono (Nat.le_trans (Nat.le_max_right n3 n4) (Nat.le_max_right _ _)) h4
  exact ⟨N + 1, y, z, u, t, h1', h2', h3', h4'⟩

/-- Key uniqueness lemma for mixed `u_hit + s_raw` vs `u_hit + sh` at stage `M`. -/
private theorem uh_sh_uniq_N {M : Nat} (hM : Inv M) {Rq Lq x1 x2 t1 t2 s : T}
    (hu1 : CodeN M Rq x1 Lq) (hu2 : CodeN M Rq x2 Lq)
    (ht1 : RowN M Rq t1) (hs1 : s = T.p x1 t1)
    (ht2 : RowN M Rq t2) (hs2 : CodeN M x2 t2 s) :
    x1 = x2 := by
  rcases (hM.uh_sh hu2 ht2 hs2).1 with
    ⟨LR, RR, Lu, hRq, hLq, hx2, hLu, _⟩ | ⟨Ru, hLq, hs_eq, _⟩
  · -- Branch A on (Rq, x2, Lq, s): Rq = T.p LR RR, Lq = T.p Lu s, x2 = T.p Lq Lu!
    exfalso
    subst hRq; subst hLq; subst hx2; subst hs1
    have hns_x1 : ∀ r, x1 ≠ T.p (T.p Lu (T.p x1 t1)) r := fun r h => by
      have := congrArg sz h; simp at this; omega
    rcases hM.struct3 hu1 with
      ⟨hLR, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
      ⟨hu1', ⟨r, heq, _⟩ | ⟨tp, htp, hsp⟩⟩ |
      ⟨_, rb, _, heq, _, _, _, _, _, _⟩
    · exact hns_x1 r heq
    · rcases rowN_raw_sand hM (hLR ▸ ht1) with ⟨z1, hEq⟩ | hEq
      · have h1' := congrArg sz hEq; simp at h1'; omega
      · have h1' := congrArg sz hEq; simp at h1'; omega
    · exact hns_x1 r heq
    · -- Rq is u_hit & hu1 is sh! Apply hM.uh_sh to (RR, Lq, LR, x1)!
      rcases (hM.uh_sh hu1' htp hsp).1 with
        ⟨LRR, RRR, LL, hRR, hLR, hLq_eq, hLL, _⟩ | ⟨Ru, _, hx1_eq, _⟩
      · -- Branch A on hu1: RR = T.p LRR RRR, LR = T.p LL x1, Lq = T.p LR LL, LL = LRR ∨ LL = RRR!
        injection hLq_eq with hLu_LR hs_LL
        subst hLu_LR; subst hs_LL; subst hRR; subst hLR
        -- ht1 : RowN M (T.p (T.p (T.p x1 t1) x1) (T.p LRR RRR)) t1 must be HIT => huT1 : CodeN M (T.p LRR RRR) t1 (T.p (T.p x1 t1) x1)!
        have huT1 : CodeN M (T.p LRR RRR) t1 (T.p (T.p x1 t1) x1) := by
          rcases ht1 with ⟨z1, hEq | hct1⟩
          · have := congrArg sz hEq; simp at this; omega
          · rcases hM.struct3 hct1 with
              ⟨hL, _⟩ | ⟨huT, _⟩ | ⟨_, _, _, _, _, hLRq, hqT, _, _, _⟩
            · exact False.elim (no_raw_and_uh_M hM hL hu1')
            · exact huT
            · exact False.elim (no_uh_and_qh_M hM hu1' hqT hLRq)
        have hns_t1 : ∀ r, t1 ≠ T.p (T.p (T.p x1 t1) x1) r := fun r h => by
          have := congrArg sz h; simp at this; omega
        rcases hM.struct3 huT1 with
          ⟨hLRR, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
          ⟨huT1', ⟨r, heq, _⟩ | ⟨tpp, htpp, hspp⟩⟩ |
          ⟨_, rb, _, heq, _, _, _, _, _, _⟩
        · exact hns_t1 r heq
        · rcases hLL with hEq | hEq
          · rw [hLRR] at hEq; have := congrArg sz hEq; simp at this; omega
          · subst hEq
            exact rowN_ne_self hM (hM.raw_sand_sraw_row (hLRR ▸ hu1'))
        · exact hns_t1 r heq
        · -- RR is u_hit (huT1' : CodeN M RRR (T.p (T.p x1 t1) x1) LRR) & huT1 is sh!
          rcases hLL with hEq | hEq
          · -- T.p x1 t1 = LRR!
            subst hEq
            -- Apply hM.uh_sh to (RRR, LR, s, t1)!
            have hRRR_A : ∃ L3 R3, RRR = T.p L3 R3 ∧ (x1 = L3 ∨ x1 = R3) := by
              rcases (hM.uh_sh huT1' htpp hspp).1 with
                ⟨L3, R3, Lu2, hRRR, hs_eq, _, hLu2, _⟩ | ⟨Ru2, _, ht1_eq, _⟩
              · injection hs_eq with hx1_Lu2 _; subst hx1_Lu2
                exact ⟨L3, R3, hRRR, hLu2⟩
              · have := congrArg sz ht1_eq; simp at this; omega
            rcases hRRR_A with ⟨L3, R3, hRRR, hx1_in⟩
            subst hRRR
            -- Inspect hsp : CodeN M (T.p (T.p (T.p x1 t1) x1) (T.p x1 t1)) tp x1 (raw sand of (s, x1))!
            have htp_info : (∃ r, tp = T.p x1 r) ∨ ∃ w, CodeN M x1 w tp := by
              rcases hM.struct3 hsp with
                ⟨_, ⟨r, rfl, _⟩ | ⟨w, _, hcx⟩⟩ |
                ⟨hu_sp, _⟩ |
                ⟨_, _, _, _, hc_lt, _, _, _, _, _⟩
              · exact Or.inl ⟨r, rfl⟩
              · exact Or.inr ⟨w, hcx⟩
              · exact False.elim (hM.out_pa hu_sp)
              · simp at hc_lt; omega
            -- tp cannot start with T.p x1 t1!
            have hns_tp : ∀ r, tp ≠ T.p (T.p x1 t1) r := fun r h => by
              rcases htp_info with ⟨r', hEq⟩ | ⟨w, hcx⟩
              · rw [hEq] at h; injection h with h1 _; have := congrArg sz h1; simp at this; omega
              · have hb := hM.code_L_bound (h ▸ hcx); simp at hb; omega
            -- htp : RowN M (T.p (T.p x1 t1) (T.p L3 R3)) tp must be HIT => hu_tp : CodeN M (T.p L3 R3) tp (T.p x1 t1)!
            have hu_tp : CodeN M (T.p L3 R3) tp (T.p x1 t1) := by
              rcases htp with ⟨zp, hEq | hctp⟩
              · rcases htp_info with ⟨r', hEq2⟩ | ⟨w, hcx⟩
                · rw [hEq] at hEq2; injection hEq2 with h1 _; have := congrArg sz h1; simp at this; omega
                · have hb := hM.code_L_bound (hEq ▸ hcx); simp at hb; omega
              · rcases hM.struct3 hctp with
                  ⟨hL, _⟩ | ⟨hu_p, _⟩ | ⟨_, _, _, _, _, hLRq, hq_p, _, _, _⟩
                · exact False.elim (no_raw_and_uh_M hM hL huT1')
                · exact hu_p
                · exact False.elim (no_uh_and_qh_M hM huT1' hq_p hLRq)
            -- Now unpack struct3 hu_tp on RRR = T.p L3 R3!
            rcases hM.struct3 hu_tp with
              ⟨hL3, ⟨r, heq, _⟩ | ⟨_, _, _⟩⟩ |
              ⟨hu_tp', ⟨r, heq, _⟩ | ⟨t3, ht3, hs3⟩⟩ |
              ⟨_, rb, _, heq, _, _, _, _, _, _⟩
            · exact hns_tp r heq
            · rcases hx1_in with rfl | rfl
              · have := congrArg sz hL3; simp at this; omega
              · exact rowN_ne_self hM (hM.raw_sand_sraw_row (hL3 ▸ huT1'))
            · exact hns_tp r heq
            · rcases hx1_in with rfl | rfl
              · -- x1 = L3: apply hM.uh_sh to (R3, s, x1, tp)!
                rcases (hM.uh_sh hu_tp' ht3 hs3).1 with
                  ⟨_, _, Lu3, _, hx1_eq, hs_eq, _, hne3⟩ | ⟨Ru3, hx1_eq, htp_eq, _⟩
                · injection hs_eq with _ ht1_Lu3; subst ht1_Lu3
                  rcases htp_info with ⟨r', rfl⟩ | ⟨w, hcx⟩
                  · have := congrArg sz hx1_eq; simp at this; omega
                  · exact hne3 (hM.pR_exact (hx1_eq ▸ hcx))
                · have h1' := congrArg sz hx1_eq; have h2' := congrArg sz htp_eq; simp at h1' h2'; omega
              · -- x1 = R3: huT1' : CodeN M (T.p L3 x1) (T.p (T.p x1 t1) x1) (T.p x1 t1) with RRR u_hit!
                rcases hM.struct3 huT1' with
                  ⟨hL, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
                  ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hcs⟩⟩ |
                  ⟨_, _, _, _, _, hLRq, hq, _, _, _⟩
                · exact no_raw_and_uh_M hM hL hu_tp'
                · exact no_raw_and_uh_M hM hL hu_tp'
                · injection heq with _ hr; subst hr; exact rowN_ne_self hM hrow
                · exact hM.out_pa hcs
                · exact no_uh_and_qh_M hM hu_tp' hq hLRq
            · exact hns_tp rb heq
          · -- T.p x1 t1 = RRR: hu1' : CodeN M (T.p LRR (T.p x1 t1)) (T.p LR (T.p x1 t1)) LR with RR u_hit!
            subst hEq
            rcases hM.struct3 hu1' with
              ⟨hL, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
              ⟨_, ⟨r, heq, hrow⟩ | ⟨_, _, hcs⟩⟩ |
              ⟨_, _, _, _, _, hLRq, hq, _, _, _⟩
            · exact no_raw_and_uh_M hM hL huT1'
            · exact no_raw_and_uh_M hM hL huT1'
            · injection heq with _ hr; subst hr; exact rowN_ne_self hM hrow
            · exact hM.out_pa hcs
            · exact no_uh_and_qh_M hM huT1' hq hLRq
        · exact hns_t1 rb heq
      · -- Branch B on hu1: x1 = T.p Ru Lq => sz x1 > sz Lq > sz x1!
        have := congrArg sz hx1_eq; simp at this; omega
    · exact hns_x1 rb heq
  · -- Branch B on (Rq, x2, Lq, s): Lq = T.p s Ru, s = T.p Ru x2!
    have h := hs1.symm.trans hs_eq
    injection h with hx1_Ru ht1_x2
    subst Ru; subst t1; subst hs1; subst hLq
    have hns1 : ∀ r, x1 ≠ T.p (T.p (T.p x1 x2) x1) r := fun r h => by
      have := congrArg sz h; simp at this; omega
    have hns2 : ∀ r, x2 ≠ T.p (T.p (T.p x1 x2) x1) r := fun r h => by
      have := congrArg sz h; simp at this; omega
    rcases hM.q_atom hu1 with ⟨LR, RR, hRq⟩
    rw [hRq] at hu1 hu2
    rcases hM.struct3 hu1 with
      ⟨_, ⟨r, heq, _⟩ | ⟨_, _, hLq_x1⟩⟩ |
      ⟨hu1', _⟩ |
      ⟨_, rb, _, heq, _, _, _, _, _, _⟩
    · exact False.elim (hns1 r heq)
    · exact hM.raw_sand_diff hLq_x1
    · have hnraw : LR ≠ T.p RR (T.p (T.p x1 x2) x1) := fun heq => no_raw_and_uh_M hM heq hu1'
      exact uh_sh_same_b_M hM hu1 hu2 hns1 hns2 hnraw
    · exact False.elim (hns1 rb heq)

/-- Determinism of the firing relation `Code`: every pair `(q, s)` has at most one forced output. -/
theorem code_unique {q s x1 x2 : T} (h1 : Code q s x1) (h2 : Code q s x2) : x1 = x2 := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  let M := max n1 n2
  have hM : Inv M := inv_all M
  have hc1 : CodeN (M + 1) q s x1 :=
    codeN_mono (Nat.le_trans (Nat.le_max_left n1 n2) (Nat.le_succ M)) hn1
  have hc2 : CodeN (M + 1) q s x2 :=
    codeN_mono (Nat.le_trans (Nat.le_max_right n1 n2) (Nat.le_succ M)) hn2
  rcases step_q_atom hM hc1 with ⟨Lq, Rq, rfl⟩
  rcases step_struct3 hM hc1 with
    ⟨hLq1, _⟩ |
    ⟨hu1, ⟨r1, hs1, hr1⟩ | ⟨t1, ht1, hs1⟩⟩ |
    ⟨_, _, _, hs1, hlt1, hLR1, hq1, _, _, _⟩
  · exact (step_raw_sand_diff hM (hLq1 ▸ hc2)).symm
  · rcases step_struct3 hM hc2 with
      ⟨hLq2, _⟩ |
      ⟨hu2, ⟨r2, hs2, _⟩ | ⟨t2, ht2, hs2⟩⟩ |
      ⟨_, _, _, _, _, hLR2, hq2, _, _, _⟩
    · exact False.elim (no_raw_and_uh_M hM hLq2 hu1)
    · have h := hs1.symm.trans hs2; injection h
    · exact uh_sh_uniq_N hM hu1 hu2 hr1 hs1 ht2 hs2
    · exact False.elim (no_uh_and_qh_M hM hu1 hq2 hLR2)
  · rcases step_struct3 hM hc2 with
      ⟨hLq2, _⟩ |
      ⟨hu2, ⟨r2, hs2, hr2⟩ | ⟨t2, ht2, hs2⟩⟩ |
      ⟨_, _, _, _, _, hLR2, hq2, _, _, _⟩
    · exact False.elim (no_raw_and_uh_M hM hLq2 hu1)
    · exact (uh_sh_uniq_N hM hu2 hu1 hr2 hs2 ht1 hs1).symm
    · rcases (hM.uh_sh hu1 ht1 hs1).1 with
        ⟨_, _, Lu1, _, hLq1, hx1, _, _⟩ | ⟨Ru1, hLq1, hs1', _⟩
      · rcases (hM.uh_sh hu2 ht2 hs2).1 with
          ⟨_, _, Lu2, _, hLq2, hx2, _, _⟩ | ⟨Ru2, hLq2, hs2', _⟩
        · have h := hLq1.symm.trans hLq2; injection h with hLu _; subst hLu; rw [hx1, hx2]
        · have h := hLq1.symm.trans hLq2; injection h with _ hs_Ru2
          have h1' := congrArg sz hs2'; rw [← hs_Ru2] at h1'; simp at h1'; omega
      · rcases (hM.uh_sh hu2 ht2 hs2).1 with
          ⟨_, _, Lu2, _, hLq2, _, _, _⟩ | ⟨Ru2, hLq2, hs2', _⟩
        · have h := hLq1.symm.trans hLq2; injection h with _ hRu1_s
          have h1' := congrArg sz hs1'; rw [hRu1_s] at h1'; simp at h1'; omega
        · have h := hLq1.symm.trans hLq2; injection h with _ hRu; subst hRu
          have h2 := hs1'.symm.trans hs2'; injection h2
    · exact False.elim (no_uh_and_qh_M hM hu1 hq2 hLR2)
  · rcases step_struct3 hM hc2 with
      ⟨hLq2, _⟩ |
      ⟨hu2, _⟩ |
      ⟨_, _, _, hs2, _, _, _, _, _, _⟩
    · rw [hLq2] at hlt1; simp at hlt1; omega
    · exact False.elim (no_uh_and_qh_M hM hu2 hq1 hLR1)
    · have h := hs1.symm.trans hs2; injection h

/-- Magma operation for E23357 on `T`: return the unique forced `Code` output if one exists,
    otherwise the raw binary tree pair `T.p a b`. -/
noncomputable def op (a b : T) : T := by
  classical
  exact if h : ∃ o, Code a b o then Classical.choose h else T.p a b

/-- Opposite magma operation for the syntactic dual E23653. -/
noncomputable def opDual (a b : T) : T := op b a

theorem eval_hit {a b o : T} (h : Code a b o) : op a b = o := by
  classical
  unfold op
  have hex : ∃ o', Code a b o' := ⟨o, h⟩
  simp only [hex, ↓reduceDIte]
  exact code_unique (Classical.choose_spec hex) h

theorem eval_raw {a b : T} (h : ¬ ∃ o, Code a b o) : op a b = T.p a b := by
  classical
  unfold op
  simp only [h, ↓reduceDIte]

theorem eval_step (a b : T) : Step a b (op a b) := by
  classical
  by_cases h : ∃ o, Code a b o
  · rcases h with ⟨o, ho⟩
    rw [eval_hit ho]
    exact Or.inr ho
  · rw [eval_raw h]
    exact Or.inl rfl

/-- Equation 23357 holds identically on `(T, op)`:
    `∀ x y z, x = ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z))`. -/
theorem equation23357 (x y z : T) :
    x = op (op (op y x) y) (op x (op y z)) :=
  (eval_hit (code_law
    (eval_step y x)
    (eval_step (op y x) y)
    (eval_step y z)
    (eval_step x (op y z)))).symm

/-- Dual Equation 23653 holds identically on `(T, opDual)`:
    `∀ x y z, x = ((y ◇ z) ◇ x) ◇ (z ◇ (x ◇ z))`. -/
theorem equation23653 (x y z : T) :
    x = opDual (opDual (opDual y z) x) (opDual z (opDual x z)) :=
  equation23357 x z y

/-- Explicit witness of nontriviality (`T.e ≠ T.k T.e`). -/
theorem nontrivial : T.e ≠ T.k T.e := by
  intro h; cases h

/-- Countably infinite tower of distinct elements in `T`. -/
def tower : Nat → T
  | 0 => T.e
  | n + 1 => T.k (tower n)

theorem tower_injective : ∀ {m n : Nat}, tower m = tower n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
      injection h with h'
      exact congrArg Nat.succ (tower_injective h')

end E23357Model

/-- Standalone top-level theorem: E23357 admits a nontrivial (countably infinite) model. -/
theorem E23357_has_nontrivial_model :
    ∃ (M : Type) (op : M → M → M),
      (∃ a b : M, a ≠ b) ∧
      (∀ x y z : M, x = op (op (op y x) y) (op x (op y z))) :=
  ⟨E23357Model.T, E23357Model.op, ⟨E23357Model.T.e, E23357Model.T.k E23357Model.T.e, E23357Model.nontrivial⟩, E23357Model.equation23357⟩

/-- Standalone top-level theorem: Dual E23653 admits a nontrivial (countably infinite) model. -/
theorem E23653_has_nontrivial_model :
    ∃ (M : Type) (op : M → M → M),
      (∃ a b : M, a ≠ b) ∧
      (∀ x y z : M, x = op (op (op y z) x) (op z (op x z))) :=
  ⟨E23357Model.T, E23357Model.opDual, ⟨E23357Model.T.e, E23357Model.T.k E23357Model.T.e, E23357Model.nontrivial⟩, E23357Model.equation23653⟩

/-- Countably infinite model packaging for E23357. -/
theorem exists_infinite_model_Equation23357 :
    ∃ (M : Type) (op : M → M → M) (f : Nat → M),
      (∀ m n, f m = f n → m = n) ∧
      (∀ x y z : M, x = op (op (op y x) y) (op x (op y z))) :=
  ⟨E23357Model.T, E23357Model.op, E23357Model.tower, fun _ _ h => E23357Model.tower_injective h, E23357Model.equation23357⟩

/-- Countably infinite model packaging for dual E23653. -/
theorem exists_infinite_model_Equation23653 :
    ∃ (M : Type) (op : M → M → M) (f : Nat → M),
      (∀ m n, f m = f n → m = n) ∧
      (∀ x y z : M, x = op (op (op y z) x) (op z (op x z))) :=
  ⟨E23357Model.T, E23357Model.opDual, E23357Model.tower, fun _ _ h => E23357Model.tower_injective h, E23357Model.equation23653⟩

#print axioms E23357_has_nontrivial_model
#print axioms E23653_has_nontrivial_model
#print axioms exists_infinite_model_Equation23357
#print axioms exists_infinite_model_Equation23653
