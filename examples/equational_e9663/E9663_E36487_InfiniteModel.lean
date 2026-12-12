/-
  Standalone, zero-Mathlib Lean 4.36.0 proof that Equation 9663 and its exact dual
  Equation 36487 admit a countably infinite (hence nontrivial) magma model:

    Equation 9663 : x = y ◇ ((z ◇ y) ◇ (x ◇ (x ◇ y)))
    Equation 36487: x = (((y ◇ x) ◇ x) ◇ (y ◇ z)) ◇ y

  Combined with the known finite triviality of E9663/E36487, this establishes
  that E9663/E36487 is an Austin law (solving the last open pair of Table 20.2).
-/

namespace E9663Model

inductive T : Type
  | e : T
  | k : T → T
  | p : T → T → T
deriving DecidableEq

namespace T

def sz : T → Nat
  | e => 0
  | k a => sz a + 1
  | p a b => sz a + sz b + 1

@[simp] theorem sz_e : sz e = 0 := rfl
@[simp] theorem sz_k (a : T) : sz (k a) = sz a + 1 := rfl
@[simp] theorem sz_p (a b : T) : sz (p a b) = sz a + sz b + 1 := rfl

def CodeN : Nat → T → T → T → Prop
  | 0, _, _, _ => False
  | n + 1, y, d, x =>
      ∃ z a b c, d = p a c ∧
        (a = p z y ∨ CodeN n z y a) ∧
        (b = p x y ∨ CodeN n x y b) ∧
        (c = p x b ∨ CodeN n x b c)

def StepN (n : Nat) (a b o : T) : Prop :=
  o = p a b ∨ CodeN n a b o

theorem codeN_mono {m n : Nat} (hmn : m ≤ n) {a b o : T} (h : CodeN m a b o) : CodeN n a b o := by
  induction m generalizing n a b o with
  | zero => exact False.elim h
  | succ m' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      rcases h with ⟨z, a', b', c', hd, hz, hb, hc⟩
      have hle : m' ≤ n' := Nat.le_of_succ_le_succ hmn
      exact ⟨z, a', b', c', hd,
        hz.elim Or.inl (fun h' => Or.inr (ih hle h')),
        hb.elim Or.inl (fun h' => Or.inr (ih hle h')),
        hc.elim Or.inl (fun h' => Or.inr (ih hle h'))⟩

theorem stepN_mono {m n : Nat} (hmn : m ≤ n) {a b o : T} (h : StepN m a b o) : StepN n a b o :=
  h.elim Or.inl (fun h' => Or.inr (codeN_mono hmn h'))

theorem codeN_unfold {n : Nat} {y a c x : T} (h : CodeN (n + 1) y (p a c) x) :
    ∃ z b, StepN n z y a ∧ StepN n x y b ∧ StepN n x b c := by
  rcases h with ⟨z, a', b, c', hd, hz, hb, hc⟩
  injection hd with ha hce
  subst ha; subst hce
  exact ⟨z, b, hz, hb, hc⟩

def BoundR (t B : T) : Prop :=
  ∀ La Ra, t = p La Ra →
    sz Ra < 2 * sz B ∧ (∀ k m, Ra = p k m → sz k < sz B ∧ sz m < sz B)

theorem boundR_mono {t B1 B2 : T} (h : BoundR t B1) (hle : sz B1 ≤ sz B2) : BoundR t B2 := by
  intro La Ra heq
  rcases h La Ra heq with ⟨h1, h2⟩
  refine ⟨by omega, ?_⟩
  intro k m hkm
  rcases h2 k m hkm with ⟨hk, hm⟩
  exact ⟨by omega, by omega⟩

structure Inv (M : Nat) : Prop where
  sz_bound :
    ∀ {y d x}, CodeN M y d x → sz x < max (sz y) (sz d)
  no_selfR :
    ∀ {u v}, ¬ CodeN M u v v
  no_sym :
    ∀ {u v o1 o2}, CodeN M u v o1 → CodeN M v u o2 → False
  dbl_raw :
    ∀ {x v b c}, CodeN M x v b → CodeN M x b c → ∃ A, v = p A (p b (p b x))
  step_R_props :
    ∀ {z y La Ra}, StepN M z y (p La Ra) →
      sz Ra ≤ 2 * sz y ∧ (∀ k m, Ra = p k m → sz k < sz y ∧ sz m < sz y)
  no_hh_dblR :
    ∀ {w z A B y O q},
      StepN M w z A →
      CodeN M O z q →
      CodeN M O q (p B (p B y)) →
      BoundR A B →
      BoundR O B →
      sz y < sz B →
      False
  zeus :
    ∀ {x v b c w o},
      CodeN M x v b → CodeN M x b c → CodeN M w v o →
      sz o ≤ sz (p b (p b x)) → o = b

private theorem no_selfL_pair_le {k : Nat} (hk : Inv k) {a b c : T}
    (h : CodeN k a (p a b) c) : False := by
  cases k with
  | zero => exact h
  | succ k' =>
    rcases codeN_unfold h with ⟨w, _, hz, _, _⟩
    rcases hz with heq | hc
    · have := congrArg sz heq; simp at this; omega
    · exact hk.no_selfR (codeN_mono (Nat.le_succ k') hc)

private theorem no_row_2cyc_of {k : Nat} (hk : Inv k) {t c s : T}
    (h1 : CodeN k t c s) (h2 : CodeN k t s c) : False := by
  rcases hk.dbl_raw h1 h2 with ⟨A, hA⟩
  have hsb := hk.sz_bound h2
  have hszA := congrArg sz hA
  simp at hszA hsb
  omega

private theorem boundR_of_step {k : Nat} (hk : Inv k) {z y t B : T}
    (hs : StepN k z y t) (hyB : sz y < sz B) : BoundR t B := by
  intro La Ra heq
  subst heq
  rcases hk.step_R_props hs with ⟨h1, h2⟩
  refine ⟨by omega, ?_⟩
  intro u v huv
  rcases h2 u v huv with ⟨hu, hv⟩
  exact ⟨by omega, by omega⟩

private theorem no_code_right_self {k : Nat} (hk : Inv k) {t A o s : T}
    (h : CodeN k t (p A (p o t)) s) : False := by
  cases k with
  | zero => exact h
  | succ k' =>
    rcases codeN_unfold h with ⟨_, q, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · injection heq with _ h2
        have hsz := congrArg sz h2; simp at hsz; omega
      · exact no_selfL_pair_le hk (codeN_mono (Nat.le_succ k') hc)
    · rcases hc with heq | hc
      · injection heq with _ h2
        subst h2
        exact hk.no_selfR (codeN_mono (Nat.le_succ k') hb)
      · have hb' := codeN_mono (Nat.le_succ k') hb
        have hc' := codeN_mono (Nat.le_succ k') hc
        rcases hk.dbl_raw hb' hc' with ⟨At, hAt⟩
        have hsb := hk.sz_bound hc'
        have hsz := congrArg sz hAt
        simp at hsz hsb
        omega

private theorem no_code_small_on_pair {k : Nat} (hk : Inv k) {o2 A1 o1 t1 t2 : T}
    (h : CodeN k o2 (p A1 (p o1 t1)) t2) (ho2 : sz o2 < sz o1) (ht2 : sz t2 < sz o1) : False := by
  cases k with
  | zero => exact h
  | succ k' =>
    rcases codeN_unfold h with ⟨_, q, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · injection heq with h1 _; subst h1; omega
      · exact no_selfL_pair_le hk (codeN_mono (Nat.le_succ k') hc)
    · rcases hc with heq | hc
      · injection heq with h1 _; subst h1; omega
      · have hb' := codeN_mono (Nat.le_succ k') hb
        have hc' := codeN_mono (Nat.le_succ k') hc
        rcases hk.dbl_raw hb' hc' with ⟨Ao, hAo⟩
        have hsb := hk.sz_bound hc'
        have hsz := congrArg sz hAo
        simp at hsz hsb
        omega

private theorem no_code_big_pair_out {k : Nat} (hk : Inv k) {t1 A1 C1 o1 : T}
    (h : CodeN k t1 (p A1 C1) (p t1 o1)) (hC : sz C1 < sz (p t1 o1)) : False := by
  cases k with
  | zero => exact h
  | succ k' =>
    rcases codeN_unfold h with ⟨_, q, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · have := congrArg sz heq; simp at this hC; omega
      · exact no_selfL_pair_le hk (codeN_mono (Nat.le_succ k') hc)
    · rcases hc with heq | hc
      · have := congrArg sz heq; simp at this hC; omega
      · have hb' := codeN_mono (Nat.le_succ k') hb
        have hc' := codeN_mono (Nat.le_succ k') hc
        rcases hk.dbl_raw hb' hc' with ⟨At, hAt⟩
        have hsz := congrArg sz hAt
        simp at hsz
        omega

private theorem no_small_code_on_dblR {k : Nat} (hk : Inv k) {u B y v : T}
    (h : CodeN k u (p B (p B y)) v) (hu : sz u < sz B) (hv : sz v < sz B) : False := by
  cases k with
  | zero => exact h
  | succ k' =>
    rcases codeN_unfold h with ⟨_, q, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · injection heq with h1 _; subst h1; omega
      · exact no_selfL_pair_le hk (codeN_mono (Nat.le_succ k') hc)
    · rcases hc with heq | hc
      · injection heq with h1 _; subst h1; omega
      · have hb' := codeN_mono (Nat.le_succ k') hb
        have hc' := codeN_mono (Nat.le_succ k') hc
        rcases hk.dbl_raw hb' hc' with ⟨Au, hAu⟩
        have hsb := hk.sz_bound hc'
        have hsz := congrArg sz hAu
        simp at hsz hsb
        omega

private theorem inv_all (M : Nat) : Inv M := by
  induction M with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ h; exact False.elim h
    · intro _ _ h; exact h
    · intro _ _ _ _ h _; exact h
    · intro _ _ _ _ h _; exact False.elim h
    · intro z y La Ra hs
      rcases hs with heq | hc
      · injection heq with _ h2; subst h2
        refine ⟨by omega, ?_⟩
        intro k m hkm; subst hkm; simp; omega
      · exact False.elim hc
    · intro _ _ _ _ _ _ _ _ h _ _ _ _; exact h
    · intro _ _ _ _ _ _ h _ _ _; exact False.elim h
  | succ M' ih =>
    -- Step 1: sz_bound (M' + 1)
    have h_sz_bound : ∀ {y d x}, CodeN (M' + 1) y d x → sz x < max (sz y) (sz d) := by
      intro y d x h
      rcases h with ⟨z, a, b, c, rfl, _, hb, hc⟩
      by_cases hlt : sz x < max (sz y) (sz (p a c))
      · exact hlt
      · exfalso
        have hxy : sz y ≤ sz x := by omega
        have hxc : sz (p a c) ≤ sz x := by omega
        rcases hc with heq | hc
        · have hsz := congrArg sz heq; simp at hsz hxc; omega
        · rcases hb with rfl | hb
          · exact no_selfL_pair_le ih hc
          · rcases ih.dbl_raw hb hc with ⟨Ay, hAy⟩
            have hsz := congrArg sz hAy; simp at hsz; omega

    -- Step 2: no_selfR (M' + 1)
    have h_no_selfR : ∀ {u v}, ¬ CodeN (M' + 1) u v v := by
      intro u v h
      rcases h with ⟨z, a, b, c, rfl, hz, hb, hc⟩
      rcases hc with heq | hc
      · have hsz := congrArg sz heq; simp at hsz; omega
      · rcases hb with rfl | hb
        · exact no_selfL_pair_le ih hc
        · rcases ih.dbl_raw hb hc with ⟨Au, hAu⟩
          rcases hz with heq | hz
          · have h1 := congrArg sz heq; have h2 := congrArg sz hAu; simp at h1 h2; omega
          · have hab : a = b := ih.zeus hb hc hz (by simp; omega)
            subst hab
            cases M' with
            | zero => exact hc
            | succ M'' =>
              rcases hc with ⟨w1, A1, t, C1, ha_eq, _, hb1, hc1⟩
              have hmono : ∀ {p1 p2 p3}, CodeN M'' p1 p2 p3 → CodeN (M'' + 1) p1 p2 p3 :=
                fun h' => codeN_mono (Nat.le_succ M'') h'
              rcases hb1 with rfl | hb1
              · rcases hc1 with heq | hc1
                · have h1 := congrArg sz heq; have h2 := congrArg sz ha_eq; simp at h1 h2; omega
                · exact no_selfL_pair_le ih (hmono hc1)
              · rcases hc1 with heq | hc1
                · cases M'' with
                  | zero => exact hb1
                  | succ M''' =>
                    rcases codeN_unfold hb1 with ⟨_, s, _, hbs, hcs⟩
                    have hmono2 : ∀ {p1 p2 p3}, CodeN M''' p1 p2 p3 → CodeN (M''' + 2) p1 p2 p3 :=
                      fun h' => codeN_mono (by omega) h'
                    rcases hbs with rfl | hbs
                    · rcases hcs with heq2 | hcs
                      · have h1 := congrArg sz heq2; have h2 := congrArg sz ha_eq
                        have h3 := congrArg sz heq; simp at h1 h2 h3; omega
                      · exact no_selfL_pair_le ih (hmono2 hcs)
                    · rcases hcs with heq2 | hcs
                      · subst heq2
                        exact no_selfL_pair_le ih (hmono2 hbs)
                      · exact no_row_2cyc_of ih (hmono2 hbs) (hmono2 hcs)
                · rcases ih.dbl_raw (hmono hb1) (hmono hc1) with ⟨Av, hAv⟩
                  injection hAv with _ hR
                  have h1 := congrArg sz hR; simp at h1; omega

    -- Step 3: no_sym (M' + 1)
    have h_no_sym_ge : ∀ {u v o1 o2},
        CodeN (M' + 1) u v o1 → CodeN (M' + 1) v u o2 → sz v ≤ sz u → False := by
      intro u v o1 o2 h1 h2 hvu
      rcases h1 with ⟨z1, A1, t1, C1, rfl, hz1, hb1, hc1⟩
      rcases h2 with ⟨z2, A2, t2, C2, rfl, _, hb2, hc2⟩
      rcases hb1 with rfl | hb1
      · rcases hc1 with heq | hc1
        · have hsz := congrArg sz heq; simp at hsz hvu; omega
        · exact no_selfL_pair_le ih hc1
      · rcases hc1 with rfl | hc1
        · -- Case 3: C1 = p o1 t1, hb1 : CodeN M' o1 (p A2 C2) t1
          cases M' with
          | zero => exact hb1
          | succ M'' =>
            rcases codeN_unfold hb1 with ⟨_, s, _, hbs, hcs⟩
            have hmono : ∀ {p1 p2 p3}, CodeN M'' p1 p2 p3 → CodeN (M'' + 1) p1 p2 p3 :=
              fun h' => codeN_mono (Nat.le_succ M'') h'
            rcases hb2 with rfl | hb2
            · rcases hc2 with heq2 | hc2
              · rcases hbs with rfl | hbs
                · rcases hcs with heq3 | hcs
                  · have h3 := heq2.symm.trans heq3
                    injection h3 with _ hr
                    injection hr with _ hv_eq
                    have hsz := congrArg sz hv_eq; simp at hsz; omega
                  · exact no_selfL_pair_le ih (hmono hcs)
                · rcases hcs with heq3 | hcs
                  · have h3 := heq2.symm.trans heq3
                    injection h3 with ho_eq hs_eq
                    subst ho_eq; subst hs_eq
                    have hsb := ih.sz_bound (hmono hbs)
                    simp at hsb; omega
                  · rcases ih.dbl_raw (hmono hbs) (hmono hcs) with ⟨Ao, hAo⟩
                    have hsb := ih.sz_bound (hmono hcs)
                    have hsz1 := congrArg sz hAo
                    have hsz2 := congrArg sz heq2
                    simp at hsz1 hsz2 hsb; omega
              · exact no_selfL_pair_le ih hc2
            · rcases hc2 with heq2 | hc2
              · rcases hbs with rfl | hbs
                · rcases hcs with heq3 | hcs
                  · have h3 := heq2.symm.trans heq3
                    injection h3 with ho_eq ht_eq
                    subst ho_eq; subst ht_eq
                    exact no_code_right_self ih hb2
                  · exact no_selfL_pair_le ih (hmono hcs)
                · rcases hcs with heq3 | hcs
                  · have h3 := heq2.symm.trans heq3
                    injection h3 with ho_eq ht_eq
                    subst ho_eq; subst ht_eq
                    exact no_code_right_self ih hb2
                  · rcases ih.dbl_raw (hmono hbs) (hmono hcs) with ⟨Ao, hAo⟩
                    have hsb := ih.sz_bound (hmono hcs)
                    have hsz1 := congrArg sz hAo
                    have hsz2 := congrArg sz heq2
                    simp at hsz1 hsz2 hsb
                    exact no_code_small_on_pair ih hb2 (by omega) (by omega)
              · rcases ih.dbl_raw hb2 hc2 with ⟨Av, hAv⟩
                injection hAv with _ hR
                injection hR with ho1_eq ht1_eq
                subst ho1_eq; subst ht1_eq
                have hsb := ih.sz_bound hc2
                rcases hcs with heq3 | hcs
                · have hsz := congrArg sz heq3; simp at hsz hsb; omega
                · rcases hbs with rfl | hbs
                  · exact no_selfL_pair_le ih (hmono hcs)
                  · rcases ih.dbl_raw (hmono hbs) (hmono hcs) with ⟨Ao, hAo⟩
                    have hsz := congrArg sz hAo; simp at hsz; omega
        · -- Case 4: hb1, hc1 HH on (o1, p A2 C2 -> t1 -> C1)
          rcases ih.dbl_raw hb1 hc1 with ⟨Au, hAu⟩
          injection hAu with _ hC2_eq
          subst hC2_eq
          rcases hb2 with rfl | hb2
          · rcases hc2 with heq2 | hc2
            · injection heq2 with _ hr
              injection hr with _ hv_eq
              subst hv_eq
              exact h_no_selfR ⟨z1, A1, t1, C1, rfl, hz1, Or.inr hb1, Or.inr hc1⟩
            · exact no_selfL_pair_le ih hc2
          · rcases hc2 with heq2 | hc2
            · injection heq2 with ho_eq ht_eq
              subst ho_eq; subst ht_eq
              have hsb := ih.sz_bound hc1
              exact no_code_big_pair_out ih hb2 (by simp at hsb ⊢; omega)
            · rcases ih.dbl_raw hb2 hc2 with ⟨Av, hAv⟩
              injection hAv with _ hC1_eq
              subst hC1_eq
              have hsb1 := ih.sz_bound hc1
              have hsb2 := ih.sz_bound hc2
              simp at hsb1 hsb2
              omega

    have h_no_sym : ∀ {u v o1 o2}, CodeN (M' + 1) u v o1 → CodeN (M' + 1) v u o2 → False := by
      intro u v o1 o2 h1 h2
      by_cases hle : sz v ≤ sz u
      · exact h_no_sym_ge h1 h2 hle
      · exact h_no_sym_ge h2 h1 (by omega)

    -- Step 4: dbl_raw (M' + 1)
    have h_dbl_raw : ∀ {x v b c},
        CodeN (M' + 1) x v b → CodeN (M' + 1) x b c → ∃ A, v = p A (p b (p b x)) := by
      intro x v b c h1 h2
      rcases h1 with ⟨_, A, t, C, rfl, _, hb, hc⟩
      rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact ⟨A, rfl⟩
        · exact False.elim (no_selfL_pair_le ih hc)
      · exact False.elim (h_no_sym (codeN_mono (Nat.le_succ M') hb) h2)

    -- Step 5: step_R_props (M' + 1)
    have h_step_R_props : ∀ {z y La Ra}, StepN (M' + 1) z y (p La Ra) →
        sz Ra ≤ 2 * sz y ∧ (∀ k m, Ra = p k m → sz k < sz y ∧ sz m < sz y) := by
      intro z y La Ra hs
      rcases hs with heq | hc
      · injection heq with _ h2; subst h2
        refine ⟨by omega, ?_⟩
        intro k m hkm; subst hkm; simp; omega
      · by_cases hlt : sz (p La Ra) < sz y
        · refine ⟨by simp at hlt; omega, ?_⟩
          intro k m hkm; subst hkm; simp at hlt; omega
        · rcases hc with ⟨w, Ay, s, Cy, rfl, hz, hb, hc⟩
          have hCy_lt : sz Cy < sz (p La Ra) := by simp at hlt ⊢; omega
          rcases hc with heq | hc
          · have hsz := congrArg sz heq; simp at hsz hCy_lt; omega
          · rcases hb with rfl | hb
            · exact False.elim (no_selfL_pair_le ih hc)
            · rcases ih.dbl_raw hb hc with ⟨Az, hAz⟩
              have hAy_lt : sz Ay < sz (p La Ra) := by simp at hlt ⊢; omega
              rcases hz with heq | hz
              · have h1 := congrArg sz heq; have h2 := congrArg sz hAz; simp at h1 h2 hAy_lt; omega
              · have hAy_eq : Ay = s := ih.zeus hb hc hz (by simp at hAy_lt ⊢; omega)
                subst hAy_eq
                cases M' with
                | zero => exact False.elim hc
                | succ M'' =>
                  rcases hc with ⟨w2, A2, r, C2, hAy_def, hw2, hb2, hc2⟩
                  have hmono : ∀ {p1 p2 p3}, CodeN M'' p1 p2 p3 → CodeN (M'' + 1) p1 p2 p3 :=
                    fun h' => codeN_mono (Nat.le_succ M'') h'
                  rcases hb2 with rfl | hb2
                  · rcases hc2 with heq | hc2
                    · have h1 := congrArg sz heq; have h2 := congrArg sz hAy_def
                      simp at h1 h2 hAy_lt; omega
                    · exact False.elim (no_selfL_pair_le ih (hmono hc2))
                  · rcases hc2 with rfl | hc2
                    · -- Subcase A: C2 = p Cy r, hb2 : CodeN M'' Cy (p La Ra) r
                      cases M'' with
                      | zero => exact False.elim hb2
                      | succ M''' =>
                        rcases codeN_unfold hb2 with ⟨_, q, _, hb3, hc3⟩
                        have hmono2 : ∀ {p1 p2 p3}, CodeN M''' p1 p2 p3 → CodeN (M''' + 2) p1 p2 p3 :=
                          fun h' => codeN_mono (by omega) h'
                        have hAy_sz := congrArg sz hAy_def
                        simp at hAy_sz
                        rcases hb3 with rfl | hb3
                        · rcases hc3 with rfl | hc3
                          · refine ⟨by simp; omega, ?_⟩
                            intro k m hkm
                            injection hkm with hk hm; subst hk; subst hm
                            simp; omega
                          · exact False.elim (no_selfL_pair_le ih (hmono2 hc3))
                        · rcases hc3 with rfl | hc3
                          · have hsb := ih.sz_bound (hmono2 hb3)
                            refine ⟨by simp; omega, ?_⟩
                            intro k m hkm
                            injection hkm with hk hm; subst hk; subst hm
                            simp; omega
                          · rcases ih.dbl_raw (hmono2 hb3) (hmono2 hc3) with ⟨Ac, hAc⟩
                            have hsb := ih.sz_bound (hmono2 hc3)
                            have hsz := congrArg sz hAc
                            simp at hsz hsb
                            refine ⟨by simp; omega, ?_⟩
                            intro k m hkm; subst hkm; simp at hsb ⊢; omega
                    · -- Subcase B: double hit (hb2, hc2)
                      rcases ih.dbl_raw (hmono hb2) (hmono hc2) with ⟨AO, hAO⟩
                      injection hAO with _ hRa
                      subst hRa
                      have hAy_sz := congrArg sz hAy_def
                      simp at hAy_sz
                      have hr_lt : sz r < sz Ay := by
                        by_cases hrl : sz r < sz Ay
                        · exact hrl
                        · exfalso
                          rcases hw2 with heq | hw2
                          · have h1 := congrArg sz heq; simp at h1 hAy_sz hlt; omega
                          · have hA2_eq := ih.zeus (hmono hb2) (hmono hc2) (hmono hw2)
                              (by simp; omega)
                            subst hA2_eq; omega
                      refine ⟨by simp; omega, ?_⟩
                      intro k m hkm
                      injection hkm with hk hm; subst hk; subst hm
                      simp; omega

    -- Step 6: no_hh_dblR (M' + 1)
    have h_no_hh_dblR : ∀ {w z A B y O q},
        StepN (M' + 1) w z A →
        CodeN (M' + 1) O z q →
        CodeN (M' + 1) O q (p B (p B y)) →
        BoundR A B →
        BoundR O B →
        sz y < sz B →
        False := by
      intro w z A B y O q hz hb hc hAB hOB hyB
      rcases h_dbl_raw hb hc with ⟨Az, hAz_eq⟩
      subst hAz_eq
      rcases codeN_unfold hb with ⟨uz, _, hAz_step, _, _⟩
      rcases hc with ⟨_, Aq, k, Cq, hq_eq, _, hbc, hcc⟩
      have hCq_eq : Cq = p (p B (p B y)) (p (p B (p B y)) O) := by
        rcases hbc with rfl | hbc
        · rcases hcc with rfl | hcc
          · rfl
          · exact False.elim (no_selfL_pair_le ih hcc)
        · rcases hcc with rfl | hcc
          · cases M' with
            | zero => exact False.elim hbc
            | succ M'' =>
              rcases hbc with ⟨_, AO, j, CO, hO_eq, _, hbo, hco⟩
              have hmono : ∀ {p1 p2 p3}, CodeN M'' p1 p2 p3 → CodeN (M'' + 1) p1 p2 p3 :=
                fun h' => codeN_mono (Nat.le_succ M'') h'
              rcases hOB AO CO hO_eq with ⟨hCO_lt, hCO_ch⟩
              rcases hbo with rfl | hbo
              · rcases hco with heq | hco
                · have hsz := congrArg sz heq; simp at hsz hCO_lt; omega
                · exact False.elim (no_selfL_pair_le ih (hmono hco))
              · rcases hco with heq | hco
                · rcases hCO_ch _ _ heq with ⟨hkB, hjB⟩
                  exact False.elim (no_small_code_on_dblR ih (hmono hbo) hkB hjB)
                · rcases ih.dbl_raw (hmono hbo) (hmono hco) with ⟨AR, hAR⟩
                  injection hAR with _ hBy
                  injection hBy with hBj hy_eq
                  subst hBj
                  have hsz := congrArg sz hy_eq; simp at hsz hyB; omega
          · rcases ih.dbl_raw hbc hcc with ⟨AO, hAO⟩
            rcases hOB AO (p k (p k (p B (p B y)))) hAO with ⟨hlt, _⟩
            simp at hlt; omega
      subst hCq_eq
      subst hq_eq
      have hqO : sz O < sz (p Aq (p (p B (p B y)) (p (p B (p B y)) O))) := by simp; omega
      have hqB : sz B < sz (p Aq (p (p B (p B y)) (p (p B (p B y)) O))) := by simp; omega
      have hAz_B : BoundR Az (p Aq (p (p B (p B y)) (p (p B (p B y)) O))) :=
        boundR_of_step ih hAz_step hqO
      have hA_B2 : BoundR A (p Aq (p (p B (p B y)) (p (p B (p B y)) O))) :=
        boundR_mono hAB (by omega)
      rcases hz with rfl | hz
      · rcases hAB w (p Az (p (p Aq (p (p B (p B y)) (p (p B (p B y)) O)))
          (p (p Aq (p (p B (p B y)) (p (p B (p B y)) O))) O))) rfl with ⟨hlt, _⟩
        simp at hlt; omega
      · rcases codeN_unfold hz with ⟨w', s, hz', hb_z, hc_z⟩
        rcases hb_z with rfl | hb_z
        · rcases hc_z with heq | hc_z
          · injection heq with hAq_eq _
            subst hAq_eq
            rcases hAB Aq (p (p B (p B y)) (p (p B (p B y)) O)) rfl with ⟨hlt, _⟩
            simp at hlt; omega
          · exact no_selfL_pair_le ih hc_z
        · rcases hc_z with heq | hc_z
          · injection heq with hAq_eq _
            subst hAq_eq
            rcases hAB Aq (p (p B (p B y)) (p (p B (p B y)) O)) rfl with ⟨hlt, _⟩
            simp at hlt; omega
          · exact ih.no_hh_dblR hz' hb_z hc_z hAz_B hA_B2 hqO

    -- Step 7: zeus (M' + 1)
    have h_zeus : ∀ {x v b c w o},
        CodeN (M' + 1) x v b → CodeN (M' + 1) x b c → CodeN (M' + 1) w v o →
        sz o ≤ sz (p b (p b x)) → o = b := by
      intro x v b c w o h1 h2 h3 hsz
      rcases h_dbl_raw h1 h2 with ⟨A, hv_eq⟩
      subst hv_eq
      rcases codeN_unfold h1 with ⟨z1, _, hz1, _, _⟩
      rcases codeN_unfold h3 with ⟨z3, t, hz3, hb3, hc3⟩
      rcases hb3 with rfl | hb3
      · rcases hc3 with heq | hc3
        · injection heq with ho_eq _; exact ho_eq.symm
        · exact False.elim (no_selfL_pair_le ih hc3)
      · rcases hc3 with heq | hc3
        · injection heq with ho_eq _; exact ho_eq.symm
        · rcases ih.dbl_raw hb3 hc3 with ⟨A', hw_eq⟩
          subst hw_eq
          have hsb := ih.sz_bound hc3
          have ht_gt_P : sz (p b (p b x)) < sz t := by omega
          have ht_gt_o : sz o < sz t := by omega
          have ht_gt_x : sz x < sz t := by simp at ht_gt_P; omega
          have hA_t : BoundR A t := boundR_of_step ih hz1 ht_gt_x
          have hA_P : BoundR A (p b (p b x)) := boundR_of_step ih hz1 (by simp; omega)
          cases M' with
          | zero => exact False.elim hb3
          | succ M'' =>
            rcases codeN_unfold hb3 with ⟨u', _, hu', _, _⟩
            have hu'_M : StepN (M'' + 1) u' o A' := stepN_mono (Nat.le_succ M'') hu'
            have hA'_t : BoundR A' t := boundR_of_step ih hu'_M ht_gt_o
            rcases hz3 with rfl | hz3
            · rcases hA_t z3 (p A' (p t (p t o))) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · rcases codeN_unfold hz3 with ⟨w3, q, hz4, hb4, hc4⟩
              have hmono : ∀ {p1 p2 p3}, CodeN M'' p1 p2 p3 → CodeN (M'' + 1) p1 p2 p3 :=
                fun h' => codeN_mono (Nat.le_succ M'') h'
              have hAt_bad : A = t → False := by
                intro hAt
                subst hAt
                rcases hc3 with ⟨_, At, s2, Ct, hA_eq, _, hbt, hct⟩
                rcases hA_P At Ct hA_eq with ⟨hCt_lt, hCt_ch⟩
                rcases hbt with rfl | hbt
                · rcases hct with heq | hct
                  · have h1 := congrArg sz heq; simp at h1 hCt_lt; omega
                  · exact no_selfL_pair_le ih (hmono hct)
                · rcases hct with heq | hct
                  · rcases hCt_ch _ _ heq with ⟨hP_lt, _⟩
                    omega
                  · rcases ih.dbl_raw (hmono hbt) (hmono hct) with ⟨Ao, hAo⟩
                    have h1 := congrArg sz hAo; simp at h1 hsz; omega
              rcases hb4 with rfl | hb4
              · rcases hc4 with heq | hc4
                · injection heq with hAt _
                  exact False.elim (hAt_bad hAt.symm)
                · exact False.elim (no_selfL_pair_le ih (hmono hc4))
              · rcases hc4 with heq | hc4
                · injection heq with hAt _
                  exact False.elim (hAt_bad hAt.symm)
                · exact False.elim (ih.no_hh_dblR
                    (stepN_mono (Nat.le_succ M'') hz4)
                    (hmono hb4)
                    (hmono hc4)
                    hA'_t hA_t ht_gt_o)

    exact ⟨h_sz_bound, h_no_selfR, h_no_sym, h_dbl_raw, h_step_R_props, h_no_hh_dblR, h_zeus⟩

-- Unstratified Code and Step
def Code (a b o : T) : Prop := ∃ n, CodeN n a b o
def Step (a b o : T) : Prop := o = p a b ∨ Code a b o

theorem code_to_step {a b o : T} (h : Code a b o) : Step a b o := Or.inr h
theorem raw_step (a b : T) : Step a b (p a b) := Or.inl rfl

theorem code_law {x y z a b c : T}
    (hz : Step z y a) (hb : Step x y b) (hc : Step x b c) :
    Code y (p a c) x := by
  have toN : ∀ {u v w}, Step u v w → ∃ n, StepN n u v w := by
    intro u v w hs
    rcases hs with rfl | ⟨n, hn⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨n, Or.inr hn⟩
  rcases toN hz with ⟨n1, h1⟩
  rcases toN hb with ⟨n2, h2⟩
  rcases toN hc with ⟨n3, h3⟩
  let m := max n1 (max n2 n3)
  exact ⟨m + 1, z, a, b, c, rfl,
    stepN_mono (Nat.le_max_left _ _) h1,
    stepN_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h2,
    stepN_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h3⟩

theorem sz_bound {y d x : T} (h : Code y d x) : sz x < max (sz y) (sz d) := by
  rcases h with ⟨n, hn⟩
  exact (inv_all n).sz_bound hn

theorem no_selfR {u v : T} (h : Code u v v) : False := by
  rcases h with ⟨n, hn⟩
  exact (inv_all n).no_selfR hn

theorem no_sym {u v o1 o2 : T} (h1 : Code u v o1) (h2 : Code v u o2) : False := by
  rcases h1 with ⟨n1, h1⟩; rcases h2 with ⟨n2, h2⟩
  let m := max n1 n2
  exact (inv_all m).no_sym (codeN_mono (Nat.le_max_left _ _) h1) (codeN_mono (Nat.le_max_right _ _) h2)

theorem no_diag {u o : T} (h : Code u u o) : False := no_sym h h

theorem dbl_raw {x v b c : T} (h1 : Code x v b) (h2 : Code x b c) :
    ∃ A, v = p A (p b (p b x)) := by
  rcases h1 with ⟨n1, h1⟩; rcases h2 with ⟨n2, h2⟩
  let m := max n1 n2
  exact (inv_all m).dbl_raw (codeN_mono (Nat.le_max_left _ _) h1) (codeN_mono (Nat.le_max_right _ _) h2)

theorem step_R_props {z y La Ra : T} (h : Step z y (p La Ra)) :
    sz Ra ≤ 2 * sz y ∧ (∀ k m, Ra = p k m → sz k < sz y ∧ sz m < sz y) := by
  rcases h with heq | ⟨n, hn⟩
  · exact (inv_all 0).step_R_props (Or.inl heq)
  · exact (inv_all n).step_R_props (Or.inr hn)

theorem boundR_step {z y t B : T} (h : Step z y t) (hyB : sz y < sz B) : BoundR t B := by
  intro La Ra heq; subst heq
  rcases step_R_props h with ⟨h1, h2⟩
  refine ⟨by omega, ?_⟩
  intro k m hkm
  rcases h2 k m hkm with ⟨hk, hm⟩
  exact ⟨by omega, by omega⟩

theorem no_hh_dblR {w z A B y O q : T}
    (hz : Step w z A) (hb : Code O z q) (hc : Code O q (p B (p B y)))
    (hAB : BoundR A B) (hOB : BoundR O B) (hyB : sz y < sz B) : False := by
  rcases hb with ⟨n2, h2⟩; rcases hc with ⟨n3, h3⟩
  rcases hz with rfl | ⟨n1, h1⟩
  · let m := max n2 n3
    exact (inv_all m).no_hh_dblR (Or.inl rfl)
      (codeN_mono (Nat.le_max_left _ _) h2)
      (codeN_mono (Nat.le_max_right _ _) h3) hAB hOB hyB
  · let m := max n1 (max n2 n3)
    exact (inv_all m).no_hh_dblR
      (Or.inr (codeN_mono (Nat.le_max_left _ _) h1))
      (codeN_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h2)
      (codeN_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h3)
      hAB hOB hyB

theorem zeus {x v b c w o : T}
    (h1 : Code x v b) (h2 : Code x b c) (h3 : Code w v o)
    (hsz : sz o ≤ sz (p b (p b x))) : o = b := by
  rcases h1 with ⟨n1, h1⟩; rcases h2 with ⟨n2, h2⟩; rcases h3 with ⟨n3, h3⟩
  let m := max n1 (max n2 n3)
  exact (inv_all m).zeus
    (codeN_mono (Nat.le_max_left _ _) h1)
    (codeN_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h2)
    (codeN_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h3)
    hsz

theorem code_inv {y d x : T} (h : Code y d x) :
    ∃ z a b c, d = p a c ∧ Step z y a ∧ Step x y b ∧ Step x b c := by
  rcases h with ⟨n, hn⟩
  cases n with
  | zero => exact False.elim hn
  | succ n' =>
    rcases hn with ⟨z, a, b, c, hd, hz, hb, hc⟩
    exact ⟨z, a, b, c, hd,
      hz.elim Or.inl (fun h' => Or.inr ⟨n', h'⟩),
      hb.elim Or.inl (fun h' => Or.inr ⟨n', h'⟩),
      hc.elim Or.inl (fun h' => Or.inr ⟨n', h'⟩)⟩

theorem code_unfold {y a c x : T} (h : Code y (p a c) x) :
    ∃ z b, Step z y a ∧ Step x y b ∧ Step x b c := by
  rcases code_inv h with ⟨z, a', b, c', hd, hz, hb, hc⟩
  injection hd with ha hce
  subst ha; subst hce
  exact ⟨z, b, hz, hb, hc⟩

theorem no_selfL_pair {a b c : T} (h : Code a (p a b) c) : False := by
  rcases h with ⟨n, hn⟩
  exact no_selfL_pair_le (inv_all n) hn

theorem no_row_2cyc {t c s : T} (h1 : Code t c s) (h2 : Code t s c) : False := by
  rcases dbl_raw h1 h2 with ⟨A, hA⟩
  have hsb := sz_bound h2
  have hsz := congrArg sz hA; simp at hsz hsb; omega

theorem no_code_on_dbl {x b m : T} (h : Code x (p b (p b x)) m) : False := by
  rcases code_unfold h with ⟨_, b1, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with _ h2
      have hsz := congrArg sz h2; simp at hsz; omega
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with _ h2; subst h2; exact no_selfR hb
    · rcases dbl_raw hb hc with ⟨Ax, hAx⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAx; simp at hsz hsb; omega

theorem super_zeus {x v b c w o : T}
    (h1 : Code x v b) (h2 : Code x b c) (h3 : Step w v o)
    (hoB : BoundR o b) (hxb : sz x < sz b) : o = b := by
  rcases dbl_raw h1 h2 with ⟨A, hv_eq⟩
  subst hv_eq
  rcases code_unfold h1 with ⟨z1, _, hz1, _, _⟩
  have hAB : BoundR A b := boundR_step hz1 hxb
  rcases h3 with rfl | h3
  · rcases hoB w (p A (p b (p b x))) rfl with ⟨hlt, _⟩
    simp at hlt; omega
  · by_cases hle : sz o ≤ sz (p b (p b x))
    · exact zeus h1 h2 h3 hle
    · rcases code_unfold h3 with ⟨z3, t, hz3, hb3, hc3⟩
      rcases hb3 with rfl | hb3
      · rcases hc3 with heq | hc3
        · have hsz := congrArg sz heq; simp at hsz hle; omega
        · exact False.elim (no_selfL_pair hc3)
      · rcases hc3 with heq | hc3
        · have hsz := congrArg sz heq; simp at hsz hle; omega
        · exact False.elim (no_hh_dblR hz3 hb3 hc3 hAB hoB hxb)

theorem grow_code_shape {u Ay Cy O : T}
    (h : Code u (p Ay Cy) O) (hge : sz (p Ay Cy) ≤ sz O) :
    Code O u Ay ∧ Code O Ay Cy := by
  rcases code_unfold h with ⟨w, s, hz, hb, hc⟩
  rcases hc with heq | hc
  · have hsz := congrArg sz heq; simp at hsz hge; omega
  · rcases hb with rfl | hb
    · exact False.elim (no_selfL_pair hc)
    · rcases dbl_raw hb hc with ⟨Au, hAu⟩
      rcases hz with heq | hz
      · have h1 := congrArg sz heq; have h2 := congrArg sz hAu; simp at h1 h2 hge; omega
      · have hAy : Ay = s := zeus hb hc hz (by simp at hge ⊢; omega)
        subst hAy
        exact ⟨hb, hc⟩

theorem xxy_inj {x1 x2 y b1 b2 c : T}
    (hb1 : Step x1 y b1) (hc1 : Step x1 b1 c)
    (hb2 : Step x2 y b2) (hc2 : Step x2 b2 c) : x1 = x2 := by
  have hr_hh : ∀ {u1 u2 t1 t2},
      Code u1 y t1 → c = p u1 t1 → Code u2 y t2 → Code u2 t2 c → False := by
    intro u1 u2 t1 t2 h1 hc_eq h2 h3
    subst hc_eq
    rcases dbl_raw h2 h3 with ⟨Ay, hAy⟩
    have hsb3 := sz_bound h3
    simp at hsb3
    have ht1_le : sz t1 ≤ sz (p t2 (p t2 u2)) := by simp; omega
    have ht_eq : t1 = t2 := zeus h2 h3 h1 ht1_le
    subst ht_eq
    have hu2_gt : sz (p u1 t1) < sz u2 := by simp; omega
    subst hAy
    rcases code_unfold h1 with ⟨_, q, _, hbq, hcq⟩
    rcases hbq with rfl | hbq
    · rcases hcq with heq2 | hcq
      · injection heq2 with _ hr
        injection hr with _ hu_eq
        subst hu_eq; simp at hu2_gt; omega
      · exact no_selfL_pair hcq
    · rcases hcq with heq2 | hcq
      · injection heq2 with _ hq_eq
        subst hq_eq
        have hsbq := sz_bound hbq
        simp at hsbq hu2_gt; omega
      · rcases dbl_raw hbq hcq with ⟨Au, hAu⟩
        have hsbq := sz_bound hcq
        have hsz := congrArg sz hAu
        simp at hsz hsbq hu2_gt; omega
  rcases hb1 with rfl | hb1
  · rcases hc1 with rfl | hc1
    · rcases hb2 with rfl | hb2
      · rcases hc2 with heq | hc2
        · injection heq
        · exact False.elim (no_selfL_pair hc2)
      · rcases hc2 with heq | hc2
        · injection heq
        · rcases dbl_raw hb2 hc2 with ⟨Ay, hAy⟩
          have hsb := sz_bound hc2
          have hsz := congrArg sz hAy; simp at hsz hsb; omega
    · exact False.elim (no_selfL_pair hc1)
  · rcases hc1 with rfl | hc1
    · rcases hb2 with rfl | hb2
      · rcases hc2 with heq | hc2
        · injection heq
        · exact False.elim (no_selfL_pair hc2)
      · rcases hc2 with heq | hc2
        · injection heq
        · exact False.elim (hr_hh hb1 rfl hb2 hc2)
    · rcases hb2 with rfl | hb2
      · rcases hc2 with heq | hc2
        · rcases dbl_raw hb1 hc1 with ⟨Ay, hAy⟩
          have hsb := sz_bound hc1
          have h1 := congrArg sz hAy; have h2 := congrArg sz heq; simp at h1 h2 hsb; omega
        · exact False.elim (no_selfL_pair hc2)
      · rcases hc2 with heq | hc2
        · exact False.elim (hr_hh hb2 heq hb1 hc1)
        · rcases dbl_raw hb1 hc1 with ⟨A1, hA1⟩
          rcases dbl_raw hb2 hc2 with ⟨A2, hA2⟩
          have h := hA1.symm.trans hA2
          injection h with _ hR
          injection hR with _ hr2
          injection hr2

theorem code_unique {y d x1 x2 : T} (h1 : Code y d x1) (h2 : Code y d x2) : x1 = x2 := by
  rcases code_inv h1 with ⟨_, a1, b1, c1, hd1, _, hb1, hc1⟩
  rcases code_inv h2 with ⟨_, a2, b2, c2, hd2, _, hb2, hc2⟩
  have h := hd1.symm.trans hd2
  injection h with _ hc_eq
  subst hc_eq
  exact xxy_inj hb1 hc1 hb2 hc2

-- Helper: Code a q a always forces R(q) = p a (p a a), since Code a a _ is impossible
theorem code_self_out_R {a q : T} (h : Code a q a) : ∃ Aq, q = p Aq (p a (p a a)) := by
  rcases code_inv h with ⟨_, Aq, t, Cq, rfl, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with rfl | hc
    · exact ⟨Aq, rfl⟩
    · exact False.elim (no_selfL_pair hc)
  · exact False.elim (no_diag hb)

-- Helper: Code w (p A s) s with sz A < sz s is impossible
theorem no_code_smallL_selfR {w A s : T} (h : Code w (p A s) s) (hAs : sz A < sz s) : False := by
  rcases code_unfold h with ⟨w0, k0, hz, hb, hc⟩
  rcases hc with heq | hc
  · have hsz := congrArg sz heq; simp at hsz; omega
  · rcases hb with rfl | hb
    · exact no_selfL_pair hc
    · rcases code_self_out_R hc with ⟨Ak, hAk⟩
      rcases dbl_raw hb hc with ⟨Aw, hAw⟩
      rcases hz with heq | hz
      · have h1 := congrArg sz heq; have h2 := congrArg sz hAw
        have h3 := congrArg sz hAk; simp at h1 h2 h3; omega
      · have hA_eq : A = k0 := zeus hb hc hz (by simp; omega)
        subst hA_eq
        have h3 := congrArg sz hAk; simp at h3; omega

-- Helper: Code u (p B (p B y)) v with sz u < sz B and sz v < sz B is impossible
theorem no_small_on_dblR {u B y v : T} (h : Code u (p B (p B y)) v)
    (hu : sz u < sz B) (hv : sz v < sz B) : False := by
  rcases code_unfold h with ⟨_, q, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with h1 _; subst h1; omega
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with h1 _; subst h1; omega
    · rcases dbl_raw hb hc with ⟨Au, hAu⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAu; simp at hsz hsb; omega

-- Helper: Code x (p A (p u v)) y with sz x < sz u and sz y < sz u is impossible
theorem no_small_on_pair {x A u v y : T} (h : Code x (p A (p u v)) y)
    (hx : sz x < sz u) (hy : sz y < sz u) : False := by
  rcases code_unfold h with ⟨_, q, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with h1 _; subst h1; omega
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with h1 _; subst h1; omega
    · rcases dbl_raw hb hc with ⟨Ax, hAx⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAx; simp at hsz hsb; omega

-- Helper: Code (p A (p o t)) is impossible on first arg t
theorem no_code_right_self_un {t A o s : T} (h : Code t (p A (p o t)) s) : False := by
  rcases code_unfold h with ⟨_, q, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with _ h2
      have hsz := congrArg sz h2; simp at hsz; omega
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with _ h2; subst h2; exact no_selfR hb
    · rcases dbl_raw hb hc with ⟨At, hAt⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAt; simp at hsz hsb; omega

-- Helper: Symmetric double-hit swap is impossible (10 lines!)
theorem no_dbl_swap {m1 r1 t1 j1 k1 t2 w1 w2 : T}
    (h1 : Code m1 r1 t1) (h2 : Code m1 t1 j1)
    (h3 : Code j1 k1 t2) (h4 : Code j1 t2 m1)
    (hs1 : Step w1 r1 k1) (hs2 : Step w2 k1 r1) : False := by
  have aux : ∀ {m r t j k s u1},
      Code m r t → Code m t j → Code j k s → Code j s m →
      Step u1 r k → sz r ≤ sz k → False := by
    intro m r t j k s u1 h1 h2 h3 h4 hs hle
    rcases dbl_raw h1 h2 with ⟨Ar, hr_eq⟩
    rcases dbl_raw h3 h4 with ⟨Ak, hk_eq⟩
    subst hr_eq; subst hk_eq
    rcases code_unfold h1 with ⟨wm, _, hAr_step, _, _⟩
    rcases hs with heq | hs
    · injection heq with _ hRk
      injection hRk with _ hR2
      injection hR2 with _ hm_eq
      have hsb := sz_bound h2
      have hsz := congrArg sz hm_eq; simp at hsz hsb; omega
    · rcases grow_code_shape hs hle with ⟨_, hk_Ar⟩
      rcases code_inv hk_Ar with ⟨_, A3, q, C3, hAr_eq, _, hbq, hcq⟩
      rcases hbq with rfl | hbq
      · rcases hcq with heq | hcq
        · have h1' := congrArg sz heq; have h2' := congrArg sz hAr_eq
          simp at h1' h2' hle; omega
        · exact no_selfL_pair hcq
      · rcases hcq with rfl | hcq
        · rcases step_R_props (hAr_eq ▸ hAr_step) with ⟨_, hch⟩
          rcases hch (p t (p t m)) q rfl with ⟨hlt, _⟩
          simp at hlt; omega
        · rcases dbl_raw hbq hcq with ⟨Ak2, hAk2⟩
          injection hAk2 with _ hR_eq
          injection hR_eq with _ hR2
          injection hR2 with _ hRj
          have hsb := sz_bound h2
          have hsz := congrArg sz hRj; simp at hsz hsb; omega
  by_cases hle : sz r1 ≤ sz k1
  · exact aux h1 h2 h3 h4 hs1 hle
  · exact aux h3 h4 h1 h2 hs2 (by omega)

-- Helper: Symmetric pair-code Code r (p k j) m ∧ Code k (p r m) j is impossible
theorem no_sym_pair_code {r k j m : T}
    (h1 : Code r (p k j) m) (h2 : Code k (p r m) j) : False := by
  have aux : ∀ {r1 k1 j1 m1},
      Code r1 (p k1 j1) m1 → Code k1 (p r1 m1) j1 → sz j1 ≤ sz m1 → False := by
    intro r1 k1 j1 m1 ha hb hjm
    rcases code_unfold ha with ⟨w1, t1, hz1, hb1, hc1⟩
    rcases code_unfold hb with ⟨w2, t2, hz2, hb2, hc2⟩
    by_cases hgrow : sz (p k1 j1) ≤ sz m1
    · rcases grow_code_shape ha hgrow with ⟨_, hm_kj⟩
      rcases code_inv hm_kj with ⟨_, Ak, q, Ck, hk_eq, _, hbk, hck⟩
      rcases hb2 with rfl | hb2
      · rcases hc2 with rfl | hc2
        · rcases hbk with rfl | hbk
          · rcases hck with heq | hck
            · have hsz := congrArg sz heq; have hszk := congrArg sz hk_eq; simp at hsz hszk; omega
            · exact no_selfL_pair hck
          · exact no_selfL_pair hbk
        · exact no_selfL_pair hc2
      · rcases hc2 with rfl | hc2
        · rcases hbk with rfl | hbk
          · rcases hck with heq | hck
            · have hsz := congrArg sz heq; have hszk := congrArg sz hk_eq
              simp at hsz hszk hgrow; omega
            · exact no_selfL_pair hck
          · exact no_selfL_pair hbk
        · rcases dbl_raw hb2 hc2 with ⟨Ak2, hAk2⟩
          have hsb := sz_bound hc2
          have hsz := congrArg sz hAk2; simp at hsz hsb hgrow; omega
    · rcases hb2 with rfl | hb2
      · rcases hc2 with rfl | hc2
        · simp at hgrow; omega
        · exact no_selfL_pair hc2
      · rcases hc2 with rfl | hc2
        · rcases hc1 with heq | hc1
          · have hsz := congrArg sz heq; simp at hsz; omega
          · rcases hb1 with rfl | hb1
            · exact no_selfL_pair hc1
            · rcases code_inv hc1 with ⟨_, At1, q1, Ct1, ht1_eq, _, hbt1, hct1⟩
              have hCt1 : Ct1 = p j1 (p j1 (p j1 t2)) := by
                rcases hbt1 with rfl | hbt1
                · rcases hct1 with rfl | hct1
                  · rfl
                  · exact False.elim (no_selfL_pair hct1)
                · exact False.elim (no_selfL_pair hbt1)
              subst hCt1; subst ht1_eq
              have hm_lt_t1 : sz (p j1 t2) < sz (p At1 (p j1 (p j1 (p j1 t2)))) := by simp; omega
              have hk1_B : BoundR k1 (p At1 (p j1 (p j1 (p j1 t2)))) := by
                intro Lak Rak hk_eq
                subst hk_eq
                rcases code_unfold hb2 with ⟨_, qk, _, hbk, hck⟩
                rcases hbk with rfl | hbk
                · rcases hck with rfl | hck
                  · refine ⟨by simp; omega, ?_⟩
                    intro u v huv; injection huv with hu hv; subst hu; subst hv; simp; omega
                  · exact False.elim (no_selfL_pair hck)
                · rcases hck with rfl | hck
                  · have hsb := sz_bound hbk
                    refine ⟨by simp at hsb ⊢; omega, ?_⟩
                    intro u v huv; injection huv with hu hv; subst hu; subst hv; simp at hsb ⊢; omega
                  · rcases dbl_raw hbk hck with ⟨Aj, hAj⟩
                    have hsb := sz_bound hck
                    have hsz := congrArg sz hAj; simp at hsz hsb
                    refine ⟨by simp; omega, ?_⟩
                    intro u v huv; subst huv; simp at hsb ⊢; omega
              have hk1_eq : k1 = p At1 (p j1 (p j1 (p j1 t2))) :=
                super_zeus hb1 hc1 hz1 hk1_B hm_lt_t1
              subst hk1_eq
              rcases code_unfold hb2 with ⟨_, qk, _, hbk, hck⟩
              rcases hbk with rfl | hbk
              · rcases hck with heq | hck
                · injection heq with _ h2'
                  have hsz := congrArg sz h2'; simp at hsz; omega
                · exact no_selfL_pair hck
              · rcases hck with heq | hck
                · injection heq with _ h2'
                  have hsb := sz_bound hbk; have hsz := congrArg sz h2'; simp at hsb hsz; omega
                · rcases dbl_raw hbk hck with ⟨Aj, hAj⟩
                  have hsb := sz_bound hck; have hsz := congrArg sz hAj; simp at hsz hsb; omega
        · rcases hc1 with heq | hc1
          · have hsz2 := congrArg sz heq; simp at hsz2; omega
          · rcases hb1 with rfl | hb1
            · exact no_selfL_pair hc1
            · exact no_dbl_swap hb1 hc1 hb2 hc2 hz1 hz2
  by_cases hle : sz j ≤ sz m
  · exact aux h1 h2 hle
  · exact aux h2 h1 (by omega)

-- Helper: Sq2 2-cycle Code Cy (p Aa Ca) r ∧ Code Ca (p Ay Cy) k is impossible!
theorem no_sq2_2cyc {Cy Aa Ca r Ay k : T}
    (h1 : Code Cy (p Aa Ca) r) (h2 : Code Ca (p Ay Cy) k) : False := by
  have rr_aux : ∀ {c1 a1 r1 a2 k1},
      Code c1 (p a1 (p r1 (p r1 c1))) r1 → Code (p r1 (p r1 c1)) (p a2 c1) k1 → False := by
    intro c1 a1 r1 a2 k1 _ h2'
    rcases code_unfold h2' with ⟨_, j, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · have hsz := congrArg sz heq; simp at hsz; omega
      · exact no_selfL_pair hc
    · rcases hc with rfl | hc
      · rcases code_unfold hb with ⟨w, q, hwk, hbq, hcq⟩
        rcases hbq with rfl | hbq
        · rcases hcq with heq | hcq
          · injection heq with hjr hc_eq
            subst hjr
            have hsz := congrArg sz hc_eq
            injection hc_eq with h1' _
            subst h1'
            rcases hwk with heq2 | hwk
            · have := congrArg sz heq2; simp at this; omega
            · exact no_selfR hwk
          · exact no_selfL_pair hcq
        · rcases hcq with heq | hcq
          · injection heq with _ hc_eq; subst hc_eq
            have hsb := sz_bound hbq; simp at hsb; omega
          · rcases dbl_raw hbq hcq with ⟨Ak, hAk⟩
            have hsb := sz_bound hcq; have hsz := congrArg sz hAk; simp at hsz hsb; omega
      · rcases dbl_raw hb hc with ⟨Ab, hAb⟩
        injection hAb with _ hR
        injection hR with hjr hc_eq
        subst hjr; subst hc_eq
        have hsb := sz_bound hc; simp at hsb; omega
  have hh_aux : ∀ {c1 ca r1 a2 k1 m},
      Code r1 c1 m → Code r1 m ca → Code ca (p a2 c1) k1 → False := by
    intro c1 ca r1 a2 k1 m hm1 hm2 h2'
    rcases dbl_raw hm1 hm2 with ⟨Ac1, hc1_eq⟩
    have hsb := sz_bound hm2
    rcases code_unfold h2' with ⟨_, j, _, hb, hc⟩
    rcases hb with rfl | hb
    · rcases hc with heq | hc
      · have h := hc1_eq.symm.trans heq
        injection h with _ hR
        injection hR with hkm hca
        subst hkm; subst hca; simp at hsb; omega
      · exact no_selfL_pair hc
    · rcases hc with heq | hc
      · have h := hc1_eq.symm.trans heq
        injection h with hAk hj_eq
        rw [hAk] at hc1_eq
        subst hj_eq
        have hsb_k := sz_bound hb
        have hca_lt : sz ca < sz (p m (p m r1)) := by simp at hsb ⊢; omega
        have hk_gt : sz (p m (p m r1)) < sz k1 := by omega
        rcases code_unfold (hc1_eq ▸ hm1) with ⟨_, _, hkr_step, _, _⟩
        rcases code_inv hb with ⟨_, A1, u, C1, hca_eq, _, hbu, hcu⟩
        rcases hcu with heq2 | hcu
        · have h1' := congrArg sz heq2; have h2'' := congrArg sz hca_eq
          simp at h1' h2'' hca_lt; omega
        · rcases hbu with rfl | hbu
          · exact no_selfL_pair hcu
          · rcases dbl_raw hbu hcu with ⟨Ak2, hAk2⟩
            rcases step_R_props (hAk2 ▸ hkr_step) with ⟨_, hch⟩
            rcases hch u (p u (p m (p m r1))) rfl with ⟨_, hlt⟩
            simp at hlt; omega
      · rcases dbl_raw hb hc with ⟨Aca, hAca⟩
        have hsb2 := sz_bound hc
        have hsz1 := congrArg sz hAca; have hsz2 := congrArg sz hc1_eq
        simp at hsz1 hsz2 hsb hsb2; omega
  rcases code_unfold h1 with ⟨_, m, _, hb1, hc1⟩
  rcases hb1 with rfl | hb1
  · rcases hc1 with rfl | hc1
    · exact rr_aux h1 h2
    · exact no_selfL_pair hc1
  · rcases hc1 with rfl | hc1
    · -- HR on h1: Ca = p r m, hb1 : Code r Cy m
      rcases code_unfold h2 with ⟨_, j, _, hb2, hc2⟩
      rcases hb2 with rfl | hb2
      · rcases hc2 with rfl | hc2
        · exact rr_aux h2 h1
        · exact no_selfL_pair hc2
      · rcases hc2 with rfl | hc2
        · -- HR on both: Cy = p k j, Ca = p r m, hb1 : Code r (p k j) m, hb2 : Code k (p r m) j
          exact no_sym_pair_code hb1 hb2
        · -- HR on h1, HH on h2: hb2 : Code k (p r m) j, hc2 : Code k j Cy
          rcases dbl_raw hb2 hc2 with ⟨Aca, hAca⟩
          injection hAca with _ hm_eq
          subst hm_eq
          rcases step_R_props (Or.inr hb1) with ⟨_, hch⟩
          rcases hch j k rfl with ⟨hj_lt, hk_lt⟩
          have hsb := sz_bound hc2
          omega
    · exact hh_aux hb1 hc1 h2

-- Helper: Case 1b-raw of no_d_hit_RR: Code x (p z y) y ∧ Step u (p z y) x is impossible
theorem no_d_hit_RR_1b_raw {x y z u : T}
    (h2 : Code x (p z y) y) (h1 : Step u (p z y) x) : False := by
  rcases code_unfold h2 with ⟨w, q, hwxz, hbq, hcq⟩
  rcases hcq with heq | hcq
  · have hsz := congrArg sz heq; simp at hsz; omega
  · rcases hbq with rfl | hbq
    · exact no_selfL_pair hcq
    · rcases code_self_out_R hcq with ⟨Aq, hAq⟩
      rcases dbl_raw hbq hcq with ⟨Ax, hx_eq⟩
      -- h1 cannot be raw: x = p u (p z y) gives p z y = p q (p q y) -> y = p q y!
      rcases h1 with heq1 | h1
      · have h := heq1.symm.trans hx_eq
        injection h with _ hR
        injection hR with _ hy_eq
        have hsz := congrArg sz hy_eq; simp at hsz; omega
      · -- h1 : Code u (p z y) x! Unfold h1:
        rcases code_unfold h1 with ⟨w1, s, hw1uz, hbs, hcs⟩
        have hy_lt_x : sz y < sz x := by
          have hsz := congrArg sz hx_eq; simp at hsz; omega
        rcases hcs with heq2 | hcs
        · have hsz := congrArg sz heq2; simp at hsz; omega
        · rcases hbs with rfl | hbs
          · exact no_selfL_pair hcs
          · -- Double hit: hbs : Code x u s, hcs : Code x s y!
            -- Also hbq : Code y x q, hcq : Code y q y!
            -- Check if sz x < sz s:
            by_cases hxs : sz x < sz s
            · -- super_zeus on (hbs, hcs, hw1uz : Step w1 u z)!
              have hz_B : BoundR z s := boundR_step hwxz hxs
              have hz_eq : z = s := super_zeus hbs hcs hw1uz hz_B hxs
              subst hz_eq
              -- Now hwxz : Step w x z, hcs : Code x z y!
              -- Check Code x z y: R(z) cannot violate step_R_props on hwxz, wait:
              -- sz z > sz x! Check R(z) from hcs : Code x z y!
              rcases code_inv hcs with ⟨_, Az, m, Cz, hz_def, _, hbm, hcm⟩
              rcases hbm with rfl | hbm
              · rcases hcm with rfl | hcm
                · rcases step_R_props (hz_def ▸ hwxz) with ⟨_, hch⟩
                  rcases hch y (p y x) rfl with ⟨_, hlt⟩
                  simp at hlt; omega
                · exact no_selfL_pair hcm
              · rcases hcm with rfl | hcm
                · -- HR: hbm : Code y x m, Cz = p y m -> m = q by code_unique!
                  have hmq : m = q := code_unique hbm hbq
                  rw [hmq] at hz_def
                  rcases hwxz with heq3 | hwxz
                  · have h := heq3.symm.trans hz_def
                    injection h with _ hR
                    have h2' := hR.symm.trans hx_eq
                    injection h2' with _ hR2
                    have hsz := congrArg sz hR2; simp at hsz; omega
                  · rcases grow_code_shape (hx_eq ▸ hwxz) (by have h1 := congrArg sz hx_eq; simp at h1 ⊢; omega) with ⟨_, hz_Ax⟩
                    rcases code_unfold (hx_eq ▸ hbq) with ⟨_, _, hAx_step, _, _⟩
                    rcases code_inv hz_Ax with ⟨_, A2, j, C2, hAx_def, _, hbj, hcj⟩
                    have hC2_lt : sz C2 < sz (p q (p q y)) := by
                      rcases step_R_props (hAx_def ▸ hAx_step) with ⟨hle, _⟩
                      have hq_sz := congrArg sz hAq; simp at hq_sz ⊢; omega
                    rcases hcj with heq4 | hcj
                    · have hsz := congrArg sz heq4; simp at hsz hC2_lt; omega
                    · rcases hbj with rfl | hbj
                      · exact no_selfL_pair hcj
                      · rcases dbl_raw hbj hcj with ⟨Az2, hAz2⟩
                        have h := hz_def.symm.trans hAz2
                        injection h with _ hR_eq
                        have hsz := congrArg sz hR_eq; simp at hsz; omega
                · -- HH: hbm : Code y x m, hcm : Code y m Cz -> m = q, Cz = y!
                  have hmq : m = q := code_unique hbm hbq
                  rw [hmq] at hcm
                  have hCy : Cz = y := code_unique hcm hcq
                  rw [hCy] at hz_def
                  rcases hwxz with heq3 | hwxz
                  · have h := heq3.symm.trans hz_def
                    injection h with _ hR; subst hR
                    have hsz := congrArg sz hx_eq; simp at hsz; omega
                  · rcases grow_code_shape (hx_eq ▸ hwxz) (by have h1 := congrArg sz hx_eq; simp at h1 ⊢; omega) with ⟨_, hz_Ax⟩
                    rcases code_unfold (hx_eq ▸ hbq) with ⟨_, _, hAx_step, _, _⟩
                    rcases code_inv hz_Ax with ⟨_, A2, j, C2, hAx_def, _, hbj, hcj⟩
                    have hC2_lt : sz C2 < sz (p q (p q y)) := by
                      rcases step_R_props (hAx_def ▸ hAx_step) with ⟨hle, _⟩
                      have hq_sz := congrArg sz hAq; simp at hq_sz ⊢; omega
                    rcases hcj with heq4 | hcj
                    · have hsz := congrArg sz heq4; simp at hsz hC2_lt; omega
                    · rcases hbj with rfl | hbj
                      · exact no_selfL_pair hcj
                      · rcases dbl_raw hbj hcj with ⟨Az2, hAz2⟩
                        have h := hz_def.symm.trans hAz2
                        injection h with _ hR_eq
                        have hsz := congrArg sz hR_eq; simp at hsz; omega
            · -- sz s ≤ sz x! Check R(s) from hcs : Code x s y!
              rcases code_inv hcs with ⟨_, As, m, Cs, hs_def, hAs_step, hbm, hcm⟩
              have hCs_cases : Cs = p y q ∨ Cs = y := by
                rcases hbm with rfl | hbm
                · rcases hcm with heq | hcm
                  · have h1' := congrArg sz heq; have h2' := congrArg sz hs_def
                    simp at h1' h2' hxs; omega
                  · exact False.elim (no_selfL_pair hcm)
                · rcases hcm with rfl | hcm
                  · have hmq : m = q := code_unique hbm hbq
                    subst hmq; exact Or.inl rfl
                  · have hmq : m = q := code_unique hbm hbq
                    subst hmq
                    have hCy : Cs = y := code_unique hcm hcq
                    subst hCy; exact Or.inr rfl
              -- Now check hw1uz : Step w1 u z (where R(u) = p s (p s x))
              rcases dbl_raw hbs hcs with ⟨Au, hu_eq⟩
              rcases hw1uz with rfl | hw1uz
              · -- z = p w1 u => R(z) = u = p Au (p s (p s x)), violates step_R_props on hwxz!
                rcases step_R_props hwxz with ⟨_, hch⟩
                rcases hch Au (p s (p s x)) hu_eq with ⟨_, hlt⟩
                simp at hlt; omega
              · -- hw1uz : Code w1 u z!
                by_cases hz_le : sz z ≤ sz (p s (p s x))
                · have hzs : z = s := zeus hbs hcs hw1uz hz_le
                  rw [hzs] at hwxz
                  -- Now hwxz : Step w x s with sz s ≤ sz x!
                  rcases hwxz with heq | hwxz
                  · have hsz := congrArg sz heq; simp at hsz hxs; omega
                  · -- hwxz : Code w x s!
                    -- Check sz s ≤ sz (p q (p q y)): if so, zeus gives s = q -> R(s) = p y (p y y) ≠ Cs!
                    by_cases hs_le : sz s ≤ sz (p q (p q y))
                    · have hsq : s = q := zeus hbq hcq hwxz hs_le
                      subst hsq
                      have h := hs_def.symm.trans hAq
                      injection h with _ hR_eq
                      rcases hCs_cases with rfl | rfl
                      · have hsz := congrArg sz hR_eq; have hq_sz := congrArg sz hAq; simp at hsz hq_sz; omega
                      · have hsz := congrArg sz hR_eq; simp at hsz; omega
                    · -- sz s > sz (p q (p q y)) AND sz s ≤ sz x!
                      -- Wait: hAs_step : Step ? x As! And sz As < sz s ≤ sz x!
                      -- Also check hwxz : Code w (p Ax (p q (p q y))) s!
                      -- Unfold hwxz: since sz s > sz (p q (p q y)), HH on (s, w -> j -> p q (p q y))!
                      -- Apply no_hh_dblR to hwxz!!
                      -- Need BoundR Ax q (from hbq: Step ? y Ax, sz y < sz q!) AND BoundR s q!
                      -- Check BoundR s q:
                      --   If Cs = y: sz y < sz q < 2*sz q, children < sz y < sz q => BoundR s q!
                      --   If Cs = p y q: sz q < sz q fails! Wait: check sz (p y q) vs sz (p q (p q y))!
                      --   If Cs = p y q, then sz As < sz s ≤ sz x! Wait: we can check hAs_step directly?
                      --   NO! Earlier we only needed `Code (p q (p q y)) Ru s` when `sz z > sz (p s (p s x))`!
                      --   Here we have `hwxz : Code w x s` with `sz s > sz (p q (p q y))` AND `hcs : Code x s y`!
                      --   WAIT A SECOND!! LOOK AT THOSE TWO TOGETHER:
                      --     `hwxz : Code w x s` AND `hcs : Code x s y`!
                      --   NO, `hwxz` has `w` first, `x` second; `hcs` has `x` first, `s` second!
                      --   Check `sz s` vs `sz x`: `sz s ≤ sz x`!
                      --   If `Cs = y`: `BoundR s q` holds -> `no_hh_dblR` kills `hwxz` in 2 lines!
                      --   If `Cs = p y q`: wait, can `Code w (p Ax (p q (p q y))) (p As (p y q))` hold?!
                      --   Unfold `hwxz`: `Code s w j ∧ Code s j (p q (p q y))`!
                      --   Wait: by `no_hh_dblR` with `B = q`, the ONLY place `BoundR s q` is used is to kill HR/HH of `Code s j (p q (p q y))`:
                      --   In `Code s j (p q (p q y))` (`s = p As (p y q)`):
                      --     Let `R = p q (p q y)`. `sz R = 2*sz q + sz y + 2 > sz (p y q) = sz Cs`!
                      --     Check `Code R s k`: `Sq2(k, R, p y q)`!
                      --     Since `sz (p y q) < sz R`:
                      --       * RR: impossible
                      --       * HR: `Code k R v` and `p y q = p k v` -> `k = y` and `v = q`, so `Code y (p q (p q y)) q` -> **`no_code_on_dbl`!!**
                      --       * HH: `Code k R v ∧ Code k v (p y q)` -> `dbl_raw` gives `R(R) = p v (p v k)`, i.e. `p q y = p v (p v k)` -> `v = q` and `y = p q k` -> `sz y > sz q`, IMPOSSIBLE (`hAq`)!
                      --   BOOM!! `Code R s k` IS IMPOSSIBLE FOR `Cs = p y q` TOO!!
                      rcases code_unfold (hx_eq ▸ hwxz) with ⟨w2, j, hz2, hbj, hcj⟩
                      rcases hcj with heq | hcj
                      · have hsz := congrArg sz heq; simp at hsz hs_le; omega
                      · rcases hbj with rfl | hbj
                        · exact no_selfL_pair hcj
                        · rcases hCs_cases with rfl | rfl
                          · -- Cs = p y q: kill Code s j (p q (p q y)) directly!
                            rcases code_inv hcj with ⟨_, Aj, k, Cj, hj_eq, _, hbk, hck⟩
                            have hCj : Cj = p (p q (p q y)) (p (p q (p q y)) s) := by
                              rcases hbk with rfl | hbk
                              · rcases hck with rfl | hck
                                · rfl
                                · exact False.elim (no_selfL_pair hck)
                              · rcases hck with rfl | hck
                                · rcases code_unfold (hs_def ▸ hbk) with ⟨_, v, _, hbv, hcv⟩
                                  rcases hbv with rfl | hbv
                                  · rcases hcv with heq2 | hcv
                                    · have hsz := congrArg sz heq2; simp at hsz; omega
                                    · exact False.elim (no_selfL_pair hcv)
                                  · rcases hcv with heq2 | hcv
                                    · injection heq2 with hky hvq
                                      subst hky; subst hvq
                                      exact False.elim (no_code_on_dbl hbv)
                                    · rcases dbl_raw hbv hcv with ⟨AR, hAR⟩
                                      injection hAR with _ hR_eq
                                      injection hR_eq with hqv hy_eq
                                      subst hqv
                                      have h1' := congrArg sz hy_eq
                                      have h2' := congrArg sz hAq; simp at h1' h2'; omega
                                · rcases dbl_raw hbk hck with ⟨As2, hAs2⟩
                                  have h := hs_def.symm.trans hAs2
                                  injection h with _ hR_eq
                                  have hsz := congrArg sz hR_eq; simp at hsz; omega
                            -- Now sz j > sz s and sz j > sz q, apply no_hh_dblR at next step?
                            -- Even simpler: sz q < sz j AND sz y < sz q => BoundR Ax j AND BoundR s j!
                            -- Wait: hz2 : Step w2 w Ax, and Ax satisfies Step ? y Ax (sz y < sz q < sz j)!
                            -- And s has R(s) = p y q with sz y < sz q < sz j, sz q < sz j => BoundR s j!!
                            -- Apply super_zeus to (hbj, hcj, hz2 : Step w2 w Ax)!!
                            subst hCj; subst hj_eq
                            have hq_sz := congrArg sz hAq; simp at hq_sz
                            have hAx_step : ∃ u0, Step u0 y Ax := by
                              rcases code_unfold (hx_eq ▸ hbq) with ⟨u0, _, hu0, _, _⟩
                              exact ⟨u0, hu0⟩
                            rcases hAx_step with ⟨u0, hu0⟩
                            have hAx_j : BoundR Ax (p Aj (p (p q (p q y)) (p (p q (p q y)) s))) :=
                              boundR_step hu0 (by simp; omega)
                            have hs_lt_j : sz s < sz (p Aj (p (p q (p q y)) (p (p q (p q y)) s))) := by
                              simp; omega
                            have hAx_eq := super_zeus hbj hcj hz2 hAx_j hs_lt_j
                            subst hAx_eq
                            rcases step_R_props hu0 with ⟨hle, _⟩
                            simp at hle; omega
                          · -- Cs = y: BoundR s q holds directly, apply no_hh_dblR!
                            have hq_sz := congrArg sz hAq; simp at hq_sz
                            rcases code_unfold (hx_eq ▸ hbq) with ⟨u0, _, hu0, _, _⟩
                            have hAx_q : BoundR Ax q := boundR_step hu0 (by omega)
                            have hs_q : BoundR s q := by
                              intro La Ra hEq
                              have h := hs_def.symm.trans hEq
                              injection h with _ hRa; subst hRa
                              refine ⟨by omega, ?_⟩
                              intro k1 m1 hkm; subst hkm; simp at hq_sz ⊢; omega
                            exact no_hh_dblR hz2 hbj hcj hAx_q hs_q (by omega)
                · -- sz z > sz (p s (p s x))!
                  -- Unfold hw1uz : Code w1 (p Au (p s (p s x))) z -> HH: Code z w1 k ∧ Code z k (p s (p s x))!
                  rcases code_unfold (hu_eq ▸ hw1uz) with ⟨w2, k, hz2, hbk, hck⟩
                  rcases hck with heq | hck
                  · have hsz := congrArg sz heq; simp at hsz hz_le; omega
                  · rcases hbk with rfl | hbk
                    · exact no_selfL_pair hck
                    · -- Prove Ck = p Ru (p Ru z) (so sz k > sz z AND sz k > sz x)!
                      rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
                      have hCk : Ck = p (p s (p s x)) (p (p s (p s x)) z) := by
                        rcases hbj with rfl | hbj
                        · rcases hcj with rfl | hcj
                          · rfl
                          · exact False.elim (no_selfL_pair hcj)
                        · rcases hcj with rfl | hcj
                          · -- HR: hbj : Code (p s (p s x)) z j!
                            rcases code_inv hbj with ⟨_, Az, m, Cz, hz_def, _, hbm, hcm⟩
                            rcases step_R_props (hz_def ▸ hwxz) with ⟨hCz_le, hCz_ch⟩
                            rcases hbm with rfl | hbm
                            · rcases hcm with heq2 | hcm
                              · -- Cz = p j (p j (p s (p s x))): right child p j (p s (p s x)) has sz > sz x!
                                rcases hCz_ch j (p j (p s (p s x))) heq2 with ⟨_, hlt⟩
                                simp at hlt; omega
                              · exact False.elim (no_selfL_pair hcm)
                            · rcases hcm with heq2 | hcm
                              · -- Cz = p j m, hbm : Code j (p s (p s x)) m with sz j < sz x, sz m < sz x!
                                rcases hCz_ch j m heq2 with ⟨hjx, hmx⟩
                                rcases code_unfold hbm with ⟨w0, l, hjl, hbl, hcl⟩
                                rcases hbl with rfl | hbl
                                · rcases hcl with heq3 | hcl
                                  · -- p s x = p m (p m j) -> m = s, x = p s j!
                                    injection heq3 with hms hx_sj
                                    subst hms
                                    -- Compare x = p s j with hx_eq : x = p Ax (p q (p q y))!
                                    have hxj := hx_sj.symm.trans hx_eq
                                    injection hxj with hAx_s hj_q
                                    subst hAx_s; subst hj_q
                                    -- Now hjl : Step w0 (p q (p q y)) s!
                                    rcases hjl with heq4 | hjl
                                    · have h := heq4.symm.trans hs_def
                                      injection h with _ hR_eq
                                      rcases hCs_cases with rfl | rfl
                                      · have hsz := congrArg sz hR_eq; have hq_sz := congrArg sz hAq; simp at hsz hq_sz; omega
                                      · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                    · -- hjl : Code w0 (p q (p q y)) s!
                                      by_cases hs_grow : sz (p q (p q y)) ≤ sz s
                                      · rcases grow_code_shape hjl hs_grow with ⟨_, hs_qy⟩
                                        -- hs_qy : Code s q (p q y)!
                                        rcases code_unfold (hAq ▸ hs_qy) with ⟨_, m0, _, hbm0, hcm0⟩
                                        have hq_sz := congrArg sz hAq; simp at hq_sz
                                        rcases hcm0 with heq5 | hcm0
                                        · have hsz := congrArg sz heq5; simp at hsz; omega
                                        · rcases hbm0 with rfl | hbm0
                                          · exact False.elim (no_selfL_pair hcm0)
                                          · rcases dbl_raw hbm0 hcm0 with ⟨As2, hAs2⟩
                                            have h := hs_def.symm.trans hAs2
                                            injection h with _ hR_eq
                                            rcases hCs_cases with rfl | rfl
                                            · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                            · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                      · -- sz s < sz (p q (p q y))!
                                        -- From hAs_step : Step ? x As with sz As < sz s < sz (p q (p q y)):
                                        rcases hAs_step with heq5 | hAs_code
                                        · have hsz := congrArg sz heq5; have h1' := congrArg sz hs_def
                                          simp at hsz h1' hxs; omega
                                        · have hAs_q : As = q := zeus hbq hcq hAs_code (by
                                            have h1' := congrArg sz hs_def; simp at h1'; omega)
                                          subst hAs_q
                                          rcases hCs_cases with rfl | rfl
                                          · have h1' := congrArg sz hs_def; simp at h1' hs_grow; omega
                                          · have hq_sz := congrArg sz hAq; simp at hq_sz
                                            exact False.elim (no_code_smallL_selfR (hs_def ▸ hjl) (by simp; omega))
                                  · exact False.elim (no_selfL_pair hcl)
                                · rcases hcl with heq3 | hcl
                                  · injection heq3 with _ hlx; subst hlx
                                    have hsb := sz_bound hbl; omega
                                  · rcases dbl_raw hbl hcl with ⟨Aj2, hAj2⟩
                                    have hsb := sz_bound hcl; have hsz := congrArg sz hAj2
                                    simp at hsz hsb; omega
                              · -- HH: hbm : Code j (p s (p s x)) m, hcm : Code j m Cz!
                                rcases dbl_raw hbm hcm with ⟨ARu, hARu⟩
                                injection hARu with _ hsx_eq
                                injection hsx_eq with hms hx_sj
                                subst hms
                                have hxj := hx_sj.symm.trans hx_eq
                                injection hxj with hAx_s hj_q
                                subst hAx_s; subst hj_q
                                rcases code_unfold hbm with ⟨w0, _, hjl, _, _⟩
                                rcases hjl with heq4 | hjl
                                · have h := heq4.symm.trans hs_def
                                  injection h with _ hR_eq
                                  rcases hCs_cases with rfl | rfl
                                  · have hsz := congrArg sz hR_eq; have hq_sz := congrArg sz hAq; simp at hsz hq_sz; omega
                                  · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                · by_cases hs_grow : sz (p q (p q y)) ≤ sz s
                                  · rcases grow_code_shape hjl hs_grow with ⟨_, hs_qy⟩
                                    rcases code_unfold (hAq ▸ hs_qy) with ⟨_, m0, _, hbm0, hcm0⟩
                                    have hq_sz := congrArg sz hAq; simp at hq_sz
                                    rcases hcm0 with heq5 | hcm0
                                    · have hsz := congrArg sz heq5; simp at hsz; omega
                                    · rcases hbm0 with rfl | hbm0
                                      · exact False.elim (no_selfL_pair hcm0)
                                      · rcases dbl_raw hbm0 hcm0 with ⟨As2, hAs2⟩
                                        have h := hs_def.symm.trans hAs2
                                        injection h with _ hR_eq
                                        rcases hCs_cases with rfl | rfl
                                        · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                        · have hsz := congrArg sz hR_eq; simp at hsz; omega
                                  · rcases hAs_step with heq5 | hAs_code
                                    · have hsz := congrArg sz heq5; have h1' := congrArg sz hs_def
                                      simp at hsz h1' hxs; omega
                                    · have hAs_q : As = q := zeus hbq hcq hAs_code (by
                                        have h1' := congrArg sz hs_def; simp at h1'; omega)
                                      subst hAs_q
                                      rcases hCs_cases with rfl | rfl
                                      · have h1' := congrArg sz hs_def; simp at h1' hs_grow; omega
                                      · have hq_sz := congrArg sz hAq; simp at hq_sz
                                        exact False.elim (no_code_smallL_selfR (hs_def ▸ hjl) (by simp; omega))
                          · -- HH on (p s (p s x), z -> j -> Ck)
                            rcases dbl_raw hbj hcj with ⟨Az, hAz⟩
                            rcases step_R_props (hAz ▸ hwxz) with ⟨_, hch⟩
                            rcases hch j (p j (p s (p s x))) rfl with ⟨_, hlt⟩
                            simp at hlt; omega
                      subst hCk; subst hk_eq
                      -- Now sz z < sz k AND sz x < sz k! Apply super_zeus to (hbk, hck, hz2 : Step w2 w1 Au)!
                      rcases code_unfold (hu_eq ▸ hbs) with ⟨u0, _, hAu_step, _, _⟩
                      have hAu_k : BoundR Au (p Ak (p (p s (p s x)) (p (p s (p s x)) z))) :=
                        boundR_step hAu_step (by simp; omega)
                      have hz_lt_k : sz z < sz (p Ak (p (p s (p s x)) (p (p s (p s x)) z))) := by
                        simp; omega
                      have hAu_eq := super_zeus hbk hck hz2 hAu_k hz_lt_k
                      subst hAu_eq
                      rcases step_R_props hAu_step with ⟨_, hch⟩
                      rcases hch (p s (p s x)) (p (p s (p s x)) z) rfl with ⟨hlt, _⟩
                      simp at hlt; omega

-- Theorem: no_d_hit_RR: Step z y a → Code a (p x (p x y)) o → False
theorem no_d_hit_RR {x y z a o : T}
    (hz : Step z y a) (hd : Code a (p x (p x y)) o) : False := by
  rcases code_unfold hd with ⟨u, t, h1, h2, h3⟩
  rcases h2 with rfl | h2
  · rcases h3 with heq | h3
    · -- Subcase 1a (RR): o = x, y = p x a
      injection heq with ho hy_eq
      subst ho; subst hy_eq
      rcases hz with heq2 | hz
      · have hsz := congrArg sz heq2; simp at hsz; omega
      · rcases code_unfold hz with ⟨w, q, hwx, hbq, hcq⟩
        rcases hcq with heq3 | hcq
        · have hsz := congrArg sz heq3; simp at hsz; omega
        · rcases hbq with rfl | hbq
          · exact no_selfL_pair hcq
          · rcases code_self_out_R hcq with ⟨Aq, hAq⟩
            have ha_lt_q : sz a < sz q := by
              have hsz := congrArg sz hAq; simp at hsz; omega
            have hx_B : BoundR x q := boundR_step h1 ha_lt_q
            have hxq : x = q := super_zeus hbq hcq hwx hx_B ha_lt_q
            subst hxq
            rcases step_R_props (hAq ▸ h1) with ⟨hle, _⟩
            simp at hle; omega
    · exact no_selfL_pair h3
  · rcases h3 with heq | h3
    · -- Subcase 1b (HR): o = x, t = y => h2 : Code x a y, hz : Step z y a, h1 : Step u a x!
      injection heq with ho ht_eq
      subst ho; subst ht_eq
      rcases hz with rfl | hz
      · exact no_d_hit_RR_1b_raw h2 h1
      · -- Subcase 1b-hit: hz : Code z y a, h2 : Code x a y, h1 : Step u a x!
        by_cases hya : sz a ≤ sz y
        · -- Case A: sz y ≥ sz a => h2 : Code x a y is GROWING!
          rcases code_inv h2 with ⟨_, Aa, _, Ca, ha_eq, _, _, _⟩
          subst ha_eq
          rcases grow_code_shape h2 hya with ⟨hy_x, hy_a⟩
          rcases dbl_raw hy_x hy_a with ⟨Ax, hx_eq⟩
          rcases h1 with heq1 | h1
          · have h := heq1.symm.trans hx_eq
            injection h with _ hR
            injection hR with _ hCa
            have hsz := congrArg sz hCa; simp at hsz hya; omega
          · have hx_ge : sz (p Aa Ca) ≤ sz x := by
              have hsz := congrArg sz hx_eq; simp at hsz hya ⊢; omega
            rcases grow_code_shape h1 hx_ge with ⟨_, hx_a⟩
            rcases code_inv hx_a with ⟨_, A2, r, C2, hAa_eq, _, hbr, hcr⟩
            have hC2_lt : sz C2 < sz x := by
              have h1' := congrArg sz hAa_eq; simp at h1' hx_ge; omega
            rcases hbr with rfl | hbr
            · rcases hcr with heq2 | hcr
              · have hsz := congrArg sz heq2; simp at hsz hC2_lt; omega
              · exact no_selfL_pair hcr
            · rcases hcr with rfl | hcr
              · have hr_lt_Aa : sz r < sz Aa := by
                  have h1' := congrArg sz hAa_eq; simp at h1'; omega
                have hCa_lt_y : sz Ca < sz y := by simp at hya; omega
                -- hbr : Code Ca (p Ax (p Aa (p Aa y))) r
                rcases code_unfold (hx_eq ▸ hbr) with ⟨_, q, _, hbq, hcq⟩
                rcases hbq with rfl | hbq
                · rcases hcq with heq2 | hcq
                  · injection heq2 with hrAa _; subst hrAa; omega
                  · exact no_selfL_pair hcq
                · rcases hcq with heq2 | hcq
                  · injection heq2 with hrAa _; subst hrAa; omega
                  · rcases dbl_raw hbq hcq with ⟨AC, hAC⟩
                    have hsb := sz_bound hcq
                    have hsz := congrArg sz hAC; simp at hsz hsb; omega
              · rcases dbl_raw hbr hcr with ⟨Ax2, hAx2⟩
                have h := hx_eq.symm.trans hAx2
                injection h with _ hR
                injection hR with _ hR2
                injection hR2 with _ hyCa
                subst hyCa; simp at hya; omega
        · -- Case B: sz a > sz y => hz : Code z y a is GROWING!
          rcases code_inv hz with ⟨_, Ay, _, Cy, hy_eq, _, _, _⟩
          subst hy_eq
          rcases grow_code_shape hz (by omega) with ⟨ha_z, ha_y⟩
          rcases code_inv h2 with ⟨w, Aa, s, Ca, ha_eq, hwx, hbs, hcs⟩
          rcases step_R_props (ha_eq ▸ Or.inr hz) with ⟨hCa_le, hCa_ch⟩
          rcases hbs with rfl | hbs
          · rcases hcs with heq | hcs
            · have hsz := congrArg sz heq; simp at hsz hCa_le; omega
            · exact no_selfL_pair hcs
          · rcases hcs with heq | hcs
            · rcases hCa_ch (p Ay Cy) s heq with ⟨hlt, _⟩; omega
            · -- HH on (y, x -> s -> Ca): hbs : Code (p Ay Cy) x s, hcs : Code (p Ay Cy) s Ca!
              -- Unfold ha_y : Code a Ay Cy!
              rcases code_inv ha_y with ⟨w2, A2, r, C2, hAy_eq, _, hbr, hcr⟩
              -- First prove Code Cy a r holds!
              have hCy_a_r : Code Cy a r := by
                rcases hbr with rfl | hbr
                · rcases hcr with heq | hcr
                  · have h1' := congrArg sz heq; have h2' := congrArg sz hAy_eq
                    simp at h1' h2' hya; omega
                  · exact False.elim (no_selfL_pair hcr)
                · exact hbr
              -- From hCy_a_r : Code Cy (p Aa Ca) r, get Step ? Cy Aa!
              rcases code_unfold (ha_eq ▸ hCy_a_r) with ⟨u0, _, hAa_step, _, _⟩
              -- Check hcs : Code (p Ay Cy) s Ca!
              rcases code_inv hcs with ⟨_, As, k, Cs, hs_eq, _, hbk, hck⟩
              rcases hbk with rfl | hbk
              · rcases hck with rfl | hck
                · -- RR on hcs: Cs = p Ca (p Ca (p Ay Cy)) => sz s > sz y > sz Cy!
                  have hy_lt_s : sz (p Ay Cy) < sz s := by
                    have hsz := congrArg sz hs_eq; simp at hsz ⊢; omega
                  have hAa_B : BoundR Aa s := boundR_step hAa_step (by simp at hy_lt_s; omega)
                  have hAa_eq : Aa = s := super_zeus hbs hcs hwx hAa_B hy_lt_s
                  subst hAa_eq
                  rcases step_R_props (hs_eq ▸ hAa_step) with ⟨_, hch⟩
                  rcases hch Ca (p Ca (p Ay Cy)) rfl with ⟨_, hlt⟩
                  simp at hlt; omega
                · exact no_selfL_pair hck
              · -- hbk : Code Ca (p Ay Cy) k! Contradicts no_sq2_2cyc with hCy_a_r : Code Cy (p Aa Ca) r!
                exact no_sq2_2cyc (ha_eq ▸ hCy_a_r) hbk
    · -- Subcase 1c (HH): Code o a t ∧ Code o t (p x y) (4 lines!)
      rcases dbl_raw h2 h3 with ⟨Aa, ha_eq⟩
      rcases step_R_props (ha_eq ▸ hz) with ⟨_, hch⟩
      rcases hch t (p t o) rfl with ⟨ht_y, hto_y⟩
      have hsb := sz_bound h3
      simp at hto_y hsb; omega

-- Helper: Code (p b m) x b → Code b x m → False (6 lines!)
theorem no_code_pairL_same_arg {b m x : T}
    (h1 : Code (p b m) x b) (h2 : Code b x m) : False := by
  rcases code_inv h1 with ⟨_, Ax, q1, Rx, hx_eq, _, hb1, hc1⟩
  have hRx : Rx = p b (p b (p b m)) := by
    rcases hb1 with rfl | hb1
    · rcases hc1 with rfl | hc1
      · rfl
      · exact False.elim (no_selfL_pair hc1)
    · exact False.elim (no_selfL_pair hb1)
  subst hRx; subst hx_eq
  rcases code_unfold h2 with ⟨_, q2, _, hb2, hc2⟩
  rcases hb2 with rfl | hb2
  · rcases hc2 with heq | hc2
    · injection heq with hmb hr
      subst hmb
      have hsz := congrArg sz hr; simp at hsz; omega
    · exact no_selfL_pair hc2
  · rcases hc2 with heq | hc2
    · injection heq with hmb _; subst hmb; exact no_diag hb2
    · rcases dbl_raw hb2 hc2 with ⟨Ab, hAb⟩
      have hsb := sz_bound hc2
      have hsz := congrArg sz hAb; simp at hsz hsb; omega

-- Helper: Code j b R with sz (R b) < sz R (so Code R j m ∧ Code R m (R b)) forbids Code R (p b j) q
theorem no_code_on_shift_dbl {j b R m Cb q : T}
    (h1 : Code R j m) (h2 : Code R m Cb) (h3 : Code R (p b j) q) : False := by
  rcases dbl_raw h1 h2 with ⟨Aj, hj_eq⟩
  rcases code_unfold h3 with ⟨_, v, _, hbv, hcv⟩
  rcases hbv with rfl | hbv
  · rcases hcv with heq | hcv
    · exact no_code_on_dbl (heq ▸ h1)
    · exact no_selfL_pair hcv
  · rcases hcv with heq | hcv
    · have h := hj_eq.symm.trans heq
      injection h with hAq hv_eq
      rw [hAq] at hj_eq
      subst hv_eq
      rcases code_unfold (hj_eq ▸ h1) with ⟨_, _, hq_step, _, _⟩
      have hsb := sz_bound hbv
      have hq_gt : sz (p m (p m R)) < sz q := by simp at hsb ⊢; omega
      rcases code_inv hbv with ⟨_, A1, w, C1, hR_eq, _, hbw, hcw⟩
      rcases hcw with heq2 | hcw
      · have h1' := congrArg sz heq2; have h2' := congrArg sz hR_eq
        simp at h1' h2' hq_gt; omega
      · rcases hbw with rfl | hbw
        · exact no_selfL_pair hcw
        · rcases dbl_raw hbw hcw with ⟨Aq2, hAq2⟩
          rcases step_R_props (hAq2 ▸ hq_step) with ⟨_, hch⟩
          rcases hch w (p w (p m (p m R))) rfl with ⟨_, hlt⟩
          simp at hlt; omega
    · rcases dbl_raw hbv hcv with ⟨AR, hAR⟩
      have hsb := sz_bound hcv
      have hsz1 := congrArg sz hAR; have hsz2 := congrArg sz hj_eq
      simp at hsz1 hsz2 hsb; omega

-- Helper: Code (p t j) t b always forces j = p r (p r b) ∧ Code b (p t j) r ∧ Code b r (R t)
theorem code_shift_self_shape {t j b At Ct : T}
    (ht : t = p At Ct) (h : Code (p t j) t b) :
    ∃ r, j = p r (p r b) ∧ Code b (p t j) r ∧ Code b r Ct := by
  subst ht
  rcases code_unfold h with ⟨_, r, _, hbr, hcr⟩
  rcases hbr with rfl | hbr
  · rcases hcr with heq | hcr
    · have h1 := congrArg sz heq; simp at h1; omega
    · exact False.elim (no_selfL_pair hcr)
  · rcases hcr with rfl | hcr
    · rcases code_unfold hbr with ⟨_, _, hbt_step, _, _⟩
      rcases step_R_props hbt_step with ⟨_, hch⟩
      rcases hch b r rfl with ⟨hlt, _⟩; omega
    · rcases dbl_raw hbr hcr with ⟨At', hAt'⟩
      injection hAt' with _ hj_eq
      exact ⟨r, hj_eq, hbr, hcr⟩

-- Helper: Code (p t m') t Cc and Code m' t Cc is impossible
theorem no_code_shift_and_right {t m' Cc : T}
    (h1 : Code (p t m') t Cc) (h2 : Code m' t Cc) : False := by
  rcases code_inv h2 with ⟨_, At, v, Ct, ht_eq, _, hb1, hc1⟩
  rcases code_shift_self_shape ht_eq h1 with ⟨r, hm'_eq, hbr, hcr⟩
  have hsb_Ct := sz_bound hcr
  have hCt_lt : sz Ct < sz m' := by
    have hsz := congrArg sz hm'_eq; simp at hsz hsb_Ct; omega
  rcases hb1 with rfl | hb1
  · rcases hc1 with heq | hc1
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hc1
  · rcases hc1 with rfl | hc1
    · rcases code_unfold (ht_eq ▸ hbr) with ⟨_, _, hstep, _, _⟩
      rcases step_R_props hstep with ⟨_, hch⟩
      rcases hch Cc v rfl with ⟨hlt, _⟩; omega
    · rcases dbl_raw hb1 hc1 with ⟨Am', hAm'⟩
      have h := hAm'.symm.trans hm'_eq
      injection h with _ hR_eq
      injection hR_eq with _ hCc_eq
      have hsz := congrArg sz hCc_eq; simp at hsz; omega

-- Universal helper: Code b (p b x) q is impossible (left step forces Step w b b)
theorem no_code_on_pair_selfL {b x q : T} (h : Code b (p b x) q) : False := by
  rcases code_unfold h with ⟨_, _, hstep, _, _⟩
  rcases hstep with heq | hstep
  · have hsz := congrArg sz heq; simp at hsz; omega
  · exact no_selfR hstep

-- Universal helper: Code x (p w x) c is impossible
theorem no_code_on_pair_selfR {x w c : T} (h : Code x (p w x) c) : False := by
  rcases code_unfold h with ⟨_, v, _, hbv, hcv⟩
  rcases hbv with rfl | hbv
  · rcases hcv with heq | hcv
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hcv
  · rcases hcv with rfl | hcv
    · exact no_code_on_pair_selfL hbv
    · exact no_row_2cyc hbv hcv

-- Helper: Code (p r (p r b)) t (p m (p m b)) with Code b r Ct (t = p At Ct) is impossible
theorem no_code_dbl_on_shift {r b t m At Ct : T}
    (ht : t = p At Ct) (hbr : Code b r Ct) (h : Code (p r (p r b)) t (p m (p m b))) : False := by
  have hsb := sz_bound hbr
  rcases code_unfold (ht ▸ h) with ⟨_, w, _, hbw, hcw⟩
  rcases hbw with rfl | hbw
  · rcases hcw with heq | hcw
    · have h1 := congrArg sz heq; simp at h1 hsb; omega
    · exact no_selfL_pair hcw
  · rcases hcw with rfl | hcw
    · rcases code_unfold hbw with ⟨_, q, _, hbq, hcq⟩
      rcases hbq with rfl | hbq
      · rcases hcq with heq | hcq
        · injection heq with _ hb_eq
          have hsz := congrArg sz hb_eq; simp at hsz; omega
        · exact no_selfL_pair hcq
      · rcases hcq with heq | hcq
        · injection heq with hwr _
          subst hwr; simp at hsb; omega
        · rcases dbl_raw hbq hcq with ⟨AR, hAR⟩
          injection hAR with _ hR_eq
          injection hR_eq with _ hb_eq
          have hsb2 := sz_bound hcq
          have hsz := congrArg sz hb_eq; simp at hsz hsb2; omega
    · rcases dbl_raw hbw hcw with ⟨Aj, hAj⟩
      injection hAj with _ hR_eq
      injection hR_eq with _ hb_eq
      have hsz := congrArg sz hb_eq; simp at hsz; omega

-- Helper: Code o (p m (p m b)) t with b = p o t is impossible
theorem no_code_on_dbl_of_pair {o m t : T}
    (h : Code o (p m (p m (p o t))) t) : False := by
  rcases code_unfold h with ⟨_, q, hwm, hbq, hcq⟩
  rcases hbq with rfl | hbq
  · rcases hcq with heq | hcq
    · injection heq with hmt hbt
      injection hbt with hto hto2
      subst hmt; subst hto
      rcases hwm with heq2 | hwm
      · have hsz := congrArg sz heq2; simp at hsz; omega
      · exact no_selfR hwm
    · exact no_selfL_pair hcq
  · rcases hcq with heq | hcq
    · injection heq with _ hq_eq; subst hq_eq
      have hsb := sz_bound hbq; simp at hsb; omega
    · rcases dbl_raw hbq hcq with ⟨Ao, hAo⟩
      have hsb := sz_bound hcq
      have hsz := congrArg sz hAo; simp at hsz hsb; omega

-- Module 2: no_d_hit_HR_raw: Code x y b → Code (p z y) (p x b) o → False!
theorem no_d_hit_HR_raw {x y z b o : T}
    (hb : Code x y b) (hd : Code (p z y) (p x b) o) : False := by
  rcases code_unfold hd with ⟨u, t, _, h2, h3⟩
  rcases h2 with rfl | h2
  · rcases h3 with rfl | h3
    · -- 2a: b = p o (p o (p z y)) => step_R_props on hb contradicts sz (p z y) < sz y!
      rcases step_R_props (Or.inr hb) with ⟨_, hch⟩
      rcases hch o (p z y) rfl with ⟨_, hlt⟩
      simp at hlt; omega
    · exact no_selfL_pair h3
  · rcases h3 with rfl | h3
    · -- 2b: h2 : Code o (p z y) t, b = p o t, hb : Code x y (p o t)
      rcases code_unfold h2 with ⟨_, m, _, hbm, hcm⟩
      rcases hbm with rfl | hbm
      · rcases hcm with rfl | hcm
        · -- y = p t (p t o)
          rcases code_unfold hb with ⟨_, k, hxk, hbk, hck⟩
          rcases hck with heq | hck
          · have hsz := congrArg sz heq; simp at hsz; omega
          · rcases hbk with rfl | hbk
            · exact no_selfL_pair hck
            · rcases dbl_raw hbk hck with ⟨Ax, hAx⟩
              rcases hxk with heq | hxk
              · have h1 := congrArg sz heq; have h2' := congrArg sz hAx; simp at h1 h2'; omega
              · have htk : t = k := zeus hbk hck hxk (by simp; omega)
                subst htk
                have hsb := sz_bound hck; simp at hsb; omega
        · exact no_selfL_pair hcm
      · rcases hcm with rfl | hcm
        · -- hbm : Code t o m, y = p t m
          have hsb_m := sz_bound hbm
          rcases code_unfold hb with ⟨_, k, hxk, hbk, hck⟩
          rcases hck with heq | hck
          · have hsz := congrArg sz heq; simp at hsz hsb_m; omega
          · rcases hbk with rfl | hbk
            · exact no_selfL_pair hck
            · rcases dbl_raw hbk hck with ⟨Ax, hAx⟩
              rcases hxk with heq | hxk
              · have h1 := congrArg sz heq; have h2' := congrArg sz hAx; simp at h1 h2'; omega
              · have htk : t = k := zeus hbk hck hxk (by simp; omega)
                subst htk
                -- Now hck : Code (p o t) t m, hbm : Code t o m!
                rcases code_inv hck with ⟨_, At, j, Ct, ht_eq, _, hbj, hcj⟩
                rcases hbj with rfl | hbj
                · rcases hcj with heq | hcj
                  · have h1 := congrArg sz heq; have h2' := congrArg sz ht_eq; simp at h1 h2'; omega
                  · exact no_selfL_pair hcj
                · rcases hcj with rfl | hcj
                  · -- hbj : Code m (p o t) j, Ct = p m j
                    rcases code_unfold hbj with ⟨_, q, hmo_step, hbq, hcq⟩
                    rcases hbq with rfl | hbq
                    · rcases hcq with heq | hcq
                      · -- t = p j (p j m), and t = p At (p m j) => j = m, t = p m (p m m)!
                        have h := ht_eq.symm.trans heq
                        injection h with _ hR
                        injection hR with hmj _
                        subst hmj
                        -- Now hmo_step : Step ? m o, hbm : Code (p m (p m m)) o m!
                        rcases code_inv (heq ▸ hbm) with ⟨_, Ao, r, Co, ho_eq, _, hbr, hcr⟩
                        rcases step_R_props (ho_eq ▸ hmo_step) with ⟨hCo_le, _⟩
                        rcases hbr with rfl | hbr
                        · rcases hcr with heq2 | hcr
                          · have hsz := congrArg sz heq2; simp at hsz hCo_le; omega
                          · exact no_selfL_pair hcr
                        · exact no_selfL_pair hbr
                      · exact no_selfL_pair hcq
                    · rcases hcq with heq | hcq
                      · have h := ht_eq.symm.trans heq
                        injection h with _ hq_eq; subst hq_eq
                        have hsb := sz_bound hbq; simp at hsb; omega
                      · rcases dbl_raw hbq hcq with ⟨Am, hAm⟩
                        have hsb := sz_bound hcq
                        have h1 := congrArg sz hAm; have h2' := congrArg sz ht_eq
                        simp at h1 h2' hsb; omega
                  · -- HH: hbj : Code m (p o t) j, hcj : Code m j Ct!
                    rcases dbl_raw hbj hcj with ⟨Ao, hAo⟩
                    injection hAo with _ ht_eq2
                    have h := ht_eq.symm.trans ht_eq2
                    injection h with _ hCt_eq; subst hCt_eq
                    have hsb := sz_bound hcj; simp at hsb; omega
        · -- HH: hbm : Code t o m, hcm : Code t m y! (Attack 1 HH: 5 lines!)
          rcases dbl_raw hbm hcm with ⟨Ao, ho_eq⟩
          have hsb_y := sz_bound hcm
          have hy_lt_b : sz y < sz (p o t) := by
            have hsz := congrArg sz ho_eq; simp at hsz hsb_y ⊢; omega
          rcases code_inv hb with ⟨_, Ay, _, Cy, hy_eq, _, _, _⟩
          subst hy_eq
          rcases grow_code_shape hb (by omega) with ⟨_, hb_y⟩
          rcases code_inv hb_y with ⟨_, A1, r, C1, hAy_eq, _, hbr, hcr⟩
          have hCy_b_r : Code Cy (p o t) r := by
            rcases hbr with rfl | hbr
            · rcases hcr with heq | hcr
              · have h1 := congrArg sz heq; have h2' := congrArg sz hAy_eq
                simp at h1 h2' hy_lt_b; omega
              · exact False.elim (no_selfL_pair hcr)
            · exact hbr
          rcases code_unfold hCy_b_r with ⟨_, _, ho_step, _, _⟩
          rcases step_R_props (ho_eq ▸ ho_step) with ⟨_, hch⟩
          rcases hch m (p m t) rfl with ⟨hm_lt, hmt_lt⟩
          simp at hmt_lt hsb_y; omega
    · -- 2c: h2 : Code o (p z y) t, h3 : Code o t b! (Attack 2: 8 lines!)
      rcases dbl_raw h2 h3 with ⟨Az, hAz⟩
      injection hAz with _ hy_eq
      subst hy_eq
      rcases code_unfold hb with ⟨_, k, hxk, hbk, hck⟩
      rcases hbk with rfl | hbk
      · rcases hck with heq | hck
        · injection heq with htb _; subst htb; exact no_selfR h3
        · exact no_selfL_pair hck
      · rcases hck with heq | hck
        · injection heq with htb _; subst htb; exact no_selfR h3
        · rcases dbl_raw hbk hck with ⟨Ax, hAx⟩
          have hsb_k := sz_bound hck
          rcases hxk with heq | hxk
          · have h1 := congrArg sz heq; have h2' := congrArg sz hAx
            simp at h1 h2' hsb_k; omega
          · have htk : t = k := zeus hbk hck hxk (by simp at hsb_k ⊢; omega)
            subst htk
            have hsb3 := sz_bound h3
            simp at hsb_k hsb3; omega

-- Module 3: no_d_hit_HR_hit_hh (Case II-A):
--   Code z y a ∧ Code x y b ∧ Code a (p x b) o ∧ Code b x m ∧ Code b m Ry → False!
theorem no_d_hit_HR_hit_hh {x a b o m Ry : T}
    (hd : Code a (p x b) o)
    (hbm : Code b x m) (hbm2 : Code b m Ry) : False := by
  rcases dbl_raw hbm hbm2 with ⟨Ax, hx_eq⟩
  rcases code_unfold hd with ⟨u, t, h1, h2, h3⟩
  -- step_R_props on h1 : Step u a x (with R(x) = p m (p m b)) gives sz m < sz a and sz b < sz a!
  rcases step_R_props (hx_eq ▸ h1) with ⟨_, hch_x⟩
  rcases hch_x m (p m b) rfl with ⟨hm_lt_a, hmb_lt_a⟩
  have hb_lt_a : sz b < sz a := by simp at hmb_lt_a; omega
  rcases h2 with rfl | h2
  · rcases h3 with heq | h3
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair h3
  · -- Check if h1 is RAW (x = p u a => a = p m (p m b))!
    rcases h1 with heq1 | h1
    · have h := heq1.symm.trans hx_eq
      injection h with _ ha_eq
      subst ha_eq
      rcases h3 with rfl | h3
      · exact no_code_on_dbl_of_pair h2
      · rcases dbl_raw h2 h3 with ⟨Am, hAm⟩
        injection hAm with _ hR_eq
        injection hR_eq with hmt hb_eq
        subst hmt; subst hb_eq
        have hsb := sz_bound h3; simp at hsb; omega
    · -- h1 : Code u a x!
      rcases code_inv h2 with ⟨w2, Aa, r0, Ra, ha_eq, hAa_step, hbr0, hcr0⟩
      rcases h3 with rfl | h3
      · -- (h2, h3) = HR: b = p o t, h2 : Code o (p Aa Ra) t!
        have hx_gt_b : sz (p o t) < sz x := by
          have hsz := congrArg sz hx_eq; simp at hsz ⊢; omega
        -- Unfold h1 : Code u (p Aa Ra) x => must be HH (since Ra = p x _ forces x = t or sz Ra > sz x)!
        rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
        have hRa_ne_px : ∀ {w'}, Ra ≠ p x w' := by
          intro w' hEq
          rcases hbr0 with rfl | hbr0
          · rcases hcr0 with rfl | hcr0
            · injection hEq with htx _; subst htx; simp at hx_gt_b; omega
            · exact no_selfL_pair hcr0
          · rcases hcr0 with rfl | hcr0
            · injection hEq with htx _; subst htx; simp at hx_gt_b; omega
            · rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
              have hsb := sz_bound hcr0
              have hsz1 := congrArg sz hAo; have hsz2 := congrArg sz hEq
              simp at hsz1 hsz2 hsb hx_gt_b; omega
        rcases hcs1 with heq | hcs1
        · exact hRa_ne_px heq
        · rcases hbs1 with rfl | hbs1
          · exact no_selfL_pair hcs1
          · -- Prove Code x s1 Ra must be RR (kill Code Ra x j in all 3 cases of (hbr0, hcr0))!
            rcases code_inv hcs1 with ⟨_, As1, j, Cs1, hs1_eq, _, hbj, hcj⟩
            have hno_Ra_x : ∀ {j'}, Code Ra x j' → False := by
              intro j' hRxj
              have hRa_ne_b : Ra ≠ p o t := by
                intro hEq
                rcases hbr0 with rfl | hbr0
                · rcases hcr0 with rfl | hcr0
                  · have hsz := congrArg sz hEq; simp at hsz; omega
                  · exact no_selfL_pair hcr0
                · rcases hcr0 with rfl | hcr0
                  · injection hEq with hto hr0t; subst hto; subst hr0t; exact no_diag hbr0
                  · rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
                    have hsb := sz_bound hcr0
                    have hsz := congrArg sz hAo; have hsz2 := congrArg sz hEq
                    simp at hsz hsz2 hsb; omega
              have hR_Ra_lt : ∀ {La' Ra'}, Ra = p La' Ra' → sz Ra' < sz (p m (p o t)) := by
                intro La' Ra' hRa_def
                rcases hbr0 with rfl | hbr0
                · rcases hcr0 with rfl | hcr0
                  · injection hRa_def with _ h2'; subst h2'; simp; omega
                  · exact False.elim (no_selfL_pair hcr0)
                · rcases hcr0 with rfl | hcr0
                  · injection hRa_def with _ h2'; subst h2'
                    have hsb := sz_bound hbr0; simp at hsb ⊢; omega
                  · rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
                    have hsb := sz_bound hcr0
                    have hsz1 := congrArg sz hAo; have hsz2 := congrArg sz hRa_def
                    simp at hsz1 hsz2 hsb ⊢; omega
              by_cases hj_le : sz j' ≤ sz (p m (p m (p o t)))
              · have hjm : j' = m := zeus hbm hbm2 hRxj hj_le
                subst hjm
                rcases code_unfold (hx_eq ▸ hRxj) with ⟨_, q, _, hbq, hcq⟩
                rcases hbq with rfl | hbq
                · rcases hcq with heq | hcq
                  · injection heq with _ hr; injection hr with _ hEq
                    exact hRa_ne_b hEq.symm
                  · exact no_selfL_pair hcq
                · rcases hcq with heq | hcq
                  · injection heq with _ hq_eq; subst hq_eq
                    -- hbq : Code m Ra (p m (p o t))!
                    rcases code_inv hbq with ⟨_, ARa, r, CRa, hRa_def, _, hbr, hcr⟩
                    have hCRa_lt := hR_Ra_lt hRa_def
                    rcases hcr with heq2 | hcr
                    · have hsz := congrArg sz heq2; simp at hsz hCRa_lt; omega
                    · rcases hbr with rfl | hbr
                      · exact no_selfL_pair hcr
                      · rcases dbl_raw hbr hcr with ⟨Am2, hAm2⟩
                        have hsz := congrArg sz hAm2; simp at hsz; omega
                  · rcases dbl_raw hbq hcq with ⟨ARa, hARa⟩
                    have hsb := sz_bound hcq
                    have hlt := hR_Ra_lt hARa
                    simp at hlt hsb; omega
              · -- sz j' > sz (p m (p m (p o t)))!
                rcases code_unfold (hx_eq ▸ hRxj) with ⟨_, r, _, hbr, hcr⟩
                rcases hcr with heq | hcr
                · have hsz := congrArg sz heq; simp at hsz hj_le; omega
                · rcases hbr with rfl | hbr
                  · exact no_selfL_pair hcr
                  · rcases dbl_raw hbr hcr with ⟨ARa, hARa⟩
                    have hlt := hR_Ra_lt hARa
                    simp at hlt hj_le; omega
            have hCs1 : Cs1 = p Ra (p Ra x) := by
              rcases hbj with rfl | hbj
              · rcases hcj with rfl | hcj
                · rfl
                · exact False.elim (no_selfL_pair hcj)
              · exact False.elim (hno_Ra_x hbj)
            subst hCs1; subst hs1_eq
            have hx_lt_s1 : sz x < sz (p As1 (p Ra (p Ra x))) := by simp; omega
            have ho_lt_s1 : sz o < sz (p As1 (p Ra (p Ra x))) := by
              have hsz := congrArg sz hx_eq; simp at hsz ⊢; omega
            have hAa_B : BoundR Aa (p As1 (p Ra (p Ra x))) := boundR_step hAa_step ho_lt_s1
            have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B hx_lt_s1
            subst hAa_eq
            rcases step_R_props hAa_step with ⟨_, hch⟩
            rcases hch Ra (p Ra x) rfl with ⟨_, hlt⟩
            have hsz := congrArg sz hx_eq; simp at hsz hlt; omega
      · -- (h2, h3) = HH: h2 : Code o (p Aa Ra) t, h3 : Code o t b!
        rcases dbl_raw h2 h3 with ⟨Aa2, hAa2⟩
        have hEq_a := ha_eq.symm.trans hAa2
        injection hEq_a with hAa_eq hRa_eq
        subst hRa_eq
        by_cases hx_le : sz x ≤ sz (p t (p t o))
        · have hxt : x = t := zeus h2 h3 h1 hx_le
          subst hxt
          have hbm_eq : b = m := zeus hbm hbm2 h3 (by simp; omega)
          subst hbm_eq
          exact no_diag hbm2
        · -- sz x > sz (p t (p t o)): unfold h1 : Code u (p Aa (p t (p t o))) x -> HH!
          rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
          rcases hcs1 with heq | hcs1
          · have hsz := congrArg sz heq; simp at hsz hx_le; omega
          · rcases hbs1 with rfl | hbs1
            · exact no_selfL_pair hcs1
            · rcases code_inv hcs1 with ⟨_, As1, j, Cs1, hs1_eq, _, hbj, hcj⟩
              -- Kill Code (p t (p t o)) x j!
              have hno_Ra_x : ∀ {j'}, Code (p t (p t o)) x j' → False := by
                intro j' hRxj
                have hsb3 := sz_bound h3
                by_cases hj_le : sz j' ≤ sz (p m (p m b))
                · have hjm : j' = m := zeus hbm hbm2 hRxj hj_le
                  subst hjm
                  rcases code_unfold (hx_eq ▸ hRxj) with ⟨_, q, _, hbq, hcq⟩
                  rcases hbq with rfl | hbq
                  · rcases hcq with heq | hcq
                    · injection heq with _ hr; injection hr with _ hEq
                      have hsz := congrArg sz hEq; simp at hsz hsb3; omega
                    · exact no_selfL_pair hcq
                  · rcases hcq with heq | hcq
                    · injection heq with _ hq_eq; subst hq_eq
                      -- hbq : Code m (p t (p t o)) (p m b)
                      rcases code_unfold hbq with ⟨_, q2, _, hbq2, hcq2⟩
                      rcases hbq2 with rfl | hbq2
                      · rcases hcq2 with heq2 | hcq2
                        · injection heq2 with ht_eq ho_eq
                          subst ht_eq; subst ho_eq
                          -- h3 : Code (p (p m b) m) (p m b) b
                          rcases code_unfold h3 with ⟨w3, r, hmr_step, hbr, hcr⟩
                          rcases hcr with heq3 | hcr
                          · have hsz := congrArg sz heq3; simp at hsz; omega
                          · rcases hbr with rfl | hbr
                            · exact no_selfL_pair hcr
                            · rcases dbl_raw hbr hcr with ⟨At3, hAt3⟩
                              injection hAt3 with _ hm_eq
                              rcases hmr_step with heq4 | hmr_code
                              · have hsz := congrArg sz heq4; simp at hsz; omega
                              · have hmr := zeus hbr hcr hmr_code (by
                                  have hsz := congrArg sz hm_eq; simp at hsz ⊢; omega)
                                subst hmr
                                have hsz := congrArg sz hm_eq; simp at hsz; omega
                        · exact no_selfL_pair hcq2
                      · rcases hcq2 with heq2 | hcq2
                        · injection heq2 with ht_eq ho_eq
                          subst ht_eq; subst ho_eq
                          -- hbq2 : Code (p m b) m o, h3 : Code o (p m b) b
                          rcases code_unfold h3 with ⟨_, _, hmo_step, _, _⟩
                          rcases code_inv hbq2 with ⟨_, Am2, r1, Cm2, hm_def, _, hbr1, hcr1⟩
                          rcases hbr1 with rfl | hbr1
                          · rcases hcr1 with heq3 | hcr1
                            · have h1' := congrArg sz heq3; have h2' := congrArg sz hm_def
                              simp at h1' h2'; omega
                            · exact no_selfL_pair hcr1
                          · rcases hcr1 with rfl | hcr1
                            · have hr1b : r1 = b := code_unique hbr1 h3
                              rw [hr1b] at hm_def
                              rcases step_R_props (hm_def ▸ hmo_step) with ⟨_, hch⟩
                              rcases hch o b rfl with ⟨hlt, _⟩; omega
                            · have hr1b : r1 = b := code_unique hbr1 h3
                              rw [hr1b] at hcr1
                              rcases dbl_raw h3 hcr1 with ⟨At3, hAt3⟩
                              injection hAt3 with _ hb_eq
                              have hsz := congrArg sz hb_eq; simp at hsz; omega
                        · rcases dbl_raw hbq2 hcq2 with ⟨Am2, hAm2⟩
                          have hsz := congrArg sz hAm2; simp at hsz; omega
                    · -- HH: hbq : Code m (p t (p t o)) q, hcq : Code m q (p m (p m b))
                      rcases dbl_raw hbq hcq with ⟨AR, hAR⟩
                      injection hAR with _ hto_eq
                      injection hto_eq with hqt ho_eq
                      subst hqt; subst ho_eq
                      -- h3 : Code (p t m) t b, hcq : Code m t (p m (p m b))!
                      rcases code_inv h3 with ⟨_, At, _, Ct, ht_eq, _, _, _⟩
                      rcases code_shift_self_shape ht_eq h3 with ⟨r, hm_eq, _, hbr_Ct⟩
                      have hsb_Ct := sz_bound hbr_Ct
                      rcases code_unfold (ht_eq ▸ hcq) with ⟨_, w, _, hbw, hcw⟩
                      rcases hcw with heq2 | hcw
                      · have hsz := congrArg sz heq2; have hszm := congrArg sz hm_eq
                        simp at hsz hszm hsb_Ct; omega
                      · rcases hbw with rfl | hbw
                        · exact no_selfL_pair hcw
                        · rcases dbl_raw hbw hcw with ⟨Am2, hAm2⟩
                          have hsz := congrArg sz hAm2; simp at hsz; omega
                · -- sz j' > sz (p m (p m b)): Sq2(j', p t (p t o), R(x)) is HH!
                  rcases code_unfold (hx_eq ▸ hRxj) with ⟨_, r, _, hbr, hcr⟩
                  rcases hcr with heq | hcr
                  · have hsz := congrArg sz heq; simp at hsz hj_le; omega
                  · rcases hbr with rfl | hbr
                    · exact no_selfL_pair hcr
                    · rcases dbl_raw hbr hcr with ⟨AR, hAR⟩
                      injection hAR with _ hto_eq
                      injection hto_eq with htr ho_eq
                      subst htr; subst ho_eq
                      -- h3 : Code (p t j') t b, hcr : Code j' t (p m (p m b))!
                      rcases code_inv h3 with ⟨_, At, _, Ct, ht_eq, _, _, _⟩
                      rcases code_shift_self_shape ht_eq h3 with ⟨r2, hj_eq, _, hbr_Ct⟩
                      exact no_code_dbl_on_shift ht_eq hbr_Ct (hj_eq ▸ hcr)
              have hCs1 : Cs1 = p (p t (p t o)) (p (p t (p t o)) x) := by
                rcases hbj with rfl | hbj
                · rcases hcj with rfl | hcj
                  · rfl
                  · exact False.elim (no_selfL_pair hcj)
                · exact False.elim (hno_Ra_x hbj)
              subst hCs1; subst hs1_eq
              have hx_lt_s1 : sz x < sz (p As1 (p (p t (p t o)) (p (p t (p t o)) x))) := by
                simp; omega
              have ho_lt_s1 : sz o < sz (p As1 (p (p t (p t o)) (p (p t (p t o)) x))) := by
                simp at hx_le ⊢; omega
              have hAa_B : BoundR Aa (p As1 (p (p t (p t o)) (p (p t (p t o)) x))) :=
                boundR_step hAa_step ho_lt_s1
              have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B hx_lt_s1
              subst hAa_eq
              rcases step_R_props hAa_step with ⟨_, hch⟩
              rcases hch (p t (p t o)) (p (p t (p t o)) x) rfl with ⟨hlt, _⟩
              simp at hlt; omega

-- Helper: Code t o k forbids Code o (p t k) t (4 lines!)
theorem no_code_on_hr_out {t o k : T} (h1 : Code t o k) (h2 : Code o (p t k) t) : False := by
  rcases code_unfold h2 with ⟨_, w, _, hbw, hcw⟩
  rcases hbw with rfl | hbw
  · rcases hcw with heq | hcw
    · have hsb := sz_bound h1; have hsz := congrArg sz heq; simp at hsz hsb; omega
    · exact no_selfL_pair hcw
  · rcases hcw with heq | hcw
    · have hwk : w = k := code_unique hbw h1
      subst hwk; have hsz := congrArg sz heq; simp at hsz; omega
    · have hwk : w = k := code_unique hbw h1
      subst hwk; exact no_selfR hcw

-- Helper: Code t o k ∧ Code t k Cb forbids Code o Cb t (5 lines!)
theorem no_code_on_hh_out {t o k Cb : T}
    (h1 : Code t o k) (h2 : Code t k Cb) (h3 : Code o Cb t) : False := by
  rcases dbl_raw h1 h2 with ⟨Ao, hAo⟩
  have hsb := sz_bound h2
  rcases code_inv h3 with ⟨_, A1, w, C1, hCb_eq, _, hbw, hcw⟩
  rcases hbw with rfl | hbw
  · rcases hcw with heq | hcw
    · have h1' := congrArg sz heq; have h2' := congrArg sz hAo; have h3' := congrArg sz hCb_eq
      simp at h1' h2' h3' hsb; omega
    · exact no_selfL_pair hcw
  · rcases hcw with rfl | hcw
    · have hwk : w = k := code_unique hbw h1
      subst hwk
      have h3' := congrArg sz hCb_eq; simp at h3' hsb; omega
    · have hwk : w = k := code_unique hbw h1
      subst hwk
      have hC1 : C1 = Cb := code_unique hcw h2
      have h3' := congrArg sz hCb_eq; rw [hC1] at h3'; simp at h3'; omega

-- Helper: Code t (p o t) (p t o) — wait, Code (p t b) (p b t) r with b = p t t is impossible
theorem no_code_swap_pair_tt {t r : T} (h : Code (p t (p t t)) (p (p t t) t) r) : False := by
  rcases code_unfold h with ⟨_, m, _, hbm, hcm⟩
  rcases hbm with rfl | hbm
  · rcases hcm with heq | hcm
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hcm
  · rcases hcm with rfl | hcm
    · exact no_small_on_pair hbm (by simp; omega) (by simp; omega)
    · rcases dbl_raw hbm hcm with ⟨At, hAt⟩
      injection hAt with _ hR_eq
      injection hR_eq with hmt ht_eq
      subst hmt; have hsz := congrArg sz ht_eq; simp at hsz; omega

-- Module 4: no_d_hit_HR_hit_rr (Case II-B1):
--   Code z (p Ay (p b (p b x))) a ∧ Code x (p Ay (p b (p b x))) b ∧ Code a (p x b) o → False!
theorem no_d_hit_HR_hit_rr {x z a b o Ay : T}
    (hz : Code z (p Ay (p b (p b x))) a)
    (hb : Code x (p Ay (p b (p b x))) b)
    (hd : Code a (p x b) o) : False := by
  rcases code_unfold hd with ⟨u, t, h1, h2, h3⟩
  rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
  rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
  -- First show a ≠ b!
  have hab : a ≠ b := by
    intro hEq; subst hEq
    rcases h2 with rfl | h2
    · rcases h3 with heq | h3
      · have hsz := congrArg sz heq; simp at hsz; omega
      · exact no_selfL_pair h3
    · rcases h3 with heq | h3
      · exact no_selfL_pair (heq ▸ h2)
      · exact no_row_2cyc h2 h3
  -- Therefore (hbk, hck) MUST be HH: Code a z k ∧ Code a k (p b (p b x))!
  rcases hbk with rfl | hbk
  · rcases hck with heq | hck
    · injection heq with hba _; exact hab hba.symm
    · exact no_selfL_pair hck
  · rcases hck with heq | hck
    · injection heq with hba _; exact hab hba.symm
    · -- Now hbk : Code a z k, hck : Code a k (p b (p b x))!
      -- Unfold hck : Code a k (p b (p b x)) to rule out RR and prove sz a > sz (p b (p b x))!
      rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
      have hno_Ay_k_rr : ∀ (hCk : Ck = p (p b (p b x)) (p (p b (p b x)) a)), False := by
        intro hCk
        have ha_lt_k : sz a < sz k := by
          have hsz := congrArg sz hk_eq; rw [hCk] at hsz; simp at hsz; omega
        have hx_lt_k : sz x < sz k := by
          have hsz := congrArg sz hk_eq; rw [hCk] at hsz; simp at hsz; omega
        have hAy_B : BoundR Ay k := boundR_step hAy_x hx_lt_k
        have hAy_eq : Ay = k := super_zeus hbk hck hAy_z hAy_B ha_lt_k
        subst hAy_eq
        rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
        rcases hch (p b (p b x)) (p (p b (p b x)) a) hCk with ⟨hlt, _⟩
        simp at hlt; omega
      -- So hbj must be Code (p b (p b x)) a j, and sz a > sz (p b (p b x))!
      have hbj_code : Code (p b (p b x)) a j := by
        rcases hbj with rfl | hbj
        · rcases hcj with rfl | hcj
          · exact False.elim (hno_Ay_k_rr rfl)
          · exact False.elim (no_selfL_pair hcj)
        · exact hbj
      have ha_gt_P : sz (p b (p b x)) < sz a := by
        rcases hcj with rfl | hcj
        · by_cases hak : sz a < sz k
          · have hx_lt_k : sz x < sz k := by
              have hsz := congrArg sz hk_eq; simp at hsz; omega
            have hAy_B : BoundR Ay k := boundR_step hAy_x hx_lt_k
            have hAy_eq : Ay = k := super_zeus hbk hck hAy_z hAy_B hak
            subst hAy_eq
            rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
            rcases hch (p b (p b x)) j rfl with ⟨hlt, _⟩
            simp at hlt; omega
          · have hsb := sz_bound hck; omega
        · rcases dbl_raw hbj_code hcj with ⟨Aa, hAa⟩
          have hsz := congrArg sz hAa; simp at hsz ⊢; omega
      -- Since sz a > sz (p b (p b x)) > max (sz b) (sz x):
      -- (h2, h3) cannot be RR, and h1 must be Code u a x!
      rcases h1 with heq1 | h1
      · have hsz := congrArg sz heq1; simp at hsz ha_gt_P; omega
      · rcases h2 with rfl | h2
        · rcases h3 with heq2 | h3
          · have hsz := congrArg sz heq2; simp at hsz ha_gt_P; omega
          · exact no_selfL_pair h3
        · -- Now split on hcj (HH vs HR of Code a k (p b (p b x)))!
          rcases hcj with rfl | hcj
          · -- HR of Code a k P: hbj_code : Code (p b (p b x)) a j, h2 : Code o a t, h1 : Code u a x!
            rcases h3 with rfl | h3
            · -- (h2, h3) = HR: b = p o t!
              rcases code_inv h2 with ⟨w2, Aa, r0, Ra, ha_eq, hAa_step, hbr0, hcr0⟩
              have hRa_lt_P : sz Ra < sz (p (p o t) (p (p o t) x)) := by
                rcases hbr0 with rfl | hbr0
                · rcases hcr0 with rfl | hcr0
                  · simp; omega
                  · exact False.elim (no_selfL_pair hcr0)
                · rcases hcr0 with rfl | hcr0
                  · have hsb := sz_bound hbr0; simp at hsb ⊢; omega
                  · rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
                    have hsb := sz_bound hcr0; have hsz := congrArg sz hAo
                    simp at hsz hsb ⊢; omega
              -- Unfold hbj_code : Code (p b (p b x)) (p Aa Ra) j!
              rcases code_unfold (ha_eq ▸ hbj_code) with ⟨_, q, _, hbq, hcq⟩
              rcases hbq with rfl | hbq
              · rcases hcq with heq | hcq
                · have hsz := congrArg sz heq; simp at hsz hRa_lt_P; omega
                · exact no_selfL_pair hcq
              · rcases hcq with heq | hcq
                · -- HR of hbj_code: Ra = p j q, hbq : Code j (p b (p b x)) q!
                  rcases hbr0 with rfl | hbr0
                  · rcases hcr0 with rfl | hcr0
                    · -- Ra = p t (p t o) => j = t, q = p t o!
                      injection heq with htj hq_eq
                      subst htj; subst hq_eq
                      -- hbq : Code t (p (p o t) (p (p o t) x)) (p t o)!
                      rcases code_unfold hbq with ⟨_, v, _, hbv, hcv⟩
                      rcases hbv with rfl | hbv
                      · rcases hcv with heq2 | hcv
                        · -- p (p o t) x = p (p t o) (p (p t o) t) => o = t, x = p (p t t) t!
                          injection heq2 with hbt hx_eq2
                          injection hbt with hot _
                          subst o; subst hx_eq2
                          -- h1 : Code u (p Aa (p t (p t t))) (p (p t t) t)
                          rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
                          rcases hcs1 with heq3 | hcs1
                          · have hsz := congrArg sz heq3; simp at hsz; omega
                          · rcases hbs1 with rfl | hbs1
                            · exact no_selfL_pair hcs1
                            · rcases code_inv hcs1 with ⟨_, As1, r1, Cs1, hs1_eq, _, hbr1, hcr1⟩
                              have hCs1 : Cs1 = p (p t (p t t)) (p (p t (p t t)) (p (p t t) t)) := by
                                rcases hbr1 with rfl | hbr1
                                · rcases hcr1 with rfl | hcr1
                                  · rfl
                                  · exact False.elim (no_selfL_pair hcr1)
                                · exact False.elim (no_code_swap_pair_tt hbr1)
                              subst hCs1; subst hs1_eq
                              have hlt1 : sz (p (p t t) t) < sz (p As1 (p (p t (p t t)) (p (p t (p t t)) (p (p t t) t)))) := by
                                simp; omega
                              have hAa_B : BoundR Aa (p As1 (p (p t (p t t)) (p (p t (p t t)) (p (p t t) t)))) :=
                                boundR_step hAa_step (by simp; omega)
                              have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B hlt1
                              subst hAa_eq
                              rcases step_R_props hAa_step with ⟨_, hch⟩
                              rcases hch (p t (p t t)) (p (p t (p t t)) (p (p t t) t)) rfl with ⟨hlt, _⟩
                              simp at hlt; omega
                        · exact no_selfL_pair hcv
                      · rcases hcv with heq2 | hcv
                        · -- hbv : Code (p t o) t v, p (p o t) x = p (p t o) v => o = t, v = x!
                          injection heq2 with hbt hvx
                          injection hbt with hot _
                          subst o; subst hvx
                          -- hbv : Code (p t t) t x => code_shift_self_shape gives sz x < sz t!
                          have hx_lt_t : sz x < sz t := by
                            rcases code_inv hbv with ⟨_, At, _, Ct, ht_eq, _, _, _⟩
                            rcases code_shift_self_shape ht_eq hbv with ⟨r1, ht_eq2, _, _⟩
                            have hsz := congrArg sz ht_eq2; simp at hsz; omega
                          -- Unfold h1 : Code u (p Aa (p t (p t t))) x!
                          rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
                          rcases hbs1 with rfl | hbs1
                          · rcases hcs1 with heq3 | hcs1
                            · injection heq3 with htx _; subst htx; omega
                            · exact no_selfL_pair hcs1
                          · rcases hcs1 with heq3 | hcs1
                            · injection heq3 with htx _; subst htx; omega
                            · have hsb_s1 := sz_bound hcs1
                              have hs1_gt : sz (p t (p t t)) < sz s1 := by simp at hsb_s1 ⊢; omega
                              have hAa_B : BoundR Aa s1 := boundR_step hAa_step (by simp at hs1_gt; omega)
                              have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B (by simp at hs1_gt; omega)
                              subst hAa_eq
                              rcases code_inv hcs1 with ⟨_, As1, q1, Cs1, hs1_eq, _, hbq1, hcq1⟩
                              rcases hbq1 with rfl | hbq1
                              · rcases hcq1 with rfl | hcq1
                                · rcases step_R_props (hs1_eq ▸ hAa_step) with ⟨_, hch⟩
                                  rcases hch (p t (p t t)) (p (p t (p t t)) x) rfl with ⟨hlt, _⟩
                                  simp at hlt; omega
                                · exact no_selfL_pair hcq1
                              · rcases hcq1 with rfl | hcq1
                                · rcases step_R_props (hs1_eq ▸ hAa_step) with ⟨_, hch⟩
                                  rcases hch (p t (p t t)) q1 rfl with ⟨hlt, _⟩
                                  simp at hlt; omega
                                · rcases dbl_raw hbq1 hcq1 with ⟨Ax2, hAx2⟩
                                  have hsz := congrArg sz hAx2; simp at hsz; omega
                        · rcases dbl_raw hbv hcv with ⟨At2, hAt2⟩
                          have hsb := sz_bound hcv
                          have hsz := congrArg sz hAt2; simp at hsz hsb; omega
                    · exact no_selfL_pair hcr0
                  · rcases hcr0 with rfl | hcr0
                    · -- Ra = p t r0 => j = t, q = r0, hbq : Code t (p (p o t) (p (p o t) x)) r0!
                      injection heq with htj hq_eq
                      subst htj; subst hq_eq
                      have hsb := sz_bound hbr0
                      exact no_small_on_dblR hbq (by simp; omega) (by simp at hsb ⊢; omega)
                    · -- HH on h2: sz Ra < sz o < sz (p o t)!
                      rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
                      have hsb := sz_bound hcr0
                      have hsz1 := congrArg sz hAo; have hsz2 := congrArg sz heq
                      simp at hsz1 hsz2 hsb
                      exact no_small_on_dblR hbq (by simp; omega) (by simp; omega)
                · -- HH of hbj_code: hbq : Code j (p b (p b x)) q, hcq : Code j q Ra!
                  rcases dbl_raw hbq hcq with ⟨AP, hAP⟩
                  injection hAP with _ hbx_eq
                  injection hbx_eq with hqb hx_bj
                  subst hqb; subst hx_bj
                  -- Now hcq : Code j (p o t) Ra, and x = p (p o t) j!
                  -- First prove sz Ra < sz (p (p o t) j) and ¬ Code Ra (p (p o t) j) w!
                  have hRa_lt_x : sz Ra < sz (p (p o t) j) := by
                    have hsb := sz_bound hcq; simp at hsb ⊢; omega
                  have hno_Ra_x : ∀ {w}, Code Ra (p (p o t) j) w → False := by
                    intro w hRaw
                    rcases code_unfold hcq with ⟨_, v, hjo_step, hbv, hcv⟩
                    rcases hbv with rfl | hbv
                    · rcases hcv with heq2 | hcv
                      · rcases hbr0 with rfl | hbr0
                        · rcases hcr0 with rfl | hcr0
                          · have hsz := congrArg sz heq2; simp at hsz; omega
                          · exact no_selfL_pair hcr0
                        · rcases hcr0 with rfl | hcr0
                          · have hsz := congrArg sz heq2; simp at hsz; omega
                          · rcases dbl_raw hbr0 hcr0 with ⟨Ao, hAo⟩
                            rcases step_R_props (hAo ▸ hjo_step) with ⟨_, hch⟩
                            rcases hch r0 (p r0 t) rfl with ⟨_, hlt⟩
                            have hsz := congrArg sz heq2; simp at hsz hlt; omega
                      · exact no_selfL_pair hcv
                    · rcases hcv with heq2 | hcv
                      · rcases code_unfold hRaw with ⟨_, _, hRab_step, _, _⟩
                        rcases step_R_props hRab_step with ⟨_, hch⟩
                        rcases hch Ra v heq2 with ⟨hlt, _⟩; omega
                      · exact no_code_on_shift_dbl hbv hcv hRaw
                  -- Unfold h1 : Code u (p Aa Ra) (p (p o t) j) -> HH -> super_zeus -> contradiction!
                  rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
                  rcases hcs1 with heq2 | hcs1
                  · have hsz := congrArg sz heq2; simp at hsz hRa_lt_x; omega
                  · rcases hbs1 with rfl | hbs1
                    · exact no_selfL_pair hcs1
                    · rcases code_inv hcs1 with ⟨_, As1, w, Cs1, hs1_eq, _, hbw, hcw⟩
                      have hCs1 : Cs1 = p Ra (p Ra (p (p o t) j)) := by
                        rcases hbw with rfl | hbw
                        · rcases hcw with rfl | hcw
                          · rfl
                          · exact False.elim (no_selfL_pair hcw)
                        · exact False.elim (hno_Ra_x hbw)
                      subst hCs1; subst hs1_eq
                      have hx_lt_s1 : sz (p (p o t) j) < sz (p As1 (p Ra (p Ra (p (p o t) j)))) := by
                        simp; omega
                      have ho_lt_s1 : sz o < sz (p As1 (p Ra (p Ra (p (p o t) j)))) := by
                        simp; omega
                      have hAa_B : BoundR Aa (p As1 (p Ra (p Ra (p (p o t) j)))) :=
                        boundR_step hAa_step ho_lt_s1
                      have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B hx_lt_s1
                      subst hAa_eq
                      rcases step_R_props hAa_step with ⟨_, hch⟩
                      rcases hch Ra (p Ra (p (p o t) j)) rfl with ⟨_, hlt⟩
                      simp at hlt; omega
            · -- (h2, h3) = HH: h2 : Code o a t, h3 : Code o t b!
              rcases dbl_raw h2 h3 with ⟨Aa, ha_eq⟩
              rcases code_unfold (ha_eq ▸ h2) with ⟨_, _, hAa_step, _, _⟩
              have hsb3 := sz_bound h3
              by_cases hx_le : sz x ≤ sz (p t (p t o))
              · have hxt : x = t := zeus h2 h3 h1 hx_le
                subst hxt
                by_cases hj_le : sz j ≤ sz (p x (p x o))
                · have hjx : j = x := zeus h2 h3 hbj_code hj_le
                  subst hjx
                  rcases code_unfold (ha_eq ▸ hbj_code) with ⟨_, m, _, hbm, hcm⟩
                  rcases hbm with rfl | hbm
                  · rcases hcm with heq | hcm
                    · injection heq with _ hr; injection hr with _ hEq
                      subst hEq
                      rcases code_inv h3 with ⟨_, _, q, Cx, hx_eq, _, hbq, hcq⟩
                      rcases hbq with rfl | hbq
                      · rcases hcq with heq2 | hcq
                        · have hsz1 := congrArg sz hx_eq; have hsz2 := congrArg sz heq2
                          simp at hsz1 hsz2; omega
                        · exact no_selfL_pair hcq
                      · exact no_code_on_pair_selfL hbq
                    · exact no_selfL_pair hcm
                  · exact no_code_on_dbl hbm
                · rcases code_unfold (ha_eq ▸ hbj_code) with ⟨_, s, _, hbs, hcs⟩
                  rcases hcs with heq | hcs
                  · have hsz := congrArg sz heq; simp at hsz hj_le; omega
                  · rcases hbs with rfl | hbs
                    · exact no_selfL_pair hcs
                    · rcases dbl_raw hbs hcs with ⟨AP, hAP⟩
                      injection hAP with _ hbx_eq
                      injection hbx_eq with _ hx_eq2
                      have hsz := congrArg sz hx_eq2; simp at hsz hj_le; omega
              · -- sz x > sz (p t (p t o))!
                by_cases hj_le : sz j ≤ sz (p t (p t o))
                · have hjt : j = t := zeus h2 h3 hbj_code hj_le
                  subst hjt
                  rcases code_unfold (ha_eq ▸ hbj_code) with ⟨_, m, _, hbm, hcm⟩
                  rcases hbm with rfl | hbm
                  · rcases hcm with heq | hcm
                    · have hsz := congrArg sz heq; simp at hsz hx_le; omega
                    · exact no_selfL_pair hcm
                  · rcases hcm with heq | hcm
                    · injection heq with _ hm_eq; subst hm_eq
                      rcases code_unfold hbm with ⟨_, q, _, hbq, hcq⟩
                      rcases hbq with rfl | hbq
                      · rcases hcq with heq2 | hcq
                        · injection heq2 with _ hx_eq2
                          have hsz := congrArg sz hx_eq2; simp at hsz hx_le; omega
                        · exact no_selfL_pair hcq
                      · rcases hcq with heq2 | hcq
                        · injection heq2 with hb_eq hqx
                          subst hb_eq; subst hqx
                          have hsb := sz_bound hbq; simp at hsb hx_le; omega
                        · rcases dbl_raw hbq hcq with ⟨At2, hAt2⟩
                          have hsb := sz_bound hcq; have hsz := congrArg sz hAt2
                          simp at hsz hsb hx_le; omega
                    · rcases dbl_raw hbm hcm with ⟨AP, hAP⟩
                      injection hAP with _ hbx_eq
                      injection hbx_eq with hmb _
                      subst hmb
                      have hsb := sz_bound hcm; simp at hsb hsb3; omega
                · -- sz j > sz (p t (p t o))!
                  rcases code_unfold (ha_eq ▸ hbj_code) with ⟨_, s, _, hbs, hcs⟩
                  rcases hcs with heq | hcs
                  · have hsz := congrArg sz heq; simp at hsz hj_le; omega
                  · rcases hbs with rfl | hbs
                    · exact no_selfL_pair hcs
                    · rcases dbl_raw hbs hcs with ⟨AP, hAP⟩
                      injection hAP with _ hbx_eq
                      injection hbx_eq with hsb_eq hx_eq2
                      subst hsb_eq; subst hx_eq2
                      -- hcs : Code j b (p t (p t o)) with sz b < sz (p t (p t o)) < sz j!
                      have hb_lt_R : sz b < sz (p t (p t o)) := by simp at hsb3 ⊢; omega
                      have hno_R_x : ∀ {w}, Code (p t (p t o)) (p b j) w → False := by
                        intro w hRw
                        rcases code_inv hcs with ⟨_, Ab, m, Cb, hb_eq, _, hbm, hcm⟩
                        rcases hcm with heq2 | hcm
                        · have h1' := congrArg sz heq2; have h2' := congrArg sz hb_eq
                          simp at h1' h2' hb_lt_R; omega
                        · rcases hbm with rfl | hbm
                          · exact no_selfL_pair hcm
                          · exact no_code_on_shift_dbl hbm hcm hRw
                      rcases code_unfold (ha_eq ▸ h1) with ⟨w1, s1, hAa_u, hbs1, hcs1⟩
                      rcases hcs1 with heq2 | hcs1
                      · have hsz := congrArg sz heq2; simp at hsz hj_le; omega
                      · rcases hbs1 with rfl | hbs1
                        · exact no_selfL_pair hcs1
                        · rcases code_inv hcs1 with ⟨_, As1, w, Cs1, hs1_eq, _, hbw, hcw⟩
                          have hCs1 : Cs1 = p (p t (p t o)) (p (p t (p t o)) (p b j)) := by
                            rcases hbw with rfl | hbw
                            · rcases hcw with rfl | hcw
                              · rfl
                              · exact False.elim (no_selfL_pair hcw)
                            · exact False.elim (hno_R_x hbw)
                          subst hCs1; subst hs1_eq
                          have hx_lt_s1 : sz (p b j) < sz (p As1 (p (p t (p t o)) (p (p t (p t o)) (p b j)))) := by
                            simp; omega
                          have ho_lt_s1 : sz o < sz (p As1 (p (p t (p t o)) (p (p t (p t o)) (p b j)))) := by
                            simp; omega
                          have hAa_B : BoundR Aa (p As1 (p (p t (p t o)) (p (p t (p t o)) (p b j)))) :=
                            boundR_step hAa_step ho_lt_s1
                          have hAa_eq := super_zeus hbs1 hcs1 hAa_u hAa_B hx_lt_s1
                          subst hAa_eq
                          rcases step_R_props hAa_step with ⟨_, hch⟩
                          rcases hch (p t (p t o)) (p (p t (p t o)) (p b j)) rfl with ⟨hlt, _⟩
                          simp at hlt; omega
          · -- HH of Code a k P: hbj_code : Code (p b (p b x)) a j, hcj : Code (p b (p b x)) j Ck!
            rcases dbl_raw hbj_code hcj with ⟨Aa, ha_eq⟩
            rcases h3 with rfl | h3
            · -- (h2, h3) = HR: b = p o t, so sz o < sz b < sz P and sz t < sz b < sz P!
              have htj : t = j := zeus hbj_code hcj h2 (by simp; omega)
              subst htj
              rcases code_unfold (ha_eq ▸ h2) with ⟨_, m, _, hbm, hcm⟩
              rcases hbm with rfl | hbm
              · rcases hcm with heq | hcm
                · injection heq with _ hr; injection hr with _ hoP
                  have hsz := congrArg sz hoP; simp at hsz; omega
                · exact no_selfL_pair hcm
              · rcases hcm with heq | hcm
                · injection heq with _ hm_eq; subst hm_eq
                  have hsb := sz_bound hbm; simp at hsb; omega
                · rcases dbl_raw hbm hcm with ⟨Ao, hAo⟩
                  have hsb := sz_bound hcm; have hsz := congrArg sz hAo; simp at hsz hsb; omega
            · -- (h2, h3) = HH: h2 : Code o a t, h3 : Code o t b!
              rcases dbl_raw h2 h3 with ⟨Aa2, ha_eq2⟩
              have h := ha_eq.symm.trans ha_eq2
              injection h with _ hR_eq
              injection hR_eq with hjt hR2
              injection hR2 with _ hPo
              subst hjt; subst hPo
              have hxt : x = j := zeus h2 h3 h1 (by simp; omega)
              subst hxt
              -- Now h3 : Code (p b (p b x)) x b!
              rcases code_inv h3 with ⟨_, Ax, q, Cx, hx_eq, _, hbq, hcq⟩
              rcases hbq with rfl | hbq
              · rcases hcq with heq | hcq
                · have h1' := congrArg sz heq; have h2' := congrArg sz hx_eq; simp at h1' h2'; omega
                · exact no_selfL_pair hcq
              · exact no_selfL_pair hbq

-- Module 5: no_code_chain_bc: Code x b c → Code b c o → False (ALL of Case 3 with a = b!!)
theorem no_code_chain_bc {x b c o : T} (h1 : Code x b c) (h2 : Code b c o) : False := by
  by_cases hcb : sz b ≤ sz c
  · -- Growing Code x b c: sz c ≥ sz b!
    rcases code_inv h1 with ⟨_, Ab, _, Cb, hb_eq, _, _, _⟩
    subst hb_eq
    rcases grow_code_shape h1 hcb with ⟨_, hc_b⟩
    rcases code_inv hc_b with ⟨_, A2, r, C2, hAb_eq, _, hbr, hcr⟩
    have hCb_c_r : Code Cb c r := by
      rcases hbr with rfl | hbr
      · rcases hcr with heq | hcr
        · have h1' := congrArg sz heq; have h2' := congrArg sz hAb_eq; simp at h1' h2' hcb; omega
        · exact False.elim (no_selfL_pair hcr)
      · exact hbr
    -- Unfold h2 : Code (p Ab Cb) c o!
    rcases code_inv h2 with ⟨_, Ac, t, Cc, hc_eq, _, hbt, hct⟩
    rcases step_R_props (hc_eq ▸ Or.inr h1) with ⟨_, hCc_ch⟩
    rcases hbt with rfl | hbt
    · rcases hct with rfl | hct
      · rcases hCc_ch o (p o (p Ab Cb)) rfl with ⟨_, hlt⟩
        simp at hlt; omega
      · exact no_selfL_pair hct
    · rcases hct with rfl | hct
      · -- HR of h2: Cc = p o t, hbt : Code o (p Ab Cb) t!
        rcases code_unfold (hc_eq ▸ hCb_c_r) with ⟨_, m, _, hbm, hcm⟩
        rcases hbm with rfl | hbm
        · rcases hcm with heq | hcm
          · injection heq with hor ht_eq
            subst hor; subst ht_eq
            rcases code_unfold hbt with ⟨_, k, _, hbk, hck⟩
            rcases hck with heq2 | hck
            · have hsz := congrArg sz heq2; simp at hsz; omega
            · rcases hbk with rfl | hbk
              · exact no_selfL_pair hck
              · rcases dbl_raw hbk hck with ⟨Ar, hAr⟩
                have hsz := congrArg sz hAr; simp at hsz; omega
          · exact no_selfL_pair hcm
        · rcases hcm with heq | hcm
          · injection heq with hor htm
            subst hor; subst htm
            -- hbt : Code r (p Ab Cb) t, hbm : Code r Cb t!
            rcases code_unfold hbt with ⟨_, q, _, hbq, hcq⟩
            rcases hbq with rfl | hbq
            · rcases hcq with rfl | hcq
              · exact no_code_on_dbl hbm
              · exact no_selfL_pair hcq
            · rcases hcq with rfl | hcq
              · exact no_code_on_hr_out hbq hbm
              · exact no_code_on_hh_out hbq hcq hbm
          · rcases dbl_raw hbm hcm with ⟨ACb, hACb⟩
            have hsb := sz_bound hcm
            rcases code_unfold hbt with ⟨_, j, _, hbj, hcj⟩
            rcases hbj with rfl | hbj
            · rcases hcj with heq | hcj
              · have h := hACb.symm.trans heq
                injection h with _ hR_eq
                injection hR_eq with hmt ho_eq
                subst hmt; subst ho_eq; simp at hsb; omega
              · exact no_selfL_pair hcj
            · rcases hcj with heq | hcj
              · have h := hACb.symm.trans heq
                injection h with _ hj_eq; subst hj_eq
                have hsb2 := sz_bound hbj; simp at hsb2 hsb; omega
              · rcases dbl_raw hbj hcj with ⟨Ao2, hAo2⟩
                have hsb2 := sz_bound hcj
                have hsz1 := congrArg sz hAo2; have hsz2 := congrArg sz hACb
                simp at hsz1 hsz2 hsb hsb2; omega
      · -- HH of h2: hbt : Code o (p Ab Cb) t, hct : Code o t Cc!
        rcases dbl_raw hbt hct with ⟨Ab2, hAb2⟩
        injection hAb2 with _ hCb_eq
        subst hCb_eq
        have hsb_Cc := sz_bound hct
        rcases code_unfold (hc_eq ▸ hCb_c_r) with ⟨_, m, _, hbm, hcm⟩
        rcases hbm with rfl | hbm
        · rcases hcm with heq | hcm
          · have hsz := congrArg sz heq; simp at hsz hsb_Cc; omega
          · exact no_selfL_pair hcm
        · rcases hcm with rfl | hcm
          · rcases code_unfold hbm with ⟨_, j, _, hbj, hcj⟩
            rcases hbj with rfl | hbj
            · rcases hcj with heq | hcj
              · injection heq with hmt ho_eq
                subst hmt; subst ho_eq; simp at hsb_Cc; omega
              · exact no_selfL_pair hcj
            · rcases hcj with heq | hcj
              · injection heq with hmt hjo
                subst hmt; subst hjo
                have hsb2 := sz_bound hbj; simp at hsb2 hsb_Cc; omega
              · rcases dbl_raw hbj hcj with ⟨Ar2, hAr2⟩
                have hsb2 := sz_bound hcj
                have hsz := congrArg sz hAr2; simp at hsz hsb2 hsb_Cc; omega
          · rcases dbl_raw hbm hcm with ⟨ACb, hACb⟩
            injection hACb with _ hto_eq
            injection hto_eq with hmt ho_eq
            subst hmt; subst ho_eq
            exact no_code_shift_and_right hct hcm
  · -- Shrinking Code x b c: sz c < sz b!
    rcases code_inv h2 with ⟨w2, Ac, t, Cc, hc_eq, hAc_step, hbt, hct⟩
    rcases hbt with rfl | hbt
    · rcases hct with heq | hct
      · have h1' := congrArg sz heq; have h2' := congrArg sz hc_eq; simp at h1' h2' hcb; omega
      · exact no_selfL_pair hct
    · rcases hct with rfl | hct
      · -- Subcase 2A: Cc = p o t, hbt : Code o b t!
        subst hc_eq
        rcases code_inv h1 with ⟨wx, Ab, j, Cb, hb_eq, hAb_x, hbj, hcj⟩
        rcases code_unfold (hb_eq ▸ hbt) with ⟨wo, k, hAb_o, hbk, hck⟩
        rcases hbk with rfl | hbk
        · rcases hck with rfl | hck
          · -- B2-RR: Cb = p t (p t o)!
            rcases hbj with rfl | hbj
            · rcases hcj with heq | hcj
              · injection heq with hct_eq _; have hsz := congrArg sz hct_eq; simp at hsz; omega
              · exact no_selfL_pair hcj
            · rcases hcj with heq | hcj
              · injection heq with hct_eq _; have hsz := congrArg sz hct_eq; simp at hsz; omega
              · -- hbj : Code (p Ac (p o t)) x j, hcj : Code (p Ac (p o t)) j (p t (p t o))!
                rcases code_inv hcj with ⟨_, Aj, v, Cj, hj_eq, _, hbv, hcv⟩
                have hno_Cb_c : ∀ {v'}, Code (p t (p t o)) (p Ac (p o t)) v' → False := by
                  intro v' hCbc
                  rcases code_unfold hCbc with ⟨_, w, _, hbw, hcw⟩
                  rcases hbw with rfl | hbw
                  · rcases hcw with heq | hcw
                    · injection heq with _ ht_eq
                      have hsz := congrArg sz ht_eq; simp at hsz; omega
                    · exact no_selfL_pair hcw
                  · rcases hcw with heq | hcw
                    · injection heq with hvo hwt; subst hvo; subst hwt
                      exact no_code_on_dbl hbw
                    · rcases dbl_raw hbw hcw with ⟨ACb, hACb⟩
                      injection hACb with _ hto_eq
                      injection hto_eq with hwt ho_eq
                      subst hwt; subst ho_eq
                      have hsb := sz_bound hcw; simp at hsb; omega
                have hCj : Cj = p (p t (p t o)) (p (p t (p t o)) (p Ac (p o t))) := by
                  rcases hbv with rfl | hbv
                  · rcases hcv with rfl | hcv
                    · rfl
                    · exact False.elim (no_selfL_pair hcv)
                  · exact False.elim (hno_Cb_c hbv)
                subst hCj; subst hj_eq
                have hc_lt_j : sz (p Ac (p o t)) < sz (p Aj (p (p t (p t o)) (p (p t (p t o)) (p Ac (p o t))))) := by
                  simp; omega
                have ho_lt_j : sz o < sz (p Aj (p (p t (p t o)) (p (p t (p t o)) (p Ac (p o t))))) := by
                  simp; omega
                have hAb_B : BoundR Ab (p Aj (p (p t (p t o)) (p (p t (p t o)) (p Ac (p o t))))) :=
                  boundR_step hAb_o ho_lt_j
                have hAb_eq := super_zeus hbj hcj hAb_x hAb_B hc_lt_j
                subst hAb_eq
                rcases step_R_props hAb_o with ⟨_, hch⟩
                rcases hch (p t (p t o)) (p (p t (p t o)) (p Ac (p o t))) rfl with ⟨hlt, _⟩
                simp at hlt; omega
          · exact no_selfL_pair hck
        · rcases hck with rfl | hck
          · -- B2-HR: Cb = p t k, hbk : Code t o k!
            have hsb_k := sz_bound hbk
            rcases hbj with rfl | hbj
            · rcases hcj with heq | hcj
              · injection heq with hct_eq _; have hsz := congrArg sz hct_eq; simp at hsz; omega
              · exact no_selfL_pair hcj
            · rcases hcj with heq | hcj
              · injection heq with hct_eq _; have hsz := congrArg sz hct_eq; simp at hsz; omega
              · rcases code_inv hcj with ⟨_, Aj, v, Cj, hj_eq, _, hbv, hcv⟩
                have hno_Cb_c : ∀ {v'}, Code (p t k) (p Ac (p o t)) v' → False := by
                  intro v' hCbc
                  rcases code_unfold hCbc with ⟨_, w, _, hbw, hcw⟩
                  rcases hbw with rfl | hbw
                  · rcases hcw with heq | hcw
                    · injection heq with _ ht_eq
                      have hsz := congrArg sz ht_eq; simp at hsz; omega
                    · exact no_selfL_pair hcw
                  · rcases hcw with heq | hcw
                    · injection heq with hvo hwt; subst hvo; subst hwt
                      exact no_code_on_hr_out hbk hbw
                    · rcases dbl_raw hbw hcw with ⟨ACb, hACb⟩
                      injection hACb with _ hk_eq
                      have hsb := sz_bound hcw
                      have hsz := congrArg sz hk_eq; simp at hsz hsb hsb_k; omega
                have hCj : Cj = p (p t k) (p (p t k) (p Ac (p o t))) := by
                  rcases hbv with rfl | hbv
                  · rcases hcv with rfl | hcv
                    · rfl
                    · exact False.elim (no_selfL_pair hcv)
                  · exact False.elim (hno_Cb_c hbv)
                subst hCj; subst hj_eq
                have hc_lt_j : sz (p Ac (p o t)) < sz (p Aj (p (p t k) (p (p t k) (p Ac (p o t))))) := by
                  simp; omega
                have ho_lt_j : sz o < sz (p Aj (p (p t k) (p (p t k) (p Ac (p o t))))) := by
                  simp; omega
                have hAb_B : BoundR Ab (p Aj (p (p t k) (p (p t k) (p Ac (p o t))))) :=
                  boundR_step hAb_o ho_lt_j
                have hAb_eq := super_zeus hbj hcj hAb_x hAb_B hc_lt_j
                subst hAb_eq
                rcases step_R_props hAb_o with ⟨_, hch⟩
                rcases hch (p t k) (p (p t k) (p Ac (p o t))) rfl with ⟨_, hlt⟩
                simp at hlt; omega
          · -- B1: hbk : Code t o k, hck : Code t k Cb!
            rcases dbl_raw hbk hck with ⟨Ao, hAo⟩
            have hsb_Cb := sz_bound hck
            have hCb_lt_o : sz Cb < sz o := by
              have hsz := congrArg sz hAo; simp at hsz hsb_Cb; omega
            have ht_lt_o : sz t < sz o := by
              have hsz := congrArg sz hAo; simp at hsz; omega
            rcases hcj with heq | hcj
            · have hsz := congrArg sz heq; simp at hsz; omega
            · rcases hbj with rfl | hbj
              · exact no_selfL_pair hcj
              · rcases code_inv hcj with ⟨_, Aj, v, Cj, hj_eq, _, hbv, hcv⟩
                have hno_Cb_c : ∀ {v'}, Code Cb (p Ac (p o t)) v' → False := by
                  intro v' hCbc
                  rcases code_unfold hCbc with ⟨_, w, _, hbw, hcw⟩
                  rcases hbw with rfl | hbw
                  · rcases hcw with heq | hcw
                    · injection heq with hvo ht_eq
                      subst hvo; have hsz := congrArg sz ht_eq; simp at hsz; omega
                    · exact no_selfL_pair hcw
                  · rcases hcw with heq | hcw
                    · injection heq with hvo hwt; subst hvo; subst hwt
                      exact no_code_on_hh_out hbk hck hbw
                    · rcases dbl_raw hbw hcw with ⟨ACb, hACb⟩
                      have hsb := sz_bound hcw
                      have hsz := congrArg sz hACb; simp at hsz hsb; omega
                have hCj : Cj = p Cb (p Cb (p Ac (p o t))) := by
                  rcases hbv with rfl | hbv
                  · rcases hcv with rfl | hcv
                    · rfl
                    · exact False.elim (no_selfL_pair hcv)
                  · exact False.elim (hno_Cb_c hbv)
                subst hCj; subst hj_eq
                have hc_lt_j : sz (p Ac (p o t)) < sz (p Aj (p Cb (p Cb (p Ac (p o t))))) := by
                  simp; omega
                have ho_lt_j : sz o < sz (p Aj (p Cb (p Cb (p Ac (p o t))))) := by
                  simp; omega
                have hAb_B : BoundR Ab (p Aj (p Cb (p Cb (p Ac (p o t))))) :=
                  boundR_step hAb_o ho_lt_j
                have hAb_eq := super_zeus hbj hcj hAb_x hAb_B hc_lt_j
                subst hAb_eq
                rcases step_R_props hAb_o with ⟨_, hch⟩
                rcases hch Cb (p Cb (p Ac (p o t))) rfl with ⟨_, hlt⟩
                simp at hlt; omega
      · -- Subcase 2B: hbt : Code o b t, hct : Code o t Cc!
        rcases dbl_raw hbt hct with ⟨Ab, hb_eq⟩
        rcases code_unfold (hb_eq ▸ hbt) with ⟨wo, _, hAb_o, _, _⟩
        have hsb_Cc := sz_bound hct
        by_cases hc_le : sz c ≤ sz (p t (p t o))
        · have hct_eq : c = t := zeus hbt hct h1 hc_le
          subst hct_eq
          rcases hAc_step with heq | hAc_code
          · have h1' := congrArg sz heq; have h2' := congrArg sz hc_eq; simp at h1' h2'; omega
          · have hAc_eq : Ac = c := zeus hbt hct hAc_code (by
              have h2' := congrArg sz hc_eq; simp at h2' ⊢; omega)
            subst hAc_eq
            have h2' := congrArg sz hc_eq; simp at h2'; omega
        · -- sz c > sz (p t (p t o))! Unfold h1 : Code x (p Ab (p t (p t o))) c -> HH!
          rcases code_unfold (hb_eq ▸ h1) with ⟨wx, j, hAb_x, hbj, hcj⟩
          rcases hcj with heq | hcj
          · have hsz := congrArg sz heq; simp at hsz hc_le; omega
          · rcases hbj with rfl | hbj
            · exact no_selfL_pair hcj
            · -- Check sz o < sz t vs sz t ≤ sz o!
              by_cases hot : sz o < sz t
              · have hAb_B : BoundR Ab t := boundR_step hAb_o hot
                have hc_B : BoundR c t := by
                  intro La Ra hEq
                  have h := hc_eq.symm.trans hEq
                  injection h with _ hRa; subst hRa
                  refine ⟨by omega, ?_⟩
                  intro k1 m1 hkm; subst hkm; simp at hsb_Cc ⊢; omega
                exact no_hh_dblR hAb_x hbj hcj hAb_B hc_B hot
              · -- sz t ≤ sz o: so sz Cc < sz o < sz (p t (p t o)) < sz c!
                -- Prove Code c j (p t (p t o)) must be RR -> sz j > sz c > sz o -> super_zeus -> contradiction!
                rcases code_inv hcj with ⟨_, Aj, m, Cj, hj_eq, _, hbm, hcm⟩
                have hno_Rb_c : ∀ {m'}, Code (p t (p t o)) c m' → False := by
                  intro m' hRbc
                  rcases code_unfold (hc_eq ▸ hRbc) with ⟨_, q, _, hbq, hcq⟩
                  rcases hbq with rfl | hbq
                  · rcases hcq with heq | hcq
                    · have hsz := congrArg sz heq; simp at hsz hsb_Cc; omega
                    · exact no_selfL_pair hcq
                  · rcases hcq with heq | hcq
                    · have hsz := congrArg sz heq; simp at hsz hsb_Cc
                      rcases code_unfold hbq with ⟨_, v, _, hbv, hcv⟩
                      rcases hbv with rfl | hbv
                      · rcases hcv with heq2 | hcv
                        · injection heq2 with hqt h_o
                          subst hqt; subst h_o
                          have hsb_ct := sz_bound hct
                          have hsz2 := congrArg sz heq; simp at hsb_ct hsz2; omega
                        · exact no_selfL_pair hcv
                      · rcases hcv with heq2 | hcv
                        · injection heq2 with hqt hvo
                          subst hqt; subst hvo
                          have hsb_v := sz_bound hbv; omega
                        · rcases dbl_raw hbv hcv with ⟨Am', hAm'⟩
                          have hsb_v := sz_bound hcv
                          have hsz2 := congrArg sz hAm'; simp at hsz2 hsb_v; omega
                    · rcases dbl_raw hbq hcq with ⟨ARb, hARb⟩
                      injection hARb with _ hto_eq
                      injection hto_eq with hqt ho_eq
                      subst hqt; subst ho_eq
                      exact no_code_shift_and_right hct hcq
                have hCj : Cj = p (p t (p t o)) (p (p t (p t o)) c) := by
                  rcases hbm with rfl | hbm
                  · rcases hcm with rfl | hcm
                    · rfl
                    · exact False.elim (no_selfL_pair hcm)
                  · exact False.elim (hno_Rb_c hbm)
                subst hCj; subst hj_eq
                have hc_lt_j : sz c < sz (p Aj (p (p t (p t o)) (p (p t (p t o)) c))) := by
                  simp; omega
                have ho_lt_j : sz o < sz (p Aj (p (p t (p t o)) (p (p t (p t o)) c))) := by
                  simp at hc_le ⊢; omega
                have hAb_B : BoundR Ab (p Aj (p (p t (p t o)) (p (p t (p t o)) c))) :=
                  boundR_step hAb_o ho_lt_j
                have hAb_eq := super_zeus hbj hcj hAb_x hAb_B hc_lt_j
                subst hAb_eq
                rcases step_R_props hAb_o with ⟨_, hch⟩
                rcases hch (p t (p t o)) (p (p t (p t o)) c) rfl with ⟨hlt, _⟩
                simp at hlt; omega

-- Universal helper: Code t (p b (p b x)) v and Code t v w is impossible
theorem no_code_dbl_chain {t b x v w : T}
    (h1 : Code t (p b (p b x)) v) (h2 : Code t v w) : False := by
  rcases dbl_raw h1 h2 with ⟨AP, hAP⟩
  injection hAP with _ hbx_eq
  injection hbx_eq with hvb _
  subst hvb
  rcases code_unfold h1 with ⟨_, _, hstep, _, _⟩
  rcases hstep with rfl | hstep
  · exact no_code_on_pair_selfR h2
  · exact no_code_chain_bc hstep h2

-- Universal helper: Code (p b (p b x)) t Ck with sz t < max (sz x) (sz b) is impossible
theorem no_code_dblL_smallR {b x t Ck : T}
    (ht : sz t < max (sz x) (sz b)) (h : Code (p b (p b x)) t Ck) : False := by
  rcases code_inv h with ⟨_, At, r, Ct, ht_eq, _, hbr, hcr⟩
  have hsz_t : sz t = sz At + sz Ct + 1 := by
    have := congrArg sz ht_eq; simp at this; exact this
  rcases hbr with rfl | hbr
  · rcases hcr with heq | hcr
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hcr
  · rcases hcr with rfl | hcr
    · rcases code_unfold hbr with ⟨_, q, _, hbq, hcq⟩
      rcases hbq with rfl | hbq
      · rcases hcq with heq | hcq
        · injection heq with hrb hx_eq
          subst hrb; subst hx_eq; simp at hsz_t ht; omega
        · exact no_selfL_pair hcq
      · rcases hcq with heq | hcq
        · injection heq with hrb hqx
          subst hrb; subst hqx
          have hsb := sz_bound hbq; simp at hsz_t; omega
        · rcases dbl_raw hbq hcq with ⟨ACk, hACk⟩
          have hsb := sz_bound hcq
          have hsz := congrArg sz hACk; simp at hsz hsb hsz_t; omega
    · exact no_code_dbl_chain hbr hcr

-- Module 6: no_d_hit_HH: Step z y a → Code x y b → Code x b c → Code a c o → False!
theorem no_d_hit_HH {x y z a b c o : T}
    (hz : Step z y a) (hb : Code x y b) (hc : Code x b c) (hd : Code a c o) : False := by
  rcases dbl_raw hb hc with ⟨Ay, hy_eq⟩
  rcases code_unfold (hy_eq ▸ hb) with ⟨wx, _, hAy_x, _, _⟩
  have hsb_c := sz_bound hc
  rcases hz with rfl | hz
  · -- Case 1: hz raw (a = p z y)
    rcases code_inv hd with ⟨_, Ac, t, Cc, hc_eq, _, h2, h3⟩
    have hsz_c : sz c = sz Ac + sz Cc + 1 := by
      have := congrArg sz hc_eq; simp at this; exact this
    rcases h2 with rfl | h2
    · rcases h3 with heq | h3
      · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz hy_eq
        simp at hsz1 hsz2; omega
      · exact no_selfL_pair h3
    · rcases h3 with rfl | h3
      · -- HR on hd: Cc = p o t, h2 : Code o (p z (p Ay (p b (p b x)))) t
        rcases code_unfold (hy_eq ▸ h2) with ⟨_, m, _, hbm, hcm⟩
        rcases hbm with rfl | hbm
        · rcases hcm with heq | hcm
          · injection heq with _ hP_eq
            injection hP_eq with htb ho_eq
            subst htb; subst ho_eq
            simp at hsz_c; omega
          · exact no_selfL_pair hcm
        · rcases hcm with heq | hcm
          · injection heq with _ hPm
            subst hPm
            have hsb := sz_bound hbm; simp at hsb hsz_c; omega
          · rcases dbl_raw hbm hcm with ⟨Ao, hAo⟩
            have hsb := sz_bound hcm
            have hsz := congrArg sz hAo; simp at hsz hsb hsz_c; omega
      · -- HH on hd: dbl_raw forces Ay = b!
        rcases dbl_raw (hy_eq ▸ h2) h3 with ⟨Ap, hAp⟩
        injection hAp with _ hy2
        injection hy2 with hAyt hP_eq
        injection hP_eq with htb _
        subst hAyt; subst htb
        rcases hAy_x with rfl | hAy_x
        · exact no_code_on_pair_selfR hc
        · exact no_code_chain_bc hAy_x hc
  · -- Case 2: hz hit (Code z y a)
    by_cases ha_le : sz a ≤ sz (p b (p b x))
    · have hab : a = b := zeus hb hc hz ha_le
      subst hab
      exact no_code_chain_bc hc hd
    · -- sz a > sz (p b (p b x))
      rcases code_unfold (hy_eq ▸ hz) with ⟨wz, k, hAy_z, hbk, hck⟩
      rcases hck with heq | hck
      · have hsz := congrArg sz heq; simp at hsz ha_le; omega
      · rcases hbk with rfl | hbk
        · exact no_selfL_pair hck
        · rcases code_inv hck with ⟨_, Ak, t, Ck, hk_eq, _, hbt, hct⟩
          rcases hbt with rfl | hbt
          · rcases hct with rfl | hct
            · -- Code a k P is RR -> super_zeus gives Ay = k -> step_R_props contradiction!
              have ha_lt_k : sz a < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hx_lt_k : sz x < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hAy_B : BoundR Ay k := boundR_step hAy_x hx_lt_k
              have hAy_eq : Ay = k := super_zeus hbk hck hAy_z hAy_B ha_lt_k
              subst hAy_eq
              rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
              rcases hch (p b (p b x)) (p (p b (p b x)) a) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · exact no_selfL_pair hct
          · rcases hct with rfl | hct
            · -- Code a k P is HR: Ck = p P t, hbt : Code P a t
              rcases code_inv hd with ⟨wu, Ac, j, Cc, hc_eq, hAc_a, hbj, hcj⟩
              have hsz_c : sz c = sz Ac + sz Cc + 1 := by
                have := congrArg sz hc_eq; simp at this; exact this
              rcases hbj with rfl | hbj
              · rcases hcj with heq | hcj
                · have hsz := congrArg sz heq; simp at hsz ha_le; omega
                · exact no_selfL_pair hcj
              · rcases hcj with rfl | hcj
                · -- Case 4b: hcj raw (Cc = p o j, hbj : Code o a j)
                  rcases code_inv hbj with ⟨_, Aa, r, Ra, ha_eq, _, hbr, hcr⟩
                  rcases code_unfold (ha_eq ▸ hbt) with ⟨_, v, _, hbv, hcv⟩
                  rcases hbv with rfl | hbv
                  · rcases hcv with heq | hcv
                    · -- Ra = p t (p t P)
                      rcases hbr with rfl | hbr
                      · rcases hcr with rfl | hcr
                        · injection heq with htj hpo
                          injection hpo with _ ho_eq
                          subst htj; subst ho_eq; simp at hsz_c; omega
                        · exact no_selfL_pair hcr
                      · rcases hcr with rfl | hcr
                        · injection heq with htj hr_eq
                          subst htj; subst hr_eq
                          have hsb := sz_bound hbr; simp at hsb hsz_c; omega
                        · rcases dbl_raw hbr hcr with ⟨Ao, hAo⟩
                          have hsb := sz_bound hcr
                          have hsz1 := congrArg sz hAo; have hsz2 := congrArg sz heq
                          simp at hsz1 hsz2 hsb hsz_c; omega
                    · exact no_selfL_pair hcv
                  · rcases hcv with heq | hcv
                    · -- Ra = p t v, hbv : Code t P v
                      rcases hbr with rfl | hbr
                      · rcases hcr with rfl | hcr
                        · -- Ra = p j (p j o) => t = j, v = p j o
                          injection heq with htj hv_eq
                          subst htj; subst hv_eq
                          rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                          rcases hbq with rfl | hbq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hb_eq hx_eq
                              subst hb_eq; subst hx_eq
                              rcases code_unfold (hc_eq ▸ hc) with ⟨_, m, _, hbm, hcm⟩
                              rcases hbm with rfl | hbm
                              · rcases hcm with heq3 | hcm
                                · have hsz := congrArg sz heq3; simp at hsz; omega
                                · exact no_selfL_pair hcm
                              · rcases hcm with heq3 | hcm
                                · have hsz := congrArg sz heq3; simp at hsz; omega
                                · rcases dbl_raw hbm hcm with ⟨Ax, hAx⟩
                                  injection hAx with _ hj_eq
                                  have hsz := congrArg sz hj_eq; simp at hsz; omega
                            · exact no_selfL_pair hcq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hb_eq hqx
                              subst hb_eq; subst hqx
                              have hsb := sz_bound hbq; simp at hsb hsz_c hsb_c; omega
                            · rcases dbl_raw hbq hcq with ⟨Aj, hAj⟩
                              have hsz := congrArg sz hAj; simp at hsz; omega
                        · exact no_selfL_pair hcr
                      · rcases hcr with rfl | hcr
                        · -- Ra = p j r => t = j, v = r, hbr : Code j o r
                          injection heq with htj hvr
                          subst htj; subst hvr
                          have hsb_r := sz_bound hbr
                          rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                          rcases hbq with rfl | hbq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hbr_eq hx_eq
                              subst hbr_eq; subst hx_eq
                              by_cases hjo : sz j ≤ sz o
                              · simp at hsz_c hsb_c; omega
                              · rcases code_inv (hc_eq ▸ hc) with ⟨_, Ab, m, Cb, hb_eq, _, hbm, hcm⟩
                                have hsz_b : sz b = sz Ab + sz Cb + 1 := by
                                  have := congrArg sz hb_eq; simp at this; exact this
                                rcases hbm with rfl | hbm
                                · rcases hcm with heq3 | hcm
                                  · have hsz := congrArg sz heq3; simp at hsz; omega
                                  · exact no_selfL_pair hcm
                                · rcases hcm with heq3 | hcm
                                  · have hsz := congrArg sz heq3; simp at hsz; omega
                                  · rcases dbl_raw hbm hcm with ⟨Ax, hAx⟩
                                    injection hAx with _ hj_eq
                                    have hsz := congrArg sz hj_eq; simp at hsz; omega
                            · exact no_selfL_pair hcq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hbr_eq hqx
                              subst hbr_eq; subst hqx
                              have hsb := sz_bound hbq; simp at hsz_c; omega
                            · rcases dbl_raw hbq hcq with ⟨Aj, hAj⟩
                              have hsb := sz_bound hcq
                              have hsz := congrArg sz hAj; simp at hsz hsb hsz_c; omega
                        · -- HH on hbj: sz Ra < sz o < sz c
                          rcases dbl_raw hbr hcr with ⟨Ao, hAo⟩
                          have hsb := sz_bound hcr
                          have hsz1 := congrArg sz hAo; have hsz2 := congrArg sz heq
                          simp at hsz1 hsz2 hsb hsz_c
                          rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                          rcases hbq with rfl | hbq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hbv_eq hx_eq
                              subst hbv_eq; subst hx_eq; simp at hsb_c; omega
                            · exact no_selfL_pair hcq
                          · rcases hcq with heq2 | hcq
                            · injection heq2 with hbv_eq hqx
                              subst hbv_eq; subst hqx
                              have hsb2 := sz_bound hbq; omega
                            · rcases dbl_raw hbq hcq with ⟨At2, hAt2⟩
                              have hsb2 := sz_bound hcq
                              have hsz3 := congrArg sz hAt2; simp at hsz3 hsb2; omega
                    · exact no_code_dbl_chain hbv hcv
                · -- Case 4a: hcj hit (Code o j Cc)
                  rcases dbl_raw hbj hcj with ⟨Aa, ha_eq⟩
                  by_cases ht_le : sz t ≤ sz (p j (p j o))
                  · have htj : t = j := zeus hbj hcj hbt ht_le
                    subst htj
                    rcases code_unfold (ha_eq ▸ hbt) with ⟨_, v, _, hbv, hcv⟩
                    rcases hbv with rfl | hbv
                    · rcases hcv with heq | hcv
                      · injection heq with _ hpo
                        injection hpo with _ ho_eq
                        subst ho_eq
                        have hAc_eq : Ac = t := by
                          rcases hAc_a with heq2 | hAc_a
                          · have hsz := congrArg sz heq2; simp at hsz ha_le; omega
                          · exact zeus hbj hcj hAc_a (by simp at hsz_c ⊢; omega)
                        subst hAc_eq
                        exact no_code_dblL_smallR (by omega) hcj
                      · exact no_selfL_pair hcv
                    · rcases hcv with heq | hcv
                      · injection heq with _ hv_eq
                        subst hv_eq
                        -- hbv : Code t (p b (p b x)) (p t o)
                        rcases code_unfold hbv with ⟨wb, q, htb_step, hbq, hcq⟩
                        have hkill_pair : ∀ (hb_eq : b = p t o)
                            (hx_step : Step (p t o) t x), False := by
                          intro hb_eq hx_step
                          have hx_le : sz x ≤ sz (p t (p t o)) := by
                            rcases hx_step with rfl | hx_code
                            · simp; omega
                            · have hsb := sz_bound hx_code; simp at hsb ⊢; omega
                          have hAc_eq : Ac = t := by
                            rcases hAc_a with heq2 | hAc_a
                            · have hsz := congrArg sz heq2; simp at hsz ha_le; omega
                            · exact zeus hbj hcj hAc_a (by
                                rw [hb_eq] at hsb_c; simp at hsb_c hx_le ⊢; omega)
                          subst Ac
                          rcases code_unfold (hb_eq ▸ hc_eq ▸ hc) with ⟨_, m, _, hbm, hcm⟩
                          rcases hbm with rfl | hbm
                          · rcases hcm with heq2 | hcm
                            · rcases step_R_props (hb_eq ▸ htb_step) with ⟨_, hch⟩
                              rcases hch (p t Cc) (p (p t Cc) x) heq2 with ⟨hlt, _⟩
                              simp at hlt; omega
                            · exact no_selfL_pair hcm
                          · rcases hcm with heq2 | hcm
                            · rcases step_R_props (hb_eq ▸ htb_step) with ⟨_, hch⟩
                              rcases hch (p t Cc) m heq2 with ⟨hlt, _⟩
                              simp at hlt; omega
                            · rcases dbl_raw hbm hcm with ⟨Ax, hAx⟩
                              rcases hx_step with heq3 | hx_code
                              · have h := heq3.symm.trans hAx
                                injection h with _ ht_eq
                                have hsz := congrArg sz ht_eq; simp at hsz; omega
                              · rcases step_R_props (Or.inr (hAx ▸ hx_code)) with ⟨_, hch⟩
                                rcases hch m (p m (p t Cc)) rfl with ⟨_, hlt⟩
                                simp at hlt; omega
                        rcases hbq with rfl | hbq
                        · rcases hcq with heq2 | hcq
                          · injection heq2 with hb_eq hx_eq
                            exact hkill_pair hb_eq (Or.inl hx_eq)
                          · exact no_selfL_pair hcq
                        · rcases hcq with heq2 | hcq
                          · injection heq2 with hb_eq hqx
                            subst hqx
                            exact hkill_pair hb_eq (Or.inr hbq)
                          · rcases dbl_raw hbq hcq with ⟨At2, hAt2⟩
                            have hsz := congrArg sz hAt2; simp at hsz; omega
                      · exact no_code_dbl_chain hbv hcv
                  · -- sz t > sz (p j (p j o)) => hbt is HH => no_code_dbl_chain!
                    rcases code_unfold (ha_eq ▸ hbt) with ⟨_, v, _, hbv, hcv⟩
                    rcases hcv with heq | hcv
                    · have hsz := congrArg sz heq; simp at hsz ht_le; omega
                    · rcases hbv with rfl | hbv
                      · exact no_selfL_pair hcv
                      · exact no_code_dbl_chain hbv hcv
            · -- Code a k P is HH: hbt : Code P a t, hct : Code P t Ck!
              rcases dbl_raw hbt hct with ⟨Aa, ha_eq⟩
              rcases code_inv hd with ⟨wu, Ac, _, Cc, hc_eq, hAc_a, _, _⟩
              have hsz_c : sz c = sz Ac + sz Cc + 1 := by
                have := congrArg sz hc_eq; simp at this; exact this
              have hAc_eq : Ac = t := by
                rcases hAc_a with heq | hAc_a
                · have hsz := congrArg sz heq; simp at hsz ha_le; omega
                · exact zeus hbt hct hAc_a (by simp at hsz_c ⊢; omega)
              subst hAc_eq
              exact no_code_dblL_smallR (by omega) hct

-- Universal helper: Code (p v b) q1 (p q1 b) is impossible
theorem no_code_shift_self_pair {v b q1 : T} (h : Code (p v b) q1 (p q1 b)) : False := by
  rcases code_inv h with ⟨_, Aq, r1, Cq, hq_eq, _, hb2, hc2⟩
  have hsz_q : sz q1 = sz Aq + sz Cq + 1 := by
    have := congrArg sz hq_eq; simp at this; exact this
  rcases hb2 with rfl | hb2
  · rcases hc2 with heq | hc2
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hc2
  · rcases hc2 with heq | hc2
    · have hsz := congrArg sz heq; simp at hsz; omega
    · rcases dbl_raw hb2 hc2 with ⟨Ap, hAp⟩
      injection hAp with _ hb_eq
      have hsz := congrArg sz hb_eq; simp at hsz; omega

-- Universal helper: Code o (p Aa (p o t)) t is impossible
theorem no_code_R_eq_pair {o Aa t : T} (h : Code o (p Aa (p o t)) t) : False := by
  rcases code_unfold h with ⟨_, r, _, hbr, hcr⟩
  rcases hbr with rfl | hbr
  · rcases hcr with heq | hcr
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hcr
  · rcases hcr with heq | hcr
    · injection heq with hto htr
      subst hto; subst htr
      exact no_diag hbr
    · rcases dbl_raw hbr hcr with ⟨Ao, hAo⟩
      have hsb := sz_bound hcr
      have hsz := congrArg sz hAo; simp at hsz hsb; omega

-- Universal helper: 3-cycle Code t v o ∧ Code v b t ∧ Code o t b is impossible
theorem no_code_3cyc {t v o b : T}
    (h1 : Code t v o) (h2 : Code v b t) (h3 : Code o t b) : False := by
  have hsb1 := sz_bound h1
  have hsb2 := sz_bound h2
  have hsb3 := sz_bound h3
  have hb_lt_v : sz b < sz v := by omega
  rcases code_inv h2 with ⟨_, Ab, s1, Cb, hb_eq, _, hs1, hs2⟩
  have hsz_b : sz b = sz Ab + sz Cb + 1 := by
    have := congrArg sz hb_eq; simp at this; exact this
  rcases hs1 with rfl | hs1
  · rcases hs2 with heq | hs2
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_selfL_pair hs2
  · have hs1_eq : s1 = o := code_unique hs1 h1
    subst hs1_eq
    rcases hs2 with heq | hs2
    · have hsz := congrArg sz heq; simp at hsz; omega
    · exact no_sym hs2 h3

-- Universal helper: Code z (p Ay (p b m)) a ∧ Code x (p Ay (p b m)) b ∧ a ≠ b
--   cannot have both sz a ≤ sz (p b m) and sz x ≤ sz (p b m)
theorem no_both_small_hr {x z a b m Ay : T}
    (hab : a ≠ b)
    (hz : Code z (p Ay (p b m)) a) (hb : Code x (p Ay (p b m)) b)
    (ha_le : sz a ≤ sz (p b m)) (hx_le : sz x ≤ sz (p b m)) : False := by
  rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
  rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
  rcases hbk with rfl | hbk
  · rcases hck with heq | hck
    · injection heq with hba _; exact hab hba.symm
    · exact no_selfL_pair hck
  · rcases hck with heq | hck
    · injection heq with hba _; exact hab hba.symm
    · have hsb_k := sz_bound hck
      have ha_lt_k : sz a < sz k := by omega
      have hx_lt_k : sz x < sz k := by omega
      have hAy_B : BoundR Ay k := boundR_step hAy_x hx_lt_k
      have hAy_eq : Ay = k := super_zeus hbk hck hAy_z hAy_B ha_lt_k
      subst hAy_eq
      rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
      rcases hbj with rfl | hbj
      · rcases hcj with rfl | hcj
        · rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
          rcases hch (p b m) (p (p b m) a) rfl with ⟨hlt, _⟩; omega
        · exact no_selfL_pair hcj
      · rcases hcj with rfl | hcj
        · rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
          rcases hch (p b m) j rfl with ⟨hlt, _⟩; omega
        · rcases dbl_raw hbj hcj with ⟨Aa, hAa⟩
          have hsz := congrArg sz hAa; simp at hsz ha_le; omega

-- Universal helper: Code u (p B (p B (p u v))) v is impossible
theorem no_code_on_dblR_swap {u B v : T} (h : Code u (p B (p B (p u v))) v) : False := by
  rcases code_unfold h with ⟨_, q, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with hBv huv
      injection huv with huv1 _
      subst hBv; subst huv1
      exact no_code_on_pair_selfL h
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with _ hquv; subst hquv
      have hsb := sz_bound hb; simp at hsb; omega
    · rcases dbl_raw hb hc with ⟨Au, hAu⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAu; simp at hsz hsb; omega

-- Universal helper: Code w u (p u v) forces u = p Au Ru ∧ Code (p u v) Au Ru
theorem code_grow_pairL_shape {w u v : T} (h : Code w u (p u v)) :
    ∃ Au Ru, u = p Au Ru ∧ Code (p u v) Au Ru := by
  rcases code_inv h with ⟨w', Au, r, Ru, hu_eq, hstep, hbr, hcr⟩
  rcases hcr with heq | hcr
  · have hsz1 := congrArg sz hu_eq; have hsz2 := congrArg sz heq; simp at hsz1 hsz2; omega
  · rcases hbr with rfl | hbr
    · exact False.elim (no_selfL_pair hcr)
    · rcases dbl_raw hbr hcr with ⟨Aw, hAw⟩
      have hr_eq : Au = r := by
        rcases hstep with heq | hstep
        · have hsz1 := congrArg sz hu_eq; have hsz2 := congrArg sz heq
          have hsz3 := congrArg sz hAw; simp at hsz1 hsz2 hsz3; omega
        · exact zeus hbr hcr hstep (by
            have hsz1 := congrArg sz hu_eq; simp at hsz1 ⊢; omega)
      subst hr_eq
      exact ⟨Au, Ru, hu_eq, hcr⟩

-- Universal helper: Code s m q1 ∧ Step w2 m (p s q1) is impossible!
theorem no_code_and_step_pair {s m q1 w2 : T}
    (h1 : Code s m q1) (h2 : Step w2 m (p s q1)) : False := by
  rcases h2 with heq | h2
  · injection heq with _ hmq; subst hmq
    exact no_selfR h1
  · rcases code_inv h1 with ⟨ws, Am, u, Rm, hm_eq, hAm_s, hbu, hcu⟩
    rcases code_unfold (hm_eq ▸ h2) with ⟨w2', j2, hAm_w2, hbj2, hcj2⟩
    rcases hcj2 with heq | hcj2
    · rcases hbu with rfl | hbu
      · rcases hcu with rfl | hcu
        · injection heq with hsq _; have hsz := congrArg sz hsq; simp at hsz; omega
        · exact no_selfL_pair hcu
      · rcases hcu with rfl | hcu
        · injection heq with hsq _; have hsz := congrArg sz hsq; simp at hsz; omega
        · rcases dbl_raw hbu hcu with ⟨As, hAs⟩
          have hsb := sz_bound hcu
          have hsz1 := congrArg sz hAs; have hsz2 := congrArg sz heq
          simp at hsz1 hsz2 hsb; omega
    · rcases hbj2 with rfl | hbj2
      · exact no_selfL_pair hcj2
      · rcases dbl_raw hbj2 hcj2 with ⟨Aw2, hw2_eq⟩
        rcases code_unfold (hw2_eq ▸ hbj2) with ⟨_, _, hAw2_t, _, _⟩
        by_cases hAm_le : sz Am ≤ sz (p j2 (p j2 (p s q1)))
        · -- Branch B: Am = j2 => hcj2 : Code (p s q1) Am Rm
          have hAm_eq : Am = j2 := by
            rcases hAm_w2 with heq | hAm_w2
            · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz hw2_eq
              simp at hsz1 hsz2 hAm_le; omega
            · exact zeus hbj2 hcj2 hAm_w2 hAm_le
          subst hAm_eq
          rcases code_inv hcj2 with ⟨_, AAm, j5, RAm, hAm_eq2, _, hb5, hc5⟩
          rcases hb5 with rfl | hb5
          · rcases hc5 with rfl | hc5
            · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
              rcases hch Rm (p Rm (p s q1)) rfl with ⟨_, hlt⟩
              simp at hlt; omega
            · exact no_selfL_pair hc5
          · rcases hc5 with rfl | hc5
            · -- HR on hcj2: RAm = p Rm j5 => sz Rm < sz s ∧ sz j5 < sz s
              rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
              rcases hch Rm j5 rfl with ⟨hRm_lt, hj5_lt⟩
              rcases hbu with rfl | hbu
              · rcases hcu with rfl | hcu
                · simp at hRm_lt; omega
                · exact no_selfL_pair hcu
              · rcases hcu with rfl | hcu
                · -- h1 is HR: hbu : Code q1 s u, Rm = p q1 u!
                  rcases code_unfold hb5 with ⟨w5, v6, h5_1, h6a, h6b⟩
                  rcases h6a with rfl | h6a
                  · rcases h6b with heq | h6b
                    · have hsz := congrArg sz heq; simp at hsz; omega
                    · exact no_selfL_pair h6b
                  · rcases h6b with rfl | h6b
                    · -- h6a : Code j5 (p (p j5 v6) u) v6!
                      rcases code_unfold h6a with ⟨w6, w7, h6_1, h7a, h7b⟩
                      rcases h7a with rfl | h7a
                      · rcases h7b with rfl | h7b
                        · -- h6a RR: u = p v6 (p v6 j5)
                          rcases code_inv hbu with ⟨_, As, r0, Rs, hs_eq, _, hb0, hc0⟩
                          rcases hb0 with rfl | hb0
                          · rcases hc0 with rfl | hc0
                            · rcases step_R_props (hs_eq ▸ h5_1) with ⟨_, hch2⟩
                              rcases hch2 (p v6 (p v6 j5)) (p (p v6 (p v6 j5)) (p j5 v6)) rfl with ⟨_, hlt⟩
                              simp at hlt; omega
                            · exact no_selfL_pair hc0
                          · rcases hc0 with rfl | hc0
                            · rcases code_unfold hb0 with ⟨_, y0, _, h8a, h8b⟩
                              rcases h8a with rfl | h8a
                              · rcases h8b with heq | h8b
                                · have hsz := congrArg sz heq; simp at hsz; omega
                                · exact no_selfL_pair h8b
                              · rcases h8b with heq | h8b
                                · have hsz := congrArg sz heq; simp at hsz
                                  exact no_small_on_dblR h8a (by omega) (by omega)
                                · exact no_code_dbl_chain h8a h8b
                            · rcases dbl_raw hb0 hc0 with ⟨Aq1, hAq1⟩
                              have hsz := congrArg sz hAq1; simp at hsz; omega
                        · exact no_selfL_pair h7b
                      · rcases h7b with rfl | h7b
                        · -- h6a HR: h7a : Code v6 j5 w7, u = p v6 w7!
                          rcases h6_1 with heq | h6_1
                          · injection heq with _ hvj; subst hvj
                            exact no_diag h7a
                          · rcases code_grow_pairL_shape h6_1 with ⟨Aj5, Rj5, hj5_eq, hAj5⟩
                            rcases code_inv hAj5 with ⟨_, AA, r7, RA, hAj5_eq, _, hA1, hA2⟩
                            rcases hA1 with rfl | hA1
                            · rcases hA2 with heq | hA2
                              · have hsz1 := congrArg sz hj5_eq; have hsz2 := congrArg sz hAj5_eq
                                have hsz3 := congrArg sz heq; simp at hsz1 hsz2 hsz3; omega
                              · exact no_selfL_pair hA2
                            · rcases hA2 with rfl | hA2
                              · -- hA2 raw: RA = p Rj5 r7, hA1 : Code Rj5 (p j5 v6) r7!
                                rcases code_unfold (hj5_eq ▸ h7a) with ⟨_, y1, _, hy1, hy2⟩
                                rcases hy1 with rfl | hy1
                                · rcases hy2 with rfl | hy2
                                  · -- Rj5 = p w7 (p w7 v6) => unfold hA1!
                                    rcases code_unfold hA1 with ⟨_, q7, _, hq7a, hq7b⟩
                                    rcases hq7a with rfl | hq7a
                                    · rcases hq7b with heq | hq7b
                                      · have hsz := congrArg sz heq; simp at hsz; omega
                                      · exact no_selfL_pair hq7b
                                    · rcases hq7b with rfl | hq7b
                                      · exact no_code_on_dblR_swap hq7a
                                      · exact no_code_dbl_chain hq7a hq7b
                                  · exact no_selfL_pair hy2
                                · rcases hy2 with rfl | hy2
                                  · -- Rj5 = p w7 y1, hy1 : Code w7 v6 y1!
                                    rcases code_unfold hA1 with ⟨_, q7, _, hq7a, hq7b⟩
                                    rcases hq7a with rfl | hq7a
                                    · rcases hq7b with rfl | hq7b
                                      · -- v6 = p r7 (p r7 (p w7 y1)) => unfold hy1!
                                        rcases code_unfold hy1 with ⟨_, k0, hw7_r7, hk0a, hk0b⟩
                                        rcases hk0a with rfl | hk0a
                                        · rcases hk0b with heq | hk0b
                                          · injection heq with hr7y hwy
                                            injection hwy with hwy1 _
                                            subst hr7y; subst hwy1
                                            rcases hw7_r7 with heq2 | hw7_r7
                                            · have hsz := congrArg sz heq2; simp at hsz; omega
                                            · exact no_selfR hw7_r7
                                          · exact no_selfL_pair hk0b
                                        · rcases hk0b with heq | hk0b
                                          · injection heq with hr7y hk0_eq
                                            subst hr7y; subst hk0_eq
                                            have hsb := sz_bound hk0a; simp at hsb; omega
                                          · rcases dbl_raw hk0a hk0b with ⟨Aw7, hAw7⟩
                                            have hsb := sz_bound hk0b
                                            have hsz := congrArg sz hAw7; simp at hsz hsb; omega
                                      · exact no_selfL_pair hq7b
                                    · rcases hq7b with rfl | hq7b
                                      · exact no_sym_pair_code hy1 hq7a
                                      · -- HH on hA1: y1 = p q7 (p q7 r7) => sz v6 < sz y1 => hy1 grows!
                                        rcases dbl_raw hq7a hq7b with ⟨Ap, hAp⟩
                                        injection hAp with _ hy1_eq
                                        have hsb_v6 := sz_bound hq7b
                                        have hv6_lt_y1 : sz v6 < sz y1 := by
                                          have hsz := congrArg sz hy1_eq; simp at hsz hsb_v6; omega
                                        rcases code_inv hy1 with ⟨_, _, k0, Cv6, hv6_eq, _, hk0a, hk0b⟩
                                        rcases hk0b with heq | hk0b
                                        · have hsz1 := congrArg sz hv6_eq; have hsz2 := congrArg sz heq
                                          simp at hsz1 hsz2; omega
                                        · rcases hk0a with rfl | hk0a
                                          · exact no_selfL_pair hk0b
                                          · rcases dbl_raw hk0a hk0b with ⟨Aw7, hAw7⟩
                                            rcases code_unfold hq7a with ⟨_, _, hr7_w7_step, _, _⟩
                                            rcases step_R_props (hAw7 ▸ hr7_w7_step) with ⟨_, hch2⟩
                                            rcases hch2 k0 (p k0 y1) rfl with ⟨_, hlt⟩
                                            have hsz := congrArg sz hy1_eq; simp at hsz hlt; omega
                                  · -- HH on h7a: v6 = p Av6 (p y1 (p y1 w7))!
                                    rcases dbl_raw hy1 hy2 with ⟨Av6, hv6_eq⟩
                                    have hsb_Rj5 := sz_bound hy2
                                    have hRj5_lt_v6 : sz Rj5 < sz v6 := by
                                      have hsz := congrArg sz hv6_eq; simp at hsz hsb_Rj5; omega
                                    rcases code_unfold (hv6_eq ▸ hA1) with ⟨_, q7, _, hq7a, hq7b⟩
                                    rcases hq7a with rfl | hq7a
                                    · rcases hq7b with heq | hq7b
                                      · injection heq with _ hrj
                                        injection hrj with hr7y1 hRj5_eq
                                        subst hr7y1; subst hRj5_eq; simp at hsb_Rj5; omega
                                      · exact no_selfL_pair hq7b
                                    · rcases hq7b with heq | hq7b
                                      · injection heq with hAv6 hq7_eq
                                        subst hq7_eq
                                        have hRj5_lt_q7 : sz Rj5 < sz (p y1 (p y1 w7)) := by
                                          simp at hsb_Rj5 ⊢; omega
                                        rcases code_inv hq7a with ⟨_, _, k2, CRj, hRj_eq, _, hk2a, hk2b⟩
                                        rcases hk2b with heq2 | hk2b
                                        · have hsz1 := congrArg sz hRj_eq; have hsz2 := congrArg sz heq2
                                          simp at hsz1 hsz2; omega
                                        · rcases hk2a with rfl | hk2a
                                          · exact no_selfL_pair hk2b
                                          · rcases dbl_raw hk2a hk2b with ⟨Ar7, hAr7⟩
                                            rcases code_unfold (hv6_eq ▸ hy1) with ⟨_, _, hw7_r7_step, _, _⟩
                                            rw [hAv6] at hw7_r7_step
                                            rcases step_R_props (hAr7 ▸ hw7_r7_step) with ⟨_, hch2⟩
                                            rcases hch2 k2 (p k2 (p y1 (p y1 w7))) rfl with ⟨_, hlt⟩
                                            simp at hlt; omega
                                      · rcases dbl_raw hq7a hq7b with ⟨ARj, hARj⟩
                                        have hsb_v6 := sz_bound hq7b
                                        have hsz := congrArg sz hARj; simp at hsz hsb_v6; omega
                              · -- hA2 hit: dbl_raw gives v6 = p r7 (p r7 Rj5) => unfold h7a!
                                rcases dbl_raw hA1 hA2 with ⟨Ap, hAp⟩
                                injection hAp with _ hv6_eq
                                rcases code_unfold (hj5_eq ▸ h7a) with ⟨_, y1, _, hy1, hy2⟩
                                rcases hy1 with rfl | hy1
                                · rcases hy2 with heq | hy2
                                  · have hsz1 := congrArg sz hv6_eq; have hsz2 := congrArg sz heq
                                    simp at hsz1 hsz2; omega
                                  · exact no_selfL_pair hy2
                                · rcases hy2 with rfl | hy2
                                  · exact no_code_on_dblR_swap (hv6_eq ▸ hy1)
                                  · exact no_code_dbl_chain (hv6_eq ▸ hy1) hy2
                        · -- h6a HH: h7a : Code v6 j5 w7, h7b : Code v6 w7 u => Rj5 = p w7 (p w7 v6)!
                          rcases dbl_raw h7a h7b with ⟨Aj5, hj5_eq⟩
                          rcases h6_1 with heq | h6_1
                          · injection heq with _ hvj
                            have hsz := congrArg sz (hvj.trans hj5_eq); simp at hsz; omega
                          · rcases code_grow_pairL_shape h6_1 with ⟨Aj5', Rj5, hj5_eq2, hAj5⟩
                            have h := hj5_eq.symm.trans hj5_eq2
                            injection h with _ hRj_eq; subst hRj_eq
                            rcases code_inv hAj5 with ⟨_, AA, r7, RA, hAj5_eq, _, hA1, hA2⟩
                            rcases hA1 with rfl | hA1
                            · rcases hA2 with heq | hA2
                              · have hsz1 := congrArg sz hj5_eq2; have hsz2 := congrArg sz hAj5_eq
                                have hsz3 := congrArg sz heq; simp at hsz1 hsz2 hsz3; omega
                              · exact no_selfL_pair hA2
                            · rcases hA2 with rfl | hA2
                              · rcases code_unfold hA1 with ⟨_, q7, _, hq7a, hq7b⟩
                                rcases hq7a with rfl | hq7a
                                · rcases hq7b with heq | hq7b
                                  · have hsz := congrArg sz heq; simp at hsz; omega
                                  · exact no_selfL_pair hq7b
                                · rcases hq7b with rfl | hq7b
                                  · exact no_code_on_dblR_swap hq7a
                                  · exact no_code_dbl_chain hq7a hq7b
                              · rcases dbl_raw hA1 hA2 with ⟨Ap, hAp⟩
                                injection hAp with _ hv6_eq
                                have hsz := congrArg sz hv6_eq; simp at hsz; omega
                    · -- hb5 HH: h6a : Code j5 (p q1 u) v6, h6b : Code j5 v6 q1 => u = p v6 (p v6 j5)!
                      rcases dbl_raw h6a h6b with ⟨ARm, hARm⟩
                      injection hARm with _ hu_eq
                      subst hu_eq
                      have hsb_q1 := sz_bound h6b
                      rcases code_inv hbu with ⟨_, As, r0, Rs, hs_eq, _, hb0, hc0⟩
                      rcases hb0 with rfl | hb0
                      · rcases hc0 with rfl | hc0
                        · rcases step_R_props (hs_eq ▸ h5_1) with ⟨_, hch2⟩
                          rcases hch2 (p v6 (p v6 j5)) (p (p v6 (p v6 j5)) q1) rfl with ⟨_, hlt⟩
                          simp at hlt; omega
                        · exact no_selfL_pair hc0
                      · rcases hc0 with rfl | hc0
                        · exact no_code_dblL_smallR hsb_q1 hb0
                        · rcases dbl_raw hb0 hc0 with ⟨Aq1, hAq1⟩
                          have hsz := congrArg sz hAq1; simp at hsz hsb_q1; omega
                · -- h1 is HH: hbu : Code q1 s u, hcu : Code q1 u Rm => s = p As (p u (p u q1))!
                  rcases dbl_raw hbu hcu with ⟨As, hs_eq⟩
                  rcases code_unfold hb5 with ⟨_, _, hRm_s, _, _⟩
                  rcases step_R_props (hs_eq ▸ hRm_s) with ⟨_, hch2⟩
                  rcases hch2 u (p u q1) rfl with ⟨hu_lt, huq_lt⟩
                  have hsb := sz_bound hcu; simp at huq_lt; omega
            · -- HH on hcj2: hb5 : Code Rm (p s q1) j5, hc5 : Code Rm j5 RAm => q1 = p j5 (p j5 Rm)!
              rcases dbl_raw hb5 hc5 with ⟨Ap, hAp⟩
              injection hAp with _ hq1_eq
              rcases hbu with rfl | hbu
              · rcases hcu with rfl | hcu
                · have hsz := congrArg sz hq1_eq; simp at hsz; omega
                · exact no_selfL_pair hcu
              · rcases hcu with rfl | hcu
                · have hsz := congrArg sz hq1_eq; simp at hsz; omega
                · rcases dbl_raw hbu hcu with ⟨As, hs_eq⟩
                  rcases code_unfold hb5 with ⟨_, _, hRm_s, _, _⟩
                  rcases step_R_props (hs_eq ▸ hRm_s) with ⟨_, hch2⟩
                  rcases hch2 u (p u q1) rfl with ⟨_, hlt⟩
                  have hsz := congrArg sz hq1_eq; simp at hsz hlt; omega
        · -- Branch A: sz Am > sz (p j2 (p j2 (p s q1)))!
          rcases hAm_w2 with heq | hAm_w2
          · rcases step_R_props (heq ▸ hAm_s) with ⟨_, hch⟩
            rcases hch Aw2 (p j2 (p j2 (p s q1))) hw2_eq with ⟨_, hlt⟩
            simp at hlt; omega
          · rcases code_unfold (hw2_eq ▸ hAm_w2) with ⟨_, j3, hAw2_w2', h1', h2'⟩
            rcases h2' with heq | h2'
            · have hsz := congrArg sz heq; simp at hsz hAm_le; omega
            · rcases h1' with rfl | h1'
              · exact no_selfL_pair h2'
              · rcases code_inv h2' with ⟨_, Aj3, j4, Cj3, hj3_eq, _, hb4, hc4⟩
                rcases hb4 with rfl | hb4
                · rcases hc4 with rfl | hc4
                  · have hAm_lt : sz Am < sz j3 := by
                      have hsz := congrArg sz hj3_eq; simp at hsz; omega
                    have ht_lt : sz (p s q1) < sz j3 := by
                      have hsz := congrArg sz hj3_eq; simp at hsz ⊢; omega
                    have hAw2_eq := super_zeus h1' h2' hAw2_w2' (boundR_step hAw2_t ht_lt) hAm_lt
                    subst hAw2_eq
                    rcases step_R_props (hj3_eq ▸ hAw2_t) with ⟨_, hch⟩
                    rcases hch (p j2 (p j2 (p s q1))) (p (p j2 (p j2 (p s q1))) Am) rfl with ⟨hlt, _⟩
                    simp at hlt; omega
                  · exact no_selfL_pair hc4
                · rcases hc4 with rfl | hc4
                  · by_cases hAm_lt : sz Am < sz j3
                    · have ht_lt : sz (p s q1) < sz j3 := by
                        have hsz := congrArg sz hj3_eq; simp at hsz ⊢; omega
                      have hAw2_eq := super_zeus h1' h2' hAw2_w2' (boundR_step hAw2_t ht_lt) hAm_lt
                      subst hAw2_eq
                      rcases step_R_props (hj3_eq ▸ hAw2_t) with ⟨_, hch⟩
                      rcases hch (p j2 (p j2 (p s q1))) j4 rfl with ⟨hlt, _⟩
                      simp at hlt; omega
                    · rcases code_inv hb4 with ⟨_, AAm, v, RAm, hAm_eq2, _, hbv, hcv⟩
                      rcases hbv with rfl | hbv
                      · rcases hcv with rfl | hcv
                        · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
                          rcases hch j4 (p j4 (p j2 (p j2 (p s q1)))) rfl with ⟨_, hlt⟩
                          simp at hlt; omega
                        · exact no_selfL_pair hcv
                      · rcases hcv with rfl | hcv
                        · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
                          rcases hch j4 v rfl with ⟨hj4_lt, hv_lt⟩
                          rcases code_unfold hbv with ⟨_, q', _, hbq', hcq'⟩
                          rcases hbq' with rfl | hbq'
                          · rcases hcq' with heq | hcq'
                            · injection heq with _ hsq'; injection hsq' with hsv _
                              subst hsv; omega
                            · exact no_selfL_pair hcq'
                          · rcases hcq' with heq | hcq'
                            · injection heq with _ hq'eq; subst hq'eq
                              have hsb := sz_bound hbq'; simp at hsb; omega
                            · rcases dbl_raw hbq' hcq' with ⟨Aj4, hAj4⟩
                              have hsb := sz_bound hcq'
                              have hsz := congrArg sz hAj4; simp at hsz hsb; omega
                        · exact no_code_dbl_chain hbv hcv
                  · rcases dbl_raw hb4 hc4 with ⟨AAm, hAAm⟩
                    rcases step_R_props (hAAm ▸ hAm_s) with ⟨_, hch⟩
                    rcases hch j4 (p j4 (p j2 (p j2 (p s q1)))) rfl with ⟨_, hlt⟩
                    simp at hlt; omega

-- Universal helper (kills Pocket 2 AND Pocket 3 h2=HH!):
--   Code s m w → Step s w t → Code t o r → Code t r Ra → Step w1 m o → False!
theorem no_code_step_dbl {s m w t o r Ra w1 : T}
    (h1' : Code s m w) (h2' : Step s w t)
    (hbr : Code t o r) (hcr : Code t r Ra) (hmo : Step w1 m o) : False := by
  rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
  rcases hmo with heq | hmo
  · have h := ho_eq.symm.trans heq
    injection h with _ hm_eq
    rcases h2' with rfl | h2'
    · exact no_code_on_dblR_swap (hm_eq ▸ h1')
    · exact no_code_dbl_chain (hm_eq ▸ h1') h2'
  · rcases code_inv h1' with ⟨ws, Am, u, Rm, hm_eq, hAm_s, hbu, hcu⟩
    have hkill_hh : ∀ {w1' : T} (hs_lt_o : sz s < sz o) (j1 : T)
        (hbj1 : Code o w1 j1) (hcj1 : Code o j1 Rm)
        (hAm_w1 : Step w1' w1 Am), False := by
      intro w1' hs_lt_o j1 hbj1 hcj1 hAm_w1
      rcases dbl_raw hbj1 hcj1 with ⟨Aw1, hw1_eq⟩
      rcases code_unfold (hw1_eq ▸ hbj1) with ⟨_, _, hAw1_o, _, _⟩
      by_cases hAm_le : sz Am ≤ sz (p j1 (p j1 o))
      · have hAm_eq : Am = j1 := by
          rcases hAm_w1 with heq | hAm_w1
          · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz hw1_eq
            simp at hsz1 hsz2 hAm_le; omega
          · exact zeus hbj1 hcj1 hAm_w1 hAm_le
        subst hAm_eq
        rcases code_inv hcj1 with ⟨_, AAm, v, RAm, hAm_eq2, _, hbv, hcv⟩
        rcases hbv with rfl | hbv
        · rcases hcv with rfl | hcv
          · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
            rcases hch Rm (p Rm o) rfl with ⟨_, hlt⟩
            simp at hlt; omega
          · exact no_selfL_pair hcv
        · rcases hcv with rfl | hcv
          · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
            rcases hch Rm v rfl with ⟨hRm_lt, hv_lt⟩
            rcases h2' with rfl | h2'
            · rcases code_unfold (ho_eq ▸ hbv) with ⟨_, q, _, hbq, hcq⟩
              rcases hbq with rfl | hbq
              · rcases hcq with heq | hcq
                · injection heq with _ hrt; injection hrt with _ htRm
                  subst htRm; simp at hRm_lt; omega
                · exact no_selfL_pair hcq
              · rcases hcq with heq | hcq
                · injection heq with hrv hq_eq
                  subst hrv; subst hq_eq
                  have hsb := sz_bound hbq; simp at hsb; omega
                · rcases dbl_raw hbq hcq with ⟨ARm, hARm⟩
                  have hsb := sz_bound hcq
                  have hsz := congrArg sz hARm; simp at hsz hsb; omega
            · rcases dbl_raw h1' h2' with ⟨Am', hm_eq2⟩
              have h := hm_eq.symm.trans hm_eq2
              injection h with _ hRm_eq; subst hRm_eq
              simp at hRm_lt; omega
          · rcases dbl_raw hbv hcv with ⟨Ao', ho_eq2⟩
            have h := ho_eq.symm.trans ho_eq2
            injection h with _ hRt_eq
            injection hRt_eq with _ hrt_eq
            injection hrt_eq with _ htRm
            rcases h2' with rfl | h2'
            · rcases hbu with rfl | hbu
              · rcases hcu with rfl | hcu
                · have hsz := congrArg sz htRm; simp at hsz; omega
                · exact no_selfL_pair hcu
              · rcases hcu with rfl | hcu
                · injection htRm with hsw _; subst hsw
                  exact no_diag hbu
                · rcases dbl_raw hbu hcu with ⟨As, hAs⟩
                  have hsb := sz_bound hcu
                  have hsz1 := congrArg sz hAs; have hsz2 := congrArg sz htRm
                  simp at hsz1 hsz2 hsb; omega
            · rcases dbl_raw h1' h2' with ⟨Am', hm_eq2⟩
              have h := hm_eq.symm.trans hm_eq2
              injection h with _ hRm_eq
              have hsb := sz_bound h2'
              have hsz := congrArg sz (htRm.trans hRm_eq); simp at hsz hsb; omega
      · rcases hAm_w1 with heq | hAm_w1
        · rcases step_R_props (heq ▸ hAm_s) with ⟨_, hch⟩
          rcases hch Aw1 (p j1 (p j1 o)) hw1_eq with ⟨_, hlt⟩
          simp at hlt; omega
        · rcases code_unfold (hw1_eq ▸ hAm_w1) with ⟨_, j3, hAw1_w1', h1'', h2''⟩
          rcases h2'' with heq | h2''
          · have hsz := congrArg sz heq; simp at hsz hAm_le; omega
          · rcases h1'' with rfl | h1''
            · exact no_selfL_pair h2''
            · rcases code_inv h2'' with ⟨_, Aj3, j4, Cj3, hj3_eq, _, hb4, hc4⟩
              rcases hb4 with rfl | hb4
              · rcases hc4 with rfl | hc4
                · have hAm_lt : sz Am < sz j3 := by
                    have hsz := congrArg sz hj3_eq; simp at hsz; omega
                  have ho_lt : sz o < sz j3 := by
                    have hsz := congrArg sz hj3_eq; simp at hsz; omega
                  have hAw1_eq := super_zeus h1'' h2'' hAw1_w1' (boundR_step hAw1_o ho_lt) hAm_lt
                  subst hAw1_eq
                  rcases step_R_props (hj3_eq ▸ hAw1_o) with ⟨_, hch⟩
                  rcases hch (p j1 (p j1 o)) (p (p j1 (p j1 o)) Am) rfl with ⟨hlt, _⟩
                  simp at hlt; omega
                · exact no_selfL_pair hc4
              · rcases hc4 with rfl | hc4
                · by_cases hAm_lt : sz Am < sz j3
                  · have ho_lt : sz o < sz j3 := by
                      have hsz := congrArg sz hj3_eq; simp at hsz; omega
                    have hAw1_eq := super_zeus h1'' h2'' hAw1_w1' (boundR_step hAw1_o ho_lt) hAm_lt
                    subst hAw1_eq
                    rcases step_R_props (hj3_eq ▸ hAw1_o) with ⟨_, hch⟩
                    rcases hch (p j1 (p j1 o)) j4 rfl with ⟨hlt, _⟩
                    simp at hlt; omega
                  · rcases code_inv hb4 with ⟨_, AAm, v, RAm, hAm_eq2, _, hbv, hcv⟩
                    rcases hbv with rfl | hbv
                    · rcases hcv with rfl | hcv
                      · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
                        rcases hch j4 (p j4 (p j1 (p j1 o))) rfl with ⟨_, hlt⟩
                        simp at hlt; omega
                      · exact no_selfL_pair hcv
                    · rcases hcv with rfl | hcv
                      · rcases step_R_props (hAm_eq2 ▸ hAm_s) with ⟨_, hch⟩
                        rcases hch j4 v rfl with ⟨hj4_lt, hv_lt⟩
                        rcases code_unfold hbv with ⟨_, q', _, hbq', hcq'⟩
                        rcases hbq' with rfl | hbq'
                        · rcases hcq' with heq | hcq'
                          · injection heq with hj1v ho_vj
                            subst hj1v
                            rcases h2' with rfl | h2'
                            · have h := ho_eq.symm.trans ho_vj
                              injection h with _ hj4_eq
                              have hsz := congrArg sz hj4_eq; simp at hsz; omega
                            · rcases dbl_raw h1' h2' with ⟨Am', hm_eq2⟩
                              have h := hm_eq.symm.trans hm_eq2
                              injection h with _ hRm_eq; subst hRm_eq
                              rcases code_inv hcj1 with ⟨_, Av, _, Cv, hv_eq, _, _, _⟩
                              rcases code_shift_self_shape hv_eq (ho_vj ▸ hcj1) with ⟨r0, hj4_eq, _, _⟩
                              have hsz := congrArg sz hj4_eq; simp at hsz; omega
                          · exact no_selfL_pair hcq'
                        · rcases hcq' with heq | hcq'
                          · injection heq with _ hq'eq; subst hq'eq
                            have hsb := sz_bound hbq'; omega
                          · rcases dbl_raw hbq' hcq' with ⟨Aj4, hAj4⟩
                            have hsb := sz_bound hcq'
                            have hsz := congrArg sz hAj4; simp at hsz hsb; omega
                      · exact no_code_dbl_chain hbv hcv
                · rcases dbl_raw hb4 hc4 with ⟨AAm, hAAm⟩
                  rcases step_R_props (hAAm ▸ hAm_s) with ⟨_, hch⟩
                  rcases hch j4 (p j4 (p j1 (p j1 o))) rfl with ⟨_, hlt⟩
                  simp at hlt; omega
    rcases h2' with rfl | h2'
    · have hs_lt_o : sz s < sz o := by
        have hsz := congrArg sz ho_eq; simp at hsz; omega
      have hw_lt_o : sz w < sz o := by
        have hsz := congrArg sz ho_eq; simp at hsz; omega
      rcases code_unfold (hm_eq ▸ hmo) with ⟨w1', j1, hAm_w1, hbj1, hcj1⟩
      rcases hcj1 with heq | hcj1
      · rcases hbu with rfl | hbu
        · rcases hcu with rfl | hcu
          · injection heq with how _; subst how; omega
          · exact no_selfL_pair hcu
        · rcases hcu with rfl | hcu
          · injection heq with how _; subst how; omega
          · rcases dbl_raw hbu hcu with ⟨As, hAs⟩
            have hsb := sz_bound hcu
            have hsz1 := congrArg sz hAs; have hsz2 := congrArg sz heq
            simp at hsz1 hsz2 hsb; omega
      · rcases hbj1 with rfl | hbj1
        · exact no_selfL_pair hcj1
        · exact hkill_hh hs_lt_o j1 hbj1 hcj1 hAm_w1
    · rcases dbl_raw h1' h2' with ⟨Am', hm_eq2⟩
      have h := hm_eq.symm.trans hm_eq2
      injection h with _ hRm_eq
      by_cases ho_le : sz o ≤ sz (p w (p w s))
      · have how : o = w := zeus h1' h2' hmo ho_le
        subst how
        have htr : t = r := zeus hbr hcr h2' (by simp; omega)
        subst htr
        exact no_diag hcr
      · have hs_lt_o : sz s < sz o := by simp at ho_le; omega
        rcases code_unfold (hm_eq ▸ hmo) with ⟨w1', j1, hAm_w1, hbj1, hcj1⟩
        rcases hcj1 with heq | hcj1
        · have hsz := congrArg sz (hRm_eq.symm.trans heq); simp at hsz ho_le; omega
        · rcases hbj1 with rfl | hbj1
          · exact no_selfL_pair hcj1
          · exact hkill_hh hs_lt_o j1 hbj1 hcj1 hAm_w1

-- Universal helper: Code u (p B (p B y)) v with sz u + sz v + 1 < sz y is impossible
theorem no_small_sum_on_dblR {u B y v : T} (h : Code u (p B (p B y)) v)
    (hsum : sz u + sz v + 1 < sz y) : False := by
  rcases code_unfold h with ⟨_, q, _, hb, hc⟩
  rcases hb with rfl | hb
  · rcases hc with heq | hc
    · injection heq with _ hy_eq
      have hsz := congrArg sz hy_eq; simp at hsz; omega
    · exact no_selfL_pair hc
  · rcases hc with heq | hc
    · injection heq with _ hqy; subst hqy
      have hsb := sz_bound hb; omega
    · rcases dbl_raw hb hc with ⟨Au, hAu⟩
      have hsb := sz_bound hc
      have hsz := congrArg sz hAu; simp at hsz hsb; omega

-- Module 7A: no_d_hit_HR_hit_hr Case 1 (b = p o (p o a))
theorem no_d_hit_HR_hit_hr_case1 {u a x o m : T}
    (h1 : Step u a x) (hbm : Code (p o (p o a)) x m) : False := by
  rcases code_inv hbm with ⟨_, Ax, q, Cx, hx_eq, _, hbq, hcq⟩
  rcases step_R_props (hx_eq ▸ h1) with ⟨_, hch⟩
  rcases hbq with rfl | hbq
  · rcases hcq with rfl | hcq
    · rcases hch m (p m (p o (p o a))) rfl with ⟨_, hlt⟩
      simp at hlt; omega
    · exact no_selfL_pair hcq
  · rcases hcq with rfl | hcq
    · rcases hch m q rfl with ⟨hm_lt, hq_lt⟩
      rcases code_unfold hbq with ⟨_, w, _, hbw, hcw⟩
      rcases hbw with rfl | hbw
      · rcases hcw with heq | hcw
        · injection heq with hoq ha_eq
          subst o; subst ha_eq
          rcases h1 with heq1 | h1
          · have h := hx_eq.symm.trans heq1
            injection h with _ hmq
            injection hmq with hm_q _
            subst hm_q
            exact no_code_on_pair_selfL hbq
          · -- h1 : Code u (p q m) (p Ax (p m q)) grows => Code x u q ∧ Code x q m!
            rcases code_unfold h1 with ⟨_, r, hstep_q, hbr, hcr⟩
            rcases hcr with heq2 | hcr
            · have hsz1 := congrArg sz hx_eq; have hsz2 := congrArg sz heq2
              simp at hsz1 hsz2; omega
            · rcases hbr with rfl | hbr
              · exact no_selfL_pair hcr
              · rcases dbl_raw hbr hcr with ⟨Au, hu_eq⟩
                have hqr : q = r := by
                  rcases hstep_q with heq2 | hstep_q
                  · have hsz1 := congrArg sz hx_eq; have hsz2 := congrArg sz heq2
                    have hsz3 := congrArg sz hu_eq; simp at hsz1 hsz2 hsz3; omega
                  · exact zeus hbr hcr hstep_q (by
                      have hsz1 := congrArg sz hx_eq; simp at hsz1 ⊢; omega)
                subst r
                rcases code_inv hcr with ⟨_, Aq, v, Cq, hq_eq, _, hbv, hcv⟩
                have hsz_q : sz q = sz Aq + sz Cq + 1 := by
                  have := congrArg sz hq_eq; simp at this; exact this
                rcases hbv with rfl | hbv
                · rcases hcv with heq3 | hcv
                  · have hsz1 := congrArg sz hx_eq; have hsz2 := congrArg sz heq3
                    simp at hsz1 hsz2; omega
                  · exact no_selfL_pair hcv
                · rcases hcv with rfl | hcv
                  · rcases code_unfold (hx_eq ▸ hbv) with ⟨_, r0, _, hbr0, hcr0⟩
                    rcases hbr0 with rfl | hbr0
                    · rcases hcr0 with heq3 | hcr0
                      · injection heq3 with hmv hq_mm
                        subst hmv; have hsz := congrArg sz hq_mm; simp at hsz hsz_q; omega
                      · exact no_selfL_pair hcr0
                    · rcases hcr0 with heq3 | hcr0
                      · injection heq3 with hmv hr0q
                        subst hmv; subst hr0q; exact no_diag hbr0
                      · rcases dbl_raw hbr0 hcr0 with ⟨Av, hAv⟩
                        have hsb := sz_bound hcr0
                        have hsz := congrArg sz hAv; simp at hsz hsb hsz_q; omega
                  · rcases dbl_raw hbv hcv with ⟨Ax', hx_eq2⟩
                    have h := hx_eq.symm.trans hx_eq2
                    injection h with _ hmq_eq
                    injection hmq_eq with hmv _
                    subst hmv; exact no_diag hcv
        · exact no_selfL_pair hcw
      · rcases hcw with heq | hcw
        · injection heq with hoq hwa
          subst hoq; subst hwa
          have hsb := sz_bound hbw; omega
        · rcases dbl_raw hbw hcw with ⟨Am, hAm⟩
          have hsb := sz_bound hcw
          have hsz := congrArg sz hAm; simp at hsz hsb; omega
    · exact no_code_dbl_chain hbq hcq

-- Module 7B: no_d_hit_HR_hit_hr Case 3 (h2 : Code o a t, h3 : Code o t b)
theorem no_d_hit_HR_hit_hr_case3 {x z a b o m Ay u t : T}
    (hab : a ≠ b)
    (hz : Code z (p Ay (p b m)) a) (hb : Code x (p Ay (p b m)) b)
    (hbm : Code b x m) (h1 : Step u a x)
    (h2 : Code o a t) (h3 : Code o t b) : False := by
  rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
  rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
  have hbk_hc : Code a z k ∧ Code a k (p b m) := by
    rcases hbk with rfl | hbk
    · rcases hck with heq | hck
      · injection heq with hba _; exact False.elim (hab hba.symm)
      · exact False.elim (no_selfL_pair hck)
    · rcases hck with heq | hck
      · injection heq with hba _; exact False.elim (hab hba.symm)
      · exact ⟨hbk, hck⟩
  rcases hbk_hc with ⟨hbk_c, hck_c⟩
  rcases dbl_raw h2 h3 with ⟨Aa, ha_eq⟩
  rcases code_unfold (ha_eq ▸ h2) with ⟨wo, _, hAa_o, _, _⟩
  have hsb_b := sz_bound h3
  by_cases hx_le : sz x ≤ sz (p t (p t o))
  · -- Case 3A: sz x ≤ sz (p t (p t o)) => x = t!
    have hxt : x = t := by
      rcases h1 with heq | h1
      · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz ha_eq
        simp at hsz1 hsz2 hx_le; omega
      · exact zeus h2 h3 h1 hx_le
    subst hxt
    have hsb_m := sz_bound hbm
    rcases code_inv hck_c with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
    rcases hbj with rfl | hbj
    · rcases hcj with rfl | hcj
      · have ha_lt_k : sz a < sz k := by
          have hsz := congrArg sz hk_eq; simp at hsz; omega
        have hx_lt_k : sz x < sz k := by
          have hsz1 := congrArg sz hk_eq; have hsz2 := congrArg sz ha_eq
          simp at hsz1 hsz2; omega
        have hAy_eq := super_zeus hbk_c hck_c hAy_z (boundR_step hAy_x hx_lt_k) ha_lt_k
        subst hAy_eq
        rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
        rcases hch (p b m) (p (p b m) a) rfl with ⟨_, hlt⟩
        have hsz2 := congrArg sz ha_eq; simp at hlt hsz2; omega
      · exact no_selfL_pair hcj
    · rcases hcj with rfl | hcj
      · by_cases ha_lt_k : sz a < sz k
        · have hx_lt_k : sz x < sz k := by
            have hsz := congrArg sz ha_eq; simp at hsz; omega
          have hAy_eq := super_zeus hbk_c hck_c hAy_z (boundR_step hAy_x hx_lt_k) ha_lt_k
          subst hAy_eq
          rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
          rcases hch (p b m) j rfl with ⟨_, hj_lt⟩
          have hjx : j = x := zeus h2 h3 hbj (by simp; omega)
          subst hjx; omega
        · by_cases hj_le : sz j ≤ sz (p x (p x o))
          · have hjx : j = x := zeus h2 h3 hbj hj_le
            subst j
            rcases code_unfold (ha_eq ▸ hbj) with ⟨_, v, _, hbv, hcv⟩
            rcases hbv with rfl | hbv
            · rcases hcv with heq | hcv
              · injection heq with _ hxo; injection hxo with _ hobm
                subst hobm; exact no_code_pairL_same_arg h3 hbm
              · exact no_selfL_pair hcv
            · rcases hcv with heq | hcv
              · injection heq with _ hv_eq; subst hv_eq
                rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                rcases hbq with rfl | hbq
                · rcases hcq with heq2 | hcq
                  · have hsz := congrArg sz heq2; simp at hsz; omega
                  · exact no_selfL_pair hcq
                · rcases hcq with heq2 | hcq
                  · have hsz := congrArg sz heq2; simp at hsz; omega
                  · rcases dbl_raw hbq hcq with ⟨Ax, hAx⟩
                    have hsz := congrArg sz hAx; simp at hsz; omega
              · rcases dbl_raw hbv hcv with ⟨Ap, hAp⟩
                injection hAp with _ hm_eq
                rcases step_R_props (Or.inr (hm_eq ▸ hbm)) with ⟨_, hch⟩
                rcases hch v x rfl with ⟨_, hlt⟩; omega
          · rcases code_unfold (ha_eq ▸ hbj) with ⟨_, v, _, hbv, hcv⟩
            rcases hcv with heq | hcv
            · have hsz := congrArg sz heq; simp at hsz hj_le; omega
            · rcases hbv with rfl | hbv
              · exact no_selfL_pair hcv
              · rcases dbl_raw hbv hcv with ⟨Ap, hAp⟩
                injection hAp with _ hm_eq
                have hsz := congrArg sz hm_eq; simp at hsz hj_le; omega
      · rcases dbl_raw hbj hcj with ⟨Aa', ha_eq2⟩
        have h := ha_eq.symm.trans ha_eq2
        injection h with _ hR_eq
        injection hR_eq with hxj h_eq
        injection h_eq with _ hobm
        subst hobm
        exact no_code_pairL_same_arg h3 hbm
  · -- Case 3B: sz x > sz (p t (p t o))
    rcases h1 with rfl | h1
    · -- h1 raw: x = p u a
      rcases code_unfold hbm with ⟨_, q, _, hbq, hcq⟩
      rcases hbq with rfl | hbq
      · rcases hcq with heq | hcq
        · have h := ha_eq.symm.trans heq
          injection h with _ hR_eq
          injection hR_eq with htm hb_eq
          subst htm; subst hb_eq; simp at hsb_b; omega
        · exact no_selfL_pair hcq
      · rcases hcq with heq | hcq
        · have h := ha_eq.symm.trans heq
          injection h with hmAa hq_eq
          subst hmAa; subst hq_eq
          rcases code_inv hbq with ⟨_, Ab, v, Cb, hb_eq, _, hbv, hcv⟩
          have hsz_b : sz b = sz Ab + sz Cb + 1 := by
            have := congrArg sz hb_eq; simp at this; exact this
          rcases hbv with rfl | hbv
          · rcases hcv with heq2 | hcv
            · have hsz := congrArg sz heq2; simp at hsz; omega
            · exact no_selfL_pair hcv
          · rcases hcv with heq2 | hcv
            · have hsz := congrArg sz heq2; simp at hsz; omega
            · rcases dbl_raw hbv hcv with ⟨Am, hAm⟩
              rcases step_R_props (hAm ▸ hAa_o) with ⟨_, hch⟩
              rcases hch v (p v (p t (p t o))) rfl with ⟨_, hlt⟩
              simp at hlt; omega
        · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
          have hsb := sz_bound hcq
          have hsz1 := congrArg sz hAb; have hsz2 := congrArg sz ha_eq
          simp at hsz1 hsz2 hsb; omega
    · -- h1 hit: Code u (p Aa (p t (p t o))) x with sz x > sz (p t (p t o))
      rcases code_unfold (ha_eq ▸ h1) with ⟨wu, r, hAa_u, hbr, hcr⟩
      rcases hcr with heq | hcr
      · have hsz := congrArg sz heq; simp at hsz hx_le; omega
      · rcases hbr with rfl | hbr
        · exact no_selfL_pair hcr
        · rcases code_inv hcr with ⟨_, Ar, v, Cr, hr_eq, _, hbv, hcv⟩
          rcases hbv with rfl | hbv
          · rcases hcv with rfl | hcv
            · have hx_lt_r : sz x < sz r := by
                have hsz := congrArg sz hr_eq; simp at hsz; omega
              have ho_lt_r : sz o < sz r := by
                have hsz := congrArg sz hr_eq; simp at hsz; omega
              have hAa_eq := super_zeus hbr hcr hAa_u (boundR_step hAa_o ho_lt_r) hx_lt_r
              subst hAa_eq
              rcases step_R_props (hr_eq ▸ hAa_o) with ⟨_, hch⟩
              rcases hch (p t (p t o)) (p (p t (p t o)) x) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · exact no_selfL_pair hcv
          · rcases hcv with rfl | hcv
            · -- hcr is HR: hbv : Code (p t (p t o)) x v, Cr = p (p t (p t o)) v
              by_cases hx_lt_r : sz x < sz r
              · have ho_lt_r : sz o < sz r := by
                  have hsz := congrArg sz hr_eq; simp at hsz; omega
                have hAa_eq := super_zeus hbr hcr hAa_u (boundR_step hAa_o ho_lt_r) hx_lt_r
                subst hAa_eq
                rcases step_R_props (hr_eq ▸ hAa_o) with ⟨_, hch⟩
                rcases hch (p t (p t o)) v rfl with ⟨hlt, _⟩
                simp at hlt; omega
              · rcases code_inv hbm with ⟨_, Ax, q, Cx, hx_eq, _, hbq, hcq⟩
                rcases code_unfold (hx_eq ▸ hbv) with ⟨_, s, _, hbs, hcs⟩
                rcases hcs with heq | hcs
                · rcases hbs with rfl | hbs
                  · -- Cx = p v (p v (p t (p t o)))
                    rcases hbq with rfl | hbq
                    · rcases hcq with rfl | hcq
                      · injection heq with hvm h_eq
                        injection h_eq with _ hb_eq
                        have hsz := congrArg sz hb_eq; simp at hsz; omega
                      · exact no_selfL_pair hcq
                    · rcases hcq with rfl | hcq
                      · injection heq with hvm hq_eq
                        subst hvm; subst hq_eq
                        have hsb := sz_bound hbq; simp at hsb; omega
                      · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
                        have hsb := sz_bound hcq
                        have hsz1 := congrArg sz hAb; have hsz2 := congrArg sz heq
                        simp at hsz1 hsz2 hsb; omega
                  · -- Cx = p v s, hbs : Code v (p t (p t o)) s
                    rcases hbq with rfl | hbq
                    · rcases hcq with rfl | hcq
                      · -- hbm RR: p v s = p m (p m b) => m = v, s = p v b
                        injection heq with hvm hs_eq
                        subst m; subst hs_eq
                        rcases code_unfold hbs with ⟨w1, w, hvt_step, hbw, hcw⟩
                        rcases hbw with rfl | hbw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with ht_eq ho_eq
                            subst ht_eq; subst ho_eq
                            rcases code_unfold h3 with ⟨_, q1, _, hbq1, hcq1⟩
                            rcases hbq1 with rfl | hbq1
                            · rcases hcq1 with heq3 | hcq1
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · exact no_selfL_pair hcq1
                            · rcases hcq1 with heq3 | hcq1
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · rcases dbl_raw hbq1 hcq1 with ⟨Ap, hAp⟩
                                injection hAp with _ hv_eq
                                rcases hvt_step with heq3 | hvt_code
                                · injection heq3 with _ hbv_eq
                                  have hsz := congrArg sz (hbv_eq.trans hv_eq); simp at hsz; omega
                                · rcases code_grow_pairL_shape hvt_code with ⟨Au, Ru, hv_eq2, hcr1⟩
                                  have h := hv_eq.symm.trans hv_eq2
                                  injection h with hq1u hRu
                                  subst hq1u; subst hRu
                                  exact no_code_shift_self_pair hcr1
                          · exact no_selfL_pair hcw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with ht_eq how
                            subst ht_eq; subst how
                            rcases code_unfold h3 with ⟨_, q1, _, hbq1, hcq1⟩
                            rcases hbq1 with rfl | hbq1
                            · rcases hcq1 with heq3 | hcq1
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · exact no_selfL_pair hcq1
                            · rcases hcq1 with heq3 | hcq1
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · rcases dbl_raw hbq1 hcq1 with ⟨Ao, ho_eq⟩
                                rcases code_inv hbw with ⟨_, Av, r0, Cv, hv_eq, _, hr1, hr2⟩
                                have hsz_v : sz v = sz Av + sz Cv + 1 := by
                                  have := congrArg sz hv_eq; simp at this; exact this
                                rcases hr1 with rfl | hr1
                                · rcases hr2 with heq3 | hr2
                                  · have hsz := congrArg sz heq3; simp at hsz; omega
                                  · exact no_selfL_pair hr2
                                · rcases hr2 with rfl | hr2
                                  · rcases code_unfold hr1 with ⟨_, _, hstep_ov, _, _⟩
                                    rcases step_R_props (hv_eq ▸ hstep_ov) with ⟨_, hch⟩
                                    rcases hch o r0 rfl with ⟨hlt, _⟩; omega
                                  · rcases dbl_raw hr1 hr2 with ⟨Ap, hAp⟩
                                    injection hAp with _ hb_eq
                                    have hsz1 := congrArg sz hb_eq; have hsz2 := congrArg sz ho_eq
                                    simp at hsz1 hsz2; omega
                          · rcases dbl_raw hbw hcw with ⟨Av, hAv⟩
                            have hsz := congrArg sz hAv; simp at hsz; omega
                      · exact no_selfL_pair hcq
                    · rcases hcq with rfl | hcq
                      · -- hbm HR: p v s = p m q => m = v, q = s, hbq : Code v b s, hbs : Code v (p t (p t o)) s
                        injection heq with hvm hsq
                        subst m; subst q
                        rcases code_unfold hbs with ⟨_, w, _, hbw, hcw⟩
                        rcases hbw with rfl | hbw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with hts ho_eq
                            subst hts; subst ho_eq
                            have hsb_bq := sz_bound hbq
                            rcases code_inv h3 with ⟨_, At, q1, Ct, ht_eq, _, hb1, hc1⟩
                            have hsz_t : sz t = sz At + sz Ct + 1 := by
                              have := congrArg sz ht_eq; simp at this; exact this
                            rcases hb1 with rfl | hb1
                            · rcases hc1 with heq3 | hc1
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · exact no_selfL_pair hc1
                            · rcases hc1 with rfl | hc1
                              · simp at hsz_t
                                rcases code_unfold hb1 with ⟨_, r1, _, hr1, hr2⟩
                                rcases hr1 with rfl | hr1
                                · rcases hr2 with heq3 | hr2
                                  · rcases code_inv hbq with ⟨_, Ab, r2, Cb, hb_eq, _, hs1, hs2⟩
                                    have hsz_b : sz b = sz Ab + sz Cb + 1 := by
                                      have := congrArg sz hb_eq; simp at this; exact this
                                    rcases hs1 with rfl | hs1
                                    · rcases hs2 with heq4 | hs2
                                      · have hsz := congrArg sz heq4; simp at hsz; omega
                                      · exact no_selfL_pair hs2
                                    · rcases hs2 with heq4 | hs2
                                      · have hsz := congrArg sz heq4; simp at hsz; omega
                                      · rcases dbl_raw hs1 hs2 with ⟨Av, hv_eq⟩
                                        have h := heq3.symm.trans hv_eq
                                        injection h with _ hR_eq
                                        injection hR_eq with _ hb_eq2
                                        have hsz := congrArg sz hb_eq2; simp at hsz; omega
                                  · exact no_selfL_pair hr2
                                · rcases hr2 with rfl | hr2
                                  · have hsb_r1 := sz_bound hr1
                                    rcases code_inv hbq with ⟨_, Ab, r2, Cb, hb_eq, _, hs1, hs2⟩
                                    have hsz_b : sz b = sz Ab + sz Cb + 1 := by
                                      have := congrArg sz hb_eq; simp at this; exact this
                                    rcases hs1 with rfl | hs1
                                    · rcases hs2 with heq4 | hs2
                                      · have hsz := congrArg sz heq4; simp at hsz; omega
                                      · exact no_selfL_pair hs2
                                    · rcases hs2 with heq4 | hs2
                                      · have hsz := congrArg sz heq4; simp at hsz; omega
                                      · rcases dbl_raw hs1 hs2 with ⟨Av, hv_eq⟩
                                        injection hv_eq with _ hr1_eq
                                        have hsz := congrArg sz hr1_eq; simp at hsz hsb_r1; omega
                                  · rcases dbl_raw hr1 hr2 with ⟨Ab, hAb⟩
                                    have hsb_v := sz_bound hr2
                                    have hsz := congrArg sz hAb; simp at hsz hsb_v hsb_bq; omega
                              · rcases dbl_raw hb1 hc1 with ⟨Ap, hAp⟩
                                injection hAp with _ hv_eq
                                rcases code_inv (hv_eq ▸ hbq) with ⟨_, Ab, r2, Cb, hb_eq, _, hs1, hs2⟩
                                have hsz_b : sz b = sz Ab + sz Cb + 1 := by
                                  have := congrArg sz hb_eq; simp at this; exact this
                                rcases hs1 with rfl | hs1
                                · rcases hs2 with heq3 | hs2
                                  · have hsz := congrArg sz heq3; simp at hsz; omega
                                  · exact no_selfL_pair hs2
                                · rcases hs2 with rfl | hs2
                                  · exact no_small_sum_on_dblR hs1 (by simp at hsz_b; omega)
                                  · exact no_code_dbl_chain hs1 hs2
                          · exact no_selfL_pair hcw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with hts how
                            subst hts; subst how
                            exact no_code_3cyc hbw hbq h3
                          · rcases dbl_raw hbw hcw with ⟨Av, hv_eq⟩
                            have hsb_to := sz_bound hcw
                            have hb_lt_v : sz b < sz v := by
                              have hsz := congrArg sz hv_eq; simp at hsz hsb_to; omega
                            rcases code_inv hbq with ⟨_, Ab, s1, Cb, hb_eq, _, hs1, hs2⟩
                            have hsz_b : sz b = sz Ab + sz Cb + 1 := by
                              have := congrArg sz hb_eq; simp at this; exact this
                            rcases hs1 with rfl | hs1
                            · rcases hs2 with heq3 | hs2
                              · have hsz := congrArg sz heq3; simp at hsz; omega
                              · exact no_selfL_pair hs2
                            · have hs1_w : s1 = w := code_unique hs1 hbw
                              subst hs1_w
                              rcases hs2 with heq3 | hs2
                              · have hsz := congrArg sz heq3; simp at hsz hsb_to; omega
                              · have hCb_eq : Cb = p t o := code_unique hs2 hcw
                                subst hCb_eq; simp at hsz_b; omega
                      · -- hbm HH: sz Cx < sz b < max (sz o) (sz t)
                        rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
                        have hsb_Cx := sz_bound hcq
                        have hsz1 := congrArg sz hAb; have hsz2 := congrArg sz heq
                        simp at hsz1 hsz2 hsb_Cx
                        rcases code_unfold hbs with ⟨_, w, _, hbw, hcw⟩
                        rcases hbw with rfl | hbw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with hts ho_eq
                            subst hts; subst ho_eq; simp at hsb_b; omega
                          · exact no_selfL_pair hcw
                        · rcases hcw with heq2 | hcw
                          · injection heq2 with hts hwo
                            subst hts; subst hwo
                            have hsb_w := sz_bound hbw; omega
                          · rcases dbl_raw hbw hcw with ⟨Av, hAv⟩
                            have hsb_w := sz_bound hcw
                            have hsz3 := congrArg sz hAv; simp at hsz3 hsb_w; omega
                · rcases hbs with rfl | hbs
                  · exact no_selfL_pair hcs
                  · exact no_code_dbl_chain hbs hcs
            · -- hcr is HH: hbv : Code (p t (p t o)) x v, hcv : Code (p t (p t o)) v Cr
              rcases dbl_raw hbv hcv with ⟨Ax, hx_eq⟩
              by_cases hm_le : sz m ≤ sz (p v (p v (p t (p t o))))
              · have hmv : m = v := zeus hbv hcv hbm hm_le
                subst hmv
                rcases code_unfold (hx_eq ▸ hbm) with ⟨_, q, _, hbq, hcq⟩
                rcases hbq with rfl | hbq
                · rcases hcq with heq | hcq
                  · injection heq with _ h_eq; injection h_eq with _ hb_eq
                    have hsz := congrArg sz hb_eq; simp at hsz; omega
                  · exact no_selfL_pair hcq
                · rcases hcq with heq | hcq
                  · injection heq with _ hq_eq; subst hq_eq
                    have hsb := sz_bound hbq; simp at hsb; omega
                  · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
                    have hsb := sz_bound hcq
                    have hsz := congrArg sz hAb; simp at hsz hsb; omega
              · rcases code_unfold (hx_eq ▸ hbm) with ⟨_, q, _, hbq, hcq⟩
                rcases hcq with heq | hcq
                · have hsz := congrArg sz heq; simp at hsz hm_le; omega
                · rcases hbq with rfl | hbq
                  · exact no_selfL_pair hcq
                  · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
                    have hsz := congrArg sz hAb; simp at hsz hm_le; omega

-- Module 7C: no_d_hit_HR_hit_hr Case 2 Shape A (h1 RR or HR)
theorem no_d_hit_HR_hit_hr_case2_shapeA {x z a o m Ay t Aa Ra r r1 : T}
    (hab : a ≠ p o t)
    (hz : Code z (p Ay (p (p o t) m)) a) (hb : Code x (p Ay (p (p o t) m)) (p o t))
    (hbm : Code (p o t) x m) (ha_eq : a = p Aa Ra)
    (h2 : Code o a t) (hbr : Step t o r) (hcr : Step t r Ra)
    (hcr1_eq : Ra = p x r1) : False := by
  rcases hbr with rfl | hbr
  · rcases hcr with rfl | hcr
    · -- h2 RR: Ra = p t (p t o) => x = t!
      injection hcr1_eq with htx _; subst htx
      have hsz_t : sz m < sz t := by
        rcases code_inv hbm with ⟨_, At, q1, Ct, ht_eq, _, hs1, hs2⟩
        have hsz_t0 : sz t = sz At + sz Ct + 1 := by
          have := congrArg sz ht_eq; simp at this; exact this
        rcases hs1 with rfl | hs1
        · rcases hs2 with heq | hs2
          · have hsz := congrArg sz heq; simp at hsz; omega
          · exact False.elim (no_selfL_pair hs2)
        · rcases hs2 with heq | hs2
          · have hsz := congrArg sz heq; simp at hsz; omega
          · rcases dbl_raw hs1 hs2 with ⟨Ab, hAb⟩
            injection hAb with _ ht_eq2
            have h := ht_eq.symm.trans ht_eq2
            injection h with _ hCt_eq
            have hsb := sz_bound hs2
            have hsz := congrArg sz hCt_eq; simp at hsz hsb; omega
      have ha_gt : sz (p (p o t) m) < sz a := by
        by_cases hle : sz a ≤ sz (p (p o t) m)
        · exact False.elim (no_both_small_hr hab hz hb hle (by simp; omega))
        · omega
      rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
      rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
      rcases hbk with rfl | hbk
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · exact no_selfL_pair hck
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
          rcases hbj with rfl | hbj
          · rcases hcj with rfl | hcj
            · have ha_lt_k : sz a < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have ht_lt_k : sz t < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hAy_eq := super_zeus hbk hck hAy_z (boundR_step hAy_x ht_lt_k) ha_lt_k
              subst hAy_eq
              rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
              rcases hch (p (p o t) m) (p (p (p o t) m) a) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · exact no_selfL_pair hcj
          · rcases hcj with rfl | hcj
            · rcases code_unfold (ha_eq ▸ hbj) with ⟨_, v, _, hbv, hcv⟩
              rcases hbv with rfl | hbv
              · rcases hcv with heq | hcv
                · injection heq with _ hpo; injection hpo with _ ho_eq
                  have hsz := congrArg sz ho_eq; simp at hsz; omega
                · exact no_selfL_pair hcv
              · rcases hcv with heq | hcv
                · injection heq with htj hv_eq
                  subst htj; subst hv_eq
                  rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                  rcases hbq with rfl | hbq
                  · rcases hcq with heq2 | hcq
                    · have hsz := congrArg sz heq2; simp at hsz; omega
                    · exact no_selfL_pair hcq
                  · rcases hcq with heq2 | hcq
                    · have hsz := congrArg sz heq2; simp at hsz; omega
                    · rcases dbl_raw hbq hcq with ⟨At, hAt⟩
                      have hsz := congrArg sz hAt; simp at hsz; omega
                · rcases dbl_raw hbv hcv with ⟨Ap, hAp⟩
                  injection hAp with _ hm_eq
                  have hsb := sz_bound hcv
                  have hsz := congrArg sz hm_eq; simp at hsz hsb; omega
            · rcases dbl_raw hbj hcj with ⟨Aa', ha_eq2⟩
              have hj_eq : t = j := zeus hbj hcj h2 (by simp; omega)
              subst hj_eq
              rcases code_unfold (ha_eq2 ▸ h2) with ⟨_, v, _, hbv, hcv⟩
              rcases hbv with rfl | hbv
              · rcases hcv with heq | hcv
                · injection heq with _ hpo; injection hpo with _ ho_eq
                  have hsz := congrArg sz ho_eq; simp at hsz; omega
                · exact no_selfL_pair hcv
              · rcases hcv with heq | hcv
                · injection heq with _ hv_eq; subst hv_eq
                  have hsb := sz_bound hbv; simp at hsb; omega
                · rcases dbl_raw hbv hcv with ⟨Ao, hAo⟩
                  have hsb := sz_bound hcv
                  have hsz := congrArg sz hAo; simp at hsz hsb; omega
    · exact no_selfL_pair hcr
  · rcases hcr with rfl | hcr
    · -- h2 HR: Ra = p t r, hbr : Code t o r => x = t!
      injection hcr1_eq with htx _; subst htx
      have hbm_hr : ∃ At q1, t = p At (p m q1) ∧ sz m < sz t := by
        rcases code_inv hbm with ⟨_, At, q1, Ct, ht_eq, _, hs1, hs2⟩
        rcases hs1 with rfl | hs1
        · rcases hs2 with heq | hs2
          · have hsz1 := congrArg sz ht_eq; have hsz2 := congrArg sz heq; simp at hsz1 hsz2; omega
          · exact False.elim (no_selfL_pair hs2)
        · rcases hs2 with rfl | hs2
          · exact ⟨At, q1, ht_eq, by have hsz := congrArg sz ht_eq; simp at hsz; omega⟩
          · rcases dbl_raw hs1 hs2 with ⟨Ab, hAb⟩
            injection hAb with _ ht_eq2
            have h := ht_eq.symm.trans ht_eq2
            injection h with _ hCt_eq
            have hsb := sz_bound hs2
            have hsz := congrArg sz hCt_eq; simp at hsz hsb; omega
      rcases hbm_hr with ⟨At, q1, ht_eq, hm_lt_t⟩
      have ha_gt : sz (p (p o t) m) < sz a := by
        by_cases hle : sz a ≤ sz (p (p o t) m)
        · exact False.elim (no_both_small_hr hab hz hb hle (by simp; omega))
        · omega
      rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
      rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
      rcases hbk with rfl | hbk
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · exact no_selfL_pair hck
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
          rcases hbj with rfl | hbj
          · rcases hcj with rfl | hcj
            · have ha_lt_k : sz a < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have ht_lt_k : sz t < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hAy_eq := super_zeus hbk hck hAy_z (boundR_step hAy_x ht_lt_k) ha_lt_k
              subst hAy_eq
              rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
              rcases hch (p (p o t) m) (p (p (p o t) m) a) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · exact no_selfL_pair hcj
          · rcases hcj with rfl | hcj
            · rcases code_unfold (ha_eq ▸ hbj) with ⟨_, v, _, hbv, hcv⟩
              rcases hbv with rfl | hbv
              · rcases hcv with heq | hcv
                · injection heq with htj hr_eq
                  subst htj; subst hr_eq
                  have hsb := sz_bound hbr; simp at hsb; omega
                · exact no_selfL_pair hcv
              · rcases hcv with heq | hcv
                · injection heq with htj hvr
                  subst htj; subst hvr
                  rcases code_unfold hbv with ⟨_, q, _, hbq, hcq⟩
                  rcases hbq with rfl | hbq
                  · rcases hcq with heq2 | hcq
                    · have hsz := congrArg sz heq2; simp at hsz; omega
                    · exact no_selfL_pair hcq
                  · rcases hcq with rfl | hcq
                    · rcases code_unfold (ht_eq ▸ hbq) with ⟨_, s', _, hs1', hs2'⟩
                      rcases hs1' with rfl | hs1'
                      · rcases hs2' with heq2 | hs2'
                        · injection heq2 with hmq _; have hsz := congrArg sz hmq; simp at hsz; omega
                        · exact no_selfL_pair hs2'
                      · rcases hs2' with heq2 | hs2'
                        · injection heq2 with hmq _; have hsz := congrArg sz hmq; simp at hsz; omega
                        · rcases dbl_raw hs1' hs2' with ⟨Ar, hAr⟩
                          have hsb := sz_bound hs2'
                          have hsz := congrArg sz hAr; simp at hsz hsb; omega
                    · rcases dbl_raw hbq hcq with ⟨At', ht_eq2⟩
                      have h := ht_eq.symm.trans ht_eq2
                      injection h with _ hmq_eq
                      injection hmq_eq with hmq _
                      subst hmq; exact no_selfR hcq
                · rcases dbl_raw hbv hcv with ⟨Ap, hAp⟩
                  injection hAp with _ hm_eq
                  have hsb := sz_bound hcv
                  have hsz := congrArg sz hm_eq; simp at hsz hsb; omega
            · rcases dbl_raw hbj hcj with ⟨Aa', ha_eq2⟩
              have hj_eq : t = j := zeus hbj hcj h2 (by simp; omega)
              subst hj_eq
              rcases code_unfold (ha_eq2 ▸ h2) with ⟨_, v, _, hbv, hcv⟩
              rcases hbv with rfl | hbv
              · rcases hcv with heq | hcv
                · injection heq with _ hpo; injection hpo with _ ho_eq
                  have hsz := congrArg sz ho_eq; simp at hsz; omega
                · exact no_selfL_pair hcv
              · rcases hcv with heq | hcv
                · injection heq with _ hv_eq; subst hv_eq
                  have hsb := sz_bound hbv; simp at hsb; omega
                · rcases dbl_raw hbv hcv with ⟨Ao, hAo⟩
                  have hsb := sz_bound hcv
                  have hsz := congrArg sz hAo; simp at hsz hsb; omega
    · -- h2 HH: hbr : Code t o r, hcr : Code t r Ra => o = p Ao (p r (p r t)), sz x < sz Ra < sz o!
      rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
      have hsb_Ra := sz_bound hcr
      have hx_lt_o : sz x < sz o := by
        have hsz1 := congrArg sz ho_eq; have hsz2 := congrArg sz hcr1_eq
        simp at hsz1 hsz2 hsb_Ra; omega
      rcases code_inv hbm with ⟨_, Ax, s1, Cx, hx_eq, _, hs1, hs2⟩
      have hsz_x : sz x = sz Ax + sz Cx + 1 := by
        have := congrArg sz hx_eq; simp at this; exact this
      rcases hs1 with rfl | hs1
      · rcases hs2 with heq | hs2
        · have hsz := congrArg sz heq; simp at hsz; omega
        · exact no_selfL_pair hs2
      · rcases code_unfold hs1 with ⟨_, _, hmo, _, _⟩
        rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
        rcases hch r (p r t) rfl with ⟨hr_lt_m, hrt_lt_m⟩
        rcases hs2 with heq | hs2
        · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz hcr1_eq
          simp at hsz1 hsz2 hrt_lt_m hsb_Ra; omega
        · rcases dbl_raw hs1 hs2 with ⟨Ab, hAb⟩
          injection hAb with _ ht_eq
          have hsz := congrArg sz ht_eq; simp at hsz hrt_lt_m; omega

-- Helper: Code t o t forces o = p Ao (p t (p t t))
theorem code_selfL_shape {t o : T} (h : Code t o t) : ∃ Ao, o = p Ao (p t (p t t)) := by
  rcases code_inv h with ⟨_, Ao, q, Co, ho_eq, _, hbq, hcq⟩
  rcases hbq with rfl | hbq
  · rcases hcq with rfl | hcq
    · exact ⟨Ao, ho_eq⟩
    · exact False.elim (no_selfL_pair hcq)
  · exact False.elim (no_diag hbq)

-- Module 7D: no_d_hit_HR_hit_hr Case 2 Shape B2 (hcr1 HH: hbv : Code Ra x v, hcv : Code Ra v Cr1)
theorem no_d_hit_HR_hit_hr_case2_shapeB2 {x o m t Aa Ra r v Cr1 : T}
    (hbm : Code (p o t) x m) (h2 : Code o (p Aa Ra) t)
    (hbr : Step t o r) (hcr : Step t r Ra)
    (hbv : Code Ra x v) (hcv : Code Ra v Cr1) : False := by
  have hkill_t_gt : ∀ {u' w : T} (ht_gt_Ra : sz Ra < sz t) (ht_gt_u : sz u' < sz t)
      (hmo : Step w u' o), False := by
    intro u' w ht_gt_Ra ht_gt_u hmo
    rcases hbr with rfl | hbr
    · rcases hcr with rfl | hcr
      · simp at ht_gt_Ra; omega
      · exact no_selfL_pair hcr
    · rcases hcr with rfl | hcr
      · simp at ht_gt_Ra; omega
      · rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
        rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
        rcases hch r (p r t) rfl with ⟨_, hrt_lt⟩
        simp at hrt_lt; omega
  rcases dbl_raw hbv hcv with ⟨Ax, hx_eq⟩
  by_cases hm_le : sz m ≤ sz (p v (p v Ra))
  · have hmv : m = v := zeus hbv hcv hbm hm_le
    subst hmv
    rcases code_unfold (hx_eq ▸ hbm) with ⟨_, q, _, hbq, hcq⟩
    rcases hbq with rfl | hbq
    · rcases hcq with heq | hcq
      · injection heq with _ h_eq; injection h_eq with _ hRa_eq
        exact no_code_R_eq_pair (hRa_eq.symm ▸ h2)
      · exact no_selfL_pair hcq
    · rcases hcq with heq | hcq
      · injection heq with _ hq_eq; subst hq_eq
        rcases code_unfold hbq with ⟨w0, w, hvo_step, hbw, hcw⟩
        rcases hbw with rfl | hbw
        · rcases hcw with heq2 | hcw
          · have hsz := congrArg sz heq2; simp at hsz
            exact hkill_t_gt (by omega) (by omega) hvo_step
          · exact no_selfL_pair hcw
        · rcases hcw with heq2 | hcw
          · have hsz := congrArg sz heq2; simp at hsz
            exact hkill_t_gt (by omega) (by omega) hvo_step
          · rcases dbl_raw hbw hcw with ⟨Av, hAv⟩
            have hsz := congrArg sz hAv; simp at hsz; omega
      · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
        injection hAb with _ ht_eq
        have hsb := sz_bound hcq
        rcases code_unfold hbq with ⟨w0, _, hvo_step, _, _⟩
        have hsz := congrArg sz ht_eq; simp at hsz hsb
        exact hkill_t_gt (by omega) (by omega) hvo_step
  · rcases code_unfold (hx_eq ▸ hbm) with ⟨_, q, _, hbq, hcq⟩
    rcases hcq with heq | hcq
    · have hsz := congrArg sz heq; simp at hsz hm_le; omega
    · rcases hbq with rfl | hbq
      · exact no_selfL_pair hcq
      · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
        injection hAb with _ ht_eq
        rcases code_unfold hbq with ⟨w0, _, hmo_step, _, _⟩
        have hsz := congrArg sz ht_eq; simp at hsz hm_le
        exact hkill_t_gt (by omega) (by omega) hmo_step

-- Module 7E: no_d_hit_HR_hit_hr Case 2 Shape B3 (hcr1 HR: hbv : Code Ra x v)
theorem no_d_hit_HR_hit_hr_case2_shapeB3 {x o m t Aa Ra r v : T}
    (hbm : Code (p o t) x m) (h2 : Code o (p Aa Ra) t)
    (hbr : Step t o r) (hcr : Step t r Ra) (hbv : Code Ra x v) : False := by
  rcases code_inv hbm with ⟨_, Ax, q, Cx, hx_eq, _, hbq, hcq⟩
  rcases code_unfold (hx_eq ▸ hbv) with ⟨_, s, _, hbs, hcs⟩
  rcases hbq with rfl | hbq
  · rcases hcq with rfl | hcq
    · -- hbm RR: Cx = p m (p m (p o t))
      rcases hbs with rfl | hbs
      · rcases hcs with heq | hcs
        · injection heq with _ h_eq; injection h_eq with _ hRa_eq
          exact no_code_R_eq_pair (hRa_eq.symm ▸ h2)
        · exact no_selfL_pair hcs
      · rcases hcs with heq | hcs
        · injection heq with hvm hs_eq
          subst hvm; subst hs_eq
          have hsb_hbs := sz_bound hbs
          rcases hbr with rfl | hbr
          · rcases hcr with rfl | hcr
            · rcases code_unfold hbs with ⟨_, w, _, hbw, hcw⟩
              rcases hbw with rfl | hbw
              · rcases hcw with heq2 | hcw
                · have hsz := congrArg sz heq2; simp at hsz; omega
                · exact no_selfL_pair hcw
              · rcases hcw with heq2 | hcw
                · have hsz := congrArg sz heq2; simp at hsz; omega
                · rcases dbl_raw hbw hcw with ⟨Am, hAm⟩
                  have hsz := congrArg sz hAm; simp at hsz; omega
            · exact no_selfL_pair hcr
          · rcases hcr with rfl | hcr
            · have hsb_r := sz_bound hbr
              rcases code_unfold hbs with ⟨_, w, _, hbw, hcw⟩
              rcases hbw with rfl | hbw
              · rcases hcw with heq2 | hcw
                · have hsz := congrArg sz heq2; simp at hsz hsb_r; omega
                · exact no_selfL_pair hcw
              · rcases hcw with heq2 | hcw
                · have hsz := congrArg sz heq2; simp at hsz hsb_r; omega
                · rcases dbl_raw hbw hcw with ⟨Am, hAm⟩
                  have hsz := congrArg sz hAm; simp at hsz; omega
            · rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
              have hsb_Ra := sz_bound hcr
              have hsz := congrArg sz ho_eq; simp at hsz hsb_Ra hsb_hbs; omega
        · -- hbs, hcs HH
          rcases dbl_raw hbs hcs with ⟨ARa, hRa_eq⟩
          have hsb_hcs := sz_bound hcs
          rcases hbr with rfl | hbr
          · rcases hcr with rfl | hcr
            · exact no_code_dbl_chain hbs hcs
            · exact no_selfL_pair hcr
          · rcases hcr with rfl | hcr
            · injection hRa_eq with _ hr_eq
              have hsb_r := sz_bound hbr
              have hsz := congrArg sz hr_eq; simp at hsz hsb_r hsb_hcs; omega
            · rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
              have hsb_Ra := sz_bound hcr
              have hsz1 := congrArg sz ho_eq; have hsz2 := congrArg sz hRa_eq
              simp at hsz1 hsz2 hsb_Ra hsb_hcs; omega
    · exact no_selfL_pair hcq
  · rcases hcq with rfl | hcq
    · -- hbm HR: hbq : Code m (p o t) q, Cx = p m q
      rcases hbs with rfl | hbs
      · rcases hcs with heq | hcs
        · injection heq with hvm hq_eq
          subst hvm; subst hq_eq
          rcases code_unfold hbq with ⟨w0, w, hmo_step, hbw, hcw⟩
          have hkill_t : sz Ra < sz t → sz m < sz t → False := by
            intro h1_lt h2_lt
            rcases hbr with rfl | hbr
            · rcases hcr with rfl | hcr
              · simp at h1_lt; omega
              · exact no_selfL_pair hcr
            · rcases hcr with rfl | hcr
              · simp at h1_lt; omega
              · rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
                rcases step_R_props (ho_eq ▸ hmo_step) with ⟨_, hch⟩
                rcases hch r (p r t) rfl with ⟨_, hrt_lt⟩
                simp at hrt_lt; omega
          rcases hbw with rfl | hbw
          · rcases hcw with heq2 | hcw
            · have hsz := congrArg sz heq2; simp at hsz
              exact hkill_t (by omega) (by omega)
            · exact no_selfL_pair hcw
          · rcases hcw with heq2 | hcw
            · have hsz := congrArg sz heq2; simp at hsz
              exact hkill_t (by omega) (by omega)
            · rcases dbl_raw hbw hcw with ⟨Am, hAm⟩
              have hsz := congrArg sz hAm; simp at hsz; omega
        · exact no_selfL_pair hcs
      · rcases hcs with heq | hcs
        · -- hbs hit, hcs raw: v = m, q = s, hbq : Code m (p o t) s, hbs : Code m Ra s
          injection heq with hvm hsq
          subst v; subst q
          rcases hbr with rfl | hbr
          · rcases hcr with rfl | hcr
            · -- h2 RR: Ra = p t (p t o)
              rcases code_unfold hbs with ⟨w1, w, hmt_step, hbw, hcw⟩
              rcases hbw with rfl | hbw
              · rcases hcw with heq2 | hcw
                · injection heq2 with hts ho_eq
                  subst hts; subst ho_eq
                  rcases code_unfold hbq with ⟨_, q1, _, h1', h2'⟩
                  rcases h1' with rfl | h1'
                  · rcases h2' with heq3 | h2'
                    · have hsz := congrArg sz heq3; simp at hsz; omega
                    · exact no_selfL_pair h2'
                  · rcases h2' with heq3 | h2'
                    · have hsz := congrArg sz heq3; simp at hsz; omega
                    · rcases dbl_raw h1' h2' with ⟨Am, hm_eq⟩
                      have hsq1 : t = q1 := by
                        rcases hmt_step with heq3 | hmt_code
                        · have hsz1 := congrArg sz heq3; have hsz2 := congrArg sz hm_eq
                          simp at hsz1 hsz2; omega
                        · exact zeus h1' h2' hmt_code (by simp; omega)
                      subst hsq1; exact no_diag h2'
                · exact no_selfL_pair hcw
              · rcases hcw with heq2 | hcw
                · injection heq2 with hts how
                  subst hts; subst w
                  rcases code_unfold hbq with ⟨_, q1, _, h1', h2'⟩
                  rcases h1' with rfl | h1'
                  · rcases h2' with heq3 | h2'
                    · have hsz := congrArg sz heq3; simp at hsz; omega
                    · exact no_selfL_pair h2'
                  · have hq1_eq : q1 = o := code_unique h1' hbw
                    subst q1
                    rcases h2' with heq3 | h2'
                    · have hsz := congrArg sz heq3; simp at hsz; omega
                    · rcases dbl_raw h1' h2' with ⟨Am, hm_eq⟩
                      have hto : t = o := by
                        rcases hmt_step with heq3 | hmt_code
                        · have hsz1 := congrArg sz heq3; have hsz2 := congrArg sz hm_eq
                          simp at hsz1 hsz2; omega
                        · exact zeus h1' h2' hmt_code (by simp; omega)
                      subst hto; exact no_diag h2'
                · rcases dbl_raw hbw hcw with ⟨Am, hm_eq⟩
                  have hsb_to := sz_bound hcw
                  rcases code_unfold hbq with ⟨_, q1, _, h1', h2'⟩
                  rcases h1' with rfl | h1'
                  · rcases h2' with heq2 | h2'
                    · have hsz1 := congrArg sz hm_eq; have hsz2 := congrArg sz heq2
                      simp at hsz1 hsz2 hsb_to; omega
                    · exact no_selfL_pair h2'
                  · have hq1_w : q1 = w := code_unique h1' hbw
                    subst hq1_w
                    rcases h2' with heq2 | h2'
                    · have hsz := congrArg sz heq2; simp at hsz hsb_to; omega
                    · have ht_eq : t = p t o := code_unique h2' hcw
                      have hsz := congrArg sz ht_eq; simp at hsz; omega
            · exact no_selfL_pair hcr
          · rcases hcr with rfl | hcr
            · -- h2 HR: Ra = p t r, hbr : Code t o r!
              rcases code_unfold hbq with ⟨w1, q1, hmo, h1', h2'⟩
              rcases code_unfold hbs with ⟨w2, w, hmt, hbw, hcw⟩
              rcases h1' with rfl | h1'
              · rcases h2' with rfl | h2'
                · -- t = p s (p s m)
                  rcases hbw with rfl | hbw
                  · rcases hcw with rfl | hcw
                    · rcases code_selfL_shape hbr with ⟨Ao, ho_eq⟩
                      rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
                      rcases hch (p s (p s m)) (p (p s (p s m)) (p s (p s m))) rfl with ⟨hlt, _⟩
                      simp at hlt; omega
                    · exact no_selfL_pair hcw
                  · rcases hcw with rfl | hcw
                    · -- r = p s w, hbw : Code s m w
                      rcases code_inv hbr with ⟨_, Ao, q3, Co, ho_eq, _, hbq3, hcq3⟩
                      rcases hbq3 with rfl | hbq3
                      · rcases hcq3 with rfl | hcq3
                        · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
                          rcases hch (p s w) (p (p s w) (p s (p s m))) rfl with ⟨_, hlt⟩
                          simp at hlt; omega
                        · exact no_selfL_pair hcq3
                      · rcases hcq3 with rfl | hcq3
                        · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
                          rcases hch (p s w) q3 rfl with ⟨hr_lt, hq3_lt⟩
                          rcases code_unfold hbq3 with ⟨_, u', _, hbu', hcu'⟩
                          rcases hbu' with rfl | hbu'
                          · rcases hcu' with heq2 | hcu'
                            · injection heq2 with hsq3 hm_eq
                              subst hsq3; subst hm_eq
                              exact no_code_on_pair_selfL hbw
                            · exact no_selfL_pair hcu'
                          · rcases hcu' with heq2 | hcu'
                            · injection heq2 with hsq3 hmu'
                              subst hsq3; subst hmu'
                              have hsb := sz_bound hbu'; simp at hr_lt hsb; omega
                            · rcases dbl_raw hbu' hcu' with ⟨Ar, hAr⟩
                              have hsb := sz_bound hcu'
                              have hsz := congrArg sz hAr; simp at hsz hsb hr_lt; omega
                        · rcases dbl_raw hbq3 hcq3 with ⟨At, ht_eq⟩
                          injection ht_eq with _ hsm_eq
                          injection hsm_eq with hsq3 hm_eq
                          subst hsq3; subst hm_eq
                          exact no_code_on_pair_selfL hbw
                    · rcases hmt with heq2 | hmt_code
                      · injection heq2 with _ hsm_eq
                        have hsz := congrArg sz hsm_eq; simp at hsz; omega
                      · rcases step_R_props (Or.inr hmt_code) with ⟨_, hch⟩
                        rcases hch s m rfl with ⟨_, hlt⟩; omega
                · exact no_selfL_pair h2'
              · rcases h2' with rfl | h2'
                · -- t = p s q1, h1' : Code s m q1, hmt : Step w2 m (p s q1) => no_code_and_step_pair!
                  exact no_code_and_step_pair h1' hmt
                · -- h1' : Code s m q1, h2' : Code s q1 t => dbl_raw gives m = p Am (p q1 (p q1 s))!
                  rcases dbl_raw h1' h2' with ⟨Am, hm_eq⟩
                  have hsb_t := sz_bound h2'
                  have ht_eq_q1 : t = q1 := by
                    rcases hmt with heq2 | hmt_code
                    · have hsz1 := congrArg sz heq2; have hsz2 := congrArg sz hm_eq
                      simp at hsz1 hsz2 hsb_t; omega
                    · exact zeus h1' h2' hmt_code (by simp at hsb_t ⊢; omega)
                  subst ht_eq_q1
                  exact no_selfR h2'
            · -- h2 HH: hbr : Code t o r, hcr : Code t r Ra => no_code_step_dbl!
              rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
              rcases code_unfold hbq with ⟨w1, q1, hmo, h1', h2'⟩
              rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
              rcases hch r (p r t) rfl with ⟨_, hrt_lt⟩
              rcases h1' with rfl | h1'
              · rcases h2' with heq2 | h2'
                · have hsz := congrArg sz heq2; simp at hsz hrt_lt; omega
                · exact no_selfL_pair h2'
              · exact no_code_step_dbl h1' h2' hbr hcr hmo
        · -- hbs hit, hcs hit: Ra = p ARa (p s (p s v))
          rcases dbl_raw hbs hcs with ⟨ARa, hRa_eq⟩
          have hsb_mq := sz_bound hcs
          rcases hbr with rfl | hbr
          · rcases hcr with rfl | hcr
            · exact no_code_dbl_chain hbs hcs
            · exact no_selfL_pair hcr
          · rcases hcr with rfl | hcr
            · injection hRa_eq with _ hr_eq
              rcases code_unfold hbq with ⟨w0, _, hmo, _, _⟩
              rcases code_unfold hbs with ⟨w1, _, hvt, _, _⟩
              rcases code_inv hbr with ⟨_, Ao, k1, Co, ho_eq, _, hk1, hk2⟩
              rcases hk1 with rfl | hk1
              · rcases hk2 with rfl | hk2
                · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
                  rcases hch r (p r t) rfl with ⟨hr_lt, _⟩
                  have hsz := congrArg sz hr_eq; simp at hsz hsb_mq; omega
                · exact no_selfL_pair hk2
              · rcases hk2 with rfl | hk2
                · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
                  rcases hch r k1 rfl with ⟨hr_lt, _⟩
                  have hsz := congrArg sz hr_eq; simp at hsz hsb_mq; omega
                · rcases dbl_raw hk1 hk2 with ⟨At, ht_eq⟩
                  rcases step_R_props (ht_eq ▸ hvt) with ⟨_, hch⟩
                  rcases hch k1 (p k1 r) rfl with ⟨_, hkr_lt⟩
                  have hsz := congrArg sz hr_eq; simp at hsz hkr_lt; omega
            · rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
              rcases code_unfold hbq with ⟨w0, _, hmo, _, _⟩
              rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
              rcases hch r (p r t) rfl with ⟨hr_lt, hrt_lt⟩
              have hsb_Ra := sz_bound hcr
              have hsz := congrArg sz hRa_eq; simp at hsz hsb_Ra hsb_mq hrt_lt; omega
    · -- hbm HH: hbq : Code m (p o t) q, hcq : Code m q Cx => t = p q (p q m)!
      rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
      injection hAb with _ ht_eq
      have hsb_Cx := sz_bound hcq
      rcases hbr with rfl | hbr
      · rcases hcr with rfl | hcr
        · -- h2 RR: Ra = p t (p t o), sz Cx < sz t < sz Ra
          rcases hbs with rfl | hbs
          · rcases hcs with heq | hcs
            · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz ht_eq
              simp at hsz1 hsz2 hsb_Cx; omega
            · exact no_selfL_pair hcs
          · rcases hcs with heq | hcs
            · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz ht_eq
              simp at hsz1 hsz2 hsb_Cx
              exact no_small_on_dblR hbs (by omega) (by omega)
            · exact no_code_dbl_chain hbs hcs
        · exact no_selfL_pair hcr
      · rcases hcr with rfl | hcr
        · -- h2 HR: Ra = p t r, hbr : Code t o r, sz Cx < sz t < sz Ra
          rcases hbs with rfl | hbs
          · rcases hcs with heq | hcs
            · have hsz1 := congrArg sz heq; have hsz2 := congrArg sz ht_eq
              simp at hsz1 hsz2 hsb_Cx; omega
            · exact no_selfL_pair hcs
          · rcases hcs with heq | hcs
            · rcases code_unfold hbs with ⟨_, _, hvt, _, _⟩
              rcases step_R_props (ht_eq ▸ hvt) with ⟨_, hch⟩
              rcases hch q m rfl with ⟨hq_lt, hm_lt⟩
              have hsz := congrArg sz heq; simp at hsz hsb_Cx; omega
            · rcases dbl_raw hbs hcs with ⟨ARa, hRa_eq⟩
              injection hRa_eq with _ hr_eq
              rcases code_unfold hbs with ⟨_, _, hvt, _, _⟩
              rcases step_R_props (ht_eq ▸ hvt) with ⟨_, hch⟩
              rcases hch q m rfl with ⟨hq_lt, hm_lt⟩
              rcases code_unfold hbq with ⟨_, _, hmo, _, _⟩
              rcases code_inv hbr with ⟨_, Ao, k1, Co, ho_eq, _, hk1, hk2⟩
              rcases hk1 with rfl | hk1
              · rcases hk2 with rfl | hk2
                · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch2⟩
                  rcases hch2 r (p r t) rfl with ⟨hr_lt, _⟩
                  have hsz := congrArg sz hr_eq; simp at hsz; omega
                · exact no_selfL_pair hk2
              · rcases hk2 with rfl | hk2
                · rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch2⟩
                  rcases hch2 r k1 rfl with ⟨hr_lt, _⟩
                  have hsz := congrArg sz hr_eq; simp at hsz; omega
                · rcases dbl_raw hk1 hk2 with ⟨At, ht_eq2⟩
                  have h := ht_eq.symm.trans ht_eq2
                  injection h with _ hqm_eq
                  injection hqm_eq with _ hm_eq
                  have hsz1 := congrArg sz hm_eq; have hsz2 := congrArg sz hr_eq
                  simp at hsz1 hsz2; omega
        · -- h2 HH: o = p Ao (p r (p r t)), step_R_props hmo gives sz t < sz m!
          rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
          rcases code_unfold hbq with ⟨_, _, hmo, _, _⟩
          rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
          rcases hch r (p r t) rfl with ⟨_, hrt_lt⟩
          have hsz := congrArg sz ht_eq; simp at hsz hrt_lt; omega

-- Module 7F: no_d_hit_HR_hit_hr Case 2 Shape B1 (hcr1 RR: Cr1 = p Ra (p Ra x))
theorem no_d_hit_HR_hit_hr_case2_shapeB1 {x z a o m Ay u t Aa Ra r r1 Ar1 wu wo : T}
    (hab : a ≠ p o t)
    (hz : Code z (p Ay (p (p o t) m)) a) (hb : Code x (p Ay (p (p o t) m)) (p o t))
    (hbm : Code (p o t) x m) (ha_eq : a = p Aa Ra)
    (h2 : Code o a t) (hAa_o : Step wo o Aa) (hbr : Step t o r) (hcr : Step t r Ra)
    (hAa_u : Step wu u Aa) (hbr1 : Code x u r1) (hcr1 : Code x r1 Ra)
    (hr1_eq : r1 = p Ar1 (p Ra (p Ra x))) : False := by
  have hsmall : sz Ra < sz o ∧ sz x < sz o := by
    by_cases hor : sz o < sz r1
    · have hx_lt : sz x < sz r1 := by
        have hsz := congrArg sz hr1_eq; simp at hsz; omega
      have hAa_eq := super_zeus hbr1 hcr1 hAa_u (boundR_step hAa_o hor) hx_lt
      subst hAa_eq
      rcases step_R_props (hr1_eq ▸ hAa_o) with ⟨_, hch⟩
      rcases hch Ra (p Ra x) rfl with ⟨h1_lt, h2_lt⟩
      simp at h2_lt; exact ⟨h1_lt, by omega⟩
    · have hsz := congrArg sz hr1_eq; simp at hsz; exact ⟨by omega, by omega⟩
  rcases hsmall with ⟨hRa_lt_o, hx_lt_o⟩
  rcases hbr with rfl | hbr
  · rcases hcr with rfl | hcr
    · simp at hRa_lt_o; omega
    · exact no_selfL_pair hcr
  · rcases hcr with rfl | hcr
    · -- h2 HR: Ra = p t r, hbr : Code t o r!
      have ha_gt : sz (p (p o t) m) < sz a := by
        by_cases hle : sz a ≤ sz (p (p o t) m)
        · exact False.elim (no_both_small_hr hab hz hb hle (by simp; omega))
        · omega
      rcases code_unfold hb with ⟨wx, _, hAy_x, _, _⟩
      rcases code_unfold hz with ⟨wz, k, hAy_z, hbk, hck⟩
      rcases hbk with rfl | hbk
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · exact no_selfL_pair hck
      · rcases hck with heq | hck
        · injection heq with hba _; exact hab hba.symm
        · rcases code_inv hck with ⟨_, Ak, j, Ck, hk_eq, _, hbj, hcj⟩
          rcases hbj with rfl | hbj
          · rcases hcj with rfl | hcj
            · have ha_lt_k : sz a < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hx_lt_k : sz x < sz k := by
                have hsz := congrArg sz hk_eq; simp at hsz; omega
              have hAy_eq := super_zeus hbk hck hAy_z (boundR_step hAy_x hx_lt_k) ha_lt_k
              subst hAy_eq
              rcases step_R_props (hk_eq ▸ hAy_x) with ⟨_, hch⟩
              rcases hch (p (p o t) m) (p (p (p o t) m) a) rfl with ⟨hlt, _⟩
              simp at hlt; omega
            · exact no_selfL_pair hcj
          · rcases hcj with rfl | hcj
            · -- hck HR: hbj : Code (p (p o t) m) (p Aa (p t r)) j
              rcases code_inv hbm with ⟨_, Ax, s1, Cx, hx_eq, _, hs1, hs2⟩
              have hsz_x : sz x = sz Ax + sz Cx + 1 := by
                have := congrArg sz hx_eq; simp at this; exact this
              have hs1_code : Code m (p o t) s1 := by
                rcases hs1 with rfl | hs1
                · rcases hs2 with heq | hs2
                  · have hsz := congrArg sz heq; simp at hsz; omega
                  · exact False.elim (no_selfL_pair hs2)
                · exact hs1
              rcases code_unfold (ha_eq ▸ hbj) with ⟨_, v', _, h1', h2'⟩
              rcases h1' with rfl | h1'
              · rcases h2' with heq | h2'
                · have hsz := congrArg sz heq; simp at hsz hRa_lt_o; omega
                · exact no_selfL_pair h2'
              · rcases h2' with heq | h2'
                · -- Subcase 3b: j = t, v' = r, h1' : Code t (p (p o t) m) r
                  injection heq with htj hvr
                  subst htj; subst hvr
                  rcases code_unfold h1' with ⟨_, w1, _, hb1, hc1⟩
                  rcases hb1 with rfl | hb1
                  · rcases hc1 with rfl | hc1
                    · -- m = p r (p r t)
                      rcases hs2 with rfl | hs2
                      · rcases code_unfold hs1_code with ⟨_, q1, _, h_sm, h_st⟩
                        rcases h_sm with rfl | h_sm
                        · rcases h_st with heq2 | h_st
                          · have hsz := congrArg sz heq2; simp at hsz; omega
                          · exact no_selfL_pair h_st
                        · rcases h_st with rfl | h_st
                          · exact no_code_on_dblR_swap h_sm
                          · exact no_code_dbl_chain h_sm h_st
                      · rcases dbl_raw hs1_code hs2 with ⟨Ab, hAb⟩
                        injection hAb with _ ht_eq
                        have hsz := congrArg sz ht_eq; simp at hsz; omega
                    · exact no_selfL_pair hc1
                  · rcases hc1 with rfl | hc1
                    · -- m = p r w1, hb1 : Code r t w1
                      rcases hs2 with rfl | hs2
                      · by_cases htw : sz t < sz w1
                        · have hsb_w1 := sz_bound hb1
                          rcases code_unfold hs1_code with ⟨_, q1, _, h_sm, h_st⟩
                          rcases h_sm with rfl | h_sm
                          · rcases h_st with heq2 | h_st
                            · have hsz := congrArg sz heq2; simp at hsz; omega
                            · exact no_selfL_pair h_st
                          · rcases h_st with rfl | h_st
                            · rcases code_unfold h_sm with ⟨_, _, h_s1r, _, _⟩
                              rcases code_unfold hb1 with ⟨_, j0, _, hj0a, hj0b⟩
                              rcases hj0b with heq2 | hj0b
                              · have hsz := congrArg sz heq2; simp at hsz htw; omega
                              · rcases hj0a with rfl | hj0a
                                · exact no_selfL_pair hj0b
                                · rcases dbl_raw hj0a hj0b with ⟨Ar, hAr⟩
                                  rcases step_R_props (hAr ▸ h_s1r) with ⟨_, hch⟩
                                  rcases hch j0 (p j0 w1) rfl with ⟨_, hlt⟩
                                  simp at hlt htw; omega
                            · rcases dbl_raw h_sm h_st with ⟨Am, hAm⟩
                              injection hAm with _ hw1_eq
                              rcases step_R_props (Or.inr (hw1_eq ▸ hb1)) with ⟨_, hch⟩
                              rcases hch q1 s1 rfl with ⟨hq1_lt, hs1_lt⟩
                              have hsb := sz_bound h_st; omega
                        · -- sz w1 ≤ sz t
                          rcases code_unfold hs1_code with ⟨_, q1, _, h_sm, h_st⟩
                          rcases h_sm with rfl | h_sm
                          · rcases h_st with rfl | h_st
                            · rcases code_unfold hb1 with ⟨_, v, _, hu1, hu2⟩
                              rcases hu1 with rfl | hu1
                              · rcases hu2 with heq2 | hu2
                                · injection heq2 with hs1w hrw
                                  injection hrw with hrw1 _
                                  subst hs1w; subst hrw1
                                  exact no_code_on_pair_selfL hb1
                                · exact no_selfL_pair hu2
                              · rcases hu2 with heq2 | hu2
                                · injection heq2 with hs1w hv_eq
                                  subst hs1w; subst hv_eq
                                  have hsb := sz_bound hu1; simp at hsb; omega
                                · rcases dbl_raw hu1 hu2 with ⟨Ar, hAr⟩
                                  have hsb := sz_bound hu2
                                  have hsz := congrArg sz hAr; simp at hsz hsb; omega
                            · exact no_selfL_pair h_st
                          · rcases h_st with rfl | h_st
                            · exact no_sym_pair_code hb1 h_sm
                            · rcases dbl_raw h_sm h_st with ⟨Am, hAm⟩
                              injection hAm with _ hw1_eq
                              have hsb := sz_bound h_st
                              have hsz := congrArg sz hw1_eq; simp at hsz hsb; omega
                      · -- hbm HH: t = p s1 (p s1 (p r w1)) => no_code_on_dblR_swap hb1!
                        rcases dbl_raw hs1_code hs2 with ⟨Ab, hAb⟩
                        injection hAb with _ ht_eq
                        exact no_code_on_dblR_swap (ht_eq ▸ hb1)
                    · -- Subcase 3b-ii: hb1 : Code r t w1, hc1 : Code r w1 m => t = p At (p w1 (p w1 r))
                      rcases dbl_raw hb1 hc1 with ⟨At, ht_eq⟩
                      have hsb_m := sz_bound hc1
                      rcases hs2 with rfl | hs2
                      · rcases code_unfold hs1_code with ⟨_, q1, _, h_sm, h_st⟩
                        rcases h_sm with rfl | h_sm
                        · rcases h_st with heq2 | h_st
                          · have h := ht_eq.symm.trans heq2
                            injection h with _ hR_eq
                            injection hR_eq with hw1s hm_eq
                            subst hw1s; subst hm_eq; simp at hsb_m; omega
                          · exact no_selfL_pair h_st
                        · rcases h_st with heq2 | h_st
                          · have h := ht_eq.symm.trans heq2
                            injection h with hAts hq1_eq
                            subst hq1_eq
                            rcases code_inv h_sm with ⟨_, _, u1, Cm, hm_eq, _, hu1, hu2⟩
                            rcases hu2 with heq3 | hu2
                            · have hsz1 := congrArg sz hm_eq; have hsz2 := congrArg sz heq3
                              simp at hsz1 hsz2 hsb_m; omega
                            · rcases hu1 with rfl | hu1
                              · exact no_selfL_pair hu2
                              · rcases dbl_raw hu1 hu2 with ⟨As1, hAs1⟩
                                rcases code_unfold (ht_eq ▸ hb1) with ⟨_, _, hr_s1, _, _⟩
                                rw [hAts] at hr_s1
                                rcases step_R_props (hAs1 ▸ hr_s1) with ⟨_, hch⟩
                                rcases hch u1 (p u1 (p w1 (p w1 r))) rfl with ⟨_, hlt⟩
                                simp at hlt; omega
                          · rcases dbl_raw h_sm h_st with ⟨Am, hm_eq⟩
                            have hsb_t := sz_bound h_st
                            have hsz1 := congrArg sz hm_eq; have hsz2 := congrArg sz ht_eq
                            simp at hsz1 hsz2 hsb_t hsb_m; omega
                      · rcases dbl_raw hs1_code hs2 with ⟨Ab, hAb⟩
                        injection hAb with _ ht_eq2
                        have h := ht_eq.symm.trans ht_eq2
                        injection h with _ hR_eq
                        injection hR_eq with hw1s hm_eq
                        subst hw1s; subst hm_eq; simp at hsb_m; omega
                · -- Subcase 3a: h1' : Code j (p (p o t) m) v', h2' : Code j v' (p t r) => m = p v' (p v' j)
                  rcases dbl_raw h1' h2' with ⟨Ap, hAp⟩
                  injection hAp with _ hm_eq
                  have hsb_tr := sz_bound h2'
                  rcases hs2 with rfl | hs2
                  · rcases code_unfold (hm_eq ▸ hs1_code) with ⟨_, q1, _, h_sm, h_st⟩
                    rcases h_sm with rfl | h_sm
                    · rcases h_st with heq2 | h_st
                      · have hsz := congrArg sz heq2; simp at hsz hsb_tr; omega
                      · exact no_selfL_pair h_st
                    · rcases h_st with rfl | h_st
                      · by_cases hvj : sz v' ≤ sz j
                        · exact no_small_sum_on_dblR h_sm (by simp at hsb_tr; omega)
                        · exact no_small_on_dblR h_sm (by simp at hsb_tr; omega) (by simp at hsb_tr; omega)
                      · rcases dbl_raw h_sm h_st with ⟨Am, hm_eq2⟩
                        injection hm_eq2 with _ hvj_eq
                        injection hvj_eq with hvq1 hj_eq
                        subst hvq1
                        rcases code_unfold h_sm with ⟨_, _, hstep_s1_q1, _, _⟩
                        rcases hstep_s1_q1 with rfl | hstep_code
                        · exact no_code_on_pair_selfR h_st
                        · exact no_code_chain_bc hstep_code h_st
                  · rcases dbl_raw hs1_code hs2 with ⟨Ab, hAb⟩
                    injection hAb with _ ht_eq
                    have hsz1 := congrArg sz ht_eq; have hsz2 := congrArg sz hm_eq
                    simp at hsz1 hsz2 hsb_tr; omega
            · -- hck HH: dbl_raw + zeus hbj hcj h2 => j = t => contradiction!
              rcases dbl_raw hbj hcj with ⟨Aa', ha_eq2⟩
              have hj_eq : t = j := zeus hbj hcj h2 (by simp; omega)
              subst hj_eq
              rcases code_unfold (ha_eq2 ▸ h2) with ⟨_, v, _, hbv, hcv⟩
              rcases hbv with rfl | hbv
              · rcases hcv with heq | hcv
                · injection heq with _ hpo; injection hpo with _ ho_eq
                  have hsz := congrArg sz ho_eq; simp at hsz; omega
                · exact no_selfL_pair hcv
              · rcases hcv with heq | hcv
                · injection heq with _ hv_eq; subst hv_eq
                  have hsb := sz_bound hbv; simp at hsb; omega
                · rcases dbl_raw hbv hcv with ⟨Ao, hAo⟩
                  have hsb := sz_bound hcv
                  have hsz := congrArg sz hAo; simp at hsz hsb; omega
    · -- h2 HH: hbr : Code t o r, hcr : Code t r Ra => no_code_step_dbl!
      rcases dbl_raw hbr hcr with ⟨Ao, ho_eq⟩
      rcases code_inv hbm with ⟨_, Ax, s1, Cx, hx_eq, _, hs1, hs2⟩
      have hsz_x : sz x = sz Ax + sz Cx + 1 := by
        have := congrArg sz hx_eq; simp at this; exact this
      rcases hs1 with rfl | hs1
      · rcases hs2 with heq | hs2
        · have hsz := congrArg sz heq; simp at hsz; omega
        · exact no_selfL_pair hs2
      · rcases code_unfold hs1 with ⟨w1, q1, hmo, h_sm, h_st⟩
        rcases step_R_props (ho_eq ▸ hmo) with ⟨_, hch⟩
        rcases hch r (p r t) rfl with ⟨_, hrt_lt⟩
        rcases h_sm with rfl | h_sm
        · rcases h_st with heq2 | h_st
          · have hsz := congrArg sz heq2; simp at hsz hrt_lt; omega
          · exact no_selfL_pair h_st
        · exact no_code_step_dbl h_sm h_st hbr hcr hmo

-- Module 7: Complete no_d_hit_HR_hit_hr (Case II-B2)
theorem no_d_hit_HR_hit_hr {x z a b o m Ay : T}
    (hz : Code z (p Ay (p b m)) a)
    (hb : Code x (p Ay (p b m)) b) (hbm : Code b x m)
    (hd : Code a (p x b) o) : False := by
  have hab : a ≠ b := fun hEq => no_code_on_pair_selfR (hEq ▸ hd)
  rcases code_unfold hd with ⟨u, t, h1, h2, h3⟩
  rcases h2 with rfl | h2
  · rcases h3 with rfl | h3
    · exact no_d_hit_HR_hit_hr_case1 h1 hbm
    · exact no_selfL_pair h3
  · rcases h3 with rfl | h3
    · -- Case 2: b = p o t, h2 : Code o a t
      rcases h1 with rfl | h1
      · -- h1 raw: x = p u a
        rcases code_unfold hbm with ⟨_, q, _, hbq, hcq⟩
        rcases hbq with rfl | hbq
        · rcases hcq with rfl | hcq
          · exact no_code_on_dbl_of_pair h2
          · exact no_selfL_pair hcq
        · rcases hcq with rfl | hcq
          · exact no_sym_pair_code hbq h2
          · rcases dbl_raw hbq hcq with ⟨Ab, hAb⟩
            injection hAb with _ ht_eq
            rcases step_R_props (Or.inr (ht_eq ▸ h2)) with ⟨_, hch⟩
            rcases hch q m rfl with ⟨hq_lt, hm_lt⟩
            have hsb := sz_bound hcq; omega
      · -- h1 hit: Code u a x
        rcases code_inv h2 with ⟨wo, Aa, r, Ra, ha_eq, hAa_o, hbr, hcr⟩
        rcases code_unfold (ha_eq ▸ h1) with ⟨wu, r1, hAa_u, hbr1, hcr1⟩
        rcases hcr1 with heq | hcr1
        · exact no_d_hit_HR_hit_hr_case2_shapeA hab hz hb hbm ha_eq h2 hbr hcr heq
        · rcases hbr1 with rfl | hbr1
          · exact no_selfL_pair hcr1
          · rcases code_inv hcr1 with ⟨_, Ar1, v, Cr1, hr1_eq, _, hbv, hcv⟩
            rcases hbv with rfl | hbv
            · rcases hcv with rfl | hcv
              · exact no_d_hit_HR_hit_hr_case2_shapeB1 hab hz hb hbm ha_eq h2 hAa_o hbr hcr hAa_u hbr1 hcr1 hr1_eq
              · exact no_selfL_pair hcv
            · rcases hcv with rfl | hcv
              · exact no_d_hit_HR_hit_hr_case2_shapeB3 hbm (ha_eq ▸ h2) hbr hcr hbv
              · exact no_d_hit_HR_hit_hr_case2_shapeB2 hbm (ha_eq ▸ h2) hbr hcr hbv hcv
    · exact no_d_hit_HR_hit_hr_case3 hab hz hb hbm h1 h2 h3

-- Module 8: Complete no_d_hit_HR: Step z y a → Code x y b → Code a (p x b) o → False!
theorem no_d_hit_HR {x y z a b o : T}
    (hz : Step z y a) (hb : Code x y b) (hd : Code a (p x b) o) : False := by
  rcases hz with rfl | hz
  · exact no_d_hit_HR_raw hb hd
  · rcases code_inv hb with ⟨_, Ay, m, Ry, hy_eq, _, hbm, hbm2⟩
    rcases hbm with rfl | hbm
    · rcases hbm2 with rfl | hbm2
      · exact no_d_hit_HR_hit_rr (hy_eq ▸ hz) (hy_eq ▸ hb) hd
      · exact no_selfL_pair hbm2
    · rcases hbm2 with rfl | hbm2
      · exact no_d_hit_HR_hit_hr (hy_eq ▸ hz) (hy_eq ▸ hb) hbm hd
      · exact no_d_hit_HR_hit_hh hd hbm hbm2

-- Module 9: Master Theorem no_d_hit: Step z y a → Step x y b → Step x b c → ¬ Code a c o!
theorem no_d_hit {x y z a b c o : T}
    (hz : Step z y a) (hb : Step x y b) (hc : Step x b c) (hd : Code a c o) : False := by
  rcases hb with rfl | hb
  · rcases hc with rfl | hc
    · exact no_d_hit_RR hz hd
    · exact no_selfL_pair hc
  · rcases hc with rfl | hc
    · exact no_d_hit_HR hz hb hd
    · exact no_d_hit_HH hz hb hc hd

-- =========================================================================
-- Final Infinite Model Construction for Equation 9663 and Dual Equation 36487
-- =========================================================================

noncomputable def op (a b : T) : T := by
  classical
  exact if h : ∃ o, Code a b o then Classical.choose h else p a b

noncomputable def dualOp (a b : T) : T := op b a

theorem eval_hit {a b o : T} (h : Code a b o) : op a b = o := by
  classical
  unfold op
  have hex : ∃ o', Code a b o' := ⟨o, h⟩
  simp only [hex, ↓reduceDIte]
  exact code_unique (Classical.choose_spec hex) h

theorem eval_raw {a b : T} (h : ¬ ∃ o, Code a b o) : op a b = p a b := by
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

-- Main Theorem 1: Equation 9663 holds identically on (T, op):
--   x = y ⋄ ((z ⋄ y) ⋄ (x ⋄ (x ⋄ y)))
theorem eq9663 (x y z : T) : x = op y (op (op z y) (op x (op x y))) := by
  have ha : Step z y (op z y) := eval_step z y
  have hb : Step x y (op x y) := eval_step x y
  have hc : Step x (op x y) (op x (op x y)) := eval_step x (op x y)
  have hno : ¬ ∃ o, Code (op z y) (op x (op x y)) o := by
    rintro ⟨o, ho⟩
    exact no_d_hit ha hb hc ho
  rw [eval_raw hno]
  have hcode : Code y (p (op z y) (op x (op x y))) x := by
    rcases ha with ha | ⟨n1, ha⟩
    · rcases hb with hb | ⟨n2, hb⟩
      · rcases hc with hc | ⟨n3, hc⟩
        · exact ⟨1, z, op z y, op x y, op x (op x y), rfl, Or.inl ha, Or.inl hb, Or.inl hc⟩
        · exact ⟨n3 + 1, z, op z y, op x y, op x (op x y), rfl, Or.inl ha, Or.inl hb, Or.inr hc⟩
      · rcases hc with hc | ⟨n3, hc⟩
        · exact ⟨n2 + 1, z, op z y, op x y, op x (op x y), rfl, Or.inl ha, Or.inr hb, Or.inl hc⟩
        · exact ⟨max n2 n3 + 1, z, op z y, op x y, op x (op x y), rfl,
            Or.inl ha,
            Or.inr (codeN_mono (Nat.le_max_left n2 n3) hb),
            Or.inr (codeN_mono (Nat.le_max_right n2 n3) hc)⟩
    · rcases hb with hb | ⟨n2, hb⟩
      · rcases hc with hc | ⟨n3, hc⟩
        · exact ⟨n1 + 1, z, op z y, op x y, op x (op x y), rfl, Or.inr ha, Or.inl hb, Or.inl hc⟩
        · exact ⟨max n1 n3 + 1, z, op z y, op x y, op x (op x y), rfl,
            Or.inr (codeN_mono (Nat.le_max_left n1 n3) ha),
            Or.inl hb,
            Or.inr (codeN_mono (Nat.le_max_right n1 n3) hc)⟩
      · rcases hc with hc | ⟨n3, hc⟩
        · exact ⟨max n1 n2 + 1, z, op z y, op x y, op x (op x y), rfl,
            Or.inr (codeN_mono (Nat.le_max_left n1 n2) ha),
            Or.inr (codeN_mono (Nat.le_max_right n1 n2) hb),
            Or.inl hc⟩
        · let N := max n1 (max n2 n3)
          exact ⟨N + 1, z, op z y, op x y, op x (op x y), rfl,
            Or.inr (codeN_mono (Nat.le_max_left n1 (max n2 n3)) ha),
            Or.inr (codeN_mono (Nat.le_trans (Nat.le_max_left n2 n3) (Nat.le_max_right n1 (max n2 n3))) hb),
            Or.inr (codeN_mono (Nat.le_trans (Nat.le_max_right n2 n3) (Nat.le_max_right n1 (max n2 n3))) hc)⟩
  exact (eval_hit hcode).symm

-- Main Theorem 2: Dual Equation 36487 holds identically on (T, dualOp):
--   x = (((y ⋄ x) ⋄ x) ⋄ (y ⋄ z)) ⋄ y
theorem eq36487 (x y z : T) :
    x = dualOp (dualOp (dualOp (dualOp y x) x) (dualOp y z)) y :=
  eq9663 x y z

-- Nontriviality and Countable Infiniteness of T:
theorem nontrivial : T.e ≠ T.k T.e := by
  intro h; cases h

def iterK : Nat → T
  | 0 => T.e
  | n + 1 => T.k (iterK n)

theorem iterK_inj : ∀ {m n : Nat}, iterK m = iterK n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    injection h with h'
    exact congrArg Nat.succ (iterK_inj h')

end T

-- Standalone Top-Level Packaging Theorems
theorem exists_infinite_model_Equation9663 :
    ∃ (G : Type) (mul : G → G → G) (f : Nat → G),
      (∀ m n, f m = f n → m = n) ∧
      (∀ x y z : G, x = mul y (mul (mul z y) (mul x (mul x y)))) :=
  ⟨T, T.op, T.iterK, fun _ _ h => T.iterK_inj h, T.eq9663⟩

theorem exists_infinite_model_Equation36487 :
    ∃ (G : Type) (mul : G → G → G) (f : Nat → G),
      (∀ m n, f m = f n → m = n) ∧
      (∀ x y z : G, x = mul (mul (mul (mul y x) x) (mul y z)) y) :=
  ⟨T, T.dualOp, T.iterK, fun _ _ h => T.iterK_inj h, T.eq36487⟩

end E9663Model
