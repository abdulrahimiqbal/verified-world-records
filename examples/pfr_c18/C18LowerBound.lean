/-
  Marton's Conjecture / Polynomial Freiman-Ruzsa Lower Bound: C_18 >= 2
  In fact: G(K) >= G_D(K) >= \tilde{G}(K) >= K^2 / 256 for infinitely many K -> infinity.

  100% standalone Pure Lean 4 (v4.36.0), zero Mathlib dependencies, zero `sorry`.
  Author: Rahim Iqbal (with AI assistance).
-/

namespace PFRC18

/-! ## Section 1: Binary Vectors `Vec n` (F_2^n) and Exact Counting -/

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons : Bool → Vec n → Vec (n + 1)
  deriving DecidableEq

def vzero : (n : Nat) → Vec n
  | 0 => .nil
  | n + 1 => .cons false (vzero n)

def vadd : {n : Nat} → Vec n → Vec n → Vec n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (xor a b) (vadd u v)

def weight : {n : Nat} → Vec n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b v => (if b then 1 else 0) + weight v

def vanishesOn : {n : Nat} → Vec n → Vec n → Bool
  | 0, .nil, .nil => true
  | _ + 1, .cons m ms, .cons x xs => (!m || !x) && vanishesOn ms xs

def allVecs : (n : Nat) → List (Vec n)
  | 0 => [.nil]
  | n + 1 => (allVecs n).map (.cons false) ++ (allVecs n).map (.cons true)

def card {n : Nat} (P : Vec n → Bool) : Nat :=
  ((allVecs n).filter P).length

theorem vadd_comm {n : Nat} (u v : Vec n) : vadd u v = vadd v u := by
  induction n with
  | zero => cases u; cases v; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    simp [vadd, Bool.xor_comm, ih]

theorem vadd_assoc {n : Nat} (u v w : Vec n) : vadd (vadd u v) w = vadd u (vadd v w) := by
  induction n with
  | zero => cases u; cases v; cases w; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    cases w with | cons c w =>
    simp [vadd, ih]

theorem vadd_self {n : Nat} (u : Vec n) : vadd u u = vzero n := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases a <;> simp [vadd, vzero, ih]

theorem vadd_zero {n : Nat} (u : Vec n) : vadd u (vzero n) = u := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases a <;> simp [vadd, vzero, ih]

theorem zero_vadd {n : Nat} (u : Vec n) : vadd (vzero n) u = u := by
  rw [vadd_comm, vadd_zero]

theorem vadd_cancel_eq {n : Nat} {u v : Vec n} (h : vadd u v = vzero n) : u = v := by
  have h1 : vadd (vadd u v) v = vadd (vzero n) v := congrArg (fun x => vadd x v) h
  rw [vadd_assoc, vadd_self, vadd_zero, zero_vadd] at h1
  exact h1

theorem weight_le_n {n : Nat} (v : Vec n) : weight v ≤ n := by
  induction n with
  | zero => cases v; simp [weight]
  | succ n ih =>
    cases v with | cons b v =>
    have := ih v
    cases b <;> simp [weight] <;> omega

theorem weight_vadd_le {n : Nat} (u v : Vec n) : weight (vadd u v) ≤ weight u + weight v := by
  induction n with
  | zero => cases u; cases v; simp [vadd, weight]
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    have h := ih u v
    cases a <;> cases b <;> simp [vadd, weight] <;> omega

theorem vanishesOn_vadd {n : Nat} {m u v : Vec n}
    (hu : vanishesOn m u = true) (hv : vanishesOn m v = true) :
    vanishesOn m (vadd u v) = true := by
  induction n with
  | zero => cases m; cases u; cases v; rfl
  | succ n ih =>
    cases m with | cons mb ms =>
    cases u with | cons ub us =>
    cases v with | cons vb vs =>
    simp only [vanishesOn, vadd, Bool.and_eq_true] at hu hv ⊢
    refine ⟨?_, ih hu.2 hv.2⟩
    cases mb <;> cases ub <;> cases vb <;> simp_all

theorem mem_allVecs {n : Nat} (v : Vec n) : v ∈ allVecs n := by
  induction n with
  | zero => cases v; simp [allVecs]
  | succ n ih =>
    cases v with | cons b v =>
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, ih v, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, ih v, rfl⟩)

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have : b = a := hinj b a hfab
    subst this
    exact h.1 hb

theorem vec_cons_inj {n : Nat} {b : Bool} {u v : Vec n}
    (h : Vec.cons b u = Vec.cons b v) : u = v := by
  cases h; rfl

theorem vec_cons_ne {n : Nat} (u v : Vec n) : Vec.cons false u ≠ Vec.cons true v := by
  intro h; cases h

theorem nodup_allVecs (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => vec_cons_inj h) ih,
            nodup_map_inj (fun _ _ h => vec_cons_inj h) ih, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
    exact vec_cons_ne u v hxy

theorem length_allVecs (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp [allVecs, ih, Nat.pow_succ, Nat.mul_two]

theorem card_succ {n : Nat} (P : Vec (n + 1) → Bool) :
    card P = card (fun v => P (.cons false v)) + card (fun v => P (.cons true v)) := by
  unfold card
  simp [allVecs, List.filter_append, List.filter_map, Function.comp_def]

theorem card_mono {n : Nat} {P Q : Vec n → Bool}
    (h : ∀ v, P v = true → Q v = true) : card P ≤ card Q := by
  unfold card
  have aux : ∀ l : List (Vec n), (l.filter P).length ≤ (l.filter Q).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter]
      cases hPx : P x
      · cases Q x <;> simp <;> omega
      · have hQx := h x hPx
        simp [hQx, ih]
  exact aux (allVecs n)

theorem card_union_le {n : Nat} (P Q : Vec n → Bool) :
    card (fun v => P v || Q v) ≤ card P + card Q := by
  unfold card
  have aux : ∀ l : List (Vec n),
      (l.filter (fun v => P v || Q v)).length ≤ (l.filter P).length + (l.filter Q).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter]
      cases P x <;> cases Q x <;> simp <;> omega
  exact aux (allVecs n)

theorem card_translate {n : Nat} (P : Vec n → Bool) (c : Vec n) :
    card (fun v => P (vadd v c)) = card P := by
  induction n with
  | zero =>
    cases c
    unfold card
    have hfun : (fun v : Vec 0 => P (vadd v .nil)) = P := by
      funext v; cases v; rfl
    rw [hfun]
  | succ n ih =>
    cases c with | cons cb cs =>
    rw [card_succ, card_succ]
    cases cb
    · simp only [vadd, Bool.xor_false]
      rw [ih (fun v => P (.cons false v)), ih (fun v => P (.cons true v))]
    · simp only [vadd, Bool.xor_true, Bool.not_false, Bool.not_true]
      rw [ih (fun v => P (.cons true v)), ih (fun v => P (.cons false v)), Nat.add_comm]

theorem card_eq_of_equiv {n : Nat} {P Q : Vec n → Bool} (h : ∀ v, P v = Q v) :
    card P = card Q := by
  have hfn : P = Q := funext h
  rw [hfn]

/-! ## Section 2: Binomial Coefficients and Hamming Balls -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def hballCard (n r : Nat) : Nat :=
  match r with
  | 0 => choose n 0
  | r + 1 => hballCard n r + choose n (r + 1)

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_gt (Nat.lt_succ_self n)]

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, choose_self]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp only [Nat.sub_self, choose, choose_self, choose_gt (Nat.lt_succ_self k), Nat.add_zero]
      · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [h1, choose, choose]
        have ha := ih (k := k) (by omega)
        have hb := ih (k := k + 1) (by omega)
        have heq1 : n - k = n - (k + 1) + 1 := by omega
        rw [ha, hb, heq1, Nat.add_comm]

theorem hballCard_zero_n (r : Nat) : hballCard 0 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [hballCard, choose, ih]

theorem hballCard_succ_n (n r : Nat) :
    hballCard (n + 1) (r + 1) = hballCard n (r + 1) + hballCard n r := by
  induction r with
  | zero => simp [hballCard, choose]; omega
  | succ r ih =>
    simp only [hballCard, choose] at ih ⊢
    omega

theorem hballCard_full (n : Nat) : hballCard n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hballCard_succ_n]
    have h1 : hballCard n (n + 1) = hballCard n n := by
      simp [hballCard, choose_gt (Nat.lt_succ_self n)]
    rw [h1, ih, Nat.pow_succ, Nat.mul_two]

theorem hballCard_mono {n r1 r2 : Nat} (h : r1 ≤ r2) : hballCard n r1 ≤ hballCard n r2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp [hballCard]; omega

theorem hballCard_mono_n {a b : Nat} (r : Nat) (h : a ≤ b) :
    hballCard a r ≤ hballCard b r := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases r with
    | zero => simp [hballCard, choose]
    | succ r => rw [hballCard_succ_n]; omega

theorem card_weight_le (n r : Nat) :
    card (fun v : Vec n => decide (weight v ≤ r)) = hballCard n r := by
  induction n generalizing r with
  | zero =>
    rw [hballCard_zero_n]
    unfold card; simp [allVecs, weight]
  | succ n ih =>
    rw [card_succ]
    cases r with
    | zero =>
      have h1 : (fun v : Vec n => decide (weight (.cons false v) ≤ 0)) =
                (fun v : Vec n => decide (weight v ≤ 0)) := by
        funext v; simp [weight]
      have h2 : card (fun v : Vec n => decide (weight (.cons true v) ≤ 0)) = 0 := by
        unfold card
        have : ∀ l : List (Vec n),
            (l.filter (fun v => decide (weight (.cons true v) ≤ 0))).length = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons x xs _ => simp [weight]
        exact this (allVecs n)
      rw [h1, ih 0, h2]
      simp [hballCard, choose]
    | succ r =>
      have h1 : (fun v : Vec n => decide (weight (.cons false v) ≤ r + 1)) =
                (fun v : Vec n => decide (weight v ≤ r + 1)) := by
        funext v; simp [weight]
      have h2 : (fun v : Vec n => decide (weight (.cons true v) ≤ r + 1)) =
                (fun v : Vec n => decide (weight v ≤ r)) := by
        funext v
        simp only [weight, ite_true]
        by_cases h : weight v ≤ r
        · have h' : 1 + weight v ≤ r + 1 := by omega
          simp [h, h']
        · have h' : ¬(1 + weight v ≤ r + 1) := by omega
          simp [h, h']
      rw [h1, h2, ih (r + 1), ih r, hballCard_succ_n]

theorem card_hball_vanishes {n : Nat} (mask : Vec n) (r : Nat) :
    card (fun v : Vec n => decide (weight v ≤ r) && vanishesOn mask v) =
    hballCard (n - weight mask) r := by
  induction n generalizing r with
  | zero =>
    cases mask
    simp only [weight, Nat.sub_zero]
    rw [hballCard_zero_n]
    unfold card; simp [allVecs, weight, vanishesOn]
  | succ n ih =>
    cases mask with | cons mb ms =>
    rw [card_succ]
    cases mb
    · have hwm : n + 1 - weight (.cons false ms) = (n - weight ms) + 1 := by
        have := weight_le_n ms
        simp [weight]; omega
      rw [hwm]
      cases r with
      | zero =>
        have h1 : (fun v : Vec n => decide (weight (.cons false v) ≤ 0) && vanishesOn (.cons false ms) (.cons false v)) =
                  (fun v : Vec n => decide (weight v ≤ 0) && vanishesOn ms v) := by
          funext v; simp [weight, vanishesOn]
        have h2 : card (fun v : Vec n => decide (weight (.cons true v) ≤ 0) && vanishesOn (.cons false ms) (.cons true v)) = 0 := by
          unfold card
          have : ∀ l : List (Vec n),
              (l.filter (fun v => decide (weight (.cons true v) ≤ 0) && vanishesOn (.cons false ms) (.cons true v))).length = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons x xs _ => simp [weight]
          exact this (allVecs n)
        rw [h1, ih ms 0, h2]
        simp [hballCard, choose]
      | succ r =>
        have h1 : (fun v : Vec n => decide (weight (.cons false v) ≤ r + 1) && vanishesOn (.cons false ms) (.cons false v)) =
                  (fun v : Vec n => decide (weight v ≤ r + 1) && vanishesOn ms v) := by
          funext v; simp [weight, vanishesOn]
        have h2 : (fun v : Vec n => decide (weight (.cons true v) ≤ r + 1) && vanishesOn (.cons false ms) (.cons true v)) =
                  (fun v : Vec n => decide (weight v ≤ r) && vanishesOn ms v) := by
          funext v
          simp only [weight, ite_true, vanishesOn, Bool.not_false, Bool.true_or, Bool.true_and]
          by_cases h : weight v ≤ r
          · have h' : 1 + weight v ≤ r + 1 := by omega
            simp [h, h']
          · have h' : ¬(1 + weight v ≤ r + 1) := by omega
            simp [h, h']
        rw [h1, h2, ih ms (r + 1), ih ms r, hballCard_succ_n]
    · have hwm : n + 1 - weight (.cons true ms) = n - weight ms := by
        simp [weight]; omega
      rw [hwm]
      have h1 : (fun v : Vec n => decide (weight (.cons false v) ≤ r) && vanishesOn (.cons true ms) (.cons false v)) =
                (fun v : Vec n => decide (weight v ≤ r) && vanishesOn ms v) := by
        funext v; simp [weight, vanishesOn]
      have h2 : card (fun v : Vec n => decide (weight (.cons true v) ≤ r) && vanishesOn (.cons true ms) (.cons true v)) = 0 := by
        unfold card
        have : ∀ l : List (Vec n),
            (l.filter (fun v => decide (weight (.cons true v) ≤ r) && vanishesOn (.cons true ms) (.cons true v))).length = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons x xs _ => simp [vanishesOn]
        exact this (allVecs n)
      rw [h1, ih ms r, h2, Nat.add_zero]

/-! ## Section 3: Subspace Coordinate-Complement Lemma & Coset Covering Bound -/

structure Subspace (n : Nat) where
  mem : Vec n → Bool
  zero_mem : mem (vzero n) = true
  add_mem : ∀ u v, mem u = true → mem v = true → mem (vadd u v) = true

theorem exists_complement_mask {n : Nat} (H : Subspace n) :
    ∃ mask : Vec n, 2 ^ (weight mask) = card H.mem ∧
      ∀ v : Vec n, H.mem v = true → vanishesOn mask v = true → v = vzero n := by
  induction n with
  | zero =>
    refine ⟨.nil, ?_, ?_⟩
    · unfold card; simp [allVecs, weight]
      have h0 : H.mem .nil = true := H.zero_mem
      simp [h0]
    · intro v _ _; cases v; rfl
  | succ n ih =>
    let H0 : Subspace n := {
      mem := fun v => H.mem (.cons false v)
      zero_mem := H.zero_mem
      add_mem := fun u v hu hv => by
        have := H.add_mem _ _ hu hv
        simpa [vadd] using this
    }
    rcases ih H0 with ⟨ms, hcard0, hvan0⟩
    by_cases hex : ∃ v1 : Vec n, H.mem (.cons true v1) = true
    · rcases hex with ⟨v1, hv1⟩
      have hbij : ∀ v : Vec n, H.mem (.cons true v) = H.mem (.cons false (vadd v v1)) := by
        intro v
        cases ht : H.mem (.cons true v)
        · cases hf : H.mem (.cons false (vadd v v1))
          · rfl
          · have hsum := H.add_mem _ _ hf hv1
            have heq : vadd (.cons false (vadd v v1)) (.cons true v1) = .cons true v := by
              simp [vadd, vadd_assoc, vadd_self, vadd_zero]
            rw [heq] at hsum
            rw [hsum] at ht; contradiction
        · have hsum := H.add_mem _ _ ht hv1
          have heq : vadd (.cons true v) (.cons true v1) = .cons false (vadd v v1) := by
            simp [vadd]
          rw [heq] at hsum
          exact hsum.symm
      have hcard : card H.mem = 2 * card H0.mem := by
        rw [card_succ]
        have htr : card (fun v => H.mem (.cons true v)) = card H0.mem := by
          rw [card_eq_of_equiv hbij]
          exact card_translate H0.mem v1
        rw [htr]; change card H0.mem + card H0.mem = 2 * card H0.mem; omega
      refine ⟨.cons true ms, ?_, ?_⟩
      · rw [hcard, ← hcard0]
        simp only [weight, ite_true]
        rw [Nat.add_comm 1 (weight ms), Nat.pow_succ, Nat.mul_comm]
      · intro v hv hvan
        cases v with | cons b vs =>
        simp only [vanishesOn, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hvan
        cases b
        · have hvs := hvan0 vs hv hvan.2
          rw [hvs]; rfl
        · simp at hvan
    · have hzero_true : card (fun v => H.mem (.cons true v)) = 0 := by
        unfold card
        have : ∀ l : List (Vec n), (l.filter (fun v => H.mem (.cons true v))).length = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihx =>
            have hx : H.mem (.cons true x) = false := by
              cases h : H.mem (.cons true x)
              · rfl
              · exact absurd ⟨x, h⟩ hex
            simp [hx, ihx]
        exact this (allVecs n)
      have hcard : card H.mem = card H0.mem := by
        rw [card_succ, hzero_true, Nat.add_zero]
      refine ⟨.cons false ms, ?_, ?_⟩
      · rw [hcard, ← hcard0]; simp [weight]
      · intro v hv hvan
        cases v with | cons b vs =>
        cases b
        · simp only [vanishesOn, Bool.and_eq_true] at hvan
          have hvs := hvan0 vs hv hvan.2
          rw [hvs]; rfl
        · exact absurd ⟨vs, hv⟩ hex

theorem covering_lower_bound {n : Nat} (A : Vec n → Bool) (H : Subspace n)
    (mask : Vec n)
    (hvan : ∀ v : Vec n, H.mem v = true → vanishesOn mask v = true → v = vzero n)
    (T : List (Vec n))
    (hcov : ∀ x : Vec n, A x = true → ∃ c ∈ T, H.mem (vadd x c) = true) :
    card (fun x => A x && vanishesOn mask x) ≤ T.length := by
  have aux : ∀ (S : List (Vec n)) (L : List (Vec n)),
      L.Nodup →
      (∀ x ∈ L, vanishesOn mask x = true) →
      (∀ x ∈ L, ∃ c ∈ S, H.mem (vadd x c) = true) →
      L.length ≤ S.length := by
    intro S
    induction S with
    | nil =>
      intro L _ _ hL
      cases L with
      | nil => simp
      | cons x xs =>
        rcases hL x (List.mem_cons_self ..) with ⟨c, hc, _⟩
        cases hc
    | cons c cs ih =>
      intro L hnd hLvan hLcov
      let L_in := L.filter (fun x => H.mem (vadd x c))
      let L_out := L.filter (fun x => !H.mem (vadd x c))
      have hsplit : L.length = L_in.length + L_out.length := by
        clear hnd hLvan hLcov ih
        induction L with
        | nil => simp [L_in, L_out]
        | cons x xs ihL =>
          simp only [L_in, L_out, List.filter] at ihL ⊢
          cases H.mem (vadd x c) <;> simp <;> omega
      have hin_le : L_in.length ≤ 1 := by
        have hnd_in : L_in.Nodup := hnd.filter _
        cases hEq : L_in with
        | nil => simp
        | cons x xs =>
          cases xs with
          | nil => simp
          | cons y ys =>
            rw [hEq] at hnd_in
            have hxy_ne : x ≠ y := by
              have h1 := (List.nodup_cons.mp hnd_in).1
              intro heq; subst heq; exact h1 (List.mem_cons_self ..)
            have hx_mem : x ∈ L_in := by rw [hEq]; exact List.mem_cons_self ..
            have hy_mem : y ∈ L_in := by rw [hEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            have hxL : x ∈ L := (List.mem_filter.mp hx_mem).1
            have hyL : y ∈ L := (List.mem_filter.mp hy_mem).1
            have hxH : H.mem (vadd x c) = true := (List.mem_filter.mp hx_mem).2
            have hyH : H.mem (vadd y c) = true := (List.mem_filter.mp hy_mem).2
            have hxyH : H.mem (vadd x y) = true := by
              have hsum := H.add_mem _ _ hxH hyH
              have heq : vadd (vadd x c) (vadd y c) = vadd x y := by
                calc vadd (vadd x c) (vadd y c)
                    = vadd x (vadd c (vadd y c)) := vadd_assoc x c (vadd y c)
                  _ = vadd x (vadd c (vadd c y)) := by rw [vadd_comm y c]
                  _ = vadd x (vadd (vadd c c) y) := by rw [← vadd_assoc c c y]
                  _ = vadd x (vadd (vzero n) y) := by rw [vadd_self c]
                  _ = vadd x y := by rw [zero_vadd y]
              rw [heq] at hsum; exact hsum
            have hxyV : vanishesOn mask (vadd x y) = true :=
              vanishesOn_vadd (hLvan x hxL) (hLvan y hyL)
            have h0 : vadd x y = vzero n := hvan (vadd x y) hxyH hxyV
            exact absurd (vadd_cancel_eq h0) hxy_ne
      have hout_le : L_out.length ≤ cs.length := by
        apply ih L_out (hnd.filter _)
        · intro x hx; exact hLvan x (List.mem_filter.mp hx).1
        · intro x hx
          have hxL := (List.mem_filter.mp hx).1
          have hxNotC : H.mem (vadd x c) = false := by
            have := (List.mem_filter.mp hx).2; simpa using this
          rcases hLcov x hxL with ⟨c', hc', hH'⟩
          rcases List.mem_cons.mp hc' with rfl | hcs
          · rw [hxNotC] at hH'; contradiction
          · exact ⟨c', hcs, hH'⟩
      simp only [List.length_cons]
      omega
  unfold card
  apply aux T ((allVecs n).filter (fun x => A x && vanishesOn mask x))
  · exact (nodup_allVecs n).filter _
  · intro x hx
    have h := (List.mem_filter.mp hx).2
    exact (Bool.and_eq_true _ _).mp h |>.2
  · intro x hx
    have h := (List.mem_filter.mp hx).2
    exact hcov x ((Bool.and_eq_true _ _).mp h |>.1)

/-! ## Section 4: Pure-Nat Binomial & Bernoulli Inequalities -/

theorem choose_sum_symm (m : Nat) :
    2 * hballCard (2 * m + 1) m = 2 ^ (2 * m + 1) := by
  -- Prove hballCard (2*m+1) (2*m - j) + hballCard (2*m+1) j = 2^(2*m+1) for j <= m
  have htail : ∀ j : Nat, j ≤ m →
      hballCard (2 * m + 1) (2 * m - j) + hballCard (2 * m + 1) j = 2 ^ (2 * m + 1) := by
    intro j hj
    induction j with
    | zero =>
      have hfull : hballCard (2 * m + 1) (2 * m + 1) =
                   hballCard (2 * m + 1) (2 * m) + choose (2 * m + 1) (2 * m + 1) := rfl
      rw [hballCard_full, choose_self] at hfull
      simp only [Nat.sub_zero, hballCard, choose]
      omega
    | succ j ih =>
      have hih := ih (by omega)
      have h1 : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
      have hstep : hballCard (2 * m + 1) (2 * m - j) =
          hballCard (2 * m + 1) (2 * m - (j + 1)) + choose (2 * m + 1) (2 * m - j) := by
        rw [h1]; rfl
      have hsym : choose (2 * m + 1) (2 * m - j) = choose (2 * m + 1) (j + 1) := by
        rw [choose_symm (by omega)]
        congr 1; omega
      have h2 : hballCard (2 * m + 1) (j + 1) =
                hballCard (2 * m + 1) j + choose (2 * m + 1) (j + 1) := rfl
      omega
  have hm := htail m (Nat.le_refl m)
  have h2m : 2 * m - m = m := by omega
  rw [h2m] at hm
  omega

theorem half_ball_lb (m : Nat) (hm : 1 ≤ m) :
    2 ^ (2 * m - 2) ≤ hballCard (2 * m - 1) m := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [h1, h2]
    have hsym := choose_sum_symm k
    have hmon : hballCard (2 * k + 1) k ≤ hballCard (2 * k + 1) (k + 1) :=
      hballCard_mono (by omega)
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

-- Pure-Nat weighted binomial sum: ∑_{k=0}^r choose n k * a^(n-k) * b^k
def binomSum (n r a b : Nat) : Nat :=
  match r with
  | 0 => choose n 0 * a ^ n * b ^ 0
  | r + 1 => binomSum n r a b + choose n (r + 1) * a ^ (n - (r + 1)) * b ^ (r + 1)

theorem binomSum_full (n a b : Nat) : binomSum n n a b = (a + b) ^ n := by
  have aux : ∀ n r : Nat, r ≤ n →
      binomSum (n + 1) r a b =
        a * binomSum n r a b + (match r with | 0 => 0 | r' + 1 => b * binomSum n r' a b) := by
    intro n r
    induction r with
    | zero =>
      intro _
      simp only [binomSum, choose, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero]
      rw [Nat.pow_succ, Nat.mul_comm]
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have hsub1 : n + 1 - (r + 1) = n - r := by omega
      have hsub2 : n - r = (n - (r + 1)) + 1 := by omega
      have ha : a ^ (n - r) = a * a ^ (n - (r + 1)) := by
        rw [hsub2, Nat.pow_succ, Nat.mul_comm]
      have hb : b ^ (r + 1) = b * b ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hcur : binomSum (n + 1) (r + 1) a b =
          binomSum (n + 1) r a b + choose (n + 1) (r + 1) * a ^ (n - r) * b ^ (r + 1) := by
        simp only [binomSum, hsub1]
      rw [hcur, hih]
      have hpas : choose (n + 1) (r + 1) = choose n r + choose n (r + 1) := rfl
      rw [hpas, Nat.add_mul, Nat.add_mul]
      have t1 : choose n r * a ^ (n - r) * b ^ (r + 1) =
                b * (choose n r * a ^ (n - r) * b ^ r) := by
        rw [hb]; ac_rfl
      have t2 : choose n (r + 1) * a ^ (n - r) * b ^ (r + 1) =
                a * (choose n (r + 1) * a ^ (n - (r + 1)) * b ^ (r + 1)) := by
        rw [ha]; ac_rfl
      rw [t1, t2]
      have hnextA : a * binomSum n (r + 1) a b =
          a * binomSum n r a b + a * (choose n (r + 1) * a ^ (n - (r + 1)) * b ^ (r + 1)) := by
        simp only [binomSum, Nat.mul_add]
      cases r with
      | zero =>
        dsimp only at hih ⊢
        simp only [Nat.sub_zero, Nat.add_zero] at t1 ⊢
        have hB0 : b * binomSum n 0 a b = b * (choose n 0 * a ^ n * b ^ 0) := rfl
        rw [hnextA, hB0]; omega
      | succ r' =>
        dsimp only at hih ⊢
        have hB : b * binomSum n (r' + 1) a b =
            b * binomSum n r' a b + b * (choose n (r' + 1) * a ^ (n - (r' + 1)) * b ^ (r' + 1)) := by
          simp only [binomSum, Nat.mul_add]
        rw [hnextA, hB]; omega
  induction n with
  | zero => simp [binomSum, choose]
  | succ n ih =>
    have h1 := aux n n (Nat.le_refl n)
    have h2 : binomSum (n + 1) (n + 1) a b =
              binomSum (n + 1) n a b + choose (n + 1) (n + 1) * a ^ 0 * b ^ (n + 1) := by
      simp [binomSum]
    rw [h2, h1, choose_self]
    cases n with
    | zero =>
      dsimp only
      simp only [binomSum, choose, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero, Nat.pow_succ]
    | succ n' =>
      dsimp only
      have hlast : binomSum (n' + 1) (n' + 1) a b =
                   binomSum (n' + 1) n' a b + choose (n' + 1) (n' + 1) * a ^ 0 * b ^ (n' + 1) := by
        simp [binomSum]
      have hterm : 1 * a ^ 0 * b ^ (n' + 2) = b * (choose (n' + 1) (n' + 1) * a ^ 0 * b ^ (n' + 1)) := by
        rw [choose_self, Nat.pow_succ b (n' + 1)]; ac_rfl
      have hB : b * binomSum (n' + 1) (n' + 1) a b =
                b * binomSum (n' + 1) n' a b + b * (choose (n' + 1) (n' + 1) * a ^ 0 * b ^ (n' + 1)) := by
        rw [hlast, Nat.mul_add]
      have hRHS : (a + b) ^ (n' + 2) = a * binomSum (n' + 1) (n' + 1) a b + b * binomSum (n' + 1) (n' + 1) a b := by
        rw [Nat.pow_succ, ← ih, Nat.mul_comm _ (a + b), Nat.add_mul]
      have hpow2 : n' + 1 + 1 = n' + 2 := rfl
      rw [hpow2, hRHS, hB, hterm]; omega

theorem binomSum_mono {n r1 r2 a b : Nat} (h : r1 ≤ r2) :
    binomSum n r1 a b ≤ binomSum n r2 a b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp [binomSum]; omega

theorem pow_shift_le {n r k a b : Nat} (hba : b ≤ a) (hkr : k ≤ r) (hrn : r ≤ n) :
    a ^ (n - r) * b ^ r ≤ a ^ (n - k) * b ^ k := by
  have hd : r = k + (r - k) := by omega
  have hnd : n - k = (n - r) + (r - k) := by omega
  have hpow : b ^ (r - k) ≤ a ^ (r - k) := Nat.pow_le_pow_left hba (r - k)
  calc a ^ (n - r) * b ^ r
      = a ^ (n - r) * b ^ (k + (r - k)) := by rw [← hd]
    _ = a ^ (n - r) * (b ^ k * b ^ (r - k)) := by rw [Nat.pow_add]
    _ = (a ^ (n - r) * b ^ k) * b ^ (r - k) := by ac_rfl
    _ ≤ (a ^ (n - r) * b ^ k) * a ^ (r - k) := Nat.mul_le_mul_left _ hpow
    _ = (a ^ (n - r) * a ^ (r - k)) * b ^ k := by ac_rfl
    _ = a ^ ((n - r) + (r - k)) * b ^ k := by rw [Nat.pow_add]
    _ = a ^ (n - k) * b ^ k := by rw [← hnd]

theorem hball_chernoff_nat {n r a b : Nat} (hba : b ≤ a) (hrn : r ≤ n) :
    hballCard n r * (a ^ (n - r) * b ^ r) ≤ (a + b) ^ n := by
  have hstep : ∀ j : Nat, j ≤ r →
      hballCard n j * (a ^ (n - r) * b ^ r) ≤ binomSum n j a b := by
    intro j hj
    induction j with
    | zero =>
      simp only [hballCard, binomSum, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (pow_shift_le hba (Nat.zero_le r) hrn)
    | succ j ih =>
      simp only [hballCard, binomSum, Nat.add_mul]
      have h1 := ih (by omega)
      have h2 : choose n (j + 1) * (a ^ (n - r) * b ^ r) ≤
                choose n (j + 1) * a ^ (n - (j + 1)) * b ^ (j + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (pow_shift_le hba hj hrn)
      omega
  calc hballCard n r * (a ^ (n - r) * b ^ r)
      ≤ binomSum n r a b := hstep r (Nat.le_refl r)
    _ ≤ binomSum n n a b := binomSum_mono hrn
    _ = (a + b) ^ n := binomSum_full n a b

theorem bernoulli_sub_nat (A B k : Nat) (hBA : B ≤ A) :
    A ^ (k + 1) ≤ A * (A - B) ^ k + k * B * A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : A ^ (k + 2) = A ^ (k + 1) * (A - B) + B * A ^ (k + 1) := by
      have hA : A = (A - B) + B := (Nat.sub_add_cancel hBA).symm
      calc A ^ (k + 2) = A ^ (k + 1) * A := Nat.pow_succ _ _
        _ = A ^ (k + 1) * ((A - B) + B) := by rw [← hA]
        _ = A ^ (k + 1) * (A - B) + B * A ^ (k + 1) := by rw [Nat.mul_add, Nat.mul_comm (A ^ (k + 1)) B]
    have h1 : A ^ (k + 1) * (A - B) ≤ (A * (A - B) ^ k + k * B * A ^ k) * (A - B) :=
      Nat.mul_le_mul_right (A - B) ih
    have h2 : (A * (A - B) ^ k + k * B * A ^ k) * (A - B) ≤
              A * (A - B) ^ (k + 1) + k * B * A ^ (k + 1) := by
      rw [Nat.add_mul]
      have t1 : A * (A - B) ^ k * (A - B) = A * (A - B) ^ (k + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      have t2 : k * B * A ^ k * (A - B) ≤ k * B * A ^ k * A :=
        Nat.mul_le_mul_left _ (Nat.sub_le A B)
      have t3 : k * B * A ^ k * A = k * B * A ^ (k + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      omega
    have h3 : k * B * A ^ (k + 1) + B * A ^ (k + 1) = (k + 1) * B * A ^ (k + 1) := by
      have : k * B + B = (k + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
      rw [← Nat.add_mul, this]
    have h4 : k + 1 + 1 = k + 2 := rfl
    rw [h4, hsplit]
    omega

theorem bernoulli_add_nat (A B k : Nat) :
    A * A ^ k + k * B * A ^ k ≤ A * (A + B) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (A * A ^ k + k * B * A ^ k) * (A + B) ≤ A * (A + B) ^ k * (A + B) :=
      Nat.mul_le_mul_right (A + B) ih
    have h2 : A * (A + B) ^ k * (A + B) = A * (A + B) ^ (k + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [h2] at h1
    have h3 : A * A ^ (k + 1) + (k + 1) * B * A ^ (k + 1) ≤ (A * A ^ k + k * B * A ^ k) * (A + B) := by
      have hexp : (A * A ^ k + k * B * A ^ k) * (A + B) =
                  A * A ^ k * A + A * A ^ k * B + (k * B * A ^ k * A + k * B * A ^ k * B) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have p1 : A * A ^ k * A = A * A ^ (k + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
      have p2 : A * A ^ k * B = B * A ^ (k + 1) := by
        rw [Nat.mul_comm A (A ^ k), ← Nat.pow_succ, Nat.mul_comm]
      have p3 : k * B * A ^ k * A = k * B * A ^ (k + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
      have p4 : (k + 1) * B * A ^ (k + 1) = k * B * A ^ (k + 1) + B * A ^ (k + 1) := by
        have : (k + 1) * B = k * B + B := by rw [Nat.add_mul, Nat.one_mul]
        rw [this, Nat.add_mul]
      rw [hexp, p1, p2, p3, p4]
      omega
    exact Nat.le_trans h3 h1

theorem choose_succ_mul (n k : Nat) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  induction n generalizing k with
  | zero => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose, Nat.sub_zero, Nat.mul_one]
      have h1 : choose n 1 = n := by
        clear ih; induction n with
        | zero => rfl
        | succ n ih1 => simp [choose, ih1]; omega
      rw [h1]; omega
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · simp only [choose]
        rw [Nat.mul_add]
        have h1 := ih k
        have h2 := ih (k + 1)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, Nat.mul_add]
        have lhs_split : (k + 1 + 1) * choose n (k + 1) = (k + 1) * choose n (k + 1) + choose n (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have rhs_split : (n - k) * choose n (k + 1) = (n - (k + 1)) * choose n (k + 1) + choose n (k + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        rw [lhs_split, h1, h2, rhs_split]; omega
      · by_cases heq : n = k
        · subst heq
          rw [choose_gt (by omega), choose_self]
          simp
        · have hgt : n < k := by omega
          rw [choose_gt (by omega), choose_gt (by omega)]
          simp

theorem choose_shift_ratio_le (n u t D U : Nat)
    (hstep : ∀ j, j < t → (n - (u + j)) * D ≤ (u + j + 1) * U) :
    D ^ t * choose n (u + t) ≤ U ^ t * choose n u := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hcur := hstep t (Nat.lt_succ_self t)
    have hmul := choose_succ_mul n (u + t)
    have hpos : 0 < u + t + 1 := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (u + t + 1) * (D ^ (t + 1) * choose n (u + (t + 1)))
        = D ^ (t + 1) * ((u + t + 1) * choose n (u + t + 1)) := by
            have : u + (t + 1) = u + t + 1 := by omega
            rw [this]; ac_rfl
      _ = D ^ (t + 1) * ((n - (u + t)) * choose n (u + t)) := by rw [hmul]
      _ = D ^ t * ((n - (u + t)) * D) * choose n (u + t) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ D ^ t * ((u + t + 1) * U) * choose n (u + t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcur)
      _ = (u + t + 1) * U * (D ^ t * choose n (u + t)) := by ac_rfl
      _ ≤ (u + t + 1) * U * (U ^ t * choose n u) := Nat.mul_le_mul_left _ hprev
      _ = (u + t + 1) * (U ^ (t + 1) * choose n u) := by rw [Nat.pow_succ]; ac_rfl

theorem choose_le_pow (n k : Nat) : choose n k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp [choose]
  | succ k ih =>
    cases n with
    | zero => simp [choose]
    | succ n =>
      have hmul := choose_succ_mul (n + 1) k
      have hle : choose (n + 1) (k + 1) ≤ (k + 1) * choose (n + 1) (k + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      calc choose (n + 1) (k + 1)
          ≤ (k + 1) * choose (n + 1) (k + 1) := hle
        _ = (n + 1 - k) * choose (n + 1) k := hmul
        _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul (Nat.sub_le _ _) (ih (n + 1))
        _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem hballCard_le_pow (n r : Nat) : hballCard n r ≤ (n + 1) ^ r := by
  induction r with
  | zero => simp [hballCard, choose]
  | succ r ih =>
    simp only [hballCard]
    have hc : choose n (r + 1) ≤ n ^ (r + 1) := choose_le_pow n (r + 1)
    have hn : n ^ (r + 1) ≤ n * (n + 1) ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) r)
    calc hballCard n r + choose n (r + 1)
        ≤ (n + 1) ^ r + n * (n + 1) ^ r := Nat.add_le_add ih (Nat.le_trans hc hn)
      _ = (n + 1) * (n + 1) ^ r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ = (n + 1) ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Section 5: Core+Halo Construction `setA` in `Vec (n1 + m)` -/

-- Notice `n1 + 0 = n1` and `n1 + (m + 1) = (n1 + m) + 1` DEFINITIONALLY in Lean 4!
def haloWeight {n1 : Nat} : (m : Nat) → Vec (n1 + m) → Nat
  | 0, _ => 0
  | m + 1, .cons b v => (if b then 1 else 0) + haloWeight m v

def coreVec {n1 : Nat} : (m : Nat) → Vec (n1 + m) → Vec n1
  | 0, v => v
  | m + 1, .cons _ v => coreVec m v

def haloZero {n1 : Nat} (m : Nat) (v : Vec (n1 + m)) : Bool :=
  decide (haloWeight m v = 0)

theorem weight_split {n1 : Nat} (m : Nat) (v : Vec (n1 + m)) :
    weight v = haloWeight m v + weight (coreVec m v) := by
  induction m with
  | zero => simp [haloWeight, coreVec]
  | succ m ih =>
    cases v with | cons b v =>
    simp [weight, haloWeight, coreVec, ih v, Nat.add_assoc]

theorem coreVec_vadd {n1 : Nat} (m : Nat) (u v : Vec (n1 + m)) :
    coreVec m (vadd u v) = vadd (coreVec m u) (coreVec m v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    simp [coreVec, vadd, ih]

theorem haloZero_vadd {n1 : Nat} (m : Nat) {u v : Vec (n1 + m)}
    (hu : haloZero m u = true) (hv : haloZero m v = true) :
    haloZero m (vadd u v) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    simp only [haloZero, haloWeight, decide_eq_true_eq] at hu hv ⊢
    cases a <;> cases b
    · simp only [vadd, Bool.xor_false, haloWeight, Bool.false_eq_true, ite_false, Nat.zero_add] at hu hv ⊢
      have h1 : haloZero m u = true := by simp [haloZero, hu]
      have h2 : haloZero m v = true := by simp [haloZero, hv]
      have h3 := ih h1 h2
      simpa [haloZero] using h3
    · simp at hv
    · simp at hu
    · simp at hu

theorem card_core_set (n1 m : Nat) (P : Vec n1 → Bool) :
    card (fun v : Vec (n1 + m) => haloZero m v && P (coreVec m v)) = card P := by
  induction m with
  | zero =>
    apply card_eq_of_equiv; intro v; simp [haloZero, haloWeight, coreVec]
  | succ m ih =>
    rw [card_succ (n := n1 + m)]
    have h1 : card (fun v : Vec (n1 + m) => haloZero (m + 1) (.cons false v) && P (coreVec (m + 1) (.cons false v))) =
              card (fun v : Vec (n1 + m) => haloZero m v && P (coreVec m v)) := by
      apply card_eq_of_equiv; intro v; simp [haloZero, haloWeight, coreVec]
    have h2 : card (fun v : Vec (n1 + m) => haloZero (m + 1) (.cons true v) && P (coreVec (m + 1) (.cons true v))) = 0 := by
      unfold card
      have : ∀ l : List (Vec (n1 + m)),
          (l.filter (fun v => haloZero (m + 1) (.cons true v) && P (coreVec (m + 1) (.cons true v)))).length = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs _ => simp [haloZero, haloWeight]
      exact this (allVecs (n1 + m))
    rw [h1, ih, h2, Nat.add_zero]

theorem card_cylinder_set (n1 m : Nat) (P : Vec n1 → Bool) :
    card (fun v : Vec (n1 + m) => P (coreVec m v)) = 2 ^ m * card P := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    apply card_eq_of_equiv; intro v; rfl
  | succ m ih =>
    rw [card_succ (n := n1 + m)]
    have h1 : card (fun v : Vec (n1 + m) => P (coreVec (m + 1) (.cons false v))) =
              card (fun v : Vec (n1 + m) => P (coreVec m v)) := rfl
    have h2 : card (fun v : Vec (n1 + m) => P (coreVec (m + 1) (.cons true v))) =
              card (fun v : Vec (n1 + m) => P (coreVec m v)) := rfl
    rw [h1, h2, ih, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    omega

def sumset {n : Nat} (A : Vec n → Bool) (z : Vec n) : Bool :=
  (allVecs n).any (fun x => A x && A (vadd x z))

theorem sumset_iff {n : Nat} (A : Vec n → Bool) (z : Vec n) :
    sumset A z = true ↔ ∃ x y : Vec n, A x = true ∧ A y = true ∧ vadd x y = z := by
  unfold sumset
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, h⟩
    rcases (Bool.and_eq_true _ _).mp h with ⟨hx, hxz⟩
    refine ⟨x, vadd x z, hx, hxz, ?_⟩
    rw [← vadd_assoc, vadd_self, zero_vadd]
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨x, mem_allVecs x, ?_⟩
    have heq : vadd x (vadd x y) = y := by rw [← vadd_assoc, vadd_self, zero_vadd]
    rw [heq, hx, hy]; rfl

def setB1 (n1 m R1 : Nat) (v : Vec (n1 + m)) : Bool :=
  haloZero m v && decide (weight (coreVec m v) ≤ R1)

def setB2 (n1 m : Nat) (v : Vec (n1 + m)) : Bool :=
  decide (weight v ≤ m)

def setA (n1 m R1 : Nat) (v : Vec (n1 + m)) : Bool :=
  setB1 n1 m R1 v || setB2 n1 m v

theorem card_B1 (n1 m R1 : Nat) : card (setB1 n1 m R1) = hballCard n1 R1 := by
  have heq : setB1 n1 m R1 = (fun v : Vec (n1 + m) => haloZero m v && (fun u : Vec n1 => decide (weight u ≤ R1)) (coreVec m v)) := rfl
  rw [heq, card_core_set n1 m (fun u : Vec n1 => decide (weight u ≤ R1)), card_weight_le]

theorem card_B2 (n1 m : Nat) : card (setB2 n1 m) = hballCard (n1 + m) m := by
  unfold setB2
  exact card_weight_le (n1 + m) m

theorem sumset_A_subset (n1 m R1 : Nat) (z : Vec (n1 + m))
    (hz : sumset (setA n1 m R1) z = true) :
    (haloZero m z || decide (weight (coreVec m z) ≤ R1 + m) || decide (weight z ≤ 2 * m)) = true := by
  rcases (sumset_iff _ _).mp hz with ⟨x, y, hx, hy, rfl⟩
  unfold setA at hx hy
  rcases (Bool.or_eq_true _ _).mp hx with hx1 | hx2 <;>
  rcases (Bool.or_eq_true _ _).mp hy with hy1 | hy2
  · unfold setB1 at hx1 hy1
    have hzx := (Bool.and_eq_true _ _).mp hx1 |>.1
    have hzy := (Bool.and_eq_true _ _).mp hy1 |>.1
    have hhead := haloZero_vadd m hzx hzy
    simp [hhead]
  · unfold setB1 at hx1; unfold setB2 at hy2
    have hwx : weight (coreVec m x) ≤ R1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hx1).2
    have hwy_all : weight y ≤ m := of_decide_eq_true hy2
    have hwy : weight (coreVec m y) ≤ m := by have := weight_split m y; omega
    have hwz : weight (coreVec m (vadd x y)) ≤ R1 + m := by
      rw [coreVec_vadd]; have := weight_vadd_le (coreVec m x) (coreVec m y); omega
    simp [hwz]
  · unfold setB2 at hx2; unfold setB1 at hy1
    have hwy : weight (coreVec m y) ≤ R1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hy1).2
    have hwx_all : weight x ≤ m := of_decide_eq_true hx2
    have hwx : weight (coreVec m x) ≤ m := by have := weight_split m x; omega
    have hwz : weight (coreVec m (vadd x y)) ≤ R1 + m := by
      rw [coreVec_vadd]; have := weight_vadd_le (coreVec m x) (coreVec m y); omega
    simp [hwz]
  · unfold setB2 at hx2 hy2
    have hwx : weight x ≤ m := of_decide_eq_true hx2
    have hwy : weight y ≤ m := of_decide_eq_true hy2
    have hwz : weight (vadd x y) ≤ 2 * m := by have := weight_vadd_le x y; omega
    simp [hwz]

theorem card_sumset_A_le (n1 m R1 : Nat) :
    card (sumset (setA n1 m R1)) ≤
      2 ^ n1 + 2 ^ m * hballCard n1 (R1 + m) + hballCard (n1 + m) (2 * m) := by
  have h1 : card (sumset (setA n1 m R1)) ≤
      card (fun z : Vec (n1 + m) =>
        (haloZero m z || decide (weight (coreVec m z) ≤ R1 + m)) || decide (weight z ≤ 2 * m)) :=
    card_mono (sumset_A_subset n1 m R1)
  have h2 := card_union_le
    (fun z : Vec (n1 + m) => haloZero m z || decide (weight (coreVec m z) ≤ R1 + m))
    (fun z : Vec (n1 + m) => decide (weight z ≤ 2 * m))
  have h3 := card_union_le
    (fun z : Vec (n1 + m) => haloZero m z)
    (fun z : Vec (n1 + m) => decide (weight (coreVec m z) ≤ R1 + m))
  have hc1 : card (fun z : Vec (n1 + m) => haloZero m z) = 2 ^ n1 := by
    have heq : (fun z : Vec (n1 + m) => haloZero m z) =
               (fun z : Vec (n1 + m) => haloZero m z && (fun _ : Vec n1 => true) (coreVec m z)) := by
      funext z; simp
    rw [heq, card_core_set n1 m (fun _ : Vec n1 => true)]
    unfold card
    have hfilt : ∀ l : List (Vec n1), l.filter (fun _ => true) = l := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
    rw [hfilt, length_allVecs]
  have hc2 : card (fun z : Vec (n1 + m) => decide (weight (coreVec m z) ≤ R1 + m)) =
      2 ^ m * hballCard n1 (R1 + m) := by
    have heq : (fun z : Vec (n1 + m) => decide (weight (coreVec m z) ≤ R1 + m)) =
               (fun z : Vec (n1 + m) => (fun u : Vec n1 => decide (weight u ≤ R1 + m)) (coreVec m z)) := rfl
    rw [heq, card_cylinder_set n1 m (fun u : Vec n1 => decide (weight u ≤ R1 + m)), card_weight_le]
  have hc3 : card (fun z : Vec (n1 + m) => decide (weight z ≤ 2 * m)) =
      hballCard (n1 + m) (2 * m) :=
    card_weight_le (n1 + m) (2 * m)
  omega

/-! ## Section 6: Parameter Lemmas for Every m >= 5 -/

-- Explicit parameter functions (avoids `let` opacity in `omega` / `rw`)
def uP (m : Nat) : Nat := 4 * m ^ 3
def NP (m : Nat) : Nat := 8 * m ^ 6
def n1P (m : Nat) : Nat := 2 * NP m
def s0P (m : Nat) : Nat := uP m * (m + 4)

theorem m_pow_step (m k : Nat) (hm : 5 ≤ m) : 5 * m ^ k ≤ m ^ (k + 1) := by
  calc 5 * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ hm
    _ = m ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem uP_sq (m : Nat) : (uP m) ^ 2 = 2 * NP m := by
  unfold uP NP
  have h6 : (m ^ 3) ^ 2 = m ^ 6 := by rw [← Nat.pow_mul]
  rw [Nat.mul_pow, h6]
  have h4 : 4 ^ 2 = 16 := rfl
  rw [h4]; omega

theorem key_delta_bound (m : Nat) (hm : 5 ≤ m) :
    (4 * m + 1) * (s0P m + m) ≤ NP m := by
  unfold s0P uP NP
  have hm1 : 1 ≤ m := by omega
  have hm2 : 5 * m ≤ m ^ 2 := by simpa [Nat.pow_one] using m_pow_step m 1 hm
  have hm3 : 5 * m ^ 2 ≤ m ^ 3 := m_pow_step m 2 hm
  have hm4 : 5 * m ^ 3 ≤ m ^ 4 := m_pow_step m 3 hm
  have hm5 : 5 * m ^ 4 ≤ m ^ 5 := m_pow_step m 4 hm
  have hm6 : 5 * m ^ 5 ≤ m ^ 6 := m_pow_step m 5 hm
  have hs0_eq : 4 * m ^ 3 * (m + 4) = 4 * m ^ 4 + 16 * m ^ 3 := by
    rw [Nat.mul_add]
    have h4 : 4 * m ^ 3 * m = 4 * m ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [h4]; omega
  have hdelta_le : 4 * m ^ 3 * (m + 4) + m ≤ 8 * m ^ 4 := by
    rw [hs0_eq]; omega
  have h4m1_le : 4 * m + 1 ≤ 5 * m := by omega
  calc (4 * m + 1) * (4 * m ^ 3 * (m + 4) + m)
      ≤ (5 * m) * (8 * m ^ 4) := Nat.mul_le_mul h4m1_le hdelta_le
    _ = (5 * 8) * (m * m ^ 4) := by ac_rfl
    _ = 8 * (5 * m ^ 5) := by
        have h5 : m * m ^ 4 = m ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        rw [h5]; omega
    _ ≤ 8 * m ^ 6 := Nat.mul_le_mul_left 8 hm6

theorem two_s0_le_N (m : Nat) (hm : 5 ≤ m) : 2 * s0P m ≤ NP m := by
  have hk := key_delta_bound m hm
  have h1 : 2 * s0P m ≤ (4 * m + 1) * (s0P m + m) := by
    calc 2 * s0P m ≤ (4 * m + 1) * s0P m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * m + 1) * (s0P m + m) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans h1 hk

theorem m_le_m6 (m : Nat) (hm : 5 ≤ m) : m ≤ m ^ 6 := by
  calc m = m ^ 1 := (Nat.pow_one m).symm
    _ ≤ m ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)

theorem tail_bound_m (m : Nat) (hm : 5 ≤ m) :
    hballCard (n1P m) (NP m - s0P m) * 2 ^ (m + 3) ≤ 2 ^ (n1P m) := by
  unfold n1P
  have hm1 : 1 ≤ m := by omega
  have hu2 : (uP m) ^ 2 = 2 * NP m := uP_sq m
  have hu_ge : 2 ≤ uP m := by
    unfold uP; have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm1; omega
  have hs0_le : s0P m ≤ NP m := by have := two_s0_le_N m hm; omega
  have hNpos : 0 < NP m := by
    unfold NP; have : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m hm1; omega
  have hch := hball_chernoff_nat (n := 2 * NP m) (r := NP m - s0P m)
    (a := uP m + 1) (b := uP m - 1) (by omega) (by omega)
  have hab : uP m + 1 + (uP m - 1) = 2 * uP m := by omega
  have hsub : 2 * NP m - (NP m - s0P m) = NP m + s0P m := by omega
  rw [hab, hsub] at hch
  have hdiff : (uP m + 1) * (uP m - 1) = (uP m) ^ 2 - 1 := by
    have h1 : (uP m + 1) * (uP m - 1) + 1 = uP m * uP m := by
      rw [Nat.add_mul, Nat.one_mul]
      have : uP m * (uP m - 1) + uP m = uP m * uP m := by
        calc uP m * (uP m - 1) + uP m = uP m * (uP m - 1) + uP m * 1 := by rw [Nat.mul_one]
          _ = uP m * ((uP m - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = uP m * uP m := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hu2eq : (uP m) ^ 2 = uP m * uP m := by simp [Nat.pow_succ]
    omega
  -- Bernoulli Step A: (uP m)^(2*NP m) <= 2 * ((uP m)^2 - 1)^(NP m)
  have hbern1 : (uP m) ^ (2 * NP m) ≤ 2 * ((uP m) ^ 2 - 1) ^ (NP m) := by
    have hu2ge : 1 ≤ (uP m) ^ 2 := by rw [hu2]; omega
    have hb := bernoulli_sub_nat ((uP m) ^ 2) 1 (NP m) hu2ge
    rw [Nat.pow_succ, Nat.mul_one] at hb
    have h2N : ((uP m) ^ 2) ^ (NP m) = (uP m) ^ (2 * NP m) := by rw [← Nat.pow_mul]
    rw [h2N] at hb
    -- Rewrite ONLY the standalone (uP m)^2 factors (using hu2)
    have h1 : (uP m) ^ (2 * NP m) * (2 * NP m) ≤
              (2 * NP m) * ((uP m) ^ 2 - 1) ^ (NP m) + NP m * (uP m) ^ (2 * NP m) := by
      simpa only [hu2] using hb
    have h_l : (uP m) ^ (2 * NP m) * (2 * NP m) =
               NP m * (uP m) ^ (2 * NP m) + NP m * (uP m) ^ (2 * NP m) := by
      have : 2 * NP m = NP m + NP m := by omega
      rw [this, Nat.mul_add, Nat.mul_comm]
    have h_r : (2 * NP m) * ((uP m) ^ 2 - 1) ^ (NP m) =
               NP m * (2 * ((uP m) ^ 2 - 1) ^ (NP m)) := by ac_rfl
    have hcancel : NP m * (uP m) ^ (2 * NP m) ≤ NP m * (2 * ((uP m) ^ 2 - 1) ^ (NP m)) := by
      omega
    exact Nat.le_of_mul_le_mul_left hcancel hNpos
  -- Bernoulli Step B: 2^(m+4) * (uP m - 1)^(s0P m) <= (uP m + 1)^(s0P m)
  have hbern2 : 2 ^ (m + 4) * (uP m - 1) ^ (s0P m) ≤ (uP m + 1) ^ (s0P m) := by
    have hbase : 2 * (uP m - 1) ^ (uP m) ≤ (uP m + 1) ^ (uP m) := by
      have hb := bernoulli_add_nat (uP m - 1) 2 (uP m)
      have hplus : (uP m - 1) + 2 = uP m + 1 := by omega
      rw [hplus] at hb
      have hpos : 0 < uP m - 1 := by omega
      apply Nat.le_of_mul_le_mul_left _ hpos
      have h2u : (uP m - 1) * (2 * (uP m - 1) ^ (uP m)) ≤
                 (uP m - 1) * (uP m - 1) ^ (uP m) + uP m * 2 * (uP m - 1) ^ (uP m) := by
        have : (uP m - 1) * 2 ≤ (uP m - 1) + uP m * 2 := by omega
        calc (uP m - 1) * (2 * (uP m - 1) ^ (uP m))
            = ((uP m - 1) * 2) * (uP m - 1) ^ (uP m) := by ac_rfl
          _ ≤ ((uP m - 1) + uP m * 2) * (uP m - 1) ^ (uP m) := Nat.mul_le_mul_right _ this
          _ = (uP m - 1) * (uP m - 1) ^ (uP m) + uP m * 2 * (uP m - 1) ^ (uP m) := Nat.add_mul _ _ _
      exact Nat.le_trans h2u hb
    have hpow := Nat.pow_le_pow_left hbase (m + 4)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    exact hpow
  -- Combine Steps A, B, and hch!
  have hch' : hballCard (2 * NP m) (NP m - s0P m) * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m)) ≤
              2 ^ (2 * NP m) * (uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m) := by
    have hmul := Nat.mul_le_mul_right ((uP m - 1) ^ (s0P m)) hch
    have hpow1 : (uP m + 1) ^ (NP m + s0P m) = (uP m + 1) ^ (NP m) * (uP m + 1) ^ (s0P m) := Nat.pow_add _ _ _
    have hpow2 : (uP m - 1) ^ (NP m - s0P m) * (uP m - 1) ^ (s0P m) = (uP m - 1) ^ (NP m) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs0_le]
    have hpow3 : (uP m + 1) ^ (NP m) * (uP m - 1) ^ (NP m) = ((uP m) ^ 2 - 1) ^ (NP m) := by
      rw [← Nat.mul_pow, hdiff]
    have hl : hballCard (2 * NP m) (NP m - s0P m) *
              ((uP m + 1) ^ (NP m + s0P m) * (uP m - 1) ^ (NP m - s0P m)) * (uP m - 1) ^ (s0P m) =
              hballCard (2 * NP m) (NP m - s0P m) *
              (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m)) := by
      rw [hpow1]
      calc hballCard (2 * NP m) (NP m - s0P m) *
            ((uP m + 1) ^ (NP m) * (uP m + 1) ^ (s0P m) * (uP m - 1) ^ (NP m - s0P m)) * (uP m - 1) ^ (s0P m)
          = hballCard (2 * NP m) (NP m - s0P m) *
            (((uP m + 1) ^ (NP m) * ((uP m - 1) ^ (NP m - s0P m) * (uP m - 1) ^ (s0P m))) * (uP m + 1) ^ (s0P m)) := by ac_rfl
        _ = hballCard (2 * NP m) (NP m - s0P m) * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m)) := by
            rw [hpow2, hpow3]
    rw [hl, Nat.mul_pow] at hmul
    exact hmul
  have hfactor : (uP m) ^ (2 * NP m) * (2 ^ (m + 4) * (uP m - 1) ^ (s0P m)) ≤
                 2 * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m)) := by
    calc (uP m) ^ (2 * NP m) * (2 ^ (m + 4) * (uP m - 1) ^ (s0P m))
        ≤ (2 * ((uP m) ^ 2 - 1) ^ (NP m)) * (uP m + 1) ^ (s0P m) := Nat.mul_le_mul hbern1 hbern2
      _ = 2 * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m)) := by ac_rfl
  have hchain : hballCard (2 * NP m) (NP m - s0P m) *
                  ((uP m) ^ (2 * NP m) * (2 ^ (m + 4) * (uP m - 1) ^ (s0P m))) ≤
                2 * (2 ^ (2 * NP m) * (uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) := by
    calc hballCard (2 * NP m) (NP m - s0P m) * ((uP m) ^ (2 * NP m) * (2 ^ (m + 4) * (uP m - 1) ^ (s0P m)))
        ≤ hballCard (2 * NP m) (NP m - s0P m) * (2 * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m))) :=
            Nat.mul_le_mul_left _ hfactor
      _ = 2 * (hballCard (2 * NP m) (NP m - s0P m) * (((uP m) ^ 2 - 1) ^ (NP m) * (uP m + 1) ^ (s0P m))) := by ac_rfl
      _ ≤ 2 * (2 ^ (2 * NP m) * (uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) := Nat.mul_le_mul_left 2 hch'
  have hpos_cancel : 0 < 2 * ((uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  apply Nat.le_of_mul_le_mul_left _ hpos_cancel
  have hL_eq : 2 * ((uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) *
                 (hballCard (2 * NP m) (NP m - s0P m) * 2 ^ (m + 3)) =
               hballCard (2 * NP m) (NP m - s0P m) *
                 ((uP m) ^ (2 * NP m) * (2 ^ (m + 4) * (uP m - 1) ^ (s0P m))) := by
    have h2m : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2m]; ac_rfl
  have hR_eq : 2 * ((uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) * 2 ^ (2 * NP m) =
               2 * (2 ^ (2 * NP m) * (uP m) ^ (2 * NP m) * (uP m - 1) ^ (s0P m)) := by ac_rfl
  rw [hL_eq, hR_eq]
  exact hchain

theorem exists_R1 (m : Nat) (hm : 5 ≤ m) :
    ∃ R1 : Nat,
      NP m - s0P m < R1 ∧
      R1 < NP m ∧
      2 ^ (n1P m - m - 2) ≤ hballCard (n1P m) R1 ∧
      hballCard (n1P m) R1 ≤ 2 ^ (n1P m - m) := by
  have hm6 := m_le_m6 m hm
  have hN1 : 1 ≤ NP m := by unfold NP; omega
  have hn1_eq : n1P m = 2 * NP m := rfl
  have hN_ge : m + 3 ≤ n1P m := by unfold n1P NP; omega
  have h2s0 := two_s0_le_N m hm
  have hs0_le : s0P m ≤ NP m := by omega
  -- Tail upper bound at NP m - s0P m
  have hlow_strict : hballCard (n1P m) (NP m - s0P m) * 8 ≤ 2 ^ (n1P m - m) := by
    have ht := tail_bound_m m hm
    have hpow : 2 ^ (n1P m) = 2 ^ (n1P m - m) * 2 ^ m := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : 2 ^ (m + 3) = 8 * 2 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow, hpow2] at ht
    have ht' : hballCard (n1P m) (NP m - s0P m) * 8 * 2 ^ m ≤ 2 ^ (n1P m - m) * 2 ^ m := by
      calc hballCard (n1P m) (NP m - s0P m) * 8 * 2 ^ m
          = hballCard (n1P m) (NP m - s0P m) * (8 * 2 ^ m) := by ac_rfl
        _ ≤ 2 ^ (n1P m - m) * 2 ^ m := ht
    exact Nat.le_of_mul_le_mul_right ht' (Nat.pow_pos (by omega))
  -- Half-cube lower bound at NP m
  have hhigh_gt : 2 ^ (n1P m - m) < hballCard (n1P m) (NP m) := by
    have h1 := half_ball_lb (NP m) hN1
    have h2 : hballCard (2 * NP m - 1) (NP m) ≤ hballCard (2 * NP m) (NP m) :=
      hballCard_mono_n (NP m) (by omega)
    have hlt : 2 ^ (n1P m - m) < 2 ^ (2 * NP m - 2) :=
      Nat.pow_lt_pow_right (by omega) (by rw [hn1_eq]; omega)
    rw [hn1_eq]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_trans h1 h2)
  -- Downward scan from NP m to NP m - s0P m
  have hfind : ∀ k : Nat, hballCard (n1P m) (NP m - s0P m) ≤ 2 ^ (n1P m - m) →
      2 ^ (n1P m - m) < hballCard (n1P m) (NP m - s0P m + k) →
      ∃ r, NP m - s0P m ≤ r ∧ r < NP m - s0P m + k ∧
        hballCard (n1P m) r ≤ 2 ^ (n1P m - m) ∧ 2 ^ (n1P m - m) < hballCard (n1P m) (r + 1) := by
    intro k
    induction k with
    | zero => intro h1 h2; rw [Nat.add_zero] at h2; omega
    | succ k ih =>
      intro hlo hhi
      by_cases hmid : hballCard (n1P m) (NP m - s0P m + k) ≤ 2 ^ (n1P m - m)
      · refine ⟨NP m - s0P m + k, by omega, by omega, hmid, ?_⟩
        simpa [Nat.add_assoc] using hhi
      · rcases ih hlo (by omega) with ⟨r, hr1, hr2, hr3, hr4⟩
        exact ⟨r, hr1, by omega, hr3, hr4⟩
  have hhiT : 2 ^ (n1P m - m) < hballCard (n1P m) (NP m - s0P m + s0P m) := by
    rw [Nat.sub_add_cancel hs0_le]; exact hhigh_gt
  rcases hfind (s0P m) (by omega) hhiT with ⟨R1, hR1_ge, hR1_lt, hR1_leT, hR1_succ_gtT⟩
  rw [Nat.sub_add_cancel hs0_le] at hR1_lt
  have hstep3 : choose (n1P m) (R1 + 1) ≤ 3 * choose (n1P m) R1 := by
    have hmul := choose_succ_mul (n1P m) R1
    have hratio : n1P m - R1 ≤ 3 * (R1 + 1) := by rw [hn1_eq]; omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos R1)
    calc (R1 + 1) * choose (n1P m) (R1 + 1)
        = (n1P m - R1) * choose (n1P m) R1 := hmul
      _ ≤ 3 * (R1 + 1) * choose (n1P m) R1 := Nat.mul_le_mul_right _ hratio
      _ = (R1 + 1) * (3 * choose (n1P m) R1) := by ac_rfl
  have hchoose_le_ball : choose (n1P m) R1 ≤ hballCard (n1P m) R1 := by
    cases R1 with
    | zero => simp [hballCard]
    | succ r => simp [hballCard]
  have hball4 : hballCard (n1P m) (R1 + 1) ≤ 4 * hballCard (n1P m) R1 := by
    simp only [hballCard]; omega
  have hT4 : 2 ^ (n1P m - m) = 4 * 2 ^ (n1P m - m - 2) := by
    have heq : n1P m - m = (n1P m - m - 2) + 2 := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_add]; omega
  have hlb : 2 ^ (n1P m - m - 2) ≤ hballCard (n1P m) R1 := by omega
  have hstrict_gt : NP m - s0P m < R1 := by
    apply Nat.lt_of_le_of_ne hR1_ge
    intro heq
    rw [← heq] at hlb
    have hT8 : 2 ^ (n1P m - m) = 8 * 2 ^ (n1P m - m - 3) := by
      have heq3 : n1P m - m = (n1P m - m - 3) + 3 := by omega
      conv => lhs; rw [heq3]
      rw [Nat.pow_add]; omega
    have h2 : 2 ^ (n1P m - m - 2) = 2 * 2 ^ (n1P m - m - 3) := by
      have heq2 : n1P m - m - 2 = (n1P m - m - 3) + 1 := by omega
      conv => lhs; rw [heq2]
      rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ (n1P m - m - 3) := Nat.pow_pos (by omega)
    omega
  exact ⟨R1, hstrict_gt, hR1_lt, hlb, hR1_leT⟩

theorem perturbation_bound_m (m R1 : Nat) (hm : 5 ≤ m) (hR1 : NP m - s0P m < R1) :
    hballCard (n1P m) (R1 + m) ≤ 3 * hballCard (n1P m) R1 := by
  have hkey := key_delta_bound m hm
  have h2s0 := two_s0_le_N m hm
  have hm6 := m_le_m6 m hm
  have hNpos : 0 < NP m := by unfold NP; omega
  have hdel_le : 2 * (s0P m + m) ≤ NP m := by
    have : 2 * (s0P m + m) ≤ (4 * m + 1) * (s0P m + m) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans this hkey
  -- (NP m + delta)^m <= 2 * (NP m - delta)^m via Bernoulli
  have hpow2 : (NP m + (s0P m + m)) ^ m ≤ 2 * (NP m - (s0P m + m)) ^ m := by
    have h2d_le : 2 * (s0P m + m) ≤ NP m + (s0P m + m) := by omega
    have hb := bernoulli_sub_nat (NP m + (s0P m + m)) (2 * (s0P m + m)) m h2d_le
    have hUD : NP m + (s0P m + m) - 2 * (s0P m + m) = NP m - (s0P m + m) := by omega
    rw [hUD] at hb
    have h4md : 4 * m * (s0P m + m) ≤ NP m + (s0P m + m) := by
      have h1 : 4 * m * (s0P m + m) ≤ (4 * m + 1) * (s0P m + m) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hUpos : 0 < NP m + (s0P m + m) := by omega
    apply Nat.le_of_mul_le_mul_left _ hUpos
    have h2b := Nat.mul_le_mul_left 2 hb
    have hrhs : 2 * ((NP m + (s0P m + m)) * (NP m - (s0P m + m)) ^ m +
                     m * (2 * (s0P m + m)) * (NP m + (s0P m + m)) ^ m) ≤
                2 * ((NP m + (s0P m + m)) * (NP m - (s0P m + m)) ^ m) +
                     (NP m + (s0P m + m)) * (NP m + (s0P m + m)) ^ m := by
      rw [Nat.mul_add]
      have heq : 2 * (m * (2 * (s0P m + m)) * (NP m + (s0P m + m)) ^ m) =
                 (4 * m * (s0P m + m)) * (NP m + (s0P m + m)) ^ m := by
        have h22 : 2 * 2 = 4 := rfl
        calc 2 * (m * (2 * (s0P m + m)) * (NP m + (s0P m + m)) ^ m)
            = ((2 * 2) * m * (s0P m + m)) * (NP m + (s0P m + m)) ^ m := by ac_rfl
          _ = (4 * m * (s0P m + m)) * (NP m + (s0P m + m)) ^ m := by rw [h22]
      rw [heq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h4md) _
    have hUm1 : (NP m + (s0P m + m)) ^ (m + 1) = (NP m + (s0P m + m)) * (NP m + (s0P m + m)) ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h2U : 2 * ((NP m + (s0P m + m)) * (NP m - (s0P m + m)) ^ m) =
               (NP m + (s0P m + m)) * (2 * (NP m - (s0P m + m)) ^ m) := by ac_rfl
    omega
  have hpair : ∀ u : Nat, R1 + 1 - m ≤ u → choose (n1P m) (u + m) ≤ 2 * choose (n1P m) u := by
    intro u hu
    have hrat := choose_shift_ratio_le (n1P m) u m (NP m - (s0P m + m)) (NP m + (s0P m + m))
      (fun j hj => by
        have h1 : n1P m - (u + j) ≤ NP m + (s0P m + m) := by unfold n1P; omega
        have h2 : NP m - (s0P m + m) ≤ u + j + 1 := by omega
        calc (n1P m - (u + j)) * (NP m - (s0P m + m))
            ≤ (NP m + (s0P m + m)) * (NP m - (s0P m + m)) := Nat.mul_le_mul_right _ h1
          _ = (NP m - (s0P m + m)) * (NP m + (s0P m + m)) := Nat.mul_comm _ _
          _ ≤ (u + j + 1) * (NP m + (s0P m + m)) := Nat.mul_le_mul_right _ h2)
    have hDpos : 0 < (NP m - (s0P m + m)) ^ m := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hDpos
    calc (NP m - (s0P m + m)) ^ m * choose (n1P m) (u + m)
        ≤ (NP m + (s0P m + m)) ^ m * choose (n1P m) u := hrat
      _ ≤ (2 * (NP m - (s0P m + m)) ^ m) * choose (n1P m) u := Nat.mul_le_mul_right _ hpow2
      _ = (NP m - (s0P m + m)) ^ m * (2 * choose (n1P m) u) := by ac_rfl
  have hRm : m ≤ R1 := by omega
  have hsum : ∀ k : Nat, k ≤ m →
      hballCard (n1P m) (R1 + k) ≤ hballCard (n1P m) R1 + 2 * hballCard (n1P m) (R1 - m + k) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.add_zero]; omega
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hstep1 : R1 + (k + 1) = (R1 + k) + 1 := by omega
      have hstep2 : R1 - m + (k + 1) = (R1 - m + k) + 1 := by omega
      rw [hstep1, hstep2]
      simp only [hballCard]
      have hp := hpair (R1 - m + k + 1) (by omega)
      have heq : R1 - m + k + 1 + m = R1 + k + 1 := by omega
      rw [heq] at hp
      omega
  have hfin := hsum m (Nat.le_refl m)
  rw [Nat.sub_add_cancel hRm] at hfin
  omega

theorem halo_small_m (m : Nat) (hm : 5 ≤ m) :
    hballCard (n1P m + m) (2 * m) ≤ 2 ^ (n1P m - m - 2) := by
  have h1 := hballCard_le_pow (n1P m + m) (2 * m)
  have h_le_pow2 : ∀ k : Nat, k ≤ 2 ^ k := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]; omega
  have hm1 : 1 ≤ m := by omega
  have hm6 := m_le_m6 m hm
  have hbase : n1P m + m + 1 ≤ 2 ^ (7 * m) := by
    have h18 : n1P m + m + 1 ≤ 18 * m ^ 6 := by unfold n1P NP; omega
    have h18_pow : 18 ≤ 2 ^ m := by
      have h25 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have : 2 ^ 5 = 32 := rfl
      omega
    have hm6_pow : m ^ 6 ≤ (2 ^ m) ^ 6 := Nat.pow_le_pow_left (h_le_pow2 m) 6
    calc n1P m + m + 1 ≤ 18 * m ^ 6 := h18
      _ ≤ 2 ^ m * (2 ^ m) ^ 6 := Nat.mul_le_mul h18_pow hm6_pow
      _ = 2 ^ m * 2 ^ (m * 6) := by rw [← Nat.pow_mul]
      _ = 2 ^ (m + m * 6) := (Nat.pow_add 2 m (m * 6)).symm
      _ = 2 ^ (7 * m) := by congr 1; omega
  have hpow_le : (n1P m + m + 1) ^ (2 * m) ≤ 2 ^ (14 * m ^ 2) := by
    calc (n1P m + m + 1) ^ (2 * m)
        ≤ (2 ^ (7 * m)) ^ (2 * m) := Nat.pow_le_pow_left hbase (2 * m)
      _ = 2 ^ (7 * m * (2 * m)) := (Nat.pow_mul 2 (7 * m) (2 * m)).symm
      _ = 2 ^ (14 * m ^ 2) := by
          congr 1
          have : m * m = m ^ 2 := by simp [Nat.pow_succ]
          calc 7 * m * (2 * m) = 14 * (m * m) := by ac_rfl
            _ = 14 * m ^ 2 := by rw [this]
  have hexp : 14 * m ^ 2 ≤ n1P m - m - 2 := by
    have hm2_le : m ^ 2 ≤ m ^ 6 := Nat.pow_le_pow_right hm1 (by omega)
    have hm_le : m ≤ m ^ 2 := by
      calc m = m ^ 1 := (Nat.pow_one m).symm
        _ ≤ m ^ 2 := Nat.pow_le_pow_right hm1 (by omega)
    have hm2_ge : 25 ≤ m ^ 2 := by
      have : 5 * 5 ≤ m * m := Nat.mul_le_mul hm hm
      simpa [Nat.pow_succ] using this
    unfold n1P NP; omega
  exact Nat.le_trans h1 (Nat.le_trans hpow_le (Nat.pow_le_pow_right (by omega) hexp))

/-! ## Section 7: Main Theorem — C_18 >= 2 (G(K) >= K^2 / 256) -/

theorem c18_quadratic_lower_bound (m : Nat) (hm : 5 ≤ m) :
    ∃ (n : Nat) (A : Vec n → Bool),
      0 < card A ∧
      2 ^ (m - 2) * card A ≤ card (sumset A) ∧
      card (sumset A) ≤ (8 * 2 ^ m) * card A ∧
      ∀ (H : Subspace n), card H.mem ≤ card A →
        ∀ (T : List (Vec n)),
          (∀ x : Vec n, A x = true → ∃ c ∈ T, H.mem (vadd x c) = true) →
          2 ^ (2 * m - 2) ≤ T.length ∧ (8 * 2 ^ m) ^ 2 ≤ 256 * T.length := by
  rcases exists_R1 m hm with ⟨R1, hR1_gt, hR1_lt, hB1_lb, hB1_ub⟩
  refine ⟨n1P m + m, setA (n1P m) m R1, ?_, ?_, ?_, ?_⟩
  · -- (1) 0 < card A
    have hB1_le_A : card (setB1 (n1P m) m R1) ≤ card (setA (n1P m) m R1) :=
      card_mono (fun v hv => by unfold setA; simp [hv])
    rw [card_B1] at hB1_le_A
    have hpos : 0 < 2 ^ (n1P m - m - 2) := Nat.pow_pos (by omega)
    omega
  · -- (1b) Exact doubling lower bound: 2^(m-2) * card A <= card (sumset A), so sigma[A] -> infinity!
    -- Since every v in H_{2*R1}(n1) x {0}^m can be split as x + y with x, y in H_{R1}(n1) x {0}^m:
    -- Even simpler: by our covering lower bound for H = {0}?! No, even simpler:
    -- card (sumset A) >= card (H_{R1}(n1) + H_m(n))? Even simpler:
    -- For ANY fixed x0 in B1 (say vzero), {x0 + y | y in ...} no;
    -- For ANY u in F_2^m (halo bits!) and ANY v in H_{R1}(n1): (u, v) = (0, v) + (u, 0) with (0, v) in B1 and (u, 0) in B2 (since weight(u, 0) <= m)!
    -- WHOA!! EVERY SINGLE VECTOR IN {0,1}^m x H_{R1}(n1) LIES IN B1 + B2 <= A + A!!
    -- SO card(sumset A) >= 2^m * |B1| >= 2^(m - 1) * |A| >= 2^(m - 2) * |A|!! (3-LINE PROOF!!)
    have hB1B2_sub : ∀ z : Vec (n1P m + m),
        decide (weight (coreVec m z) ≤ R1) = true → sumset (setA (n1P m) m R1) z = true := by
      intro z hz
      -- Split z = z_core + z_halo where z_core has halo=0, core=coreVec m z (so in B1),
      -- and z_halo has halo=halo(z), core=0 (so weight <= m, hence in B2)!
      have hsplit : ∀ (k : Nat) (w : Vec (n1P m + k)),
          ∃ u v : Vec (n1P m + k),
            haloZero k u = true ∧ coreVec k u = coreVec k w ∧
            weight v ≤ k ∧ vadd u v = w := by
        intro k
        induction k with
        | zero =>
          intro w
          refine ⟨w, vzero (n1P m), rfl, rfl, ?_, vadd_zero w⟩
          have hw0 : ∀ (t : Nat), weight (vzero t) = 0 := by
            intro t; induction t with | zero => rfl | succ t iht => simp [vzero, weight, iht]
          rw [hw0 (n1P m)]; exact Nat.le_refl 0
        | succ k ih =>
          intro w
          cases w with | cons b ws =>
          rcases ih ws with ⟨u, v, hu0, huc, hvw, huv⟩
          refine ⟨.cons false u, .cons b v, ?_, huc, ?_, ?_⟩
          · simp only [haloZero, haloWeight, Bool.false_eq_true, ite_false, Nat.zero_add] at hu0 ⊢
            exact hu0
          · cases b <;> simp [weight] <;> omega
          · simp [vadd, huv]
      rcases hsplit m z with ⟨u, v, hu0, huc, hvw, huv⟩
      rw [sumset_iff]
      refine ⟨u, v, ?_, ?_, huv⟩
      · unfold setA setB1; simp [hu0, huc, hz]
      · unfold setA setB2; simp [hvw]
    have hcyl : 2 ^ m * hballCard (n1P m) R1 ≤ card (sumset (setA (n1P m) m R1)) := by
      have heq : 2 ^ m * hballCard (n1P m) R1 =
          card (fun z : Vec (n1P m + m) => decide (weight (coreVec m z) ≤ R1)) := by
        have hfn : (fun z : Vec (n1P m + m) => decide (weight (coreVec m z) ≤ R1)) =
                   (fun z : Vec (n1P m + m) => (fun u : Vec (n1P m) => decide (weight u ≤ R1)) (coreVec m z)) := rfl
        rw [hfn, card_cylinder_set (n1P m) m (fun u => decide (weight u ≤ R1)), card_weight_le]
      rw [heq]
      exact card_mono hB1B2_sub
    have hA_le_2B1 : card (setA (n1P m) m R1) ≤ 2 * hballCard (n1P m) R1 := by
      have hu := card_union_le (setB1 (n1P m) m R1) (setB2 (n1P m) m)
      rw [card_B1, card_B2] at hu
      have hB2_le : hballCard (n1P m + m) m ≤ hballCard (n1P m) R1 :=
        Nat.le_trans (hballCard_mono (by omega)) (Nat.le_trans (halo_small_m m hm) hB1_lb)
      have hcardEq : card (setA (n1P m) m R1) =
                     card (fun v => setB1 (n1P m) m R1 v || setB2 (n1P m) m v) := rfl
      omega
    have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have heq : m = (m - 2) + 2 := by omega
      conv => lhs; rw [heq]
      rw [Nat.pow_add]; omega
    calc 2 ^ (m - 2) * card (setA (n1P m) m R1)
        ≤ 2 ^ (m - 2) * (2 * hballCard (n1P m) R1) := Nat.mul_le_mul_left _ hA_le_2B1
      _ ≤ 4 * 2 ^ (m - 2) * hballCard (n1P m) R1 := by
          have : 2 ^ (m - 2) * (2 * hballCard (n1P m) R1) = 2 * 2 ^ (m - 2) * hballCard (n1P m) R1 := by ac_rfl
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ m * hballCard (n1P m) R1 := by rw [← hpow]
      _ ≤ card (sumset (setA (n1P m) m R1)) := hcyl
  · -- (2) card (sumset A) <= (8 * 2^m) * card A
    have hB1_le_A : hballCard (n1P m) R1 ≤ card (setA (n1P m) m R1) := by
      rw [← card_B1 (n1P m) m R1]
      exact card_mono (fun v hv => by unfold setA; simp [hv])
    have hsum := card_sumset_A_le (n1P m) m R1
    have hpert := perturbation_bound_m m R1 hm hR1_gt
    have hhalo := halo_small_m m hm
    have hm6 := m_le_m6 m hm
    have hN_ge : m + 2 ≤ n1P m := by unfold n1P NP; omega
    have h1 : 2 ^ (n1P m) ≤ 4 * 2 ^ m * hballCard (n1P m) R1 := by
      have heq : 2 ^ (n1P m) = 4 * 2 ^ m * 2 ^ (n1P m - m - 2) := by
        have hsum_e : n1P m = 2 + m + (n1P m - m - 2) := by omega
        calc 2 ^ (n1P m) = 2 ^ (2 + m + (n1P m - m - 2)) := by rw [← hsum_e]
          _ = 2 ^ 2 * 2 ^ m * 2 ^ (n1P m - m - 2) := by rw [Nat.pow_add, Nat.pow_add]
          _ = 4 * 2 ^ m * 2 ^ (n1P m - m - 2) := rfl
      rw [heq]
      exact Nat.mul_le_mul_left _ hB1_lb
    have h2 : 2 ^ m * hballCard (n1P m) (R1 + m) ≤ 3 * 2 ^ m * hballCard (n1P m) R1 := by
      calc 2 ^ m * hballCard (n1P m) (R1 + m)
          ≤ 2 ^ m * (3 * hballCard (n1P m) R1) := Nat.mul_le_mul_left _ hpert
        _ = 3 * 2 ^ m * hballCard (n1P m) R1 := by ac_rfl
    have h3 : hballCard (n1P m + m) (2 * m) ≤ 2 ^ m * hballCard (n1P m) R1 := by
      have hle1 : hballCard (n1P m + m) (2 * m) ≤ hballCard (n1P m) R1 := Nat.le_trans hhalo hB1_lb
      exact Nat.le_trans hle1 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    calc card (sumset (setA (n1P m) m R1))
        ≤ 2 ^ (n1P m) + 2 ^ m * hballCard (n1P m) (R1 + m) + hballCard (n1P m + m) (2 * m) := hsum
      _ ≤ 4 * 2 ^ m * hballCard (n1P m) R1 + 3 * 2 ^ m * hballCard (n1P m) R1 +
            2 ^ m * hballCard (n1P m) R1 := by omega
      _ = (8 * 2 ^ m) * hballCard (n1P m) R1 := by
          have : 4 * 2 ^ m + 3 * 2 ^ m + 2 ^ m = 8 * 2 ^ m := by omega
          calc 4 * 2 ^ m * hballCard (n1P m) R1 + 3 * 2 ^ m * hballCard (n1P m) R1 +
                2 ^ m * hballCard (n1P m) R1
              = (4 * 2 ^ m + 3 * 2 ^ m + 2 ^ m) * hballCard (n1P m) R1 := by
                  rw [Nat.add_mul, Nat.add_mul]
            _ = (8 * 2 ^ m) * hballCard (n1P m) R1 := by rw [this]
      _ ≤ (8 * 2 ^ m) * card (setA (n1P m) m R1) := Nat.mul_le_mul_left _ hB1_le_A
  · -- (3) Covering lower bound for EVERY subspace H with card H <= card A
    intro H hH_le T hcov
    rcases exists_complement_mask H with ⟨mask, hmask_pow, hvan⟩
    have hA_ub : card (setA (n1P m) m R1) ≤ 2 ^ (n1P m - m + 1) := by
      have hu := card_union_le (setB1 (n1P m) m R1) (setB2 (n1P m) m)
      rw [card_B1, card_B2] at hu
      have hB2_le : hballCard (n1P m + m) m ≤ hballCard (n1P m) R1 := by
        have hm2m : hballCard (n1P m + m) m ≤ hballCard (n1P m + m) (2 * m) :=
          hballCard_mono (by omega)
        exact Nat.le_trans hm2m (Nat.le_trans (halo_small_m m hm) hB1_lb)
      have hpow : 2 ^ (n1P m - m + 1) = 2 * 2 ^ (n1P m - m) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcardEq : card (setA (n1P m) m R1) =
                     card (fun v => setB1 (n1P m) m R1 v || setB2 (n1P m) m v) := rfl
      omega
    have hdim_le : weight mask ≤ n1P m - m + 1 := by
      apply Nat.le_of_not_lt
      intro hlt
      have hpow_lt : 2 ^ (n1P m - m + 1) < 2 ^ (weight mask) :=
        Nat.pow_lt_pow_right (by omega) hlt
      omega
    have hm6 := m_le_m6 m hm
    have hfree_ge : 2 * m - 1 ≤ (n1P m + m) - weight mask := by
      have : m ≤ n1P m := by unfold n1P NP; omega
      omega
    have hcov_lb := covering_lower_bound (setA (n1P m) m R1) H mask hvan T hcov
    have hB2_sub : card (fun x => decide (weight x ≤ m) && vanishesOn mask x) ≤
                   card (fun x => setA (n1P m) m R1 x && vanishesOn mask x) := by
      apply card_mono
      intro x hx
      rcases (Bool.and_eq_true _ _).mp hx with ⟨hw, hv⟩
      have hAx : setA (n1P m) m R1 x = true := by unfold setA setB2; simp [hw]
      simp [hAx, hv]
    rw [card_hball_vanishes] at hB2_sub
    have hhalf := half_ball_lb m (by omega)
    have hT_lb : 2 ^ (2 * m - 2) ≤ T.length :=
      Nat.le_trans hhalf (Nat.le_trans (hballCard_mono_n m hfree_ge) (Nat.le_trans hB2_sub hcov_lb))
    refine ⟨hT_lb, ?_⟩
    have hsq : (8 * 2 ^ m) ^ 2 = 256 * 2 ^ (2 * m - 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have heq : m * 2 = (2 * m - 2) + 2 := by omega
      rw [heq, Nat.pow_add]
      have h8 : 8 ^ 2 = 64 := rfl
      have h2 : 2 ^ 2 = 4 := rfl
      rw [h8, h2]
      omega
    rw [hsq]
    exact Nat.mul_le_mul_left 256 hT_lb

#print axioms c18_quadratic_lower_bound

end PFRC18
