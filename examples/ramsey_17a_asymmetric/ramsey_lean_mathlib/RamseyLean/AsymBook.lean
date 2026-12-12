import RamseyLean.BookInduction

/-!
# Asymmetric Higher-Moment Book Induction (`|X| |Y|^θ` for all `θ > 0`)

This module generalizes paper Theorem `t:bookmain` of `[GNNW2024]` (`arXiv:2407.19026v2`)
from the symmetric moment potential `(d(X,Y) - q)^r |X| |Y|` to the asymmetric
higher-moment potential
`(d(X,Y) - q)^r |X| |Y|^θ` for every real exponent `θ > 0`.

Key structural features:
- Degree regularization on `X` preserves `Y`, hence multiplies `bookMoment` by
  the nonnegative scalar `(|Y|)^(θ - 1)` and transfers directly for all `θ ∈ ℝ`.
- The local red/blue dichotomy invokes `BookInduction.bookLocalDichotomy` verbatim
  with effective parameters `x_eff = (x₀ + η)^θ` and `p_eff = (p - ε)^θ`, requiring
  zero duplication of the capped power-profile calculus.
- The big-blue book step (`l:BBook`) preserves `Y`, so `|Y|^θ` factors straight out.
- The resulting theorem `Candidate.isGood_of_density_asym_card_product` holds
  uniformly for all `θ > 0` (`θ < 1`, `θ = 1`, and `θ > 1`) under the strict
  condition `x₀ ^ θ < p ^ (θ / (1 - μ₀)) * (1 - μ₀)`.
-/

set_option autoImplicit false

namespace RamseyLean

open Filter Set Topology
open scoped Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {X Y : Finset V}

/-! ## Asymmetric moment potential and target -/

/-- The asymmetric moment potential `(d(X,Y) - q)^r |X| |Y|^θ`. -/
noncomputable def asymBookMoment (θ q : ℝ) (r : ℕ)
    {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) : ℝ :=
  (redDensity H A B - q) ^ r * (#A : ℝ) * (#B : ℝ) ^ θ

/-- The target lower bound `x^(-θ k) y^(-θ ℓ) μ^(-t)` for the asymmetric induction. -/
noncomputable def asymBookTarget (θ x y μ : ℝ) (ℓ k t : ℕ) : ℝ :=
  ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ t

private theorem rpow_pos_nat_inv {a θ : ℝ} (ha : 0 < a) (n : ℕ) :
    ((a⁻¹) ^ n) ^ θ = ((a ^ θ)⁻¹) ^ n := by
  have hainv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  calc
    ((a⁻¹) ^ n) ^ θ = ((a⁻¹) ^ (n : ℝ)) ^ θ := by rw [Real.rpow_natCast]
    _ = (a⁻¹) ^ ((n : ℝ) * θ) := (Real.rpow_mul hainv (n : ℝ) θ).symm
    _ = (a⁻¹) ^ (θ * (n : ℝ)) := by rw [mul_comm]
    _ = ((a⁻¹) ^ θ) ^ (n : ℝ) := Real.rpow_mul hainv θ (n : ℝ)
    _ = ((a⁻¹) ^ θ) ^ n := Real.rpow_natCast _ n
    _ = ((a ^ θ)⁻¹) ^ n := by rw [Real.inv_rpow ha.le θ]

private theorem asymBookMoment_eq_bookMoment_mul
    {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {θ q : ℝ} {r : ℕ} {A B : Finset W} (hB : B.Nonempty) :
    asymBookMoment θ q r H A B =
      bookMoment q r H A B * (#B : ℝ) ^ (θ - 1) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hB.card_pos
  unfold asymBookMoment bookMoment
  calc
    (redDensity H A B - q) ^ r * (#A : ℝ) * (#B : ℝ) ^ θ =
        (redDensity H A B - q) ^ r * (#A : ℝ) *
          ((#B : ℝ) ^ (1 : ℝ) * (#B : ℝ) ^ (θ - 1)) := by
      rw [← Real.rpow_add hBpos]
      congr 2
      ring
    _ = (redDensity H A B - q) ^ r * (#A : ℝ) * (#B : ℝ) *
          (#B : ℝ) ^ (θ - 1) := by
      rw [Real.rpow_one]
      ring

/-- Degree regularization preserves the asymmetric moment potential for every `θ : ℝ`,
since the right side `B` is held fixed. -/
theorem exists_redDegreeRegularized_asym
    {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {θ q : ℝ} {r : ℕ} {A B : Finset W}
    (h : Candidate H A B) (hd : q ≤ redDensity H A B) (hr : 0 < r) :
    ∃ A' : Finset W,
      Candidate H A' B ∧ A' ⊆ A ∧
      (∀ ⦃C : Finset W⦄, C.Nonempty → C ⊆ A' →
        q ≤ redDensity H C B) ∧
      asymBookMoment θ q r H A B ≤ asymBookMoment θ q r H A' B := by
  rcases exists_redDegreeRegularized h hd hr with ⟨A', hC', hsub, hhered, hmom⟩
  refine ⟨A', hC', hsub, hhered, ?_⟩
  rw [asymBookMoment_eq_bookMoment_mul h.right_nonempty,
    asymBookMoment_eq_bookMoment_mul hC'.right_nonempty]
  exact mul_le_mul_of_nonneg_right hmom (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ## Abstract strong-induction engine for the asymmetric potential -/

section AsymBookInductionCore

/-- Inductive invariant for the asymmetric book induction. -/
def AsymBookAdmissible (θ : ℝ) (q : ℕ → ℝ) (x y μ : ℝ) (r ℓ k t : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Prop :=
  Candidate G X Y ∧
    q (k + t) ≤ redDensity G X Y ∧
    asymBookTarget θ x y μ ℓ k t ≤ asymBookMoment θ (q (k + t)) r G X Y

/-- One recursive step for the asymmetric book induction. -/
def HasAsymBookStep (θ : ℝ) (q : ℕ → ℝ) (x y μ : ℝ) (r ℓ k t : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Prop :=
  Candidate.IsGood G X Y k ℓ t ∨
    ∃ k' t' : ℕ, ∃ X' Y' : Finset V,
      0 < k' ∧ 0 < t' ∧ k' + t' < k + t ∧
      AsymBookAdmissible θ q x y μ r ℓ k' t' G X' Y' ∧
      (Candidate.IsGood G X' Y' k' ℓ t' →
        Candidate.IsGood G X Y k ℓ t)

/-- Kernel-level strong-induction engine for the asymmetric invariant. -/
theorem asymBookStrongInductionCore
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ : ℕ}
    (hstep : ∀ {k t : ℕ} {X Y : Finset V},
      2 ≤ k → 2 ≤ t → AsymBookAdmissible θ q x y μ r ℓ k t G X Y →
        HasAsymBookStep θ q x y μ r ℓ k t G X Y) :
    ∀ {k t : ℕ} {X Y : Finset V},
      0 < k → 0 < t → AsymBookAdmissible θ q x y μ r ℓ k t G X Y →
        Candidate.IsGood G X Y k ℓ t := by
  intro k t X Y hk ht hadm
  induction hsum : k + t using Nat.strong_induction_on generalizing k t X Y with
  | h n ih =>
      rcases hadm with ⟨hC, hd, hm⟩
      by_cases hk1 : k = 1
      · subst k
        exact hC.isGood_one_red ℓ t
      by_cases ht1 : t = 1
      · subst t
        exact hC.isGood_one_blue_left k ℓ
      have hk2 : 2 ≤ k := by omega
      have ht2 : 2 ≤ t := by omega
      have hadm' : AsymBookAdmissible θ q x y μ r ℓ k t G X Y := ⟨hC, hd, hm⟩
      rcases hstep hk2 ht2 hadm' with
        hgood | ⟨k', t', X', Y', hk', ht', hlt, hchild, hlift⟩
      · exact hgood
      · apply hlift
        exact ih (k' + t') (by omega) (k := k') (t := t')
          (X := X') (Y := Y') hk' ht' hchild rfl

theorem hasAsymBookStep_of_redChild
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t : ℕ}
    {X Y X' Y' : Finset V} {v : V}
    (hk : 2 ≤ k) (ht : 0 < t)
    (hchild : AsymBookAdmissible θ q x y μ r ℓ (k - 1) t G X' Y')
    (hneighbor : X' ∪ Y' ⊆ G.neighborFinset v)
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) (hv : v ∈ X) :
    HasAsymBookStep θ q x y μ r ℓ k t G X Y := by
  right
  refine ⟨k - 1, t, X', Y', by omega, ht, by omega, hchild, ?_⟩
  intro hgood
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
    Candidate.IsGood.of_red_extension hgood hneighbor hX hY hv

theorem hasAsymBookStep_of_blueChild
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t : ℕ}
    {X Y X' Y' : Finset V} {v : V}
    (hk : 0 < k) (ht : 2 ≤ t)
    (hchild : AsymBookAdmissible θ q x y μ r ℓ k (t - 1) G X' Y')
    (hneighbor : X' ⊆ Gᶜ.neighborFinset v)
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) (hv : v ∈ X) :
    HasAsymBookStep θ q x y μ r ℓ k t G X Y := by
  right
  refine ⟨k, t - 1, X', Y', hk, by omega, by omega, hchild, ?_⟩
  intro hgood
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using
    Candidate.IsGood.of_blue_extension_left hgood hneighbor hX hY hv

theorem hasAsymBookStep_of_blueBookChild
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t b : ℕ}
    {X Y S T : Finset V}
    (hk : 0 < k) (hb : 0 < b) (hbt : b < t)
    (hbook : BlueBook G S T) (hST : S ∪ T ⊆ X) (hS : #S = b)
    (hchild : AsymBookAdmissible θ q x y μ r ℓ k (t - b) G T Y) :
    HasAsymBookStep θ q x y μ r ℓ k t G X Y := by
  right
  refine ⟨k, t - b, T, Y, hk, by omega, by omega, hchild, ?_⟩
  intro hgood
  exact Candidate.IsGood.of_blueBook_extension hbook hgood hST hS hbt.le

theorem HasAsymBookStep.mono_left
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t : ℕ}
    {X₀ X Y : Finset V} (hsub : X₀ ⊆ X)
    (hstep : HasAsymBookStep θ q x y μ r ℓ k t G X₀ Y) :
    HasAsymBookStep θ q x y μ r ℓ k t G X Y := by
  rcases hstep with hgood | ⟨k', t', X', Y', hk', ht', hlt, hchild, hlift⟩
  · exact Or.inl (hgood.mono hsub Finset.Subset.rfl)
  · right
    refine ⟨k', t', X', Y', hk', ht', hlt, hchild, ?_⟩
    intro hgood
    exact (hlift hgood).mono hsub Finset.Subset.rfl

theorem asymBookTarget_red_pred {θ x y μ : ℝ} (hx : 0 < x)
    {ℓ k t : ℕ} (hk : 0 < k) :
    asymBookTarget θ x y μ ℓ (k - 1) t =
      x ^ θ * asymBookTarget θ x y μ ℓ k t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hxθ : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hx θ).ne'
  simp only [Nat.add_one_sub_one, asymBookTarget, pow_succ]
  field_simp [hxθ]

theorem asymBookTarget_blue_pred {θ x y μ : ℝ} (hμ : μ ≠ 0)
    {ℓ k t : ℕ} (ht : 0 < t) :
    asymBookTarget θ x y μ ℓ k (t - 1) =
      μ * asymBookTarget θ x y μ ℓ k t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  simp only [Nat.add_one_sub_one, asymBookTarget, pow_succ]
  field_simp [hμ]

omit [DecidableEq V] in
/-- Asymmetric one-vertex moment transport: the right-side shrinkage `ρ |Y| ≤ |Y'|`
contributes `ρ ^ θ |Y| ^ θ ≤ |Y'| ^ θ` for every `θ > 0`. -/
theorem asymBookMoment_child_ge
    {θ qParent qChild z ρ : ℝ} {r : ℕ}
    {X Y Xc Y' : Finset V}
    (hθ : 0 < θ) (hz : 0 ≤ z) (hρ : 0 < ρ)
    (hparent : 0 ≤ redDensity G X Y - qParent)
    (hselected : redDensity G X Y - qParent ≤
      redDensity G X Y' - qChild)
    (hchild : 0 ≤ redDensity G Xc Y' - qChild)
    (hside :
      z * (redDensity G X Y' - qChild) ^ r * (#X : ℝ) ≤
        ρ ^ θ * (redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ))
    (hright : ρ * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    z * asymBookMoment θ qParent r G X Y ≤
      asymBookMoment θ qChild r G Xc Y' := by
  have hpow :
      (redDensity G X Y - qParent) ^ r ≤
        (redDensity G X Y' - qChild) ^ r :=
    pow_le_pow_left₀ hparent hselected r
  have hfirst :
      z * (redDensity G X Y - qParent) ^ r * (#X : ℝ) ≤
        z * (redDensity G X Y' - qChild) ^ r * (#X : ℝ) := by
    gcongr
  have hside' :
      z * (redDensity G X Y - qParent) ^ r * (#X : ℝ) ≤
        ρ ^ θ * (redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ) :=
    hfirst.trans hside
  have hrightPow : ρ ^ θ * (#Y : ℝ) ^ θ ≤ (#Y' : ℝ) ^ θ := by
    rw [← Real.mul_rpow hρ.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg hρ.le (Nat.cast_nonneg _)) hright hθ.le
  rw [asymBookMoment, asymBookMoment]
  calc
    z * ((redDensity G X Y - qParent) ^ r * (#X : ℝ) * (#Y : ℝ) ^ θ) =
        (z * (redDensity G X Y - qParent) ^ r * (#X : ℝ)) * (#Y : ℝ) ^ θ := by ring
    _ ≤ (ρ ^ θ * (redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ)) * (#Y : ℝ) ^ θ := by
      exact mul_le_mul_of_nonneg_right hside' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ((redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ)) *
          (ρ ^ θ * (#Y : ℝ) ^ θ) := by ring
    _ ≤ ((redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ)) * (#Y' : ℝ) ^ θ := by
      exact mul_le_mul_of_nonneg_left hrightPow
        (mul_nonneg (pow_nonneg hchild r) (Nat.cast_nonneg _))
    _ = (redDensity G Xc Y' - qChild) ^ r * (#Xc : ℝ) * (#Y' : ℝ) ^ θ := by ring

omit [DecidableEq V] in
theorem asymBookAdmissible_redChild
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t : ℕ}
    {X Y Xr Y' : Finset V}
    (hx : 0 < x) (hk : 0 < k)
    (hC : Candidate G Xr Y')
    (hd : q ((k - 1) + t) ≤ redDensity G Xr Y')
    (hparent : asymBookTarget θ x y μ ℓ k t ≤
      asymBookMoment θ (q (k + t)) r G X Y)
    (hgain : x ^ θ * asymBookMoment θ (q (k + t)) r G X Y ≤
      asymBookMoment θ (q ((k - 1) + t)) r G Xr Y') :
    AsymBookAdmissible θ q x y μ r ℓ (k - 1) t G Xr Y' := by
  refine ⟨hC, hd, ?_⟩
  rw [asymBookTarget_red_pred hx hk]
  exact (mul_le_mul_of_nonneg_left hparent (Real.rpow_pos_of_pos hx θ).le).trans hgain

omit [DecidableEq V] in
theorem asymBookAdmissible_blueChild
    {θ : ℝ} {q : ℕ → ℝ} {x y μ : ℝ} {r ℓ k t : ℕ}
    {X Y Xb Y' : Finset V}
    (hμ : 0 < μ) (ht : 0 < t)
    (hC : Candidate G Xb Y')
    (hd : q (k + (t - 1)) ≤ redDensity G Xb Y')
    (hparent : asymBookTarget θ x y μ ℓ k t ≤
      asymBookMoment θ (q (k + t)) r G X Y)
    (hgain : μ * asymBookMoment θ (q (k + t)) r G X Y ≤
      asymBookMoment θ (q (k + (t - 1))) r G Xb Y') :
    AsymBookAdmissible θ q x y μ r ℓ k (t - 1) G Xb Y' := by
  refine ⟨hC, hd, ?_⟩
  rw [asymBookTarget_blue_pred hμ.ne' ht]
  exact (mul_le_mul_of_nonneg_left hparent hμ.le).trans hgain

/-! ### Pure numerical interface for the asymmetric induction step -/

/-- Numerical choices for the asymmetric book induction. -/
structure AsymBookInductionData where
  θ : ℝ
  p : ℝ
  x : ℝ
  y : ℝ
  μ : ℝ
  densityFloor : ℝ
  highBlueRate : ℝ
  exponent : ℕ
  rightTarget : ℕ
  q : ℕ → ℝ
  averagingLoss : ℕ → ℝ
  localGap : ℕ → ℝ
  blueBookGap : ℕ → ℝ
  spineSize : ℕ → ℕ
  pageCliqueSize : ℕ → ℕ
  minLeftSize : ℕ → ℕ
  rightRamseyScale : ℕ → ℝ

/-- Pure numerical obligations for a finite asymmetric book induction step. -/
structure AsymBookInductionBounds (s : AsymBookInductionData) : Prop where
  θ_pos : 0 < s.θ
  exponent_pos : 0 < s.exponent
  x_pos : 0 < s.x
  y_pos : 0 < s.y
  μ_pos : 0 < s.μ
  densityFloor_pos : 0 < s.densityFloor
  highBlueRate_pos : 0 < s.highBlueRate
  highBlueRate_lt_one : s.highBlueRate < 1
  q_floor : ∀ n, 2 ≤ n → s.densityFloor ≤ s.q n
  q_le_one : ∀ n, 2 ≤ n → s.q n ≤ 1
  averagingLoss_nonneg : ∀ n, 0 ≤ s.averagingLoss n
  averagingLoss_lt_floor : ∀ n, 4 ≤ n →
    s.averagingLoss n < s.densityFloor
  localGap_pos : ∀ n, 4 ≤ n → 0 < s.localGap n
  blueBookGap_nonneg : ∀ n, 4 ≤ n → 0 ≤ s.blueBookGap n
  local_density_gain : ∀ n, 4 ≤ n →
    s.averagingLoss n + s.localGap n ≤ s.q n - s.q (n - 1)
  spine_pos : ∀ n, 4 ≤ n → 0 < s.spineSize n
  pageClique_pos : ∀ n, 4 ≤ n → 0 < s.pageCliqueSize n
  blueBook_scale : ∀ n, 4 ≤ n →
    10 * (s.spineSize n : ℝ) ^ 2 ≤
      s.highBlueRate * (s.pageCliqueSize n : ℝ)
  minLeft_blueBook : ∀ n, 4 ≤ n →
    5 * (s.pageCliqueSize n) ^ 2 ≤ s.minLeftSize n
  right_ramsey : ∀ k, 0 < k →
    (ramseyNumber k s.rightTarget : ℝ) ≤ s.rightRamseyScale k
  left_large : ∀ {n k t : ℕ} {NX NY d : ℝ},
    n = k + t → 2 ≤ k → 2 ≤ t →
    0 < NX → 0 < NY →
    s.q n ≤ d → d ≤ 1 →
    asymBookTarget s.θ s.x s.y s.μ s.rightTarget k t ≤
      (d - s.q n) ^ s.exponent * NX * NY ^ s.θ →
    NY < s.rightRamseyScale k →
    (s.minLeftSize n : ℝ) ≤ NX
  small_high_blue : ∀ {n k t : ℕ},
    n = k + t → 2 ≤ k → 2 ≤ t →
    (ramseyNumber k (s.pageCliqueSize n) : ℝ) ≤
      s.averagingLoss n * s.densityFloor * (s.minLeftSize n : ℝ)
  blueBook_q_gain : ∀ n, 4 ≤ n → s.spineSize n < n →
    s.blueBookGap n ≤ s.q n - s.q (n - s.spineSize n)
  blueBook_moment_gain : ∀ {n k t : ℕ},
    n = k + t → 2 ≤ k → 2 ≤ t → s.spineSize n < t →
    asymBookTarget s.θ s.x s.y s.μ s.rightTarget k (t - s.spineSize n) ≤
      (s.blueBookGap n) ^ s.exponent *
        (s.highBlueRate ^ s.spineSize n / 2) *
          asymBookTarget s.θ s.x s.y s.μ s.rightTarget k t
  local_dichotomy : ∀ {n : ℕ} {NX NR NB α αR αB : ℝ},
    4 ≤ n →
    (s.minLeftSize n : ℝ) ≤ NX →
    s.localGap n ≤ α →
    0 ≤ NR → 0 ≤ NB → NR + NB ≤ NX →
    NB ≤ s.highBlueRate * NX →
    α * NX ≤ αR * NR + αB * NB + 1 →
    (0 ≤ αR ∧
      s.x ^ s.θ * α ^ s.exponent * NX ≤
        s.densityFloor ^ s.θ * αR ^ s.exponent * NR) ∨
    (0 ≤ αB ∧
      s.μ * α ^ s.exponent * NX ≤
        s.densityFloor ^ s.θ * αB ^ s.exponent * NB)

theorem hasAsymBookStep_of_largeRight
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V} (hk : 0 < k)
    (hY : s.rightRamseyScale k ≤ (#Y : ℝ)) :
    HasAsymBookStep s.θ s.q s.x s.y s.μ s.exponent s.rightTarget k t G X Y := by
  left
  apply Candidate.IsGood.of_ramseyNumber_le_card_right
  exact_mod_cast (hs.right_ramsey k hk).trans hY

omit [DecidableEq V] in
theorem asymMinLeftSize_le_card_of_rightSmall
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y)
    (hY : (#Y : ℝ) < s.rightRamseyScale k) :
    s.minLeftSize (k + t) ≤ #X := by
  have hXpos : (0 : ℝ) < (#X : ℝ) := by
    exact_mod_cast hadm.1.left_card_pos
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by
    exact_mod_cast hadm.1.right_card_pos
  have hreal : (s.minLeftSize (k + t) : ℝ) ≤ (#X : ℝ) :=
    hs.left_large rfl hk ht hXpos hYpos
      hadm.2.1 (redDensity_le_one (G := G) X Y)
      (by simpa [asymBookMoment] using hadm.2.2) hY
  exact_mod_cast hreal

theorem exists_regularizedAsymBookAdmissible
    {s : AsymBookInductionData} {k t : ℕ} {X Y : Finset V}
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y)
    (hr : 0 < s.exponent) :
    ∃ X₀ : Finset V,
      X₀ ⊆ X ∧
      (∀ {C : Finset V}, C.Nonempty → C ⊆ X₀ →
        s.q (k + t) ≤ redDensity G C Y) ∧
      AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
        s.rightTarget k t G X₀ Y := by
  rcases exists_redDegreeRegularized_asym (θ := s.θ) hadm.1 hadm.2.1 hr with
    ⟨X₀, hC, hsub, hhereditary, hmoment⟩
  refine ⟨X₀, hsub, ?_, hC, ?_, ?_⟩
  · intro C hCnonempty hCX₀
    exact hhereditary hCnonempty hCX₀
  · exact hhereditary hC.left_nonempty Finset.Subset.rfl
  · exact hadm.2.2.trans hmoment

theorem hasAsymBookStep_of_manyHighBlue
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V}
    (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y)
    (hhereditary : ∀ {C : Finset V}, C.Nonempty → C ⊆ X →
      s.q (k + t) ≤ redDensity G C Y)
    (hlarge : s.minLeftSize (k + t) ≤ #X)
    (hmany : ramseyNumber k (s.pageCliqueSize (k + t)) ≤
      #(highBlueVertices G X s.highBlueRate)) :
    HasAsymBookStep s.θ s.q s.x s.y s.μ s.exponent s.rightTarget k t G X Y := by
  classical
  let n := k + t
  let b := s.spineSize n
  let m := s.pageCliqueSize n
  have hn : 4 ≤ n := by omega
  have hb : 0 < b := hs.spine_pos n hn
  have hm : 0 < m := hs.pageClique_pos n hn
  have hXcard : 5 * m ^ 2 ≤ #X :=
    (hs.minLeft_blueBook n hn).trans hlarge
  rcases exists_redClique_or_blueBook
      hs.highBlueRate_pos hs.highBlueRate_lt_one hb (by omega) hm
      (hs.blueBook_scale n hn) hXcard hmany with
    hred | ⟨S, T, hbook, hST, hS, hTsize⟩
  · left
    exact Candidate.IsGood.of_red
      (hasRedClique_mono Finset.subset_union_left hred)
  · by_cases htb : t ≤ b
    · left
      apply Candidate.IsGood.of_blue_left
      apply hasBlueClique_mono (Finset.subset_union_left.trans hST)
      apply hbook.hasBlueClique_spine_of_le
      simpa [hS] using htb
    · have hbt : b < t := Nat.lt_of_not_ge htb
      have hTsub : T ⊆ X := Finset.subset_union_right.trans hST
      have hXpos : (0 : ℝ) < (#X : ℝ) := by
        exact_mod_cast hadm.1.left_card_pos
      have hratepow : 0 < s.highBlueRate ^ b :=
        pow_pos hs.highBlueRate_pos b
      have hTposReal : (0 : ℝ) < (#T : ℝ) := by
        apply lt_of_lt_of_le _ hTsize
        positivity
      have hT : T.Nonempty := by
        rw [← Finset.card_pos]
        exact_mod_cast hTposReal
      have hTC : Candidate G T Y :=
        hadm.1.subcandidate hTsub Finset.Subset.rfl hT hadm.1.right_nonempty
      have hgap0 : 0 ≤ s.blueBookGap n := hs.blueBookGap_nonneg n hn
      have hqgain :
          s.blueBookGap n ≤ s.q n - s.q (n - b) :=
        hs.blueBook_q_gain n hn (by omega)
      have hqmono : s.q (n - b) ≤ s.q n := by linarith
      have hTYdensity : s.q (n - b) ≤ redDensity G T Y :=
        hqmono.trans (hhereditary hT hTsub)
      have hparentBase : 0 ≤ redDensity G X Y - s.q n :=
        sub_nonneg.mpr hadm.2.1
      have hqn0 : 0 ≤ s.q n :=
        hs.densityFloor_pos.le.trans (hs.q_floor n (by omega))
      have hparentBase_le : redDensity G X Y - s.q n ≤ 1 := by
        linarith [redDensity_le_one (G := G) X Y]
      have hparentPow_le : (redDensity G X Y - s.q n) ^ s.exponent ≤ 1 := by
        simpa using pow_le_pow_left₀ hparentBase hparentBase_le s.exponent
      have hYθ0 : 0 ≤ (#Y : ℝ) ^ s.θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hparentMoment_le :
          asymBookMoment s.θ (s.q n) s.exponent G X Y ≤
            (#X : ℝ) * (#Y : ℝ) ^ s.θ := by
        rw [asymBookMoment]
        calc
          (redDensity G X Y - s.q n) ^ s.exponent * (#X : ℝ) * (#Y : ℝ) ^ s.θ ≤
              1 * (#X : ℝ) * (#Y : ℝ) ^ s.θ := by gcongr
          _ = (#X : ℝ) * (#Y : ℝ) ^ s.θ := by ring
      have htarget_parent :
          asymBookTarget s.θ s.x s.y s.μ s.rightTarget k t ≤
            (#X : ℝ) * (#Y : ℝ) ^ s.θ :=
        hadm.2.2.trans hparentMoment_le
      have hchildBase :
          s.blueBookGap n ≤ redDensity G T Y - s.q (n - b) := by
        linarith [hhereditary hT hTsub]
      have hpowGain :
          (s.blueBookGap n) ^ s.exponent ≤
            (redDensity G T Y - s.q (n - b)) ^ s.exponent :=
        pow_le_pow_left₀ hgap0 hchildBase s.exponent
      have htarget_child :
          asymBookTarget s.θ s.x s.y s.μ s.rightTarget k (t - b) ≤
            asymBookMoment s.θ (s.q (k + (t - b))) s.exponent G T Y := by
        have hnchild : k + (t - b) = n - b := by omega
        rw [hnchild]
        calc
          asymBookTarget s.θ s.x s.y s.μ s.rightTarget k (t - b) ≤
              (s.blueBookGap n) ^ s.exponent *
                (s.highBlueRate ^ b / 2) *
                  asymBookTarget s.θ s.x s.y s.μ s.rightTarget k t :=
            hs.blueBook_moment_gain (n := n) (k := k) (t := t) rfl hk ht hbt
          _ ≤ (s.blueBookGap n) ^ s.exponent *
                (s.highBlueRate ^ b / 2) * ((#X : ℝ) * (#Y : ℝ) ^ s.θ) := by
            gcongr
          _ = (s.blueBookGap n) ^ s.exponent *
                ((s.highBlueRate ^ b / 2) * (#X : ℝ)) * (#Y : ℝ) ^ s.θ := by ring
          _ ≤ (s.blueBookGap n) ^ s.exponent * (#T : ℝ) * (#Y : ℝ) ^ s.θ := by
            gcongr
          _ ≤ (redDensity G T Y - s.q (n - b)) ^ s.exponent *
                (#T : ℝ) * (#Y : ℝ) ^ s.θ := by
            gcongr
          _ = asymBookMoment s.θ (s.q (n - b)) s.exponent G T Y := by
            rw [asymBookMoment]
      have hchild :
          AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent s.rightTarget
            k (t - b) G T Y := by
        refine ⟨hTC, ?_, htarget_child⟩
        rw [show k + (t - b) = n - b by omega]
        exact hTYdensity
      exact hasAsymBookStep_of_blueBookChild (by omega) hb hbt hbook hST hS hchild

theorem hasAsymBookStep_of_selectedVertex
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y)
    (hhereditary : ∀ {C : Finset V}, C.Nonempty → C ⊆ X →
      s.q (k + t) ≤ redDensity G C Y)
    (hlarge : s.minLeftSize (k + t) ≤ #X)
    {v : V} (hv : v ∈ X)
    (hlowBlue : (#(Gᶜ.neighborFinset v ∩ X) : ℝ) ≤
      s.highBlueRate * (#X : ℝ))
    (hselected : redDensity G X Y - s.averagingLoss (k + t) ≤
      redDensity G X (G.neighborFinset v ∩ Y)) :
    HasAsymBookStep s.θ s.q s.x s.y s.μ s.exponent s.rightTarget k t G X Y := by
  classical
  let n := k + t
  let qParent := s.q n
  let qChild := s.q (n - 1)
  let Y' := G.neighborFinset v ∩ Y
  let Xr := G.neighborFinset v ∩ X
  let Xb := Gᶜ.neighborFinset v ∩ X
  let α := redDensity G X Y' - qChild
  let αR := redDensity G Xr Y' - qChild
  let αB := redDensity G Xb Y' - qChild
  have hn : 4 ≤ n := by omega
  have hnchild : 2 ≤ n - 1 := by omega
  have hqParentFloor : s.densityFloor ≤ qParent := hs.q_floor n (by omega)
  have hqChildFloor : s.densityFloor ≤ qChild := hs.q_floor (n - 1) hnchild
  have hqChild0 : 0 ≤ qChild := hs.densityFloor_pos.le.trans hqChildFloor
  have hparentBase : 0 ≤ redDensity G X Y - qParent := sub_nonneg.mpr hadm.2.1
  have hlocalGain := hs.local_density_gain n hn
  have hlocalGap0 : 0 ≤ s.localGap n := (hs.localGap_pos n hn).le
  have hselected' :
      redDensity G X Y - s.averagingLoss n ≤ redDensity G X Y' := by
    simpa [n, Y'] using hselected
  have hselectedBase : redDensity G X Y - qParent ≤ α := by
    dsimp [α, qParent, qChild]
    linarith
  have hαgap : s.localGap n ≤ α := by
    dsimp [α, qParent, qChild]
    have hdensity : s.q n ≤ redDensity G X Y := by simpa [n] using hadm.2.1
    linarith
  have hrightQ : qParent * (#Y : ℝ) ≤ (#Y' : ℝ) := by
    dsimp [qParent, Y', n]
    exact card_redNeighborhood_ge_of_hereditary hhereditary hv
  have hright : s.densityFloor * (#Y : ℝ) ≤ (#Y' : ℝ) := by
    calc
      s.densityFloor * (#Y : ℝ) ≤ qParent * (#Y : ℝ) := by gcongr
      _ ≤ (#Y' : ℝ) := hrightQ
  have hcards : (#Xr : ℝ) + (#Xb : ℝ) ≤ (#X : ℝ) := by
    exact_mod_cast card_red_blue_neighbors_le (G := G) (X := X) (v := v)
  have hsplit :
      α * (#X : ℝ) ≤ αR * (#Xr : ℝ) + αB * (#Xb : ℝ) + 1 := by
    dsimp [α, αR, αB, Xr, Xb, Y', qChild]
    exact density_split_red_blue hqChild0 hv Finset.inter_subset_left
  have hlargeReal : (s.minLeftSize n : ℝ) ≤ (#X : ℝ) := by
    exact_mod_cast hlarge
  rcases hs.local_dichotomy hn hlargeReal hαgap
      (by positivity : (0 : ℝ) ≤ #Xr) (by positivity : (0 : ℝ) ≤ #Xb)
      hcards (by simpa [Xb, n] using hlowBlue) hsplit with
    ⟨hαR, hredSide⟩ | ⟨hαB, hblueSide⟩
  · have hdR : qChild ≤ redDensity G Xr Y' := sub_nonneg.mp hαR
    have hdRpos : 0 < redDensity G Xr Y' :=
      hs.densityFloor_pos.trans_le (hqChildFloor.trans hdR)
    have hCR : Candidate G Xr Y' :=
      hadm.1.subcandidate_of_redDensity_pos Finset.inter_subset_right
        Finset.inter_subset_right hdRpos
    have hmomentGain :
        s.x ^ s.θ * asymBookMoment s.θ qParent s.exponent G X Y ≤
          asymBookMoment s.θ qChild s.exponent G Xr Y' :=
      asymBookMoment_child_ge hs.θ_pos (Real.rpow_pos_of_pos hs.x_pos s.θ).le
        hs.densityFloor_pos hparentBase hselectedBase hαR hredSide hright
    have hidx : (k - 1) + t = n - 1 := by omega
    have hchild :
        AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent s.rightTarget
          (k - 1) t G Xr Y' := by
      apply asymBookAdmissible_redChild hs.x_pos (by omega) hCR
      · simpa [qChild, hidx] using hdR
      · simpa [qParent, n] using hadm.2.2
      · simpa [qParent, qChild, n, hidx] using hmomentGain
    exact hasAsymBookStep_of_redChild hk (by omega) hchild
      redNeighborhoodChild_neighbor_subset
      Finset.inter_subset_right Finset.inter_subset_right hv
  · have hdB : qChild ≤ redDensity G Xb Y' := sub_nonneg.mp hαB
    have hdBpos : 0 < redDensity G Xb Y' :=
      hs.densityFloor_pos.trans_le (hqChildFloor.trans hdB)
    have hCB : Candidate G Xb Y' :=
      hadm.1.subcandidate_of_redDensity_pos Finset.inter_subset_right
        Finset.inter_subset_right hdBpos
    have hmomentGain :
        s.μ * asymBookMoment s.θ qParent s.exponent G X Y ≤
          asymBookMoment s.θ qChild s.exponent G Xb Y' :=
      asymBookMoment_child_ge hs.θ_pos hs.μ_pos.le
        hs.densityFloor_pos hparentBase hselectedBase hαB hblueSide hright
    have hidx : k + (t - 1) = n - 1 := by omega
    have hchild :
        AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent s.rightTarget
          k (t - 1) G Xb Y' := by
      apply asymBookAdmissible_blueChild hs.μ_pos (by omega) hCB
      · simpa [qChild, hidx] using hdB
      · simpa [qParent, n] using hadm.2.2
      · simpa [qParent, qChild, n, hidx] using hmomentGain
    exact hasAsymBookStep_of_blueChild (by omega) ht hchild
      blueNeighborhoodChild_neighbor_subset
      Finset.inter_subset_right Finset.inter_subset_right hv

theorem hasAsymBookStep_of_inductionBounds
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y) :
    HasAsymBookStep s.θ s.q s.x s.y s.μ s.exponent s.rightTarget k t G X Y := by
  classical
  rcases exists_regularizedAsymBookAdmissible hadm hs.exponent_pos with
    ⟨X₀, hX₀X, hhereditary, hadm₀⟩
  apply HasAsymBookStep.mono_left hX₀X
  by_cases hYlarge : s.rightRamseyScale k ≤ (#Y : ℝ)
  · exact hasAsymBookStep_of_largeRight hs (by omega) hYlarge
  have hYsmall : (#Y : ℝ) < s.rightRamseyScale k := lt_of_not_ge hYlarge
  have hlarge : s.minLeftSize (k + t) ≤ #X₀ :=
    asymMinLeftSize_le_card_of_rightSmall hs hk ht hadm₀ hYsmall
  let W := highBlueVertices G X₀ s.highBlueRate
  let m := s.pageCliqueSize (k + t)
  by_cases hmany : ramseyNumber k m ≤ #W
  · exact hasAsymBookStep_of_manyHighBlue hs hk ht hadm₀ hhereditary hlarge hmany
  have hWlt : #W < ramseyNumber k m := lt_of_not_ge hmany
  have hWsub : W ⊆ X₀ := fun v hv => (Finset.mem_filter.mp hv).1
  have hn : 4 ≤ k + t := by omega
  have hWcard :
      (#W : ℝ) ≤ s.averagingLoss (k + t) * s.densityFloor * (#X₀ : ℝ) := by
    calc
      (#W : ℝ) ≤ (ramseyNumber k m : ℝ) := by exact_mod_cast hWlt.le
      _ ≤ s.averagingLoss (k + t) * s.densityFloor *
          (s.minLeftSize (k + t) : ℝ) := hs.small_high_blue rfl hk ht
      _ ≤ s.averagingLoss (k + t) * s.densityFloor * (#X₀ : ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact_mod_cast hlarge
        · exact mul_nonneg (hs.averagingLoss_nonneg (k + t)) hs.densityFloor_pos.le
  have hfloorDensity : s.densityFloor ≤ redDensity G X₀ Y :=
    (hs.q_floor (k + t) (by omega)).trans hadm₀.2.1
  rcases exists_vertex_restrictedDensity_ge hadm₀.1 hWsub
      hs.densityFloor_pos (hs.averagingLoss_nonneg (k + t))
      (hs.averagingLoss_lt_floor (k + t) hn) hfloorDensity hWcard with
    ⟨v, hvX₀, hvW, _, hselected⟩
  have hlowBlue :
      (#(Gᶜ.neighborFinset v ∩ X₀) : ℝ) ≤ s.highBlueRate * (#X₀ : ℝ) := by
    by_contra hhigh
    exact hvW (Finset.mem_filter.mpr ⟨hvX₀, (lt_of_not_ge hhigh).le⟩)
  exact hasAsymBookStep_of_selectedVertex hs hk ht hadm₀ hhereditary hlarge
    hvX₀ hlowBlue hselected

theorem isGood_of_asymBookInductionBounds
    {s : AsymBookInductionData} (hs : AsymBookInductionBounds s)
    {k t : ℕ} {X Y : Finset V} (hk : 0 < k) (ht : 0 < t)
    (hadm : AsymBookAdmissible s.θ s.q s.x s.y s.μ s.exponent
      s.rightTarget k t G X Y) :
    Candidate.IsGood G X Y k s.rightTarget t :=
  asymBookStrongInductionCore
    (fun hk ht hadm => hasAsymBookStep_of_inductionBounds hs hk ht hadm)
    hk ht hadm

end AsymBookInductionCore

/-! ## Asymmetric slack selection and concrete scales -/

/-- Strict slack package for the asymmetric book induction with exponent `θ > 0`.
Here `η > 0` shifts the asymptotic-region coordinates `(x₀, y₀) ↦ (x₀ + η, y₀ + η)`
while `ε > 0` controls the exponential growth base `1 + ε`, density decrement, and
local dichotomy slack. -/
structure AsymBookSlack (θ μ₀ x₀ y₀ p : ℝ) where
  r : ℕ
  η : ℝ
  ε : ℝ
  two_le_r : 2 ≤ r
  η_pos : 0 < η
  ε_pos : 0 < ε
  x_shift_lt_one : x₀ + 2 * η < 1
  y_shift_lt_one : y₀ + 2 * η < 1
  region : (x₀ + 2 * η, y₀ + 2 * η) ∈ asymptoticRegionInterior
  scale_mu : (1 + ε) * (μ₀ + ε) < 1
  scale_x_init : (1 + ε) * x₀ ^ θ ≤ (x₀ + η) ^ θ
  scale_y_init : (1 + ε) * y₀ ^ θ ≤ (y₀ + η) ^ θ
  scale_x_right : (1 + ε) * (x₀ + η) ^ θ ≤ (x₀ + 2 * η) ^ θ
  scale_y_right : (1 + ε) * (y₀ + η) ^ θ ≤ (y₀ + 2 * η) ^ θ
  eps_lt_A : ε < (x₀ + η) ^ θ
  two_epsilon_lt : 2 * ε < p
  p_eff_lt_one : (p - ε) ^ θ + ε < 1
  highBlue_lt_one : μ₀ + 2 * ε < 1
  blue_cutoff : μ₀ + 2 * ε ≤ (μ₀ + ε) / ((x₀ + η) ^ θ + (μ₀ + ε))
  critical :
    ((x₀ + η) ^ θ) ^ ((r : ℝ)⁻¹) *
        (1 - (μ₀ + ε)) ^ (1 - (r : ℝ)⁻¹) +
      (μ₀ + 2 * ε) + ε < ((p - ε) ^ θ) ^ ((r : ℝ)⁻¹)

private theorem asym_limiting_lt_one_sub
    {q μ₀ A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hμ1 : μ₀ < 1)
    (hA : A < q ^ (1 / (1 - μ₀)) * (1 - μ₀)) :
    μ₀ + A < 1 := by
  have hsub : 0 < 1 - μ₀ := sub_pos.mpr hμ1
  have hpow : q ^ (1 / (1 - μ₀)) < 1 :=
    Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hmul : q ^ (1 / (1 - μ₀)) * (1 - μ₀) < 1 - μ₀ := by
    simpa using mul_lt_of_lt_one_left hsub hpow
  linarith

private theorem asym_critical_at_zero
    {q μ₀ A : ℝ} {r : ℕ}
    (hr : 2 ≤ r) (_hq : 0 < q) (hμ1 : μ₀ < 1) (hA : 0 < A)
    (hroot : μ₀ < q ^ ((r : ℝ)⁻¹))
    (hparam : A < bookParameter q μ₀ r) :
    A ^ ((r : ℝ)⁻¹) * (1 - μ₀) ^ (1 - (r : ℝ)⁻¹) + μ₀ < q ^ ((r : ℝ)⁻¹) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hq0 : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hrR
  have hD : 0 < q ^ ((r : ℝ)⁻¹) - μ₀ := sub_pos.mpr hroot
  have hB : 0 < 1 - μ₀ := sub_pos.mpr hμ1
  have hrootLt := Real.rpow_lt_rpow hA.le hparam hq0
  have hroot' : A ^ ((r : ℝ)⁻¹) < (q ^ ((r : ℝ)⁻¹) - μ₀) * (1 - μ₀) ^ ((r : ℝ)⁻¹ - 1) := by
    calc
      A ^ ((r : ℝ)⁻¹) <
          ((q ^ ((r : ℝ)⁻¹) - μ₀) ^ r * (1 - μ₀) ^ (1 - (r : ℝ))) ^ ((r : ℝ)⁻¹) := hrootLt
      _ = ((q ^ ((r : ℝ)⁻¹) - μ₀) ^ r) ^ ((r : ℝ)⁻¹) *
            ((1 - μ₀) ^ (1 - (r : ℝ))) ^ ((r : ℝ)⁻¹) :=
        Real.mul_rpow (pow_nonneg hD.le r) (Real.rpow_nonneg hB.le _)
      _ = (q ^ ((r : ℝ)⁻¹) - μ₀) * (1 - μ₀) ^ ((1 - (r : ℝ)) * (r : ℝ)⁻¹) := by
        rw [Real.pow_rpow_inv_natCast hD.le hr0.ne', ← Real.rpow_mul hB.le]
      _ = (q ^ ((r : ℝ)⁻¹) - μ₀) * (1 - μ₀) ^ ((r : ℝ)⁻¹ - 1) := by
        congr 2; field_simp [hrR.ne']
  have hBpow : 0 < (1 - μ₀) ^ (1 - (r : ℝ)⁻¹) := Real.rpow_pos_of_pos hB _
  have hneg : (1 - μ₀) ^ ((r : ℝ)⁻¹ - 1) = ((1 - μ₀) ^ (1 - (r : ℝ)⁻¹))⁻¹ := by
    rw [show (r : ℝ)⁻¹ - 1 = -(1 - (r : ℝ)⁻¹) by ring, Real.rpow_neg hB.le]
  rw [hneg, ← div_eq_mul_inv] at hroot'
  have hmain := (lt_div_iff₀ hBpow).mp hroot'
  linarith

/-- Strict hypotheses of generalized `t:bookmain` yield a complete asymmetric slack package. -/
theorem exists_asymBookSlack
    {θ μ₀ x₀ y₀ p : ℝ}
    (hθ : 0 < θ)
    (hμ₀ : μ₀ ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hxstrict : x₀ ^ θ < p ^ (θ / (1 - μ₀)) * (1 - μ₀))
    (hregion : (x₀, y₀) ∈ asymptoticRegionInterior) :
    Nonempty (AsymBookSlack θ μ₀ x₀ y₀ p) := by
  let q₀ : ℝ := p ^ θ
  let A₀ : ℝ := x₀ ^ θ
  have hq₀ : q₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hp.1 θ, Real.rpow_lt_one hp.1.le hp.2 hθ⟩
  have hA₀ : A₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hx₀.1 θ, Real.rpow_lt_one hx₀.1.le hx₀.2 hθ⟩
  have hqpow : q₀ ^ (1 / (1 - μ₀)) = p ^ (θ / (1 - μ₀)) := by
    dsimp [q₀]
    rw [← Real.rpow_mul hp.1.le]
    congr 1; ring
  have hAstrict : A₀ < q₀ ^ (1 / (1 - μ₀)) * (1 - μ₀) := by
    dsimp [A₀]; rw [hqpow]; exact hxstrict
  obtain ⟨r, hr2, hroot, hparam⟩ :=
    exists_bookExponent hq₀.1 hq₀.2 hμ₀.1 hμ₀.2 hAstrict
  have hsum0 : μ₀ + A₀ < 1 :=
    asym_limiting_lt_one_sub hq₀.1 hq₀.2 hμ₀.2 hAstrict
  -- Step 1: choose η > 0 small enough for the shifted coordinates (x₀ + η, y₀ + η).
  have hAcont : ContinuousAt (fun t : ℝ => (x₀ + t) ^ θ) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simpa using hx₀.1.ne'))
  have hη_x1 : ∀ᶠ t : ℝ in 𝓝 0, x₀ + 2 * t < 1 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Iio_mem_nhds (by simpa using hx₀.2))
  have hη_y1 : ∀ᶠ t : ℝ in 𝓝 0, y₀ + 2 * t < 1 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Iio_mem_nhds (by simpa using hy₀.2))
  have hη_reg : ∀ᶠ t : ℝ in 𝓝 0, (x₀ + 2 * t, y₀ + 2 * t) ∈ asymptoticRegionInterior := by
    have hg : ContinuousAt (fun t : ℝ => (x₀ + 2 * t, y₀ + 2 * t)) 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    exact hg.eventually_mem (isOpen_interior.mem_nhds
      (by simpa [asymptoticRegionInterior] using hregion))
  have hη_sum : ∀ᶠ t : ℝ in 𝓝 0, μ₀ + (x₀ + t) ^ θ < 1 :=
    (continuousAt_const.add hAcont).eventually (Iio_mem_nhds (by simpa [A₀] using hsum0))
  have hη_param : ∀ᶠ t : ℝ in 𝓝 0, (x₀ + t) ^ θ < bookParameter q₀ μ₀ r :=
    hAcont.eventually (Iio_mem_nhds (by simpa [A₀] using hparam))
  have hη_all : ∀ᶠ t : ℝ in 𝓝 0,
      x₀ + 2 * t < 1 ∧ y₀ + 2 * t < 1 ∧
      (x₀ + 2 * t, y₀ + 2 * t) ∈ asymptoticRegionInterior ∧
      μ₀ + (x₀ + t) ^ θ < 1 ∧ (x₀ + t) ^ θ < bookParameter q₀ μ₀ r :=
    hη_x1.and (hη_y1.and (hη_reg.and (hη_sum.and hη_param)))
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  rcases (mem_closure_iff_nhds.mp hzero) _ hη_all with ⟨η, hη, hηmem⟩
  have hηpos : 0 < η := hηmem
  let x₁ : ℝ := x₀ + η
  let y₁ : ℝ := y₀ + η
  let A₁ : ℝ := x₁ ^ θ
  have hx₁pos : 0 < x₁ := add_pos hx₀.1 hηpos
  have hy₁pos : 0 < y₁ := add_pos hy₀.1 hηpos
  have hA₁pos : 0 < A₁ := Real.rpow_pos_of_pos hx₁pos θ
  have hsum1 : μ₀ + A₁ < 1 := hη.2.2.2.1
  have hparam1 : A₁ < bookParameter q₀ μ₀ r := hη.2.2.2.2
  have hcutoff1 : μ₀ < μ₀ / (A₁ + μ₀) := by
    have hden : 0 < A₁ + μ₀ := add_pos hA₁pos hμ₀.1
    rw [lt_div_iff₀ hden]
    have : A₁ + μ₀ < 1 := by linarith
    exact mul_lt_of_lt_one_right hμ₀.1 this
  have hcrit0 :
      A₁ ^ ((r : ℝ)⁻¹) * (1 - μ₀) ^ (1 - (r : ℝ)⁻¹) + μ₀ < q₀ ^ ((r : ℝ)⁻¹) :=
    asym_critical_at_zero hr2 hq₀.1 hμ₀.2 hA₁pos hroot hparam1
  -- Strict rpow ratios from η > 0 and θ > 0:
  have hratio_x0 : x₀ ^ θ < x₁ ^ θ :=
    Real.rpow_lt_rpow hx₀.1.le (by dsimp [x₁]; linarith) hθ
  have hratio_y0 : y₀ ^ θ < y₁ ^ θ :=
    Real.rpow_lt_rpow hy₀.1.le (by dsimp [y₁]; linarith) hθ
  have hratio_x1 : x₁ ^ θ < (x₀ + 2 * η) ^ θ :=
    Real.rpow_lt_rpow hx₁pos.le (by dsimp [x₁]; linarith) hθ
  have hratio_y1 : y₁ ^ θ < (y₀ + 2 * η) ^ θ :=
    Real.rpow_lt_rpow hy₁pos.le (by dsimp [y₁]; linarith) hθ
  -- Step 2: choose ε > 0 small enough for all remaining strict inequalities.
  have hε_mu : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) * (μ₀ + e) < 1 :=
    ((continuousAt_const.add continuousAt_id).mul
      (continuousAt_const.add continuousAt_id)).eventually
        (Iio_mem_nhds (by simpa using hμ₀.2))
  have hε_x0 : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) * x₀ ^ θ < x₁ ^ θ :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually
      (Iio_mem_nhds (by simpa using hratio_x0))
  have hε_y0 : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) * y₀ ^ θ < y₁ ^ θ :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually
      (Iio_mem_nhds (by simpa using hratio_y0))
  have hε_x1 : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) * x₁ ^ θ < (x₀ + 2 * η) ^ θ :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually
      (Iio_mem_nhds (by simpa using hratio_x1))
  have hε_y1 : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) * y₁ ^ θ < (y₀ + 2 * η) ^ θ :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually
      (Iio_mem_nhds (by simpa using hratio_y1))
  have hε_A : ∀ᶠ e : ℝ in 𝓝 0, e < A₁ :=
    continuousAt_id.eventually (Iio_mem_nhds hA₁pos)
  have hε_p : ∀ᶠ e : ℝ in 𝓝 0, 2 * e < p :=
    (continuousAt_const.mul continuousAt_id).eventually (Iio_mem_nhds (by simpa using hp.1))
  have hpeff_cont : ContinuousAt (fun e : ℝ => (p - e) ^ θ + e) 0 :=
    ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (by simpa using hp.1.ne'))).add continuousAt_id
  have hε_peff : ∀ᶠ e : ℝ in 𝓝 0, (p - e) ^ θ + e < 1 :=
    hpeff_cont.eventually (Iio_mem_nhds (by simpa [q₀] using hq₀.2))
  have hε_high : ∀ᶠ e : ℝ in 𝓝 0, μ₀ + 2 * e < 1 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Iio_mem_nhds (by simpa using hμ₀.2))
  have hε_cut : ∀ᶠ e : ℝ in 𝓝 0, μ₀ + 2 * e < (μ₀ + e) / (A₁ + (μ₀ + e)) := by
    have hL : ContinuousAt (fun e : ℝ => μ₀ + 2 * e) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hR : ContinuousAt (fun e : ℝ => (μ₀ + e) / (A₁ + (μ₀ + e))) 0 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.add continuousAt_id))
        (by simpa using (add_pos hA₁pos hμ₀.1).ne')
    exact hL.eventually_lt hR (by simpa using hcutoff1)
  have hε_crit : ∀ᶠ e : ℝ in 𝓝 0,
      A₁ ^ ((r : ℝ)⁻¹) * (1 - (μ₀ + e)) ^ (1 - (r : ℝ)⁻¹) +
        (μ₀ + 2 * e) + e < ((p - e) ^ θ) ^ ((r : ℝ)⁻¹) := by
    have hL : ContinuousAt (fun e : ℝ =>
        A₁ ^ ((r : ℝ)⁻¹) * (1 - (μ₀ + e)) ^ (1 - (r : ℝ)⁻¹) +
          (μ₀ + 2 * e) + e) 0 :=
      ((continuousAt_const.mul
        ((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).rpow_const
          (Or.inl (by simpa using (sub_pos.mpr hμ₀.2).ne')))).add
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).add continuousAt_id
    have hR : ContinuousAt (fun e : ℝ => ((p - e) ^ θ) ^ ((r : ℝ)⁻¹)) 0 :=
      ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by simpa using hp.1.ne'))).rpow_const
        (Or.inl (by simpa [q₀] using hq₀.1.ne'))
    exact hL.eventually_lt hR (by simpa [q₀] using hcrit0)
  have hε_all :=
    hε_mu.and (hε_x0.and (hε_y0.and (hε_x1.and (hε_y1.and
      (hε_A.and (hε_p.and (hε_peff.and (hε_high.and (hε_cut.and hε_crit)))))))))
  rcases (mem_closure_iff_nhds.mp hzero) _ hε_all with ⟨ε, hε, hεpos⟩
  exact ⟨{
    r := r
    η := η
    ε := ε
    two_le_r := hr2
    η_pos := hηpos
    ε_pos := hεpos
    x_shift_lt_one := hη.1
    y_shift_lt_one := hη.2.1
    region := hη.2.2.1
    scale_mu := hε.1
    scale_x_init := hε.2.1.le
    scale_y_init := hε.2.2.1.le
    scale_x_right := hε.2.2.2.1.le
    scale_y_right := hε.2.2.2.2.1.le
    eps_lt_A := hε.2.2.2.2.2.1
    two_epsilon_lt := hε.2.2.2.2.2.2.1
    p_eff_lt_one := hε.2.2.2.2.2.2.2.1
    highBlue_lt_one := hε.2.2.2.2.2.2.2.2.1
    blue_cutoff := hε.2.2.2.2.2.2.2.2.2.1.le
    critical := hε.2.2.2.2.2.2.2.2.2.2
  }⟩

/-- Concrete numerical data realizing the asymmetric book induction. -/
noncomputable def concreteAsymBookInductionData
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p) (ℓ : ℕ) :
    AsymBookInductionData where
  θ := θ
  p := p
  x := x₀ + a.η
  y := y₀ + a.η
  μ := μ₀ + a.ε
  densityFloor := p - a.ε
  highBlueRate := μ₀ + 2 * a.ε
  exponent := a.r
  rightTarget := ℓ
  q := fun n => p - a.ε / (n : ℝ)
  averagingLoss := fun n => a.ε / (n : ℝ) ^ 3
  localGap := fun n => a.ε / (n : ℝ) ^ 2
  blueBookGap := fun n => a.ε / (n : ℝ) ^ 2
  spineSize := bookSpineSize a.ε a.r
  pageCliqueSize := fun n => bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)
  minLeftSize := bookMinimumLeftSize a.ε ℓ
  rightRamseyScale := bookRightRamseyScale (x₀ + a.η) (y₀ + a.η) a.η ℓ

private theorem asym_density_gain
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    ε / (n : ℝ) ^ 3 + ε / (n : ℝ) ^ 2 ≤
      (ε / ((n - 1 : ℕ) : ℝ)) - ε / (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hnminus : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlhs :
      ε / (n : ℝ) ^ 3 + ε / (n : ℝ) ^ 2 = ε * (1 + (n : ℝ)) / (n : ℝ) ^ 3 := by
    field_simp [hn0.ne']
  have hrhs :
      (ε / ((n - 1 : ℕ) : ℝ)) - ε / (n : ℝ) = ε / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    field_simp [hn0.ne', hnminus.ne']
    ring
  rw [hlhs, hrhs]
  apply (div_le_div_iff₀ (pow_pos hn0 3) (mul_pos hn0 hnminus)).2
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

private theorem asym_blue_q_gain
    {ε : ℝ} (hε : 0 < ε) {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b < n) :
    ε / (n : ℝ) ^ 2 ≤ (ε / ((n - b : ℕ) : ℝ)) - ε / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbnR : (b : ℝ) < n := by exact_mod_cast hbn
  have hdiff : (0 : ℝ) < (n : ℝ) - (b : ℝ) := by linarith
  have hrhs :
      (ε / ((n - b : ℕ) : ℝ)) - ε / (n : ℝ) =
        ε * (b : ℝ) / ((n : ℝ) * ((n : ℝ) - (b : ℝ))) := by
    rw [Nat.cast_sub (by omega : b ≤ n)]
    field_simp [hnR.ne', hdiff.ne']
    ring
  rw [hrhs]
  apply (div_le_div_iff₀ (pow_pos hnR 2) (mul_pos hnR hdiff)).2
  have hprod : (0 : ℝ) ≤ (n : ℝ) * ((b : ℝ) - 1) := mul_nonneg hnR.le (by linarith)
  nlinarith [sq_nonneg (n : ℝ), mul_nonneg hε.le hprod]

private theorem asym_exponential_le_floor
    {ε : ℝ} (hε : 0 < ε) {n ℓ : ℕ}
    (hlarge : (1 + ε) / ε ≤ (1 + ε) ^ ℓ) :
    (1 + ε) ^ (n + (ℓ - 1)) ≤ (bookMinimumLeftSize ε ℓ n : ℝ) := by
  have hbase : 0 < 1 + ε := by linarith
  have hℓ : 0 < ℓ := by
    by_contra h
    have : ℓ = 0 := Nat.eq_zero_of_not_pos h
    subst ℓ
    norm_num at hlarge
    have : 1 < (1 + ε) / ε := by rw [one_lt_div hε]; linarith
    linarith
  have hElarge : (1 + ε) / ε ≤ (1 + ε) ^ (n + ℓ) := by
    calc
      (1 + ε) / ε ≤ (1 + ε) ^ ℓ := hlarge
      _ ≤ (1 + ε) ^ (n + ℓ) := by
        rw [show n + ℓ = ℓ + n by omega, pow_add]
        exact le_mul_of_one_le_right (pow_nonneg hbase.le _)
          (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε))
  have hgap : (1 + ε) ^ (n + ℓ) / (1 + ε) ≤ (1 + ε) ^ (n + ℓ) - 1 := by
    rw [div_le_iff₀ hbase]
    have hmul : 1 + ε ≤ ε * (1 + ε) ^ (n + ℓ) := by
      calc
        1 + ε = ε * ((1 + ε) / ε) := by field_simp
        _ ≤ ε * (1 + ε) ^ (n + ℓ) := mul_le_mul_of_nonneg_left hElarge hε.le
    nlinarith
  have hfloor : (1 + ε) ^ (n + ℓ) < (⌊(1 + ε) ^ (n + ℓ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : (1 + ε) ^ (n + (ℓ - 1)) = (1 + ε) ^ (n + ℓ) / (1 + ε) := by
    rw [eq_div_iff hbase.ne', ← pow_succ]
    congr 1; omega
  rw [hpow, bookMinimumLeftSize]
  linarith

private theorem asym_inv_scale_pow
    {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (hε : 0 < ε)
    (huv : (1 + ε) * u ≤ v) (n : ℕ) :
    (1 + ε) ^ n * (v⁻¹) ^ n ≤ (u⁻¹) ^ n := by
  have hbase : (1 + ε) * v⁻¹ ≤ u⁻¹ := by
    rw [show (1 + ε) * v⁻¹ = (1 + ε) / v by rw [div_eq_mul_inv],
      show u⁻¹ = 1 / u by rw [one_div]]
    exact (div_le_div_iff₀ hv hu).2 (by linarith)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (inv_nonneg.mpr hv.le)) hbase n

private theorem concrete_asym_left_large
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p)
    (hθ : 0 < θ) (hμ₀ : μ₀ ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) {ℓ n k t : ℕ} {NX NY d : ℝ}
    (hn : n = k + t) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hNX : 0 < NX) (hNY : 0 < NY)
    (hdlow : p - a.ε / (n : ℝ) ≤ d) (hdhigh : d ≤ 1)
    (hmoment :
      asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t ≤
        (d - (p - a.ε / (n : ℝ))) ^ a.r * NX * NY ^ θ)
    (hY : NY < bookRightRamseyScale (x₀ + a.η) (y₀ + a.η) a.η ℓ k) :
    (bookMinimumLeftSize a.ε ℓ n : ℝ) ≤ NX := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hεdiv_le : a.ε / (n : ℝ) ≤ a.ε := by
    rw [div_le_iff₀ hnR]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_nonneg a.ε_pos.le (sub_nonneg.mpr hn1)]
  have hqpos : 0 < p - a.ε / (n : ℝ) := by linarith [a.two_epsilon_lt, a.ε_pos]
  have hdiff0 : 0 ≤ d - (p - a.ε / (n : ℝ)) := sub_nonneg.mpr hdlow
  have hdiff1 : d - (p - a.ε / (n : ℝ)) ≤ 1 := by linarith
  have hpowle : (d - (p - a.ε / (n : ℝ))) ^ a.r ≤ 1 := pow_le_one₀ hdiff0 hdiff1
  have hNYθ0 : 0 ≤ NY ^ θ := Real.rpow_nonneg hNY.le θ
  have htarget_le :
      asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t ≤ NX * NY ^ θ := by
    calc
      _ ≤ (d - (p - a.ε / (n : ℝ))) ^ a.r * NX * NY ^ θ := hmoment
      _ ≤ 1 * NX * NY ^ θ := by gcongr
      _ = NX * NY ^ θ := by ring
  have hx₁ : 0 < x₀ + a.η := add_pos hx₀.1 a.η_pos
  have hy₁ : 0 < y₀ + a.η := add_pos hy₀.1 a.η_pos
  have hx₂ : 0 < x₀ + 2 * a.η := by linarith [hx₀.1, a.η_pos]
  have hy₂ : 0 < y₀ + 2 * a.η := by linarith [hy₀.1, a.η_pos]
  have hμ₁ : 0 < μ₀ + a.ε := add_pos hμ₀.1 a.ε_pos
  have hrightEq :
      (bookRightRamseyScale (x₀ + a.η) (y₀ + a.η) a.η ℓ k) ^ θ =
        (((x₀ + 2 * a.η) ^ θ)⁻¹) ^ k * (((y₀ + 2 * a.η) ^ θ)⁻¹) ^ ℓ := by
    have hxsum : x₀ + a.η + a.η = x₀ + 2 * a.η := by ring
    have hysum : y₀ + a.η + a.η = y₀ + 2 * a.η := by ring
    rw [bookRightRamseyScale, hxsum, hysum,
      Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hx₂.le) _)
        (pow_nonneg (inv_nonneg.mpr hy₂.le) _),
      rpow_pos_nat_inv hx₂ k, rpow_pos_nat_inv hy₂ ℓ]
  have hYθ : NY ^ θ <
      (((x₀ + 2 * a.η) ^ θ)⁻¹) ^ k * (((y₀ + 2 * a.η) ^ θ)⁻¹) ^ ℓ := by
    rw [← hrightEq]
    exact Real.rpow_lt_rpow hNY.le hY hθ
  have hxpow := asym_inv_scale_pow (Real.rpow_pos_of_pos hx₁ θ)
    (Real.rpow_pos_of_pos hx₂ θ) a.ε_pos a.scale_x_right k
  have hypow := asym_inv_scale_pow (Real.rpow_pos_of_pos hy₁ θ)
    (Real.rpow_pos_of_pos hy₂ θ) a.ε_pos a.scale_y_right ℓ
  have hμbase : 1 + a.ε ≤ (μ₀ + a.ε)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hμ₁]
    linarith [a.scale_mu]
  have hμpow : (1 + a.ε) ^ t ≤ ((μ₀ + a.ε)⁻¹) ^ t :=
    pow_le_pow_left₀ (by linarith [a.ε_pos]) hμbase t
  let Rθ : ℝ := (((x₀ + 2 * a.η) ^ θ)⁻¹) ^ k * (((y₀ + 2 * a.η) ^ θ)⁻¹) ^ ℓ
  have hRθpos : 0 < Rθ :=
    mul_pos (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hx₂ θ)) k)
      (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hy₂ θ)) ℓ)
  have hscaled :
      (1 + a.ε) ^ (n + ℓ) * Rθ ≤
        asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by
    rw [hn, show k + t + ℓ = k + ℓ + t by omega, pow_add, pow_add]
    dsimp [Rθ, asymBookTarget]
    calc
      ((1 + a.ε) ^ k * (1 + a.ε) ^ ℓ * (1 + a.ε) ^ t) *
          ((((x₀ + 2 * a.η) ^ θ)⁻¹) ^ k * (((y₀ + 2 * a.η) ^ θ)⁻¹) ^ ℓ) =
        ((1 + a.ε) ^ k * (((x₀ + 2 * a.η) ^ θ)⁻¹) ^ k) *
          ((1 + a.ε) ^ ℓ * (((y₀ + 2 * a.η) ^ θ)⁻¹) ^ ℓ) * (1 + a.ε) ^ t := by ring
      _ ≤ (((x₀ + a.η) ^ θ)⁻¹) ^ k * (((y₀ + a.η) ^ θ)⁻¹) ^ ℓ * ((μ₀ + a.ε)⁻¹) ^ t := by
        have h1ε : 0 ≤ 1 + a.ε := by linarith [a.ε_pos]
        have hx2θ : 0 ≤ ((x₀ + 2 * a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hx₂ θ).le
        have hy2θ : 0 ≤ ((y₀ + 2 * a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hy₂ θ).le
        have hx1θ : 0 ≤ ((x₀ + a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hx₁ θ).le
        have hy1θ : 0 ≤ ((y₀ + a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hy₁ θ).le
        have hxy := mul_le_mul hxpow hypow (by positivity) (by positivity)
        exact mul_le_mul hxy hμpow (by positivity) (by positivity)
  have hstrict : (1 + a.ε) ^ (n + ℓ) * Rθ < NX * Rθ :=
    hscaled.trans_lt (htarget_le.trans_lt (mul_lt_mul_of_pos_left hYθ hNX))
  have hENX : (1 + a.ε) ^ (n + ℓ) < NX := by nlinarith
  have hE0 : 0 ≤ (1 + a.ε) ^ (n + ℓ) := pow_nonneg (by linarith [a.ε_pos]) _
  simpa [bookMinimumLeftSize] using (Nat.floor_le hE0).trans hENX.le

private theorem concrete_asym_blue_moment_gain
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p)
    (hμ₀ : 0 < μ₀) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    {L ℓ n k t : ℕ} (hn : n = k + t)
    (hschedule : BookAsymptoticScaleBounds a.ε (μ₀ + 2 * a.ε) p a.r L)
    (hb : bookSpineSize a.ε a.r n < t) :
    asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k
        (t - bookSpineSize a.ε a.r n) ≤
      (a.ε / (n : ℝ) ^ 2) ^ a.r *
        ((μ₀ + 2 * a.ε) ^ bookSpineSize a.ε a.r n / 2) *
          asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by
  let b := bookSpineSize a.ε a.r n
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hμ : 0 < μ₀ + a.ε := add_pos hμ₀ a.ε_pos
  have hratio : (1 + a.ε) * (μ₀ + a.ε) ≤ μ₀ + 2 * a.ε := by
    have hunit : μ₀ + a.ε ≤ 1 := by linarith [a.highBlue_lt_one, a.ε_pos]
    have hmul := mul_le_mul_of_nonneg_left hunit a.ε_pos.le
    nlinarith
  have hratioPow :
      (1 + a.ε) ^ b * (μ₀ + a.ε) ^ b ≤ (μ₀ + 2 * a.ε) ^ b := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith [a.ε_pos]) hμ.le) hratio b
  have hgain := hschedule.blue_gain n hnpos
  have hmulGain :
      2 * ((((n : ℝ) ^ 2) / a.ε) ^ a.r) * (μ₀ + a.ε) ^ b ≤
        (μ₀ + 2 * a.ε) ^ b :=
    (mul_le_mul_of_nonneg_right hgain (pow_nonneg hμ.le b)).trans hratioPow
  have hB : 0 < (((n : ℝ) ^ 2 / a.ε) ^ a.r) :=
    pow_pos (div_pos (sq_pos_of_pos hnR) a.ε_pos) _
  have hAB : (a.ε / (n : ℝ) ^ 2) ^ a.r * (((n : ℝ) ^ 2 / a.ε) ^ a.r) = 1 := by
    rw [← mul_pow]
    have : a.ε / (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / a.ε) = 1 := by
      field_simp [a.ε_pos.ne', hnR.ne']
    rw [this, one_pow]
  have hscalar :
      (μ₀ + a.ε) ^ b ≤
        (a.ε / (n : ℝ) ^ 2) ^ a.r * ((μ₀ + 2 * a.ε) ^ b / 2) := by
    have heq :
        (a.ε / (n : ℝ) ^ 2) ^ a.r * ((μ₀ + 2 * a.ε) ^ b / 2) =
          (μ₀ + 2 * a.ε) ^ b / (2 * (((n : ℝ) ^ 2 / a.ε) ^ a.r)) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hB.ne')]
      calc
        (a.ε / (n : ℝ) ^ 2) ^ a.r * ((μ₀ + 2 * a.ε) ^ b / 2) *
            (2 * (((n : ℝ) ^ 2 / a.ε) ^ a.r)) =
          ((a.ε / (n : ℝ) ^ 2) ^ a.r * (((n : ℝ) ^ 2 / a.ε) ^ a.r)) *
            (μ₀ + 2 * a.ε) ^ b := by ring
        _ = (μ₀ + 2 * a.ε) ^ b := by rw [hAB, one_mul]
    rw [heq, le_div_iff₀ (mul_pos (by norm_num) hB)]
    linarith
  have hinv : ((μ₀ + a.ε)⁻¹) ^ (t - b) = (μ₀ + a.ε) ^ b * ((μ₀ + a.ε)⁻¹) ^ t := by
    conv_rhs => rw [show t = (t - b) + b by omega, pow_add]
    symm
    calc
      (μ₀ + a.ε) ^ b * (((μ₀ + a.ε)⁻¹) ^ (t - b) * ((μ₀ + a.ε)⁻¹) ^ b) =
        ((μ₀ + a.ε)⁻¹) ^ (t - b) * ((μ₀ + a.ε) ^ b * ((μ₀ + a.ε)⁻¹) ^ b) := by ring
      _ = ((μ₀ + a.ε)⁻¹) ^ (t - b) := by
        rw [← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, mul_one]
  have htarget :
      asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k (t - b) =
        (μ₀ + a.ε) ^ b *
          asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by
    simp only [asymBookTarget]; rw [hinv]; ring
  rw [show bookSpineSize a.ε a.r n = b by rfl, htarget]
  have ht0 : 0 ≤ asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by
    unfold asymBookTarget
    exact mul_nonneg
      (mul_nonneg
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (add_pos hx₀ a.η_pos) θ).le) _)
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (add_pos hy₀ a.η_pos) θ).le) _))
      (pow_nonneg (inv_nonneg.mpr hμ.le) _)
  exact (mul_le_mul_of_nonneg_right hscalar ht0).trans_eq (by ring)

private theorem concrete_asym_small_high_blue
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p)
    {L ℓ n k t : ℕ}
    (hschedule : BookAsymptoticScaleBounds a.ε (μ₀ + 2 * a.ε) p a.r L)
    (hLprev : L ≤ ℓ - 1)
    (hlarge : (1 + a.ε) / a.ε ≤ (1 + a.ε) ^ ℓ)
    (hn : n = k + t) (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (ramseyNumber k
        (bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)) : ℝ) ≤
      (a.ε / (n : ℝ) ^ 3) * (p - a.ε) *
        (bookMinimumLeftSize a.ε ℓ n : ℝ) := by
  have hnpos : 0 < n := by omega
  have hkpos : 0 < k := by omega
  have hmpos : 0 < bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n) :=
    hschedule.page_pos n hnpos
  have hramseyNat := RamseyLean.ramseyNumber_le_pow_first hkpos hmpos
  have hkn : k ≤ n := by omega
  have hramsey :
      (ramseyNumber k
          (bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)) : ℝ) ≤
        (n : ℝ) ^ (bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)) := by
    exact_mod_cast hramseyNat.trans (Nat.pow_le_pow_left hkn _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hnR _
  have hexception := hschedule.exceptional_ramsey n (ℓ - 1) hnpos hLprev
  have hpow :
      (n : ℝ) ^ (bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)) ≤
        (a.ε * (p - a.ε) / (n : ℝ) ^ 3) * (1 + a.ε) ^ (n + (ℓ - 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn3]
    simpa [pow_add, mul_assoc] using hexception
  have hfloor := asym_exponential_le_floor a.ε_pos hlarge (n := n)
  have hcoeff : 0 ≤ a.ε * (p - a.ε) / (n : ℝ) ^ 3 := by
    have hpε : 0 < p - a.ε := by linarith [a.two_epsilon_lt, a.ε_pos]
    exact div_nonneg (mul_nonneg a.ε_pos.le hpε.le) (pow_nonneg hnR.le _)
  calc
    _ ≤ (n : ℝ) ^ (bookPageSize (μ₀ + 2 * a.ε) (bookSpineSize a.ε a.r n)) := hramsey
    _ ≤ (a.ε * (p - a.ε) / (n : ℝ) ^ 3) * (1 + a.ε) ^ (n + (ℓ - 1)) := hpow
    _ ≤ (a.ε * (p - a.ε) / (n : ℝ) ^ 3) * (bookMinimumLeftSize a.ε ℓ n : ℝ) :=
      mul_le_mul_of_nonneg_left hfloor hcoeff
    _ = (a.ε / (n : ℝ) ^ 3) * (p - a.ε) * (bookMinimumLeftSize a.ε ℓ n : ℝ) := by ring

private theorem exists_asym_rightRamseyScale_cutoff
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p) :
    ∃ N : ℕ, ∀ {ℓ : ℕ}, 0 < ℓ → N ≤ ℓ → ∀ k, 0 < k →
      (ramseyNumber k ℓ : ℝ) ≤
        bookRightRamseyScale (x₀ + a.η) (y₀ + a.η) a.η ℓ k := by
  have hregion0 := asymptoticRegionInterior_subset_asymptoticRegion0 a.region
  rcases hregion0 with ⟨_, _, N, hN⟩
  refine ⟨N, ?_⟩
  intro ℓ hℓ hNℓ k hk
  have hx : x₀ + a.η + a.η = x₀ + 2 * a.η := by ring
  have hy : y₀ + a.η + a.η = y₀ + 2 * a.η := by ring
  simpa [bookRightRamseyScale, hx, hy] using hN k ℓ hk hℓ (by omega)

private theorem exists_asym_floorMargin_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {ℓ : ℕ}, N ≤ ℓ → (1 + ε) / ε ≤ (1 + ε) ^ ℓ := by
  have htend : Tendsto (fun n : ℕ => (1 + ε) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  rcases (eventually_atTop.1 ((tendsto_atTop.1 htend) ((1 + ε) / ε))) with ⟨N, hN⟩
  exact ⟨N, fun hNℓ => hN _ hNℓ⟩

/-- Concrete realization of all asymmetric induction bounds. The local red/blue
dichotomy reuses `BookInduction.bookLocalDichotomy` verbatim with effective
parameters `x_eff := (x₀ + a.η)^θ - a.ε` and `p_eff := (p - a.ε)^θ + a.ε`. -/
theorem concreteAsymBookInductionBounds
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p)
    (hθ : 0 < θ) (hμ₀ : μ₀ ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    {L ℓ : ℕ}
    (hschedule : BookAsymptoticScaleBounds a.ε (μ₀ + 2 * a.ε) p a.r L)
    (hLprev : L ≤ ℓ - 1)
    (hlarge : (1 + a.ε) / a.ε ≤ (1 + a.ε) ^ ℓ)
    (hright : ∀ k, 0 < k →
      (ramseyNumber k ℓ : ℝ) ≤
        bookRightRamseyScale (x₀ + a.η) (y₀ + a.η) a.η ℓ k) :
    AsymBookInductionBounds (concreteAsymBookInductionData a ℓ) := by
  have hL : L ≤ ℓ := hLprev.trans (Nat.sub_le ℓ 1)
  have hrpos : 0 < a.r := lt_of_lt_of_le (by decide : 0 < 2) a.two_le_r
  have hx : 0 < x₀ + a.η := add_pos hx₀.1 a.η_pos
  have hy : 0 < y₀ + a.η := add_pos hy₀.1 a.η_pos
  have hμ : 0 < μ₀ + a.ε := add_pos hμ₀.1 a.ε_pos
  have hfloor : 0 < p - a.ε := by linarith [a.two_epsilon_lt, a.ε_pos]
  have hhigh : 0 < μ₀ + 2 * a.ε := by linarith [hμ₀.1, a.ε_pos]
  refine {
    θ_pos := hθ
    exponent_pos := hrpos
    x_pos := hx
    y_pos := hy
    μ_pos := hμ
    densityFloor_pos := hfloor
    highBlueRate_pos := hhigh
    highBlueRate_lt_one := a.highBlue_lt_one
    q_floor := ?_
    q_le_one := ?_
    averagingLoss_nonneg := ?_
    averagingLoss_lt_floor := ?_
    localGap_pos := ?_
    blueBookGap_nonneg := ?_
    local_density_gain := ?_
    spine_pos := fun n hn => hschedule.spine_pos n (by omega)
    pageClique_pos := fun n hn => hschedule.page_pos n (by omega)
    blueBook_scale := fun n _ => hschedule.page_scale n
    minLeft_blueBook := ?_
    right_ramsey := hright
    left_large := fun hn hk ht hNX hNY hdlow hdhigh hmoment hY =>
      concrete_asym_left_large a hθ hμ₀ hx₀ hy₀ hn hk ht hNX hNY hdlow hdhigh hmoment hY
    small_high_blue := fun hn hk ht =>
      concrete_asym_small_high_blue a hschedule hLprev hlarge hn hk ht
    blueBook_q_gain := ?_
    blueBook_moment_gain := fun hn _ _ hb =>
      concrete_asym_blue_moment_gain a hμ₀.1 hx₀.1 hy₀.1 hn hschedule hb
    local_dichotomy := ?_
  }
  · intro n hn
    simp only [concreteAsymBookInductionData]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [sub_le_sub_iff_left, div_le_iff₀ hnR]
    nlinarith [mul_nonneg a.ε_pos.le (sub_nonneg.mpr hn1)]
  · intro n _
    simp only [concreteAsymBookInductionData]
    have hdiv : 0 ≤ a.ε / (n : ℝ) := div_nonneg a.ε_pos.le (Nat.cast_nonneg _)
    linarith [hp.2]
  · intro n
    simp only [concreteAsymBookInductionData]
    exact div_nonneg a.ε_pos.le (pow_nonneg (Nat.cast_nonneg _) _)
  · intro n hn
    simp only [concreteAsymBookInductionData]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have hdiv : a.ε / (n : ℝ) ^ 3 ≤ a.ε := by
      rw [div_le_iff₀ (pow_pos hnR _)]
      nlinarith [mul_nonneg a.ε_pos.le (sub_nonneg.mpr hn1)]
    linarith [a.two_epsilon_lt]
  · intro n hn
    simp only [concreteAsymBookInductionData]
    exact div_pos a.ε_pos (pow_pos (by exact_mod_cast (by omega : 0 < n)) _)
  · intro n _
    simp only [concreteAsymBookInductionData]
    exact div_nonneg a.ε_pos.le (pow_nonneg (Nat.cast_nonneg _) _)
  · intro n hn
    simp only [concreteAsymBookInductionData]
    convert asym_density_gain a.ε_pos (show 2 ≤ n by omega) using 1
    all_goals ring
  · intro n hn
    simp only [concreteAsymBookInductionData, bookMinimumLeftSize]
    apply Nat.le_floor
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      hschedule.five_page_sq n ℓ (by omega) hL
  · intro n hn hb
    simp only [concreteAsymBookInductionData]
    convert asym_blue_q_gain a.ε_pos (by omega)
      (hschedule.spine_pos n (by omega)) hb using 1
    all_goals ring
  · intro n NX NR NB α αR αB hn hNX hα hNR hNB hcards hblue hmoment
    have hnpos : 0 < n := by omega
    have hfloorMin := asym_exponential_le_floor a.ε_pos hlarge (n := n)
    have hsize0 := hschedule.alpha_error n (ℓ - 1) hnpos hLprev
    have hsize :
        (n : ℝ) ^ 2 ≤ a.ε ^ 2 * (bookMinimumLeftSize a.ε ℓ n : ℝ) :=
      hsize0.trans (mul_le_mul_of_nonneg_left hfloorMin (sq_nonneg a.ε))
    have hxeff : 0 < (x₀ + a.η) ^ θ - a.ε := sub_pos.mpr a.eps_lt_A
    have hpeffFloor : 0 < ((p - a.ε) ^ θ + a.ε) - a.ε := by
      have : ((p - a.ε) ^ θ + a.ε) - a.ε = (p - a.ε) ^ θ := by ring
      rw [this]
      exact Real.rpow_pos_of_pos hfloor θ
    have hcap : μ₀ + 2 * a.ε ≤
        (μ₀ + a.ε) / ((((x₀ + a.η) ^ θ - a.ε) + a.ε) + (μ₀ + a.ε)) := by
      simpa [sub_add_cancel] using a.blue_cutoff
    have hcrit :
        (((x₀ + a.η) ^ θ - a.ε) + a.ε) ^ ((a.r : ℝ)⁻¹) *
            (1 - (μ₀ + a.ε)) ^ (1 - (a.r : ℝ)⁻¹) +
          (μ₀ + 2 * a.ε) + a.ε <
          (((p - a.ε) ^ θ + a.ε) - a.ε) ^ ((a.r : ℝ)⁻¹) := by
      simpa [sub_add_cancel, add_sub_cancel_right] using a.critical
    have hdich := bookLocalDichotomy
      (μ₀ := μ₀) (x₀ := (x₀ + a.η) ^ θ - a.ε) (ε := a.ε) (p := (p - a.ε) ^ θ + a.ε)
      a.two_le_r hn a.ε_pos hμ₀.1 hxeff hpeffFloor a.p_eff_lt_one a.highBlue_lt_one
      hcap hcrit hsize hNX hα hNR hNB hcards hblue hmoment
    simpa [concreteAsymBookInductionData, sub_add_cancel, add_sub_cancel_right] using hdich

private theorem initial_asymBookAdmissible
    {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {θ μ₀ x₀ y₀ p : ℝ} (a : AsymBookSlack θ μ₀ x₀ y₀ p)
    (_hθ : 0 < θ) (hμ₀ : μ₀ ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1)
    {L k ℓ t : ℕ}
    (hschedule : BookAsymptoticScaleBounds a.ε (μ₀ + 2 * a.ε) p a.r L)
    (hLℓ : L ≤ ℓ) (hk : 0 < k) (ht : 0 < t)
    {A B : Finset W} (hC : Candidate H A B)
    (hd : p ≤ redDensity H A B)
    (hcard : asymBookTarget θ x₀ y₀ μ₀ ℓ k t ≤ (#A : ℝ) * (#B : ℝ) ^ θ) :
    AsymBookAdmissible θ (concreteAsymBookInductionData a ℓ).q
      (concreteAsymBookInductionData a ℓ).x
      (concreteAsymBookInductionData a ℓ).y
      (concreteAsymBookInductionData a ℓ).μ
      (concreteAsymBookInductionData a ℓ).exponent ℓ k t H A B := by
  have hn : 0 < k + t := by omega
  have hnR : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by exact_mod_cast hn
  have hdelta0 : 0 ≤ a.ε / ((k + t : ℕ) : ℝ) := div_nonneg a.ε_pos.le hnR.le
  have hq : p - a.ε / ((k + t : ℕ) : ℝ) ≤ redDensity H A B := by linarith
  have hx₁ : 0 < x₀ + a.η := add_pos hx₀.1 a.η_pos
  have hy₁ : 0 < y₀ + a.η := add_pos hy₀.1 a.η_pos
  have hμ₁ : 0 < μ₀ + a.ε := add_pos hμ₀.1 a.ε_pos
  have hxpow := asym_inv_scale_pow (Real.rpow_pos_of_pos hx₀.1 θ)
    (Real.rpow_pos_of_pos hx₁ θ) a.ε_pos a.scale_x_init k
  have hypow := asym_inv_scale_pow (Real.rpow_pos_of_pos hy₀.1 θ)
    (Real.rpow_pos_of_pos hy₁ θ) a.ε_pos a.scale_y_init ℓ
  have hμscale : (1 + a.ε) * μ₀ ≤ μ₀ + a.ε := by
    have := mul_le_mul_of_nonneg_left hμ₀.2.le a.ε_pos.le
    nlinarith
  have hμpow := asym_inv_scale_pow hμ₀.1 hμ₁ a.ε_pos hμscale t
  have hscaled :
      (1 + a.ε) ^ (k + t + ℓ) *
          asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t ≤
        asymBookTarget θ x₀ y₀ μ₀ ℓ k t := by
    rw [show k + t + ℓ = k + ℓ + t by omega, pow_add, pow_add]
    unfold asymBookTarget
    calc
      ((1 + a.ε) ^ k * (1 + a.ε) ^ ℓ * (1 + a.ε) ^ t) *
          ((((x₀ + a.η) ^ θ)⁻¹) ^ k * (((y₀ + a.η) ^ θ)⁻¹) ^ ℓ * ((μ₀ + a.ε)⁻¹) ^ t) =
        ((1 + a.ε) ^ k * (((x₀ + a.η) ^ θ)⁻¹) ^ k) *
          ((1 + a.ε) ^ ℓ * (((y₀ + a.η) ^ θ)⁻¹) ^ ℓ) *
          ((1 + a.ε) ^ t * ((μ₀ + a.ε)⁻¹) ^ t) := by ring
      _ ≤ ((x₀ ^ θ)⁻¹) ^ k * ((y₀ ^ θ)⁻¹) ^ ℓ * (μ₀⁻¹) ^ t := by
        have h1ε : 0 ≤ 1 + a.ε := by linarith [a.ε_pos]
        have hx0θ : 0 ≤ (x₀ ^ θ)⁻¹ := inv_nonneg.mpr (Real.rpow_pos_of_pos hx₀.1 θ).le
        have hy0θ : 0 ≤ (y₀ ^ θ)⁻¹ := inv_nonneg.mpr (Real.rpow_pos_of_pos hy₀.1 θ).le
        have hx1θ : 0 ≤ ((x₀ + a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hx₁ θ).le
        have hy1θ : 0 ≤ ((y₀ + a.η) ^ θ)⁻¹ :=
          inv_nonneg.mpr (Real.rpow_pos_of_pos hy₁ θ).le
        have hμ1inv : 0 ≤ (μ₀ + a.ε)⁻¹ := inv_nonneg.mpr hμ₁.le
        have hxy := mul_le_mul hxpow hypow (by positivity) (by positivity)
        exact mul_le_mul hxy hμpow (by positivity) (by positivity)
  have hscaledCard := hscaled.trans hcard
  have hgain := hschedule.initial_moment_gain a.ε_pos hn hLℓ
  have htarget0 : 0 ≤ asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by
    unfold asymBookTarget
    exact mul_nonneg
      (mul_nonneg
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hx₁ θ).le) _)
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hy₁ θ).le) _))
      (pow_nonneg (inv_nonneg.mpr hμ₁.le) _)
  have htargetDelta :
      asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t ≤
        (a.ε / ((k + t : ℕ) : ℝ)) ^ a.r * ((#A : ℝ) * (#B : ℝ) ^ θ) := by
    calc
      _ = 1 * asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t := by ring
      _ ≤ ((a.ε / ((k + t : ℕ) : ℝ)) ^ a.r * (1 + a.ε) ^ (k + t + ℓ)) *
            asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t :=
        mul_le_mul_of_nonneg_right hgain htarget0
      _ = (a.ε / ((k + t : ℕ) : ℝ)) ^ a.r *
            ((1 + a.ε) ^ (k + t + ℓ) *
              asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t) := by ring
      _ ≤ (a.ε / ((k + t : ℕ) : ℝ)) ^ a.r * ((#A : ℝ) * (#B : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_left hscaledCard (pow_nonneg hdelta0 _)
  have hbase :
      a.ε / ((k + t : ℕ) : ℝ) ≤
        redDensity H A B - (p - a.ε / ((k + t : ℕ) : ℝ)) := by linarith
  have hmoment :
      asymBookTarget θ (x₀ + a.η) (y₀ + a.η) (μ₀ + a.ε) ℓ k t ≤
        asymBookMoment θ (p - a.ε / ((k + t : ℕ) : ℝ)) a.r H A B := by
    rw [asymBookMoment]
    calc
      _ ≤ (a.ε / ((k + t : ℕ) : ℝ)) ^ a.r * ((#A : ℝ) * (#B : ℝ) ^ θ) := htargetDelta
      _ ≤ (redDensity H A B - (p - a.ε / ((k + t : ℕ) : ℝ))) ^ a.r *
            ((#A : ℝ) * (#B : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdelta0 hbase a.r)
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = (redDensity H A B - (p - a.ε / ((k + t : ℕ) : ℝ))) ^ a.r *
            (#A : ℝ) * (#B : ℝ) ^ θ := by ring
  exact ⟨hC, by simpa [concreteAsymBookInductionData] using hq,
    by simpa [concreteAsymBookInductionData, asymBookMoment] using hmoment⟩

/-- **Generalized Theorem `t:bookmain` (Asymmetric Higher-Moment Book Theorem)**:
For every `θ > 0` and `(μ₀, x₀, y₀, p) ∈ (0,1)^4` satisfying
`x₀ ^ θ < p ^ (θ / (1 - μ₀)) * (1 - μ₀)` and `(x₀, y₀) ∈ asymptoticRegionInterior`,
there exists a threshold `L₀` such that every dense candidate `(A, B)` with
`x₀^(-θ k) y₀^(-θ ℓ) μ₀^(-t) ≤ |A| |B|^θ` and `ℓ ≥ L₀` is `(k, ℓ, t)`-good. -/
theorem Candidate.isGood_of_density_asym_card_product
    {θ μ₀ x₀ y₀ p : ℝ}
    (hθ : 0 < θ)
    (hμ₀ : μ₀ ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hxstrict : x₀ ^ θ < p ^ (θ / (1 - μ₀)) * (1 - μ₀))
    (hregion : (x₀, y₀) ∈ asymptoticRegionInterior) :
    ∃ L₀ : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      {A B : Finset W} {k ℓ t : ℕ},
      0 < k → 0 < ℓ → 0 < t → L₀ ≤ ℓ →
      Candidate H A B → p ≤ redDensity H A B →
      ((x₀ ^ θ)⁻¹) ^ k * ((y₀ ^ θ)⁻¹) ^ ℓ * (μ₀⁻¹) ^ t ≤
        (#A : ℝ) * (#B : ℝ) ^ θ →
      Candidate.IsGood H A B k ℓ t := by
  classical
  let a : AsymBookSlack θ μ₀ x₀ y₀ p :=
    Classical.choice (exists_asymBookSlack hθ hμ₀ hx₀ hy₀ hp hxstrict hregion)
  have hεIoo : a.ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨a.ε_pos, by linarith [a.highBlue_lt_one, hμ₀.1]⟩
  have hhigh : 0 < μ₀ + 2 * a.ε := by linarith [hμ₀.1, a.ε_pos]
  have hεp : a.ε < p := by linarith [a.two_epsilon_lt, a.ε_pos]
  obtain ⟨Lscale, hschedule⟩ :=
    exists_bookAsymptoticScaleBounds hεIoo hhigh hεp
      (lt_of_lt_of_le (by decide : 0 < 2) a.two_le_r)
  obtain ⟨Lright, hright⟩ := exists_asym_rightRamseyScale_cutoff a
  obtain ⟨Lfloor, hfloor⟩ := exists_asym_floorMargin_cutoff a.ε_pos
  let Lbounds : ℕ := max (Lscale + 1) (max Lright Lfloor)
  refine ⟨max Lscale Lbounds, ?_⟩
  intro W instF instEq H instAdj A B k ℓ t hk hℓ ht hL hC hd hcard
  have hLscale : Lscale ≤ ℓ := (le_max_left _ _).trans hL
  have hLbounds : Lbounds ≤ ℓ := (le_max_right _ _).trans hL
  have hLsucc : Lscale + 1 ≤ ℓ := (le_max_left _ _).trans hLbounds
  have hLprev : Lscale ≤ ℓ - 1 := by omega
  have hLright : Lright ≤ ℓ :=
    (le_trans (le_max_left _ _) (le_max_right (Lscale + 1) _)).trans hLbounds
  have hLfloor : Lfloor ≤ ℓ :=
    (le_trans (le_max_right _ _) (le_max_right (Lscale + 1) _)).trans hLbounds
  have hbounds := concreteAsymBookInductionBounds a hθ hμ₀ hx₀ hy₀ hp hschedule
    hLprev (hfloor hLfloor) (hright hℓ hLright)
  have hadm := initial_asymBookAdmissible a hθ hμ₀ hx₀ hy₀ hschedule hLscale
    hk ht hC hd (by simpa [asymBookTarget] using hcard)
  simpa [concreteAsymBookInductionData] using
    isGood_of_asymBookInductionBounds hbounds hk ht hadm

end RamseyLean
