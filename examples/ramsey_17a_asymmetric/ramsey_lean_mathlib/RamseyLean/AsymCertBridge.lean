import RamseyLean.AsymDescent
import RamseyLean.Frontier

/-!
# Analytic Certification Bridge (`PROOF.md` §§3–5)

This module formalizes over Mathlib `ℝ` every analytic reduction lemma that turns
a finite exact-rational stage certificate (`cert_17a_asym.json` / `verify_17a_exact.py`
/ `verify_17a_exact.c` / `RamseyAsymCore.lean`) into a complete `UniformRamseyExpBound`
and diagonal Ramsey bound `limsup R(k,k)^(1/k) ≤ exp(F(1))`:

1. **Lemma 3.1 (`InTwoSidedLogRegion`):** Soundness, convexity (Log-Affine Frontier
   Chords), and downward closure of the two-sided log-Ramsey region `𝓛(F)`.
2. **Lemma 3.2 (`convex_tangent_cert_interior`, `convex_tangent_cert_one`):** Exact
   supporting-tangent lower bounds for concave rate functions at interior witnesses
   `m ∈ (0, 1)` and at the right endpoint `m = 1`.
3. **Theorem 4.1 (`analytic_tail_asymDescent`):** Unconditional analytic tail
   certificate on `(0, λ₀]` from the 4 scalar inequalities
   `K_tail, sideA_sm, sideA_bg, sideB > 0`.
4. **Theorem 5.1 (`logAffineChord_eightCorner_cert`):** Exact 8-corner concavity
   reduction for `Ψ(λ, M, w)` on every mesh cell `[λ_a, λ_b] ⊆ [λ₀, 1]`.
5. **Master Stage Theorem (`bootstrap_stage_of_tail_and_cells`):** Combines the
   analytic tail `(0, λ₀]` and a finite cell covering of `[λ₀, 1]` directly into
   `UniformRamseyExpBound F` and `limsup_ramsey_root_le_exp_F1`.
-/

set_option autoImplicit false

namespace RamseyLean

open Filter Set Topology

/-! ## Section 3: Two-sided log-Ramsey region `𝓛(F)` and convex tangent certificates -/

/-- The two-sided log-Ramsey region `𝓛(F) ⊆ (-∞, 0)²`: both Orientation A
(`-lx - u ly ≥ F u`) and Orientation B (`-ly - u lx ≥ F u`) hold for all `u ∈ (0, 1]`. -/
def InTwoSidedLogRegion (F : ℝ → ℝ) (lx ly : ℝ) : Prop :=
  lx < 0 ∧ ly < 0 ∧
    (∀ u ∈ Ioc (0 : ℝ) 1, F u ≤ -lx - u * ly) ∧
    (∀ u ∈ Ioc (0 : ℝ) 1, F u ≤ -ly - u * lx)

/-- **Lemma 3.1(1) (Two-Sided Soundness):** `(lx, ly) ∈ 𝓛(F)` implies
`(exp lx, exp ly) ∈ asymptoticRegion`. -/
theorem InTwoSidedLogRegion.mem_asymptoticRegion {F : ℝ → ℝ} {lx ly : ℝ}
    (hF : UniformRamseyExpBound F) (h : InTwoSidedLogRegion F lx ly) :
    (Real.exp lx, Real.exp ly) ∈ asymptoticRegion := by
  have hx : Real.exp lx ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos lx, Real.exp_lt_one_iff.mpr h.1⟩
  have hy : Real.exp ly ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos ly, Real.exp_lt_one_iff.mpr h.2.1⟩
  exact mem_asymptoticRegion_of_uniform_bound hx hy hF
    (fun s hs => by simpa [Real.log_exp] using h.2.2.1 s hs)
    (fun s hs => by simpa [Real.log_exp] using h.2.2.2 s hs)

/-- **Lemma 3.1(2) (Convexity / Log-Affine Frontier Chords):**
`𝓛(F)` is convex in `(-∞, 0)²`. -/
theorem InTwoSidedLogRegion.convex {F : ℝ → ℝ} {lx₀ ly₀ lx₁ ly₁ t : ℝ}
    (h₀ : InTwoSidedLogRegion F lx₀ ly₀) (h₁ : InTwoSidedLogRegion F lx₁ ly₁)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    InTwoSidedLogRegion F ((1 - t) * lx₀ + t * lx₁) ((1 - t) * ly₀ + t * ly₁) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlt0 : (1 - t) * lx₀ + t * lx₁ < 0 := by
    by_cases ht0 : t = 0
    · subst ht0; simpa using h₀.1
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [h₀.1, h₁.1]
  have hlt1 : (1 - t) * ly₀ + t * ly₁ < 0 := by
    by_cases ht0 : t = 0
    · subst ht0; simpa using h₀.2.1
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [h₀.2.1, h₁.2.1]
  have ht0 : 0 ≤ t := ht.1
  refine ⟨hlt0, hlt1, ?_, ?_⟩
  · intro u hu
    have hA0 := h₀.2.2.1 u hu
    have hA1 := h₁.2.2.1 u hu
    nlinarith
  · intro u hu
    have hB0 := h₀.2.2.2 u hu
    have hB1 := h₁.2.2.2 u hu
    nlinarith

/-- **Lemma 3.1(3) (Downward Closure):** decreasing either log-coordinate preserves `𝓛(F)`. -/
theorem InTwoSidedLogRegion.lower {F : ℝ → ℝ} {lx ly lx' ly' : ℝ}
    (h : InTwoSidedLogRegion F lx ly) (hx : lx' ≤ lx) (hy : ly' ≤ ly) :
    InTwoSidedLogRegion F lx' ly' := by
  refine ⟨hx.trans_lt h.1, hy.trans_lt h.2.1, ?_, ?_⟩
  · intro u hu
    have hA := h.2.2.1 u hu
    nlinarith [hu.1]
  · intro u hu
    have hB := h.2.2.2 u hu
    nlinarith [hu.1]

/-- **Lemma 3.2(a) (Interior Convex Tangent Certificate):**
If `F` is concave on `(0, 1]` with derivative `D m` at `m ∈ (0, 1)`, then
`0 ≤ (c₀ + c₁ m - F m) - |c₁ - D m| * max m (1 - m)` certifies
`F u ≤ c₀ + c₁ u` for all `u ∈ (0, 1]`. -/
theorem convex_tangent_cert_interior {F D : ℝ → ℝ} {m c₀ c₁ : ℝ}
    (hconcave : ConcaveOn ℝ (Ioc (0 : ℝ) 1) F)
    (hm : m ∈ Ioo (0 : ℝ) 1)
    (hderiv : HasDerivAt F (D m) m)
    (hcert : 0 ≤ (c₀ + c₁ * m - F m) - |c₁ - D m| * max m (1 - m)) :
    ∀ u ∈ Ioc (0 : ℝ) 1, F u ≤ c₀ + c₁ * u := by
  intro u hu
  have htan := concaveOn_le_tangentLine hconcave hu ⟨hm.1, hm.2.le⟩ hderiv
  have habs_um : |u - m| ≤ max m (1 - m) := by
    rw [abs_le]
    constructor
    · have : -max m (1 - m) ≤ -m := neg_le_neg (le_max_left _ _)
      linarith [hu.1]
    · have : 1 - m ≤ max m (1 - m) := le_max_right _ _
      linarith [hu.2]
  have hprod : -(|c₁ - D m| * max m (1 - m)) ≤ (c₁ - D m) * (u - m) := by
    have h1 : |(c₁ - D m) * (u - m)| ≤ |c₁ - D m| * max m (1 - m) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left habs_um (abs_nonneg _)
    exact (abs_le.mp h1).1
  nlinarith

/-- **Lemma 3.2(b) (Right-Endpoint Convex Tangent Certificate):**
If `F` is concave on `(0, 1]` with derivative `D 1` at `1`, then
`0 ≤ (c₀ + c₁ - F 1) - max (c₁ - D 1) 0` certifies `F u ≤ c₀ + c₁ u` for all `u ∈ (0, 1]`. -/
theorem convex_tangent_cert_one {F D : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hconcave : ConcaveOn ℝ (Ioc (0 : ℝ) 1) F)
    (hderiv : HasDerivAt F (D 1) 1)
    (hcert : 0 ≤ (c₀ + c₁ - F 1) - max (c₁ - D 1) 0) :
    ∀ u ∈ Ioc (0 : ℝ) 1, F u ≤ c₀ + c₁ * u := by
  intro u hu
  have htan := concaveOn_le_tangentLine hconcave hu ⟨zero_lt_one, le_rfl⟩ hderiv
  have hu1 : u - 1 ≤ 0 := sub_nonpos.mpr hu.2
  have hu0 : -1 ≤ u - 1 := by linarith [hu.1]
  have hterm : -max (c₁ - D 1) 0 ≤ (c₁ - D 1) * (u - 1) := by
    by_cases hsign : c₁ - D 1 ≤ 0
    · have hmax : max (c₁ - D 1) 0 = 0 := max_eq_right hsign
      rw [hmax, neg_zero]
      exact mul_nonneg_of_nonpos_of_nonpos hsign hu1
    · have hpos : 0 ≤ c₁ - D 1 := (lt_of_not_ge hsign).le
      have hmax : max (c₁ - D 1) 0 = c₁ - D 1 := max_eq_left hpos
      rw [hmax]
      nlinarith
  nlinarith

/-! ## Section 4: Analytic Tail Theorem on `(0, λ₀]` -/

private theorem log_one_sub_le_neg {u : ℝ} (hu : u < 1) :
    Real.log (1 - u) ≤ -u := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hu)
  linarith

private theorem neg_div_le_log_one_sub {u : ℝ} (hu : u < 1) :
    -u / (1 - u) ≤ Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at h
  have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  rw [hdiv] at h
  linarith [show -u / (1 - u) = -(u / (1 - u)) by ring]

private theorem entropy_min_bound {u a A : ℝ} (hu : 0 < u) (ha : 0 < a) :
    -a * Real.exp (A - 1) ≤ u * (Real.log (u / a) - A) := by
  let ustar : ℝ := a * Real.exp (A - 1)
  have hustar : 0 < ustar := mul_pos ha (Real.exp_pos _)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hustar hu)
  have hmul : u * Real.log (ustar / u) ≤ ustar - u := by
    have := mul_le_mul_of_nonneg_left hlog hu.le
    have hcancel : u * (ustar / u - 1) = ustar - u := by field_simp [hu.ne']
    linarith
  have hlu : Real.log (ustar / u) = Real.log a + A - 1 - Real.log u := by
    dsimp [ustar]
    rw [Real.log_div hustar.ne' hu.ne', Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlu] at hmul
  rw [Real.log_div hu.ne' ha.ne']
  dsimp [ustar] at hmul
  nlinarith

/-- **Theorem 4.1 (Analytic Tail Certificate on `(0, λ₀]`):**
Under the Taylor envelope on `F` and `D` on `(0, λ₀]` and the four strict scalar
inequalities `K_tail, sideA_sm, sideA_bg, sideB > 0`, the linear tail schedule
`M λ = c_M * λ`, `Y λ = γ_Y * λ`, `Θ λ = θ₀` satisfies:
`X λ ∈ (0, 1)`, `Y λ ∈ (0, 1)`, `(X λ, Y λ) ∈ asymptoticRegion`, and
`asymDenseCaseExponent θ₀ (X λ) (c_M * λ) (γ_Y * λ) λ < F λ`
for **every** `λ ∈ (0, λ₀]`. -/
theorem analytic_tail_asymDescent
    {F D F_reg : ℝ → ℝ}
    {r₀ μ₀ s₀ A_sum B_sum A_reg c_M γ_Y θ₀ : ℝ}
    (hr₀ : r₀ ∈ Ioc (0 : ℝ) 1)
    (_hμ₀ : μ₀ ∈ Ioc (0 : ℝ) 1)
    (hcM : 0 < c_M) (hcMr₀ : c_M * r₀ < 1)
    (hγY : 0 < γ_Y) (hγYr₀ : γ_Y * r₀ < 1)
    (hθ₀ : 0 < θ₀)
    (hBnonneg : 0 ≤ B_sum)
    (hAnonn : 0 ≤ A_sum)
    (hFreg_bound : UniformRamseyExpBound F_reg)
    (hF_tail : ∀ r ∈ Ioc (0 : ℝ) r₀,
      r * Real.log (1 / r) + (1 + s₀) * r - A_sum * r ^ 2 ≤ F r)
    (hD_lo : ∀ r ∈ Ioc (0 : ℝ) r₀,
      Real.log (1 / r) + s₀ - B_sum * r ≤ D r)
    (hD_hi : ∀ r ∈ Ioc (0 : ℝ) r₀,
      D r ≤ Real.log (1 / r) + s₀ + B_sum * r)
    (hFreg_small : ∀ u ∈ Ioc (0 : ℝ) μ₀,
      F_reg u ≤ u * Real.log (1 / u) + A_reg * u)
    (hFreg_big : ∀ u ∈ Icc μ₀ 1,
      F_reg u ≤ (F_reg μ₀ / μ₀) * u)
    (hFreg_max : ∀ u ∈ Ioc (0 : ℝ) 1, F_reg u ≤ F_reg 1)
    (hE1 : r₀ * Real.exp (-s₀ + B_sum * r₀) < 1)
    (hK_tail :
      let E₁ := Real.exp (-s₀ + B_sum * r₀)
      let E₂ := E₁ / ((1 - r₀ * E₁) * (1 - c_M * r₀))
      let c₂ := c_M / (1 - c_M * r₀)
      0 < 1 + s₀ - A_sum * r₀ - (θ₀ * E₂ + c₂) / (1 + θ₀) +
        (θ₀ * Real.log γ_Y + Real.log c_M) / (1 + θ₀))
    (hSideA_sm :
      let E₃ := Real.exp (-s₀ - B_sum * r₀)
      0 < (E₃ + c_M / θ₀) - γ_Y * Real.exp (A_reg - 1))
    (hSideA_bg : 0 < Real.log (1 / (γ_Y * r₀)) - F_reg μ₀ / μ₀)
    (hSideB : 0 < Real.log (1 / (γ_Y * r₀)) - F_reg 1) :
    ∀ r ∈ Ioc (0 : ℝ) r₀,
      let Xr := (1 - Real.exp (-D r)) ^ (1 / (1 - c_M * r)) * (1 - c_M * r) ^ (1 / θ₀)
      0 < D r ∧
        c_M * r ∈ Ioo (0 : ℝ) 1 ∧
        Xr ∈ Ioo (0 : ℝ) 1 ∧
        γ_Y * r ∈ Ioo (0 : ℝ) 1 ∧
        (Xr, γ_Y * r) ∈ asymptoticRegion ∧
        asymDenseCaseExponent θ₀ Xr (c_M * r) (γ_Y * r) r < F r := by
  intro r hr
  dsimp only
  let E₁ : ℝ := Real.exp (-s₀ + B_sum * r₀)
  let E₃ : ℝ := Real.exp (-s₀ - B_sum * r₀)
  let w_min : ℝ := E₃ + c_M / θ₀
  let E₂ : ℝ := E₁ / ((1 - r₀ * E₁) * (1 - c_M * r₀))
  let c₂ : ℝ := c_M / (1 - c_M * r₀)
  let Xr : ℝ := (1 - Real.exp (-D r)) ^ (1 / (1 - c_M * r)) * (1 - c_M * r) ^ (1 / θ₀)
  have hrpos : 0 < r := hr.1
  have hrle : r ≤ r₀ := hr.2
  have hcMr : c_M * r ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hcM hrpos, (mul_le_mul_of_nonneg_left hrle hcM.le).trans_lt hcMr₀⟩
  have hγYr : γ_Y * r ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hγY hrpos, (mul_le_mul_of_nonneg_left hrle hγY.le).trans_lt hγYr₀⟩
  have h1cMr : 0 < 1 - c_M * r := sub_pos.mpr hcMr.2
  have h1cMr₀ : 0 < 1 - c_M * r₀ := sub_pos.mpr hcMr₀
  have h1r₀E1 : 0 < 1 - r₀ * E₁ := sub_pos.mpr hE1
  -- Envelope on exp(-D r): E₃ * r ≤ exp(-D r) ≤ E₁ * r < 1.
  have hq_lo : E₃ * r ≤ Real.exp (-D r) := by
    have h1 := hD_hi r hr
    have h2 : Real.log (1 / r) = -Real.log r := by
      rw [Real.log_div one_ne_zero hrpos.ne', Real.log_one, zero_sub]
    have hexp : -D r ≥ (-s₀ - B_sum * r₀) + Real.log r := by
      linarith [mul_le_mul_of_nonneg_left hrle hBnonneg]
    calc
      E₃ * r = Real.exp (-s₀ - B_sum * r₀) * Real.exp (Real.log r) := by
        rw [Real.exp_log hrpos]
      _ = Real.exp ((-s₀ - B_sum * r₀) + Real.log r) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-D r) := Real.exp_le_exp.mpr hexp
  have hq_hi : Real.exp (-D r) ≤ E₁ * r := by
    have h1 := hD_lo r hr
    have h2 : Real.log (1 / r) = -Real.log r := by
      rw [Real.log_div one_ne_zero hrpos.ne', Real.log_one, zero_sub]
    have hexp : -D r ≤ (-s₀ + B_sum * r₀) + Real.log r := by
      linarith [mul_le_mul_of_nonneg_left hrle hBnonneg]
    calc
      Real.exp (-D r) ≤ Real.exp ((-s₀ + B_sum * r₀) + Real.log r) :=
        Real.exp_le_exp.mpr hexp
      _ = Real.exp (-s₀ + B_sum * r₀) * Real.exp (Real.log r) := Real.exp_add _ _
      _ = E₁ * r := by rw [Real.exp_log hrpos]
  have hE1pos : 0 < E₁ := Real.exp_pos _
  have hq_lt_one : Real.exp (-D r) < 1 := by
    have : E₁ * r ≤ E₁ * r₀ := mul_le_mul_of_nonneg_left hrle hE1pos.le
    linarith
  have hDrpos : 0 < D r := by
    have : -D r < 0 := Real.exp_lt_one_iff.mp hq_lt_one
    linarith
  have h1q : 0 < 1 - Real.exp (-D r) := sub_pos.mpr hq_lt_one
  have h1q_lt : 1 - Real.exp (-D r) < 1 := by linarith [Real.exp_pos (-D r)]
  have hXr_pos : 0 < Xr :=
    mul_pos (Real.rpow_pos_of_pos h1q _) (Real.rpow_pos_of_pos h1cMr _)
  have hXr_lt : Xr < 1 := by
    have h1 : (1 - Real.exp (-D r)) ^ (1 / (1 - c_M * r)) < 1 :=
      Real.rpow_lt_one h1q.le h1q_lt (by positivity)
    have h2 : (1 - c_M * r) ^ (1 / θ₀) < 1 :=
      Real.rpow_lt_one h1cMr.le (by linarith [hcMr.1]) (by positivity)
    exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos h1cMr _)).trans
      (by simpa using h2)
  have hlogX_eq :
      Real.log Xr = Real.log (1 - Real.exp (-D r)) / (1 - c_M * r) +
        Real.log (1 - c_M * r) / θ₀ := by
    dsimp [Xr]
    rw [Real.log_mul (Real.rpow_pos_of_pos h1q _).ne' (Real.rpow_pos_of_pos h1cMr _).ne',
      Real.log_rpow h1q, Real.log_rpow h1cMr]
    ring
  -- Upper bound: log Xr ≤ -w_min * r.
  have hlogX_hi : Real.log Xr ≤ -w_min * r := by
    have h1 : Real.log (1 - Real.exp (-D r)) ≤ -(E₃ * r) :=
      (log_one_sub_le_neg hq_lt_one).trans (by linarith)
    have h1div : Real.log (1 - Real.exp (-D r)) / (1 - c_M * r) ≤ -(E₃ * r) := by
      have hnonpos : Real.log (1 - Real.exp (-D r)) ≤ 0 :=
        Real.log_nonpos h1q.le h1q_lt.le
      have hle1 : 1 - c_M * r ≤ 1 := by linarith [hcMr.1]
      have hdiv_le : Real.log (1 - Real.exp (-D r)) / (1 - c_M * r) ≤
          Real.log (1 - Real.exp (-D r)) := by
        rw [div_le_iff₀ h1cMr]
        have hmul_nonneg : 0 ≤ (-Real.log (1 - Real.exp (-D r))) * (c_M * r) :=
          mul_nonneg (neg_nonneg.mpr hnonpos) hcMr.1.le
        linarith
      exact hdiv_le.trans h1
    have h2 : Real.log (1 - c_M * r) / θ₀ ≤ -(c_M * r) / θ₀ :=
      div_le_div_of_nonneg_right (log_one_sub_le_neg hcMr.2) hθ₀.le
    rw [hlogX_eq]
    dsimp [w_min]
    linarith [show -(E₃ * r) + -(c_M * r) / θ₀ = -(E₃ + c_M / θ₀) * r by ring]
  -- Lower bound: -(E₂ + c₂ / θ₀) * r ≤ log Xr.
  have hlogX_lo : -(E₂ + c₂ / θ₀) * r ≤ Real.log Xr := by
    have h1 : -(Real.exp (-D r)) / (1 - Real.exp (-D r)) ≤ Real.log (1 - Real.exp (-D r)) :=
      neg_div_le_log_one_sub hq_lt_one
    have h1_step : -(E₁ * r) / (1 - r₀ * E₁) ≤ -(Real.exp (-D r)) / (1 - Real.exp (-D r)) := by
      rw [div_le_div_iff₀ h1r₀E1 h1q]
      have hEr : E₁ * r ≤ r₀ * E₁ := by
        rw [mul_comm r₀ E₁]; exact mul_le_mul_of_nonneg_left hrle hE1pos.le
      have hprod : Real.exp (-D r) * (E₁ * r) ≤ Real.exp (-D r) * (r₀ * E₁) :=
        mul_le_mul_of_nonneg_left hEr (Real.exp_pos _).le
      linarith [hq_hi, hprod]
    have h1div : -E₂ * r ≤ Real.log (1 - Real.exp (-D r)) / (1 - c_M * r) := by
      have hle : -(E₁ * r) / (1 - r₀ * E₁) ≤ Real.log (1 - Real.exp (-D r)) :=
        h1_step.trans h1
      have hdiv1 : (-(E₁ * r) / (1 - r₀ * E₁)) / (1 - c_M * r) ≤
          Real.log (1 - Real.exp (-D r)) / (1 - c_M * r) :=
        div_le_div_of_nonneg_right hle h1cMr.le
      have hmon : -E₂ * r ≤ (-(E₁ * r) / (1 - r₀ * E₁)) / (1 - c_M * r) := by
        have hden_le : 1 - c_M * r₀ ≤ 1 - c_M * r := by
          linarith [mul_le_mul_of_nonneg_left hrle hcM.le]
        dsimp [E₂]
        have heqE2 :
            -(E₁ / ((1 - r₀ * E₁) * (1 - c_M * r₀))) * r =
              (-(E₁ * r) / (1 - r₀ * E₁)) / (1 - c_M * r₀) := by
          field_simp [h1r₀E1.ne', h1cMr₀.ne']
        rw [heqE2]
        have hneg : -(E₁ * r) / (1 - r₀ * E₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hE1pos hrpos).le) h1r₀E1.le
        rw [div_le_div_iff₀ h1cMr₀ h1cMr]
        exact mul_le_mul_of_nonpos_left hden_le hneg
      exact hmon.trans hdiv1
    have h2 : -(c₂ * r) / θ₀ ≤ Real.log (1 - c_M * r) / θ₀ := by
      apply div_le_div_of_nonneg_right _ hθ₀.le
      have h2a := neg_div_le_log_one_sub hcMr.2
      have h2b : -(c₂ * r) ≤ -(c_M * r) / (1 - c_M * r) := by
        dsimp [c₂]
        have heqc2 : -(c_M / (1 - c_M * r₀) * r) = -(c_M * r) / (1 - c_M * r₀) := by
          field_simp [h1cMr₀.ne']
        rw [heqc2, div_le_div_iff₀ h1cMr₀ h1cMr]
        have hden_le : 1 - c_M * r₀ ≤ 1 - c_M * r := by
          linarith [mul_le_mul_of_nonneg_left hrle hcM.le]
        exact mul_le_mul_of_nonpos_left hden_le (neg_nonpos.mpr hcMr.1.le)
      exact h2b.trans h2a
    rw [hlogX_eq]
    linarith [show -(E₂ + c₂ / θ₀) * r = -E₂ * r + -(c₂ * r) / θ₀ by ring]
  -- Two-sided log-region membership (log Xr, log(γ_Y r)) ∈ 𝓛(F_reg).
  have hlogRegion : InTwoSidedLogRegion F_reg (Real.log Xr) (Real.log (γ_Y * r)) := by
    refine ⟨Real.log_neg hXr_pos hXr_lt, Real.log_neg hγYr.1 hγYr.2, ?_, ?_⟩
    · -- Orientation A: F_reg u ≤ -log Xr - u * log(γ_Y r).
      intro u hu
      by_cases huμ : u ≤ μ₀
      · have hf := hFreg_small u ⟨hu.1, huμ⟩
        have hmin := entropy_min_bound hu.1 hγYr.1 (A := A_reg)
        have hlu : Real.log (1 / u) = -Real.log u := by
          rw [Real.log_div one_ne_zero hu.1.ne', Real.log_one, zero_sub]
        have hdiv : Real.log (u / (γ_Y * r)) = Real.log u - Real.log (γ_Y * r) :=
          Real.log_div hu.1.ne' hγYr.1.ne'
        rw [hdiv] at hmin
        rw [hlu] at hf
        have hposSide : 0 < (w_min - γ_Y * Real.exp (A_reg - 1)) * r :=
          mul_pos hSideA_sm hrpos
        have hrew : -(γ_Y * r) * Real.exp (A_reg - 1) = -γ_Y * Real.exp (A_reg - 1) * r := by ring
        linarith [hlogX_hi, hmin, hf, hposSide, hrew]
      · have hμu : μ₀ ≤ u := (lt_of_not_ge huμ).le
        have hf := hFreg_big u ⟨hμu, hu.2⟩
        have hlogY : Real.log (γ_Y * r) ≤ Real.log (γ_Y * r₀) :=
          Real.log_le_log hγYr.1 (mul_le_mul_of_nonneg_left hrle hγY.le)
        have hinvY : Real.log (1 / (γ_Y * r₀)) = -Real.log (γ_Y * r₀) := by
          rw [Real.log_div one_ne_zero (mul_pos hγY hr₀.1).ne', Real.log_one, zero_sub]
        have hnegX : 0 ≤ -Real.log Xr := neg_nonneg.mpr (Real.log_neg hXr_pos hXr_lt).le
        have hmulY : u * Real.log (γ_Y * r) ≤ u * Real.log (γ_Y * r₀) :=
          mul_le_mul_of_nonneg_left hlogY hu.1.le
        have hposBG : 0 < u * (Real.log (1 / (γ_Y * r₀)) - F_reg μ₀ / μ₀) :=
          mul_pos hu.1 hSideA_bg
        rw [hinvY] at hposBG
        linarith [hf, hmulY, hnegX, hposBG]
    · -- Orientation B: F_reg u ≤ -log(γ_Y r) - u * log Xr.
      intro u hu
      have hf := hFreg_max u hu
      have hlogY : Real.log (γ_Y * r) ≤ Real.log (γ_Y * r₀) :=
        Real.log_le_log hγYr.1 (mul_le_mul_of_nonneg_left hrle hγY.le)
      have hinvY : Real.log (1 / (γ_Y * r₀)) = -Real.log (γ_Y * r₀) := by
        rw [Real.log_div one_ne_zero (mul_pos hγY hr₀.1).ne', Real.log_one, zero_sub]
      have hnegX : 0 ≤ -u * Real.log Xr :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu.1.le) (Real.log_neg hXr_pos hXr_lt).le
      linarith [hf, hlogY, hinvY, hnegX, hSideB]
  have hmem : (Xr, γ_Y * r) ∈ asymptoticRegion := by
    have h := hlogRegion.mem_asymptoticRegion hFreg_bound
    rwa [Real.exp_log hXr_pos, Real.exp_log hγYr.1] at h
  -- Strict descent slack: asymDenseCaseExponent θ₀ Xr (c_M r) (γ_Y r) r < F r.
  have hslack : asymDenseCaseExponent θ₀ Xr (c_M * r) (γ_Y * r) r < F r := by
    have h1θ : 0 < 1 + θ₀ := by linarith
    have hFbound := hF_tail r hr
    have hlr : Real.log (1 / r) = -Real.log r := by
      rw [Real.log_div one_ne_zero hrpos.ne', Real.log_one, zero_sub]
    rw [hlr] at hFbound
    have hlogM : Real.log (c_M * r) = Real.log c_M + Real.log r :=
      Real.log_mul hcM.ne' hrpos.ne'
    have hlogY : Real.log (γ_Y * r) = Real.log γ_Y + Real.log r :=
      Real.log_mul hγY.ne' hrpos.ne'
    have hAr : A_sum * r ^ 2 ≤ A_sum * r₀ * r := by
      have h1 : A_sum * r * r ≤ A_sum * r₀ * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrle hAnonn) hrpos.le
      linarith [show A_sum * r ^ 2 = A_sum * r * r by ring]
    have hnum :
        (θ₀ * Real.log Xr + r * Real.log (c_M * r) + θ₀ * r * Real.log (γ_Y * r)) / (1 + θ₀) +
          F r ≥
        (1 + s₀ - A_sum * r₀ - (θ₀ * E₂ + c₂) / (1 + θ₀) +
          (θ₀ * Real.log γ_Y + Real.log c_M) / (1 + θ₀)) * r := by
      have hXterm : -(θ₀ * E₂ + c₂) * r ≤ θ₀ * Real.log Xr := by
        have h1 := mul_le_mul_of_nonneg_left hlogX_lo hθ₀.le
        have hθc : θ₀ * (-(E₂ + c₂ / θ₀) * r) = -(θ₀ * E₂ + c₂) * r := by
          field_simp [hθ₀.ne']
        linarith
      have hdiv_step :
          (-(θ₀ * E₂ + c₂) * r + r * (Real.log c_M + Real.log r) +
              θ₀ * r * (Real.log γ_Y + Real.log r)) / (1 + θ₀) ≤
            (θ₀ * Real.log Xr + r * Real.log (c_M * r) +
              θ₀ * r * Real.log (γ_Y * r)) / (1 + θ₀) := by
        rw [hlogM, hlogY]
        apply div_le_div_of_nonneg_right _ h1θ.le
        linarith
      have hident :
          (-(θ₀ * E₂ + c₂) * r + r * (Real.log c_M + Real.log r) +
              θ₀ * r * (Real.log γ_Y + Real.log r)) / (1 + θ₀) +
            (r * (-Real.log r) + (1 + s₀) * r - A_sum * r₀ * r) =
          (1 + s₀ - A_sum * r₀ - (θ₀ * E₂ + c₂) / (1 + θ₀) +
            (θ₀ * Real.log γ_Y + Real.log c_M) / (1 + θ₀)) * r := by
        field_simp [h1θ.ne']
        ring
      linarith
    rw [asymDenseCaseExponent, neg_div]
    have hpos : 0 <
        (1 + s₀ - A_sum * r₀ - (θ₀ * E₂ + c₂) / (1 + θ₀) +
          (θ₀ * Real.log γ_Y + Real.log c_M) / (1 + θ₀)) * r :=
      mul_pos hK_tail hrpos
    linarith
  exact ⟨hDrpos, hcMr, ⟨hXr_pos, hXr_lt⟩, hγYr, hmem, hslack⟩

/-! ## Section 5: Log-Affine Frontier Chords and Exact 8-Corner Concavity -/

/-- The conservative cell objective `Ψ(λ, M, w)` from `PROOF.md` Theorem 5.1. -/
noncomputable def cellPsi (F : ℝ → ℝ) (s_lo α β r M w : ℝ) : ℝ :=
  F r + w * ((1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) + r * α) +
    (1 - w) * ((1 + r * β) * Real.log (1 - M) + r * Real.log M)

private theorem inv_one_sub_concave_step {M₁ M₂ t : ℝ}
    (hM₁ : M₁ < 1) (hM₂ : M₂ < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    -((1 - ((1 - t) * M₁ + t * M₂))⁻¹) ≥
      (1 - t) * (-(1 - M₁)⁻¹) + t * (-(1 - M₂)⁻¹) := by
  let u : ℝ := 1 - M₁
  let v : ℝ := 1 - M₂
  have hu : 0 < u := sub_pos.mpr hM₁
  have hv : 0 < v := sub_pos.mpr hM₂
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have huv_eq : 1 - ((1 - t) * M₁ + t * M₂) = (1 - t) * u + t * v := by dsimp [u, v]; ring
  have huv : 0 < (1 - t) * u + t * v := by
    by_cases ht0 : t = 0
    · subst ht0; simpa using hu
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith
  rw [huv_eq]
  change (1 - t) * (-u⁻¹) + t * (-v⁻¹) ≤ -((1 - t) * u + t * v)⁻¹
  have hineq : ((1 - t) * u + t * v)⁻¹ ≤ (1 - t) * u⁻¹ + t * v⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
    have hrhs : (1 - t) * (1 / u) + t * (1 / v) = ((1 - t) * v + t * u) / (u * v) := by
      field_simp [hu.ne', hv.ne']
    rw [hrhs, div_le_div_iff₀ huv (mul_pos hu hv)]
    have ht0 : 0 ≤ t := ht.1
    have hsq : 0 ≤ (1 - t) * t * (u - v) ^ 2 := by positivity
    nlinarith
  linarith

private theorem log_concave_step {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * Real.log a + t * Real.log b ≤ Real.log ((1 - t) * a + t * b) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht0 : 0 ≤ t := ht.1
  let c : ℝ := (1 - t) * a + t * b
  have hc : 0 < c := by
    by_cases hteq : t = 0
    · subst hteq; dsimp [c]; simpa using ha
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hteq)
      dsimp [c]; nlinarith
  have h1 : Real.log a - Real.log c ≤ a / c - 1 := by
    simpa [Real.log_div ha.ne' hc.ne'] using Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h2 : Real.log b - Real.log c ≤ b / c - 1 := by
    simpa [Real.log_div hb.ne' hc.ne'] using Real.log_le_sub_one_of_pos (div_pos hb hc)
  have hsum : (1 - t) * (a / c - 1) + t * (b / c - 1) = 0 := by
    have hnum : (1 - t) * a + t * b = c := rfl
    calc
      (1 - t) * (a / c - 1) + t * (b / c - 1)
        = ((1 - t) * a + t * b) / c - 1 := by ring
      _ = c / c - 1 := by rw [hnum]
      _ = 0 := by rw [div_self hc.ne', sub_self]
  nlinarith

private theorem cellPsi_ge_min_M {F : ℝ → ℝ} {s_lo α β r M_lo M_hi M w : ℝ}
    (hs_lo : 0 < s_lo) (hr : 0 < r)
    (h1rβ : 0 ≤ 1 + r * β)
    (hw : w ∈ Icc (0 : ℝ) 1)
    (hMlo : M_lo ∈ Ioo (0 : ℝ) 1) (hMhi : M_hi ∈ Ioo (0 : ℝ) 1)
    (hM : M ∈ Icc M_lo M_hi) :
    min (cellPsi F s_lo α β r M_lo w) (cellPsi F s_lo α β r M_hi w) ≤
      cellPsi F s_lo α β r M w := by
  by_cases heq : M_lo = M_hi
  · have hM' : M = M_lo := le_antisymm (by linarith [hM.2]) hM.1
    subst hM'; exact min_le_left _ _
  · have hlt : M_lo < M_hi := lt_of_le_of_ne (hM.1.trans hM.2) heq
    have hdiff : 0 < M_hi - M_lo := sub_pos.mpr hlt
    let t : ℝ := (M - M_lo) / (M_hi - M_lo)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hM.1) hdiff.le,
        (div_le_one hdiff).2 (by linarith [hM.2])⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hMeq : M = (1 - t) * M_lo + t * M_hi := by
      dsimp [t]; field_simp [hdiff.ne']; ring
    have h1Meq : 1 - M = (1 - t) * (1 - M_lo) + t * (1 - M_hi) := by
      rw [hMeq]; ring
    have hLp : Real.log (1 - Real.exp (-s_lo)) < 0 := by
      have h1 : 0 < 1 - Real.exp (-s_lo) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs_lo))
      exact Real.log_neg h1 (by linarith [Real.exp_pos (-s_lo)])
    have hinv :
        (1 - t) * (-(1 - M_lo)⁻¹) + t * (-(1 - M_hi)⁻¹) ≤ -(1 - M)⁻¹ := by
      rw [hMeq]; exact inv_one_sub_concave_step hMlo.2 hMhi.2 ht
    have hlogM :
        (1 - t) * Real.log M_lo + t * Real.log M_hi ≤ Real.log M := by
      rw [hMeq]; exact log_concave_step hMlo.1 hMhi.1 ht
    have hlog1M :
        (1 - t) * Real.log (1 - M_lo) + t * Real.log (1 - M_hi) ≤ Real.log (1 - M) := by
      rw [h1Meq]; exact log_concave_step (sub_pos.mpr hMlo.2) (sub_pos.mpr hMhi.2) ht
    have hterm1 :
        (1 - t) * (w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M_lo))) +
          t * (w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M_hi))) ≤
          w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) := by
      have hc : 0 ≤ w * (1 + r * β) * (-Real.log (1 - Real.exp (-s_lo))) :=
        mul_nonneg (mul_nonneg hw.1 h1rβ) (neg_nonneg.mpr hLp.le)
      have hmul := mul_le_mul_of_nonneg_left hinv hc
      have hL_eq :
          w * (1 + r * β) * (-Real.log (1 - Real.exp (-s_lo))) *
              ((1 - t) * (-(1 - M_lo)⁻¹) + t * (-(1 - M_hi)⁻¹)) =
            (1 - t) * (w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M_lo))) +
              t * (w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M_hi))) := by
        simp only [div_eq_mul_inv]; ring
      have hR_eq :
          w * (1 + r * β) * (-Real.log (1 - Real.exp (-s_lo))) * (-(1 - M)⁻¹) =
            w * (1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) := by
        simp only [div_eq_mul_inv]; ring
      linarith
    have hterm2 :
        (1 - t) * ((1 - w) * (1 + r * β) * Real.log (1 - M_lo)) +
          t * ((1 - w) * (1 + r * β) * Real.log (1 - M_hi)) ≤
          (1 - w) * (1 + r * β) * Real.log (1 - M) := by
      have hc : 0 ≤ (1 - w) * (1 + r * β) := mul_nonneg (sub_nonneg.mpr hw.2) h1rβ
      have := mul_le_mul_of_nonneg_left hlog1M hc
      linarith
    have hterm3 :
        (1 - t) * ((1 - w) * r * Real.log M_lo) +
          t * ((1 - w) * r * Real.log M_hi) ≤
          (1 - w) * r * Real.log M := by
      have hc : 0 ≤ (1 - w) * r := mul_nonneg (sub_nonneg.mpr hw.2) hr.le
      have := mul_le_mul_of_nonneg_left hlogM hc
      linarith
    have hcomb :
        (1 - t) * cellPsi F s_lo α β r M_lo w + t * cellPsi F s_lo α β r M_hi w ≤
          cellPsi F s_lo α β r M w := by
      unfold cellPsi
      linarith
    have hmin_le :
        min (cellPsi F s_lo α β r M_lo w) (cellPsi F s_lo α β r M_hi w) ≤
          (1 - t) * cellPsi F s_lo α β r M_lo w + t * cellPsi F s_lo α β r M_hi w := by
      have ht0 : 0 ≤ t := ht.1
      have h1 := min_le_left (cellPsi F s_lo α β r M_lo w) (cellPsi F s_lo α β r M_hi w)
      have h2 := min_le_right (cellPsi F s_lo α β r M_lo w) (cellPsi F s_lo α β r M_hi w)
      nlinarith
    exact hmin_le.trans hcomb

private theorem cellPsi_ge_min_w {F : ℝ → ℝ} {s_lo α β r M w_lo w_hi w : ℝ}
    (hw : w ∈ Icc w_lo w_hi) :
    min (cellPsi F s_lo α β r M w_lo) (cellPsi F s_lo α β r M w_hi) ≤
      cellPsi F s_lo α β r M w := by
  by_cases heq : w_lo = w_hi
  · have hw' : w = w_lo := le_antisymm (by linarith [hw.2]) hw.1
    subst hw'; exact min_le_left _ _
  · have hdiff : 0 < w_hi - w_lo := sub_pos.mpr (lt_of_le_of_ne (hw.1.trans hw.2) heq)
    let t : ℝ := (w - w_lo) / (w_hi - w_lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw.1) hdiff.le
    have ht1 : t ≤ 1 := (div_le_one hdiff).2 (by linarith [hw.2])
    have hweq : w = (1 - t) * w_lo + t * w_hi := by dsimp [t]; field_simp [hdiff.ne']; ring
    have haff :
        cellPsi F s_lo α β r M w =
          (1 - t) * cellPsi F s_lo α β r M w_lo + t * cellPsi F s_lo α β r M w_hi := by
      unfold cellPsi; rw [hweq]; ring
    rw [haff]
    have h1 := min_le_left (cellPsi F s_lo α β r M w_lo) (cellPsi F s_lo α β r M w_hi)
    have h2 := min_le_right (cellPsi F s_lo α β r M w_lo) (cellPsi F s_lo α β r M w_hi)
    nlinarith

private theorem cellPsi_ge_min_r {F : ℝ → ℝ} {s_lo α β r_a r_b r M w : ℝ}
    (hconcave : ConcaveOn ℝ (Ioc (0 : ℝ) 1) F)
    (hra : r_a ∈ Ioc (0 : ℝ) 1) (hrb : r_b ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Icc r_a r_b) :
    min (cellPsi F s_lo α β r_a M w) (cellPsi F s_lo α β r_b M w) ≤
      cellPsi F s_lo α β r M w := by
  by_cases heq : r_a = r_b
  · have hr' : r = r_a := le_antisymm (by linarith [hr.2]) hr.1
    subst hr'; exact min_le_left _ _
  · have hdiff : 0 < r_b - r_a := sub_pos.mpr (lt_of_le_of_ne (hr.1.trans hr.2) heq)
    let t : ℝ := (r - r_a) / (r_b - r_a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hdiff.le
    have ht1 : t ≤ 1 := (div_le_one hdiff).2 (by linarith [hr.2])
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hreq : r = (1 - t) * r_a + t * r_b := by dsimp [t]; field_simp [hdiff.ne']; ring
    have hFconc : (1 - t) * F r_a + t * F r_b ≤ F r := by
      rw [hreq]
      simpa [smul_eq_mul] using hconcave.2 hra hrb h1t ht0 (by ring)
    have hcomb :
        (1 - t) * cellPsi F s_lo α β r_a M w + t * cellPsi F s_lo α β r_b M w ≤
          cellPsi F s_lo α β r M w := by
      unfold cellPsi
      have haff :
          (1 - t) * (w * ((1 + r_a * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) + r_a * α) +
              (1 - w) * ((1 + r_a * β) * Real.log (1 - M) + r_a * Real.log M)) +
            t * (w * ((1 + r_b * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) + r_b * α) +
              (1 - w) * ((1 + r_b * β) * Real.log (1 - M) + r_b * Real.log M)) =
          w * ((1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M)) + r * α) +
            (1 - w) * ((1 + r * β) * Real.log (1 - M) + r * Real.log M) := by
        rw [hreq]; ring
      linarith
    have h1 := min_le_left (cellPsi F s_lo α β r_a M w) (cellPsi F s_lo α β r_b M w)
    have h2 := min_le_right (cellPsi F s_lo α β r_a M w) (cellPsi F s_lo α β r_b M w)
    nlinarith

/-- **Theorem 5.1 (Log-Affine Chord Containment & Exact 8-Corner Concavity Bound):**
On any mesh cell `[r_a, r_b] ⊆ (0, 1]` where `F` is concave and `D r ≥ s_lo > 0`,
`M r ∈ [M_lo, M_hi] ⊂ (0, 1)`, `Θ r > 0` with `w r := Θ r / (1 + Θ r) ∈ [w_lo, w_hi]`,
and the log-affine chord `Y r := exp (α + β * log (X r))` satisfies:
- `β ≤ 0` and `0 ≤ 1 + r_b * β`,
- `log (X r) ∈ [L₁, L₂]` with `L₂ < 0`,
- both chord endpoints `(L₁, α + β L₁)` and `(L₂, α + β L₂)` belong to `𝓛(F_reg)`,
- `cellPsi F s_lo α β r' M' w' > 0` at all 8 corners
  `(r', M', w') ∈ {r_a, r_b} × {M_lo, M_hi} × {w_lo, w_hi}`,
then for **every** `r ∈ [r_a, r_b]`, `X r ∈ (0, 1)`, `Y r ∈ (0, 1)`,
`(X r, Y r) ∈ asymptoticRegion`, and `asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r`. -/
theorem logAffineChord_eightCorner_cert
    {F D M Θ F_reg : ℝ → ℝ}
    {r_a r_b s_lo M_lo M_hi w_lo w_hi L₁ L₂ α β : ℝ}
    (hFreg : UniformRamseyExpBound F_reg)
    (hconcave : ConcaveOn ℝ (Ioc (0 : ℝ) 1) F)
    (hra : r_a ∈ Ioc (0 : ℝ) 1) (hrb : r_b ∈ Ioc (0 : ℝ) 1)
    (hs_lo : 0 < s_lo)
    (hMlo : M_lo ∈ Ioo (0 : ℝ) 1) (hMhi : M_hi ∈ Ioo (0 : ℝ) 1)
    (hw_lo : 0 ≤ w_lo) (hw_hi : w_hi ≤ 1)
    (hβ : β ≤ 0) (h1rbβ : 0 ≤ 1 + r_b * β)
    (hEnd1 : InTwoSidedLogRegion F_reg L₁ (α + β * L₁))
    (hEnd2 : InTwoSidedLogRegion F_reg L₂ (α + β * L₂))
    (h8 : ∀ r' ∈ ({r_a, r_b} : Set ℝ), ∀ M' ∈ ({M_lo, M_hi} : Set ℝ),
      ∀ w' ∈ ({w_lo, w_hi} : Set ℝ), 0 < cellPsi F s_lo α β r' M' w')
    {r : ℝ} (hr : r ∈ Icc r_a r_b)
    (hDr : s_lo ≤ D r)
    (hMr : M r ∈ Icc M_lo M_hi)
    (hΘr : 0 < Θ r)
    (hwr : Θ r / (1 + Θ r) ∈ Icc w_lo w_hi)
    (hlogX_box :
      Real.log ((1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r)) ∈
        Icc L₁ L₂) :
    let Xr := (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r)
    let Yr := Real.exp (α + β * Real.log Xr)
    Xr ∈ Ioo (0 : ℝ) 1 ∧ Yr ∈ Ioo (0 : ℝ) 1 ∧
      (Xr, Yr) ∈ asymptoticRegion ∧
      asymDenseCaseExponent (Θ r) Xr (M r) Yr r < F r := by
  dsimp only
  let Xr := (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r)
  let Yr := Real.exp (α + β * Real.log Xr)
  let w : ℝ := Θ r / (1 + Θ r)
  have hrpos : 0 < r := hra.1.trans_le hr.1
  have hDpos : 0 < D r := hs_lo.trans_le hDr
  have hMr_unit : M r ∈ Ioo (0 : ℝ) 1 := ⟨hMlo.1.trans_le hMr.1, hMr.2.trans_lt hMhi.2⟩
  have h1Mr : 0 < 1 - M r := sub_pos.mpr hMr_unit.2
  have h1p : 0 < 1 - Real.exp (-D r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hDpos))
  have h1p_lt : 1 - Real.exp (-D r) < 1 := by linarith [Real.exp_pos (-D r)]
  have hXr_pos : 0 < Xr :=
    mul_pos (Real.rpow_pos_of_pos h1p _) (Real.rpow_pos_of_pos h1Mr _)
  have hXr_lt : Xr < 1 := by
    have h1 : (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) < 1 :=
      Real.rpow_lt_one h1p.le h1p_lt (by positivity)
    have h2 : (1 - M r) ^ (1 / Θ r) < 1 :=
      Real.rpow_lt_one h1Mr.le (by linarith [hMr_unit.1]) (by positivity)
    exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos h1Mr _)).trans
      (by simpa using h2)
  -- Step 1: Log-affine chord containment in 𝓛(F_reg).
  have hlogRegion : InTwoSidedLogRegion F_reg (Real.log Xr) (α + β * Real.log Xr) := by
    by_cases hL : L₁ = L₂
    · have hEq : Real.log Xr = L₁ := le_antisymm (by linarith [hlogX_box.2]) hlogX_box.1
      simpa [hEq] using hEnd1
    · have hdiff : 0 < L₂ - L₁ := sub_pos.mpr (lt_of_le_of_ne (hlogX_box.1.trans hlogX_box.2) hL)
      let t : ℝ := (Real.log Xr - L₁) / (L₂ - L₁)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hlogX_box.1) hdiff.le,
          (div_le_one hdiff).2 (by linarith [hlogX_box.2])⟩
      have hconv := hEnd1.convex hEnd2 ht
      have hxEq : (1 - t) * L₁ + t * L₂ = Real.log Xr := by
        dsimp [t]; field_simp [hdiff.ne']; ring
      have hyEq : (1 - t) * (α + β * L₁) + t * (α + β * L₂) = α + β * Real.log Xr := by
        calc
          (1 - t) * (α + β * L₁) + t * (α + β * L₂) =
              α + β * ((1 - t) * L₁ + t * L₂) := by ring
          _ = α + β * Real.log Xr := by rw [hxEq]
      rwa [hxEq, hyEq] at hconv
  have hYr_unit : Yr ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hlogRegion.2.1⟩
  have hmem : (Xr, Yr) ∈ asymptoticRegion := by
    have h := hlogRegion.mem_asymptoticRegion hFreg
    rwa [Real.exp_log hXr_pos] at h
  -- Step 2: 8-corner concavity bound cellPsi > 0 implies strict descent slack.
  have h1rβ : 0 ≤ 1 + r * β := by nlinarith [hr.2, hβ]
  have hw_unit : w ∈ Icc (0 : ℝ) 1 := ⟨hw_lo.trans hwr.1, hwr.2.trans hw_hi⟩
  have hPsi_pos : 0 < cellPsi F s_lo α β r (M r) w := by
    have hcorner_w : ∀ r' ∈ ({r_a, r_b} : Set ℝ), ∀ M' ∈ ({M_lo, M_hi} : Set ℝ),
        0 < cellPsi F s_lo α β r' M' w := fun r' hr' M' hM' =>
      lt_of_lt_of_le
        (lt_min (h8 r' hr' M' hM' w_lo (Or.inl rfl)) (h8 r' hr' M' hM' w_hi (Or.inr rfl)))
        (cellPsi_ge_min_w hwr)
    have hcorner_rw : ∀ M' ∈ ({M_lo, M_hi} : Set ℝ),
        0 < cellPsi F s_lo α β r M' w := fun M' hM' =>
      lt_of_lt_of_le
        (lt_min (hcorner_w r_a (Or.inl rfl) M' hM') (hcorner_w r_b (Or.inr rfl) M' hM'))
        (cellPsi_ge_min_r hconcave hra hrb hr)
    exact lt_of_lt_of_le
      (lt_min (hcorner_rw M_lo (Or.inl rfl)) (hcorner_rw M_hi (Or.inr rfl)))
      (cellPsi_ge_min_M hs_lo hrpos h1rβ hw_unit hMlo hMhi hMr)
  have hslack : asymDenseCaseExponent (Θ r) Xr (M r) Yr r < F r := by
    have h1θ : 0 < 1 + Θ r := by linarith
    have hlogX :
        Real.log Xr = Real.log (1 - Real.exp (-D r)) / (1 - M r) +
          Real.log (1 - M r) / Θ r := by
      dsimp [Xr]
      rw [Real.log_mul (Real.rpow_pos_of_pos h1p _).ne' (Real.rpow_pos_of_pos h1Mr _).ne',
        Real.log_rpow h1p, Real.log_rpow h1Mr]
      ring
    have hlogY : Real.log Yr = α + β * Real.log Xr := Real.log_exp _
    have hlogp_mono : Real.log (1 - Real.exp (-s_lo)) ≤ Real.log (1 - Real.exp (-D r)) := by
      apply Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs_lo)))
      have : Real.exp (-D r) ≤ Real.exp (-s_lo) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hpsi_ge :
        cellPsi F s_lo α β r (M r) w ≤
          F r - asymDenseCaseExponent (Θ r) Xr (M r) Yr r := by
      have hdiff_eq :
          F r - asymDenseCaseExponent (Θ r) Xr (M r) Yr r =
            F r + w * ((1 + r * β) * (Real.log (1 - Real.exp (-D r)) / (1 - M r)) + r * α) +
              (1 - w) * ((1 + r * β) * Real.log (1 - M r) + r * Real.log (M r)) := by
        unfold asymDenseCaseExponent
        rw [hlogY, hlogX]
        dsimp [w]
        field_simp [h1θ.ne', hΘr.ne', h1Mr.ne']
        ring
      rw [hdiff_eq]
      unfold cellPsi
      have hterm :
          w * ((1 + r * β) * (Real.log (1 - Real.exp (-s_lo)) / (1 - M r))) ≤
            w * ((1 + r * β) * (Real.log (1 - Real.exp (-D r)) / (1 - M r))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hlogp_mono h1Mr.le) h1rβ)
          hw_unit.1
      linarith
    linarith
  exact ⟨⟨hXr_pos, hXr_lt⟩, hYr_unit, hmem, hslack⟩

/-! ## Master Stage Assembly Theorem -/

/-- **Master Certified Stage Assembly:**
Given a concave differentiable candidate rate function `F` with continuous positive
derivative `D` on `(0, 1]`, if the analytic tail `(0, λ₀]` and the body `[λ₀, 1]`
are both certified with pointwise witnesses `(M, Θ, Y)` (e.g. via `analytic_tail_asymDescent`
and finitely many `logAffineChord_eightCorner_cert` cells), then `F` yields a
`UniformRamseyExpBound F` and diagonal bound `limsup R(k,k)^(1/k) ≤ exp(F 1)`. -/
theorem bootstrap_stage_of_tail_and_body
    {F D M Θ X Y : ℝ → ℝ} {r₀ : ℝ}
    (_hr₀ : r₀ ∈ Ioc (0 : ℝ) 1)
    (hderiv : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt F (D r) r)
    (hDcont : ContinuousOn D (Ioc (0 : ℝ) 1))
    (hFnonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hDpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < D r)
    (hΘpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < Θ r)
    (hM : ∀ r ∈ Ioc (0 : ℝ) 1, M r ∈ Ioo (0 : ℝ) 1)
    (hXeq : ∀ r ∈ Ioc (0 : ℝ) 1,
      X r = (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r))
    (htail : ∀ r ∈ Ioc (0 : ℝ) r₀,
      X r ∈ Ioo (0 : ℝ) 1 ∧ Y r ∈ Ioo (0 : ℝ) 1 ∧
        (X r, Y r) ∈ asymptoticRegion ∧
        asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r)
    (hbody : ∀ r ∈ Icc r₀ 1,
      X r ∈ Ioo (0 : ℝ) 1 ∧ Y r ∈ Ioo (0 : ℝ) 1 ∧
        (X r, Y r) ∈ asymptoticRegion ∧
        asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r) :
    UniformRamseyExpBound F ∧
      Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤
        Real.exp (F 1) := by
  have hall : ∀ r ∈ Ioc (0 : ℝ) 1,
      X r ∈ Ioo (0 : ℝ) 1 ∧ Y r ∈ Ioo (0 : ℝ) 1 ∧
        (X r, Y r) ∈ asymptoticRegion ∧
        asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r := by
    intro r hr
    by_cases hle : r ≤ r₀
    · exact htail r ⟨hr.1, hle⟩
    · exact hbody r ⟨(lt_of_not_ge hle).le, hr.2⟩
  have hbound : UniformRamseyExpBound F :=
    uniformRamseyExpBound_of_asymDescent hderiv hDcont hFnonneg hDpos hΘpos hM
      (fun r hr => (hall r hr).1)
      (fun r hr => (hall r hr).2.1)
      hXeq
      (fun r hr => (hall r hr).2.2.1)
      (fun r hr => (hall r hr).2.2.2)
  exact ⟨hbound, limsup_ramsey_root_le_exp_F1 hbound⟩

end RamseyLean
