import RamseyLean.AsymBook
import RamseyLean.Descent

/-!
# Asymmetric Balanced-Cut Corollary and Smooth Descent (`t:bookCor` & `t:general`)

This module lifts the asymmetric higher-moment book theorem
`Candidate.isGood_of_density_asym_card_product` (`|X| |Y|^θ`, `θ > 0`) to:
1. `exists_balanced_cut_density_ge`: every graph on `n ≥ 2` vertices contains
   disjoint subsets `X, Y` of equal cardinality `⌊n / 2⌋` with
   `redGraphDensity G ≤ redDensity G X Y` (proved by elementary double counting
   over `Finset.powersetCard`).
2. `asymRamseyBound_of_redDensity` (Generalized Theorem `t:bookCor`): every
   sufficiently large dense graph on `N ≥ x^(-θ/(1+θ) k) y^(-θ/(1+θ) ℓ) μ^(-1/(1+θ) ℓ)`
   vertices contains a red `K_k` or blue `K_ℓ`.
3. `asym_dense_case_uniform` (Generalized Claim `c:gen`) and
   `uniformRamseyExpBound_of_asymDescent` (Generalized Theorem `t:general`):
   uniform exponential Ramsey bounds for arbitrary positive exponent profiles
   `Θ : ℝ → ℝ` (as well as the constant-`θ` specialization `θ = 3 / 4`).
4. `limsup_ramsey_root_le_exp_F1`: converts `UniformRamseyExpBound F` directly
   into the diagonal Erdős Problem #77 upper bound
   `limsup_{k → ∞} R(k, k)^(1/k) ≤ exp (F 1)`.
-/

set_option autoImplicit false

namespace RamseyLean

open Filter Set Topology
open scoped Finset Topology

universe u

/-! ## Elementary balanced-cut averaging over `Finset.powersetCard` -/

private theorem card_powersetCard_filter_mem {W : Type u} [DecidableEq W]
    (S : Finset W) {a : W} (ha : a ∈ S) {m : ℕ} (hm : 1 ≤ m) :
    #((S.powersetCard m).filter (fun T => a ∈ T)) =
      Nat.choose (#S - 1) (m - 1) := by
  have hbij :
      #((S.erase a).powersetCard (m - 1)) =
        #((S.powersetCard m).filter (fun T => a ∈ T)) := by
    refine Finset.card_bij (fun U _ => insert a U) ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have haU : a ∉ U := fun hmem => (Finset.notMem_erase a S) (hU.1 hmem)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.mpr
        ⟨ha, hU.1.trans (Finset.erase_subset a S)⟩, ?_⟩, Finset.mem_insert_self a U⟩
      rw [Finset.card_insert_of_notMem haU, hU.2]
      omega
    · intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_powersetCard] at hU₁ hU₂
      have ha₁ : a ∉ U₁ := fun hmem => (Finset.notMem_erase a S) (hU₁.1 hmem)
      have ha₂ : a ∉ U₂ := fun hmem => (Finset.notMem_erase a S) (hU₂.1 hmem)
      have h1 := congrArg (fun T : Finset W => T.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.erase a, ?_, Finset.insert_erase hT.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase a hT.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

private theorem card_powersetCard_filter_mem_notMem {W : Type u} [DecidableEq W]
    (S : Finset W) {a b : W} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) :
    #((S.powersetCard m).filter (fun T => a ∈ T ∧ b ∉ T)) =
      Nat.choose (#S - 2) (m - 1) := by
  have heq :
      (S.powersetCard m).filter (fun T => a ∈ T ∧ b ∉ T) =
        ((S.erase b).powersetCard m).filter (fun T => a ∈ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [heq, card_powersetCard_filter_mem (S.erase b) (Finset.mem_erase.mpr ⟨hab, ha⟩) hm,
    Finset.card_erase_of_mem hb, Nat.sub_sub]

private theorem balanced_cut_choose_identity {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    n * (n - 1) * (Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)) =
      m * m * (Nat.choose n m * Nat.choose (n - m) m) := by
  have hfac1 : (m - 1).factorial * m = m.factorial := by
    rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
  have hfac2 : (n - m - 1).factorial * (n - m) = (n - m).factorial := by
    rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
  have hfac3 : (n - 2).factorial * (n - 1) = (n - 1).factorial := by
    have h1 : n - 2 = (n - 1) - 1 := by omega
    rw [h1, mul_comm]
    exact Nat.mul_factorial_pred (by omega)
  have hfac4 : (n - 1).factorial * n = n.factorial := by
    rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
  have hc1 : Nat.choose (n - 2) (m - 1) * (m - 1).factorial * (n - m - 1).factorial =
      (n - 2).factorial := by
    have hsub : n - 2 - (m - 1) = n - m - 1 := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ n - 2 by omega)
  have hc2 : Nat.choose (n - m - 1) (m - 1) * (m - 1).factorial * (n - 2 * m).factorial =
      (n - m - 1).factorial := by
    have hsub : n - m - 1 - (m - 1) = n - 2 * m := by omega
    simpa [hsub] using
      Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ n - m - 1 by omega)
  have hc3 : Nat.choose n m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
  have hc4 : Nat.choose (n - m) m * m.factorial * (n - 2 * m).factorial =
      (n - m).factorial := by
    have hsub : n - m - m = n - 2 * m := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show m ≤ n - m by omega)
  let K : ℕ :=
    (m - 1).factorial * (m - 1).factorial * (n - 2 * m).factorial *
      (n - m - 1).factorial * (n - m)
  have hKpos : 0 < K := by
    dsimp [K]
    have hnm : 0 < n - m := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) hnm
  apply Nat.eq_of_mul_eq_mul_right hKpos
  have hL :
      n * (n - 1) * (Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)) * K =
        n.factorial * (n - m).factorial := by
    dsimp [K]
    calc
      n * (n - 1) * (Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)) *
          ((m - 1).factorial * (m - 1).factorial * (n - 2 * m).factorial *
            (n - m - 1).factorial * (n - m))
        = (Nat.choose (n - 2) (m - 1) * (m - 1).factorial * (n - m - 1).factorial) *
            (n - 1) * n *
            ((Nat.choose (n - m - 1) (m - 1) * (m - 1).factorial * (n - 2 * m).factorial) *
              (n - m)) := by ring
      _ = (n - 2).factorial * (n - 1) * n * ((n - m - 1).factorial * (n - m)) := by
        rw [hc1, hc2]
      _ = (n - 1).factorial * n * (n - m).factorial := by rw [hfac3, hfac2]
      _ = n.factorial * (n - m).factorial := by rw [hfac4]
  have hR :
      m * m * (Nat.choose n m * Nat.choose (n - m) m) * K =
        n.factorial * (n - m).factorial := by
    dsimp [K]
    calc
      m * m * (Nat.choose n m * Nat.choose (n - m) m) *
          ((m - 1).factorial * (m - 1).factorial * (n - 2 * m).factorial *
            (n - m - 1).factorial * (n - m))
        = (Nat.choose n m * ((m - 1).factorial * m) * ((n - m - 1).factorial * (n - m))) *
            (Nat.choose (n - m) m * ((m - 1).factorial * m) * (n - 2 * m).factorial) := by ring
      _ = (Nat.choose n m * m.factorial * (n - m).factorial) *
            (Nat.choose (n - m) m * m.factorial * (n - 2 * m).factorial) := by
        rw [hfac1, hfac2]
      _ = n.factorial * (n - m).factorial := by rw [hc3, hc4]
  exact hL.trans hR.symm

private theorem redInteredgeCount_eq_double_sum
    {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (X Y : Finset W) :
    redInteredgeCount G X Y =
      ∑ u : W, ∑ v : W, if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0 := by
  rw [redInteredgeCount_eq_sum_card_neighborFinset_inter]
  have hinner : ∀ u : W,
      (if u ∈ X then #(G.neighborFinset u ∩ Y) else 0) =
        ∑ v : W, if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0 := by
    intro u
    by_cases hu : u ∈ X
    · simp only [hu, if_true, true_and]
      have hcard : #(G.neighborFinset u ∩ Y) =
          ∑ v : W, if v ∈ G.neighborFinset u ∩ Y then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp
      rw [hcard]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hadj : G.Adj u v <;> by_cases hv : v ∈ Y <;>
        simp [hadj, hv, SimpleGraph.mem_neighborFinset]
    · simp [hu]
  calc
    ∑ u ∈ X, #(G.neighborFinset u ∩ Y)
      = ∑ u : W, if u ∈ X then #(G.neighborFinset u ∩ Y) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext u; simp
    _ = ∑ u : W, ∑ v : W,
          if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun u _ => hinner u

/-- Balanced-cut averaging: every graph on `n ≥ 2` vertices has disjoint subsets
`X, Y` of size `⌊n / 2⌋` whose bipartite red density is at least the whole-graph
red density `redGraphDensity G`. -/
theorem exists_balanced_cut_density_ge
    {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card W) :
    ∃ X Y : Finset W,
      Disjoint X Y ∧ #X = Fintype.card W / 2 ∧ #Y = Fintype.card W / 2 ∧
      redGraphDensity G ≤ redDensity G X Y := by
  classical
  let n : ℕ := Fintype.card W
  let m : ℕ := n / 2
  have hm1 : 1 ≤ m := by dsimp [m, n]; omega
  have h2m : 2 * m ≤ n := by dsimp [m, n]; omega
  have hmn : m ≤ n := by omega
  have hmnm : m ≤ n - m := by omega
  let P : Finset (Finset W) := Finset.univ.powersetCard m
  let Q : Finset W → Finset (Finset W) := fun X => (Finset.univ \ X).powersetCard m
  have hcardP : #P = Nat.choose n m := by
    dsimp [P, n]; rw [Finset.card_powersetCard, Finset.card_univ]
  have hcardQ : ∀ X ∈ P, #(Q X) = Nat.choose (n - m) m := by
    intro X hX
    rw [Finset.mem_powersetCard] at hX
    dsimp [Q, n]
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, hX.2]
  have hpairCount : ∀ u v : W, u ≠ v →
      ∑ X ∈ P, ∑ Y ∈ Q X, (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) =
        Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1) := by
    intro u v huv
    have hinner : ∀ X ∈ P,
        ∑ Y ∈ Q X, (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) =
          if u ∈ X ∧ v ∉ X then Nat.choose (n - m - 1) (m - 1) else 0 := by
      intro X hX
      rw [Finset.mem_powersetCard] at hX
      by_cases hcond : u ∈ X ∧ v ∉ X
      · rw [if_pos hcond]
        have hvmem : v ∈ Finset.univ \ X :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hcond.2⟩
        have hsumY :
            ∑ Y ∈ Q X, (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) =
              #((Q X).filter (fun Y => v ∈ Y)) := by
          simp only [hcond.1, true_and, Finset.sum_boole, Nat.cast_id]
        rw [hsumY]
        have hcs : #(Finset.univ \ X) = n - m := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hX.2]
        simpa [Q, hcs] using card_powersetCard_filter_mem (Finset.univ \ X) hvmem hm1
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro Y hY
        rw [Finset.mem_powersetCard] at hY
        have hnot : ¬(u ∈ X ∧ v ∈ Y) := by
          intro h
          apply hcond
          refine ⟨h.1, ?_⟩
          exact (Finset.mem_sdiff.mp (hY.1 h.2)).2
        simp [hnot]
    calc
      ∑ X ∈ P, ∑ Y ∈ Q X, (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0)
        = ∑ X ∈ P, if u ∈ X ∧ v ∉ X then Nat.choose (n - m - 1) (m - 1) else 0 :=
          Finset.sum_congr rfl hinner
      _ = #(P.filter (fun X => u ∈ X ∧ v ∉ X)) * Nat.choose (n - m - 1) (m - 1) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      _ = Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1) := by
        have hP := card_powersetCard_filter_mem_notMem (Finset.univ : Finset W)
          (Finset.mem_univ u) (Finset.mem_univ v) huv hm1
        simpa [P, n, Finset.card_univ] using congrArg (· * Nat.choose (n - m - 1) (m - 1)) hP
  have htotalNat :
      ∑ X ∈ P, ∑ Y ∈ Q X, redInteredgeCount G X Y =
        (∑ u : W, G.degree u) *
          (Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)) := by
    have h1 :
        ∑ X ∈ P, ∑ Y ∈ Q X, redInteredgeCount G X Y =
          ∑ X ∈ P, ∑ Y ∈ Q X, ∑ u : W, ∑ v : W,
            if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
        redInteredgeCount_eq_double_sum G X Y
    rw [h1]
    have hswap :
        ∑ X ∈ P, ∑ Y ∈ Q X, ∑ u : W, ∑ v : W,
            (if G.Adj u v then (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) else 0) =
          ∑ u : W, ∑ v : W, ∑ X ∈ P, ∑ Y ∈ Q X,
            (if G.Adj u v then (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) else 0) := by
      calc
        _ = ∑ X ∈ P, ∑ u : W, ∑ Y ∈ Q X, ∑ v : W, _ :=
            Finset.sum_congr rfl fun X _ => Finset.sum_comm
        _ = ∑ u : W, ∑ X ∈ P, ∑ Y ∈ Q X, ∑ v : W, _ := Finset.sum_comm
        _ = ∑ u : W, ∑ X ∈ P, ∑ v : W, ∑ Y ∈ Q X, _ :=
            Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun X _ => Finset.sum_comm
        _ = ∑ u : W, ∑ v : W, ∑ X ∈ P, ∑ Y ∈ Q X, _ :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hswap]
    let C := Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)
    have hterm : ∀ u v : W,
        ∑ X ∈ P, ∑ Y ∈ Q X,
            (if G.Adj u v then (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) else 0) =
          if G.Adj u v then C else 0 := by
      intro u v
      by_cases hadj : G.Adj u v
      · simp only [hadj, if_true]
        exact hpairCount u v (G.ne_of_adj hadj)
      · simp [hadj]
    calc
      ∑ u : W, ∑ v : W, ∑ X ∈ P, ∑ Y ∈ Q X,
          (if G.Adj u v then (if u ∈ X ∧ v ∈ Y then (1 : ℕ) else 0) else 0)
        = ∑ u : W, ∑ v : W, if G.Adj u v then C else 0 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
      _ = ∑ u : W, G.degree u * C := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        congr 1
        rw [← G.card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      _ = (∑ u : W, G.degree u) * C := (Finset.sum_mul _ _ _).symm
  -- Convert the exact Nat count identity into the real density averaging identity.
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnm1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hmSq : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hmReal hmReal
  have hidR :
      (n : ℝ) * ((n : ℝ) - 1) *
          ((Nat.choose (n - 2) (m - 1) : ℝ) * (Nat.choose (n - m - 1) (m - 1) : ℝ)) =
        (m : ℝ) * (m : ℝ) *
          ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) := by
    have hnat := balanced_cut_choose_identity hm1 h2m
    have hcast : ((n * (n - 1) *
        (Nat.choose (n - 2) (m - 1) * Nat.choose (n - m - 1) (m - 1)) : ℕ) : ℝ) =
      ((m * m * (Nat.choose n m * Nat.choose (n - m) m) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    exact hcast
  have hsumDensity :
      ∑ X ∈ P, ∑ Y ∈ Q X, redDensity G X Y =
        ∑ X ∈ P, ∑ Y ∈ Q X, redGraphDensity G := by
    have hL :
        ∑ X ∈ P, ∑ Y ∈ Q X, redDensity G X Y =
          ((∑ X ∈ P, ∑ Y ∈ Q X, redInteredgeCount G X Y : ℕ) : ℝ) / ((m : ℝ) * (m : ℝ)) := by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro X hX
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro Y hY
      rw [Finset.mem_powersetCard] at hX hY
      rw [redDensity_eq_div, hX.2, hY.2]
    have hR :
        ∑ X ∈ P, ∑ Y ∈ Q X, redGraphDensity G =
          ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) * redGraphDensity G := by
      calc
        ∑ X ∈ P, ∑ Y ∈ Q X, redGraphDensity G
          = ∑ X ∈ P, ((Nat.choose (n - m) m : ℝ) * redGraphDensity G) := by
            apply Finset.sum_congr rfl
            intro X hX
            rw [Finset.sum_const, nsmul_eq_mul, hcardQ X hX]
        _ = (Nat.choose n m : ℝ) * ((Nat.choose (n - m) m : ℝ) * redGraphDensity G) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardP]
        _ = ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) * redGraphDensity G := by ring
    rw [hL, hR, htotalNat]
    unfold redGraphDensity
    push_cast
    change (∑ u : W, (G.degree u : ℝ)) *
        ((Nat.choose (n - 2) (m - 1) : ℝ) * (Nat.choose (n - m - 1) (m - 1) : ℝ)) /
          ((m : ℝ) * (m : ℝ)) =
      ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) *
        ((∑ u : W, (G.degree u : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)))
    rw [div_eq_iff hmSq.ne']
    have hmul :
        (∑ u : W, (G.degree u : ℝ)) *
            ((Nat.choose (n - 2) (m - 1) : ℝ) * (Nat.choose (n - m - 1) (m - 1) : ℝ)) *
            ((n : ℝ) * ((n : ℝ) - 1)) =
          ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) *
            (∑ u : W, (G.degree u : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      calc
        _ = (∑ u : W, (G.degree u : ℝ)) *
              ((n : ℝ) * ((n : ℝ) - 1) *
                ((Nat.choose (n - 2) (m - 1) : ℝ) *
                  (Nat.choose (n - m - 1) (m - 1) : ℝ))) := by ring
        _ = (∑ u : W, (G.degree u : ℝ)) *
              ((m : ℝ) * (m : ℝ) *
                ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ))) := by rw [hidR]
        _ = _ := by ring
    apply mul_right_cancel₀ hnm1.ne'
    rw [hmul]
    have hdiv : ((∑ u : W, (G.degree u : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) * ((n : ℝ) - 1)) = ∑ u : W, (G.degree u : ℝ) :=
      div_mul_cancel₀ _ hnm1.ne'
    calc
      ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) *
          (∑ u : W, (G.degree u : ℝ)) * ((m : ℝ) * (m : ℝ))
        = ((Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ)) *
            (((∑ u : W, (G.degree u : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
              ((n : ℝ) * ((n : ℝ) - 1))) * ((m : ℝ) * (m : ℝ)) := by rw [hdiv]
      _ = _ := by ring
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, hcardP]
    exact Nat.choose_pos hmn
  obtain ⟨X, hXP, hXavg⟩ := Finset.exists_le_of_sum_le hPne hsumDensity.ge
  have hQne : (Q X).Nonempty := by
    rw [← Finset.card_pos, hcardQ X hXP]
    exact Nat.choose_pos hmnm
  obtain ⟨Y, hYQ, hYavg⟩ := Finset.exists_le_of_sum_le hQne hXavg
  rw [Finset.mem_powersetCard] at hXP hYQ
  have hdisj : Disjoint X Y :=
    Finset.disjoint_left.mpr fun v hvX hvY => (Finset.mem_sdiff.mp (hYQ.1 hvY)).2 hvX
  exact ⟨X, Y, hdisj, hXP.2, hYQ.2, hYavg⟩

/-! ## Generalized Theorem `t:bookCor` -/

/-- The order threshold in generalized Theorem `t:bookCor`:
`(x^(-θ k) y^(-θ ℓ) μ^(-ℓ))^(1 / (1 + θ))`. -/
noncomputable def asymBookCorThreshold (θ x μ y : ℝ) (k ℓ : ℕ) : ℝ :=
  (((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ) ^ ((1 + θ)⁻¹)

/-- The asymmetric dense-case exponential rate at ratio `r = ℓ / k` and exponent `θ`:
`-(θ log x + r log μ + θ r log y) / (1 + θ)`. -/
noncomputable def asymDenseCaseExponent (θ x μ y r : ℝ) : ℝ :=
  -(θ * Real.log x + r * Real.log μ + θ * r * Real.log y) / (1 + θ)

private theorem asymBookCorThreshold_rpow
    {θ x μ y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hμ : 0 < μ) (hy : 0 < y) (k ℓ : ℕ) :
    asymBookCorThreshold θ x μ y k ℓ ^ (1 + θ) =
      ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ := by
  have hbase : 0 ≤ ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ :=
    mul_nonneg
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hx θ).le) _)
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hy θ).le) _))
      (pow_nonneg (inv_nonneg.mpr hμ.le) _)
  have h1θ : (1 + θ : ℝ) ≠ 0 := by linarith
  rw [asymBookCorThreshold, ← Real.rpow_mul hbase, inv_mul_cancel₀ h1θ, Real.rpow_one]

private theorem asym_exp_neg_log_mul_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-Real.log x * (n : ℝ)) = (x⁻¹) ^ n := by
  rw [show -Real.log x * (n : ℝ) = (n : ℝ) * (-Real.log x) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log hx]

private theorem asymBookCorThreshold_eq_exp
    {θ x μ y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hμ : 0 < μ) (hy : 0 < y)
    {k ℓ : ℕ} (hk : 0 < k) :
    asymBookCorThreshold θ x μ y k ℓ =
      Real.exp (asymDenseCaseExponent θ x μ y ((ℓ : ℝ) / (k : ℝ)) * (k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1θ : 0 < 1 + θ := by linarith
  have hbasePos : 0 < ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ :=
    mul_pos
      (mul_pos (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hx θ)) _)
        (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hy θ)) _))
      (pow_pos (inv_pos.mpr hμ) _)
  have hpowEq :
      Real.exp (asymDenseCaseExponent θ x μ y ((ℓ : ℝ) / (k : ℝ)) * (k : ℝ)) ^ (1 + θ) =
        ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ := by
    rw [← Real.exp_mul,
      ← asym_exp_neg_log_mul_nat (Real.rpow_pos_of_pos hx θ) k,
      ← asym_exp_neg_log_mul_nat (Real.rpow_pos_of_pos hy θ) ℓ,
      ← asym_exp_neg_log_mul_nat hμ ℓ,
      ← Real.exp_add, ← Real.exp_add,
      Real.log_rpow hx, Real.log_rpow hy]
    congr 1
    dsimp [asymDenseCaseExponent]
    field_simp [hk', h1θ.ne']
    ring
  rw [asymBookCorThreshold, ← hpowEq, ← Real.rpow_mul (Real.exp_pos _).le,
    mul_inv_cancel₀ h1θ.ne', Real.rpow_one]

private theorem asym_exists_region_slack
    {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hregion : (x, y) ∈ asymptoticRegionInterior) :
    ∃ y₀ : ℝ, y₀ ∈ Ioo y 1 ∧ (x, y₀) ∈ asymptoticRegionInterior := by
  let g : ℝ → ℝ × ℝ := fun q => (x, q)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hnear : {q : ℝ | g q ∈ asymptoticRegionInterior ∧ q < 1} ∈ nhds y := by
    filter_upwards [hg.continuousAt.eventually_mem
        (isOpen_interior.mem_nhds (by simpa [asymptoticRegionInterior, g] using hregion)),
      Iio_mem_nhds hy.2] with q hq hqone
    exact ⟨hq, hqone⟩
  have hyclosure : y ∈ closure (Ioi y) := by
    rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  rcases (mem_closure_iff_nhds.mp hyclosure) _ hnear with ⟨y₀, hy₀, hylt⟩
  exact ⟨y₀, ⟨hylt, hy₀.2⟩, by simpa [g] using hy₀.1⟩

private theorem asym_exists_density_slack
    {θ μ x p : ℝ} (hθ : 0 < θ) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hxstrict : x ^ θ < p ^ (θ / (1 - μ)) * (1 - μ)) :
    ∃ p₀ : ℝ, p₀ ∈ Ioo (0 : ℝ) p ∧ x ^ θ < p₀ ^ (θ / (1 - μ)) * (1 - μ) := by
  let a : ℝ := θ / (1 - μ)
  have ha : 0 ≤ a := div_nonneg hθ.le (sub_nonneg.mpr hμ.2.le)
  have hf : Continuous (fun q : ℝ => q ^ a * (1 - μ)) :=
    (Real.continuous_rpow_const ha).mul continuous_const
  have hnear : {q : ℝ | x ^ θ < q ^ a * (1 - μ) ∧ 0 < q} ∈ nhds p := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hxstrict),
      Ioi_mem_nhds hp.1] with q hq hqpos
    exact ⟨hq, hqpos⟩
  have hpclosure : p ∈ closure (Iio p) := by
    rw [closure_Iio]; exact mem_Iic.mpr le_rfl
  rcases (mem_closure_iff_nhds.mp hpclosure) _ hnear with ⟨p₀, hp₀, hp₀lt⟩
  exact ⟨p₀, ⟨hp₀.2, hp₀lt⟩, by simpa [a] using hp₀.1⟩

/-- **Generalized Theorem `t:bookCor` (Asymmetric Dense-Graph Ramsey Bound)**:
For every `θ > 0` and `(μ, x, y, p) ∈ (0,1)^4` with
`x ^ θ < p ^ (θ / (1 - μ)) * (1 - μ)` and `(x, y) ∈ asymptoticRegionInterior`,
there exists `L₀` such that every graph of order
`N ≥ asymBookCorThreshold θ x μ y k ℓ` with `ℓ ≥ L₀` and red edge density `≥ p`
contains a red `K_k` or a blue `K_ℓ`. -/
theorem asymRamseyBound_of_redDensity
    {θ μ x y p : ℝ}
    (hθ : 0 < θ)
    (hμ : μ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hxstrict : x ^ θ < p ^ (θ / (1 - μ)) * (1 - μ))
    (hregion : (x, y) ∈ asymptoticRegionInterior) :
    ∃ L₀ : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {G : SimpleGraph W} [DecidableRel G.Adj] {k ℓ : ℕ},
      0 < k → 0 < ℓ → L₀ ≤ ℓ →
      asymBookCorThreshold θ x μ y k ℓ ≤ Fintype.card W →
      p ≤ redGraphDensity G →
      hasRedClique G Finset.univ k ∨ hasBlueClique G Finset.univ ℓ := by
  classical
  obtain ⟨y₀, hy₀, hregion₀⟩ := asym_exists_region_slack hy hregion
  have hy₀unit : y₀ ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans hy₀.1, hy₀.2⟩
  obtain ⟨Lbook, hbook⟩ :=
    Candidate.isGood_of_density_asym_card_product hθ hμ hx hy₀unit hp hxstrict hregion₀
  have hratio : 1 < (y₀ / y) ^ θ :=
    Real.one_lt_rpow ((one_lt_div hy.1).mpr hy₀.1) hθ
  obtain ⟨Lratio, hLratio⟩ : ∃ Lratio : ℕ, ∀ ℓ ≥ Lratio,
      (3 : ℝ) ^ (1 + θ) ≤ ((y₀ / y) ^ θ) ^ ℓ :=
    eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_ge_atTop ((3 : ℝ) ^ (1 + θ)))
  have hyinv : 1 < (y ^ θ)⁻¹ :=
    (one_lt_inv₀ (Real.rpow_pos_of_pos hy.1 θ)).mpr (Real.rpow_lt_one hy.1.le hy.2 hθ)
  obtain ⟨Lsize, hLsize⟩ : ∃ Lsize : ℕ, ∀ ℓ ≥ Lsize,
      (4 : ℝ) ^ (1 + θ) ≤ ((y ^ θ)⁻¹) ^ ℓ :=
    eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hyinv).eventually_ge_atTop ((4 : ℝ) ^ (1 + θ)))
  refine ⟨max Lbook (max Lratio Lsize), ?_⟩
  intro W instF instEq G instAdj k ℓ hk hℓ hL horder hdensity
  have hLbook : Lbook ≤ ℓ := (le_max_left _ _).trans hL
  have hLratio' : Lratio ≤ ℓ :=
    (le_max_left Lratio Lsize).trans ((le_max_right Lbook _).trans hL)
  have hLsize' : Lsize ≤ ℓ :=
    (le_max_right Lratio Lsize).trans ((le_max_right Lbook _).trans hL)
  have h1θ : 0 < 1 + θ := by linarith
  let P : ℝ := ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ
  let P₀ : ℝ := ((x ^ θ)⁻¹) ^ k * ((y₀ ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ
  have hxinv : 1 ≤ (x ^ θ)⁻¹ :=
    ((one_lt_inv₀ (Real.rpow_pos_of_pos hx.1 θ)).mpr (Real.rpow_lt_one hx.1.le hx.2 hθ)).le
  have hμinv : 1 ≤ μ⁻¹ := ((one_lt_inv₀ hμ.1).mpr hμ.2).le
  have hPfour : (4 : ℝ) ^ (1 + θ) ≤ P := by
    calc
      (4 : ℝ) ^ (1 + θ) ≤ ((y ^ θ)⁻¹) ^ ℓ := hLsize ℓ hLsize'
      _ = 1 * ((y ^ θ)⁻¹) ^ ℓ * 1 := by ring
      _ ≤ ((x ^ θ)⁻¹) ^ k * ((y ^ θ)⁻¹) ^ ℓ * (μ⁻¹) ^ ℓ := by
        gcongr
        · exact one_le_pow₀ hxinv
        · exact one_le_pow₀ hμinv
      _ = P := rfl
  have hPpow : P ≤ (Fintype.card W : ℝ) ^ (1 + θ) := by
    dsimp [P]
    rw [← asymBookCorThreshold_rpow hθ hx.1 hμ.1 hy.1 k ℓ]
    have hT0 : 0 ≤ asymBookCorThreshold θ x μ y k ℓ :=
      Real.rpow_nonneg (mul_nonneg
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hx.1 θ).le) _)
          (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hy.1 θ).le) _))
        (pow_nonneg (inv_nonneg.mpr hμ.1.le) _)) _
    exact Real.rpow_le_rpow hT0 horder h1θ.le
  have h4leNReal : (4 : ℝ) ≤ (Fintype.card W : ℝ) := by
    have h4pow : (4 : ℝ) ^ (1 + θ) ≤ (Fintype.card W : ℝ) ^ (1 + θ) :=
      hPfour.trans hPpow
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h4pow (inv_pos.mpr h1θ).le
    rwa [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ h1θ.ne', Real.rpow_one,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ h1θ.ne', Real.rpow_one] at hinv
  have hN4 : 4 ≤ Fintype.card W := by exact_mod_cast h4leNReal
  obtain ⟨X, Y, hdisj, hXcard, hYcard, hcut⟩ :=
    exists_balanced_cut_density_ge G (by omega : 2 ≤ Fintype.card W)
  have hmPos : 0 < Fintype.card W / 2 := by omega
  have hC : Candidate G X Y :=
    ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hdisj⟩
  have hdenseXY : p ≤ redDensity G X Y := hdensity.trans hcut
  have h3m : Fintype.card W ≤ 3 * (Fintype.card W / 2) := by omega
  have hNdiv3 : (Fintype.card W : ℝ) / 3 ≤ ((Fintype.card W / 2 : ℕ) : ℝ) := by
    have h3mR : (Fintype.card W : ℝ) ≤ 3 * ((Fintype.card W / 2 : ℕ) : ℝ) := by
      exact_mod_cast h3m
    linarith
  have hmPow : (Fintype.card W : ℝ) ^ (1 + θ) / (3 : ℝ) ^ (1 + θ) ≤
      (#X : ℝ) * (#Y : ℝ) ^ θ := by
    have hmRpos : (0 : ℝ) < ((Fintype.card W / 2 : ℕ) : ℝ) := by exact_mod_cast hmPos
    have hcardProd : (#X : ℝ) * (#Y : ℝ) ^ θ =
        ((Fintype.card W / 2 : ℕ) : ℝ) ^ (1 + θ) := by
      rw [hXcard, hYcard, Real.rpow_add hmRpos, Real.rpow_one]
    rw [hcardProd, ← Real.div_rpow (Nat.cast_nonneg _) (by norm_num)]
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hNdiv3 h1θ.le
  have hyfactor : ((y ^ θ)⁻¹) ^ ℓ = ((y₀ / y) ^ θ) ^ ℓ * ((y₀ ^ θ)⁻¹) ^ ℓ := by
    rw [← mul_pow]
    congr 1
    rw [Real.div_rpow hy₀unit.1.le hy.1.le]
    field_simp [(Real.rpow_pos_of_pos hy.1 θ).ne', (Real.rpow_pos_of_pos hy₀unit.1 θ).ne']
  have hPratio : P = ((y₀ / y) ^ θ) ^ ℓ * P₀ := by
    dsimp [P, P₀]; rw [hyfactor]; ring
  have hP₀pos : 0 < P₀ :=
    mul_pos
      (mul_pos (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hx.1 θ)) _)
        (pow_pos (inv_pos.mpr (Real.rpow_pos_of_pos hy₀unit.1 θ)) _))
      (pow_pos (inv_pos.mpr hμ.1) _)
  have h3P₀ : (3 : ℝ) ^ (1 + θ) * P₀ ≤ P := by
    rw [hPratio]
    exact mul_le_mul_of_nonneg_right (hLratio ℓ hLratio') hP₀pos.le
  have hcardTarget : P₀ ≤ (#X : ℝ) * (#Y : ℝ) ^ θ := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos (by norm_num) _
    have hP₀le : P₀ ≤ (Fintype.card W : ℝ) ^ (1 + θ) / (3 : ℝ) ^ (1 + θ) := by
      rw [le_div_iff₀ h3pos, mul_comm]
      exact h3P₀.trans hPpow
    exact hP₀le.trans hmPow
  exact (hbook hk hℓ hℓ hLbook hC hdenseXY (by simpa [P₀] using hcardTarget)).to_univ

/-! ## Generalized Claim `c:gen` and Generalized Theorem `t:general` -/

private structure AsymDenseCaseAnchor
    (F D M Θ : ℝ → ℝ) (ε c : ℝ) where
  δ : ℝ
  x : ℝ
  y : ℝ
  p : ℝ
  L : ℕ
  delta_pos : 0 < δ
  delta_slope : 2 * δ < D c
  theta_pos : 0 < Θ c
  x_unit : x ∈ Ioo (0 : ℝ) 1
  mu_unit : M c ∈ Ioo (0 : ℝ) 1
  y_unit : y ∈ Ioo (0 : ℝ) 1
  p_unit : p ∈ Ioo (0 : ℝ) 1
  x_strict : x ^ Θ c < p ^ (Θ c / (1 - M c)) * (1 - M c)
  region : (x, y) ∈ asymptoticRegionInterior
  density_at : p < 1 - Real.exp (-D c + δ)
  rate_at : asymDenseCaseExponent (Θ c) x (M c) y c < F c + ε
  book :
    ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {G : SimpleGraph W} [DecidableRel G.Adj] {k ℓ : ℕ},
      0 < k → 0 < ℓ → L ≤ ℓ →
      asymBookCorThreshold (Θ c) x (M c) y k ℓ ≤ Fintype.card W →
      p ≤ redGraphDensity G →
      hasRedClique G Finset.univ k ∨ hasBlueClique G Finset.univ ℓ

private noncomputable def AsymDenseCaseAnchor.patch
    {F D M Θ : ℝ → ℝ} {ε c : ℝ} (A : AsymDenseCaseAnchor F D M Θ ε c) : Set ℝ :=
  {r | A.p < 1 - Real.exp (-D r + A.δ) ∧
    asymDenseCaseExponent (Θ c) A.x (M c) A.y r < F r + ε ∧
    2 * A.δ < D r}

private theorem exists_asymDenseCaseAnchor
    {F D M Θ X Y : ℝ → ℝ} {ε ρ c : ℝ}
    (hε : 0 < ε) (hc : c ∈ Icc ρ 1)
    (hF : ContinuousWithinAt F (Icc ρ 1) c)
    (hD : ContinuousWithinAt D (Icc ρ 1) c)
    (hDpos : 0 < D c) (hΘpos : 0 < Θ c) (hM : M c ∈ Ioo (0 : ℝ) 1)
    (hX : X c ∈ Ioo (0 : ℝ) 1) (hY : Y c ∈ Ioo (0 : ℝ) 1)
    (hXeq : X c =
      (1 - Real.exp (-D c)) ^ (1 / (1 - M c)) * (1 - M c) ^ (1 / Θ c))
    (hregion : (X c, Y c) ∈ asymptoticRegion)
    (hslack : asymDenseCaseExponent (Θ c) (X c) (M c) (Y c) c < F c) :
    ∃ A : AsymDenseCaseAnchor F D M Θ ε c,
      A.patch ∈ 𝓝[Icc ρ 1] c := by
  classical
  let θ : ℝ := Θ c
  let η : ℝ := ε / 4
  let e : ℝ := Real.exp (-η)
  let x : ℝ := X c * e
  let y : ℝ := Y c * e
  have hη : 0 < η := by dsimp [η]; linarith
  have hepos : 0 < e := by dsimp [e]; positivity
  have helt : e < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hxx : x < X c := mul_lt_of_lt_one_right hX.1 helt
  have hyy : y < Y c := mul_lt_of_lt_one_right hY.1 helt
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hX.1 hepos, hxx.trans hX.2⟩
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hY.1 hepos, hyy.trans hY.2⟩
  have hlogx : Real.log x = Real.log (X c) - η := by
    dsimp [x, e]
    rw [Real.log_mul hX.1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlogy : Real.log y = Real.log (Y c) - η := by
    dsimp [y, e]
    rw [Real.log_mul hY.1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have h1θ : 0 < 1 + θ := by dsimp [θ]; linarith
  have hrateEq :
      asymDenseCaseExponent θ x (M c) y c =
        asymDenseCaseExponent θ (X c) (M c) (Y c) c +
          η * (θ * (1 + c)) / (1 + θ) := by
    simp only [asymDenseCaseExponent, hlogx, hlogy]
    field_simp [h1θ.ne']
    ring
  have hinc : η * (θ * (1 + c)) / (1 + θ) ≤ ε / 2 := by
    rw [div_le_iff₀ h1θ]
    have hcle : c ≤ 1 := hc.2
    have h1c : 1 + c ≤ 2 := by linarith
    have hθ1c : θ * (1 + c) ≤ 2 * (1 + θ) := by
      have : θ * (1 + c) ≤ θ * 2 := mul_le_mul_of_nonneg_left h1c hΘpos.le
      linarith
    dsimp [η]
    nlinarith
  have hrate : asymDenseCaseExponent θ x (M c) y c < F c + ε := by
    rw [hrateEq]; linarith
  have hregion' : (x, y) ∈ asymptoticRegionInterior :=
    lower_mem_asymptoticRegionInterior hregion hx.1 hxx hy.1 hyy
  let q : ℝ := 1 - Real.exp (-D c)
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    have hexpPos : 0 < Real.exp (-D c) := Real.exp_pos _
    have hexpOne : Real.exp (-D c) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hDpos)
    exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hXpow : (X c) ^ θ = q ^ (θ / (1 - M c)) * (1 - M c) := by
    rw [hXeq]
    have h1M : 0 < 1 - M c := sub_pos.mpr hM.2
    rw [Real.mul_rpow (Real.rpow_nonneg hq.1.le _) (Real.rpow_nonneg h1M.le _),
      ← Real.rpow_mul hq.1.le, ← Real.rpow_mul h1M.le]
    have h1 : 1 / (1 - M c) * θ = θ / (1 - M c) := by ring
    have hθne : θ ≠ 0 := hΘpos.ne'
    have h2 : 1 / θ * θ = 1 := by field_simp [hθne]
    rw [h1, h2, Real.rpow_one]
  have hxcritical : x ^ θ < q ^ (θ / (1 - M c)) * (1 - M c) := by
    rw [← hXpow]
    exact Real.rpow_lt_rpow hx.1.le hxx hΘpos
  obtain ⟨p, hp, hxstrict⟩ := asym_exists_density_slack hΘpos hM hq hxcritical
  have hpunit : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hq.2⟩
  have hqcont : Continuous (fun d : ℝ => 1 - Real.exp (-D c + d)) := by fun_prop
  have htwocont : Continuous (fun d : ℝ => 2 * d) := by fun_prop
  have hdnear :
      {d : ℝ | p < 1 - Real.exp (-D c + d) ∧ 2 * d < D c} ∈ 𝓝 0 := by
    filter_upwards [hqcont.continuousAt.eventually
        (Ioi_mem_nhds (by simpa [q] using hp.2)),
      htwocont.continuousAt.eventually (Iio_mem_nhds (by simpa using hDpos))]
      with d hdensity hslope
    exact ⟨hdensity, hslope⟩
  have hzeroClosure : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  rcases (mem_closure_iff_nhds.mp hzeroClosure) _ hdnear with ⟨d, hd, hdpos⟩
  obtain ⟨L, hbook⟩ :=
    asymRamseyBound_of_redDensity hΘpos hM hx hy hpunit hxstrict hregion'
  let A : AsymDenseCaseAnchor F D M Θ ε c := {
    δ := d
    x := x
    y := y
    p := p
    L := L
    delta_pos := hdpos
    delta_slope := hd.2
    theta_pos := hΘpos
    x_unit := hx
    mu_unit := hM
    y_unit := hy
    p_unit := hpunit
    x_strict := hxstrict
    region := hregion'
    density_at := hd.1
    rate_at := hrate
    book := hbook
  }
  refine ⟨A, ?_⟩
  have hdensityCont :
      ContinuousWithinAt (fun r : ℝ => 1 - Real.exp (-D r + A.δ)) (Icc ρ 1) c :=
    continuousWithinAt_const.sub (hD.neg.add continuousWithinAt_const).rexp
  have hrateCont :
      Continuous (fun r : ℝ => asymDenseCaseExponent (Θ c) A.x (M c) A.y r) := by
    unfold asymDenseCaseExponent
    fun_prop
  have hrightCont : ContinuousWithinAt (fun r : ℝ => F r + ε) (Icc ρ 1) c :=
    hF.add continuousWithinAt_const
  filter_upwards [hdensityCont.eventually (Ioi_mem_nhds A.density_at),
    (hrightCont.sub hrateCont.continuousWithinAt).eventually
      (Ioi_mem_nhds (sub_pos.mpr A.rate_at)),
    (hD.sub continuousWithinAt_const).eventually
      (Ioi_mem_nhds (sub_pos.mpr A.delta_slope))] with r hdensity hrate' hslope
  exact ⟨hdensity, sub_pos.mp hrate', sub_pos.mp hslope⟩

/-- **Generalized Claim `c:gen`**: uniform dense-case Ramsey bound on a compact
ratio interval `[ρ, 1]` for an arbitrary positive exponent profile `Θ : ℝ → ℝ`.
By freezing `Θ c` on each local compactness patch, neither `M` nor `Θ` needs
continuity in this theorem. -/
theorem asym_dense_case_uniform
    {F D M Θ X Y : ℝ → ℝ} {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hF : ContinuousOn F (Icc ρ 1))
    (hD : ContinuousOn D (Icc ρ 1))
    (hDpos : ∀ r ∈ Icc ρ 1, 0 < D r)
    (hΘpos : ∀ r ∈ Icc ρ 1, 0 < Θ r)
    (hM : ∀ r ∈ Icc ρ 1, M r ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ r ∈ Icc ρ 1, X r ∈ Ioo (0 : ℝ) 1)
    (hY : ∀ r ∈ Icc ρ 1, Y r ∈ Ioo (0 : ℝ) 1)
    (hXeq : ∀ r ∈ Icc ρ 1,
      X r = (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r))
    (hregion : ∀ r ∈ Icc ρ 1, (X r, Y r) ∈ asymptoticRegion)
    (hslack : ∀ r ∈ Icc ρ 1,
      asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ r ∈ Icc ρ 1, 2 * δ < D r) ∧
      ∃ L : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
        {G : SimpleGraph W} [DecidableRel G.Adj] {k ℓ : ℕ},
        0 < k → 0 < ℓ → ℓ ≤ k →
        ρ * (k : ℝ) ≤ (ℓ : ℝ) → L ≤ ℓ →
        Real.exp ((F ((ℓ : ℝ) / (k : ℝ)) + ε) * (k : ℝ)) ≤
          (Fintype.card W : ℝ) →
        1 - Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + δ) ≤ redGraphDensity G →
        hasRedClique G Finset.univ k ∨ hasBlueClique G Finset.univ ℓ := by
  classical
  have hlocal : ∀ c : Icc ρ 1, ∃ A : AsymDenseCaseAnchor F D M Θ ε c.1,
      A.patch ∈ 𝓝[Icc ρ 1] c.1 := fun c =>
    exists_asymDenseCaseAnchor hε c.2 (hF c.1 c.2) (hD c.1 c.2)
      (hDpos c.1 c.2) (hΘpos c.1 c.2) (hM c.1 c.2) (hX c.1 c.2) (hY c.1 c.2)
      (hXeq c.1 c.2) (hregion c.1 c.2) (hslack c.1 c.2)
  choose A hApatch using hlocal
  obtain ⟨t, htcover⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun c hc => (A ⟨c, hc⟩).patch)
    (fun c hc => hApatch ⟨c, hc⟩)
  have hρK : ρ ∈ Icc ρ 1 := ⟨le_rfl, hρ.2⟩
  have htne : t.Nonempty := by
    by_contra ht
    have htempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simpa [htempty] using htcover hρK
  let δ : ℝ := t.inf' htne (fun c => (A c).δ)
  let L : ℕ := t.sup (fun c => (A c).L)
  have hδpos : 0 < δ := (Finset.lt_inf'_iff htne).2 fun c _ => (A c).delta_pos
  have hδle : ∀ c ∈ t, δ ≤ (A c).δ := fun c hc => Finset.inf'_le _ hc
  have hLs : ∀ c ∈ t, (A c).L ≤ L := fun c hc => Finset.le_sup (f := fun c => (A c).L) hc
  have hchoose : ∀ r ∈ Icc ρ 1, ∃ c ∈ t, r ∈ (A c).patch := by
    intro r hr
    have hmem := htcover hr
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨c, hc, hpatch⟩
    exact ⟨c, hc, by convert hpatch using 1⟩
  have hδslope : ∀ r ∈ Icc ρ 1, 2 * δ < D r := by
    intro r hr
    obtain ⟨c, hc, hrc⟩ := hchoose r hr
    exact (mul_le_mul_of_nonneg_left (hδle c hc) (by norm_num)).trans_lt hrc.2.2
  refine ⟨δ, hδpos, hδslope, L, ?_⟩
  intro W instF instEq G instAdj k ℓ hk hℓ hℓk hratioLower hL horder hdensity
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hratio : (ℓ : ℝ) / (k : ℝ) ∈ Icc ρ 1 :=
    ⟨(le_div_iff₀ hkReal).2 hratioLower, (div_le_one hkReal).2 (by exact_mod_cast hℓk)⟩
  obtain ⟨c, hc, hpatch⟩ := hchoose ((ℓ : ℝ) / (k : ℝ)) hratio
  have hLlocal : (A c).L ≤ ℓ := (hLs c hc).trans hL
  have hthreshold :
      asymBookCorThreshold (Θ c.1) (A c).x (M c.1) (A c).y k ℓ ≤ Fintype.card W := by
    calc
      asymBookCorThreshold (Θ c.1) (A c).x (M c.1) (A c).y k ℓ =
          Real.exp (asymDenseCaseExponent (Θ c.1) (A c).x (M c.1) (A c).y
            ((ℓ : ℝ) / (k : ℝ)) * (k : ℝ)) :=
        asymBookCorThreshold_eq_exp (A c).theta_pos (A c).x_unit.1
          (A c).mu_unit.1 (A c).y_unit.1 hk
      _ ≤ Real.exp ((F ((ℓ : ℝ) / (k : ℝ)) + ε) * (k : ℝ)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hpatch.2.1.le (Nat.cast_nonneg k))
      _ ≤ Fintype.card W := horder
  have hqmono :
      1 - Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + (A c).δ) ≤
        1 - Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + δ) := by
    have hexp :
        Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + δ) ≤
          Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + (A c).δ) :=
      Real.exp_le_exp.mpr (by linarith [hδle c hc])
    linarith
  have hdensityLocal : (A c).p ≤ redGraphDensity G :=
    hpatch.1.le.trans (hqmono.trans hdensity)
  exact (A c).book hk hℓ hLlocal hthreshold hdensityLocal

/-! ### Self-contained sparse-step floor helper (mirroring `Descent.lean`) -/

private theorem asym_exp_mul_le_floor
    {A d : ℝ} {k : ℕ} (hA : 0 ≤ A) (hfactor : 2 ≤ Real.exp (d * (k : ℝ))) :
    Real.exp (A * (k : ℝ)) ≤ (⌊Real.exp ((A + d) * (k : ℝ))⌋₊ : ℝ) := by
  have hlow : 1 ≤ Real.exp (A * (k : ℝ)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hA (Nat.cast_nonneg k)
  have hsplit : Real.exp ((A + d) * (k : ℝ)) =
      Real.exp (A * (k : ℝ)) * Real.exp (d * (k : ℝ)) := by
    rw [add_mul, Real.exp_add]
  have hminus : Real.exp (A * (k : ℝ)) ≤ Real.exp ((A + d) * (k : ℝ)) - 1 := by
    rw [hsplit]
    nlinarith [Real.exp_pos (A * (k : ℝ)), Real.exp_pos (d * (k : ℝ))]
  exact (hminus.trans_lt (Nat.sub_one_lt_floor _)).le

private theorem asym_exists_descent_floor_step
    {F D : ℝ → ℝ} {ε δ ρ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hderiv : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt F (D r) r)
    (hDcont : ContinuousOn D (Ioc (0 : ℝ) 1))
    (hFnonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r) :
    ∃ K : ℕ, ∀ {k ℓ : ℕ}, K ≤ k → 2 ≤ ℓ → ℓ ≤ k →
      ρ * (k : ℝ) ≤ (ℓ : ℝ) →
      2 * δ < D ((ℓ : ℝ) / (k : ℝ)) →
      Real.exp ((F (((ℓ - 1 : ℕ) : ℝ) / (k : ℝ)) + ε) * (k : ℝ)) ≤
        Real.exp (-D ((ℓ : ℝ) / (k : ℝ)) + δ) *
            (⌊Real.exp ((F ((ℓ : ℝ) / (k : ℝ)) + ε) * (k : ℝ))⌋₊ : ℝ) - 1 := by
  let S : Set ℝ := Icc (ρ / 2) 1
  have hSsub : S ⊆ Ioc (0 : ℝ) 1 := fun r hr => ⟨(half_pos hρ.1).trans_le hr.1, hr.2⟩
  have hDuniform : UniformContinuousOn D S :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hDcont.mono hSsub)
  obtain ⟨η, hη, hmodulus⟩ :=
    (Metric.uniformContinuousOn_iff.mp hDuniform) (δ / 2) (by linarith)
  let g : ℝ := Real.exp (δ / 2) - 1
  have hg : 0 < g := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hexpTendsto : Tendsto (fun k : ℕ => g * Real.exp (ε * (k : ℝ))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).const_mul_atTop hg
  obtain ⟨Kgrowth, hKgrowth⟩ :
      ∃ Kgrowth : ℕ, ∀ k ≥ Kgrowth, 2 ≤ g * Real.exp (ε * (k : ℝ)) :=
    eventually_atTop.mp (hexpTendsto.eventually_ge_atTop 2)
  obtain ⟨Kinv, hKinv⟩ : ∃ Kinv : ℕ, max (1 / η) (2 / ρ) < Kinv := exists_nat_gt _
  refine ⟨max Kgrowth Kinv, ?_⟩
  intro k ℓ hK hℓ hℓk hratioLower hslope
  have hKgrowth' : Kgrowth ≤ k := (le_max_left _ _).trans hK
  have hKinv' : Kinv ≤ k := (le_max_right _ _).trans hK
  have hk : 0 < k := lt_of_lt_of_le (by omega : 0 < ℓ) hℓk
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmaxlt : max (1 / η) (2 / ρ) < (k : ℝ) :=
    hKinv.trans_le (by exact_mod_cast hKinv')
  have hinvEta : 1 / (k : ℝ) < η := by
    rw [div_lt_iff₀ hkReal]
    have := (div_lt_iff₀ hη).mp ((le_max_left _ _).trans_lt hmaxlt)
    nlinarith
  have hinvRho : 1 / (k : ℝ) < ρ / 2 := by
    rw [div_lt_iff₀ hkReal]
    have := (div_lt_iff₀ hρ.1).mp ((le_max_right _ _).trans_lt hmaxlt)
    nlinarith
  let r : ℝ := (ℓ : ℝ) / (k : ℝ)
  let r₀ : ℝ := ((ℓ - 1 : ℕ) : ℝ) / (k : ℝ)
  have hprevPos : 0 < ℓ - 1 := by omega
  have hrIoc : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (by omega : 0 < ℓ)) hkReal,
      (div_le_one hkReal).2 (by exact_mod_cast hℓk)⟩
  have hr₀Ioc : r₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hprevPos) hkReal,
      (div_le_one hkReal).2 (by exact_mod_cast (Nat.sub_le ℓ 1).trans hℓk)⟩
  have hrLower : ρ ≤ r := (le_div_iff₀ hkReal).2 hratioLower
  have hr₀eq : r₀ = r - 1 / (k : ℝ) := by
    dsimp [r₀, r]; rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; norm_num; field_simp [hkReal.ne']
  have hr₀Lower : ρ / 2 ≤ r₀ := by rw [hr₀eq]; linarith
  have hrS : r ∈ S := ⟨(div_le_self hρ.1.le (by norm_num)).trans hrLower, hrIoc.2⟩
  have hr₀r : r₀ < r := by rw [hr₀eq]; exact sub_lt_self _ (div_pos zero_lt_one hkReal)
  have hintervalSub : Icc r₀ r ⊆ Ioc (0 : ℝ) 1 :=
    fun z hz => ⟨hr₀Ioc.1.trans_le hz.1, hz.2.trans hrIoc.2⟩
  have hFcont : ContinuousOn F (Icc r₀ r) :=
    fun z hz => (hderiv z (hintervalSub hz)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzslope⟩ := exists_hasDerivAt_eq_slope (f := F) (f' := D) hr₀r hFcont
    (fun z hz => hderiv z (hintervalSub ⟨hz.1.le, hz.2.le⟩))
  have hwidth : r - r₀ = 1 / (k : ℝ) := by rw [hr₀eq]; ring
  have hmean : F r * (k : ℝ) - D z = F r₀ * (k : ℝ) := by
    rw [hwidth] at hzslope
    have : D z = (F r - F r₀) * (k : ℝ) := by rw [hzslope]; field_simp [hkReal.ne']
    rw [this]; ring
  have hzS : z ∈ S := ⟨hr₀Lower.trans hz.1.le, hz.2.le.trans hrIoc.2⟩
  have hdist : dist r z < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2.le)]
    calc r - z < r - r₀ := sub_lt_sub_left hz.1 r
      _ = 1 / (k : ℝ) := hwidth
      _ < η := hinvEta
  have hDdiff : D r - D z < δ / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hmodulus r hrS z hzS hdist)
  let E : ℝ := Real.exp ((F r + ε) * (k : ℝ))
  let E₀ : ℝ := Real.exp ((F r₀ + ε) * (k : ℝ))
  let q : ℝ := Real.exp (-D r + δ)
  have hscaled : Real.exp (δ / 2) * E₀ < q * E := by
    dsimp [E₀, q, E]; rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by nlinarith [hmean, hDdiff])
  have hbase : Real.exp (ε * (k : ℝ)) ≤ E₀ := by
    dsimp [E₀]; apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (hFnonneg r₀ hr₀Ioc) (Nat.cast_nonneg k)]
  have hmargin : E₀ + 2 ≤ Real.exp (δ / 2) * E₀ := by
    have : 2 ≤ g * E₀ := (hKgrowth k hKgrowth').trans (mul_le_mul_of_nonneg_left hbase hg.le)
    dsimp [g] at this; nlinarith
  have hqpos : 0 < q := Real.exp_pos _
  have hqone : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfloor : E - 1 < (⌊E⌋₊ : ℝ) := Nat.sub_one_lt_floor E
  have hmul : q * (E - 1) < q * (⌊E⌋₊ : ℝ) := mul_lt_mul_of_pos_left hfloor hqpos
  dsimp [E₀, q, E, r₀, r] at hmargin hscaled hmul ⊢
  nlinarith

/-- **Generalized Theorem `t:general` (Asymmetric Smooth Descent Theorem)**:
For any positive differentiable rate function `F` with continuous positive derivative
`D = F'` on `(0, 1]`, and ANY positive exponent profile `Θ : (0, 1] → (0, ∞)`
(Track A smooth `Θ(λ)` or Track B constant `Θ ≡ θ`), if
`X r = (1 - exp(-D r))^(1 / (1 - M r)) * (1 - M r)^(1 / Θ r)`,
`(X r, Y r) ∈ asymptoticRegion`, and
`asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r`
for all `r ∈ (0, 1]`, then `UniformRamseyExpBound F`. -/
theorem uniformRamseyExpBound_of_asymDescent
    {F D M Θ X Y : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt F (D r) r)
    (hDcont : ContinuousOn D (Ioc (0 : ℝ) 1))
    (hFnonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hDpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < D r)
    (hΘpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < Θ r)
    (hM : ∀ r ∈ Ioc (0 : ℝ) 1, M r ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ r ∈ Ioc (0 : ℝ) 1, X r ∈ Ioo (0 : ℝ) 1)
    (hY : ∀ r ∈ Ioc (0 : ℝ) 1, Y r ∈ Ioo (0 : ℝ) 1)
    (hXeq : ∀ r ∈ Ioc (0 : ℝ) 1,
      X r = (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / Θ r))
    (hregion : ∀ r ∈ Ioc (0 : ℝ) 1, (X r, Y r) ∈ asymptoticRegion)
    (hslack : ∀ r ∈ Ioc (0 : ℝ) 1,
      asymDenseCaseExponent (Θ r) (X r) (M r) (Y r) r < F r) :
    UniformRamseyExpBound F := by
  classical
  apply uniformRamseyExpBound_of_eventually
  intro ε hε
  obtain ⟨ρ, hρ, hsmall⟩ := exists_small_ratio_erdosSzekeres (ε / 2) (by linarith)
  have hρIoc : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.le⟩
  have hcompactSub : Icc ρ 1 ⊆ Ioc (0 : ℝ) 1 :=
    fun r hr => ⟨hρ.1.trans_le hr.1, hr.2⟩
  have hFcompact : ContinuousOn F (Icc ρ 1) :=
    fun r hr => (hderiv r (hcompactSub hr)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hδslope, L, hdense⟩ := asym_dense_case_uniform
    (F := F) (D := D) (M := M) (Θ := Θ) (X := X) (Y := Y)
    (ε := ε / 2) (ρ := ρ) (by linarith) hρIoc hFcompact (hDcont.mono hcompactSub)
    (fun r hr => hDpos r (hcompactSub hr))
    (fun r hr => hΘpos r (hcompactSub hr))
    (fun r hr => hM r (hcompactSub hr))
    (fun r hr => hX r (hcompactSub hr))
    (fun r hr => hY r (hcompactSub hr))
    (fun r hr => hXeq r (hcompactSub hr))
    (fun r hr => hregion r (hcompactSub hr))
    (fun r hr => hslack r (hcompactSub hr))
  obtain ⟨Kstep, hstep⟩ := asym_exists_descent_floor_step
    (F := F) (D := D) (ε := ε) (δ := δ) (ρ := ρ)
    hε hδ hρ hderiv hDcont hFnonneg
  have hfactorTendsto :
      Tendsto (fun k : ℕ => Real.exp ((ε / 2) * (k : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  obtain ⟨Kfactor, hfactorAfter⟩ :
      ∃ Kfactor : ℕ, ∀ k ≥ Kfactor, 2 ≤ Real.exp ((ε / 2) * (k : ℝ)) :=
    eventually_atTop.mp (hfactorTendsto.eventually_ge_atTop 2)
  obtain ⟨Kscale, hscaleChoice⟩ :
      ∃ Kscale : ℕ, max ((L : ℝ) / ρ) (2 / ρ) < Kscale := exists_nat_gt _
  let K : ℕ := max Kstep (max Kfactor Kscale)
  filter_upwards [eventually_ge_atTop K] with k hkLarge
  have hKstep : Kstep ≤ k := (le_max_left _ _).trans hkLarge
  have hKfactorLe : Kfactor ≤ k :=
    (le_max_left Kfactor Kscale).trans ((le_max_right Kstep _).trans hkLarge)
  have hKscaleLe : Kscale ≤ k :=
    (le_max_right Kfactor Kscale).trans ((le_max_right Kstep _).trans hkLarge)
  have hscaleBound : max ((L : ℝ) / ρ) (2 / ρ) < (k : ℝ) :=
    hscaleChoice.trans_le (by exact_mod_cast hKscaleLe)
  have hLscale : (L : ℝ) / ρ < (k : ℝ) := (le_max_left _ _).trans_lt hscaleBound
  have hTwoScale : 2 / ρ < (k : ℝ) := (le_max_right _ _).trans_lt hscaleBound
  have hfactor : 2 ≤ Real.exp ((ε / 2) * (k : ℝ)) := hfactorAfter k hKfactorLe
  have hfloorBound : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ k →
      RamseyBound k ℓ ⌊Real.exp ((F ((ℓ : ℝ) / (k : ℝ)) + ε) * (k : ℝ))⌋₊ := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | h ℓ ih =>
        intro hℓ hℓk
        have hk : 0 < k := hℓ.trans_le hℓk
        have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
        let r : ℝ := (ℓ : ℝ) / (k : ℝ)
        have hrIoc : r ∈ Ioc (0 : ℝ) 1 :=
          ⟨div_pos (by exact_mod_cast hℓ) hkReal,
            (div_le_one hkReal).2 (by exact_mod_cast hℓk)⟩
        by_cases hratioSmall : r ≤ ρ
        · apply (ramseyNumber_spec k ℓ).mono
          rw [Nat.le_floor_iff' (ramseyNumber_pos hk hℓ).ne']
          calc
            (ramseyNumber k ℓ : ℝ) ≤ Real.exp ((ε / 2) * (k : ℝ)) :=
              hsmall k ℓ hℓ hℓk (by simpa [r] using hratioSmall)
            _ ≤ Real.exp ((F r + ε) * (k : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (hFnonneg r hrIoc) (Nat.cast_nonneg k)])
            _ = Real.exp ((F ((ℓ : ℝ) / (k : ℝ)) + ε) * (k : ℝ)) := rfl
        · have hrho : ρ ≤ r := (lt_of_not_ge hratioSmall).le
          have hratioLower : ρ * (k : ℝ) ≤ (ℓ : ℝ) := (le_div_iff₀ hkReal).mp hrho
          have hLℓ : L ≤ ℓ := by
            have hLk : (L : ℝ) < ρ * (k : ℝ) := by
              have := (div_lt_iff₀ hρ.1).mp hLscale; nlinarith
            exact_mod_cast (hLk.trans_le hratioLower).le
          have hℓTwo : 2 ≤ ℓ := by
            have hTwoK : (2 : ℝ) < ρ * (k : ℝ) := by
              have := (div_lt_iff₀ hρ.1).mp hTwoScale; nlinarith
            exact_mod_cast (hTwoK.trans_le hratioLower).le
          have hrCompact : r ∈ Icc ρ 1 := ⟨hrho, hrIoc.2⟩
          let B : ℝ := Real.exp ((F r + ε) * (k : ℝ))
          let N : ℕ := ⌊B⌋₊
          have horderDense : Real.exp ((F r + ε / 2) * (k : ℝ)) ≤ (N : ℝ) := by
            dsimp [N, B]
            convert asym_exp_mul_le_floor (A := F r + ε / 2) (d := ε / 2)
              (by linarith [hFnonneg r hrIoc]) hfactor using 1
            ring_nf
          have hNpos : 0 < N := by
            exact_mod_cast (Real.exp_pos _).trans_le horderDense
          letI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
          intro G
          by_cases hredDensity : 1 - Real.exp (-D r + δ) ≤ redGraphDensity G
          · exact hdense hk hℓ hℓk hratioLower hLℓ
              (by simpa [r, N] using horderDense) (by simpa [r] using hredDensity)
          · have hredDensity' : redGraphDensity G < 1 - Real.exp (-D r + δ) :=
              lt_of_not_ge hredDensity
            obtain ⟨v, hv⟩ := exists_compl_degree_gt_of_redGraphDensity_lt
              (G := G) (q := Real.exp (-D r + δ)) hredDensity'
            have hstepBound := hstep hKstep hℓTwo hℓk hratioLower
              (by simpa [r] using hδslope r hrCompact)
            let B₀ : ℝ := Real.exp ((F (((ℓ - 1 : ℕ) : ℝ) / (k : ℝ)) + ε) * (k : ℝ))
            have hB₀degree : B₀ < (Gᶜ.degree v : ℝ) :=
              hstepBound.trans_lt (by simpa [N, B, r] using hv)
            have hfloorB₀ : ⌊B₀⌋₊ ≤ Gᶜ.degree v := by
              exact_mod_cast (Nat.floor_le (Real.exp_pos _).le).trans hB₀degree.le
            have hprevBound : RamseyBound k (ℓ - 1) ⌊B₀⌋₊ :=
              ih (ℓ - 1) (by omega) (by omega) ((Nat.sub_le ℓ 1).trans hℓk)
            have hcard : ⌊B₀⌋₊ ≤ #(Gᶜ.neighborFinset v) := by
              simpa [SimpleGraph.card_neighborFinset_eq_degree] using hfloorB₀
            rcases (hprevBound.mono hcard).on_finset G (Gᶜ.neighborFinset v) rfl with
              hred | hblue
            · exact Or.inl (hasRedClique_mono (Finset.subset_univ _) hred)
            · right
              apply hasBlueClique_mono
                (Finset.subset_univ (insert v (Gᶜ.neighborFinset v)))
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] using
                hasBlueClique_insert_of_subset_neighborFinset hblue Finset.Subset.rfl
  intro ℓ hℓ hℓk
  exact (Nat.cast_le.mpr (ramseyNumber_le (hfloorBound ℓ hℓ hℓk))).trans
    (Nat.floor_le (Real.exp_pos _).le)

/-- Constant-`θ` specialization of `uniformRamseyExpBound_of_asymDescent`
(used directly by Track B with `θ = 3 / 4`). -/
theorem uniformRamseyExpBound_of_constTheta_asymDescent
    {θ : ℝ} {F D M X Y : ℝ → ℝ}
    (hθ : 0 < θ)
    (hderiv : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt F (D r) r)
    (hDcont : ContinuousOn D (Ioc (0 : ℝ) 1))
    (hFnonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hDpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < D r)
    (hM : ∀ r ∈ Ioc (0 : ℝ) 1, M r ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ r ∈ Ioc (0 : ℝ) 1, X r ∈ Ioo (0 : ℝ) 1)
    (hY : ∀ r ∈ Ioc (0 : ℝ) 1, Y r ∈ Ioo (0 : ℝ) 1)
    (hXeq : ∀ r ∈ Ioc (0 : ℝ) 1,
      X r = (1 - Real.exp (-D r)) ^ (1 / (1 - M r)) * (1 - M r) ^ (1 / θ))
    (hregion : ∀ r ∈ Ioc (0 : ℝ) 1, (X r, Y r) ∈ asymptoticRegion)
    (hslack : ∀ r ∈ Ioc (0 : ℝ) 1,
      asymDenseCaseExponent θ (X r) (M r) (Y r) r < F r) :
    UniformRamseyExpBound F :=
  uniformRamseyExpBound_of_asymDescent (Θ := fun _ => θ)
    hderiv hDcont hFnonneg hDpos (fun _ _ => hθ) hM hX hY hXeq hregion hslack

/-! ## Diagonal Ramsey `limsup` bridge (Erdős Problem #77 / Constant `17a`) -/

/-- Eventual `k`-th root upper bound on diagonal Ramsey numbers from `UniformRamseyExpBound F`. -/
theorem ramsey_diag_root_eventually_le {F : ℝ → ℝ}
    (hF : UniformRamseyExpBound F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹) ≤ Real.exp (F 1 + ε) := by
  filter_upwards [hF.eventually ε hε, eventually_gt_atTop 0] with k hbound hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiag : (ramseyNumber k k : ℝ) ≤ Real.exp ((F 1 + ε) * (k : ℝ)) := by
    simpa [div_self hkR.ne'] using hbound k hk le_rfl
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hdiag (inv_pos.mpr hkR).le
  calc
    (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹)
      ≤ (Real.exp ((F 1 + ε) * (k : ℝ))) ^ ((k : ℝ)⁻¹) := hrpow
    _ = Real.exp ((F 1 + ε) * (k : ℝ) * (k : ℝ)⁻¹) := (Real.exp_mul _ _).symm
    _ = Real.exp (F 1 + ε) := by rw [mul_inv_cancel_right₀ hkR.ne']

/-- **Erdős Problem #77 / Constant `17a` Bridge**:
Any `UniformRamseyExpBound F` implies
`limsup_{k → ∞} R(k, k)^(1/k) ≤ exp (F 1)`. -/
theorem limsup_ramsey_root_le_exp_F1 {F : ℝ → ℝ}
    (hF : UniformRamseyExpBound F) :
    Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤
      Real.exp (F 1) := by
  have hcobound : atTop.IsCoboundedUnder (· ≤ ·)
      (fun k : ℕ => (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun k =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hcont : ContinuousAt (fun ε : ℝ => Real.exp (F 1 + ε)) 0 :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hnear : {ε : ℝ | Real.exp (F 1 + ε) < Real.exp (F 1) + δ} ∈ 𝓝 (0 : ℝ) :=
    hcont.eventually (Iio_mem_nhds (by simpa using lt_add_of_pos_right (Real.exp (F 1)) hδ))
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  rcases (mem_closure_iff_nhds.mp hzero) _ hnear with ⟨ε, hεlt, hεpos⟩
  have hlim :
      Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤
        Real.exp (F 1 + ε) :=
    Filter.limsup_le_of_le hcobound (ramsey_diag_root_eventually_le hF hεpos)
  exact hlim.trans hεlt.le

end RamseyLean
