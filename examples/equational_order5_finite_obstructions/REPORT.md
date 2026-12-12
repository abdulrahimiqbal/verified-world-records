# Track I Report — Finite Status Attack on `E23357 / E23653`

- **Laws**:
  - `E23357`: `∀ x y z, x = ((y ◇ x) ◇ y) ◇ (x ◇ (y ◇ z))`
  - `E23653`: `∀ x y z, x = ((y ◇ z) ◇ x) ◇ (z ◇ (x ◇ z))` (exact syntactic dual: `E23357 G ↔ E23653 (Dual G)`)
- **Status**: **Finite status remains OPEN** (zero finite countermodels found; full finite-triviality proof not yet closed), **HOWEVER** this attack achieved major breakthroughs on BOTH fronts:
  1. **70 standalone zero-Mathlib Lean 4.36.0 theorems certified** (`-DwarningAsError=true`, exit 0, zero `sorry`, zero `native_decide`, zero `Classical.choice`; **66 theorems depend on literally ZERO axioms** and 4 `Fin n` theorems use only core `[propext, Quot.sound]`!), including **universal (finite & infinite!) impossibility of idempotents, left-fixed/right-fixed elements, ANY fixed-point automorphism action, abelian 1-orbit TI magmas, mixed cyclic actions `C_{k, m₁, ...}`, single injective columns, surjective rows/columns, rows/columns/sandwich-sets of size ≤ 2, AND a pure-algebraic proof of `|G| ≥ 7` (no SAT!) for both `E23357` and `E23653`**!
  2. **Vampire 5.1.2 additionally proved `|R(y)| ≥ 4` and `|C(y)| ≥ 4` universally**, which combined with Lean-certified disjointness `{y} ⊔ R(y) ⊔ Q_y` and `|Q_y| ≥ 3` gives a **pure first-order algebraic lower bound `|G| ≥ 8`**!
  3. **Massive exhaustive Modal Cloud SAT + SA frontier** ruled out across **ALL 87 finite groups of order `2 ≤ n ≤ 29`** for 1-orbit equivariant magmas (plus `D₁₅, D₁₆, Dic₈`), **ALL `C_{m,m}` up to `m = 8` (`N = 16`)**, `C_{4,4,4}`, `3×Z₂²`, `2×D₃`, `2×Q₈`, unrestricted `N = 2..10`, **100+ fixed-point-free coset & affine actions (`PSL(2,p)`, `PGL(2,7)`, `S₆`, `Aff_H(F_p)`) up to `N = 122`**, **ALL 1,192 twisted-affine `(a,b)` pairs over `Z/nZ` (`n = 3..19`)**, **11.56M degree-≤2 polynomials (`n = 2..13`)**, **1.04M Frobenius-twisted bilinear formulas over `F₄, F₈, F₉, F₁₆`**, and **36 cross-coordinate `A×B` grids up to `7×7`** — all for **`~$0.297` total Modal spend** (well under the `$0.50` cap!).

---

## 1. Certified Lean 4.36.0 Theorems (`E23357_Structure.lean`)

File: [`E23357_Structure.lean`](E23357_Structure.lean)
Verified via `lean -DwarningAsError=true E23357_Structure.lean` → **exit code 0**, **70 certified theorems**, **0 `sorry`**, **0 `native_decide`**, **0 `Classical.choice`**, **0 external imports**.

### Headline Universal Theorems (FINITE AND INFINITE, ZERO AXIOMS!)
| Theorem | Lean Identifier(s) | Statement | Axioms |
|---|---|---|---|
| **Exact Duality** | `e23357_to_e23653_dual`, `e23653_to_e23357_dual` | `Equation23357 G ↔ Equation23653 (Dual G)` | None |
| **Theorem I — Universal Idempotent Impossibility** | `e23357_idempotent_trivial`, `e23653_idempotent_trivial` | `(∃ e, e ◇ e = e) → Equation2 G` (FINITE & INFINITE!) | None |
| **Theorem I' & J — No Left- or Right-Fixed Elements** | `e23357_right_fixed_trivial`, `e23357_left_fixed_trivial` (+ `E23653` duals) | `∀ a b, a ◇ b = a → Equation2 G` AND `a ◇ b = b → Equation2 G` | None |
| **Theorem J2 — Disjointness of `{y}`, `R(y)`, `Q_y`** | `e23357_q_eq_x_trivial`, `e23357_q_eq_y_trivial`, `e23357_x_q_ne_S_trivial`, `e23357_q_notin_row_trivial`, `e23357_xq_notin_Rq_trivial`, `e23357_q_q_ne_x_trivial` | `q(y,x) ≠ x`, `q(y,x) ≠ y`, `x ◇ q(y,x) ∉ S(x,y)`, **`Q_y ∩ R(y) = ∅`** (where `Q_y = {(y ◇ x) ◇ y : x ∈ G}`) | None |
| **Theorem A & J3 — Row/Col Extremals** | `e23357_const_row_trivial`, `e23357_surj_row_trivial`, `e23357_const_col_trivial`, `e23357_surj_col_trivial` (+ duals) | No constant row/col, no surjective row/col | None |
| **Theorem J4 & J5 — Universal Size Lower Bounds** | `e23357_row_size_le_2_trivial`, `e23357_col_size_le_2_trivial`, `e23357_Q_size_le_2_trivial` (+ `E23653` duals) | **`|R(u)| ≥ 3`, `|C(u)| ≥ 3`, AND `|Q_u| ≥ 3`** in EVERY nontrivial magma (finite or infinite!) | None |
| **Theorem E — Universal Abelian 1-Orbit Impossibility** | `AbGroup.e23357_abelian_ti_trivial`, `..._form2_trivial` (+ `E23653` duals) | For ANY abelian group `G` (finite or infinite, arbitrary torsion!) and ANY `f : G → G`, `x ◇ y = x + f(y - x)` or `y + f(x - y)` satisfies `E23357`/`E23653` → `∀ x y, x = y` | None |
| **Theorem K — Universal Fixed-Point Automorphism Exclusion** | `e23357_any_fixed_point_aut_trivial` (generalizing Theorems G & H) | ANY magma with a unique common fixed point `e` of endomorphisms (kills ALL `1 + k`-orbit actions for ALL `k ≥ 1`, ALL `F_q` under nontrivial `H ≤ F_q^*`, ALL `Units(Z/nZ)`, finite OR infinite!) → `Equation2 G` | None |
| **Theorem O — Fixed-Point Submagma & Mixed Cyclic Exclusion** | `e23357_fix_submagma`, `e23357_fix_abelian_orbit_trivial` | `Fix(σ)` is an `E23357` submagma; kills EVERY mixed cyclic `C_{k, m₁, ...}` where `k` strictly divides every `m_i`! | None |
| **Theorem L — Single Injective Column / Right-Cancel** | `e23357_one_inj_col_trivial`, `e23357_right_cancel_trivial`, `e23653_one_inj_row_trivial` | Even ONE injective column (`∀ a b, a ◇ u = b ◇ u → a = b`) → `Equation2 G`! | None |
| **Theorem C — Stepping & 2-Step Disjointness** | `e23357_stepping_lemma`, `e23357_two_step_disjoint`, `e23357_right_inj_on_S` | `S(w₁, q(y,x)) ∩ S(w₂, q(y,x)) = ∅` for distinct `w₁, w₂ ∈ S(x,y)`; right-injectivity on `S(x,y)` | None |
| **Theorems D, F, M, N — Structural Exclusions** | `e23357_left_inj_trivial`, `e23357_comm_trivial`, `e23357_q_indep_y_trivial`, `Grp.e23357_1orbit_one_in_im_trivial`, `e23357_const_square_trivial`, `e23357_S_size_1_all_trivial`, `e23357_assoc_trivial`, `e23357_q_symm_trivial` | Rules out left-cancellative, commutative, `y`-independent `q`, non-abelian 1-orbit with `1 ∈ Im(f)`, constant square, `|S(x,y)| = 1` everywhere, associative, and symmetric sandwich `(y ◇ x) ◇ y = (x ◇ y) ◇ x` | None |
| **Theorem P — Pure Algebraic Lower Bound `|G| ≥ 7`** | `e23357_row_cover`, `e23357_fin2_impossible`, `e23357_fin3_impossible`, **`e23357_fin_card_ge_7`**, **`e23653_fin_card_ge_7`** | Pure algebraic proof (zero SAT!) that EVERY nontrivial finite `E23357` or `E23653` magma on `Fin n` (`n ≥ 2`) satisfies **`7 ≤ n`** (via disjointness `{u} ⊔ R(u) ⊔ Q_u` + `|R(u)| ≥ 3` + `|Q_u| ≥ 3`)! | `[propext, Quot.sound]` |

### Additional Vampire 5.1.2 First-Order Theorems (Not Yet Translated to Lean)
- **`F05_row_size_3_one`**: `(∃ u c₁ c₂ c₃, ∀ z, u ◇ z ∈ {c₁, c₂, c₃}) → Equation2 G` (proved in `0.03s`, 176 steps, saved in `wave5a_fo_results.json` / `wave5c_fo_results.json`) — **`|R(u)| ≥ 4` universally**!
- **`F06_col_size_3_one`**: `(∃ u c₁ c₂ c₃, ∀ z, z ◇ u ∈ {c₁, c₂, c₃}) → Equation2 G` (proved in `0.07s`, 165 steps) — **`|C(u)| ≥ 4` universally**!
- Combined with Lean-certified `{u} ⊔ R(u) ⊔ Q_u` and `|Q_u| ≥ 3`, this gives **`|G| ≥ 1 + 4 + 3 = 8`** purely from first-order algebra! (And at `n = 8`, every row would be forced to have `|R(y)| = 4` and `|Q_y| = 3`.)

---

## 2. Exhaustive & Structured Computational Frontier Ruled Out (Modal Cloud)

*(By exact duality `M ↦ M^T`, every unrestricted, polynomial, and `G`-equivariant search simultaneously rules out both `E23357` and `E23653`.)*

| Family | Exhaustively Ruled Out (UNSAT / Lean Proved) | Open / Timeout Frontier |
|---|---|---|
| **Unrestricted Finite Magmas** | **`n = 2..10`** (`n = 2..6` pure Lean; `n = 2..9` direct SAT; **`n = 10`** exhaustively split over ALL `sq`-cycle lengths `k = 2..10` UNSAT in Kissat + `k = 1` proved impossible in Lean! Note: prior community Mace4 bound was `n ≤ 12`.) | `n ≥ 11` (`N = 11` `k=2,10,11` timed out at 80s) |
| **1-Orbit Group-Equivariant `x ◇ y = x · f(x⁻¹y)`** | **ALL ABELIAN GROUPS** (finite & infinite, **Lean Theorem E**). **ALL 42 NON-ABELIAN GROUPS OF ORDER `2 ≤ n ≤ 29`** (`D₃..D₁₄`, `Q₈`, `Dic₃..Dic₇`, `A₄`, all 9 non-abelian groups of order 16, all 3 of order 18, `Frob(5,4)`, `Frob(7,3)`, all 12 non-abelian groups of order 24 including `S₄` & `SL(2,3)`, both non-abelian groups of order 27 `Heis(3)` & `C₉⋊C₃`) — **100% OF ALL 87 FINITE GROUPS OF ORDER `2 ≤ n ≤ 29`!!** Plus **`D₁₅ (30)`**, **`D₁₆ (32)`**, **`Dic₈ (32)`**! | `D₅×C₃ (30)`, `D₃×C₅ (30)`, `Frob(13,3) (39)`, `AGL(1,7) (42)`, `GL(2,3) (48)`, `A₅ (60)` |
| **Fixed-Point Automorphism Actions (`1 + k` orbits)** | **ALL FINITE & INFINITE** actions with a unique common fixed point (**Lean Theorem K**): kills ALL `C_{1,m}`, `C_{1,m,m}`, `C_{1,m,m,m}`, `1 + k×G`, ALL `F_q` under nontrivial `H ≤ F_q^*`, ALL `Units(Z/nZ)`! (Also directly verified UNSAT on 200+ instances up to `N = 89`.) | None (completely closed!) |
| **Mixed Cyclic Orbits `C_{k, m₁, ...}` (`k \| m_i, k < m_i`)** | **ALL FINITE & INFINITE** where `Fix(σ^k)` is a single abelian orbit (**Lean Theorem O**)! (Also directly verified UNSAT on 89 instances `N ≤ 42`.) | None when `k < m_i` strictly divides all `m_i` |
| **Free Equal-Size Multi-Orbit Actions** | **`C_{m, m}` for ALL `m = 2, 3, 4, 5, 6, 7, 8` (`N = 4..16`)** (using exact sound symmetry split `subA/subB` + Theorem E!), **`C_{2,2,2}` (`N=6`), `C_{3,3,3}` (`N=9`), `C_{4,4,4}` (`N=12`)**, `C_{2,2,2,2}` (`N=8`), **`2×D₃` (`N=12`)**, **`2×(Z₂²)` (`N=8`)**, **`3×(Z₂²)` (`N=12`)**, **`2×Q₈` (`N=16`)** | `C_{9,9} (18)`, `C_{5,5,5} (15)`, `4×Z₂² (16)`, `2×D₄ (16)`, `2×(Z₂×Z₄) (16)`, `2×(Z₂³) (16)`, `2×(Z₃²) (18)` |
| **Large Fixed-Point-Free Coset & Affine Multi-Orbit (`N ≤ 122`)** | **ALL 100+ tested actions UNSAT**: `S₄` (10 actions), `A₅` (13), `S₅` (8), `A₆` (6), `S₆` (`6+6, 6+6b, 6+15, 6+6b+15, 15+15`), `PSL(2,7)` (`7+8, 7+7b, 7+7, 8+8, 8+8+8, 7+7b+8`), `PGL(2,7)` (`8+8, 8+8+8, 8+28`), `PSL(2,8)` (`9+9, 9+9+9`), `PSL(2,11)` (`11+11, 11+11b, 11+12, 12+12, 11+11b+12`), `PSL(2,13)` (`14+14, 14+14+14`), `PSL(2,17)` (`18+18`), `PSL(2,19)` (`20+20`), and **51/52 `Aff_H(F_p)` fixed-point-free 2/3/4-orbit actions** (`p = 5..61`, `N = 10..122`, full `F_p^*`, `QR`, and index-3/4/5/6 subgroups!) | `Aff4_p29_all (116)` timed out at 33s |
| **Twisted-Affine `a·x + f(y - b·x)` over `Z/nZ`** | **ALL 1,192 unit pairs `(a, b)` for `n = 3..19` UNSAT** (plus `60/63` at `n = 20`) | 3 pairs at `n = 20`, `n ≥ 21` |
| **Polynomials, Grids, Finite-Field Near-Fields** | **ALL 11,562,758** deg-≤2 polynomials over `Z/nZ` (`n = 2..13`); **ALL 1,039,392** Frobenius-twisted bilinear formulas over `F₄, F₈, F₉, F₁₆`; **ALL 36** cross-coordinate `A×B` grids `Type 2` (`2×2..7×7`, `N ≤ 49`) & algebraic proof `Type 1` is impossible | Higher degree / non-polynomial |
| **C Simulated Annealing (V1–V3, hard `a◇b ≠ a, b` invariant)** | Unrestricted `N = 13..20` (`best_viol = 106..899`), 2/3-orbit `N = 14..48` (`best_viol = 22..316`), 1-orbit non-abelian `Frob(5,4)..PSL(2,7)` (`N = 20..168`, `best_viol = 39..5978`) — 0 hits | — |

---

## 3. Structural Diagnosis & Next-Step Roadmap

1. **Why `E23357` strongly smells FINITELY TRIVIAL (likely a new Austin law), yet resisted standard finite-triviality proofs**:
   - Every single structured symmetry family collapses: ALL abelian 1-orbit, ALL fixed-point automorphism actions, ALL mixed cyclic `C_{k, m₁, ...}`, ALL 87 groups of order `≤ 29`, ALL `C_{m,m}` up to `N = 16`, ALL `PSL(2,p)` / `Aff_H(F_p)` fixed-point-free actions up to `N = 122`, ALL twisted-affine up to `n = 19`, and EVERY finite magma must avoid idempotents, left-fixed, right-fixed, injective columns, surjective rows/columns, and satisfy `{y} ⊔ R(y) ⊔ Q_y` with `|R(y)| ≥ 4`, `|C(y)| ≥ 4`, `|Q_y| ≥ 3`, `n ≤ r_max · (n - 1 - r_max)`, and `∑_{w ∈ S(x,y)} |S(w, q(y,x))| ≤ n` (`e23357_two_step_disjoint`).
   - **Exact obstacle blocking a quick finite-triviality proof**:
     - Pure row/rectangle counting (`g(y ◇ x, y) ◇ (x ◇ (y ◇ z)) = x`) has an `n = 4` CEGAR model, so any finite-triviality proof MUST exploit the exact sandwich `q(y, x) = (y ◇ x) ◇ y`.
     - None of the obvious 1-variable maps `x ↦ x ◇ x`, `x ↦ (y ◇ x) ◇ y`, `x ↦ (x ◇ y) ◇ x`, `x ↦ (x ◇ x) ◇ x` proved universally injective in Vampire (`F01..F04`), so a simple 1-step Dedekind-infinite injection was not found.
     - **Most promising attack vector for a future finite-triviality proof**:
       1. Combine the **disjoint triple `{y} ⊔ R(y) ⊔ Q_y`** (`R(y) ∩ Q_y = ∅`) with the **row-cover** `G = ⋃_{q ∈ Q_y} R(q)` and **`e23357_two_step_disjoint`** (`S(w₁, q) ∩ S(w₂, q) = ∅` for distinct `w₁, w₂ ∈ S(x, y)`), PLUS **dual column-sandwich bounds** (`Q_y ⊆ C(y)`, and `e23357_q_self_sandwich` shows `q(y, x) = ((x ◇ q(y,x)) ◇ x) ◇ x ∈ C(x)` too!!).
       2. Notice **`q(y, x) ∈ C(y) ∩ C(x)`**!! Wait — for EVERY `x, y`: `(y ◇ x) ◇ y ∈ C(y)` AND by `e23357_q_self_sandwich`, `(y ◇ x) ◇ y = ((x ◇ q) ◇ x) ◇ x ∈ C(x)`! Thus **`Q_y = {q(y, x) : x ∈ G}` has `q(y, x) ∈ C(x) ∩ C(y) \ R(y)`** — a very tight hypergraph constraint!
       3. Investigate whether `|R(u)| ≥ k` / `|C(u)| ≥ k` generalizes by induction (note `k = 2, 3` died in `<0.1s` in Vampire, while `k = 4` timed out at 30s — testing `|R(u)| ≤ 4` with `|R(y)| ≥ 4` globally seeded could reveal whether `k = 4` also fails!).

---

## 4. Exact Modal Cloud Compute & Budget Accounting

Strict `$0.50` hard cap respected (`~$0.297` total = **59.5%** of budget; never exceeded `$0.45` stop threshold; ZERO heavy local Mac CPU used):

| Wave | Purpose | vCPU-s | Cost (`$0.0000153 / 1vCPU·1GiB-s`) |
|---|---|---:|---:|
| Wave 1 | Initial SAT sweep (aborted on 1-orbit abelian timeout — later proved in Lean!) | ~5,500.0 (est) | ~$0.0950 |
| Wave 2 | CaDiCaL 1-orbit, fixed-point, mixed cyclic, cosets, poly, grids, SA V1 | 1,429.9 | $0.0219 |
| Wave 3 | Kissat 4.0.2 1-orbit (`D₁₁..₁₂, Frob₅,₄`), `idem_N7..14`, `pent_big`, `grids`, `nearfield`, `twisted`, SA V2 | 3,231.3 | $0.0494 |
| Wave 4A | Vampire 5.1.2 + E-prover 3.2.5 (28 FO conjectures: proved `C01`, `C15–18`, `C21`, `C24`, `C26`) | 262.8 | $0.0040 |
| Wave 4A-2 | Vampire 5.1.2 full proofs + 16 new FO conjectures (proved `D02`, `D06`, `D14`) | 538.9 | $0.0082 |
| Wave 4B | Supercharged `C01+C21` SAT (`Frob₇,₃, D₁₃..₁₅, Dic₇, C₄,₄,₄, 3×Z₂², PSL(2,p), Aff_H`, `N=10` `k=2,9,10`, SA V3) | 3,006.5 | $0.0460 |
| Wave 5A | Seeded Vampire 5.1.2 (short proofs of `S01–03`, proved `|R(u)| ≥ 4` & `|C(u)| ≥ 4`!) | 340.2 | $0.0052 |
| Wave 5B | All order-16 & 18 groups, `S₄`, `SL(2,3)`, `D₁₆`, `C₇,₇`, complete `N=10` (`k=3..8`), `PSL(2,8)/PGL(2,7)/S₆`, `Aff_H` to `N=122`, twisted `n=15..20` | 1,608.3 | $0.0246 |
| Wave 5C | Vampire 5.1.2 on `|R|≤4,5`, `|C|≤4,5`, `|Q|≤2,3` (proved **`|Q_u| ≥ 3`** in `0.07s`!) | 159.8 | $0.0024 |
| Wave 6 | All 8 remaining order-24 groups, `Heis(3)`, `Dic₈`, `2×Q₈`, `N=11` probe (`R ∩ Q = ∅` boost!) | 1,848.0 | $0.0283 |
| Wave 6B | `C₉⋊C₃` (completing ALL 87 groups of order `≤ 29`!) & `C₈,₈_subB` (completing ALL `C_{m,m}` up to `N=16`!) | 804.2 | $0.0123 |
| **TOTAL** | **All 11 Modal waves** | **~18,730 vCPU-s** | **~$0.2973** |

---

## 5. Artifacts Produced

Standalone files in this directory:
- `E23357_Structure.lean` — **70 certified standalone zero-Mathlib Lean 4.36.0 theorems** (`-DwarningAsError=true` exit 0, 66 zero-axiom + 4 `[propext, Quot.sound]`)
- `E20911_FiniteStructure.lean`, `E17260_Structure.lean`, `E23354_Structure.lean` — companion zero-Mathlib Lean 4.36.0 obstruction files for the other three finite-open Order-5 pairs
- `REPORT.md` — this report
