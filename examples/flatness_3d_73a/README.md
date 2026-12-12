# Exact Zero-Float Proof of `Flt_0(3) <= 3.35` and `Flt(3) <= 107/40 + 2/sqrt(3) < 3.82971` (`73a`)

**Author:** Rahim Iqbal (`@abdulrahimiqbal`)  
**Target Constant:** `teorth/optimizationproblems` `73a` — 3D Flatness Constant $\mathrm{Flt}(3)$

## Main Theorems

1. **Certified Origin-Symmetric Upper Bound:**
   $$\mathrm{Flt}_0(3) \;\le\; \frac{67}{20} \;=\; 3.35$$
2. **New Record Upper Bound for $\mathrm{Flt}(3)$** (via an elementary 6-line duality & contraction reduction to Hurkens' $\mathrm{Flt}(2) = 1 + 2/\sqrt{3}$, **without** using the Iriyeh–Shibata 3D Mahler volume theorem):
   $$\mathrm{Flt}(3) \;\le\; 1 + \frac{2}{\sqrt{3}} + \frac{1}{2}\mathrm{Flt}_0(3) \;\le\; \frac{107}{40} + \frac{2}{\sqrt{3}} \;=\; 3.829700538\ldots \;<\; \mathbf{3.82971} \;<\; 3.830$$
   - Improves the published bound `< 3.972` of Averkov–Codenotti–Macchia–Santos (`[ACMS2021]`) by **`0.142`** (closing **25.5%** of the open gap above `2 + √2 ≈ 3.4142`).
3. **Companion Rational Lower Bound for $\mathrm{Flt}_0(3)$:**
   An explicit 4-facet Class 4 rational body certifies $\mathrm{Flt}_0(3) \ge \frac{2523759254}{764273209} = 3.30216894\ldots$ (and $3.30216948\ldots$ at $a = 1 - 1/\sqrt{3}, b = 1/3$), pinning down $\mathrm{Flt}_0(3)$ to within **1.45%** (`0.0478`) and placing our $\mathrm{Flt}(3)$ bound within **`0.024`** of the theoretical ceiling (`3.8058...`) of the duality reduction.

## Directory Contents

| File | Role |
|---|---|
| [`paper.tex`](./paper.tex) | Self-contained manuscript with complete proofs of the duality reduction, maximal polytope & coplanar-contact lemmas, $D_{\max}\in\{1,2,3\}$, $15$-class breakdown, and verification architecture |
| [`classes_15_spec.txt`](./classes_15_spec.txt) | Exact integer specification of all 15 $GL(3,\mathbb{Z})$ classes, stabilizer matrices, orbit coset witnesses, polar face polygons, and fundamental domains |
| [`certs/cert_c01.bin.xz`..`cert_c15.bin.xz`](./certs) | Compressed pre-order binary proof trees for all 15 classes (`82,319,805` total nodes, `22 MB` total compressed; largest file `8.6 MB`) |
| [`verify_73a_exact.c`](./verify_73a_exact.c) | Independent zero-float pure C11 (`__int128`) verifier (zero shared code with solver; replays all `82,319,805` nodes directly from `.bin.xz` in `~33s` + runs `10/10` adversarial tamper checks) |
| [`verify_73a_exact.py`](./verify_73a_exact.py) | Independent zero-float pure-Python (`fractions.Fraction`, stdlib only) verifier: proves $D_{\max}\in\{1,2,3\}$, independently derives all 15 $GL(3,\mathbb{Z})$ classes, verifies exact disjoint-interior symmetry tilings, certifies the Class 4 rational lower bound, and replays proof trees |
| [`Flt3DCore.lean`](./Flt3DCore.lean) | Standalone zero-Mathlib Lean 4.36 kernel formalization proving the exact integer inequalities (`3.82971`, `3.830`), `d456_no_empty_octahedron`, `cramer_width_bound`, and convex-combination soundness of all four leaf rules (`adm_convex_sound`, `width_convex_in_A`, `sym_psi_convex_sound`, `mink_k3_convex_in_A`) |
| [`solve_73a_prod.cpp`](./solve_73a_prod.cpp), [`classes_15_poly.h`](./classes_15_poly.h) | Reproducible C++20 certificate generator (rebuilds all 15 proof certificates from scratch in `~3.5 min` on 6 cores) |

## Quick Verification (~40 seconds total)

### 1. Full 82.3M-node zero-float C11 replay + 10/10 tamper tests (~33s)
```bash
cc -O3 -std=c11 -Wall -Wextra -Werror verify_73a_exact.c -o verify_73a_exact
./verify_73a_exact classes_15_spec.txt certs 335 100 382971 100000 --self-test
```

### 2. Independent pure-Python `Fraction` classification, tiling, lower-bound & tree verification (~6s)
```bash
python3 verify_73a_exact.py classes_15_spec.txt certs --Wp 335 --Wq 100 --Bp 382971 --Bq 100000
# Pass --max-python-bytes 0 to replay all 15 trees in arbitrary-precision Python Fraction
```

### 3. Lean 4 kernel soundness & rational-bound check (~2s, zero Mathlib required)
```bash
lean Flt3DCore.lean
```

### 4. (Optional) Regenerate all 15 certificates from scratch (~3.5 min on 6 cores)
```bash
c++ -O3 -std=c++20 -pthread solve_73a_prod.cpp -o solve_73a_prod
mkdir -p certs_rebuilt
./solve_73a_prod 335 100 30000000 6 certs_rebuilt
```
