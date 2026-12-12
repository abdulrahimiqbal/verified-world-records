# Exact Pure-Shannon Proof of $C_{3b} \le C_{\mathrm{all}} \le \frac{122}{67}$

Standalone, zero-Mathlib Lean 4.36.0 formalization and exact zero-float certificate proving the new world-record upper bound on the **3-slope Katz–Tao sum–difference constant** (`C_3b`) across **every discrete abelian group $G$** (no $2$-torsion-free assumption required):

$$67\,H(X - Y) \;\le\; 46\,H(X) + 46\,H(Y) + 30\,H(X + Y)$$
$$C_{3b} \;\le\; C_{\mathrm{all}} \;\le\; \frac{122}{67} = 1.8208955223880597\ldots < 1.82089553$$

| Target (`teorth/optimizationproblems` `3b`) | Previous Record (`[F2026]`) | This Work (`Q7`) | Improvement | Complexity |
| :--- | :--- | :--- | :--- | :--- |
| **`C_3b`** (2-torsion-free abelian groups) | `209357544569848128 / 114631769327023765` (`1.8263483657...`) | **`122 / 67`** (`1.8208955224...`) | `-0.00545284...` | **7 vertices, 24 rows, 0 non-Shannon lemmas** (vs. 42 vertices, 540 rows, 72 non-Shannon lemmas) |
| **`C_all`** (all abelian groups) | `10304335425987192362 / 5641833174538280329` (`1.8264161855...`) | **`122 / 67`** (`1.8208955224...`) | `-0.00552066...` | **Zero 2-torsion assumption, pure $\mathbb{Z}$ linear algebra** |

## Contents

- [`PROOF.md`](PROOF.md): Complete 1-page self-contained mathematical proof (random selector reduction, `Q7` construction, exact exchangeability proofs, and all 24 weighted rows).
- [`C3bKatzTao.lean`](C3bKatzTao.lean): Standalone zero-Mathlib (`Init`-only) Lean 4.36.0 proof (1,149 lines, zero `import`, zero `sorry`, zero `native_decide`, zero custom axioms; depends **only** on `[propext, Quot.sound]` — not even `Classical.choice`!).
- [`AuditAxioms.lean`](AuditAxioms.lean): External `.olean` axiom-audit driver.
- [`cert_q7_122_67.json`](cert_q7_122_67.json): Machine-readable exact integer/rational certificate (`3` CI rows + `21` submodularity rows over `32` classes / `49` flats).
- [`verify_c3b.py`](verify_c3b.py): Pure Python 3 standard library zero-float verifier (exact $\mathbb{Z}$-HNF module closure + AST zero-float self-check + 10 adversarial negative controls).
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests of all deliverables.

## Quick Verification

### 1. Pure-Python Zero-Float Verifier & Adversarial Suite (11 checks, < 1s)
```bash
python3 verify_c3b.py cert_q7_122_67.json --self-test
```

### 2. Standalone Zero-Mathlib Lean 4.36.0 Compilation & Axiom Audit
```bash
lean -DwarningAsError=true -o C3bKatzTao.olean C3bKatzTao.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```
Expected output: exit code `0`, zero warnings, and:
- `C3bKatzTao.katz_tao_diff_injective` — axioms: `[propext, Quot.sound]`
- `C3bKatzTao.katz_tao_unconditional` — axioms: `[propext, Quot.sound]`
- `C3bKatzTao.katz_tao_weight_sum` — **no axioms**
- `C3bKatzTao.katz_tao_beats_f2026_2torsion_free` — axioms: `[propext, Quot.sound]`
- `C3bKatzTao.katz_tao_beats_f2026_all_groups` — axioms: `[propext, Quot.sound]`

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini) for architecture discovery, LP certificate extraction, verifier construction, and standalone Lean 4.36.0 formalization; all mathematical steps, exchangeability laws, axioms, and builds were independently audited and verified by the author.
