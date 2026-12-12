# Cutoff $R \le 2^{112}$ for the Erdős–Gyárfás Balanced-Coloring Conjecture (Erdős Problem #617)

Standalone, **zero-import, zero-Mathlib** Lean 4.36.0 formalization proving that for every integer $r \ge 2^{112}$, every symmetric $r$-coloring of the edges of $K_{r^2+1}$ contains $r + 1$ vertices spanning edges of at most $r - 1$ colors (missing at least one color):

$$C_{101} = R \;\le\; 2^{112} \approx 5.192 \times 10^{33}.$$

This improves the previous world record $R \le 2^{143}$ (`[SA617c]`, Sneiderman & OpenAI GPT-6.2 Astra, Nov 2026) by **31 bits** (a factor of $2^{31} = 2{,}147{,}483{,}648\times$), while completely eliminating Mathlib and real analysis.

## Five Key Mathematical Upgrades

1. **Two-clique bad-representative filtering** ($L_{\text{circ}} = 555/1000$, $\text{FILL} = 394/1000$): filters bad representatives directly in the sender law, slashing the circular arc circumference from $0.75 r$ (`[SA617c]`) to $0.555 r$ and increasing the fill budget by $+75\%$ (from $0.225$ to $0.394$) while bounding lost eligibility by $\le 0.008$.
2. **Single-pass pruning** ($\tau = 497/1000$): replaces `[SA617c]`'s three-pass pruning with a single peeling pass and 2 width bands ($Y^* \in [1, 6/5]$ and $[6/5, 2]$).
3. **Decoupled auxiliary trimming** ($\tau_a = 0.28$, $\tau_{\text{rep}} = 0.18$): drops arrival pricing from $K = 1120$ (`[SA617c]`) to $K = 400$ ($\approx 6$ bits saved on its own).
4. **Discrete rational geometric grid width extraction** ($q = 513/512$, $L_{\text{save}} = 558/1000$): replaces `Real`/`Real.log` calculus with an exact rational step bound certifying $R_1 \cdot S_1^4 \le 2^{112}$ and $R_2 \cdot S_2^4 \le 2^{112}$ with zero Mathlib.
5. **Cell-sharp quadratic row charge + two-pass oversampling** (`RM_INT = 32`, `k_over = 1025/1024`, 28 cells total): every cell closes with strict positive rational margin ($\ge 0.000803$ exact; $\ge 0.000209$ in the Lean sandwich).

## Contents

- [`Erdos617Cutoff112.lean`](Erdos617Cutoff112.lean): Standalone zero-import Lean 4.36.0 proof (`23,133` lines, zero `import`, zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option`, zero custom axioms).
- [`PROOF.md`](PROOF.md): Mathematical overview, parameter table, and comparison against `[SA617c]`.
- [`verify_cutoff_112.py`](verify_cutoff_112.py): Independent pure-Python `fractions.Fraction` verifier of all shortage, discrete width, and 28-cell numerical inequalities.
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests of all deliverables.

## Quick Verification

### 1. Exact-Rational Numerical Certificate (< 1s)
```bash
python3 verify_cutoff_112.py
```

### 2. Standalone Zero-Import Lean 4.36.0 Compilation & External Type/Axiom Check
```bash
lean -DwarningAsError=true -o Erdos617Cutoff112.olean Erdos617Cutoff112.lean
LEAN_PATH=. lean --stdin <<'EOF'
import Erdos617Cutoff112
#check @Erdos617Cutoff112.erdos_617_cutoff_112
#check @Erdos617Cutoff112.erdos_617_cutoff_112_unordered
#check @Erdos617Cutoff112.erdos_617_cutoff_112_list
#print axioms Erdos617Cutoff112.erdos_617_cutoff_112
#print axioms Erdos617Cutoff112.erdos_617_cutoff_112_unordered
#print axioms Erdos617Cutoff112.erdos_617_cutoff_112_list
EOF
```

Expected output: exit code `0`, zero warnings, and all three exported theorems depend **only** on `[propext, Classical.choice, Quot.sound]`:
- `Erdos617Cutoff112.erdos_617_cutoff_112`: symmetric `Fin (r * r + 1) → Fin (r * r + 1) → Fin r` coloring (`2 ^ 112 ≤ r`)
- `Erdos617Cutoff112.erdos_617_cutoff_112_unordered`: unordered-pair (`u.val < v.val`) coloring without symmetry assumption
- `Erdos617Cutoff112.erdos_617_cutoff_112_list`: `List.Nodup` subset formulation

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini) for proof discovery, parameter optimization, exact-rational verification, and standalone zero-import Lean 4.36.0 formalization; all statements, axioms, and builds were independently audited and verified by the author.
