# Erdős Problem #500 (Turán's Tetrahedron Problem) — Verified Exact Upper Bounds (`M7+` & `M7++`)

## Verified Exact Upper Bounds

Let $\pi(K_4^{(3)})$ denote the Turán density of the complete 3-uniform hypergraph on 4 vertices. This directory provides two standalone, zero-floating-point-gap exact rational flag-algebra certificates:

$$\text{\textbf{M7+}:} \quad \pi(K_4^{(3)}) \;\le\; \frac{44{,}979{,}608{,}298{,}718{,}469}{80{,}640{,}000{,}000{,}000{,}000} \;=\; 0.5577828410059329\dots$$

$$\text{\textbf{M7++}:} \quad \pi(K_4^{(3)}) \;\le\; \frac{780{,}895{,}472{,}174{,}385{,}553{,}481{,}899}{1{,}400{,}000{,}000{,}000{,}000{,}000{,}000{,}000} \;=\; 0.5577824801245611\dots$$

| Benchmark | Exact Rational Bound | Decimal | Delta vs. Oct 2026 |
| --- | --- | --- | --- |
| Baber (2012) | — | `0.5615000000` | `+3.711e-3` |
| Jeong–Park–Im–Lee–Yang (Oct 2026, `arXiv:2609.27495v2`) | `14993367693127837 / 26880000000000000` | `0.557788976678863` | `0` (baseline) |
| **This package (`M7+`)** | **`44979608298718469 / 80640000000000000`** | **`0.557782841005933`** | **`-6.135673e-6`** |
| **This package (`M7++`)** | **`780895472174385553481899 / 1400000000000000000000000`** | **`0.557782480124561`** | **`-6.496554e-6`** |
| Turán Conjecture (1941, lower bound) | `5 / 9` | `0.555555555555556` | — |

### What Is New

- **`M7+` (`K4_turan_m7_plus_exact_certificate.json.gz`):**
  Extends `M7-all5-32` (32 seven-vertex flag-algebra PSD blocks + scalar degree-stationarity $S = 0$) with **40 linearly independent exact 7-vertex higher-root degree-stationarity equalities**:
  - $E_F = \llbracket F \cdot (d_0 - d_1) \rrbracket_5 = 0$ for 5-vertex labeled flags $F$ (denominator $2520 \mid 5040$)
  - $D_H = \llbracket H \cdot (d_0 - \pi^{\sigma_4}(\rho)) \rrbracket_4 = 0$ for 4-vertex labeled flags $H$ (denominator $2520 \mid 5040$)
  All 774 integer factor rows across all 32 blocks ($Q_b = F_b^\top F_b \succeq 0$, scale $M = 16{,}000{,}000$, common denominator $5040 \cdot M^2$) were scanned across all 13,051,375 raw 7-vertex $K_4^{(3)}$-free extensions in overflow-free `__int128` arithmetic (`m7_plus_oracle.cpp`) and cross-audited bit-for-bit against the pure-Python `fractions.Fraction` verifier (`verify_certificate.py`).

- **`M7++` (`K4_turan_m7pp_exact_certificate.json.gz`):**
  Extends `M7+` (using the certified prior bound $B_0 = 557783 / 1000000 > \text{M7+} \ge \pi(K_4^{(3)})$) with:
  1. **4 second-order $r = 4$ ($s = 5$) blow-up concavity PSD blocks** $R_t = F_{4,t}^\top F_{4,t} \succeq 0$ (`128` exact integer rows), and
  2. **215 cubic $r = 4$ ($s = 5$) single-flag subset-heredity terms** $u_{t,a}^2 \ge 0$,
  scanned globally across all 13,051,375 raw 7-vertex $K_4^{(3)}$-free extensions in exact `__int128` arithmetic and cross-audited bit-for-bit in pure Python `fractions.Fraction` (`verify_m7pp_certificate.py`).

### Reproduce Verification Locally (Zero Dependencies)

```bash
cd examples/erdos_500
python3 verify_certificate.py          # Verifies M7+ exact rational certificate
python3 verify_m7pp_certificate.py     # Verifies M7++ exact rational certificate
```

### Author & Attribution

- **Author:** Rahim Iqbal (`@abdulrahimiqbal`)
- **AI Assistance:** Flag-algebra optimization, exact `__int128` oracle implementation, and pure-Python `fractions.Fraction` verifiers were developed with AI assistance and independently verified by Rahim Iqbal.
