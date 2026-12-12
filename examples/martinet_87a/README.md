# Totally Real Martinet Constant `C_87 <= 770.643156` & Bonus Real Sum-Product `C_84b <= 1.94573`

Unconditional, zero-GRH proof that the **ordinary unramified Hilbert 2-class field tower** of the degree-12 totally real field $K_H$ of Hajir–Maire (2002) and Hajir–Maire–Ramakrishna (2019) is infinite (zero tame cutting needed), resolving `[HMR2019, §3.3.4]` and establishing:

- **Martinet's constant (`87a`):**
  $$C_{87} \le \operatorname{rd}(K_H) = \bigl(7^{10}\cdot 13^7\cdot 29^4\cdot 41^4\cdot 97\cdot 113^2\bigr)^{1/12} = 770.6431553972485\dots < 770.643156$$
  — beating `[FS2026]` (`833.2436469*`) by **62.6005 points (-7.51%)** and published `[HMR2019]` (`857.5662`) by **86.9230 points (-10.14%)**.
- **Bonus real sum-product (`84b`):** Substituting our unconditional $\operatorname{rd}(K_H) < 770.643156$ on the exact same base field $K_H$ directly into `../sum_product_c84b/verify_c84b.py` sharpens $C_{84b}$ from `1.94828*` (`[Iqb2026d]`, PR `#619`) down to:
  $$C_{84b} \le 1.945724277051 < \frac{194573}{100000} = 1.94573 \qquad (c \ge 0.054275722949).$$

## Core Proof Mechanism (see [`PROOF.md`](PROOF.md))

**Theorem 1 (Characteristic-2 Galois–Jordan-Block Refinement of Golod–Shafarevich):** For a quadratic extension $K/k$ of totally real number fields with Galois involution $\sigma$, if $G = \operatorname{Gal}(K_\emptyset^{(2)}/K)$ is finite and $\sigma$ acts trivially on $G/G_2 \cong \operatorname{Cl}(K)/2$, lifting conjugation by $\sigma$ to a minimal presentation $1 \to R \to F \to G \to 1$ acts as the identity on $F_2/F_3$, forcing $(\sigma - 1)(V_R) \subseteq \ker(V_R \to F_2/F_3) = (R \cap F_3)/(R^2[F, R])$. Combined with the $\sigma$-equivariant Shafarevich–Tate–Nakayama isomorphism, every surviving Jordan block on $E_K/E_K^2$ forces a minimal relation of Zassenhaus depth $\ge 3$, yielding $P_{\mathcal{P}}(t) \le 1 - dt + (d + n - s_u)t^2 + s_u t^3$.

On $K_H = k(\sqrt{\eta})$ ($n = 12$), nine explicit totally positive genus generators $b_1, \dots, b_9 \in \mathbb{Z}[z]/(f_k)$ (certified everywhere unramified via explicit Bézout + mod-4 identities and linearly independent via a $9 \times 9$ Hensel/Legendre certificate) give $d \ge 9$, while an explicit negative-norm Pell unit $u \in \mathcal{O}_{K_H}^\times$ with $u \sigma(u) = -1$ gives $s_u \ge 1$. For $d \ge 10$, ordinary Golod–Shafarevich contradicts finiteness; for $d = 9$, $\sigma$ acts trivially on $G/G_2$ and $P_{\mathcal{P}}(9/40) \le -71/64000 < 0$, contradicting Vinberg's theorem.

## Quick Verification

```bash
# 1. Check SHA-256 checksums
shasum -a 256 -c SHA256SUMS.txt

# 2. Standalone zero-Mathlib Lean 4.36.0 proof (13 theorems, zero sorry, zero native_decide)
lean -DwarningAsError=true C87aMartinet.lean

# 3. Pure Python stdlib zero-float verifier + 6/6 negative controls
python3 verify_c87a.py --self-test

# 4. Zero-GRH PARI/GP verifier (nfinit + rnfdisc only, zero bnfinit)
gp -fq verify_c87a.gp

# 5. Bonus 80-digit outward-rounded real sum-product verifier (C_84b <= 1.94573)
python3 verify_c84b_bonus.py
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini); all mathematical proofs, Lean 4 theorems, axioms, and zero-float Python/PARI verifiers were independently audited and verified by the author.
