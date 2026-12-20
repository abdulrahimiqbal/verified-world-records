# Certified Upper Bound for Constant $C_{1c}$ (Barnard–Steinerberger Autocorrelation Constant)

**Headline Result:**
$$C_{1c} \le \frac{821507}{2000000} = 0.4107535$$

This strictly improves the previous world record $82151/200000 = 0.410755$ (`[Tir2026-1c]`) by $3/2000000 = 1.5 \times 10^{-6}$ (and lowers `[See2026-1c]` by $10/2000000 = 5.0 \times 10^{-6}$).

## Mathematical Innovations

Building on the doubled-circle periodic reduction $\mathbb{T}_{2L_0}$ ($L_0 = 2\pi/\omega \in (1.398311, 1.398312)$, $\omega = 44934094579/10^{10}$, $2L_0 > 2$) of `[See2026-1c]` and `[Tir2026-1c]`, we introduce four exact analytic strengthenings:

1. **Exact Trigonometric Central-Lift Lower Bound via Piecewise-Linear Pythagorean Tangents (Replacing Young's Inequality):**
   For $|y| \le r \le |z|_{L_0} \le z_{\mathrm{cut}}$ with $z_{\mathrm{cut}} + r < L_0/2$, monotonicity of $\phi(w) = 1 - \cos(\omega w)$ on $[0, L_0/2]$ gives
   $$\phi(z - y) \ge \phi(|z|_{L_0} - r) = 1 - \cos(\omega r)\,t - \sin(\omega r)\sqrt{1 - t^2}, \qquad t = \cos(\omega z).$$
   For any rational Pythagorean triple $(a, b, c)$ with $a^2 + b^2 = c^2$ ($b, c > 0$) and $t_0 = a/c$, $s_0 = b/c$, the exact algebraic identity $(c t_d - a t_n)^2 - b^2(t_d^2 - t_n^2) = (a t_d - c t_n)^2 \ge 0$ certifies $\sqrt{1 - t^2} \le (1 - t_0 t)/s_0$ on $[-1, 1]$, yielding an exact piecewise-linear lower bound across $8$–$10$ Pythagorean segments on $(t_{\mathrm{cut}}, t_{\mathrm{zero}}]$ and lifting the central-lift guard $\Lambda_*$ without any Young-inequality loss.

2. **Exact Fourier-Phase Variance Bound in Lemma 4 (Eliminating the $z_{\mathrm{rect}}$ Curvature Loss):**
   For each opposite-lift arc $A \subset S_k$ (or $\widetilde{S}_k$) of width $\le z_{\mathrm{rect}} < L_0/2$, writing $\widehat{\mu}_A(\omega) = p_A \rho_A e^{i\omega \theta_A}$ ($\rho_A = 1 - s_A \in [0, 1]$), the angle span $\omega z_{\mathrm{rect}} < \pi$ guarantees $\theta_A \in [a_1, a_2]$. Testing the $L_0$-safe cosine window $W_R^{2L_0}(w) = \mathbf{1}_{|w|_{2L_0} \le R}(1 - \phi(w)/\phi(R))$ centered at $\theta_A - \theta_0$ (with $|(z - y) - (\theta_A - \theta_0)| \le z_{\mathrm{rect}} + 2r < L_0 - R$ and $\int_{-R}^R W_R^{2L_0}(w)\,dw \le \frac{4}{3}R$ for $\omega R < \pi/2$) yields
   $$s_A \ge (1 - \eta_v)\,c_{\mathrm{curv}}\,\gamma_0\,\tilde{p}^2 - \epsilon_\phi - \frac{\omega^2}{2}v, \qquad c_{\mathrm{curv}} = \frac{\phi_{\mathrm{lo}}(R_{\mathrm{test}})}{R_{\mathrm{test}}^2} \ge 10.044,$$
   replacing the previous rectangle-diameter curvature $8.212$ and cutting the opposite-lift penalty $\mathcal{E}$ by $\approx 22\%$. Inside each rectangle $A \times B$, $\Phi_{A, B} \ge p_A p_B (s_A + s_B - s_A s_B)$; whenever $s_A, s_B < b$, $2 s_A s_B \le b(s_A + s_B)$ gives $s_A + s_B - s_A s_B \ge (1 - b/2)(s_A + s_B)$.

3. **Legendre-Dual $\delta$-Budget Coupling Between Disjoint $H_{\mathrm{opp}}$ and $H_{\mathrm{ann}}$:**
   Because the opposite-lift rectangles $H_{\mathrm{opp}} \subset (U_0 \cup (L_0 + U_0))^2$ and the central-lift annuli $H_{\mathrm{ann}}$ (each pair having one endpoint in $[-r, r] \cup [L_0 - r, L_0 + r]$) are disjoint subsets of $\{|x - y|_{2L_0} > 1\}$ (where $G = H$), their $\phi$-masses satisfy $\Phi_{\mathrm{opp}} + \Phi_{\mathrm{ann}} \le \delta$. Splitting on a rational threshold $\tau \in (0, 1)$ gives two pure-rational subcases:
   - **Subcase A ($\Phi_{\mathrm{opp}} \le \tau\delta$):** For any rational Legendre multiplier $\beta \ge 0$, $\sum_{j=1}^4 (u_j - \Phi_j/b) = \sum_{j=1}^4 (u_j - (1/b + \beta)\Phi_j) + \beta \Phi_{\mathrm{opp}} \le \frac{H_\beta^2}{2\alpha_\beta} + \beta\tau\delta$, with $q_0 \ge a_* - \delta/(2\Lambda_*)$.
   - **Subcase B ($\Phi_{\mathrm{opp}} > \tau\delta$):** $\Phi_{\mathrm{ann}} < (1 - \tau)\delta$ tightens $q_0 \ge a_* - (1 - \tau)\delta/(2\Lambda_*)$ with $\beta = 0$.

4. **Degree-22 Fejér–Riesz Kernel, 2-Step Extended Doubled Window, and 4-Radius Monotone Ladder:**
   Uses a 23-weight Fejér–Riesz kernel ($p_j > 0$, $\sum p_j = 1$, $B = 415/10$, $u \approx 0.402993$, $U = 4051/10000$), a 2-step window ($0.05 \to s_1 = 7/50 \to s_2 = 9/40$, $P \ge 445/1000$ on $[0, s_1]$ and $P \ge 94/1000$ on $[0, s_2]$), degree-30 Chebyshev duals, and a 4-radius monotone split
   $$r_4 = \frac{3}{200} < r_3 = \frac{33}{2000} < r_2 = \frac{1}{50} < r_1 = \frac{9}{400}$$
   covering all $3{,}113$ contiguous gap-free bands across all regimes.

## Triple Verification Replay

Every check below passes independently with exact agreement across all $3{,}113$ bands (global minimum contradiction margin $+2.595579 \times 10^{-5}$):

### 1. AST-Audited Zero-Float Pure-Stdlib Python (`c1c_verify_exact.py`)
Exact unbounded `fractions.Fraction`, Machin $\pi$ + range-reduced degree-42 Taylor $\sin/\cos$, exact integer Bernstein de Casteljau bisection (`348` dual leaves + `2` kernel leaves), built-in AST audit (`0` floats, `0` asserts), and `10/10` planted-error negative controls (`~2.7 s`):
```bash
python3 -B -O -I -S c1c_verify_exact.py cert_1c_04107535.json --neg-controls
```

### 2. Independent Zero-Dependency ISO C99 (`c1c_verify_c99.c`)
768-bit fixed-point Machin $\pi$ & Taylor $\sin/\cos$, outward-rounded interval arithmetic (`nextafter`), **independent Chebyshev Curvature-Bounded Adaptive Clenshaw Verification** (`33,310` Clenshaw cells using $|T_j''(t)| \le j^2(j^2-1)/3$, zero power-basis conversion, zero Bernstein bisection), and `10/10` planted-error negative controls:
```bash
cc -O3 -std=c99 -Wall -Wextra -Werror -o c1c_verify_c99 c1c_verify_c99.c -lm
./c1c_verify_c99 --cert cert_1c_04107535.json --neg-controls

cc -O1 -g -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined -o c1c_verify_c99_asan c1c_verify_c99.c -lm
./c1c_verify_c99_asan --cert cert_1c_04107535.json --neg-controls
```

### 3. Standalone Pure-`Init` Lean 4 (`C1cAutocorrelation.lean`)
Zero Mathlib, zero `sorry`, zero `native_decide`, standard/zero axioms only (`11/11` theorems verified):
```bash
lean -DwarningAsError=true C1cAutocorrelation.lean
```

## Summary of Certified Margins

| Branch | Radius $r$ | Bands | Worst Band | Certified Margin Lower Bound |
| :--- | :---: | ---: | ---: | ---: |
| `case1_double` | $9/400 = 0.0225$ | 750 | 0 | $\ge +2.595579 \times 10^{-5}$ |
| `case2_double` | $1/50 = 0.0200$ | 146 | 49 | $\ge +4.009726 \times 10^{-4}$ |
| `case3_double` | $33/2000 = 0.0165$ | 176 | 169 | $\ge +7.710934 \times 10^{-4}$ |
| `case4_double` | $3/200 = 0.0150$ | 205 | 523 | $\ge +7.264824 \times 10^{-5}$ |
| `case4_middle` | $3/200 = 0.0150$ | 155 | 524 | $\ge +3.258902 \times 10^{-5}$ |
| `case4_ordinary` | $3/200 = 0.0150$ | 1,681 | 679 | $\ge +2.925569 \times 10^{-4}$ |
| **Total** | **4 radii** | **3,113** | **case1 #0** | **$\ge +2.595579 \times 10^{-5}$** |
