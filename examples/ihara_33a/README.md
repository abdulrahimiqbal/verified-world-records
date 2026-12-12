# New Lower Bound for the Ihara Constant $A(2)$: $A(2) \ge 49152/154187 \approx 0.318781739$

**Author:** Rahim Iqbal (`@abdulrahimiqbal`), December 2026  
**Target:** `teorth/optimizationproblems` — Constant `33a` ($C_{33} = A(2)$)  
**Prior records:**
- Duursma–Mak (2013): $A(2) \ge 0.316999\ldots$
- Ma–Xing–Xing (`[MXX2026]`, Oct 2026): $A(2) \ge 65536/206231 \approx 0.317779577\ldots$
- Feng (`[Feng2026-33a]`, Dec 8, 2026): $A(2) \ge 1572864/4949243 \approx 0.3177989038\ldots$
- **This work (Dec 11, 2026):**
  $$A(2) \;\ge\; \frac{49152}{154187} \;=\; 0.31878173905711895\ldots$$
  (**$+0.0009828\ldots$ above `[Feng2026-33a]`, exceeding the entire jump from Duursma–Mak 2013 to `[MXX2026]`**).

---

## Key Mathematical Ingredients

Our improvement combines two new ingredients inside the framework of Ma–Xing–Xing (`[MXX2026]`, Theorems 3.2, 4.2, Proposition 5.1, and Corollary 5.5):

### 1. Lower-Genus Wild Base Field $k = H_{4 P_3 + 2 P_4}^T$ ($g(k) = 330$, $|T_k| = 192$)

Over the unique maximal genus-$2$ curve over $\mathbb{F}_2$
$$H : y^2 + A(x)\,y + B(x) = 0, \qquad A(x) = x^3 + x + 1, \quad B(x) = x^2 + x,$$
which has $|T_H| = 6$ rational places ($(0,0),(0,1),(1,0),(1,1),\infty_1,\infty_2$), a unique degree-$3$ place $P_3 = (A(x), y + x^2)$, a unique degree-$4$ place $P_4$ over $Q_2(x) = x^2 + x + 1$, and $6$ degree-$5$ places $P_5^{(0)},\dots,P_5^{(5)}$, we replace the genus-$334$ base field $H_{2 P_3 + 2 P_7}^T$ of `[MXX2026]` and `[Feng2026-33a]` by the degree-$32$ elementary abelian $2$-extension
$$k = H_{4 P_3 + 2 P_4}^T = H(z_0, z_1, z_2, z_3, z_4), \qquad z_i^2 + z_i = f_i = \frac{U_i(x)\,y + V_i(x)}{A(x)^2 Q_2(x)^2},$$
with explicit generators:
- $f_0 = \dfrac{(x^2+x)\,y}{A(x)^2}$ (`U = 0x7e, V = 0`, conductor $4 P_3$, unramified at $P_4$),
- $f_1 = \dfrac{(x^2+x)\,y}{A(x) Q_2(x)^2}$ (`U = 0x3a, V = 0`, conductor $2 P_3 + 2 P_4$),
- $f_2 = \dfrac{x^2+x}{A(x) Q_2(x)^2}$ (`U = 0, V = 0x3a`, conductor $2 P_3 + 2 P_4$),
- $f_3 = \dfrac{(x^2+x)\,y}{A(x)^2 Q_2(x)^2}$ (`U = 0x06, V = 0`, conductor $4 P_3 + 2 P_4$),
- $f_4 = \dfrac{x^2(x^2+x)\,y}{A(x)^2 Q_2(x)^2}$ (`U = 0x18, V = 0`, conductor $4 P_3 + 2 P_4$).

All $6$ places of $T_H$ split completely in $k/H$ (giving $|T_k| = 192$ and full constant field $\mathbb{F}_2$). Exact local Laurent expansions at $P_3$ (in $\mathbb{F}_8((t))$, uniformizer $t = y + x^2$) and $P_4$ (in $\mathbb{F}_{16}((s))$, uniformizer $s = Q_2(x)$) give the exact Artin conductor histogram across all $31$ nontrivial characters:
- $1$ character of conductor $4 P_3$ ($\deg 12$),
- $3$ characters of conductor $2 P_3 + 2 P_4$ ($\deg 14$),
- $27$ characters of conductor $4 P_3 + 2 P_4$ ($\deg 20$).

By the conductor–discriminant formula:
$$2g(k) - 2 = 32(2g(H) - 2) + 1\cdot 12 + 3\cdot 14 + 27\cdot 20 = 658 \implies g(k) = 330.$$
Moreover:
- $P_3$ is totally ramified in $k/H$, giving a unique degree-$3$ place $Q_3$ of $k$;
- $P_4$ has inertia index $16$ and is inert in $H_{4 P_3}^T$ ($\operatorname{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(f_0(P_4)) = 1$), giving a unique degree-$8$ place $Q_8$ of $k$;
- all $6$ degree-$5$ places of $H$ have Frobenius order $2$ in $\operatorname{Gal}(k/H)$, yielding $96$ degree-$10$ places of $k$.

### 2. Explicit Subfield Logarithmic Witness Proving $d_2(\Delta_{S,\nu}^T(k)) \ge 1$

In `[MXX2026]`, Theorem 3.2 gives the exact generator rank
$$d_2(G_{S,\nu}^T) = 1 - |T_k| + d_2(\Delta_{S,\nu}^T(k)) + \sum_{\mathfrak{p} \in S} n_{\mathfrak{p}},$$
where
$$\Delta_{S,\nu}^T(k) = \left\{ f \in k^* \;\middle|\; f \in k_{\mathfrak{p}}^{*2} U_{\mathfrak{p}}^{(\nu_{\mathfrak{p}})} \;\forall \mathfrak{p} \in S,\;\; f \in k_{\mathfrak{q}}^{*2} U_{\mathfrak{q}} \;\forall \mathfrak{q} \notin S \cup T_k \right\} / k^{*2}.$$
While `[MXX2026]` Theorem 1.1 drops $d_2(\Delta_{S,\nu}^T) \ge 0$, we construct an **explicit nontrivial element** $f \in M^* \subset k^*$ proving $d_2(\Delta_{S,\nu}^T(k)) \ge 1$ for a conductor $(S, \nu)$ on $k$.

Consider the degree-$4$ intermediate subfield $M = H(\zeta_1, \zeta_2) \subset k$ ($[k:M] = 8$) defined by
$$\zeta_1 = z_0 + z_1 \quad \left(\zeta_1^2 + \zeta_1 = \frac{x^2(x+1)^4\,y}{A(x)^2 Q_2(x)^2}\right), \qquad \zeta_2 = z_4 \quad \left(\zeta_2^2 + \zeta_2 = \frac{x^3(x+1)\,y}{A(x)^2 Q_2(x)^2}\right).$$
All three nontrivial characters of $M/H$ have conductor $4 P_3 + 2 P_4$, so both $P_3$ and $P_4$ are totally ramified in $M/H$ (giving unique places $Q_{3,M}, Q_{4,M}$ with ramification indices $e(Q_{3,k} \mid Q_{3,M}) = 8$ and $e(Q_{8,k} \mid Q_{4,M}) = 4$).

With $D_4 = B(x) A(x)^4 Q_2(x)^4$, define the two explicit elements $w, u \in M$
$$w = \frac{g_{00} + g_{10}\zeta_1 + g_{01}\zeta_2 + g_{11}\zeta_1\zeta_2}{D_4(x) A(x)}, \qquad u = \frac{u_{00} + u_{10}\zeta_1 + u_{01}\zeta_2 + u_{11}\zeta_1\zeta_2}{D_4(x) A(x)}$$
with coefficients in $\mathbb{F}_2[x] + y\,\mathbb{F}_2[x]$ (hex bitmasks of polynomials in $x$):
- $g_{00} = (\texttt{0x0e2f5c})\,y + \texttt{0x1415f53}$, $g_{10} = \texttt{0x1771f45}$, $g_{01} = (\texttt{0x292e5e})\,y + \texttt{0x1d99732}$, $g_{11} = \texttt{0x1450015}$;
- $u_{00} = (\texttt{0x23d66c})\,y + \texttt{0x19e13e2}$, $u_{10} = (\texttt{0x1d72e4})\,y + \texttt{0x15b5304}$, $u_{01} = (\texttt{0x13cb96})\,y + \texttt{0x013cb96}$, $u_{11} = \texttt{0x1dc001c}$.

Direct polynomial arithmetic in $M$ proves the **exact characteristic-$2$ identity**
$$u^2 + x\,w^2 = w \qquad (w \neq 0).$$
Setting $f := 1/w \in M^*$ and dividing by $w^2$ immediately gives
$$f = \left(\frac{u}{w}\right)^2 + x \implies df = dx \neq 0 \implies \frac{df}{f} = w\,dx =: \omega.$$
This elementary identity directly establishes all four membership properties of $f \cdot k^{*2} \in \Delta_{S,\nu}^T(k) \setminus \{1\}$ (without any external Cartier theorem):
1. **Nontriviality:** $df = dx \neq 0 \implies f \notin M^{*2}$, and since $k/M$ is separable (Artin–Schreier), $f \notin k^{*2}$.
2. **Even valuations outside $T_k$:** $\omega = w\,dx = (g_{00} + \dots + g_{11}\zeta_1\zeta_2)\frac{dx}{A(x)}$ has denominator $D_4 = B A^4 Q_2^4$ supported solely on $T_H \cup \{P_3, P_4\}$, and exact local series at $P_4$ and $P_3$ prove $v_{Q_{4,M}}(\omega) \ge 0$ and $v_{Q_{3,M}}(\omega) = 0 \ge 0$. Thus $\omega = df/f$ has no poles outside $T_M$, so $v_{\mathfrak{Q}}(f)$ is even for every place $\mathfrak{Q} \notin T_M$ of $M$, hence $v_{\mathfrak{q}}(f)$ is even for every place $\mathfrak{q} \notin T_k$ of $k$.
3. **Automatic higher-depth membership at $Q_3$ ($\nu=4$) and $Q_8$ ($\nu=2$):** Since $v_{Q_{3,M}}(f) = 2m$ is even and $e(Q_{3,k} \mid Q_{3,M}) = 8$, writing $\pi_{Q_{3,M}} = v\,\pi_{Q_{3,k}}^8$ gives $f \in k_{Q_3}^{*2} U_{Q_3}^{(8)} \subseteq k_{Q_3}^{*2} U_{Q_3}^{(4)}$. Similarly, $v_{Q_{4,M}}(f) = 2m'$ is even and $e(Q_{8,k} \mid Q_{4,M}) = 4$, giving $f \in k_{Q_8}^{*2} U_{Q_8}^{(4)} \subseteq k_{Q_8}^{*2} U_{Q_8}^{(2)}$.
4. **Membership at $28 \ge 26$ distinct degree-$10$ places of $k$:** Direct evaluation shows $w$ vanishes at $6$ distinct unramified places of $M$ ($1$ of degree $10$ over $x^5+x^4+x^3+x+1$ and $5$ of degree $5$ over $x^5+x^2+1$ and $x^5+x^4+x^3+x^2+1$). At each such place $\mathfrak{P} \in S_M$, $v_{\mathfrak{P}}(df/f) = v_{\mathfrak{P}}(\omega) \ge 1$ forces $f \in M_{\mathfrak{P}}^{*2} U_{\mathfrak{P}}^{(2)} \subseteq k_{\mathfrak{p}}^{*2} U_{\mathfrak{p}}^{(2)}$ at all lifted places $\mathfrak{p} \mid \mathfrak{P}$ in $k$ (further confirmed directly by local Taylor expansion of $f = 1/w$ in `verify_ihara_33a_independent.py`). These $6$ places of $M$ lift to $8 + 5 \cdot 4 = 28$ distinct degree-$10$ places of $k$.

### 3. Infinite Class Field Tower and Lower Bound on $A(2)$

Choose $S = \{Q_3, Q_8\} \cup S_{10}$ where $S_{10}$ is any $26$ of the $28$ lifted degree-$10$ places of $k$, with $\nu(Q_3) = 4$ ($n_{Q_3} = 6$), $\nu(Q_8) = 2$ ($n_{Q_8} = 8$), and $\nu(\mathfrak{p}) = 2$ ($n_{\mathfrak{p}} = 10$) for $\mathfrak{p} \in S_{10}$. Let $K = k_{\mathfrak{m}}^T$ be the maximal elementary abelian $2$-extension of $k$ of conductor $\le \mathfrak{m} = 4 Q_3 + 2 Q_8 + \sum_{\mathfrak{p} \in S_{10}} 2\mathfrak{p}$ in which $T_k$ splits completely, and let $L/K$ be its maximal unramified $2$-extension in which $T_K$ splits completely, with $G = \operatorname{Gal}(L/k)$.

By `[MXX2026]` Theorem 3.2 and $d_2(\Delta_{S,\nu}^T(k)) \ge 1$:
$$d_2(G) \ge d_2(\operatorname{Gal}(K/k)) = 1 - 192 + d_2(\Delta_{S,\nu}^T(k)) + (6 + 8 + 260) \ge 84 =: d.$$
By `[MXX2026]` Theorem 4.2, Proposition 5.1, and Section 5.3 (p. 24–25):
$$P_G(\tau) \le 1 - d\tau + \left(d + t - 1 + \binom{7}{2} + \binom{9}{2} + 26\binom{11}{2}\right)\tau^2 = 1 - 84\tau + 1762\tau^2.$$
At $\tau = \frac{21}{881} \in (0,1)$,
$$P_G\left(\frac{21}{881}\right) \le 1 - 84 \cdot \frac{21}{881} + 1762 \cdot \left(\frac{21}{881}\right)^2 = -\frac{1}{881} < 0.$$
Hence $G$ is infinite by Golod–Shafarevich (`[MXX2026]` Theorem 2.4). Applying `[MXX2026]` Corollary 5.5 yields:
$$A(2) \;\ge\; \frac{192}{329 + \frac{3}{2}\!\left(4 - \frac{2+2^3+2^3}{2^6}\right) + \frac{8}{2}\!\left(2 - \frac{2}{2^8}\right) + 26 \cdot \frac{10}{2}\!\left(2 - \frac{2}{2^{10}}\right)} \;=\; \frac{192}{329 + \frac{357}{64} + \frac{255}{32} + \frac{66495}{256}} \;=\; \frac{49152}{154187}.$$

---

## Independent Verification & Formalization

Three completely independent verifications are included in this directory:

1. **Primary exact Python verifier** (`verify_ihara_33a.py`, bit-vector $\mathbb{F}_2[x]$ + exact local norm):
   ```bash
   python3 verify_ihara_33a.py
   ```
2. **Independent second Python verifier** (`verify_ihara_33a_independent.py`, zero shared code; list-polynomial $\mathbb{F}_2[x]$, direct Taylor series of $f = 1/w$ in $\mathbb{F}_{2^{10}}[[t]]$ verifying $c_1 = 0$ at all $6$ places of $S_M$, direct point evaluations over $\mathbb{F}_{2^{11}}$, and direct local uniformizer $\pi$-expansion in $M_{Q_3} = \mathbb{F}_8((\pi))$):
   ```bash
   python3 verify_ihara_33a_independent.py
   ```
3. **Standalone zero-Mathlib Lean 4.36.0 formalization** (`C33aIhara.lean`, zero `sorry`, zero `native_decide`, zero custom axioms):
   ```bash
   lean -DwarningAsError=true C33aIhara.lean
   ```
