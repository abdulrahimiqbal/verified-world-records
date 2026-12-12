# Unconditional Totally Real Infinite Hilbert $2$-Class Field Tower with Root Discriminant $770.643155\dots$

**Main Result (`87a` Martinet's Constant for Totally Real Number Fields):**
$$C_{87a} \;\le\; \operatorname{rd}(K_H) \;=\; \bigl(7^{10}\cdot 13^7\cdot 29^4\cdot 41^4\cdot 97\cdot 113^2\bigr)^{1/12} \;=\; 770.643155397248529\dots \;<\; 770.643156.$$

**Bonus Result (`84b` Real Sum-Product Exponent):**
Substituting this unconditional bound $\operatorname{rd}(K_H) < 770.643156$ on the **exact same** degree-$12$ totally real base field $K_H$ directly into the Tsfasman–Vlăduţ + hyperbolic-cosine unit body + 4-fold B-spline verifier (`verify_c84b_bonus.py`) simultaneously sharpens the unconditional real sum-product upper bound from $C_{84b} \le 1.94828$ (PR `#619`) down to
$$C_{84b} \;\le\; 1.945724277051 \;<\; \frac{194573}{100000} \;=\; 1.94573 \qquad (c \ge 0.054275722949).$$

---

## Comparison with Prior Records (`87a`)

| Upper bound on $C_{87a}$ | Improvement | Reference | Construction |
| :--- | :--- | :--- | :--- |
| $1058.565$ | — | [Martinet 1978] | Degree-$10$ totally real Hilbert $2$-class tower |
| $954.293$ | $-104.27$ | [Hajir–Maire 2002] | Degree-$12$ tame $2$-tower over $K_H$ |
| $913.493$ | $-40.80$ | [Martin 2006] | Degree-$8$ totally real Hilbert $2$-class tower ($d=8$) |
| $857.5662$ | $-55.93$ | [HMR 2019, §3.3.3] | Degree-$12$ $K_H$, tame cut by $\tau_{\mathfrak{p}_{13}}^2$ ($\operatorname{rd}(K_H)\cdot 13^{1/24}$) |
| $833.2437^*$ | $-24.32$ | [FS 2026] | Degree-$16$ $B = K(\sqrt{y^2-1})$, tame cut by $\tau_{\mathfrak{p}_{11}}^2$ |
| **$770.643156$** | **$-62.6005$ vs [FS2026] / $-86.9230$ vs [HMR2019]** | **This work** | **Unconditional proof that the *ordinary* Hilbert $2$-class tower of $K_H$ itself is infinite (resolving [HMR 2019, §3.3.4])** |

---

## 1. The Core Theoretical Breakthrough: Characteristic-$2$ Galois–Jordan-Block Refinement of Golod–Shafarevich

In [HMR 2019, §3.3.3–3.3.4] (*Cutting towers of number fields*, arXiv:1901.04354), Hajir, Maire, and Ramakrishna studied the degree-$12$ totally real number field $K_H$ of Hajir–Maire (2002), which satisfies $\operatorname{rd}(K_H) = 770.643155\dots$ and $d_2(\operatorname{Cl}(K_H)) = 9$. Because Shafarevich's bound for the unramified pro-$2$ Galois group $G = \operatorname{Gal}(K_{H,\emptyset}^{(2)}/K_H)$ gives $r(G) \le d + n = 9 + 12 = 21 > 9^2/4 = 20.25$, ordinary Golod–Shafarevich misses infinitude by $0.75$. Hajir, Maire, and Ramakrishna remarked in §3.3.4:
> *"One would then have that $K$ has infinite $2$-Hilbert Class Field Tower and the totally real root discriminant record would be $< 770.644$. We do not see how to check the depth of $\tau_{\mathfrak{p}_{13}}$ in $G_S$."*

We prove unconditionally that **$G = \operatorname{Gal}(K_{H,\emptyset}^{(2)}/K_H)$ is infinite**—without using any auxiliary tame prime at all—via a general characteristic-$2$ analogue of the Koch–Venkov method. Whereas the classical Koch–Venkov theorem (1975) uses an involution $\sigma$ with distinct $+1$ and $-1$ eigenspaces at **odd** primes $p$, in characteristic $p = 2$ an involution $\sigma$ ($\sigma^2 = 1$) can fail to be semisimple and possess **Jordan blocks of size $2$** ($\sigma - 1 \neq 0$, $(\sigma - 1)^2 = 0$). Whenever $\sigma$ acts **trivially** on $G/G_2$ (semisimply) yet **nontrivially** on the unit quotient $E_K / E_K^2$ (a Jordan block of size $2$), every surviving Jordan block forces at least one minimal relation of $G$ into the third term $F_3$ of the Zassenhaus filtration!

### Theorem 1 (Characteristic-$2$ Galois–Jordan-Block Criterion)
*Let $K/k$ be a quadratic extension of totally real number fields with $[K:\mathbb{Q}] = n$ and nontrivial Galois involution $\sigma \in \operatorname{Gal}(K/k)$. Let $G = \operatorname{Gal}(K_\emptyset^{(2)}/K)$ be the Galois group of the maximal everywhere-unramified (including at all real places) pro-$2$ extension of $K$, and put $d := d_2(\operatorname{Cl}(K)) = d_2(G)$. Assume:*
1. *$\sigma$ acts trivially on $G/G_2 \cong \operatorname{Cl}(K)/2$ (equivalently, on $H^1(G, \mathbb{F}_2)$);*
2. *$s_u := \dim_{\mathbb{F}_2}\!\bigl((\sigma - 1)(E_K / E_K^2)\bigr) = \dim_{\mathbb{F}_2}\!\bigl((N_{K/k}(E_K)\cdot E_K^2)/E_K^2\bigr) \ge 1$.*

*If $G$ is finite, then $G$ admits a minimal pro-$2$ presentation $(\mathcal{P})$ whose Golod–Shafarevich polynomial satisfies*
$$P_{\mathcal{P}}(t) \;\le\; 1 - d t + (d + n - s_u) t^2 + s_u t^3 \qquad \text{for all } t \in (0, 1).$$
*In particular, if there exists $t_0 \in (0, 1)$ with $1 - d t_0 + (d + n - s_u) t_0^2 + s_u t_0^3 \le 0$, then $G$ is infinite and the ordinary Hilbert $2$-class field tower of $K$ is infinite.*

### Proof of Theorem 1

Assume for contradiction that $G = \operatorname{Gal}(L/K)$ is **finite**, where $L := K_\emptyset^{(2)}$. Since $L/K$ is the maximal unramified pro-$2$ extension of $K$, $L/k$ is Galois and $2 \nmid |\operatorname{Cl}(L)|$. Pick any lift $\tilde{\sigma} \in \operatorname{Gal}(L/k)$ of $\sigma \in \operatorname{Gal}(K/k)$, and let $\tau \in \operatorname{Aut}(G)$ be conjugation $\tau(g) = \tilde{\sigma} g \tilde{\sigma}^{-1}$.

#### Step A: Pure Pro-$2$ Group Theory (Depth-$\ge 3$ Relations from Jordan Blocks)
Let $1 \to R \to F \xrightarrow{\varphi} G \to 1$ be a minimal presentation of $G$, where $F$ is a free pro-$2$ group on $d$ generators $x_1, \dots, x_d$ and $R \subseteq F_2 = [F, F] F^2$. Here $(F_m)_{m \ge 1}$ denotes the $2$-Zassenhaus filtration of $F$, with
$$F_1 = F, \qquad F_2 = [F, F] F^2, \qquad F_3 = \gamma_3(F)\,[F, F]^2\,F^4.$$
Since $[x, y^2] = [x, y]^2 [[x, y], y] \in [F, F]^2 \gamma_3(F) \subseteq F_3$, we have $[F, F_2] \subseteq F_3$, and by the $p$-power property of the Zassenhaus filtration $(F_2)^2 \subseteq F_4 \subseteq F_3$. Thus, in the quotient $Q := F/F_3$, every element of $F_2/F_3$ is **central** and of **order dividing $2$**.

1. **Lifting $\tau$ to $F$:** By hypothesis (1), $\tau$ acts as the identity on $G/G_2$. Thus for each $i = 1, \dots, d$, $\tau(\varphi(x_i)) \in \varphi(x_i) G_2 = \varphi(x_i F_2)$, so there exists $g_i \in F_2$ with $\varphi(x_i g_i) = \tau(\varphi(x_i))$. Define $\tilde{\tau}(x_i) := x_i g_i$. Since $\tilde{\tau}$ induces the identity on $F/F_2$, Burnside's basis theorem implies $\tilde{\tau}$ is surjective, hence a continuous automorphism of $F$ (Hopfian property of finitely generated profinite groups, Ribes–Zalesskii Prop. 2.5.2), with $\varphi \circ \tilde{\tau} = \tau \circ \varphi$ and $\tilde{\tau}(R) = R$.
2. **Triviality on $F_2 / F_3$:** Working in $Q = F/F_3$, each $g_i \in F_2/F_3$ is central with $g_i^2 = 1$, so
   $$\tilde{\tau}(x_i^2) = (x_i g_i)^2 = x_i^2 g_i^2 = x_i^2, \qquad \tilde{\tau}([x_i, x_j]) = [x_i g_i, x_j g_j] = [x_i, x_j] \qquad \text{in } F/F_3.$$
   Hence $\tilde{\tau}$ acts as the **identity** on $F_2/F_3$.
3. **Forcing relations into $F_3$:** Since $R \subseteq F_2$, we have $R^2 [F, R] \subseteq (F_2)^2 [F, F_2] \subseteq F_3$. Define the finite-dimensional $\mathbb{F}_2$-vector space $V_R := R / (R^2 [F, R])$ of dimension $r := \dim_{\mathbb{F}_2} H^2(G, \mathbb{F}_2)$ (via the canonical transgression isomorphism $V_R^* = H^1(R, \mathbb{F}_2)^F \xrightarrow{\sim} H^2(G, \mathbb{F}_2)$, which is equivariant with respect to $(\tilde{\tau}, \tau)$). The inclusion $R \hookrightarrow F_2$ induces a $\tilde{\tau}$-equivariant $\mathbb{F}_2$-linear map
   $$\pi : V_R \longrightarrow F_2 / F_3, \qquad \ker(\pi) = (R \cap F_3) / (R^2 [F, R]).$$
   Since $\tilde{\tau}$ acts trivially on $F_2/F_3$, for every $v \in V_R$ we have $\pi\bigl((\tilde{\tau} - 1) v\bigr) = (\tilde{\tau} - 1) \pi(v) = 0$ (formalized in Lean 4 as `C87aMartinet.char2_jordan_block_forces_nonzero_kernel`), so
   $$(\tilde{\tau} - 1)(V_R) \;\subseteq\; \ker(\pi) = (R \cap F_3)/(R^2 [F, R]).$$
   Putting $k_3 := \dim_{\mathbb{F}_2}\bigl((\tilde{\tau} - 1)(V_R)\bigr)$, we obtain $\dim_{\mathbb{F}_2}\bigl((R \cap F_3)/(R^2 [F, R])\bigr) \ge k_3$. Choosing a basis of $V_R$ whose first $k_3$ vectors lie in $\ker(\pi)$ and lifting them to $r$ elements $\rho_1, \dots, \rho_r \in R$ yields (by Burnside's basis theorem for normal subgroups of pro-$2$ groups, Koch Theorem 4.12 / Serre I.§4.3 Prop. 27) a minimal normal generating set of $R$ containing at least $k_3$ relations of Zassenhaus depth $\ge 3$ and at most $r - k_3$ relations of depth $2$.

#### Step B: Equivariant Shafarevich–Tate–Nakayama Sequence
Let $J_L$ be the idele group of $L$, $U_L := \prod_{w \nmid \infty} \mathcal{O}_{L_w}^\times \times \prod_{w \mid \infty} L_w^\times$ the unit ideles, $C_L := J_L / L^\times$ the idele class group, and $E_L := \mathcal{O}_L^\times = L^\times \cap U_L$. Because $L/K$ is unramified at **every** finite place (where local units are cohomologically trivial) and **every** real infinite place (where $G_v = \{1\}$), and because $G$ is finite (so Tate cohomology commutes with arbitrary direct products), we have $\widehat{H}^i(G, U_L) = 0$ for all $i \in \mathbb{Z}$. Because $2 \nmid |\operatorname{Cl}(L)|$ while $|G|$ is a power of $2$, $\widehat{H}^i(G, \operatorname{Cl}(L)) = 0$ for all $i \in \mathbb{Z}$.

From the $\operatorname{Gal}(L/k)$-equivariant short exact sequences $1 \to U_L/E_L \to C_L \to \operatorname{Cl}(L) \to 1$ and $1 \to E_L \to U_L \to U_L/E_L \to 1$, we obtain $\operatorname{Gal}(L/k)$-equivariant isomorphisms
$$\widehat{H}^{-1}(G, C_L) \;\xleftarrow{\;\sim\;}\; \widehat{H}^{-1}(G, U_L/E_L) \;\xrightarrow{\;\sim\;}\; \widehat{H}^0(G, E_L) = E_K / N_{L/K}(E_L).$$
By the Tate–Nakayama theorem of global class field theory (Artin–Tate Ch. 9; Cassels–Fröhlich Ch. VII §11.3; Neukirch–Schmidt–Wingberg Theorem 8.1.17), cup product with the global fundamental class $u_{L/K} \in H^2(G, C_L)$ induces an isomorphism $\widehat{H}^{-3}(G, \mathbb{Z}) \xrightarrow{\sim} \widehat{H}^{-1}(G, C_L)$. Because the global Brauer invariant $\operatorname{inv}_K$ is preserved by $\sigma \in \operatorname{Aut}(K)$, we have $\tilde{\sigma}^*(u_{L/K}) = u_{L/K}$, so this isomorphism is $\operatorname{Gal}(L/k)$-equivariant with respect to conjugation $\tau$ on $G$ and $\sigma$ on $E_K$. Combining with Pontryagin duality $H^2(G, \mathbb{Q}/\mathbb{Z}) \cong \operatorname{Hom}(\widehat{H}^{-3}(G, \mathbb{Z}), \mathbb{Q}/\mathbb{Z})$ yields the canonical $\sigma$-equivariant isomorphism (cf. Roquette 1967, Ch. IX §2; Schoof 1986, §2)
$$H^2(G, \mathbb{Q}/\mathbb{Z}) \;\cong\; \operatorname{Hom}\!\bigl(E_K / N_{L/K}(E_L),\; \mathbb{Q}/\mathbb{Z}\bigr).$$
Taking $2$-torsion in the $\sigma$-equivariant universal coefficient sequence $0 \to H^1(G, \mathbb{Q}/\mathbb{Z})/2 \to H^2(G, \mathbb{F}_2) \to H^2(G, \mathbb{Q}/\mathbb{Z})[2] \to 0$ and dualizing yields an exact sequence of $\mathbb{F}_2[\sigma]$-modules
$$0 \longrightarrow U_0 \longrightarrow V_R \longrightarrow \bigl(H^1(G, \mathbb{Q}/\mathbb{Z})/2\bigr)^* \longrightarrow 0, \qquad U_0 := \frac{E_K}{E_K^2 \cdot N_{L/K}(E_L)}.$$

#### Step C: Exact Dimension Dichotomy and Vinberg's Theorem
Since $K$ is totally real of degree $n$, Dirichlet's unit theorem gives $\dim_{\mathbb{F}_2}(E_K/E_K^2) = n$. Put $\delta := \dim_{\mathbb{F}_2}\bigl((E_K^2 \cdot N_{L/K}(E_L))/E_K^2\bigr) \ge 0$, so $\dim_{\mathbb{F}_2}(U_0) = n - \delta$ and
$$r = \dim_{\mathbb{F}_2}(V_R) = d + n - \delta.$$
Since $U_0 \subseteq V_R$ is a $\sigma$-invariant subspace and $U_0$ is the quotient of $E_K/E_K^2$ by a $\delta$-dimensional subspace,
$$k_3 = \dim_{\mathbb{F}_2}\bigl((\sigma - 1)(V_R)\bigr) \;\ge\; \dim_{\mathbb{F}_2}\bigl((\sigma - 1)(U_0)\bigr) \;\ge\; s_u - \delta.$$
Hence for every $\delta \ge 0$ and every $t \in (0, 1)$:
- If $\delta \le s_u$: $r - k_3 \le d + n - s_u$ and $k_3 \ge s_u - \delta$, so $P_{\mathcal{P}}(t) \le 1 - dt + (d + n - s_u) t^2 + (s_u - \delta) t^3 \le 1 - dt + (d + n - s_u) t^2 + s_u t^3$.
- If $\delta > s_u$: $r \le d + n - s_u - 1$, so $P_{\mathcal{P}}(t) \le 1 - dt + (d + n - s_u - 1) t^2 < 1 - dt + (d + n - s_u) t^2 + s_u t^3$.

By Vinberg's theorem (Vinberg 1965; Koch Theorem 7.21; [HMR 2019, Theorem 2.4]), any finite $2$-group satisfies $P_{\mathcal{P}}(t) > 0$ for all $t \in (0, 1)$, completing the proof. $\square$

---

## 2. Explicit Zero-GRH Application to $K_H$ ($\operatorname{rd}(K_H) = 770.643155397\dots$)

Every single algebraic object below lives in the monogenic sextic ring $R := \mathbb{Z}[z]/(f_k(z)) \subseteq \mathcal{O}_k$ and is verified **without GRH, without `bnfinit`, and without floating point** in three independent verifiers (`verify_c87a.gp`, `verify_c87a.py`, and `C87aMartinet.lean`).

### 2.1 Base Sextic $k$ and Quadratic Extension $K_H = k(\sqrt{\eta})$
Let $k = \mathbb{Q}(z)$ be defined by the monic sextic
$$f_k(z) = z^6 - z^5 - 10 z^4 + 4 z^3 + 29 z^2 + 3 z - 13.$$
- **Irreducibility:** $f_k(z) \bmod 2 = z^6 + z^5 + z^2 + z + 1$ has no factor of degree $1, 2, 3$ in $\mathbb{F}_2[z]$ (`fk_irreducible_mod_2`).
- **Totally real:** $f_k$ evaluates with strictly alternating signs $+,-,+,-,+,-,+$ at the seven rational points $-2 < -\frac{15}{8} < -1 < 0 < 1 < \frac{5}{2} < 3$ (`fk_six_real_roots_ivt`, and independently confirmed by exact Sturm chain).
- **Discriminant:** $\det\bigl(\operatorname{Tr}(z^{i+j})\bigr)_{0 \le i,j \le 5} = \operatorname{disc}(f_k) = 7^4 \cdot 13 \cdot 113 = 3{,}527{,}069$ (`fk_discriminant_eq`; in fact $\mathcal{O}_k = \mathbb{Z}[z]$).

Define the generator $\eta \in \mathbb{Z}[z]/(f_k(z))$ by
$$\eta(z) = 861 z^5 - 5163 z^4 - 1972 z^3 + 24787 z^2 + 5680 z - 3237.$$
- **Total positivity:** Its exact characteristic polynomial over $\mathbb{Q}$ is
  $$h_\eta(t) = t^6 - 53781 t^5 + 947004058 t^4 - 7100023573552 t^3 + 22505593877586001 t^2 - 24500465021289954515 t + 3527053069602078368989,$$
  whose coefficients strictly alternate in sign (`eta_charpoly_and_totally_positive`), so every real conjugate of $\eta$ is strictly positive.
- **Non-squareness & isomorphism with $K_H$:** $N_{k/\mathbb{Q}}(\eta) = 7^2 \cdot 13^5 \cdot 29^4 \cdot 41^4 \cdot 97$. Because $v_{97}(N(\eta)) = 1$ is odd, $\eta \notin k^{\times 2}$ (`eta_norm_factorization_and_nonsquare`), so $K = k(\sqrt{\eta})$ is a totally real degree-$12$ number field isomorphic to the Hajir–Maire–Ramakrishna field $K_H$ (`verify_c87a.gp`: `#nfisisom = 2`).
- **Discriminant bound (elementary, zero maximal-order trust):** In $\mathbb{Z}[z]/(f_k(z))$,
  $$\eta = (z^4)^2 + 4\bigl(211 z^5 - 1310 z^4 - 474 z^3 + 6274 z^2 + 1425 z - 845\bigr) \qquad (\text{`eta\_mod4\_square\_witness`}).$$
  Therefore $\gamma := \frac{z^4 + \sqrt{\eta}}{2} \in \mathcal{O}_K$ satisfies a monic quadratic over $\mathbb{Z}[z]$ of discriminant $\eta$, so $\mathbb{Z}[z][\gamma] \subseteq \mathcal{O}_K$ has discriminant
  $$D_K := \operatorname{disc}(f_k)^2 \cdot N_{k/\mathbb{Q}}(\eta) = 7^{10} \cdot 13^7 \cdot 29^4 \cdot 41^4 \cdot 97 \cdot 113^2 = 43{,}877{,}301{,}079{,}692{,}647{,}552{,}556{,}883{,}635{,}770{,}629.$$
  Hence $|\Delta_K| \le D_K$ unconditionally (and `verify_c87a.gp` confirms exact equality $|\Delta_K| = D_K$).

### 2.2 Nine Explicit Everywhere-Unramified Totally Real Genus Extensions
Define $b_1, \dots, b_9 \in \mathbb{Z}[z]/(f_k(z))$:

| $i$ | $b_i(z)$ | $N_{k/\mathbb{Q}}(b_i)$ | Mod-$4$ root $w_i(z)$ |
|---:|---|---:|---|
| 1 | $z^5 + z^4 - z^3 + z^2 + z + 3$ | $61{,}789$ | $z^5 + z^4 + z^2$ |
| 2 | $z^3 - z + 5$ | $841$ | $z^5 + z^2 + 1$ |
| 3 | $4 z^3 + z^2 - 10 z + 5$ | $2{,}197$ | $z + 1$ |
| 4 | $3 z^5 - z^4 - 8 z^3 + 8 z^2 - 2 z$ | $200{,}941$ | $z^4 + z + 1$ |
| 5 | $2 z^3 - z + 12$ | $142{,}129$ | $z^4 + z^3 + z^2$ |
| 6 | $z^5 + 2 z^4 - 6 z^3 - 10 z^2 + 2 z + 5$ | $1{,}681$ | $z^4 + z^2 + z$ |
| 7 | $z^4 - 2 z^3 - 5 z^2 + 6 z + 13$ | $200{,}941$ | $z^2 + z + 1$ |
| 8 | $-z^5 + 2 z^4 + 4 z^3 - 7 z^2 + 2 z + 13$ | $240{,}149$ | $z^4 + z^2$ |
| 9 | $2 z^5 - 3 z^4 - 7 z^3 + 15 z^2 + 2 z - 5$ | $448{,}253$ | $z^5 + z^4 + z^3 + z^2 + z + 1$ |

For **every** $i = 1, \dots, 9$, we certify inside `verify_c87a.py` and the Lean 4 kernel (`all_nine_genus_extensions_unramified_and_totally_real`):
1. The exact characteristic polynomial $h_{b_i}(t)$ has strictly alternating signs, so $b_i \gg 0$ ($K(\sqrt{b_i})/K$ is totally real).
2. Explicit $c_i \in \mathbb{Z}[z]/(f_k)$ satisfies $b_i c_i = \eta$, so $K(\sqrt{b_i}) = K(\sqrt{c_i})$.
3. Explicit $w_i, r_i, \tilde{w}_i, \tilde{r}_i \in \mathbb{Z}[z]/(f_k)$ satisfy $b_i = w_i^2 + 4 r_i$ and $c_i = \tilde{w}_i^2 + 4 \tilde{r}_i$. Therefore $\frac{w_i + \sqrt{b_i}}{2}, \frac{\tilde{w}_i + \sqrt{c_i}}{2} \in \mathcal{O}_{K(\sqrt{b_i})}$, proving that the relative discriminant $\mathfrak{d}_{K(\sqrt{b_i})/K}$ divides **both** $(b_i)\mathcal{O}_K$ **and** $(c_i)\mathcal{O}_K$.
4. Explicit $u_i, v_i \in \mathbb{Z}[z]/(f_k)$ satisfy the Bézout identity $u_i b_i + v_i c_i = 1$. Hence $(b_i)\mathcal{O}_K + (c_i)\mathcal{O}_K = \mathcal{O}_K$, forcing $\mathfrak{d}_{K(\sqrt{b_i})/K} = \mathcal{O}_K$! (Independently confirmed by `rnfdisc` in `verify_c87a.gp`.)

### 2.3 Rank-$9$ Hensel/Legendre Independence Certificate
At the nine prime-root pairs $(p_i, s_i)$ below, $s_i$ is a simple root of $f_k \bmod p_i$ and $(\eta(s_i)/p_i) = +1$, giving a Hensel embedding $K \hookrightarrow \mathbb{Q}_{p_i}$ sending $z \mapsto s_i$. Encoding $(b_j(s_i)/p_i) = -1$ as bit $2^{j-1}$ gives a $9 \times 9$ binary matrix $M$ with explicit $\mathbb{F}_2$-inverse $M^{-1}$ (`hensel_legendre_witnesses_valid`, `legendre_kernel_trivial`):

| $i$ | $p_i$ | $s_i$ | Legendre row mask (base 10) |
|---:|---:|---:|---:|
| 1 | 71 | 31 | 185 |
| 2 | 71 | 59 | 317 |
| 3 | 83 | 54 | 90 |
| 4 | 139 | 52 | 110 |
| 5 | 167 | 130 | 97 |
| 6 | 197 | 77 | 211 |
| 7 | 211 | 207 | 171 |
| 8 | 223 | 207 | 349 |
| 9 | 281 | 141 | 246 |

Hence $b_1, \dots, b_9$ are linearly independent in $K^\times / K^{\times 2}$, proving $d := d_2(\operatorname{Cl}(K)) \ge 9$.

### 2.4 Explicit Negative-Norm Pell Unit Witness ($s_u \ge 1$)
Define $2A(z), 2B(z) \in \mathbb{Z}[z]$ by
$$2A(z) = 33672 z^5 - 9341 z^4 - 351753 z^3 - 114537 z^2 + 963591 z + 786477,$$
$$2B(z) = -417 z^5 + 189 z^4 + 4194 z^3 + 699 z^2 - 11056 z - 7540.$$
They satisfy the **exact polynomial identity in $\mathbb{Z}[z]$** (`pell_unit_identity_exact`):
$$\bigl(2A(z)\bigr)^2 - \eta(z)\bigl(2B(z)\bigr)^2 + 4 \;=\; Q(z)\cdot f_k(z),$$
where $Q(z) = -149718429 z^9 + 883786464 z^8 + 1896534819 z^7 - 12025482291 z^6 - 14297253498 z^5 + 55985972643 z^4 + 71630812182 z^3 - 75893959967 z^2 - 147512609069 z - 61736515441$.

Setting $u := \frac{2A(z) + 2B(z)\sqrt{\eta(z)}}{2} \in K$, we have $u + \sigma(u) = 2A(z) \in \mathbb{Z}[z] \subseteq \mathcal{O}_k$ and $u\cdot \sigma(u) = \frac{(2A)^2 - \eta(2B)^2}{4} = -1$. Thus $u$ satisfies the monic quadratic $u^2 - (2A(z))u - 1 = 0$ over $\mathcal{O}_k$, which proves $u \in E_K = \mathcal{O}_K^\times$ and $N_{K/k}(u) = u\cdot\sigma(u) = -1$. Since $K$ is totally real, $-1 \notin K^{\times 2}$, hence $(\sigma - 1)([u]) = [\sigma(u) u^{-1}] = [-1] \neq 0$ in $E_K / E_K^2$, certifying $s_u \ge 1$ unconditionally!

### 2.5 Unconditional Dichotomy & Conclusion
Suppose for contradiction that $G = \operatorname{Gal}(K_\emptyset^{(2)}/K)$ is finite (formalized in `refined_gs_contradiction_all_cases`):
- **If $d \ge 10$:** Ordinary Shafarevich gives $r \le d + 12 < d^2/4$ since $d^2 - 4(d + 12) = (d - 10)(d + 6) + 12 > 0$, contradicting Vinberg's theorem.
- **If $d = 9$:** Then $[b_1], \dots, [b_9]$ form a **basis** of $H^1(G, \mathbb{F}_2)$. Because every $b_i \in k^\times$ is fixed by $\sigma$, $\sigma$ acts trivially on $H^1(G, \mathbb{F}_2)$ and hence on $G/G_2$. Applying Theorem 1 with $d = 9, n = 12, s_u \ge 1$ at $t_0 = \frac{9}{40} \in (0, 1)$ gives
  $$P_{\mathcal{P}}\!\left(\frac{9}{40}\right) \;\le\; 1 - 9\left(\frac{9}{40}\right) + 20\left(\frac{9}{40}\right)^2 + \left(\frac{9}{40}\right)^3 \;=\; -\frac{71}{64000} \;<\; 0,$$
  contradicting Vinberg's theorem!

Therefore $K = K_H$ has an **infinite ordinary Hilbert $2$-class field tower**. Every finite layer is totally real and everywhere unramified over $K_H$, so its root discriminant is constantly $\operatorname{rd}(K_H)$. Exact integer arithmetic (`beats_fs2026_and_hmr2019_exact`, `rd_exact_rational_enclosure`) certifies:
$$770.643155397248 \;<\; \operatorname{rd}(K_H) \;<\; 770.643155397249 \;<\; 770.643156 \;<\; 833.243646812 \;(\text{[FS2026]}) \;<\; 857.566153369 \;(\text{[HMR2019]}).$$

---

## 3. Bonus Improvement to Real Sum-Product (`84b`)

Our merged PR `#619` (`examples/sum_product_c84b/`) proved $C_{84b} \le 1.94828$ using the [HMR 2021] tame tower over this **exact same base field $K_H$** with $\operatorname{rd} < 857.5662$. Replacing $\operatorname{rd} < 857.5662$ by our unconditional bound $\operatorname{rd}(K_H) < 770.643156$ leaves the entire prime-splitting audit of $K_H$ up to $P_{\max} = 10{,}000$ unchanged, while dropping the Tsfasman–Vlăduţ regulator bound from $R_0 \le 16.631505$ to $R_0 \le 15.720424$ ($\log(h_K R_K)/d \le 2.754960702$). At $K_{\cosh}$ parameter $b = \frac{3}{50} = 0.060$ and B-spline smoothing $\eta = \frac{1}{3000}$ ($\Lambda_0 \ge 17.7896 > 16$), 80-digit outward-rounded interval arithmetic (`verify_c84b_bonus.py`) certifies:
$$C_{84b} \;\le\; 1.945724277051 \;<\; 1.94573 \qquad (c \ge 0.054275722949).$$

---

## 4. Verification Summary

| Artifact | Engine / Standard | Result |
| :--- | :--- | :--- |
| `verify_c87a.gp` | PARI/GP (`nfinit` + `rnfdisc`, zero `bnfinit`, zero GRH) | **PASS** (0.27s on Modal) |
| `verify_c87a.py` | Pure Python 3 stdlib (zero floats, zero deps, `--self-test`) | **PASS** + **6/6 negative controls rejected** |
| `C87aMartinet.lean` | Standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`) | **PASS** (10s, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms only) |
| `verify_c84b_bonus.py` | 80-digit outward-rounded interval arithmetic (Python stdlib) | **PASS** ($C_{84b} \le 1.945724277051 < 1.94573$) |
| `modal_spend_log.json` | Itemized Modal CPU/RAM cost tracker | **\$0.115909 / \$1.00** (11.6% of cap) |
