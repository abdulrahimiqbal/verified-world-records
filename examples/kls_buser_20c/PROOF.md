# Sharp Cheeger–Buser Transfer for Log-Concave Measures and Improved Upper Bounds on the KLS Constant $C_{20c}$

## Abstract & Main Results

We prove two new universal Buser-type reverse-Cheeger inequalities relating the inverse Cheeger (isoperimetric) constant $\psi_\mu = 1/h_\mu$ and the Poincaré (spectral gap) constant $C_P(\mu) = 1/\lambda_1(\mu)$ of every log-concave probability measure $\mu$ on $\mathbb{R}^n$ (and more generally every $\mathrm{RCD}(0,\infty)$ probability metric measure space):

1. **Theorem 1 (Closed-Form Elementary Bound, 4-line proof without spectral theory):**
   $$\mu(A)(1-\mu(A)) \le \sqrt{\frac{2\,C_P(\mu)}{\pi}}\,\mu^+(A) \qquad \forall\,\text{Borel } A \subset \mathbb{R}^n,$$
   and hence
   $$\psi_\mu^2 \;\le\; \frac{8}{\pi}\,C_P(\mu) \;\approx\; 2.54647909\,C_P(\mu) \;<\; 2.5465\,C_P(\mu).$$
2. **Theorem 2 (Spectral-Weighted Buser Certificate, machine-verified in Lean 4 / C11 / Python):**
   $$\mu(A)(1-\mu(A)) \le \frac{I(w)}{2\sqrt{\pi}}\sqrt{C_P(\mu)}\,\mu^+(A), \qquad I(w) \le \frac{2813388248674}{10^{12}},$$
   and hence
   $$\psi_\mu^2 \;\le\; \frac{I(w)^2}{\pi}\,C_P(\mu) \;\approx\; 2.51947159\,C_P(\mu) \;<\; 2.5195\,C_P(\mu).$$

Both theorems sharpen the previously best known universal Cheeger–Buser transfer for log-concave / $\mathrm{RCD}(0,\infty)$ spaces due to De Ponti–Mondino `[DM2021]` (cited in Klartag `[K2023]`, eq. (1.4)), namely $\psi_\mu^2 \le \frac{4}{\pi}\inf_{T>0}\frac{T}{(1-e^{-T})^2}\,C_P(\mu) \approx 3.126322\,C_P(\mu) < \pi\,C_P(\mu) \approx 3.141593\,C_P(\mu)$. Our Theorem 2 constant $2.519472$ cuts the transfer factor on $\psi_\mu^2$ by **19.80%** relative to $\pi$ (**19.41%** relative to De Ponti–Mondino's implicit Lambert-$W$ constant $3.126322$) and lies within **2.11%** of the exact lower bound $\pi^2/4 \approx 2.467401$ attained by the one-dimensional uniform distribution $U[0,1]$ (within **1.05%** on the ratio $\psi_\mu/\sqrt{C_P(\mu)}$).

### Immediate Corollaries for the KLS Constant $C_{20c}$

Combining Theorems 1 and 2 with dimension-free upper bounds on $C_P(\mu)$ for isotropic log-concave measures yields the following unconditional upper bounds on $C_{20c} = \sup_{n\ge 1} \psi_n$:

| Source of $C_P(\mu)$ bound | Transfer inequality | Bound on $\psi_\mu^2 / C_P(\mu)$ | Resulting $C_{20c}$ upper bound | Change vs `20c.md` ($5\sqrt{\pi}$) |
| :--- | :--- | :---: | :---: | :---: |
| `[BK2026]` ($C_P \le 25$) | `[DM2021]` / `[K2023]` eq. (1.4) *(previous record in `20c.md`)* | $\pi \approx 3.141593$ | $5\sqrt{\pi} \approx 8.862269$ | baseline |
| `[BK2026]` ($C_P \le 25$) | **Theorem 1 (closed-form $8/\pi$)** | $\frac{8}{\pi} \approx 2.546479 < 2.5465$ | $10\sqrt{2/\pi} \approx 7.978846 < \mathbf{7.9789}$ | **$-9.97\%$** |
| `[BK2026]` ($C_P \le 25$) | **Theorem 2 ($K=5$ spectral certificate)** | $2.519472 < \mathbf{2.5195}$ | $7.936422 < \mathbf{7.9365}$ | **$-10.45\%$** |
| `KLS14` ($C_P \le \frac{13810833}{10^6}$)* | `[DM2021]` / `[K2023]` *(unrecorded baseline)* | $\pi \approx 3.141593$ | $6.570933$ | $-25.85\%$ |
| `KLS14` ($C_P \le \frac{13810833}{10^6}$)* | **Theorem 1 (closed-form $8/\pi$)** | $\frac{8}{\pi} \approx 2.546479 < 2.5465$ | $5.930347 < \mathbf{5.9304}$ | **$-33.08\%$** |
| `KLS14` ($C_P \le \frac{13810833}{10^6}$)* | **Theorem 2 ($K=5$ spectral certificate)** | $2.519472 < \mathbf{2.5195}$ | $5.898814 < \mathbf{5.8989}$ | **$-33.44\%$** |

*\*`KLS14` refers to Hongru Zhao's Lean 4 formalization (`HongruZhao/KLS15`, `lean_14/KLS14.lean`, Zenodo v3.0.0, DOI `10.5281/zenodo.23516248`, Oct 2026); see Section 7 for exact scope and verification caveats.*

---

## 1. Preliminaries and Conventions

Let $\mu$ be a **log-concave probability measure** on $\mathbb{R}^n$, meaning that for all Borel sets $A, B \subset \mathbb{R}^n$ and $\theta \in (0, 1)$,
$$\mu\big((1-\theta)A + \theta B\big) \;\ge\; \mu(A)^{1-\theta}\,\mu(B)^\theta.$$
By Borell's theorem `[Bor1975]`, if $\mu$ is full-dimensional (not supported on a proper affine hyperplane), then $\mu$ is absolutely continuous with respect to Lebesgue measure $\mathcal{L}^n$ and has density $d\mu(x) = e^{-V(x)}\,dx$, where $V : \mathbb{R}^n \to (-\infty, +\infty]$ is convex, lower semicontinuous, and finite on a nonempty open convex set. In particular, every **isotropic** log-concave measure ($\int x\,d\mu = 0$ and $\int x \otimes x\,d\mu = I_n$) is full-dimensional.

- **Poincaré constant $C_P(\mu)$ and spectral gap $\lambda_1(\mu)$.** The Poincaré constant $C_P(\mu) \in [0, \infty)$ is the smallest constant $C$ such that
  $$\mathrm{Var}_\mu(f) := \int_{\mathbb{R}^n} f^2\,d\mu - \left(\int_{\mathbb{R}^n} f\,d\mu\right)^2 \;\le\; C \int_{\mathbb{R}^n} |\nabla f|^2\,d\mu$$
  for all locally Lipschitz functions $f \in L^2(\mu)$ (equivalently, all $f \in C_c^\infty(\mathbb{R}^n)$, since every log-concave probability measure has finite exponential moments). Excluding the trivial point mass ($C_P(\mu) = 0$), we have $C_P(\mu) \in (0, \infty)$ by Bobkov's theorem `[Bob1999]`, and the spectral gap is $\lambda_1(\mu) := 1/C_P(\mu) > 0$.

- **Outer Minkowski boundary measure and Cheeger constant.** For any Borel set $A \subset \mathbb{R}^n$ and $\varepsilon > 0$, define the open and closed $\varepsilon$-neighborhoods
  $$A^\varepsilon := \{x \in \mathbb{R}^n : \operatorname{dist}(x, A) < \varepsilon\} \;\subseteq\; A_\varepsilon := \{x \in \mathbb{R}^n : \operatorname{dist}(x, A) \le \varepsilon\},$$
  and the outer Minkowski boundary measure (matching `teorth/optimizationproblems` `constants/20c.md`):
  $$\mu^+(A) := \liminf_{\varepsilon \to 0^+} \frac{\mu(A_\varepsilon) - \mu(A)}{\varepsilon}, \qquad \mu_{\mathrm{open}}^+(A) := \liminf_{\varepsilon \to 0^+} \frac{\mu(A^\varepsilon) - \mu(A)}{\varepsilon} \;\le\; \mu^+(A).$$
  Our proof bounds $\mu(A)(1-\mu(A))$ in terms of the smaller quantity $\mu_{\mathrm{open}}^+(A)$, and therefore establishes the inequality simultaneously for both $\mu_{\mathrm{open}}^+(A)$ and $\mu^+(A)$.

- **Cheeger and KLS constants.** The Cheeger (isoperimetric) constant and inverse Cheeger constant of $\mu$ are
  $$h_\mu := \inf_{\substack{A \text{ Borel} \\ 0 < \mu(A) < 1}} \frac{\mu^+(A)}{\min(\mu(A), 1-\mu(A))}, \qquad \psi_\mu := \frac{1}{h_\mu}.$$
  The $n$-dimensional KLS constant is $\psi_n := \sup\{\psi_\mu : \mu \text{ isotropic log-concave on }\mathbb{R}^n\}$, and $C_{20c} := \sup_{n \ge 1} \psi_n$.

- **Gaussian isoperimetric profile.** Let $\varphi(t) := (2\pi)^{-1/2} e^{-t^2/2}$ and $\Phi(t) := \int_{-\infty}^t \varphi(u)\,du$. The Gaussian isoperimetric profile $\mathcal{I} : [0,1] \to [0, (2\pi)^{-1/2}]$ is defined by $\mathcal{I}(0) = \mathcal{I}(1) = 0$ and $\mathcal{I}(p) := \varphi(\Phi^{-1}(p))$ for $p \in (0,1)$. Direct differentiation with $t = \Phi^{-1}(p)$ ($\frac{dt}{dp} = \frac{1}{\varphi(t)} = \frac{1}{\mathcal{I}(p)}$) gives
  $$\mathcal{I}'(p) = \varphi'(t)\frac{dt}{dp} = -\Phi^{-1}(p), \qquad \mathcal{I}''(p) = -\frac{1}{\mathcal{I}(p)},$$
  so $\mathcal{I}$ is smooth on $(0,1)$, satisfies the differential identity $\mathcal{I}(p)\,\mathcal{I}''(p) = -1$, and attains its maximum $\mathcal{I}(1/2) = \varphi(0) = (2\pi)^{-1/2}$, whence $\mathcal{I}(p)^2 \le \frac{1}{2\pi}$ for all $p \in [0,1]$.

---

## 2. Smooth Regularization and the Bakry–Ledoux Gradient Bound

We first prove our functional inequalities for smooth Gaussian-convolved log-concave measures $\mu_\delta = \mu * \gamma_\delta$, where $\gamma_\delta = \mathcal{N}(0, \delta^2 I_n)$ ($\delta > 0$), so that every differential, integration-by-parts, and semigroup step is elementary and free of boundary or domain pathologies.

### Lemma 2.1 (Regularity, Curvature Bounds, and Poincaré Subadditivity of $\mu_\delta$)

Let $\mu$ be any log-concave probability measure on $\mathbb{R}^n$ and let $\mu_\delta := \mu * \gamma_\delta$ for $\delta > 0$. Then:
1. $d\mu_\delta(x) = e^{-V_\delta(x)}\,dx$ with $V_\delta \in C^\infty(\mathbb{R}^n)$ satisfying
   $$0 \;\preceq\; D^2 V_\delta(x) \;\preceq\; \frac{1}{\delta^2}\,I_n \qquad \forall\, x \in \mathbb{R}^n.$$
2. $C_P(\mu_\delta) \le C_P(\mu) + \delta^2$.

**Proof.**
1. Since $e^{-V_\delta(x)} = (2\pi\delta^2)^{-n/2} \int_{\mathbb{R}^n} e^{-|x-y|^2/(2\delta^2)}\,d\mu(y)$ is strictly positive and infinitely differentiable by dominated convergence, $V_\delta \in C^\infty(\mathbb{R}^n)$. Let $Y \sim \mu$ and $G \sim \mathcal{N}(0, I_n)$ be independent, so $X = Y + \delta G \sim \mu_\delta$. Differentiating $\log e^{-V_\delta(x)}$ twice yields Tweedie's formulas:
   $$\nabla V_\delta(x) = \frac{x - \mathbb{E}[Y \mid X = x]}{\delta^2}, \qquad D^2 V_\delta(x) = \frac{1}{\delta^2} I_n - \frac{1}{\delta^4}\mathrm{Cov}(Y \mid X = x).$$
   Since $\mathrm{Cov}(Y \mid X = x) \succeq 0$, we immediately have $D^2 V_\delta(x) \preceq \delta^{-2} I_n$. Conversely, by the Prékopa–Leindler theorem, the convolution $\mu_\delta = \mu * \gamma_\delta$ of two log-concave measures is log-concave, so $V_\delta$ is convex, i.e., $D^2 V_\delta(x) \succeq 0$.
2. For any $h \in C_c^\infty(\mathbb{R}^n)$, the law of total variance gives
   $$\mathrm{Var}(h(Y + \delta G)) = \mathbb{E}_Y\big[\mathrm{Var}_G(h(Y + \delta G))\big] + \mathrm{Var}_Y\big(\mathbb{E}_G[h(Y + \delta G)]\big).$$
   By the Gaussian Poincaré inequality ($C_P(\gamma_\delta) = \delta^2$), the first term is at most $\delta^2\,\mathbb{E}[|\nabla h(Y + \delta G)|^2]$. For the second term, $\bar{h}(y) := \mathbb{E}_G[h(y + \delta G)]$ is smooth and bounded with $|\nabla \bar{h}(y)|^2 = |\mathbb{E}_G[\nabla h(y + \delta G)]|^2 \le \mathbb{E}_G[|\nabla h(y + \delta G)|^2]$ by Jensen's inequality; applying the Poincaré inequality for $\mu$ gives $\mathrm{Var}_Y(\bar{h}(Y)) \le C_P(\mu)\,\mathbb{E}[|\nabla h(Y + \delta G)|^2]$. Summing yields $\mathrm{Var}_{\mu_\delta}(h) \le (C_P(\mu) + \delta^2)\int |\nabla h|^2\,d\mu_\delta$, and density of $C_c^\infty(\mathbb{R}^n)$ in $H^1(\mu_\delta)$ concludes the proof. $\square$

### Heat Semigroup Normalization and Gradient Commutation

Fix $\delta > 0$ and write $\nu := \mu_\delta$, $V := V_\delta$. Define the symmetric diffusion generator (note the **exact normalization without a factor of $1/2$**):
$$L u := \Delta u - \langle \nabla V, \nabla u \rangle.$$
For $u, v \in C_c^\infty(\mathbb{R}^n)$, integration by parts gives
$$\int_{\mathbb{R}^n} (-L u)\,v\,d\nu = \int_{\mathbb{R}^n} \langle \nabla u, \nabla v \rangle\,d\nu.$$
Because $0 \preceq D^2 V \preceq \delta^{-2} I_n$, the drift $-\nabla V$ is smooth and globally $\delta^{-2}$-Lipschitz:
- The operator $L$ is essentially self-adjoint on $C_c^\infty(\mathbb{R}^n)$ in $L^2(\nu)$ (see e.g. `[BGL2014]`, Theorem 3.2.1), and its unique self-adjoint extension generates the symmetric Markov semigroup $H_t := e^{t L}$ ($t \ge 0$) on $L^2(\nu)$, with $H_t 1 = 1$.
- Equivalently, the overdamped Langevin SDE
  $$dX_t^x = \sqrt{2}\,dB_t - \nabla V(X_t^x)\,dt, \qquad X_0^x = x,$$
  admits a unique global smooth strong solution flow $x \mapsto X_t^x$, with $H_t u(x) = \mathbb{E}[u(X_t^x)]$ for all bounded continuous $u$ (confirming by Itô's formula that $\frac{1}{2}(\sqrt{2})^2 \Delta - \nabla V\cdot\nabla = L$).
- Differentiating the SDE in $x$ along any vector $v \in \mathbb{R}^n$, the Jacobian $J_t(x) := D_x X_t^x$ satisfies the linear ODE $\frac{d}{dt}(J_t v) = -D^2 V(X_t^x)(J_t v)$ with $J_0 v = v$. Since $D^2 V \succeq 0$,
  $$\frac{d}{dt} |J_t(x) v|^2 = -2\langle J_t(x) v,\, D^2 V(X_t^x)\, J_t(x) v\rangle \;\le\; 0,$$
  so $\|J_t(x)\|_{\mathrm{op}} \le 1$ almost surely for all $t \ge 0, x \in \mathbb{R}^n$. Consequently, for every $u \in C_b^1(\mathbb{R}^n)$,
  $$|\nabla H_t u(x)| = \big|\mathbb{E}[J_t(x)^\top \nabla u(X_t^x)]\big| \;\le\; \mathbb{E}\big[|\nabla u(X_t^x)|\big] = H_t(|\nabla u|)(x) \qquad \forall\, t \ge 0,\; x \in \mathbb{R}^n. \tag{2.1}$$

### Lemma 2.2 (Bakry–Ledoux Sharp Gradient Bound `[BL1996]`, `[BGL2014]` Prop. 8.6.1, `[DM2021]` Prop. 3.1)

For $\nu = \mu_\delta$ as above and any $f \in C_c^\infty(\mathbb{R}^n, [0,1])$,
$$\|\nabla H_s f\|_{L^\infty(\mathbb{R}^n)} \;\le\; \frac{1}{\sqrt{4\pi s}} \qquad \forall\, s > 0. \tag{2.2}$$

**Proof.**
Fix $s > 0$, $x \in \mathbb{R}^n$, and $\eta \in (0, 1/4)$. Set $f_\eta := (1 - 2\eta) f + \eta$, so $\eta \le f_\eta \le 1 - \eta$ everywhere and $f_\eta$ is constant outside a compact set. By the Markov property ($H_t 1 = 1$, $H_t \ge 0$), $g_r := H_{s-r} f_\eta$ satisfies $\eta \le g_r \le 1 - \eta$ everywhere for all $r \in [0, s]$, and $g_r \in C_b^\infty(\mathbb{R}^n)$ with $\partial_r g_r = -L g_r$.

Because $\mathcal{I}$ is $C^\infty$ with bounded derivatives on $[\eta, 1 - \eta]$ and strictly bounded below by $\mathcal{I}(\eta) > 0$, the function
$$\psi(r) := H_r\big(\mathcal{I}(g_r)\big)(x), \qquad r \in [0, s],$$
is continuously differentiable on $(0, s)$ and continuous on $[0, s]$. Using the diffusion chain rule $L(\mathcal{I}(g_r)) = \mathcal{I}'(g_r)\,L g_r + \mathcal{I}''(g_r)\,|\nabla g_r|^2$ (with no factor of $1/2$ because $L = \Delta - \nabla V\cdot\nabla$) together with $\mathcal{I}\mathcal{I}'' = -1$, we compute
$$\psi'(r) = H_r\big(L(\mathcal{I}(g_r)) - \mathcal{I}'(g_r)\,L g_r\big)(x) = H_r\big(\mathcal{I}''(g_r)\,|\nabla g_r|^2\big)(x) = -H_r\!\left(\frac{|\nabla g_r|^2}{\mathcal{I}(g_r)}\right)\!(x).$$
Therefore, by the Cauchy–Schwarz inequality for the probability kernel $H_r(x, \cdot)$ and the gradient commutation (2.1),
$$-\frac{d}{dr}\big[\psi(r)^2\big] = 2\,H_r(\mathcal{I}(g_r))(x)\,H_r\!\left(\frac{|\nabla g_r|^2}{\mathcal{I}(g_r)}\right)\!(x) \;\ge\; 2\big[H_r(|\nabla g_r|)(x)\big]^2 \;\ge\; 2\,|\nabla H_r g_r(x)|^2 = 2\,|\nabla H_s f_\eta(x)|^2,$$
since $H_r g_r = H_r H_{s-r} f_\eta = H_s f_\eta$. Integrating $r$ from $0$ to $s$ yields
$$2 s\,|\nabla H_s f_\eta(x)|^2 \;\le\; \psi(0)^2 - \psi(s)^2 = \mathcal{I}(H_s f_\eta(x))^2 - \big[H_s(\mathcal{I}(f_\eta))(x)\big]^2 \;\le\; \mathcal{I}(H_s f_\eta(x))^2 \;\le\; \frac{1}{2\pi}.$$
Dividing by $2s$ and taking square roots gives $|\nabla H_s f_\eta(x)| \le (4\pi s)^{-1/2}$. Finally, $\nabla H_s f_\eta = (1 - 2\eta)\nabla H_s f$; letting $\eta \to 0^+$ yields (2.2). $\square$

> **Normalization Sanity Check.** For 1D flat Brownian motion ($V \equiv 0$, $L = \partial_{xx}$, $H_s f(x) = \mathbb{E}[f(x + \sqrt{2s}\,Z)]$) on $f(x) = \mathbf{1}_{x>0}$, we have $H_s f(x) = \Phi(x/\sqrt{2s})$ and $(H_s f)'(0) = (2\pi)^{-1/2}(2s)^{-1/2} = (4\pi s)^{-1/2}$ with exact equality for all $s > 0$. For the 1D standard Gaussian ($V(x) = x^2/2$, $L = \partial_{xx} - x\partial_x$, $X_s^x = e^{-s} x + \sqrt{1-e^{-2s}}\,Z$), $(H_s \mathbf{1}_{x>0})'(0) = (2\pi(e^{2s}-1))^{-1/2} \sim (4\pi s)^{-1/2}$ as $s \to 0^+$. Thus every factor of $2$ in (2.2) is exact.

### Lemma 2.3 (Heat-Semigroup Energy Derivative Bound)

Let $\nu = \mu_\delta$, $f \in C_c^\infty(\mathbb{R}^n, [0,1])$, and $f_0 := f - \int f\,d\nu$. Define the heat-flow variance decay function
$$E(s) := \|H_{s/2} f_0\|_{L^2(\nu)}^2 = \langle f_0, H_s f_0 \rangle_{L^2(\nu)}, \qquad s \ge 0.$$
Then $E \in C([0,\infty)) \cap C^\infty((0,\infty))$ satisfies $E(0) = \mathrm{Var}_\nu(f)$ and, for every $s > 0$,
$$-E'(s) = \int_{\mathbb{R}^n} |\nabla H_{s/2} f_0|^2\,d\nu = \int_{\mathbb{R}^n} \langle \nabla f, \nabla H_s f \rangle\,d\nu \;\le\; \frac{1}{\sqrt{4\pi s}} \int_{\mathbb{R}^n} |\nabla f|\,d\nu. \tag{2.3}$$

**Proof.**
Since $f \in C_c^\infty(\mathbb{R}^n)$ and $\nabla V$ is smooth, $f_0 \in \mathrm{Dom}(L)$ and $L f_0 = L f \in C_c^\infty(\mathbb{R}^n)$. By self-adjointness of $H_t = e^{t L}$ on $L^2(\nu)$, for every $s > 0$,
$$-E'(s) = \langle f_0, (-L) H_s f_0 \rangle_{L^2(\nu)} = \langle (-L) H_{s/2} f_0, H_{s/2} f_0 \rangle_{L^2(\nu)} = \int_{\mathbb{R}^n} |\nabla H_{s/2} f_0|^2\,d\nu,$$
and simultaneously, shifting $(-L)$ onto $f_0$ and integrating by parts (with zero boundary term because $f \in C_c^\infty(\mathbb{R}^n)$ and $\nabla H_s f_0 = \nabla H_s f$ is smooth):
$$-E'(s) = \langle (-L) f_0, H_s f_0 \rangle_{L^2(\nu)} = \int_{\mathbb{R}^n} \langle \nabla f, \nabla H_s f \rangle\,d\nu \;\le\; \|\nabla H_s f\|_{L^\infty} \int_{\mathbb{R}^n} |\nabla f|\,d\nu \;\le\; \frac{1}{\sqrt{4\pi s}}\int_{\mathbb{R}^n} |\nabla f|\,d\nu,$$
where the final step is Lemma 2.2. $\square$

---

## 3. Theorem 1: Closed-Form Elementary Buser Transfer ($\psi_\mu^2 \le \frac{8}{\pi} C_P(\mu)$)

Before introducing spectral weighting, we present our 4-line elementary bound, which uses **no spectral theorem** and already improves De Ponti–Mondino `[DM2021]` ($3.126322 < \pi$) to the exact closed-form constant $\frac{8}{\pi} \approx 2.546479$.

### Proposition 3.1 (Smooth Case of Theorem 1)

For $\nu = \mu_\delta$ and every $f \in C_c^\infty(\mathbb{R}^n, [0,1])$,
$$\mathrm{Var}_\nu(f) \;\le\; \sqrt{\frac{2\,C_P(\nu)}{\pi}} \int_{\mathbb{R}^n} |\nabla f|\,d\nu. \tag{3.1}$$

**Proof.**
Fix any $T > 0$. First, integrating (2.3) over $s \in (0, T)$ gives
$$E(0) - E(T) = \int_0^T (-E'(s))\,ds \;\le\; \left(\int_0^T \frac{ds}{\sqrt{4\pi s}}\right) \int_{\mathbb{R}^n} |\nabla f|\,d\nu = \sqrt{\frac{T}{\pi}} \int_{\mathbb{R}^n} |\nabla f|\,d\nu.$$
Second, since $\int H_{T/2} f_0\,d\nu = 0$, the Poincaré inequality for $\nu$ applied to $H_{T/2} f_0$ together with (2.3) at $s = T$ gives
$$E(T) = \mathrm{Var}_\nu(H_{T/2} f_0) \;\le\; C_P(\nu)\int_{\mathbb{R}^n} |\nabla H_{T/2} f_0|^2\,d\nu = C_P(\nu)(-E'(T)) \;\le\; \frac{C_P(\nu)}{2\sqrt{\pi T}} \int_{\mathbb{R}^n} |\nabla f|\,d\nu.$$
Adding the two inequalities cancels $E(T)$:
$$\mathrm{Var}_\nu(f) = E(0) \;\le\; \left(\sqrt{\frac{T}{\pi}} + \frac{C_P(\nu)}{2\sqrt{\pi T}}\right) \int_{\mathbb{R}^n} |\nabla f|\,d\nu.$$
Setting $T = C_P(\nu)/2$ (the unique AM-GM minimizer, since $(2T + C_P)^2 - 8 T C_P = (2T - C_P)^2 \ge 0$) gives $\sqrt{\frac{C_P}{2\pi}} + \sqrt{\frac{C_P}{2\pi}} = \sqrt{\frac{2\,C_P(\nu)}{\pi}}$, proving (3.1). $\square$

> **Conceptual Comparison with De Ponti–Mondino `[DM2021]`.** De Ponti–Mondino closed $E(T)$ *multiplicatively* via the spectral-gap exponential decay $E(T) \le e^{-\lambda_1 T} E(0)$, giving $(1 - e^{-\lambda_1 T})\,E(0) \le \sqrt{T/\pi}\int|\nabla f|\,d\nu$ and thus $\psi_\nu^2 \le \frac{4}{\pi}\inf_{\tau>0}\frac{\tau}{(1-e^{-\tau})^2}\,C_P(\nu) \approx 3.126322\,C_P(\nu) < \pi\,C_P(\nu)$. Closing $E(T)$ *additively* via the single instantaneous Poincaré estimate $E(T) \le C_P(\nu)(-E'(T))$ avoids dividing by $1 - e^{-\tau}$ and drops the constant immediately to $8/\pi \approx 2.546479$.

---

## 4. Theorem 2: Spectral-Weighted Buser Inequality ($\psi_\mu^2 < 2.5195\,C_P(\mu)$)

We now generalize Proposition 3.1 into a convex optimization framework over nonnegative spectral-time weights.

### Proposition 4.1 (Spectral-Weighted Functional Inequality)

Let $w_0 > 0$, $a > 0$, and $(s_k, c_k) \in (0,\infty)^2$ for $k = 1, \dots, K$. Define the spectral response function
$$\Phi_w(u) := w_0\big(1 - e^{-a u}\big) + \sum_{k=1}^K c_k\,u\,e^{-s_k u}, \qquad u \ge 0, \tag{4.1}$$
and the weight integral
$$I(w) := 2 w_0 \sqrt{a} + \sum_{k=1}^K \frac{c_k}{\sqrt{s_k}}. \tag{4.2}$$
If $\Phi_w(u) \ge 1$ for all $u \ge 1$, then for $\nu = \mu_\delta$ and every $f \in C_c^\infty(\mathbb{R}^n, [0,1])$,
$$\mathrm{Var}_\nu(f) \;\le\; \frac{I(w)}{2\sqrt{\pi}}\,\sqrt{C_P(\nu)} \int_{\mathbb{R}^n} |\nabla f|\,d\nu. \tag{4.3}$$

**Proof.**
Let $L^2_0(\nu) := \{g \in L^2(\nu) : \int g\,d\nu = 0\}$. Since $A := -L|_{L^2_0(\nu)}$ is a nonnegative self-adjoint operator with $\langle A g, g \rangle = \int |\nabla g|^2\,d\nu \ge \lambda_1 \|g\|_2^2$ for all $g \in \mathrm{Dom}(A)$ where $\lambda_1 := 1/C_P(\nu) > 0$, the spectrum of $A$ lies in $[\lambda_1, \infty)$ (no discreteness of the spectrum is assumed). By the spectral theorem for self-adjoint operators, there is a finite nonnegative Borel measure $\nu_f$ on $[\lambda_1, \infty)$ with total mass $\nu_f([\lambda_1, \infty)) = \|f_0\|_2^2 = \mathrm{Var}_\nu(f)$ such that, for all $s \ge 0$ and all $s' > 0$,
$$E(s) = \int_{[\lambda_1, \infty)} e^{-s\lambda}\,d\nu_f(\lambda), \qquad -E'(s') = \int_{[\lambda_1, \infty)} \lambda e^{-s'\lambda}\,d\nu_f(\lambda).$$
Set $a' := a\,C_P(\nu)$ and $s_k' := s_k\,C_P(\nu)$. Substituting $u = \lambda C_P(\nu) = \lambda/\lambda_1 \ge 1$ on $\mathrm{supp}(\nu_f) \subset [\lambda_1, \infty)$ yields:
- $w_0\big(E(0) - E(a')\big) = \int_{[\lambda_1, \infty)} w_0\big(1 - e^{-a \lambda C_P(\nu)}\big)\,d\nu_f(\lambda)$,
- $c_k C_P(\nu)\,(-E'(s_k')) = \int_{[\lambda_1, \infty)} c_k\,(\lambda C_P(\nu))\,e^{-s_k \lambda C_P(\nu)}\,d\nu_f(\lambda)$.

Summing these terms and using $\Phi_w(\lambda C_P(\nu)) \ge 1$ for all $\lambda \ge \lambda_1$ gives the lower bound
$$w_0\big(E(0) - E(a')\big) + \sum_{k=1}^K c_k C_P(\nu)\,(-E'(s_k')) = \int_{[\lambda_1, \infty)} \Phi_w\big(\lambda C_P(\nu)\big)\,d\nu_f(\lambda) \;\ge\; \nu_f([\lambda_1,\infty)) = \mathrm{Var}_\nu(f).$$
On the other hand, applying (2.3) to each term gives the upper bound
$$w_0\big(E(0) - E(a')\big) = w_0 \int_0^{a'} (-E'(s))\,ds \;\le\; w_0 \int_0^{a'} \frac{ds}{2\sqrt{\pi s}}\int|\nabla f|\,d\nu = \frac{2 w_0\sqrt{a}}{2\sqrt{\pi}}\sqrt{C_P(\nu)}\int|\nabla f|\,d\nu,$$
and for each $k = 1, \dots, K$,
$$c_k C_P(\nu)\,(-E'(s_k')) \;\le\; \frac{c_k C_P(\nu)}{2\sqrt{\pi s_k C_P(\nu)}}\int|\nabla f|\,d\nu = \frac{c_k / \sqrt{s_k}}{2\sqrt{\pi}}\sqrt{C_P(\nu)}\int|\nabla f|\,d\nu.$$
Combining the lower and upper bounds yields (4.3). $\square$

> **Unification of Prior and New Bounds.** Notice that:
> - De Ponti–Mondino `[DM2021]` corresponds to **$K = 0$** (boxcar only: $w_0 = (1-e^{-a})^{-1}$, giving $I(w)^2/\pi = \frac{4}{\pi}\frac{a}{(1-e^{-a})^2} \ge 3.126322$).
> - Theorem 1 corresponds to **$K = 1$** with $w_0 = 1$, $a = s_1 = 1/2$, $c_1 = 1$, for which $\Phi_w(u) = 1 + (u-1)e^{-u/2} \ge 1$ for all $u \ge 1$ and $I(w) = 2\sqrt{2}$, giving $I(w)^2/\pi = 8/\pi \approx 2.546479$.
> - General Borel measures $w$ on $[0,\infty)$ minimize $I(w) = \int_0^\infty s^{-1/2}\,w(ds)$ subject to $\int_0^\infty u e^{-su}\,w(ds) \ge 1$ for all $u \ge 1$ (a semi-infinite LP).

### Lemma 4.2 (2nd-Order Secant-Curvature Lower Bound)

Let $F \in C^2([L, R])$ satisfy $F''(t) \le M$ for all $t \in [L, R]$, with $M \ge 0$. Then for every $u \in [L, R]$,
$$F(u) \;\ge\; \min\big(F(L), F(R)\big) - \frac{M}{8}(R - L)^2. \tag{4.4}$$
In particular, for $\Phi_w$ in (4.1) on any interval $[L, R] \subset [0, \infty)$,
$$\Phi_w''(t) = -w_0 a^2 e^{-at} + \sum_{k=1}^K c_k s_k (s_k t - 2)\,e^{-s_k t} \;\le\; M(L, R) := \sum_{\substack{1 \le k \le K \\ s_k R > 2}} c_k s_k (s_k R - 2)\,e^{-s_k L}, \tag{4.5}$$
and therefore $\Phi_w(u) \ge \min(\Phi_w(L), \Phi_w(R)) - \frac{M(L,R)}{8}(R-L)^2$ for all $u \in [L, R]$.

**Proof.**
Define $H(u) := F(u) + \frac{M}{2}(u - L)(R - u)$ on $[L, R]$. Then $H''(u) = F''(u) - M \le 0$ for all $u \in [L, R]$, so $H$ is concave on $[L, R]$. Consequently, for every $u \in [L, R]$,
$$H(u) \;\ge\; \min\big(H(L), H(R)\big) = \min\big(F(L), F(R)\big).$$
Since $(u - L)(R - u) \le \frac{1}{4}(R - L)^2$ by AM-GM, we obtain $F(u) = H(u) - \frac{M}{2}(u - L)(R - u) \ge \min(F(L), F(R)) - \frac{M}{8}(R - L)^2$. For (4.5), $-w_0 a^2 e^{-at} \le 0$; terms with $s_k R \le 2$ satisfy $s_k t - 2 \le 0$ on $[L, R]$ and are dropped; terms with $s_k R > 2$ satisfy $(s_k t - 2)e^{-s_k t} \le (s_k R - 2)e^{-s_k L}$ on $[L, R]$ because $t \mapsto s_k t - 2$ is increasing and $t \mapsto e^{-s_k t}$ is positive and decreasing. $\square$

### Exact $K = 5$ Rational Certificate (`cert_20c_buser.json`)

We specify the following explicit rational weight with $w_0 > 1$ and $K = 5$ atoms:

| Parameter | Exact rational value | Decimal approximation | Exact rational upper witness ($\times 10^{12}$) |
| :--- | :---: | :---: | :--- |
| $w_0$ | $500551 / 500000$ | $1.001102$ | — |
| $a$ | $1679 / 500000$ | $0.003358$ | $\sqrt{a} \le 57948252778 / 10^{12}$ |
| $(s_1, c_1)$ | $(45303/100000,\; 1329263/1000000)$ | $(0.45303,\; 1.329263)$ | $1/\sqrt{s_1} \le 1485718457861 / 10^{12}$ |
| $(s_2, c_2)$ | $(881/10000,\; 121503/1000000)$ | $(0.0881,\; 0.121503)$ | $1/\sqrt{s_2} \le 3369085602647 / 10^{12}$ |
| $(s_3, c_3)$ | $(2707/100000,\; 29373/1000000)$ | $(0.02707,\; 0.029373)$ | $1/\sqrt{s_3} \le 6077932493144 / 10^{12}$ |
| $(s_4, c_4)$ | $(99/10000,\; 577/62500)$ | $(0.0099,\; 0.009232)$ | $1/\sqrt{s_4} \le 10050378152593 / 10^{12}$ |
| $(s_5, c_5)$ | $(441/100000,\; 111/40000)$ | $(0.00441,\; 0.002775)$ | $1/\sqrt{s_5} \le 15058465048421 / 10^{12}$ |

**Verification of $\Phi_w(u) \ge 1$ for all $u \ge 1$ (exact zero-float arithmetic at scale $S = 10^{12}$):**
1. **Infinite tail $u \ge U_{\max} := 2029$.** Because $w_0(1 - e^{-au})$ is strictly increasing in $u$ and every atom term $c_k u e^{-s_k u} \ge 0$, for all $u \ge 2029$:
   $$\Phi_w(u) \;\ge\; w_0\big(1 - e^{-2029 a}\big) \;\ge\; \frac{1000001819040}{10^{12}} \;>\; 1.$$
2. **Compact interval $[1, 2029]$.** We partition $[1, 2029]$ into 96 contiguous rational subintervals $[u_j, u_{j+1}]$ ($u_0 = 1 < u_1 < \dots < u_{96} = 2029$, stored in [cert_20c_buser.json](./cert_20c_buser.json)). On every subinterval, we bound $e^{-x}$ from below and above via exact fixed-point range reduction ($y = x / 2^r \le 1/8$), alternating degree-5/6 Taylor inequalities
   $$1 - y + \frac{y^2}{2} - \frac{y^3}{6} + \frac{y^4}{24} - \frac{y^5}{120} \;\le\; e^{-y} \;\le\; 1 - y + \frac{y^2}{2} - \frac{y^3}{6} + \frac{y^4}{24} - \frac{y^5}{120} + \frac{y^6}{720} \qquad (y \ge 0),$$
   and $r$ directed-rounding squarings, and apply Lemma 4.2. Every one of the 96 subintervals certifies $\min_{u \in [u_j, u_{j+1}]} \Phi_w(u) \ge 1$, with minimum certified margin
   $$\min_{0 \le j \le 95} \Phi_w^{\mathrm{LB}}(u_j, u_{j+1}) = \frac{1000000333789}{10^{12}} \;>\; 1 \qquad (\text{at } j = 70,\; [522, 534]).$$
3. **Exact integral and constant bounds.** By exact integer squaring of the 6 square-root witnesses,
   $$I(w) = 2 w_0 \sqrt{a} + \sum_{k=1}^5 \frac{c_k}{\sqrt{s_k}} \;\le\; \frac{2813388248674}{10^{12}} \;\approx\; 2.8133882487.$$
   By Machin's identity $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ evaluated with alternating Taylor truncation ($14$ terms for $1/5$, $6$ terms for $1/239$), we certify in exact integer arithmetic that
   $$\pi_{\mathrm{lb}} := \frac{314159265358}{10^{11}} \;<\; \frac{3141592653589793124}{10^{18}} \;<\; \pi \;<\; \frac{3141592653589793360}{10^{18}} \;<\; \frac{314159265359}{10^{11}}.$$
   Hence, by exact cross-multiplication,
   $$\frac{I(w)^2}{\pi} \;<\; \frac{I_{\mathrm{ub}}^2}{\pi_{\mathrm{lb}}} \;\approx\; 2.5194715899 \;<\; \frac{25195}{10000} = 2.5195.$$

---

## 5. Passage to General Log-Concave Measures and Outer Minkowski Content

We now lift Proposition 3.1 and Proposition 4.1 from smooth $\mu_\delta$ and $f \in C_c^\infty(\mathbb{R}^n, [0,1])$ to **arbitrary** log-concave probability measures $\mu$ on $\mathbb{R}^n$ and **arbitrary** Borel sets $A \subset \mathbb{R}^n$.

### Theorem 5.1 (Unified Cheeger–Buser Transfer for Log-Concave Measures)

Let $\mu$ be any log-concave probability measure on $\mathbb{R}^n$ with $C_P(\mu) \in (0, \infty)$, and let $C_{\mathrm{tr}} \in \big\{\frac{8}{\pi},\; \frac{I(w)^2}{\pi}\big\}$ be the transfer constant of Theorem 1 or Theorem 2. Then:
1. For every globally Lipschitz function $g : \mathbb{R}^n \to [0,1]$,
   $$\mathrm{Var}_\mu(g) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2} \int_{\mathbb{R}^n} |\nabla g|\,d\mu.$$
2. For every Borel set $A \subset \mathbb{R}^n$,
   $$\mu(A)\big(1 - \mu(A)\big) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2}\,\mu_{\mathrm{open}}^+(A) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2}\,\mu^+(A).$$
3. Consequently, $\psi_\mu^2 \le C_{\mathrm{tr}}\,C_P(\mu)$.

**Proof.**
**Step 1 (Affine-hull reduction).** If $\mu$ is supported on a proper affine subspace $E \subsetneq \mathbb{R}^n$ of dimension $k \ge 1$, then identifying $E \cong \mathbb{R}^k$ preserves $C_P(\mu)$, $\mathrm{Var}_\mu(g)$, $\mu_{\mathrm{open}}^+(A)$, and $\mu^+(A)$ (since Euclidean distance on $E$ agrees with ambient distance in $\mathbb{R}^n$, and $|\nabla_E(g|_E)| \le |\nabla g|$ on $E$). Thus we may assume without loss of generality that $\mu$ is full-dimensional, so $\mu \ll \mathcal{L}^n$ by Borell's theorem.

**Step 2 ($\delta \to 0^+$ for fixed $f \in C_c^\infty(\mathbb{R}^n, [0,1])$).** Fix $f \in C_c^\infty(\mathbb{R}^n, [0,1])$. Applying Proposition 3.1 (or Proposition 4.1) to $\mu_\delta = \mu * \gamma_\delta$ together with Lemma 2.1(2) gives
$$\mathrm{Var}_{\mu_\delta}(f) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,(C_P(\mu) + \delta^2)}}{2} \int_{\mathbb{R}^n} |\nabla f|\,d\mu_\delta.$$
Because $f$, $f^2$, and $|\nabla f|$ are bounded and continuous on $\mathbb{R}^n$ and $\mu_\delta \Rightarrow \mu$ weakly as $\delta \to 0^+$, letting $\delta \to 0^+$ yields
$$\mathrm{Var}_\mu(f) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2} \int_{\mathbb{R}^n} |\nabla f|\,d\mu \qquad \forall\, f \in C_c^\infty(\mathbb{R}^n, [0,1]). \tag{5.1}$$

**Step 3 (Extension to globally Lipschitz $g : \mathbb{R}^n \to [0,1]$).** Let $g : \mathbb{R}^n \to [0,1]$ be globally $L$-Lipschitz. Choose a standard mollifier $\rho_\eta(x) = \eta^{-n}\rho(x/\eta)$ ($\rho \in C_c^\infty(B(0,1))$, $\rho \ge 0$, $\int \rho = 1$) and smooth cutoffs $\chi_R \in C_c^\infty(\mathbb{R}^n, [0,1])$ with $\chi_R \equiv 1$ on $B(0, R)$, $\chi_R \equiv 0$ outside $B(0, 2R)$, and $|\nabla \chi_R| \le 2/R$. Then $f_{R,\eta} := \chi_R\cdot(g * \rho_\eta) \in C_c^\infty(\mathbb{R}^n, [0,1])$ satisfies (5.1).
- Fixing $\eta > 0$ and sending $R \to \infty$, we have $0 \le f_{R,\eta} \le 1$, $f_{R,\eta} \to g * \rho_\eta$ pointwise, and $|\nabla f_{R,\eta}| \le \chi_R |\nabla(g * \rho_\eta)| + \frac{2}{R}\mathbf{1}_{\{|x|\ge R\}} \le L + 2/R$. By dominated convergence wrt $\mu$,
  $$\mathrm{Var}_\mu(g * \rho_\eta) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2} \int_{\mathbb{R}^n} |\nabla(g * \rho_\eta)|\,d\mu.$$
- Sending $\eta \to 0^+$, $g * \rho_\eta \to g$ uniformly on $\mathbb{R}^n$ (since $g$ is $L$-Lipschitz), so $\mathrm{Var}_\mu(g * \rho_\eta) \to \mathrm{Var}_\mu(g)$. By Rademacher's theorem, $\nabla g \in L^\infty(\mathbb{R}^n; \mathbb{R}^n)$ exists $\mathcal{L}^n$-a.e. with $|\nabla g| \le L$ and $\nabla(g * \rho_\eta) = (\nabla g) * \rho_\eta$. By the Lebesgue differentiation theorem, $(\nabla g) * \rho_\eta \to \nabla g$ $\mathcal{L}^n$-a.e., hence $\mu$-a.e. since $\mu \ll \mathcal{L}^n$. Because $|(\nabla g)*\rho_\eta| \le L$ uniformly, dominated convergence wrt $\mu$ proves Claim (1).

**Step 4 (Outer Minkowski boundary transfer).** Let $A \subset \mathbb{R}^n$ be any Borel set.
- If $\mu(\overline{A}) > \mu(A)$, then since $\overline{A} \subseteq A^\varepsilon \subseteq A_\varepsilon$ for every $\varepsilon > 0$, we have $\mu(A^\varepsilon) - \mu(A) \ge \mu(\overline{A}) - \mu(A) > 0$, hence $\mu_{\mathrm{open}}^+(A) = \mu^+(A) = +\infty$ and Claim (2) holds trivially.
- Otherwise $\mu(\overline{A}) = \mu(A)$. For each $\varepsilon > 0$, define the $\varepsilon^{-1}$-Lipschitz function
  $$g_\varepsilon(x) := \max\!\left(0,\; 1 - \frac{\operatorname{dist}(x, A)}{\varepsilon}\right) \;\in\; [0, 1].$$
  Then $g_\varepsilon \equiv 1$ on $\overline{A}$ and $g_\varepsilon \equiv 0$ on $\mathbb{R}^n \setminus A^\varepsilon$. By Rademacher's theorem and the locality of gradients of Lipschitz functions on $\mathbb{R}^n$, $\nabla g_\varepsilon = 0$ $\mathcal{L}^n$-a.e. on $\{g_\varepsilon = 1\} \cup \{g_\varepsilon = 0\} = \overline{A} \cup (\mathbb{R}^n \setminus A^\varepsilon)$, while $|\nabla g_\varepsilon| \le \varepsilon^{-1}$ $\mathcal{L}^n$-a.e. on $A^\varepsilon \setminus \overline{A}$. Because $\mu \ll \mathcal{L}^n$, Claim (1) yields
  $$\mathrm{Var}_\mu(g_\varepsilon) \;\le\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2}\cdot\frac{\mu(A^\varepsilon \setminus \overline{A})}{\varepsilon} \;=\; \frac{\sqrt{C_{\mathrm{tr}}\,C_P(\mu)}}{2}\cdot\frac{\mu(A^\varepsilon) - \mu(A)}{\varepsilon}.$$
  As $\varepsilon \to 0^+$, $g_\varepsilon(x) \to \mathbf{1}_{\overline{A}}(x)$ for every $x \in \mathbb{R}^n$, hence $g_\varepsilon \to \mathbf{1}_A$ $\mu$-a.e. Since $0 \le g_\varepsilon \le 1$, dominated convergence gives $\mathrm{Var}_\mu(g_\varepsilon) \to \mu(A)(1-\mu(A))$. Taking $\liminf_{\varepsilon \to 0^+}$ proves Claim (2).

**Step 5 (Variance to Cheeger constant).** For every $p \in [0, 1]$, we have $\min(p, 1-p) \le 2p(1-p)$ (if $p \le 1/2$, then $1 - p \ge 1/2$, so $p \le 2p(1-p)$; symmetrically for $p \ge 1/2$). Applying this to $p = \mu(A)$ in Claim (2) gives
$$\min\big(\mu(A), 1 - \mu(A)\big) \;\le\; 2\,\mu(A)\big(1-\mu(A)\big) \;\le\; \sqrt{C_{\mathrm{tr}}\,C_P(\mu)}\,\mu^+(A),$$
hence $h_\mu \ge (C_{\mathrm{tr}}\,C_P(\mu))^{-1/2}$ and $\psi_\mu^2 = h_\mu^{-2} \le C_{\mathrm{tr}}\,C_P(\mu)$. $\square$

---

## 6. Remark: Extension to $\mathrm{RCD}(0, \infty)$ Metric Measure Spaces

Both Theorem 1 ($\lambda_1(X) \le \frac{8}{\pi} h(X)^2$) and Theorem 2 ($\lambda_1(X) < 2.5195\,h(X)^2$) hold verbatim on every $\mathrm{RCD}(0,\infty)$ probability metric measure space $(X, \mathsf{d}, \mathfrak{m})$. Indeed, on any $\mathrm{RCD}(0,\infty)$ space with $\mathfrak{m}(X) = 1$, the Cheeger energy is quadratic, the self-adjoint heat semigroup $H_s = e^{s\Delta}$ satisfies $\|\,|D H_s f|\,\|_{L^\infty(\mathfrak{m})} \le (4\pi s)^{-1/2}$ for all measurable $f : X \to [0,1]$ by De Ponti–Mondino `[DM2021]` Proposition 3.1, and $-E'(s) = \int_X \Gamma(f, H_s f)\,d\mathfrak{m} \le \|\,|D H_s f|\,\|_{L^\infty} \int_X |Df|\,d\mathfrak{m}$ for every Lipschitz $f : X \to [0,1]$. Thus Propositions 3.1 and 4.1 apply directly without smooth approximation, and the $1/\varepsilon$-Lipschitz cutoff $g_\varepsilon(x) = \max(0, 1 - \mathsf{d}(x, A)/\varepsilon)$ transfers immediately to perimeter / Minkowski content.

### Sharpness Calibration Against Exact 1D Extremals

| Measure $\mu$ | $C_P(\mu)$ | $h_\mu$ | Exact $\psi_\mu^2 / C_P(\mu)$ | Comparison |
| :--- | :---: | :---: | :---: | :--- |
| 1D Exponential $\mathrm{Exp}(1)$ | $4$ | $1$ | $1/4 = 0.250000$ | far below |
| 1D Standard Gaussian $\mathcal{N}(0,1)$ | $1$ | $\sqrt{2/\pi}$ | $\pi/2 \approx 1.570796$ | sharp for $\mathrm{RCD}(1,\infty)$ |
| **1D Uniform $U[0,1]$** | $1/\pi^2$ | $2$ | **$\pi^2/4 \approx 2.467401$** | **best known $\mathrm{RCD}(0,\infty)$ lower bound** |
| **Our Theorem 2 ($K=5$)** | — | — | **$2.519472 < 2.5195$** | **within $2.11\%$ of $U[0,1]$!** |
| **Our Theorem 1 (closed-form)** | — | — | **$8/\pi \approx 2.546479 < 2.5465$** | within $3.20\%$ of $U[0,1]$ |
| De Ponti–Mondino `[DM2021]` ($K=0$) | — | — | $3.126322 < \pi \approx 3.141593$ | $+26.7\%$ above $U[0,1]$ |

---

## 7. Explicit Corollaries for the KLS Constant $C_{20c}$

### Corollary 7.1 (Unconditional Bound via `[BK2026]`)

Balasubramanian and Kasiviswanathan `[BK2026]` (Theorem 1.1) proved that $C_P(\mu) \le 25$ for every isotropic log-concave probability measure $\mu$ on $\mathbb{R}^n$ ($n \ge 1$). Plugging $C_P(\mu) \le 25$ into Theorem 5.1 gives:
- **Via Theorem 1 (closed-form):**
  $$C_{20c} \;\le\; \sqrt{\frac{8}{\pi}\cdot 25} = 10\sqrt{\frac{2}{\pi}} \;\approx\; 7.9788456 \;<\; \frac{79789}{10000} = 7.9789.$$
- **Via Theorem 2 ($K=5$ spectral certificate):**
  $$C_{20c} \;\le\; \sqrt{\frac{I_{\mathrm{ub}}^2}{\pi_{\mathrm{lb}}}\cdot 25} \;\approx\; 7.9364217 \;<\; \frac{79365}{10000} = 7.9365.$$
This improves the current `constants/20c.md` upper bound $5\sqrt{\pi} \approx 8.86227$ by **$-10.45\%$** using the exact same published/arXiv `[BK2026]` Poincaré input.

### Corollary 7.2 (Sharpened Bound via Hongru Zhao's `KLS14`)

Hongru Zhao's Lean 4 formalization `KLS14` (`HongruZhao/KLS15`, `lean_14/KLS14.lean`, Zenodo v3.0.0, DOI `10.5281/zenodo.23516248`, Oct 2026) proves $C_P(\mu) \le \frac{13810833}{1000000} = 13.810833$ for every isotropic log-concave probability measure on $\mathbb{R}^n$ ($n \ge 1$) and locally Lipschitz $L^2(\mu)$ test functions (`KLS14.poincareBest`, `KLS14.openaiPoincareBest`), auditing to standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`). *(Transparency note: per the v3.0.0 release documentation, the 2,955-source archive combines fresh endpoint/axiom verification with hash-matched inherited `.olean` dependency reuse rather than a single clean-slate rebuild of all 2,955 sources, and has not yet been independently peer-reviewed in a journal.)*

Conditioned on `KLS14` ($C_P(\mu) \le 13810833/1000000$), Theorem 5.1 yields:
- **Via Theorem 1 (closed-form):**
  $$C_{20c} \;\le\; \sqrt{\frac{8}{\pi}\cdot\frac{13810833}{1000000}} \;\approx\; 5.9303470 \;<\; \frac{59304}{10000} = 5.9304 \quad (< 6!).$$
- **Via Theorem 2 ($K=5$ spectral certificate):**
  $$C_{20c} \;\le\; \sqrt{\frac{I_{\mathrm{ub}}^2}{\pi_{\mathrm{lb}}}\cdot\frac{13810833}{1000000}} \;\approx\; 5.8988136 \;<\; \frac{58989}{10000} = 5.8989.$$
This cuts the `20c.md` frontier ($8.86227$) by **$-33.44\%$** and improves the unrecorded `KLS14 + [DM2021]` combination ($6.57093$) by **$-10.23\%$**.

---

## 8. Triple Independent Verification Architecture

Every numerical claim in Theorems 1–2 and Corollaries 7.1–7.2 is independently verified with **zero floating-point arithmetic** across three separate toolchains:

1. **Zero-Float Pure-Stdlib Python Verifier** ([verify_20c_exact.py](./verify_20c_exact.py)): uses only Python `int` and `fractions.Fraction`; independently proves Machin's $\pi$ enclosure, verifies all 6 square-root witnesses by integer squaring, certifies the infinite tail $u \ge 2029$ and all 96 intervals on $[1, 2029]$, checks all 6 headline bounds + calibration hierarchy, and rejects **12/12** adversarial tamper mutations.
2. **Zero-Float Standalone C11 Verifier** ([verify_20c_exact.c](./verify_20c_exact.c)): compiles cleanly with `clang -O2 -Wall -Wextra -Werror -std=c11` (zero `<math.h>`, zero `float`/`double`, pure `unsigned __int128` + exact 256-bit cross-multiplication), reproducing bit-for-bit identical integer fixed-point values and rejecting **12/12** adversarial tamper mutations.
3. **Standalone Zero-Mathlib Lean 4.36.0 Formalization** ([KlsBuserCore.lean](./KlsBuserCore.lean)): compiles with bare `lean` (`0 sorry`, `0 native_decide`, `0` custom axioms, `< 10s`), formally proving:
   - Theorem 1 algebraic core (`cheeger_variance_nat`, `am_gm_buser_identity`, `am_gm_buser_ineq`);
   - Machin's 18-digit $\pi$ enclosure inside the Lean kernel (`pi_machin_lo_gt_piLb`, `pi_machin_hi_lt_piUb`, zero axioms);
   - Machine-checked soundness of `expNegLbFp`, `expNegUbFp`, `phiPointLbFp`, `phiSecantLbFpFrom`, `checkGrid`, and `tailLbFp` in any ordered-field model `RealExpModel`;
   - Kernel-checked `by rfl` verification of all 96 intervals (`cert_grid0_ok`..`cert_grid3_ok`), tail (`cert_tail_ok`), and integral bound (`cert_I_ub_val`, zero axioms), lifted to the universal quantified theorem `cert_phi_ge_one : ∀ u ≥ 1, 1 ≤ Φ_w(u)`, `cert_integral_sound`, and all lifted headline bounds (`thm2_C_buser_lt_25195`, `thm2_C_20c_BK2026_lt_79365`, `thm2_C_20c_KLS14_lt_58989`, `thm1_*_nat`, `calibration_*_nat`).

---

## References

- `[BGL2014]` D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Grundlehren Math. Wiss. **348**, Springer, 2014. (Proposition 8.6.1, Theorem 3.2.1.)
- `[BK2026]` K. Balasubramanian, S. Kasiviswanathan, *A Dimension-Free Bound on the Poincaré Constant of Isotropic Log-Concave Measures*, Theorem 1.1, arXiv:2610.07728v2 (8 Oct 2026), rev. v3 (9 Nov 2026).
- `[BL1996]` D. Bakry, M. Ledoux, *Lévy–Gromov's isoperimetric inequality for an infinite dimensional diffusion generator*, Invent. Math. **123** (1996), 259–281.
- `[Bob1999]` S. G. Bobkov, *Isoperimetric and analytic inequalities for log-concave probability measures*, Ann. Probab. **27** (1999), no. 4, 1903–1921.
- `[Bor1975]` C. Borell, *Convex set functions in $d$-space*, Period. Math. Hungar. **6** (1975), 111–136.
- `[DM2021]` N. De Ponti, A. Mondino, *Sharp Cheeger–Buser type inequalities in $\mathrm{RCD}(K,\infty)$-spaces*, J. Geom. Anal. **31** (2021), no. 3, 2416–2438 (arXiv:1903.00338).
- `[Jac2026]` Jacob (`@Jac0xb`), *Explicit lower bounds for the KLS constant ($C_{20c} \ge \sqrt{2\pi}$ and $C_{20c}^{\mathrm{sym}} \ge \sqrt{\pi}$)*, Lean 4.35.0 formalization, Nov 2026.
- `[K2023]` B. Klartag, *Logarithmic bounds for isoperimetry and slices of convex sets*, Ars Inveniendi Analytica (2023), Paper No. 4 (arXiv:2303.14938).
- `[Led2004]` M. Ledoux, *Spectral gap, logarithmic Sobolev constant, and geometric bounds*, in *Surveys in Differential Geometry* **IX**, Int. Press, 2004, 219–240.
- `[Mil2009]` E. Milman, *On the role of convexity in isoperimetry, spectral gap and concentration*, Invent. Math. **177** (2009), 1–43.
- `[Zhao2026]` H. Zhao, *KLS14: Lean 4 proof of $C_P(\mu) \le 13810833/1000000 < 14$ for isotropic log-concave probability measures*, Zenodo v3.0.0, DOI `10.5281/zenodo.23516248` (20 Oct 2026); GitHub `HongruZhao/KLS15`.
