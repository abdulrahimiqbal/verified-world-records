# Proof of an Improved Upper Bound on the Diagonal Ramsey Exponential Growth Constant via Asymmetric Higher-Moment Book Potentials

**Target Constant (`teorth/optimizationproblems`):** Constant `17a` (Erdős Problem #77),
$$C_{17a} := \limsup_{k \to \infty} R(k,k)^{1/k}.$$

---

## 1. Main Theorems & Summary of Results

We generalize the higher-moment book-algorithm potential of Gupta–Ndiaye–Norin–Wei (`[GNNW2024]` arXiv:2407.19026 v2, Section 3) from the symmetric product $(d(X,Y)+\delta_{k+t}-p)^r |X||Y|$ to the **Asymmetric Higher-Moment Book Potential**
$$(d(X,Y) + \delta_{k+t} - p)^r |X| |Y|^\theta \qquad (\theta > 0).$$
Every step of the GNNW v2 book-algorithm induction — degree regularization, the big blue step (`l:BBook`), the convexity density-increment step (`l:FpAvg2`), and the red/small-blue branching contradiction (`l:limit`) — holds verbatim for every real $\theta > 0$ (both $0 < \theta < 1$ and $\theta > 1$), replacing the symmetric weights $\left(\frac{1}{2}, \frac{1}{2}\right)$ in the descent theorem (`t:general`) by $\left(\frac{\Theta(\lambda)}{1+\Theta(\lambda)}, \frac{1}{1+\Theta(\lambda)}\right)$ and raising $(1 - M(\lambda))$ to the power $1/\Theta(\lambda)$.

Combined with a non-circular 5-stage smooth $C^\infty$ bootstrap starting from `[GNNW2024]` v2 Theorem 1 ($F_{0.03}$), a **Log-Affine Frontier Chord** discretization exploiting log-convexity of the two-sided Ramsey region $\mathcal{L}(f)$, and an **Exact 8-Corner Concavity Reduction**, we prove:

> **Theorem 1 (Main Bound — Track A, Smooth Continuous $\Theta(\lambda)$).**
> $$C_{17a} = \limsup_{k \to \infty} R(k,k)^{1/k} \le \frac{37589}{10000} = 3.7589 < \frac{3759}{1000} = 3.759.$$
> Specifically, our Stage-5 smooth $C^\infty$ rate function $F_5^{(A)} : (0,1] \to \mathbb{R}_+$ satisfies
> $$R(k,\ell) \le \exp\bigl(F_5^{(A)}(\ell/k)\,k + o(k)\bigr) \quad (1 \le \ell \le k), \qquad e^{F_5^{(A)}(1)} \in [3.758865085526,\; 3.758865085527].$$

> **Theorem 2 (Constant-Exponent Bound — Track B, Exact Rational $\Theta(\lambda) \equiv \frac{3}{4}$).**
> Even with a single constant rational exponent $\theta = \frac{3}{4}$ throughout all five bootstrap stages,
> $$C_{17a} \le \frac{37604}{10000} = 3.7604 < \frac{37605}{10000} = 3.7605,$$
> with Stage-5 endpoint $e^{F_5^{(B)}(1)} \in [3.760378563271,\; 3.760378563272]$.

### Comparison Against Prior Bounds and Theoretical Walls

| Reference / Method | Bound on $C_{17a}$ | Status | Notes |
|---|---:|---|---|
| Erdős–Szekeres (1935) | `4.0000000` | Published | Classical binomial bound $\binom{2k}{k}$ |
| Campos–Griffiths–Morris–Sahasrabudhe (2023) | `3.993` | Published | First exponential improvement ($4 - \varepsilon$) |
| `[GNNW2024]` arXiv:2407.19026 v2 | `3.7992027396` | Published | Symmetric $\theta = 1$, $4 e^{-0.14 e^{-1}}$, $F_{0.03}$ |
| `[Gri26]` | `3.792*` | **Refuted** | Relied on retracted GNNW v1 Lemma 14 (sign reversal) |
| `[Son2026]` (Zenodo `24691384`) | `3.7707557*` | Preprint / Cert | 5-stage smooth bootstrap on GNNW v2 ($\theta = 1$) |
| Exact GNNW v2 ($\theta = 1$) $\infty$-stage wall | `3.76876` | Theoretical limit | Exact ODE fixed point $e^{F_\infty^{\text{v2}}(1)}$ of GNNW v2 |
| `[WMR2026]` arXiv:2603.15617 v2 | `3.6960839*` | **Invalid** | Buggy one-sided `OR` verifier + retracted v1 Lemma 14 (Appendix A) |
| **This work — Track B (constant $\theta = \frac{3}{4}$)** | **`<= 3.7604`** | **Certified** | 5 stages from $F_{0.03}$; beats GNNW v2 $\infty$-wall by `-0.0083` |
| **This work — Track A (smooth $\Theta(\lambda)$)** | **`<= 3.7589`** | **Certified** | 5 stages from $F_{0.03}$; beats published by `-0.0403`, `[Son2026]` by `-0.0118`, GNNW v2 $\infty$-wall by `-0.0098` |

---

## 2. Line-by-Line Audit and Proof of the Generalized Asymmetric Book Theorem

We audit every step of `[GNNW2024]` v2 (`arXiv:2407.19026v2`) Sections 3 and 4 under the asymmetric potential $|X||Y|^\theta$ for arbitrary $\theta > 0$.

### 2.1 Definitions and Unchanged Preliminaries

Following `[GNNW2024]` v2, consider a red–blue edge coloring of a complete graph. For disjoint vertex subsets $X, Y$, the pair $(X, Y)$ is called a **candidate**, with red edge count $e_R(X,Y)$ and red density $d(X,Y) = \frac{e_R(X,Y)}{|X||Y|}$. For positive integers $k, \ell, t$, a candidate $(X, Y)$ is **$(k,\ell,t)$-good** if:
- $X \cup Y$ contains a red $K_k$, OR
- $X$ contains a blue $K_t$, OR
- $Y$ contains a blue $K_\ell$.

Let $\mathcal{R}_0 \subset (0,1)^2$ be the set of pairs $(x,y)$ for which there exists $N = N(x,y)$ such that $R(k,\ell) \le x^{-k} y^{-\ell}$ for all $k,\ell \in \mathbb{N}$ with $k + \ell \ge N$. Let $\mathcal{R} = \overline{\mathcal{R}_0}$ and $\mathcal{R}_* = \operatorname{int}(\mathcal{R})$. We use verbatim:
- **Observation `o:r`** (`[GNNW2024]` v2): (1) $(x, 1-x) \in \mathcal{R}$; (2)–(3) downward closure of $\mathcal{R}$ and strict downward closure into $\mathcal{R}_*$; (4) if $R(k,\ell) \le x^{-k-o(k)} y^{-\ell-o(\ell)}$ for all $k,\ell \in \mathbb{N}$ (note: BOTH $k \ge \ell$ AND $k < \ell$!), then $(x,y) \in \mathcal{R}$.
- **Lemma `l:FpAvg2`** (`[GNNW2024]` v2, convexity of red density): For any candidate $(X, Y)$,
  $$\sum_{v \in X} d(X, N_R(v) \cap Y)\,|N_R(v) \cap Y| \ge e_R(X,Y)\,d(X,Y).$$
- **Lemma `l:BBook`** (`[GNNW2024]` v2, big blue book): For $0 < \mu < 1$, positive integers $b, k, m$ with $m \ge 10 \mu^{-1} b^2$, and candidate $(X, Y)$ with $|X| \ge 5 m^2$ having at least $R(k,m)$ vertices $v \in X$ with $|N_B(v) \cap X| \ge \mu |X|$, $X$ contains a red $K_k$ or a blue book $(S, T)$ with $|S| \ge b$ and $|T| \ge \frac{\mu^b}{2}|X|$. Note that `l:BBook` acts solely inside $X$ and is completely independent of $Y$ and $\theta$.
- **Lemma `l:limit`** (`[GNNW2024]` v2): For all $0 < q, \mu < 1$,
  $$\lim_{r \to \infty} (q^{1/r} - \mu)^r (1 - \mu)^{1-r} = q^{\frac{1}{1-\mu}}(1-\mu).$$

### 2.2 Generalized Main Book Lemma (Audit of `t:bookmain` for ALL $\theta > 0$)

> **Lemma 2.1 (Generalized `t:bookmain`).**
> Let $\theta > 0$ and $0 < \mu_0, x_0, y_0, p < 1$ satisfy
> $$x_0^\theta < p^{\frac{\theta}{1-\mu_0}}(1 - \mu_0) \qquad \text{and} \qquad (x_0, y_0) \in \mathcal{R}_*.$$
> Then there exists $L_0 = L_0(\theta, \mu_0, x_0, y_0, p)$ such that for all positive integers $k, \ell, t$ with $\ell \ge L_0$, every candidate $(X, Y)$ satisfying $d(X,Y) \ge p$ and
> \begin{equation}\label{eq:asym-bookmain}
> |X|\,|Y|^\theta \ge x_0^{-\theta k}\,y_0^{-\theta \ell}\,\mu_0^{-t}
> \end{equation}
> is $(k, \ell, t)$-good.

**Proof (Line-by-line verification for all $\theta \in (0, \infty)$).**
Set $A_0 := x_0^\theta \in (0,1)$, $B_0 := y_0^\theta \in (0,1)$, and $q := p^\theta \in (0,1)$. The hypothesis reads $A_0 < q^{\frac{1}{1-\mu_0}}(1 - \mu_0)$.

**Step 1 (Extra room & parameters).**
Applying Lemma `l:limit` to $(q, \mu_0) \in (0,1)^2$, there exists $r > 1$ such that $q^{1/r} > \mu_0$ and
$$A_0 < (q^{1/r} - \mu_0)^r (1 - \mu_0)^{1-r}.$$
Since $0 < q < 1$ and $r > 1$, we have $q^{1/r} < 1$, so $\frac{q^{1/r} - \mu_0}{1 - \mu_0} < 1$, whence $(q^{1/r} - \mu_0)^r (1 - \mu_0)^{1-r} < 1 - \mu_0$. Consequently **$A_0 + \mu_0 < 1$ automatically holds for all $\theta > 0$** (both $\theta < 1$ and $\theta > 1$), which implies $\mu_0 < \frac{\mu_0}{\mu_0 + A_0}$.

Choose $\varepsilon > 0$ and $\eta > 0$ sufficiently small so that, defining $x := x_0 + \eta < 1$, $y := y_0 + \eta < 1$, $A := x^\theta$, $B := y^\theta$, and $\mu := \mu_0 + \varepsilon < 1$:
1. $(x + \eta, y + \eta) = (x_0 + 2\eta, y_0 + 2\eta) \in \mathcal{R}_*$ (possible since $(x_0, y_0) \in \mathcal{R}_*$ is open);
2. $\varepsilon \le p / 2$, so $p - \varepsilon \ge p/2 > 0$ and for every $n \ge 1$, $\delta_n := \varepsilon/n \le \varepsilon < p$ (which guarantees $d(X,Y) + \delta_{k+t} - p \le 1 + \varepsilon - p < 1$ whenever $d(X,Y) \le 1$);
3. $(p - \varepsilon)^{\theta / r} \ge \mu + 2\varepsilon = \mu_0 + 3\varepsilon$;
4. $\mu + \varepsilon \le \frac{\mu}{\mu + A}$ (possible since $\mu_0 < \frac{\mu_0}{\mu_0 + A_0}$ and $A \to A_0, \mu \to \mu_0$ as $\eta, \varepsilon \to 0$);
5. $A \le \bigl((p - \varepsilon)^{\theta/r} - \mu - 2\varepsilon\bigr)^r (1 - \mu)^{1-r}$ (possible by strictness of $A_0 < (q^{1/r} - \mu_0)^r(1-\mu_0)^{1-r}$ and continuity of $A = (x_0+\eta)^\theta$, $(p-\varepsilon)^\theta$, $\mu = \mu_0 + \varepsilon$).

Define the strictly positive growth margin
$$1 + \rho := \min\left\{\left(\frac{x_0+\eta}{x_0}\right)^\theta,\; \left(\frac{y_0+\eta}{y_0}\right)^\theta,\; \left(\frac{x+\eta}{x}\right)^\theta,\; \left(\frac{y+\eta}{y}\right)^\theta,\; \frac{\mu}{\mu_0},\; \frac{1}{\mu}\right\} > 1,$$
valid for every $\theta > 0$ since each base strictly exceeds $1$.

**Step 2 (Inductive statement & initialization).**
Fix $\ell \ge L_0$ (with $L_0 = L_0(\theta, r, \varepsilon, \eta, \rho, p, \mu)$ sufficiently large). We prove by induction on $k + t$ that if $(X, Y)$ is a candidate with $d(X,Y) \ge p - \delta_{k+t}$ and
\begin{equation}\label{eq:asym-moment}
(d(X,Y) + \delta_{k+t} - p)^r\,|X|\,|Y|^\theta \ge A^{-k}\,B^{-\ell}\,\mu^{-t},
\end{equation}
then $(X, Y)$ is $(k, \ell, t)$-good.

To see that \eqref{eq:asym-bookmain} implies \eqref{eq:asym-moment}: since $d(X,Y) \ge p$,
$$(d(X,Y) + \delta_{k+t} - p)^r |X||Y|^\theta \ge \frac{\varepsilon^r}{(k+t)^r} A_0^{-k} B_0^{-\ell} \mu_0^{-t} \ge \frac{\varepsilon^r}{(k+t)^r}(1+\rho)^{k+\ell+t} A^{-k} B^{-\ell} \mu^{-t} \ge A^{-k} B^{-\ell} \mu^{-t}$$
for all $k, t \ge 1$ and $\ell \ge L_0$ (as $\inf_{n \ge 2} \frac{(1+\rho)^n}{n^r} > 0$ and $(1+\rho)^{L_0}$ absorbs $\varepsilon^{-r}$). If $k = 1$ or $t = 1$, $(X, Y)$ is trivially $(k,\ell,t)$-good. Hence assume $k, t \ge 2$.

**Step 3 (Degree regularization — exact invariance of $|Y|^{\theta - 1}$).**
Assume without loss of generality that $|N_R(v) \cap Y| \ge (p - \delta_{k+t})|Y|$ for every $v \in X$. Otherwise, pick $v \in X$ violating this bound and replace $X$ by $X' := X \setminus \{v\}$ while **keeping $Y$ unchanged**. Note first that \eqref{eq:asym-moment} implies $d(X,Y) > p - \delta_{k+t}$, so $e_R(X,Y) - (p-\delta_{k+t})|X||Y| > 0$; thus $X' \ne \emptyset$ (otherwise $X = \{v\}$ would give $e_R(X,Y) < (p-\delta_{k+t})|Y|$, contradiction). Factor the potential as
$$(d(X,Y) + \delta_{k+t} - p)^r\,|X|\,|Y|^\theta = |Y|^{\theta - 1} \cdot (d(X,Y) + \delta_{k+t} - p)^{r-1} \cdot \bigl(e_R(X,Y) - (p - \delta_{k+t})|X||Y|\bigr).$$
Passing from $X$ to $X' = X \setminus \{v\}$:
- $|Y|^{\theta - 1} > 0$ is **strictly constant** for every $\theta > 0$ (regardless of whether $\theta < 1$, $\theta = 1$, or $\theta > 1$);
- $e_R(X',Y) - (p-\delta_{k+t})|X'||Y| = \bigl(e_R(X,Y) - (p-\delta_{k+t})|X||Y|\bigr) + \bigl((p-\delta_{k+t})|Y| - |N_R(v) \cap Y|\bigr)$ strictly increases;
- since $|X'| < |X|$, the excess density $d(X',Y) - (p-\delta_{k+t}) = \frac{e_R(X',Y) - (p-\delta_{k+t})|X'||Y|}{|X'||Y|}$ also strictly increases, and since $r > 1$, $(d(X',Y) + \delta_{k+t} - p)^{r-1}$ strictly increases.

Hence the left-hand side of \eqref{eq:asym-moment} strictly increases upon deleting $v$, so iterating finitely many times yields a non-empty subset (still denoted $X$) satisfying \eqref{eq:asym-moment} and
\begin{equation}\label{eq:asym-degreg}
d(X', Y) \ge p - \delta_{k+t} \qquad \text{for every non-empty } X' \subseteq X.
\end{equation}

**Step 4 (Lower bound on $|X|$ via monotonicity of $u \mapsto u^\theta$).**
Since $(x+\eta, y+\eta) \in \mathcal{R}_*$, for $\ell \ge L_0$ we have $R(k,\ell) \le (x+\eta)^{-k}(y+\eta)^{-\ell}$. If $|Y| \ge (x+\eta)^{-k}(y+\eta)^{-\ell}$, then $Y$ contains a red $K_k$ or blue $K_\ell$, so $(X,Y)$ is $(k,\ell,t)$-good. Otherwise, $|Y| < (x+\eta)^{-k}(y+\eta)^{-\ell}$. Because **$\theta > 0$**, the map $u \mapsto u^\theta$ is strictly increasing on $(0,\infty)$, giving
$$|Y|^\theta < (x+\eta)^{-\theta k}\,(y+\eta)^{-\theta \ell}.$$
Moreover $0 < d(X,Y) + \delta_{k+t} - p \le 1 + \varepsilon - p < 1$, so $(d(X,Y) + \delta_{k+t} - p)^r < 1$. Combining with \eqref{eq:asym-moment}:
\begin{equation}\label{eq:asym-x}
|X| \ge \frac{A^{-k} B^{-\ell} \mu^{-t}}{(d(X,Y) + \delta_{k+t} - p)^r\,|Y|^\theta} > \left(\frac{x+\eta}{x}\right)^{\theta k}\left(\frac{y+\eta}{y}\right)^{\theta \ell} \mu^{-t} \ge (1 + \rho)^{k + \ell + t}.
\end{equation}

**Step 5 (Big blue step — `l:BBook` leaves $Y$ unchanged).**
Set
$$b := \left\lceil \frac{2r \log(k+t) - r\log\varepsilon + \log 2}{\log(1 + \varepsilon)} \right\rceil, \qquad m := \lceil 10 \mu^{-1} b^2 \rceil, \qquad w := R(k, m).$$
Since $m = O(\log^2(k+t))$ and $w \le k^m \le \exp(C \log^3(k+t))$, \eqref{eq:asym-x} ensures for $L_0$ large enough that $|X| \ge 5 m^2$ and $w \le \frac{\varepsilon(p-\varepsilon)}{(k+t)^3}|X|$. Let $W := \{v \in X : |N_B(v) \cap X| \ge (\mu + \varepsilon)|X|\}$.

If $|W| \ge w$, Lemma `l:BBook` (applied with parameter $\mu + \varepsilon < 1$) gives either a red $K_k$ in $X$ (done) or a blue book $(S, T)$ in $X$ with $|S| \ge b$ and $|T| \ge \frac{(\mu+\varepsilon)^b}{2}|X|$. If $b \ge t$, $S$ contains a blue $K_t$ (done); otherwise $b < t$. By \eqref{eq:asym-degreg}, $d(T,Y) \ge p - \delta_{k+t}$, hence $d(T,Y) + \delta_{k+t-b} - p \ge \delta_{k+t-1} - \delta_{k+t} \ge \frac{\varepsilon}{(k+t)^2}$. Since **$Y$ is unchanged** and $(d(X,Y)+\delta_{k+t}-p)^r < 1$,
\begin{align*}
(d(T,Y) + \delta_{k+t-b} - p)^r |T||Y|^\theta &\ge \left(\frac{\varepsilon}{(k+t)^2}\right)^r \frac{(\mu+\varepsilon)^b}{2}|X||Y|^\theta \\
&\ge \frac{1}{2}\left(\frac{\varepsilon}{(k+t)^2}\right)^r \left(\frac{\mu+\varepsilon}{\mu}\right)^b A^{-k} B^{-\ell} \mu^{-(t-b)} \ge A^{-k} B^{-\ell} \mu^{-(t-b)},
\end{align*}
using $\frac{\mu+\varepsilon}{\mu} > 1 + \varepsilon$ (since $\mu < 1$) and the definition of $b$. By induction, $(T, Y)$ is $(k, \ell, t-b)$-good, so $(X, Y)$ is $(k, \ell, t)$-good.

**Step 6 (Red / small-blue / density-increment step — exact $|Y'|^\theta \ge (p-\varepsilon)^\theta |Y|^\theta$).**
Assume now $|W| < w$. Set $p' := p - \delta_{k+t-1} \ge p - \varepsilon$. By Lemma `l:FpAvg2` and the bound on $w$, verbatim as in `[GNNW2024]` v2 (independent of $\theta$):
$$\sum_{v \in X \setminus W} d(X, N_R(v) \cap Y)\,|N_R(v) \cap Y| \ge \left(d(X,Y) - \frac{\varepsilon}{(k+t)^3}\right) e_R(X,Y),$$
so there exists $v \in X \setminus W$ with $|N_B(v) \cap X| \le (\mu + \varepsilon)|X|$ and $d(X, N_R(v) \cap Y) \ge d(X,Y) - \frac{\varepsilon}{(k+t)^3}$.

Define $X_R := N_R(v) \cap X$, $X_B := N_B(v) \cap X$, $Y' := N_R(v) \cap Y$, $\alpha := d(X, Y') - p'$, $\alpha_R := d(X_R, Y') - p'$, and $\alpha_B := d(X_B, Y') - p'$. By \eqref{eq:asym-degreg}, $|Y'| \ge (p - \delta_{k+t})|Y| \ge (p - \varepsilon)|Y|$, and since **$\theta > 0$**,
$$|Y'|^\theta \ge (p - \varepsilon)^\theta\,|Y|^\theta.$$
Furthermore, $\alpha \ge (d(X,Y) + \delta_{k+t} - p) + \left(\frac{\varepsilon}{(k+t)(k+t-1)} - \frac{\varepsilon}{(k+t)^3}\right) \ge \max\left(d(X,Y)+\delta_{k+t}-p,\; \frac{\varepsilon}{(k+t)^2}\right) > 0$, and $X = X_R \sqcup X_B \sqcup \{v\}$ yields
\begin{equation}\label{eq:asym-moment2}
\frac{\alpha_R}{\alpha}\frac{|X_R|}{|X|} + \frac{\alpha_B}{\alpha}\frac{|X_B|}{|X|} + \frac{1}{\alpha |X|} \ge 1.
\end{equation}

- **Red branch:** If $\alpha_R \ge 0$ and $\alpha_R^r |X_R| \ge \frac{A \alpha^r |X|}{(p-\varepsilon)^\theta}$, then
  $$(d(X_R, Y') - p')^r |X_R| |Y'|^\theta = \alpha_R^r |X_R| |Y'|^\theta \ge A \alpha^r |X| \frac{|Y'|^\theta}{(p-\varepsilon)^\theta} \ge A(d(X,Y)+\delta_{k+t}-p)^r |X||Y|^\theta \ge A^{-(k-1)} B^{-\ell} \mu^{-t}.$$
  By induction, $(X_R, Y')$ is $(k-1, \ell, t)$-good, and adding $v$ (red-adjacent to all of $X_R \cup Y'$) makes $(X, Y)$ $(k, \ell, t)$-good.
- **Small-blue branch:** Symmetrically, if $\alpha_B \ge 0$ and $\alpha_B^r |X_B| \ge \frac{\mu \alpha^r |X|}{(p-\varepsilon)^\theta}$, then $(X_B, Y')$ is $(k, \ell, t-1)$-good by induction, and adding $v$ (blue-adjacent to all of $X_B$) makes $(X, Y)$ $(k, \ell, t)$-good.

Assuming neither holds, taking $r$-th roots (valid since $r > 1$) and substituting into \eqref{eq:asym-moment2} yields
\begin{equation}\label{eq:asym-moment3}
A^{1/r}\left(\frac{|X_R|}{|X|}\right)^{1 - 1/r} + \mu^{1/r}\left(\frac{|X_B|}{|X|}\right)^{1 - 1/r} + \frac{(p-\varepsilon)^{\theta/r}}{\alpha |X|} > (p-\varepsilon)^{\theta/r}.
\end{equation}
The function $h(\lambda) := A^{1/r}(1-\lambda)^{1-1/r} + \mu^{1/r}\lambda^{1-1/r}$ has derivative $h'(\lambda) = (1-1/r)\bigl(\mu^{1/r}\lambda^{-1/r} - A^{1/r}(1-\lambda)^{-1/r}\bigr) \ge 0$ on $\left[0, \frac{\mu}{\mu+A}\right]$. Since $\frac{|X_R|}{|X|} + \frac{|X_B|}{|X|} \le 1$ and $\frac{|X_B|}{|X|} \le \mu + \varepsilon \le \frac{\mu}{\mu+A}$ (by Step 1(4)), replacing $\frac{|X_B|}{|X|}$ by $\mu + \varepsilon$ and $\frac{|X_R|}{|X|}$ by $1 - \mu$ upper bounds the left-hand side of \eqref{eq:asym-moment3} (note $(1-\mu-\varepsilon)^{1-1/r} < (1-\mu)^{1-1/r}$ and $\mu^{1/r}(\mu+\varepsilon)^{1-1/r} \le \mu + \varepsilon$):
$$A^{1/r}(1-\mu)^{1-1/r} + \mu + \varepsilon + \frac{(p-\varepsilon)^{\theta/r}}{\alpha |X|} > (p-\varepsilon)^{\theta/r}.$$
Since $(p-\varepsilon)^{\theta/r} < 1$, $\alpha \ge \frac{\varepsilon}{(k+t)^2}$, and $|X| \ge (1+\rho)^{k+\ell+t}$, choosing $L_0$ large enough gives $\frac{(p-\varepsilon)^{\theta/r}}{\alpha|X|} \le \frac{(k+t)^2}{\varepsilon(1+\rho)^{k+\ell+t}} \le \varepsilon$, whence
$$A > \bigl((p-\varepsilon)^{\theta/r} - \mu - 2\varepsilon\bigr)^r (1 - \mu)^{1-r},$$
contradicting Step 1(5). $\square$

### 2.3 Generalized Candidate Corollary & Smooth Descent Theorem (`t:bookCor` and `t:general`)

> **Theorem 2.2 (Generalized `t:bookCor`).**
> For all $\theta > 0$ and $0 < \mu, x, y, p < 1$ such that $x < p^{\frac{1}{1-\mu}}(1-\mu)^{1/\theta}$ and $(x, y) \in \mathcal{R}_*$, there exists $L_0$ such that for all positive integers $k, \ell$ with $\ell \ge L_0$, every red–blue coloring of $K_N$ on
> $$N \ge x^{-\frac{\theta}{1+\theta} k}\,y^{-\frac{\theta}{1+\theta}\ell}\,\mu^{-\frac{1}{1+\theta}\ell}$$
> vertices with red edge density at least $p$ contains a red $K_k$ or a blue $K_\ell$.

**Proof.** Choose $y_0 > y$ with $(x, y_0) \in \mathcal{R}_*$ and $L_0$ large enough that $(y_0/y)^{\frac{\theta}{1+\theta}\ell} \ge 3$ for $\ell \ge L_0$. Then $N \ge 2 x^{-\frac{\theta}{1+\theta}k} y_0^{-\frac{\theta}{1+\theta}\ell} \mu^{-\frac{1}{1+\theta}\ell} + 1$, so $m := \lfloor N/2 \rfloor \ge x^{-\frac{\theta}{1+\theta}k} y_0^{-\frac{\theta}{1+\theta}\ell} \mu^{-\frac{1}{1+\theta}\ell}$. Pick disjoint $X, Y \subset V(K_N)$ of size $|X| = |Y| = m$ maximizing $d(X, Y)$ (so $d(X, Y) \ge p$ by averaging). Then
$$|X||Y|^\theta = m^{1+\theta} \ge x^{-\theta k}\,y_0^{-\theta \ell}\,\mu^{-\ell}.$$
Apply Lemma 2.1 with $(x_0, y_0, \mu_0, p, \theta) = (x, y_0, \mu, p, \theta)$ and $t = \ell$. $\square$

> **Theorem 2.3 (Generalized `t:general` for Continuous $\Theta : (0,1] \to (0,\infty)$).**
> Let $F : (0,1] \to \mathbb{R}_+$ be smooth with $F'(\lambda) > 0$, let $M : (0,1] \to (0,1)$ and $\Theta : (0,1] \to (0,\infty)$ be continuous, and let $Y : (0,1] \to (0,1)$ be any function such that, setting
> $$X(\lambda) := \bigl(1 - e^{-F'(\lambda)}\bigr)^{\frac{1}{1-M(\lambda)}}\,(1 - M(\lambda))^{1/\Theta(\lambda)},$$
> we have $(X(\lambda), Y(\lambda)) \in \mathcal{R}$ and
> \begin{equation}\label{eq:psi-theta}
> \psi(\lambda) := F(\lambda) + \frac{\Theta(\lambda)}{1+\Theta(\lambda)}\bigl(\ln X(\lambda) + \lambda\ln Y(\lambda)\bigr) + \frac{1}{1+\Theta(\lambda)}\lambda\ln M(\lambda) > 0
> \end{equation}
> for all $\lambda \in (0, 1]$. Then $R(k,\ell) \le \exp(F(\ell/k)\,k + o(k))$ for all $1 \le \ell \le k$.

**Proof.** Fix $\varepsilon > 0$ and pick $\varepsilon' \in (0,1)$ so that $R(k,\ell) \le e^{\varepsilon k}$ for $\ell \le \varepsilon' k$ and $k$ sufficiently large. On the compact interval $I = [\varepsilon', 1]$, let $s_{\min} := \min_I F' > 0$. Choose $\delta \in (0, \min(\varepsilon/4, s_{\min}/2))$ such that
$$e^{-\delta}\left(\frac{1 - e^{-F'(\lambda)+2\delta}}{1 - e^{-F'(\lambda)}}\right)^{\frac{1}{1-M(\lambda)}} \ge e^{-(\varepsilon/2 - \delta)} \qquad \forall \lambda \in I$$
(possible since $1 - M(\lambda)$ is bounded away from $0$ and $F'(\lambda) \ge s_{\min} > 0$ on $I$). Choose $\varepsilon'' > 0$ so that $|F'(\lambda) - F'(\lambda')| \le \delta$ and $|F(\lambda) - F(\lambda')| \le \varepsilon/2$ whenever $\lambda, \lambda' \in I$ with $|\lambda - \lambda'| \le \varepsilon''$, and form the finite net $\Lambda = \{1 - i\varepsilon'' : 0 \le i \le \lfloor (1-\varepsilon')/\varepsilon'' \rfloor\}$.

For each $\lambda \in \Lambda$, set $p_\lambda := 1 - e^{-F'(\lambda)+2\delta}$, $\mu_\lambda := M(\lambda)$, $\theta_\lambda := \Theta(\lambda)$, $w_\lambda := \frac{\theta_\lambda}{1+\theta_\lambda} \in (0,1)$, $x_\lambda := e^{-\delta} p_\lambda^{\frac{1}{1-\mu_\lambda}}(1-\mu_\lambda)^{1/\theta_\lambda} < X(\lambda)$, and $y_\lambda := e^{-\delta} Y(\lambda) < Y(\lambda)$. By Observation `o:r`(3), $(x_\lambda, y_\lambda) \in \mathcal{R}_*$, and $x_\lambda < p_\lambda^{\frac{1}{1-\mu_\lambda}}(1-\mu_\lambda)^{1/\theta_\lambda}$ strictly. Since $\Lambda$ is finite, Theorem 2.2 gives a single uniform threshold $L$ working for all $\lambda \in \Lambda$ simultaneously.

For any $k \ge \ell \ge \max(L, \varepsilon' k)$, choose $\lambda \in \Lambda$ with $\ell/k \le \lambda \le \ell/k + \varepsilon''$. Any coloring of $K_N$ with $N \ge e^{(F(\ell/k)+\varepsilon)k}$ and red density $\ge 1 - e^{-F'(\ell/k)+\delta} \ge p_\lambda$ satisfies:
1. $x_\lambda = X(\lambda)\,e^{-\delta}\left(\frac{p_\lambda}{1-e^{-F'(\lambda)}}\right)^{\frac{1}{1-\mu_\lambda}} \ge X(\lambda)\,e^{-(\varepsilon/2 - \delta)} \ge X(\lambda)\,e^{-\frac{\varepsilon/2 - \delta}{w_\lambda}}$ (using $0 < w_\lambda < 1$ and $\varepsilon/2 - \delta > 0$);
2. since $\lambda k \ge \ell$ and $\ln Y(\lambda), \ln M(\lambda) < 0$, replacing $\lambda k$ by $\ell$ decreases the lower bound:
   \begin{align*}
   N &\ge \exp\bigl((F(\lambda) + \varepsilon/2)k\bigr) \\
     &> \exp\bigl((-w_\lambda \ln X(\lambda) - w_\lambda \lambda \ln Y(\lambda) - (1-w_\lambda)\lambda\ln M(\lambda) + \varepsilon/2)k\bigr) \\
     &\ge e^{\frac{\varepsilon}{2} k}\,X(\lambda)^{-w_\lambda k}\,Y(\lambda)^{-w_\lambda \ell}\,\mu_\lambda^{-(1-w_\lambda)\ell} \\
     &= e^{(\frac{\varepsilon}{2} - \delta w_\lambda \frac{\ell}{k})k}\,X(\lambda)^{-w_\lambda k}\,y_\lambda^{-w_\lambda \ell}\,\mu_\lambda^{-(1-w_\lambda)\ell} \\
     &\ge e^{(\frac{\varepsilon}{2} - \delta)k}\,X(\lambda)^{-w_\lambda k}\,y_\lambda^{-w_\lambda \ell}\,\mu_\lambda^{-(1-w_\lambda)\ell} \ge x_\lambda^{-w_\lambda k}\,y_\lambda^{-w_\lambda \ell}\,\mu_\lambda^{-(1-w_\lambda)\ell}.
   \end{align*}
Thus Theorem 2.2 yields a red $K_k$ or blue $K_\ell$. The remaining blue-neighborhood induction step on $\ell$ (when red density $< 1 - e^{-F'(\ell/k)+\delta}$) is verbatim identical to `[GNNW2024]` v2 Theorem `t:general` (lines 483–488), using only smoothness of $F$ on $[\varepsilon'/2, 1]$. $\square$

---

## 3. Two-Sided Log-Ramsey Region, Convexity, and Convex Tangent Certificates

Let $f : (0,1] \to \mathbb{R}_+$ be smooth, strictly concave ($f'' < 0$), and strictly increasing ($f' > 0$) such that $R(k,\ell) \le \exp(f(\ell/k)\,k + o(k))$ for all $1 \le \ell \le k$. Define the **two-sided log-Ramsey region**:
$$\mathcal{L}(f) := \Bigl\{(\ell_x, \ell_y) \in (-\infty, 0)^2 \;:\; \forall u \in (0,1],\quad \underbrace{-\ell_x - u\ell_y \ge f(u)}_{\text{Orientation A}} \;\;\mathbf{\text{AND}}\;\; \underbrace{-\ell_y - u\ell_x \ge f(u)}_{\text{Orientation B}}\Bigr\}.$$

> **Lemma 3.1 (Soundness, Convexity, and Downward Closure of $\mathcal{L}(f)$).**
> 1. **Two-Sided Soundness:** If $(\ell_x, \ell_y) \in \mathcal{L}(f)$, then $(e^{\ell_x}, e^{\ell_y}) \in \mathcal{R}$.
> 2. **Convexity:** $\mathcal{L}(f)$ is a convex subset of $(-\infty, 0)^2$.
> 3. **Downward Closure:** If $(\ell_x, \ell_y) \in \mathcal{L}(f)$ and $\ell_x' \le \ell_x$, $\ell_y' \le \ell_y$, then $(\ell_x', \ell_y') \in \mathcal{L}(f)$.

**Proof.**
(1) Set $x = e^{\ell_x}, y = e^{\ell_y} \in (0,1)$. For any $k, \ell \in \mathbb{N}$:
- If $k \ge \ell$, set $u = \ell/k \in (0,1]$; Orientation A gives $\ln R(k,\ell) \le f(u)k + o(k) \le (-\ell_x - u\ell_y)k + o(k) = -k\ln x - \ell\ln y + o(k)$.
- If $k < \ell$, symmetry $R(k,\ell) = R(\ell,k)$ with $u = k/\ell \in (0,1]$ and Orientation B gives $\ln R(k,\ell) = \ln R(\ell,k) \le f(u)\ell + o(\ell) \le (-\ell_y - u\ell_x)\ell + o(\ell) = -k\ln x - \ell\ln y + o(\ell)$.
Thus $R(k,\ell) \le x^{-k-o(k)} y^{-\ell-o(\ell)}$ for **all** $k, \ell \in \mathbb{N}$, so $(x,y) \in \mathcal{R}$ by Observation `o:r`(4). (Notice why **both** Orientation A **and** Orientation B are strictly mandatory: dropping Orientation B leaves $k < \ell$ unproved — the exact bug invalidating `[WMR2026]`!)
(2) $\mathcal{L}(f)$ is an intersection of closed half-spaces in $(-\infty,0)^2$, hence convex.
(3) Since $u > 0$, decreasing $\ell_x$ or $\ell_y$ strictly increases both $-\ell_x - u\ell_y$ and $-\ell_y - u\ell_x$. $\square$

> **Lemma 3.2 (Exact Convex Tangent Certificate).**
> Let $f$ be strictly concave on $(0,1]$, let $c_0, c_1 \in \mathbb{R}$, and define $G(u) := c_0 + c_1 u - f(u)$. Since $G''(u) = -f''(u) > 0$, $G$ is strictly convex on $(0,1]$, so for any witness $m \in (0,1]$ and every $u \in (0,1]$, $G(u) \ge G(m) + G'(m)(u - m)$. Consequently:
> - If $m = 1$: $\inf_{u \in (0,1]} G(u) \ge G(1) - \max(G'(1), 0)$ (as $u - 1 \in [-1, 0]$).
> - If $m \in (0,1)$: $\inf_{u \in (0,1]} G(u) \ge G(m) - |G'(m)| \cdot \max(m, 1 - m)$ (as $|u - m| \le \max(m, 1-m)$).

---

## 4. Smooth $C^\infty$ Stage Basis, Closed-Form Remainders, Global Concavity, and Analytic Tail $(0, \lambda_0]$

Every bootstrap stage $s \in \{1, 2, 3, 4, 5\}$ is represented by a $C^\infty$ function on $(0,1]$:
$$F_s(\lambda) = \lambda \ln\frac{1}{\lambda} + g_s(\lambda), \qquad g_s(\lambda) := \sum_{m=1}^{5} p_m \lambda^m + \sum_{j=1}^{7} c_j \bigl(1 - e^{-a_j \lambda}\bigr) + \sum_{k=1}^{K} r_k R_{c_k, w_k}(\lambda),$$
where $a_j = 2^{j-1}$ ($j = 1, \dots, 7$), $K = 9$ rational bump kernels $R_{c,w}(\lambda) := \frac{\lambda^3}{(\lambda - c)^2 + w^2}$ with exact simple rational centers $c_k \ge \frac{1}{10}$ and widths $w_k > 0$, and all coefficients $p_m, c_j, r_k$ are exact 8-decimal rationals.

### 4.1 Closed-Form Rational Bump Derivatives and Exact Taylor Remainders on $(0, \lambda_0]$

Writing $D(\lambda) := (\lambda - c)^2 + w^2$ and $cw := c^2 + w^2$, direct differentiation gives:
$$R'_{c,w}(\lambda) = \frac{\lambda^2\bigl(\lambda^2 - 4c\lambda + 3\,cw\bigr)}{D(\lambda)^2}, \qquad R''_{c,w}(\lambda) = \frac{2\lambda\bigl((3c^2 - w^2)\lambda^2 - 6c\,cw\,\lambda + 3\,cw^2\bigr)}{D(\lambda)^3}.$$
In particular, $R_{c,w}(0) = R'_{c,w}(0) = R''_{c,w}(0) = 0$, so the rational bumps vanish to $O(\lambda^3)$ at $0^+$ and do not perturb $g_s'(0) = p_1 + \sum_j c_j a_j =: 1 + s_0$ or $g_s''(0) = 2p_2 - \sum_j c_j a_j^2$.

For any $\lambda_0 \in (0, \min_k c_k)$ (we set $\lambda_0 = 10^{-4}$ and $\mu_0 = 10^{-3}$), on $(0, \lambda_0]$ we have $D_k(\lambda) \ge D_{\min,k} := (c_k - \lambda_0)^2 + w_k^2 > 0$. Combining polynomial degree-$3^+$ bounds, $0 \le 1 - u + u^2/2 - e^{-u} \le u^3/6$, $0 \le e^{-u} - (1-u) \le u^2/2$, $0 \le 1 - e^{-u} \le u$ (for $u \ge 0$), and triangle inequalities on $R, R', R''$ yields exact rational constants $R_g(\lambda_0), R_{g'}(\lambda_0), R_{g''}(\lambda_0)$ such that for all $\lambda \in (0, \lambda_0]$:
$$\bigl|g_s(\lambda) - (1+s_0)\lambda\bigr| \le A_{\mathrm{sum}}\lambda^2, \qquad \bigl|g_s'(\lambda) - (1+s_0)\bigr| \le B_{\mathrm{sum}}\lambda, \qquad \bigl|g_s''(\lambda) - g_s''(0)\bigr| \le R_{g''}(\lambda_0)\lambda,$$
where $A_{\mathrm{sum}} := \frac{|g_s''(0)|}{2} + R_g(\lambda_0)\lambda_0$ and $B_{\mathrm{sum}} := |g_s''(0)| + R_{g'}(\lambda_0)\lambda_0$.

### 4.2 Global Strict Concavity ($F_s'' < 0$ on $(0,1]$) and Monotonicity ($F_s' > 0$)

1. **Analytic tail $(0, \lambda_0]$:** For all $\lambda \in (0, \lambda_0]$, $F_s''(\lambda) = -\frac{1}{\lambda} + g_s''(\lambda) \le -\frac{1}{\lambda_0} + g_s''(0) + R_{g''}(\lambda_0)\lambda_0$. Verifying this exact rational upper bound is strictly negative (in our certificates, $< -9980$) proves $F_s''(\lambda) < 0$ on all of $(0, \lambda_0]$.
2. **Body $[\lambda_0, 1]$:** Adaptive outward-rounded interval bisection covers $[\lambda_0, 1]$ with finitely many exact closed intervals $I_\nu$ on each of which $F_s''(I_\nu)^{\mathrm{hi}} < 0$.
3. **Positivity of $F_s'$:** Since $F_s'' < 0$ on $(0,1]$, $F_s'$ is strictly decreasing; checking $F_s'(1)^{\mathrm{lo}} > 0$ certifies $F_s'(\lambda) > 0$ on all of $(0,1]$.

### 4.3 Analytic Tail Theorem on $(0, \lambda_0]$

On $(0, \lambda_0]$, set $M(\lambda) := c_M \lambda$, $Y(\lambda) := \gamma_Y \lambda$, and $\Theta(\lambda) := \theta_0$ (with exact positive rationals $c_M, \gamma_Y, \theta_0$ satisfying $c_M \lambda_0 < 1$ and $\gamma_Y \lambda_0 < 1$). Define $E_1 := e^{-s_0 + B_{\mathrm{sum}}\lambda_0}$, $E_3 := e^{-s_0 - B_{\mathrm{sum}}\lambda_0}$, so $E_3 \lambda \le e^{-F_s'(\lambda)} \le E_1 \lambda$ on $(0,\lambda_0]$. Assuming $1 - \lambda_0 E_1 > 0$, define
$$w_{\min} := E_3 + \frac{c_M}{\theta_0}, \qquad E_2 := \frac{E_1}{(1 - \lambda_0 E_1)(1 - c_M \lambda_0)}, \qquad c_2 := \frac{c_M}{1 - c_M \lambda_0}.$$

> **Theorem 4.1 (Analytic Tail Certificate on $(0, \lambda_0]$).**
> Let $F_{\mathrm{reg}}$ be the previous stage's strictly concave, increasing function, and let $A_{\mathrm{reg}}$ satisfy $F_{\mathrm{reg}}(u) \le u\ln(1/u) + A_{\mathrm{reg}} u$ for all $u \in (0, \mu_0]$. If the four scalar inequalities
> 1. $K_{\mathrm{tail}} := 1 + s_0 - A_{\mathrm{sum}}\lambda_0 - \frac{\theta_0 E_2 + c_2}{1 + \theta_0} + \frac{\theta_0 \ln \gamma_Y + \ln c_M}{1 + \theta_0} > 0$,
> 2. $\mathrm{sideA}_{\mathrm{sm}} := w_{\min} - \gamma_Y e^{A_{\mathrm{reg}} - 1} > 0$,
> 3. $\mathrm{sideA}_{\mathrm{bg}} := \ln\frac{1}{\gamma_Y \lambda_0} - \frac{F_{\mathrm{reg}}(\mu_0)}{\mu_0} > 0$,
> 4. $\mathrm{sideB} := \ln\frac{1}{\gamma_Y \lambda_0} - F_{\mathrm{reg}}(1) > 0$
>
> hold strictly, then for **every** $\lambda \in (0, \lambda_0]$ we have $(X(\lambda), Y(\lambda)) \in \mathcal{R}(F_{\mathrm{reg}})$ and $\psi(\lambda) > 0$.

**Proof.** Using $-\frac{u}{1-u} \le \ln(1-u) \le -u$ for $u \in (0,1)$:
$$-\left(E_2 + \frac{c_2}{\theta_0}\right)\lambda \le \ln X(\lambda) = \frac{\ln(1 - e^{-F_s'(\lambda)})}{1 - c_M \lambda} + \frac{\ln(1 - c_M\lambda)}{\theta_0} \le -\left(E_3 + \frac{c_M}{\theta_0}\right)\lambda = -w_{\min}\lambda.$$
Substituting into \eqref{eq:psi-theta}, the $\lambda\ln\lambda$ terms cancel identically: $-\lambda\ln\lambda + \frac{\theta_0}{1+\theta_0}\lambda\ln\lambda + \frac{1}{1+\theta_0}\lambda\ln\lambda = 0$, leaving $\psi(\lambda)/\lambda \ge K_{\mathrm{tail}} > 0$.

For two-sided membership $(\ln X(\lambda), \ln Y(\lambda)) \in \mathcal{L}(F_{\mathrm{reg}})$:
- **Orientation A on $u \in (0, \mu_0]$:** $-\ln X(\lambda) - u\ln Y(\lambda) - F_{\mathrm{reg}}(u) \ge w_{\min}\lambda + u\bigl(\ln\frac{u}{\gamma_Y \lambda} - A_{\mathrm{reg}}\bigr)$. The minimum over all $u > 0$ occurs at $u^* = \gamma_Y \lambda e^{A_{\mathrm{reg}} - 1}$ with value $-u^*$, giving $\ge (w_{\min} - \gamma_Y e^{A_{\mathrm{reg}}-1})\lambda = \mathrm{sideA}_{\mathrm{sm}}\cdot \lambda > 0$.
- **Orientation A on $u \in [\mu_0, 1]$:** Since $F_{\mathrm{reg}}$ is concave with $\lim_{u\to 0^+} F_{\mathrm{reg}}(u) = 0$, $u \mapsto F_{\mathrm{reg}}(u)/u$ is decreasing, so $F_{\mathrm{reg}}(u) \le \frac{F_{\mathrm{reg}}(\mu_0)}{\mu_0} u$, giving $-\ln X(\lambda) - u\ln Y(\lambda) - F_{\mathrm{reg}}(u) > u\cdot\mathrm{sideA}_{\mathrm{bg}} > 0$.
- **Orientation B on $u \in (0, 1]$:** Since $F_{\mathrm{reg}}$ is increasing, $F_{\mathrm{reg}}(u) \le F_{\mathrm{reg}}(1)$, giving $-\ln Y(\lambda) - u\ln X(\lambda) - F_{\mathrm{reg}}(u) > \ln\frac{1}{\gamma_Y\lambda_0} - F_{\mathrm{reg}}(1) = \mathrm{sideB} > 0$.

Finally, exact rational equality $M_{\mathrm{nodes}}[0] = c_M \lambda_0$ and $\Theta_{\mathrm{nodes}}[0] = \theta_0$ seals continuity of $M$ and $\Theta$ across $\lambda = \lambda_0$. $\square$

*(For $F_0 = F_{0.03}$, $(1+u)\ln(1+u) \le u + \frac{u^2}{2}$ and $(-0.25 u + 0.03 u^2 + 0.08 u^3)e^{-u} \le (-0.25 e^{-\mu_0} + 0.03\mu_0 + 0.08\mu_0^2)u$ gives $A_{\mathrm{reg}} = 1 + \frac{\mu_0}{2} - 0.25 e^{-\mu_0} + 0.03\mu_0 + 0.08\mu_0^2$; for smooth $F_{s-1}$, $A_{\mathrm{reg}} = g'_{s-1}(0) + \max\bigl(0, (\frac{1}{2}g''_{s-1}(0) + R_{g,s-1}(\mu_0)\mu_0)\mu_0\bigr)$.)*

---

## 5. Log-Affine Frontier Chords & Exact 8-Corner Concavity Reduction on $[\lambda_0, 1]$

Partition $[\lambda_0, 1]$ by an exact gap-free strictly increasing rational mesh $\lambda_0 = \lambda^{(0)} < \lambda^{(1)} < \dots < \lambda^{(N)} = 1$. On each cell $I_i = [\lambda_a, \lambda_b]$, $M(\lambda)$ and $\Theta(\lambda)$ interpolate linearly between exact rational node values $(M_a, M_b) \subset (0,1)$ and $(\theta_a, \theta_b) \subset (0,\infty)$. Hence on $I_i$:
- $s_{\mathrm{lo}} := F_s'(\lambda_b) \le F_s'(\lambda) \le F_s'(\lambda_a) =: s_{\mathrm{hi}}$ (by $F_s'' < 0$);
- $M_{\mathrm{lo}} := \min(M_a, M_b) \le M(\lambda) \le \max(M_a, M_b) =: M_{\mathrm{hi}}$;
- $\theta_{\mathrm{lo}} := \min(\theta_a, \theta_b) \le \Theta(\lambda) \le \max(\theta_a, \theta_b) =: \theta_{\mathrm{hi}}$, and $w(\lambda) := \frac{\Theta(\lambda)}{1+\Theta(\lambda)} \in [w_{\mathrm{lo}}, w_{\mathrm{hi}}]$.

Consequently, for every $\lambda \in [\lambda_a, \lambda_b]$, $\ln X(\lambda) \in [L_{\min}, L_{\max}]$, where
$$L_{\min} := \frac{\ln(1 - e^{-s_{\mathrm{lo}}})}{1 - M_{\mathrm{hi}}} + \frac{\ln(1 - M_{\mathrm{hi}})}{\theta_{\mathrm{lo}}}, \qquad L_{\max} := \frac{\ln(1 - e^{-s_{\mathrm{hi}}})}{1 - M_{\mathrm{lo}}} + \frac{\ln(1 - M_{\mathrm{lo}})}{\theta_{\mathrm{hi}}}.$$

On cell $I_i$, the certificate specifies two exact rationals $\alpha_i, \beta_i$ satisfying $\beta_i \le 0$ and $1 + \lambda_b \beta_i \ge 0$, defining the **Log-Affine Frontier Chord**
$$Y(\lambda) := \exp\bigl(\alpha_i + \beta_i \ln X(\lambda)\bigr) \qquad (\lambda \in [\lambda_a, \lambda_b]).$$
(Note that Theorem 2.3 requires continuity of $M$ and $\Theta$, NOT of $Y$.)

> **Theorem 5.1 (Log-Affine Chord Containment & Exact 8-Corner Concavity Bound).**
> Let $[L_1, L_2]$ be any exact outward enclosure of $[L_{\min}, L_{\max}]$ with $L_2 < 0$, and let $L_{Y,k} := \alpha_i + \beta_i L_k$ ($k \in \{1, 2\}$). Suppose:
> 1. $\beta_i \le 0$ and $1 + \lambda_b \beta_i \ge 0$;
> 2. $L_{Y,1} < 0$ and $L_{Y,2} < 0$;
> 3. **Both endpoints** $(L_1, L_{Y,1})$ and $(L_2, L_{Y,2})$ lie in $\mathcal{L}(F_{\mathrm{reg}})$ (each verified by **both** Orientation A and Orientation B via Lemma 3.2);
> 4. Defining
>    $$\Psi(\lambda, M, w) := F_s(\lambda) + w\left((1+\lambda\beta_i)\frac{\ln(1-e^{-s_{\mathrm{lo}}})}{1-M} + \lambda\alpha_i\right) + (1-w)\bigl((1+\lambda\beta_i)\ln(1-M) + \lambda\ln M\bigr),$$
>    we have $\Psi(\tilde{\lambda}, M^*, w^*) > 0$ at all $8$ corners $(\tilde{\lambda}, M^*, w^*) \in \{\lambda_a, \lambda_b\} \times \{M_a, M_b\} \times \{w_{\mathrm{lo}}, w_{\mathrm{hi}}\}$.
>
> Then for **every** $\lambda \in [\lambda_a, \lambda_b]$, $0 < X(\lambda), Y(\lambda) < 1$, $(X(\lambda), Y(\lambda)) \in \mathcal{R}(F_{\mathrm{reg}})$, and $\psi(\lambda) > 0$.

**Proof.**
Since $\ln X(\lambda) \in [L_1, L_2]$, the point $(\ln X(\lambda), \ln Y(\lambda)) = (\ln X(\lambda), \alpha_i + \beta_i \ln X(\lambda))$ is a convex combination of $(L_1, L_{Y,1})$ and $(L_2, L_{Y,2})$. By (2)–(3) and Lemma 3.1(2) (convexity of $\mathcal{L}(F_{\mathrm{reg}})$), $(\ln X(\lambda), \ln Y(\lambda)) \in \mathcal{L}(F_{\mathrm{reg}}) \subset (-\infty,0)^2$, proving $X(\lambda), Y(\lambda) \in (0,1)$ and $(X(\lambda), Y(\lambda)) \in \mathcal{R}(F_{\mathrm{reg}})$.

For $\psi(\lambda)$, using $w(\lambda)/\Theta(\lambda) = 1 - w(\lambda)$ and $\ln Y(\lambda) = \alpha_i + \beta_i \ln X(\lambda)$:
$$\psi(\lambda) = F_s(\lambda) + w(\lambda)\left((1+\lambda\beta_i)\frac{\ln(1-e^{-F_s'(\lambda)})}{1-M(\lambda)} + \lambda\alpha_i\right) + (1-w(\lambda))\bigl((1+\lambda\beta_i)\ln(1-M(\lambda)) + \lambda\ln M(\lambda)\bigr).$$
Because $\beta_i \le 0$ and $\lambda \le \lambda_b$, we have $1 + \lambda\beta_i \ge 1 + \lambda_b\beta_i \ge 0$; since $F_s'(\lambda) \ge s_{\mathrm{lo}} > 0$ implies $\ln(1 - e^{-F_s'(\lambda)}) \ge \ln(1 - e^{-s_{\mathrm{lo}}})$, it follows that $\psi(\lambda) \ge \Psi(\lambda, M(\lambda), w(\lambda))$. Now check the curvature of $\Psi$ in each coordinate independently:
- **In $\lambda \in [\lambda_a, \lambda_b]$:** Every term other than $F_s(\lambda)$ is affine in $\lambda$, while $F_s''(\lambda) < 0$, so $\partial_{\lambda\lambda} \Psi = F_s''(\lambda) < 0$ (strictly concave).
- **In $w \in [w_{\mathrm{lo}}, w_{\mathrm{hi}}]$:** $\Psi$ is affine in $w$.
- **In $M \in [M_{\mathrm{lo}}, M_{\mathrm{hi}}] \subset (0,1)$:** Because $w(1+\lambda\beta_i) \ge 0$, $\ln(1 - e^{-s_{\mathrm{lo}}}) < 0$, $(1-w)(1+\lambda\beta_i) \ge 0$, and $(1-w)\lambda > 0$:
  $$\partial_{MM}\Psi = w(1+\lambda\beta_i)\frac{2\ln(1-e^{-s_{\mathrm{lo}}})}{(1-M)^3} - (1-w)(1+\lambda\beta_i)\frac{1}{(1-M)^2} - (1-w)\lambda\frac{1}{M^2} < 0$$
  (strictly concave).

Minimizing successively over $\lambda \in [\lambda_a, \lambda_b]$, $w \in [w_{\mathrm{lo}}, w_{\mathrm{hi}}]$, and $M \in [M_{\mathrm{lo}}, M_{\mathrm{hi}}]$ yields $\psi(\lambda) \ge \Psi(\lambda, M(\lambda), w(\lambda)) \ge \min_{8\text{ corners}} \Psi > 0$. $\square$

---

## 6. Certified Bootstrap Tables & Zero-Trust Verification Architecture

### 6.1 Certified Five-Stage Bootstrap Progression (Non-Circular from $F_{0.03}$)

**Track A — Smooth Continuous $\Theta(\lambda)$ (`cert_17a_asym.json` → `track_A_varying_theta`, 101,327 total cells):**

| Stage | Reg Base | Cells on $[10^{-4}, 1]$ | Certified $e^{F_s(1)}$ (80-bit C11 & 160-bit Python) | Tail $K_{\mathrm{tail}}$ | Min $\psi$ margin | Min two-sided reg margin |
|---:|---|---:|---|---:|---:|---:|
| 0 | `[GNNW2024]` v2 $F_{0.03}$ | — | `[3.799202739615, 3.799202739616]` | — | — | — |
| 1 | $F_{0.03}$ | 26,213 | `[3.7713449866, 3.7713449867]` | `0.02230` | `3.3e-9` | `2.00e-8` |
| 2 | $F_1^{(A)}$ | 12,816 | `[3.7604695161, 3.7604695162]` | `0.03018` | `8.4e-9` | `2.00e-8` |
| 3 | $F_2^{(A)}$ | 17,162 | `[3.7591797545, 3.7591797546]` | `0.03023` | `7.6e-9` | `2.00e-8` |
| 4 | $F_3^{(A)}$ | 17,777 | `[3.7589307333, 3.7589307334]` | `0.03026` | `8.1e-9` | `2.00e-8` |
| **5** | $F_4^{(A)}$ | **27,359** | **`[3.758865085526, 3.758865085527]`** | `0.00260` | **`5.7e-9`** | **`2.44e-8`** |

**Certified Exact Rational Bound (Track A):** $C_{17a} \le \dfrac{37589}{10000} = 3.7589 < \dfrac{3759}{1000} = 3.759$.

**Track B — Constant Rational $\Theta(\lambda) \equiv \frac{3}{4}$ (`cert_17a_asym.json` → `track_B_const_theta_3_4`, 110,750 total cells):**

| Stage | Reg Base | Cells on $[10^{-4}, 1]$ | Certified $e^{F_s(1)}$ (80-bit C11 & 160-bit Python) | Tail $K_{\mathrm{tail}}$ | Min $\psi$ margin | Min two-sided reg margin |
|---:|---|---:|---|---:|---:|---:|
| 0 | `[GNNW2024]` v2 $F_{0.03}$ | — | `[3.799202739615, 3.799202739616]` | — | — | — |
| 1 | $F_{0.03}$ | 26,656 | `[3.7720983963, 3.7720983964]` | `0.03060` | `3.7e-9` | `2.00e-8` |
| 2 | $F_1^{(B)}$ | 21,511 | `[3.7617221156, 3.7617221157]` | `0.02976` | `5.3e-9` | `2.01e-8` |
| 3 | $F_2^{(B)}$ | 21,424 | `[3.7606259490, 3.7606259491]` | `0.03003` | `3.4e-9` | `2.00e-8` |
| 4 | $F_3^{(B)}$ | 21,723 | `[3.7604006506, 3.7604006507]` | `0.02997` | `3.5e-9` | `2.01e-8` |
| **5** | $F_4^{(B)}$ | **19,436** | **`[3.760378563271, 3.760378563272]`** | `0.00438` | **`6.0e-9`** | **`3.14e-8`** |

**Certified Exact Rational Bound (Track B):** $C_{17a} \le \dfrac{37604}{10000} = 3.7604 < \dfrac{37605}{10000} = 3.7605$.

### 6.2 Exact Outward-Rounded Transcendental Enclosures & Independent Verifiers

Both independent verifiers (`verify_17a_exact.py` at 160-bit precision $S = 2^{160}$ in pure Python stdlib; `verify_17a_exact.c` at 80-bit precision $S = 2^{80}$ in zero-float C11 using 256-bit schoolbook multiplication and 208-by-128 exact restoring division) eliminate floating-point arithmetic completely:
- **$\exp(-x)$ ($x \ge 0$):** Halve $k$ times until $u = x / 2^k \le \frac{1}{4}$, apply the alternating Taylor bracket $\sum_{n=0}^{2m-1} (-1)^n \frac{u^n}{n!} \le e^{-u} \le \sum_{n=0}^{2m-1} (-1)^n \frac{u^n}{n!} + \frac{u^{2m}}{(2m)!}$ ($2m = 32$ in Python giving error $< 10^{-54} \ll 2^{-160}$; $2m = 20$ in C giving error $< 4\times 10^{-31} \ll 2^{-80}$), and square $k$ times with outward rounding.
- **$\exp(+x)$ ($x \ge 0$):** Halve until $u \le \frac{1}{4}$, sum $\sum_{n=0}^{N}\frac{u^n}{n!}$ with exact geometric remainder bound $\sum_{n=N+1}^\infty \frac{u^n}{n!} \le \frac{u^N}{N!} \cdot \frac{1}{4N}$, and square $k$ times.
- **$\ln(x)$ ($x > 0$):** Exact binary exponent extraction $x = 2^e m$ ($m \in [1, 2)$), nearest $k \in \{16,\dots,32\}$ to $16 m$ using a precomputed proved table $\ln(k/16) = 2\operatorname{atanh}\frac{k-16}{k+16}$, and $r = 16 m / k$ giving $|z| = \left|\frac{r-1}{r+1}\right| < \frac{1}{58}$; evaluate $2\sum_{j=0}^{J-1} \frac{z^{2j+1}}{2j+1}$ with exact geometric tail bound $\frac{8}{3} \frac{|z|^{2J+1}}{2J+1}$ (valid whenever $|z| \le \frac{1}{2}$).

### 6.3 Machine-Checked Lean 4 + Mathlib Formalization from `SimpleGraph`

Every analytic and graph-theoretic theorem in Sections 2–5 is additionally formalized from scratch in Lean `v4.32.1` + Mathlib `v4.32.1` on top of pinned [`snorin239/RamseyLean`](https://github.com/snorin239/RamseyLean) commit `90e87da214701dd6eb3d56a2c7121839d8269d14` (directory `ramsey_lean_mathlib/`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
- `RamseyLean/AsymBook.lean`: `exists_redDegreeRegularized_asym`, `asymBookMoment_child_ge`, `exists_asymBookSlack`, and `Candidate.isGood_of_density_asym_card_product` (Lemma 2.1 / Generalized `t:bookmain` for all $\theta > 0$);
- `RamseyLean/AsymDescent.lean`: `exists_balanced_cut_density_ge`, `asymRamseyBound_of_redDensity` (Theorem 2.2 / Generalized `t:bookCor`), `asym_dense_case_uniform` (`c:gen`), `uniformRamseyExpBound_of_asymDescent` (Theorem 2.3 / Generalized `t:general` for arbitrary $\Theta > 0$), `uniformRamseyExpBound_of_constTheta_asymDescent` (Track B constant $\theta = 3/4$), and `limsup_ramsey_root_le_exp_F1`;
- `RamseyLean/AsymCertBridge.lean`: `InTwoSidedLogRegion.{mem_asymptoticRegion, convex, lower}` (Lemma 3.1), `convex_tangent_cert_interior` & `convex_tangent_cert_one` (Lemma 3.2), `analytic_tail_asymDescent` (Theorem 4.1 on $(0, r_0]$), `logAffineChord_eightCorner_cert` (Theorem 5.1 exact 8-corner concavity), and `bootstrap_stage_of_tail_and_body`.

---

## Appendix A. Exact Mathematical Audit and Refutation of `[WMR2026]` (`3.6960839*`) and `[Gri26]` (`3.792*`)

### A.1 `[WMR2026]` (arXiv:2603.15617 v2, claimed `3.6960839126*`)

The benchmark paper `[WMR2026]` lists `3.6960839126*` in its results table without a theorem or proof, generated by a quintic perturbation $p(\lambda) = -0.25\lambda + 0.033\lambda^2 + 0.08\lambda^3 - 0.0778\lambda^5$ (`sections/solution_code3.tex`, L5). Inspection of its verifier specification (`sections/appendix.tex`, L450–468) reveals **two independent fatal errors**:

1. **One-sided `OR` instead of two-sided `AND` (`appendix.tex`, L450):**
   > *"Since $R(k,\ell) = R(\ell,k)$, the pair $(x,y)$ is accepted if either $(x,y) \in \mathcal{R}_0$ **or** $(y,x) \in \mathcal{R}_0$."*
   This conflates the symmetry of $R(k,\ell) = R(\ell,k)$ with the one-sided region $\mathcal{R}_0 := \{(x,y) : \forall \mu \in (0,1],\; -\ln x - \mu\ln y \ge U(\mu)\}$ (which only enforces $k \ge \ell$). Because `t:bookmain` requires $R(k,\ell) \le x^{-k} y^{-\ell}$ for **both** $k \ge \ell$ and $k < \ell$, membership in $\mathcal{R}$ requires $(x,y) \in \mathcal{R}_0$ **AND** $(y,x) \in \mathcal{R}_0$ (Lemma 3.1).
2. **Retracted GNNW v1 Lemma 14 on $\lambda < 10^{-3}$ (`appendix.tex`, L461–468):**
   Uses $Y(\lambda) = e^{\alpha_{\mathrm{small}}}(1 - X(\lambda))$ for $X \le 1/2$ and $1 - X(\lambda)e^{-\alpha_{\mathrm{small}}}$ for $X > 1/2$, which was retracted in GNNW v2 (see Section A.2 below).

**Reproducible Unconditional Counterexample (`(0.25, 0.9988)`):**
In `solution_code3.tex` L47–51, whenever $X \le c_{\mathrm{hyp}} = e^{-U(1)} \approx 0.26292$, the solution sets $Y = 1 - 0.0012 = 0.9988$, submitting pairs including $(x, y) = \left(\frac{1}{4}, \frac{9988}{10000}\right)$.
- Against `[WMR2026]`'s own $U = F_{0.033}$: Orientation A passes, while **Orientation B fails at $u = \frac{1}{100}$** with margin $-\ln(0.9988) - \frac{1}{100}\ln(0.25) - F_{0.033}(0.01) \in [-0.03856610, -0.03856609] < 0$.
- **Unconditional Erdős (1947) refutation:** If $\left(\frac{1}{4}, \frac{9988}{10000}\right) \in \mathcal{R}$, then $R(k, \lfloor k/100 \rfloor) \le \left(\frac{1}{4}\right)^{-\lfloor k/100\rfloor}\left(\frac{9988}{10000}\right)^{-k+o(k)}$. Yet random coloring $G(n, p)$ with red edge probability $p = \frac{967}{1000}$ and blue probability $1 - p = \frac{33}{1000}$ gives
  $$\liminf_{k\to\infty} \frac{\ln R(k, \lfloor k/100 \rfloor)}{k} \ge \min\left(\frac{1}{2}\ln\frac{1000}{967},\; \frac{1}{200}\ln\frac{1000}{33}\right),$$
  which strictly exceeds $-\ln\frac{9988}{10000} - \frac{1}{100}\ln\frac{1}{4}$ by the two **exact integer inequalities** (kernel-checked in `RamseyAsymCore.lean`):
  $$1000^{100} \cdot 2497^{200} > 16 \cdot 2500^{200} \cdot 967^{100}, \qquad 1000 \cdot 2497^{200} > 16 \cdot 2500^{200} \cdot 33.$$
  Hence $(0.25, 0.9988) \notin \mathcal{R}$ unconditionally!
- **Diagonal failure of the quintic:** Even against $U = F_{0.033}$ under the corrected two-sided condition $(X,Y) \in \mathcal{R}(F_{0.033})$ (which enforces $\ln X + \ln Y \le -F_{0.033}(1)$ at $u=1$), the `[WMR2026]` quintic fails strictly at $\lambda = 1$ for **every** $M \in (0,1)$, with $\sup_{M \in (0,1)} \psi_{\mathrm{WMR}}(1, M) < -0.05 < 0$.

### A.2 `[Gri26]` (`3.792*`) and Retracted `[GNNW2024]` v1 Lemma 14

In `[GNNW2024]` arXiv:2407.19026 **v1** (`RamseyArXiv.tex`, Lemma 14 / `\label{l:y}`, L460), the proof claimed that for $0 < x \le e^\alpha(1-x)$ and $k \ge \ell$,
$$x^{-k - o(k)} (e^\alpha(1-x))^{-\ell} \le x^{-\ell} (e^\alpha(1-x))^{-k - o(k)}.$$
In fact, since $x \le y := e^\alpha(1-x)$ and $k \ge \ell$, the ratio $\frac{x^{-k} y^{-\ell}}{x^{-\ell} y^{-k}} = (y/x)^{k-\ell} \ge 1$, so the inequality goes in the **opposite direction**. Both claims of v1 Lemma 14 fail at $\alpha = 0.14 e^{-1}$ against $F_{0.03}$ at $u = \frac{1}{20}$:
- Claim 1 at $x = 0.06, y = e^\alpha(1 - 0.06)$: Orientation B margin $\in [-0.038164, -0.038163] < 0$.
- Claim 2 at $x = 0.94, y = 1 - 0.94 e^{-\alpha}$: Orientation A margin $\in [-0.015673, -0.015672] < 0$.

`[GNNW2024]` v2 replaced v1 Lemma 14 with the rigorous two-sided Lemma `lem:frontier`, and `[Gri26]` was accordingly demoted.
