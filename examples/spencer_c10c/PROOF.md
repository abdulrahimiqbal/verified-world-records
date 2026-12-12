# Breaking Spencer's Discrepancy Constant Below $2.90$ for All $n$ and Below $2.83$ Asymptotically

## 1. Main Results

For $n \ge 1$ and any real matrix $A \in [-1, 1]^{n \times n}$, define the combinatorial discrepancy
$$
\operatorname{disc}(A) := \min_{x \in \{-1, +1\}^n} \|Ax\|_\infty,
\qquad
D_n := \sup_{A \in [-1, 1]^{n \times n}} \frac{\operatorname{disc}(A)}{\sqrt{n}},
\qquad
C_{10c} := \sup_{n \ge 1} D_n.
$$
In the `teorth/optimizationproblems` catalog (Problem `10c`, Spencer's "Six Standard Deviations Suffice" constant), the prior best known upper bounds are:
- **Published all-$n$ record** (Reis–Song, Sept 2026, `arXiv:2609.34471`): $C_{10c} \le 3.999112$ (derived from $\operatorname{disc}(A) \le \sqrt{3\operatorname{arsinh}(10)}\sqrt{n} + 4$ combined with the trivial bound $\sqrt{n}$ for $n \le 15$, peaking at $n = 16$).
- **Unpublished claim** (Belshaw / Schmidt, cited in `10c.md`): $C_{10c} \le 3.65^*$.
- **Asymptotic record** (Reis–Song, Sept 2026): $\limsup_{n \to \infty} D_n \le \sqrt{3\operatorname{arsinh}(10)} = 2.99911134\ldots$ (and $D_n < 3$ for $n \ge 2.1 \times 10^7$).

We improve **all three** bounds simultaneously, beating Reis–Song's asymptotic constant for **every single $n \ge 1$**:

> **Theorem 1 (All-$n$ Spencer Constant $C_{10c} \le 2.899$).**
> For every integer $n \ge 1$ and every matrix $A \in [-1, 1]^{n \times n}$, there exists $x \in \{-1, +1\}^n$ such that
> $$
> \|Ax\|_\infty \le \frac{2899}{1000}\sqrt{n} = 2.899\sqrt{n}.
> $$
> In particular, $C_{10c} = \sup_{n \ge 1} D_n \le 2899/1000 = 2.899 < 2.90$.

> **Theorem 2 (Asymptotic and Global Additive Bound).**
> For every integer $n \ge 1$ and every matrix $A \in [-1, 1]^{n \times n}$, there exists $x \in \{-1, +1\}^n$ such that
> $$
> \|Ax\|_\infty \le \frac{28297}{10000}\sqrt{n} + \frac{121}{100} = 2.8297\sqrt{n} + 1.21.
> $$
> In particular, $\limsup_{n \to \infty} D_n \le 28297/10000 = 2.8297 < 2.83$, and $D_n < 2.90$ for all $n \ge 1$ (and $D_n < 2.85$ for all $n \ge 3550$).

> **Remark (Rectangular Matrices $m \times n$, $m \ge n$).**
> The exact same proof applies to $A \in [-1, 1]^{m \times n}$ by replacing the row count $2n$ with $2m$, giving
> $$
> \operatorname{disc}(A) \le \sqrt{\frac{\rho_0 n}{\gamma}}\,\phi^{-1}\!\left(\frac{\rho_0 n}{2m}\right) + \operatorname{Err}(\rho, \gamma, \delta)
> \quad\text{whenever } \rho_0 n > 1 + \delta.
> $$
> Since $\phi(x) \sim A x e^{-x^2/2}$ as $x \to \infty$, for $m \gg n$ the leading constant improves from Reis–Song's $\sqrt{3}\sqrt{\ln(m/n)} \approx 1.7321\sqrt{\ln(m/n)}$ to $\sqrt{2\rho_0/\gamma}\sqrt{\ln(m/n)}$ ($\approx 1.6753\sqrt{\ln(m/n)}$ for $\rho_{\mathrm{asym}}$, and approaching $\sqrt{2}\sqrt{\ln(m/n)}$ as $\rho_0 \to 0^+$).

---

## 2. Four New Mathematical Ingredients

Our proof generalizes Reis–Song's direct potential method through four independent structural improvements:

1. **Non-quadratic coordinate barrier $\rho: [-1, 1] \to [0, \rho_0]$.**
   Replacing $1 - z_j^2$ by an even strictly concave degree-8 polynomial $\rho(u)$ with $\rho(\pm 1) = 0$ and rescaling the local Hessian directions by $d_j = \sqrt{-\rho''(z_j)/2}$ reduces the coordinate budget condition to the pointwise inequality
   $$
   \frac{2\gamma}{-\rho''(u)} + \rho(u) \le 1 \qquad \forall u \in [-1, 1].
   $$
   The optimal ODE solution for $\rho$ drops the asymptotic constant from $2.9991$ down toward $2.8244$, and degree-8 even polynomials match the optimum to $\approx 10^{-4}$ while admitting exact rational weighted Bernstein certificates.

2. **Sharp rational-Gaussian row potential $\phi_+(x) = w(x)/D(w(x))$ with exact zero-cancellation and cubic inverse-gluing.**
   Replacing $5/\sinh(t^2/3)$ (whose asymptotic tail is $e^{-t^2/3}$) by $\phi_+(x) = F(w(x)) = w(x)/D(w(x))$ with $w(x) = A x e^{-x^2/2}$ (Gaussian tail $e^{-x^2/2}$) and a 5-term positive-coefficient polynomial $D(w) = 1 - \sum_{k} c_k w^k$ solves the scalar capped-trace ODE $\phi''(1-\phi) \le \psi$ cleanly on $[x_0, \infty)$ with an exact cleared polynomial identity eliminating catastrophic cancellation as $x \to \infty$, and glues $C^2$-smoothly onto $(0, x_0]$ via a 3-term cubic in $t = x_0/x - 1$.

3. **Stopping-margin trick ($R(z) \ge 1 + \delta$ with $\delta > 0$).**
   Minimizing $\Phi(z)$ on $\mathcal{K}_\delta = \{z \in [-1, 1]^n : R(z) \ge 1 + \delta\}$ instead of $\{R(z) \ge 1\}$ forces any minimizer $z^*$ to satisfy BOTH $R(z^*) = 1 + \delta$ (so $s(z^*) = \delta > 0$) AND $\Phi(z^*) < 1$. Hence EVERY row satisfies $\phi(t_i(z^*)) < \delta$, yielding a **free strict margin** $\|Az^*\|_\infty < \Delta - \sqrt{\delta/\gamma}\,\phi^{-1}(\delta)$ before rounding.

4. **Karamata exact convex rounding bound.**
   Because $\rho$ is strictly concave and even, $f(r) := 1 - \rho_+^{-1}(r)$ is strictly convex on $[0, \rho_0]$ with $f(0) = 0$ and $f(\rho_0) = 1$. By Karamata's majorization inequality, for any $z \in [-1, 1]^n$ with $\sum_{j=1}^n \rho(z_j) = R$,
   $$
   \sum_{j=1}^n (1 - |z_j|) = \sum_{j=1}^n f(\rho(z_j)) \le k + 1 - \rho_+^{-1}(R - k\rho_0) =: B(\rho, R),
   \qquad k := \lfloor R/\rho_0 \rfloor.
   $$
   Combined with the stopping margin, the net additive rounding overhead drops from $+4.000$ in Reis–Song to **$+0.4596$** (Theorem 1) and **$+1.2075$** (Theorem 2).

---

## 3. Complete Proof

### 3.1. Abstract Potential Theorem

Let $A \in [-1, 1]^{n \times n}$. Double the matrix by appending the negation of every row, obtaining $a_1, \dots, a_{2n} \in [-1, 1]^n$ so that $\|Az\|_\infty = \max_{i \in [2n]} \langle a_i, z \rangle$.

Suppose we are given:
- **Coordinate barrier $(\rho, \rho_0, \gamma)$**: an even $C^2$ function $\rho: [-1, 1] \to [0, \rho_0]$ with $\rho(0) = \rho_0 \in (0, 1)$, $\rho(\pm 1) = 0$, $\rho(u) > 0$ on $(-1, 1)$, $\rho''(u) < 0$ on $[-1, 1]$, and $\gamma > 0$ satisfying
  $$
  \frac{2\gamma}{-\rho''(u)} + \rho(u) \le 1 \qquad \forall u \in [-1, 1].
  \tag{3.1}
  $$
- **Row potential $\phi$**: a $C^2$ function $\phi: (0, \infty) \to (0, \infty)$ with $\lim_{x \to 0^+} \phi(x) = +\infty$, $\lim_{x \to \infty} \phi(x) = 0$, and for all $x > 0$:
  $$
  \phi(x) > 0, \qquad \phi'(x) < 0, \qquad \phi''(x) > 0,
  \tag{3.2}
  $$
  $$
  \psi(x) := -x\phi'(x) - 2\phi(x) > 0,
  \tag{3.3}
  $$
  $$
  \phi''(x)\bigl(1 - \phi(x)\bigr) \le \psi(x).
  \tag{3.4}
  $$

**Lemma 3.1 (Scalar Capped-Trace Equivalence; Lean: `scalar_capped_trace_equiv`).**
For any real numbers $\phi, \psi, \phi'', \theta$ with $\phi \ge 0$, $\psi > 0$, $\phi'' > 0$, $\theta > 0$, and $\phi''(1 - \phi) \le \psi$,
$$
\min\{\phi'', \theta\} \le \psi + \theta\phi.
\tag{3.5}
$$

*Proof.* If $\phi \ge 1$, then $\min\{\phi'', \theta\} \le \theta \le \theta\phi < \psi + \theta\phi$. If $\phi < 1$, then $1 - \phi > 0$ and $\phi'' \le \psi / (1 - \phi)$.
- If $\theta \ge \phi''$, then since $\phi''\phi \le \theta\phi$, we get $\min\{\phi'', \theta\} = \phi'' = \phi''(1-\phi) + \phi''\phi \le \psi + \theta\phi$.
- If $\theta < \phi''$, then $\theta(1 - \phi) \le \phi''(1 - \phi) \le \psi$, hence $\min\{\phi'', \theta\} = \theta = \theta(1-\phi) + \theta\phi \le \psi + \theta\phi$. $\square$

**Lemma 3.2 (Generalized Capped Trace Lemma; Lean: `capped_trace_sum_bound`).**
Let $\hat{a}_1, \dots, \hat{a}_m \in \mathbb{R}^J$ satisfy $\|\hat{a}_i\|_2^2 \le M$ for all $i \in [m]$ with $M > 0$. Suppose a subspace $\widetilde{V} \subseteq \mathbb{R}^J$, weights $w_1, \dots, w_m \ge 0$, and $L > 0$ satisfy
$$
\sum_{i=1}^m w_i \langle \hat{a}_i, w \rangle^2 \ge L \|w\|_2^2 \qquad \forall w \in \widetilde{V}.
$$
Then
$$
\dim(\widetilde{V}) \cdot L \le M \sum_{i=1}^m \min\!\left\{w_i, \frac{L}{M}\right\}.
\tag{3.6}
$$

*Proof.* Partition $[m]$ into $H := \{i \in [m] : w_i \ge L/M\}$ and $R := [m] \setminus H$. Let $W := \{w \in \widetilde{V} : \langle \hat{a}_i, w \rangle = 0 \;\forall i \in H\}$, so $k := \dim(W) \ge \dim(\widetilde{V}) - |H|$. Let $u_1, \dots, u_k$ be an orthonormal basis of $W$. Summing the quadratic lower bound over $\ell = 1, \dots, k$ and applying Bessel's inequality $\sum_{\ell=1}^k \langle \hat{a}_i, u_\ell \rangle^2 \le \|\hat{a}_i\|_2^2 \le M$ gives
$$
k L \le \sum_{i \in R} w_i \sum_{\ell=1}^k \langle \hat{a}_i, u_\ell \rangle^2 \le M \sum_{i \in R} w_i.
$$
Hence
$$
\dim(\widetilde{V}) \cdot L \le (|H| + k) L \le |H| L + M \sum_{i \in R} w_i = M \sum_{i \in H} \frac{L}{M} + M \sum_{i \in R} w_i = M \sum_{i=1}^m \min\!\left\{w_i, \frac{L}{M}\right\}. \quad \square
$$

**Proposition 3.3 (Stopping-Margin Potential Theorem; Lean: `minimizer_boundary_contradiction`, `stopping_margin_discrepancy`).**
Fix $\delta > 0$, suppose $n \ge 1$ satisfies $\rho_0 n > 1 + \delta$, and let $\Delta > 0$ satisfy
$$
\frac{2n}{\rho_0 n - 1}\,\phi\!\left(\Delta\sqrt{\frac{\gamma}{\rho_0 n - 1}}\right) < 1.
\tag{3.7}
$$
Define $R(z) := \sum_{j=1}^n \rho(z_j)$, $s(z) := R(z) - 1$, the compact set
$$
\mathcal{K}_\delta := \bigl\{z \in [-1, 1]^n : R(z) \ge 1 + \delta,\; \|Az\|_\infty \le \Delta\bigr\},
$$
and the lower-semicontinuous potential $\Phi: \mathcal{K}_\delta \to [0, \infty]$ by
$$
\Phi(z) := \frac{1}{s(z)} \sum_{i=1}^{2n} \phi\bigl(t_i(z)\bigr),
\qquad
t_i(z) := \frac{\Delta - \langle a_i, z \rangle}{\sqrt{s(z)/\gamma}},
$$
with $\phi(0) := +\infty$. Then $\Phi$ attains its global minimum on $\mathcal{K}_\delta$ at some $z^* \in \mathcal{K}_\delta$, and EVERY minimizer $z^*$ satisfies $R(z^*) = 1 + \delta$ and
$$
\|Az^*\|_\infty < \Delta - \sqrt{\frac{\delta}{\gamma}}\,x_\delta
\tag{3.8}
$$
for any $x_\delta > 0$ with $\phi(x_\delta) \ge \delta$.

*Proof.* Since $R(0) = \rho_0 n > 1 + \delta$ and $A \cdot 0 = 0$, we have $0 \in \mathcal{K}_\delta$ and $\Phi(0) < 1$ by (3.7). Because $s(z) \ge \delta > 0$ everywhere on $\mathcal{K}_\delta$ and $\phi(t) \to +\infty$ as $t \to 0^+$, $\Phi$ is continuous as a map $\mathcal{K}_\delta \to [0, \infty]$ (extended reals) on the nonempty compact set $\mathcal{K}_\delta$, hence attains a global minimizer $z^* \in \mathcal{K}_\delta$ with $\Phi(z^*) \le \Phi(0) < 1$ and $\|Az^*\|_\infty < \Delta$.

We prove $R(z^*) = 1 + \delta$ by contradiction. Suppose $R(z^*) > 1 + \delta$, so $s := s(z^*) > \delta > 0$. Let $J := \{j \in [n] : |z_j^*| < 1\}$. Since $\rho(\pm 1) = 0$, we have $R(z^*) = \sum_{j \in J} \rho(z_j^*)$, and $J \ne \emptyset$ since $R(z^*) > 1 > 0$. Define the subspace
$$
V_0 := \bigl\{v \in \mathbb{R}^n : v_j = 0 \;\forall j \notin J,\; \langle \nabla R(z^*), v \rangle = 0\bigr\},
$$
which satisfies $\dim(V_0) \ge |J| - 1$. Because $|z_j^*| < 1$ for $j \in J$, $R(z^*) > 1 + \delta$, and $\|Az^*\|_\infty < \Delta$, the segment $z^* + \lambda v$ lies inside $\mathcal{K}_\delta$ for all sufficiently small $|\lambda|$ and every $v \in V_0$. By second-order optimality at the minimizer $z^*$,
$$
\left.\frac{d^2}{d\lambda^2}\right|_{\lambda=0} \Phi(z^* + \lambda v) \ge 0 \qquad \forall v \in V_0.
$$
Set $d_j := \sqrt{-\rho''(z_j^*)/2} > 0$ for $j \in J$, and write $D_J := \operatorname{diag}(d_j)_{j \in J}$. Along $z(\lambda) = z^* + \lambda v$ ($v \in V_0$), we have $s'(0) = \sum_{j \in J} \rho'(z_j^*) v_j = 0$ and $s''(0) = \sum_{j \in J} \rho''(z_j^*) v_j^2 = -2\|D_J v\|_2^2$, hence:
$$
\left.\frac{d}{d\lambda}\right|_0 \frac{1}{s(z(\lambda))} = 0,
\qquad
\left.\frac{d^2}{d\lambda^2}\right|_0 \frac{1}{s(z(\lambda))} = \frac{2\|D_J v\|_2^2}{s^2},
$$
$$
\left.\frac{d}{d\lambda}\right|_0 t_i(z(\lambda)) = -\sqrt{\gamma}\frac{\langle a_i, v \rangle}{\sqrt{s}},
\qquad
\left.\frac{d^2}{d\lambda^2}\right|_0 t_i(z(\lambda)) = t_i \frac{\|D_J v\|_2^2}{s},
$$
where $t_i := t_i(z^*) > 0$. By the product and chain rules,
$$
\left.\frac{d^2}{d\lambda^2}\right|_0 \left[\frac{\phi(t_i(z(\lambda)))}{s(z(\lambda))}\right]
= \frac{1}{s^2}\Bigl[\gamma \phi''(t_i) \langle a_i, v \rangle^2 + \bigl(2\phi(t_i) + t_i\phi'(t_i)\bigr)\|D_J v\|_2^2\Bigr]
= \frac{1}{s^2}\Bigl[\gamma \phi''(t_i) \langle a_i, v \rangle^2 - \psi(t_i)\|D_J v\|_2^2\Bigr].
$$
Summing over $i \in [2n]$, multiplying by $s^2 > 0$, and changing variables to $w := D_J v \in \widetilde{V} := D_J V_0 \subseteq \mathbb{R}^J$ (so $\dim \widetilde{V} = \dim V_0 \ge |J| - 1$) with rescaled rows $(\hat{a}_i)_j := \sqrt{\gamma}\,a_{ij}/d_j$ for $j \in J$, we obtain
$$
\sum_{i=1}^{2n} \phi''(t_i) \langle \hat{a}_i, w \rangle^2 \ge L\|w\|_2^2 \qquad \forall w \in \widetilde{V},
\qquad L := \sum_{i=1}^{2n} \psi(t_i) > 0.
$$
Since $|a_{ij}| \le 1$, every rescaled row satisfies
$$
\|\hat{a}_i\|_2^2 = \sum_{j \in J} \frac{\gamma a_{ij}^2}{d_j^2} \le \sum_{j \in J} \frac{2\gamma}{-\rho''(z_j^*)} =: M.
$$
Applying Lemma 3.2 (with $w_i = \phi''(t_i)$) and then Lemma 3.1 to each row $i$ with $\theta = L/M$:
$$
\dim(\widetilde{V}) \cdot L
\le M \sum_{i=1}^{2n} \min\!\left\{\phi''(t_i), \frac{L}{M}\right\}
\le M \sum_{i=1}^{2n} \left(\psi(t_i) + \frac{L}{M}\phi(t_i)\right)
= M\left(L + \frac{L}{M}\sum_{i=1}^{2n} \phi(t_i)\right).
$$
Dividing by $L > 0$, using $\sum_{i=1}^{2n} \phi(t_i) = s(z^*)\Phi(z^*) < s(z^*) = R(z^*) - 1$, and summing the coordinate barrier inequality (3.1) over $j \in J$ gives
$$
|J| - 1 \le \dim(\widetilde{V}) \le M + \sum_{i=1}^{2n}\phi(t_i) < M + R(z^*) - 1 = \sum_{j \in J}\left(\frac{2\gamma}{-\rho''(z_j^*)} + \rho(z_j^*)\right) - 1 \le |J| - 1,
$$
a contradiction (formalized verbatim in Lean as `minimizer_boundary_contradiction`).

Therefore $R(z^*) = 1 + \delta$, i.e. $s(z^*) = \delta$. Since $\Phi(z^*) < 1$ and $\phi > 0$, every row $i \in [2n]$ satisfies $\phi(t_i(z^*))/\delta \le \Phi(z^*) < 1$, hence $\phi(t_i(z^*)) < \delta \le \phi(x_\delta)$. By strict antitonicity of $\phi$, $t_i(z^*) > x_\delta$ for every $i \in [2n]$, which rearranges immediately to $\langle a_i, z^* \rangle < \Delta - \sqrt{\delta/\gamma}\,x_\delta$ for all $i \in [2n]$, proving (3.8). $\square$

**Lemma 3.4 (Monotonicity in $s$; Automatic Infinite-Tail Bridge).**
Under (3.3), for every fixed $\Delta > 0$, the map $g(s) := s^{-1}\phi\bigl(\Delta/\sqrt{s/\gamma}\bigr)$ is strictly increasing on $(0, \infty)$. Consequently, if $x_\infty > 0$ satisfies $\phi(x_\infty) < \rho_0/2$, then setting $\Delta := \sqrt{\rho_0 n / \gamma}\,x_\infty$ satisfies (3.7) for EVERY $n \ge 1$ with $\rho_0 n > 1 + \delta$.

*Proof.* Letting $t = \Delta\sqrt{\gamma/s}$, direct differentiation gives $g'(s) = -s^{-2}\phi(t) - \frac{1}{2}s^{-2}t\phi'(t) = \frac{\psi(t)}{2s^2} > 0$. Since $0 < \rho_0 n - 1 < \rho_0 n$, we have
$$
\frac{2n}{\rho_0 n - 1}\,\phi\!\left(\frac{\Delta}{\sqrt{(\rho_0 n - 1)/\gamma}}\right)
< \frac{2n}{\rho_0 n}\,\phi\!\left(\frac{\Delta}{\sqrt{\rho_0 n / \gamma}}\right)
= \frac{2}{\rho_0}\,\phi(x_\infty) < 1. \quad \square
$$

**Proposition 3.5 (Karamata Exact Convex Rounding; Lean: `karamata_convex_sum_bound`).**
Let $\rho: [-1, 1] \to [0, \rho_0]$ be even, $C^2$, with $\rho(\pm 1) = 0$ and $\rho''(u) < 0$ on $[-1, 1]$. Define $\rho_+: [0, 1] \to [0, \rho_0]$ to be the restriction of $\rho$ to $[0, 1]$, and let $f(r) := 1 - \rho_+^{-1}(r)$ for $r \in [0, \rho_0]$. Then $f$ is strictly convex on $[0, \rho_0]$ with $f(0) = 0$ and $f(\rho_0) = 1$. For any $z \in [-1, 1]^n$ with $R(z) = R \ge 0$, its nearest-sign rounding $x \in \{-1, +1\}^n$ ($x_j = +1$ if $z_j \ge 0$, $-1$ if $z_j < 0$) satisfies
$$
\|A(x - z)\|_\infty \le \|x - z\|_1 = \sum_{j=1}^n (1 - |z_j|) \le k + 1 - \rho_+^{-1}(R - k\rho_0) =: B(\rho, R),
\qquad k := \lfloor R/\rho_0 \rfloor.
\tag{3.9}
$$

*Proof.* Since $\rho$ is even with $\rho'' < 0$, we have $\rho'(0) = 0$ and $\rho'(u) < 0$ for all $u \in (0, 1]$. Differentiating $u(r) = \rho_+^{-1}(r)$ twice on $(0, \rho_0)$ yields $u'(r) = 1/\rho'(u) < 0$ and $u''(r) = -\rho''(u)/(\rho'(u))^3 < 0$. Hence $f''(r) = -u''(r) > 0$, so $f$ is strictly convex on $[0, \rho_0]$ and satisfies the outward-push inequality $f(a) + f(b) \le f(a-e) + f(b+e)$ whenever $0 \le a \le b \le \rho_0$, $0 \le e \le a$, and $b + e \le \rho_0$. Applying strong induction on the number of strict interior values $r_j = \rho(z_j) \in (0, \rho_0)$ (formalized in Lean as `karamata_convex_sum_bound`), pushing pairs outward until at most one strict interior value remains yields unique $k \in \mathbb{N}$ and $\mathrm{rem} \in [0, \rho_0)$ with $R = k\rho_0 + \mathrm{rem}$ (so $k = \lfloor R/\rho_0 \rfloor$ and $\mathrm{rem} = R - k\rho_0$) such that
$$
\sum_{j=1}^n f(r_j) \le k f(\rho_0) + f(\mathrm{rem}) = k + 1 - \rho_+^{-1}(\mathrm{rem}).
$$
Finally, since $|a_{ij}| \le 1$, $\|A(x - z)\|_\infty \le \|x - z\|_1 = \sum_{j=1}^n (1 - |z_j|) = \sum_{j=1}^n f(\rho(z_j))$. $\square$

Combining Proposition 3.3 and Proposition 3.5 via `stopping_margin_discrepancy` gives:
$$
\operatorname{disc}(A) < \Delta + \underbrace{\Bigl(B(\rho, 1 + \delta) - \sqrt{\frac{\delta}{\gamma}}\,x_\delta\Bigr)}_{=:\,\operatorname{Err}(\rho, \gamma, \delta)}.
\tag{3.10}
$$

---

### 3.2. Explicit Certified Coordinate Barriers $\rho_{\mathrm{all}}$ and $\rho_{\mathrm{asym}}$

Both barriers have the even degree-8 polynomial form $\rho(u) = \sum_{m=1}^4 a_m (1 - u^{2m})$ with $y := u^2 \in [0, 1]$:

| Barrier | $(a_1, a_2, a_3, a_4)$ | $\rho_0 = \sum a_m$ | $\gamma$ | $\delta$ | Purpose |
|---|---|---|---|---|---|
| $\rho_{\mathrm{all}}$ | $\left(\frac{5057}{10000},\; -\frac{749}{10000},\; \frac{243}{10000},\; -\frac{51}{10000}\right)$ | $\frac{9}{20} = 0.45$ | $\frac{2779}{10000}$ | $\frac{31}{125} = 0.248$ | Theorem 1 (All-$n$ $C_{10c} \le 2.899$) |
| $\rho_{\mathrm{asym}}$ | $\left(\frac{147}{400},\; -\frac{169}{5000},\; \frac{19}{2500},\; -\frac{13}{10000}\right)$ | $\frac{17}{50} = 0.34$ | $\frac{24229}{100000}$ | $\frac{243}{1000} = 0.243$ | Theorem 2 (Asymptotic $\le 2.8297$) |

In terms of $y = u^2 \in [0, 1]$, we factor $\rho(u) = (1 - y)\,q(y)$ and compute $-\rho''(u)$ explicitly as a cubic polynomial in $y$, so the three required barrier conditions:
1. $q(y) > 0$ on $[0, 1]$ (giving $\rho(u) > 0$ on $(-1, 1)$ and $\rho(\pm 1) = 0$),
2. $-\rho''(u) > 0$ on $[0, 1]$ (strict concavity), and
3. $(1 - \rho(u))(-\rho''(u)) - 2\gamma > 0$ on $[0, 1]$ (equivalent to (3.1)),

are ALL univariate integer-coefficient polynomials in $y \in [0, 1]$. Each expands into a weighted Bernstein basis $\sum_{j=0}^d W_j y^j (1 - y)^{d-j}$ with **strictly positive integer weights $W_j \in \mathbb{Z}_{>0}$**, certified simultaneously by exact rational arithmetic in `verify_c10c.py` AND by kernel-checked `decide` in `C10cSpencer.lean`:

| Polynomial | $\rho_{\mathrm{all}}$ Bernstein deg / min weight | Lean 4 theorem | $\rho_{\mathrm{asym}}$ Bernstein deg / min weight | Lean 4 theorem |
|---|---|---|---|---|
| $10^4\,\rho(u)/(1-y)$ | deg 3, $\min = 4084 > 0$ | `rho_all_quot_pos` | deg 3, $\min = 3175 > 0$ | `rho_asym_quot_pos` |
| $5000\,(-\rho''(u))$ | deg 3, $\min = 2780 > 0$ | `rho_all_negd2_pos` | deg 3, $\min = 2423 > 0$ | `rho_asym_negd2_pos` |
| $5\times 10^7\bigl[(1-\rho)(-\rho'')-2\gamma\bigr]$ | deg 24, $\min \approx 1052.6 > 0$ | `rho_all_diff_pos` | deg 9, $\min \approx 289.0 > 0$ | `rho_asym_diff_pos` |
| Full barrier inequality (3.1) | strict on $[-1, 1]$ | `rho_all_barrier_ineq` | strict on $[-1, 1]$ | `rho_asym_barrier_ineq` |

---

### 3.3. Explicit Certified Row Potential $\phi(x)$

On $[x_0, \infty)$, define
$$
w(x) := A x e^{-x^2/2}, \qquad D(w) := 1 - \sum_{i=1}^5 c_i w^{p_i}, \qquad \phi_+(x) := F(w(x)) := \frac{w(x)}{D(w(x))},
$$
with exact rational parameters:
$$
A = \frac{227}{200}, \qquad (p_1, p_2, p_3, p_4, p_5) = (1, 2, 4, 8, 14), \qquad (c_1, c_2, c_3, c_4, c_5) = \left(\frac{121}{250},\; \frac{177}{1000},\; \frac{121}{500},\; \frac{927}{1000},\; \frac{421}{125}\right).
$$
Let $x_0 \in [1.395265150477716847,\; 1.395265150477716847]$ (enclosure width $10^{-27}$) be the unique root of $\phi_+(x_0) = 1$ in $(1, \infty)$.

#### (a) Zero-Cancellation Cleared Identity and Analytic Tail on $[4, \infty)$

Define $P(w) := D(w) - w D'(w)$ and $Q(w) := -w D(w) D''(w) - 2 D'(w) P(w)$. Then $F'(w) = P/D^2$ and $F''(w) = Q/D^3$. Using $w'(x) = \frac{1 - x^2}{x} w(x)$ and $w''(x) = (x^2 - 3) w(x)$, we have
$$
\psi(x) = \frac{w}{D^2}\bigl(P(x^2 - 1) - 2D\bigr),
\qquad
\phi''(x) = \frac{w}{x^2 D^3}\Bigl(Q(x^2 - 1)^2 w + P D(x^2 - 3)x^2\Bigr).
$$
Multiplying $\psi(x) - \phi''(x)(1 - \phi(x))$ by $x^2 D^4$ yields the exact polynomial identity (formalized in Lean over every ordered field as `phi_zero_cancellation_cleared`):
$$
x^2 D^4\Bigl(\psi(x) - \phi''(x)\bigl(1 - \phi(x)\bigr)\Bigr) = w^2\bigl(A_2 x^4 + A_0 x^2 - A_{-2}\bigr),
\tag{3.11}
$$
where
$$
A_2 := D P - (D - w) Q, \qquad
A_0 := D(-3D - 2 D D' + 3 w D') + 2(D - w) Q, \qquad
A_{-2} := (D - w) Q.
$$
Because $c_1 = \frac{121}{250} < \frac{1}{2}$, as $w \to 0^+$ we have $D \to 1$, $P \to 1$, $Q \to 2 c_1 = 0.968$, so $A_2(0) = 1 - 2c_1 = \frac{4}{125} = 0.032 > 0$!
Dividing (3.11) by $x^2 > 0$, condition (3.4) is equivalent to
$$
M(x) := A_2 x^2 + A_0 - \frac{A_{-2}}{x^2} \ge 0.
$$
1. **Analytic tail $x \in [4, \infty)$** (Lean: `analytic_tail_margin_pos`): Since $w(x)$ is strictly decreasing on $[1, \infty)$, $w(x) \in [0, w(4)]$ on $[4, \infty)$. Evaluating $D, P, Q, A_2, A_0, A_{-2}$ on the single 100-digit interval $w \in [0, w(4)]$ gives $A_2 \ge A_{2,\mathrm{lo}} > 0$ and $0 \le A_{-2} \le A_{-2,\mathrm{hi}}$, so for ALL $x \ge 4$:
   $$
   M(x) \ge A_{2,\mathrm{lo}} \cdot 16 + A_{0,\mathrm{lo}} - \frac{A_{-2,\mathrm{hi}}}{16} \ge 0.2857114 > 0,
   $$
   together with $D > 0$, $P > 0$, $P(x^2-1) - 2D > 0$, and $P D(x^2 - 3) > 0$.
2. **Compact interval $x \in [x_0, 4]$**: 100-digit outward-rounded adaptive bisection in `verify_c10c.py` covers $[x_{0,\mathrm{lo}}, 4]$ in **4,647 leaves** with strict margins everywhere:
   - $\min M_{\mathrm{lo}} = 1.354864 \times 10^{-7} > 0$,
   - $\min \psi_{\mathrm{fac,lo}} = 2.869040 \times 10^{-2} > 0$,
   - $\min \phi''_{\mathrm{fac,lo}} = 5.096908 \times 10^{-1} > 0$,
   and $D > 0, P > 0$ on every leaf.

#### (b) $C^2$ Cubic Inverse-Gluing on $(0, x_0]$

For $x \in (0, x_0]$, write $u := x_0/x = 1 + t$ ($t \ge 0$) and set
$$
\phi_-(x) := g(u) := 1 + g_1 t + \frac{g_2}{2} t^2 + g_3 t^3,
$$
where $g_1 := -x_0 \phi_+'(x_0)$, $g_2 := x_0^2 \phi_+''(x_0) - 2 g_1$ (matching $\phi_-(x_0) = 1$, $\phi_-'(x_0) = \phi_+'(x_0)$, $\phi_-''(x_0) = \phi_+''(x_0)$ identically so $\phi \in C^2(0, \infty)$), and $g_3 := 25$.
Since $\phi_-'(x) = -(u/x) g'(u)$, $\phi_-''(x) = x^{-2}(u^2 g''(u) + 2 u g'(u))$, and $\psi_-(x) = u g'(u) - 2 g(u)$, Lean theorem `cubic_inverse_gluing_all` proves that for ANY $g_1, g_2, g_3$ satisfying the five algebraic conditions
$$
g_1 > 2, \qquad 2g_1 + g_2 > 0, \qquad g_2^2 < 12 g_1 g_3, \qquad 3g_2 + 6g_3 > 0, \qquad (g_1 - g_2)^2 < 12 g_3(g_1 - 2),
$$
we have $g'(u) > 0$ ($\phi_-' < 0$), $g(u) \ge 1$ (hence $\phi_-''(1 - \phi_-) \le 0 < \psi_-$ automatically!), $u^2 g''(u) + 2 u g'(u) > 0$ ($\phi_-'' > 0$), and $u g'(u) - 2 g(u) > 0$ ($\psi_- > 0$) for ALL $t \ge 0$, with $\phi_-(x) \sim g_3 (x_0/x)^3 \to +\infty$ as $x \to 0^+$.
At our certified enclosure of $x_0$ with $g_3 = 25$, `verify_c10c.py` certifies:
- $g_1 \ge 2.050672 > 2$,
- $2g_1 + g_2 \ge 2.802288 > 0$,
- $12 g_1 g_3 - g_2^2 \ge 613.5141 > 0$,
- $3g_2 + 6g_3 \ge 146.1028 > 0$,
- $12 g_3 (g_1 - 2) - (g_1 - g_2)^2 \ge 3.9810 > 0$.

Thus $\phi \in C^2(0, \infty)$ satisfies (3.2)–(3.4) on the ENTIRE positive half-line $(0, \infty)$.

---

### 3.4. Proof Assembly for Theorem 1 ($C_{10c} \le 2.899$ for All $n \ge 1$)

Using $\rho_{\mathrm{all}}$ ($\rho_0 = 9/20$, $\gamma = 2779/10000$, $\delta = 31/125$):
- **Stopping margin**: $x_\delta \ge 2.206802917068088$ (certified $\phi(x_\delta) > 31/125$), giving $m_{\mathrm{stop}} = \sqrt{\delta/\gamma}\,x_\delta \ge 2.08470744$.
- **Karamata bound**: $R = 1 + \delta = 156/125 = 2 \cdot (9/20) + 87/250$, so $k = 2$, $\rho_{\mathrm{all},+}^{-1}(87/250) \ge 0.455715894600$, and $B(\rho_{\mathrm{all}}, 156/125) \le 2.544284105400260$.
- **Net additive error**: $\operatorname{Err}_{\mathrm{all}} = B - m_{\mathrm{stop}} \le 0.459576665151928$.

We split all integers $n \ge 1$ into three exhaustive regimes:
1. **$1 \le n \le 8$** (Lean: `small_n_all_8`): Choosing $x = (1, \dots, 1)$ gives $\|Ax\|_\infty \le n \le \sqrt{8}\sqrt{n} \le 2.828427124746190\sqrt{n} < 2.899\sqrt{n}$ (exact integer check: $8 \cdot 10^6 < 2899^2 = 8{,}404{,}201$).
2. **$9 \le n \le 300$**: For EVERY integer $n \in \{9, 10, \dots, 300\}$, $\rho_0 n - 1 \ge 3.05 > 0.248 = \delta$. `verify_c10c.py` individually certifies $x_n$ with $\phi(x_n) < (\rho_0 n - 1)/(2n)$ and computes $\Delta_n = \sqrt{(\rho_0 n - 1)/\gamma}\,x_n$ in 100-digit outward-rounded arithmetic. The certified maximum over all $9 \le n \le 300$ occurs at **$n = 66$**:
   $$
   D_n \le \frac{\Delta_n + \operatorname{Err}_{\mathrm{all}}}{\sqrt{n}} \le 2.898215331890341 < 2.899 \qquad (\text{margin } 7.8467 \times 10^{-4}).
   $$
3. **$n \ge 300$**: Certifying $\phi(x_{\infty,\mathrm{all}}) < \rho_0/2 = 9/40$ yields $C_{\infty,\mathrm{all}} = \sqrt{\rho_0/\gamma}\,x_{\infty,\mathrm{all}} \le 2.869444847911$. By Lemma 3.4 and (3.10), for every $n \ge 300$:
   $$
   D_n \le C_{\infty,\mathrm{all}} + \frac{\operatorname{Err}_{\mathrm{all}}}{\sqrt{n}} \le 2.869444847911 + \frac{0.459576665152}{\sqrt{300}} \le 2.895978519044935 < 2.899.
   $$
This completes the proof of Theorem 1. $\square$

---

### 3.5. Proof Assembly for Theorem 2 ($\operatorname{disc}(A) \le 2.8297\sqrt{n} + 1.21$ for All $n \ge 1$)

Using $\rho_{\mathrm{asym}}$ ($\rho_0 = 17/50$, $\gamma = 24229/100000$, $\delta = 243/1000$):
- **Stopping margin & Karamata**: $B(\rho_{\mathrm{asym}}, 1243/1000) \le 3.427681103315$ ($k = 3$), giving $\operatorname{Err}_{\mathrm{asym}} \le 1.207481635979759 < 1.21$.
- **Asymptotic slope**: Certifying $\phi(x_{\infty,\mathrm{asym}}) < \rho_0/2 = 17/100$ yields
  $$
  C_{\mathrm{asym}} = \sqrt{\frac{\rho_0}{\gamma}}\,x_{\infty,\mathrm{asym}} \le 2.829622673723682 < 2.8297.
  $$
- **For $n \ge 4$**: $\rho_0 n = 0.34\,n \ge 1.36 > 1.243 = 1 + \delta$, so Lemma 3.4 and (3.10) immediately yield $\operatorname{disc}(A) < 2.8297\sqrt{n} + 1.21$.
- **For $n \in \{1, 2, 3\}$** (Lean: `asym_small_n_all_3`): $\|A(1,\dots,1)\|_\infty \le n < 2.8297\sqrt{n} + 1.21$ directly ($1 < 4.03$, $2 < 5.21$, $3 < 6.11$).

This completes the proof of Theorem 2. $\square$

---

## 4. Formal Verification & Independent Audit

This proof is backed by two completely independent, zero-third-party-dependency verification artifacts in the same directory:

### 4.1. Zero-Mathlib Lean 4.36.0 Formalization (`C10cSpencer.lean`)

`C10cSpencer.lean` compiles standalone under Lean 4.36.0 (`lean C10cSpencer.lean`) with **0 errors, 0 warnings, 0 `sorry`**, and **0 custom axioms** (every exported theorem depends solely on Lean's standard core axioms `[propext, Classical.choice, Quot.sound]`). Every structural theorem is proved over an arbitrary abstract ordered field `OF K`:

| # | Lean 4 Theorem | Mathematical Role | Axioms |
|---|---|---|---|
| 1–4 | `rho_all_quot_pos`, `rho_all_negd2_pos`, `rho_all_diff_pos`, `rho_all_barrier_ineq` | Exact deg-3 / deg-24 Bernstein certification of $\rho_{\mathrm{all}}$ on $[-1, 1]$ | `[propext, Classical.choice, Quot.sound]` |
| 5–8 | `rho_asym_quot_pos`, `rho_asym_negd2_pos`, `rho_asym_diff_pos`, `rho_asym_barrier_ineq` | Exact deg-3 / deg-9 Bernstein certification of $\rho_{\mathrm{asym}}$ on $[-1, 1]$ | `[propext, Classical.choice, Quot.sound]` |
| 9 | `scalar_capped_trace_equiv` | Lemma 3.1: $\phi''(1-\phi)\le\psi \implies \min(\phi'',\theta)\le\psi+\theta\phi$ | `[propext, Classical.choice, Quot.sound]` |
| 10 | `phi_zero_cancellation_cleared` | Identity (3.11): $x^2 D^4(\psi - \phi''(1-\phi)) = w^2(A_2 x^4 + A_0 x^2 - A_{-2})$ | `[propext]` |
| 11 | `analytic_tail_margin_pos` | Monotonicity tail lower bound on $[X_{\mathrm{tail}}, \infty)$ | `[propext, Classical.choice, Quot.sound]` |
| 12 | `cubic_inverse_gluing_all` | All 4 strict positivity inequalities for $C^2$ cubic gluing on $(0, x_0]$ | `[propext, Classical.choice, Quot.sound]` |
| 13 | `capped_trace_sum_bound` | Lemma 3.2: Generalized finite-sum Capped Trace bound | `[propext, Classical.choice, Quot.sound]` |
| 14 | `minimizer_boundary_contradiction` | Proposition 3.3: $|J|-1 < |J|-1$ contradiction forcing $R(z^*) = 1+\delta$ | `[propext, Classical.choice, Quot.sound]` |
| 15 | `karamata_convex_sum_bound` | Proposition 3.5: Strong-induction Karamata exact convex rounding theorem | `[propext, Classical.choice, Quot.sound]` |
| 16 | `stopping_margin_discrepancy` | Equation (3.10): Stopping-margin + rounding discrepancy assembly | `[propext, Classical.choice, Quot.sound]` |
| 17 | `small_n_all_8` | Exact cleared-square bridge for Theorem 1, $1 \le n \le 8$ | `[propext, Classical.choice, Quot.sound]` |
| 18 | `asym_small_n_all_3` | Exact cleared-square bridge for Theorem 2, $1 \le n \le 3$ | `[propext, Quot.sound]` |

### 4.2. 100-Digit Outward-Rounded Verifier (`verify_c10c.py`)

`verify_c10c.py` uses **only the Python standard library** (`decimal`, `fractions`, `math`, `sys` — zero `numpy`/`scipy`/`mpmath`) with persistent 100-digit `ROUND_FLOOR`/`ROUND_CEILING` interval arithmetic and an explicit Taylor + argument-halving `exp` enclosure with rigorous Lagrange remainder. Running `python3 verify_c10c.py --self-test` verifies all analytic inequalities (Bernstein barriers, $x_0$ enclosure, cubic gluing, 4,647-leaf compact cover of $[x_0, 4]$, analytic tail $[4, \infty)$, all 292 finite integers $n \in [9, 300]$, infinite tail $n \ge 300$, and Theorem 2) and passes **8/8 adversarial negative controls** spanning every certification gate (tightened $C_{10c}$ claim, oversized $\gamma_{\mathrm{all}}$ and $\gamma_{\mathrm{asym}}$, broken tail $c_1 > 1/2$, broken gluing $A$ and $g_3$, tightened $C_{\mathrm{asym}}$ claim, and perturbed $c_3$ violating $M(x) > 0$ on $[x_0, 4]$).

### 4.3. Reproducibility Commands

```bash
lean C10cSpencer.lean
python3 verify_c10c.py --self-test
shasum -a 256 -c SHA256SUMS.txt
```
