# Rigorous Proof of $C_{90} \le 13199$: Erdős's Distinct Covering Systems Minimum Modulus Problem

## 1. Main Theorem

**Theorem (Main Result).** *Every finite distinct covering system of the integers*
$$\mathbb{Z} = \bigcup_{i=1}^r \bigl(a_i + d_i\mathbb{Z}\bigr), \qquad 1 < d_1 < d_2 < \cdots < d_r,$$
*satisfies $d_1 \le 13199$. Equivalently, the Erdős distinct covering systems minimum modulus constant satisfies*
$$C_{90} \le 13199.$$

This improves upon the previously certified upper bound $C_{90} \le 13999$ of Dai–Li–Liu–Yi (`[DLLY2026]`, arXiv:2611.15110v1, Theorem 1.3(i)) by **$800$**, and surpasses the unverified computer-assisted threshold $C_{90} \le 13278$ reported in `[DLLY2026]`, Remark 1.4, by **$79$**.

The proof combines three new analytic and probabilistic strengthenings of the Balister–Bollobás–Morris–Sahasrabudhe–Tiba distortion method (`[BBMST2022]`) and `[DLLY2026]`:

1. **Theorem 1 (Shearer-Weighted Conditional Convex Comparison):** Retains the exact per-support Shearer survival weights $Q_{\mathcal{P}_0 \setminus \operatorname{supp}(R_0)}$ inside the subsequent prime comparison expectation, enabling an enlarged 11-prime uniform block $\mathcal{P}_0 = \{2,3,5,7,11,13,17,19,23,29,31\}$ ($p_0 = 37$) with zero loss from discarding the conditioning factor.
2. **Theorem 2 (Exact Convex-Envelope Joint Comparison, $\vartheta_p(a) = 1 - a$):** Replaces the fixed cap $\vartheta_p = 1 - \delta_p$ in `[DLLY2026]` by the exact optimal state-dependent cap $\vartheta_p(a) = 1 - a$, proved jointly monotone and directionally convex in $(a, A)$.
3. **Theorem 3 (Zero-Mass-Loss Affine-Minimum Bellman Difference Propagation):** Replaces the subprobability common-kernel truncation of `[DLLY2026]` by the exact affine-minimum difference inequality $\mathcal{T}_p^* f - \mathcal{T}_p^* g \ge \min\{K_{\kappa_p^-}(f-g), K_{c_p}(f-g)\}$, eliminating common-kernel mass loss completely and enabling an exact finite-integer-table backward recursion with zero grid interpolation and zero extrapolation.

Every analytic/probabilistic lemma and the final rational covering-exclusion inequality are formally verified in standalone zero-Mathlib Lean 4.36.0 (`C90aCovering.lean`, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, standard axioms only), and every numerical recursion is independently verified at exact fixed-point scale $W = 2^{60}$ with zero floating-point arithmetic and strict outward rounding in both C (`cert_fast_int.c`) and pure Python stdlib (`verify_c90a.py`, with 10 adversarial negative controls and an automated AST zero-float audit).

---

## 2. Setup and Notation

Suppose for contradiction that there exists a finite distinct covering system $\mathcal{C} = \{a_i \bmod d_i\}$ with minimum modulus $d_1 \ge K := 13200$. Let $Q = \operatorname{lcm}(d_1,\dots,d_r) = \prod_{j=1}^s q_j^{b_j}$, where the primes $q_1 < q_2 < \cdots < q_s$ are ordered in increasing order (appending unused primes with $b_j = 0$ if needed so all primes up to $\max(10^7, q_s)$ are present). By the Chinese Remainder Theorem,
$$\mathbb{Z}/Q\mathbb{Z} \xrightarrow{\;\sim\;} X_s := \prod_{j=1}^s \mathbb{Z}/q_j^{b_j}\mathbb{Z}.$$

Let $\mathcal{P}_0 := \{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ ($|\mathcal{P}_0| = 11$, so $p_0 := 37$ is the first distorted prime), and let $X_0 := \prod_{q \in \mathcal{P}_0} \mathbb{Z}/q^{b_q}\mathbb{Z}$ carry the uniform probability measure $\mathbb{P}_0$.

Each congruence class $a_i \bmod d_i$ is assigned to the largest prime $q_j \mid d_i$ (or to $\mathcal{P}_0$ if $d_i$ is $31$-smooth). For every nonempty subset $S \subseteq \mathcal{P}_0$, let $E_S \subseteq X_0$ be the union of all classes in $\mathcal{C}$ whose modulus $d_i$ has $\operatorname{supp}(d_i) = S$, and set $A := \bigcup_{\varnothing \ne S \subseteq \mathcal{P}_0} E_S$. By union bound over all $d \ge K$ with $\operatorname{supp}(d) = S$,
$$\mathbb{P}_0(E_S) \le w_S := \sum_{\substack{d \ge K \\ \operatorname{supp}(d) = S}} \frac{1}{d} = \prod_{q \in S} \frac{1}{q-1} - \sum_{\substack{d < K \\ \operatorname{supp}(d) = S}} \frac{1}{d}.$$
Let $w_S^* \ge w_S$ be fixed rational upper bounds (specifically $w_S^* = w_{\text{hi}}[S] / W$ at scale $W = 2^{60}$). For any $U \subseteq \mathcal{P}_0$, define the Shearer independence polynomial on the intersection dependency graph of $\{E_S : \varnothing \ne S \subseteq U\}$:
$$Q_U(w^*) := \sum_{\substack{\mathcal{I} \text{ pairwise disjoint} \\ \text{nonempty subsets of } U}} (-1)^{|\mathcal{I}|} \prod_{S \in \mathcal{I}} w_S^*,$$
which satisfies the exact recurrence $Q_\varnothing = 1$ and, for any $v \in U$,
$$Q_U(w^*) = Q_{U \setminus \{v\}}(w^*) - \sum_{v \in S \subseteq U} w_S^* \, Q_{U \setminus S}(w^*).$$
Provided $Q_U(w^*) > 0$ for all $U \subseteq \mathcal{P}_0$, Shearer's lemma (`[DLLY2026]`, Lemma 2.5; formalized in `C90aCovering.lean`, `shearer_ratio_induction_step`) yields $\mathbb{P}_0(A^c) \ge Q_{\mathcal{P}_0}(w^*) > 0$ and, for every $U \subseteq \mathcal{P}_0$,
$$\frac{\mathbb{P}_0(A_U^c)}{\mathbb{P}_0(A^c)} \le \frac{Q_U(w^*)}{Q_{\mathcal{P}_0}(w^*)}, \qquad\text{where } A_U := \bigcup_{\varnothing \ne S \subseteq U} E_S.$$

Define the initial conditional measure $\mu_0(\cdot) := \mathbb{P}_0(\cdot \mid A^c)$ on $X_0$. For each prime $p \ge p_0 = 37$, fix a rational distortion parameter $\delta_p \in [0, 1/2]$ and set $c_p := (1 - \delta_p)^{-1} \in [1, 2]$. Let $B_p \subseteq X_p$ be the union of classes assigned to prime $p$, and for $x \in X_{p^-}$ let $\alpha_p(x)$ be the uniform proportion of the $p$-fibre above $x$ covered by $B_p$. Following `[BBMST2022]` and `[DLLY2026]`, define inductively the probability measures $\mu_p$ on $X_p$ by:
- If $\alpha_p(x) \ge \delta_p$: distort the fibre measure by $c_p \mathbf{1}_{B_p^c}$ on $B_p^c$ and place the remaining mass $g_p(\alpha_p(x)) := c_p(\alpha_p(x) - \delta_p)_+$ uniformly on $B_p$.
- If $\alpha_p(x) < \delta_p$: condition on $B_p^c$, placing mass $0$ on $B_p$ and density $\kappa_p(\alpha_p(x)) := (1 - \alpha_p(x))^{-1} \le c_p$ on $B_p^c$.

In both cases, the exact partition identity (`C90aCovering.lean`, `distortion_mass_identity`)
$$g_p(\alpha) + \kappa_p(\alpha)(1 - \alpha) = 1, \qquad 1 \le \kappa_p(\alpha) \le c_p$$
holds, where $\kappa_p(\alpha) := (1-\alpha)^{-1}$ for $\alpha < \delta_p$ and $\kappa_p(\alpha) := c_p$ for $\alpha \ge \delta_p$. Because $\mathcal{C}$ covers $\mathbb{Z}$, every point of $A^c$ is covered by $\bigcup_{p \ge p_0} B_p$, which forces
$$\sum_{p \ge p_0} \mu_p(B_p) \ge 1.$$

On the comparison probability space, let $T_q$ ($q \in \mathcal{P}_0$) be independent geometric random variables with $\mathbb{P}(T_q \ge e) = q^{-e}$ ($e \ge 0$), and for $p \ge p_0$ let $T_p$ be independent random variables with $\mathbb{P}(T_p \ge e) = c_p p^{-e}$ ($e \ge 1$) and $\mathbb{P}(T_p = 0) = 1 - c_p/p$. Set $D_q := T_q + 1$, $R_0 := \prod_{q \in \mathcal{P}_0} q^{T_q}$, and $R_{<p} := R_0 \prod_{p_0 \le r < p} r^{T_r}$. For any $n \ge 1$ and $a \ge 0$, write $D_a(n) := \#\{d \mid n : 1 \le d < a\}$. At each prime $p \ge p_0$, every residue class modulo $m p^e$ ($e \ge 1$, $p \nmid m$, $m p^e \ge K$) has fibre proportion $p^{-e}$, so the covered proportion satisfies
$$\alpha_p(x) \le \sum_{e \ge 1} \frac{1}{p^e} \sum_{\substack{m \mid Q_{<p} \\ m p^e \ge K}} \mathbf{1}_{x \in C_{m,e}} =: \widehat{\alpha}_p(x).$$

---

## 3. Theorem 1: Shearer-Weighted Conditional Convex Comparison

**Theorem 1.** *Let $\mathcal{P}_0 = \{q_1, \dots, q_h\}$ ($h = 11$), $X_0 = \prod_{k=1}^h \mathbb{Z}/q_k^{b_k}\mathbb{Z}$ with uniform measure $\mathbb{P}_0$, $A = \bigcup_{\varnothing \ne S \subseteq \mathcal{P}_0} E_S$ with $\mathbb{P}_0(E_S) \le w_S^*$ and $Q_U(w^*) > 0$ for all $U \subseteq \mathcal{P}_0$, and $\mu_0(\cdot) = \mathbb{P}_0(\cdot \mid A^c)$. Let $\{C_j\}$ be arbitrary congruence classes modulo divisors $m_j \mid \prod_{k=1}^h q_k^{b_k}$, let $b_j \in \mathbb{R}_+^N$, and let $\Phi : \mathbb{R}_+^N \to \mathbb{R}_+$ be **nonnegative**, coordinatewise nondecreasing, and directionally convex (i.e., $\Phi(u + v) - \Phi(u)$ is nondecreasing in $u$ for every $v \in \mathbb{R}_+^N$). Then*
$$\mathbb{E}_{\mu_0}\!\left[\Phi\!\left(\sum_j b_j \mathbf{1}_{x \in C_j}\right)\right] \le \mathbb{E}_{R_0}\!\left[\frac{Q_{\mathcal{P}_0 \setminus \operatorname{supp}(R_0)}(w^*)}{Q_{\mathcal{P}_0}(w^*)} \cdot \Phi\!\left(\sum_j b_j \mathbf{1}_{m_j \mid R_0}\right)\right].$$

*Proof.* Let $U_1, \dots, U_h$ be independent $\mathrm{Uniform}[0,1]$ random variables independent of $x \sim \mathbb{P}_0$. For each $k \in \{1,\dots,h\}$, map $U_k$ to $T_{q_k}$ via $T_{q_k} \ge e \iff U_k \le q_k^{-e}$, so $q_k \mid R_0 \iff U_k \le u_k^{\max} := q_k^{-1}$. For $0 \le k \le h$, define the hybrid index set and hybrid sum:
$$J_k := \{q_1, \dots, q_k\} \cup \{q_i : i > k,\; U_i > u_i^{\max}\},$$
$$S_k := \sum_j b_j \left(\prod_{i \le k : q_i \mid m_j} \mathbf{1}_{x_i \in C_{j,i}}\right) \left(\prod_{i > k : q_i^{e_{j,i}} \| m_j} \mathbf{1}_{U_i \le q_i^{-e_{j,i}}}\right),$$
and set $H_k := \mathbb{E}_{x,U}\!\bigl[\mathbf{1}_{A_{J_k}^c}(x)\,\Phi(S_k)\bigr]$. Note that $J_h = \mathcal{P}_0$ gives $H_h = \mathbb{P}_0(A^c)\,\mathbb{E}_{\mu_0}[\Phi(S_h)]$, while $J_0 = \mathcal{P}_0 \setminus \operatorname{supp}(R_0)$ gives $H_0 = \mathbb{E}_{R_0}[\mathbb{P}_0(A_{\mathcal{P}_0 \setminus \operatorname{supp}(R_0)}^c)\,\Phi(S_0)]$.

We prove $H_k \le H_{k-1}$ for each $k \in \{1, \dots, h\}$. Condition on $(x_{\ne k}, U_{>k})$ and let $J' := J_k \setminus \{q_k\}$. Because $J' \subseteq J_k$, we have $\mathbf{1}_{A_{J_k}^c}(x) \le \mathbf{1}_{A_{J'}^c}(x)$, where $\mathbf{1}_{A_{J'}^c}(x)$ does not depend on $x_k$.
- If $\mathbf{1}_{A_{J'}^c}(x) = 0$, then both $\mathbf{1}_{A_{J_k}^c}(x)\Phi(S_k)$ and $\mathbf{1}_{A_{J_{k-1}}^c}(x)\Phi(S_{k-1})$ vanish identically (since $J' \subseteq J_{k-1}$ whenever $U_k > u_k^{\max}$, and when $U_k \le u_k^{\max}$, $J_{k-1} = J'$).
- If $\mathbf{1}_{A_{J'}^c}(x) = 1$, let $g(x_k) := \mathbf{1}_{A_{J_k}^c}(x) \in \{0, 1\}$ and $q := \mathbb{E}_{x_k}[g(x_k)] \in [0,1]$. Decompose $S_k = B_0 + \Delta(x_k)$, where $B_0$ is the sum of terms with $q_k \nmid m_j$ (independent of $x_k$) and $\Delta(x_k) \ge 0$. Since $\Phi$ is nondecreasing, $\Phi(S_k) - \Phi(B_0) \ge 0$, and since $g(x_k) \le 1$,
$$\mathbb{E}_{x_k}\bigl[g(x_k)\Phi(S_k)\bigr] \le q\,\Phi(B_0) + \mathbb{E}_{x_k}\bigl[\Phi(S_k) - \Phi(B_0)\bigr].$$
By the standard 1-coordinate convex rearrangement inequality (`[DLLY2026]`, Lemma 2.2), stacking the $x_k$-dependent residue classes nested at $U_k \in [0, u_k^{\max}]$ yields
$$\mathbb{E}_{x_k}\bigl[\Phi(B_0 + \Delta(x_k))\bigr] \le \mathbb{E}_{U_k}\bigl[\Phi(B_0 + \Delta^*(U_k))\bigr] = (1 - u_k^{\max})\Phi(B_0) + \mathbb{E}_{U_k}\bigl[\mathbf{1}_{U_k \le u_k^{\max}}\Phi(S_{k-1})\bigr],$$
where $S_{k-1} = B_0$ on $U_k > u_k^{\max}$. Subtracting $\Phi(B_0)$ gives
$$\mathbb{E}_{x_k}\bigl[\Phi(S_k) - \Phi(B_0)\bigr] \le -u_k^{\max}\Phi(B_0) + \mathbb{E}_{U_k}\bigl[\mathbf{1}_{U_k \le u_k^{\max}}\Phi(S_{k-1})\bigr].$$
Substituting this back and using the elementary identity (`C90aCovering.lean`, `shearer_hybrid_step_ineq`)
$$(1 - u_k^{\max})q - (q - u_k^{\max}) = u_k^{\max}(1 - q) \ge 0$$
together with $\Phi(B_0) \ge 0$, we obtain
$$\begin{aligned}
\mathbb{E}_{x_k}\bigl[g(x_k)\Phi(S_k)\bigr]
&\le (q - u_k^{\max})\Phi(B_0) + \mathbb{E}_{U_k}\bigl[\mathbf{1}_{U_k \le u_k^{\max}}\Phi(S_{k-1})\bigr] \\
&\le (1 - u_k^{\max})q\,\Phi(B_0) + \mathbb{E}_{U_k}\bigl[\mathbf{1}_{U_k \le u_k^{\max}}\Phi(S_{k-1})\bigr] \\
&= \mathbb{E}_{x_k, U_k}\bigl[\mathbf{1}_{A_{J_{k-1}}^c}(x)\,\Phi(S_{k-1})\bigr],
\end{aligned}$$
because on $U_k > u_k^{\max}$ we have $J_{k-1} = J_k$, $S_{k-1} = B_0$, and $\mathbb{E}_{x_k}[\mathbf{1}_{A_{J_k}^c}] = q$, while on $U_k \le u_k^{\max}$ we have $J_{k-1} = J'$ and $\mathbf{1}_{A_{J'}^c}(x) = 1$.

Taking expectation over $(x_{\ne k}, U_{>k})$ gives $H_k \le H_{k-1}$, hence $H_h \le H_0$. Dividing both sides by $\mathbb{P}_0(A^c) > 0$ and applying Shearer's ratio inequality $\mathbb{P}_0(A_{\mathcal{P}_0 \setminus S}^c) / \mathbb{P}_0(A^c) \le Q_{\mathcal{P}_0 \setminus S}(w^*) / Q_{\mathcal{P}_0}(w^*)$ completes the proof. $\square$

**Corollary (Covering-Exclusion Criterion).** *Define the unnormalized Shearer-weighted expectation $\widetilde{\mathbb{E}}[\Psi(R_0)] := \mathbb{E}_{R_0}[Q_{\mathcal{P}_0 \setminus \operatorname{supp}(R_0)}(w^*)\,\Psi(R_0)]$ and set $I_0 := 1 - Q_{\mathcal{P}_0}(w^*)$. Whenever $Q_U(w^*) > 0$ for all $U \subseteq \mathcal{P}_0$ and*
$$I_0 + \widetilde{\mathbb{E}}[\Phi_{p_0}(R_0)] < 1,$$
*we have $\sum_{p \ge p_0} \mu_p(B_p) \le \mathbb{E}_{\mu_0}[\Phi_{p_0}] \le \widetilde{\mathbb{E}}[\Phi_{p_0}(R_0)] / Q_{\mathcal{P}_0}(w^*) < 1$ (`C90aCovering.lean`, `shearer_weighted_exclusion_criterion`), ruling out any distinct covering system with minimum modulus $\ge K$.*

---

## 4. Theorem 2: Exact Convex-Envelope Joint Comparison ($\vartheta_p(a) = 1 - a$)

At each prime $p \ge p_0$, let $\Phi_p$ be the conditional upper bound on $\sum_{q \ge p} \mu_q(B_q)$ given the past coordinates $X_{p^-}$. Writing $a = \widehat{\alpha}_p(x)$ for the stage-$p$ fibre upper bound and $A = (A_0, A_1, A_2, \dots)$ for the vector of future congruence indicators indexed by $v = T_p \ge 0$, the exact one-step distortion recursion gives:
- If $a < \delta_p$: $\mu_p(B_p \mid x) = 0$ and the $p$-fibre is reweighted by $\kappa_p(a) = (1-a)^{-1}$ on $B_p^c$, giving future contribution at most $\Phi(A_0) + \kappa_p(a) B(A)$, where $B(A) := \sum_{v \ge 1} p^{-v} (\Phi(A_v) - \Phi(A_{v-1})) \ge 0$.
- If $a \ge \delta_p$: $\mu_p(B_p \mid x) \le c_p(a - \delta_p)$ and the $p$-fibre is reweighted by $c_p$, giving total contribution at most $c_p(a - \delta_p) + \Phi(A_0) + c_p B(A)$.

To apply convex comparison in $(a, A)$ across all primes, we require a function $F^*(a, A)$ that upper-bounds both branches and is nonnegative, coordinatewise nondecreasing, and jointly directionally convex in $(a, A)$.

**Theorem 2.** *For $0 \le \delta < 1$, $c = (1-\delta)^{-1}$, $a \in [0, 1)$, and $B \ge 0$, define*
$$F^*(a, B) := \begin{cases} \max\!\left\{\dfrac{B}{1-a},\; c(a - \delta) + c B\right\}, & 0 \le a < \delta, \\[6pt] c(a - \delta) + c B, & a \ge \delta. \end{cases}$$
*Then:*
1. *(Exact Envelope Identity, `C90aCovering.lean`, `thm2_envelope_identity`):* For $0 \le a < \delta$, writing $\Delta(a) := c - (1-a)^{-1} = \frac{\delta - a}{(1-\delta)(1-a)} > 0$,
$$F^*(a, B) = c B - \Delta(a)\,\min\{B,\, 1 - a\}.$$
2. *(Joint Monotonicity & Convexity in $a$, `thm2_convex_in_a`):* $F^*$ is nonnegative, nondecreasing in $(a, B)$, and convex in $a$ for each fixed $B \ge 0$.
3. *(Joint Supermodularity / Directional Convexity, `thm2_joint_supermodular`):* For all $0 \le a_1 \le a_2 < 1$ and $0 \le B_1 \le B_2$,
$$F^*(a_1, B_2) - F^*(a_1, B_1) \le F^*(a_2, B_2) - F^*(a_2, B_1).$$

*Proof.* For (1), note that $\frac{B}{1-a} = cB - \Delta(a)B$ while $c(a-\delta) + cB = cB - c(\delta-a) = cB - \Delta(a)(1-a)$. Since $\Delta(a) > 0$, the maximum equals $cB - \Delta(a)\min\{B, 1-a\}$, with switching point $B = 1 - a$.
For (2), on $[0,\delta)$, $B/(1-a)$ is convex and nondecreasing in $a$, and $c(a-\delta) + cB$ is affine with slope $c$; at $a = \delta$, $B/(1-\delta) = cB = c(\delta-\delta) + cB$, and its left derivative $B/(1-\delta)^2$ exceeds $c$ iff $B > 1-\delta$, in which case the affine branch $c(a-\delta)+cB$ already dominates near $\delta$. Thus $F^*(\cdot, B)$ is the pointwise maximum of two convex nondecreasing functions (extended by $c(a-\delta)+cB$ on $[\delta, 1)$).
For (3), on $0 \le a_1 \le a_2 < \delta$, identity (1) yields
$$F^*(a, B_2) - F^*(a, B_1) = c(B_2 - B_1) - \Delta(a)\bigl(\min\{B_2, 1-a\} - \min\{B_1, 1-a\}\bigr).$$
Both $\Delta(a) > 0$ and $h(a) := \min\{B_2, 1-a\} - \min\{B_1, 1-a\} \ge 0$ are nonincreasing in $a$, so their product $\Delta(a)h(a)$ is nonincreasing in $a$, hence $F^*(a, B_2) - F^*(a, B_1)$ is nondecreasing in $a$. On $a \ge \delta$, $F^*(a, B_2) - F^*(a, B_1) = c(B_2 - B_1)$, which is the maximum possible slope in $B$. $\square$

In particular, whereas `[DLLY2026]` capped the local reduction at $\vartheta_p = 1 - \delta_p$, Theorem 2 proves the strictly stronger cap $\vartheta_p(a) = 1 - a$ (strictly larger whenever $a < \delta_p$!). Applying Theorem 2 inductively from the largest prime backward to $p_0$, define the exact Bellman operator $\mathcal{T}_p^*$ on future value functions $V$ by
$$(\mathcal{T}_p^* V)(x) := \max\bigl\{g_p(Z_p) + K_{\kappa_p(Z_p)} V(x),\;\; c_p(Z_p - \delta_p) + K_{c_p} V(x)\bigr\},$$
where $Z_p = \widehat{\alpha}_p(R_{<p})$ and for any $\rho \in [1, c_p]$, $K_\rho V$ denotes the exact expectation over $T_p$ under the probability law $\mathbb{P}_\rho(T_p = 0) = 1 - \rho/p$ and $\mathbb{P}_\rho(T_p = e) = \rho(p-1)/p^{e+1}$ ($e \ge 1$):
$$(K_\rho V)(x) = \left(1 - \frac{\rho}{p}\right) V(x, 0) + \rho \sum_{e \ge 1} \frac{p-1}{p^{e+1}} V(x, e).$$

---

## 5. Theorem 3: Zero-Mass-Loss Affine-Minimum Bellman Difference Propagation

Let $V_p^{\mathrm{sc}}$ be the pure scalar upper bound propagated using $\mathcal{T}_p^{\mathrm{sc}} V := g_p(Z_p) + K_{c_p} V$, and let $V_p^*$ be the exact joint Bellman value propagated using $\mathcal{T}_p^*$. Then $V_p^{\mathrm{sc}} \ge V_p^* \ge 0$ everywhere, and the total reduction is $R := \widetilde{\mathbb{E}}[V_{p_0}^{\mathrm{sc}} - V_{p_0}^*]$.

**Theorem 3 (`C90aCovering.lean`, `thm3_affine_min_bound` & `thm3_bellman_diff_step`).** *For any $f \ge g \ge 0$ at prime $p$, let $Z_p \in [Z_p^-, Z_p^+]$ and set $\kappa_p^- := \kappa_p(Z_p^-) \in [1, c_p]$. Writing $B_p(f) := \sum_{v \ge 1} p^{-v}(f(\cdot, v) - f(\cdot, v-1))$, we have*
$$\mathcal{T}_p^{\mathrm{sc}} f - \mathcal{T}_p^* g \;\ge\; \Delta_p(Z_p^+)\,\min\bigl\{B_p(f),\, 1 - Z_p^+\bigr\} \;+\; \min\bigl\{K_{\kappa_p^-}(f - g),\; K_{c_p}(f - g)\bigr\}.$$

*Proof.* Decompose the difference telescopically as
$$\mathcal{T}_p^{\mathrm{sc}} f - \mathcal{T}_p^* g = \bigl(\mathcal{T}_p^{\mathrm{sc}} f - \mathcal{T}_p^* f\bigr) + \bigl(\mathcal{T}_p^* f - \mathcal{T}_p^* g\bigr).$$
1. For the **local reduction** $\mathcal{T}_p^{\mathrm{sc}} f - \mathcal{T}_p^* f$: since $f = V_{p^+}^{\mathrm{sc}} \ge 0$, Theorem 2 (identity (1)) directly gives
$$\mathcal{T}_p^{\mathrm{sc}} f - \mathcal{T}_p^* f = \Delta_p(Z_p)\,\min\bigl\{B_p(f),\, 1 - Z_p\bigr\} \ge \Delta_p(Z_p^+)\,\min\bigl\{B_p(f),\, 1 - Z_p^+\bigr\},$$
because $a \mapsto \Delta_p(a)$ and $a \mapsto 1 - a$ are both nonnegative and nonincreasing! (Crucially, $B_p$ is evaluated on the *scalar* future value $f = V_{p^+}^{\mathrm{sc}}$, which is explicitly computable via exact 1D/2D expectations without circularity!)
2. For the **propagated difference** $\mathcal{T}_p^* f - \mathcal{T}_p^* g$: recall $\mathcal{T}_p^* h = \max\{r_1 + K_{\rho_1} h,\; r_2 + K_{\rho_2} h\}$ with $\rho_1 = \kappa_p(Z_p) \in [\kappa_p^-, c_p]$ and $\rho_2 = c_p \in [\kappa_p^-, c_p]$. Let $j^* \in \{1,2\}$ attain the maximum in $\mathcal{T}_p^* g$. Then
$$\mathcal{T}_p^* f - \mathcal{T}_p^* g \ge \bigl(r_{j^*} + K_{\rho_{j^*}} f\bigr) - \bigl(r_{j^*} + K_{\rho_{j^*}} g\bigr) = K_{\rho_{j^*}}(f - g).$$
Because $\rho \mapsto K_\rho(f - g)$ is affine in $\rho$ and $\rho_{j^*} \in [\kappa_p^-, c_p]$, its minimum over $[\kappa_p^-, c_p]$ is attained at an endpoint:
$$K_{\rho_{j^*}}(f - g) \ge \min\bigl\{K_{\kappa_p^-}(f - g),\; K_{c_p}(f - g)\bigr\}.$$
Adding (1) and (2) gives the theorem. Moreover, the operator $d \mapsto \min\{K_{\kappa_p^-} d,\; K_{c_p} d\}$ is coordinatewise monotone ($0 \le d_1 \le d_2 \implies \min\{K_{\kappa_p^-} d_1, K_{c_p} d_1\} \le \min\{K_{\kappa_p^-} d_2, K_{c_p} d_2\}$) since both $K_{\kappa_p^-}$ and $K_{c_p}$ have nonnegative transition weights (as $\kappa_p^- \le c_p \le 2 \le p$). Hence valid lower bounds $d_p^- \le V_p^{\mathrm{sc}} - V_p^*$ propagate inductively backward from $P_R$ down to $p_0$ with **zero probability mass loss**! $\square$

---

## 6. Explicit Decomposition and Outward-Rounded Bounds ($K = 13200$)

We fix $K = 13200$, $\mathcal{P}_0 = \{2,3,5,7,11,13,17,19,23,29,31\}$ ($|\mathcal{P}_0| = 11$, $p_0 = 37$), $P_{\mathrm{mid}} = P_R = 119993$ (prime index $11301$), and rational distortion parameters:
- For $37 \le p \le 119993$: $\delta_p = d_{\mathrm{num}}[p] / 10^6 \in [0, 1/2]$, listed in `deltas_final.txt` (11,290 rational entries, SHA-256 `95530198e14c8af8643975c94247f5de94d086d02cc26fdfd4ec0284a9594ea5`).
- For $119993 < p \le 10^7$: $\delta_p = \delta_{\mathrm{hi}} := 44/100 = 440000/10^6$ ($c_{\mathrm{hi}} = 25/14$).
- For $p > 10^7$: $\delta_p = 1/2$ ($c_p = 2$).

By Theorem 1 and the decomposition of $V_{p_0}^{\mathrm{sc}}$ into the unreduced divisor-count scalar sum minus small-divisor exclusions $G_p$ and cross-prime exclusions $\Lambda_q$, plus the joint reduction $R = \widetilde{\mathbb{E}}[V_{p_0}^{\mathrm{sc}} - V_{p_0}^*]$ from Theorems 2–3, a covering with $d_1 \ge 13200$ is impossible whenever
$$U_{\mathrm{tot}}^+ := I_0^+ + L_{\mathrm{fin}}^+ + L_{\mathrm{mid}}^+ + L_{\mathrm{tail}}^+ - G_p^- - \Lambda^- - R_{\mathrm{thm3}}^- < 1.$$

All computations are performed in exact integer arithmetic at primary scale $W = 2^{60} = 1152921504606846976$ (with auxiliary exact power-of-2 scales $W_U = 2^{50}$ for $u^\pm$, $W_{M_2} = 2^{40}$ for second moments, and $W_{M_3} = 2^{20}$ for third moments). Every positive contribution to an upper bound rounds strictly upward (`ceil`); every subtracted term in an upper bound (and every positive term in a lower bound) rounds strictly downward (`floor`).

### 6.1. Initial Shearer Block $I_0^+$ and Weighted $\tau(R_0)$ Law
Using exact outward rounding at scale $W = 2^{60}$, we verify $Q_U^{\mathrm{lo}} > 0$ for all $2^{11} = 2048$ subsets $U \subseteq \mathcal{P}_0$, obtaining $I_0^+ = (W - Q_{\mathcal{P}_0}^{\mathrm{lo}})/W$.

Using meet-in-the-middle convolution over the two halves of $\mathcal{P}_0$ ($2^5$ and $2^6$ subsets), we compute exact outward-rounded brackets `pmf0_lo[t] <= P_tilde(X0 = t)` and `P_tilde(X0_tilde = t) <= pmf0_hi[t]` for $1 \le t \le H_0 := 250000$ (where for $T_q \ge 1$, outcomes $D_q > d_{\max}(q)$ with $q^{d_{\max}} > W$ are reset to $\widetilde{D}_q = 1 \le D_q$ for upper bounds and dropped for lower bounds), alongside exact untruncated Shearer-weighted moments $M_0^\pm, M_1^\pm, M_2^+, M_3^+$ via the closed-form geometric moments $\sum_{d \ge 2} d^r (q-1)/q^d$.

### 6.2. Finite Prime Scalar Sum $L_{\mathrm{fin}}^+$ ($37 \le p \le 119993$)
At each prime $p \in [37, 119993]$, let $W_{<p} = \prod_{37 \le r < p} D_r$ and $\widetilde{W}_{<p} = \prod_{37 \le r < p} \widetilde{D}_r \le W_{<p}$ (resetting $D_r > 10$ to $1$ for upper bounds, dropping $D_r > 10$ for lower bounds). By the positive-part identity (`C90aCovering.lean`, `positive_part_identity`), for $a_p = \delta_p(p-1)$,
$$\widetilde{\mathbb{E}}\bigl[(X_0 W_{<p} - a_p)_+\bigr] \le M_1(p^-) - M_0 a_p + \sum_{\substack{w < a_p \\ w \text{ } 7\text{-smooth}}} \mathbb{P}(\widetilde{W}_{<p} = w)\,\Bigl(a_p\,\widetilde{\mathbb{P}}(\widetilde{X}_0 \le k) - w\,\widetilde{\mathbb{E}}[\widetilde{X}_0 \mathbf{1}_{\widetilde{X}_0 \le k}]\Bigr),$$
where $k = \min(H_0, \lfloor a_p / w \rfloor)$, rounded strictly upward. Untruncated moments $M_1^\pm, M_2^+, M_3^+$ are updated separately at every prime using `[DLLY2026]`, eq. (2.8).

### 6.3. Mid-Range Prime Sum $L_{\mathrm{mid}}^+$ ($119993 < p \le 10^7$) and Prime Tail $L_{\mathrm{tail}}^+$ ($p > 10^7$)
Let $Y = X_0 W_{\le 119993}$ and $H(x) := \widetilde{\mathbb{E}}[(Y - x)_+]$. For $x < H_0$, we use the exact positive-part formula with `cdfY_hi` and `etY_lo`. For $x \ge H_0$, combining the quadratic $H_0$-tail bound (`quad_H0_tail_bound`) and cubic bound (`cubic_pos_part_bound`) yields
$$H(x) \le \min\!\left\{\frac{\widetilde{\mathbb{E}}[(Y - H_0)_+^2]}{4(x - H_0)},\; \frac{4 M_3^+}{27 x^2},\; M_1^+\right\},$$
where $\widetilde{\mathbb{E}}[(Y - H_0)_+^2] = M_2 - 2 H_0 M_1 + M_0 H_0^2 - \sum_{t=1}^{H_0} (H_0 - t)^2 \widetilde{\mathbb{P}}(Y = t)$. For $119993 < p \le 10^7$, we track the exact weights $u_{i,j}(p) = 2^i 3^j \mathbb{P}(E_{i,j}(p))$ ($0 \le i < 24$, $j \in \{0,1\}$) for $V_p = \prod_{119993 < r < p} D_r$, using $H(x/(2^i 3^j))$ for $i < 16$ and $M_1^+$ on all remaining mass $\mathbb{E}[V_p] - \sum_{i<24, j \in \{0,1\}} u_{i,j}^-(p)$.

For $p > 10^7$ ($\delta_p = 1/2$, $c_p = 2$), there are exactly $J = \pi(10^7) = 664579$ primes up to $10^7$ (with $p_J = 9999991$). In `C90aCovering.lean` (and `verify_c90a.py`), we verify by exact rational kernel reduction (zero `native_decide`):
- $e^{2.595} \le B_{24}(519/200) < 6703/500 = 13.406$ (`dusart_exp_bound_24`),
- $e^{13.406} \le B_{64}(6703/500) < 664579 = J$ (`dusart_exp_bound_64`),
- $13.406 + 2.595 - 1 + (2.595 - 2.1)/13.406 > 15 + 1/664579$ (`dusart_ratio_check`), which by Dusart (2010, Prop. 6.7) proves $p_j - 1 > 15j$ for all $j \ge J$,
- $2(7p^2 - 2p + 1)/(p-1)^3 \le 14.001/(p-1)$ for all $p \ge 10^7 + 1$ (`third_moment_tail_growth`).

Applying `[DLLY2026]` Lemma 2.4 with $N = J$, $C = 32/27$, $a = 14.001$, $c = 15$ gives
$$L_{\mathrm{tail}}^+ := \left\lceil \frac{32000\, \mathcal{M}_3^+}{27 \cdot 225 \cdot 15999 \cdot J^2} \right\rceil \ge \sum_{p > 10^7} L_p^{\mathrm{sc}}.$$

### 6.4. Small-Divisor and Cross-Prime Exclusions $G_p^-$ and $\Lambda^-$
We enumerate all $581{,}272$ integers $n \le 10^{10}$ that are $31$-smooth, assigning each a valid lower bound $\tilde{p}^-(n) \le Q_{\mathcal{P}_0 \setminus \operatorname{supp}(n)} \mathbb{P}(R_0 = n)$. Each $n$ has a signature $\operatorname{sig}(n) \in \{0, \dots, 191\}$ encoding $(\min(v_2,3), \min(v_3,2), \min(v_5,1), \min(v_7,1), \min(v_{11},1), \min(v_{13},1))$, which determines $D_a(n)$ **exactly** for every $a \le 16$.

- **$G_p^-$ ($37 \le p < 13200$):** Excludes $31$-smooth moduli $d p < K$ and $d p^2 < K$, yielding
$$G_p(n) = c_p\,\mathbb{E}_{W_{<p}}\!\left[\min\!\left\{C_p(n),\; \left(\frac{\tau(n)W_{<p}}{p-1} - \delta_p\right)_+\right\}\right], \qquad C_p(n) = \frac{D_{\lceil K/p \rceil}(n)}{p} + \frac{D_{\lceil K/p^2 \rceil}(n)}{p^2}.$$
Because the integrand is nondecreasing in $W_{<p}$, clamping $\overline{W}_{<p} = \min(W_{<p}, 8192)$ (and $D_r \le 10$) is a valid lower bound. For $p > K/16 = 825$, $\lceil K/p \rceil \le 16$ and $\lceil K/p^2 \rceil = 1$, so $C_p(n)$ depends solely on $\operatorname{sig}(n)$, allowing exact `(sig, tau)` grouping.
- **$\Lambda^-$ ($37 < q \le K/37 = 356$):** Excludes cross-prime moduli $d r q < K$ ($37 \le r < q$, $r \mid R_{<q}$). Since $q r \ge 37 \cdot 41 = 1517$, we have $\lceil K/(qr) \rceil \le 9 \le 16$, so the excluded count $\Lambda_q = \sum_{37 \le r < q, r \mid R_{<q}} D_{\lceil K/(qr) \rceil}(n)$ depends only on $\operatorname{sig}(n)$ and the active primes $r < q$. The integrand $c_q \min\{\Lambda_q / q,\; (\tau(n)W_{<q}/(q-1) - C_q(n) - \delta_q)_+\}$ is nondecreasing in $(W_{<q}, \Lambda_q)$, so clamping $W_{<q} \le 512$, $D_r \le 6$, and $\Lambda_q \le 27$ gives a valid lower bound.

### 6.5. Exact Theorem 2 + Theorem 3 Reduction $R_{\mathrm{thm3}}^-$ ($37 \le p \le 119993$)
We execute an exact backward integer-table recursion (zero grid interpolation, zero extrapolation):
1. **Part 5A ($6600 < p \le 119993$):** Exact 1D tables $d^-[1 \dots 12000]$, $\alpha_{\mathrm{lin}}^-$, and $u_{\mathrm{hi}}^\pm[1 \dots 42753]$ (verifying $\theta_p^+ < 42753$ at every prime), using `eq:scalar-weighted-difference` for $B_p^-(h)$, Theorem 2 for the local gain $\Delta_p^-(a^+)\min(B_p^-, 1 - a^+)$, and Theorem 3 for backward propagation $\min(K_{\kappa_p^-}, K_{c_p})$.
2. **Part 5B ($825 < p \le 6600$):** Exact 192-signature tables $d_{\mathrm{sig}}^-[s][1 \dots 4096]$ and $u_{\mathrm{mid}}^\pm[s][1 \dots 3200]$ (verifying $\theta_p^+ < 3200$ at every prime; since $\lceil K/p \rceil \le 16$, $C_p(n) = D_{\lceil K/p \rceil}(n)/p$ depends only on $s = \operatorname{sig}(n)$).
3. **Universal Lower Bound $d_{\mathrm{glob}}[s][1 \dots 4096]$ ($37 \le p \le 825$):** Valid for *every* $n$ with signature $s$ via the universal bounds $C_p(n) \ge D_{16}(n)/p$ (exact for $p \le K/16$), $C_q(n) \le (\lceil K/q \rceil - 1)/q + (\lceil K/q^2 \rceil - 1)/q^2$ for $q \in [P_1, K/16)$ (where $q r > K$ for all $r \ge 37$), and $\kappa_p^- = 1$ for $p < P_1 = 359$.
4. **3-Tier Exact Part 5C ($37 \le p \le 825$):**
   - For $p \in [37, P_{\mathrm{sq}})$ ($P_{\mathrm{sq}} = 127 > \sqrt{13200}$), we maintain the exact 3-sector state $(d_{H_0}, d_{H_1}[r, k], d_{H_2}[w])$ tracking $0$, $1$, or $\ge 2$ active primes $< p$, together with exact $v = 1, 2$ positive-part increments for $p < q < P_1$ (`posPart_diff_eq_min`). Because $p_0 = 37$ gives $p^2 q \ge 37^2 \cdot 41 = 56129 > K$ and $p r_1 r_2 \ge 37 \cdot 41 \cdot 43 = 65231 > K$, $C_1(p,q) = D_{\lceil K/(pq) \rceil}(n)/q$ is exact and independent of $v \ge 1$, and $b = hW/(q-1) \ge \tau(n)/(q-1) > D_{\lceil K/(pq) \rceil}(n)/q = C_1$ holds strictly everywhere (also runtime-checked!).
   - **Tier 1** ($n \le 50000$, $\tau(n) \le 256$): grouped by exact $(\tau, \operatorname{sig}, \text{divisors} < 358)$.
   - **Tier 2** ($50000 < n \le 10^{10}$, $\tau(n) \le 256$): grouped by $(\tau, \operatorname{sig})$ using exact componentwise envelope $[C_p^{\min}, C_p^{\max}]$ across each bucket (lower bounds use $C_p^{\min}$, upper bounds use $C_p^{\max}$, preserving 100% outward-rounded validity). Any Tier 1/2 group with mass $< 10^{-6}$ is routed to Tier 3.
   - **Tier 3** (all remaining $n \le 10^{10}$ with $\tau(n) \le 4096$): evaluated in $O(1)$ via $d_{\mathrm{glob}}[\operatorname{sig}(n)][\tau(n)]$.

---

## 7. Certified Numerical Results ($W = 2^{60}$)

Running both the C 128-bit integer verifier (`cert_fast_int.c`, 51.83s single-core) and the independent pure Python stdlib zero-float verifier (`verify_c90a.py --workers 1`, 1658.83s single-core) on `deltas_final.txt` at $K = 13200$ yields the following exact certified numerators at scale $W = 2^{60} = 1{,}152{,}921{,}504{,}606{,}846{,}976$:

| Term | Role | `cert_fast_int.c` ($W = 2^{60}$) | `verify_c90a.py` ($W = 2^{60}$) | $\Delta$ (ULPs of $2^{-60}$) | Decimal Value |
| :--- | :--- | ---: | ---: | ---: | ---: |
| $I_0^+$ | Upper bound on $1 - Q_{\mathcal{P}_0}$ | `186620946973155129` | `186620946973155129` | `0` | `0.161867868` |
| $L_{\mathrm{fin}}^+$ | Upper bound on $\sum_{37 \le p \le 119993} L_p^{\mathrm{sc}}$ | `1940174615592839389` | `1940174615592839389` | `0` | `1.682833226` |
| $L_{\mathrm{mid}}^+$ | Upper bound on $\sum_{119993 < p \le 10^7} L_p^{\mathrm{sc}}$ | `3079898462978075` | `3079898462978075` | `0` | `0.002671386` |
| $L_{\mathrm{tail}}^+$ | Upper bound on $\sum_{p > 10^7} L_p^{\mathrm{sc}}$ | `184487851906288` | `184487851906288` | `0` | `0.000160017` |
| $G_p^-$ | Lower bound on small-divisor exclusions | `924533060172520221` | `924533060172914704` | `+394483` | `0.801904601` |
| $\Lambda^-$ | Lower bound on cross-prime exclusions | `30904478379515399` | `30904478379515399` | `0` | `0.026805362` |
| $R_{\mathrm{thm3}}^-$ | Lower bound on Theorem 2–3 joint reduction | `21866267367524539` | `21866267367524539` | `0` | `0.018965963` |
| **$U_{\mathrm{tot}}^+$** | **Total upper bound** ($U_{\mathrm{pos}} - U_{\mathrm{neg}}$) | **`1152756142961318722`** | **`1152756142960924239`** | **`-394483`** | **`0.999856571`** |
| **Margin** | **$2^{60} - U_{\mathrm{tot}}^+$** | **`165361645528254`** | **`165361645922737`** | **`+394483`** | **`0.000143429`** |

Six of the seven independent components ($I_0^+$, $L_{\mathrm{fin}}^+$, $L_{\mathrm{mid}}^+$, $L_{\mathrm{tail}}^+$, $\Lambda^-$, and the full 3-tier backward Bellman reduction $R_{\mathrm{thm3}}^-$ across 11,290 primes and 5,939 groups) agree **bit-for-bit (`0 ULPs` difference at $2^{-60} \approx 8.67 \times 10^{-19}$)** between the independent C and pure-Python implementations. On $G_p^-$ for $p \le 825$, `verify_c90a.py` merges identical `(tau, clamped_exps)` probability masses prior to the final floor division, yielding a strictly tighter valid lower bound by $394{,}483 / 2^{60} \approx 3.42 \times 10^{-13}$.

Since both independent zero-float verifiers establish
$$U_{\mathrm{tot}}^+ \le \frac{1152756142961318722}{1152921504606846976} = 0.999856571\ldots < 1,$$
no distinct covering system with minimum modulus $d_1 \ge 13200$ can exist. Therefore **$C_{90} \le 13199$**. $\blacksquare$

---

## 8. Independent Zero-Trust Verification & Compute Provenance

1. **Lean 4.36.0 Formal Proof (`C90aCovering.lean`):**
   - Command: `lean -DwarningAsError=true C90aCovering.lean` -> **exit code 0**, zero warnings, zero `sorry`, zero `native_decide`.
   - Formally proves all 20 theorems covering exact rational ordered field `Q`, distortion stage bounds & identity, Theorem 1 hybrid step & Shearer ratio induction & exclusion criterion, Theorem 2 exact convex-envelope identity / joint supermodularity / convexity in $a$, Theorem 3 affine-minimum Bellman difference propagation & positive-part increment identity, quadratic $H_0$-tail and cubic positive-part inequalities, third-moment tail growth ($p > 10^7$), kernel-verified rational Dusart exponential bounds ($B_{24}(519/200) < 6703/500$, $B_{64}(6703/500) < 664579$, and ratio $> 15 + 1/664579$ — zero axioms!), and the final rational exclusion theorem `main_c90a_13199_exclusion`.
2. **Pure Python Stdlib Zero-Float Verifier (`verify_c90a.py`):**
   - `python3 verify_c90a.py --self-test` -> **exit code 0**, all **10/10** adversarial negative controls cleanly rejected (AST zero-float detector, SHA-256 tamper, $\delta_p > 1/2$ domain violation, prime misalignment, Shearer positivity failure at $K=2$, wrong $\pi(10^7)$ / Dusart exponential tamper, inward-rounding Shearer tamper vs exact `Fraction` ground truth, `step_u_exact` support overflow guard, $v=1$ negative-increment guard `b_lo < C1_hi`, and non-strict boundary certificate $U_{\mathrm{tot}}^+ = 1$).
   - `python3 verify_c90a.py --workers 1` -> **exit code 0** (`1658.83s` single-core), independent pure-Python arbitrary-precision integer reproduction from scratch (`U_tot^+ = 1152756142960924239 / 2^60 = 0.999856571 < 1`, matching `cert_fast_int.c` bit-for-bit on 6/7 components and strictly tighter by `+3.42e-13` on $G_p^-$).
3. **C 128-Bit Outward-Rounded Verifier (`cert_fast_int.c`):**
   - Compiled cleanly with `clang -O3 -Wall -Wextra -Werror cert_fast_int.c -o cert_fast_int` (zero warnings) and verified with `./cert_fast_int deltas_final.txt 13200 10000000000 50000 120000 119993 0 12000 4096 256 1000000`.
4. **Modal Cloud Optimization Spend Log (Hard Budget Cap $\le \$0.50$):**
   - Parameter search for `deltas_final.txt` was performed on Modal CPU-only containers (`gpu=None`):
     - Run 1 (`modal_sweep1.py`, Shearer/block sweep): `19,614 vCPU-sec` = **`$0.3001`**.
     - Run 2 (`modal_opt2.py`, 11-knot spline + Adam $\delta_p$ optimizer): `10,628 vCPU-sec` = **`$0.1626`**.
   - **Total Modal Spend:** `30,242 vCPU-sec` = **`$0.4627`** (strictly below the `$0.50` cap; Modal calls permanently halted after Run 2).
