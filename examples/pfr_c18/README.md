# Marton's Conjecture (PFR) Constant Lower Bound: $C_{18} \ge 2$

**Result:** $C_{18} \ge 2$, improving Ben Green and Terence Tao's 2009 Hamming-ball lower bound $1.46601$ (`[GT2009]`). In fact, for every $K \to \infty$ along $K_m = 8 \cdot 2^m$, there exists an explicit shift-minimal downset $A_m \subseteq \mathbb{F}_2^{16m^6 + m}$ with exact doubling $\sigma[A_m] = |A_m + A_m| / |A_m| \in [2^{m-2}, 8 \cdot 2^m]$ that cannot be covered by fewer than $2^{2m-2} = K_m^2 / 256$ cosets of **any** subspace $H$ of cardinality $|H| \le |A_m|$.

**Formal verification:** 100% standalone Pure Lean 4 (`v4.36.0`), zero Mathlib dependencies, zero `sorry`, zero floating-point arithmetic, depending only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Construction & Proof Sketch (10 lines)

Fix any integer $m \ge 5$, and set $N = 8m^6$, $n_1 = 2N = 16m^6$, and $n = n_1 + m$.
Choose the largest integer $R_1 \le N$ such that the Hamming ball $H_{R_1}(n_1) = \{x \in \mathbb{F}_2^{n_1} : \|x\| \le R_1\}$ satisfies $|H_{R_1}(n_1)| \le 2^{n_1 - m}$. Define the **core + halo** union (a shift-minimal downset in $\mathbb{F}_2^n$):
$$
A_m \;:=\; \underbrace{\bigl(H_{R_1}(n_1) \times \{0\}^m\bigr)}_{B_1} \;\cup\; \underbrace{H_m(n_1 + m)}_{B_2} \;\subseteq\; \mathbb{F}_2^{n_1 + m}.
$$

1. **Tight cardinality of $B_1$ and $A_m$:** By an elementary binomial Chernoff bound at $u = 4m^3$, $s_0 = u(m+4)$, we have $|H_{N - s_0}(n_1)| \le 2^{n_1 - m - 3}$, while $|H_N(n_1)| \ge 2^{n_1 - 2}$. By maximality of $R_1$ and $\binom{n_1}{R_1+1}/\binom{n_1}{R_1} \le 3$, we obtain $R_1 > N - s_0$ and
   $$2^{n_1 - m - 2} \;\le\; |B_1| \;\le\; 2^{n_1 - m}.$$
   Since $|B_2| \le |H_{2m}(n)| \le (n+1)^{2m} \le 2^{14 m^2} \le 2^{n_1 - m - 2} \le |B_1|$, we get $|B_1| \le |A_m| \le 2|B_1| \le 2^{n_1 - m + 1}$.

2. **Small doubling ($K_m \le 8 \cdot 2^m$) via boundary stability of $B_1$:**
   Because $R_1 > N - s_0$ and $(4m+1)(s_0 + m) \le N$, shifting Hamming weight by $+m$ multiplies each binomial coefficient in $[R_1 - m + 1, R_1]$ by at most $\bigl(\frac{N+s_0+m}{N-s_0-m}\bigr)^m \le 2$ (by Bernoulli's inequality), giving the perturbation bound $|H_{R_1 + m}(n_1)| \le 3 |H_{R_1}(n_1)| = 3|B_1|$. Therefore:
   - $|B_1 + B_1| \le 2^{n_1} \le 4 \cdot 2^m |B_1|$,
   - $|B_1 + B_2| \le 2^m |H_{R_1 + m}(n_1)| \le 3 \cdot 2^m |B_1|$,
   - $|B_2 + B_2| = |H_{2m}(n)| \le |B_1| \le 2^m |B_1|$.
   Summing gives $|A_m + A_m| \le (8 \cdot 2^m)|B_1| \le (8 \cdot 2^m)|A_m|$. Conversely, $\{0,1\}^m \times H_{R_1}(n_1) \subseteq B_1 + B_2 \subseteq A_m + A_m$ implies $|A_m + A_m| \ge 2^m |B_1| \ge 2^{m-2} |A_m|$, so the exact doubling $\sigma[A_m] \in [2^{m-2}, 8 \cdot 2^m] \to \infty$.

3. **Quadratic coset-covering lower bound ($\tau[A_m] \ge 2^{2m-2} = K_m^2 / 256$):**
   Let $H \subseteq \mathbb{F}_2^n$ be **any** linear subspace with $|H| \le |A_m| \le 2^{n_1 - m + 1}$. By Gaussian elimination / induction on $n$ (`exists_complement_mask`), there exists a set $J \subseteq \{1,\dots,n\}$ of size $|J| = \dim H \le n_1 - m + 1$ such that $H \cap \mathbb{F}_2^{[n] \setminus J} = \{0\}$. Every coset $c + H$ meets the complementary coordinate subspace $U = \mathbb{F}_2^{[n] \setminus J}$ in at most one point, so any covering $A_m \subseteq \bigcup_{c \in T} (c + H)$ satisfies
   $$|T| \;\ge\; |A_m \cap U| \;\ge\; |B_2 \cap U| \;=\; |H_m(n - |J|)| \;\ge\; |H_m(2m - 1)| \;\ge\; 2^{2m - 2} \;=\; \frac{(8 \cdot 2^m)^2}{256}.$$
   Taking $m \to \infty$ yields $C_{18} \ge 2$.

## Verification

Requires only Lean 4 (`v4.36.0`, zero external packages):

```bash
lean C18LowerBound.lean
```

Expected output (exit code `0`, zero warnings, zero errors):

```text
'PFRC18.c18_quadratic_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Author & Attribution

- **Author:** Rahim Iqbal (`@abdulrahimiqbal`)
- **AI Assistance:** Proof search, Lean 4 formalization, and verification scripts were developed with AI assistance and verified completely by the Lean 4.36.0 kernel.
