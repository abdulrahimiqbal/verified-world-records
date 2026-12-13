# Complete Proof of Erdős Problem #338 (`bounded_by_order`) & HHP (2007) Conjecture 1

## 1. Statements and Context

Let $A \subseteq \mathbb{N}$ be a set of nonnegative integers. For $r \in \mathbb{N}$, define the ordinary and restricted $r$-fold sumsets:
$$S_r(A) := \left\{\sum_{x \in T} x : T \text{ finite multiset in } A,\; |T| \le r\right\}, \qquad R_r(A) := \left\{\sum_{x \in F} x : F \subseteq A \text{ finite},\; |F| \le r\right\}.$$
Write `HasOrder A h` if $[N_1, \infty) \cap \mathbb{N} \subseteq S_h(A)$ for some $N_1$, and `HasRestrictedOrder A t` if $[N_2, \infty) \cap \mathbb{N} \subseteq R_t(A)$ for some $N_2$.

In 1980, Erdős and Graham (*Acta Arith.* 37, 201–207; `erdosproblems.com/338`) asked whether the restricted order of an asymptotic basis (when it exists) can be bounded solely in terms of its ordinary order $h$. Kelly (1957) and Hennecart (2005) established the exact value $f(2) = 4$. Hegyvári, Hennecart, and Plagne (2007) proved $f(h) \ge 2^{h-2} + h - 1$ for $h \ge 3$ and posed Conjecture 1 asking whether there exists $k(h) < \infty$ such that every asymptotic basis $A$ of order $h$ has bounded gaps in its exact $k(h)$-fold restricted sumset $k(h) \times A$.

On November 15, 2026, Chen, Yang, and Zhao (`arXiv:2611.33191`) proved the local-to-global principle for restricted order and resolved the finite-deletion questions of Erdős and Graham. Their bound $\operatorname{ord}_R(A) \le K + H$ depended on $A$ in two places: (i) a qualitative invocation of [HHP03] (`d_(R_h(A)) > 0`) without a uniform bound depending only on $h$, and (ii) a non-effective compactness/diagonalization argument in $\widehat{\mathbb{Z}}$ (`Theorem 3`) giving a local completeness bound $H$ depending on $A$.

We resolve both bottlenecks with two self-contained lemmas (Lemmas 1 and 4 below), yielding a completely uniform bound $f(h)$ depending only on $h$ (Theorem 1), resolving HHP (2007) Conjecture 1 (Theorem 2), and establishing improved explicit lower bounds $f(3) \ge 7$ and $f(4) \ge 16$ (Theorems 3–4). Every theorem and helper lemma—including Finite Kneser and Kneser's 1953 Infinite Addition Theorem in $\mathbb{N}$—is formally verified in Lean 4 + Mathlib under `lean/`.

---

## 2. Lemma 1: The Support-Peeling Inequality

**Lemma 1 (`Erdos338.card_ordSumset_Icc_le`).** *For every $A \subseteq \mathbb{N}$ and every $h, N \in \mathbb{N}$,*
$$|S_h(A) \cap [0, N]| \;\le\; \sum_{r = 0}^h \binom{h}{r} |R_r(A) \cap [0, N]| \;\le\; 2^h |R_h(A) \cap [0, N]|.$$

*Proof.* For each $r \in \{0, \dots, h\}$ and each $s \in R_r(A) \cap [0, N]$, fix once and for all a finite set $F_{r, s} \subseteq A$ with $|F_{r, s}| \le r$ and $\sum_{y \in F_{r, s}} y = s$.

Given $n \in S_h(A) \cap [0, N]$, choose a multiset $T$ in $A$ with $|T| \le h$ and $\sum_{x \in T} x = n$. Construct a sequence $(r_k, s_k, U_k)$ maintaining:
$$0 \le r_k \le h, \qquad s_k \in R_{r_k}(A) \cap [0, N], \qquad U_k \text{ multiset in } A, \qquad r_k + |U_k| \le h, \qquad s_k + \sum_{x \in U_k} x = n.$$
- **Base ($k = 0$):** Let $A_0 := \operatorname{supp}(T) \subseteq A$, $r_0 := |A_0|$, $s_0 := \sum_{x \in A_0} x$, and $U_0 := T - A_0$. Since $A \subseteq \mathbb{N}$, $0 \le s_0 \le n \le N$ and $r_0 + |U_0| = |T| \le h$.
- **Step:** If there exists $x \in U_k$ with $x \notin F_{r_k, s_k}$, set $r_{k+1} := r_k + 1$, $s_{k+1} := s_k + x$, $U_{k+1} := U_k - \{x\}$. Since $|U_k| \ge 1$, $r_{k+1} \le h$. Since $x \in A \setminus F_{r_k, s_k}$, $F_{r_k, s_k} \cup \{x\} \subseteq A$ has cardinality $\le r_{k+1}$ and sum $s_{k+1}$, so $s_{k+1} \in R_{r_{k+1}}(A) \cap [0, N]$.

Because $|U_k|$ drops by $1$ at each step, the process terminates at a triple $(r, s, U)$ with $0 \le r \le h$, $s \in R_r(A) \cap [0, N]$, $|U| \le h - r$, every element of $U$ in $F_{r, s}$, and $n = s + \sum U$.

For fixed $(r, s)$ with $d := |F_{r, s}| \le r$, the number of multisets $U$ supported in $F_{r, s}$ of size $\le h - r$ is $1 \le \binom{h}{r}$ if $d = 0$, and by the hockey-stick identity
$$\sum_{j = 0}^{h - r} \binom{d + j - 1}{j} = \binom{d + h - r}{h - r} \le \binom{h}{h - r} = \binom{h}{r}$$
if $d \ge 1$. Summing over $r$ and $s$ yields $|S_h(A) \cap [0, N]| \le \sum_{r=0}^h \binom{h}{r} |R_r(A) \cap [0, N]| \le 2^h |R_h(A) \cap [0, N]|$. $\square$

**Corollary 1 (`Erdos338.eventually_two_pow_mul_resSumset_ge`).** *If `HasOrder A h` ($h \ge 1$), then $\underline{d}(R_h(A)) \ge 2^{-h}$. In particular, for all sufficiently large $N$, $2^{h+1} |R_h(A) \cap [1, N]| \ge N$.*

---

## 3. Uniform Local Completeness in Finite Cyclic Groups

Fix $M \ge 1$ and $G := \mathbb{Z}/M\mathbb{Z}$. Let $S \subseteq G$ be nonempty, and let $\mathcal{E}$ be a finite token set with $\operatorname{val} : \mathcal{E} \to G$ satisfying $E_0 := \operatorname{val}(\mathcal{E})$ disjoint from $S$. Define
$$\mathcal{R}_r(S, \mathcal{E}) := \left\{\sum_{i=1}^a s_i + \sum_{\tau \in U} \operatorname{val}(\tau) : a \ge 0,\; s_i \in S,\; U \subseteq \mathcal{E},\; a + |U| \le r\right\} \subseteq G,$$
and $\Sigma(\mathcal{E}) := \{\sum_{\tau \in U} \operatorname{val}(\tau) : U \subseteq \mathcal{E}\}$.

**Lemma 2 (`Erdos338.finite_group_resSumset_card_ge`).** *If $h \ge 1$ and $\bigcup_{j=0}^{h-1}(S + j(S \cup E_0)) = G$, then $2^h |\mathcal{R}_h(S, \mathcal{E})| \ge M$.*

*Proof.* Lift $\mathcal{E}$ injectively to $\widetilde{E} \subseteq \mathbb{Z}_{>0}$ with $\phi(\tau) \bmod M = \operatorname{val}(\tau)$. Set $B := \max(\{0\} \cup \widetilde{E}) + 1$ and $A := \widetilde{E} \cup \{n \ge B : n \bmod M \in S\}$. Every $n \ge B + h(B + M)$ lies in $S_h(A)$, so `HasOrder A h`, while every $x \in R_h(A)$ satisfies $x \bmod M \in \mathcal{R}_h(S, \mathcal{E})$. Comparing lower densities via Corollary 1 gives $2^{-h} \le \underline{d}(R_h(A)) \le |\mathcal{R}_h(S, \mathcal{E})| / M$. $\square$

**Lemma 3 (`Erdos338.finite_group_disjoint_pairs`).** *For $r, Q \ge 1$, let $D_{r, Q} \subseteq G$ be the set of $n \in G$ admitting $Q$ representations $(a_k, \vec{s}_k, G_k)$ of length $a_k + |G_k| \le 2r$ with $G_1, \dots, G_Q \subseteq \mathcal{E}$ pairwise disjoint. With $m := |\mathcal{R}_r(S, \mathcal{E})|$ and $e := |\mathcal{R}_{r-1}(S, \mathcal{E})|$, we have $0 \in D_{r, Q}$ and*
$$m^2 \;\le\; M |D_{r, Q}| + r(4Q - 3) e M.$$

*Proof.* Fix one representation $(a_x, \vec{s}_x, F_x)$ for each $x \in \mathcal{X} := \mathcal{R}_r(S, \mathcal{E})$. Removing $\tau \in F_y$ sends $y$ injectively to $y - \operatorname{val}(\tau) \in \mathcal{R}_{r-1}(S, \mathcal{E})$, so $|\{y \in \mathcal{X} : \tau \in F_y\}| \le e$. Hence $\mathcal{P} := \{(x, y) \in \mathcal{X}^2 : F_x \cap F_y = \emptyset\}$ satisfies $|\mathcal{P}| \ge m^2 - rme$. For $n \notin D_{r, Q}$, every $(x, y) \in \mathcal{P}$ with $x + y = n$ has $F_x \cup F_y \ne \emptyset$ (else repeating $Q$ times puts $n \in D_{r, Q}$); a maximal pairwise-disjoint subfamily $\mathcal{M}$ has $|\mathcal{M}| \le Q - 1$, covering union $V$ of size $\le 2r(Q - 1)$, giving $p_n \le 2 e |V| \le 4r(Q - 1)e$. Summing $p_n$ over $n \in G$ and bounding $p_n \le m \le M$ on $D_{r, Q}$ yields the inequality. $\square$

**Lemma 4 (`Erdos338.uniform_finite_group_completeness`).** *For every $h \ge 1$, there exists an explicit integer $H(h) \ge 1$ depending only on $h$ such that whenever $\bigcup_{j=0}^{h-1}(S + j(S \cup E_0)) = G$ and $\langle S \rangle + \Sigma(\mathcal{E}) = G$, we have $\mathcal{R}_{H(h)}(S, \mathcal{E}) = G$.*

*Proof.* Define positive integers downwards for $r = h, h - 1, \dots, 1$:
$$D_h := 2^h, \qquad s_r := 4 D_r^2, \qquad Q_r := (s_r - 2) + 2r(s_r - 1) + 1, \qquad D_{r-1} := 2r(4Q_r - 3) D_r^2,$$
and set $H(h) := \max\bigl(\max_{1 \le r \le h}((2r + 1)s_r - 2),\; 2(4Q_1 - 3)D_1^2\bigr)$.

By Lemma 2, $D_h |\mathcal{R}_h(S, \mathcal{E})| \ge M$. Let $r \in \{1, \dots, h\}$ be least with $D_r |\mathcal{R}_r(S, \mathcal{E})| \ge M$.
- **Subcase A:** $r \ge 2$ (so $D_{r-1} e < M$), or $r = 1$ (so $e = 1$) and $M \ge 2(4Q_1 - 3) D_1^2$. By Lemma 3, $2 D_r^2 |D_{r, Q_r}| \ge M$, whence $s_r |D_{r, Q_r}| \ge 2 M$. Letting $H := \operatorname{Stab}(s_r D_{r, Q_r}) \le G$, the $s_r$-fold Finite Kneser Addition Theorem (`Erdos338.kneser_subgroup_index_le`) gives $M \ge |s_r D| \ge s_r |D + H| - (s_r - 1)|H| \ge 2M - (s_r - 1)|H|$, so $[G : H] \le s_r - 1$, and $0 \in D \implies H \subseteq s_r D_{r, Q_r}$. For any $x \in G$, pigeonhole on partial sums in $G/H$ yields a minimal coset representative $e_0 \in x + H$ of length $\le [G : H] - 1 \le s_r - 2$; writing $x - e_0 = d_1 + \dots + d_{s_r}$ ($d_i \in D_{r, Q_r}$) and selecting pairwise-disjoint token sets greedily (forbidden set has size $\le (s_r - 2) + 2r(s_r - 1) = Q_r - 1 < Q_r$) represents $x$ with length $\le (2r + 1)s_r - 2 \le H(h)$.
- **Subcase B:** $r = 1$ and $M < 2(4Q_1 - 3) D_1^2$. Applying minimal coset representation to $H = \{0\}$ represents every $x \in G$ with length $\le M - 1 < H(h)$. $\square$

---

## 4. Uniform Arithmetic Progression Avoiding Finite Sets (Lemma 5) & Main Theorems

**Lemma 5 (`Erdos338.uniform_ap_avoiding_F`).** *For integers $h \ge 1$ and $b \ge 0$, define downwards for $r = h, \dots, 1$:*
$$D_h := 2^{h+1}, \qquad L_r := 16 D_r^2, \qquad Q_r := b + \sum_{j = r+1}^h 2j L_j + 2r(L_r - 1) + 1, \qquad D_{r-1} := 64 r Q_r D_r^2,$$
*and $K(h, b) := \sum_{r=1}^h 2r L_r$. If `HasOrder A h` and $0 \notin A$, then there exist $g \ge 1$, $N_0 \ge 1$, and $0 \le a < g$ such that for every finite $F \subseteq A$ with $|F| \le b$,*
$$[N_0, \infty) \cap (a + g \mathbb{Z}) \;\subseteq\; R_{K(h, b)}(A \setminus F).$$

*Proof.* By Corollary 1, $D_h |R_h(A) \cap [1, N]| \ge N$ for all large $N$. For each large $N$, letting $r \in \{1, \dots, h\}$ be least with $D_r |R_r(A) \cap [1, N]| \ge N$, disjoint-pair counting (`Erdos338.nat_disjoint_pairs`) gives $4 D_r^2 |D_{r, Q_r} \cap [1, 2N]| \ge 3 N$, so $L_r |C_r \cap [0, 2N]| \ge 12 N$ where $C_r := D_{r, Q_r} \cup \{0\}$. Dropping the finitely many finite sets $C_r$ ($r \notin I$), the infinite sets $\{C_r : r \in I\}$ (each repeated $L_r$ times) satisfy $\sum_{r \in I} L_r |C_r \cap [0, X]| \ge 3 X$ for all sufficiently large $X$. By Kneser's 1953 Infinite Addition Theorem in $\mathbb{N}$ (`Erdos338.kneser_infinite_ap`), $\sum_{r \in I} L_r C_r$ contains $[N_0, \infty) \cap (a + g \mathbb{Z})$ for some $g \ge 1, N_0 \ge 1, a < g$. Selecting disjoint representations of size $\le 2r$ in decreasing order of $r \in I$ ensures the forbidden set at step $(r, \ell)$ has size $\le Q_r - 1 < Q_r$, avoiding $F$ and all previously chosen summands. $\square$

**Theorem 1 (`Erdos338.erdos_338.variants.bounded_by_order`).** *Set $f(0) := 0$, $f(1) := 1$, and $f(h) := K(h, H(h)) + H(h)$ for $h \ge 2$. If `HasOrder A h` and `∃ t, HasRestrictedOrder A t`, then `HasRestrictedOrder A (f h)`.*

*Proof.* $h = 0$ is vacuous and $h = 1$ is immediate. For $h \ge 2$, pass to $A' := A \setminus \{0\}$ (preserving `HasOrder` and `HasRestrictedOrder`). Apply Lemma 5 with $b = H(h)$ to obtain $[N_0, \infty) \cap (a + g \mathbb{Z}) \subseteq R_{K(h, H(h))}(A' \setminus F)$ for all $|F| \le H(h)$. Reducing $A'$ modulo $g$ into infinite classes $S$ and finite exceptions $\mathcal{E}$ satisfies both hypotheses of Lemma 4, yielding for every $v \in \mathbb{Z}/g\mathbb{Z}$ a finite set $E_v \subseteq A'$ with $|E_v| \le H(h)$ and $e_v := \sum E_v \equiv v - a \pmod g$. For any $n \ge N_0 + \max_v e_v$ with $v = n \bmod g$, we have $n - e_v \in [N_0, \infty) \cap (a + g \mathbb{Z}) \subseteq R_{K(h, H(h))}(A' \setminus E_v)$, giving $U_n \sqcup E_v \subseteq A'$ of size $\le f(h)$ summing to $n$. $\square$

**Theorem 2 (`Erdos338.hhp_2007_conjecture_1`).** *For every $h \ge 2$, taking $K_0(h) := K(h, 0)$ in Lemma 5 gives $[N_0, \infty) \cap (a + g\mathbb{Z}) \subseteq R_{K_0(h)}(A \setminus \{0\})$. Padding any representation $U$ ($|U| \le K_0(h)$) to exact size $K_0(h)$ from a fixed set $C_{\mathrm{pad}} \subseteq A \setminus \{0\}$ of size $2 K_0(h)$ shifts each element by at most $C := \sum C_{\mathrm{pad}}$, proving $\Delta(K_0(h) \times A) \le g + C < \infty$.* $\square$

---

## 5. Improved Explicit Lower Bounds ($f(3) \ge 7$, $f(4) \ge 16$)

Both are formally verified in `lean/Erdos338/Records.lean` and independently checked by exact integer DP in `verify_all.py`:
- **$A_3 = \{3, 10\} \cup \{12q : q \ge 1\} \cup \{12q + 1 : q \ge 1\}$:** exact order $3$, exact restricted order $7$ (worst residue $9 \pmod{12}$ requires $3 + 6 \cdot 1$), deletion-robust.
- **$A_4 = \{3, 10, 28\} \cup \{30q : q \ge 1\} \cup \{30q + 1 : q \ge 1\}$:** exact order $4$, exact restricted order $16$ (worst residue $27 \pmod{30}$ requires $3 + 10 + 14 \cdot 1$), deletion-robust.
