# Improved Upper and Lower Bounds on the Stanley–Wilf Limit of $\mathrm{Av}(1324)$ (Constant `30a`)

**Main Theorems (Double-Sided Improvement on Constant `30a`):**
Let $C_{30a} := \mathrm{gr}(\mathrm{Av}(1324)) = \lim_{n \to \infty} |\mathrm{Av}_n(1324)|^{1/n}$ be the Stanley–Wilf limit of the permutation pattern $1324$. We prove unconditionally and with zero-float machine-verified rational certificates:

1. **Theorem 1 (New Upper Bound):**
   $$C_{30a} \;\le\; \frac{112501049}{8571860} \;=\; 13.1244617854\ldots \;<\; \frac{1312447}{100000} \;=\; \mathbf{13.12447} \;<\; 13.1245.$$
   This improves the previous best rigorous upper bound $13.167248$ of Brignall (`[Bri2026]`, arXiv:2610.02535) by $0.042786$, and also beats Brignall's unverified $k=5$ numerical estimate ($13.1498$) and Section 6 refinement ($13.143$).

2. **Theorem 2 (New Lower Bound):**
   $$C_{30a} \;\ge\; \frac{104561}{10000} \;=\; \mathbf{10.4561}.$$
   This improves the previous best lower bound $10.412263$ of Norton (`[N2026]`, arXiv:2608.20292v3) by $0.043837$, and also improves the recent unrefereed candidate $10.42$ of Pinho (`[RP2026]`) by $0.0361$.

All numerical inequalities in both proofs are certified without floating-point arithmetic by two completely independent zero-float verifiers — pure Python 3 stdlib (`verify_30a_exact.py`, `fractions.Fraction`/`int` only) and standalone C11 (`verify_30a_exact.c`, 192-bit integer-mantissa software dyadic intervals + exact `__int128` arithmetic, zero hardware floats, zero external libraries) — together with a standalone zero-Mathlib Lean 4.36.0 formalization (`StanleyWilf1324Core.lean`, `0 sorry`, `0 native_decide`).

---

# Part I: Proof of the Upper Bound $C_{30a} \le 13.12446179 < 13.12447 < 13.1245$

## 1.1 Greedy Staircase Coloring, Domino Projection, and the Exact $\Delta$-Window Characterization

Recall from Bevan–Brignall–Elvey Price–Pantone (`[BBEP2020]`, *J. Combin. Theory Ser. A* 170 (2020), arXiv:1711.10325v3, Prop. 1) that every permutation $\pi \in \mathrm{Av}_n(1324)$ admits a canonical greedy gridding in the descending $(\mathrm{Av}(213), \mathrm{Av}(132))$ staircase, whose cells are indexed $c = 1, 2, 3, \dots$ descending from the top left:
- Odd cells $2s - 1$ avoid $213$; even cells $2t$ avoid $132$.
- For every $s \ge 1$, cell $2s - 1$ lies strictly **above** every cell $c \ge 2s$ (with $(2s-1, 2s)$ sharing a column).
- For every $t \ge 1$, cell $2t$ lies strictly **left** of every cell $c \ge 2t + 1$ (with $(2t, 2t+1)$ sharing a row).

Color every point of $\pi$ in an odd cell **blue** ($B$) and every point in an even cell **red** ($R$). Let $p = |B|$ and $q = |R|$ ($p + q = n$). Because cells of the same parity are separated in both coordinates (descending from top-left to bottom-right), the blue points form a $213$-avoiding subpermutation and the red points form a $132$-avoiding subpermutation.

**Lemma 1.1 (Ordering of Color Pairs and Domino Projection).**
*Let $b$ be a blue point (in odd cell $2s - 1$) and $r$ be a red point (in even cell $2t$) of $\pi \in \mathrm{Av}_n(1324)$.*
1. *If $\mathrm{val}(b) < \mathrm{val}(r)$, then $2t < 2s - 1$ and hence $\mathrm{pos}(r) < \mathrm{pos}(b)$.*
2. *If $\mathrm{pos}(b) < \mathrm{pos}(r)$, then $2s - 1 < 2t$ and hence $\mathrm{val}(b) > \mathrm{val}(r)$.*
3. *Lifting all blue values above all red values (while preserving all $x$-positions, the internal value order of $B$, and the internal value order of $R$) yields a vertical domino $\delta(\pi) \in \mathcal{D}_n$ (top cell $\mathrm{Av}(213)$, bottom cell $\mathrm{Av}(132)$, avoiding $1324$).*
4. *Let $w_v(\pi) \in \{B, R\}^n$ be the value-order word of $\pi$, whose $k$-th letter is the color of the entry of value $k$. Then the map $\pi \mapsto (\delta(\pi), w_v(\pi))$ is injective.*

*Proof.*
(1) If $2s - 1 < 2t$, then odd cell $2s - 1$ lies strictly above cell $2t$, forcing $\mathrm{val}(b) > \mathrm{val}(r)$, contradiction. Thus $2t < 2s - 1$, and even cell $2t$ lies strictly left of cell $2s - 1$, forcing $\mathrm{pos}(r) < \mathrm{pos}(b)$.
(2) Contrapositive of (1).
(3) In the lifted vertical grid $(\mathrm{Av}(213) / \mathrm{Av}(132))$, a $1324$ occurrence must consist of a red ascent $(r', r)$ and a blue ascent $(b, b')$ interleaved in position: $\mathrm{pos}(r') < \mathrm{pos}(b) < \mathrm{pos}(r) < \mathrm{pos}(b')$, with $\mathrm{val}(r') < \mathrm{val}(r)$ and $\mathrm{val}(b) < \mathrm{val}(b')$. By (2), $\mathrm{pos}(b) < \mathrm{pos}(r)$ forces $\mathrm{val}(b) > \mathrm{val}(r)$ in $\pi$. Hence in $\pi$ we have $\mathrm{val}(r') < \mathrm{val}(r) < \mathrm{val}(b) < \mathrm{val}(b')$ at positions $\mathrm{pos}(r') < \mathrm{pos}(b) < \mathrm{pos}(r) < \mathrm{pos}(b')$, which is an occurrence of $1324$ in $\pi$, contradiction.
(4) The domino $\delta(\pi)$ specifies the exact color at every position, the internal value ranks among blue points, and the internal value ranks among red points; $w_v(\pi)$ restores the exact interleaving of blue and red values, uniquely reconstructing $\pi$. $\square$

Index the blue points by increasing internal value rank $i \in \{0, \dots, p-1\}$ with positions $\mathrm{pos}_B(i)$, and the red points by increasing internal value rank $j \in \{0, \dots, q-1\}$ with positions $\mathrm{pos}_R(j)$. Define the **exact span** of each point (which depends *only* on the domino $\delta(\pi)$):
$$\Delta_B(i) \;:=\; \max\bigl(\{0\} \cup \{k - i : i < k < p,\; \mathrm{pos}_B(k) > \mathrm{pos}_B(i)\}\bigr),$$
$$\Delta_R(j) \;:=\; \max\bigl(\{0\} \cup \{j - l : 0 \le l < j,\; \mathrm{pos}_R(l) < \mathrm{pos}_R(j)\}\bigr).$$
Notice that $\Delta_B(i) = 0$ if and only if blue point $i$ is a right-to-left maximum (external / leaf), and $\Delta_R(j) = 0$ if and only if red point $j$ is a left-to-right minimum (external / leaf).

**Theorem 1.2 (Exact $\Delta$-Window Characterization).**
*In $w_v(\pi)$ for $\pi \in \mathrm{Av}_n(1324)$, there is NO blue entry $b$ (internal blue rank $i$) appearing before a red entry $r$ (internal red rank $j$) such that, letting $t_B$ be the number of blue entries strictly between $b$ and $r$ in $w_v(\pi)$ and $t_R$ be the number of red entries strictly between $b$ and $r$ in $w_v(\pi)$, both*
$$t_B < \Delta_B(i) \qquad \text{and} \qquad t_R < \Delta_R(j).$$

*Proof.*
Suppose to the contrary that blue $b$ (rank $i$) precedes red $r$ (rank $j$) in $w_v(\pi)$ with $t_B < \Delta_B(i)$ and $t_R < \Delta_R(j)$.
1. Since $t_B \ge 0$ and $\Delta_B(i) > t_B$, let $k := i + \Delta_B(i) > i$ be the witness blue rank with $\mathrm{pos}_B(k) > \mathrm{pos}_B(i)$. Because there are only $t_B \le k - i - 1$ blue entries strictly between $b$ and $r$ in $w_v(\pi)$, the blue entry $b'$ of rank $k$ appears *after* $r$ in $w_v(\pi)$, so $\mathrm{val}(r) < \mathrm{val}(b')$ and $\mathrm{pos}(b) < \mathrm{pos}(b')$.
2. Symmetrically, since $\Delta_R(j) > t_R \ge 0$, let $l := j - \Delta_R(j) < j$ be the witness red rank with $\mathrm{pos}_R(l) < \mathrm{pos}_R(j)$. Because there are only $t_R \le j - l - 1$ red entries strictly between $b$ and $r$, the red entry $r'$ of rank $l$ appears *before* $b$ in $w_v(\pi)$, so $\mathrm{val}(r') < \mathrm{val}(b)$ and $\mathrm{pos}(r') < \mathrm{pos}(r)$.
3. Since $b$ precedes $r$ in $w_v(\pi)$, we have $\mathrm{val}(b) < \mathrm{val}(r)$, so Lemma 1.1(1) forces $\mathrm{pos}(r) < \mathrm{pos}(b)$.
Combining (1)–(3) yields $\mathrm{pos}(r') < \mathrm{pos}(r) < \mathrm{pos}(b) < \mathrm{pos}(b')$ and $\mathrm{val}(r') < \mathrm{val}(b) < \mathrm{val}(r) < \mathrm{val}(b')$, forming an occurrence of $1324$ in $\pi$ (formalized in `StanleyWilf1324.delta_window_excludes_1324`). Contradiction. $\square$

Note that setting $\Delta_B, \Delta_R$ capped at $1$ recovers Brignall's adjacent-forbidden-pair rule ($t_B = t_R = 0$, i.e., no internal blue immediately followed by internal red). Capping at $2$ adds the genuinely new distance-2 exclusions: a blue letter with $\Delta_B \ge 2$ followed (with 1 blue letter between) by a red letter with $\Delta_R \ge 1$; a blue letter with $\Delta_B \ge 1$ followed (with 1 red letter between) by a red letter with $\Delta_R \ge 2$; and a blue letter with $\Delta_B \ge 2$ followed (with 1 blue and 1 red letter between) by a red letter with $\Delta_R \ge 2$.

**Theorem 1.3 (Legal-Word Constraints on $\Delta_B$ and $\Delta_R$).**
*For every domino $\delta \in \mathcal{D}_n$:*
1. $\Delta_B(p - 1) = 0$, *and for all $0 \le i < p - 1$, if $\Delta_B(i) > 0$ then $\Delta_B(i + 1) \le \Delta_B(i) - 1$. In particular, in the capped word $\bar{\Delta}_B(i) := \min(2, \Delta_B(i)) \in \{0, 1, 2\}$, every `1` is immediately followed by `0`.*
2. $\Delta_R(0) = 0$, *and for all $0 < j \le q - 1$, if $\Delta_R(j) > 0$ then $\Delta_R(j - 1) \le \Delta_R(j) - 1$. In particular, in the capped word $\bar{\Delta}_R(j) := \min(2, \Delta_R(j)) \in \{0, 1, 2\}$, every `1` is immediately preceded by `0`.*

*Proof.*
(1) Trivially $\Delta_B(p - 1) = 0$. Suppose $\Delta_B(i) = k - i > 0$ with $k > i$ maximal such that $\mathrm{pos}_B(k) > \mathrm{pos}_B(i)$. We first claim $\mathrm{pos}_B(i + 1) > \mathrm{pos}_B(i)$. If $i + 1 = k$, this is immediate. Otherwise $i + 1 < k$; if $\mathrm{pos}_B(i + 1) < \mathrm{pos}_B(i)$, then $\mathrm{pos}_B(i + 1) < \mathrm{pos}_B(i) < \mathrm{pos}_B(k)$ with values $i < i + 1 < k$, forming a $213$ pattern in the blue cell, contradiction. Hence $\mathrm{pos}_B(i + 1) > \mathrm{pos}_B(i)$. Consequently, any $k' > i + 1$ with $\mathrm{pos}_B(k') > \mathrm{pos}_B(i + 1)$ also satisfies $\mathrm{pos}_B(k') > \mathrm{pos}_B(i)$, so by maximality of $k$ we have $k' \le k$, hence $k' - (i + 1) \le k - i - 1 = \Delta_B(i) - 1$.
(2) Symmetrically, if $\Delta_R(j) = j - l > 0$ with $l < j$ minimal such that $\mathrm{pos}_R(l) < \mathrm{pos}_R(j)$, then $\mathrm{pos}_R(j - 1) < \mathrm{pos}_R(j)$ (otherwise $l < j - 1 < j$ has $\mathrm{pos}_R(l) < \mathrm{pos}_R(j) < \mathrm{pos}_R(j - 1)$, a $132$ pattern in the red cell), so any $l' < j - 1$ with $\mathrm{pos}_R(l') < \mathrm{pos}_R(j - 1)$ satisfies $l' \ge l$, hence $(j - 1) - l' \le \Delta_R(j) - 1$. Both steps are formally verified in Lean 4 (`blue_legal_word_step`, `red_legal_word_step`). $\square$

---

## 1.2 Exact Single-Catalytic-Variable Generating Function $D(z; x_1, x_2, y)$

For a domino $\delta \in \mathcal{D}_n$, assign weight:
- $x_1$ to every point with $\Delta = 1$ (either $\Delta_B = 1$ or $\Delta_R = 1$),
- $x_2$ to every point with $\Delta \ge 2$ (either $\Delta_B \ge 2$ or $\Delta_R \ge 2$),
- $y$ to every maximal contiguous run of internal points ($\Delta \ge 1$) in the blue value-order word $\bar{\Delta}_B$ and in the red value-order word $\bar{\Delta}_R$.

Let $W(\delta) := x_1^{n_1(\delta)} x_2^{n_2(\delta)} y^{r(\delta)}$ and $D(z; x_1, x_2, y) := \sum_{n \ge 0} \sum_{\delta \in \mathcal{D}_n} W(\delta) z^n$.

Recall BBEP's bijection (`[BBEP2020]`, §3) between dominoes and noncrossing interleaved upper/lower arch systems, where an upper (blue) arch connects consecutive increasing blue values $(i, i+1)$ whenever $\mathrm{pos}_B(i) < \mathrm{pos}_B(i+1)$, and a lower (red) arch connects consecutive increasing red values $(j-1, j)$ whenever $\mathrm{pos}_R(j-1) < \mathrm{pos}_R(j)$.

**Lemma 1.4 (Arch Characterization of $\Delta = 1$ vs $\Delta \ge 2$ and Internal Runs).**
1. *In any upper chain $t_1, \dots, t_m$ ($m \ge 2$) of consecutive increasing blue values enclosing subobjects $B_0, B_1, \dots, B_{m-1}$ (where $B_0$ precedes $t_1$ and $B_r$ sits between $t_r$ and $t_{r+1}$):*
   - *The terminal point $t_m$ is a right-to-left maximum ($\Delta_B = 0$, weight $1$).*
   - *Points $t_1, \dots, t_{m-2}$ each have $t_m$ at least $2$ value ranks above and to their right, so $\Delta_B \ge 2$ (weight $x_2^{m-2}$).*
   - *Point $t_{m-1}$ has value immediately below $t_m$; by `Av(213)` all blue points of $B_{m-1}$ lie strictly above $t_m$ in value and to the right of $t_{m-1}$ in position. Therefore $\Delta_B(t_{m-1}) = 1$ (weight $x_1$) if and only if $B_{m-1}$ contains NO blue points (i.e., $B_{m-1}$ is purely red), and $\Delta_B(t_{m-1}) \ge 2$ (weight $x_2$) if $B_{m-1}$ contains at least one blue point.*
   - *The chain $t_1, \dots, t_{m-1}$ forms exactly one maximal contiguous run of internal blue values (weight $y$), immediately followed in value by the leaf $t_m$.*
2. *In the lower (red) arch system scanned left-to-right, call the currently active (innermost/top) open lower arch **fresh** if NO red point has appeared since that arch was opened at its left endpoint (an `LL` point), and **stale** otherwise (either a red point appeared inside its span or it was opened as a continuation at an `LB` point).*
   - *When a lower right (`LR`) or lower both (`LB`) point closes the top open lower arch, its value immediately follows that arch's left endpoint; hence $\Delta_R = 1$ (weight $x_1$) if and only if the closed arch was **fresh**, and $\Delta_R \ge 2$ (weight $x_2$) if it was **stale**.*
   - *A maximal contiguous run of internal red values ends at every `LR` point (weight $y$) and continues across every `LB` point (weight $1$).*

Let $v$ mark the number of open lower arches in an arch prefix with no open upper arches. Split the generating function $A(z, v) = A_0(z, v) + A_1(z, v)$ where $A_1(z, v)$ counts prefixes whose topmost open lower arch is **fresh** ($A_1(z, 0) = 0$) and $A_0(z, v)$ counts those with no fresh top open lower arch ($A_0(z, 0) = A(z, 0) = D(z)$). Let $B_{\mathrm{only}}(z)$ count purely blue prefixes (no red points) and $R(z, v) = R_0(z, v) + R_1(z, v)$ count purely red prefixes (no blue points).

Decomposing by the rightmost point immediately gives the exact system:
1. **Purely blue series $B_{\mathrm{only}}(z)$:**
   $$B_{\mathrm{only}} = 1 + z B_{\mathrm{only}} + \frac{y z^2 B_{\mathrm{only}}\bigl(x_1 + x_2(B_{\mathrm{only}} - 1)\bigr)}{1 - x_2 z B_{\mathrm{only}}}.$$
   Clearing denominators gives a quadratic in $B_{\mathrm{only}}$, whose unique formal power series solution is
   $$B_{\mathrm{only}}(z) = \frac{2}{b_B + \sqrt{b_B^2 + 4 a_B}}, \qquad a_B = -x_2 z(1 - z + y z), \quad b_B = 1 - z + x_2 z - y(x_1 - x_2) z^2.$$
   Define $\alpha_B(z) := \frac{x_1 + x_2(B_{\mathrm{only}}(z) - 1)}{1 - x_2 z B_{\mathrm{only}}(z)}$.

2. **Purely red series $R(z, v) = R_0(z, v) + R_1(z, v)$:**
   A new fresh arch is created only by a lower-left (`LL`) point, so $R_1(z, v) = z v R(z, v)$. Summing `Empty`, `LI`, `LL`, `LR`, `LB`:
   $$R_0 = 1 + z R + \frac{x_1 z(y + v)}{v} R_1 + \frac{x_2 z(y + v)}{v}(R_0 - R(z, 0)).$$
   Eliminating $R_1 = z v R$ and $R_0 = (1 - z v) R$ yields the linear catalytic equation
   $$K_R(z, v)\, R(z, v) = 1 - \frac{x_2 z(y + v)}{v} R(z, 0),$$
   with kernel $K_R(z, v) = 1 - z - z v - x_1 z^2(y + v) - x_2 z(y + v)(1/v - z)$. Multiplying by $v$ gives a quadratic in $v$ whose unique formal root $v_R(z) = z u_R(z)$ has
   $$u_R(z) = \frac{x_2 y}{\tfrac{1}{2}\bigl(q_b + \sqrt{q_b^2 - 4 q_a q_c}\bigr)}, \quad q_a = z^2(1 + \Delta x \cdot z),\quad q_b = 1 - (1 + x_2)z - \Delta x\, y z^2,\quad q_c = x_2 y,$$
   where $\Delta x := x_1 - x_2$. Kernel cancellation determines $R(z, 0) = \frac{u_R(z)}{x_2(y + z u_R(z))}$ and, setting $v = z u$,
   $$R(z, z u) = \frac{c_R(z)}{\tfrac{1}{2}\bigl(q_b + \sqrt{q_b^2 - 4 q_a q_c}\bigr) - q_a u}, \qquad c_R(z) := \frac{y}{y + z u_R(z)}.$$

3. **General arch prefixes $A(z, v) = A_0(z, v) + A_1(z, v)$:**
   Decomposing by the rightmost point gives:
   - Total upper-chain contribution: $U_{\mathrm{tot}} = \frac{y z^2 A(x_1 R + x_2(A - R))}{1 - x_2 z A}$.
   - Fresh-top-arch upper-chain contribution $U_1$: the unique subobject $B_j$ containing the fresh top lower arch is either $B_{m-1}$ (giving $\frac{y z^2 A(x_1 R_1 + x_2(A_1 - R_1))}{1 - x_2 z A}$) or some $B_j$ with $j \le m - 2$ followed exclusively by purely blue subobjects $B_{j+1}, \dots, B_{m-1}$ (giving $\frac{y z^2 A_1 \alpha_B}{1 - x_2 z A}$).
   Hence:
   $$A_1 = z v A + z A_1 + \frac{y z^2 A\bigl(\Delta x\, R_1 + x_2 A_1\bigr) + y z^2 A_1 \alpha_B}{1 - x_2 z A},$$
   $$A = 1 + 2 z A + z v A + \frac{z(y + v)}{v}\bigl(\Delta x\, A_1 + x_2(A - D)\bigr) + \frac{y z^2 A(x_2 A + \Delta x\, R)}{1 - x_2 z A}.$$
   Crucially, the first equation is **linear in $A_1$**! Setting $D_d := 1 - x_2 z A$ and $L_1 := (1 - z) D_d - y z^2(x_2 A + \alpha_B)$, and substituting $R_1 = z v R$, we eliminate $A_1$ in closed form:
   $$A_1(z, v) = \frac{z v A\bigl(D_d + y z^2 \Delta x\, R\bigr)}{L_1}.$$
   Substituting $A_1$ into the equation for $A$, reparameterizing $v = z u$ (removing the $1/v$ pole at $z = 0$), and solving for $D(z)$ yields the **exact single-catalytic-variable equation**:
   $$D(z) \;=\; G\bigl(A(z, z u),\, u,\, z\bigr), \tag{1.1}$$
   where
   $$G(A, u, z) \;:=\; A + \frac{u}{x_2(y + z u)}\!\left(1 - (1 - 2z - z^2 u) A + \frac{y z^2 A(x_2 A + \Delta x\, R)}{1 - x_2 z A}\right) + \frac{\Delta x}{x_2} \frac{z^2 u A\bigl(1 - x_2 z A + y z^2 \Delta x\, R\bigr)}{L_1}. \tag{1.2}$$

We exhaustively verified that the formal power series $[z^n] D(z; 843/1000, 4/5, 4/5)$ from this recurrence matches exact domino enumeration over all $12,081$ dominoes of sizes $n = 1, \dots, 7$ with exact rational equality (`verify_30a_exact.py`, Part III).

## 1.3 Zero-Float Krawczyk Certification of $\mu(843/1000, 4/5, 4/5) < 2500000/428593$

Fix $(x_1, x_2, y) = \bigl(\frac{843}{1000}, \frac{4}{5}, \frac{4}{5}\bigr)$. By the quadratic/algebraic Bousquet-Mélou–Jehanne method (`[BMJ2006]`), differentiating (1.1) with respect to $u$ along the repeated branch $u = u^*(z)$ gives the 2×2 system:
$$F(A, u; z) \;:=\; \bigl(\partial_A G(A, u, z),\; \partial_u G(A, u, z)\bigr) \;=\; (0, 0). \tag{1.3}$$
At $z = 0$, equation (1.2) simplifies identically to $G(A, u, 0) = A + \frac{u}{x_2 y}(1 - A)$, so:
$$F(A, u; 0) = \Bigl(1 - \frac{u}{x_2 y},\; \frac{1 - A}{x_2 y}\Bigr) = (0, 0) \iff (A^*(0), u^*(0)) = (1, x_2 y),$$
with invertible Jacobian $J_F(1, x_2 y; 0) = \begin{pmatrix} 0 & -1/(x_2 y) \\ -1/(x_2 y) & 0 \end{pmatrix}$ ($\det = -1/(x_2 y)^2 \ne 0$). By the Formal Implicit Function Theorem, (1.3) admits a unique formal power series solution $(A^*(z), u^*(z)) \in \mathbb{Q}[[z]]^2$ with $(A^*(0), u^*(0)) = (1, x_2 y)$, and $D(z) \equiv G(A^*(z), u^*(z), z)$ as formal power series.

**Proposition 1.5 (Zero-Float Krawczyk Analytic Continuation).**
*Let $z_0 := \frac{428593}{2500000} = 0.1714372$. Suppose there is a finite sequence of boxes $B_k = [A_{c,k} - r_{A,k}, A_{c,k} + r_{A,k}] \times [u_{c,k} - r_{U,k}, u_{c,k} + r_{U,k}]$ over contiguous subintervals $I_k = [z_k^-, z_k^+]$ ($0 = z_0^- < z_0^+ = z_1^- < \dots < z_{m-1}^+ = z_0$) with invertible rational preconditioners $C_k \in \mathbb{Q}^{2 \times 2}$ such that:*
1. *$(1, x_2 y) \in B_0$.*
2. *On each $B_k \times I_k$, all radicands and denominators of $G$ and its second derivatives in $(A, u)$ are strictly positive (so $F$ is real-analytic on a complex neighborhood of $B_k \times I_k$).*
3. *The weighted contraction norm satisfies $\|I - C_k J_F(B_k, I_k)\|_{r_k} < 1$ and the Krawczyk operator satisfies $K_k(B_k, I_k) \subset \operatorname{int}(B_k)$.*
4. *For each $k \ge 1$, the 3-step Krawczyk point-refinement of $B_{k-1}$ at $z = z_k^-$ is contained in $B_k$.*

*Then $(A^*(z), u^*(z))$ and $D(z) = G(A^*(z), u^*(z), z)$ extend to real-analytic functions on $[0, z_0]$. Since $D(z)$ has nonnegative coefficients, Pringsheim's Theorem implies its radius of convergence satisfies $\rho(x_1, x_2, y) > z_0$, and therefore*
$$\mu(x_1, x_2, y) \;=\; \frac{1}{\rho(x_1, x_2, y)} \;<\; \frac{1}{z_0} \;=\; \frac{2500000}{428593} \;=\; 5.8330397370\ldots$$

*Proof.*
By the Krawczyk theorem (Moore 1977 / Neumaier 1990, Thm. 5.1.8), condition (3) guarantees that for every $z \in I_k$, the map $x \mapsto x - C_k F(x; z)$ is a strict contraction mapping $B_k$ into $\operatorname{int}(B_k)$, hence $F(\cdot; z) = 0$ has a unique zero $x_k(z) \in B_k$ and $J_F(x_k(z); z)$ is invertible (via the Neumann series for $C_k J_F = I - M$). By the real-analytic Implicit Function Theorem, $x_k(z)$ is real-analytic on $I_k$. Condition (1) identifies $x_0(z)$ with the formal power series $(A^*(z), u^*(z))$ near $z = 0$; condition (4) forces $x_{k-1}(z_k^-) \in B_k$, so uniqueness in $B_k$ gives $x_{k-1}(z_k^-) = x_k(z_k^-)$ and therefore $x_0, \dots, x_{m-1}$ glue into a single real-analytic curve on $[0, z_0]$. Thus $D(z)$ has no singularity on $[0, z_0]$; by Pringsheim's theorem for nonnegative power series, its dominant singularity satisfies $\rho > z_0$. $\square$

The certificate `cert_30a_ub.json` exhibits $m = 39$ explicit rational boxes with maximum weighted contraction norm $0.621081 < 1$, independently verified with zero floats by both `verify_30a_exact.py` and `verify_30a_exact.c`.

## 1.4 The $k=3$ Legal-Word $\Delta \le 2$ Shuffle Automaton and Collatz–Wielandt Proof

For any domino $\delta \in \mathcal{D}_n$, let $u(\delta) = \bar{\Delta}_B \in \{0,1,2\}^p$ and $\ell(\delta) = \bar{\Delta}_R \in \{0,1,2\}^q$, and let $s(u, \ell)$ be the number of shuffles of $u$ and $\ell$ obeying the $\Delta \le 2$ window exclusion of Theorem 1.2. We track valid shuffles by a deterministic finite history automaton $H$ whose state is $h = (\mathcal{F}, b_p, r_p)$:
- $\mathcal{F}$ is the Pareto frontier of active previously emitted blue letters (pairs $(r_b, a_r)$ with $r_b \in \{1, 2\}$ strictly decreasing and $a_r \in \{0, 1\}$ strictly increasing, where $r_b$ is the remaining blue window before expiry and $a_r$ is the count of red letters emitted since that blue letter).
- $b_p \in \{0, 1\}$ (resp. $r_p \in \{0, 1\}$) indicates whether the most recently emitted blue (resp. red) letter was internal ($\ge 1$).
- On emitting blue level $d \in \{0, 1, 2\}$: decrement every $r_b$ by $1$, drop expired entries ($r_b \le 0$), and if $d > 0$ prepend $(d, 0)$ while pruning dominated entries with $r_b' \le d$. The letter weight is $\tau_B(h, d) = 1$ if $d = 0$; $x_1^{-1}$ if $d = 1, b_p = 1$; $(x_1 y)^{-1}$ if $d = 1, b_p = 0$; $x_2^{-1}$ if $d = 2, b_p = 1$; $(x_2 y)^{-1}$ if $d = 2, b_p = 0$.
- On emitting red level $d \in \{0, 1, 2\}$: the transition is **forbidden** if $d > 0$ and $\mathcal{F}$ is nonempty with its smallest $a_r < d$. Otherwise increment every $a_r$ by $1$, drop entries with $a_r \ge 2$, and apply symmetric weight $\tau_R(h, d)$.

Reachability BFS from $((), 0, 0)$ (respecting red legality: $r_p = 1 \implies d \ne 1$) yields $|H| = 13$ history states. Augmenting each history state with lookahead buffers $U \in \{0,1,2\}^3$ (blue legal: no `1` followed by nonzero; $17$ words) and $L \in \{0,1,2\}^3$ (red legal: no nonzero followed by `1`; $17$ words) and pruning incompatible pairs $(r_p = 1 \wedge L_0 = 1)$ produces **$3,332$ states** and **$19,393$ valid lookahead-extension inequalities**.

At $(x_1, x_2, y) = (843/1000, 4/5, 4/5)$ (common weight denominator $D = 13488$), `cert_30a_ub.json` exhibits a strictly positive integer potential $v \in \mathbb{Z}_{>0}^{3332}$ and $\lambda_{\mathrm{hi}} = \frac{112501049}{50000000} = 2.25002098$ such that for every state $q$ and every valid lookahead extension,
$$\bigl(D \tau_B(q)\, v(q_B) + D \tau_R(q)\, v(q_R)\bigr) \cdot 50000000 \;\le\; 112501049 \cdot 13488 \cdot v(q)$$
(with the second term omitted when red is forbidden).

By induction on $n = |u| + |\ell|$ (formally proved in `StanleyWilf1324.collatz_wielandt_induction`), every pair of legal words $(u, \ell)$ satisfies
$$s(u, \ell) \;\le\; \frac{v_{\max}}{v_{\min}} \, \lambda_{\mathrm{hi}}^{n}\, W(u)\, W(\ell) \;=\; C \, \lambda_{\mathrm{hi}}^{n}\, W(\delta)$$
(padding the final $k = 3$ letters of each tape with external zeros, which only increases valid shuffles and multiplies by at most a constant factor $C$). Summing over all $\delta \in \mathcal{D}_n$ and using injectivity (Lemma 1.1(4)):
$$|\mathrm{Av}_n(1324)| \;\le\; \sum_{\delta \in \mathcal{D}_n} s(u(\delta), \ell(\delta)) \;\le\; C \, \lambda_{\mathrm{hi}}^n \, [z^n] D(z; x_1, x_2, y).$$
Taking $n$-th roots and combining with Proposition 1.5 proves Theorem 1:
$$\mathrm{gr}(\mathrm{Av}(1324)) \;\le\; \lambda_{\mathrm{hi}} \cdot \mu(x_1, x_2, y) \;<\; \frac{112501049}{50000000} \cdot \frac{2500000}{428593} \;=\; \frac{112501049}{8571860} \;=\; 13.1244617854\ldots \;<\; 13.12447 \;<\; 13.1245. \quad \blacksquare$$

---

# Part II: Proof of the Lower Bound $C_{30a} \ge 104561/10000 = 10.4561$

Our lower bound depends on published results of `[BBEP2020]` alone: (i) domino enumeration $D_n = \frac{2(3n+3)!}{(n+2)!(2n+3)!}$ with $\rho = 4/27$ and arch-concatenation balancing (Thm. 2, Prop. 7); (ii) concentration of leaves around $5/9$ and empty strips around $5/27$ (Props. 10, 12, 15); and (iii) strong coefficientwise log-convexity of $H_j(z, q) = \Omega_j[1/(1 - q Q(z))]$ (Prop. 18). To make Part II completely self-contained on top of `[BBEP2020]`, we include the full proof of the two-axis relaxation and Harris separation (`[N2026]` v3), the full proof of the exact marginal strip equations `(M)` and Rouché root selection, the secant-deficit first-moment Markov + tail-borrowing reduction, and the self-contained finite-$m$ saddle-point Local CLT transfer.

## 2.1 Self-Contained Two-Axis Relaxation and Harris Separation

Index the descending $(\mathrm{Av}(213), \mathrm{Av}(132))$ staircase cells $1, 2, 3, \dots$ and decompose it with period 6: cells $(6j+1, 6j+2)$ form a vertical domino, cells $(6j+4, 6j+5)$ form a horizontal domino, and cells $6j+3$ and $6j+6$ are single **connecting cells** (avoiding $213$ or $132$, each counted by $H(z, q) = \frac{1}{1 - q Q(z)}$ where $Q(z) = \frac{1 - \sqrt{1 - 4z}}{2}$ counts skew-indecomposable components).

**Lemma 2.1 (Locality and Vertical-Pair Relaxation, `[BBEP2020]` + `[N2026]` §3.1).**
1. *Every occurrence of $1324$ in a staircase-gridded permutation lies in two adjacent cells, two points in each.*
2. *In any $(V)$ pair consisting of a connecting cell $C$ and a domino cell $D$ sharing a column, if every non-leaf of $D$ lies between consecutive skew-indecomposable components of $C$ (with leaves of $D$ placed freely in position), then the pair avoids $1324$.*
3. *Applying this gap rule to every domino-to-connecting-cell adjacency (in value for $(H)$ pairs and in position for $(V)$ pairs) guarantees that the entire staircase-gridded permutation avoids $1324$.*

*Proof.*
(1) Let $P_1 P_2 P_3 P_4$ be a $1324$ occurrence in position order ($v_1 < v_3 < v_2 < v_4$) in cells $c_1, c_2, c_3, c_4$. Only $(P_2, P_3)$ is an inversion; cells at distance $\ge 2$ only form inversions with the smaller-indexed cell earlier and larger. Thus all five ascents have cell distance $\le 1$, forcing $|c_1 - c_4| \le 1$. If $\max c_t - \min c_t \ge 2$, then $c_2 = t$, $c_1 = c_4 = t+1$, $c_3 = t+2$, which contradicts $v_2 < v_4$ for $t$ odd (vertical pair $(t, t+1)$) and contradicts $\mathrm{pos}(P_1) < \mathrm{pos}(P_2)$ for $t$ even (horizontal pair $(t, t+1)$). Since every single cell avoids $132$ or $213$, a $3+1$ or $4+0$ split is impossible, leaving $2+2$ in adjacent cells.
(2) In a $(V)$ pair, any $1324$ is an ascent $(P_1, P_3)$ of the lower cell interleaved in position with an ascent $(P_2, P_4)$ of the upper cell: $\mathrm{pos}(P_1) < \mathrm{pos}(P_2) < \mathrm{pos}(P_3) < \mathrm{pos}(P_4)$. Every ascent of a permutation lies inside a single skew component. If $C$ is the upper cell, $P_3$ lies strictly inside the component of $(P_2, P_4)$, and since $P_1$ is earlier and smaller, $P_3$ is not a left-to-right minimum (hence a non-leaf) of $D$. If $C$ is the lower cell, $P_2$ lies strictly inside the component of $(P_1, P_3)$, and since $P_4$ is later and larger, $P_2$ is not a right-to-left maximum (hence a non-leaf) of $D$. Confining non-leaves of $D$ to gaps between components of $C$ therefore forbids $1324$.
(3) Immediate from (1), (2), and BBEP's $(H)$-pair rule, as no two distinct dominoes are adjacent. $\square$

For a connecting cell $C$ with skew-component sizes $\mathbf{w} = (w_1, \dots, w_c)$ ($w_i \ge 1$, $|C| = \sum w_i$) and an adjacent domino cell $D$, let $N(C; D)$ be the number of admissible weakly increasing placements of the points of $D$ into $\{0, \dots, |C|\}$ sending every non-leaf of $D$ into the gap set $G(\mathbf{w}) = \{0, w_1, w_1+w_2, \dots, |C|\}$. By anti-diagonal reflection (which exchanges $\mathrm{Av}(213)$ and $\mathrm{Av}(132)$, maps vertical to horizontal dominoes, and preserves strip profiles), both $(H)$ and $(V)$ counts satisfy $\sum_C z^{|C|} q^{c(C)} N(C; D) = \prod_i H_{a_i}(z, q)$ over the strip sizes $(a_i)$ of $D$, where $H_j(z, q) = \Omega_j[H(z, q)] = \frac{1}{j!}\partial_z^j(z^j H(z, q)) = [t^j]\frac{1}{1-t} H\bigl(\frac{z}{1-t}, q\bigr)$.

**Theorem 2.2 (Harris Separation at Fixed Component Count, `[N2026]` §3.2).**
*Fix $z \in (0, 1/4)$, $c \ge 1$, and two domino cells $D_h, D_v$ meeting a connecting cell $C$ horizontally and vertically. Summing over all connecting cells $C$ with $c$ skew components:*
$$\sum_C z^{|C|} N_h(C; D_h) N_v(C; D_v) \;\ge\; \frac{\bigl(\sum_C z^{|C|} N_h(C; D_h)\bigr)\bigl(\sum_C z^{|C|} N_v(C; D_v)\bigr)}{Q(z)^c}.$$

*Proof.*
First, $N(C; D)$ depends on $C$ only through $\mathbf{w}$ and is coordinatewise non-decreasing: increasing $w_j$ to $w_j + 1$ induces the strictly increasing injection $\psi(x) = x$ for $x \le \sigma_{j-1}$ and $\psi(x) = x + 1$ for $x > \sigma_{j-1}$, which maps $G(\mathbf{w})$ onto $G(\mathbf{w}')$ and injects admissible placements for $\mathbf{w}$ into those for $\mathbf{w}'$. Reversing coordinate order for the opposite axis preserves coordinatewise monotonicity. Let $X_1, \dots, X_c$ be i.i.d. with law $\Pr(X_i = k) = a_k z^k / Q(z)$ ($k \ge 1$, where $\sum a_k z^k = Q(z)$). Then $\sum_C \Psi(\mathbf{w}) z^{|C|} = Q(z)^c \mathbb{E}[\Psi(X_1, \dots, X_c)]$. Since $N_h, N_v \le (1 + \sum X_i)^m$ and $X_i$ has a geometric tail (as $z < 1/4$), all moments are finite. Applying Harris's product-measure FKG inequality to the bounded increasing truncations $N_h \wedge M$ and $N_v \wedge M$ and letting $M \to \infty$ by monotone convergence gives $\mathbb{E}[N_h N_v] \ge \mathbb{E}[N_h]\mathbb{E}[N_v]$. Multiplying by $Q(z)^{2c}$ yields the claim. $\square$

## 2.2 Exact Marginal Strip Generating Function, Rouché Certification, and $\mu_1, \dots, \mu_{12}$

Read the top ($\mathrm{Av}(213)$) cell of a domino in increasing value order as a binary word $\nu \in \{0, 1\}^*$ where `0` marks a leaf (RL-max) and `1` marks a non-leaf. Under BBEP's rightmost-point arch decomposition:
- An isolated terminal blue point prepends `0`: $\nu = 0\,\nu(B)$.
- A terminal upper chain $t_1, \dots, t_m$ ($m \ge 2$) enclosing $B_0, \dots, B_{m-1}$ yields $\nu = 1^{m-1} 0\, \nu(B_{m-1})\cdots \nu(B_1)\nu(B_0)$, because chain points occupy consecutive lowest values, every enclosed subobject sits above the chain, `Av(213)` orders enclosed subobjects in strictly descending value order $B_1 > \dots > B_{m-1}$, and skew sum puts $B_0$ above all of them while preserving leaf status inside every subobject.
- Lower-point operations leave $\nu$ unchanged.

Call each maximal run of `1`s a *block*; a block owns the `0`-run immediately following it, which is *closed* if another block occurs later. Except for at most 2 boundary strips per cell, every top-cell $j$-leaf strip ($j \ge 1$) is a closed owned strip. With $v$ marking open lower arches, $A(z, v)$ counting unmarked prefixes ($D(z) = A(z, 0)$, $z = w/(1+w)^3$, $D = (1-w)(1+w)^3$, $\rho = 4/27$ at $w_0 = 1/2$), and $g(X) := \frac{z^2 X^2}{1 - z X}$, let:
- $F(u, z, v)$ count prefixes with no block ($u$ on each `0`),
- $S(u, z, v)$ count prefixes with at least one block ($u$ on `0`s before the first block),
- $T(u, z, v)$ count prefixes with a marked terminal block ($u$ on each additional `0` after its own `0`),
- $P(u, z, v)$ count prefixes with a marked closed block ($u^{j-1}$ on a closed $j$-leaf strip).

Defining $K_0 = 1 - z(1+v) - z(1+v)/v$, $K_A = K_0 - z$, $R = \frac{z^2(A + F - z A F)}{(1 - z A)(1 - z F)}$, $Y = g'(A)$, and $V = \frac{S z^2}{(1 - z A)^2(1 - z F)}$, the terminal decomposition yields the exact system:
$$(K_0 - u z) F = 1 - \frac{z(1+v)}{v} F_0, \qquad (K_0 - u z) S = g(A) - \frac{z(1+v)}{v} S_0,$$
$$(K_A - R) T = g(F) - \frac{z(1+v)}{v} T_0, \qquad (K_A - Y) P = S R + T V - \frac{z(1+v)}{v} P_0. \tag{M}$$
We exhaustively verified exact integer coefficient equality between $[z^n u^{j-1}] P_0(z, u)$ from `(M)` and direct closed-strip counts across all $12,081$ dominoes of sizes $n = 1, \dots, 7$ (`verify_30a_exact.py`, Part III).

Let $v_1(u, z) = z + O(z^2)$ and $v_1'(u, z)$ be the two roots of $z v^2 - (1 - z(2 + u)) v + z = 0$, and let $r(u, z) = z + O(z^2)$ be the formal root of $K_A(z, v) - R(u, z, v) = 0$. Kernel cancellation along the curve $z = w/(1+w)^3$, $A(z, w) = (1+w)^2$ (where $K_A - Y = 0$) gives:
$$F = \frac{1}{z(1+v_1)(v_1' - v)}, \quad S_0 = \frac{v_1 g(A(z, v_1))}{z(1+v_1)}, \quad T_0 = \frac{r g(F(u, z, r))}{z(1+r)}, \quad P_0 = \frac{w(S R + T V)}{z(1+w)}\Big|_{v=w}. \tag{K}$$

**Lemma 2.3 (Zero-Float Rouché Root Selection and Certified Enclosures of $\mu_1, \dots, \mu_{12}$).**
*Set $\rho = 4/27$ and $v_{\max} := \rho(1 + 16\rho) = \frac{364}{729} < \frac{1}{2}$. At $z = \rho, u = 1, v = v_{\max}$, exact zero-float interval arithmetic certifies $1 - \rho C_A > 0$, $1 - \rho C_F > 0$, and*
$$(1 + 16\rho)\bigl(3 + v_{\max} + C_R \rho\bigr) \;\in\; [15.27054139,\; 15.27054140] \;<\; 16.$$
*Hence on $|v - z| = 16|z|^2$ for every $0 < |z| \le \rho$ and $|u| \le 1$, $|\chi(v) - (v - z)| < |v - z|$ where $\chi(v) = v(K_A - R)$. By Rouché's theorem, $\chi(v)$ has a unique simple root $r(u, z)$ in $|v - z| < 16|z|^2$, coinciding with the formal root $r = z + O(z^2)$. At $(w, u) = (1/2, 0)$, the bracket*
$$r_0 \;\in\; \left[\frac{3894447302902502606812294992}{10^{28}},\; \frac{3894447302902502606812294993}{10^{28}}\right]$$
*lies strictly inside $(\rho - 16\rho^2, \rho + 16\rho^2)$, satisfies $h(r_0^-) < 0 < h(r_0^+)$, and has $\partial_r(K_A - R) > 0.7358 > 0$ on $[r_0^-, r_0^+]$. Solving $(K_A - R)(r(u)) = 0$ coefficient-by-coefficient in $\mathbb{Q}[[u]]/(u^{12})$ and evaluating the dual-in-$w$ jet of $P_0(w, u)$ at $w_0 = 1/2$ certifies exact zero-float enclosures for $\mu_j := \frac{4}{27}[u^{j-1}]\partial_w P_0(1/2, u)$ ($j = 1, \dots, 12$):*
$$\mu_1 \approx 0.1190589369,\quad \mu_2 \approx 0.0662796006,\quad \mu_3 \approx 0.0351990665,\quad \dots,\quad \mu_{12} \approx 0.0001210069.$$

## 2.3 Secant-Deficit First-Moment Markov Family and Arch-Concatenation Balancing

Fix $z_0 := \frac{10000}{104561}$ (so $1/z_0 = 10.4561$ exactly), $\kappa := \frac{511}{1000}$, $K := 13$, $K_{\mathrm{split}} := 18$, $J_{\max} := 36$, and exact rational density thresholds:
$$\alpha_- := \frac{5555555}{10^7} < \frac{5}{9} < \alpha_+ := \frac{5555556}{10^7}, \qquad \beta_- := \frac{1851851}{10^7} < \frac{5}{27}.$$
Define the explicit positive rational **secant-deficit weights** $w_2, \dots, w_{12} \in \mathbb{Q}_{>0}$ (stored in `cert_30a_lb.json`, chosen as positive rational approximations to the strict secant deficit $(a_{\mathrm{ref}} + b_{\mathrm{ref}} j) - \log H_j(z_0, 307/100)$ of the convex function $j \mapsto \log H_j$ on $\{1, \dots, 13\}$). Note that our proof requires **no** optimality property of $w_j$ — only positivity $w_j > 0$!

Define the single scalar functional on dominoes $D$:
$$W(D) \;:=\; \sum_{j=2}^{12} w_j\, N_j(D),$$
where $N_j(D) = n_j(\text{top}) + n_j(\text{bot})$ counts all $j$-leaf strips in both cells of $D$. By $180^\circ$ rotation symmetry and the at-most-$2$ boundary strips per cell, $M_W(z) := \sum_D W(D) z^{|D|} = 2 \sum_{j=2}^{12} w_j [u^{j-1}] P_0(z, u) + E_W(z)$ with $0 \le E_{W,n} \le 4(\max_j w_j) D_n$. Since $z = \rho - \frac{16}{81}(w - \frac{1}{2})^2 + O((w - \frac{1}{2})^3)$ and $D(z) = D(\rho) - a\varepsilon + \frac{2187}{16}\varepsilon^{3/2} + O(\varepsilon^2)$ ($\varepsilon = \rho - z$), differentiating along the real branch $z \nearrow \rho$ (requiring no $\Delta$-domain and no second moment!) gives
$$\lim_{z \nearrow \rho} \frac{z M_W'(z)}{z^2 D''(z)} \;=\; \sum_{j=2}^{12} w_j \mu_j \;=:\; \bar{W} \;\in\; [0.0129276771,\; 0.0129276772].$$

Set $W_{\mathrm{cap}} := \frac{129277}{10^7} = 0.0129277 > \bar{W}$ (certified strictly above $\bar{W}_{\mathrm{hi}}$) and pick $W_{\mathrm{dom}} := \frac{1}{2}(\bar{W}_{\mathrm{hi}} + W_{\mathrm{cap}}) \in (\bar{W}, W_{\mathrm{cap}})$. Let $\mathcal{G}$ be the set of dominoes $D$ of size $m$ whose cells both have leaf counts in $[\alpha_- m/2, \alpha_+ m/2]$, empty strips $\ge \beta_- m/2 + 2$, and total functional $W(D) \le W_{\mathrm{dom}} m$. If $W(D) > W_{\mathrm{dom}} m$, then $m(m-1) \le m W(D)/W_{\mathrm{dom}}$; meanwhile by `[BBEP2020]` Props. 10 & 12 the fraction of dominoes violating the leaf or empty-strip events is $o(1)$, contributing $o(z^2 D''(z))$ as $z \nearrow \rho$ because $D''(\rho) = \infty$. Hence by the first-moment Markov inequality:
$$\liminf_{z \nearrow \rho} \frac{G''(z)}{D''(z)} \;\ge\; 1 - \frac{\bar{W}}{W_{\mathrm{dom}}} \;>\; 0.$$
Therefore $G''(\rho) = \infty$, so $G(z)$ has radius of convergence exactly $\rho = 4/27$, and there exists an infinite subsequence of sizes $m \to \infty$ along which $|\mathcal{G}_m| = (27/4)^{m - o(m)}$.

For each such $m$, pigeonhole $\mathcal{G}_m$ by the $27$-tuple $(m_T, \ell_T, \ell_B, n_{0,T}, n_{0,B}, n_{2..12,T}, n_{2..12,B}) \in \{0, \dots, m\}^{27}$. Since $(m+1)^{27}$ is polynomial in $m$, one class $\mathcal{L}_m \subseteq \mathcal{G}_m$ satisfies $|\mathcal{L}_m| = (27/4)^{m - o(m)}$. Forming the BBEP arch-concatenation $\sigma \oplus \operatorname{rot}_{180}(\tau)$ for all pairs $(\sigma, \tau) \in \mathcal{L}_m \times \mathcal{L}_m$ produces an injective family $\mathcal{B}_m^*$ of **balanced dominoes** ($m$ points in each cell) with $|\mathcal{B}_m^*| = |\mathcal{L}_m|^2 = (27/4)^{2m - o(m)}$. Merging the single boundary strip in each cell reduces empty strips by at most $1$ and creates at most $1$ new strip, so for all sufficiently large $m$, every cell $C$ of every domino in $\mathcal{B}_m^*$ has:
- exactly $m$ points and $\ell(C) \in [\alpha_- m, \alpha_+ m]$ leaves (hence $m - \ell(C) + 1$ strips),
- $n_0(C) \ge \beta_- m + 1$ empty strips,
- $W(C) = \sum_{j=2}^{12} w_j n_j(C) \le W_{\mathrm{dom}} m + \max_j w_j \le W_{\mathrm{cap}} m$.

## 2.4 Finite-Support Tail-Borrowing Lemma and Deterministic Local CLT Transfer

**Lemma 2.4 (1-Empty-Strip Drop and Finite-Support Tail-Borrowing Reduction).**
*For every cell $C$ of every domino in $\mathcal{B}_m^*$ (for all sufficiently large $m$), there exists a finite-support integer profile $e(C) = (e_0, \dots, e_{36}) \in \mathbb{Z}_{\ge 0}^{37}$ such that:*
1. $\prod_{i} H_{a_i}(z, q) \succeq \prod_{j=0}^{36} H_j(z, q)^{e_j}$ *(coefficientwise in $z$ and $q$),*
2. *the normalized profile $f = e(C)/m$ lies in the compact polytope $\mathcal{P} \subset \mathbb{R}_{\ge 0}^{37}$ defined by:*
   $$\sum_{j=0}^{36} f_j = 1 - \alpha, \qquad \sum_{j=0}^{36} j f_j = \alpha \in [\alpha_-, \alpha_+], \qquad f_0 + \sum_{j=18}^{36} f_j \ge \beta_-, \qquad \sum_{j=2}^{12} w_j f_j \le W_{\mathrm{cap}}.$$

*Proof.*
First drop one empty strip from $C$: since $H_0(z, q) = 1 + q Q(z) + \dots \succeq 1$ coefficientwise, this only decreases coefficients, leaves exactly $m - \ell$ strips and $\ell$ leaves, leaves $n_0 \ge \beta_- m$ empty strips, and leaves $n_2, \dots, n_{12}$ unchanged.
Next, while any strip has size $a > J_{\max} = 36$, pair it with an empty strip $0$ and replace $(a, 0)$ with $(c, a - c)$ where $c := \min(36, a - 18)$. By `StanleyWilf1324.tail_borrowing_step_invariants`:
- $18 \le c \le 36$ and $a - c \ge 18$, so neither piece ever enters $\{1, \dots, 17\}$ (leaving $n_2, \dots, n_{12}$ and $W(C)$ untouched);
- total strips and total leaves $c + (a - c) = a$ are preserved;
- $n_0 + \sum_{j \ge 18} n_j$ is preserved (2 elements in $\{0\} \cup [18, \infty)$ before and after);
- by `[BBEP2020]` Prop. 18 (strong coefficientwise log-convexity of $H_j$), $H_a H_0 \succeq H_c H_{a-c}$ coefficientwise;
- every borrow creates at least one strip of size $\ge 18$, so the total number of borrows is at most $\ell / 18 \le \frac{\alpha_+}{18} m < 0.0309 m < 0.1851 m \le \beta_- m$, confirming we never run out of empty strips!
When the process terminates, all strip sizes lie in $\{0, \dots, 36\}$ and $e(C)/m \in \mathcal{P}$. $\square$

Now pigeonhole $\mathcal{B}_m^*$ by the pair of finite-support reduced profiles $(e(\text{top}), e(\text{bot})) \in \{0, \dots, m\}^{74}$. Since $(m+1)^{74}$ is polynomial in $m$, one subfamily $\mathcal{B}_m^{**}$ still satisfies $|\mathcal{B}_m^{**}| = (27/4)^{2m - o(m)}$, with every domino sharing the exact same reduced profile pair $(e^{(T)}(m), e^{(B)}(m))$. By compactness of $\mathcal{P} \times \mathcal{P}$, pass to a convergent subsequence $m_r \to \infty$ with $e^{(T)}(m_r)/m_r \to f^{(T)} \in \mathcal{P}$ and $e^{(B)}(m_r)/m_r \to f^{(B)} \in \mathcal{P}$.

**Proposition 2.5 (Self-Contained Deterministic Local CLT Transfer at $c_m = \lfloor \kappa m \rfloor$).**
*Fix $z_0 \in (0, 1/4)$, $\kappa > 0$, and any sequence $e(m) \in \mathbb{Z}_{\ge 0}^{37}$ with $e(m)/m \to f \in \mathcal{P}$. Let $J_+(f) := \{j : f_j > 0\}$ and $c_m := \lfloor \kappa m \rfloor$. Then:*
$$\liminf_{m \to \infty} \frac{1}{m} \log \Bigl([q^{c_m}] \prod_{j=0}^{36} H_j(z_0, q)^{e_j(m)}\Bigr) \;\ge\; \Lambda(z_0, f, \kappa) \;:=\; \min_{q \in (0, 1/Q(z_0))} \Bigl(-\kappa \log q + \sum_{j=0}^{36} f_j \log H_j(z_0, q)\Bigr).$$

*Proof.*
Since $H_j(z_0, q) \succeq 1$ coefficientwise in $q$, dropping coordinates $j \notin J_+$ can only decrease $[q^{c_m}]$. Every $H_j(z_0, q) = \sum_{k \ge 0} h_{j,k} q^k$ has strictly positive coefficients $h_{j,0} = 1 > 0$, $h_{j,1} = \Omega_j[Q](z_0) \ge (j+1)z_0 > 0$, and radius of convergence $1/Q(z_0)$. Hence for each $j \in J_+$, $q \mapsto \mu_j(q) := q H_j'(z_0, q)/H_j(z_0, q)$ increases strictly from $0$ to $+\infty$ on $(0, 1/Q(z_0))$. For all sufficiently large $m$, there is a unique finite-$m$ saddle $q_m^* \in (0, 1/Q(z_0))$ solving $\sum_{j \in J_+} e_j(m) \mu_j(q_m^*) = c_m$, and $q_m^* \to q^*(f) \in (0, 1/Q(z_0))$, the unique minimizer of $B(f, q)$.

Define independent integer random variables $X_{j,r}^{(m)}$ ($j \in J_+$, $1 \le r \le e_j(m)$) with tilted law $\Pr(X_{j,r}^{(m)} = k) = h_{j,k} (q_m^*)^k / H_j(z_0, q_m^*)$, and let $S_m := \sum_{j \in J_+} \sum_{r=1}^{e_j(m)} X_{j,r}^{(m)}$. Then identically:
$$[q^{c_m}] \prod_{j \in J_+} H_j(z_0, q)^{e_j(m)} \;=\; (q_m^*)^{-c_m} \Bigl(\prod_{j \in J_+} H_j(z_0, q_m^*)^{e_j(m)}\Bigr) \cdot \Pr(S_m = c_m).$$
By choice of $q_m^*$, $\mathbb{E}[S_m] = c_m$ exactly, $\sigma_m^2 := \mathrm{Var}(S_m) = \Theta(m)$, the third central moments are uniformly bounded (since $q_m^* \to q^*(f) < 1/Q(z_0)$), and $\Pr(X_{j,r}^{(m)} = 0), \Pr(X_{j,r}^{(m)} = 1)$ are uniformly bounded away from $0$ (so the characteristic functions satisfy $|\phi_j^{(m)}(\theta)| \le 1 - c_0 \theta^2$ near $0$ and $\sup_{|\theta| \ge \delta} |\phi_j^{(m)}(\theta)| \le \eta < 1$). By Fourier inversion $\Pr(S_m = c_m) = \frac{1}{2\pi} \int_{-\pi}^{\pi} e^{-i c_m \theta} \prod_{j \in J_+} \phi_j^{(m)}(\theta)^{e_j(m)}\, d\theta = \frac{1 + o(1)}{\sqrt{2\pi \sigma_m^2}} = \Theta(m^{-1/2})$. Taking $\frac{1}{m} \log$ gives $\Lambda(z_0, f, \kappa)$. $\square$

Applying Theorem 2.2 (Harris separation) and Proposition 2.5 at the **same deterministic** $c_m = \lfloor \kappa m \rfloor$ across the period-$6$ staircase through $6k + 2$ cells (with vertical dominoes from $\mathcal{B}_m^{**}$ and horizontal dominoes from its anti-diagonal reflection) gives the staircase generating function lower bound
$$P_{k, m}(z_0) \;\ge\; |\mathcal{B}_m^{**}|^{2k+1} z_0^{(4k+2)m} \left(\frac{J_m^{(T)}(z_0) J_m^{(B)}(z_0)}{Q(z_0)^{c_m}}\right)^{2k}.$$
Since the number of $(6k+2)$-cell griddings of an $n$-point permutation is polynomial in $n$, if $z_0 < 1/C_{30a}$ then $\mathcal{A}(z_0) < \infty$ forces $\lim_k (\limsup_r P_{k, m_r}(z_0)^{1/m_r})^{1/(2k)} \le 1$. On the other hand, Proposition 2.5 yields
$$\lim_{k \to \infty} \Bigl(\limsup_{r \to \infty} P_{k, m_r}(z_0)^{1/m_r}\Bigr)^{1/(2k)} \;\ge\; \exp\Bigl(2\log\frac{27 z_0}{4} + 2 \inf_{f \in \mathcal{P}} \Lambda(z_0, f, \kappa) - \kappa \log Q(z_0)\Bigr).$$
Therefore, proving $\Phi_{\min}(z_0) := 2\log\frac{27 z_0}{4} + 2 \inf_{f \in \mathcal{P}} \inf_{q \in (0, 1/Q(z_0))} B(f, q) - \kappa \log Q(z_0) > 0$ unconditionally establishes $C_{30a} \ge 1/z_0$.

## 2.5 Zero-Float Global Double-Infimum Certification ($C_{30a} \ge 10.4561$)

We never assume convexity of $\min_{f \in \mathcal{P}} B(f, q)$ in $\log q$. Instead, we cover $(0, 1/Q(z_0))$ in three pieces:
1. **Left tail $q \in (0, 1/2]$:** Since $H_j(z_0, q) \ge 1$, $B(f, q) \ge -\kappa \log(1/2) > 0.354198 > \mathrm{req}_B \approx -0.133117$.
2. **Right tail $q \in [9, 1/Q(z_0))$:** Since $H_j(z_0, q) \ge H_0(z_0, q) = (1 - q Q(z_0))^{-1} > 1$, $B(f, q) \ge g(q) := -\kappa \log q + (1 - \alpha_+)\log H_0(z_0, q)$. Exact interval arithmetic verifies $9 Q(z_0) < 1$, $q g'(q)\big|_{q=9} = -\kappa + (1 - \alpha_+)\frac{9 Q_0}{1 - 9 Q_0} > 0$ (and $q g'(q)$ is strictly increasing), and $g(9) > 0.354604 > \mathrm{req}_B$.
3. **Compact core $[1/2, 9]$ (16 tangent-endpoint weak-LP intervals):** Partition $[1/2, 9]$ into 16 contiguous intervals $[q_a, q_b]$ with tangent center $q_c \in (q_a, q_b)$. Because each $H_j(z_0, e^w)$ has nonnegative coefficients, $\log H_j(z_0, e^w)$ is convex in $w = \log q$, so for all $w \in [w_a, w_b]$:
   $$\log H_j(z_0, e^w) \;\ge\; \log H_j(z_0, q_c) + d_j(q_c)(w - w_c), \qquad d_j(q_c) := \frac{q_c \partial_q H_j(z_0, q_c)}{H_j(z_0, q_c)}.$$
   Hence for every fixed $f \in \mathcal{P}$, $B(f, e^w)$ is lower-bounded by a function $L(f, w)$ that is **affine in $w$**! Writing $w = (1-t) w_a + t w_b$ ($t \in [0, 1]$), we have $L(f, w) = (1-t) L(f, w_a) + t L(f, w_b) \ge \min(L(f, w_a), L(f, w_b))$ (formalized in `affine_endpoint_min_bound`). At each endpoint ($w_a$ and $w_b$), `cert_30a_lb.json` supplies an explicit rational weak-LP dual vector $(a, b, s_0, \lambda)$ with $s_0, \lambda \ge 0$ satisfying all $37$ inequalities
   $$a + b j + s_0 \mathbf{1}_{j=0 \text{ or } j \ge 18} - \lambda w_j \;\le\; c_j^{\mathrm{lo}} \qquad (j = 0, \dots, 36),$$
   which by weak LP duality (`weak_lp_duality_sum`) proves:
   $$\sum_{j=0}^{36} f_j c_j \;\ge\; a + \min\bigl((b - a)\alpha_-,\; (b - a)\alpha_+\bigr) + s_0 \beta_- - \lambda W_{\mathrm{cap}}$$
   uniformly for all $f \in \mathcal{P}$. Both independent zero-float verifiers (`verify_30a_exact.py` and `verify_30a_exact.c`) confirm all $16 \times 2 \times 37 = 1,184$ dual inequalities and certify:
   $$\min_{f \in \mathcal{P}} \min_{q \in (0, 1/Q(z_0))} B(f, q) \;\ge\; -0.1331127527, \qquad \Phi_{\min}(z_0) \;\ge\; 7.7134 \times 10^{-6} \;>\; 0.$$
   Therefore $C_{30a} \ge 1/z_0 = \frac{104561}{10000} = \mathbf{10.4561}$, completing the proof of Theorem 2. $\blacksquare$
