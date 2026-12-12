# Proof of $C_{3b} \le C_{\mathrm{all}} \le \frac{122}{67}$ via 7-Vertex Pure-Shannon Conditional-Copy Exchangeability

## Theorem

Let $G$ be **any** discrete abelian group (with or without $2$-torsion) and let $(X, Y)$ be any finitely supported pair of random variables taking values in $G$. Then
$$67\,H(X - Y) \;\le\; 46\,H(X) + 46\,H(Y) + 30\,H(X + Y).$$
Equivalently, with symmetric weights $a = b = \frac{46}{67}$ and $c = \frac{30}{67}$ summing to $a + b + c = \frac{122}{67} = 1.8208955223880597\ldots$,
$$C_{3b} \;\le\; C_{\mathrm{all}} \;\le\; \frac{122}{67} < 1.82089553.$$
In particular, for all finite subsets $A, B \subset G$ and any $E \subset A \times B$,
$$\lvert A \stackrel{E}{-} B \rvert \;\le\; \max\bigl(\lvert A \rvert,\, \lvert B \rvert,\, \lvert A \stackrel{E}{+} B \rvert\bigr)^{122/67}.$$

This strictly improves both the $2$-torsion-free world record $\frac{209357544569848128}{114631769327023765} \approx 1.8263483657$ and the all-abelian-groups record $\frac{10304335425987192362}{5641833174538280329} \approx 1.8264161855$ of `[F2026]`, while requiring **zero** non-Shannon inequalities, **zero** $2$-torsion assumptions, and only **7 vertices** and **24 integer-weighted pure Shannon rows**.

---

## Step 1: Random Selector Reduction to Difference-Injective Pairs

Let $(X, Y)$ be an arbitrary finitely supported pair in $G$, and set $D := X - Y$. For each $d \in \operatorname{supp}(D)$, sample $(X_d, Y_d)$ independently from the conditional distribution $\mathcal{L}\bigl((X, Y) \mid X - Y = d\bigr)$, and collect $S := \{(X_d, Y_d)\}_{d \in \operatorname{supp}(D)}$ independently of $D$. Define $(X', Y') := (X_D, Y_D)$.

1. **Same unconditional law:** For every $(x, y) \in G^2$,
   $$\mathbb{P}(X' = x, Y' = y) = \mathbb{P}(D = x - y)\,\mathbb{P}(X = x, Y = y \mid X - Y = x - y) = \mathbb{P}(X = x, Y = y).$$
2. **Fiberwise difference-injectivity:** Conditioned on any realization $S = s$, the pair $(X', Y') = s(D)$ is a deterministic function of $X' - Y' = D$, hence $H(X', Y' \mid S = s) = H(X' - Y' \mid S = s)$.
3. **Averaging:** Because $D \perp S$ and conditioning cannot increase Shannon entropy,
   $$H(X' - Y' \mid S) = H(D \mid S) = H(D) = H(X - Y),$$
   while $H(X' \mid S) \le H(X') = H(X)$, $H(Y' \mid S) \le H(Y)$, and $H(X' + Y' \mid S) \le H(X + Y)$.

Hence it suffices to prove $67\,H(a, b) \le 46\,H(a) + 46\,H(b) + 30\,H(a + b)$ whenever $(a, b)$ is finitely supported in $G$ and **difference-injective**: there exists a map $\mathrm{inv} : G \to G \times G$ such that $\mathrm{inv}(a - b) = (a, b)$ almost surely.

---

## Step 2: The 7-Vertex Configuration `Q7` and Exact Exchangeability Laws

Given a finitely supported difference-injective pair $(a, b)$ in $G$, construct $(a, b, c, d, t) \in G^5$ in three conditional-copy steps:

1. **Step 0 (copy over $a$):** Sample $c$ conditionally independent of $b$ given $a$, with $\mathcal{L}(a, c) = \mathcal{L}(a, b)$.
   - **CI equality (`R01`):** $H(a, b) + H(a, c) = H(a, b, c) + H(a)$.
   - **Symmetry:** $\mathbb{P}(a, b, c) = \mathbb{P}(a)\,\mathbb{P}(b \mid a)\,\mathbb{P}(c \mid a) = \mathbb{P}(a, c, b)$.
2. **Step 1 (copy over $(b, c)$):** Sample $d$ conditionally independent of $a$ given $(b, c)$, with $\mathcal{L}(d, b, c) = \mathcal{L}(a, b, c)$.
   - **CI equality (`R02`):** $H(a, b, c) + H(b, c, d) = H(a, b, c, d) + H(b, c)$.
   - **`exch_step1`:** $\mathbb{P}(d, b, c, a) = \frac{\mathbb{P}(d, b, c)\,\mathbb{P}(a, b, c)}{\mathbb{P}(b, c)} = \mathbb{P}(a, b, c, d)$, so $(a, b, c, d) \stackrel{d}{=} (d, b, c, a)$.
   - **`exch_step0`:** Because $\mathbb{P}(a, b, c) = \mathbb{P}(a, c, b)$ everywhere, $\mathbb{P}(b, c) = \mathbb{P}(c, b)$ and $\mathbb{P}(d, b, c) = \mathbb{P}(d, c, b)$, hence $\mathbb{P}(a, c, b, d) = \mathbb{P}(a, b, c, d)$, i.e., $(a, b, c, d) \stackrel{d}{=} (a, c, b, d)$.
3. **Step 2 (copy over $(a + b, c, d)$):** Sample $(a', b')$ conditionally independent of $(a, b)$ given $(a + b, c, d)$ with $\mathcal{L}(a', b', c, d) = \mathcal{L}(a, b, c, d)$ and $a' + b' = a + b$. Set $t := a' - a$, so $a' = a + t$ and $b' = b - t$.
   - **CI equality (`R03`):** $H(a, b, c, d) + H(a + t, b - t, c, d) = H(a, b, c, d, t) + H(a + b, c, d)$.
   - **`exch_step2`:** Swapping the two conditionally i.i.d. copies $(a, b) \leftrightarrow (a', b')$ given $(a + b, c, d)$ preserves the joint law and sends $(a, b, c, d, t) \mapsto (a + t, b - t, c, d, -t)$.

The seven induced pairs $z_0 = (a, b)$, $z_1 = (a, c)$, $z_2 = (d, b)$, $z_3 = (d, c)$, $z_4 = (a+t, b-t)$, $z_5 = (a+t, c)$, $z_6 = (d, b-t)$ all have marginal law $\mathcal{L}(a, b)$, so the **same** deterministic left inverse $\mathrm{inv}$ recovers each pair from its difference. In particular, three pure-$\mathbb{Z}$ cross-form identities hold without any $2$-torsion hypothesis:
- $(a + c + d) - (b + c + d) = a - b \;\Longrightarrow\; (a, b, c + d)$ is determined by $(b + c + d,\, a + c + d)$ via $z_0$.
- $a - (c - t) = (a + t) - c \;\Longrightarrow\; (a, c, t)$ is determined by $(a,\, c - t)$ via $z_5$.
- $(d + t) - b = d - (b - t) \;\Longrightarrow\; (b, d, t)$ is determined by $(b,\, d + t)$ via $z_6$.

Furthermore, combining `exch_step1` and `exch_step0` gives the glue identity
$$H(a + b, c, d) = H(d + b, c, a) = H(d + c, b, a) = H(a, b, c + d).$$

---

## Step 3: Complete 24-Row Pure-Shannon Certificate

Define the 32 canonical entropy classes `v0 .. v31` as in `C3bKatzTao.lean` (`v0 = 0`, `v1 = H(a)`, `v2 = H(b)`, `v3 = H(a+b)`, `v4 = H(a,b)`). Every row below is either an exact CI equality (`R01`–`R03`) or a pure Shannon submodularity inequality $H(A) + H(B) - H(M) - H(J) \ge 0$ (`R04`–`R24`, using only $\mathbb{Z}$-linear combinations, `exch_step0/1/2`, and `di_z0/z5/z6`):

| Row | Weight | Relation (`A + B - M - J`) | Type / Witness |
| --- | ---: | --- | --- |
| `R01` | `-34` | `H(a,b) + H(a,c) - H(a,b,c) - H(a) = 0` | `ci_step0` (`c4 + c4 - c19 - c1`) |
| `R02` | `-14` | `H(a,b,c) + H(b,c,d) - H(a,b,c,d) - H(b,c) = 0` | `ci_step1` (`c19 + c19 - c29 - c9`) |
| `R03` | `-6` | `H(a,b,c,d) + H(a+t,b-t,c,d) - H(a,b,c,d,t) - H(a+b,c,d) = 0` | `ci_step2` (`c29 + c29 - c31 - c25`) |
| `R04` | `+6` | `H(b,c+d) + H(b+d,c) - H(b+c+d) - H(b,c,d) >= 0` | Shannon (`c15 + c15 - c7 - c19`) |
| `R05` | `+6` | `H(b+c+d) + H(a+c+d) - 0 - H(a,b,c+d) >= 0` | Subadd + `di_z0` (`c7 + c8 - c0 - c25`) |
| `R06` | `+3` | `H(c,d-t) + H(b,d-t) - H(d-t) - H(b,c,d-t) >= 0` | Shannon (`c11 + c13 - c5 - c22`) |
| `R07` | `+14` | `H(c) + H(b) - 0 - H(b,c) >= 0` | Subadd (`c2 + c2 - c0 - c9`) |
| `R08` | `+1` | `H(b,c,d,t) + H(a,b,c+t,d) - H(b,c+t,d) - H(a,b,c,d,t) >= 0` | Shannon (`c27 + c30 - c23 - c31`) |
| `R09` | `+2` | `H(a) + H(c-t) - 0 - H(a,c,t) >= 0` | Subadd + `di_z5` (`c1 + c6 - c0 - c20`) |
| `R10` | `+3` | `H(b,c,d-t) + H(a,c,d,t) - H(c,d-t) - H(a,b,c,d,t) >= 0` | Shannon (`c22 + c28 - c11 - c31`) |
| `R11` | `+12` | `H(c) + H(b+d) - 0 - H(b+d,c) >= 0` | Subadd (`c2 + c3 - c0 - c15`) |
| `R12` | `+12` | `H(d) + H(a+c) - 0 - H(a+c,d) >= 0` | Subadd (`c1 + c3 - c0 - c17`) |
| `R13` | `+3` | `H(b) + H(d+t) - 0 - H(b,d,t) >= 0` | Subadd + `di_z6` (`c2 + c5 - c0 - c18`) |
| `R14` | `+2` | `H(a) + H(a+c+t) - 0 - H(a,c+t) >= 0` | Subadd (`c1 + c3 - c0 - c16`) |
| `R15` | `+3` | `H(b) + H(b+d-t) - 0 - H(b,d-t) >= 0` | Subadd (`c2 + c3 - c0 - c13`) |
| `R16` | `+1` | `H(a+c+t) + H(a,d) - 0 - H(a,c+t,d) >= 0` | Subadd (`c3 + c10 - c0 - c24`) |
| `R17` | `+3` | `H(c,d) + H(b,d,t) - H(d) - H(b,c,d,t) >= 0` | Shannon (`c4 + c18 - c1 - c27`) |
| `R18` | `+1` | `H(a,d) + H(c-t,d) - H(d) - H(a,c,d,t) >= 0` | Shannon + `di_z5` (`c10 + c12 - c1 - c28`) |
| `R19` | `+2` | `H(b,c-t) + H(a+t,c-t) - H(c-t) - H(a+t,b,c-t) >= 0` | Shannon (`c14 + c16 - c6 - c26`) |
| `R20` | `+6` | `H(a,c+d) + H(a+c,d) - H(a+c+d) - H(a,c,d) >= 0` | Shannon (`c17 + c17 - c8 - c21`) |
| `R21` | `+2` | `H(a,c,t) + H(a,c,d) - H(a,c) - H(a,c,d,t) >= 0` | Shannon (`c20 + c21 - c4 - c28`) |
| `R22` | `+1` | `H(b,c+t,d) + H(a,c+t,d) - H(c+t,d) - H(a,b,c+t,d) >= 0` | Shannon (`c23 + c24 - c12 - c30`) |
| `R23` | `+2` | `H(a+t,b,c-t) + H(b,c,d,t) - H(b,c-t) - H(a,b,c,d,t) >= 0` | Shannon (`c26 + c27 - c14 - c31`) |
| `R24` | `+2` | `H(a,c,d) + H(a,b,d) - H(a,d) - H(a,b,c,d) >= 0` | Shannon (`c21 + c21 - c10 - c29`) |

Summing all 24 weighted rows, **every single one of the 27 auxiliary entropy classes `v5 .. v31` cancels to exactly `0`**, leaving:
$$0 \;\le\; 46\,H(a) + 46\,H(b) + 30\,H(a + b) - 67\,H(a, b). \qquad \square$$
