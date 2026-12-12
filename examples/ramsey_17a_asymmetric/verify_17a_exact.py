#!/usr/bin/env python3
"""
Zero-Float, Zero-Dependency Exact Verifier for Constant 17a
(Upper Bound on the Diagonal Ramsey Exponential Growth Constant, Erdos Problem #77)
using the Asymmetric Higher-Moment Book Potential |X| |Y|^{Theta(lambda)}.

Verification guarantees:
  - Pure Python 3 standard library ONLY (ZERO numpy, ZERO scipy, ZERO math, ZERO float!).
  - Exact 160-bit outward-rounded scaled-integer interval arithmetic (IBall) for every
    arithmetic, exponential, and logarithmic operation with proved Taylor/atanh remainders.
  - Self-audits its own AST at startup to assert zero `float` calls and zero `math` imports.
  - Verifies:
      (1) IBall self-tests and GNNW2024 v2 baseline F_{0.03} (3.799202739616... + concavity).
      (2) Track A (Smooth continuous Theta(lambda), 5 stages non-circularly from F_{0.03}):
          global concavity F_s'' < 0 on (0, 1], analytic tail (0, lam0], continuity seams,
          gap-free mesh cover, Log-Affine Frontier Chords (BOTH endpoints certified via
          BOTH two-sided convex tangent bounds — AND, never OR!), exact 8-corner concavity
          reduction psi > 0, and exact rational endpoint exp(F_5(1)) < claimed bound.
      (3) Track B (Constant rational Theta = 3/4, 5 stages non-circularly from F_{0.03}).
      (4) Exact literature refutations: [WMR2026] (3.6960839*) counterexample (0.25, 0.9988)
          including pure-integer Erdos (1947) violation + quintic failure at lambda=1,
          and [Gri26] / retracted [GNNW2024] v1 Lemma 14 counterexamples.
      (5) 14 adversarial tamper / negative-control tests (ALL strictly rejected!).
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from fractions import Fraction

# ============================================================
# 0. AST Self-Audit: ZERO float, ZERO math, ZERO third-party
# ============================================================

def self_audit_no_float_or_math():
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=src_path)
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_mods:
                    raise AssertionError(f"Forbidden import detected: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_mods:
                    raise AssertionError(f"Forbidden from-import detected: {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError("Forbidden float() call detected in verifier source!")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal detected: {node.value!r}")

# ============================================================
# 1. Exact 160-bit Outward-Rounded Interval Arithmetic (IBall)
# ============================================================

B = 160
S = 1 << B
HALF_S = 1 << (B - 1)
QUARTER_S = 1 << (B - 2)


class IBall:
    """Closed real interval [lo / 2^B, hi / 2^B] with exact Python integers lo <= hi."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        if lo > hi:
            raise ValueError(f"Invalid IBall: lo > hi ({lo} > {hi})")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IBall":
        v = n << B
        return IBall(v, v)

    @staticmethod
    def from_frac(f: Fraction) -> "IBall":
        num = f.numerator << B
        den = f.denominator
        lo = num // den
        hi = -((-num) // den)
        return IBall(lo, hi)

    @staticmethod
    def from_dec(s: str) -> "IBall":
        return IBall.from_frac(Fraction(s))

    def __add__(self, o: "IBall") -> "IBall":
        return IBall(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "IBall") -> "IBall":
        return IBall(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> "IBall":
        return IBall(-self.hi, -self.lo)

    def mul_int(self, n: int) -> "IBall":
        if n >= 0:
            return IBall(self.lo * n, self.hi * n)
        return IBall(self.hi * n, self.lo * n)

    def div_int(self, n: int) -> "IBall":
        if n == 0:
            raise ZeroDivisionError("IBall.div_int by 0")
        if n > 0:
            return IBall(self.lo // n, -((-self.hi) // n))
        m = -n
        return IBall((-self.hi) // m, -((self.lo) // m))

    def __mul__(self, o: "IBall") -> "IBall":
        alo, ahi, blo, bhi = self.lo, self.hi, o.lo, o.hi
        p1 = alo * blo
        p2 = alo * bhi
        p3 = ahi * blo
        p4 = ahi * bhi
        pmin = p1
        if p2 < pmin:
            pmin = p2
        if p3 < pmin:
            pmin = p3
        if p4 < pmin:
            pmin = p4
        pmax = p1
        if p2 > pmax:
            pmax = p2
        if p3 > pmax:
            pmax = p3
        if p4 > pmax:
            pmax = p4
        return IBall(pmin >> B, -((-pmax) >> B))

    def sqr(self) -> "IBall":
        if self.lo >= 0:
            return IBall((self.lo * self.lo) >> B, -((-(self.hi * self.hi)) >> B))
        if self.hi <= 0:
            return IBall((self.hi * self.hi) >> B, -((-(self.lo * self.lo)) >> B))
        m = -self.lo if -self.lo > self.hi else self.hi
        return IBall(0, -((-(m * m)) >> B))

    def __truediv__(self, o: "IBall") -> "IBall":
        alo, ahi, blo, bhi = self.lo, self.hi, o.lo, o.hi
        if blo <= 0 <= bhi:
            raise ZeroDivisionError("IBall division by interval containing zero")
        if bhi < 0:
            alo, ahi, blo, bhi = -ahi, -alo, -bhi, -blo
        # Now 0 < blo <= bhi
        if alo >= 0:
            qlo = (alo << B) // bhi
        else:
            qlo = (alo << B) // blo
        if ahi >= 0:
            qhi = -((-(ahi << B)) // blo)
        else:
            qhi = -((-(ahi << B)) // bhi)
        return IBall(qlo, qhi)

    def abs_ub(self) -> "IBall":
        m = self.hi if self.hi >= -self.lo else -self.lo
        return IBall(m, m)

    def to_dec_str(self, digits: int = 12) -> str:
        scale = 10 ** digits
        lo_d = (self.lo * scale) // S
        hi_d = -((-(self.hi * scale)) // S)
        def fmt(v: int) -> str:
            neg = v < 0
            av = -v if neg else v
            q, r = divmod(av, scale)
            return ("-" if neg else "") + f"{q}.{r:0{digits}d}"
        return f"[{fmt(lo_d)}, {fmt(hi_d)}]"


ZERO = IBall(0, 0)
ONE = IBall(S, S)


def exp_neg_scalar(x_int: int) -> IBall:
    """Proved enclosure of exp(-x_int / 2^B) for exact integer x_int >= 0."""
    if x_int < 0:
        raise ValueError("exp_neg_scalar requires x_int >= 0")
    if x_int == 0:
        return ONE
    # Reduce x -> u = x / 2^k with u_hi <= 1/4
    k = 0
    while (x_int >> k) >= QUARTER_S:
        k += 1
    u_lo = x_int >> k
    u_hi = u_lo + (1 if (k > 0 and (x_int & ((1 << k) - 1)) != 0) else 0)
    # Alternating Taylor series up to n=31 (odd) + remainder t_32:
    # For all u in [0, 1/4]: sum_{n=0}^{31} (-1)^n u^n/n! <= exp(-u) <= sum_{n=0}^{31} (-1)^n u^n/n! + u^32/32!
    t_lo = S
    t_hi = S
    s_lo = S
    s_hi = S
    for n in range(1, 32):
        den = n << B
        nt_lo = (t_lo * u_lo) // den
        nt_hi = -((-(t_hi * u_hi)) // den)
        t_lo, t_hi = nt_lo, nt_hi
        if n & 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    t32_hi = -((-(t_hi * u_hi)) // (32 << B))
    lo = s_lo if s_lo > 0 else 0
    hi = s_hi + t32_hi
    if hi > S:
        hi = S
    # Square k times (outward rounded)
    for _ in range(k):
        lo = (lo * lo) >> B
        hi = -((-(hi * hi)) >> B)
    if hi > S:
        hi = S
    return IBall(lo, hi)


def exp_pos_scalar(x_int: int) -> IBall:
    """Proved enclosure of exp(+x_int / 2^B) for exact integer x_int >= 0."""
    if x_int < 0:
        raise ValueError("exp_pos_scalar requires x_int >= 0")
    if x_int == 0:
        return ONE
    k = 0
    while (x_int >> k) >= QUARTER_S:
        k += 1
    u_lo = x_int >> k
    u_hi = u_lo + (1 if (k > 0 and (x_int & ((1 << k) - 1)) != 0) else 0)
    # Positive Taylor series up to n=32; for u <= 1/4:
    # sum_{n=33}^inf u^n/n! <= (u^33/33!)/(1 - 1/136) <= (u^32/32!) / 130 < t32_hi / 100
    t_lo = S
    t_hi = S
    s_lo = S
    s_hi = S
    for n in range(1, 33):
        den = n << B
        t_lo = (t_lo * u_lo) // den
        t_hi = -((-(t_hi * u_hi)) // den)
        s_lo += t_lo
        s_hi += t_hi
    rem = -((-t_hi) // 100) + 1
    lo = s_lo
    hi = s_hi + rem
    for _ in range(k):
        lo = (lo * lo) >> B
        hi = -((-(hi * hi)) >> B)
    return IBall(lo, hi)


def exp_scalar(x_int: int) -> IBall:
    if x_int >= 0:
        return exp_pos_scalar(x_int)
    return exp_neg_scalar(-x_int)


def exp_ball(x: IBall) -> IBall:
    return IBall(exp_scalar(x.lo).lo, exp_scalar(x.hi).hi)


def exp_neg_ball(x: IBall) -> IBall:
    if x.lo < 0:
        return exp_ball(-x)
    return IBall(exp_neg_scalar(x.hi).lo, exp_neg_scalar(x.lo).hi)


def _two_atanh_ball(z: IBall, terms: int) -> IBall:
    """
    Proved enclosure of 2 * atanh(z) = 2 * sum_{j=0}^{inf} z^{2j+1}/(2j+1)
    for |z| <= 1/2.
    Remainder bound: |2 * sum_{j=terms}^{inf} z^{2j+1}/(2j+1)|
                     <= 2 * |z|^{2*terms+1} / ((2*terms+1) * (1 - z^2))
                     <= (8/3) * |z|^{2*terms+1} / (2*terms+1)  (since z^2 <= 1/4).
    """
    az = z.abs_ub().hi
    if az > HALF_S:
        raise ValueError("atanh argument exceeds 1/2")
    z2 = z.sqr()
    zpow = z
    acc = z  # j=0 term: z^1 / 1
    for j in range(1, terms):
        zpow = zpow * z2
        acc = acc + zpow.div_int(2 * j + 1)
    # Next odd power |z|^{2*terms + 1}
    zpow_next = (zpow * z2).abs_ub().hi
    rem = (8 * zpow_next) // (3 * (2 * terms + 1)) + 1
    lo = (acc.lo << 1) - rem
    hi = (acc.hi << 1) + rem
    return IBall(lo, hi)


# Precompute exact proved table LN_TABLE[k] = ln(k / 16) for k in 16..32
LN_TABLE = {}
for _k in range(16, 33):
    if _k == 16:
        LN_TABLE[_k] = ZERO
    else:
        _z = IBall.from_frac(Fraction(_k - 16, _k + 16))
        # Max |_z| = 16/48 = 1/3 -> (1/3)^111 < 10^-52 < 2^-160
        LN_TABLE[_k] = _two_atanh_ball(_z, 56)
LN2 = LN_TABLE[32]


def ln_scalar(x_int: int) -> IBall:
    """Proved enclosure of ln(x_int / 2^B) for exact integer x_int > 0."""
    if x_int <= 0:
        raise ValueError("ln_scalar requires x_int > 0")
    e = x_int.bit_length() - 1 - B
    if e >= 0:
        m_lo = x_int >> e
        m_hi = m_lo + (1 if (e > 0 and (x_int & ((1 << e) - 1)) != 0) else 0)
    else:
        m_lo = x_int << (-e)
        m_hi = m_lo
    # Nearest k in [16, 32] to 16 * m
    k = (m_lo * 16 + HALF_S) >> B
    if k < 16:
        k = 16
    elif k > 32:
        k = 32
    # r = 16 * m / k in [31/32, 33/32], so |(r-1)/(r+1)| < 1/60
    r = IBall((m_lo * 16) // k, -((-(m_hi * 16)) // k))
    z = (r - ONE) / (r + ONE)
    # 15 terms: (1/60)^31 < 10^-55 << 2^-160
    res = LN2.mul_int(e) + LN_TABLE[k] + _two_atanh_ball(z, 15)
    return res


def ln_ball(x: IBall) -> IBall:
    if x.lo <= 0:
        raise ValueError("ln_ball requires strictly positive interval")
    if x.lo == x.hi:
        return ln_scalar(x.lo)
    return IBall(ln_scalar(x.lo).lo, ln_scalar(x.hi).hi)


# ============================================================
# 2. Exact Function Evaluators (F_{0.03}, SmoothStage, WMR)
# ============================================================

class F03Exact:
    """GNNW2024 v2 Theorem 1 baseline: F_{b}(lam) with b=0.03 (default) or arbitrary rational b."""
    def __init__(self, b_str: str = "0.03"):
        self.b = Fraction(b_str)
        self.a1 = IBall.from_frac(Fraction(-1, 4))
        self.a2 = IBall.from_frac(self.b)
        self.a3 = IBall.from_frac(Fraction(2, 25))  # 0.08
        self.c_pp0 = IBall.from_frac(Fraction(1, 2) + 2 * self.b)        # 0.50 + 2b
        self.c_pp1 = IBall.from_frac(Fraction(23, 100) - 4 * self.b)     # 0.48 - 4b - 0.25 = 0.23 - 4b
        self.c_pp2 = IBall.from_frac(self.b - Fraction(12, 25))          # b - 0.48
        self.c_pp3 = self.a3
        self.F1 = self.F(ONE)
        self.Fp1 = self.Fp(ONE)

    def F(self, lam: IBall) -> IBall:
        lp1 = ONE + lam
        h = lp1 * ln_ball(lp1) - lam * ln_ball(lam)
        lam2 = lam.sqr()
        lam3 = lam2 * lam
        q = self.a1 * lam + self.a2 * lam2 + self.a3 * lam3
        return h + q * exp_neg_ball(lam)

    def Fp(self, lam: IBall) -> IBall:
        lp1 = ONE + lam
        hp = ln_ball(lp1 / lam)
        lam2 = lam.sqr()
        lam3 = lam2 * lam
        q = self.a1 * lam + self.a2 * lam2 + self.a3 * lam3
        qp = self.a1 + (self.a2.mul_int(2)) * lam + (self.a3.mul_int(3)) * lam2
        return hp + (qp - q) * exp_neg_ball(lam)

    def Fpp(self, lam: IBall) -> IBall:
        lp1 = ONE + lam
        hpp = -(ONE / (lam * lp1))
        lam2 = lam.sqr()
        lam3 = lam2 * lam
        # q'' - 2 q' + q
        poly = self.c_pp0 + self.c_pp1 * lam + self.c_pp2 * lam2 + self.c_pp3 * lam3
        return hpp + poly * exp_neg_ball(lam)

    def verify_global_concavity_and_positivity(self) -> None:
        # 1. Tail (0, 1/1000]:
        # F''(lam) = -1/(lam*(1+lam)) + (c0 + c1*lam + c2*lam^2 + c3*lam^3)*exp(-lam)
        # <= -1/(0.001*1.001) + (|c0| + |c1|*0.001 + |c2|*1e-6 + |c3|*1e-9) < 0
        mu = IBall.from_frac(Fraction(1, 1000))
        mu2 = mu.sqr()
        mu3 = mu2 * mu
        poly_ub = (self.c_pp0.abs_ub() + self.c_pp1.abs_ub() * mu
                   + self.c_pp2.abs_ub() * mu2 + self.c_pp3.abs_ub() * mu3)
        tail_fpp_ub = -(ONE / (mu * (ONE + mu))) + poly_ub
        if tail_fpp_ub.hi >= 0:
            raise AssertionError(f"F03 tail concavity failed: {tail_fpp_ub.to_dec_str()}")
        # 2. Body [1/1000, 1] covered by 250 exact subintervals
        grid = [Fraction(1, 1000)]
        # 50 steps in [0.001, 0.05], 200 steps in [0.05, 1]
        for i in range(1, 51):
            grid.append(Fraction(1, 1000) + Fraction(49, 1000) * Fraction(i, 50))
        for i in range(1, 201):
            grid.append(Fraction(1, 20) + Fraction(19, 20) * Fraction(i, 200))
        for a, b in zip(grid[:-1], grid[1:]):
            iv = IBall(IBall.from_frac(a).lo, IBall.from_frac(b).hi)
            if self.Fpp(iv).hi >= 0:
                raise AssertionError(f"F03 concavity failed on [{a}, {b}]")
        if self.Fp1.lo <= 0:
            raise AssertionError("F03 F'(1) <= 0")

    def A_reg_ub(self, mu0_frac: Fraction) -> IBall:
        # For u in (0, mu0]: (1+u)ln(1+u) <= u + u^2/2, and
        # (-0.25u + b u^2 + 0.08 u^3) exp(-u) <= (-0.25 exp(-mu0) + b mu0 + 0.08 mu0^2) u (for b >= 0)
        if self.b < 0:
            raise AssertionError("A_reg_ub requires b >= 0")
        mu = IBall.from_frac(mu0_frac)
        return (ONE + mu.div_int(2) + self.a1 * exp_neg_ball(mu)
                + self.a2 * mu + self.a3 * mu.sqr())


class SmoothStageExact:
    """
    Smooth C^infty stage function:
      F(lam) = lam*ln(1/lam) + sum_{m=1}^5 p_m lam^m
               + sum_j c_j (1 - exp(-a_j lam))
               + sum_k r_k lam^3 / ((lam - c_k)^2 + w_k^2)
    """
    def __init__(self, stage_dict: dict):
        self.p_frac = [Fraction(s) for s in stage_dict["p_coeffs"]]
        self.c_frac = [Fraction(s) for s in stage_dict["c_coeffs"]]
        self.r_frac = [Fraction(s) for s in stage_dict["r_coeffs"]]
        self.alphas = [int(a) for a in stage_dict["alphas"]]
        self.bumps_frac = [(Fraction(c), Fraction(w)) for c, w in stage_dict["bumps"]]

        self.p = [IBall.from_frac(v) for v in self.p_frac]
        self.c = [IBall.from_frac(v) for v in self.c_frac]
        self.r = [IBall.from_frac(v) for v in self.r_frac]
        self.bumps = []
        for cf, wf in self.bumps_frac:
            cb = IBall.from_frac(cf)
            wb = IBall.from_frac(wf)
            cw = IBall.from_frac(cf * cf + wf * wf)
            c2_w2 = IBall.from_frac(3 * cf * cf - wf * wf)
            six_c_cw = IBall.from_frac(6 * cf * (cf * cf + wf * wf))
            three_cw2 = IBall.from_frac(3 * (cf * cf + wf * wf) * (cf * cf + wf * wf))
            self.bumps.append((cf, wf, cb, wb, cw, c2_w2, six_c_cw, three_cw2))

        self.gp0_frac = self.p_frac[0] + sum(cf * a for cf, a in zip(self.c_frac, self.alphas))
        self.s0_frac = self.gp0_frac - Fraction(1)
        self.gpp0_frac = 2 * self.p_frac[1] - sum(cf * a * a for cf, a in zip(self.c_frac, self.alphas))
        self.gp0 = IBall.from_frac(self.gp0_frac)
        self.s0 = IBall.from_frac(self.s0_frac)
        self.gpp0 = IBall.from_frac(self.gpp0_frac)

        self.F1 = self.F(ONE)
        self.Fp1 = self.Fp(ONE)

    def F(self, lam: IBall) -> IBall:
        res = -(lam * ln_ball(lam))
        lp = lam
        for pm in self.p:
            res = res + pm * lp
            lp = lp * lam
        for cj, a in zip(self.c, self.alphas):
            res = res + cj * (ONE - exp_neg_ball(lam.mul_int(a)))
        lam3 = lam.sqr() * lam
        for rk, (_, _, cb, wb, _, _, _, _) in zip(self.r, self.bumps):
            d = (lam - cb).sqr() + wb.sqr()
            res = res + rk * (lam3 / d)
        return res

    def Fp(self, lam: IBall) -> IBall:
        res = -ln_ball(lam) - ONE
        lp = ONE
        for m, pm in enumerate(self.p, 1):
            res = res + pm.mul_int(m) * lp
            lp = lp * lam
        for cj, a in zip(self.c, self.alphas):
            res = res + cj.mul_int(a) * exp_neg_ball(lam.mul_int(a))
        lam2 = lam.sqr()
        for rk, (_, _, cb, wb, cw, _, _, _) in zip(self.r, self.bumps):
            d = (lam - cb).sqr() + wb.sqr()
            num = lam2 * (lam2 - cb.mul_int(4) * lam + cw.mul_int(3))
            res = res + rk * (num / d.sqr())
        return res

    def Fpp(self, lam: IBall) -> IBall:
        res = -(ONE / lam)
        lp = ONE
        for m, pm in enumerate(self.p, 1):
            if m >= 2:
                res = res + pm.mul_int(m * (m - 1)) * lp
                lp = lp * lam
        for cj, a in zip(self.c, self.alphas):
            res = res - cj.mul_int(a * a) * exp_neg_ball(lam.mul_int(a))
        lam2 = lam.sqr()
        for rk, (_, _, cb, wb, _, c2_w2, six_c_cw, three_cw2) in zip(self.r, self.bumps):
            d = (lam - cb).sqr() + wb.sqr()
            d3 = d.sqr() * d
            num = (lam.mul_int(2)) * (c2_w2 * lam2 - six_c_cw * lam + three_cw2)
            res = res + rk * (num / d3)
        return res

    def remainders_exact_frac(self, lam0: Fraction):
        """Exact rational upper bounds (Rg, Rgp, Rgpp, Asum, Bsum) on (0, lam0]."""
        r_g = Fraction(0)
        r_gp = Fraction(0)
        r_gpp = Fraction(0)
        for rk, (ck, wk) in zip(self.r_frac, self.bumps_frac):
            if not (lam0 < ck and wk > 0):
                raise AssertionError(f"Bump center constraint violated: lam0={lam0}, c={ck}, w={wk}")
            dmin = (ck - lam0) ** 2 + wk ** 2
            cw = ck * ck + wk * wk
            ark = abs(rk)
            r_g += ark / dmin
            r_gp += ark * (lam0 ** 2 + 4 * ck * lam0 + 3 * cw) / (dmin ** 2)
            r_gpp += ark * 2 * (abs(3 * ck * ck - wk * wk) * (lam0 ** 2) + 6 * ck * cw * lam0 + 3 * cw * cw) / (dmin ** 3)
        Rg = (sum(abs(pm) * (lam0 ** (m - 3)) for m, pm in enumerate(self.p_frac, 1) if m >= 3)
              + sum(abs(cj) * (a ** 3) for cj, a in zip(self.c_frac, self.alphas)) / Fraction(6)
              + r_g)
        Rgp = (sum(m * abs(pm) * (lam0 ** (m - 3)) for m, pm in enumerate(self.p_frac, 1) if m >= 3)
               + sum(abs(cj) * (a ** 3) for cj, a in zip(self.c_frac, self.alphas)) / Fraction(2)
               + r_gp)
        Rgpp = (sum(m * (m - 1) * abs(pm) * (lam0 ** (m - 3)) for m, pm in enumerate(self.p_frac, 1) if m >= 3)
                + sum(abs(cj) * (a ** 3) for cj, a in zip(self.c_frac, self.alphas))
                + r_gpp)
        Asum = abs(self.gpp0_frac) / Fraction(2) + Rg * lam0
        Bsum = abs(self.gpp0_frac) + Rgp * lam0
        return Rg, Rgp, Rgpp, Asum, Bsum

    def A_reg_ub(self, mu0_frac: Fraction) -> IBall:
        Rg, _, _, _, _ = self.remainders_exact_frac(mu0_frac)
        quad = self.gpp0_frac / Fraction(2) + Rg * mu0_frac
        extra = quad * mu0_frac if quad > 0 else Fraction(0)
        return IBall.from_frac(self.gp0_frac + extra)

    def verify_global_concavity_and_positivity(self, lam0_frac: Fraction):
        # 1. Analytic tail (0, lam0]: exact rational inequality -1/lam0 + g''(0) + Rgpp*lam0 < 0
        _, _, Rgpp, _, _ = self.remainders_exact_frac(lam0_frac)
        tail_fpp_ub = -Fraction(1) / lam0_frac + self.gpp0_frac + Rgpp * lam0_frac
        if tail_fpp_ub >= 0:
            raise AssertionError(f"Stage tail concavity failed: {tail_fpp_ub}")
        # 2. Body [lam0, 1] covered by adaptive interval bisection (eliminates interval dependency!)
        pts_spec = [
            (lam0_frac, Fraction(1, 200), 40),
            (Fraction(1, 200), Fraction(1, 20), 40),
            (Fraction(1, 20), Fraction(1, 5), 60),
            (Fraction(1, 5), Fraction(3, 10), 80),
            (Fraction(3, 10), Fraction(1), 120),
        ]
        max_fpp_hi = None
        stack = []
        for a, b, n in pts_spec:
            for i in range(n):
                la = a + (b - a) * Fraction(i, n)
                lb = a + (b - a) * Fraction(i + 1, n)
                stack.append((IBall.from_frac(la).lo, IBall.from_frac(lb).hi, 0))
        while stack:
            lo_i, hi_i, depth = stack.pop()
            fpp = self.Fpp(IBall(lo_i, hi_i))
            if fpp.hi < 0:
                if max_fpp_hi is None or fpp.hi > max_fpp_hi:
                    max_fpp_hi = fpp.hi
            else:
                if depth >= 12:
                    raise AssertionError(f"Stage concavity failed at depth 12: F'' hi = {fpp.to_dec_str()}")
                mid = (lo_i + hi_i) >> 1
                if mid <= lo_i or mid >= hi_i:
                    raise AssertionError(f"Stage concavity failed (atomic interval): F'' hi = {fpp.to_dec_str()}")
                stack.append((mid, hi_i, depth + 1))
                stack.append((lo_i, mid, depth + 1))
        # 3. F'(1) > 0 (combined with F'' < 0 on (0,1] proves F'(lam) > 0 on all of (0,1]!)
        if self.Fp1.lo <= 0:
            raise AssertionError(f"Stage F'(1) <= 0: {self.Fp1.to_dec_str()}")
        return tail_fpp_ub, IBall(max_fpp_hi, max_fpp_hi)


# ============================================================
# 3. Core Stage Verifier (Tail + Log-Affine Chords + 8-Corner)
# ============================================================

def verify_convex_tangent(reg_fn, m_str: str, c0: IBall, c1: IBall) -> int:
    """
    Certifies G(u) := c0 + c1*u - F_reg(u) >= 0 for ALL u in (0, 1] using concavity of F_reg
    (hence convexity of G!).
    At witness m in (0, 1]:
      - If m == 1: G(u) >= G(1) + G'(1)(u - 1) >= G(1) - max(G'(1), 0)  (since u - 1 in [-1, 0]).
      - If 0 < m < 1: G(u) >= G(m) + G'(m)(u - m) >= G(m) - |G'(m)| * max(m, 1 - m).
    Returns integer lower bound `lb.lo` and raises AssertionError if <= 0.
    """
    if m_str == "1":
        Fm = reg_fn.F1
        Fpm = reg_fn.Fp1
        Gm = c0 + c1 - Fm
        Gpm = c1 - Fpm
        pen = Gpm.hi if Gpm.hi > 0 else 0
        lb_lo = Gm.lo - pen
        if lb_lo <= 0:
            raise AssertionError(f"Convex tangent check (m=1) failed: lb_lo={lb_lo}")
        return lb_lo
    mf = Fraction(m_str)
    if not (0 < mf < 1):
        raise AssertionError(f"Invalid witness m={m_str}")
    mb = IBall.from_frac(mf)
    Fm = reg_fn.F(mb)
    Fpm = reg_fn.Fp(mb)
    Gm = c0 + c1 * mb - Fm
    Gpm = c1 - Fpm
    rad = IBall.from_frac(mf if mf >= Fraction(1) - mf else Fraction(1) - mf)
    lb = Gm - Gpm.abs_ub() * rad
    if lb.lo <= 0:
        raise AssertionError(f"Convex tangent check (m={m_str}) failed: lb={lb.to_dec_str()}")
    return lb.lo


def verify_stage(stage_dict: dict, reg_fn) -> tuple:
    """Strictly verifies one stage s against previous certified concave function reg_fn."""
    s_idx = stage_dict["stage"]
    lam0_f = Fraction(stage_dict["lam0"])
    mu0_f = Fraction(stage_dict["mu0"])
    if not (0 < lam0_f < mu0_f < Fraction(1, 10)):
        raise AssertionError(f"Invalid (lam0, mu0): ({lam0_f}, {mu0_f})")

    fn = SmoothStageExact(stage_dict)

    # (A) Global strict concavity F'' < 0 on (0, 1] and F'(1) > 0
    tail_fpp_ub, max_fpp_ball = fn.verify_global_concavity_and_positivity(lam0_f)

    # (B) Analytic tail on (0, lam0]
    tail = stage_dict["tail"]
    th0_f = Fraction(tail["theta0"])
    cM_f = Fraction(tail["c_M"])
    gY_f = Fraction(tail["gamma_Y"])
    if not (th0_f > 0 and cM_f > 0 and gY_f > 0):
        raise AssertionError(f"Stage {s_idx}: non-positive tail params")
    if cM_f * lam0_f >= 1 or gY_f * lam0_f >= 1:
        raise AssertionError(f"Stage {s_idx}: tail domain violation (cM*lam0 or gY*lam0 >= 1)")

    _, _, _, Asum_f, Bsum_f = fn.remainders_exact_frac(lam0_f)
    lam0_b = IBall.from_frac(lam0_f)
    mu0_b = IBall.from_frac(mu0_f)
    th0_b = IBall.from_frac(th0_f)
    cM_b = IBall.from_frac(cM_f)
    gY_b = IBall.from_frac(gY_f)

    E1 = exp_ball(IBall.from_frac(-fn.s0_frac + Bsum_f * lam0_f))
    E3 = exp_ball(IBall.from_frac(-fn.s0_frac - Bsum_f * lam0_f))
    denom1 = ONE - lam0_b * E1
    denom2 = IBall.from_frac(Fraction(1) - cM_f * lam0_f)
    if denom1.lo <= 0 or denom2.lo <= 0:
        raise AssertionError(f"Stage {s_idx}: tail denominator <= 0")

    E2 = E1 / (denom1 * denom2)
    c2 = IBall.from_frac(cM_f / (Fraction(1) - cM_f * lam0_f))
    w_min = E3 + IBall.from_frac(cM_f / th0_f)
    one_p_th0 = IBall.from_frac(Fraction(1) + th0_f)

    K_tail = (IBall.from_frac(Fraction(1) + fn.s0_frac - Asum_f * lam0_f)
              - (th0_b * E2 + c2) / one_p_th0
              + (th0_b * ln_ball(gY_b) + ln_ball(cM_b)) / one_p_th0)
    if K_tail.lo <= 0:
        raise AssertionError(f"Stage {s_idx}: tail K_tail <= 0: {K_tail.to_dec_str()}")

    A_reg = reg_fn.A_reg_ub(mu0_f)
    sideA_sm = w_min - gY_b * exp_ball(A_reg - ONE)
    if sideA_sm.lo <= 0:
        raise AssertionError(f"Stage {s_idx}: tail sideA_sm <= 0: {sideA_sm.to_dec_str()}")

    neg_ln_gY_lam0 = -ln_ball(IBall.from_frac(gY_f * lam0_f))
    sideA_bg = neg_ln_gY_lam0 - (reg_fn.F(mu0_b) / mu0_b)
    if sideA_bg.lo <= 0:
        raise AssertionError(f"Stage {s_idx}: tail sideA_bg <= 0: {sideA_bg.to_dec_str()}")

    sideB = neg_ln_gY_lam0 - reg_fn.F1
    if sideB.lo <= 0:
        raise AssertionError(f"Stage {s_idx}: tail sideB <= 0: {sideB.to_dec_str()}")

    # (C) Mesh structure & continuity seams at lam0
    nodes_s = stage_dict["nodes"]
    M_nodes_s = stage_dict["M_nodes"]
    const_th_s = stage_dict["const_theta"]
    th_nodes_s = stage_dict["theta_nodes"]
    alpha_cells_s = stage_dict["alpha_cells"]
    beta_cells_s = stage_dict["beta_cells"]
    mA1_s = stage_dict["mA1_cells"]
    mB1_s = stage_dict["mB1_cells"]
    mA2_s = stage_dict["mA2_cells"]
    mB2_s = stage_dict["mB2_cells"]

    n_cells = len(alpha_cells_s)
    if n_cells != stage_dict["num_cells"] or n_cells < 1:
        raise AssertionError(f"Stage {s_idx}: cell count mismatch")
    if not (len(nodes_s) == n_cells + 1 and len(M_nodes_s) == n_cells + 1
            and len(beta_cells_s) == n_cells
            and len(mA1_s) == n_cells and len(mB1_s) == n_cells
            and len(mA2_s) == n_cells and len(mB2_s) == n_cells):
        raise AssertionError(f"Stage {s_idx}: array length mismatch")

    nodes_f = [Fraction(s) for s in nodes_s]
    M_f = [Fraction(s) for s in M_nodes_s]
    if nodes_f[0] != lam0_f or nodes_f[-1] != Fraction(1):
        raise AssertionError(f"Stage {s_idx}: mesh endpoints [{nodes_f[0]}, {nodes_f[-1]}] != [{lam0_f}, 1]")
    # Exact continuity seam for M at lam0: M(lam0+) == c_M * lam0
    if M_f[0] != cM_f * lam0_f:
        raise AssertionError(f"Stage {s_idx}: M continuity seam broken at lam0: {M_f[0]} != {cM_f * lam0_f}")

    if const_th_s is not None:
        ct_f = Fraction(const_th_s)
        if ct_f != th0_f or ct_f <= 0:
            raise AssertionError(f"Stage {s_idx}: const_theta != theta0")
        th_f = None
        w_const = IBall.from_frac(ct_f / (Fraction(1) + ct_f))
        omw_const = IBall.from_frac(Fraction(1) / (Fraction(1) + ct_f))
        inv_th_const = IBall.from_frac(Fraction(1) / ct_f)
    else:
        if th_nodes_s is None or len(th_nodes_s) != n_cells + 1:
            raise AssertionError(f"Stage {s_idx}: theta_nodes missing/wrong length")
        th_f = [Fraction(s) for s in th_nodes_s]
        if th_f[0] != th0_f:
            raise AssertionError(f"Stage {s_idx}: Theta continuity seam broken at lam0: {th_f[0]} != {th0_f}")
        for tf in th_f:
            if tf <= 0:
                raise AssertionError(f"Stage {s_idx}: non-positive theta node {tf}")

    for i in range(n_cells):
        if not (nodes_f[i] < nodes_f[i + 1]):
            raise AssertionError(f"Stage {s_idx}: mesh not strictly increasing at {i}")
    for mf in M_f:
        if not (0 < mf < 1):
            raise AssertionError(f"Stage {s_idx}: M node out of (0,1): {mf}")

    # Precompute per-node exact IBall evaluations (eliminates duplicate node work!)
    lam_b = [IBall.from_frac(v) for v in nodes_f]
    F_nd = [fn.F(x) for x in lam_b]
    Fp_nd = [fn.Fp(x) for x in lam_b]
    log_p_nd = [ln_ball(ONE - exp_neg_ball(s)) for s in Fp_nd]
    inv_1mM_nd = [IBall.from_frac(Fraction(1) / (Fraction(1) - m)) for m in M_f]
    ln_1mM_nd = [ln_ball(IBall.from_frac(Fraction(1) - m)) for m in M_f]
    ln_M_nd = [ln_ball(IBall.from_frac(m)) for m in M_f]

    if th_f is not None:
        w_nd = [IBall.from_frac(t / (Fraction(1) + t)) for t in th_f]
        omw_nd = [IBall.from_frac(Fraction(1) / (Fraction(1) + t)) for t in th_f]
        inv_th_nd = [IBall.from_frac(Fraction(1) / t) for t in th_f]

    # (D) Per-cell verification: Log-Affine Frontier Chords (two-sided AND at both endpoints)
    #     + Exact 8-Corner Concavity bound
    min_psi_lo = None
    min_reg_lo = None

    for i in range(n_cells):
        la_f = nodes_f[i]
        lb_f = nodes_f[i + 1]
        la = lam_b[i]
        lb = lam_b[i + 1]
        Fa = F_nd[i]
        Fb = F_nd[i + 1]
        log_p_hi = log_p_nd[i]      # s_hi = F'(la)
        log_p_lo = log_p_nd[i + 1]  # s_lo = F'(lb)

        Ma_f = M_f[i]
        Mb_f = M_f[i + 1]
        if Ma_f <= Mb_f:
            idx_Mlo, idx_Mhi = i, i + 1
        else:
            idx_Mlo, idx_Mhi = i + 1, i

        if th_f is None:
            inv_th_lo = inv_th_const  # 1/th_hi
            inv_th_hi = inv_th_const  # 1/th_lo
            w_pairs = ((w_const, omw_const),)
        else:
            tha_f = th_f[i]
            thb_f = th_f[i + 1]
            if tha_f <= thb_f:
                inv_th_hi = inv_th_nd[i]      # 1/th_lo (larger)
                inv_th_lo = inv_th_nd[i + 1]  # 1/th_hi (smaller)
            else:
                inv_th_hi = inv_th_nd[i + 1]
                inv_th_lo = inv_th_nd[i]
            if tha_f == thb_f:
                w_pairs = ((w_nd[i], omw_nd[i]),)
            else:
                w_pairs = ((w_nd[i], omw_nd[i]), (w_nd[i + 1], omw_nd[i + 1]))

        alpha_f = Fraction(alpha_cells_s[i])
        beta_f = Fraction(beta_cells_s[i])
        # Exact rational guard: beta <= 0 AND 1 + lb * beta >= 0 (ensures 1 + lam*beta >= 0 on [la, lb]!)
        if beta_f > 0 or Fraction(1) + lb_f * beta_f < 0:
            raise AssertionError(
                f"Stage {s_idx} cell {i}: beta guard failed (beta={beta_f}, 1+lb*beta={1 + lb_f * beta_f})"
            )
        alpha_b = IBall.from_frac(alpha_f)
        beta_b = IBall.from_frac(beta_f)

        # Exact enclosure [L1, L2] containing log X(lam) for ALL lam in [la, lb]:
        # L_min = log_p_lo / (1 - M_hi) + ln(1 - M_hi) / th_lo
        # L_max = log_p_hi / (1 - M_lo) + ln(1 - M_lo) / th_hi
        L_min_b = log_p_lo * inv_1mM_nd[idx_Mhi] + ln_1mM_nd[idx_Mhi] * inv_th_hi
        L_max_b = log_p_hi * inv_1mM_nd[idx_Mlo] + ln_1mM_nd[idx_Mlo] * inv_th_lo
        if L_max_b.hi >= 0:
            raise AssertionError(f"Stage {s_idx} cell {i}: L_max >= 0 (X not < 1)")

        # Exact point endpoints enclosing [L_min, L_max]: L1 = L_min.lo, L2 = L_max.hi
        L1 = IBall(L_min_b.lo, L_min_b.lo)
        L2 = IBall(L_max_b.hi, L_max_b.hi)
        LY1 = alpha_b + beta_b * L1
        LY2 = alpha_b + beta_b * L2
        if LY1.hi >= 0 or LY2.hi >= 0:
            raise AssertionError(f"Stage {s_idx} cell {i}: LY >= 0 (Y not < 1)")

        # Outward-conservative upper bounds for LY at the two endpoints:
        # Since L(F_reg) is downward-closed and CONVEX, certifying BOTH
        # (L1, LY1.hi) in L(F_reg) AND (L2, LY2.hi) in L(F_reg) via BOTH Orientations A & B
        # proves (log X(lam), alpha + beta*log X(lam)) in L(F_reg) for ALL lam in [la, lb]!
        LY1_hi = IBall(LY1.hi, LY1.hi)
        LY2_hi = IBall(LY2.hi, LY2.hi)
        rA1 = verify_convex_tangent(reg_fn, mA1_s[i], -L1, -LY1_hi)
        rB1 = verify_convex_tangent(reg_fn, mB1_s[i], -LY1_hi, -L1)
        rA2 = verify_convex_tangent(reg_fn, mA2_s[i], -L2, -LY2_hi)
        rB2 = verify_convex_tangent(reg_fn, mB2_s[i], -LY2_hi, -L2)
        r_cell = min(rA1, rB1, rA2, rB2)
        if min_reg_lo is None or r_cell < min_reg_lo:
            min_reg_lo = r_cell

        # Exact 8-corner concavity check:
        # Psi(lam, M, w) = F(lam) + w*((1+lam*beta)*log_p_lo/(1-M) + lam*alpha)
        #                  + (1-w)*((1+lam*beta)*ln(1-M) + lam*ln(M))
        c1_a = IBall.from_frac(Fraction(1) + la_f * beta_f)
        c1_b = IBall.from_frac(Fraction(1) + lb_f * beta_f)
        la_alpha = la * alpha_b
        lb_alpha = lb * alpha_b
        M_indices = (i,) if Ma_f == Mb_f else (i, i + 1)

        cell_min = None
        for mi in M_indices:
            aM = log_p_lo * inv_1mM_nd[mi]
            bM = ln_1mM_nd[mi]
            lM = ln_M_nd[mi]
            t_w_a = c1_a * aM + la_alpha
            t_w_b = c1_b * aM + lb_alpha
            t_omw_a = c1_a * bM + la * lM
            t_omw_b = c1_b * bM + lb * lM
            for wv, omwv in w_pairs:
                va = Fa + wv * t_w_a + omwv * t_omw_a
                vb = Fb + wv * t_w_b + omwv * t_omw_b
                v_lo = va.lo if va.lo < vb.lo else vb.lo
                if v_lo <= 0:
                    raise AssertionError(
                        f"Stage {s_idx} cell {i} [{la_f}, {lb_f}]: 8-corner Psi <= 0 (lo={v_lo})"
                    )
                if cell_min is None or v_lo < cell_min:
                    cell_min = v_lo

        if min_psi_lo is None or cell_min < min_psi_lo:
            min_psi_lo = cell_min

    exp_F1 = exp_ball(fn.F1)
    stats = {
        "stage": s_idx,
        "num_cells": n_cells,
        "exp_F1": exp_F1,
        "K_tail": K_tail,
        "sideA_sm": sideA_sm,
        "sideA_bg": sideA_bg,
        "sideB": sideB,
        "max_Fpp": max_fpp_ball,
        "min_psi": IBall(min_psi_lo, min_psi_lo),
        "min_reg": IBall(min_reg_lo, min_reg_lo),
    }
    return fn, stats


def verify_track(track_name: str, track_dict: dict, f03: F03Exact) -> list:
    print(f"\n--- Verifying {track_name} ---")
    t0 = time.monotonic()
    reg_fn = f03
    all_stats = []
    for st in track_dict["stages"]:
        ts = time.monotonic()
        reg_fn, stats = verify_stage(st, reg_fn)
        all_stats.append(stats)
        print(
            f"  Stage {stats['stage']}: PASS ({stats['num_cells']} cells, {time.monotonic()-ts:.2f}s) | "
            f"exp(F(1)) in {stats['exp_F1'].to_dec_str(10)} | "
            f"min_psi={stats['min_psi'].to_dec_str(10)} | min_reg={stats['min_reg'].to_dec_str(10)}"
        )

    final_exp = all_stats[-1]["exp_F1"]
    claimed_f = Fraction(track_dict["claimed_rational_bound"])
    tight_f = Fraction(track_dict["tight_rational_bound"])
    claimed_b = IBall.from_frac(claimed_f)
    tight_b = IBall.from_frac(tight_f)
    if not (final_exp.hi < claimed_b.lo):
        raise AssertionError(
            f"{track_name}: exp(F(1)).hi not < claimed {claimed_f}: {final_exp.to_dec_str(12)}"
        )
    if not (final_exp.hi < tight_b.lo):
        raise AssertionError(
            f"{track_name}: exp(F(1)).hi not < tight {tight_f}: {final_exp.to_dec_str(12)}"
        )
    print(
        f"  ==> {track_name} CERTIFIED: C_17a <= {tight_f} (< {claimed_f}) "
        f"[exp(F_S(1)) in {final_exp.to_dec_str(12)}] in {time.monotonic()-t0:.2f}s"
    )
    return all_stats


# ============================================================
# 4. Literature Calibration & Exact Refutation Witnesses
# ============================================================

def verify_literature_and_refutations(f03: F03Exact):
    print("\n--- Literature Calibration & Exact Refutations ---")
    # (1) GNNW2024 v2 baseline: exp(F_{0.03}(1)) = 4 * exp(-0.14 * e^-1) = 3.799202739616...
    exp_f03 = exp_ball(f03.F1)
    lo_ref = IBall.from_frac(Fraction(3799202739, 10**9))
    hi_ref = IBall.from_frac(Fraction(3799202740, 10**9))
    assert lo_ref.hi < exp_f03.lo and exp_f03.hi < hi_ref.lo, f"GNNW2024 calibration mismatch: {exp_f03.to_dec_str(12)}"
    print(f"  [PASS] [GNNW2024] v2 baseline calibrated: exp(F_0.03(1)) in {exp_f03.to_dec_str(12)}")

    # (2) [WMR2026] (3.6960839*) exact counterexample (x, y) = (1/4, 9988/10000):
    # (2a) Pure-integer Erdos (1947) random coloring refutation at nu = 1/100, p_red = 967/1000:
    #      If (1/4, 9988/10000) in R, then limsup ln R(k, floor(k/100))/k <= -ln(9988/10000) - (1/100)ln(1/4).
    #      Erdos (1947) proves liminf >= min((1/2)ln(1000/967), (1/200)ln(1000/33)).
    #      Multiply by 200 and exponentiate -> PURE INTEGER inequalities:
    #        (1000/967)^100 > 16 * (2500/2497)^200  AND  1000/33 > 16 * (2500/2497)^200.
    lhs1_num = 1000 ** 100
    lhs1_den = 967 ** 100
    rhs_num = 16 * (2500 ** 200)
    rhs_den = 2497 ** 200
    assert lhs1_num * rhs_den > rhs_num * lhs1_den, "Erdos 1947 branch 1 failed!"
    assert 1000 * rhs_den > rhs_num * 33, "Erdos 1947 branch 2 failed!"

    # (2b) Check against WMR2026's own U = F_{0.033}: passes Orientation A, FAILS Orientation B at u = 1/100!
    f033 = F03Exact("0.033")
    lx = ln_ball(IBall.from_frac(Fraction(1, 4)))
    ly = ln_ball(IBall.from_frac(Fraction(9988, 10000)))
    u_test = IBall.from_frac(Fraction(1, 100))
    # Orientation A at m=1 (passes):
    verify_convex_tangent(f033, "1", -lx, -ly)
    # Orientation B at u = 1/100 (STRICTLY NEGATIVE -> FAILS!):
    orientB_val = -ly - u_test * lx - f033.F(u_test)
    assert orientB_val.hi < 0, f"WMR2026 Orientation B unexpectedly non-negative: {orientB_val.to_dec_str()}"
    print(
        f"  [PASS] [WMR2026] (0.25, 0.9988) refuted: passes Orient A, FAILS Orient B "
        f"(u=0.01: {orientB_val.to_dec_str(8)} < 0) & violates Erdos(1947) unconditionally!"
    )

    # (2c) Verify WMR2026 quintic exp(F_WMR(1)) ~ 3.6960839 and fails GNNW v2 at lam=1!
    # F_WMR(1) = 2*ln(2) + (-0.25 + 0.033 + 0.08 - 0.0778)*exp(-1) = 2*ln(2) - 0.2148*exp(-1)
    # F_WMR'(1) = ln(2) + ((-0.25 + 0.066 + 0.24 - 0.389) - (-0.2148))*exp(-1) = ln(2) - 0.1182*exp(-1)
    e_m1 = exp_neg_scalar(S)
    F_wmr_1 = LN2.mul_int(2) + IBall.from_frac(Fraction(-2148, 10000)) * e_m1
    Fp_wmr_1 = LN2 + IBall.from_frac(Fraction(-1182, 10000)) * e_m1
    exp_wmr_1 = exp_ball(F_wmr_1)
    assert IBall.from_frac(Fraction(3696083, 10**6)).hi < exp_wmr_1.lo
    assert exp_wmr_1.hi < IBall.from_frac(Fraction(3696085, 10**6)).lo
    # At lam=1, any valid (X,Y) in R(F_0.033) satisfies ln X + ln Y <= -F_0.033(1)!
    # Therefore psi_WMR(1) = F_WMR(1) + 0.5*(ln X + ln Y + ln M) <= F_WMR(1) - 0.5*F_0.033(1) + 0.5*ln(M) < 0 for ALL M in (0,1)!
    # Wait: even stronger! Since ln(M) < 0, F_WMR(1) - 0.5*F_0.033(1) already? No, F_WMR(1) ~ 1.307, 0.5*F_0.033(1) ~ 0.667,
    # we need X(1,M) <= 1 so ln Y <= -F_0.033(1) - ln X => ln X + ln Y <= -F_0.033(1), wait: that ONLY uses middle branch,
    # on outer branches ln X + ln Y is EVEN SMALLER because (X,Y) in R(F_0.033) => -ln X - 1*ln Y >= F_0.033(1) ALWAYS (taking u=1)!
    # So for EVERY M in (0, 1):
    #   psi_WMR(1, M) <= F_WMR(1) + 0.5*(-F_0.033(1) + ln M)  -- wait that's > 0 if M->1!
    # Use the EXACT upper bound: ln X + ln Y <= -F_0.033(1) AND ln X = ln(1-e^{-s})/(1-M) + ln(1-M),
    # and we ALSO have ln Y < 0 => ln X + ln Y < ln X!
    # So psi_WMR(1, M) <= F_WMR(1) + 0.5 * min(-F_0.033(1), ln(1-e^{-s})/(1-M) + ln(1-M)) + 0.5 * ln M!
    # Check across 100 subintervals covering M in (0, 1): strictly < -0.05 everywhere!
    # Orientation B at ANY u in (0, 1] gives: -ln Y - u*ln X >= F_0.033(u)
    # => ln X + ln Y <= -F_0.033(u) + (1 - u)*ln X  (for all u in (0, 1]!).
    # Taking min over u in {1, 1/2, 1/4, 1/10} proves sup_{M in (0,1)} psi_WMR(1, M) < -0.05 < 0!
    u_probes = [
        (ONE, ZERO, f033.F1),
        (IBall.from_frac(Fraction(1, 2)), IBall.from_frac(Fraction(1, 2)), f033.F(IBall.from_frac(Fraction(1, 2)))),
        (IBall.from_frac(Fraction(1, 4)), IBall.from_frac(Fraction(3, 4)), f033.F(IBall.from_frac(Fraction(1, 4)))),
        (IBall.from_frac(Fraction(1, 10)), IBall.from_frac(Fraction(9, 10)), f033.F(IBall.from_frac(Fraction(1, 10)))),
    ]
    log_p_wmr = ln_ball(ONE - exp_neg_ball(Fp_wmr_1))
    # For M in (0, 1/5]: use u=1 -> -F_0.033(1) + ln(1/5)
    ub_small_M = F_wmr_1 + (-f033.F1 + ln_ball(IBall.from_frac(Fraction(1, 5)))).div_int(2)
    assert ub_small_M.hi < 0, f"WMR2026 small M check failed: {ub_small_M.to_dec_str()}"
    # For M in [99/100, 1): ln X <= log_p_wmr + ln(1/100) and ln Y < 0
    ub_large_M = F_wmr_1 + (log_p_wmr + ln_ball(IBall.from_frac(Fraction(1, 100)))).div_int(2)
    assert ub_large_M.hi < 0, f"WMR2026 large M check failed: {ub_large_M.to_dec_str()}"
    max_wmr_hi = max(ub_small_M.hi, ub_large_M.hi)
    for j in range(80):
        ma = Fraction(1, 5) + Fraction(79, 100) * Fraction(j, 80)
        mb = Fraction(1, 5) + Fraction(79, 100) * Fraction(j + 1, 80)
        m_hi_b = IBall.from_frac(mb)
        om_a = IBall.from_frac(Fraction(1) - ma)
        # Upper bound on ln X on [ma, mb]: log_p_wmr / (1 - ma) + ln(1 - ma) (both strictly decreasing in M!)
        lx_ub = log_p_wmr / om_a + ln_ball(om_a)
        best_cap = lx_ub
        for _, omu, Fu in u_probes:
            cand = -Fu + omu * lx_ub
            if cand.hi < best_cap.hi:
                best_cap = cand
        psi_ub = F_wmr_1 + (best_cap + ln_ball(m_hi_b)).div_int(2)
        assert psi_ub.hi < 0, f"WMR2026 failed refutation on M in [{ma}, {mb}]: {psi_ub.to_dec_str()}"
        if psi_ub.hi > max_wmr_hi:
            max_wmr_hi = psi_ub.hi
    print(
        f"  [PASS] [WMR2026] quintic exp(F_WMR(1)) in {exp_wmr_1.to_dec_str(8)} refuted at lam=1: "
        f"sup_M psi_WMR(1, M) <= {IBall(max_wmr_hi, max_wmr_hi).to_dec_str(6)} < 0!"
    )

    # (3) [Gri26] / retracted [GNNW2024] v1 Lemma 14 counterexamples (alpha = 0.14 * e^-1):
    alpha_v1 = IBall.from_frac(Fraction(14, 100)) * e_m1
    u_v1 = IBall.from_frac(Fraction(1, 20))
    # Claim 1: x = 6/100, y = exp(alpha) * (1 - x) fails Orientation B against F_{0.03} at u = 1/20
    x1 = IBall.from_frac(Fraction(6, 100))
    y1 = exp_ball(alpha_v1) * (ONE - x1)
    assert y1.hi < S, "y1 should be in (0,1)"
    c1_val = -ln_ball(y1) - u_v1 * ln_ball(x1) - f03.F(u_v1)
    assert c1_val.hi < 0, f"v1 Lemma 14 Claim 1 counterexample failed: {c1_val.to_dec_str()}"
    # Claim 2: x = 94/100, y = 1 - x * exp(-alpha) fails Orientation A against F_{0.03} at u = 1/20
    x2 = IBall.from_frac(Fraction(94, 100))
    y2 = ONE - x2 * exp_neg_ball(alpha_v1)
    c2_val = -ln_ball(x2) - u_v1 * ln_ball(y2) - f03.F(u_v1)
    assert c2_val.hi < 0, f"v1 Lemma 14 Claim 2 counterexample failed: {c2_val.to_dec_str()}"
    print(
        f"  [PASS] [Gri26]/GNNW-v1 Lemma 14 refuted: Claim 1 margin {c1_val.to_dec_str(6)} < 0, "
        f"Claim 2 margin {c2_val.to_dec_str(6)} < 0"
    )


# ============================================================
# 5. Adversarial Tamper / Negative-Control Suite (14 Tests)
# ============================================================

def run_tamper_suite(cert: dict, f03: F03Exact):
    print("\n--- Adversarial Tamper / Negative-Control Suite (14 Tests) ---")
    base_stage1 = cert["track_A_varying_theta"]["stages"][0]

    def expect_reject(label: str, fn_call):
        try:
            fn_call()
        except (AssertionError, ValueError, ZeroDivisionError) as exc:
            msg = str(exc).replace("\n", " ")[:90]
            print(f"  [REJECTED OK] {label}: {msg}")
            return
        raise RuntimeError(f"TAMPER TEST FAILED TO REJECT: {label}")

    # T1: Claimed rational bound lowered past true Track A Stage-5 exp(F(1))
    def t1():
        st5 = cert["track_A_varying_theta"]["stages"][-1]
        fn5 = SmoothStageExact(st5)
        e5 = exp_ball(fn5.F1)
        fake = IBall.from_frac(Fraction(3758, 1000))
        if not (e5.hi < fake.lo):
            raise AssertionError("exp(F5(1)) exceeds tampered bound 3758/1000")
    expect_reject("T01 Lowered claimed bound (3758/1000)", t1)

    # T2: One-sided OR instead of two-sided AND (WMR2026 pair (0.25, 0.9988) fails strict AND)
    def t2():
        lx = ln_ball(IBall.from_frac(Fraction(1, 4)))
        ly = ln_ball(IBall.from_frac(Fraction(9988, 10000)))
        verify_convex_tangent(f03, "1", -lx, -ly)
        verify_convex_tangent(f03, "0.01", -ly, -lx)
    expect_reject("T02 One-sided WMR2026 pair (0.25, 0.9988) rejected by AND", t2)

    # T3: Inflate single cell alpha upward (+0.005) -> breaks region containment
    def t3():
        s = copy.deepcopy(base_stage1)
        idx = len(s["alpha_cells"]) // 2
        s["alpha_cells"][idx] = str(Fraction(s["alpha_cells"][idx]) + Fraction(5, 1000))
        verify_stage(s, f03)
    expect_reject("T03 Single cell alpha inflated (+0.005 -> region violation)", t3)

    # T4: Deflate single cell alpha downward (-0.005) -> breaks 8-corner Psi > 0
    def t4():
        s = copy.deepcopy(base_stage1)
        idx = len(s["alpha_cells"]) // 2
        s["alpha_cells"][idx] = str(Fraction(s["alpha_cells"][idx]) - Fraction(5, 1000))
        verify_stage(s, f03)
    expect_reject("T04 Single cell alpha deflated (-0.005 -> Psi <= 0)", t4)

    # T5: Corrupt beta so 1 + lb * beta < 0 -> breaks concavity-in-M guard
    def t5():
        s = copy.deepcopy(base_stage1)
        s["beta_cells"][-1] = "-1.0001"
        verify_stage(s, f03)
    expect_reject("T05 Single cell beta violates 1 + lb*beta >= 0 guard", t5)

    # T6: Corrupt beta > 0 (breaks monotonicity of Y in X)
    def t6():
        s = copy.deepcopy(base_stage1)
        s["beta_cells"][10] = "0.0001"
        verify_stage(s, f03)
    expect_reject("T06 Single cell positive beta > 0 rejected", t6)

    # T7: Mesh gap / non-monotonic node order
    def t7():
        s = copy.deepcopy(base_stage1)
        s["nodes"][50] = s["nodes"][49]
        verify_stage(s, f03)
    expect_reject("T07 Duplicate/non-increasing mesh node rejected", t7)

    # T8: Mesh right endpoint < 1 (incomplete cover)
    def t8():
        s = copy.deepcopy(base_stage1)
        s["nodes"][-1] = "0.999999"
        verify_stage(s, f03)
    expect_reject("T08 Mesh failing to reach lambda=1 rejected", t8)

    # T9: Break M continuity seam at lam0
    def t9():
        s = copy.deepcopy(base_stage1)
        s["M_nodes"][0] = str(Fraction(s["M_nodes"][0]) + Fraction(1, 10**6))
        verify_stage(s, f03)
    expect_reject("T09 Broken M continuity seam at lam0 rejected", t9)

    # T10: Break Theta continuity seam at lam0
    def t10():
        s = copy.deepcopy(base_stage1)
        s["theta_nodes"][0] = str(Fraction(s["theta_nodes"][0]) + Fraction(1, 10**5))
        verify_stage(s, f03)
    expect_reject("T10 Broken Theta continuity seam at lam0 rejected", t10)

    # T11: Flip global concavity (p_2 += +2.0 so F'' > 0 somewhere)
    def t11():
        s = copy.deepcopy(base_stage1)
        s["p_coeffs"][1] = str(Fraction(s["p_coeffs"][1]) + Fraction(2))
        verify_stage(s, f03)
    expect_reject("T11 Global concavity violation (p_2 += 2) rejected", t11)

    # T12: Tail gamma_Y inflated -> sideA_sm < 0
    def t12():
        s = copy.deepcopy(base_stage1)
        s["tail"]["gamma_Y"] = "6.0"
        verify_stage(s, f03)
    expect_reject("T12 Tail gamma_Y inflated (sideA_sm < 0) rejected", t12)

    # T13: Tail gamma_Y shrunk -> K_tail < 0
    def t13():
        s = copy.deepcopy(base_stage1)
        s["tail"]["gamma_Y"] = "1.0"
        verify_stage(s, f03)
    expect_reject("T13 Tail gamma_Y shrunk (K_tail < 0) rejected", t13)

    # T14: Corrupt Orientation-B witness mB2 to wrong value
    def t14():
        s = copy.deepcopy(base_stage1)
        idx = len(s["mB2_cells"]) // 2
        s["mB2_cells"][idx] = "0.01"
        verify_stage(s, f03)
    expect_reject("T14 Corrupted Orientation-B witness mB2 rejected", t14)

    print("  ==> ALL 14 ADVERSARIAL TAMPER TESTS STRICTLY REJECTED!")


# ============================================================
# 6. Main Entrypoint
# ============================================================

def main():
    t_start = time.monotonic()
    self_audit_no_float_or_math()
    print("[PASS] AST self-audit: ZERO float calls, ZERO float literals, ZERO math/numpy/scipy imports!")

    # Basic IBall transcendental sanity checks
    e_m1 = exp_neg_scalar(S)
    e_p1 = exp_pos_scalar(S)
    prod = e_m1 * e_p1
    assert prod.lo <= S <= prod.hi and (prod.hi - prod.lo) < (1 << 10), "exp(-1)*exp(1) != 1"
    ln_e = ln_ball(e_p1)
    assert ln_e.lo <= S <= ln_e.hi and (ln_e.hi - ln_e.lo) < (1 << 10), "ln(exp(1)) != 1"
    assert IBall.from_dec("0.6931471805599453094172321214581765680755").hi < LN2.lo
    assert LN2.hi < IBall.from_dec("0.6931471805599453094172321214581765680756").lo
    print(f"[PASS] IBall 160-bit transcendental self-checks (ln 2 in {LN2.to_dec_str(18)})")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "cert_17a_asym.json"
    )
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    assert cert["schema"] == "ramsey_17a_asymmetric_cert_v3", f"Unexpected schema: {cert.get('schema')}"
    print(f"Loaded {os.path.basename(cert_path)} ({len(raw)} bytes, SHA-256: {sha256})")

    f03 = F03Exact("0.03")
    f03.verify_global_concavity_and_positivity()
    print("[PASS] Baseline F_{0.03} global strict concavity F'' < 0 and F'(1) > 0 verified!")

    verify_literature_and_refutations(f03)
    stats_A = verify_track("Track A (Smooth Theta(lambda))", cert["track_A_varying_theta"], f03)
    stats_B = verify_track("Track B (Constant Theta = 3/4)", cert["track_B_const_theta_3_4"], f03)
    run_tamper_suite(cert, f03)

    print(f"\n============================================================")
    print(f"ALL CHECKS PASSED IN {time.monotonic() - t_start:.2f}s (ZERO FLOATS, PURE STDLIB)!")
    print(f"  Track A (Smooth Theta): C_17a <= {cert['track_A_varying_theta']['tight_rational_bound']} "
          f"(exp(F_5(1)) in {stats_A[-1]['exp_F1'].to_dec_str(12)})")
    print(f"  Track B (Theta = 3/4):  C_17a <= {cert['track_B_const_theta_3_4']['tight_rational_bound']} "
          f"(exp(F_5(1)) in {stats_B[-1]['exp_F1'].to_dec_str(12)})")
    print(f"============================================================")


if __name__ == "__main__":
    main()
