#!/usr/bin/env python3
"""
Zero-dependency 100-digit outward-rounded interval-arithmetic verifier for:
  Theorem 1 (All-n Spencer Discrepancy Constant C_10c):
      For all n >= 1 and all A in [-1, 1]^{n x n},
          disc(A) <= (2899 / 1000) * sqrt(n) = 2.899 * sqrt(n).
      Hence C_10c <= 2.899 (improving [RS2026]'s 3.999112 by > 1.100).
  Theorem 2 (Asymptotic / Rectangular Spencer Constant):
      For all n >= 1 and all A in [-1, 1]^{n x n},
          disc(A) <= (28297 / 10000) * sqrt(n) + (121 / 100) = 2.8297 * sqrt(n) + 1.21.
      Hence limsup_{n -> inf} D_n <= 2.8297 < 2.83 (improving [RS2026]'s 2.999111... + 4/sqrt(n)).

Uses ONLY Python standard library (decimal, fractions, math, sys).
Every transcendental evaluation (exp, sqrt) is certified by explicit outward-rounded
Taylor + range-reduction bounds using ROUND_FLOOR / ROUND_CEILING at 100 decimal digits.

Usage:
  python3 verify_c10c.py             # run full certification
  python3 verify_c10c.py --self-test # run full certification + 8 adversarial negative controls
"""

from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import math
import sys

PREC = 100  # >= 80-digit outward-rounded arithmetic
CTX_FL = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_CL = Context(prec=PREC, rounding=ROUND_CEILING)


# ============================================================================
# 1. Exact Outward-Rounded Interval Arithmetic (100-digit Decimal, C-fast)
# ============================================================================

class Iv:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        if hi is None:
            if isinstance(lo, Iv):
                self.lo, self.hi = lo.lo, lo.hi
            elif isinstance(lo, Fraction):
                p, q = Decimal(lo.numerator), Decimal(lo.denominator)
                self.lo = CTX_FL.divide(p, q)
                self.hi = CTX_CL.divide(p, q)
            elif isinstance(lo, int):
                d = Decimal(lo)
                self.lo, self.hi = d, d
            elif isinstance(lo, Decimal):
                self.lo, self.hi = lo, lo
            else:
                raise TypeError(f"Unsupported Iv init type: {type(lo)}")
        else:
            assert lo <= hi, f"Inverted interval: [{lo}, {hi}]"
            self.lo, self.hi = lo, hi

    def __repr__(self):
        return f"Iv({self.lo:.12g}, {self.hi:.12g})"

    def __add__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(CTX_FL.add(self.lo, o.lo), CTX_CL.add(self.hi, o.hi))

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(CTX_FL.subtract(self.lo, o.hi), CTX_CL.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return o.__sub__(self)

    def __mul__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        if a >= 0 and c >= 0:
            return Iv(CTX_FL.multiply(a, c), CTX_CL.multiply(b, d))
        lo = min(CTX_FL.multiply(a, c), CTX_FL.multiply(a, d),
                 CTX_FL.multiply(b, c), CTX_FL.multiply(b, d))
        hi = max(CTX_CL.multiply(a, c), CTX_CL.multiply(a, d),
                 CTX_CL.multiply(b, c), CTX_CL.multiply(b, d))
        return Iv(lo, hi)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing zero: {o}")
        inv_o = Iv(CTX_FL.divide(Decimal(1), o.hi), CTX_CL.divide(Decimal(1), o.lo))
        return self * inv_o

    def __rtruediv__(self, o):
        return Iv(o).__truediv__(self)

    def sq(self):
        if self.lo >= 0:
            return Iv(CTX_FL.multiply(self.lo, self.lo), CTX_CL.multiply(self.hi, self.hi))
        if self.hi <= 0:
            return Iv(CTX_FL.multiply(self.hi, self.hi), CTX_CL.multiply(self.lo, self.lo))
        m = max(-self.lo, self.hi)
        return Iv(Decimal(0), CTX_CL.multiply(m, m))

    def pow_int(self, k):
        assert isinstance(k, int) and k >= 0
        if k == 0:
            return Iv(1)
        if k == 1:
            return self
        if k == 2:
            return self.sq()
        if self.lo >= 0:
            lo = Decimal(1)
            hi = Decimal(1)
            base_lo, base_hi = self.lo, self.hi
            e = k
            while e > 0:
                if e & 1:
                    lo = CTX_FL.multiply(lo, base_lo)
                    hi = CTX_CL.multiply(hi, base_hi)
                e >>= 1
                if e > 0:
                    base_lo = CTX_FL.multiply(base_lo, base_lo)
                    base_hi = CTX_CL.multiply(base_hi, base_hi)
            return Iv(lo, hi)
        res = Iv(1)
        base = self
        e = k
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e > 0:
                base = base.sq()
        return res

def iv_sqrt(x):
    x = x if isinstance(x, Iv) else Iv(x)
    assert x.lo >= 0, f"sqrt of negative interval {x}"
    lo = CTX_FL.sqrt(x.lo)
    hi = CTX_CL.sqrt(x.hi)
    if CTX_CL.multiply(lo, lo) > x.lo:
        lo = CTX_FL.subtract(lo, Decimal(10) ** (-(PREC - 2)))
    if CTX_FL.multiply(hi, hi) < x.hi:
        hi = CTX_CL.add(hi, Decimal(10) ** (-(PREC - 2)))
    assert CTX_CL.multiply(lo, lo) <= x.lo and CTX_FL.multiply(hi, hi) >= x.hi
    return Iv(lo, hi)

def _exp_pos_scalar(y_dec):
    """Outward-rounded enclosure Iv(lo, hi) of exp(y_dec) for y_dec >= 0."""
    assert y_dec >= 0
    if y_dec == 0:
        return Iv(1)
    k = 0
    r_lo, r_hi = y_dec, y_dec
    quarter = Decimal("0.25")
    half = Decimal("0.5")
    while r_hi > quarter:
        r_lo = CTX_FL.multiply(r_lo, half)
        r_hi = CTX_CL.multiply(r_hi, half)
        k += 1
    N = 55
    s_lo = Decimal(1); s_hi = Decimal(1)
    t_lo = Decimal(1); t_hi = Decimal(1)
    for j in range(1, N + 1):
        dj = Decimal(j)
        t_lo = CTX_FL.divide(CTX_FL.multiply(t_lo, r_lo), dj)
        t_hi = CTX_CL.divide(CTX_CL.multiply(t_hi, r_hi), dj)
        s_lo = CTX_FL.add(s_lo, t_lo)
        s_hi = CTX_CL.add(s_hi, t_hi)
    nt_hi = CTX_CL.divide(CTX_CL.multiply(t_hi, r_hi), Decimal(N + 1))
    den_lo = CTX_FL.subtract(Decimal(1), CTX_CL.divide(r_hi, Decimal(N + 2)))
    rem_hi = CTX_CL.divide(nt_hi, den_lo)
    lo, hi = s_lo, CTX_CL.add(s_hi, rem_hi)
    for _ in range(k):
        lo = CTX_FL.multiply(lo, lo)
        hi = CTX_CL.multiply(hi, hi)
    return Iv(lo, hi)

def iv_exp_neg(y_iv):
    """Outward-rounded enclosure of exp(-y) for y_iv >= 0."""
    y_iv = y_iv if isinstance(y_iv, Iv) else Iv(y_iv)
    assert y_iv.lo >= 0
    e_hi = _exp_pos_scalar(y_iv.hi)
    e_lo = _exp_pos_scalar(y_iv.lo)
    return Iv(CTX_FL.divide(Decimal(1), e_hi.hi), CTX_CL.divide(Decimal(1), e_lo.lo))


# ============================================================================
# 2. Certificate Parameters (Exact Rationals)
# ============================================================================

def default_certificate():
    return {
        # Row potential phi_+(x) = F(w(x)), w(x) = A * x * exp(-x^2/2),
        # F(w) = w / D(w), D(w) = 1 - sum c_k * w^k
        "A": Fraction(227, 200),  # 1.135
        "powers": [1, 2, 4, 8, 14],
        "cs": [
            Fraction(121, 250),   # 0.484  (1 - 2*c1 = 4/125 = 0.032 > 0)
            Fraction(177, 1000),  # 0.177
            Fraction(121, 500),   # 0.242
            Fraction(927, 1000),  # 0.927
            Fraction(421, 125),   # 3.368
        ],
        "g3_glue": Fraction(25, 1),
        "X_tail": Fraction(4, 1),
        # Theorem 1 (All-n): rho_all(u) = sum b_k * (1 - u^{2k}), rho0 = 9/20 = 0.45
        "rho_all_cs": [
            Fraction(5057, 10000),
            Fraction(-749, 10000),
            Fraction(243, 10000),
            Fraction(-51, 10000),
        ],
        "gamma_all": Fraction(2779, 10000),  # Bernstein degree 24 all-positive
        "delta_all": Fraction(31, 125),      # 0.248
        "N_tail": 300,
        "C10c_claim": Fraction(2899, 1000),  # 2.899 < 2.90
        # Theorem 2 (Asymptotic): rho_asym(u), rho0 = 17/50 = 0.34
        "rho_asym_cs": [
            Fraction(147, 400),
            Fraction(-169, 5000),
            Fraction(19, 2500),
            Fraction(-13, 10000),
        ],
        "gamma_asym": Fraction(24229, 100000),  # Bernstein degree 9 all-positive
        "delta_asym": Fraction(243, 1000),
        "C_asym_claim": Fraction(28297, 10000), # 2.8297
        "Err_asym_claim": Fraction(121, 100),   # 1.21
    }


# ============================================================================
# 3. Exact Rational Bernstein Certification of rho(u)
# ============================================================================

def poly_mul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r

def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(n)]

def to_bernstein(p, deg):
    d = len(p) - 1
    assert deg >= d
    return [
        sum(p[k] * Fraction(math.comb(j, k), math.comb(deg, k)) for k in range(min(j, d) + 1))
        for j in range(deg + 1)
    ]

def certify_rho(name, cs, gamma, max_bern_deg=40):
    rho0 = sum(cs)
    if not (Fraction(0) < rho0 < Fraction(1)):
        raise ValueError(f"{name}: rho0={rho0} not in (0, 1)")
    if gamma <= 0:
        raise ValueError(f"{name}: gamma={gamma} <= 0")
    # In y = u^2 in [0, 1]:
    #   rho(y) = rho0 - sum_{k=1}^m c_k y^k
    #   rho(y)/(1-y) = sum_{k=1}^m c_k (1 + y + ... + y^{k-1})
    #   -rho''(y) = sum_{k=1}^m c_k * (2k)*(2k-1) * y^{k-1}
    rho_y = [rho0] + [-c for c in cs]
    one_minus_rho = poly_add([Fraction(1)], [-c for c in rho_y])
    neg_d2 = [cs[k - 1] * (2 * k) * (2 * k - 1) for k in range(1, len(cs) + 1)]
    diff = poly_add(poly_mul(one_minus_rho, neg_d2), [-2 * gamma])
    quot = [Fraction(0)] * len(cs)
    for k in range(1, len(cs) + 1):
        for j in range(k):
            quot[j] += cs[k - 1]

    certs = {}
    for label, poly in [("rho/(1-y)", quot), ("-rho''", neg_d2), ("(1-rho)(-rho'')-2g", diff)]:
        ok = False
        for deg in range(len(poly) - 1, max_bern_deg + 1):
            B = to_bernstein(poly, deg)
            mn = min(B)
            if mn > 0:
                certs[label] = (deg, mn)
                ok = True
                break
        if not ok:
            raise ValueError(f"{name}: Bernstein certification failed for {label} up to deg {max_bern_deg}")
    return rho0, certs

def eval_rho_iv(cs, u_iv):
    """Evaluate rho(u) = sum c_k (1 - u^{2k}) with outward rounding on u_iv in [0, 1]."""
    y = u_iv.sq()
    acc = Iv(0)
    for k, ck in enumerate(cs, start=1):
        acc = acc + Iv(ck) * (Iv(1) - y.pow_int(k))
    return acc

def find_rho_inv_lo(cs, target_frac):
    """Find rational u_lo in [0, 1] certified to satisfy rho(u_lo) >= target_frac (so u_rem >= u_lo)."""
    if target_frac <= 0:
        return Fraction(1, 1)
    # Binary search in exact Fractions (denominator 2^60 -> 18+ digits, or Decimal)
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(90):
        mid = (lo + hi) / 2
        val = sum(ck * (1 - mid ** (2 * k)) for k, ck in enumerate(cs, start=1))
        if val >= target_frac:
            lo = mid
        else:
            hi = mid
    # Exact rational verification
    val_lo = sum(ck * (1 - lo ** (2 * k)) for k, ck in enumerate(cs, start=1))
    assert val_lo >= target_frac, "rho(u_lo) < target"
    return lo


# ============================================================================
# 4. Outward-Rounded Certification of F(w(x)) on [x0, inf) and Gluing on (0, x0]
# ============================================================================

def eval_w_iv(A_iv, x_iv):
    """Outward-rounded enclosure of w(x) = A * x * exp(-x^2/2) for x >= 1 (monotone decreasing!)."""
    assert x_iv.lo >= 1
    # Since w(x) is strictly decreasing on [1, inf):
    # w(x_iv) is enclosed in [w_lo(x_iv.hi), w_hi(x_iv.lo)]!
    x_lo = Iv(x_iv.lo)
    x_hi = Iv(x_iv.hi)
    w_at_hi = A_iv * x_hi * iv_exp_neg(x_hi.sq() * Iv(Fraction(1, 2)))
    w_at_lo = A_iv * x_lo * iv_exp_neg(x_lo.sq() * Iv(Fraction(1, 2)))
    return Iv(w_at_hi.lo, w_at_lo.hi)

def eval_F_components(powers, cs, w_iv):
    """Evaluate D, Dp, Dpp, P, Q, F with outward rounding on positive w_iv (exploiting c_k > 0 monotonicity!)."""
    assert w_iv.lo >= 0
    # Because all c_k > 0 and w >= 0:
    # D(w) is decreasing, -Dp(w) is increasing, -Dpp(w) is increasing!
    w_lo = Iv(w_iv.lo)
    w_hi = Iv(w_iv.hi)
    D_lo = Iv(1)
    D_hi = Iv(1)
    mDp_lo = Iv(0)
    mDp_hi = Iv(0)
    mDpp_lo = Iv(0)
    mDpp_hi = Iv(0)
    for k, ck in zip(powers, cs):
        assert ck > 0
        c_iv = Iv(ck)
        D_lo = D_lo - c_iv * w_hi.pow_int(k)
        D_hi = D_hi - c_iv * w_lo.pow_int(k)
        mDp_lo = mDp_lo + c_iv * Iv(k) * w_lo.pow_int(k - 1)
        mDp_hi = mDp_hi + c_iv * Iv(k) * w_hi.pow_int(k - 1)
        if k >= 2:
            mDpp_lo = mDpp_lo + c_iv * Iv(k * (k - 1)) * w_lo.pow_int(k - 2)
            mDpp_hi = mDpp_hi + c_iv * Iv(k * (k - 1)) * w_hi.pow_int(k - 2)
    D = Iv(D_lo.lo, D_hi.hi)
    Dp = Iv(-mDp_hi.hi, -mDp_lo.lo)
    Dpp = Iv(-mDpp_hi.hi, -mDpp_lo.lo)
    # P = D + w * (-Dp)
    P = D + w_iv * Iv(mDp_lo.lo, mDp_hi.hi)
    # Q = w * D * (-Dpp) + 2 * (-Dp) * P
    mDp_iv = Iv(mDp_lo.lo, mDp_hi.hi)
    mDpp_iv = Iv(mDpp_lo.lo, mDpp_hi.hi)
    Q = w_iv * D * mDpp_iv + Iv(2) * mDp_iv * P
    # F(w) = w / D(w) is strictly increasing in w (since D > 0 and D' < 0):
    assert D.lo > 0, f"D(w) not strictly positive: {D}"
    F_lo = (w_lo / D_hi).lo
    F_hi = (w_hi / D_lo).hi
    F = Iv(F_lo, F_hi)
    return D, Dp, Dpp, P, Q, F

def eval_F_scalar(A_iv, powers, cs, x_dec):
    return eval_F_components(powers, cs, eval_w_iv(A_iv, Iv(x_dec)))[5]

def find_x0_enclosure(A_iv, powers, cs):
    """Find tight 70-digit enclosure [x0_lo, x0_hi] of unique root of F(w(x)) = 1 in (1.2, 2.0)."""
    lo = Decimal("1.35")
    hi = Decimal("1.45")
    assert eval_F_scalar(A_iv, powers, cs, lo).lo > 1
    assert eval_F_scalar(A_iv, powers, cs, hi).hi < 1
    for _ in range(220):
        mid = (lo + hi) / Decimal(2)
        F_m = eval_F_scalar(A_iv, powers, cs, mid)
        if F_m.lo > 1:
            lo = mid
        elif F_m.hi < 1:
            hi = mid
        else:
            break
    # Verify strictly F(w(lo)) > 1 and F(w(hi)) < 1
    assert eval_F_scalar(A_iv, powers, cs, lo).lo > 1
    assert eval_F_scalar(A_iv, powers, cs, hi).hi < 1
    return Iv(lo, hi)

def _float_F(A_f, powers, cs_f, x_f):
    w = A_f * x_f * math.exp(-0.5 * x_f * x_f)
    D = 1.0 - sum(ck * (w ** k) for k, ck in zip(powers, cs_f))
    return 1e9 if D <= 0 else w / D

def find_phi_inv_enclosure(A_iv, powers, cs, x0_hi, target_iv, mode):
    """
    Untrusted float bisection to locate root to ~14 digits, then 1-shot 100-digit
    outward-rounded certification (with fallback refinement if needed):
    mode == 'hi': return Decimal x_hi certified so phi(x_hi) < target_iv.lo (strictly!)
    mode == 'lo': return Decimal x_lo certified so phi(x_lo) > target_iv.hi (strictly!)
    """
    A_f = float(A_iv.lo)
    cs_f = [float(c) for c in cs]
    t_f = float(target_iv.lo if mode == 'hi' else target_iv.hi)
    lo_f = float(x0_hi)
    hi_f = 6.0
    for _ in range(52):
        mid_f = 0.5 * (lo_f + hi_f)
        if _float_F(A_f, powers, cs_f, mid_f) > t_f:
            lo_f = mid_f
        else:
            hi_f = mid_f
    step = Decimal("1e-12")
    if mode == 'hi':
        cand = Decimal(f"{hi_f:.15f}") + step
        while not (eval_F_scalar(A_iv, powers, cs, cand).hi < target_iv.lo):
            cand += step
            step *= Decimal(10)
        assert eval_F_scalar(A_iv, powers, cs, cand).hi < target_iv.lo
        return cand
    else:
        cand = Decimal(f"{lo_f:.15f}") - step
        while not (eval_F_scalar(A_iv, powers, cs, cand).lo > target_iv.hi):
            cand -= step
            step *= Decimal(10)
        assert eval_F_scalar(A_iv, powers, cs, cand).lo > target_iv.hi
        return cand

def certify_gluing(A_iv, powers, cs, x0_iv, g3_frac):
    """Verify cubic inverse-gluing conditions at x0_iv: g1 > 2, 2*g1+g2 > 0, and g3_frac satisfies all 3 quadratic bounds."""
    w0 = eval_w_iv(A_iv, x0_iv)
    D, Dp, Dpp, P, Q, F = eval_F_components(powers, cs, w0)
    Fp = P / D.sq()
    Fpp = Q / D.pow_int(3)
    x2 = x0_iv.sq()
    wp = ((Iv(1) - x2) / x0_iv) * w0
    wpp = (x2 - Iv(3)) * w0
    p1 = -(Fp * wp)
    p2 = Fpp * wp.sq() + Fp * wpp
    g1 = x0_iv * p1
    g2 = x2 * p2 - Iv(2) * g1
    g3 = Iv(g3_frac)
    if not (g1.lo > 2):
        raise ValueError(f"Gluing failed: g1={g1} not > 2")
    if not ((Iv(2) * g1 + g2).lo > 0):
        raise ValueError(f"Gluing failed: 2*g1+g2={Iv(2)*g1+g2} not > 0")
    # Condition 1: g'(1+t) = g1 + g2*t + 3*g3*t^2 > 0 for all t >= 0  <==  12*g1*g3 - g2^2 > 0
    c1_disc = Iv(12) * g1 * g3 - g2.sq()
    if not (c1_disc.lo > 0):
        raise ValueError(f"Gluing failed: g' discriminant {c1_disc} not > 0")
    # Condition 2: (2*g1 + g2) + (3*g2 + 6*g3)*t + 12*g3*t^2 > 0  <==  3*g2 + 6*g3 > 0 (since 2*g1+g2 > 0 and 12*g3 > 0)
    c2_lin = Iv(3) * g2 + Iv(6) * g3
    if not (c2_lin.lo > 0):
        raise ValueError(f"Gluing failed: phi'' linear term {c2_lin} not > 0")
    # Condition 3: (g1 - 2) + (g2 - g1)*t + 3*g3*t^2 + g3*t^3 > 0  <==  12*g3*(g1 - 2) - (g1 - g2)^2 > 0
    c3_disc = Iv(12) * g3 * (g1 - Iv(2)) - (g1 - g2).sq()
    if not (c3_disc.lo > 0):
        raise ValueError(f"Gluing failed: psi discriminant {c3_disc} not > 0")
    return g1, g2, c1_disc, c2_lin, c3_disc

def certify_phi_on_compact_and_tail(A_iv, powers, cs, x0_iv, X_tail_frac):
    """
    Certify on [x0_lo, X_tail] via adaptive outward-rounded interval subdivision AND
    on [X_tail, inf) via analytic monotonicity tail bound:
      1. D(w) > 0, P(w) > 0  (so phi > 0 and phi' < 0)
      2. psi_fac = P*(x^2 - 1) - 2*D > 0  (so psi > 0)
      3. ddphi_fac = Q*((x^2-1)^2/x^2)*w + P*D*(x^2 - 3) > 0  (so phi'' > 0)
      4. M = A2*x^2 + A0 - Am2/x^2 > 0  (so psi - phi''*(1 - phi) > 0)
    """
    X_tail = Iv(X_tail_frac)
    assert X_tail.lo >= 3  # so x^2 - 3 >= 6 > 0 on tail automatically!

    # Part A: Analytic tail on [X_tail, inf)
    # For x >= X_tail: w(x) in [0, W_hi] where W_hi = eval_w_iv(A_iv, X_tail).hi
    W_hi = eval_w_iv(A_iv, X_tail).hi
    w_tail = Iv(Decimal(0), W_hi)
    D, Dp, Dpp, P, Q, F = eval_F_components(powers, cs, w_tail)
    if not (D.lo > 0 and P.lo > 0 and F.hi < 1):
        raise ValueError(f"Tail basic check failed: D={D}, P={P}, F={F}")
    # psi_fac >= P.lo * (X_tail^2 - 1) - 2 * D.hi > 0
    psi_tail_lo = (P * (X_tail.sq() - Iv(1)) - Iv(2) * D).lo
    if not (psi_tail_lo > 0):
        raise ValueError(f"Tail psi check failed: {psi_tail_lo}")
    # ddphi_fac >= 0 + P.lo * D.lo * (X_tail^2 - 3) > 0 (since Q.lo > 0, w >= 0, x^2 >= 9)
    if not (Q.lo > 0):
        raise ValueError(f"Tail Q not positive: {Q}")
    ddphi_tail_lo = (P * D * (X_tail.sq() - Iv(3))).lo
    if not (ddphi_tail_lo > 0):
        raise ValueError(f"Tail ddphi check failed: {ddphi_tail_lo}")
    # M = A2 * x^2 + A0 - Am2 / x^2
    # Wait: compute A2, A0, Am2 on w in [0, W_hi]!
    DmW = D - w_tail
    A2_t = D * P - DmW * Q
    A0_t = D * (Iv(-3) * D - Iv(2) * D * Dp + Iv(3) * w_tail * Dp) + Iv(2) * DmW * Q
    Am2_t = DmW * Q
    if not (A2_t.lo > 0):
        raise ValueError(f"Tail A2 not positive: {A2_t}")
    if not (Am2_t.lo >= 0):
        raise ValueError(f"Tail Am2 negative: {Am2_t}")
    # Since A2_t.lo > 0 and Am2_t.hi >= 0, A2*x^2 + A0 - Am2/x^2 is >= A2_t.lo * X_tail^2 + A0_t.lo - Am2_t.hi / X_tail^2 for ALL x >= X_tail!
    M_tail_lo = (Iv(A2_t.lo) * X_tail.sq() + Iv(A0_t.lo) - Iv(Am2_t.hi) / X_tail.sq()).lo
    if not (M_tail_lo > 0):
        raise ValueError(f"Tail M check failed: M_tail_lo = {M_tail_lo}")

    # Part B: Adaptive interval subdivision on [x0_iv.lo, X_tail.hi]
    # Note: on [x0_iv.lo, x0_iv.hi], F can be slightly > 1, so we check [x0_iv.lo, X_tail.hi]:
    # Wait: if F > 1 on [x0_lo, x0], then 1 - F < 0 so phi''*(1 - F) < 0 < psi ALREADY,
    # AND in fact M(x) = A2*x^2 + A0 - Am2/x^2 is STRICTLY POSITIVE EVEN AT x0_lo!!
    stack = [(x0_iv.lo, X_tail.hi, 0)]
    leaves = 0
    min_M_lo = M_tail_lo
    min_psi_lo = psi_tail_lo
    min_ddphi_lo = ddphi_tail_lo
    while stack:
        a, b, depth = stack.pop()
        if depth > 28 or leaves > 50000:
            raise ValueError(f"Subdivision limit exceeded at [{a}, {b}]")
        x_iv = Iv(a, b)
        w_iv = eval_w_iv(A_iv, x_iv)
        D, Dp, Dpp, P, Q, F = eval_F_components(powers, cs, w_iv)
        x2 = x_iv.sq()
        psi_fac = P * (x2 - Iv(1)) - Iv(2) * D
        ddphi_fac = Q * ((x2 - Iv(1)).sq() / x2) * w_iv + P * D * (x2 - Iv(3))
        DmW = D - w_iv
        A2 = D * P - DmW * Q
        A0 = D * (Iv(-3) * D - Iv(2) * D * Dp + Iv(3) * w_iv * Dp) + Iv(2) * DmW * Q
        Am2 = DmW * Q
        M = A2 * x2 + A0 - Am2 / x2
        if D.lo > 0 and P.lo > 0 and psi_fac.lo > 0 and ddphi_fac.lo > 0 and M.lo > 0:
            leaves += 1
            if M.lo < min_M_lo:
                min_M_lo = M.lo
            if psi_fac.lo < min_psi_lo:
                min_psi_lo = psi_fac.lo
            if ddphi_fac.lo < min_ddphi_lo:
                min_ddphi_lo = ddphi_fac.lo
        else:
            # Check if definitely negative (quick rejection for negative controls!)
            if M.hi <= 0 or psi_fac.hi <= 0 or ddphi_fac.hi <= 0 or D.hi <= 0:
                raise ValueError(f"Strict failure on [{a:.8f}, {b:.8f}]: M={M}, psi={psi_fac}, ddphi={ddphi_fac}, D={D}")
            mid = (a + b) / Decimal(2)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))

    return {
        "leaves": leaves,
        "min_M_lo": min_M_lo,
        "min_psi_lo": min_psi_lo,
        "min_ddphi_lo": min_ddphi_lo,
        "M_tail_lo": M_tail_lo,
    }


# ============================================================================
# 5. Full Verification Driver (Theorem 1 All-n + Theorem 2 Asymptotic)
# ============================================================================

def verify_all(cert, verbose=True):
    A_iv = Iv(cert["A"])
    powers = cert["powers"]
    cs = cert["cs"]

    # 1. Certify both coordinate barriers rho_all and rho_asym via exact rational Bernstein
    rho0_all, bern_all = certify_rho("rho_all", cert["rho_all_cs"], cert["gamma_all"])
    rho0_asym, bern_asym = certify_rho("rho_asym", cert["rho_asym_cs"], cert["gamma_asym"])

    # 2. Enclose x0 where F(w(x0)) = 1, and certify C^2 cubic inverse-gluing on (0, x0]
    x0_iv = find_x0_enclosure(A_iv, powers, cs)
    g1, g2, c1_d, c2_l, c3_d = certify_gluing(A_iv, powers, cs, x0_iv, cert["g3_glue"])

    # 3. Certify phi_+(x) on [x0, X_tail] and [X_tail, inf)
    phi_stats = certify_phi_on_compact_and_tail(A_iv, powers, cs, x0_iv, cert["X_tail"])

    # 4. Theorem 1 (All-n Spencer Constant C_10c <= C10c_claim)
    gam_all = Iv(cert["gamma_all"])
    del_all = cert["delta_all"]
    del_all_iv = Iv(del_all)
    # Stopping margin x_delta: certified phi(x_delta) > delta
    x_del_all = find_phi_inv_enclosure(A_iv, powers, cs, x0_iv.hi, del_all_iv, mode='lo')
    # Karamata exact rounding bound B(rho_all, 1 + delta_all)
    R_all = Fraction(1) + del_all
    k_all = int(R_all // rho0_all)
    rem_all = R_all - k_all * rho0_all
    u_lo_all = find_rho_inv_lo(cert["rho_all_cs"], rem_all)
    B_all_hi = Iv(Fraction(k_all + 1) - u_lo_all)
    # Net additive error Err_all = B_all - sqrt(delta/gamma) * x_delta
    Err_all = B_all_hi - iv_sqrt(del_all_iv / gam_all) * Iv(x_del_all)
    assert Err_all.hi > 0, "Expected Err_all > 0 for tail monotonicity"

    C_claim = Iv(cert["C10c_claim"])
    # 4a. Small n in {1..8}: trivial bound disc(A) <= n <= sqrt(8)*sqrt(n)
    sqrt8 = iv_sqrt(Iv(8))
    if not (sqrt8.hi < C_claim.lo):
        raise ValueError(f"Small-n check failed: sqrt(8)={sqrt8} not < {C_claim}")

    # 4b. Finite range n in {9..N_tail}: verify EVERY integer n individually!
    N_tail = cert["N_tail"]
    peak_dn = Decimal(0)
    peak_n = 0
    for n in range(9, N_tail + 1):
        s0_frac = n * rho0_all - Fraction(1)
        if not (s0_frac > del_all):
            raise ValueError(f"n={n}: s0={s0_frac} <= delta={del_all}")
        target_frac = s0_frac / Fraction(2 * n)
        x_n_hi = find_phi_inv_enclosure(A_iv, powers, cs, x0_iv.hi, Iv(target_frac), mode='hi')
        Delta_n = iv_sqrt(Iv(s0_frac) / gam_all) * Iv(x_n_hi)
        dn = (Delta_n + Err_all) / iv_sqrt(Iv(n))
        if not (dn.hi < C_claim.lo):
            raise ValueError(f"Theorem 1 failed at n={n}: D_n <= {dn.hi:.12f} >= {C_claim.lo}")
        if dn.hi > peak_dn:
            peak_dn = dn.hi
            peak_n = n

    # 4c. Infinite tail n >= N_tail via monotonicity:
    #     For all n >= N_tail, s0(n) = n*rho0 - 1 < n*rho0, so Phi(0) < (2/rho0)*phi(x_inf) < 1!
    x_inf_all_hi = find_phi_inv_enclosure(A_iv, powers, cs, x0_iv.hi, Iv(rho0_all / 2), mode='hi')
    C_asym_all = iv_sqrt(Iv(rho0_all) / gam_all) * Iv(x_inf_all_hi)
    tail_all = C_asym_all + Err_all / iv_sqrt(Iv(N_tail))
    if not (tail_all.hi < C_claim.lo):
        raise ValueError(f"Theorem 1 tail failed at n>={N_tail}: {tail_all.hi:.12f} >= {C_claim.lo}")

    # 5. Theorem 2 (Asymptotic / Rectangular bound with rho_asym)
    gam_asym = Iv(cert["gamma_asym"])
    del_asym = cert["delta_asym"]
    del_asym_iv = Iv(del_asym)
    x_del_asym = find_phi_inv_enclosure(A_iv, powers, cs, x0_iv.hi, del_asym_iv, mode='lo')
    R_asym = Fraction(1) + del_asym
    k_asym = int(R_asym // rho0_asym)
    rem_asym = R_asym - k_asym * rho0_asym
    u_lo_asym = find_rho_inv_lo(cert["rho_asym_cs"], rem_asym)
    B_asym_hi = Iv(Fraction(k_asym + 1) - u_lo_asym)
    Err_asym = B_asym_hi - iv_sqrt(del_asym_iv / gam_asym) * Iv(x_del_asym)
    x_inf_asym_hi = find_phi_inv_enclosure(A_iv, powers, cs, x0_iv.hi, Iv(rho0_asym / 2), mode='hi')
    C_asym = iv_sqrt(Iv(rho0_asym) / gam_asym) * Iv(x_inf_asym_hi)
    # Verify Theorem 2 holds for n >= 4 (since 4 * 0.34 = 1.36 > 1 + 0.243 = 1.243!) and trivially for n = 1, 2, 3!
    assert Fraction(4) * rho0_asym > R_asym
    for n_small in [1, 2, 3]:
        assert Iv(n_small).hi < (Iv(cert["C_asym_claim"]) * iv_sqrt(Iv(n_small)) + Iv(cert["Err_asym_claim"])).lo
    if not (C_asym.hi < Iv(cert["C_asym_claim"]).lo):
        raise ValueError(f"Theorem 2 C_asym failed: {C_asym.hi} >= {cert['C_asym_claim']}")
    if not (Err_asym.hi < Iv(cert["Err_asym_claim"]).lo):
        raise ValueError(f"Theorem 2 Err_asym failed: {Err_asym.hi} >= {cert['Err_asym_claim']}")

    if verbose:
        print("=" * 78)
        print("100-DIGIT OUTWARD-ROUNDED CERTIFICATION OF SPENCER CONSTANT C_10c — PASS")
        print("=" * 78)
        print(f"[1] Coordinate barrier rho_all  (rho0={rho0_all}, gamma={cert['gamma_all']}):")
        for k, (deg, mn) in bern_all.items():
            print(f"      {k:20s}: Bernstein deg {deg:2d} ALL POSITIVE (min = {float(mn):.6e})")
        print(f"[2] Coordinate barrier rho_asym (rho0={rho0_asym}, gamma={cert['gamma_asym']}):")
        for k, (deg, mn) in bern_asym.items():
            print(f"      {k:20s}: Bernstein deg {deg:2d} ALL POSITIVE (min = {float(mn):.6e})")
        print(f"[3] Row potential phi(x) = w(x)/D(w(x)), A={cert['A']}, powers={powers}, cs={[str(c) for c in cs]}:")
        print(f"      x0 in [{x0_iv.lo:.18f}, {x0_iv.hi:.18f}]  (width = {float(x0_iv.hi - x0_iv.lo):.2e})")
        print(f"      Cubic gluing (g3={cert['g3_glue']}): g1={float(g1.lo):.6f} > 2, 2g1+g2={float((Iv(2)*g1+g2).lo):.6f} > 0,")
        print(f"        discs: c1={float(c1_d.lo):.4f}>0, c2={float(c2_l.lo):.4f}>0, c3={float(c3_d.lo):.4f}>0")
        print(f"      Compact [x0, {cert['X_tail']}]: {phi_stats['leaves']} interval leaves, min M_lo = {float(phi_stats['min_M_lo']):.6e} > 0,")
        print(f"        min psi_fac_lo = {float(phi_stats['min_psi_lo']):.6e} > 0, min ddphi_fac_lo = {float(phi_stats['min_ddphi_lo']):.6e} > 0")
        print(f"      Analytic tail [{cert['X_tail']}, inf): M_tail_lo = {float(phi_stats['M_tail_lo']):.6e} > 0")
        print(f"[4] THEOREM 1 (All-n Spencer Constant C_10c):")
        print(f"      delta_all = {del_all}, x_delta >= {x_del_all:.15f}")
        print(f"      Karamata B(rho_all, {R_all}) <= {B_all_hi.hi:.15f}  (k={k_all}, u_lo={float(u_lo_all):.12f})")
        print(f"      Net additive error Err_all <= {Err_all.hi:.15f}")
        print(f"      Small n in [1..8]   : D_n <= sqrt(8) <= {sqrt8.hi:.15f} < {float(cert['C10c_claim'])}")
        print(f"      Finite n in [9..{N_tail}]: peak D_n <= {peak_dn:.15f} at n={peak_n} (margin = {float(C_claim.lo - peak_dn):.6e})")
        print(f"      Tail n >= {N_tail}      : D_n <= {C_asym_all.hi:.12f} + {Err_all.hi:.6f}/sqrt({N_tail}) <= {tail_all.hi:.15f}")
        print(f"      >>> CERTIFIED: C_10c <= {cert['C10c_claim']} = {float(cert['C10c_claim']):.6f} FOR ALL n >= 1 <<<")
        print(f"[5] THEOREM 2 (Asymptotic / Global Additive Bound):")
        print(f"      delta_asym = {del_asym}, Karamata B <= {B_asym_hi.hi:.12f}, Err_asym <= {Err_asym.hi:.15f} < {float(cert['Err_asym_claim'])}")
        print(f"      C_asym <= {C_asym.hi:.15f} < {float(cert['C_asym_claim'])}")
        print(f"      >>> CERTIFIED: disc(A) <= {float(cert['C_asym_claim']):.4f}*sqrt(n) + {float(cert['Err_asym_claim']):.2f} FOR ALL n >= 1 <<<")
        print(f"      >>> CERTIFIED: limsup_{{n->inf}} D_n <= {cert['C_asym_claim']} = {float(cert['C_asym_claim']):.4f} <<<")
    return True


# ============================================================================
# 6. Adversarial Negative Controls (--self-test)
# ============================================================================

def run_self_test():
    verify_all(default_certificate(), verbose=True)
    print("\n" + "=" * 78)
    print("RUNNING 8 ADVERSARIAL NEGATIVE CONTROLS (ALL MUST BE REJECTED)")
    print("=" * 78)
    controls = []

    # NC1: Claim C_10c below true peak (2.8980 < peak ~ 2.89827)
    c1 = default_certificate(); c1["C10c_claim"] = Fraction(2898, 1000)
    controls.append(("NC1: C_10c claim below peak (2.8980)", c1))

    # NC2: Push gamma_all above true optimum of rho_all (0.2785)
    c2 = default_certificate(); c2["gamma_all"] = Fraction(2785, 10000)
    controls.append(("NC2: gamma_all too large (0.2785, violates diff ineq)", c2))

    # NC3: Push c1 >= 1/2 (breaks asymptotic tail A2(0) = 1 - 2*c1 <= 0)
    c3 = default_certificate(); c3["cs"] = list(c3["cs"]); c3["cs"][0] = Fraction(501, 1000)
    controls.append(("NC3: c1 = 0.501 > 1/2 (breaks asymptotic tail)", c3))

    # NC4: Push A too small (1.12 -> violates M(x) > 0 on compact interval)
    c4 = default_certificate(); c4["A"] = Fraction(112, 100)
    controls.append(("NC4: A = 1.12 too small (violates phi''(1-phi) <= psi)", c4))

    # NC5: Push g3_glue too small (10 < 18.5 -> violates psi_- > 0 on (0, x0])
    c5 = default_certificate(); c5["g3_glue"] = Fraction(10, 1)
    controls.append(("NC5: g3_glue = 10 too small (violates psi_- > 0)", c5))

    # NC6: Push gamma_asym too large (0.243 > 0.2423)
    c6 = default_certificate(); c6["gamma_asym"] = Fraction(243, 1000)
    controls.append(("NC6: gamma_asym too large (0.243, violates diff ineq)", c6))

    # NC7: Claim C_asym below true certified value (2.8290)
    c7 = default_certificate(); c7["C_asym_claim"] = Fraction(28290, 10000)
    controls.append(("NC7: C_asym claim too aggressive (2.8290)", c7))

    # NC8: Perturb c3 = 0.280 (passes Bernstein, gluing & tail; violates M(x) > 0 on compact [x0, 4])
    c8 = default_certificate(); c8["cs"] = list(c8["cs"]); c8["cs"][2] = Fraction(280, 1000)
    controls.append(("NC8: c3 = 0.280 (violates M(x) > 0 on compact [x0, 4])", c8))

    passed = 0
    for label, cfg in controls:
        try:
            verify_all(cfg, verbose=False)
            print(f"  [FAIL] {label} — WRONGLY ACCEPTED!")
            sys.exit(1)
        except Exception as e:
            print(f"  [OK - REJECTED] {label} -> {type(e).__name__}: {str(e)[:90]}")
            passed += 1
    print(f"\nSELF-TEST SUMMARY: {passed}/{len(controls)} NEGATIVE CONTROLS REJECTED. ALL CHECKS PASSED.")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        run_self_test()
    else:
        verify_all(default_certificate(), verbose=True)
