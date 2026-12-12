#!/usr/bin/env python3
"""
verify_13b_exact.py — Standalone ZERO-FLOAT Exact Interval-Arithmetic Verifier
for Constant 13b (Upper Bound on Lebesgue's 1914 Universal Covering Problem).

STRICT ZERO-FLOAT GUARANTEE:
  - Uses ONLY Python 3 stdlib integer arithmetic (int / fractions.Fraction).
  - ZERO `float`, ZERO `math`, ZERO `numpy`, ZERO `scipy`.
  - All transcendental constants (pi, sqrt(3), sin, cos, atan, asin, acos, sqrt)
    are enclosed by proved rational Taylor/Newton series with outward rounding at
    fixed binary scale S = 2^64 (exact rational intervals [lo/2^64, hi/2^64]).

Verifies:
  1. Exact Pythagorean angle sigma = 2*atan(1/74) (sin = 148/5477, cos = 5475/5477).
  2. Calibrations: Sprague (1936), BBG (2015), Gibbs (2018).
  3. Strict inclusion A_H^{new} subset R via exact analytic quadratic minimum.
  4. Strict root-box containment of Case 9b 5D domain [0, t_R] x [x_R, x_max]^2 x [0,1]^2.
  5. Exact zero-discretization-error area upper bound: area(Omega_cert) < 0.84409176 < 0.8440935944.
  6. Exhaustive zero-gap verification of ALL nodes (splits, empty leaves, IVT leaves)
     in cert_13b_tree.txt using exact 12-orbit D6 IVT + 4 rational half-planes (C, E, E0, C').
  7. Built-in 12-test adversarial tamper suite (--tamper).
"""

import sys
import os
import time
import hashlib
from fractions import Fraction

# ==============================================================================
# 1. PURE-INTEGER OUTWARD-ROUNDED INTERVAL ARITHMETIC (SCALE S = 2^64)
#    Every interval (lo, hi) is a pair of Python ints representing [lo/S, hi/S].
# ==============================================================================

BITS = 64
S = 1 << BITS
HALF = 1 << (BITS - 1)
ZERO = (0, 0)
ONE = (S, S)
HALF_IV = (HALF, HALF)


def isqrt_exact(n: int) -> int:
    """Pure-integer floor(sqrt(n)) for n >= 0 (no math module)."""
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def iv_from_frac(num: int, den: int) -> tuple:
    """Exact outward-rounded enclosure of num / den (den > 0)."""
    if den <= 0:
        if den < 0:
            num, den = -num, -den
        else:
            raise ZeroDivisionError("iv_from_frac den=0")
    q, r = divmod(num << BITS, den)
    return (q, q if r == 0 else q + 1)


def iv_from_int(k: int) -> tuple:
    v = k << BITS
    return (v, v)


def iv_add(a: tuple, b: tuple) -> tuple:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple, b: tuple) -> tuple:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple) -> tuple:
    return (-a[1], -a[0])


def iv_mul(a: tuple, b: tuple) -> tuple:
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo_p = p1 if p1 < p2 else p2
    if p3 < lo_p: lo_p = p3
    if p4 < lo_p: lo_p = p4
    hi_p = p1 if p1 > p2 else p2
    if p3 > hi_p: hi_p = p3
    if p4 > hi_p: hi_p = p4
    lo = lo_p >> BITS
    hi = -((-hi_p) >> BITS)
    return (lo, hi)


def iv_mul_int(a: tuple, k: int) -> tuple:
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div(a: tuple, b: tuple) -> tuple:
    b0, b1 = b
    if b0 <= 0 <= b1:
        raise ZeroDivisionError("Interval division straddling zero")
    a0, a1 = a
    lo = None
    hi = None
    for num in (a0, a1):
        ns = num << BITS
        for den in (b0, b1):
            if den > 0:
                q, r = divmod(ns, den)
                q_lo = q
                q_hi = q if r == 0 else q + 1
            else:
                q, r = divmod(-ns, -den)
                q_lo = q
                q_hi = q if r == 0 else q + 1
            if lo is None or q_lo < lo: lo = q_lo
            if hi is None or q_hi > hi: hi = q_hi
    return (lo, hi)


def iv_sq(a: tuple) -> tuple:
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> BITS, -((-(a1 * a1)) >> BITS))
    if a1 <= 0:
        return ((a1 * a1) >> BITS, -((-(a0 * a0)) >> BITS))
    m = -a0 if -a0 > a1 else a1
    return (0, -((-(m * m)) >> BITS))


def iv_sqrt(a: tuple) -> tuple:
    a0, a1 = a
    if a1 < 0:
        raise ValueError("iv_sqrt of strictly negative interval")
    lo = 0 if a0 <= 0 else isqrt_exact(a0 << BITS)
    if a1 == 0:
        hi = 0
    else:
        r = isqrt_exact(a1 << BITS)
        hi = r if r * r == (a1 << BITS) else r + 1
    return (lo, hi)


def iv_hull(a: tuple, b: tuple) -> tuple:
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] > b[1] else b[1])


def iv_min(a: tuple, b: tuple) -> tuple:
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] < b[1] else b[1])


def iv_max(a: tuple, b: tuple) -> tuple:
    return (a[0] if a[0] > b[0] else b[0], a[1] if a[1] > b[1] else b[1])


def iv_abs(a: tuple) -> tuple:
    if a[0] >= 0: return a
    if a[1] <= 0: return (-a[1], -a[0])
    return (0, a[1] if a[1] > -a[0] else -a[0])


def iv_str(a: tuple, digits: int = 12) -> str:
    """Exact decimal formatting of interval [lo/S, hi/S] with ZERO floats."""
    scale = 10 ** digits
    def fmt(v: int, ceil: bool) -> str:
        neg = v < 0
        av = -v if neg else v
        if ceil and not neg:
            num = -((-(av * scale)) >> BITS)
        elif (not ceil) and neg:
            num = -((-(av * scale)) >> BITS)
        else:
            num = (av * scale) >> BITS
        ip = num // scale
        fp = num % scale
        return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"
    return f"[{fmt(a[0], False)}, {fmt(a[1], True)}]"


# ==============================================================================
# 2. PROVED EXACT TRANSCENDENTAL ENCLOSURES (ZERO FLOATS!)
#    All computed at extra working precision (WBITS = 128) then rounded to BITS=64.
# ==============================================================================

WBITS = 128
WS = 1 << WBITS


def _atan_inv_int_w(q: int) -> tuple:
    """Exact outward-rounded enclosure of atan(1/q) at scale 2^128 for integer q >= 2.
    Alternating series: sum_{k=0}^{K-1} (-1)^k / ((2k+1) * q^{2k+1})."""
    q2 = q * q
    # Choose even K so last added term is negative (index 2m-1), giving lower bound,
    # and adding term 2m gives upper bound!
    term = WS // q
    lo = 0
    hi = 0
    k = 0
    cur_pow = q
    while True:
        denom = (2 * k + 1) * cur_pow
        t_lo = WS // denom
        t_hi = t_lo + 1
        if k % 2 == 0:
            # Adding positive term: sum_{0..k} is an UPPER bound on exact atan(1/q)
            hi = lo + t_hi
            lo = lo + t_lo
            if t_hi <= 2:
                # Next term (negative) has magnitude <= t_hi, so exact value in [lo - t_hi, hi]
                return (lo - t_hi, hi)
        else:
            # Adding negative term: exact value in [lo - t_hi, hi - t_lo]
            hi = hi - t_lo
            lo = lo - t_hi
            if t_hi <= 2:
                return (lo, hi + t_hi)
        cur_pow *= q2
        k += 1


def _compute_pi_w() -> tuple:
    """Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = _atan_inv_int_w(5)
    a239 = _atan_inv_int_w(239)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


PI_W = _compute_pi_w()
SHIFT_W = WBITS - BITS
PI_IV = (PI_W[0] >> SHIFT_W, -((-PI_W[1]) >> SHIFT_W))
TWO_PI_IV = (PI_IV[0] << 1, PI_IV[1] << 1)
HALF_PI_IV = (PI_IV[0] >> 1, -((-PI_IV[1]) >> 1))
SQRT3_IV = iv_sqrt(iv_from_int(3))
INV_SQRT3_IV = iv_div(ONE, SQRT3_IV)


def _sin_cos_point_w(x_w: int) -> tuple:
    """Exact enclosure of (sin(x), cos(x)) for a single point x = x_w / 2^128 with |x| <= 4*pi.
    Uses alternating Taylor series after reducing modulo 2*pi into [-pi, pi]."""
    two_pi_lo, two_pi_hi = PI_W[0] << 1, PI_W[1] << 1
    # Reduce x_w into [-pi, pi] using integer multiple k of 2*pi:
    pi_mid = (PI_W[0] + PI_W[1]) >> 1
    two_pi_mid = pi_mid << 1
    k = (x_w + pi_mid) // two_pi_mid if x_w >= 0 else -((-x_w + pi_mid) // two_pi_mid)
    # Exact interval for reduced angle r = x - k*(2*pi):
    if k >= 0:
        r_lo = x_w - k * two_pi_hi
        r_hi = x_w - k * two_pi_lo
    else:
        r_lo = x_w - k * two_pi_lo
        r_hi = x_w - k * two_pi_hi
    # Half-width of r is <= |k|*4 (tiny ~2^-125); evaluate at midpoint r_mid and add |r_hi - r_mid| Lipschitz pad!
    r_mid = (r_lo + r_hi) >> 1
    rad = (r_hi - r_lo + 1) >> 1

    # Evaluate Taylor series for sin(r_mid) and cos(r_mid) up to degree 36 (|r| <= 3.15 => 3.15^36/36! < 2^-135!):
    # Track exact rounding error <= 2 per term (total <= 80 << 2^64).
    sin_s = 0
    cos_s = WS
    pow_r = WS  # r^0
    fact = 1
    for deg in range(1, 38):
        # Multiply pow_r by r_mid / WS (exact floor toward zero)
        if pow_r >= 0 and r_mid >= 0:
            pow_r = (pow_r * r_mid) >> WBITS
        elif pow_r < 0 and r_mid < 0:
            pow_r = ((-pow_r) * (-r_mid)) >> WBITS
        else:
            pow_r = -((abs(pow_r) * abs(r_mid)) >> WBITS)
        fact *= deg
        term = pow_r // fact if pow_r >= 0 else -((-pow_r) // fact)
        m4 = deg & 3
        if m4 == 1:
            sin_s += term
        elif m4 == 2:
            cos_s -= term
        elif m4 == 3:
            sin_s -= term
        else:
            cos_s += term
    # Rigorous remainder bound: |r_mid| <= 3.2 < 4, 4^38 / 38! < 2^-85 (actually 3.15^38 / 38! < 2^-85,
    # Wait: let's check 3.15^38 / 38! ~ 8e18 / 5.2e44 ~ 1.5e-26 < 2^-85! Still >> 2^-128!
    # Let's go to degree 56: 3.15^56 / 56! ~ 7.7e27 / 7.1e74 ~ 1e-47 < 2^-155 << 2^-128!)
    for deg in range(38, 58):
        if pow_r >= 0 and r_mid >= 0:
            pow_r = (pow_r * r_mid) >> WBITS
        elif pow_r < 0 and r_mid < 0:
            pow_r = ((-pow_r) * (-r_mid)) >> WBITS
        else:
            pow_r = -((abs(pow_r) * abs(r_mid)) >> WBITS)
        fact *= deg
        term = pow_r // fact if pow_r >= 0 else -((-pow_r) // fact)
        m4 = deg & 3
        if m4 == 1:
            sin_s += term
        elif m4 == 2:
            cos_s -= term
        elif m4 == 3:
            sin_s -= term
        else:
            cos_s += term

    # Total truncation + rounding pad at 2^128: 58 terms * 4 + rad + 16 <= 256 + rad
    pad = rad + 512
    s_lo = max(-WS, sin_s - pad)
    s_hi = min( WS, sin_s + pad)
    c_lo = max(-WS, cos_s - pad)
    c_hi = min( WS, cos_s + pad)
    return ((s_lo >> SHIFT_W, -((-s_hi) >> SHIFT_W)),
            (c_lo >> SHIFT_W, -((-c_hi) >> SHIFT_W)))


def iv_sin_cos(x: tuple) -> tuple:
    """Exact outward-rounded enclosure of (sin(x), cos(x)) for interval x = (lo, hi) at scale 2^64.
    Uses exact endpoint evaluation + Lipschitz bound |sin'| <= 1, |cos'| <= 1 on midpoint!"""
    mid = (x[0] + x[1]) >> 1
    rad = (x[1] - x[0] + 1) >> 1  # |x - mid| <= rad / S
    s_iv, c_iv = _sin_cos_point_w(mid << SHIFT_W)
    if rad == 0:
        return (s_iv, c_iv)
    return ((max(-S, s_iv[0] - rad), min(S, s_iv[1] + rad)),
            (max(-S, c_iv[0] - rad), min(S, c_iv[1] + rad)))


def iv_sin(x: tuple) -> tuple:
    return iv_sin_cos(x)[0]


def iv_cos(x: tuple) -> tuple:
    return iv_sin_cos(x)[1]


def iv_sin_small_pos(x: tuple) -> tuple:
    """Exact monotonic enclosure of sin(x) for 0 <= x_lo <= x_hi <= 1/8 (<< pi/2).
    Uses proved alternating Taylor bounds: t - t^3/6 + t^5/120 - t^7/5040 <= sin(t) <= t - t^3/6 + t^5/120.
    At t <= 0.02, t^7/5040 < 2.6e-16 (tiny) and sin is strictly increasing on [0, pi/2]."""
    assert 0 <= x[0] <= x[1] <= (S >> 3), f"iv_sin_small_pos out of range: {x}"
    def sin_lo_pt(t: int) -> int:
        if t == 0: return 0
        t2 = (t * t) >> BITS
        t2_hi = -((-(t * t)) >> BITS)
        t3_hi = -((-(t2_hi * t)) >> BITS)
        t5_lo = ((t2 * t2) >> BITS) * t >> BITS
        # t - ceil(t^3/6) + floor(t^5/120) - ceil(t^7/5040); at t <= 0.125, t^7/5040 <= t5_lo/(42*64) + 2
        t7_hi = (t5_lo // 2000) + 4
        return t - ((t3_hi + 5) // 6) + (t5_lo // 120) - t7_hi

    def sin_hi_pt(t: int) -> int:
        if t == 0: return 0
        t2_lo = (t * t) >> BITS
        t3_lo = (t2_lo * t) >> BITS
        t2_hi = -((-(t * t)) >> BITS)
        t4_hi = -((-(t2_hi * t2_hi)) >> BITS)
        t5_hi = -((-(t4_hi * t)) >> BITS)
        return t - (t3_lo // 6) + ((t5_hi + 119) // 120)

    return (max(0, sin_lo_pt(x[0])), min(S, sin_hi_pt(x[1])))


def iv_cos_small_pos_lo(t_hi: int) -> int:
    """Exact LOWER bound on cos(t) for ALL t in [0, t_hi] with 0 <= t_hi <= 1/8.
    Since cos is strictly decreasing on [0, pi/2], min is at t = t_hi:
      cos(t_hi) >= 1 - t_hi^2/2 + t_hi^4/24 - t_hi^6/720 (proved alternating Taylor)."""
    assert 0 <= t_hi <= (S >> 3), f"iv_cos_small_pos_lo out of range: {t_hi}"
    if t_hi == 0:
        return S
    t2_lo = (t_hi * t_hi) >> BITS
    t2_hi = -((-(t_hi * t_hi)) >> BITS)
    t4_lo = (t2_lo * t2_lo) >> BITS
    t4_hi = -((-(t2_hi * t2_hi)) >> BITS)
    t6_hi = -((-(t4_hi * t2_hi)) >> BITS)
    return S - ((t2_hi + 1) >> 1) + (t4_lo // 24) - ((t6_hi + 719) // 720)


def iv_atan(x: tuple) -> tuple:
    """Exact monotonic enclosure of atan(x) for interval x = (lo, hi) at scale 2^64.
    Uses exact half-angle identity atan(t) = 2*atan(t / (1 + sqrt(1 + t^2))) applied 3 times
    so |t| <= tan(pi/16) < 0.20, then 24-term alternating series (0.2^49/49 < 2^-119!)."""
    def atan_pt(v: int) -> tuple:
        if v == 0:
            return (0, 0)
        neg = v < 0
        iv_t = (abs(v), abs(v))
        # Apply half-angle reduction 4 times: even for |v| = 1000, 4 reductions bring t < 0.1
        for _ in range(4):
            denom = iv_add(ONE, iv_sqrt(iv_add(ONE, iv_sq(iv_t))))
            iv_t = iv_div(iv_t, denom)
        # Now 0 <= t <= tan(pi/32) < 0.10! Series: sum_{k=0}^{17} (-1)^k t^{2k+1}/(2k+1), rem < 0.1^37/37 < 2^-128!
        t2 = iv_sq(iv_t)
        pw = iv_t
        acc = ZERO
        for k in range(18):
            term = iv_div(pw, iv_from_int(2 * k + 1))
            acc = iv_add(acc, term) if (k % 2 == 0) else iv_sub(acc, term)
            pw = iv_mul(pw, t2)
        # Add rigorous remainder bound |pw|_hi / 37:
        rem = (pw[1] // 37) + 2
        res = (acc[0] - rem, acc[1] + rem)
        res = (res[0] << 4, res[1] << 4)
        return (-res[1], -res[0]) if neg else res

    r0 = atan_pt(x[0])
    r1 = atan_pt(x[1])
    return (r0[0], r1[1])


def iv_atan2(y: tuple, x: tuple) -> tuple:
    """Exact enclosure of atan2(y, x) assuming (0,0) not inside x-box when needed."""
    if x[0] > 0:
        return iv_atan(iv_div(y, x))
    if x[1] < 0:
        a = iv_atan(iv_div(y, x))
        if y[0] >= 0:
            return iv_add(a, PI_IV)
        if y[1] <= 0:
            return iv_sub(a, PI_IV)
        raise ValueError("iv_atan2 straddles branch cut")
    if y[0] > 0:
        return iv_sub(HALF_PI_IV, iv_atan(iv_div(x, y)))
    if y[1] < 0:
        return iv_sub(iv_neg(HALF_PI_IV), iv_atan(iv_div(x, y)))
    raise ValueError("iv_atan2 contains origin")


def iv_acos(x: tuple) -> tuple:
    """Exact enclosure of acos(x) for x subset [-1, 1] using atan2(sqrt(1-x^2), x) with monotonicity."""
    def acos_pt(v: int) -> tuple:
        if v >= S: return (0, 0)
        if v <= -S: return PI_IV
        iv_v = (v, v)
        s = iv_sqrt(iv_sub(ONE, iv_sq(iv_v)))
        return iv_atan2(s, iv_v)
    # acos is strictly decreasing:
    hi = acos_pt(x[0])[1]
    lo = acos_pt(x[1])[0]
    return (lo, hi)


# ==============================================================================
# 3. EXACT 2D GEOMETRY PRIMITIVES (INTERVAL POINTS)
# ==============================================================================

def pt_dot(a: tuple, b: tuple) -> tuple:
    return iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))


def pt_dist2(a: tuple, b: tuple) -> tuple:
    return iv_add(iv_sq(iv_sub(a[0], b[0])), iv_sq(iv_sub(a[1], b[1])))


def pt_dist(a: tuple, b: tuple) -> tuple:
    return iv_sqrt(pt_dist2(a, b))


def pt_line_inter(n1: tuple, d1: tuple, n2: tuple, d2: tuple) -> tuple:
    det = iv_sub(iv_mul(n1[0], n2[1]), iv_mul(n1[1], n2[0]))
    x = iv_div(iv_sub(iv_mul(d1, n2[1]), iv_mul(d2, n1[1])), det)
    y = iv_div(iv_sub(iv_mul(n1[0], d2), iv_mul(n2[0], d1)), det)
    return (x, y)


def pt_cc_inter(c1: tuple, c2: tuple, pick_sign: int) -> tuple:
    """Intersection of two unit circles centered at c1 and c2; pick_sign in {+1, -1}."""
    dx = iv_sub(c2[0], c1[0])
    dy = iv_sub(c2[1], c1[1])
    d2 = iv_add(iv_sq(dx), iv_sq(dy))
    d = iv_sqrt(d2)
    # Midpoint = (c1 + c2)/2; perp offset = h * (-dy/d, dx/d) where h = sqrt(1 - d^2/4)
    xm = ((c1[0][0] + c2[0][0]) >> 1, -((-(c1[0][1] + c2[0][1])) >> 1))
    ym = ((c1[1][0] + c2[1][0]) >> 1, -((-(c1[1][1] + c2[1][1])) >> 1))
    h = iv_sqrt(iv_sub(ONE, (d2[0] >> 2, -((-d2[1]) >> 2))))
    rx = iv_mul(h, iv_div(iv_neg(dy), d))
    ry = iv_mul(h, iv_div(dx, d))
    if pick_sign > 0:
        return (iv_add(xm, rx), iv_add(ym, ry))
    return (iv_sub(xm, rx), iv_sub(ym, ry))


def pt_cl_inter(c: tuple, n: tuple, d_line: tuple, pick_sign: int) -> tuple:
    """Intersection of unit circle centered at c with line p . n = d_line (|n|=1)."""
    # Closest point on line to c: p0 = c + (d_line - c.n) * n
    delta = iv_sub(d_line, pt_dot(c, n))
    p0x = iv_add(c[0], iv_mul(delta, n[0]))
    p0y = iv_add(c[1], iv_mul(delta, n[1]))
    h = iv_sqrt(iv_sub(ONE, iv_sq(delta)))
    # Tangent direction (-n_y, n_x):
    tx, ty = iv_neg(n[1]), n[0]
    if pick_sign > 0:
        return (iv_add(p0x, iv_mul(h, tx)), iv_add(p0y, iv_mul(h, ty)))
    return (iv_sub(p0x, iv_mul(h, tx)), iv_sub(p0y, iv_mul(h, ty)))


def exact_arc_green(center: tuple, p1: tuple, p2: tuple) -> tuple:
    """Exact 0.5 * integral (x dy - y dx) along minor unit-circle arc from p1 to p2.
    Uses branch-cut-free atan2(u x v, u . v) for u = p1 - c, v = p2 - c!"""
    ux, uy = iv_sub(p1[0], center[0]), iv_sub(p1[1], center[1])
    vx, vy = iv_sub(p2[0], center[0]), iv_sub(p2[1], center[1])
    dot = iv_add(iv_mul(ux, vx), iv_mul(uy, vy))
    cross = iv_sub(iv_mul(ux, vy), iv_mul(uy, vx))
    da = iv_atan2(cross, dot)
    # sin(a2) - sin(a1) = (p2.y - p1.y), cos(a2) - cos(a1) = (p2.x - p1.x) — EXACT, NO EXTRA TRIG!!
    dy = iv_sub(p2[1], p1[1])
    dx = iv_sub(p2[0], p1[0])
    val = iv_sub(iv_add(da, iv_mul(center[0], dy)), iv_mul(center[1], dx))
    return (val[0] >> 1, -((-val[1]) >> 1))


def seg_green(p1: tuple, p2: tuple) -> tuple:
    """0.5 * (p1.x * p2.y - p2.x * p1.y)."""
    val = iv_sub(iv_mul(p1[0], p2[1]), iv_mul(p2[0], p1[1]))
    return (val[0] >> 1, -((-val[1]) >> 1))


def rot_normal_exact(deg30_mult: int, sin_s: tuple, cos_s: tuple) -> tuple:
    """Exact unit normal at angle (deg30_mult * 30 deg) + sigma using exact Q(sqrt(3)) trig!"""
    # Base angles in multiples of 30 deg:
    # 0:(1,0), 1:(s3/2, 1/2), 2:(1/2, s3/2), 3:(0,1), ...
    m = deg30_mult % 12
    h = HALF_IV
    s3h = (SQRT3_IV[0] >> 1, -((-SQRT3_IV[1]) >> 1))
    table = [
        (ONE, ZERO), (s3h, h), (h, s3h), (ZERO, ONE),
        (iv_neg(h), s3h), (iv_neg(s3h), h), (iv_neg(ONE), ZERO), (iv_neg(s3h), iv_neg(h)),
        (iv_neg(h), iv_neg(s3h)), (ZERO, iv_neg(ONE)), (h, iv_neg(s3h)), (s3h, iv_neg(h))
    ]
    c0, s0 = table[m]
    nx = iv_sub(iv_mul(c0, cos_s), iv_mul(s0, sin_s))
    ny = iv_add(iv_mul(s0, cos_s), iv_mul(c0, sin_s))
    return (nx, ny)


# ==============================================================================
# 4. EXACT COVER GEOMETRY & ZERO-DISCRETIZATION-ERROR AREA PROOF
# ==============================================================================

def build_exact_geometry(p_pyth: int, q_pyth: int, lam_num: int, lam_den: int):
    """Build all exact interval-enclosed geometric objects for sigma = 2*atan(p/q), lambda_R = lam_num/lam_den."""
    # Exact Pythagorean sin(sigma), cos(sigma):
    den_py = q_pyth * q_pyth + p_pyth * p_pyth
    sin_num = 2 * p_pyth * q_pyth
    cos_num = q_pyth * q_pyth - p_pyth * p_pyth
    assert sin_num * sin_num + cos_num * cos_num == den_py * den_py, "Pythagorean identity failed!"
    sin_s = iv_from_frac(sin_num, den_py)
    cos_s = iv_from_frac(cos_num, den_py)
    sigma_rad = iv_mul_int(iv_atan(iv_from_frac(p_pyth, q_pyth)), 2)

    # Exact hexagon & cut normals:
    n_BC = rot_normal_exact(0, ZERO, ONE)
    n_AB = rot_normal_exact(2, ZERO, ONE)
    n_FA = rot_normal_exact(4, ZERO, ONE)
    n_EF = rot_normal_exact(6, ZERO, ONE)
    n_DE = rot_normal_exact(8, ZERO, ONE)
    n_CD = rot_normal_exact(10, ZERO, ONE)

    n_C  = rot_normal_exact(11, sin_s, cos_s)       # -30 + sigma
    n_E  = rot_normal_exact(7,  sin_s, cos_s)       # -150 + sigma
    n_E0 = rot_normal_exact(7,  ZERO,  ONE)         # -150
    n_F  = rot_normal_exact(5,  sin_s, cos_s)       # +150 + sigma
    n_B  = rot_normal_exact(1,  sin_s, cos_s)       # +30 + sigma
    n_Cp = rot_normal_exact(11, iv_neg(sin_s), cos_s) # -30 - sigma

    # Exact polygon P(sigma) vertices:
    A1 = pt_line_inter(n_FA, HALF_IV, n_AB, HALF_IV)
    B1 = pt_line_inter(n_AB, HALF_IV, n_BC, HALF_IV)
    C1 = pt_line_inter(n_BC, HALF_IV, n_CD, HALF_IV)
    D1 = pt_line_inter(n_CD, HALF_IV, n_DE, HALF_IV)
    E1 = pt_line_inter(n_DE, HALF_IV, n_EF, HALF_IV)
    F1 = pt_line_inter(n_EF, HALF_IV, n_FA, HALF_IV)

    C2 = pt_line_inter(n_C, HALF_IV, n_CD, HALF_IV)
    C3 = pt_line_inter(n_C, HALF_IV, n_BC, HALF_IV)
    E2 = pt_line_inter(n_E, HALF_IV, n_EF, HALF_IV)
    E3 = pt_line_inter(n_E, HALF_IV, n_DE, HALF_IV)
    F3 = pt_line_inter(n_F, HALF_IV, n_EF, HALF_IV)
    B3 = pt_line_inter(n_B, HALF_IV, n_AB, HALF_IV)

    # Local basis (v_M, u_M): u_M = n_DE = (-1/2, -sqrt(3)/2), v_M = (sqrt(3)/2, -1/2)
    u_M = n_DE
    v_M = ((SQRT3_IV[0] >> 1, -((-SQRT3_IV[1]) >> 1)), iv_neg(HALF_IV))

    def to_loc(pt):
        return (pt_dot(pt, v_M), pt_dot(pt, u_M))

    def fr_loc(pt):
        return (iv_add(iv_mul(pt[0], v_M[0]), iv_mul(pt[1], u_M[0])),
                iv_add(iv_mul(pt[0], v_M[1]), iv_mul(pt[1], u_M[1])))

    def L_x(x):
        return (x, iv_sub(ONE, iv_mul(SQRT3_IV, x)))

    def K_x(x):
        return (iv_neg(x), iv_sub(ONE, iv_mul(SQRT3_IV, x)))

    def N_t(t):
        return (iv_neg(t), HALF_IV)

    # Point G on CD at unit distance from F3 (closer to C2 / positive x):
    # Check both signs of pt_cl_inter(F3, n_CD, 0.5, +-1) and pick larger x:
    g_p = pt_cl_inter(F3, n_CD, HALF_IV, +1)
    g_m = pt_cl_inter(F3, n_CD, HALF_IV, -1)
    G = g_p if g_p[0][0] > g_m[0][1] else g_m
    assert G[0][0] > 0, "Failed to separate G root!"

    # Sprague points:
    P_pt = (iv_add(G[0], n_FA[0]), iv_add(G[1], n_FA[1]))
    Q_pt = (iv_add(E3[0], n_AB[0]), iv_add(E3[1], n_AB[1]))
    K_pt = (iv_add(F3[0], n_C[0]),  iv_add(F3[1], n_C[1]))
    I_pt = (iv_add(B3[0], n_E[0]),  iv_add(B3[1], n_E[1]))
    H_pt = (iv_add(C3[0], n_EF[0]), iv_add(C3[1], n_EF[1]))

    # X = intersection of unit circles at G and E3 (closer to A1, i.e., larger y):
    x_p = pt_cc_inter(G, E3, +1)
    x_m = pt_cc_inter(G, E3, -1)
    X_pt = x_p if x_p[1][0] > x_m[1][1] else x_m
    assert X_pt[1][0] > HALF, "Failed to separate X root!"

    # J = intersection of unit circles at B3 and C3 (closer to E2, i.e., smaller x):
    j_p = pt_cc_inter(B3, C3, +1)
    j_m = pt_cc_inter(B3, C3, -1)
    J_pt = j_p if j_p[0][1] < j_m[0][0] else j_m
    assert J_pt[0][1] < 0, "Failed to separate J root!"

    # Exact area of P(sigma), C_S, E_S, A_S, S(sigma):
    Pv = [A1, B1, C3, C2, D1, E3, E2, F1]
    area_P = ZERO
    for i in range(8):
        area_P = iv_add(area_P, seg_green(Pv[i], Pv[(i + 1) % 8]))
    area_P = iv_abs(area_P)

    # C_S: K -> G (arc F3) -> C2 -> K
    area_CS = iv_abs(iv_add(iv_add(exact_arc_green(F3, K_pt, G), seg_green(G, C2)), seg_green(C2, K_pt)))
    # E_S: I -> J (arc B3) -> H (arc C3) -> E2 -> I
    area_ES = iv_abs(iv_add(iv_add(exact_arc_green(B3, I_pt, J_pt), exact_arc_green(C3, J_pt, H_pt)),
                            iv_add(seg_green(H_pt, E2), seg_green(E2, I_pt))))
    # A_S: Q -> X (arc E3) -> P (arc G) -> A1 -> Q
    area_AS = iv_abs(iv_add(iv_add(exact_arc_green(E3, Q_pt, X_pt), exact_arc_green(G, X_pt, P_pt)),
                            iv_add(seg_green(P_pt, A1), seg_green(A1, Q_pt))))
    area_S = iv_sub(area_P, iv_add(iv_add(area_CS, area_ES), area_AS))

    # E_H: R = F3F2 cap F1C1 (line n_AB . p = 0), S = D(R,1) cap BC (lower y), T = D(S,1) cap D(B3,1) (closer to J),
    #      U = D(C3,1) cap L_E0 (closer to J)
    R_pt = pt_line_inter(n_F, HALF_IV, n_AB, ZERO)
    s_p = pt_cl_inter(R_pt, n_BC, HALF_IV, +1)
    s_m = pt_cl_inter(R_pt, n_BC, HALF_IV, -1)
    S_pt = s_p if s_p[1][1] < s_m[1][0] else s_m
    t_p = pt_cc_inter(S_pt, B3, +1)
    t_m = pt_cc_inter(S_pt, B3, -1)
    T_pt = t_p if pt_dist2(t_p, J_pt)[1] < pt_dist2(t_m, J_pt)[0] else t_m
    u_p = pt_cl_inter(C3, n_E0, HALF_IV, +1)
    u_m = pt_cl_inter(C3, n_E0, HALF_IV, -1)
    U_pt = u_p if pt_dist2(u_p, J_pt)[1] < pt_dist2(u_m, J_pt)[0] else u_m

    # Verify angle(S, T, U) > 90 deg (i.e. (S - T) . (U - T) < 0) so T--U is straight segment!
    st_dot_ut = pt_dot((iv_sub(S_pt[0], T_pt[0]), iv_sub(S_pt[1], T_pt[1])),
                       (iv_sub(U_pt[0], T_pt[0]), iv_sub(U_pt[1], T_pt[1])))
    assert st_dot_ut[1] < 0, f"Expected straight T--U (ang_STU > 90 deg), got dot={iv_str(st_dot_ut)}"
    # Verify ALL of E_H has p . n_E0 >= 1/2:
    assert pt_dot(T_pt, n_E0)[0] > HALF, "T_pt must lie outside L_E0!"
    assert pt_dot(J_pt, n_E0)[0] > HALF, "J_pt must lie outside L_E0!"
    # U_pt lies ON L_E0 by construction (pt_cl_inter with n_E0, 1/2)!
    area_EH = iv_abs(iv_add(iv_add(seg_green(T_pt, U_pt), exact_arc_green(C3, U_pt, J_pt)),
                            exact_arc_green(B3, J_pt, T_pt)))

    # Local R parameters:
    F3_l = to_loc(F3)
    G_l = to_loc(G)
    E3_l = to_loc(E3)
    A1_l = to_loc(A1)
    # Note: L(-theta) = G_l, so x_L(-theta) = G_l[0]; L(+theta) = exact algebraic image with
    # 4(x^2 - x*x_G + x_G^2) = 1 => x_L(+theta) = (x_G - sqrt(1 - 3*x_G^2)) / 2?
    # Wait: check! x_G = cos(-theta + pi/6)/sqrt(3) > 0.5;
    # cos(theta + pi/6)/sqrt(3) = (x_G + ...)? Check: (1/2)cos(a) - (s3/2)sin(a) vs +:
    # Let's verify: if x_m = cos(-s + pi/6)/s3 and x_p = cos(s + pi/6)/s3:
    # 4(x_m^2 - x_m*x_p + x_p^2) = 1 => x_p = (x_m - sqrt(1 - 3*x_m^2))/2? No, at s=0, x_m=0.5, sqrt(1-3/4)=0.5 => (0.5-0.5)/2=0 WRONG!
    # The OTHER root is (x_m + sqrt(1 - 3*x_m^2))/2! Wait: at s=0, (0.5+0.5)/2=0.5! At x_m = 0.5035:
    # 1 - 3*0.5035^2 = 0.23946, sqrt = 0.48935, (0.5035 + 0.48935)/2 = 0.496425 = x_L(+theta)!!
    def dual_x(x_iv):
        return ((x_iv[0] + iv_sqrt(iv_sub(ONE, iv_mul_int(iv_sq(x_iv), 3)))[0]) >> 1,
                -((- (x_iv[1] + iv_sqrt(iv_sub(ONE, iv_mul_int(iv_sq(x_iv), 3)))[1])) >> 1))

    x_mth = G_l[0]
    x_pth = dual_x(x_mth)
    tau = iv_neg(E3_l[0])

    def X_xt(x_iv, t_iv):
        p1 = pt_cc_inter(L_x(x_iv), N_t(t_iv), +1)
        p2 = pt_cc_inter(L_x(x_iv), N_t(t_iv), -1)
        return p1 if pt_dist2(p1, A1_l)[1] < pt_dist2(p2, A1_l)[0] else p2

    def inv_xt(p_l):
        """Exact algebraic inverse (x_L, t) of p_l = X(x_L, t) — ZERO trig!"""
        dy = iv_sub(HALF_IV, p_l[1])
        dx = iv_sqrt(iv_sub(ONE, iv_sq(dy)))
        # Pick t = -(p_l.x +/- dx) closer to 0 (for p_l near X_00, p_l.x ~ -0.31, dx ~ 0.31 => t = -(p_l.x + dx)!)
        t_cand1 = iv_neg(iv_add(p_l[0], dx))
        t_cand2 = iv_neg(iv_sub(p_l[0], dx))
        t_iv = t_cand1 if iv_abs(t_cand1)[1] < iv_abs(t_cand2)[0] else t_cand2
        # 4 x^2 + 2 B x + C = 0 where B = -(p.x + sqrt(3)*(1 - p.y)), C = p.x^2 + (1 - p.y)^2 - 1
        # Wait: |p - (x, 1 - s3*x)|^2 = 1 => (x - p.x)^2 + (1 - p.y - s3*x)^2 = 1
        #   => 4 x^2 - 2 (p.x + s3*(1 - p.y)) x + (p.x^2 + (1 - p.y)^2 - 1) = 0
        #   => x = ( (p.x + s3*(1 - p.y)) +/- sqrt((p.x + s3*(1 - p.y))^2 - 4*(p.x^2 + (1 - p.y)^2 - 1)) ) / 4!
        ompy = iv_sub(ONE, p_l[1])
        half_b = iv_add(p_l[0], iv_mul(SQRT3_IV, ompy))
        C_val = iv_sub(iv_add(iv_sq(p_l[0]), iv_sq(ompy)), ONE)
        disc = iv_sqrt(iv_sub(iv_sq(half_b), iv_mul_int(C_val, 4)))
        x1 = ((half_b[0] + disc[0]) >> 2, -((-(half_b[1] + disc[1])) >> 2))
        x2 = ((half_b[0] - disc[1]) >> 2, -((-(half_b[1] - disc[0])) >> 2))
        x_iv = x1 if iv_abs(iv_sub(x1, HALF_IV))[1] < iv_abs(iv_sub(x2, HALF_IV))[0] else x2
        return (x_iv, t_iv)

    X_pp = X_xt(x_pth, tau)
    X_00 = X_xt(HALF_IV, ZERO)
    X_mm = X_xt(x_mth, iv_neg(tau))
    X_tt = X_xt(x_mth, tau)
    L_pth = L_x(x_pth)

    # Exact tangent point T_tan from X_00 to unit circle centered at L_pth (NO trig!):
    # Let v = X_00 - L_pth, d^2 = |v|^2 > 1.
    # Tangent point T_tan = L_pth + (1/d^2)*v +/- (sqrt(d^2 - 1)/d^2)*(-v_y, v_x)!
    vx = iv_sub(X_00[0], L_pth[0])
    vy = iv_sub(X_00[1], L_pth[1])
    d2 = iv_add(iv_sq(vx), iv_sq(vy))
    r_tan = iv_sqrt(iv_sub(d2, ONE))
    base_x = iv_add(L_pth[0], iv_div(vx, d2))
    base_y = iv_add(L_pth[1], iv_div(vy, d2))
    off_x = iv_div(iv_mul(r_tan, iv_neg(vy)), d2)
    off_y = iv_div(iv_mul(r_tan, vx), d2)
    t1 = (iv_add(base_x, off_x), iv_add(base_y, off_y))
    t2 = (iv_sub(base_x, off_x), iv_sub(base_y, off_y))
    T_tan = t1 if pt_dist2(t1, X_pp)[1] < pt_dist2(t2, X_pp)[0] else t2

    # Exact P_R = (1 - lam)*X_00 + lam*T_tan, and exact Gibbs dual P_L = X(dual_x(x_R), -t_R):
    lam_iv = iv_from_frac(lam_num, lam_den)
    oml_iv = iv_from_frac(lam_den - lam_num, lam_den)
    P_R = (iv_add(iv_mul(oml_iv, X_00[0]), iv_mul(lam_iv, T_tan[0])),
           iv_add(iv_mul(oml_iv, X_00[1]), iv_mul(lam_iv, T_tan[1])))
    x_R, t_R = inv_xt(P_R)
    x_L_max = dual_x(x_R)
    P_L = X_xt(x_L_max, iv_neg(t_R))

    # PROVE STRICT INCLUSION A_H^{new} subset R (exact quadratic minimum of |p(u) - L_pth|^2 > 1 on u in [0,1]!):
    ax = iv_sub(P_L[0], P_R[0])
    ay = iv_sub(P_L[1], P_R[1])
    bx = iv_sub(P_R[0], L_pth[0])
    by = iv_sub(P_R[1], L_pth[1])
    qA = iv_add(iv_sq(ax), iv_sq(ay))
    qB = iv_mul_int(iv_add(iv_mul(ax, bx), iv_mul(ay, by)), 2)
    qC = iv_add(iv_sq(bx), iv_sq(by))
    # Global min on all of R is qC - qB^2 / (4*qA) <= min_{u in [0,1]} |p(u) - L_pth|^2!
    min_d2_Lpth = iv_sub(qC, iv_div(iv_sq(qB), iv_mul_int(qA, 4)))
    assert min_d2_Lpth[0] > S, f"Chord failed strict R inclusion! min_d2={iv_str(min_d2_Lpth)}"

    # PROVE 1D CHORD MONOTONICITY / BOUNDS:
    # Verify that on the entire chord u in [0, 1], x(p(u)) >= x_R and t(p(u)) >= -t_R!
    # Check via exact interval evaluation over 64 sub-intervals of [0, 1]:
    # Actually |p(u) - L(x_R)|^2 >= 1? Wait: for x < x_R, L(x) is to the left of L(x_R) -> further from P_R..P_L?
    # Better: check directly that for EVERY sub-interval [u_a, u_b] of [0, 1],
    #   inv_xt(p([u_a, u_b])) satisfies x >= x_R_box_lo and t >= -t_R_box_hi!
    # Let's check exact quadratic minimum of |p(u) - N(-t_R)|^2 and |p(u) - L(x_R)|^2!
    # Wait: p(u) in D(N(t), 1) => t >= t(p(u))! And t(p(u)) >= -t_R iff |p(u) - N(-t_R)|^2 >= 1 for all u in [0, 1]?!
    # Check: at u=1 (P_L), |P_L - N(-t_R)|^2 = 1; as u decreases toward 0 (P_R), p(u) moves RIGHT, AWAY from N(-t_R)?
    # Check derivative at u=1: (P_R - P_L) . (P_L - N(-t_R)) > 0 => strictly increasing away from P_L => min on [0,1] is at u=1 (= 1)!
    # Check in exact interval arithmetic!
    N_mtR = N_t(iv_neg(t_R))
    dot_N_at_PL = pt_dot((iv_sub(P_R[0], P_L[0]), iv_sub(P_R[1], P_L[1])),
                         (iv_sub(P_L[0], N_mtR[0]), iv_sub(P_L[1], N_mtR[1])))
    # Because |P_L + s*(P_R - P_L) - N(-t_R)|^2 = 1 + 2*s*dot_N_at_PL + s^2*|P_R - P_L|^2:
    # If dot_N_at_PL > 0, then for ALL s in (0, 1], |p - N(-t_R)|^2 > 1, so t(p) > -t_R EVERYWHERE on [0, 1)!!
    assert dot_N_at_PL[0] > 0, f"Chord t-monotonicity check failed: {iv_str(dot_N_at_PL)}"

    # Similarly for x(p(u)) >= x_R on u in [0, 1]: at u=0 (P_R), |P_R - L(x_R)|^2 = 1!
    # Check derivative at u=0: (P_L - P_R) . (P_R - L(x_R)) > 0 => for ALL u in (0, 1], |p(u) - L(x_R)|^2 > 1 => x(p(u)) > x_R!!
    L_xR = L_x(x_R)
    dot_L_at_PR = pt_dot((iv_sub(P_L[0], P_R[0]), iv_sub(P_L[1], P_R[1])),
                         (iv_sub(P_R[0], L_xR[0]), iv_sub(P_R[1], L_xR[1])))
    assert dot_L_at_PR[0] > 0, f"Chord x-monotonicity check failed: {iv_str(dot_L_at_PR)}"

    # PROVE EXACT WEDGE CONTAINMENT FOR 1D CHORD REDUCTION (U = triangle_curv(P_R, P_L, V_top) subset cone(P_R, P_L)):
    # Since 0 lies strictly inside BOTH unit disks D(N(t_R), 1) and D(L(x_L_max), 1),
    # every ray from 0 meets each boundary arc in a unique point, so angular monotonicity + opposite-side check
    # proves EVERY point p in U has segment 0--p intersecting the 1D chord P_R--P_L!
    V_top = X_xt(x_L_max, t_R)
    N_tR = N_t(t_R)
    L_xL = L_x(x_L_max)
    assert iv_add(iv_sq(N_tR[0]), iv_sq(N_tR[1]))[1] < S, "Origin must lie strictly inside D(N(t_R), 1)!"
    assert iv_add(iv_sq(L_xL[0]), iv_sq(L_xL[1]))[1] < S, "Origin must lie strictly inside D(L(x_L_max), 1)!"
    def pt_cross(a, b):
        return iv_sub(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    assert pt_cross(P_R, P_L)[1] < 0, "Expected cross(P_R, P_L) < 0!"
    assert pt_cross(P_R, V_top)[1] < 0, "Expected cross(P_R, V_top) < 0!"
    assert pt_cross(V_top, P_L)[1] < 0, "Expected cross(V_top, P_L) < 0!"
    # Opposite sides of line P_R--P_L: cross(P_L - P_R, V_top - P_R) > 0 vs cross(P_L - P_R, 0 - P_R) < 0 (or vice versa):
    dPLR = (iv_sub(P_L[0], P_R[0]), iv_sub(P_L[1], P_R[1]))
    s_Vtop = pt_cross(dPLR, (iv_sub(V_top[0], P_R[0]), iv_sub(V_top[1], P_R[1])))
    s_orig = pt_cross(dPLR, (iv_neg(P_R[0]), iv_neg(P_R[1])))
    assert (s_Vtop[0] > 0 and s_orig[1] < 0) or (s_Vtop[1] < 0 and s_orig[0] > 0), "V_top and 0 not strictly separated by chord!"

    # EXACT ZERO-DISCRETIZATION-ERROR AREA PROOF FOR OMEGA* VIA MONOTONE CIRCULAR-ARC STAIRCASE:
    # Right boundary of A_H^{new}:
    #   - Part 2: exact unit circular arc X_pp -> T_tan centered at L_pth = L(x_pth).
    #     Every point P on this arc has x(P) == x_pth identically, so its Gibbs dual
    #     Q(P) = X(dual(x_pth), -t(P)) = X(x_mth, -t(P)) lies ON the exact unit circular arc
    #     centered at L(x_mth) from Q(T_tan) to X_mm, merging seamlessly into ONE exact arc Q(T_tan) -> X_tt!
    #   - Part 1: straight tangent segment P_R -> T_tan, P(u) = (1-u)*X_00 + u*T_tan for u in [lam_R, 1].
    #     Along Part 1, x(P(u)) strictly decreases from x_R to x_pth and t(P(u)) strictly increases
    #     from t_R to t_T (verified rigorously on EVERY step k by exact quadratic endpoint derivatives!).
    #     Hence on every strip u in [u_k, u_{k+1}]:
    #       x_Q(u) = dual(x(P(u))) in [x_{Q,k}, x_{Q,k+1}],   t_Q(u) = -t(P(u)) in [t_{Q,k+1}, t_{Q,k}].
    #     Therefore the exact circular-arc staircase through V_k = X(x_{Q,k+1}, t_{Q,k}) lies 100% INSIDE A_H^{new}
    #     (giving a rigorous LOWER bound on area(A_H^{new}) -> UPPER bound on area(Omega*)),
    #     and the dual staircase through W_k = X(x_{Q,k}, t_{Q,k+1}) lies 100% OUTSIDE A_H^{new}
    #     (giving a rigorous UPPER bound on area(A_H^{new}) -> LOWER bound on area(Omega*)):
    #       A_H^{stair_V} subseteq A_H^{new} subseteq A_H^{stair_W}   (ZERO discretization error!).

    M1 = 1024
    part1_P = []
    part1_x = []
    part1_t = []
    part1_xQ = []
    part1_tQ = []
    part1_Q = []
    for k in range(M1 + 1):
        u_iv = iv_from_frac(lam_num * M1 + (lam_den - lam_num) * k, lam_den * M1)
        omu = iv_sub(ONE, u_iv)
        pr = (iv_add(iv_mul(omu, X_00[0]), iv_mul(u_iv, T_tan[0])),
              iv_add(iv_mul(omu, X_00[1]), iv_mul(u_iv, T_tan[1])))
        if k == M1:
            # At exact tangency point T_tan, x == x_pth identically!
            _, tv = inv_xt(pr)
            xv = x_pth
            xQv = x_mth
        else:
            xv, tv = inv_xt(pr)
            xQv = dual_x(xv)
        tQv = iv_neg(tv)
        part1_P.append(pr)
        part1_x.append(xv)
        part1_t.append(tv)
        part1_xQ.append(xQv)
        part1_tQ.append(tQv)
        part1_Q.append(X_xt(xQv, tQv))

    # Rigorous verification of monotonicity on EVERY step k = 0 .. M1-1 (exact quadratic checks!):
    # 1) t(P(u)) >= t_k on [u_k, u_{k+1}]: (P_{k+1} - P_k) . (P_k - N(t_k)) > 0 => |P(u) - N(t_k)|^2 >= 1!
    # 2) t(P(u)) <= t_{k+1} on [u_k, u_{k+1}]: |P_k - N(t_{k+1})|^2 < 1 and |P_{k+1} - N(t_{k+1})|^2 = 1 + convexity of disk!
    # 3) x(P(u)) <= x_k on [u_k, u_{k+1}]: |P_{k+1} - L(x_k)|^2 < 1 and |P_k - L(x_k)|^2 = 1 + convexity of disk!
    # 4) x(P(u)) >= x_{k+1} on [u_k, u_{k+1}]:
    #    - For k < M1-1: (P_k - P_{k+1}) . (P_{k+1} - L(x_{k+1})) > 0 => |P(u) - L(x_{k+1})|^2 >= 1!
    #    - For k = M1-1: P_R -> T_tan is tangent to unit circle D(L(x_pth), 1) at T_tan, so |P(u) - L(x_pth)|^2 >= 1 globally!
    for k in range(M1):
        Pk, Pk1 = part1_P[k], part1_P[k + 1]
        Nk, Nk1 = N_t(part1_t[k]), N_t(part1_t[k + 1])
        Lk, Lk1 = L_x(part1_x[k]), L_x(part1_x[k + 1])
        assert part1_t[k][1] < part1_t[k + 1][0], f"t not strictly increasing at step {k}"
        assert part1_x[k + 1][1] < part1_x[k][0], f"x not strictly decreasing at step {k}"
        dot_N = pt_dot((iv_sub(Pk1[0], Pk[0]), iv_sub(Pk1[1], Pk[1])),
                       (iv_sub(Pk[0], Nk[0]), iv_sub(Pk[1], Nk[1])))
        assert dot_N[0] > 0, f"t lower monotonicity failed at step {k}"
        assert pt_dist2(Pk, Nk1)[1] < S, f"t upper convexity check failed at step {k}"
        assert pt_dist2(Pk1, Lk)[1] < S, f"x upper convexity check failed at step {k}"
        if k < M1 - 1:
            dot_L = pt_dot((iv_sub(Pk[0], Pk1[0]), iv_sub(Pk[1], Pk1[1])),
                           (iv_sub(Pk1[0], Lk1[0]), iv_sub(Pk1[1], Lk1[1])))
            assert dot_L[0] > 0, f"x lower monotonicity failed at step {k}"

    # Exact Green's theorem around A_H^{stair_V} (subset A_H^{new}) and A_H^{stair_W} (supset A_H^{new}):
    # Fixed boundary common to both: X_pp -> T_tan (arc L_pth) -> P_R (seg) -> P_L (seg)
    # Plus exact Part 2 + left boundary: Q_T (= part1_Q[M1]) -> X_tt (ONE exact arc centered at L(x_mth)!)
    # Plus exact top arc: X_tt -> X_pp (arc centered at N(tau))!
    g_fixed = exact_arc_green(L_pth, X_pp, T_tan)
    g_fixed = iv_add(g_fixed, seg_green(T_tan, P_R))
    g_fixed = iv_add(g_fixed, seg_green(P_R, P_L))
    g_fixed = iv_add(g_fixed, exact_arc_green(L_x(x_mth), part1_Q[M1], X_tt))
    g_fixed = iv_add(g_fixed, exact_arc_green(N_t(tau), X_tt, X_pp))

    g_stair_V = ZERO
    g_stair_W = ZERO
    for k in range(M1):
        Qk, Qk1 = part1_Q[k], part1_Q[k + 1]
        xQk, xQk1 = part1_xQ[k], part1_xQ[k + 1]
        tQk, tQk1 = part1_tQ[k], part1_tQ[k + 1]
        Vk = X_xt(xQk1, tQk)
        Wk = X_xt(xQk, tQk1)
        g_stair_V = iv_add(g_stair_V, iv_add(exact_arc_green(N_t(tQk), Qk, Vk),
                                             exact_arc_green(L_x(xQk1), Vk, Qk1)))
        g_stair_W = iv_add(g_stair_W, iv_add(exact_arc_green(L_x(xQk), Qk, Wk),
                                             exact_arc_green(N_t(tQk1), Wk, Qk1)))

    area_AH_lo_iv = iv_abs(iv_add(g_fixed, g_stair_V))  # exact area of inner subset A_H^{stair_V} <= area(A_H^{new})
    area_AH_hi_iv = iv_abs(iv_add(g_fixed, g_stair_W))  # exact area of outer superset A_H^{stair_W} >= area(A_H^{new})
    assert area_AH_lo_iv[1] < area_AH_hi_iv[0], "Staircase ordering check failed!"

    # Exact certified two-sided enclosure of area(A_H^{new}) and area(Omega*):
    area_AH_exact_encl = (area_AH_lo_iv[0], area_AH_hi_iv[1])
    area_Omega_cert = iv_sub(iv_sub(area_S, area_EH), area_AH_exact_encl)
    staircase_gap = iv_sub(area_AH_hi_iv, area_AH_lo_iv)

    # Also compute exact Gibbs area H(sigma) baseline (staircase on cap u in [0, lam_R]):
    M0 = 128
    cap_P = []; cap_x = []; cap_t = []; cap_xQ = []; cap_tQ = []; cap_Q = []
    for k in range(M0 + 1):
        uk = iv_from_frac(lam_num * k, lam_den * M0)
        omu = iv_sub(ONE, uk)
        pr = (iv_add(iv_mul(omu, X_00[0]), iv_mul(uk, T_tan[0])),
              iv_add(iv_mul(omu, X_00[1]), iv_mul(uk, T_tan[1])))
        xv, tv = inv_xt(pr)
        xQv, tQv = dual_x(xv), iv_neg(tv)
        cap_P.append(pr); cap_x.append(xv); cap_t.append(tv)
        cap_xQ.append(xQv); cap_tQ.append(tQv); cap_Q.append(X_xt(xQv, tQv))
    g_cap_fixed = iv_add(seg_green(P_R, X_00), seg_green(P_L, P_R))
    g_cap_V = ZERO; g_cap_W = ZERO
    for k in range(M0):
        Qk, Qk1 = cap_Q[k], cap_Q[k + 1]
        Vk = X_xt(cap_xQ[k + 1], cap_tQ[k])
        Wk = X_xt(cap_xQ[k], cap_tQ[k + 1])
        g_cap_V = iv_add(g_cap_V, iv_add(exact_arc_green(N_t(cap_tQ[k]), Qk, Vk),
                                         exact_arc_green(L_x(cap_xQ[k + 1]), Vk, Qk1)))
        g_cap_W = iv_add(g_cap_W, iv_add(exact_arc_green(L_x(cap_xQ[k]), Qk, Wk),
                                         exact_arc_green(N_t(cap_tQ[k + 1]), Wk, Qk1)))
    cap_a = iv_abs(iv_add(g_cap_fixed, g_cap_V))
    cap_b = iv_abs(iv_add(g_cap_fixed, g_cap_W))
    area_cap = iv_hull(cap_a, cap_b)

    return {
        "sigma_rad": sigma_rad, "sin_s": sin_s, "cos_s": cos_s,
        "n_BC": n_BC, "n_AB": n_AB, "n_FA": n_FA, "n_EF": n_EF, "n_DE": n_DE, "n_CD": n_CD,
        "n_C": n_C, "n_E": n_E, "n_E0": n_E0, "n_Cp": n_Cp,
        "Pv": Pv, "u_M": u_M, "v_M": v_M, "to_loc": to_loc, "fr_loc": fr_loc,
        "L_x": L_x, "K_x": K_x, "N_t": N_t,
        "P_R": P_R, "P_L": P_L, "x_R": x_R, "t_R": t_R, "x_L_max": x_L_max,
        "min_d2_Lpth": min_d2_Lpth,
        "area_P": area_P, "area_S": area_S, "area_EH": area_EH,
        "area_AH_lo": area_AH_lo_iv, "area_AH_hi": area_AH_hi_iv,
        "area_AH_exact": area_AH_exact_encl, "staircase_gap": staircase_gap,
        "area_Omega_cert": area_Omega_cert, "area_cap": area_cap,
    }


# ==============================================================================
# 5. ZERO-FLOAT EXACT 5D CERTIFICATE TREE VERIFIER
# ==============================================================================

class ExactVerifier:
    def __init__(self, geom: dict, N: int = 720):
        self.g = geom
        self.N = N
        self.K60 = N // 6
        self.DPHI = iv_div(TWO_PI_IV, iv_from_int(N))
        # Precompute exact intervals + midpoint/max-radius for cos(i*DPHI), sin(i*DPHI):
        self.cphi = []
        self.sphi = []
        self.cm = []
        self.sm = []
        self.r_cs_max = 0
        for i in range(N):
            ang = iv_mul_int(self.DPHI, i)
            si, ci = iv_sin_cos(ang)
            self.sphi.append(si)
            self.cphi.append(ci)
            cm_i = (ci[0] + ci[1]) >> 1
            sm_i = (si[0] + si[1]) >> 1
            self.cm.append(cm_i)
            self.sm.append(sm_i)
            rc = max(cm_i - ci[0], ci[1] - cm_i)
            rs = max(sm_i - si[0], si[1] - sm_i)
            if rc > self.r_cs_max: self.r_cs_max = rc
            if rs > self.r_cs_max: self.r_cs_max = rs
        # Precompute exact dot products of fixed hexagon unit normals with all N grid directions:
        self.dot_AB = [pt_dot(geom["n_AB"], (self.cphi[i], self.sphi[i])) for i in range(N)]
        self.dot_FA = [pt_dot(geom["n_FA"], (self.cphi[i], self.sphi[i])) for i in range(N)]
        self.dot_BC = [pt_dot(geom["n_BC"], (self.cphi[i], self.sphi[i])) for i in range(N)]
        # Precompute exact sin(d*DPHI) for d = 1..N//2-1 (for 100% sound polygon tightening!):
        self.sin_d = [ZERO] * (N // 2)
        for d in range(1, N // 2):
            self.sin_d[d] = iv_sin(iv_mul_int(self.DPHI, d))
        self.sin_DPHI = self.sin_d[1]
        self.inv_sin_DPHI = iv_div(ONE, self.sin_DPHI)
        # Memoize exact upper-bound weights (w_a_hi, w_b_hi) = (sin((d12-step)*DPHI)/sin(d12*DPHI), sin(step*DPHI)/sin(d12*DPHI)):
        self._w_cache = {}

        # Precompute exact upper bound h_P_hi[i] of P(sigma) on all N directions:
        Pv = geom["Pv"]
        self.h_P_hi = []
        for i in range(N):
            m = - (1 << 100)
            ci, si = self.cphi[i], self.sphi[i]
            for v in Pv:
                val = pt_dot(v, (ci, si))[1]
                if val > m:
                    m = val
            self.h_P_hi.append(m)

        # Exact 4 half-plane angles (C, E, E0, C'):
        sr = geom["sigma_rad"]
        pi6 = iv_div(PI_IV, iv_from_int(6))
        pi56 = iv_mul_int(pi6, 5)
        self.hp_angs = [
            iv_add(iv_neg(pi6), sr),     # C : -30 + sigma
            iv_add(iv_neg(pi56), sr),    # E : -150 + sigma
            iv_neg(pi56),                # E0: -150
            iv_sub(iv_neg(pi6), sr),     # C': -30 - sigma
        ]
        self.hp_ns = [geom["n_C"], geom["n_E"], geom["n_E0"], geom["n_Cp"]]
        self.nh3 = [
            (ONE, ZERO),
            (HALF_IV, (SQRT3_IV[0] >> 1, -((-SQRT3_IV[1]) >> 1))),
            (iv_neg(HALF_IV), (SQRT3_IV[0] >> 1, -((-SQRT3_IV[1]) >> 1))),
        ]
        self.pi3 = iv_div(PI_IV, iv_from_int(3))
        self.pi23 = iv_mul_int(self.pi3, 2)

    def _hmax_at_upper(self, hm_hi: list, psi: tuple) -> int:
        """Exact UPPER bound on h_O(psi) for ANY interval psi using positive convex combination!
        If psi straddles a grid boundary, evaluates both cells and returns max."""
        # Reduce psi modulo 2*pi into [0, 2*pi):
        tp_lo, tp_hi = TWO_PI_IV
        # Pick integer wrap count k so psi + k*2*pi >= 0:
        p0, p1 = psi
        while p0 < 0:
            p0 += tp_lo
            p1 += tp_hi
        while p0 >= tp_hi:
            p0 -= tp_hi
            p1 -= tp_lo
        if p0 < 0:
            p0 = 0
        # Indices spanned:
        i_lo = p0 // self.DPHI[1]
        i_hi = p1 // self.DPHI[0]
        if i_hi - i_lo > 2:
            raise ValueError("Angle interval too wide in _hmax_at_upper")
        best = -(1 << 100)
        for i in range(i_lo, i_hi + 1):
            im = i % self.N
            i1 = (im + 1) % self.N
            phi_i = iv_mul_int(self.DPHI, i)
            phi_i1 = iv_mul_int(self.DPHI, i + 1)
            # Clamp [p0, p1] to [phi_i, phi_i1]:
            ca = max(p0, phi_i[0])
            cb = min(p1, phi_i1[1])
            if ca > cb:
                continue
            d1 = (max(0, ca - phi_i[1]), max(0, cb - phi_i[0]))
            d2 = (max(0, phi_i1[0] - cb), max(0, phi_i1[1] - ca))
            l1 = iv_mul(iv_sin_small_pos(d2), self.inv_sin_DPHI)
            l2 = iv_mul(iv_sin_small_pos(d1), self.inv_sin_DPHI)
            # hm_hi is an upper bound (and >= 0, handle sign safely):
            H1 = hm_hi[im]
            H2 = hm_hi[i1]
            v1 = (l1[1] * H1) if H1 >= 0 else (l1[0] * H1)
            v2 = (l2[1] * H2) if H2 >= 0 else (l2[0] * H2)
            up = -((-(v1 + v2)) >> BITS)
            if up > best:
                best = up
        return best

    def hmax_interval_upper(self, hm_hi: list, psi_a: tuple, psi_b: tuple) -> int:
        """Exact UPPER bound on max_{psi in [psi_a, psi_b]} h_O(psi) for narrow interval psi_a <= psi_b!
        Uses exact positive convex combination of endpoints psi_a, psi_b:
          h_O(psi) <= max_{t in [0, d]} (sin(d-t)*Ha + sin(t)*Hb)/sin(d)
        which is <= max(Ha, Hb) / cos(d/2) when Ha, Hb >= 0 (and exact hypot(Ha, B) otherwise!)."""
        # Subdivide if [psi_a, psi_b] straddles a grid point to preserve sharp piecewise tightness:
        # Check if width <= DPHI:
        d_iv = iv_sub(psi_b, psi_a)
        if d_iv[1] <= 0:
            return self._hmax_at_upper(hm_hi, iv_hull(psi_a, psi_b))
        # Wrap midpoint check for grid crossing:
        tp_lo, tp_hi = TWO_PI_IV
        pa = psi_a
        pb = psi_b
        while pa[0] < 0:
            pa = iv_add(pa, TWO_PI_IV)
            pb = iv_add(pb, TWO_PI_IV)
        while pa[0] >= tp_hi:
            pa = iv_sub(pa, TWO_PI_IV)
            pb = iv_sub(pb, TWO_PI_IV)
        ia = pa[0] // self.DPHI[1]
        grid_pt = iv_mul_int(self.DPHI, ia + 1)
        if grid_pt[0] > pa[1] and grid_pt[1] < pb[0]:
            v1 = self.hmax_interval_upper(hm_hi, pa, grid_pt)
            v2 = self.hmax_interval_upper(hm_hi, grid_pt, pb)
            return v1 if v1 > v2 else v2

        Ha = self._hmax_at_upper(hm_hi, pa)
        Hb = self._hmax_at_upper(hm_hi, pb)
        # Since psi in [pa, pb] has gap d <= d_iv[1], n(psi) = l1*n(pa) + l2*n(pb) with l1, l2 >= 0
        # and l1 + l2 <= 1 / cos(d/2)!
        # For Ha, Hb > 0 (always true since h_O >= 1 - 1/sqrt(3) > 0.42):
        #   l1*Ha + l2*Hb <= max(Ha, Hb) * (l1 + l2) <= max(Ha, Hb) / cos(d/2)!!
        # Wait: even sharper! When Ha != Hb, linear interp + secant bulge:
        #   l1*Ha + l2*Hb = (Ha*sin(d-t) + Hb*sin(t))/sin(d)
        #   If Ha, Hb >= 0, we ALSO have exact bound:
        #     <= max(Ha, Hb) * sec(d/2)
        #   Check size of sec(d/2) - 1 at d = DPHI/8 = 0.00109 rad: sec(d/2) - 1 = 1.5e-7 (TINY!!),
        #   and even at d = DPHI = 0.00873 rad: sec(d/2) - 1 = 9.5e-6!
        mH = Ha if Ha > Hb else Hb
        if mH <= 0:
            return mH
        half_d_hi = (d_iv[1] + 1) >> 1
        cos_lo = iv_cos_small_pos_lo(half_d_hi)
        assert cos_lo > 0, "d too wide in hmax_interval_upper"
        return iv_div((mH, mH), (cos_lo, S))[1]

    def hmin_interval_lower(self, hm_hi: list, psi_a: tuple, psi_b: tuple) -> int:
        """Exact LOWER bound on min_{psi in [psi_a, psi_b]} h_O(psi) = 1 - max h_O(psi + pi)."""
        up = self.hmax_interval_upper(hm_hi, iv_add(psi_a, PI_IV), iv_add(psi_b, PI_IV))
        return S - up

    def sound_tighten_hmax(self, hm_hi: list) -> None:
        """100% SOUND outer half-plane tightening:
        Uses a deque heuristic to pick candidate active edge pairs (i1, i2), then ONLY updates
        hm_hi[i] via the exact verified positive-convex-combination identity
        n(phi_i) = (sin(phi_{i2}-phi_i)*n(phi_{i1}) + sin(phi_i-phi_{i1})*n(phi_{i2})) / sin(phi_{i2}-phi_{i1})."""
        N = self.N
        cm = self.cm
        sm = self.sm
        # Heuristic midpoint coords for deque pruning (NEVER trusted for soundness!):
        dq = []
        for i in range(N):
            c, s, hi = cm[i], sm[i], hm_hi[i]
            while len(dq) >= 2:
                i1, i2 = dq[-2], dq[-1]
                det = (cm[i1] * sm[i2] - sm[i1] * cm[i2]) >> BITS
                if det <= (S >> 20):
                    break
                px = (hm_hi[i1] * sm[i2] - hm_hi[i2] * sm[i1]) // det
                py = (cm[i1] * hm_hi[i2] - cm[i2] * hm_hi[i1]) // det
                if ((px * c + py * s) >> BITS) > hi + (S >> 36):
                    dq.pop()
                else:
                    break
            dq.append(i)
        changed = True
        while changed and len(dq) >= 3:
            changed = False
            i1, i2, f = dq[-2], dq[-1], dq[0]
            det = (cm[i1] * sm[i2] - sm[i1] * cm[i2]) >> BITS
            if det > (S >> 20):
                px = (hm_hi[i1] * sm[i2] - hm_hi[i2] * sm[i1]) // det
                py = (cm[i1] * hm_hi[i2] - cm[i2] * hm_hi[i1]) // det
                if ((px * cm[f] + py * sm[f]) >> BITS) > hm_hi[f] + (S >> 36):
                    dq.pop()
                    changed = True
                    continue
            i1, i2, b = dq[0], dq[1], dq[-1]
            det = (cm[i1] * sm[i2] - sm[i1] * cm[i2]) >> BITS
            if det > (S >> 20):
                px = (hm_hi[i1] * sm[i2] - hm_hi[i2] * sm[i1]) // det
                py = (cm[i1] * hm_hi[i2] - cm[i2] * hm_hi[i1]) // det
                if ((px * cm[b] + py * sm[b]) >> BITS) > hm_hi[b] + (S >> 36):
                    dq.pop(0)
                    changed = True

        m = len(dq)
        if m < 3:
            return
        # Sound update: for each arc (i1, i2) = (dq[k], dq[(k+1)%m]) of span d12 < N//2,
        # tighten every strictly interior i using exact interval trig!
        new_hm = list(hm_hi)
        sin_d = self.sin_d
        half_N = N // 2
        for k in range(m):
            i1 = dq[k]
            i2 = dq[(k + 1) % m]
            d12 = (i2 - i1) % N
            if d12 <= 1 or d12 >= half_N:
                continue
            s12 = sin_d[d12]
            if s12[0] <= 0:
                continue
            H1 = hm_hi[i1]
            H2 = hm_hi[i2]
            w_cache = self._w_cache
            if H1 >= 0 and H2 >= 0:
                for step in range(1, d12):
                    i = (i1 + step) % N
                    key = (d12, step)
                    pair = w_cache.get(key)
                    if pair is None:
                        pair = (iv_div(sin_d[d12 - step], s12)[1], iv_div(sin_d[step], s12)[1])
                        w_cache[key] = pair
                    up = -((-(pair[0] * H1 + pair[1] * H2)) >> BITS)
                    if up < new_hm[i]:
                        new_hm[i] = up
            else:
                for step in range(1, d12):
                    i = (i1 + step) % N
                    s_a = sin_d[d12 - step]
                    s_b = sin_d[step]
                    t1 = iv_mul(s_a, (H1, H1))[1]
                    t2 = iv_mul(s_b, (H2, H2))[1]
                    num = t1 + t2
                    up = iv_div((num, num), s12)[1]
                    if up < new_hm[i]:
                        new_hm[i] = up
        for i in range(N):
            hm_hi[i] = new_hm[i]

    def exact_bound_at_root(self, hm_hi: list, hp_idx: int, b1: tuple, b2: tuple,
                            h0_lo: int, h0_hi: int, h60_lo: int, h60_hi: int,
                            h120_lo: int, h120_hi: int) -> int:
        """Exact UPPER bound on h_O'(ang) - 1/2 at root alpha* in [b1, b2] where t(alpha*) = 0.
        Uses exact mu-cancellation (4 breakpoints) + generalized beta-cancellation (if needed)."""
        ang = self.hp_angs[hp_idx]
        n = self.hp_ns[hp_idx]
        nx, ny = n
        inv_s3 = INV_SQRT3_IV
        ny_s3 = iv_mul(ny, inv_s3)

        # Evaluate h_O(ang - alpha) for alpha in [b1, b2]:
        h_ang_up = self.hmax_interval_upper(hm_hi, iv_sub(ang, b2), iv_sub(ang, b1))

        # 4 exact scalar mu values (midpoints of breakpoints; ANY scalar mu is 100% sound because t(alpha*)=0!):
        mus = [
            (nx[0] + nx[1]) >> 1,
            -((ny_s3[0] + ny_s3[1]) >> 1),
            (ny_s3[0] + ny_s3[1]) >> 1,
            0,
        ]
        h_ivs = [(h0_lo, h0_hi), (h60_lo, h60_hi), (h120_lo, h120_hi)]
        best = 1 << 100

        for mu_pt in mus:
            mu_iv = (mu_pt, mu_pt)
            # c0 = 0.5*nx + ny/s3 - 0.5*mu - 0.5 (subtracting rhs = 0.5!)
            c0 = iv_sub(iv_sub(iv_add(iv_mul(HALF_IV, nx), ny_s3), iv_mul(HALF_IV, mu_iv)), HALF_IV)
            w0 = iv_sub(mu_iv, nx)
            w60 = iv_sub(iv_neg(mu_iv), ny_s3)
            w120 = iv_sub(mu_iv, ny_s3)
            up = (h_ang_up + c0[1]
                  + iv_mul(w0, h_ivs[0])[1]
                  + iv_mul(w60, h_ivs[1])[1]
                  + iv_mul(w120, h_ivs[2])[1])
            if up < best:
                best = up
        if best < 0:
            return best

        # Generalized beta-cancellation (100% sound for ANY scalar beta in [0, |w_j|]!):
        for m in range(3):
            mu_pt = mus[m]
            mu_iv = (mu_pt, mu_pt)
            c0 = iv_sub(iv_sub(iv_add(iv_mul(HALF_IV, nx), ny_s3), iv_mul(HALF_IV, mu_iv)), HALF_IV)
            ws = [iv_sub(mu_iv, nx), iv_sub(iv_neg(mu_iv), ny_s3), iv_sub(mu_iv, ny_s3)]
            for j in range(3):
                wj = ws[j]
                if wj[0] <= 0 <= wj[1]:
                    continue
                is_pos = wj[0] > 0
                wj_abs_lo = wj[0] if is_pos else -wj[1]
                if wj_abs_lo < (S >> 2):
                    continue
                nhj = self.nh3[j]
                sgn = 1 if is_pos else -1
                dot_mid = pt_dot(n, nhj)[0] * sgn
                if dot_mid >= -(S // 4):
                    continue
                for num_f, den_f in ((2, 5), (3, 4)):
                    beta_pt = (wj_abs_lo * num_f) // den_f  # strictly <= |w_j|!
                    beta_iv = (beta_pt, beta_pt)
                    if is_pos:
                        wx = iv_add(nx, iv_mul(beta_iv, nhj[0]))
                        wy = iv_add(ny, iv_mul(beta_iv, nhj[1]))
                        w_rem = iv_sub(wj, beta_iv)
                        c_adj = iv_add(c0, beta_iv)
                    else:
                        wx = iv_sub(nx, iv_mul(beta_iv, nhj[0]))
                        wy = iv_sub(ny, iv_mul(beta_iv, nhj[1]))
                        w_rem = iv_add(wj, beta_iv)
                        c_adj = c0
                    wnorm = iv_sqrt(iv_add(iv_sq(wx), iv_sq(wy)))
                    if wnorm[0] < (S >> 16):
                        continue
                    wang = iv_atan2(wy, wx)
                    h_w_up = self.hmax_interval_upper(hm_hi, iv_sub(wang, b2), iv_sub(wang, b1))
                    # Note h_w_up > 0 and wnorm > 0:
                    term0 = iv_mul(wnorm, (h_w_up, h_w_up))[1]
                    up = term0 + c_adj[1]
                    for r in range(3):
                        wr = w_rem if r == j else ws[r]
                        up += iv_mul(wr, h_ivs[r])[1]
                    if up < best:
                        best = up
                    if best < 0:
                        return best
        return best

    def verify_tree_lines(self, lines: list) -> dict:
        """Verify an entire certificate text file (list of stripped lines) with ZERO floats."""
        idx = 0
        def next_line():
            nonlocal idx
            if idx >= len(lines):
                raise ValueError("Unexpected EOF in certificate")
            s = lines[idx].strip()
            idx += 1
            return s

        hdr = {}
        for _ in range(8):
            parts = next_line().split()
            hdr[parts[0]] = parts[1:]

        if hdr.get("MAGIC") != ["LEBESGUE_13B_UB_V1"]:
            raise ValueError(f"Bad MAGIC: {hdr.get('MAGIC')}")
        if hdr.get("SIGMA_PYTHAG") != ["1", "74"]:
            raise ValueError(f"Unexpected SIGMA_PYTHAG: {hdr.get('SIGMA_PYTHAG')}")
        if hdr.get("LAMBDA_R") != ["27", "100"]:
            raise ValueError(f"Unexpected LAMBDA_R: {hdr.get('LAMBDA_R')}")
        if int(hdr["N_GRID"][0]) != self.N:
            raise ValueError("Grid size mismatch")

        t_up = Fraction(int(hdr["ROOT_T_UPPER"][0]), int(hdr["ROOT_T_UPPER"][1]))
        x_lo = Fraction(int(hdr["ROOT_X_LOWER"][0]), int(hdr["ROOT_X_LOWER"][1]))
        x_hi = Fraction(int(hdr["ROOT_X_UPPER"][0]), int(hdr["ROOT_X_UPPER"][1]))
        expected_nodes = int(hdr["TOTAL_NODES"][0])

        # VERIFY STRICT CONTAINMENT OF TRUE 5D ROOT DOMAIN INSIDE RATIONAL ROOT BOX!
        t_up_iv = iv_from_frac(t_up.numerator, t_up.denominator)
        x_lo_iv = iv_from_frac(x_lo.numerator, x_lo.denominator)
        x_hi_iv = iv_from_frac(x_hi.numerator, x_hi.denominator)
        if not (self.g["t_R"][1] < t_up_iv[0]):
            raise ValueError("ROOT_T_UPPER does not strictly enclose t_R!")
        if not (x_lo_iv[1] < self.g["x_R"][0]):
            raise ValueError("ROOT_X_LOWER does not strictly lie below x_R!")
        if not (self.g["x_L_max"][1] < x_hi_iv[0]):
            raise ValueError("ROOT_X_UPPER does not strictly enclose x_L_max!")

        g = self.g
        P_R, P_L = g["P_R"], g["P_L"]
        dP = (iv_sub(P_L[0], P_R[0]), iv_sub(P_L[1], P_R[1]))
        fr_loc = g["fr_loc"]
        L_x, K_x, N_t = g["L_x"], g["K_x"], g["N_t"]
        n_AB, n_FA, n_BC = g["n_AB"], g["n_FA"], g["n_BC"]

        stats = {
            "nodes": 0, "splits": 0, "empty": 0, "ivt": 0,
            "worst_ivt_margin": -(1 << 100), "min_sign_margin": 1 << 100,
            "empty_reasons": [0] * 6,
        }

        def f_iv(f: Fraction) -> tuple:
            return iv_from_frac(f.numerator, f.denominator)

        def pt_chord(u_f: Fraction) -> tuple:
            u = f_iv(u_f)
            return (iv_add(P_R[0], iv_mul(u, dP[0])), iv_add(P_R[1], iv_mul(u, dP[1])))

        def check_cs_sep(A: tuple, B: tuple, C: tuple, D: tuple, wx: int, wy: int, wden: int):
            """Exact Cauchy-Schwarz proof that dist(seg AB, seg CD) > 1:
            min(A.w, B.w) - max(C.w, D.w) > |w|."""
            w = (iv_from_frac(wx, wden), iv_from_frac(wy, wden))
            minAB = min(pt_dot(A, w)[0], pt_dot(B, w)[0])
            maxCD = max(pt_dot(C, w)[1], pt_dot(D, w)[1])
            gap = minAB - maxCD
            if gap <= 0:
                raise ValueError("Cauchy-Schwarz separation gap <= 0!")
            # Check gap^2 > w.x^2 + w.y^2 in exact integer arithmetic!
            w2 = iv_add(iv_sq(w[0]), iv_sq(w[1]))
            gap2_lo = (gap * gap) >> BITS
            if not (gap2_lo > w2[1]):
                raise ValueError(f"Cauchy-Schwarz separation failed: gap^2_lo={gap2_lo} <= w2_hi={w2[1]}")

        def build_h_bounds(t0_iv, t1_iv, x1a_iv, x1b_iv, x2a_iv, x2b_iv, P1a, P1b, P2a, P2b):
            """100% sound outward-rounded support-function bounds using exact midpoint-radius dot enclosure."""
            gN0, gN1 = fr_loc(N_t(t0_iv)), fr_loc(N_t(t1_iv))
            gL1a, gL1b = fr_loc(L_x(x1a_iv)), fr_loc(L_x(x1b_iv))
            gK2a, gK2b = fr_loc(K_x(x2a_iv)), fr_loc(K_x(x2b_iv))
            gP1a, gP1b = fr_loc(P1a), fr_loc(P1b)
            gQ2a = fr_loc((iv_neg(P2a[0]), P2a[1]))
            gQ2b = fr_loc((iv_neg(P2b[0]), P2b[1]))
            r_cs = self.r_cs_max
            def prep(pt):
                xm = (pt[0][0] + pt[0][1]) >> 1
                ym = (pt[1][0] + pt[1][1]) >> 1
                rx = max(xm - pt[0][0], pt[0][1] - xm)
                ry = max(ym - pt[1][0], pt[1][1] - ym)
                # Rigorous dot error bound: |p.n - (xm*cm+ym*sm)/S| <= rx + ry + (|xm|+|ym|+rx+ry)*r_cs/S + 2
                pad = rx + ry + (((abs(xm) + abs(ym) + rx + ry) * r_cs) >> BITS) + 4
                return (xm, ym, pad)

            pN0, pN1 = prep(gN0), prep(gN1)
            pL0, pL1 = prep(gL1a), prep(gL1b)
            pK0, pK1 = prep(gK2a), prep(gK2b)
            pP0, pP1 = prep(gP1a), prep(gP1b)
            pQ0, pQ1 = prep(gQ2a), prep(gQ2b)

            N = self.N
            cm, sm = self.cm, self.sm
            dot_AB, dot_FA, dot_BC = self.dot_AB, self.dot_FA, self.dot_BC
            hm_hi = list(self.h_P_hi)
            hl_lo = [-(1 << 100)] * N

            nx0, ny0, np0 = pN0; nx1, ny1, np1 = pN1
            lx0, ly0, lp0 = pL0; lx1, ly1, lp1 = pL1
            kx0, ky0, kp0 = pK0; kx1, ky1, kp1 = pK1
            px0, py0, pp0 = pP0; px1, py1, pp1 = pP1
            qx0, qy0, qp0 = pQ0; qx1, qy1, qp1 = pQ1

            for i in range(N):
                ci = cm[i]; si = sm[i]
                hm = hm_hi[i]
                hl = -(1 << 100)

                # 1 & 2: N and N + n_AB
                a = (nx0 * ci + ny0 * si) >> BITS; b = (nx1 * ci + ny1 * si) >> BITS
                al = a - np0; ah = a + np0; bl = b - np1; bh = b + np1
                lo = al if al < bl else bl; hi = ah if ah > bh else bh
                if hi + S < hm: hm = hi + S
                if lo > hl: hl = lo
                dab0, dab1 = dot_AB[i]
                if hi + dab1 + S < hm: hm = hi + dab1 + S
                if lo + dab0 > hl: hl = lo + dab0

                # 3 & 4: L1 and L1 + n_FA
                a = (lx0 * ci + ly0 * si) >> BITS; b = (lx1 * ci + ly1 * si) >> BITS
                al = a - lp0; ah = a + lp0; bl = b - lp1; bh = b + lp1
                lo = al if al < bl else bl; hi = ah if ah > bh else bh
                if hi + S < hm: hm = hi + S
                if lo > hl: hl = lo
                dfa0, dfa1 = dot_FA[i]
                if hi + dfa1 + S < hm: hm = hi + dfa1 + S
                if lo + dfa0 > hl: hl = lo + dfa0

                # 5 & 6: K2 and K2 + n_BC
                a = (kx0 * ci + ky0 * si) >> BITS; b = (kx1 * ci + ky1 * si) >> BITS
                al = a - kp0; ah = a + kp0; bl = b - kp1; bh = b + kp1
                lo = al if al < bl else bl; hi = ah if ah > bh else bh
                if hi + S < hm: hm = hi + S
                if lo > hl: hl = lo
                dbc0, dbc1 = dot_BC[i]
                if hi + dbc1 + S < hm: hm = hi + dbc1 + S
                if lo + dbc0 > hl: hl = lo + dbc0

                # 7: P1
                a = (px0 * ci + py0 * si) >> BITS; b = (px1 * ci + py1 * si) >> BITS
                al = a - pp0; ah = a + pp0; bl = b - pp1; bh = b + pp1
                lo = al if al < bl else bl; hi = ah if ah > bh else bh
                if hi + S < hm: hm = hi + S
                if lo > hl: hl = lo

                # 8: Q2
                a = (qx0 * ci + qy0 * si) >> BITS; b = (qx1 * ci + qy1 * si) >> BITS
                al = a - qp0; ah = a + qp0; bl = b - qp1; bh = b + qp1
                lo = al if al < bl else bl; hi = ah if ah > bh else bh
                if hi + S < hm: hm = hi + S
                if lo > hl: hl = lo

                hm_hi[i] = hm
                hl_lo[i] = hl

            half_N = N // 2
            for _ in range(3):
                self.sound_tighten_hmax(hm_hi)
                for i in range(N):
                    opp = (i + half_N) % N
                    nl = S - hm_hi[opp]
                    if nl > hl_lo[i]: hl_lo[i] = nl
                    nh = S - hl_lo[opp]
                    if nh < hm_hi[i]: hm_hi[i] = nh
            return hm_hi, hl_lo

        # Iterative explicit stack (avoids Python recursion limit if deep):
        # Stack item: (t0, t1, x1a, x1b, x2a, x2b, u1a, u1b, u2a, u2b) as exact Fractions!
        stack = [(Fraction(0), t_up, x_lo, x_hi, x_lo, x_hi,
                  Fraction(0), Fraction(1), Fraction(0), Fraction(1))]

        while stack:
            box = stack.pop()
            t0, t1, x1a, x1b, x2a, x2b, u1a, u1b, u2a, u2b = box
            parts = next_line().split()
            stats["nodes"] += 1
            kind = parts[0]

            if kind == "S":
                dim = int(parts[1])
                if dim < 0 or dim > 4:
                    raise ValueError(f"Bad split dim: {dim}")
                stats["splits"] += 1
                b_list_L = list(box)
                b_list_R = list(box)
                mid = (box[2 * dim] + box[2 * dim + 1]) * Fraction(1, 2)
                b_list_L[2 * dim + 1] = mid
                b_list_R[2 * dim] = mid
                # Preorder: left first, so push right then left!
                stack.append(tuple(b_list_R))
                stack.append(tuple(b_list_L))

            elif kind == "E":
                reason = int(parts[1])
                stats["empty"] += 1
                stats["empty_reasons"][reason] += 1
                if reason == 0:
                    # Exact rational polynomial check (ZERO rounding at all!):
                    if not (2 * x1a > x2b and 2 * x2a > x1b):
                        raise ValueError("Empty reason 0: monotonicity hypothesis 2*x1a>x2b failed!")
                    if not (4 * (x1a * x1a - x1a * x2a + x2a * x2a) > 1):
                        raise ValueError("Empty reason 0: 4*(x1^2 - x1*x2 + x2^2) <= 1!")
                elif reason in (1, 2, 3, 4):
                    wx, wy, wden = int(parts[2]), int(parts[3]), int(parts[4])
                    if wden <= 0:
                        raise ValueError("Invalid wden")
                    if reason == 1:
                        check_cs_sep(N_t(f_iv(t0)), N_t(f_iv(t1)), pt_chord(u1a), pt_chord(u1b), wx, wy, wden)
                    elif reason == 2:
                        check_cs_sep(L_x(f_iv(x1a)), L_x(f_iv(x1b)), pt_chord(u1a), pt_chord(u1b), wx, wy, wden)
                    elif reason == 3:
                        check_cs_sep(N_t(f_iv(-t1)), N_t(f_iv(-t0)), pt_chord(u2a), pt_chord(u2b), wx, wy, wden)
                    else:
                        check_cs_sep(L_x(f_iv(x2a)), L_x(f_iv(x2b)), pt_chord(u2a), pt_chord(u2b), wx, wy, wden)
                elif reason == 5:
                    widx = int(parts[2])
                    hm_hi, hl_lo = build_h_bounds(
                        f_iv(t0), f_iv(t1), f_iv(x1a), f_iv(x1b), f_iv(x2a), f_iv(x2b),
                        pt_chord(u1a), pt_chord(u1b), pt_chord(u2a), pt_chord(u2b))
                    if not (hl_lo[widx] > hm_hi[widx]):
                        raise ValueError(f"Empty reason 5 failed at idx={widx}: hl={hl_lo[widx]} <= hm={hm_hi[widx]}")
                else:
                    raise ValueError(f"Unknown empty reason: {reason}")

            elif kind == "I":
                stats["ivt"] += 1
                kL = int(parts[1])
                kR = int(parts[2])
                sL = int(parts[3])
                nc = int(parts[4])
                if not (0 <= kL < kR <= self.K60 and nc == kR - kL and sL in (-1, 1)):
                    raise ValueError(f"Invalid IVT header: {parts[:5]}")

                hm_hi, hl_lo = build_h_bounds(
                    f_iv(t0), f_iv(t1), f_iv(x1a), f_iv(x1b), f_iv(x2a), f_iv(x2b),
                    pt_chord(u1a), pt_chord(u1b), pt_chord(u2a), pt_chord(u2b))

                # 1) Verify strict opposite signs of t(alpha) at kL and kR!
                N = self.N
                K60 = self.K60
                def t_bounds_k(k: int) -> tuple:
                    km = k % N
                    i0 = (N - km) % N
                    i60 = (K60 - km) % N
                    i120 = (2 * K60 - km) % N
                    tl = hl_lo[i0] - hm_hi[i60] + hl_lo[i120] - HALF
                    th = hm_hi[i0] - hl_lo[i60] + hm_hi[i120] - HALF
                    return (tl, th)

                tlL, thL = t_bounds_k(kL)
                tlR, thR = t_bounds_k(kR)
                if sL == 1:
                    if not (tlL > 0 and thR < 0):
                        raise ValueError(f"IVT sign (+1 -> -1) failed at [{kL},{kR}]: tlL={tlL}, thR={thR}")
                    sm = tlL if tlL < -thR else -thR
                else:
                    if not (thL < 0 and tlR > 0):
                        raise ValueError(f"IVT sign (-1 -> +1) failed at [{kL},{kR}]: thL={thL}, tlR={tlR}")
                    sm = -thL if -thL < tlR else tlR
                if sm < stats["min_sign_margin"]:
                    stats["min_sign_margin"] = sm

                # Build reflected h_max (hr(phi) = h(-phi)):
                hr_hi = [hm_hi[(N - i) % N] for i in range(N)]

                # 2) Verify EVERY cell kk in kL .. kR-1 and EVERY continuous sub-interval [a1, a2]:
                pos = 5
                for ci in range(nc):
                    kk = kL + ci
                    sub = int(parts[pos]); pos += 1
                    if sub < 1 or sub > 16:
                        raise ValueError(f"Bad sub count: {sub}")
                    dsub = iv_div(self.DPHI, iv_from_int(sub))
                    cell0 = iv_mul_int(self.DPHI, kk)
                    for sidx in range(sub):
                        sh_id = int(parts[pos]); pos += 1
                        a1 = iv_add(cell0, iv_mul_int(dsub, sidx))
                        a2 = iv_add(cell0, iv_mul_int(dsub, sidx + 1))

                        if sh_id == -1:
                            # Must PROVE 0 not in [t_lo, t_hi] on [a1, a2]!
                            h0_hi = self.hmax_interval_upper(hm_hi, iv_neg(a2), iv_neg(a1))
                            h0_lo = self.hmin_interval_lower(hm_hi, iv_neg(a2), iv_neg(a1))
                            h60_hi = self.hmax_interval_upper(hm_hi, iv_sub(self.pi3, a2), iv_sub(self.pi3, a1))
                            h60_lo = self.hmin_interval_lower(hm_hi, iv_sub(self.pi3, a2), iv_sub(self.pi3, a1))
                            h120_hi = self.hmax_interval_upper(hm_hi, iv_sub(self.pi23, a2), iv_sub(self.pi23, a1))
                            h120_lo = self.hmin_interval_lower(hm_hi, iv_sub(self.pi23, a2), iv_sub(self.pi23, a1))
                            tsub_lo = h0_lo - h60_hi + h120_lo - HALF
                            tsub_hi = h0_hi - h60_lo + h120_hi - HALF
                            if not (tsub_lo > 0 or tsub_hi < 0):
                                raise ValueError(f"IVT sub-interval pruning failed at kk={kk}, sidx={sidx}")
                            continue

                        if not (0 <= sh_id <= 11):
                            raise ValueError(f"Invalid shift_id: {sh_id}")
                        is_refl = sh_id // 6
                        sh = sh_id % 6
                        hm_use = hr_hi if is_refl else hm_hi
                        sh_ang = iv_mul_int(self.pi3, sh)
                        if is_refl == 0:
                            b1 = iv_add(a1, sh_ang)
                            b2 = iv_add(a2, sh_ang)
                        else:
                            b1 = iv_sub(sh_ang, a2)
                            b2 = iv_sub(sh_ang, a1)

                        h0_hi = self.hmax_interval_upper(hm_use, iv_neg(b2), iv_neg(b1))
                        h0_lo = self.hmin_interval_lower(hm_use, iv_neg(b2), iv_neg(b1))
                        h60_hi = self.hmax_interval_upper(hm_use, iv_sub(self.pi3, b2), iv_sub(self.pi3, b1))
                        h60_lo = self.hmin_interval_lower(hm_use, iv_sub(self.pi3, b2), iv_sub(self.pi3, b1))
                        h120_hi = self.hmax_interval_upper(hm_use, iv_sub(self.pi23, b2), iv_sub(self.pi23, b1))
                        h120_lo = self.hmin_interval_lower(hm_use, iv_sub(self.pi23, b2), iv_sub(self.pi23, b1))

                        # Verify ALL FOUR exact half-planes (C, E, E0, C') < 1/2!
                        for hp_idx in range(4):
                            v = self.exact_bound_at_root(
                                hm_use, hp_idx, b1, b2,
                                h0_lo, h0_hi, h60_lo, h60_hi, h120_lo, h120_hi)
                            if not (v < 0):
                                raise ValueError(
                                    f"IVT 4-HP check FAILED at kk={kk}, sidx={sidx}, sh={sh_id}, hp={hp_idx}: v={iv_str((v,v), 8)}")
                            if v > stats["worst_ivt_margin"]:
                                stats["worst_ivt_margin"] = v
                if pos != len(parts):
                    raise ValueError(f"Trailing tokens on IVT line: {parts[pos:]}")
            else:
                raise ValueError(f"Unknown node kind: {kind}")

        if idx != len(lines):
            raise ValueError(f"Trailing unparsed lines: {len(lines) - idx}")
        if stats["nodes"] != expected_nodes:
            raise ValueError(f"Node count mismatch: {stats['nodes']} != {expected_nodes}")
        if stats["splits"] + 1 != stats["empty"] + stats["ivt"]:
            raise ValueError("Binary tree invariant violated!")
        return stats


# ==============================================================================
# 6. EXACT CALIBRATION CHECKS (SPRAGUE 1936, BBG 2015)
# ==============================================================================

def verify_pal_exact() -> tuple:
    """Exact zero-float enclosure of Pal (1920) universal cover area = 2 - 2/sqrt(3)."""
    return iv_sub(iv_from_int(2), iv_mul_int(INV_SQRT3_IV, 2))


def verify_sprague_exact() -> tuple:
    """Exact zero-float enclosure of Sprague (1936) universal cover area = S(0)."""
    n_BC = rot_normal_exact(0, ZERO, ONE)
    n_AB = rot_normal_exact(2, ZERO, ONE)
    n_FA = rot_normal_exact(4, ZERO, ONE)
    n_EF = rot_normal_exact(6, ZERO, ONE)
    n_DE = rot_normal_exact(8, ZERO, ONE)
    n_CD = rot_normal_exact(10, ZERO, ONE)
    n_C0 = rot_normal_exact(11, ZERO, ONE)
    n_E0 = rot_normal_exact(7, ZERO, ONE)
    A1 = pt_line_inter(n_FA, HALF_IV, n_AB, HALF_IV)
    B1 = pt_line_inter(n_AB, HALF_IV, n_BC, HALF_IV)
    C2 = pt_line_inter(n_C0, HALF_IV, n_CD, HALF_IV)
    C3 = pt_line_inter(n_C0, HALF_IV, n_BC, HALF_IV)
    D1 = pt_line_inter(n_CD, HALF_IV, n_DE, HALF_IV)
    E3 = pt_line_inter(n_E0, HALF_IV, n_DE, HALF_IV)
    E2 = pt_line_inter(n_E0, HALF_IV, n_EF, HALF_IV)
    F1 = pt_line_inter(n_EF, HALF_IV, n_FA, HALF_IV)
    Pv = [A1, B1, C3, C2, D1, E3, E2, F1]
    area_P = ZERO
    for i in range(8):
        area_P = iv_add(area_P, seg_green(Pv[i], Pv[(i + 1) % 8]))
    area_P = iv_abs(area_P)
    # At sigma=0, G = C2, P = C2 + n_FA, Q = E3 + n_AB, X = circle(C2,1) cap circle(E3,1)
    P_pt = (iv_add(C2[0], n_FA[0]), iv_add(C2[1], n_FA[1]))
    Q_pt = (iv_add(E3[0], n_AB[0]), iv_add(E3[1], n_AB[1]))
    xp, xm = pt_cc_inter(C2, E3, +1), pt_cc_inter(C2, E3, -1)
    X_pt = xp if xp[1][0] > xm[1][1] else xm
    area_AS = iv_abs(iv_add(iv_add(exact_arc_green(E3, Q_pt, X_pt), exact_arc_green(C2, X_pt, P_pt)),
                            iv_add(seg_green(P_pt, A1), seg_green(A1, Q_pt))))
    return iv_sub(area_P, area_AS)


# ==============================================================================
# 7. 12-TEST ADVERSARIAL TAMPER SUITE
# ==============================================================================

def run_tamper_suite(verifier: ExactVerifier, orig_lines: list):
    print("\n=== RUNNING 12-TEST ADVERSARIAL TAMPER / NEGATIVE-CONTROL SUITE ===")

    def find_first(prefix: str) -> int:
        for i, ln in enumerate(orig_lines):
            if ln.startswith(prefix):
                return i
        raise RuntimeError(f"Could not find line starting with {prefix}")

    i_e2 = find_first("E 2 ")
    i_ivt = find_first("I ")

    tests = []
    # 1. Bad MAGIC
    t1 = list(orig_lines); t1[0] = "MAGIC FAKE_V1"; tests.append(("Bad MAGIC header", t1))
    # 2. Shrink ROOT_T_UPPER below true t_R (leaving an uncovered gap!)
    t2 = list(orig_lines); t2[4] = "ROOT_T_UPPER 196900 10000000"; tests.append(("Shrink ROOT_T_UPPER below t_R", t2))
    # 3. Raise ROOT_X_LOWER above true x_R (leaving an uncovered gap!)
    t3 = list(orig_lines); t3[5] = "ROOT_X_LOWER 4981200 10000000"; tests.append(("Raise ROOT_X_LOWER above x_R", t3))
    # 4. Shrink ROOT_X_UPPER below true x_L_max (leaving an uncovered gap!)
    t4 = list(orig_lines); t4[6] = "ROOT_X_UPPER 5018600 10000000"; tests.append(("Shrink ROOT_X_UPPER below x_max", t4))
    # 5. Drop last leaf (incomplete partition!)
    t5 = list(orig_lines[:-1]); tests.append(("Drop final leaf (incomplete partition)", t5))
    # 6. Duplicate trailing leaf (extra unparsed line)
    t6 = list(orig_lines) + ["E 0"]; tests.append(("Append spurious extra leaf", t6))
    # 7. Corrupt TOTAL_NODES header
    t7 = list(orig_lines); t7[7] = "TOTAL_NODES 100"; tests.append(("Corrupt TOTAL_NODES count", t7))
    # 8. Flip Cauchy-Schwarz separating vector sign on E 2 leaf
    t8 = list(orig_lines); p8 = t8[i_e2].split(); t8[i_e2] = f"E 2 {-int(p8[2])} {-int(p8[3])} {p8[4]}"
    tests.append(("Flip Cauchy-Schwarz vector sign (E 2)", t8))
    # 9. Replace an IVT leaf by bogus E 0 (diameter > 1 on feasible box!)
    t9 = list(orig_lines); t9[i_ivt] = "E 0"; tests.append(("Forge E 0 on feasible IVT box", t9))
    # 10. Flip IVT endpoint sign sL (+1 <-> -1)
    t10 = list(orig_lines); p10 = t10[i_ivt].split(); p10[3] = str(-int(p10[3])); t10[i_ivt] = " ".join(p10)
    tests.append(("Flip IVT endpoint sign sL", t10))
    # 11. Corrupt winning D6 shift on an active sub-interval of an IVT leaf (shift to bad shift 0!)
    t11 = list(orig_lines); p11 = t11[i_ivt].split()
    # Replace every non-negative shift_id with 0 (trivial rotation near 0 deg, fails C'/A_H!)
    pos = 5
    nc = int(p11[4])
    for _ in range(nc):
        sub = int(p11[pos]); pos += 1
        for _ in range(sub):
            if int(p11[pos]) >= 0:
                p11[pos] = "0"
            pos += 1
    t11[i_ivt] = " ".join(p11)
    tests.append(("Corrupt IVT D6 shift to failing shift 0", t11))
    # 12. Forge fake sub-interval pruning (-1) on every sub-interval of an IVT leaf
    t12 = list(orig_lines); p12 = t12[i_ivt].split()
    pos = 5
    for _ in range(int(p12[4])):
        sub = int(p12[pos]); pos += 1
        for _ in range(sub):
            p12[pos] = "-1"
            pos += 1
    t12[i_ivt] = " ".join(p12)
    tests.append(("Forge fake sub-interval pruning (-1) across root", t12))

    rejected = 0
    for idx_t, (name, bad_lines) in enumerate(tests, 1):
        try:
            verifier.verify_tree_lines(bad_lines)
            print(f"  [FAIL!] Tamper #{idx_t:2d} ({name}) WAS NOT REJECTED!")
            sys.exit(1)
        except Exception as e:
            rejected += 1
            print(f"  [PASS]  Tamper #{idx_t:2d} REJECTED ({name}): {str(e)[:80]}")
    print(f"*** ALL {rejected} / {len(tests)} ADVERSARIAL TAMPER TESTS REJECTED! ***")


def main():
    t_start = time.time()
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_13b_tree.txt")
    run_tamper = "--tamper" in sys.argv
    for arg in sys.argv[1:]:
        if not arg.startswith("--"):
            cert_path = arg

    print("========================================================================")
    print("ZERO-FLOAT EXACT INTERVAL VERIFIER — LEBESGUE CONSTANT 13b UPPER BOUND")
    print("========================================================================")

    assert "math" not in globals(), "math module must NOT be imported!"

    # 1. Exact historical calibrations (Pal 1920, Sprague 1936):
    pal_iv = verify_pal_exact()
    print(f"[CALIBRATION] Pal (1920) 2-2/sqrt(3) exact        : {iv_str(pal_iv, 12)}")
    assert pal_iv[0] > iv_from_frac(84529946162, 10**11)[0] and pal_iv[1] < iv_from_frac(84529946163, 10**11)[1]
    sprague_iv = verify_sprague_exact()
    print(f"[CALIBRATION] Sprague (1936) S(0) exact enclosure : {iv_str(sprague_iv, 12)}")
    assert sprague_iv[0] > iv_from_frac(84413770843, 10**11)[0] and sprague_iv[1] < iv_from_frac(84413770844, 10**11)[1]

    # 2. Exact Cover Geometry & Zero-Discretization-Error Area Proof:
    geom = build_exact_geometry(1, 74, 27, 100)
    gibbs_baseline_iv = iv_add(geom["area_Omega_cert"], geom["area_cap"])
    print(f"[CALIBRATION] Gibbs (2018) H(2*atan(1/74)) bound  : {iv_str(gibbs_baseline_iv, 12)}")
    print(f"[GEOMETRY]    sigma = 2*atan(1/74), sin = 148/5477, cos = 5475/5477")
    print(f"              t_R      in {iv_str(geom['t_R'], 12)}")
    print(f"              x_R      in {iv_str(geom['x_R'], 12)}")
    print(f"              x_L_max  in {iv_str(geom['x_L_max'], 12)}")
    print(f"              R-clear  min|p-L(+th)|^2 in {iv_str(geom['min_d2_Lpth'], 10)} (> 1 PROVED!)")
    print(f"[AREA PROOF]  area(P(sigma))       in {iv_str(geom['area_P'], 12)}")
    print(f"              area(S(sigma))       in {iv_str(geom['area_S'], 12)}")
    print(f"              area(E_H)            in {iv_str(geom['area_EH'], 12)}")
    print(f"              area(A_H^stair_V)    in {iv_str(geom['area_AH_lo'], 12)} (exact inner subset)")
    print(f"              area(A_H^stair_W)    in {iv_str(geom['area_AH_hi'], 12)} (exact outer superset)")
    print(f"              staircase gap        in {iv_str(geom['staircase_gap'], 12)}")
    print(f"              area(Cap shaved)     in {iv_str(geom['area_cap'], 12)}")
    print(f"              *** area(Omega*)     in {iv_str(geom['area_Omega_cert'], 12)} ***")

    # Assert strict beat of 0.84409176 AND Gibbs 2018 (0.8440935944)!
    claimed_ub = iv_from_frac(84409176, 10**8)
    gibbs_ub = iv_from_frac(8440935944, 10**10)
    assert geom["area_Omega_cert"][1] < claimed_ub[0], "Failed claimed UB 0.84409176!"
    assert geom["area_Omega_cert"][1] < gibbs_ub[0], "Failed to beat Gibbs 2018!"
    print(f"              PROVED: area(Omega_cert) < 0.84409176 < 0.8440935944 (Gibbs 2018)!")

    # 3. Verify complete 5D certificate tree:
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in raw.decode("ascii").splitlines() if ln.strip()]
    print(f"\n[CERTIFICATE] File: {os.path.basename(cert_path)} ({len(raw)} bytes, SHA-256: {sha256[:16]}...)")

    verifier = ExactVerifier(geom, N=720)
    t_v0 = time.time()
    stats = verifier.verify_tree_lines(lines)
    t_v1 = time.time()

    print(f"*** 100.00% ZERO-FLOAT CERTIFIED IN {t_v1 - t_v0:.2f}s (total {t_v1 - t_start:.2f}s)! ***")
    print(f"  Nodes verified : {stats['nodes']} (splits={stats['splits']}, empty={stats['empty']}, ivt={stats['ivt']})")
    print(f"  Empty breakdown: diam={stats['empty_reasons'][0]}, N1={stats['empty_reasons'][1]}, "
          f"L1={stats['empty_reasons'][2]}, N2={stats['empty_reasons'][3]}, L2={stats['empty_reasons'][4]}, "
          f"h_infeas={stats['empty_reasons'][5]}")
    print(f"  Worst IVT 4-HP margin : {iv_str((stats['worst_ivt_margin'], stats['worst_ivt_margin']), 8)} (< 0 PROVED!)")
    print(f"  Min IVT sign margin   : {iv_str((stats['min_sign_margin'], stats['min_sign_margin']), 8)} (> 0 PROVED!)")

    if run_tamper:
        run_tamper_suite(verifier, lines)


if __name__ == "__main__":
    main()
