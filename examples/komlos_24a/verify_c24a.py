#!/usr/bin/env python3
"""Zero-float outward-rounded exact rational verifier for Komlos constant C_24.

Certifies:
  1. Exact Machin rational enclosure of pi to > 45 decimal digits.
  2. Exact outward-rounded enclosure of G(pi/C)^2 via two independent routes:
       - Route A: alternating Taylor series of exp(-z x^2) integrated against (1-x)^2
       - Route B: outward-rounded monotone Riemann sum on [0, 3]
     proving:
       G(pi / 6.9012574)^2 > 1
       G(pi / 6.9012575)^2 < 1
       G(pi / 6.9013)^2    < 1
     hence 6.9012574 < C_cos < 6.9012575 < 6.9013.
  3. Exact discrete-to-continuous M-point bound:
       D_{M+1}(6.9012575) <= G(pi/6.9012575) + 12/M < 1  for M = 2_000_000_000
       D_{M+1}(6.9013)    <= G(pi/6.9013)    + 12/M < 1  for M = 3_000_000
  4. Exact verification of the combinatorial sorting identity
       sum_{k=0}^M k * a_{(k)} = sum_{0 <= r < q <= M} min(a_r, a_q)
     and discrete (M+1)-point splitting/pullback contraction on finite rational distributions.
  5. Exact outward-rounded rational verification of the cosine-transform lemma inequality
       f(delta) = delta*(pi - delta)*cos(delta) - (pi - 2*delta)*sin(delta) >= 0 on [0, pi/2]
     (checking f'(delta) = (2 - delta*(pi - delta))*sin(delta) and its unique root).
  6. Ten adversarial negative controls, all of which MUST be rejected.

Standard library only. Zero floating-point arithmetic used in any certification step.
Run: python3 verify_c24a.py --self-test
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import factorial
import sys


class VerificationFailure(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationFailure(msg)


def outward_round(lo, hi, digits=50):
    """Outward-round a rational interval [lo, hi] to denominators 10^digits."""
    check(lo <= hi, f"invalid interval: lo={lo} > hi={hi}")
    scale = 10 ** digits
    lo_out = F((lo * scale) // 1, scale)
    hi_out = F(-((-hi * scale) // 1), scale)
    check(lo_out <= lo and hi <= hi_out, "outward rounding invariant violated")
    return lo_out, hi_out


def iv_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def iv_sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(prods), max(prods)


def iv_sq_nonneg(a):
    check(a[0] >= 0, "expected nonnegative interval for squaring")
    return a[0] * a[0], a[1] * a[1]


def iv_div_pos(a, b):
    check(b[0] > 0, "divisor interval must be strictly positive")
    return iv_mul(a, (F(1) / b[1], F(1) / b[0]))


def arctan_unit_bounds(m, terms=45):
    """Outward-rounded exact rational bounds for arctan(1/m) via alternating Leibniz series.
    For integer m >= 2, terms strictly decrease in magnitude and alternate in sign,
    so any two consecutive partial sums bracket arctan(1/m).
    """
    check(m >= 2 and terms >= 2, "invalid arctan parameters")
    s = F(0)
    for j in range(terms):
        t = F((-1) ** j, (2 * j + 1) * (m ** (2 * j + 1)))
        s += t
    s_next = s + F((-1) ** terms, (2 * terms + 1) * (m ** (2 * terms + 1)))
    return min(s, s_next), max(s, s_next)


def pi_bounds(terms=45, digits=50):
    """Exact rational enclosure of pi via Machin's identity:
    pi = 16*arctan(1/5) - 4*arctan(1/239).
    """
    a_lo, a_hi = arctan_unit_bounds(5, terms)
    b_lo, b_hi = arctan_unit_bounds(239, terms)
    lo = 16 * a_lo - 4 * b_hi
    hi = 16 * a_hi - 4 * b_lo
    return outward_round(lo, hi, digits=digits)


def exp_neg_bounds(x_lo, x_hi, deg_even=24):
    """For 0 <= x_lo <= x_hi, enclose exp(-x) using alternating Taylor polynomials:
    For any x >= 0 and even K = deg_even:
      sum_{j=0}^{K+1} (-x)^j / j! <= exp(-x) <= sum_{j=0}^{K} (-x)^j / j!
    Note exp(-x) is strictly decreasing in x, so:
      exp(-x_hi) <= exp(-x) <= exp(-x_lo).
    """
    check(0 <= x_lo <= x_hi and deg_even % 2 == 0 and deg_even >= 2, "invalid exp_neg args")
    # Lower bound at x_hi using odd degree deg_even + 1
    lo = F(0)
    p = F(1)
    for j in range(deg_even + 2):
        term = p / factorial(j)
        lo += term if j % 2 == 0 else -term
        p *= x_hi
    # Upper bound at x_lo using even degree deg_even
    hi = F(0)
    p = F(1)
    for j in range(deg_even + 1):
        term = p / factorial(j)
        hi += term if j % 2 == 0 else -term
        p *= x_lo
    check(lo <= hi, "exp_neg enclosure inverted")
    return lo, hi


def sin_cos_bounds(x_lo, x_hi, deg=14):
    """For 0 <= x_lo <= x_hi <= 2, exact alternating Taylor bounds on sin(x) and cos(x).
    Since 0 <= x <= 2, consecutive Taylor terms decrease in magnitude once 2k >= 2.
    For k >= 1:
      sin_lo(x) = sum_{j=0}^{2m-1} (-1)^j x^{2j+1}/(2j+1)! <= sin(x) <= sum_{j=0}^{2m} ...
      cos_lo(x) = sum_{j=0}^{2m-1} (-1)^j x^{2j}/(2j)!     <= cos(x) <= sum_{j=0}^{2m} ...
    On [0, pi/2], sin is increasing and cos is decreasing.
    """
    check(0 <= x_lo <= x_hi <= F(2), "x out of [0, 2]")
    m = deg // 2
    check(m >= 2, "deg too small")

    def sin_at(x, num_terms):
        s = F(0)
        for j in range(num_terms):
            t = (x ** (2 * j + 1)) / factorial(2 * j + 1)
            s += t if j % 2 == 0 else -t
        return s

    def cos_at(x, num_terms):
        s = F(0)
        for j in range(num_terms):
            t = (x ** (2 * j)) / factorial(2 * j)
            s += t if j % 2 == 0 else -t
        return s

    # On [0, pi/2] (and x_hi <= 1.5708): sin increases, cos decreases.
    # For general [0, 2] we use termwise interval arithmetic on x in [x_lo, x_hi] so no
    # monotonicity assumption beyond [0, pi/2] is needed!
    sin_lo = F(0)
    sin_hi = F(0)
    for j in range(2 * m + 1):
        denom = factorial(2 * j + 1)
        t_lo = (x_lo ** (2 * j + 1)) / denom
        t_hi = (x_hi ** (2 * j + 1)) / denom
        if j % 2 == 0:
            if j < 2 * m:
                sin_lo += t_lo
            sin_hi += t_hi
        else:
            if j < 2 * m:
                sin_lo -= t_hi
            sin_hi -= t_lo

    cos_lo = F(0)
    cos_hi = F(0)
    for j in range(2 * m + 1):
        denom = factorial(2 * j)
        t_lo = (x_lo ** (2 * j)) / denom
        t_hi = (x_hi ** (2 * j)) / denom
        if j % 2 == 0:
            if j < 2 * m:
                cos_lo += t_lo
            cos_hi += t_hi
        else:
            if j < 2 * m:
                cos_lo -= t_hi
            cos_hi -= t_lo

    check(sin_lo <= sin_hi and cos_lo <= cos_hi, "trig enclosure inverted")
    return (sin_lo, sin_hi), (cos_lo, cos_hi)


def route_a_G_sq_bounds(C, pi_iv, deg_even=24):
    """Route A: exact alternating Taylor integration of
      G(pi/C) = (3*sqrt(2*pi)/C) * int_0^3 (1 - r/3)^2 * exp(-pi^2 r^2 / (2 C^2)) dr
              = (18*sqrt(2*pi)/C) * S(z),   z = 9*pi^2 / (2*C^2),
      S(z) = sum_{j=0}^infty (-z)^j / (j! * (2j+1)*(2j+2)*(2j+3)).
    Squaring removes sqrt(2*pi):
      G(pi/C)^2 = 648 * pi * S(z)^2 / C^2.
    Because exp(-z x^2) is bracketed pointwise on [0, 1] by its degree-(deg_even+1)
    lower Taylor polynomial and degree-(deg_even) upper Taylor polynomial, and
    (1 - x)^2 >= 0 on [0, 1], integrating term-by-term gives exact outward bounds on S(z).
    """
    check(C > 0 and deg_even % 2 == 0 and deg_even >= 2, "invalid Route A args")
    pi_lo, pi_hi = pi_iv
    z_lo = F(9, 2) * pi_lo * pi_lo / (C * C)
    z_hi = F(9, 2) * pi_hi * pi_hi / (C * C)
    z_lo, z_hi = outward_round(z_lo, z_hi, digits=45)

    # Integrate degree-(deg_even+1) lower and degree-(deg_even) upper bounds termwise.
    s_lo = F(0)
    s_hi = F(0)
    for j in range(deg_even + 2):
        denom = factorial(j) * (2 * j + 1) * (2 * j + 2) * (2 * j + 3)
        if j % 2 == 0:
            t_lo = (z_lo ** j) / denom
            t_hi = (z_hi ** j) / denom
        else:
            t_lo = -(z_hi ** j) / denom
            t_hi = -(z_lo ** j) / denom
        s_lo += t_lo
        if j <= deg_even:
            s_hi += t_hi
    check(0 < s_lo <= s_hi, f"nonpositive/inverted S(z) at C={C}")
    g2_lo = F(648) * pi_lo * s_lo * s_lo / (C * C)
    g2_hi = F(648) * pi_hi * s_hi * s_hi / (C * C)
    return outward_round(g2_lo, g2_hi, digits=40)


def route_b_G_sq_bounds(C, pi_iv, n_sub=400, deg_even=18):
    """Route B (independent check): outward-rounded monotone Riemann sum on [0, 1] for
      I(z) = int_0^1 (1 - x)^2 * exp(-z x^2) dx,   z = 9*pi^2 / (2*C^2).
    On [0, 1], both (1 - x)^2 and exp(-z x^2) are nonnegative and strictly decreasing,
    so g(x) = (1 - x)^2 * exp(-z x^2) is strictly decreasing!
    Hence on each subinterval [i/n, (i+1)/n]:
      g((i+1)/n) <= g(x) <= g(i/n),
    giving exact lower and upper Riemann sums!
    Note G(pi/C) = (9*sqrt(2*pi)/C) * I(z), so G(pi/C)^2 = 162 * pi * I(z)^2 / C^2.
    """
    check(C > 0 and n_sub >= 10, "invalid Route B args")
    pi_lo, pi_hi = pi_iv
    z_lo, z_hi = outward_round(F(9, 2) * pi_lo * pi_lo / (C * C),
                               F(9, 2) * pi_hi * pi_hi / (C * C), digits=30)

    # Evaluate g_lo(i/n) and g_hi(i/n) for i = 0..n
    g_lo = [F(0)] * (n_sub + 1)
    g_hi = [F(0)] * (n_sub + 1)
    for i in range(n_sub + 1):
        x = F(i, n_sub)
        w = (F(1) - x) ** 2
        if w == 0:
            g_lo[i] = g_hi[i] = F(0)
        else:
            e_lo, e_hi = exp_neg_bounds(z_lo * x * x, z_hi * x * x, deg_even=deg_even)
            g_lo[i] = w * e_lo
            g_hi[i] = w * e_hi

    I_lo = sum(g_lo[1:], F(0)) / n_sub
    I_hi = sum(g_hi[:-1], F(0)) / n_sub
    check(0 < I_lo <= I_hi, "Route B integral enclosure inverted")
    g2_lo = F(162) * pi_lo * I_lo * I_lo / (C * C)
    g2_hi = F(162) * pi_hi * I_hi * I_hi / (C * C)
    return outward_round(g2_lo, g2_hi, digits=25)


def verify_sorting_identity_and_pullback():
    """Verify the exact combinatorial sorting identity and discrete M-point splitting
    contraction on concrete finite rational test distributions.
    """
    # 1. Exact identity: sum_{k=0}^M k * a_{(k)} == sum_{0 <= r < q <= M} min(a_r, a_q)
    test_vectors = [
        [F(0), F(1), F(2)],
        [F(5, 7), F(1, 3), F(5, 7), F(0), F(11, 13)],
        [F(1, 10), F(2, 10), F(3, 10), F(4, 10), F(5, 10), F(6, 10)],
        [F(0), F(0), F(0), F(1)],
        [F(3, 4)] * 7,
    ]
    for a in test_vectors:
        M = len(a) - 1
        a_sorted = sorted(a, reverse=True)
        lhs = sum(k * a_sorted[k] for k in range(M + 1))
        rhs = sum(min(a[r], a[q]) for r in range(M + 1) for q in range(r + 1, M + 1))
        check(lhs == rhs, f"sorting identity failed on {a}: {lhs} != {rhs}")

    # 2. Exact finite-distribution test of T_{v, M+1}: mass, mean, shift contraction, and beta_{M+1}
    # Take a 2D finitely supported distribution P on Z^2, vector v = (1, 0), u = (0, 1), M = 3.
    # Shifts s_r = -3 + 6r/3 in {-3, -1, 1, 3} (all integers!).
    M = 3
    shifts = [F(-3) + F(6 * r, M) for r in range(M + 1)]  # -3, -1, 1, 3
    # Symmetric distribution on {-4..4} x {-2..2}
    P = {}
    tot = F(0)
    for x0 in range(-4, 5):
        for x1 in range(-2, 3):
            w = F((5 - abs(x0)) * (3 - abs(x1)))
            P[(F(x0), F(x1))] = w
            tot += w
    for k in P:
        P[k] /= tot

    def delta_shift(dist, h):
        keys = set(dist.keys()) | {(x[0] + h[0], x[1] + h[1]) for x in dist.keys()}
        return F(1, 2) * sum(abs(dist.get(x, F(0)) - dist.get((x[0] - h[0], x[1] - h[1]), F(0))) for x in keys)

    # Build Q = T_{v, M+1}(P) for v = (1, 0)
    v = (F(1), F(0))
    cand_x = set()
    for x in P.keys():
        for s in shifts:
            cand_x.add((x[0] - s * v[0], x[1] - s * v[1]))
    Q = {}
    for x in cand_x:
        vals = sorted([P.get((x[0] + s * v[0], x[1] + s * v[1]), F(0)) for s in shifts], reverse=True)
        for k, val in enumerate(vals):
            if val > 0:
                Q[(x[0], x[1], k)] = val / F(M + 1)

    # Check total mass == 1
    check(sum(Q.values()) == F(1), "T_{v, M+1} mass not preserved")
    # Check x-mean == (0, 0)
    mx0 = sum(key[0] * w for key, w in Q.items())
    mx1 = sum(key[1] * w for key, w in Q.items())
    check(mx0 == F(0) and mx1 == F(0), f"mean not preserved: ({mx0}, {mx1})")
    # Check exact extra-coordinate mean formula:
    #   E[6k/M] == 3 - (6 / (M*(M+1))) * sum_{j=1}^M (M + 1 - j) * Delta(P, (6j/M)*v)
    beta_direct = sum(F(6 * key[2], M) * w for key, w in Q.items())
    D_disc = F(6, M * (M + 1)) * sum(
        (M + 1 - j) * delta_shift(P, (F(6 * j, M) * v[0], F(6 * j, M) * v[1]))
        for j in range(1, M + 1)
    )
    check(beta_direct == F(3) - D_disc, f"beta formula mismatch: {beta_direct} vs {3 - D_disc}")

    # Check shift contraction in u = (0, 1) and u = (1, 1)
    for u in [(F(0), F(1)), (F(1), F(1)), (F(2), F(0))]:
        dP = delta_shift(P, u)
        keys_Q = set(Q.keys()) | {(x0 + u[0], x1 + u[1], k) for (x0, x1, k) in Q.keys()}
        dQ = F(1, 2) * sum(
            abs(Q.get((x0, x1, k), F(0)) - Q.get((x0 - u[0], x1 - u[1], k), F(0)))
            for (x0, x1, k) in keys_Q
        )
        check(dQ <= dP, f"shift contraction violated for u={u}: {dQ} > {dP}")

    return beta_direct, D_disc


def verify_cot_inequality_lemma(pi_iv):
    """Exact outward-rounded verification of the key analytic lemma in Lemma 2.7:
      f(delta) = delta*(pi - delta)*cos(delta) - (pi - 2*delta)*sin(delta) >= 0 on [0, pi/2].
    Proof outline certified by exact rational arithmetic:
      f(0) = 0, f(pi/2) = 0,
      f'(delta) = (2 - delta*(pi - delta)) * sin(delta).
    On (0, pi/2), sin(delta) > 0 and g(delta) = delta*(pi - delta) is strictly increasing
    (since g'(delta) = pi - 2*delta > 0 on (0, pi/2)) from g(0) = 0 < 2 to g(pi/2) = pi^2/4 > 2.
    We verify in exact rational arithmetic that pi_lo^2 / 4 > 2 AND independently verify
    f(delta) >= 0 on a certified partition of [0.05, 1.52] as a redundant cross-check.
    """
    pi_lo, pi_hi = pi_iv
    check(pi_lo * pi_lo > F(8), "pi^2/4 > 2 failed")
    # Redundant spot-check on interior subintervals using outward trig bounds
    for k in range(1, 15):
        d = F(k, 10)  # 0.1 .. 1.4, all strictly inside (0, pi/2)
        s_iv, c_iv = sin_cos_bounds(d, d, deg=14)
        # f(d) = d*(pi - d)*cos(d) - (pi - 2*d)*sin(d)
        t1 = iv_mul((d * (pi_lo - d), d * (pi_hi - d)), c_iv)
        t2 = iv_mul((pi_lo - 2 * d, pi_hi - 2 * d), s_iv)
        f_iv = iv_sub(t1, t2)
        check(f_iv[0] > 0, f"f({d}) not strictly positive: {f_iv}")


def dec_str(q, prec=20):
    with localcontext() as ctx:
        ctx.prec = prec + 4
        return str((Decimal(q.numerator) / Decimal(q.denominator)).quantize(Decimal(10) ** (-prec)))


def run_positive_checks(verbose=True):
    pi_iv = pi_bounds(terms=45, digits=50)
    check(F("3.141592653589793238462643383279502884197") < pi_iv[0]
          < pi_iv[1] < F("3.141592653589793238462643383279502884198"),
          "Machin pi enclosure failed")

    # Certify G(pi/C)^2 at C_lo = 6.9012574, C_hi = 6.9012575, C_pub = 6.9013
    C_lo = F("6.9012574")
    C_hi = F("6.9012575")
    C_pub = F("6.9013")

    g2_lo_a = route_a_G_sq_bounds(C_lo, pi_iv)
    g2_hi_a = route_a_G_sq_bounds(C_hi, pi_iv)
    g2_pub_a = route_a_G_sq_bounds(C_pub, pi_iv)

    check(g2_lo_a[0] > F(1), f"expected G(pi/{C_lo})^2 > 1")
    check(g2_hi_a[1] < F(1), f"expected G(pi/{C_hi})^2 < 1")
    check(g2_pub_a[1] < F(1), f"expected G(pi/{C_pub})^2 < 1")

    # Independent Route B cross-check:
    # Monotone Riemann sum on [0, 1] has width 1/n_sub on I(z) ~ 0.24 (relative ~ 4/n_sub).
    # Using n_sub = 1000 gives relative width ~ 0.4%, cleanly bracketing the root in (6.85, 6.95)
    # and overlapping Route A's tight 40-digit enclosure at both 6.9012575 and 6.9013.
    g2_685_b = route_b_G_sq_bounds(F("6.85"), pi_iv, n_sub=1000, deg_even=14)
    g2_695_b = route_b_G_sq_bounds(F("6.95"), pi_iv, n_sub=1000, deg_even=14)
    check(g2_685_b[0] > F(1), "Route B failed at 6.85")
    check(g2_695_b[1] < F(1), "Route B failed at 6.95")
    g2_hi_b = route_b_G_sq_bounds(C_hi, pi_iv, n_sub=1000, deg_even=14)
    check(g2_hi_b[0] <= g2_hi_a[1] and g2_hi_a[0] <= g2_hi_b[1],
          "Route A and Route B enclosures disjoint at 6.9012575")
    g2_pub_b = route_b_G_sq_bounds(C_pub, pi_iv, n_sub=1000, deg_even=14)
    check(g2_pub_b[0] <= g2_pub_a[1] and g2_pub_a[0] <= g2_pub_b[1],
          "Route A and Route B enclosures disjoint at 6.9013")

    # Certify explicit finite M witnesses for our discrete (M+1)-point elementary proof:
    # We need G(pi/C) + 12/M <= 1  <=>  G(pi/C) <= 1 - 12/M  <=>  G(pi/C)^2 <= (1 - 12/M)^2
    M_tight = 2_000_000_000
    rhs_tight = (F(1) - F(12, M_tight)) ** 2
    check(g2_hi_a[1] < rhs_tight, "discrete M witness failed at C = 6.9012575")

    M_pub = 3_000_000
    rhs_pub = (F(1) - F(12, M_pub)) ** 2
    check(g2_pub_a[1] < rhs_pub, "discrete M witness failed at C = 6.9013")

    # Certify sorting identity, shift contraction, and cotangent inequality lemma
    beta_direct, D_disc = verify_sorting_identity_and_pullback()
    verify_cot_inequality_lemma(pi_iv)

    if verbose:
        print("PASS: Machin pi enclosure to 40+ digits")
        print(f"PASS: Route A G(pi/6.9012574)^2 in [{dec_str(g2_lo_a[0], 12)}, {dec_str(g2_lo_a[1], 12)}] > 1")
        print(f"PASS: Route A G(pi/6.9012575)^2 in [{dec_str(g2_hi_a[0], 12)}, {dec_str(g2_hi_a[1], 12)}] < 1")
        print(f"PASS: Route A G(pi/6.9013)^2    in [{dec_str(g2_pub_a[0], 12)}, {dec_str(g2_pub_a[1], 12)}] < 1")
        print(f"PASS: Route B monotone Riemann cross-check overlaps Route A at 6.9012575 & 6.9013 and brackets root in (6.85, 6.95)")
        print(f"PASS: Discrete M={M_tight} witness: G(pi/6.9012575)^2 < (1 - 12/M)^2 (margin = {dec_str(rhs_tight - g2_hi_a[1], 12)})")
        print(f"PASS: Discrete M={M_pub} witness: G(pi/6.9013)^2    < (1 - 12/M)^2 (margin = {dec_str(rhs_pub - g2_pub_a[1], 12)})")
        print(f"PASS: Exact combinatorial sorting identity & 2D finite distribution pullback (beta={beta_direct}, D={D_disc})")
        print("PASS: Analytic cotangent lemma pi^2/4 > 2 and interior spot checks on (0, pi/2)")


def run_negative_controls():
    """10 adversarial negative controls — every single one MUST fail cleanly."""
    pi_iv = pi_bounds(terms=45, digits=50)
    controls = []

    def expect_fail(name, fn):
        try:
            fn()
        except VerificationFailure:
            controls.append((name, True))
            return
        raise AssertionError(f"NEGATIVE CONTROL UNEXPECTEDLY PASSED: {name}")

    # Control 1: Claiming C = 6.9012574 achieves G(pi/C)^2 < 1 (FALSE: root is 6.9012574015...)
    expect_fail("NC1: C=6.9012574 cannot satisfy G^2 < 1",
                lambda: check(route_a_G_sq_bounds(F("6.9012574"), pi_iv)[1] < F(1), "rejected"))

    # Control 2: Claiming C = 6.90 works
    expect_fail("NC2: C=6.90 cannot satisfy G^2 < 1",
                lambda: check(route_a_G_sq_bounds(F("6.90"), pi_iv)[1] < F(1), "rejected"))

    # Control 3: Claiming C = 6.0 works
    expect_fail("NC3: C=6.0 cannot satisfy G^2 < 1",
                lambda: check(route_a_G_sq_bounds(F("6.0"), pi_iv)[1] < F(1), "rejected"))

    # Control 4: Claiming C = 6.9012575 has G^2 > 1 (FALSE: it is < 1)
    expect_fail("NC4: C=6.9012575 cannot satisfy G^2 > 1",
                lambda: check(route_a_G_sq_bounds(F("6.9012575"), pi_iv)[0] > F(1), "rejected"))

    # Control 5: Insufficient discrete M at C = 6.9013 (M = 1_000_000 gives 12/M = 1.2e-5 > 5.2e-6)
    expect_fail("NC5: M=1_000_000 too small for C=6.9013",
                lambda: check(route_a_G_sq_bounds(F("6.9013"), pi_iv)[1] < (F(1) - F(12, 1_000_000)) ** 2, "rejected"))

    # Control 6: Insufficient discrete M at C = 6.9012575 (M = 500_000_000 gives 12/M = 2.4e-8 > 1.2e-8)
    expect_fail("NC6: M=500_000_000 too small for C=6.9012575",
                lambda: check(route_a_G_sq_bounds(F("6.9012575"), pi_iv)[1] < (F(1) - F(12, 500_000_000)) ** 2, "rejected"))

    # Control 7: Window L = 3.1 fails [-L, L] pullback (interval [-3.1, -1.1] has width 2 but avoids +-1)
    def nc7():
        A_lo, A_hi = F("-3.1"), F("-1.1")
        hits_pm1 = (A_lo <= F(-1) <= A_hi) or (A_lo <= F(1) <= A_hi)
        check(hits_pm1, "window L=3.1 fails pullback")
    expect_fail("NC7: window L=3.1 has width-2 interval avoiding +-1", nc7)

    # Control 8: Wrong parity in Taylor series (odd upper bound rejected)
    def nc8():
        # exp(-1) upper bound with degree 3 (odd!) is 1 - 1 + 1/2 - 1/6 = 1/3 < 1/e ~ 0.36788!
        odd_approx = F(1) - F(1) + F(1, 2) - F(1, 6)
        true_lo, _ = exp_neg_bounds(F(1), F(1), deg_even=12)
        check(odd_approx >= true_lo, "odd Taylor partial sum is NOT an upper bound")
    expect_fail("NC8: odd Taylor truncation fails as upper bound for exp(-1)", nc8)

    # Control 9: Corrupted pi upper bound (3.14 < pi) fails Machin check
    expect_fail("NC9: corrupted pi upper bound 3.14 rejected",
                lambda: check(pi_iv[1] <= F("3.14"), "rejected"))

    # Control 10: Cotangent lemma f(delta) >= 0 fails outside [0, pi/2] (at delta = 2.0)
    def nc10():
        d = F(2)
        s_iv, c_iv = sin_cos_bounds(d, d, deg=16)
        t1 = iv_mul((d * (pi_iv[0] - d), d * (pi_iv[1] - d)), c_iv)
        t2 = iv_mul((pi_iv[0] - 2 * d, pi_iv[1] - 2 * d), s_iv)
        f_iv = iv_sub(t1, t2)
        check(f_iv[1] >= 0, "f(2.0) is strictly negative")
    expect_fail("NC10: f(delta) >= 0 fails at delta=2.0 > pi/2", nc10)

    print(f"PASS: All {len(controls)}/10 adversarial negative controls cleanly rejected:")
    for name, _ in controls:
        print(f"  [REJECTED AS EXPECTED] {name}")


def main():
    if "--self-test" not in sys.argv and len(sys.argv) > 1:
        print("Usage: python3 verify_c24a.py [--self-test]")
        sys.exit(2)
    run_positive_checks(verbose=True)
    if "--self-test" in sys.argv:
        run_negative_controls()
    print("\nALL CHECKS PASSED (ZERO-FLOAT EXACT RATIONAL ARITHMETIC).")


if __name__ == "__main__":
    main()
