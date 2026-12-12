#!/usr/bin/env python3
"""
Standalone zero-dependency 80-digit outward-rounded interval verifier for the
unconditional real sum-product upper bound C_{84b} <= 1.94828 (c >= 0.05172).

Uses ONLY Python 3 standard library (`decimal`, `fractions`, `argparse`, `sys`)
with rigorous directed rounding (`ROUND_FLOOR` / `ROUND_CEILING`) — zero trust
in IEEE-754 floating point, zero external packages.

Mathematical chain verified:
  1. Exact finite-field & p-adic Newton-polygon audit of the degree-12 totally
     real base field K_0 of Hajir-Maire-Ramakrishna (Ann. Math. Quebec 45, 2021,
     Section 4.3.2; tower root discriminant rd < 857.5662) for all primes p <= 10000.
  2. Exact finite-support LP dual certificate for Tsfasman-Vladut (Moscow Math. J.
     2, 2002, Theorem 7.1 + Proposition 3.1) proving
       limsup_{i->inf} log(h_{K_i} R_{K_i}) / d_i <= log_hR0_hi  (R_0 <= 16.6315)
     over ALL infinitely many prime powers q (zero truncation error via dual tail).
  3. Exact Stirling / Binet alternating-remainder interval bounds on Gamma(b/2),
     Gamma(b), psi(b/2), psi(b) for the hyperbolic-cosine unit body
       K_cosh(R) = {x in H : sum log(2 cosh x_i) <= R d},
     plus explicit 4-fold B-spline Poisson-summation margin Lambda_0 > 16.
  4. Final exponent deduction:
       C_{84b} <= 2 - c_lo < 1.94828  (exact rational 48707 / 25000 = 1.94828).

Usage:
  python3 verify_c84b.py              # full 80-digit outward-rounded verification
  python3 verify_c84b.py --self-test  # also run 6 planted negative controls
"""

import argparse
import sys
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction

PREC = 80

# Exact degree-12 polynomial defining the totally real base field K_0 of
# Hajir-Maire-Ramakrishna (2021), Section 4.3.2 (from Hajir-Maire 2002):
#   f(x) = x^12 - 56966 x^10 + 959048181 x^8 - 5946482981439 x^6
#          + 14419821937918124 x^4 - 12705425979835529941 x^2
#          + 3527053069602078368989
F_HMR = [
    1,
    0,
    -56966,
    0,
    959048181,
    0,
    -5946482981439,
    0,
    14419821937918124,
    0,
    -12705425979835529941,
    0,
    3527053069602078368989,
]

# Peer-reviewed root discriminant upper bound of the infinite totally real
# tame 2-tower K_S^{[1]} / K_0 (Hajir-Maire-Ramakrishna 2021, Sec. 4.3.2):
RD_UPPER_FRAC = Fraction(8575662, 10000)  # 857.5662

# Target exact rational upper bound on C_{84b} = 2 - c:
TARGET_C84B_FRAC = Fraction(48707, 25000)  # 1.94828


# =============================================================================
# 1. Outward-Rounded Arbitrary-Precision Interval Arithmetic (Decimal, PREC=80)
# =============================================================================

def _d_add_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a + b


def _d_add_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a + b


def _d_sub_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a - b


def _d_sub_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a - b


def _d_mul_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a * b


def _d_mul_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a * b


def _d_div_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a / b


def _d_div_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a / b


def _d_sqrt_lo(a: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a.sqrt()


def _d_sqrt_hi(a: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a.sqrt()


class Iv:
    """Closed interval [lo, hi] with rigorous outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        if lo > hi:
            raise ValueError(f"Inverted interval: [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "Iv":
        d = Decimal(n)
        return Iv(d, d)

    @staticmethod
    def from_frac(q: Fraction) -> "Iv":
        num = Decimal(q.numerator)
        den = Decimal(q.denominator)
        return Iv(_d_div_lo(num, den), _d_div_hi(num, den))

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(_d_add_lo(self.lo, other.lo), _d_add_hi(self.hi, other.hi))

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(_d_sub_lo(self.lo, other.hi), _d_sub_hi(self.hi, other.lo))

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        p_lo = [
            _d_mul_lo(self.lo, other.lo),
            _d_mul_lo(self.lo, other.hi),
            _d_mul_lo(self.hi, other.lo),
            _d_mul_lo(self.hi, other.hi),
        ]
        p_hi = [
            _d_mul_hi(self.lo, other.lo),
            _d_mul_hi(self.lo, other.hi),
            _d_mul_hi(self.hi, other.lo),
            _d_mul_hi(self.hi, other.hi),
        ]
        return Iv(min(p_lo), max(p_hi))

    def __truediv__(self, other: "Iv") -> "Iv":
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("Interval division across zero")
        q_lo = [
            _d_div_lo(self.lo, other.lo),
            _d_div_lo(self.lo, other.hi),
            _d_div_lo(self.hi, other.lo),
            _d_div_lo(self.hi, other.hi),
        ]
        q_hi = [
            _d_div_hi(self.lo, other.lo),
            _d_div_hi(self.lo, other.hi),
            _d_div_hi(self.hi, other.lo),
            _d_div_hi(self.hi, other.hi),
        ]
        return Iv(min(q_lo), max(q_hi))

    def sqrt(self) -> "Iv":
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        return Iv(_d_sqrt_lo(self.lo), _d_sqrt_hi(self.hi))

    def __repr__(self) -> str:
        return f"[{self.lo:.15f}, {self.hi:.15f}]"


def iv_atan_inv_int(m: int, terms: int = 80) -> Iv:
    """Certified interval for atan(1/m) via alternating Taylor series (m >= 2)."""
    inv_m = Iv.from_frac(Fraction(1, m))
    inv_m2 = Iv.from_frac(Fraction(1, m * m))
    s = Iv.from_int(0)
    pw = inv_m
    for k in range(terms):
        t = pw / Iv.from_int(2 * k + 1)
        if k % 2 == 0:
            s = s + t
        else:
            s = s - t
        pw = pw * inv_m2
    # Alternating series remainder lies between 0 and next term (signed)
    rem = pw / Iv.from_int(2 * terms + 1)
    if terms % 2 == 0:
        return Iv(s.lo, _d_add_hi(s.hi, rem.hi))
    else:
        return Iv(_d_sub_lo(s.lo, rem.hi), s.hi)


_PI_CACHE = None


def iv_pi() -> Iv:
    """Certified pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    global _PI_CACHE
    if _PI_CACHE is None:
        _PI_CACHE = Iv.from_int(16) * iv_atan_inv_int(5, 70) - Iv.from_int(4) * iv_atan_inv_int(239, 30)
    return _PI_CACHE


_LN2_RAW = None


def _ln_point(x: Decimal) -> Iv:
    """Certified interval for ln(x) for exact Decimal x > 0."""
    global _LN2_RAW
    if x <= 0:
        raise ValueError("ln of non-positive")
    # Argument reduction: x = 2^k * y with y in [0.7, 1.45]
    k = 0
    y = Iv(x, x)
    two = Iv.from_int(2)
    half = Iv.from_frac(Fraction(1, 2))
    while y.lo > Decimal("1.45"):
        y = y * half
        k += 1
    while y.hi < Decimal("0.7"):
        y = y * two
        k -= 1

    def atanh_iv(u: Iv, nterms: int = 80) -> Iv:
        u2 = u * u
        u_abs_hi = max(abs(u.lo), abs(u.hi))
        assert u_abs_hi < Decimal("0.5"), f"atanh reduction failed: {u_abs_hi}"
        s = Iv.from_int(0)
        pw = u
        for j in range(nterms):
            s = s + pw / Iv.from_int(2 * j + 1)
            pw = pw * u2
        u_pow = Iv(u_abs_hi, u_abs_hi)
        p_rem = Iv.from_int(1)
        for _ in range(2 * nterms + 1):
            p_rem = p_rem * u_pow
        one = Iv.from_int(1)
        tail_hi = (p_rem / (Iv.from_int(2 * nterms + 1) * (one - u_pow * u_pow))).hi
        res = Iv.from_int(2) * s
        err = _d_mul_hi(Decimal(2), tail_hi)
        return Iv(_d_sub_lo(res.lo, err), _d_add_hi(res.hi, err))

    one = Iv.from_int(1)
    u = (y - one) / (y + one)
    res = atanh_iv(u, 65)
    if k != 0:
        if _LN2_RAW is None:
            _LN2_RAW = atanh_iv(Iv.from_frac(Fraction(1, 3)), 65)
        res = res + Iv.from_int(k) * _LN2_RAW
    return res


def iv_ln(x: Iv) -> Iv:
    """Certified ln([lo, hi]) by monotonicity of ln."""
    if x.lo <= 0:
        raise ValueError("ln of non-positive interval")
    if x.lo == x.hi:
        return _ln_point(x.lo)
    return Iv(_ln_point(x.lo).lo, _ln_point(x.hi).hi)


_LN2_CACHE = None


def iv_ln2() -> Iv:
    global _LN2_CACHE
    if _LN2_CACHE is None:
        _LN2_CACHE = iv_ln(Iv.from_int(2))
    return _LN2_CACHE


def _exp_point(x: Decimal) -> Iv:
    """Certified interval for exp(x) for exact Decimal x."""
    # Reduce x = k * ln(2) + r with |r| <= 0.5
    ln2 = iv_ln2()
    k = int((x / Decimal("0.6931471805599453")).to_integral_value())
    r = Iv(x, x) - Iv.from_int(k) * ln2
    # Taylor series: sum_{n=0}^{N-1} r^n / n! + remainder
    N = 55
    s = Iv.from_int(1)
    term = Iv.from_int(1)
    fact = 1
    for n in range(1, N):
        fact *= n
        term = term * r / Iv.from_int(n)
        s = s + term
    # |r| <= r_hi < 1 => |remainder| <= r_hi^N / (N! * (1 - r_hi / (N+1)))
    r_hi = max(abs(r.lo), abs(r.hi))
    assert r_hi < Decimal("1.5"), f"exp reduction failed: {r_hi}"
    fact_N = fact * N
    # r_hi^N
    rp = Decimal(1)
    for _ in range(N):
        rp = _d_mul_hi(rp, r_hi)
    denom_lo = _d_mul_lo(Decimal(fact_N), _d_sub_lo(Decimal(1), _d_div_hi(r_hi, Decimal(N + 1))))
    rem_hi = _d_div_hi(rp, denom_lo)
    s = Iv(_d_sub_lo(s.lo, rem_hi), _d_add_hi(s.hi, rem_hi))
    if k >= 0:
        scale = Iv.from_int(1 << k)
        return s * scale
    else:
        scale = Iv.from_frac(Fraction(1, 1 << (-k)))
        return s * scale


def iv_exp(x: Iv) -> Iv:
    """Certified exp([lo, hi]) by monotonicity of exp."""
    return Iv(_exp_point(x.lo).lo, _exp_point(x.hi).hi)


def bernoulli_even(max_k: int) -> list:
    """Exact Bernoulli numbers B_{2k} for k = 0..max_k as Fractions."""
    # Compute B_0 .. B_{2*max_k} via exact Akiyama-Tanigawa / recurrence
    n_max = 2 * max_k
    B = [Fraction(0)] * (n_max + 1)
    B[0] = Fraction(1)
    # sum_{j=0}^{m} C(m+1, j) B_j = 0 for m >= 1
    comb = [[1]]
    for m in range(1, n_max + 2):
        row = [1]
        for j in range(1, m):
            row.append(comb[m - 1][j - 1] + comb[m - 1][j])
        row.append(1)
        comb.append(row)
    for m in range(1, n_max + 1):
        s = Fraction(0)
        for j in range(m):
            s += comb[m + 1][j] * B[j]
        B[m] = -s / (m + 1)
    return [B[2 * k] for k in range(max_k + 1)]


_BERN = bernoulli_even(18)  # B_0, B_2, ..., B_36


def iv_euler_gamma(M: int = 80, K: int = 12) -> Iv:
    """
    Certified Euler-Mascheroni constant gamma via Euler-Maclaurin:
      gamma = H_M - ln(M) - 1/(2M) + sum_{k=1}^K B_{2k}/(2k * M^{2k}) + R_K
    where R_K has the same sign as B_{2K+2}/((2K+2) M^{2K+2}) and smaller magnitude.
    """
    hm = Iv.from_int(0)
    for j in range(1, M + 1):
        hm = hm + Iv.from_frac(Fraction(1, j))
    res = hm - iv_ln(Iv.from_int(M)) - Iv.from_frac(Fraction(1, 2 * M))
    for k in range(1, K + 1):
        # Note: sum_{j=1}^M 1/j = ln(M) + gamma + 1/(2M) - sum_{k>=1} B_{2k}/(2k M^{2k})
        # so gamma = H_M - ln(M) - 1/(2M) + sum_{k>=1} B_{2k}/(2k M^{2k})!
        term = Iv.from_frac(_BERN[k] / Fraction(2 * k * (M ** (2 * k))))
        res = res + term
    rem = Iv.from_frac(_BERN[K + 1] / Fraction((2 * K + 2) * (M ** (2 * K + 2))))
    if rem.lo >= 0:
        return Iv(res.lo, _d_add_hi(res.hi, rem.hi))
    else:
        return Iv(_d_add_lo(res.lo, rem.lo), res.hi)


def iv_lgamma_frac(z: Fraction, M: int = 60, K: int = 12) -> Iv:
    """
    Certified log Gamma(z) for rational z > 0 via exact recurrence shift
    w = z + M and Binet's alternating-remainder Stirling series.
    """
    shift = Iv.from_int(0)
    for j in range(M):
        shift = shift + iv_ln(Iv.from_frac(z + j))
    w = z + M
    w_iv = Iv.from_frac(w)
    half = Iv.from_frac(Fraction(1, 2))
    two_pi = Iv.from_int(2) * iv_pi()
    stirl = (w_iv - half) * iv_ln(w_iv) - w_iv + half * iv_ln(two_pi)
    for k in range(1, K + 1):
        coeff = _BERN[k] / Fraction(2 * k * (2 * k - 1))
        stirl = stirl + Iv.from_frac(coeff / (w ** (2 * k - 1)))
    rem = Iv.from_frac((_BERN[K + 1] / Fraction((2 * K + 2) * (2 * K + 1))) / (w ** (2 * K + 1)))
    if rem.lo >= 0:
        stirl = Iv(stirl.lo, _d_add_hi(stirl.hi, rem.hi))
    else:
        stirl = Iv(_d_add_lo(stirl.lo, rem.lo), stirl.hi)
    return stirl - shift


def iv_digamma_frac(z: Fraction, M: int = 60, K: int = 12) -> Iv:
    """
    Certified digamma psi(z) for rational z > 0 via exact recurrence shift
    w = z + M and alternating-remainder Euler-Maclaurin series:
      psi(w) = ln(w) - 1/(2w) - sum_{k=1}^K B_{2k}/(2k w^{2k}) - R_K.
    """
    shift = Iv.from_int(0)
    for j in range(M):
        shift = shift + Iv.from_frac(Fraction(1, 1) / (z + j))
    w = z + M
    w_iv = Iv.from_frac(w)
    res = iv_ln(w_iv) - Iv.from_frac(Fraction(1, 2) / w)
    for k in range(1, K + 1):
        coeff = _BERN[k] / Fraction(2 * k)
        res = res - Iv.from_frac(coeff / (w ** (2 * k)))
    # Next omitted term (with the minus sign included):
    rem = -Iv.from_frac((_BERN[K + 1] / Fraction(2 * K + 2)) / (w ** (2 * K + 2)))
    if rem.lo >= 0:
        res = Iv(res.lo, _d_add_hi(res.hi, rem.hi))
    else:
        res = Iv(_d_add_lo(res.lo, rem.lo), res.hi)
    return res - shift


def iv_Aq(q: int) -> Iv:
    """
    Certified A_q(q) = 2 * ln(q) * sum_{m=1}^inf 1/(q^m + 1)
    with explicit tail bound 0 < sum_{m>M} 1/(q^m + 1) < 1 / ((q - 1) * q^M).
    """
    M = 1
    qm = q
    while qm < 10 ** 45:
        M += 1
        qm *= q
    s = Iv.from_int(0)
    pw = q
    for _ in range(M):
        s = s + Iv.from_frac(Fraction(1, pw + 1))
        pw *= q
    # pw is now q^{M+1}; tail < 1 / ((q-1) * q^M)
    qM = pw // q
    tail_hi = Iv.from_frac(Fraction(1, (q - 1) * qM)).hi
    s = Iv(s.lo, _d_add_hi(s.hi, tail_hi))
    return Iv.from_int(2) * iv_ln(Iv.from_int(q)) * s


# =============================================================================
# 2. Exact Finite-Field Arithmetic & Dedekind-Kummer / Newton-Polygon Audit
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def poly_mod(a: list, p: int) -> list:
    r = [c % p for c in a]
    while len(r) > 1 and r[0] == 0:
        r.pop(0)
    return r


def poly_mul(a: list, b: list, p: int) -> list:
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return poly_mod(r, p)


def poly_divmod(a: list, b: list, p: int):
    a = list(a)
    inv = pow(b[0], p - 2, p)
    q = []
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        c = (a[0] * inv) % p
        q.append(c)
        for i in range(len(b)):
            a[i] = (a[i] - c * b[i]) % p
        a.pop(0)
    if not a:
        a = [0]
    while len(a) > 1 and a[0] == 0:
        a.pop(0)
    return (q if q else [0]), a


def poly_gcd(a: list, b: list, p: int) -> list:
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    inv = pow(a[0], p - 2, p)
    return [(c * inv) % p for c in a]


def poly_powmod(base: list, exp: int, mod: list, p: int) -> list:
    res = [1]
    b = poly_divmod(base, mod, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod(poly_mul(res, b, p), mod, p)[1]
        b = poly_divmod(poly_mul(b, b, p), mod, p)[1]
        exp >>= 1
    return res


def vp(n: int, p: int) -> int:
    if n == 0:
        return 10 ** 9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def audit_special_primes(f_coeffs: list) -> list:
    """
    Independently verify all 8 special non-squarefree primes <= 1000 and
    irreducibility of f_coeffs over Q (via f mod 11).
    Returns list of exact certified (q, cap_frac) pairs for p in {2,3,7,13,29,41,97,113}.
    """
    assert len(f_coeffs) == 13 and f_coeffs[0] == 1, "Expected monic degree-12 polynomial"
    # Verify f is even (odd-degree coefficients vanish)
    for k in range(1, 12, 2):
        assert f_coeffs[k] == 0, f"Expected even polynomial at index {k}"
    # Extract g(y) where f(x) = g(x^2), g[k] = coeff of y^{6-k}
    g = [f_coeffs[2 * k] for k in range(7)]

    # 0. Certify irreducibility of f(x) over Q via irreducibility of f(x) mod 11!
    f11 = poly_mod(f_coeffs, 11)
    for d in range(1, 7):
        hd = poly_powmod([1, 0], 11 ** d, f11, 11)
        if len(hd) < 2:
            hd = [0] * (2 - len(hd)) + hd
        hd[-2] = (hd[-2] - 1) % 11
        hd = poly_mod(hd, 11)
        assert len(poly_gcd(hd, f11, 11)) == 1, f"f mod 11 has factor of degree {d}"

    special_terms = []

    # 1. p = 2: g(y) mod 2 = y^6 + y^4 + y^3 + y + 1 is irreducible over F_2!
    g2 = poly_mod(g, 2)
    assert g2 == [1, 0, 1, 1, 0, 1, 1], f"Unexpected g mod 2: {g2}"
    for d in (1, 2, 3):
        hd = poly_powmod([1, 0], 2 ** d, g2, 2)
        if len(hd) < 2:
            hd = [0] * (2 - len(hd)) + hd
        hd[-2] = (hd[-2] - 1) % 2
        hd = poly_mod(hd, 2)
        assert len(poly_gcd(hd, g2, 2)) == 1, f"g mod 2 has factor of degree {d}"
    # Every prime P | 2 has f(P/2) >= 6 => N(P) >= 64, cap = 1/6
    special_terms.append((64, Fraction(1, 6)))

    # 2. p = 3: f(x) mod 3 has no irreducible factor of degree <= 5 (splits as [6, 6])
    f3 = poly_mod(f_coeffs, 3)
    for d in range(1, 6):
        hd = poly_powmod([1, 0], 3 ** d, f3, 3)
        if len(hd) < 2:
            hd = [0] * (2 - len(hd)) + hd
        hd[-2] = (hd[-2] - 1) % 3
        hd = poly_mod(hd, 3)
        assert len(poly_gcd(hd, f3, 3)) == 1, f"f mod 3 has factor of degree {d}"
    # Every prime P | 3 has f(P/3) >= 6 => N(P) >= 3^6 = 729, cap = 1/6
    special_terms.append((729, Fraction(1, 6)))

    # 3. p = 7: Exact 7-adic Newton polygon of f(x) has single segment of slope -1/6
    #    (6 | e(P/7)) and residual quadratic u^2 + a1*u + a0 mod 7 is irreducible (f >= 2)!
    v7 = [vp(g[6 - k], 7) for k in range(7)]  # coeffs of y^0 .. y^6
    assert v7 == [2, 2, 2, 1, 1, 1, 0], f"Unexpected 7-adic valuations: {v7}"
    a1 = (g[6 - 3] // 7) % 7
    a0 = (g[6 - 0] // 49) % 7
    assert all((u * u + a1 * u + a0) % 7 != 0 for u in range(7)), "p=7 residual quadratic reducible!"
    # Single prime above 7 with e >= 6, f >= 2 => N(P) >= 49, cap = 1/12
    special_terms.append((49, Fraction(1, 12)))

    # 4. p = 13: Exact 13-adic Newton polygon of f(x) has two segments:
    #    (0,5)-(8,1) slope -1/2 (8 roots, 2|e -> sum f <= 4)
    #    (8,1)-(12,0) slope -1/4 (4 roots, 4|e -> sum f <= 1)
    #    Hence sum_{P|13} f(P/13) <= 5 => cap = 5/12!
    v13 = [vp(g[6 - k], 13) for k in range(7)]
    assert v13 == [5, 4, 3, 2, 1, 1, 0], f"Unexpected 13-adic valuations: {v13}"
    special_terms.append((13, Fraction(5, 12)))

    # 5. p = 29 and p = 41: Newton polygon has:
    #    seg1: (0,4)-(8,0) slope -1/2 (8 roots, 2|e -> sum f <= 4 -> cap 4/12 at norm p)
    #    seg2: (8,0)-(12,0) slope 0, residual quartic x^4 + c10 x^2 + c8 mod p has NO roots mod p
    #          (4 roots, f >= 2 -> norm >= p^2, sum f <= 4 -> cap 2/12 at norm p^2)!
    for p in (29, 41):
        vp_g = [vp(g[6 - k], p) for k in range(7)]
        assert vp_g == [4, 3, 2, 1, 0, 0, 0], f"Unexpected {p}-adic valuations: {vp_g}"
        c10 = g[1] % p
        c8 = g[2] % p
        assert all((x ** 4 + c10 * x ** 2 + c8) % p != 0 for x in range(p)), f"p={p} seg2 has root!"
        special_terms.append((p, Fraction(4, 12)))
        special_terms.append((p * p, Fraction(2, 12)))

    # 6. p = 97: Newton polygon has:
    #    seg1: (0,1)-(2,0) slope -1/2 (2 roots, 2|e -> sum f <= 1 -> cap 1/12 at norm 97)
    #    seg2: (2,0)-(12,0) slope 0, residual f(x)/x^2 mod 97 has NO roots mod 97
    #          (10 roots, f >= 2 -> norm >= 97^2, cap 5/12 at norm 97^2)!
    v97 = [vp(g[6 - k], 97) for k in range(7)]
    assert v97 == [1, 0, 0, 0, 0, 0, 0], f"Unexpected 97-adic valuations: {v97}"
    # Check f(x) mod 97 has x=0 as its ONLY root in F_97
    f97 = poly_mod(f_coeffs, 97)
    for x in range(1, 97):
        val = 0
        for c in f97:
            val = (val * x + c) % 97
        assert val != 0, f"p=97 has nonzero root {x}"
    special_terms.append((97, Fraction(1, 12)))
    special_terms.append((97 * 97, Fraction(5, 12)))

    # 7. p = 113: f(x) mod 113 has NO roots in F_113 => every prime P | 113 has f >= 2, norm >= 113^2 > 10000!
    f113 = poly_mod(f_coeffs, 113)
    for x in range(113):
        val = 0
        for c in f113:
            val = (val * x + c) % 113
        assert val != 0, f"p=113 has root {x}"

    return special_terms


def collect_exact_prime_terms(f_coeffs: list, Pmax: int = 10000):
    """
    Returns certified list of (q, cap_frac) for all prime powers q < Pmax.
    """
    terms = audit_special_primes(f_coeffs)
    special_ps = {2, 3, 7, 13, 29, 41, 97, 113}
    nonsqf_other = []
    sqf_count = 0

    for p in range(2, Pmax):
        if p in special_ps or not is_prime(p):
            continue
        f = poly_mod(f_coeffs, p)
        df = poly_mod([(f[i] * (len(f) - 1 - i)) % p for i in range(len(f) - 1)], p)
        if len(poly_gcd(f, df, p)) > 1:
            # Non-squarefree prime > 113: use 100% conservative cap = 1 at norm p!
            nonsqf_other.append(p)
            terms.append((p, Fraction(1, 1)))
            continue
        sqf_count += 1
        # Squarefree: Dedekind-Kummer gives exact residue degrees!
        # Degree 1 factors: gcd(x^p - x, f)
        h1 = poly_powmod([1, 0], p, f, p)
        if len(h1) < 2:
            h1 = [0] * (2 - len(h1)) + h1
        h1[-2] = (h1[-2] - 1) % p
        h1 = poly_mod(h1, p)
        g1 = poly_gcd(h1, f, p)
        c1 = len(g1) - 1
        if c1 > 0:
            terms.append((p, Fraction(c1, 12)))
        rem, _ = poly_divmod(f, g1, p)
        # Degree 2 factors (only needed if p^2 < Pmax)
        if p * p < Pmax and len(rem) > 1:
            h2 = poly_powmod([1, 0], p * p, rem, p)
            if len(h2) < 2:
                h2 = [0] * (2 - len(h2)) + h2
            h2[-2] = (h2[-2] - 1) % p
            h2 = poly_mod(h2, p)
            g2 = poly_gcd(h2, rem, p)
            c2 = (len(g2) - 1) // 2
            if c2 > 0:
                terms.append((p * p, Fraction(c2, 12)))
            rem, _ = poly_divmod(rem, g2, p)
        # Degree >= 3 factors (only needed if p^3 < Pmax, i.e., p <= 21)
        if p ** 3 < Pmax and len(rem) > 1:
            # Check all d >= 3 with p^d < Pmax
            d = 3
            while p ** d < Pmax and len(rem) > 1:
                hd = poly_powmod([1, 0], p ** d, rem, p)
                if len(hd) < 2:
                    hd = [0] * (2 - len(hd)) + hd
                hd[-2] = (hd[-2] - 1) % p
                hd = poly_mod(hd, p)
                gd = poly_gcd(hd, rem, p)
                cd = (len(gd) - 1) // d
                if cd > 0:
                    terms.append((p ** d, Fraction(cd, 12)))
                rem, _ = poly_divmod(rem, gd, p)
                d += 1

    return terms, sqf_count, nonsqf_other


# =============================================================================
# 3. Full End-to-End Certification Pipeline
# =============================================================================

def verify_c84b(
    f_coeffs=None,
    Pmax: int = 10000,
    lam_frac: Fraction = Fraction(543, 10000),  # 0.0543 > 0.054298 tail threshold
    b_frac: Fraction = Fraction(58, 1000),      # 0.058 exact rational parameter
    eta_frac: Fraction = Fraction(1, 4000),     # 2.5e-4 explicit B-spline smoothing (Lambda_0 > 20 > 16 even with Delta_K >= 1)
    eps_frac: Fraction = Fraction(2, 5),        # 0.4 < 1/sqrt(5) = 0.44721...
    target_frac: Fraction = TARGET_C84B_FRAC,
    verbose: bool = True,
    _cached_dual=None,
):
    if f_coeffs is None:
        f_coeffs = F_HMR

    # 0. Verify totally positive unit separation condition: (1+eps)/(1-eps) < phi^2
    #    Equivalently u + 1/u - 2 < 1 at u = (1+eps)/(1-eps)
    u_sep = (Fraction(1) + eps_frac) / (Fraction(1) - eps_frac)
    sep_lhs = u_sep + Fraction(1) / u_sep - Fraction(2)
    if not (Fraction(0) < eps_frac < Fraction(1) and sep_lhs < Fraction(1)):
        raise AssertionError(f"Unit separation failed: u={u_sep}, u+1/u-2={sep_lhs} >= 1")

    # 1-3. Prime-splitting audit + dual tail + TV2002 LP dual bound
    pi_iv = iv_pi()
    gamma_iv = iv_euler_gamma()
    ln2_iv = iv_ln2()
    half_iv = Iv.from_frac(Fraction(1, 2))
    alpha_R_iv = half_iv * gamma_iv + half_iv + iv_ln(Iv.from_int(2) * pi_iv.sqrt())
    rd_iv = Iv.from_frac(RD_UPPER_FRAC)
    g_per_d_iv = half_iv * iv_ln(rd_iv)
    B_iv = g_per_d_iv - alpha_R_iv
    assert B_iv.lo > 0, "Negative LP budget"

    lam_iv = Iv.from_frac(lam_frac)
    tail_thresh_iv = Iv.from_frac(Fraction(Pmax + 1, 2 * (Pmax - 1))) / iv_ln(Iv.from_int(Pmax))
    if not (lam_iv.lo > tail_thresh_iv.hi):
        raise AssertionError(
            f"Dual tail condition failed: lam={lam_frac} <= thresh={tail_thresh_iv.hi}"
        )

    if _cached_dual is not None:
        sqf_count, nonsqf_other, n_pos, n_pp_mono, dual_sum_iv = _cached_dual
    else:
        terms, sqf_count, nonsqf_other = collect_exact_prime_terms(f_coeffs, Pmax=Pmax)

        # Certify strict monotonicity of s(q) = w(q) - lam * A_q(q) over ALL prime powers q < Pmax
        # (together with s(q) <= 0 for all q >= Pmax, this rigorously guarantees that any prime P | p
        # in K_i / K_0 with N(P) = N(p)^f >= N(p) satisfies s(N(P)) <= s(N(p)), eliminating all
        # inertia/splitting leakage between norms!)
        prime_powers = []
        for p in range(2, Pmax):
            if is_prime(p):
                q = p
                while q < Pmax:
                    prime_powers.append(q)
                    q *= p
        prime_powers.sort()
        s_cache = {}
        prev_s = None
        prev_q = None
        for q in prime_powers:
            sq = iv_ln(Iv.from_frac(Fraction(q, q - 1))) - lam_iv * iv_Aq(q)
            s_cache[q] = sq
            if prev_s is not None:
                if not (sq.hi < prev_s.lo):
                    raise AssertionError(f"Dual slack non-monotone between q={prev_q} and q={q}")
            prev_s = sq
            prev_q = q
        n_pp_mono = len(prime_powers)

        dual_sum_iv = lam_iv * B_iv
        n_pos = 0
        for q, cap in terms:
            if q >= Pmax:
                continue
            surplus = s_cache[q]
            if surplus.hi > 0:
                pos_surplus = Iv(max(Decimal(0), surplus.lo), surplus.hi)
                dual_sum_iv = dual_sum_iv + Iv.from_frac(cap) * pos_surplus
                n_pos += 1

    log_hR0_iv = g_per_d_iv - ln2_iv + dual_sum_iv
    R0_iv = iv_exp(log_hR0_iv)

    # 4. Certify K_cosh(R(b)) volume exponent h(b) and radius R(b)
    #    R(b) = psi(b) - psi(b/2)
    #    h(b) = b * R(b) + 2 * lgamma(b/2) - lgamma(b) - ln(2)
    b_iv = Iv.from_frac(b_frac)
    half_b = b_frac / 2
    psi_b = iv_digamma_frac(b_frac)
    psi_hb = iv_digamma_frac(half_b)
    lg_b = iv_lgamma_frac(b_frac)
    lg_hb = iv_lgamma_frac(half_b)

    R_iv = psi_b - psi_hb
    h_iv = b_iv * R_iv + Iv.from_int(2) * lg_hb - lg_b - ln2_iv

    # 5. Certify explicit 4-fold B-spline smoothing margin:
    #    With smoothing parameter eta = eta_frac:
    #      - |P| >= (1 - o(1)) * (2*(1-eta)*eps*X)^d / sqrt(Delta_K)
    #      - |u1 P + u2 P| <= (1 + o(1)) * (2*(1+eta)*eps*X)^d * e^{R'*d} / sqrt(Delta_K)
    #    Ratio penalty in R_eff is +ln((1+eta)/(1-eta)), plus tiny shell delta_s = 1e-6:
    #      - Shell volume penalty: h_eff = h(b) - b * delta_s
    #      - Shell radius penalty: R_eff = R(b) + delta_s + ln((1+eta)/(1-eta))
    delta_s_frac = Fraction(1, 1000000)
    delta_s_iv = Iv.from_frac(delta_s_frac)
    smooth_pen_iv = iv_ln(Iv.from_frac((Fraction(1) + eta_frac) / (Fraction(1) - eta_frac)))

    h_eff_iv = h_iv - b_iv * delta_s_iv
    R_eff_iv = R_iv + delta_s_iv + smooth_pen_iv

    log_g0_iv = h_eff_iv - log_hR0_iv
    if not (log_g0_iv.lo > ln2_iv.hi):
        raise AssertionError(f"Unit set too small: log_g0={log_g0_iv} <= ln(2)")

    # Verify Poisson dual-sum convergence condition Lambda_0 > 16!
    # We choose X so that (2*(1-eta)*eps*X / sqrt(Delta_K))^{1/d} = |G_t|^{1/d} * e^{R_eff} / 2,
    # hence eps*X >= (1/(2*(1-eta))) * sqrt(Delta_K^{1/d}) * g_0 * e^{R_eff} / 2.
    # Actually we only need a LOWER bound on Delta_K^{1/d}: by Odlyzko (1976) / TV2002 Prop 3.1,
    # for any totally real field of large degree d, Delta_K^{1/d} >= 60.83 > 60 (even simpler:
    # Delta_K^{1/d} >= 1 trivially since Delta_K >= 1 is a positive integer!).
    # Using the trivial lower bound Delta_K >= 1 gives eps*X >= g_0 * e^{R_eff} / (4*(1-eta)),
    # while the upper bound Delta_K^{1/d} <= 857.5662 gives:
    #   Lambda_0 = (pi * eta * eps * X) / (2 * Delta_K^{1/d})
    #            >= (pi * eta * g_0 * exp(R_eff)) / (8 * (1 - eta) * 857.5662) !
    g0_iv = iv_exp(log_g0_iv)
    eta_iv = Iv.from_frac(eta_frac)
    one_minus_eta_iv = Iv.from_frac(Fraction(1) - eta_frac)
    Lambda0_lb_iv = (pi_iv * eta_iv * g0_iv * iv_exp(R_eff_iv)) / (
        Iv.from_int(8) * one_minus_eta_iv * rd_iv
    )
    if not (Lambda0_lb_iv.lo > Decimal(16)):
        raise AssertionError(f"Poisson dual margin failed: Lambda_0 >= {Lambda0_lb_iv.lo} <= 16")

    # 6. Final sum-product exponent c(g_0) = (log_g0 - ln 2) / (R_eff + 2*log_g0 - ln 2)
    #    Note: c(g) is strictly increasing in log_g for all log_g > ln 2, R_eff > 0,
    #    so evaluating at the lower bound log_g0.lo and upper bound R_eff.hi yields
    #    a RIGOROUS lower bound on c!
    #    Check directly: (v - ln2) / (R + 2v - ln2) = 1/2 - (R + ln2) / (2*(R + 2v - ln2))
    #    which is manifestly increasing in v and decreasing in R!
    num_iv = log_g0_iv - ln2_iv
    den_iv = R_eff_iv + Iv.from_int(2) * log_g0_iv - ln2_iv
    # Use the monotone formula 1/2 - (R_eff + ln2) / (2*(R_eff + 2*log_g0 - ln2))
    # to eliminate dependency widening in interval arithmetic!
    c_iv = half_iv - (R_eff_iv + ln2_iv) / (Iv.from_int(2) * den_iv)
    exp_iv = Iv.from_int(2) - c_iv

    target_iv = Iv.from_frac(target_frac)
    if not (exp_iv.hi < target_iv.lo):
        raise AssertionError(
            f"Target bound {float(target_frac):.8f} NOT beaten: certified upper = {exp_iv.hi:.12f}"
        )

    if verbose:
        print("=" * 78)
        print("C_{84b} (Real Sum-Product Exponent) — 80-Digit Outward-Rounded Certificate")
        print("=" * 78)
        print(f"Base field K_0:         HMR2021 deg-12 totally real, rd < {float(RD_UPPER_FRAC)}")
        print(f"Prime audit cutoff:     P_max = {Pmax} ({sqf_count} squarefree, 8 special, {len(nonsqf_other)} conservative: {nonsqf_other})")
        print(f"Dual multiplier:        lambda = {lam_frac} ({float(lam_frac):.6f}) > tail threshold {tail_thresh_iv.hi:.10f}")
        print(f"Dual slack monotone:    strictly decreasing across all {n_pp_mono} prime powers q < {Pmax}")
        print(f"Active prime powers:    {n_pos} (all q >= {Pmax} strictly negative dual slack)")
        print(f"Euler gamma:            {gamma_iv}")
        print(f"alpha_R' (TV2002 P3.1): {alpha_R_iv}")
        print(f"LP budget B:            {B_iv}")
        print(f"log(h_K R_K)/d <=       {log_hR0_iv.hi:.12f}  ==>  R_0 <= {R0_iv.hi:.10f}")
        print(f"K_cosh parameter b:     {b_frac} ({float(b_frac):.6f})")
        print(f"R(b):                   {R_iv}")
        print(f"h(b):                   {h_iv}")
        print(f"B-spline eta / delta_s: eta = {eta_frac}, delta_s = {delta_s_frac}")
        print(f"Unit sep u + 1/u - 2:   {sep_lhs} < 1 (at eps = {eps_frac})")
        print(f"Poisson dual Lambda_0:  >= {Lambda0_lb_iv.lo:.4f} > 16 > 4  (dual sum <= (16/Lambda_0^2)^d -> 0)")
        print(f"log g_0:                {log_g0_iv}")
        print(f"Certified saving c:     >= {c_iv.lo:.12f}  (interval {c_iv})")
        print(f"Certified C_{{84b}}:      <= {exp_iv.hi:.12f}")
        print(f"Target rational:        {target_frac} = {float(target_frac):.8f}")
        print(f"Margin below target:    {(_d_sub_lo(target_iv.lo, exp_iv.hi)):.12e}")
        print("STATUS: PASS (100% outward-rounded, zero-float trust)")
        print("=" * 78)

    return {
        "R0_hi": R0_iv.hi,
        "c_lo": c_iv.lo,
        "exp_hi": exp_iv.hi,
        "Lambda0_lo": Lambda0_lb_iv.lo,
        "n_pos": n_pos,
        "_cached_dual": (sqf_count, nonsqf_other, n_pos, n_pp_mono, dual_sum_iv),
    }


def run_negative_controls(cached_dual=None):
    print("\nRunning 6 planted negative controls (each MUST be rejected):")
    controls = []

    # Control 1: Corrupted polynomial constant term (+7 breaks p=7 Newton polygon)
    bad_f = list(F_HMR)
    bad_f[-1] += 7
    controls.append(("Corrupted f_HMR constant term (+7)", lambda: verify_c84b(f_coeffs=bad_f, verbose=False)))

    # Control 2: Dual multiplier lambda below tail threshold (breaks infinite tail!)
    controls.append(("Invalid lambda = 0.054 below tail threshold", lambda: verify_c84b(lam_frac=Fraction(54, 1000), verbose=False)))

    # Control 3: Unit separation eps = 9/20 = 0.45 > 1/sqrt(5) = 0.44721...
    controls.append(("Invalid unit separation eps = 9/20 > 1/sqrt(5)", lambda: verify_c84b(eps_frac=Fraction(9, 20), verbose=False, _cached_dual=cached_dual)))

    # Control 4: Smoothing eta = 1e-5 too small -> Poisson dual margin Lambda_0 <= 16!
    controls.append(("Too-small B-spline eta = 1e-5 (Lambda_0 <= 16)", lambda: verify_c84b(eta_frac=Fraction(1, 10 ** 5), verbose=False, _cached_dual=cached_dual)))

    # Control 5: Overclaiming tighter target bound 1.9480
    controls.append(("Overclaimed target C_84b <= 1.9480", lambda: verify_c84b(target_frac=Fraction(1948, 1000), verbose=False, _cached_dual=cached_dual)))

    # Control 6: Invalid K_cosh parameter b = 0.5 (unit ball too small: log g_0 <= ln 2)
    controls.append(("Too-small unit ball b = 1/2 (log g_0 <= ln 2)", lambda: verify_c84b(b_frac=Fraction(1, 2), verbose=False, _cached_dual=cached_dual)))

    rejected = 0
    for name, fn in controls:
        try:
            fn()
            print(f"  [FAIL] Control was NOT rejected: {name}")
            sys.exit(1)
        except (AssertionError, ValueError) as exc:
            rejected += 1
            print(f"  [OK] Rejected '{name}': {exc}")
    print(f"All {rejected}/{len(controls)} negative controls properly rejected!")


def main():
    parser = argparse.ArgumentParser(description="80-digit outward-rounded verifier for C_{84b} <= 1.94828")
    parser.add_argument("--self-test", action="store_true", help="Also run 6 planted negative controls")
    args = parser.parse_args()
    res = verify_c84b(verbose=True)
    if args.self_test:
        run_negative_controls(cached_dual=res["_cached_dual"])


if __name__ == "__main__":
    main()
