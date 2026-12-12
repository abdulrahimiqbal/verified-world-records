#!/usr/bin/env python3
"""
100% Zero-Float Exact Rational & Interval Verifier for Constant 30a:
  Stanley-Wilf Limit of Av(1324):
    10.4561 = 104561/10000 <= C_{30a} <= 112501049/8571860 < 13.12447 < 13.1245

Uses ONLY Python 3 standard library exact integer arithmetic (int, fractions.Fraction,
math.isqrt, json, itertools, copy, time). ZERO floating-point operations anywhere.
"""
import copy
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction


def dec_str(f: Fraction, digits: int = 10) -> str:
    """Format an exact Fraction as a fixed-point decimal string using integer arithmetic only."""
    sign = "-" if f < 0 else ""
    a = abs(f)
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_sqrt_iv(f: Fraction, prec_bits: int = 100):
    if f <= 0:
        raise ValueError("sqrt of non-positive rational")
    num, den = f.numerator, f.denominator
    M = (num * den) << (2 * prec_bits)
    r = math.isqrt(M)
    D = den << prec_bits
    lo = Fraction(r, D)
    hi = Fraction(r + 1, D) if r * r < M else lo
    return lo, hi


class IV:
    """Exact outward-rounded rational interval arithmetic (ZERO floats)."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if not isinstance(lo, Fraction):
            lo = Fraction(lo)
        if not isinstance(hi, Fraction):
            hi = Fraction(hi)
        if lo > hi:
            raise ValueError(f"Invalid interval: lo > hi")
        self.lo = lo
        self.hi = hi

    def __add__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        if not isinstance(b, IV):
            b = IV(b)
        return IV(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __sub__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        if not isinstance(b, IV):
            b = IV(b)
        return IV(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        return IV(b) - a

    def __neg__(a):
        return IV(-a.hi, -a.lo)

    def __mul__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        if not isinstance(b, IV):
            b = IV(b)
        p1 = a.lo * b.lo
        p2 = a.lo * b.hi
        p3 = a.hi * b.lo
        p4 = a.hi * b.hi
        return IV(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    __rmul__ = __mul__

    def inv(a):
        if a.lo <= 0 <= a.hi:
            raise ValueError("Interval inversion spans zero")
        return IV(Fraction(1, 1) / a.hi, Fraction(1, 1) / a.lo)

    def __truediv__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        if not isinstance(b, IV):
            b = IV(b)
        return a * b.inv()

    def __rtruediv__(a, b):
        if isinstance(b, Jet2IV):
            return NotImplemented
        return IV(b) * a.inv()

    def sqrt(a, prec: int = 100):
        if a.lo <= 0:
            raise ValueError("Interval sqrt of non-positive interval")
        l1, _ = frac_sqrt_iv(a.lo, prec)
        _, h2 = frac_sqrt_iv(a.hi, prec)
        return IV(l1, h2)

    def rnd(a, bits: int = 96):
        scale = 1 << bits
        n_lo = (a.lo.numerator * scale) // a.lo.denominator
        n_hi = -((-a.hi.numerator * scale) // a.hi.denominator)
        return IV(Fraction(n_lo, scale), Fraction(n_hi, scale))

    def abs_max(a) -> Fraction:
        return max(abs(a.lo), abs(a.hi))


def log_frac_iv(x: Fraction, bits: int = 96) -> IV:
    """Exact zero-float enclosure of ln(x) for positive rational x via argument reduction + atanh series."""
    if x <= 0:
        raise ValueError("log of non-positive rational")
    k = 0
    r = x
    while r >= 2:
        r /= 2
        k += 1
    while r < Fraction(1, 2):
        r *= 2
        k -= 1

    def atanh_iv(y: Fraction, N: int = 34) -> IV:
        y2 = y * y
        s = Fraction(0)
        yp = y
        for m in range(N):
            s += yp / (2 * m + 1)
            yp *= y2
        rem = yp / ((2 * N + 1) * (1 - y2))
        if y >= 0:
            return IV(s, s + rem).rnd(bits)
        return IV(s + rem, s).rnd(bits)

    ln2 = IV(2) * atanh_iv(Fraction(1, 3), N=34)
    y = (r - 1) / (r + 1)
    lnr = IV(2) * atanh_iv(y, N=34)
    return (lnr + IV(k) * ln2).rnd(bits)


def iv_log(a: IV, bits: int = 96) -> IV:
    if a.lo <= 0:
        raise ValueError("iv_log of non-positive interval")
    return IV(log_frac_iv(a.lo, bits).lo, log_frac_iv(a.hi, bits).hi)


# =============================================================================
# PART I: UPPER BOUND VERIFIER (3,332-state automaton + Krawczyk mu_hi)
# =============================================================================

class Jet2IV:
    """2nd-order automatic differentiation in (A, u) over exact rational intervals."""
    __slots__ = ("f", "a", "u", "aa", "au", "uu")

    def __init__(s, f, a=IV(0), u=IV(0), aa=IV(0), au=IV(0), uu=IV(0)):
        s.f = f if isinstance(f, IV) else IV(f)
        s.a = a if isinstance(a, IV) else IV(a)
        s.u = u if isinstance(u, IV) else IV(u)
        s.aa = aa if isinstance(aa, IV) else IV(aa)
        s.au = au if isinstance(au, IV) else IV(au)
        s.uu = uu if isinstance(uu, IV) else IV(uu)

    def rnd(s, bits: int = 80):
        return Jet2IV(
            s.f.rnd(bits), s.a.rnd(bits), s.u.rnd(bits),
            s.aa.rnd(bits), s.au.rnd(bits), s.uu.rnd(bits),
        )

    def __add__(x, y):
        if not isinstance(y, Jet2IV):
            return Jet2IV(x.f + y, x.a, x.u, x.aa, x.au, x.uu)
        return Jet2IV(x.f + y.f, x.a + y.a, x.u + y.u, x.aa + y.aa, x.au + y.au, x.uu + y.uu)

    __radd__ = __add__

    def __sub__(x, y):
        if not isinstance(y, Jet2IV):
            return Jet2IV(x.f - y, x.a, x.u, x.aa, x.au, x.uu)
        return Jet2IV(x.f - y.f, x.a - y.a, x.u - y.u, x.aa - y.aa, x.au - y.au, x.uu - y.uu)

    def __rsub__(x, y):
        return Jet2IV(IV(y) - x.f, -x.a, -x.u, -x.aa, -x.au, -x.uu)

    def __mul__(x, y):
        if not isinstance(y, Jet2IV):
            c = y if isinstance(y, IV) else IV(y)
            return Jet2IV(x.f * c, x.a * c, x.u * c, x.aa * c, x.au * c, x.uu * c)
        return Jet2IV(
            x.f * y.f,
            x.a * y.f + x.f * y.a,
            x.u * y.f + x.f * y.u,
            x.aa * y.f + IV(2) * x.a * y.a + x.f * y.aa,
            x.au * y.f + x.a * y.u + x.u * y.a + x.f * y.au,
            x.uu * y.f + IV(2) * x.u * y.u + x.f * y.uu,
        ).rnd()

    __rmul__ = __mul__

    def inv(x):
        r = x.f.inv()
        r2 = (r * r).rnd(80)
        r3 = (r2 * r).rnd(80)
        return Jet2IV(
            r,
            -(x.a * r2),
            -(x.u * r2),
            IV(2) * x.a * x.a * r3 - x.aa * r2,
            IV(2) * x.a * x.u * r3 - x.au * r2,
            IV(2) * x.u * x.u * r3 - x.uu * r2,
        ).rnd()

    def __truediv__(x, y):
        if not isinstance(y, Jet2IV):
            return x * IV(y).inv()
        return x * y.inv()


def step_h(h, c: str, lvl: int):
    """Exact transition of the Delta<=2 history frontier state h = (frontier, bp, rp)."""
    fr, bp, rp = h
    if c == "B":
        if lvl > 0:
            nfr = ((lvl, 0),) + tuple((rb - 1, ar) for (rb, ar) in fr if rb - 1 > lvl)
            wt = (1 if bp else 2) if lvl == 1 else (3 if bp else 4)
            return (nfr, 1, rp), True, wt
        nfr = tuple((rb - 1, ar) for (rb, ar) in fr if rb - 1 > 0)
        return (nfr, 0, rp), True, 0
    if lvl > 0 and fr and fr[0][1] < lvl:
        return None, False, -1
    nfr = tuple((rb, ar + 1) for (rb, ar) in fr if ar + 1 < 2)
    if lvl > 0:
        wt = (1 if rp else 2) if lvl == 1 else (3 if rp else 4)
        return (nfr, bp, 1), True, wt
    return (nfr, bp, 0), True, 0


def build_ub_automaton(k: int = 3):
    H = [((), 0, 0)]
    HM = {H[0]: 0}
    i = 0
    while i < len(H):
        for c in ("B", "R"):
            for lvl in (0, 1, 2):
                if c == "R" and H[i][2] == 1 and lvl == 1:
                    continue
                nh, ok, _ = step_h(H[i], c, lvl)
                if ok and nh not in HM:
                    HM[nh] = len(H)
                    H.append(nh)
        i += 1
    uw = [()]
    lw = [()]
    for _ in range(k):
        uw = [w + (n,) for w in uw for n in (0, 1, 2) if not (w and w[-1] == 1 and n != 0)]
        lw = [w + (n,) for w in lw for n in (0, 1, 2) if not (n == 1 and w and w[-1] != 0)]
    um = {w: idx for idx, w in enumerate(uw)}
    lm = {w: idx for idx, w in enumerate(lw)}
    states = []
    sm = {}
    for hi, h in enumerate(H):
        for ui, U in enumerate(uw):
            for li, L in enumerate(lw):
                if h[2] == 1 and L[0] == 1:
                    continue
                sm[(hi, ui, li)] = len(states)
                states.append((hi, ui, li))
    edges = []
    n_ineq = 0
    for hi, ui, li in states:
        h = H[hi]
        U = uw[ui]
        L = lw[li]
        nh_b, _, wt_b = step_h(h, "B", U[0])
        hib = HM[nh_b]
        nh_r, ok_r, wt_r = step_h(h, "R", L[0])
        hir = HM[nh_r] if ok_r else -1
        row = []
        for un in (0, 1, 2):
            if U[-1] == 1 and un != 0:
                continue
            u2 = um[U[1:] + (un,)]
            nb = sm[(hib, u2, li)]
            for ln in (0, 1, 2):
                if L[-1] != 0 and ln == 1:
                    continue
                if ok_r:
                    l2 = lm[L[1:] + (ln,)]
                    nr = sm[(hir, ui, l2)]
                    row.append((nb, wt_b, nr, wt_r))
                else:
                    row.append((nb, wt_b, -1, -1))
                n_ineq += 1
        edges.append(row)
    return len(states), n_ineq, edges, H, HM, uw, lw, um, lm, sm


def eval_G_iv(A_iv: IV, u_iv: IV, z_iv: IV, x1: Fraction, x2: Fraction, y: Fraction) -> Jet2IV:
    z = z_iv
    z2 = (z * z).rnd(80)
    dx = x1 - x2
    a_b = -x2 * z * (IV(1) - z + y * z)
    b_b = IV(1) - z + x2 * z - y * dx * z2
    disc_B = (b_b * b_b + IV(4) * a_b).rnd(80)
    B = (IV(2) / (b_b + disc_B.sqrt(90))).rnd(80)
    D_B = (IV(1) - x2 * z * B).rnd(80)
    if D_B.lo <= 0:
        raise ValueError("D_B not strictly positive")
    alpha_B = ((x1 + x2 * (B - IV(1))) / D_B).rnd(80)

    qa_u = (z2 * (IV(1) + dx * z)).rnd(80)
    qb_u = (IV(1) - (IV(1) + x2) * z - dx * y * z2).rnd(80)
    qc_u = x2 * y
    disc_R = (qb_u * qb_u - IV(4) * qa_u * qc_u).rnd(80)
    half_sum = ((qb_u + disc_R.sqrt(90)) * Fraction(1, 2)).rnd(80)
    u_R = (qc_u / half_sum).rnd(80)
    c_R = (y / (y + z * u_R)).rnd(80)

    A = Jet2IV(A_iv, IV(1), IV(0))
    u = Jet2IV(u_iv, IV(0), IV(1))
    denom_R = Jet2IV(half_sum) - qa_u * u
    if denom_R.f.lo <= 0:
        raise ValueError("denom_R not strictly positive")
    R = Jet2IV(c_R) / denom_R
    Dd = Jet2IV(IV(1)) - (x2 * z) * A
    if Dd.f.lo <= 0:
        raise ValueError("Dd not strictly positive")
    L1 = (IV(1) - z) * Dd - (y * z2) * (x2 * A + alpha_B)
    if L1.f.lo <= 0:
        raise ValueError("L1 not strictly positive")
    yzu = Jet2IV(y) + z * u
    if yzu.f.lo <= 0:
        raise ValueError("yzu not strictly positive")
    term1 = (u / (x2 * yzu)) * (
        Jet2IV(IV(1))
        - (Jet2IV(IV(1) - IV(2) * z) - z2 * u) * A
        + (y * z2) * A * (x2 * A + dx * R) / Dd
    )
    term2 = (dx / x2) * z2 * u * A * (Dd + (y * z2 * dx) * R) / L1
    return A + term1 + term2


def krawczyk_point_refine(Ac, uc, rA, rU, C00, C01, C11, z_pt, x1, x2, y):
    BA = IV(Ac - rA, Ac + rA)
    BU = IV(uc - rU, uc + rU)
    Iz = IV(z_pt)
    for _ in range(3):
        mA = (BA.lo + BA.hi) / 2
        mU = (BU.lo + BU.hi) / 2
        g_m = eval_G_iv(IV(mA), IV(mU), Iz, x1, x2, y)
        g_B = eval_G_iv(BA, BU, Iz, x1, x2, y)
        dA = BA - mA
        dU = BU - mU
        KA = (
            mA
            - (C00 * g_m.a + C01 * g_m.u)
            + (IV(1) - (C00 * g_B.aa + C01 * g_B.au)) * dA
            - (C00 * g_B.au + C01 * g_B.uu) * dU
        )
        KU = (
            mU
            - (C01 * g_m.a + C11 * g_m.u)
            - (C01 * g_B.aa + C11 * g_B.au) * dA
            + (IV(1) - (C01 * g_B.au + C11 * g_B.uu)) * dU
        )
        nloA = max(BA.lo, KA.lo)
        nhiA = min(BA.hi, KA.hi)
        nloU = max(BU.lo, KU.lo)
        nhiU = min(BU.hi, KU.hi)
        if nloA > nhiA or nloU > nhiU:
            raise ValueError("Empty Krawczyk point intersection")
        BA = IV(nloA, nhiA).rnd(80)
        BU = IV(nloU, nhiU).rnd(80)
    return BA, BU


def verify_ub(cert: dict, cached_aut=None):
    params = cert["parameters"]
    x1 = Fraction(params["x1"])
    x2 = Fraction(params["x2"])
    y = Fraction(params["y"])
    if not (0 < x2 <= x1 <= 1 and 0 < y <= 1):
        raise ValueError("UB parameters out of range (0, 1]")

    aut = cert["automaton"]
    k = int(aut["k"])
    if k != 3 or int(aut["delta_cap"]) != 2:
        raise ValueError("Expected k=3, delta_cap=2 automaton")
    ns, n_ineq, edges = cached_aut if cached_aut is not None else build_ub_automaton(k)[:3]
    if ns != int(aut["num_states"]) or n_ineq != int(aut["num_valid_inequalities"]):
        raise ValueError("Automaton size mismatch")

    v = aut["v"]
    if len(v) != ns:
        raise ValueError("Eigenvector length mismatch")
    for vi in v:
        if not isinstance(vi, int) or vi <= 0:
            raise ValueError("Eigenvector entry must be strictly positive integer")

    lam_hi = Fraction(aut["lam_hi"])
    if lam_hi <= 0:
        raise ValueError("lam_hi must be positive")
    w_rat = [Fraction(1), Fraction(1) / x1, Fraction(1) / (x1 * y), Fraction(1) / x2, Fraction(1) / (x2 * y)]
    # Clear common denominator for fast exact integer check
    lcm_d = 1
    for w in w_rat:
        lcm_d = math.lcm(lcm_d, w.denominator)
    w_num = [int(w * lcm_d) for w in w_rat]
    lam_num = lam_hi.numerator
    lam_den = lam_hi.denominator
    # Check: (w_b * v_nb + w_r * v_nr) / lcm_d <= (lam_num / lam_den) * v_s
    # <=> (w_b * v_nb + w_r * v_nr) * lam_den <= lam_num * lcm_d * v_s
    rhs_mult = lam_num * lcm_d
    checked_ineq = 0
    for sid, row in enumerate(edges):
        rhs = rhs_mult * v[sid]
        for nb, wb, nr, wr in row:
            lhs = (w_num[wb] * v[nb] + (w_num[wr] * v[nr] if nr >= 0 else 0)) * lam_den
            if lhs > rhs:
                raise ValueError(f"Collatz-Wielandt inequality violated at state {sid}")
            checked_ineq += 1
    if checked_ineq != n_ineq:
        raise ValueError("Inequality count mismatch")

    # Verify Krawczyk boxes on [0, z0]
    sing = cert["singularity"]
    z0 = Fraction(sing["z0"])
    mu_hi = Fraction(sing["mu_hi"])
    if z0 <= 0 or mu_hi * z0 < 1:
        raise ValueError("Invalid z0 or mu_hi < 1/z0")
    boxes = sing["boxes"]
    if not boxes or len(boxes) != int(sing["num_boxes"]):
        raise ValueError("Box count mismatch")

    prev = None
    max_norm = Fraction(0)
    for idx, b in enumerate(boxes):
        z_lo = Fraction(b["z_lo"])
        z_hi = Fraction(b["z_hi"])
        Ac = Fraction(b["Ac"])
        uc = Fraction(b["uc"])
        rA = Fraction(b["rA"])
        rU = Fraction(b["rU"])
        C00 = Fraction(b["C00"])
        C01 = Fraction(b["C01"])
        C11 = Fraction(b["C11"])
        if not (z_lo < z_hi and rA > 0 and rU > 0):
            raise ValueError(f"Invalid box geometry at box {idx}")
        if C00 * C11 - C01 * C01 == 0:
            raise ValueError(f"Singular preconditioner C at box {idx}")
        if idx == 0:
            if z_lo != 0:
                raise ValueError("First box must start at z = 0")
            if not (Ac - rA <= 1 <= Ac + rA and uc - rU <= x2 * y <= uc + rU):
                raise ValueError("Initial root (1, x2*y) not contained in box 0")
        else:
            if z_lo != prev["z_hi"]:
                raise ValueError(f"Gap or mismatch between box {idx - 1} and box {idx}")
            pKA, pKU = krawczyk_point_refine(
                prev["Ac"], prev["uc"], prev["rA"], prev["rU"],
                prev["C00"], prev["C01"], prev["C11"], z_lo, x1, x2, y,
            )
            if not (pKA.lo >= Ac - rA and pKA.hi <= Ac + rA and pKU.lo >= uc - rU and pKU.hi <= uc + rU):
                raise ValueError(f"Endpoint overlap containment failed at box {idx}")
        I_z = IV(z_lo, z_hi)
        BA = IV(Ac - rA, Ac + rA)
        BU = IV(uc - rU, uc + rU)
        g_c = eval_G_iv(IV(Ac), IV(uc), I_z, x1, x2, y)
        g_B = eval_G_iv(BA, BU, I_z, x1, x2, y)
        stepA = -(C00 * g_c.a + C01 * g_c.u)
        stepU = -(C01 * g_c.a + C11 * g_c.u)
        M00 = IV(1) - (C00 * g_B.aa + C01 * g_B.au)
        M01 = -(C00 * g_B.au + C01 * g_B.uu)
        M10 = -(C01 * g_B.aa + C11 * g_B.au)
        M11 = IV(1) - (C01 * g_B.au + C11 * g_B.uu)
        n0 = (M00.abs_max() * rA + M01.abs_max() * rU) / rA
        n1 = (M10.abs_max() * rA + M11.abs_max() * rU) / rU
        if n0 >= 1 or n1 >= 1:
            raise ValueError(f"Contraction norm >= 1 at box {idx}")
        if max(n0, n1) > max_norm:
            max_norm = max(n0, n1)
        dA = IV(-rA, rA)
        dU = IV(-rU, rU)
        KA = Ac + stepA + M00 * dA + M01 * dU
        KU = uc + stepU + M10 * dA + M11 * dU
        if not (KA.lo > BA.lo and KA.hi < BA.hi and KU.lo > BU.lo and KU.hi < BU.hi):
            raise ValueError(f"Krawczyk strict interior containment failed at box {idx}")
        prev = {"z_hi": z_hi, "Ac": Ac, "uc": uc, "rA": rA, "rU": rU, "C00": C00, "C01": C01, "C11": C11}

    if prev["z_hi"] != z0:
        raise ValueError("Final box does not reach z0")

    prod = lam_hi * mu_hi
    claimed = Fraction(cert["claimed_bound"])
    if prod > claimed:
        raise ValueError("lam_hi * mu_hi exceeds claimed_bound")
    return {"checked_ineq": checked_ineq, "num_boxes": len(boxes), "max_norm": max_norm, "prod": prod, "claimed": claimed}


# =============================================================================
# PART II: LOWER BOUND VERIFIER (Rouché + mu_j + 16-interval tangent weak-LP)
# =============================================================================

def eval_H_and_qdH_iv(z_iv: IV, q_iv: IV, J_max: int):
    M = J_max + 1
    rad_ps = [(IV(1) - IV(4) * z_iv).rnd(96)] + [(-IV(4) * z_iv).rnd(96)] * (M - 1)
    s0 = rad_ps[0].sqrt(100)
    two_s0 = IV(2) * s0
    sq = [s0] + [IV(0)] * (M - 1)
    for i in range(1, M):
        s = IV(0)
        for j in range(1, i):
            s = s + sq[j] * sq[i - j]
        sq[i] = ((rad_ps[i] - s) / two_s0).rnd(96)
    D_ps = [(IV(2) - q_iv + q_iv * sq[0]).rnd(96)] + [(q_iv * sq[i]).rnd(96) for i in range(1, M)]
    qD_ps = [(q_iv * (sq[0] - IV(1))).rnd(96)] + [(q_iv * sq[i]).rnd(96) for i in range(1, M)]
    inv0 = D_ps[0].inv()
    invD = [inv0] + [IV(0)] * (M - 1)
    for i in range(1, M):
        s = IV(0)
        for j in range(1, i + 1):
            s = s + D_ps[j] * invD[i - j]
        invD[i] = (-(s * inv0)).rnd(96)
    invD2 = [IV(0)] * M
    for i in range(M):
        s = IV(0)
        for j in range(i + 1):
            s = s + invD[j] * invD[i - j]
        invD2[i] = s.rnd(96)
    qd_invD = [IV(0)] * M
    for i in range(M):
        s = IV(0)
        for j in range(i + 1):
            s = s + qD_ps[j] * invD2[i - j]
        qd_invD[i] = (-s).rnd(96)
    H = [IV(0)] * M
    qdH = [IV(0)] * M
    a1 = IV(0)
    a2 = IV(0)
    for i in range(M):
        a1 = (a1 + IV(2) * invD[i]).rnd(96)
        a2 = (a2 + IV(2) * qd_invD[i]).rnd(96)
        H[i] = a1
        qdH[i] = a2
    return H, qdH


def verify_lb(cert: dict):
    z0 = Fraction(cert["z0"])
    claimed = Fraction(cert["claimed_bound"])
    if not (0 < z0 < Fraction(1, 4)):
        raise ValueError("z0 must lie in (0, 1/4)")
    if claimed * z0 > 1:
        raise ValueError("claimed_bound > 1/z0")
    kap = Fraction(cert["kappa"])
    alpha_lo = Fraction(cert["alpha_lo"])
    alpha_hi = Fraction(cert["alpha_hi"])
    beta_lo = Fraction(cert["beta_lo"])
    K = int(cert["K"])
    K_split = int(cert["K_split"])
    J_max = int(cert["J_max"])
    q_min = Fraction(cert["q_min"])
    q_max = Fraction(cert["q_max"])

    if not (kap > 0 and Fraction(0) < alpha_lo < Fraction(5, 9) < alpha_hi < Fraction(1)):
        raise ValueError("Invalid alpha_lo/alpha_hi around 5/9")
    if not (Fraction(0) < beta_lo < Fraction(5, 27)):
        raise ValueError("Invalid beta_lo < 5/27")
    if not (K >= 3 and K_split >= K and J_max == 2 * K_split):
        raise ValueError("Invalid K, K_split, J_max")
    # Tail-borrowing feasibility: alpha_hi / K_split < beta_lo guarantees empty strips are never exhausted!
    if alpha_hi >= beta_lo * K_split:
        raise ValueError("Tail-borrowing budget exceeded")

    # 1. Exact Rouché check at rho = 4/27 + r(0) isolation + exact mu_1..mu_{K-1}
    z_c = Fraction(4, 27)
    D_c = Fraction(27, 16)

    def eval_A_unmarked_iv(v_iv: IV) -> IV:
        K_val = IV(1) - z_c * (IV(3) + v_iv + v_iv.inv())
        c_rhs = IV(1) - z_c * (IV(1) + v_iv) * D_c * v_iv.inv()
        P2 = z_c * (K_val + z_c)
        P1 = -K_val - z_c * c_rhs
        P0 = c_rhs
        disc = (P1 * P1 - IV(4) * P2 * P0).rnd(100)
        return ((-IV(2) * P0) / (P1 + disc.sqrt(100))).rnd(100)

    v_max = z_c * (1 + 16 * z_c)
    CA_iv = eval_A_unmarked_iv(IV(v_max))
    b_f1 = IV(3 * z_c - 1)
    sq_f1 = (b_f1 * b_f1 - IV(4 * z_c * z_c)).sqrt(100)
    v1_u1 = ((-b_f1 - sq_f1) / (IV(2) * z_c)).rnd(100)
    v1p_u1 = ((-b_f1 + sq_f1) / (IV(2) * z_c)).rnd(100)
    CF_iv = (IV(1) / (IV(z_c) * (IV(1) + v1_u1) * (v1p_u1 - IV(v_max)))).rnd(100)
    one_m_CA = (IV(1) - IV(z_c) * CA_iv).rnd(100)
    one_m_CF = (IV(1) - IV(z_c) * CF_iv).rnd(100)
    if one_m_CA.lo <= 0 or one_m_CF.lo <= 0:
        raise ValueError("Rouché denominator not positive")
    CR_iv = ((CA_iv + CF_iv - IV(z_c) * CA_iv * CF_iv) / (one_m_CA * one_m_CF)).rnd(100)
    rouche_iv = (IV(1 + 16 * z_c) * (IV(3) + IV(v_max) + CR_iv * IV(z_c))).rnd(100)
    if rouche_iv.hi >= 16:
        raise ValueError("Rouché bound failed (>= 16)")

    r_lo = Fraction(cert["r0_bracket"][0])
    r_hi = Fraction(cert["r0_bracket"][1])
    if not (r_lo < r_hi and r_lo > z_c - 16 * z_c * z_c and r_hi < z_c + 16 * z_c * z_c):
        raise ValueError("r0_bracket invalid or outside Rouché disc")

    M_u = K - 1  # computes mu_1 .. mu_{K-1}
    def ps_add(a, b): return [(a[i] + b[i]).rnd(120) for i in range(M_u)]
    def ps_sub(a, b): return [(a[i] - b[i]).rnd(120) for i in range(M_u)]
    def ps_scale(a, c): return [(a[i] * c).rnd(120) for i in range(M_u)]
    def ps_mul(a, b):
        res = [IV(0)] * M_u
        for i in range(M_u):
            s = IV(0)
            for j in range(i + 1):
                s = s + a[j] * b[i - j]
            res[i] = s.rnd(120)
        return res
    def ps_inv(a):
        inv0 = a[0].inv()
        res = [inv0] + [IV(0)] * (M_u - 1)
        for i in range(1, M_u):
            s = IV(0)
            for j in range(1, i + 1):
                s = s + a[j] * res[i - j]
            res[i] = (-(s * inv0)).rnd(120)
        return res
    def ps_div(a, b): return ps_mul(a, ps_inv(b))
    def ps_sqrt(a):
        s0 = a[0].sqrt(124)
        two_s0 = IV(2) * s0
        res = [s0] + [IV(0)] * (M_u - 1)
        for i in range(1, M_u):
            s = IV(0)
            for j in range(1, i):
                s = s + res[j] * res[i - j]
            res[i] = ((a[i] - s) / two_s0).rnd(120)
        return res
    def const_ps(c): return [c if isinstance(c, IV) else IV(c)] + [IV(0)] * (M_u - 1)

    u_ps = [IV(0), IV(1)] + [IV(0)] * (M_u - 2)
    b_f = ps_sub(const_ps(IV(2 * z_c - 1)), ps_scale(u_ps, IV(-z_c)))
    sq_f = ps_sqrt(ps_sub(ps_mul(b_f, b_f), const_ps(IV(4 * z_c * z_c))))
    v1 = ps_scale(ps_sub(ps_scale(b_f, IV(-1)), sq_f), IV(Fraction(1, 2) / z_c))
    v1p = ps_scale(ps_add(ps_scale(b_f, IV(-1)), sq_f), IV(Fraction(1, 2) / z_c))

    def eval_h_and_dh_u0(r_iv: IV):
        def da(x, y): return ((x[0] + y[0]).rnd(120), (x[1] + y[1]).rnd(120))
        def ds(x, y): return ((x[0] - y[0]).rnd(120), (x[1] - y[1]).rnd(120))
        def dm(x, y): return ((x[0] * y[0]).rnd(120), (x[0] * y[1] + x[1] * y[0]).rnd(120))
        def di(x): iv0 = x[0].inv(); return (iv0.rnd(120), (-(x[1] * iv0 * iv0)).rnd(120))
        def dq(x, y): return dm(x, di(y))
        def dsq(x): s = x[0].sqrt(124); return (s, (x[1] / (IV(2) * s)).rnd(120))
        def dc(c): return (c if isinstance(c, IV) else IV(c), IV(0))
        r = (r_iv, IV(1))
        inv_r = di(r)
        K_v = ds(dc(1), dm(dc(z_c), da(da(dc(3), r), inv_r)))
        c_rhs = ds(dc(1), dm(dc(z_c * D_c), dm(da(dc(1), r), inv_r)))
        P2 = dm(dc(z_c), da(K_v, dc(z_c)))
        P1 = ds(dm(dc(-1), K_v), dm(dc(z_c), c_rhs))
        P0 = c_rhs
        disc = ds(dm(P1, P1), dm(dc(4), dm(P2, P0)))
        Ar = dq(dm(dc(-2), P0), da(P1, dsq(disc)))
        Fr = di(dm(dc(z_c), dm(dc(IV(1) + v1[0]), ds(dc(v1p[0]), r))))
        R_r = dq(
            dm(dc(z_c * z_c), ds(da(Ar, Fr), dm(dc(z_c), dm(Ar, Fr)))),
            dm(ds(dc(1), dm(dc(z_c), Ar)), ds(dc(1), dm(dc(z_c), Fr))),
        )
        return ds(K_v, R_r)

    h_lo, _ = eval_h_and_dh_u0(IV(r_lo))
    h_hi, _ = eval_h_and_dh_u0(IV(r_hi))
    if not (h_lo.hi < 0 and h_hi.lo > 0):
        raise ValueError("r0_bracket does not strictly bracket sign change of KA - R")
    r0_iv = IV(r_lo, r_hi)
    _, dh_dr0 = eval_h_and_dh_u0(r0_iv)
    if dh_dr0.lo <= 0:
        raise ValueError("dh/dr not strictly positive on r0_bracket")

    def eval_A_ps(v_ps):
        inv_v = ps_inv(v_ps)
        K_v = ps_sub(const_ps(IV(1)), ps_scale(ps_add(ps_add(const_ps(IV(3)), v_ps), inv_v), z_c))
        c_rhs = ps_sub(const_ps(IV(1)), ps_scale(ps_mul(ps_add(const_ps(IV(1)), v_ps), inv_v), z_c * D_c))
        P2 = ps_scale(ps_add(K_v, const_ps(z_c)), z_c)
        P1 = ps_sub(ps_scale(K_v, IV(-1)), ps_scale(c_rhs, z_c))
        P0 = c_rhs
        disc = ps_sub(ps_mul(P1, P1), ps_scale(ps_mul(P2, P0), IV(4)))
        return ps_div(ps_scale(P0, IV(-2)), ps_add(P1, ps_sqrt(disc)))

    def F_ps(v_ps): return ps_inv(ps_scale(ps_mul(ps_add(const_ps(IV(1)), v1), ps_sub(v1p, v_ps)), z_c))
    def g_ps(X_ps): return ps_div(ps_scale(ps_mul(X_ps, X_ps), z_c * z_c), ps_sub(const_ps(IV(1)), ps_scale(X_ps, z_c)))
    def KA_ps(v_ps): return ps_sub(const_ps(IV(1)), ps_scale(ps_add(ps_add(const_ps(IV(3)), v_ps), ps_inv(v_ps)), z_c))
    def R_ps(v_ps, A_ps):
        Fv = F_ps(v_ps)
        num = ps_scale(ps_sub(ps_add(A_ps, Fv), ps_scale(ps_mul(A_ps, Fv), z_c)), z_c * z_c)
        den = ps_mul(ps_sub(const_ps(IV(1)), ps_scale(A_ps, z_c)), ps_sub(const_ps(IV(1)), ps_scale(Fv, z_c)))
        return ps_div(num, den)

    r_ps = [r0_iv] + [IV(0)] * (M_u - 1)
    for k_i in range(1, M_u):
        res_ps = ps_sub(KA_ps(r_ps), R_ps(r_ps, eval_A_ps(r_ps)))
        r_ps[k_i] = (-(res_ps[k_i] / dh_dr0)).rnd(120)
    res_chk = ps_sub(KA_ps(r_ps), R_ps(r_ps, eval_A_ps(r_ps)))
    for k_i in range(M_u):
        if not (res_chk[k_i].lo <= 0 <= res_chk[k_i].hi):
            raise ValueError(f"r(u) power series residual failed at k={k_i}")

    S0_ps = ps_div(ps_mul(v1, g_ps(eval_A_ps(v1))), ps_scale(ps_add(const_ps(IV(1)), v1), z_c))
    T0_ps = ps_div(ps_mul(r_ps, g_ps(F_ps(r_ps))), ps_scale(ps_add(const_ps(IV(1)), r_ps), z_c))

    def d_add(x, y): return (ps_add(x[0], y[0]), ps_add(x[1], y[1]))
    def d_sub(x, y): return (ps_sub(x[0], y[0]), ps_sub(x[1], y[1]))
    def d_mul(x, y): return (ps_mul(x[0], y[0]), ps_add(ps_mul(x[0], y[1]), ps_mul(x[1], y[0])))
    def d_inv(x): inv0 = ps_inv(x[0]); return (inv0, ps_scale(ps_mul(x[1], ps_mul(inv0, inv0)), IV(-1)))
    def d_div(x, y): return d_mul(x, d_inv(y))
    def d_sc(x, c): return (ps_scale(x[0], c), ps_scale(x[1], c))
    def d_const(ps): return (ps, [IV(0)] * M_u)

    w_d = (const_ps(IV(Fraction(1, 2))), const_ps(IV(1)))
    one_d = d_const(const_ps(IV(1)))
    one_p_w = d_add(one_d, w_d)
    Aw_d = d_mul(one_p_w, one_p_w)
    Fw_d = d_inv(d_sc(d_mul(d_const(ps_add(const_ps(IV(1)), v1)), d_sub(d_const(v1p), w_d)), z_c))
    inv_w = d_inv(w_d)
    K0w_d = d_sub(one_d, d_sc(d_add(d_const(const_ps(IV(2))), d_add(w_d, inv_w)), z_c))
    KAw_d = d_sub(K0w_d, d_const(const_ps(z_c)))
    def d_g(X): return d_div(d_sc(d_mul(X, X), z_c * z_c), d_sub(one_d, d_sc(X, z_c)))
    Sw_d = d_div(
        d_sub(d_g(Aw_d), d_sc(d_mul(one_p_w, d_mul(d_const(S0_ps), inv_w)), z_c)),
        d_sub(K0w_d, d_const(ps_scale(u_ps, z_c))),
    )
    one_m_zAw = d_sub(one_d, d_sc(Aw_d, z_c))
    one_m_zFw = d_sub(one_d, d_sc(Fw_d, z_c))
    Rw_d = d_div(d_sc(d_sub(d_add(Aw_d, Fw_d), d_sc(d_mul(Aw_d, Fw_d), z_c)), z_c * z_c), d_mul(one_m_zAw, one_m_zFw))
    Tw_d = d_div(d_sub(d_g(Fw_d), d_sc(d_mul(one_p_w, d_mul(d_const(T0_ps), inv_w)), z_c)), d_sub(KAw_d, Rw_d))
    Vw_d = d_div(d_sc(Sw_d, z_c * z_c), d_mul(d_mul(one_m_zAw, one_m_zAw), one_m_zFw))
    P0_d = d_div(d_mul(w_d, d_add(d_mul(Sw_d, Rw_d), d_mul(Tw_d, Vw_d))), d_sc(one_p_w, z_c))
    mu_iv = [IV(Fraction(5, 27))] + [(IV(Fraction(4, 27)) * P0_d[1][k_i]).rnd(96) for k_i in range(M_u)]

    # 2. Verify secant weights w_2..w_{K-1} >= 0 and W_cap > W_bar
    w_rat = [Fraction(0)] * (J_max + 1)
    for j_str, val_str in cert["w_weights"].items():
        j = int(j_str)
        if not (2 <= j < K):
            raise ValueError(f"Weight index {j} outside 2..{K-1}")
        wv = Fraction(val_str)
        if wv <= 0:
            raise ValueError(f"Weight w_{j} must be strictly positive")
        w_rat[j] = wv
    W_bar_iv = IV(0)
    for j in range(2, K):
        W_bar_iv = W_bar_iv + IV(w_rat[j]) * mu_iv[j]
    W_cap = Fraction(cert["W_cap"])
    if W_cap <= W_bar_iv.hi:
        raise ValueError("W_cap <= W_bar.hi (Markov family cannot have positive density)")

    # 3. Verify left tail (0, q_min], right tail [q_max, 1/Q(z0)), and 16 intervals covering [q_min, q_max]
    Q0_iv = (IV(1) - (IV(1) - IV(4) * IV(z0)).sqrt(100)) * Fraction(1, 2)
    const_term_iv = IV(2) * iv_log(IV(Fraction(27, 4) * z0)) - IV(kap) * iv_log(Q0_iv)
    req_B = (-const_term_iv.lo) / 2

    tail_lo_B = (-IV(kap) * iv_log(IV(q_min))).lo
    if tail_lo_B <= req_B:
        raise ValueError("Left tail bound failed")
    one_m_qmax_Q0 = IV(1) - IV(q_max) * Q0_iv
    if one_m_qmax_Q0.lo <= 0:
        raise ValueError("q_max >= 1/Q(z0)")
    deriv_qmax = (IV(1) - IV(alpha_hi)) * (IV(q_max) * Q0_iv / one_m_qmax_Q0)
    if deriv_qmax.lo <= kap:
        raise ValueError("Right tail monotonicity derivative check failed")
    tail_hi_B = (-IV(kap) * iv_log(IV(q_max)) + (IV(1) - IV(alpha_hi)) * iv_log(one_m_qmax_Q0.inv())).lo
    if tail_hi_B <= req_B:
        raise ValueError("Right tail bound failed")

    ivs = cert["intervals"]
    if not ivs:
        raise ValueError("Empty interval cover")

    def check_dual(c_iv_list, dual_strs):
        a_r, b_r, s0_r, lam_r = (Fraction(x) for x in dual_strs)
        if s0_r < 0 or lam_r < 0:
            raise ValueError("Dual multipliers s0, lam must be nonnegative")
        for j in range(J_max + 1):
            lhs = a_r + b_r * j + (s0_r if (j == 0 or j >= K_split) else Fraction(0)) - lam_r * w_rat[j]
            if lhs > c_iv_list[j].lo:
                raise ValueError(f"Dual LP inequality violated at j={j}")
        return a_r + min((b_r - a_r) * alpha_lo, (b_r - a_r) * alpha_hi) + s0_r * beta_lo - lam_r * W_cap

    min_B = min(tail_lo_B, tail_hi_B)
    cur_q = q_min
    for idx, iv in enumerate(ivs):
        qa = Fraction(iv["qa"])
        qb = Fraction(iv["qb"])
        qc = Fraction(iv["qc"])
        if qa != cur_q or not (qa < qc < qb):
            raise ValueError(f"Interval tiling/center mismatch at interval {idx}")
        H_c, qdH_c = eval_H_and_qdH_iv(IV(z0), IV(qc), J_max=J_max)
        lH_c = [iv_log(H_c[j]) for j in range(J_max + 1)]
        d_c = [(qdH_c[j] / H_c[j]).rnd(96) for j in range(J_max + 1)]
        dw_a = iv_log(IV(qa / qc))
        dw_b = iv_log(IV(qb / qc))
        c_left = [(lH_c[j] + d_c[j] * dw_a).rnd(96) for j in range(J_max + 1)]
        c_right = [(lH_c[j] + d_c[j] * dw_b).rnd(96) for j in range(J_max + 1)]
        vl = check_dual(c_left, iv["dual_left"])
        vr = check_dual(c_right, iv["dual_right"])
        Bl = (-IV(kap) * iv_log(IV(qa)) + IV(vl)).lo
        Br = (-IV(kap) * iv_log(IV(qb)) + IV(vr)).lo
        if Bl <= req_B or Br <= req_B:
            raise ValueError(f"Interval {idx} failed req_B margin")
        min_B = min(min_B, Bl, Br)
        cur_q = qb

    if cur_q != q_max:
        raise ValueError("Interval cover does not reach q_max")

    min_Phi = const_term_iv.lo + 2 * min_B
    if min_Phi <= 0:
        raise ValueError("Global min Phi(z0) <= 0")
    return {
        "rouche": rouche_iv,
        "mu_iv": mu_iv,
        "W_bar_iv": W_bar_iv,
        "num_intervals": len(ivs),
        "min_B": min_B,
        "min_Phi": min_Phi,
        "claimed": claimed,
    }


# =============================================================================
# PART III: EXHAUSTIVE COMBINATORIAL CROSS-CHECKS (Av_n(1324) & Dominoes, n<=7)
# =============================================================================

def avoids_1324(p) -> bool:
    n = len(p)
    min_l = [0] * n
    m = n + 1
    for i in range(n):
        min_l[i] = m
        if p[i] < m:
            m = p[i]
    max_r = [0] * n
    m = -1
    for i in range(n - 1, -1, -1):
        max_r[i] = m
        if p[i] > m:
            m = p[i]
    for j in range(1, n - 2):
        pj = p[j]
        for k in range(j + 1, n - 1):
            pk = p[k]
            if pk < pj and min_l[j] < pk and pj < max_r[k]:
                return False
    return True


def avoids_213(seq) -> bool:
    n = len(seq)
    for i in range(n):
        si = seq[i]
        mn = si
        for j in range(i + 1, n):
            sj = seq[j]
            if sj < si:
                if sj < mn:
                    mn = sj
            elif sj > si and mn < si:
                return False
    return True


def avoids_132(seq) -> bool:
    n = len(seq)
    for k in range(n):
        sk = seq[k]
        mx = sk
        for j in range(k - 1, -1, -1):
            sj = seq[j]
            if sj > sk:
                if sj > mx:
                    mx = sj
            elif sj < sk and mx > sk:
                return False
    return True


def greedy_staircase_color(p):
    """Exact BBEP greedy staircase coloring: odd cells B (Av(213)), even cells R (Av(132))."""
    n = len(p)
    rem = [(i, p[i]) for i in range(n)]
    colors = {}
    turn = "B"
    while rem:
        if turn == "B":
            by_val_desc = sorted(rem, key=lambda x: -x[1])
            best_k = 0
            for k in range(1, len(by_val_desc) + 1):
                sub = sorted(by_val_desc[:k], key=lambda x: x[0])
                if avoids_213([v for _, v in sub]):
                    best_k = k
                else:
                    break
            chosen = by_val_desc[:best_k]
            for pos, _ in chosen:
                colors[pos] = "B"
            chosen_set = {pos for pos, _ in chosen}
            rem = [pt for pt in rem if pt[0] not in chosen_set]
            turn = "R"
        else:
            by_pos_asc = sorted(rem, key=lambda x: x[0])
            best_k = 0
            for k in range(1, len(by_pos_asc) + 1):
                if avoids_132([v for _, v in by_pos_asc[:k]]):
                    best_k = k
                else:
                    break
            chosen = by_pos_asc[:best_k]
            for pos, _ in chosen:
                colors[pos] = "R"
            chosen_set = {pos for pos, _ in chosen}
            rem = [pt for pt in rem if pt[0] not in chosen_set]
            turn = "B"
    return colors


def compute_deltas(b_by_val, r_by_val):
    p = len(b_by_val)
    q = len(r_by_val)
    dB = [0] * p
    for i in range(p):
        xi = b_by_val[i][0]
        mx = i
        for i2 in range(p - 1, i, -1):
            if b_by_val[i2][0] > xi:
                mx = i2
                break
        dB[i] = mx - i
    dR = [0] * q
    for j in range(q):
        xj = r_by_val[j][0]
        mn = j
        for j2 in range(j):
            if r_by_val[j2][0] < xj:
                mn = j2
                break
        dR[j] = j - mn
    return dB, dR


def exact_ub_fe_coeffs(N: int, x1: Fraction, x2: Fraction, y: Fraction):
    """Exact rational formal power-series expansion [z^n] D(z; x1, x2, y) from our 2-state arch recurrence."""
    # B_only(z)
    B = [Fraction(0)] * (N + 1)
    B[0] = Fraction(1)
    for _ in range(N + 2):
        SB = [Fraction(0)] * (N + 1)
        for n in range(1, N + 1):
            s = B[n - 1]
            for m in range(1, n):
                s += x2 * B[m - 1] * SB[n - m]
            SB[n] = s
        C = [Fraction(0)] * (N + 1)
        C[1] = x1
        for n in range(2, N + 1):
            C[n] = x2 * B[n - 1]
        nB = [Fraction(0)] * (N + 1)
        nB[0] = Fraction(1)
        for n in range(1, N + 1):
            val = B[n - 1]
            for m in range(1, n):
                val += y * SB[m] * C[n - m]
            nB[n] = val
        B = nB

    # Purely red R_0(z, v), R_1(z, v) (coeffs [n][k] for z^n v^k, 0 <= k <= n)
    R0 = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    R1 = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    R0[0][0] = Fraction(1)
    for n in range(1, N + 1):
        for k in range(n + 1):
            R_prev = R0[n - 1][k] + R1[n - 1][k]
            if k >= 1:
                R1[n][k] = R0[n - 1][k - 1] + R1[n - 1][k - 1]
            # R0: LI + LR(R1, R0) + LB(R1, R0)
            val = R_prev
            if k + 1 <= n:
                val += x1 * y * R1[n - 1][k + 1] + x2 * y * R0[n - 1][k + 1]
            val += x1 * R1[n - 1][k]
            if k >= 1:
                val += x2 * R0[n - 1][k]
            R0[n][k] = val

    # General A_0(z, v), A_1(z, v), A = A_0 + A_1
    A0 = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    A1 = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    A0[0][0] = Fraction(1)

    def poly_mul_2d(P, Q, deg_n):
        out = [Fraction(0)] * (deg_n + 2)
        for n1 in range(deg_n + 1):
            n2 = deg_n - n1
            for k1 in range(n1 + 1):
                p1 = P[n1][k1]
                if p1 == 0:
                    continue
                for k2 in range(n2 + 1):
                    q2 = Q[n2][k2]
                    if q2 != 0:
                        out[k1 + k2] += p1 * q2
        return out

    # Precompute helpers incrementally by n
    A = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    R = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    for n in range(N + 1):
        for k in range(n + 1):
            R[n][k] = R0[n][k] + R1[n][k]
    A[0][0] = Fraction(1)

    # S_A = z*A / (1 - x2*z*A), S_B_only = 1/(1 - x2*z*B)
    S_A = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    inv_B = [Fraction(0)] * (N + 1)
    inv_B[0] = Fraction(1)
    for n in range(1, N + 1):
        inv_B[n] = sum(x2 * B[m - 1] * inv_B[n - m] for m in range(1, n + 1))
    alpha_B_ser = [Fraction(0)] * (N + 1)
    # z * (x1 + x2*(B - 1)) / (1 - x2*z*B)
    num_aB = [Fraction(0)] * (N + 1)
    num_aB[1] = x1
    for n in range(2, N + 1):
        num_aB[n] = x2 * B[n - 1]
    for n in range(1, N + 1):
        alpha_B_ser[n] = sum(num_aB[m] * inv_B[n - m] for m in range(1, n + 1))

    # P_tot = z*(x1*R + x2*(A - R)), P_1last = z*(x1*R1 + x2*(A1 - R1)), inv_A = 1/(1 - x2*z*A)
    inv_A = [[Fraction(0)] * (N + 2) for _ in range(N + 1)]
    inv_A[0][0] = Fraction(1)

    for n in range(1, N + 1):
        # Compute S_A[n], inv_A[n] using A[0..n-1]
        for k in range(n + 1):
            s = A[n - 1][k]
            for m in range(1, n):
                for k1 in range(m):
                    a1 = A[m - 1][k1]
                    if a1 == 0:
                        continue
                    k2 = k - k1
                    if 0 <= k2 <= n - m:
                        s += x2 * a1 * S_A[n - m][k2]
            S_A[n][k] = s
            ia = Fraction(0)
            for m in range(1, n + 1):
                for k1 in range(m):
                    a1 = A[m - 1][k1]
                    if a1 == 0:
                        continue
                    k2 = k - k1
                    if 0 <= k2 <= n - m:
                        ia += x2 * a1 * inv_A[n - m][k2]
            inv_A[n][k] = ia

        # U_tot[n] = y * S_A * z*(x1*R + x2*(A - R))
        # U1_last[n] = y * S_A * z*(x1*R1 + x2*(A1 - R1))
        # U1_prev[n] = y * inv_A * z*A1 * alpha_B_ser
        U_tot_n = [Fraction(0)] * (n + 2)
        U1_n = [Fraction(0)] * (n + 2)
        for m in range(1, n):
            r_deg = n - m - 1  # z * (...) takes degree n-m-1
            for k1 in range(m + 1):
                sa = S_A[m][k1]
                if sa == 0:
                    continue
                for k2 in range(r_deg + 1):
                    U_tot_n[k1 + k2] += y * sa * (x1 * R[r_deg][k2] + x2 * (A[r_deg][k2] - R[r_deg][k2]))
                    U1_n[k1 + k2] += y * sa * (x1 * R1[r_deg][k2] + x2 * (A1[r_deg][k2] - R1[r_deg][k2]))
        # U1_prev = y * (inv_A * A1) * (z * alpha_B_ser)
        for m in range(1, n):  # degree of z*alpha_B_ser is m+1 -> wait: alpha_B_ser already has z^1!
            # Wait: U1_prev = y * z^2 * A1 * (x1+x2*(B-1)) / ((1-x2*z*A)*(1-x2*z*B))
            #               = y * (z * inv_A * A1) * alpha_B_ser!
            # So alpha_B_ser has degree dB >= 1, inv_A has degree dI >= 0, A1 has degree d1 >= 0, plus extra z^1 => dB + dI + d1 + 1 = n!
            ab = alpha_B_ser[m]
            if ab == 0:
                continue
            rem_n = n - 1 - m
            if rem_n < 0:
                continue
            conv = poly_mul_2d(inv_A, A1, rem_n)
            for k in range(rem_n + 1):
                U1_n[k] += y * ab * conv[k]

        for k in range(n + 1):
            # A1[n][k] = (z*v*A) + (z*A1) + U1
            v1 = A1[n - 1][k] + U1_n[k]
            if k >= 1:
                v1 += A[n - 1][k - 1]
            A1[n][k] = v1
            # A0[n][k] = LI(A) + UI(A0) + LR + LB + (U_tot - U1)
            v0 = A[n - 1][k] + A0[n - 1][k] + (U_tot_n[k] - U1_n[k])
            if k + 1 <= n:
                v0 += x1 * y * A1[n - 1][k + 1] + x2 * y * A0[n - 1][k + 1]
            v0 += x1 * A1[n - 1][k]
            if k >= 1:
                v0 += x2 * A0[n - 1][k]
            A0[n][k] = v0
            A[n][k] = v0 + v1

    return [A[n][0] for n in range(N + 1)]


def exact_lb_M_series(N: int):
    """Exact integer formal power-series expansion of P_0(z, u) from equations (M) through z^N."""
    # Represent bivariate/trivariate series as dict (n, k, u_deg) -> int (or [n][k] of list-of-ints in u)
    # Easier: evaluate equations (M) step-by-step in z^n using exact integer arrays!
    # Unmarked A[n][k] = [z^n v^k] A(z, v)
    A = [[0] * (N + 2) for _ in range(N + 1)]
    A[0][0] = 1
    # g(A) = z^2 A^2 / (1 - z A) = sum_{m>=2} z^m A^m; track G[n][k] = [z^n v^k] g(A)
    # Wait: S_A = z A / (1 - z A) => g(A) = z A * S_A!
    SA = [[0] * (N + 2) for _ in range(N + 1)]
    gA = [[0] * (N + 2) for _ in range(N + 1)]
    for n in range(1, N + 1):
        for k in range(n + 1):
            s = A[n - 1][k]
            for m in range(1, n):
                for k1 in range(m):
                    a1 = A[m - 1][k1]
                    if a1 and 0 <= k - k1 <= n - m:
                        s += a1 * SA[n - m][k - k1]
            SA[n][k] = s
        for k in range(n + 1):
            g = 0
            for m in range(1, n):
                for k1 in range(m):
                    a1 = A[m - 1][k1]
                    if a1 and 0 <= k - k1 <= n - m:
                        g += a1 * SA[n - m][k - k1]
            gA[n][k] = g
        for k in range(n + 1):
            val = 2 * A[n - 1][k] + gA[n][k]
            if k >= 1:
                val += A[n - 1][k - 1] + A[n - 1][k]
            if k + 1 <= n:
                val += A[n - 1][k + 1]
            A[n][k] = val

    # Now bivariate in (z, v) with u-polynomial coefficients of degree <= N:
    # Represent a series X[n][k] as list of length N+1 (coeff of u^d).
    def zpoly(): return [0] * (N + 1)
    def padd(p, q): return [p[i] + q[i] for i in range(N + 1)]
    def pmul(p, q):
        out = [0] * (N + 1)
        for i in range(N + 1):
            if p[i]:
                for j in range(N + 1 - i):
                    if q[j]:
                        out[i + j] += p[i] * q[j]
        return out
    def pshift_u(p): return [0] + p[:-1]
    def pscale(p, c): return [x * c for x in p]

    F = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    S = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    T = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    P = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    F[0][0][0] = 1

    # Aux series: SF = z F / (1 - z F), gF = z F * SF, R = sum_{m>=2} z^m sum A^a F^b
    # Note: R = (z A + z F - z^2 A F) / ((1 - z A)(1 - z F)) * ... wait:
    # R = z^2 (A + F - z A F) / ((1 - z A)(1 - z F)) = SA + SF + SA*SF - z*(A + F) + ... wait:
    # Easier: directly use the algebraic identities:
    #   1/(1 - z A) = 1 + SA,  1/(1 - z F) = 1 + SF
    #   R = z^2 (A + F - z A F) * (1 + SA) * (1 + SF) = (SA + SF + SA*SF) - z*(A + F)?
    #   Check: (1 + SA)(1 + SF) - 1 - z(A+F) = (zA + zF - z^2 AF)/((1-zA)(1-zF)) - zA - zF
    #          = [zA+zF - z^2AF - (zA+zF)(1 - zA - zF + z^2AF)] / ((1-zA)(1-zF))
    #          No, just compute R = z^2 (A + F - z A F) * invA * invF directly!
    invA = [[0] * (N + 2) for _ in range(N + 1)]
    invA[0][0] = 1
    for n in range(1, N + 1):
        for k in range(n + 1):
            invA[n][k] = SA[n][k]
    invF = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    invF[0][0][0] = 1
    gF = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    R = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]
    Y = [[0] * (N + 2) for _ in range(N + 1)]  # Y = g'(A) = (2 z^2 A - z^3 A^2) / (1 - z A)^2 = (1 + SA)^2 - 1 - ...
    # Check: d/dA [z^2 A^2/(1-zA)] = z^2 (2A - zA^2)/(1-zA)^2 = (1/(1-zA)^2) - 1 - ... wait:
    # 1/(1-x)^2 = 1 + 2x + 3x^2 + ... => z * (1/(1-zA)^2 - 1) = z*(2zA + 3z^2A^2 + ...) = z^2*(2A + 3zA^2 + ...) = g'(A)!
    # EXACT!! Y = z * (invA^2 - 1)!
    invA2 = [[0] * (N + 2) for _ in range(N + 1)]
    for n in range(N + 1):
        for k in range(n + 1):
            s = 0
            for m in range(n + 1):
                for k1 in range(m + 1):
                    if invA[m][k1] and 0 <= k - k1 <= n - m:
                        s += invA[m][k1] * invA[n - m][k - k1]
            invA2[n][k] = s
    for n in range(2, N + 1):
        for k in range(n + 1):
            Y[n][k] = invA2[n - 1][k]

    # V = S * z^2 * invA^2 * invF
    V = [[zpoly() for _ in range(N + 2)] for _ in range(N + 1)]

    def conv_int_poly(I_arr, P_arr, n, k):
        out = zpoly()
        for m in range(n + 1):
            for k1 in range(m + 1):
                c = I_arr[m][k1]
                if c and 0 <= k - k1 <= n - m:
                    p = P_arr[n - m][k - k1]
                    for d in range(N + 1):
                        if p[d]:
                            out[d] += c * p[d]
        return out

    def conv_poly_poly(P1, P2, n, k):
        out = zpoly()
        for m in range(n + 1):
            for k1 in range(m + 1):
                if 0 <= k - k1 <= n - m:
                    p = P1[m][k1]
                    q = P2[n - m][k - k1]
                    if any(p) and any(q):
                        out = padd(out, pmul(p, q))
        return out

    for n in range(1, N + 1):
        # F[n] from (1 - z(1+v) - z(1+v)/v - u z) F = 1 - z(1+v) F0/v
        # => F = 1 + z(1+v+u)F + z(1+v)(F - F0)/v
        for k in range(n + 1):
            val = padd(F[n - 1][k], pshift_u(F[n - 1][k]))
            if k >= 1:
                val = padd(val, F[n - 1][k - 1])
                val = padd(val, F[n - 1][k])
            if k + 1 <= n:
                val = padd(val, F[n - 1][k + 1])
            F[n][k] = val

        # Update invF[n] = sum_{m=1}^n z*F[m-1]*invF[n-m]
        for k in range(n + 1):
            out = zpoly()
            for m in range(1, n + 1):
                for k1 in range(m):
                    if 0 <= k - k1 <= n - m:
                        p = F[m - 1][k1]
                        q = invF[n - m][k - k1]
                        if any(p) and any(q):
                            out = padd(out, pmul(p, q))
            invF[n][k] = out

        # gF[n] = z^2 F^2 * invF = (z F) * (invF - 1)
        for k in range(n + 1):
            out = zpoly()
            for m in range(1, n):
                for k1 in range(m):
                    if 0 <= k - k1 <= n - m:
                        p = F[m - 1][k1]
                        q = invF[n - m][k - k1]
                        if any(p) and any(q):
                            out = padd(out, pmul(p, q))
            gF[n][k] = out

        # S[n] from S = g(A) + z(1+v+u)S + z(1+v)(S - S0)/v
        for k in range(n + 1):
            val = padd(S[n - 1][k], pshift_u(S[n - 1][k]))
            val[0] += gA[n][k]
            if k >= 1:
                val = padd(val, S[n - 1][k - 1])
                val = padd(val, S[n - 1][k])
            if k + 1 <= n:
                val = padd(val, S[n - 1][k + 1])
            S[n][k] = val

        # R[n] = z^2 (A + F - z A F) * invA * invF = (invA * invF) * z^2(A + F - z A F)
        # Simpler: R = sum_{m>=2} z^m sum_{a+b=m-1} A^a F^b = z*(invA * invF - 1) ... WAIT:
        # Check: invA * invF = (1/(1-zA))*(1/(1-zF)) = sum_{a,b>=0} z^{a+b} A^a F^b!
        # Terms with a+b >= 1 give sum_{m>=2} z^{m-1} sum_{a+b=m-1} A^a F^b!
        # Multiply by z: z*(invA * invF - 1) = sum_{m>=2} z^m sum_{a+b=m-1} A^a F^b = R !!
        # CHECK algebraically: z*(1/((1-zA)(1-zF)) - 1) = z*(zA + zF - z^2 AF)/((1-zA)(1-zF)) = R! EXACT!!
        if n >= 2:
            for k in range(n + 1):
                R[n][k] = conv_int_poly(invA, invF, n - 1, k)

        # V[n] = S * z^2 * invA^2 * invF
        if n >= 2:
            for k in range(n + 1):
                # first invA^2 * invF at degree <= n-2, then conv with S? Or conv_int_poly(invA2, S*invF)
                # Compute (S * invF) at degree m <= n-2, then convolve with invA2
                out = zpoly()
                for m in range(n - 1):
                    for k1 in range(m + 1):
                        c = invA2[m][k1]
                        if c and 0 <= k - k1 <= n - 2 - m:
                            q = conv_poly_poly(S, invF, n - 2 - m, k - k1)
                            for d in range(N + 1):
                                if q[d]:
                                    out[d] += c * q[d]
                V[n][k] = out

        # T[n] from T = g(F) + z(2+v)T + z(1+v)(T - T0)/v + R*T
        for k in range(n + 1):
            val = padd(gF[n][k], pscale(T[n - 1][k], 2))
            if k >= 1:
                val = padd(val, T[n - 1][k - 1])
                val = padd(val, T[n - 1][k])
            if k + 1 <= n:
                val = padd(val, T[n - 1][k + 1])
            # + (R * T)[n][k] (note R starts at z^2 so T only used up to n-2!)
            val = padd(val, conv_poly_poly(R, T, n, k))
            T[n][k] = val

        # P[n] from P = S*R + T*V + z(2+v)P + z(1+v)(P - P0)/v + Y*P
        for k in range(n + 1):
            val = padd(conv_poly_poly(S, R, n, k), conv_poly_poly(T, V, n, k))
            val = padd(val, pscale(P[n - 1][k], 2))
            if k >= 1:
                val = padd(val, P[n - 1][k - 1])
                val = padd(val, P[n - 1][k])
            if k + 1 <= n:
                val = padd(val, P[n - 1][k + 1])
            val = padd(val, conv_int_poly(Y, P, n, k))
            P[n][k] = val

    return [P[n][0] for n in range(N + 1)]


def verify_exhaustive_combinatorics(aut_full, x1: Fraction, x2: Fraction, y: Fraction, max_n: int = 7):
    _, _, _, H, HM, uw, lw, um, lm, sm = aut_full
    expected_av = {1: 1, 2: 2, 3: 6, 4: 23, 5: 103, 6: 513, 7: 2762}
    expected_dom = {1: 2, 2: 6, 3: 22, 4: 91, 5: 408, 6: 1938, 7: 9614}

    # Precompute exact formal power-series predictions for D(z; x1, x2, y) and P_0(z, u)
    D_fe = exact_ub_fe_coeffs(max_n, x1, x2, y)
    P0_fe = exact_lb_M_series(max_n)

    total_av = 0
    total_dom = 0
    for n in range(1, max_n + 1):
        av_cnt = 0
        seen_enc = set()
        dom_cnt = 0
        dom_weight_sum = Fraction(0)
        closed_strip_counts = [0] * (max_n + 1)

        for perm in itertools.permutations(range(n)):
            if not avoids_1324(perm):
                continue
            av_cnt += 1
            # 1. Check Av_n(1324) injection + Delta-window + Legal-word + Automaton acceptance!
            cols = greedy_staircase_color(perm)
            b_by_v = sorted([(i, perm[i]) for i in range(n) if cols[i] == "B"], key=lambda t: t[1])
            r_by_v = sorted([(i, perm[i]) for i in range(n) if cols[i] == "R"], key=lambda t: t[1])
            dB, dR = compute_deltas(b_by_v, r_by_v)
            # Legal-word checks
            for i in range(len(dB)):
                if i == len(dB) - 1 and dB[i] != 0:
                    raise ValueError("Blue last entry must have Delta_B = 0")
                if dB[i] > 0 and dB[i + 1] > dB[i] - 1:
                    raise ValueError("Blue legal-word violation")
            for j in range(len(dR)):
                if j == 0 and dR[j] != 0:
                    raise ValueError("Red first entry must have Delta_R = 0")
                if dR[j] > 0 and dR[j - 1] > dR[j] - 1:
                    raise ValueError("Red legal-word violation")
            # Build value-order word w_v(pi) and domino signature
            b_rank = {val: idx for idx, (_, val) in enumerate(b_by_v)}
            r_rank = {val: idx for idx, (_, val) in enumerate(r_by_v)}
            val_pos = [0] * n
            for pos, val in enumerate(perm):
                val_pos[val] = pos
            dom_sig = tuple(("B", b_rank[perm[pos]]) if cols[pos] == "B" else ("R", r_rank[perm[pos]]) for pos in range(n))
            wv_colors = tuple(cols[val_pos[v]] for v in range(n))
            if (dom_sig, wv_colors) in seen_enc:
                raise ValueError("Encoding (domino, w_v) failed injectivity")
            seen_enc.add((dom_sig, wv_colors))

            # Verify exact Delta-Window exclusion on w_v(pi) AND trace through our Delta<=2 history automaton!
            b_seen = []
            r_seen = 0
            h = ((), 0, 0)
            for v in range(n):
                c = cols[val_pos[v]]
                if c == "B":
                    bi = b_rank[v]
                    b_seen.append((bi, r_seen))
                    nh, ok, _ = step_h(h, "B", min(2, dB[bi]))
                    if not ok or nh not in HM:
                        raise ValueError("Automaton rejected valid Av(1324) blue transition")
                    h = nh
                else:
                    rj = r_rank[v]
                    for bi, r_at_b in b_seen:
                        t_B = len(b_seen) - 1 - bi
                        t_R = r_seen - r_at_b
                        if t_B < dB[bi] and t_R < dR[rj]:
                            raise ValueError("Exact Delta-window violated on Av(1324)")
                    r_seen += 1
                    nh, ok, _ = step_h(h, "R", min(2, dR[rj]))
                    if not ok or nh not in HM:
                        raise ValueError("Automaton rejected valid Av(1324) red transition")
                    h = nh

            # 2. Check all domino splits of perm (q red values 0..q-1 avoiding 132, p blue values q..n-1 avoiding 213)
            for q in range(n + 1):
                r_seq = [v for v in perm if v < q]
                b_seq = [v for v in perm if v >= q]
                if avoids_132(r_seq) and avoids_213(b_seq):
                    dom_cnt += 1
                    p = n - q
                    b_pts = [None] * p
                    r_pts = [None] * q
                    for pos, val in enumerate(perm):
                        if val < q:
                            r_pts[val] = (pos, val)
                        else:
                            b_pts[val - q] = (pos, val - q)
                    ddB, ddR = compute_deltas(b_pts, r_pts)
                    n1 = sum(1 for d in ddB if d == 1) + sum(1 for d in ddR if d == 1)
                    n2 = sum(1 for d in ddB if d >= 2) + sum(1 for d in ddR if d >= 2)
                    runs_b = sum(1 for i in range(p) if ddB[i] > 0 and (i == 0 or ddB[i - 1] == 0))
                    runs_r = sum(1 for j in range(q) if ddR[j] > 0 and (j == 0 or ddR[j - 1] == 0))
                    dom_weight_sum += (x1 ** n1) * (x2 ** n2) * (y ** (runs_b + runs_r))

                    # Count closed owned top-cell j-leaf strips (j >= 1) in value word nu (0=leaf, 1=non-leaf)
                    # Note: a blue point i is a leaf (RL-max) iff ddB[i] == 0, and non-leaf iff ddB[i] > 0!
                    nu = [0 if d == 0 else 1 for d in ddB]
                    # Maximal runs of 1s are blocks; a block owns the 0-run immediately following it;
                    # it is CLOSED iff another 1 appears after that 0-run!
                    idx = 0
                    blocks_zero_runs = []
                    while idx < p:
                        if nu[idx] == 1:
                            while idx < p and nu[idx] == 1:
                                idx += 1
                            zcnt = 0
                            while idx < p and nu[idx] == 0:
                                zcnt += 1
                                idx += 1
                            blocks_zero_runs.append(zcnt)
                        else:
                            idx += 1
                    # All blocks except the last one own a CLOSED strip!
                    for zcnt in blocks_zero_runs[:-1]:
                        if zcnt >= 1:
                            closed_strip_counts[zcnt - 1] += 1

        if av_cnt != expected_av[n]:
            raise ValueError(f"Av_{n}(1324) count mismatch: {av_cnt} != {expected_av[n]}")
        if dom_cnt != expected_dom[n]:
            raise ValueError(f"D_{n} count mismatch: {dom_cnt} != {expected_dom[n]}")
        if dom_weight_sum != D_fe[n]:
            raise ValueError(f"Weighted domino GF mismatch at n={n}: {dom_weight_sum} != {D_fe[n]}")
        if closed_strip_counts != P0_fe[n]:
            raise ValueError(f"Marginal strip GF P0 mismatch at n={n}: {closed_strip_counts} != {P0_fe[n]}")
        total_av += av_cnt
        total_dom += dom_cnt

    return {"total_av": total_av, "total_dom": total_dom, "max_n": max_n}


# =============================================================================
# PART IV: 12 ADVERSARIAL TAMPER / NEGATIVE-CONTROL TESTS
# =============================================================================

def run_tamper_suite(ub_cert: dict, lb_cert: dict, aut_cached):
    def expect_reject(name: str, fn):
        try:
            fn()
        except ValueError as e:
            return (name, True, str(e))
        return (name, False, "UNEXPECTEDLY ACCEPTED!")

    results = []

    # --- 6 UB Tampers ---
    def ub_t1():
        c = copy.deepcopy(ub_cert)
        c["automaton"]["lam_hi"] = "22500209/10000000"  # below true 2.250020962
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-1: tighten lam_hi below spectral radius", ub_t1))

    def ub_t2():
        c = copy.deepcopy(ub_cert)
        c["automaton"]["v"][42] = 0  # non-positive eigenvector entry
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-2: non-positive eigenvector entry v[42]=0", ub_t2))

    def ub_t3():
        c = copy.deepcopy(ub_cert)
        # Introduce tiny gap between box 5 and box 6
        b5 = c["singularity"]["boxes"][5]
        z_hi = Fraction(b5["z_hi"]) - Fraction(1, 10**9)
        b5["z_hi"] = f"{z_hi.numerator}/{z_hi.denominator}"
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-3: introduce 1e-9 gap between Krawczyk boxes", ub_t3))

    def ub_t4():
        c = copy.deepcopy(ub_cert)
        # Shift box 11 Ac far enough to break endpoint overlap containment
        b11 = c["singularity"]["boxes"][11]
        Ac = Fraction(b11["Ac"]) + Fraction(1, 10)
        b11["Ac"] = f"{Ac.numerator}/{Ac.denominator}"
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-4: break Krawczyk endpoint overlap containment", ub_t4))

    def ub_t5():
        c = copy.deepcopy(ub_cert)
        # Push final box z_hi past singularity to 171438/1000000
        c["singularity"]["z0"] = "171438/1000000"
        c["singularity"]["mu_hi"] = "1000000/171438"
        c["singularity"]["boxes"][-1]["z_hi"] = "171438/1000000"
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-5: push z0 past true singularity (0.171438)", ub_t5))

    def ub_t6():
        c = copy.deepcopy(ub_cert)
        c["claimed_bound"] = "131244/10000"  # 13.1244 < actual product 13.1244618
        verify_ub(c, cached_aut=aut_cached)
    results.append(expect_reject("UB-6: claim tighter UB 13.1244 below certified product", ub_t6))

    # --- 6 LB Tampers ---
    def lb_t1():
        c = copy.deepcopy(lb_cert)
        c["W_cap"] = "129276/10000000"  # below true W_bar = 0.012927677...
        verify_lb(c)
    results.append(expect_reject("LB-1: set W_cap below certified W_bar", lb_t1))

    def lb_t2():
        c = copy.deepcopy(lb_cert)
        # Perturb dual a upward on interval 5 to violate LP feasibility
        a0 = Fraction(c["intervals"][5]["dual_left"][0]) + Fraction(1, 10000)
        c["intervals"][5]["dual_left"][0] = f"{a0.numerator}/{a0.denominator}"
        verify_lb(c)
    results.append(expect_reject("LB-2: violate weak-LP dual inequality on interval 5", lb_t2))

    def lb_t3():
        c = copy.deepcopy(lb_cert)
        c["intervals"][2]["dual_right"][2] = "-1/1000"  # s0 < 0 invalid dual sign
        verify_lb(c)
    results.append(expect_reject("LB-3: negative dual multiplier s0 < 0", lb_t3))

    def lb_t4():
        c = copy.deepcopy(lb_cert)
        del c["intervals"][4]  # delete interval 4, leaving a genuine gap in [q_min, q_max]
        verify_lb(c)
    results.append(expect_reject("LB-4: delete interval 4 leaving gap in [q_min, q_max]", lb_t4))

    def lb_t5():
        c = copy.deepcopy(lb_cert)
        c["r0_bracket"] = ["380/1000", "385/1000"]  # does not contain r(0) ~ 0.38944
        verify_lb(c)
    results.append(expect_reject("LB-5: invalid r0_bracket missing root", lb_t5))

    def lb_t6():
        c = copy.deepcopy(lb_cert)
        c["z0"] = "10000/104600"  # 10.46 > true bound 10.4562
        c["claimed_bound"] = "104600/10000"
        verify_lb(c)
    results.append(expect_reject("LB-6: claim uncertified LB 10.46", lb_t6))

    return results


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    ub_path = os.path.join(base_dir, "cert_30a_ub.json")
    lb_path = os.path.join(base_dir, "cert_30a_lb.json")
    with open(ub_path) as f:
        ub_cert = json.load(f)
    with open(lb_path) as f:
        lb_cert = json.load(f)

    t_start = time.perf_counter()

    # Build automaton once (reused for UB check, exhaustive check, and tamper suite)
    t1 = time.perf_counter()
    aut_full = build_ub_automaton(3)
    aut_cached = aut_full[:3]
    ub_res = verify_ub(ub_cert, cached_aut=aut_cached)
    t_ub = time.perf_counter() - t1
    print(f"[PASS] PART I (UPPER BOUND) verified in {t_ub:.2f}s (ZERO FLOATS):")
    print(f"       Automaton: 3,332 states, {ub_res['checked_ineq']} exact integer Collatz-Wielandt inequalities")
    print(f"       Krawczyk:  {ub_res['num_boxes']} boxes on [0, {ub_cert['singularity']['z0']}], max contraction norm = {dec_str(ub_res['max_norm'], 6)} < 1")
    print(f"       Certified: C_30a <= {ub_res['prod']} = {dec_str(ub_res['prod'], 10)} < {ub_res['claimed']} = {dec_str(ub_res['claimed'], 5)} < 13.1245")

    t2 = time.perf_counter()
    lb_res = verify_lb(lb_cert)
    t_lb = time.perf_counter() - t2
    print(f"\n[PASS] PART II (LOWER BOUND) verified in {t_lb:.2f}s (ZERO FLOATS):")
    print(f"       Rouche ratio in [{dec_str(lb_res['rouche'].lo, 8)}, {dec_str(lb_res['rouche'].hi, 8)}] < 16")
    print(f"       W_bar in [{dec_str(lb_res['W_bar_iv'].lo, 10)}, {dec_str(lb_res['W_bar_iv'].hi, 10)}] < W_cap = {lb_cert['W_cap']}")
    print(f"       Global cover: left tail + {lb_res['num_intervals']} tangent-endpoint weak-LP intervals + right tail")
    print(f"       Global min Phi(z0) >= {dec_str(lb_res['min_Phi'], 10)} > 0")
    print(f"       Certified: C_30a >= {lb_res['claimed']} = {dec_str(lb_res['claimed'], 4)}")

    t3 = time.perf_counter()
    x1 = Fraction(ub_cert["parameters"]["x1"])
    x2 = Fraction(ub_cert["parameters"]["x2"])
    y = Fraction(ub_cert["parameters"]["y"])
    ex_res = verify_exhaustive_combinatorics(aut_full, x1, x2, y, max_n=7)
    t_ex = time.perf_counter() - t3
    print(f"\n[PASS] PART III (EXHAUSTIVE COMBINATORICS n=1..{ex_res['max_n']}) verified in {t_ex:.2f}s:")
    print(f"       All {ex_res['total_av']} permutations in Av_n(1324): 100% injective, Delta-window & legal-word & automaton accepted (0 missed)")
    print(f"       All {ex_res['total_dom']} dominoes in D_n: 100% exact rational match with D(z; x1, x2, y) AND exact integer match with P_0(z, u)")

    t4 = time.perf_counter()
    tampers = run_tamper_suite(ub_cert, lb_cert, aut_cached)
    t_tmp = time.perf_counter() - t4
    print(f"\n[PASS] PART IV (ADVERSARIAL TAMPER SUITE: {len(tampers)}/12) verified in {t_tmp:.2f}s:")
    for name, rejected, msg in tampers:
        if not rejected:
            raise RuntimeError(f"TAMPER FAILED TO REJECT: {name}")
        print(f"       [REJECTED] {name} -> {msg}")

    t_tot = time.perf_counter() - t_start
    print(f"\nALL CHECKS PASSED IN {t_tot:.2f}s (ZERO FLOATS): 10.4561 <= C_30a <= 13.124462 < 13.12447 < 13.1245")


if __name__ == "__main__":
    main()

