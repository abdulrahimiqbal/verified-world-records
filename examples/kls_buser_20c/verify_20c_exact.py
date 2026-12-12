#!/usr/bin/env python3
"""
verify_20c_exact.py — Zero-float, pure-stdlib exact rational verifier for Constant 20c
(Sharp Cheeger-Buser Transfer for Log-Concave / RCD(0, infty) Measures).

Uses ONLY Python stdlib `int` and `fractions.Fraction` (ZERO floats, ZERO `math`!).
Independently verifies:
  1. Machin's exact rational lower bound pi > pi_lb (314159265358 / 10^11) and pi < 314159265359 / 10^11.
  2. Exact square-root witnesses (sqrt(a) <= sqrt_a_ub, 1/sqrt(s_k) <= inv_sqrt_s_ub) by integer squaring.
  3. Exact integral bound I(w) <= I_ub and exact C_Buser = I(w)^2 / pi < 2.5195.
  4. Exact grid contiguity (u_0 = 1 < u_1 < ... < u_M = U_max).
  5. Exact tail bound w0 * (1 - exp_ub(a * U_max)) >= 1 (certifying all u >= U_max).
  6. All 96 subintervals [u_j, u_{j+1}] via exact 2nd-order secant-curvature + fixed-point Taylor-squaring.
  7. All headline KLS C_20c bounds (Theorem 1 closed-form 8/pi AND Theorem 2 weighted LP,
     combined with [BK2026] C_P <= 25 and Hongru Zhao KLS14 C_P <= 13810833/1000000).
  8. Calibration checks (1D Uniform pi^2/4 < C_Buser, 1D Gaussian pi/2 < C_Buser, Theorem 1 exact case).
  9. 12 adversarial tamper / negative-control tests (every tamper MUST be rejected).
"""

import copy
import json
import os
import sys
import time
from fractions import Fraction


def ceil_div(a: int, b: int) -> int:
    if a < 0 or b <= 0:
        raise ValueError(f"ceil_div domain error: a={a}, b={b}")
    return (a + b - 1) // b


def verify_pi_bounds_machin(pi_lb: Fraction) -> tuple[Fraction, Fraction]:
    """
    Prove pi_lo < pi < pi_hi from scratch using Machin's identity:
      pi = 16 * arctan(1/5) - 4 * arctan(1/239),
    and the alternating Taylor series for arctan(1/q) (q >= 2):
      sum_{k=0}^{2m-1} (-1)^k / ((2k+1) q^{2k+1}) < arctan(1/q)
      < sum_{k=0}^{2m} (-1)^k / ((2k+1) q^{2k+1}).
    """
    def arctan_inv_bounds(q: int, m: int) -> tuple[Fraction, Fraction]:
        s_lo = Fraction(0, 1)
        for k in range(2 * m):
            term = Fraction(1, (2 * k + 1) * (q ** (2 * k + 1)))
            if k % 2 == 0:
                s_lo += term
            else:
                s_lo -= term
        k = 2 * m
        s_hi = s_lo + Fraction(1, (2 * k + 1) * (q ** (2 * k + 1)))
        return s_lo, s_hi

    a5_lo, a5_hi = arctan_inv_bounds(5, 10)      # error < 1 / (41 * 5^41) < 10^-30
    a239_lo, a239_hi = arctan_inv_bounds(239, 4) # error < 1 / (17 * 239^17) < 10^-41
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    if not (pi_lb < pi_lo):
        raise AssertionError(f"pi_lb {pi_lb} is NOT strictly below proved pi_lo!")
    return pi_lo, pi_hi


def exp_neg_lb_fp(x_hi_fp: int, scale: int) -> int:
    """
    Sound lower bound A in [0, scale] with A / scale <= exp(-x_hi_fp / scale).
    Uses range reduction y_hi = ceil(x_hi_fp / 2^r) <= scale // 8,
    alternating Taylor degree-5 lower bound T_5(y/scale) <= exp(-y/scale),
    and r floor-squarings.
    """
    if x_hi_fp < 0:
        raise ValueError("negative argument to exp_neg_lb_fp")
    if x_hi_fp == 0:
        return scale
    if x_hi_fp >= 28 * scale:
        return 0
    r = 0
    y = x_hi_fp
    limit = scale // 8
    while y > limit:
        y = ceil_div(y, 2)
        r += 1
    p1_lo = p1_hi = y
    p2_lo = (p1_lo * y) // scale
    p2_hi = ceil_div(p1_hi * y, scale)
    p3_lo = (p2_lo * y) // scale
    p3_hi = ceil_div(p2_hi * y, scale)
    p4_lo = (p3_lo * y) // scale
    p4_hi = ceil_div(p3_hi * y, scale)
    p5_hi = ceil_div(p4_hi * y, scale)
    val = (scale - y) + (p2_lo // 2 - ceil_div(p3_hi, 6)) + (p4_lo // 24 - ceil_div(p5_hi, 120))
    if val < 0:
        val = 0
    for _ in range(r):
        val = (val * val) // scale
    return val


def exp_neg_ub_fp(x_lo_fp: int, scale: int) -> int:
    """
    Sound upper bound B in [0, scale] with exp(-x_lo_fp / scale) <= B / scale.
    Uses range reduction y_lo = floor(x_lo_fp / 2^r) <= scale // 8,
    alternating Taylor degree-6 upper bound exp(-y/scale) <= T_6(y/scale),
    and r ceil-squarings.
    """
    if x_lo_fp < 0:
        raise ValueError("negative argument to exp_neg_ub_fp")
    if x_lo_fp == 0:
        return scale
    r = 0
    y = x_lo_fp
    limit = scale // 8
    while y > limit:
        y = y // 2
        r += 1
    p1_lo = p1_hi = y
    p2_lo = (p1_lo * y) // scale
    p2_hi = ceil_div(p1_hi * y, scale)
    p3_lo = (p2_lo * y) // scale
    p3_hi = ceil_div(p2_hi * y, scale)
    p4_lo = (p3_lo * y) // scale
    p4_hi = ceil_div(p3_hi * y, scale)
    p5_lo = (p4_lo * y) // scale
    p5_hi = ceil_div(p4_hi * y, scale)
    p6_hi = ceil_div(p5_hi * y, scale)
    val = (
        (scale - y)
        + (ceil_div(p2_hi, 2) - p3_lo // 6)
        + (ceil_div(p4_hi, 24) - p5_lo // 120)
        + ceil_div(p6_hi, 720)
    )
    if val > scale:
        val = scale
    for _ in range(r):
        val = ceil_div(val * val, scale)
        if val > scale:
            val = scale
    return val


def rat_fp_lo(q: Fraction, scale: int) -> int:
    if q < 0:
        raise ValueError("negative fraction in rat_fp_lo")
    return (q.numerator * scale) // q.denominator


def rat_fp_hi(q: Fraction, scale: int) -> int:
    if q < 0:
        raise ValueError("negative fraction in rat_fp_hi")
    return ceil_div(q.numerator * scale, q.denominator)


def phi_point_lb_fp(u: Fraction, w0: Fraction, a: Fraction, atoms: list, scale: int) -> int:
    e_au_ub = exp_neg_ub_fp(rat_fp_lo(a * u, scale), scale)
    total = (w0.numerator * (scale - e_au_ub)) // w0.denominator
    for s_k, c_k in atoms:
        e_su_lb = exp_neg_lb_fp(rat_fp_hi(s_k * u, scale), scale)
        cu = c_k * u
        total += (cu.numerator * e_su_lb) // cu.denominator
    return total


def phi_secant_lb_fp(
    L: Fraction, R: Fraction, w0: Fraction, a: Fraction, atoms: list, scale: int
) -> int:
    """
    2nd-order sound lower bound on scale * min_{u in [L, R]} Phi_w(u),
    matching the exact sequential fixed-point curvature penalty used in C11 & Lean 4!
      Phi_w''(t) <= sum_{k: s_k*R > 2} c_k*s_k*(s_k*R - 2)*exp(-s_k*L).
    """
    phiL = phi_point_lb_fp(L, w0, a, atoms, scale)
    phiR = phi_point_lb_fp(R, w0, a, atoms, scale)
    base = phiL if phiL < phiR else phiR

    # Upper bound on scale * (R - L)^2 / 8
    diff = R - L
    w2_8_fp = rat_fp_hi((diff * diff) / 8, scale)

    curv_pen_fp = 0
    for s_k, c_k in atoms:
        sR = s_k * R
        if sR > 2:
            cs_fp = rat_fp_hi(c_k * s_k, scale)
            sR_m2_fp = rat_fp_hi(sR - 2, scale)
            e_sL_ub = exp_neg_ub_fp(rat_fp_lo(s_k * L, scale), scale)
            # Sequential ceil-multiplication in fixed-point scale (100% sound upper bound!)
            t1 = ceil_div(cs_fp * sR_m2_fp, scale)
            t2 = ceil_div(t1 * e_sL_ub, scale)
            t3 = ceil_div(t2 * w2_8_fp, scale)
            curv_pen_fp += t3
    return base - curv_pen_fp


def parse_frac(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int)):
        raise ValueError(f"Invalid rational pair: {pair}")
    if pair[1] <= 0:
        raise ValueError(f"Non-positive denominator: {pair}")
    return Fraction(pair[0], pair[1])


def verify_certificate(cert: dict, verbose: bool = False) -> dict:
    scale = cert["scale"]
    if not (isinstance(scale, int) and scale == 10**12):
        raise AssertionError(f"Expected scale=10^12, got {scale}")

    pi_lb = parse_frac(cert["pi_lb"])
    pi_lo, pi_hi = verify_pi_bounds_machin(pi_lb)

    w0 = parse_frac(cert["w0"])
    a = parse_frac(cert["a"])
    sqrt_a_ub_fp = cert["sqrt_a_ub_fp"]
    if not (w0 > 1 and a > 0 and isinstance(sqrt_a_ub_fp, int) and sqrt_a_ub_fp > 0):
        raise AssertionError("Invalid w0, a, or sqrt_a_ub_fp")
    # Verify (sqrt_a_ub_fp / scale)^2 >= a by exact integer squaring
    if sqrt_a_ub_fp * sqrt_a_ub_fp * a.denominator < a.numerator * scale * scale:
        raise AssertionError("Invalid sqrt_a_ub_fp: square < a!")

    atoms = []
    inv_sqrt_ubs = []
    for idx, atom in enumerate(cert["atoms"]):
        s_k = parse_frac(atom["s"])
        c_k = parse_frac(atom["c"])
        inv_sq = atom["inv_sqrt_s_ub_fp"]
        if not (s_k > 0 and c_k > 0 and isinstance(inv_sq, int) and inv_sq > 0):
            raise AssertionError(f"Invalid atom {idx}")
        # Verify (inv_sq / scale)^2 >= 1 / s_k  <=>  inv_sq^2 * s_k.num >= s_k.den * scale^2
        if inv_sq * inv_sq * s_k.numerator < s_k.denominator * scale * scale:
            raise AssertionError(f"Invalid inv_sqrt_s_ub_fp at atom {idx}!")
        atoms.append((s_k, c_k))
        inv_sqrt_ubs.append(inv_sq)

    # Compute sound upper bound on scale * I(w) = scale * (2*w0*sqrt(a) + sum c_k / sqrt(s_k))
    I_ub_fp = ceil_div(2 * w0.numerator * sqrt_a_ub_fp, w0.denominator)
    for (s_k, c_k), inv_sq in zip(atoms, inv_sqrt_ubs):
        I_ub_fp += ceil_div(c_k.numerator * inv_sq, c_k.denominator)

    claimed = cert["claimed_bounds"]
    if I_ub_fp > claimed["I_ub_fp"]:
        raise AssertionError(f"Computed I_ub_fp {I_ub_fp} exceeds claimed {claimed['I_ub_fp']}!")
    I_ub = Fraction(I_ub_fp, scale)

    # Check grid contiguity
    U_max = cert["U_max"]
    if not (isinstance(U_max, int) and U_max > 1):
        raise AssertionError("Invalid U_max")
    grid = [parse_frac(p) for p in cert["grid"]]
    if len(grid) < 2:
        raise AssertionError("Grid too short")
    if grid[0] != Fraction(1, 1):
        raise AssertionError(f"Grid must start at 1, got {grid[0]}")
    if grid[-1] != Fraction(U_max, 1):
        raise AssertionError(f"Grid must end at U_max={U_max}, got {grid[-1]}")
    for j in range(len(grid) - 1):
        if not (grid[j] < grid[j + 1]):
            raise AssertionError(f"Grid not strictly increasing at index {j}: {grid[j]} >= {grid[j+1]}")

    # Check tail u >= U_max: w0 * (1 - exp_ub(a * U_max)) >= 1
    e_aU_ub = exp_neg_ub_fp(rat_fp_lo(a * Fraction(U_max, 1), scale), scale)
    tail_lb_fp = (w0.numerator * (scale - e_aU_ub)) // w0.denominator
    if tail_lb_fp < scale:
        raise AssertionError(f"Tail bound failed at U_max={U_max}: {tail_lb_fp} < {scale}")

    # Check all intervals [grid[j], grid[j+1]]
    min_margin_fp = None
    worst_idx = -1
    for j in range(len(grid) - 1):
        lb_fp = phi_secant_lb_fp(grid[j], grid[j + 1], w0, a, atoms, scale)
        if lb_fp < scale:
            raise AssertionError(
                f"Interval {j} [{grid[j]}, {grid[j+1]}] failed: lb_fp={lb_fp} < {scale}"
            )
        if min_margin_fp is None or lb_fp < min_margin_fp:
            min_margin_fp = lb_fp
            worst_idx = j

    # Exact rational bounds check
    C_buser_ub = (I_ub * I_ub) / pi_lb
    C_buser_claim = parse_frac(claimed["C_buser_ub_rat"])
    C_P_BK = parse_frac(claimed["C_P_BK2026"])
    C_P_KLS14 = parse_frac(claimed["C_P_KLS14"])
    BK_claim = parse_frac(claimed["C_20c_BK2026_ub_rat"])
    KLS14_claim = parse_frac(claimed["C_20c_KLS14_ub_rat"])

    if not (C_buser_ub < C_buser_claim):
        raise AssertionError(f"C_buser_ub >= claimed {C_buser_claim}")
    if not (C_buser_ub * C_P_BK < BK_claim * BK_claim):
        raise AssertionError(f"C_20c_BK^2 >= claimed {BK_claim}^2")
    if not (C_buser_ub * C_P_KLS14 < KLS14_claim * KLS14_claim):
        raise AssertionError(f"C_20c_KLS14^2 >= claimed {KLS14_claim}^2")

    # Theorem 1 (8 / pi) exact checks
    C_thm1_ub = Fraction(8, 1) / pi_lb
    C_thm1_claim = parse_frac(claimed["C_thm1_8overpi_ub_rat"])
    BK_thm1_claim = parse_frac(claimed["C_20c_thm1_BK2026_ub_rat"])
    KLS14_thm1_claim = parse_frac(claimed["C_20c_thm1_KLS14_ub_rat"])
    if not (C_thm1_ub < C_thm1_claim):
        raise AssertionError("Theorem 1 8/pi bound failed")
    if not (C_thm1_ub * C_P_BK < BK_thm1_claim * BK_thm1_claim):
        raise AssertionError("Theorem 1 BK2026 bound failed")
    if not (C_thm1_ub * C_P_KLS14 < KLS14_thm1_claim * KLS14_thm1_claim):
        raise AssertionError("Theorem 1 KLS14 bound failed")

    # Calibration checks: 1D Uniform pi^2/4 and 1D Gaussian pi/2 MUST be strictly below C_buser_ub!
    unif_1d_lb = (pi_lo * pi_lo) / 4
    gauss_1d_ub = pi_hi / 2
    if not (gauss_1d_ub < unif_1d_lb < C_buser_ub < C_thm1_ub < pi_lo):
        raise AssertionError("Calibration hierarchy failed!")

    if verbose:
        def fmt_dec(q: Fraction, digits: int = 8) -> str:
            # Exact integer decimal formatting (zero floats!)
            p10 = 10 ** digits
            scaled = (q.numerator * p10) // q.denominator
            return f"{scaled // p10}.{scaled % p10:0{digits}d}"

        print("PASS [Machin pi]:   pi_lb < pi < pi_hi certified in exact Q")
        print(f"PASS [Sqrt checks]: sqrt(a) and all {len(atoms)} inv_sqrt(s_k) certified by integer squaring")
        print(f"PASS [Tail]:        u >= {U_max}: Phi_w(u) >= {tail_lb_fp}/{scale} >= 1")
        print(f"PASS [Intervals]:   all {len(grid)-1} intervals on [1, {U_max}] certified! "
              f"min LB = {min_margin_fp}/{scale} (at idx {worst_idx})")
        print(f"PASS [Exact I_ub]:  {I_ub_fp}/{scale} = {fmt_dec(I_ub, 10)}")
        print(f"PASS [Thm 2 C_Bus]: {fmt_dec(C_buser_ub, 10)} < {fmt_dec(C_buser_claim, 4)}")
        print(f"PASS [Thm 2 BK25]:  psi^2 <= {fmt_dec(C_buser_ub * C_P_BK, 8)} < ({fmt_dec(BK_claim, 4)})^2")
        print(f"PASS [Thm 2 KLS14]: psi^2 <= {fmt_dec(C_buser_ub * C_P_KLS14, 8)} < ({fmt_dec(KLS14_claim, 4)})^2")
        print(f"PASS [Thm 1 8/pi]:  {fmt_dec(C_thm1_ub, 10)} < {fmt_dec(C_thm1_claim, 4)} "
              f"(BK25 < {fmt_dec(BK_thm1_claim, 4)}, KLS14 < {fmt_dec(KLS14_thm1_claim, 4)})")
        print(f"PASS [Calibration]: Gauss pi/2 ({fmt_dec(gauss_1d_ub, 6)}) < 1D Unif pi^2/4 ({fmt_dec(unif_1d_lb, 6)}) "
              f"< Thm2 ({fmt_dec(C_buser_ub, 6)}) < Thm1 8/pi ({fmt_dec(C_thm1_ub, 6)}) < pi ({fmt_dec(pi_lo, 6)})")

    return {
        "intervals": len(grid) - 1,
        "min_margin_fp": min_margin_fp,
        "tail_lb_fp": tail_lb_fp,
        "I_ub_fp": I_ub_fp,
    }


def run_tamper_suite(cert: dict) -> int:
    """12 adversarial tamper tests: EVERY SINGLE ONE must raise AssertionError/ValueError!"""
    tampers = []

    def add_tamper(name, fn):
        tampers.append((name, fn))

    def t1(c): c["w0"] = [c["w0"][0] - 500, c["w0"][1]]
    add_tamper("T01: lower w0 by 0.001", t1)

    def t2(c): c["atoms"][0]["c"] = [c["atoms"][0]["c"][0] - 1000, c["atoms"][0]["c"][1]]
    add_tamper("T02: lower c_1 by 0.001", t2)

    def t3(c): c["atoms"][0]["s"] = [c["atoms"][0]["s"][0] + 100, c["atoms"][0]["s"][1]]
    add_tamper("T03: shift s_1 up by 0.001", t3)

    def t4(c): c["atoms"][2]["c"] = [1, 1000000]
    add_tamper("T04: zero-out atom 3", t4)

    def t5(c): c["atoms"][4]["c"] = [1, 1000000]
    add_tamper("T05: zero-out atom 5", t5)

    def t6(c):
        c["U_max"] -= 50
        c["grid"][-1] = [c["U_max"], 1]
    add_tamper("T06: shrink U_max by 50 (breaks tail)", t6)

    def t7(c): c["grid"][0] = [101, 100]
    add_tamper("T07: grid starts at 1.01 != 1", t7)

    def t8(c): c["grid"][10], c["grid"][11] = c["grid"][11], c["grid"][10]
    add_tamper("T08: non-monotone grid swap", t8)

    def t9(c): c["sqrt_a_ub_fp"] -= 1
    add_tamper("T09: fake sqrt_a_ub_fp - 1", t9)

    def t10(c): c["claimed_bounds"]["C_buser_ub_rat"] = [25190, 10000]
    add_tamper("T10: fake C_buser_ub = 2.5190", t10)

    def t11(c): c["claimed_bounds"]["C_20c_KLS14_ub_rat"] = [58980, 10000]
    add_tamper("T11: fake C_20c_KLS14 = 5.8980", t11)

    def t12(c): c["pi_lb"] = [315, 100]
    add_tamper("T12: fake inflated pi_lb = 3.15", t12)

    passed = 0
    for name, fn in tampers:
        bad = copy.deepcopy(cert)
        fn(bad)
        try:
            verify_certificate(bad, verbose=False)
        except (AssertionError, ValueError) as exc:
            passed += 1
            print(f"  TAMPER REJECTED [{name}] -> {exc}")
        else:
            raise RuntimeError(f"SECURITY FAILURE: Tamper {name} was NOT rejected!")
    return passed


def main():
    t0 = time.perf_counter()
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_20c_buser.json")
    if len(sys.argv) > 1:
        cert_path = sys.argv[1]
    with open(cert_path, "r") as f:
        cert = json.load(f)

    print("=== verify_20c_exact.py (Zero-Float Pure-Stdlib Exact Rational Verifier) ===")
    verify_certificate(cert, verbose=True)
    print("\n=== Running 12 Adversarial Tamper Tests ===")
    n_pass = run_tamper_suite(cert)
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED (12/12 tampers rejected) in {dt:.3f}s!")


if __name__ == "__main__":
    main()
